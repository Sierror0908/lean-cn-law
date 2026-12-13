#!/usr/bin/env python3
"""High-Concurrency 300-Statute (23,258-Article) Hohfeldian Norm IR Batch Extractor.

Reads all 300 live PRC national statutes pinned to `lexifina/china-law@8cfb75cfc5`
(using the exact Layer-1 skeleton index `reports/national_300_skeleton_index.json`),
slices them into coherent ~10-14 article units (~2,800 chars), and dispatches
concurrent extraction across configured OpenAI-compatible endpoints (e.g. DeepSeek
and StepFun) via a shared work queue with atomic JSONL checkpointing.

Every returned norm is IMMEDIATELY checked by three fail-closed gates:
  1. Structural Path Gate: `(law_id, article, para)` MUST exist in the Layer-1 skeleton.
  2. Strict Paragraph-Level Verbatim Quote Gate: whitespace-normalized `quote` MUST be
     an exact contiguous substring of THAT EXACT paragraph's official statutory text
     (preventing cross-paragraph misattribution).
  3. Schema & Truncation Gate: `finish_reason != "length"`, valid `CnLaw.NKind`, and
     non-empty Chinese `who` and `what` strings.

Includes Pass 2 targeted single-article repair for any article that produced zero
accepted norms or had rejected candidates in Pass 1.

API keys are read strictly from environment variables or a local private `--keys-file`
outside Git, NEVER hardcoded or written to the repository.
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import hashlib
import json
import os
import pathlib
import queue
import random
import re
import sys
import threading
import time
import urllib.error
import urllib.request
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import norm_sources  # noqa: E402
from norm_batch import string as validate_string  # noqa: E402

from build_national_skeleton import load_live_300_complete  # noqa: E402
from norm_batch import KINDS, unique_object  # noqa: E402
from norm_sources import Rejection  # noqa: E402
from parsers import ARTICLE_LABEL_RE, Article, Paragraph, article_parts, parse_article_label  # noqa: E402

SCHEMA = "cnlaw.national_norm.v1"
PROMPT_VERSION = "cnlaw-national-norm-v1.0"
# Earlier successful checkpoints may already have lost a duplicate field while
# decoding. Their normalized records cannot establish unambiguous input.
INPUT_VALIDATION_VERSION = "unique-json-keys-v1"
VALID_KINDS = sorted(KINDS)

SYSTEM_PROMPT = f"""你是一位严谨的中国成文法形式化规范抽取专家（对标 Lean 4 `CnLaw.Kernel.Norm` 霍菲尔德规范模型）。
给定一部中国现行全国性法律中的若干连续条文（每条已标明精确 `article` 编号与逐款 `[para=1]`, `[para=2]` 编号及官方原文），请将每一款中承载的每一条独立法律规范抽取为结构化 JSON 数组。

【绝对防幻觉红线（Fail-Closed，违反即拒收）】：
1. **逐款全覆盖**：输入中给出的每一条、每一款（除非空白无字），都必须至少抽取 1 条对应的规范记录（立法目的/总则宣示用 `purpose`，定义条款用 `definition`，生效/施行/废止日期用 `effect`，程序步骤/期限用 `procedure`）。
2. **ASCII 键名 + 原生中文内容**：JSON 字段名和 `kind` 严格用英文；`who`、`what`、`cond`、`exc`、`when`、`amt`、`scope`、`quote` 全部保持简洁准确的**原生中文**（严禁把中国法律术语生硬翻成英文）。**重要**：即使立法目的、定义或施行日期条款没有显式自然人主体，`who` 也必须填写准确中文主语（如 `本法`、`国家`、`有关机关`、`当事人` 等），绝不可留空字符串或 `null`！
3. **逐字原文引证（最关键）**：`quote` 必须是从**对应那一款原文中一字不差直接复制的连续子串**（8至100字，若该款不足8字则复制整款），绝对不可增删字、不可改标点、不可把第一款和第二款拼在一起、不可添加省略号！
4. **`kind` 严格限定为以下 12 个值之一**：
   {", ".join(VALID_KINDS)}
   - `duty`（应当/必须/负有义务）
   - `prohibition`（不得/禁止）
   - `permission`（可以/允许/有权选择）
   - `power`（机关/组织依法行使的职权/授权）
   - `right`（公民/当事人享有的权利）
   - `exemption`（免除/不适用/免责）
   - `definition`（法定概念界定/“本法所称……是指”）
   - `penalty`（法律责任/罚款/拘留/刑责/赔偿）
   - `effect`（法律效力/无效/撤销/生效施行/废止）
   - `procedure`（程序步骤/管辖/期限/表决程序）
   - `purpose`（立法目的/基本原则/适用范围总纲）
   - `other`（其他规范）
5. **精确提炼数额与条件**：凡涉及金额、罚款倍数、百分比、人数、年限、期限，务必清晰提取到 `amt` 或 `when` 中；凡有“但是……除外”“除外情形”务必提取到 `exc` 数组中；前提条件提取到 `cond` 数组中。

只输出严格合法的 JSON 对象（不要加任何前后说明文字）：
{{
  "norms": [
    {{
      "article": "47",
      "para": 1,
      "kind": "duty",
      "who": "用人单位",
      "what": "按劳动者在本单位工作的年限每满一年支付一个月工资标准的经济补偿",
      "cond": ["劳动合同依法解除或终止并符合经济补偿情形"],
      "exc": [],
      "when": "每满一年",
      "amt": "一个月工资/年；六个月以上不满一年按一年；不满六个月付半个月工资",
      "scope": "",
      "quote": "经济补偿按劳动者在本单位工作的年限，每满一年支付一个月工资的标准向劳动者支付。"
    }}
  ]
}}"""

_PRINT_LOCK = threading.Lock()
_WRITE_LOCK = threading.Lock()


def log(msg: str) -> None:
    with _PRINT_LOCK:
        print(f"[{time.strftime('%H:%M:%S')}] {msg}", flush=True)


def norm_ws(text: str) -> str:
    return re.sub(r"[\s\u3000\u00a0\u200b]+", "", text or "")


def art_key(article_no: Any) -> str:
    base, suffix = article_parts(article_no)
    return f"{base}_{suffix}" if suffix else str(base)


def para_full_text(art: Article, para_no: int) -> str | None:
    for p in art.paragraphs:
        if p.para_no == para_no:
            if p.items:
                return p.text + "\n" + "\n".join(p.items)
            return p.text
    return None


def extract_json_object(raw: str) -> dict[str, Any]:
    s = (raw or "").strip()
    if not s:
        return {}
    m = re.search(r"```(?:json)?\s*(\{.*\})\s*```", s, re.DOTALL)
    if m:
        s = m.group(1)
    else:
        first = s.find("{")
        last = s.rfind("}")
        if first != -1 and last != -1 and last > first:
            s = s[first : last + 1]
    try:
        obj = json.loads(s, object_pairs_hook=unique_object)
        return obj if isinstance(obj, dict) else {}
    except Rejection:
        raise  # Preserve the rejection reason through call_llm's retry path.
    except Exception:
        return {}


def clean_str_list(val: str | list[str] | None) -> list[str]:
    """Normalize whitespace after checking the entire field in validate_norm."""
    values = [val] if isinstance(val, str) else val or []
    return [item.strip() for item in values if item.strip()]


def normalize_article_key(raw_art: Any) -> str | None:
    """Strictly normalize an article identifier to canonical Layer-1 art_key (e.g. '47', '120_6', '0')."""
    if type(raw_art) is int:
        try:
            return str(raw_art) if raw_art >= 0 else None
        except ValueError:
            return None
    if not isinstance(raw_art, str):
        return None
    s = raw_art.strip()
    if not s:
        return None
    if s in {"0", "全文"}:
        return "0"
    m_num = re.fullmatch(r"(\d+)(?:[_.\-](\d+))?", s)
    if m_num:
        try:
            base = int(m_num.group(1))
            suf = int(m_num.group(2)) if m_num.group(2) is not None else 0
        except ValueError:
            return None
        return f"{base}_{suf}" if suf else str(base)
    probe = s if s.startswith("第") else f"第{s}"
    if not re.search(r"条(?:之[一二三四五六七八九十0-9]+)?$", probe):
        probe = f"{probe}条"
    if ARTICLE_LABEL_RE.fullmatch(probe):
        try:
            parsed = parse_article_label(probe)
            return art_key(parsed)
        except Exception:
            return None
    return None


def _optional_str(raw_norm: dict[str, Any], key: str) -> tuple[str | None, bool]:
    if key not in raw_norm or raw_norm[key] is None:
        return "", True
    val = raw_norm[key]
    if not isinstance(val, str):
        return None, False
    return val.strip(), True


def validate_norm(
    raw_norm: dict[str, Any],
    law_id: str,
    art_map: dict[str, Article],
) -> tuple[dict[str, Any] | None, str | None]:
    """Fail-closed validation of one extracted norm against exact Layer-1 article & paragraph."""
    if not isinstance(raw_norm, dict):
        return None, "not_object"

    # JSON escapes may decode to lone surrogates. Reject the entire rule before
    # either its retained text or a diagnostic (such as unknown_kind) is written.
    # Existing type checks below still govern non-string values and empty fields.
    try:
        for key in ("kind", "who", "what", "quote", "when", "amt", "scope", "cond", "exc"):
            value = raw_norm.get(key)
            values = value if key in ("cond", "exc") and isinstance(value, list) else [value]
            for item in values:
                if isinstance(item, str):
                    validate_string(item, key, allow_empty=True)
    except norm_sources.Rejection as exc:
        return None, f"{exc.code}:{exc.field}"

    akey = normalize_article_key(raw_norm.get("article"))
    if akey is None:
        return None, "invalid_article"

    art = art_map.get(akey)
    if art is None:
        return None, f"unknown_article:{akey}"

    if "para" not in raw_norm:
        return None, "missing_para"
    raw_para = raw_norm["para"]
    if type(raw_para) is int:
        para_no = raw_para
    elif isinstance(raw_para, str) and raw_para.strip().isascii() and raw_para.strip().isdigit():
        try:
            para_no = int(raw_para.strip())
        except ValueError:
            return None, "invalid_para"
    else:
        return None, "invalid_para"
    if para_no < 1:
        return None, "invalid_para"

    ptext = para_full_text(art, para_no)
    if ptext is None:
        try:
            return None, f"unknown_para:{akey}#{para_no}"
        except ValueError:
            return None, "invalid_para"

    raw_kind = raw_norm.get("kind")
    if not isinstance(raw_kind, str):
        return None, "invalid_kind"
    kind = raw_kind.strip()
    if kind not in KINDS:
        return None, f"unknown_kind:{kind}"

    raw_who = raw_norm.get("who")
    raw_what = raw_norm.get("what")
    raw_quote = raw_norm.get("quote")
    if not isinstance(raw_who, str) or not isinstance(raw_what, str):
        return None, "invalid_who_or_what"
    if not isinstance(raw_quote, str):
        return None, "invalid_quote"

    who = raw_who.strip()
    what = raw_what.strip()
    quote = raw_quote.strip()
    if not who or not what:
        return None, "empty_who_or_what"
    if not quote:
        return None, "empty_quote"

    when_s, ok_w = _optional_str(raw_norm, "when")
    amt_s, ok_a = _optional_str(raw_norm, "amt")
    scope_s, ok_s = _optional_str(raw_norm, "scope")
    if not (ok_w and ok_a and ok_s):
        return None, "invalid_qualifier"

    # Dropping one malformed condition or exception can change the rule.
    # Keep the legacy single-string form, but check every member before slicing.
    for key in ("cond", "exc"):
        value = raw_norm.get(key, [])
        if isinstance(value, str):
            continue
        if not isinstance(value, list) or not all(isinstance(item, str) for item in value):
            return None, f"invalid_{key}"

    n_ptext = norm_ws(ptext)
    n_quote = norm_ws(quote)
    min_len = min(6, len(n_ptext))
    if len(n_quote) < min_len:
        return None, "quote_too_short"
    if n_quote not in n_ptext:
        stripped_q = quote.strip("“”\"'「」")
        n_sq = norm_ws(stripped_q)
        if len(n_sq) >= min_len and n_sq in n_ptext:
            quote = stripped_q
        else:
            return None, "quote_mismatch"

    clean = {
        "schema": SCHEMA,
        "law_id": law_id,
        "article": akey,
        "para": para_no,
        "kind": kind,
        "who": who,
        "what": what,
        "cond": clean_str_list(raw_norm.get("cond")),
        "exc": clean_str_list(raw_norm.get("exc")),
        "when": when_s or "",
        "amt": amt_s or "",
        "scope": scope_s or "",
        "quote": quote,
    }
    return clean, None


def norm_identity(n: dict[str, Any]) -> tuple:
    """Compare complete validated rules, ignoring extraction metadata and quote whitespace.

    Keep list order and the first copy's original quote, model and prompt. Never
    truncate fields before comparison: a shared prefix need not be a shared rule.
    """
    return (
        n["law_id"], n["article"], n["para"], n["kind"], n["who"], n["what"],
        tuple(n["cond"]), tuple(n["exc"]), n["when"], n["amt"], n["scope"], norm_ws(n["quote"]),
    )


def build_batches(
    index_data: dict[str, Any],
    live_by_path: dict[str, Any],
    *,
    max_articles: int = 12,
    max_chars: int = 2800,
    dept_filter: set[str] | None = None,
    limit_statutes: int | None = None,
) -> list[dict[str, Any]]:
    batches: list[dict[str, Any]] = []
    statutes_meta = index_data["statutes"]
    if dept_filter:
        statutes_meta = [m for m in statutes_meta if m["department_en"] in dept_filter or m["department"] in dept_filter]
    if limit_statutes:
        statutes_meta = statutes_meta[:limit_statutes]

    for meta in statutes_meta:
        rec = live_by_path[meta["mirror_path"]]
        ordered = sorted(rec.articles.values(), key=lambda a: article_parts(a.article_no))
        cur_arts: list[Article] = []
        cur_chars = 0
        bidx = 0

        def flush() -> None:
            nonlocal bidx, cur_arts, cur_chars
            if not cur_arts:
                return
            non_empty = [a for a in cur_arts if a.paragraphs]
            if non_empty:
                batches.append({
                    "batch_id": f"{meta['law_id']}_b{bidx:03d}",
                    "law_id": meta["law_id"],
                    "title_zh": meta["title_zh"],
                    "department_en": meta["department_en"],
                    "articles": non_empty,
                })
                bidx += 1
            cur_arts = []
            cur_chars = 0

        for art in ordered:
            if not art.paragraphs:
                continue
            # Split very long single unnumbered bodies (> 16 paragraphs) so output stays safely within max_tokens
            if len(art.paragraphs) > 16:
                flush()
                for pstart in range(0, len(art.paragraphs), 14):
                    slice_art = Article(
                        law_id=art.law_id,
                        article_no=art.article_no,
                        header_raw=art.header_raw,
                        paragraphs=art.paragraphs[pstart : pstart + 14],
                        open_texture=art.open_texture,
                        source_file=art.source_file,
                        line_no=art.line_no,
                    )
                    batches.append({
                        "batch_id": f"{meta['law_id']}_b{bidx:03d}",
                        "law_id": meta["law_id"],
                        "title_zh": meta["title_zh"],
                        "department_en": meta["department_en"],
                        "articles": [slice_art],
                    })
                    bidx += 1
                continue
            art_len = sum(len(p.text) + sum(len(it) for it in p.items) for p in art.paragraphs)
            if cur_arts and (len(cur_arts) >= max_articles or cur_chars + art_len > max_chars):
                flush()
            cur_arts.append(art)
            cur_chars += art_len
        flush()
    return batches


def format_batch_prompt(batch: dict[str, Any]) -> str:
    lines = [
        f"法律名称：{batch['title_zh']}（编号 {batch['law_id']}）",
        "请逐条、逐款抽取下方全部条文的霍菲尔德法律规范：",
        "",
    ]
    for art in batch["articles"]:
        ak = art_key(art.article_no)
        label = "全文" if art.article_no == 0 else f"第{art.article_no}条"
        lines.append(f"=== article=\"{ak}\"（{label}） ===")
        for p in art.paragraphs:
            body = p.text + ("\n" + "\n".join(p.items) if p.items else "")
            lines.append(f"[para={p.para_no}] {body}")
        lines.append("")
    return "\n".join(lines)


def call_llm(
    provider: str,
    cfg: dict[str, str],
    user_prompt: str,
    *,
    timeout: int = 120,
    max_retries: int = 4,
) -> tuple[dict[str, Any], str]:
    base_url = cfg["base_url"].rstrip("/")
    api_key = cfg["api_key"]
    model = cfg["model"]
    is_step = provider == "step" or "step-" in model
    body_obj: dict[str, Any] = {
        "model": model,
        "messages": [
            {"role": "system", "content": SYSTEM_PROMPT},
            {"role": "user", "content": user_prompt},
        ],
        "max_tokens": 32768 if is_step else 8192,
    }
    if not is_step:
        body_obj["temperature"] = 0.0
        body_obj["response_format"] = {"type": "json_object"}
    else:
        body_obj["temperature"] = 0.2

    payload = json.dumps(body_obj, ensure_ascii=False).encode("utf-8")
    last_err = ""
    for attempt in range(1, max_retries + 1):
        try:
            req = urllib.request.Request(
                f"{base_url}/chat/completions",
                data=payload,
                headers={
                    "Authorization": f"Bearer {api_key}",
                    "Content-Type": "application/json",
                },
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                data = json.loads(resp.read().decode("utf-8"), object_pairs_hook=unique_object)
            choice = data["choices"][0]
            finish = choice.get("finish_reason", "")
            content = (choice.get("message", {}).get("content") or "").strip()
            if finish == "length" or not content:
                raise RuntimeError(f"truncated_or_empty(finish_reason={finish})")
            parsed = extract_json_object(content)
            if "norms" not in parsed or not isinstance(parsed["norms"], list):
                raise RuntimeError("missing_norms_list")
            return parsed, model
        except urllib.error.HTTPError as e:
            err_body = ""
            try:
                err_body = e.read().decode("utf-8", errors="replace")[:200]
            except Exception:
                pass
            last_err = f"HTTP {e.code}: {err_body}"
            if e.code == 400 and ("content" in err_body.lower() or "risk" in err_body.lower() or "sensitive" in err_body.lower()):
                raise RuntimeError(f"content_blocked:{last_err}") from e
            wait = min(30.0, (2 ** attempt) + random.uniform(0.3, 1.5))
            time.sleep(wait)
        except Exception as e:
            last_err = str(e)
            wait = min(20.0, (1.7 ** attempt) + random.uniform(0.2, 1.0))
            time.sleep(wait)
    raise RuntimeError(f"failed_after_{max_retries}_retries:{last_err}")


def load_keys(keys_file: pathlib.Path | None) -> dict[str, dict[str, str]]:
    if keys_file and keys_file.is_file():
        return json.loads(keys_file.read_text(encoding="utf-8"))
    out: dict[str, dict[str, str]] = {}
    if os.environ.get("DEEPSEEK_API_KEY"):
        out["deepseek"] = {
            "base_url": os.environ.get("DEEPSEEK_BASE_URL", "https://api.deepseek.com/v1"),
            "model": os.environ.get("DEEPSEEK_NORM_MODEL", "deepseek-chat"),
            "api_key": os.environ["DEEPSEEK_API_KEY"],
        }
    if os.environ.get("STEP_API_KEY"):
        out["step"] = {
            "base_url": os.environ.get("STEP_BASE_URL", "https://api.stepfun.com/v1"),
            "model": os.environ.get("STEP_NORM_MODEL", "step-5"),
            "api_key": os.environ["STEP_API_KEY"],
        }
    return out


def append_checkpoint(path: pathlib.Path, record: dict[str, Any]) -> None:
    """Called under _WRITE_LOCK. Never join a new row to an unterminated previous one."""
    line = (json.dumps(record, ensure_ascii=False) + "\n").encode("utf-8")
    with path.open("a+b") as fh:
        if fh.tell():
            fh.seek(-1, os.SEEK_END)
            if fh.read(1) != b"\n":
                line = b"\n" + line
        fh.write(line)


def current_checkpoints(
    path: pathlib.Path,
    jobs: list[dict[str, Any]],
    id_key: str,
    sources: dict[str, tuple[Any, ...]],
) -> dict[str, dict[str, Any]]:
    """Bind each job to its source and exact input. Keep unrelated history append-only."""
    expected = {}
    for job in jobs:
        lid = job["law_id"]
        requested = job.get("missing_map")
        articles = {art_key(a.article_no): a for a in job["articles"]}
        paragraphs = {
            (ak, p.para_no): (p.text, p.items)
            for ak, art in articles.items() for p in art.paragraphs
            if requested is None or p.para_no in requested[ak]
        }
        payload = [
            SCHEMA, PROMPT_VERSION, SYSTEM_PROMPT, INPUT_VALIDATION_VERSION,
            id_key, sources[lid], lid, job["title_zh"],
            [(ak, num, text, items) for (ak, num), (text, items) in paragraphs.items()],
        ]
        job["request_sha256"] = hashlib.sha256(json.dumps(payload, ensure_ascii=False).encode()).hexdigest()
        expected[job[id_key]] = (job, articles, paragraphs)

    done = {}
    if not path.is_file():
        return done
    skipped = 0
    with path.open("rb") as fh:
        for line in fh:
            try:
                rec = json.loads(line, object_pairs_hook=unique_object)
            except ValueError:
                skipped += 1
                continue
            if not isinstance(rec, dict) or rec.get("status") != "ok":
                continue
            key = rec.get(id_key)
            if not isinstance(key, str) or key not in expected:
                continue
            job, articles, paragraphs = expected[key]
            lid = job["law_id"]
            if (
                rec.get("request_sha256") != job["request_sha256"]
                or rec.get("law_id") != lid
                or rec.get("item_ids") != job.get("item_ids")
                or not isinstance(rec.get("accepted"), list)
            ):
                skipped += 1
                continue
            for norm in rec["accepted"]:
                if not isinstance(norm, dict) or norm.get("law_id") != lid:
                    break
                try:
                    clean, _ = validate_norm(norm, lid, articles)
                    # Replay retains the whole accepted record, including metadata
                    # outside the normalized rule. It must be writable unchanged.
                    json.dumps(norm, ensure_ascii=False).encode("utf-8")
                except ValueError:
                    break
                if (clean is None or (clean["article"], clean["para"]) not in paragraphs
                        or any(norm.get(k) != v for k, v in clean.items())):
                    break
            else:
                done[key] = rec
                continue
            skipped += 1
    if skipped:
        log(f"{path.name}: ignored {skipped} stale or unverifiable checkpoints.")
    return done


def run_extraction(args: argparse.Namespace) -> int:
    keys = load_keys(args.keys_file)
    if "deepseek" not in keys and "step" not in keys:
        raise RuntimeError("No LLM API credentials found (pass --keys-file or set DEEPSEEK_API_KEY / STEP_API_KEY).")

    # Force deepseek-chat for fast, deterministic structured JSON extraction unless overridden
    if "deepseek" in keys and args.deepseek_model:
        keys["deepseek"] = {**keys["deepseek"], "model": args.deepseek_model}

    index_data = json.loads((ROOT / "reports/national_300_skeleton_index.json").read_text(encoding="utf-8"))
    live = load_live_300_complete(args.mirror)
    live_by_path = {s.mirror_path: s for s in live}
    art_maps: dict[str, dict[str, Article]] = {}
    meta_by_law: dict[str, dict[str, Any]] = {}
    for m in index_data["statutes"]:
        meta_by_law[m["law_id"]] = m
        rec = live_by_path[m["mirror_path"]]
        art_maps[m["law_id"]] = {art_key(a.article_no): a for a in rec.articles.values()}

    def validate_response(job: dict[str, Any], parsed: dict[str, Any], model: str) -> dict[str, Any]:
        lid = job["law_id"]
        # First-pass articles can be slices. Repair jobs send only their missing paragraphs.
        repair = "missing_map" in job
        requested = job["missing_map"] if repair else {
            art_key(a.article_no): {p.para_no for p in a.paragraphs} for a in job["articles"]
        }
        accepted = []
        rejected: collections.Counter[str] = collections.Counter()
        outside = []
        for raw in parsed.get("norms", []):
            clean, reason = validate_norm(raw, lid, art_maps[lid])
            if clean is None:
                rejected[(reason or "unknown").split(":")[0]] += 1
                continue
            ak, para = clean["article"], clean["para"]
            if para not in requested.get(ak, ()):
                rejected["outside_request"] += 1
                outside.append(f"{ak}#{para}")
                continue
            clean["model"] = model
            clean["prompt"] = PROMPT_VERSION + ("-repair" if repair else "")
            accepted.append(clean)
        return {
            "accepted": accepted,
            "rejected_count": sum(rejected.values()),
            "rejected_reasons": dict(rejected),
            "outside_request": outside,
        }

    dept_filter = set(args.depts) if args.depts else None
    batches = build_batches(
        index_data,
        live_by_path,
        max_articles=args.max_articles,
        max_chars=args.max_chars,
        dept_filter=dept_filter,
        limit_statutes=args.limit_statutes,
    )

    out_dir: pathlib.Path = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    ckpt_path = out_dir / "batches.jsonl"
    repair_path = out_dir / "repair.jsonl"

    sources = {
        lid: (index_data.get("pinned_mirror_commit"), meta["mirror_path"], meta.get("sha256"),
              getattr(live_by_path[meta["mirror_path"]], "sha256", None), meta.get("effective_date"))
        for lid, meta in meta_by_law.items()
    }
    done_batches = current_checkpoints(ckpt_path, batches, "batch_id", sources)
    pending = [b for b in batches if b["batch_id"] not in done_batches]
    total_arts = sum(len(b["articles"]) for b in batches)
    log(
        f"Loaded {len(batches)} batches ({total_arts} non-empty articles); "
        f"{len(done_batches)} already cached, {len(pending)} pending."
    )

    if pending:
        work_q: queue.Queue[dict[str, Any]] = queue.Queue()
        for b in pending:
            work_q.put(b)

        stats = {"ok": 0, "err": 0, "accepted": 0, "rejected": 0}
        t0 = time.time()

        def worker(provider: str, wid: int) -> None:
            cfg = keys[provider]
            if provider == "step" and "deepseek" in keys:
                fallback_provider = "deepseek"
            elif provider == "deepseek" and "step" in keys:
                fallback_provider = "step"
            else:
                fallback_provider = None
            while True:
                try:
                    batch = work_q.get_nowait()
                except queue.Empty:
                    return
                bid = batch["batch_id"]
                law_id = batch["law_id"]
                prompt = format_batch_prompt(batch)
                used_provider = provider
                try:
                    parsed, used_model = call_llm(provider, cfg, prompt, timeout=150 if provider == "step" else 90)
                except Exception as exc:
                    should_fallback = fallback_provider and (
                        provider == "step" or "content_blocked" in str(exc)
                    )
                    if should_fallback:
                        try:
                            used_provider = fallback_provider
                            parsed, used_model = call_llm(fallback_provider, keys[fallback_provider], prompt, timeout=90)
                        except Exception as exc2:
                            rec_out = {
                                "batch_id": bid,
                                "law_id": law_id,
                                "status": "error",
                                "provider": used_provider,
                                "error": str(exc2)[:240],
                                "article_keys": [art_key(a.article_no) for a in batch["articles"]],
                            }
                            with _WRITE_LOCK:
                                append_checkpoint(ckpt_path, rec_out)
                                stats["err"] += 1
                            continue
                    else:
                        rec_out = {
                            "batch_id": bid,
                            "law_id": law_id,
                            "status": "error",
                            "provider": used_provider,
                            "error": str(exc)[:240],
                            "article_keys": [art_key(a.article_no) for a in batch["articles"]],
                        }
                        with _WRITE_LOCK:
                            append_checkpoint(ckpt_path, rec_out)
                            stats["err"] += 1
                        continue

                rec_out = {
                    "batch_id": bid,
                    "law_id": law_id,
                    "status": "ok",
                    "provider": used_provider,
                    "model": used_model,
                    "request_sha256": batch["request_sha256"],
                    "article_keys": [art_key(a.article_no) for a in batch["articles"]],
                    **validate_response(batch, parsed, used_model),
                }
                with _WRITE_LOCK:
                    append_checkpoint(ckpt_path, rec_out)
                    done_batches[bid] = rec_out
                    stats["ok"] += 1
                    stats["accepted"] += len(rec_out["accepted"])
                    stats["rejected"] += rec_out["rejected_count"]
                    done_n = stats["ok"] + stats["err"]
                    if done_n % 50 == 0 or done_n == len(pending):
                        elapsed = max(0.1, time.time() - t0)
                        rate = done_n / elapsed
                        eta = (len(pending) - done_n) / rate if rate > 0 else 0
                        log(
                            f"Pass 1 progress: {done_n}/{len(pending)} batches "
                            f"(ok={stats['ok']}, err={stats['err']}, accepted_norms={stats['accepted']}, "
                            f"rejected={stats['rejected']}, {rate:.2f} b/s, ETA {eta/60:.1f}m)"
                        )

        threads: list[threading.Thread] = []
        ds_workers = args.deepseek_workers if "deepseek" in keys else 0
        st_workers = args.step_workers if "step" in keys else 0
        log(f"Starting Pass 1 with {ds_workers} deepseek workers + {st_workers} step workers...")
        for i in range(ds_workers):
            t = threading.Thread(target=worker, args=("deepseek", i), daemon=True)
            t.start()
            threads.append(t)
        for i in range(st_workers):
            t = threading.Thread(target=worker, args=("step", i), daemon=True)
            t.start()
            threads.append(t)
        for t in threads:
            t.join()

    # Pass 2: Targeted per-article repair for any non-empty paragraph missing an accepted norm!
    covered_paras: set[tuple[str, str, int]] = set()
    for rec in done_batches.values():
        for n in rec.get("accepted", []):
            covered_paras.add((n["law_id"], n["article"], n["para"]))

    missing_articles: list[dict[str, Any]] = []
    seen_missing_ids: set[str] = set()
    for b in batches:
        lid = b["law_id"]
        for art in b["articles"]:
            ak = art_key(art.article_no)
            rid = f"{lid}__{ak}"
            if rid in seen_missing_ids:
                continue
            full_art = art_maps[lid][ak]
            miss_ps = [p for p in full_art.paragraphs if p.text.strip() and (lid, ak, p.para_no) not in covered_paras]
            if miss_ps:
                seen_missing_ids.add(rid)
                missing_articles.append({
                    "repair_id": rid,
                    "law_id": lid,
                    "title_zh": b["title_zh"],
                    "article": full_art,
                    "missing_paras": [p.para_no for p in miss_ps],
                })

    log(f"Pass 2 check: {len(missing_articles)} articles have uncovered paragraphs needing targeted repair.")
    by_law: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for item in missing_articles:
        by_law[item["law_id"]].append(item)
    repair_jobs: list[dict[str, Any]] = []
    for lid, items in by_law.items():
        for i in range(0, len(items), 4):
            grp = items[i : i + 4]
            repair_jobs.append({
                "repair_id": f"{lid}_r{i // 4:03d}",
                "law_id": lid,
                "title_zh": grp[0]["title_zh"],
                "articles": [g["article"] for g in grp],
                "missing_map": {art_key(g["article"].article_no): g["missing_paras"] for g in grp},
                "item_ids": [g["repair_id"] for g in grp],
            })
    done_repairs = current_checkpoints(repair_path, repair_jobs, "repair_id", sources)
    repair_jobs = [job for job in repair_jobs if job["repair_id"] not in done_repairs]
    if repair_jobs and not args.skip_repair:
        repair_provider = "deepseek" if "deepseek" in keys else "step"
        repair_cfg = keys[repair_provider]
        rq: queue.Queue[dict[str, Any]] = queue.Queue()
        for rj in repair_jobs:
            rq.put(rj)
        rstats = {"done": 0, "accepted": 0, "err": 0}
        rt0 = time.time()

        def repair_worker() -> None:
            while True:
                try:
                    job = rq.get_nowait()
                except queue.Empty:
                    return
                lid = job["law_id"]
                lines = [
                    f"法律名称：{job['title_zh']}（编号 {lid}）",
                    "请为下方遗漏的每一款抽取对应的霍菲尔德法律规范，特别注意 `quote` 必须一字不差从该款原文连续复制：",
                    "",
                ]
                for art in job["articles"]:
                    ak = art_key(art.article_no)
                    mset = set(job["missing_map"][ak])
                    label = "全文" if art.article_no == 0 else f"第{art.article_no}条"
                    lines.append(f"=== article=\"{ak}\"（{label}） ===")
                    for p in art.paragraphs:
                        if p.para_no in mset:
                            body = p.text + ("\n" + "\n".join(p.items) if p.items else "")
                            lines.append(f"[para={p.para_no}] {body}")
                    lines.append("")
                try:
                    parsed, used_model = call_llm(repair_provider, repair_cfg, "\n".join(lines), timeout=90)
                    out = {
                        "repair_id": job["repair_id"],
                        "law_id": lid,
                        "item_ids": job["item_ids"],
                        "request_sha256": job["request_sha256"],
                        "status": "ok",
                        **validate_response(job, parsed, used_model),
                    }
                    with _WRITE_LOCK:
                        append_checkpoint(repair_path, out)
                        done_repairs[job["repair_id"]] = out
                        rstats["done"] += 1
                        rstats["accepted"] += len(out["accepted"])
                except Exception as e:
                    with _WRITE_LOCK:
                        rstats["done"] += 1
                        rstats["err"] += 1
                with _WRITE_LOCK:
                    if rstats["done"] % 30 == 0 or rstats["done"] == len(repair_jobs):
                        el = max(0.1, time.time() - rt0)
                        log(
                            f"Pass 2 repair: {rstats['done']}/{len(repair_jobs)} groups "
                            f"(accepted={rstats['accepted']}, err={rstats['err']}, {rstats['done']/el:.2f} g/s)"
                        )

        rworkers = min(args.deepseek_workers if repair_provider == "deepseek" else args.step_workers, len(repair_jobs))
        rthreads = [threading.Thread(target=repair_worker, daemon=True) for _ in range(max(1, rworkers))]
        for t in rthreads:
            t.start()
        for t in rthreads:
            t.join()

    # Consolidate deduplicated verified norms
    all_norms: list[dict[str, Any]] = []
    seen_keys: set[tuple] = set()
    for current in (done_batches, done_repairs):
        for rec in current.values():
            for n in rec.get("accepted", []):
                dk = norm_identity(n)
                if dk not in seen_keys:
                    seen_keys.add(dk)
                    all_norms.append(n)

    merged_path = out_dir / "verified_norms.jsonl"
    with merged_path.open("w", encoding="utf-8", newline="\n") as fh:
        for n in all_norms:
            fh.write(json.dumps(n, ensure_ascii=False) + "\n")

    cov_laws = len({n["law_id"] for n in all_norms})
    cov_arts = len({(n["law_id"], n["article"]) for n in all_norms})
    cov_paras = len({(n["law_id"], n["article"], n["para"]) for n in all_norms})
    log(
        f"DONE! Verified {len(all_norms)} Hohfeldian norms across {cov_laws} statutes, "
        f"{cov_arts} articles, {cov_paras} paragraphs -> {merged_path}"
    )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mirror", type=pathlib.Path, required=True, help="Pinned lexifina/china-law checkout")
    parser.add_argument("--out-dir", type=pathlib.Path, required=True, help="Checkpoint & output directory (outside Git)")
    parser.add_argument("--keys-file", type=pathlib.Path, help="Local private JSON file with API credentials (outside Git)")
    parser.add_argument("--deepseek-model", default="deepseek-chat", help="DeepSeek model for structured extraction")
    parser.add_argument("--deepseek-workers", type=int, default=20, help="Concurrent DeepSeek workers (<=24 safe on Windows)")
    parser.add_argument("--step-workers", type=int, default=6, help="Concurrent StepFun workers")
    parser.add_argument("--max-articles", type=int, default=12, help="Max articles per extraction batch")
    parser.add_argument("--max-chars", type=int, default=2800, help="Max Chinese chars per extraction batch")
    parser.add_argument("--depts", nargs="*", help="Optional department filter")
    parser.add_argument("--limit-statutes", type=int, help="Optional pilot limit")
    parser.add_argument("--skip-repair", action="store_true", help="Skip Pass 2 targeted repair")
    args = parser.parse_args()
    return run_extraction(args)


if __name__ == "__main__":
    raise SystemExit(main())
