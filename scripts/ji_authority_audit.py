#!/usr/bin/env python3
"""Formal Authorization Three-Valued Audit & `authority_evidence` Mirror Crosswalk for 727 SPC/SPP JIs.

Implements Issue #454 Stage 3 (Stacked PR 3/4) in strict alignment with:
  - `CnLaw/Kernel/InterpretiveAuthority.lean` (three-axis publication/effective/filing +
    carrier-issuer-docno consistency + fail-closed `pendingVerification`),
  - `#455` (`scripts/authority_evidence.py`) curated-subset registration/citation vocabulary,
  - `#1729` (`scripts/judicial_links.py` / `results/judicial_links/`) 727-dir snapshot & citation index,
  - `#1769` (`scripts/ji_static_audit.py`) reconciled 4-state status partition (727 -> 576 live active).

Does NOT duplicate `#1769` static fault scanning and leaves `CnLaw/Generated/JudicialInterpAudit.lean`
untouched; emits standalone formal-authorization deliverables:
  - `results/ji_authority/records.jsonl`
  - `results/ji_authority/summary.json`
  - `results/ji_authority/authority_crosswalk.json`
  - `reports/ji_authority_audit.md`
  - `CnLaw/Generated/JudicialInterpAuthority.lean`

Usage:
  python scripts/ji_authority_audit.py --mirror <CHECKOUT> --write
  python scripts/ji_authority_audit.py --mirror <CHECKOUT> --check
  python scripts/ji_authority_audit.py --check
"""

from __future__ import annotations

import argparse
import collections
from datetime import date
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
from typing import Any
from urllib.parse import quote

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import authority_evidence as ae  # noqa: E402
from china_law_mirror import PINNED_COMMIT, encode_json_bytes, verify_pinned_mirror  # noqa: E402
import ji_static_audit as jsa  # noqa: E402
import judicial_links as jl  # noqa: E402
import national_batch_audit as nba  # noqa: E402
from norm_sources import CorpusIndex  # noqa: E402
from parsers import china_law_article_paths  # noqa: E402
import sync_registry as sr  # noqa: E402

AS_OF_DATE = "2026-12-12"
AS_OF_INT = 20261212
FORMAL_CARRIERS = ("解释", "规定", "规则", "批复", "决定")
ALL_CARRIER_BUCKETS = (
    "解释",
    "规定",
    "规则",
    "批复",
    "决定",
    "通知",
    "意见",
    "解答",
    "函",
    "其他",
)
DOC_SERIES_ORDER = (
    "fa_shi",
    "gao_jian_fa_shi_zi",
    "fa_fa",
    "fa_fu",
    "historical_or_other_judicial",
    "other_department_joint",
    "missing",
)
EFF_SOURCE_ORDER = (
    "committee_clause",
    "announcement_clause",
    "last_article",
    "closing_fulltext",
)
PARENT_RELATION_ORDER = (
    "explicit_parent_and_body_cited",
    "explicit_parent_other_body_cited",
    "explicit_parent_enacting_only",
    "body_cited_no_explicit_parent",
    "no_national_law_citation",
)
PROVENANCE_QUOTE_MAX = 320

OUT_RESULTS_DIR = ROOT / "results" / "ji_authority"
OUT_RECORDS_PATH = OUT_RESULTS_DIR / "records.jsonl"
OUT_SUMMARY_PATH = OUT_RESULTS_DIR / "summary.json"
OUT_CROSSWALK_PATH = OUT_RESULTS_DIR / "authority_crosswalk.json"
OUT_REPORT_PATH = ROOT / "reports" / "ji_authority_audit.md"
OUT_LEAN_PATH = ROOT / "CnLaw" / "Generated" / "JudicialInterpAuthority.lean"

LEAN_MODULE = "CnLaw.Generated.JudicialInterpAuthority"
EXPECTED_THEOREMS = (
    "court_partition_sound",
    "reconciled_status_partition_sound",
    "live_carrier_partition_sound",
    "live_doc_series_partition_sound",
    "live_committee_partition_sound",
    "all_formal_anomalies_well_formed",
    "mirror_unverified_always_pending",
    "live_mirror_count_matches",
    "all_live_mirror_jis_kernel_pending",
    "online_litigation_before_effective",
    "online_litigation_authorized_with_filing",
    "online_litigation_authorized_pending_filing",
    "online_litigation_pending_verification",
    "spp_valid_authorization",
    "carrier_mismatch_rejected",
    "doc_number_issuer_mismatch_rejected",
    "repealed_ji_rejected",
)

_WITNESS_BLOCK_RE = re.compile(
    r"^def\s+(?P<name>[A-Za-z0-9_]+)\s*:\s*List\s+[A-Za-z0-9_]+\s*:=\s*\[(?P<body>.*?)\][ \t]*$",
    re.MULTILINE | re.DOTALL,
)
_WITNESS_EXPR_DEF_RE = re.compile(
    r"^def\s+(?P<name>[A-Za-z0-9_]+)\s*:\s*List\s+[A-Za-z0-9_]+\s*:=\s*(?P<rhs>.+)$",
    re.MULTILINE,
)
_THEOREM_PRED_RE = re.compile(
    r"^theorem\s+(?P<thm>[A-Za-z0-9_]+)\s*:\s+"
    r"(?P<list_name>[A-Za-z0-9_]+)\.all\s*\((?P<pred>[^\n]+?)\)\s*=\s*true\s*:=\s*by\b",
    re.MULTILINE,
)
_WITNESS_ID_RE = re.compile(r'⟨"([0-9a-f]+)"')
_WITNESS_PREDICATES: dict[str, tuple[str, str]] = {
    "formalAnomalyWitnesses": (
        f"{LEAN_MODULE}.all_formal_anomalies_well_formed",
        "fun w => w.severityCode >= 1",
    ),
    "liveMirrorEvidenceInputs": (
        f"{LEAN_MODULE}.all_live_mirror_jis_kernel_pending",
        (
            "fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) "
            "&& decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) "
            "&& !bindingForConclusion competence m.toAuthorization asOfDay"
        ),
    ),
}

DOCNO_PAT = re.compile(
    r"(?:"
    r"(?:法释|高检发释字|法发|高检发|高检会(?:（[^）]{1,8}）字)?|法复|法函|法研|法民|法经|法行|法明电|法明传|法办|法字|法（[^）]{1,6}）(?:发|复|函|研)|司释|外发|公通字|国办发)[^）)\]\s\n]{0,10}〔\d{4}〕\s*\d+号"
    r"|〔\d{2,4}〕(?:法[（(]?[^）)\]\s\n]{0,8}[)）]?|高检[^）)\]\s\n]{0,12}|民他字?)第?\d+号"
    r")"
)
COMM_PAT = re.compile(
    r"（(?P<inner>[^）]{2,260}?(?P<comm>最高人民法院审判委员会|最高人民检察院检察委员会|审判委员会|检察委员会|委员会议)(?:第(?P<session>[零〇一二三四五六七八九十百千万0-9]+)次会议?)?[^）]{0,160}?通过[^）]{0,160}?)）"
)
UNPAREN_COMM_PAT = re.compile(
    r"(?P<d>\d{4}年\d{1,2}月\d{1,2}日)[^。\n号：]{0,120}?(?P<comm>最高人民法院审判委员会|最高人民检察院(?:第[零〇一二三四五六七八九十百千万0-9]+届)?检察委员会|审判委员会|检察委员会)(?:第(?P<session>[零〇一二三四五六七八九十百千万0-9]+)次会议?)?[^。\n号：]{0,120}?通过"
)
_COMM_PASSAGE_ITEM_RE = re.compile(
    r"(?P<d>\d{4}年\d{1,2}月\d{1,2}日)[^、，；。\n号：]{0,20}?"
    r"(?P<comm>最高人民法院审判委员会|最高人民检察院(?:第[零〇一二三四五六七八九十百千万0-9]+届)?检察委员会|审判委员会|检察委员会|委员会议)"
    r"(?:第(?P<session>[零〇一二三四五六七八九十百千万0-9]+)次会议?)?"
)
DATE_CN_RE = re.compile(r"(\d{4})年(\d{1,2})月(\d{1,2})日")
HEADER_EFF_PAT = re.compile(r"(?:自|从)?(?P<d>\d{4}年\d{1,2}月\d{1,2}日)起?(?:施行|实施|执行)")
ANNOUNCE_EFF_PAT = re.compile(
    r"(?:现予公布|予以公布|公布)[，,、\s]*(?:自|从)(?P<d>\d{4}年\d{1,2}月\d{1,2}日)起?(?:施行|实施|执行)"
)
CLOSING_EFF_PAT = re.compile(
    r"本(?:解释|规定|规则|批复|办法|意见|安排|决定|公告|细则|纪要)[，,、\s]*(?:自|从)(?P<d>\d{4}年\d{1,2}月\d{1,2}日)起?(?:施行|实施|执行)"
)
SIMPLE_SELF_EFF_PAT = re.compile(r"(?:自|从)(?P<d>\d{4}年\d{1,2}月\d{1,2}日)起(?:施行|实施|执行)")
PROM_LINE_RE = re.compile(r"^(?P<d>\d{4}年\d{1,2}月\d{1,2}日)(?:\s+|$)")
PROM_IMPRINT_RE = re.compile(
    r"^(?:最高人民法院|最高人民检察院)(?:办公厅)?\s+(?P<d>\d{4}年\d{1,2}月\d{1,2}日)(?:印发|发布|公布)\s*$"
)
PROM_SELF_HEADER_RE = re.compile(r"(?P<d>\d{4}年\d{1,2}月\d{1,2}日)(?:发布|公布|印发)")
_OTHER_DOC_DATE_MARKER_RE = re.compile(
    r"(?:废止|不再适用|以本(?:解释|规定|规则|批复|办法|意见|安排|决定|细则)|替代|取代|失效)"
)
_ENACTING_VERBS_PATTERN = (
    r"(?:制定本|制订本|作出(?:如下|以下)|特?作(?:如下|以下)(?:解释|规定|批复|意见|通知|决定|补充、?修改|补充|修改)|"
    r"(?:规定|解释|批复|意见|通知|公告|答复)如下|提出(?:如下|以下)|制定(?:以下|如下)|达成如下安排|"
    r"现就[^。\n]{0,40}?(?:解释|规定|批复|意见|通知|问题)如下)"
)
ENACTING_SENTENCE_RE = re.compile(
    r"(?:根据|依据|依照|按照)(?P<laws>[^。\n]*?《[^《》\n]+》[^。\n]*?)" + _ENACTING_VERBS_PATTERN
)
_ENACTING_CLAUSE_GENERIC_RE = re.compile(
    r"(?:根据|依据|依照|按照)(?P<clause>[^。\n]+?)" + _ENACTING_VERBS_PATTERN
)
_SAME_SENTENCE_ABBR_RE = re.compile(
    r"《([^《》\n]+)》\s*[（(]\s*以下简称\s*《?([^）)》\s，。、；]{2,20})》?\s*[）)]"
)
_ENACTING_TAIL_CUT_RE = re.compile(r"(?:等(?:相关|有关)?法律|，\s*(?:结合|就|现就|现对|现决定对))")
BOOK_TITLE_RE = re.compile(r"《([^《》\n]+)》")
_APPENDIX_SEP_RE = re.compile(r"^附(?:录)?[：:]?$")
_HEADER_FILES = ("序言.md", "全文.md", "README.md")
# Catalog entries and repeal notices identify other documents.
_NON_HEADER_RE = re.compile(r"^(?:\|?\s*序号(?:\s*\||$)|已废止(?:[：:。]|\s|$)|Repealed\b)", re.IGNORECASE)
_PROSE_START_RE = re.compile(r"^(?:一、|二、|第[一二三四五六七八九十百0-9]+条|(?:根据|为了|为|经研究|答复如下|你院|各省|各高级))")
_BODY_SECTION_RE = re.compile(r"^(?:一、|二、|1\.|（一）|第[一二三四五六七八九十百0-9]+条)")
_SUFFIX_ARTICLE_RE = re.compile(r"-\d+\.md$")


def _to_iso_date(text: str) -> str:
    m = DATE_CN_RE.search(text)
    if not m:
        return ""
    year, month, day = int(m.group(1)), int(m.group(2)), int(m.group(3))
    if not (1 <= month <= 12 and 1 <= day <= 31):
        return ""
    return f"{year:04d}-{month:02d}-{day:02d}"


def _iso_to_int(iso_date: str) -> int:
    if not iso_date:
        return 0
    return int(iso_date.replace("-", ""))


def _after_info_lines(raw: str, *, stop_at_appendix: bool = False) -> list[tuple[int, str]]:
    """Return 1-based non-empty lines following frontmatter markers."""
    lines = raw.splitlines()
    start = 0
    for idx, ln in enumerate(lines):
        if "<!-- INFO END -->" in ln:
            start = idx + 1
            break
    if start == 0 and lines and lines[0].strip() == "---":
        for idx in range(1, len(lines)):
            if lines[idx].strip() == "---":
                start = idx + 1
                break
    out: list[tuple[int, str]] = []
    for idx in range(start, len(lines)):
        st = lines[idx].strip()
        if not st:
            continue
        if stop_at_appendix and _APPENDIX_SEP_RE.match(st):
            break
        out.append((idx + 1, st))
    return out


def expected_record_id(rel_path: str) -> str:
    """Stable deterministic 12-hex ID for one mirror JI directory."""
    return nba.stable_fault_id(f"ji-rec:{rel_path}")


def classify_carrier_form(title: str) -> str:
    """Classify the formal instrument carrier suffix from a JI directory title."""
    if title.endswith("解释") or "解释（" in title:
        return "解释"
    if title.endswith("规定") or "规定（" in title:
        return "规定"
    if title.endswith("规则"):
        return "规则"
    if title.endswith("批复"):
        return "批复"
    if title.endswith("决定"):
        return "决定"
    if title.endswith("通知"):
        return "通知"
    if title.endswith("意见"):
        return "意见"
    if title.endswith("解答"):
        return "解答"
    if title.endswith("函") or title.endswith("复函"):
        return "函"
    return "其他"


def classify_doc_series(doc_no: str) -> tuple[str, str]:
    """Return (doc_series, inferred_issuer_tier_or_joint) for an extracted own doc number."""
    if not doc_no:
        return "missing", ""
    if doc_no.startswith("法释"):
        return "fa_shi", "supremeCourt"
    if doc_no.startswith("高检发释字"):
        return "gao_jian_fa_shi_zi", "supremeProcuratorate"
    if doc_no.startswith("高检会") or "〔89〕高检会" in doc_no:
        return "historical_or_other_judicial", "joint"
    if doc_no.startswith("高检发") or ("高检" in doc_no and doc_no.startswith("〔")):
        return "historical_or_other_judicial", "supremeProcuratorate"
    if doc_no.startswith("法发") or re.match(r"^法（[^）]+）发", doc_no):
        return "fa_fa", "supremeCourt"
    if doc_no.startswith("法复") or re.match(r"^法（[^）]+）复", doc_no):
        return "fa_fu", "supremeCourt"
    if doc_no.startswith("法") or "民他" in doc_no or re.match(r"^〔\d{2,4}〕法", doc_no):
        return "historical_or_other_judicial", "supremeCourt"
    return "other_department_joint", "other"


def reconcile_status(snap: dict[str, Any]) -> tuple[str, str]:
    """Pure reconciled status classification aligned with `#1769`."""
    rel_path = snap["path"]
    st = snap["status"]
    override = jsa.KNOWN_REPEALED_OR_SUPERSEDED_JIS.get(rel_path) if st == "mirror_active" else None
    if st == "mirror_active" and override is None:
        return "live_active", ""
    if st in {"mirror_repealed", "repeal_notice"} or (override and override["status"] == "repealed"):
        return "repealed", override["authority"] if override else ""
    if st == "mirror_amended" or (override and override["status"] == "amended_or_superseded"):
        return "amended_or_superseded", override["authority"] if override else ""
    return "undetermined", ""


def compute_unverified(rec: dict[str, Any]) -> list[str]:
    """Pure fail-closed computation of unverified formal-authorization evidence dimensions."""
    unverified: list[str] = []
    if not rec["document_number"]:
        unverified.append("document_number")
    if not rec["passed_committee"]:
        unverified.append("committee_passage")
    if not rec["promulgated_date"]:
        unverified.append("promulgated_date")
    if not rec["effective_date"]:
        unverified.append("effective_date")
    unverified.extend(["official_gazette_publication", "filing_evidence", "issuer_text_and_facts"])
    return unverified


def compute_parent_citation_relation(
    rel_path: str,
    explicit_parent_laws: list[dict[str, Any]],
    path_cites: list[dict[str, Any]],
) -> tuple[str, int, int, int]:
    """Partition `#1729` citations into enacting-clause vs independent body citations."""
    enacting_locs = {
        (
            p["source_file"][len(rel_path) + 1 :] if p["source_file"].startswith(rel_path + "/") else p["source_file"],
            int(p["line"]),
        )
        for p in explicit_parent_laws
    }
    enacting_cites = [c for c in path_cites if (c["file"], c["line"]) in enacting_locs]
    body_cites = [c for c in path_cites if (c["file"], c["line"]) not in enacting_locs]

    explicit_ids = {p["national_law_id"] for p in explicit_parent_laws if p.get("national_law_id")}
    body_ids = {c["target"] for c in body_cites}
    if explicit_ids:
        if explicit_ids & body_ids:
            rel = "explicit_parent_and_body_cited"
        elif body_ids:
            rel = "explicit_parent_other_body_cited"
        else:
            rel = "explicit_parent_enacting_only"
    elif body_ids:
        rel = "body_cited_no_explicit_parent"
    else:
        rel = "no_national_law_citation"
    return rel, len(path_cites), len(body_cites), len(enacting_cites)


def compute_formal_anomalies(rec: dict[str, Any]) -> list[dict[str, Any]]:
    """Pure deterministic structural formal anomaly detector shared by write and offline check."""
    rel_path = rec["path"]
    anomalies: list[dict[str, Any]] = []
    if (
        not rec["is_joint_issuance"]
        and rec["document_number"]
        and rec["doc_number_issuer"] in {"supremeCourt", "supremeProcuratorate"}
        and rec["doc_number_issuer"] != rec["issuer_tier"]
    ):
        anomalies.append({
            "id": nba.stable_fault_id(f"ji-auth-issuer:{rel_path}:{rec['document_number']}"),
            "kind": "doc_number_issuer_mismatch",
            "severity": 2,
            "path": rel_path,
            "title": rec["title"],
            "detail": (
                f"目录归属机关 {rec['issuer_tier']} 与文号 {rec['document_number']} "
                f"推断机关 {rec['doc_number_issuer']} 不一致。"
            ),
        })
    passages = rec.get("committee_passages") or []
    if passages:
        for p in passages:
            pd = p.get("passed_date", "")
            if pd and rec["effective_date"] and rec["effective_date"] < pd:
                suffix = f":{p['organ']}" if len(passages) > 1 else ""
                anomalies.append({
                    "id": nba.stable_fault_id(f"ji-auth-eff-before-pass:{rel_path}{suffix}"),
                    "kind": "effective_before_passed",
                    "severity": 2,
                    "path": rel_path,
                    "title": rec["title"],
                    "detail": f"施行日期 {rec['effective_date']} 早于{p.get('committee_name', '')}通过日 {pd}。",
                })
    elif rec["passed_date"] and rec["effective_date"] and rec["effective_date"] < rec["passed_date"]:
        anomalies.append({
            "id": nba.stable_fault_id(f"ji-auth-eff-before-pass:{rel_path}"),
            "kind": "effective_before_passed",
            "severity": 2,
            "path": rel_path,
            "title": rec["title"],
            "detail": f"施行日期 {rec['effective_date']} 早于会议通过日 {rec['passed_date']}。",
        })
    if rec["promulgated_date"] and rec["effective_date"] and rec["effective_date"] < rec["promulgated_date"]:
        anomalies.append({
            "id": nba.stable_fault_id(f"ji-auth-eff-before-prom:{rel_path}"),
            "kind": "effective_before_promulgated",
            "severity": 2,
            "path": rel_path,
            "title": rec["title"],
            "detail": f"施行日期 {rec['effective_date']} 早于公布日期 {rec['promulgated_date']}。",
        })
    if rec["effective_date"] and rec["effective_date"] > AS_OF_DATE:
        anomalies.append({
            "id": nba.stable_fault_id(f"ji-auth-future-eff:{rel_path}"),
            "kind": "effective_after_as_of",
            "severity": 1,
            "path": rel_path,
            "title": rec["title"],
            "detail": f"施行日期 {rec['effective_date']} 晚于基准日 {AS_OF_DATE}。",
        })
    return anomalies


def _github_url(rel_file: str, line_no: int | None = None) -> str:
    url = f"https://github.com/lexifina/china-law/blob/{PINNED_COMMIT}/{quote(rel_file, safe='/')}"
    if line_no is not None:
        return f"{url}#L{line_no}"
    return url


def _prov(rel_file: str, line_no: int, text: str) -> dict[str, Any]:
    return {"file": rel_file, "line": line_no, "quote": text[:PROVENANCE_QUOTE_MAX]}


def _extract_promulgated_date_from_line(clean: str, *, is_header: bool, self_title: str) -> str:
    """Strictly extract self-promulgation date; reject repeal/other-document/prose dates."""
    if not clean or _OTHER_DOC_DATE_MARKER_RE.search(clean):
        return ""
    im = PROM_IMPRINT_RE.match(clean)
    if im:
        return _to_iso_date(im.group("d"))
    if is_header:
        lm = PROM_LINE_RE.match(clean)
        if lm:
            return _to_iso_date(lm.group("d"))
        sm = PROM_SELF_HEADER_RE.search(clean)
        if sm:
            cited_titles = [bm.group(1).strip() for bm in BOOK_TITLE_RE.finditer(clean)]
            if all(t == self_title for t in cited_titles):
                return _to_iso_date(sm.group("d"))
    return ""


def _extract_committee_passages(clause: str) -> list[dict[str, str]]:
    """Extract per-organ committee passage metadata (handles dual-organ joint JIs cleanly)."""
    passages: list[dict[str, str]] = []
    for m in _COMM_PASSAGE_ITEM_RE.finditer(clause):
        iso_d = _to_iso_date(m.group("d"))
        if not iso_d:
            continue
        comm = m.group("comm")
        if "法院" in comm or "审判委员会" in comm:
            organ = "supremeCourt"
        elif "检察" in comm:
            organ = "supremeProcuratorate"
        else:
            organ = "other"
        passages.append({
            "organ": organ,
            "committee_name": comm,
            "committee_session": m.group("session") or "",
            "passed_date": iso_d,
        })
    return passages


def _strip_quoted_titles(text: str) -> str:
    """Iteratively remove `《...》` and `〈...〉` citations so quoted authors do not leak into self-issuer detection."""
    prev: str | None = None
    cur = text
    while prev != cur:
        prev = cur
        cur = re.sub(r"《[^《》]*》", "", cur)
        cur = re.sub(r"〈[^〈〉]*〉", "", cur)
    return cur


def detect_joint_issuers(
    title: str,
    header_entries: list[tuple[str, int, str]],
    doc_number_issuer: str,
    committee_passages: list[dict[str, str]],
) -> list[str]:
    """Detect genuine SPC+SPP joint issuance from issuer-position context, ignoring cited book titles."""
    stripped_title = _strip_quoted_titles(title)
    title_issuer_prefix = re.split(r"(?:关于|印发|发布|联合印发|公布)", stripped_title, maxsplit=1)[0]
    if "最高人民法院" in title_issuer_prefix and "最高人民检察院" in title_issuer_prefix:
        return ["最高人民法院", "最高人民检察院"]
    if doc_number_issuer == "joint":
        return ["最高人民法院", "最高人民检察院"]
    if {"supremeCourt", "supremeProcuratorate"}.issubset({p["organ"] for p in committee_passages}):
        return ["最高人民法院", "最高人民检察院"]

    for _, _, ln in header_entries[:4]:
        stripped_ln = _strip_quoted_titles(ln).strip()
        if not stripped_ln:
            continue
        if stripped_ln.endswith(("：", ":")) and "公告" not in stripped_ln:
            continue
        ln_prefix = re.split(r"(?:关于|印发|发布|联合印发|公布)", stripped_ln, maxsplit=1)[0]
        if "最高人民法院" in ln_prefix and "最高人民检察院" in ln_prefix:
            return ["最高人民法院", "最高人民检察院"]
    return []


def _select_final_committee_passage(passages: list[dict[str, str]]) -> dict[str, str]:
    """Select the canonical latest committee passage entry so top-level triplet stays coherent."""
    return max(enumerate(passages), key=lambda item: (item[1]["passed_date"], item[0]))[1]


def _extract_effective_date_from_quote(quote: str, source: str) -> str:
    """Deterministically re-extract effective date from a recorded provenance quote and source kind."""
    if source == "committee_clause":
        cm = COMM_PAT.search(quote)
        if not cm:
            return ""
        em = HEADER_EFF_PAT.search(cm.group("inner"))
        return _to_iso_date(em.group("d")) if em else ""
    if source == "announcement_clause":
        am = ANNOUNCE_EFF_PAT.search(quote)
        return _to_iso_date(am.group("d")) if am else ""
    if source == "last_article":
        m = CLOSING_EFF_PAT.search(quote) or ANNOUNCE_EFF_PAT.search(quote)
        if not m and "《" not in quote and "本" in quote:
            m = SIMPLE_SELF_EFF_PAT.search(quote)
        return _to_iso_date(m.group("d")) if m else ""
    if source == "closing_fulltext":
        m = CLOSING_EFF_PAT.search(quote)
        return _to_iso_date(m.group("d")) if m else ""
    return ""


def _extract_enacting_laws_from_sentence(seg: str) -> list[str]:
    """Extract enacting basis law titles from one enacting sentence (including same-sentence abbrs)."""
    titles: list[str] = []
    em = ENACTING_SENTENCE_RE.search(seg)
    if em:
        laws_span = em.group("laws")
        cut = _ENACTING_TAIL_CUT_RE.search(laws_span)
        if cut:
            laws_span = laws_span[: cut.start()]
        for bm in BOOK_TITLE_RE.finditer(laws_span):
            if re.search(r"简称\s*$", laws_span[: bm.start()]):
                continue
            titles.append(bm.group(1).strip())

    gm = _ENACTING_CLAUSE_GENERIC_RE.search(seg)
    if gm:
        abbr_map: list[tuple[str, str]] = []
        for am in _SAME_SENTENCE_ABBR_RE.finditer(seg[: gm.start()]):
            abbr_map.append((am.group(2).strip(), am.group(1).strip()))
        if abbr_map:
            clause = gm.group("clause")
            cut = _ENACTING_TAIL_CUT_RE.search(clause)
            if cut:
                clause = clause[: cut.start()]
            for abbr, full_title in abbr_map:
                if abbr in clause and full_title not in titles:
                    titles.append(full_title)
    return titles


def _own_header(rel_file: str, body: list[tuple[int, str]]) -> list[tuple[str, int, str]]:
    entries = []
    for lno, ln in body[:12]:
        clean = ln.lstrip("#").strip()
        if _NON_HEADER_RE.match(clean) or _PROSE_START_RE.match(clean) or ("收悉" in clean and "号" not in clean[:12]):
            break
        if len(clean) <= 140 or "通过" in clean or "公布" in clean or (clean.startswith("（") and "号" in clean):
            entries.append((rel_file, lno, clean))
    return entries


def extract_formal_elements(
    mirror: Path,
    rel_path: str,
    court: str,
    snap: dict[str, Any],
    national_aliases: dict[str, str],
) -> dict[str, Any]:
    """Deterministically extract formal authorization metadata and provenance from a mirror JI directory."""
    ji_dir = mirror / rel_path
    title = ji_dir.name
    issuer_tier = "supremeCourt" if court == "最高人民法院" else "supremeProcuratorate"
    carrier_form = classify_carrier_form(title)
    formal_carrier_recognized = carrier_form in FORMAL_CARRIERS

    header_entries: list[tuple[str, int, str]] = []
    fulltext_closing_entries: list[tuple[str, int, str]] = []
    enacting_candidates: list[tuple[str, int, str]] = []

    for fn in _HEADER_FILES:
        fp = ji_dir / fn
        if not fp.is_file():
            continue
        rel_file = fp.relative_to(mirror).as_posix()
        body = _after_info_lines(fp.read_text(encoding="utf-8"), stop_at_appendix=True)
        header_entries.extend(_own_header(rel_file, body))
        if fn == "全文.md":
            for lno, ln in body[-6:]:
                fulltext_closing_entries.append((rel_file, lno, ln.lstrip("#").strip()))

        # Enacting clauses strictly outside numbered body sections/answers
        if fn == "序言.md":
            for lno, ln in body:
                clean = ln.lstrip("#").strip()
                if _BODY_SECTION_RE.match(clean):
                    break
                enacting_candidates.append((rel_file, lno, clean))
        elif fn == "全文.md":
            for lno, ln in body[:12]:
                clean = ln.lstrip("#").strip()
                if _BODY_SECTION_RE.match(clean):
                    break
                enacting_candidates.append((rel_file, lno, clean))

    if (ji_dir / "第001条.md").is_file():
        fp1 = ji_dir / "第001条.md"
        rel1 = fp1.relative_to(mirror).as_posix()
        for lno, ln in _after_info_lines(fp1.read_text(encoding="utf-8"), stop_at_appendix=True)[:8]:
            enacting_candidates.append((rel1, lno, ln.lstrip("#").strip()))

    # 1. Own document number (strictly excluding cited lower-court requests / book quotes)
    doc_number = ""
    doc_source_file = ""
    doc_line_no: int | None = None
    for rel_file, lno, ln in header_entries:
        if ("请示" in ln or "《" in ln or "报告" in ln) and not re.match(r"^(?:\d{4}年|（|【)", ln):
            continue
        dm = DOCNO_PAT.search(ln)
        if dm:
            doc_number = re.sub(r"\s+", "", dm.group(0))
            doc_source_file = rel_file
            doc_line_no = lno
            break
    doc_series, doc_number_issuer = classify_doc_series(doc_number)

    # 2. Committee passage, announcement/header/last-article effective dates & promulgation date
    collapsed_header = "".join(ln for _, _, ln in header_entries)
    first_hdr = header_entries[0] if header_entries else ("", 0, "")
    passed_committee = False
    committee_name = ""
    committee_session = ""
    passed_date = ""
    committee_passages: list[dict[str, str]] = []
    passed_prov: dict[str, Any] | None = None
    committee_clause = ""
    eff_date = ""
    eff_source = ""
    eff_prov: dict[str, Any] | None = None

    cm = COMM_PAT.search(collapsed_header)
    if cm:
        passed_committee = True
        inner = cm.group("inner")
        committee_clause = f"（{inner}）"
        committee_passages = _extract_committee_passages(committee_clause)
        if committee_passages:
            final_passage = _select_final_committee_passage(committee_passages)
            committee_name = final_passage["committee_name"]
            committee_session = final_passage["committee_session"]
            passed_date = final_passage["passed_date"]
        else:
            committee_name = cm.group("comm")
            committee_session = cm.group("session") or ""
            passed_date = _to_iso_date(inner)
        if passed_date and header_entries:
            match_hdr = next(
                ((rf, lno, ln) for rf, lno, ln in header_entries if "通过" in ln or "审判委员会" in ln or "检察委员会" in ln),
                first_hdr,
            )
            passed_prov = _prov(match_hdr[0], match_hdr[1], committee_clause)
        em = HEADER_EFF_PAT.search(inner)
        if em:
            eff_date = _to_iso_date(em.group("d"))
            eff_source = "committee_clause"
            if eff_date and header_entries:
                match_hdr = next(((rf, lno, ln) for rf, lno, ln in header_entries if "施行" in ln or "实施" in ln), first_hdr)
                eff_prov = _prov(match_hdr[0], match_hdr[1], committee_clause)
    else:
        um = UNPAREN_COMM_PAT.search(collapsed_header)
        if um:
            passed_committee = True
            committee_clause = um.group(0)
            committee_passages = _extract_committee_passages(committee_clause)
            if committee_passages:
                final_passage = _select_final_committee_passage(committee_passages)
                committee_name = final_passage["committee_name"]
                committee_session = final_passage["committee_session"]
                passed_date = final_passage["passed_date"]
            else:
                committee_name = um.group("comm")
                committee_session = um.group("session") or ""
                passed_date = _to_iso_date(um.group("d"))
            if passed_date and header_entries:
                match_hdr = next(((rf, lno, ln) for rf, lno, ln in header_entries if "通过" in ln), first_hdr)
                passed_prov = _prov(match_hdr[0], match_hdr[1], committee_clause)

    # Check announcement lines (`现予公布，自...起施行`), even when 《self_title》 is cited on same line
    if not eff_date:
        for rel_file, lno, ln in header_entries[:8]:
            am = ANNOUNCE_EFF_PAT.search(ln)
            if am:
                eff_date = _to_iso_date(am.group("d"))
                eff_source = "announcement_clause"
                eff_prov = _prov(rel_file, lno, ln)
                break
        if not eff_date and collapsed_header:
            am = ANNOUNCE_EFF_PAT.search(collapsed_header)
            if am and header_entries:
                eff_date = _to_iso_date(am.group("d"))
                eff_source = "announcement_clause"
                match_hdr = next(((rf, lno, ln) for rf, lno, ln in header_entries if "公布" in ln), first_hdr)
                eff_prov = _prov(match_hdr[0], match_hdr[1], am.group(0))

    # Collect tail non-suffix article lines once for effective date & promulgation fallback
    tail_art_lines: list[tuple[str, int, str]] = []
    art_paths = [p for p in china_law_article_paths(ji_dir) if not _SUFFIX_ARTICLE_RE.search(p.name)]
    for ap in reversed(art_paths[-3:]):
        rel_ap = ap.relative_to(mirror).as_posix()
        for lno, ln in _after_info_lines(ap.read_text(encoding="utf-8"), stop_at_appendix=True):
            tail_art_lines.append((rel_ap, lno, ln.lstrip("#").strip()))

    if not eff_date:
        for rel_ap, lno, clean in tail_art_lines:
            m = CLOSING_EFF_PAT.search(clean) or ANNOUNCE_EFF_PAT.search(clean)
            if not m and "《" not in clean and "本" in clean:
                m = SIMPLE_SELF_EFF_PAT.search(clean)
            if m:
                eff_date = _to_iso_date(m.group("d"))
                eff_source = "last_article"
                eff_prov = _prov(rel_ap, lno, clean)
                break

    if not eff_date:
        for rel_file, lno, clean in reversed(fulltext_closing_entries):
            m = CLOSING_EFF_PAT.search(clean)
            if m:
                eff_date = _to_iso_date(m.group("d"))
                eff_source = "closing_fulltext"
                eff_prov = _prov(rel_file, lno, clean)
                break

    promulgated_date = ""
    prom_prov: dict[str, Any] | None = None
    for rel_file, lno, clean in header_entries[:8]:
        pd = _extract_promulgated_date_from_line(clean, is_header=True, self_title=title)
        if pd:
            promulgated_date = pd
            prom_prov = _prov(rel_file, lno, clean)
            break
    if not promulgated_date:
        for rel_ap, lno, clean in tail_art_lines:
            pd = _extract_promulgated_date_from_line(clean, is_header=False, self_title=title)
            if pd:
                promulgated_date = pd
                prom_prov = _prov(rel_ap, lno, clean)
                break

    # 4. Explicit enacting parent laws strictly from enacting clauses (with exact source provenance)
    explicit_parents: list[dict[str, Any]] = []
    seen_parent_ids: set[str] = set()
    for rel_file, lno, ptxt in enacting_candidates:
        for seg in re.split(r"(?<=[。；;\n])", ptxt):
            raw_names = _extract_enacting_laws_from_sentence(seg)
            if not raw_names:
                continue
            full_seg = seg.strip()
            for raw_name in raw_names:
                law_id = national_aliases.get(raw_name, "")
                key = law_id or raw_name
                if key not in seen_parent_ids:
                    seen_parent_ids.add(key)
                    explicit_parents.append({
                        "title_zh": raw_name,
                        "national_law_id": law_id,
                        "source_file": rel_file,
                        "line": lno,
                        "quote": full_seg,
                    })

    # Joint issuance detection after committee passages so dual-organ passage & stripped titles are both checked
    joint_issuers = detect_joint_issuers(title, header_entries, doc_number_issuer, committee_passages)
    is_joint = bool(joint_issuers)

    # Repealed entries may retain only a README. Never invent a first article.
    sources = (ji_dir / "序言.md", ji_dir / "全文.md", *art_paths[:1], ji_dir / "README.md")
    provenance_file = doc_source_file or next(
        (fp.relative_to(mirror).as_posix() for fp in sources if fp.is_file()), ""
    )
    if not provenance_file:
        raise ValueError(f"No document source file for {rel_path}")

    rec: dict[str, Any] = {
        "record_id": expected_record_id(rel_path),
        "path": rel_path,
        "court": court,
        "title": title,
        "issuer_tier": issuer_tier,
        "is_joint_issuance": is_joint,
        "joint_issuers": joint_issuers,
        "carrier_form": carrier_form,
        "formal_carrier_recognized": formal_carrier_recognized,
        "document_number": doc_number,
        "doc_series": doc_series,
        "doc_number_issuer": doc_number_issuer,
        "doc_provenance_url": _github_url(provenance_file, doc_line_no),
        "passed_committee": passed_committee,
        "committee_name": committee_name,
        "committee_session": committee_session,
        "passed_date": passed_date,
        "committee_passages": committee_passages,
        "passed_date_provenance": passed_prov,
        "committee_clause": committee_clause,
        "promulgated_date": promulgated_date,
        "promulgated_date_provenance": prom_prov,
        "effective_date": eff_date,
        "effective_date_source": eff_source,
        "effective_date_provenance": eff_prov,
        "mirror_status": snap["status"],
        "mirror_event_date": snap["event_date"],
        "mirror_label_date": snap["label_date"],
        "mirror_provenance_url": snap.get("provenance", ""),
        "explicit_parent_laws": explicit_parents,
        "kernel_finding": "pendingVerification",
    }
    # Preserve a witness when the header is the sole evidence of joint issuance.
    if is_joint and not detect_joint_issuers(title, [], doc_number_issuer, committee_passages):
        witness = next(
            entry for entry in header_entries[:4]
            if detect_joint_issuers(title, [entry], doc_number_issuer, committee_passages)
        )
        rec["joint_issuer_provenance"] = _prov(*witness)
    rec["unverified"] = compute_unverified(rec)
    return rec


def build_authority_crosswalk(
    records_by_title: dict[str, list[dict[str, Any]]],
    citations_by_path: dict[str, list[dict[str, Any]]],
    ae_report: dict[str, Any],
) -> dict[str, Any]:
    """Bridge `#455` (`scripts/authority_evidence.py`) curated 36-JI report with 727-dir mirror."""
    entries: list[dict[str, Any]] = []
    status_counter: collections.Counter[str] = collections.Counter()
    docno_overlap = 0
    docno_missing_in_mirror = 0

    for item in ae_report["interpretations"]:
        src = item["source"]
        title_zh = src["title_zh"]
        candidates = records_by_title.get(title_zh, [])
        mirror_match = candidates[0] if candidates else None
        if len(candidates) > 1:
            live_cands = [c for c in candidates if c["reconciled_status"] == "live_active"]
            mirror_match = live_cands[0] if live_cands else candidates[0]

        if mirror_match is None:
            status_counter["unmatched"] += 1
            entries.append({
                "curated_edition": src["edition"],
                "title_zh": title_zh,
                "curated_document_number": src.get("document_number") or "",
                "curated_effective_date": src["effective_date"],
                "ae_registration": item["registration"],
                "ae_parent": item["parent"],
                "ae_citation_count": len(item["citations"]),
                "ae_excluded_count": len(item["excluded"]),
                "ae_review": item["review"],
                "ae_review_reasons": item["review_reasons"],
                "ae_unverified": item["unverified"],
                "mirror_matched": False,
            })
            continue

        m_path = mirror_match["path"]
        status_counter["matched"] += 1
        curated_doc = src.get("document_number") or ""
        mirror_doc = mirror_match["document_number"]
        if mirror_doc:
            docno_overlap += 1
        elif curated_doc:
            docno_missing_in_mirror += 1

        entries.append({
            "curated_edition": src["edition"],
            "title_zh": title_zh,
            "curated_document_number": curated_doc,
            "curated_effective_date": src["effective_date"],
            "ae_registration": item["registration"],
            "ae_parent": item["parent"],
            "ae_citation_count": len(item["citations"]),
            "ae_excluded_count": len(item["excluded"]),
            "ae_review": item["review"],
            "ae_review_reasons": item["review_reasons"],
            "ae_unverified": item["unverified"],
            "mirror_matched": True,
            "mirror_path": m_path,
            "mirror_reconciled_status": mirror_match["reconciled_status"],
            "mirror_doc_number": mirror_doc,
            "mirror_effective_date": mirror_match["effective_date"],
            "mirror_committee_passed": mirror_match["passed_committee"],
            "mirror_jl_citations": len(citations_by_path.get(m_path, [])),
            "mirror_explicit_parents": mirror_match["explicit_parent_laws"],
            "mirror_kernel_finding": mirror_match["kernel_finding"],
        })

    return {
        "schema_version": 1,
        "curated_total": len(ae_report["interpretations"]),
        "mirror_matched_total": status_counter["matched"],
        "mirror_unmatched_total": status_counter["unmatched"],
        "docno_present_in_mirror": docno_overlap,
        "docno_stripped_in_mirror_present_in_curated": docno_missing_in_mirror,
        "entries": entries,
    }


def _no_duplicate_keys_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, val in pairs:
        if key in obj:
            raise ValueError(f"Duplicate JSON object key detected: {key!r}")
        obj[key] = val
    return obj


def _strict_json_loads(raw_text: str, *, label: str) -> Any:
    try:
        return json.loads(raw_text, object_pairs_hook=_no_duplicate_keys_hook)
    except ValueError as exc:
        raise ValueError(f"Strict JSON parse failed for {label}: {exc}") from exc


def verify_judicial_links_pins(*, summary_path: Path | None = None) -> tuple[dict[str, Any], list[dict[str, Any]], list[dict[str, Any]]]:
    """Load `#1729` judicial_links outputs and verify required pin entries and SHA-256 checksums."""
    pin_summary_path = summary_path or (jl.OUT / "summary.json")
    summary = _strict_json_loads(pin_summary_path.read_text(encoding="utf-8"), label=str(pin_summary_path))
    if type(summary) is not dict or summary.get("mirror") != PINNED_COMMIT:
        raise ValueError(f"judicial_links mirror mismatch: {summary.get('mirror') if isinstance(summary, dict) else summary!r}")
    sha_map = summary.get("sha256")
    if type(sha_map) is not dict:
        raise ValueError(f"judicial_links summary missing sha256 map: {pin_summary_path}")
    required_pins = {"sources.jsonl", "citations.jsonl"}
    missing_pins = sorted(required_pins - set(sha_map.keys()))
    if missing_pins:
        raise ValueError(f"judicial_links summary missing required SHA-256 entries: {missing_pins}")
    for fn, expected_sha in sha_map.items():
        if type(fn) is not str or type(expected_sha) is not str:
            raise ValueError(f"Invalid sha256 entry in {pin_summary_path}: {fn!r}")
        fp = (jl.OUT / fn) if (jl.OUT / fn).is_file() else (jl.REPORT if fn == jl.REPORT.name else jl.OUT / fn)
        actual_sha = sha256(fp.read_bytes()).hexdigest()
        if actual_sha != expected_sha:
            raise ValueError(f"judicial_links checksum mismatch for {fn}: {actual_sha} != {expected_sha}")
    sources = jl.read_rows(jl.SOURCES)
    citations = jl.read_rows(jl.CITATIONS)
    return summary, sources, citations


def _collect_tip_citations(
    sources_rows: list[dict[str, Any]],
    citations_rows: list[dict[str, Any]],
) -> dict[str, list[dict[str, Any]]]:
    citations_by_path: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for c in citations_rows:
        src_entry = sources_rows[c["source"]]
        if src_entry["tip"]:
            citations_by_path[src_entry["path"]].append(c)
    return citations_by_path


def _serialize_records_bytes(records: list[dict[str, Any]]) -> bytes:
    return ("".join(json.dumps(r, ensure_ascii=False, separators=(",", ":")) + "\n" for r in records)).encode("utf-8")


def _aggregate_summary_and_crosswalk(
    records: list[dict[str, Any]],
    citations_by_path: dict[str, list[dict[str, Any]]],
    *,
    historical_trees_excluded: int,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Aggregate summary counters, coverage denominators, and crosswalk deterministically."""
    reconciled_counts = {
        "live_active": 0,
        "repealed": 0,
        "amended_or_superseded": 0,
        "undetermined": 0,
    }
    court_counts: collections.Counter[str] = collections.Counter()
    live_carrier_counts: collections.Counter[str] = collections.Counter()
    live_doc_series_counts: collections.Counter[str] = collections.Counter()
    live_committee_counts: collections.Counter[str] = collections.Counter()
    live_parent_citation_counts: collections.Counter[str] = collections.Counter()
    live_date_cov: collections.Counter[str] = collections.Counter()
    eff_source_counts: collections.Counter[str] = collections.Counter()
    formal_anomalies: list[dict[str, Any]] = []
    records_by_title: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)

    for rec in records:
        court_counts[rec["court"]] += 1
        st = rec["reconciled_status"]
        if st not in reconciled_counts:
            raise ValueError(f"Unknown reconciled_status {st!r} for {rec['path']}")
        reconciled_counts[st] += 1
        if st == "live_active":
            formal_anomalies.extend(rec["formal_anomalies"])
            live_carrier_counts[rec["carrier_form"]] += 1
            live_doc_series_counts[rec["doc_series"]] += 1
            live_committee_counts["with_committee_passage" if rec["passed_committee"] else "without_committee_passage"] += 1
            live_parent_citation_counts[rec["parent_citation_relation"]] += 1
            if rec["passed_date"]:
                live_date_cov["with_passed_date"] += 1
                if len(rec.get("committee_passages") or []) >= 2:
                    live_date_cov["joint_with_dual_committee_dates"] += 1
            if rec["promulgated_date"]:
                live_date_cov["with_promulgated_date"] += 1
            if rec["effective_date"]:
                live_date_cov["with_effective_date"] += 1
                if rec["effective_date_source"]:
                    eff_source_counts[rec["effective_date_source"]] += 1
            if rec["passed_date"] and rec["effective_date"]:
                live_date_cov["comparable_passed_and_effective"] += 1
            if rec["promulgated_date"] and rec["effective_date"]:
                live_date_cov["comparable_promulgated_and_effective"] += 1
            if rec["document_number"] and not rec["is_joint_issuance"] and rec["doc_number_issuer"] in {"supremeCourt", "supremeProcuratorate"}:
                live_date_cov["comparable_docno_and_issuer"] += 1
        records_by_title[rec["title"]].append(rec)

    live_total = reconciled_counts["live_active"]
    if sum(live_carrier_counts.values()) != live_total:
        raise ValueError("Live carrier counts do not sum to live_active total")
    if sum(live_doc_series_counts.values()) != live_total:
        raise ValueError("Live doc_series counts do not sum to live_active total")
    if sum(live_committee_counts.values()) != live_total:
        raise ValueError("Live committee counts do not sum to live_active total")
    if sum(eff_source_counts.values()) != live_date_cov["with_effective_date"]:
        raise ValueError("Effective date source counts do not sum to with_effective_date")
    if sum(live_parent_citation_counts.values()) != live_total:
        raise ValueError("Parent citation relation counts do not sum to live_active total")

    ae_rep = ae.report(CorpusIndex())
    crosswalk = build_authority_crosswalk(records_by_title, citations_by_path, ae_rep)

    summary = {
        "as_of": AS_OF_DATE,
        "pinned_mirror_commit": PINNED_COMMIT,
        "records_sha256": sha256(_serialize_records_bytes(records)).hexdigest(),
        "mirror_directories_total": len(records),
        "historical_trees_excluded": historical_trees_excluded,
        "court_counts_total": dict(sorted(court_counts.items())),
        "reconciled_status_counts": reconciled_counts,
        "live_carrier_counts": {k: live_carrier_counts[k] for k in ALL_CARRIER_BUCKETS},
        "live_doc_series_counts": {k: live_doc_series_counts[k] for k in DOC_SERIES_ORDER},
        "live_committee_counts": {
            "with_committee_passage": live_committee_counts["with_committee_passage"],
            "without_committee_passage": live_committee_counts["without_committee_passage"],
        },
        "live_date_coverage": {
            "with_passed_date": live_date_cov["with_passed_date"],
            "joint_with_dual_committee_dates": live_date_cov["joint_with_dual_committee_dates"],
            "with_promulgated_date": live_date_cov["with_promulgated_date"],
            "with_effective_date": live_date_cov["with_effective_date"],
            "effective_by_source": {k: eff_source_counts[k] for k in EFF_SOURCE_ORDER},
            "comparable_passed_and_effective": live_date_cov["comparable_passed_and_effective"],
            "comparable_promulgated_and_effective": live_date_cov["comparable_promulgated_and_effective"],
            "comparable_docno_and_issuer": live_date_cov["comparable_docno_and_issuer"],
        },
        "live_parent_citation_counts": {k: live_parent_citation_counts[k] for k in PARENT_RELATION_ORDER},
        "live_formal_anomalies_count": len(formal_anomalies),
        "live_formal_anomalies": formal_anomalies,
        "all_mirror_kernel_finding": "pendingVerification",
        "crosswalk_curated_total": crosswalk["curated_total"],
        "crosswalk_mirror_matched_total": crosswalk["mirror_matched_total"],
        "crosswalk_docno_stripped_in_mirror": crosswalk["docno_stripped_in_mirror_present_in_curated"],
    }
    return summary, crosswalk


def audit_mirror_ji_authority(mirror: Path) -> tuple[list[dict[str, Any]], dict[str, Any], dict[str, Any]]:
    """Run deterministic formal authorization audit across all 727 JI directories in pinned mirror."""
    verify_pinned_mirror(mirror, scopes=("司法解释", "法律", "宪法", "决定"), commit=PINNED_COMMIT)
    _, sources_rows, citations_rows = verify_judicial_links_pins()
    national_aliases, _ = jl.laws()

    all_snapshots = list(jl.snapshots(mirror))
    tip_snapshots = [s for s in all_snapshots if s["tip"]]
    historical_snapshots = [s for s in all_snapshots if not s["tip"]]
    if len(tip_snapshots) != 727 or len(historical_snapshots) != 180:
        raise ValueError(
            f"Expected 727 tips / 180 historical snapshots, got {len(tip_snapshots)} / {len(historical_snapshots)}"
        )

    committed_tips = {r["path"]: r["tree"] for r in sources_rows if r["tip"]}
    live_tips = {s["path"]: s["tree"] for s in tip_snapshots}
    if committed_tips != live_tips:
        raise ValueError("Mirror tip directory trees diverged from results/judicial_links/sources.jsonl")

    citations_by_path = _collect_tip_citations(sources_rows, citations_rows)
    records: list[dict[str, Any]] = []

    for snap in sorted(tip_snapshots, key=lambda x: x["path"]):
        rel_path = snap["path"]
        court = rel_path.split("/")[1]
        reconciled_status, override_auth = reconcile_status(snap)

        rec = extract_formal_elements(mirror, rel_path, court, snap, national_aliases)
        rec["reconciled_status"] = reconciled_status
        rec["override_authority"] = override_auth

        path_cites = citations_by_path.get(rel_path, [])
        parent_rel, cite_count, body_cite_count, enacting_cite_count = compute_parent_citation_relation(
            rel_path, rec["explicit_parent_laws"], path_cites
        )
        rec["parent_citation_relation"] = parent_rel
        rec["mirror_citation_count"] = cite_count
        rec["body_citation_count"] = body_cite_count
        rec["enacting_citation_count"] = enacting_cite_count
        rec["formal_anomalies"] = compute_formal_anomalies(rec)
        records.append(rec)

    summary, crosswalk = _aggregate_summary_and_crosswalk(
        records, citations_by_path, historical_trees_excluded=len(historical_snapshots)
    )
    return records, summary, crosswalk


def _emit_chunked_list_and_theorem(
    lines: list[str],
    *,
    list_name: str,
    elem_type: str,
    rows: list[str],
    thm_name: str,
    thm_doc: str,
    pred_fn: str,
    chunk_size: int = 32,
) -> None:
    if len(rows) <= chunk_size:
        lines.append(f"def {list_name} : List {elem_type} := [")
        for idx, r in enumerate(rows):
            comma = "," if idx + 1 < len(rows) else ""
            lines.append(f"  {r}{comma}")
        lines.append("]")
        lines.append("")
        lines.extend([
            f"/-- {thm_doc} -/",
            f"theorem {thm_name} :",
            f"    {list_name}.all ({pred_fn}) = true := by decide",
            "",
        ])
        return

    chunks = [rows[i:i + chunk_size] for i in range(0, len(rows), chunk_size)]
    chunk_names: list[str] = []
    for c_idx, ch in enumerate(chunks):
        cname = f"{list_name}_chunk_{c_idx}"
        chunk_names.append(cname)
        lines.append(f"def {cname} : List {elem_type} := [")
        for idx, r in enumerate(ch):
            comma = "," if idx + 1 < len(ch) else ""
            lines.append(f"  {r}{comma}")
        lines.append("]")
        lines.append("")

    combined = chunk_names[-1]
    for cname in reversed(chunk_names[:-1]):
        combined = f"{cname} ++ ({combined})"
    lines.append(f"def {list_name} : List {elem_type} := {combined}")
    lines.append("")
    lines.extend([
        f"/-- {thm_doc} -/",
        f"theorem {thm_name} :",
        f"    {list_name}.all ({pred_fn}) = true := by",
        f"  unfold {list_name}",
    ])
    for idx, cname in enumerate(chunk_names):
        lines.append(f"  have h{idx} : ({cname}).all ({pred_fn}) = true := by decide")
    proof = f"h{len(chunk_names) - 1}"
    for idx in range(len(chunk_names) - 2, -1, -1):
        proof = f"list_all_append h{idx} ({proof})"
    lines.append(f"  exact {proof}")
    lines.append("")


def _lean_issuer_expr(issuer_tier: str) -> str:
    return ".organization supremeProcuratorateOrgId" if issuer_tier == "supremeProcuratorate" else ".organization supremeCourtOrgId"


def _lean_matter_expr(issuer_tier: str) -> str:
    return ".procuratorateApplication" if issuer_tier == "supremeProcuratorate" else ".trialApplication"


def _lean_opt_issuer_expr(doc_issuer: str, is_joint: bool) -> str:
    if doc_issuer == "supremeProcuratorate":
        return "some supremeProcuratorateOrgId"
    if doc_issuer == "supremeCourt" or (is_joint and doc_issuer == "joint"):
        return "some supremeCourtOrgId"
    return "none"


def generate_lean_certificate(
    records: list[dict[str, Any]],
    summary: dict[str, Any],
    *,
    chunk_size: int = 32,
) -> str:
    """Emit zero-sorry Lean 4 kernel certificate verifying all 576 live JIs via `InterpretiveAuthority.authorize`."""
    courts = summary["court_counts_total"]
    spc = int(courts["最高人民法院"])
    spp = int(courts["最高人民检察院"])
    total = int(summary["mirror_directories_total"])
    st = summary["reconciled_status_counts"]
    car = summary["live_carrier_counts"]
    ds = summary["live_doc_series_counts"]
    cm = summary["live_committee_counts"]
    anomalies = summary.get("live_formal_anomalies", [])
    live_records = [r for r in records if r["reconciled_status"] == "live_active"]

    lines = [
        "import CnLaw.Kernel.InterpretiveAuthority",
        "import CnLaw.Semantics.Constitutional.Legislation.InterpretiveCompetence",
        "",
        "/-!",
        "# CnLaw.Generated.JudicialInterpAuthority — 727 件两高司法解释形式授权三值核验内核证书",
        "",
        f"镜像锚点：`lexifina/china-law@{PINNED_COMMIT}` · 基准日：`{AS_OF_DATE}`",
        f"全量对账 {total} 目录（最高法 {spc} + 最高检 {spp}，另排除 {summary['historical_trees_excluded']} 个历史非末端树；沿用 `#1769` 冻结覆盖表的镜像筛选待核集合 {st['live_active']} 件，非官本全量现行有效证明）。",
        f"将 {st['live_active']} 件镜像筛选待核记录逐件编码为 `MirrorEvidenceInput` 并通过 `toAuthorization` 映射至",
        "`CnLaw.InterpretiveAuthority.authorize`，以内核证明全部缺少官本/备案证据的镜像条目均为",
        "`.pendingVerification`（且 `effectOf = .none`、`bindingForConclusion = false`），同时证明",
        "通用定理与 8 项验收/驳回算例。",
        "请勿手工修改；重生成运行 `python scripts/ji_authority_audit.py --mirror <path> --write`。",
        "-/",
        "",
        f"namespace {LEAN_MODULE}",
        "",
        "open CnLaw.Interpretation",
        "open CnLaw.InterpretiveAuthority",
        "open CnLaw.Organization",
        "open CnLaw.Semantics.OrganizationAuthority",
        "open CnLaw.Semantics.Constitutional.Legislation.InterpretiveCompetence",
        "",
        f"def asOfDay : Nat := {AS_OF_INT}",
        f"def mirrorDirectoriesTotal : Nat := {total}",
        f"def spcDirectoriesCount : Nat := {spc}",
        f"def sppDirectoriesCount : Nat := {spp}",
        f"def liveActiveCount : Nat := {st['live_active']}",
        f"def repealedCount : Nat := {st['repealed']}",
        f"def amendedOrSupersededCount : Nat := {st['amended_or_superseded']}",
        f"def undeterminedCount : Nat := {st['undetermined']}",
        "",
        f"def liveCarrierExplainCount : Nat := {car['解释']}",
        f"def liveCarrierRuleCount : Nat := {car['规定']}",
        f"def liveCarrierRegCount : Nat := {car['规则']}",
        f"def liveCarrierReplyCount : Nat := {car['批复']}",
        f"def liveCarrierDecisionCount : Nat := {car['决定']}",
        f"def liveCarrierNoticeCount : Nat := {car['通知']}",
        f"def liveCarrierOpinionCount : Nat := {car['意见']}",
        f"def liveCarrierAnswerCount : Nat := {car['解答']}",
        f"def liveCarrierLetterCount : Nat := {car['函']}",
        f"def liveCarrierOtherCount : Nat := {car['其他']}",
        "",
        f"def liveDocFaShiCount : Nat := {ds['fa_shi']}",
        f"def liveDocSppShiCount : Nat := {ds['gao_jian_fa_shi_zi']}",
        f"def liveDocFaFaCount : Nat := {ds['fa_fa']}",
        f"def liveDocFaFuCount : Nat := {ds['fa_fu']}",
        f"def liveDocHistJudicialCount : Nat := {ds['historical_or_other_judicial']}",
        f"def liveDocOtherJointCount : Nat := {ds['other_department_joint']}",
        f"def liveDocMissingCount : Nat := {ds['missing']}",
        "",
        f"def liveWithCommitteeCount : Nat := {cm['with_committee_passage']}",
        f"def liveWithoutCommitteeCount : Nat := {cm['without_committee_passage']}",
        "",
        "structure FormalAnomalyWitness where",
        "  faultId : String",
        "  kind : String",
        "  relPath : String",
        "  severityCode : Nat",
        "  deriving DecidableEq, Repr",
        "",
        "structure MirrorEvidenceInput where",
        "  recordId : String",
        "  issuer : IssuerRef",
        "  matter : InterpretiveMatter",
        "  formalCarrier : Bool",
        "  hasDocNumber : Bool",
        "  docNumber : String",
        "  docIssuer : Option OrgId",
        "  passedCommittee : Bool",
        "  publishedOn : Nat",
        "  effectiveOn : Nat",
        "  officialGazetteVerified : Bool",
        "  filingEvidenceKnown : Bool",
        "  textAndFactsVerified : Bool",
        "  deriving DecidableEq, Repr",
        "",
        "def MirrorEvidenceInput.toAuthorization (m : MirrorEvidenceInput) : InterpretiveAuthorization :=",
        "  { basis := {",
        "      kind := if m.formalCarrier then .judicialInterpretation else .adminNormative",
        "      sourceTitle := m.recordId",
        "      documentNumber := m.docNumber",
        "      effectiveDate := if m.effectiveOn == 0 then none else some m.effectiveOn",
        "    }",
        "    issuer := m.issuer",
        "    matter := m.matter",
        "    procedure := {",
        "      passedJudicialCommittee := m.passedCommittee",
        "      publishedAsOfficialGazette := m.officialGazetteVerified",
        "      documentNumber := m.docNumber",
        "      documentNumberIssuer := m.docIssuer",
        "      numberMatchesForm := m.hasDocNumber",
        "      formIsRecognized := m.formalCarrier",
        "    }",
        "    publication := {",
        "      publishedOn := m.publishedOn",
        "      effectiveOn := m.effectiveOn",
        "      filingDeadlineOn := m.publishedOn",
        "      evidenceKnownOn := if m.filingEvidenceKnown then some m.publishedOn else none",
        "    }",
        "    issuerVerified := .established",
        "    textVerified := if m.textAndFactsVerified then .established else .undetermined",
        "    factsVerified := if m.textAndFactsVerified then .established else .undetermined }",
        "",
        "private theorem list_all_append {α : Type} {p : α → Bool} {xs ys : List α}",
        "    (hx : xs.all p = true) (hy : ys.all p = true) :",
        "    (xs ++ ys).all p = true := by",
        "  simp [List.all_append, hx, hy]",
        "",
        "/-- Court directory partition sums to 727 mirror tip directories. -/",
        "theorem court_partition_sound :",
        "    spcDirectoriesCount + sppDirectoriesCount = mirrorDirectoriesTotal := by decide",
        "",
        "/-- Reconciled four-state status partition sums to 727 directories. -/",
        "theorem reconciled_status_partition_sound :",
        "    liveActiveCount + repealedCount + amendedOrSupersededCount + undeterminedCount = mirrorDirectoriesTotal := by decide",
        "",
        "/-- Live-active carrier form partition sums to all 576 active JIs. -/",
        "theorem live_carrier_partition_sound :",
        "    liveCarrierExplainCount + liveCarrierRuleCount + liveCarrierRegCount + liveCarrierReplyCount +",
        "    liveCarrierDecisionCount + liveCarrierNoticeCount + liveCarrierOpinionCount + liveCarrierAnswerCount +",
        "    liveCarrierLetterCount + liveCarrierOtherCount = liveActiveCount := by decide",
        "",
        "/-- Live-active document number series partition sums to 576 active JIs. -/",
        "theorem live_doc_series_partition_sound :",
        "    liveDocFaShiCount + liveDocSppShiCount + liveDocFaFaCount + liveDocFaFuCount +",
        "    liveDocHistJudicialCount + liveDocOtherJointCount + liveDocMissingCount = liveActiveCount := by decide",
        "",
        "/-- Live-active committee passage extraction partition sums to 576 active JIs. -/",
        "theorem live_committee_partition_sound :",
        "    liveWithCommitteeCount + liveWithoutCommitteeCount = liveActiveCount := by decide",
        "",
        "/-- Any mirror record lacking verified official text/facts fails closed to `.pendingVerification` with zero binding effect. -/",
        "theorem mirror_unverified_always_pending (policy : CompetencePolicy) (m : MirrorEvidenceInput) (day : Nat)",
        "    (h : m.textAndFactsVerified = false) :",
        "    authorize policy m.toAuthorization day = .pendingVerification ∧",
        "    effectOf m.toAuthorization (authorize policy m.toAuthorization day) = .none ∧",
        "    bindingForConclusion policy m.toAuthorization day = false := by",
        "  simp [MirrorEvidenceInput.toAuthorization, authorize, evidenceComplete, effectOf, bindingForConclusion, h]",
        "",
    ]

    anomaly_rows = [
        f"⟨{nba.lean_str(a['id'])}, {nba.lean_str(a['kind'])}, {nba.lean_str(a['path'])}, {int(a['severity'])}⟩"
        for a in anomalies
    ]
    _emit_chunked_list_and_theorem(
        lines,
        list_name="formalAnomalyWitnesses",
        elem_type="FormalAnomalyWitness",
        rows=anomaly_rows,
        thm_name="all_formal_anomalies_well_formed",
        thm_doc="Structural invariant guard: every anomaly emitted by Python carries severity >= 1 (vacuous on 0 items).",
        pred_fn="fun w => w.severityCode >= 1",
        chunk_size=chunk_size,
    )

    mirror_rows = []
    for r in live_records:
        iss = _lean_issuer_expr(r["issuer_tier"])
        mat = _lean_matter_expr(r["issuer_tier"])
        formal_b = "true" if r["formal_carrier_recognized"] else "false"
        has_doc = "true" if r["document_number"] else "false"
        doc_iss = _lean_opt_issuer_expr(r["doc_number_issuer"], r["is_joint_issuance"])
        comm_b = "true" if r["passed_committee"] else "false"
        pub_int = _iso_to_int(r["promulgated_date"])
        eff_int = _iso_to_int(r["effective_date"])
        mirror_rows.append(
            f"⟨{nba.lean_str(r['record_id'])}, {iss}, {mat}, {formal_b}, {has_doc}, "
            f"{nba.lean_str(r['document_number'])}, {doc_iss}, {comm_b}, {pub_int}, {eff_int}, "
            f"false, false, false⟩"
        )

    _emit_chunked_list_and_theorem(
        lines,
        list_name="liveMirrorEvidenceInputs",
        elem_type="MirrorEvidenceInput",
        rows=mirror_rows,
        thm_name="all_live_mirror_jis_kernel_pending",
        thm_doc="Every one of the 576 mirror-filtered candidate JIs (frozen #1769 baseline; not an official in-force claim) executes `authorize` to `.pendingVerification` with `.none` binding.",
        pred_fn=(
            "fun m => decide (authorize competence m.toAuthorization asOfDay = .pendingVerification) "
            "&& decide (effectOf m.toAuthorization (authorize competence m.toAuthorization asOfDay) = .none) "
            "&& !bindingForConclusion competence m.toAuthorization asOfDay"
        ),
        chunk_size=chunk_size,
    )

    if len(mirror_rows) <= chunk_size:
        lines.extend([
            "/-- All mirror-filtered candidate JIs (frozen #1769 baseline; not an official in-force claim) are represented 1-to-1 in `liveMirrorEvidenceInputs`. -/",
            "theorem live_mirror_count_matches :",
            "    liveMirrorEvidenceInputs.length = liveActiveCount := by decide",
            "",
        ])
    else:
        mirror_chunks = [mirror_rows[i:i + chunk_size] for i in range(0, len(mirror_rows), chunk_size)]
        lines.extend([
            "/-- All 576 mirror-filtered candidate JIs (frozen #1769 baseline; not an official in-force claim) are represented 1-to-1 in `liveMirrorEvidenceInputs`. -/",
            "theorem live_mirror_count_matches :",
            "    liveMirrorEvidenceInputs.length = liveActiveCount := by",
            "  unfold liveMirrorEvidenceInputs liveActiveCount",
        ])
        c_refs = []
        for idx, ch in enumerate(mirror_chunks):
            lines.append(f"  have c{idx} : liveMirrorEvidenceInputs_chunk_{idx}.length = {len(ch)} := by decide")
            c_refs.append(f"c{idx}")
        lines.append(f"  simp [List.length_append, {', '.join(c_refs)}]")
        lines.append("")

    lines.extend([
        "/-! ## 《人民法院在线诉讼规则》与三值形式授权核验算例（#454 阶段 3 验收） -/",
        "",
        "-- 镜像 `序言.md` 载明：2021年5月18日最高人民法院审判委员会第1838次会议通过，自2021年8月1日起施行；",
        "-- 官方公告（https://www.court.gov.cn/zixun/xiangqing/309551.html）补充发文字号 `法释〔2021〕12号`、公布日 `2021-06-16`；",
        "-- `evidenceKnownOn := some 20210710` 为受控按期备案夹具日期，用以分离 `.authorized` 与 `.authorizedPendingFiling`。",
        "private def onlineLitigationBasis : AuthorityBasis :=",
        '  { kind := .judicialInterpretation, sourceTitle := "人民法院在线诉讼规则"',
        '    documentNumber := "法释〔2021〕12号", effectiveDate := some 20210801 }',
        "",
        "private def onlineLitigationProc : ProcedureMarks :=",
        "  { passedJudicialCommittee := true, publishedAsOfficialGazette := true",
        '    documentNumber := "法释〔2021〕12号", documentNumberIssuer := some supremeCourtOrgId,',
        "    numberMatchesForm := true, formIsRecognized := true }",
        "",
        "private def onlineLitigationWithFiling : InterpretiveAuthorization :=",
        "  { basis := onlineLitigationBasis, issuer := .organization supremeCourtOrgId, matter := .trialApplication",
        "    procedure := onlineLitigationProc",
        "    publication := { publishedOn := 20210616, effectiveOn := 20210801, filingDeadlineOn := 20210716, evidenceKnownOn := some 20210710 }",
        "    issuerVerified := .established, textVerified := .established, factsVerified := .established }",
        "",
        "private def onlineLitigationNoFiling : InterpretiveAuthorization :=",
        "  { onlineLitigationWithFiling with",
        "      publication := { publishedOn := 20210616, effectiveOn := 20210801, filingDeadlineOn := 20210716, evidenceKnownOn := none } }",
        "",
        "private def onlineLitigationMirrorUnverified : InterpretiveAuthorization :=",
        "  { onlineLitigationWithFiling with",
        "      issuerVerified := .established, textVerified := .undetermined, factsVerified := .undetermined }",
        "",
        "/-- Before 2021-08-01 effective date, `authorize` rejects with `.beforeEffective`. -/",
        "theorem online_litigation_before_effective :",
        "    authorize competence onlineLitigationWithFiling 20210731 = .unauthorized .beforeEffective ∧",
        "    effectOf onlineLitigationWithFiling (authorize competence onlineLitigationWithFiling 20210731) = .none := by decide",
        "",
        "/-- On 2021-08-01 with timely filing evidence, `authorize` yields `.authorized` and `.binding`. -/",
        "theorem online_litigation_authorized_with_filing :",
        "    authorize competence onlineLitigationWithFiling 20210801 = .authorized ∧",
        "    effectOf onlineLitigationWithFiling (authorize competence onlineLitigationWithFiling 20210801) = .binding := by decide",
        "",
        "/-- On 2021-08-01 without filing record, `authorize` yields `.authorizedPendingFiling`. -/",
        "theorem online_litigation_authorized_pending_filing :",
        "    authorize competence onlineLitigationNoFiling 20210801 = .authorizedPendingFiling ∧",
        "    bindingForConclusion competence onlineLitigationNoFiling 20210801 = true := by decide",
        "",
        "/-- Mirror-only text lacking official verification fails closed to `.pendingVerification` with `.none` binding. -/",
        "theorem online_litigation_pending_verification :",
        "    authorize competence onlineLitigationMirrorUnverified 20210801 = .pendingVerification ∧",
        "    effectOf onlineLitigationMirrorUnverified (authorize competence onlineLitigationMirrorUnverified 20210801) = .none ∧",
        "    bindingForConclusion competence onlineLitigationMirrorUnverified 20210801 = false := by decide",
        "",
        "-- 镜像 `全文.md` 载明 `高检发释字〔2009〕1号`、发布落款 `2009-01-07`（Git `event_date: 2009-01-15`）；",
        "-- 审委会/公报核验字段为受控已核验输入假设，因无备案日期故得出 `.authorizedPendingFiling`。",
        "private def sppSampleAuth : InterpretiveAuthorization :=",
        '  { basis := { kind := .judicialInterpretation, sourceTitle := "最高人民检察院关于公证员出具公证书有重大失实行为如何适用法律问题的批复"',
        '               documentNumber := "高检发释字〔2009〕1号", effectiveDate := some 20090115 }',
        "    issuer := .organization supremeProcuratorateOrgId, matter := .procuratorateApplication",
        "    procedure := { passedJudicialCommittee := true, publishedAsOfficialGazette := true",
        '                   documentNumber := "高检发释字〔2009〕1号", documentNumberIssuer := some supremeProcuratorateOrgId',
        "                   numberMatchesForm := true, formIsRecognized := true }",
        "    publication := { publishedOn := 20090107, effectiveOn := 20090115, filingDeadlineOn := 20090206, evidenceKnownOn := none }",
        "    issuerVerified := .established, textVerified := .established, factsVerified := .established }",
        "",
        "/-- SPP judicial interpretation (`高检发释字`) satisfies `procuratorateApplication` authorization rules. -/",
        "theorem spp_valid_authorization :",
        "    authorize competence sppSampleAuth 20261212 = .authorizedPendingFiling ∧",
        "    effectOf sppSampleAuth (authorize competence sppSampleAuth 20261212) = .binding := by decide",
        "",
        "private def wrongCarrierAuth : InterpretiveAuthorization :=",
        "  { onlineLitigationWithFiling with basis := { onlineLitigationBasis with kind := .counterfactualOrDraft } }",
        "",
        "/-- Non-formal draft/counterfactual carrier is deterministically rejected with `.carrierMismatch`. -/",
        "theorem carrier_mismatch_rejected :",
        "    authorize competence wrongCarrierAuth 20210801 = .unauthorized .carrierMismatch ∧",
        "    effectOf wrongCarrierAuth (authorize competence wrongCarrierAuth 20210801) = .none := by decide",
        "",
        "private def wrongDocIssuerAuth : InterpretiveAuthorization :=",
        '  { onlineLitigationWithFiling with procedure := { onlineLitigationProc with documentNumber := "高检发释字〔2021〕1号", documentNumberIssuer := some supremeProcuratorateOrgId } }',
        "",
        "/-- Cross-organ document number mismatch fails deterministically with `.documentNumberMismatch`. -/",
        "theorem doc_number_issuer_mismatch_rejected :",
        "    authorize competence wrongDocIssuerAuth 20210801 = .unauthorized .documentNumberMismatch ∧",
        "    effectOf wrongDocIssuerAuth (authorize competence wrongDocIssuerAuth 20210801) = .none := by decide",
        "",
        "private def repealedJiAuth : InterpretiveAuthorization :=",
        "  { onlineLitigationWithFiling with basis := { onlineLitigationBasis with endDate := some 20250101 } }",
        "",
        "/-- Repealed judicial interpretation queried on/after repeal date yields `.expiredOrRepealed` with `.none`. -/",
        "theorem repealed_ji_rejected :",
        "    authorize competence repealedJiAuth 20250101 = .unauthorized .expiredOrRepealed ∧",
        "    effectOf repealedJiAuth (authorize competence repealedJiAuth 20250101) = .none := by decide",
        "",
        f"end {LEAN_MODULE}",
        "",
    ])
    return "\n".join(lines)


def render_audit_report(summary: dict[str, Any], crosswalk: dict[str, Any]) -> str:
    """Render deterministic Markdown audit report accurately separating Python checks vs Lean proofs."""
    st = summary["reconciled_status_counts"]
    courts = summary["court_counts_total"]
    car = summary["live_carrier_counts"]
    ds = summary["live_doc_series_counts"]
    cm = summary["live_committee_counts"]
    dc = summary["live_date_coverage"]
    eb = dc["effective_by_source"]
    pc = summary["live_parent_citation_counts"]
    anomalies = summary.get("live_formal_anomalies", [])

    lines = [
        "# 两高司法解释形式授权三值核验与 `authority_evidence` 镜像衔接报告（阶段三）",
        "",
        f"> **基准日**：`{AS_OF_DATE}` · **固定语料锚点**：`lexifina/china-law@{PINNED_COMMIT[:10]}` · **方法论**：Python 确定性抽取/比对 + `CnLaw.InterpretiveAuthority` 逐件内核证成（严格区分抽取层与证明层边界）",
        "> 本文件由 `scripts/ji_authority_audit.py` 自动生成，严禁手改。",
        "",
        "## 一、全局对账、日期覆盖与形式要素总览",
        "",
        "| 核验维度 | 实测数值 | 口径与分母说明 |",
        "| --- | ---: | --- |",
        f"| 镜像 `司法解释/` 末端目录 | **{summary['mirror_directories_total']} 件** | 最高法 **{courts['最高人民法院']}** + 最高检 **{courts['最高人民检察院']}**（已复用 `#1729` 排除 **{summary['historical_trees_excluded']}** 个历史树） |",
        f"| 对账四态分类（沿用 `#1769` 冻结覆盖表） | 镜像筛选待核 **{st['live_active']} 件**（`live_active`） | 已废止 {st['repealed']} 件、修正替代 {st['amended_or_superseded']} 件、待核 {st['undetermined']} 件；系固定镜像 `Status: 有效` 扣除 `#1769` 7 项覆盖表所得镜像筛选集合，**非官本全量现行有效集合** |",
        f"| 镜像筛选集合正式体裁分布 | **{sum(car[c] for c in FORMAL_CARRIERS)} / {st['live_active']} 件** | 解释 {car['解释']}、规定 {car['规定']}、规则 {car['规则']}、批复 {car['批复']}、决定 {car['决定']}；其余通知/意见/解答/函/其他共 {st['live_active'] - sum(car[c] for c in FORMAL_CARRIERS)} 件 |",
        f"| 镜像显式提取发文字号 | **{st['live_active'] - ds['missing']} / {st['live_active']} 件** | `法释` {ds['fa_shi']}、`高检发释字` {ds['gao_jian_fa_shi_zi']}、`法发` {ds['fa_fa']}、`法复` {ds['fa_fu']}、历史/其他司法字号 {ds['historical_or_other_judicial']}、跨部门联合 {ds['other_department_joint']}（镜像缺字号 **{ds['missing']} 件**） |",
        f"| 审委会/检委会通过条款与通过日 | **{cm['with_committee_passage']} / {st['live_active']} 件** | 头注保留通过日 **{dc['with_passed_date']} 件**（含 **{dc['joint_with_dual_committee_dates']} 件**两高联合制定均独立保留双机关通过日；其余 {cm['without_committee_passage']} 件上游未保留头注） |",
        f"| 镜像显式提取公布 / 发布日 | **{dc['with_promulgated_date']} / {st['live_active']} 件** | 来自头注日期行或公布/印发落款；缺失 **{st['live_active'] - dc['with_promulgated_date']} 件**单独记入 `unverified` |",
        f"| 镜像显式提取施行日（含独立末条） | **{dc['with_effective_date']} / {st['live_active']} 件** | 末条附则 **{eb['last_article']}** + 公告句 **{eb['announcement_clause']}** + 委员会括号 **{eb['committee_clause']}** + 全文末尾 **{eb['closing_fulltext']}**；缺失 **{st['live_active'] - dc['with_effective_date']} 件**单独记入 `unverified` |",
        f"| Python 可比较样本量与异常检出 | **{len(anomalies)} 处** | 非联合字号机关可比 **{dc['comparable_docno_and_issuer']}** 件；通过日↔施行日可比 **{dc['comparable_passed_and_effective']}** 件（含 **{dc['joint_with_dual_committee_dates']}** 件联合司法解释分机关逐一比对）；公布日↔施行日可比 **{dc['comparable_promulgated_and_effective']}** 件 |",
        f"| Lean 内核逐件三值授权证成 | **{st['live_active']} / {st['live_active']} 件** `.pendingVerification` | 镜像筛选 {st['live_active']} 件逐件映射为 `MirrorEvidenceInput` 并经 `authorize` 证成 `.pendingVerification` 与 `.none` 拘束力（不证明集合现行有效） |",
        "",
        "### 冻结基线边界与已知官方废止项单列",
        "",
        "- 本阶段三专题 PR 冻结复用 `#1769`（`scripts/ji_static_audit.py`）状态覆盖表以遵守专题 PR 隔离边界（不修改 `#1769` 及 `CnLaw/Generated/JudicialInterpAudit.lean`），因此上述 **576 件**仅为镜像筛选待核集合，不得直接等同于官本现行有效集合。",
        "- **单列已知官方明文废止但仍留在冻结 576 件镜像筛选集合中的典型条目**：`eda1324300e6`（`最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件具体应用法律若干问题的解释（三）`，法释〔2020〕10号）与 `a1f065e3ab64`（`……解释（二）`，法释〔2007〕6号），均已由[《两高关于办理侵犯知识产权刑事案件适用法律若干问题的解释》（法释〔2025〕5号）](https://www.court.gov.cn/zixun/xiangqing/463291.html)第三十一条自 `2025-04-26` 起同时废止；同镜像中两院名称缺顿号的异写副本 `6f102c6897de` 已被标为 `mirror_repealed`（`repealed`），含顿号主目录仍留为 `mirror_active`；共享状态源全量核校与异写归一交由后续独立同步/阶段四统一处理。",
        "",
        "## 二、`authority_evidence.py`（`#455`）36 件精选库与镜像全量衔接",
        "",
        f"- `#455` 精选入库司法解释总计 **{crosswalk['curated_total']} 件**，在固定镜像 727 个末端目录中实现 **`{crosswalk['mirror_matched_total']} / {crosswalk['curated_total']}`（100.0%）** 标题精确匹配。",
        f"- 其中有 **{crosswalk['docno_stripped_in_mirror_present_in_curated']} 件** 在库内 `corpus/manifest.json` 已登记官方发文字号（如《企业破产法解释（二）》《民法典合同编通则解释》等），但上游 `lexifina/china-law` 镜像文本缺失该字号，直接证明必须保持精选官本核验与镜像待核隔离。",
        "",
        f"### 镜像筛选 {st['live_active']} 件制定依据语境抽取 ↔ `#1729` 独立正文全国法引用分布（排除制定依据所在文件/行自我匹配）",
        "",
        "| 关系类别 | 数量 |",
        "| --- | ---: |",
        f"| `explicit_parent_and_body_cited`（制定依据外，正文条款仍独立引用同部上位法） | **{pc.get('explicit_parent_and_body_cited', 0)}** |",
        f"| `explicit_parent_other_body_cited`（显式列出制定依据，正文仅独立引用其他全国法） | **{pc.get('explicit_parent_other_body_cited', 0)}** |",
        f"| `explicit_parent_enacting_only`（全国法仅在制定依据行提及，正文未再独立引用，如《人民法院在线诉讼规则》） | **{pc.get('explicit_parent_enacting_only', 0)}** |",
        f"| `body_cited_no_explicit_parent`（未抽出首段/第一条制定依据，正文存在普通全国法引用） | **{pc.get('body_cited_no_explicit_parent', 0)}** |",
        f"| `no_national_law_citation`（全篇未见 `#1729` 独立正文全国法引用） | **{pc.get('no_national_law_citation', 0)}** |",
        "",
        "> 抽取范围说明：制定依据识别限定于序言/`第001条.md`制定句中的显式书名号《……》及同句内已明确声明的`（以下简称……）`回指（如《最高人民法院关于审理票据纠纷案件若干问题的规定》）；不作跨句或全局简称推断。",
        "",
        "## 三、结构化形式异常线索明细",
        "",
    ]
    if anomalies:
        lines.extend(["| 类别 | 目录路径 | 说明 |", "| --- | --- | --- |"])
        for a in anomalies:
            lines.append(f"| `{a['kind']}` | `{a['path']}` | {a['detail']} |")
    else:
        lines.append(
            f"（在可比样本内——机关/字号可比 {dc['comparable_docno_and_issuer']} 件、"
            f"通过日↔施行日可比 {dc['comparable_passed_and_effective']} 件（其中 {dc['joint_with_dual_committee_dates']} 件联合司法解释已将最高法与最高检两个通过日分别与施行日比对）、"
            f"公布日↔施行日可比 {dc['comparable_promulgated_and_effective']} 件、"
            f"有效施行日 {dc['with_effective_date']} 件——未检出结构化异常；缺失上述成对字段的条目不计入无异常样本。）"
        )

    lines.extend([
        "",
        "## 四、`CnLaw/Generated/JudicialInterpAuthority.lean` 证明边界与纯内核定理",
        "",
        "- **Python 初筛、离线校验与固定镜像核验边界**：",
        "  - **离线校验（`--check`）**：核验 `#1729` 上游索引 SHA-256 锚定；逐条检验日期、证据引文、`effective_date_provenance` 内嵌审议条款/通过日与 `committee_passages`/`passed_date` 交叉一致、来源文件与行号的内部一致性；全量重算所有派生字段、`summary.json`（含 `records_sha256`）、`authority_crosswalk.json`、本报告及 Lean 证书文本；前向追踪全部见证/576 件输入与精确谓词并核对 `sync_registry` 公开定理清单。",
        "  - **固定镜像重算（`--mirror <CHECKOUT> --check`）**：除离线校验全部项目外，另从只读固定镜像 `lexifina/china-law@8cfb75cfc5` 逐字节重提原始文本字段与引文证据，防止源数据层篡改。",
        "  - **Lean 内核证成边界**：Lean 4 内核从 `MirrorEvidenceInput` 出发完成统计守恒、`authorize` 逐件求值与三值状态机证明，**不对未提取到的镜像缺失元数据作“无异常”完备性证明，亦不证明镜像筛选 576 件在官本层面现行有效**（`all_formal_anomalies_well_formed` 在 0 异常时为空列表守卫）。",
        "- **目录与要素统计守恒**：`court_partition_sound`、`reconciled_status_partition_sound`、`live_carrier_partition_sound`、`live_doc_series_partition_sound`、`live_committee_partition_sound`。",
        f"- **全量 {st['live_active']} 件镜像筛选记录逐件内核求值与通用定理**：`mirror_unverified_always_pending`（全称定理）、`live_mirror_count_matches`（`{st['live_active']}` 条 1-to-1 对齐）、`all_live_mirror_jis_kernel_pending`（18 个分块通过 `list_all_append` 对 {st['live_active']} 件逐件运行 `authorize ... asOfDay = .pendingVerification`、`effectOf = .none`、`bindingForConclusion = false`）。",
        "- **《人民法院在线诉讼规则》（`法释〔2021〕12号`，2021-05-18 通过，2021-06-16 公布，2021-08-01 施行）四态验收与边界**：`online_litigation_before_effective`、`online_litigation_authorized_with_filing`（含受控按期备案夹具日期）、`online_litigation_authorized_pending_filing`、`online_litigation_pending_verification`、`spp_valid_authorization`、`carrier_mismatch_rejected`、`doc_number_issuer_mismatch_rejected`、`repealed_ji_rejected`。",
        "",
    ])
    return "\n".join(lines)


def extract_lean_witness_ids_by_decl(lean_text: str) -> dict[str, set[str]]:
    """Trace witnessed IDs forward from each Lean theorem -> aggregate list -> chunks and verify predicate."""
    literal_lists: dict[str, set[str]] = {}
    for m in _WITNESS_BLOCK_RE.finditer(lean_text):
        name = m.group("name")
        if name in literal_lists:
            raise ValueError(f"Duplicate Lean witness list definition: {name!r}")
        literal_lists[name] = set(_WITNESS_ID_RE.findall(m.group("body")))

    expr_lists: dict[str, str] = {}
    for m in _WITNESS_EXPR_DEF_RE.finditer(lean_text):
        name = m.group("name")
        rhs = m.group("rhs").strip()
        if rhs.startswith("["):
            continue
        if name in literal_lists or name in expr_lists:
            raise ValueError(f"Duplicate Lean witness expression definition: {name!r}")
        expr_lists[name] = rhs

    thm_specs: dict[str, tuple[str, str]] = {}
    for m in _THEOREM_PRED_RE.finditer(lean_text):
        thm = m.group("thm")
        if thm in thm_specs:
            raise ValueError(f"Duplicate Lean theorem signature: {thm!r}")
        thm_specs[thm] = (m.group("list_name"), " ".join(m.group("pred").split()))

    def resolve_ids(name: str, visiting: set[str]) -> set[str]:
        if name in literal_lists:
            return set(literal_lists[name])
        if name not in expr_lists:
            raise ValueError(f"Undefined Lean witness list referenced: {name!r}")
        if name in visiting:
            raise ValueError(f"Cyclic Lean witness list reference: {name!r}")
        rhs_expr = expr_lists[name]
        depth = 0
        for ch in rhs_expr:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth < 0:
                    raise ValueError(f"Unbalanced parentheses in {name!r}: {rhs_expr!r}")
        if depth != 0:
            raise ValueError(f"Unbalanced parentheses in {name!r}: {rhs_expr!r}")
        ids: set[str] = set()
        for raw_op in rhs_expr.split("++"):
            op = raw_op.strip().lstrip("(").rstrip(")").strip()
            if not re.fullmatch(r"[A-Za-z0-9_]+", op):
                raise ValueError(f"Unsupported Lean list expression in {name!r}: {raw_op!r}")
            ids.update(resolve_ids(op, visiting | {name}))
        return ids

    by_decl: dict[str, set[str]] = {}
    for list_name, (decl, expected_pred) in _WITNESS_PREDICATES.items():
        thm_short = decl.rsplit(".", 1)[-1]
        spec = thm_specs.get(thm_short)
        if spec is None:
            raise ValueError(f"Lean theorem {thm_short!r} missing or uses unexpected signature")
        actual_list, actual_pred = spec
        if actual_list != list_name:
            raise ValueError(f"Lean theorem {thm_short!r} must quantify over {list_name!r}, found {actual_list!r}")
        if actual_pred != " ".join(expected_pred.split()):
            raise ValueError(
                f"Lean theorem {thm_short!r} must verify predicate {expected_pred!r}, found {actual_pred!r}"
            )
        by_decl[decl] = resolve_ids(list_name, set())
    return by_decl


def verify_witnesses_against_lean(
    anomalies: list[dict[str, Any]],
    live_records: list[dict[str, Any]],
    lean_text: str,
) -> None:
    """Fail-closed verification of both anomaly witnesses and 576 live kernel inputs in Lean source."""
    witnessed = extract_lean_witness_ids_by_decl(lean_text)

    anom_decl = f"{LEAN_MODULE}.all_formal_anomalies_well_formed"
    expected_anom = witnessed[anom_decl]
    actual_anom = {a["id"] for a in anomalies}
    if expected_anom != actual_anom:
        raise ValueError(
            f"Formal anomaly witness set mismatch vs Lean ({len(actual_anom)} vs {len(expected_anom)})"
        )

    mirror_decl = f"{LEAN_MODULE}.all_live_mirror_jis_kernel_pending"
    expected_live_ids = witnessed[mirror_decl]
    actual_live_ids = {r["record_id"] for r in live_records}
    if expected_live_ids != actual_live_ids:
        raise ValueError(
            f"Live mirror record ID set mismatch vs Lean ({len(actual_live_ids)} vs {len(expected_live_ids)})"
        )


def _validate_iso_date(value: str, label: str) -> None:
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", value):
        raise ValueError(f"Invalid ISO date format for {label}: {value!r}")
    try:
        date.fromisoformat(value)
    except ValueError as exc:
        raise ValueError(f"Invalid calendar date for {label}: {value!r}") from exc


def _validate_prov(prov: Any, rel_path: str, label: str) -> dict[str, Any]:
    if not isinstance(prov, dict) or set(prov.keys()) != {"file", "line", "quote"}:
        raise ValueError(f"Invalid provenance structure for {rel_path}.{label}: {prov!r}")
    rel_file, line_no, quote_txt = prov["file"], prov["line"], prov["quote"]
    if not isinstance(rel_file, str) or not rel_file.startswith(f"{rel_path}/") or not rel_file.endswith(".md"):
        raise ValueError(f"Invalid provenance file path for {rel_path}.{label}: {rel_file!r}")
    if type(line_no) is not int or line_no < 1:
        raise ValueError(f"Invalid provenance line number for {rel_path}.{label}: {line_no!r}")
    if not isinstance(quote_txt, str) or not quote_txt.strip():
        raise ValueError(f"Empty provenance quote for {rel_path}.{label}")
    return prov


_RECORD_STR_FIELDS = (
    "record_id",
    "path",
    "court",
    "title",
    "issuer_tier",
    "carrier_form",
    "document_number",
    "doc_series",
    "doc_number_issuer",
    "doc_provenance_url",
    "committee_name",
    "committee_session",
    "passed_date",
    "committee_clause",
    "promulgated_date",
    "effective_date",
    "effective_date_source",
    "mirror_status",
    "mirror_event_date",
    "mirror_label_date",
    "mirror_provenance_url",
    "kernel_finding",
    "reconciled_status",
    "override_authority",
    "parent_citation_relation",
)
_RECORD_BOOL_FIELDS = ("is_joint_issuance", "formal_carrier_recognized", "passed_committee")
_RECORD_INT_FIELDS = ("mirror_citation_count", "body_citation_count", "enacting_citation_count")
_RECORD_LIST_FIELDS = ("joint_issuers", "committee_passages", "explicit_parent_laws", "unverified", "formal_anomalies")


def validate_record_evidence_consistency(rec: dict[str, Any], national_aliases: dict[str, str]) -> None:
    """Fail-closed check linking strict JSON types, dates, provenance quotes, files, lines, and enacting bases."""
    if type(rec) is not dict:
        raise ValueError(f"Record must be a JSON object, got {type(rec).__name__}")
    for key in _RECORD_STR_FIELDS:
        if type(rec.get(key)) is not str:
            raise ValueError(f"Field {key!r} must be str for {rec.get('path')!r}, got {type(rec.get(key)).__name__}")
    for key in _RECORD_BOOL_FIELDS:
        if type(rec.get(key)) is not bool:
            raise ValueError(f"Field {key!r} must be bool for {rec['path']}, got {type(rec.get(key)).__name__}")
    for key in _RECORD_INT_FIELDS:
        if type(rec.get(key)) is not int:
            raise ValueError(f"Field {key!r} must be int for {rec['path']}, got {type(rec.get(key)).__name__}")
    for key in _RECORD_LIST_FIELDS:
        if type(rec.get(key)) is not list:
            raise ValueError(f"Field {key!r} must be list for {rec['path']}, got {type(rec.get(key)).__name__}")

    rel_path = rec["path"]
    if any(type(x) is not str for x in rec["unverified"]):
        raise ValueError(f"unverified elements must be str for {rel_path}")

    # 1. Committee passage & passed_date (including per-organ joint passages)
    clause = rec.get("committee_clause", "")
    passages = rec.get("committee_passages")
    if rec["passed_committee"]:
        if not isinstance(clause, str) or not clause:
            raise ValueError(f"Missing committee_clause for {rel_path}")
        cm = COMM_PAT.fullmatch(clause)
        if cm:
            exp_name = cm.group("comm")
            exp_session = cm.group("session") or ""
            fallback_passed = _to_iso_date(cm.group("inner"))
        else:
            um = UNPAREN_COMM_PAT.fullmatch(clause)
            if not um:
                raise ValueError(f"Invalid committee_clause syntax for {rel_path}: {clause!r}")
            exp_name = um.group("comm")
            exp_session = um.group("session") or ""
            fallback_passed = _to_iso_date(um.group("d"))
        exp_passages = _extract_committee_passages(clause)
        if not exp_passages:
            raise ValueError(f"Failed to extract per-organ committee_passages for {rel_path}: {clause!r}")
        for p in exp_passages:
            _validate_iso_date(p["passed_date"], f"{rel_path}.committee_passages[{p['organ']}]")
        if any(
            type(p) is not dict or any(type(v) is not str for v in p.values())
            for p in passages
        ):
            raise ValueError(f"Invalid committee_passages element types for {rel_path}")
        if passages != exp_passages:
            raise ValueError(f"committee_passages mismatch against committee_clause for {rel_path}")
        exp_final = _select_final_committee_passage(exp_passages)
        if (
            rec["committee_name"] != exp_final["committee_name"]
            or rec["committee_session"] != exp_final["committee_session"]
            or rec["passed_date"] != exp_final["passed_date"]
        ):
            raise ValueError(f"committee/passed_date mismatch against final committee_passage for {rel_path}")
        if not any(
            p["committee_name"] == rec["committee_name"]
            and p["committee_session"] == rec["committee_session"]
            and p["passed_date"] == rec["passed_date"]
            for p in passages
        ):
            raise ValueError(f"Top-level committee triplet not present in committee_passages for {rel_path}")
        if rec["passed_date"]:
            _validate_iso_date(rec["passed_date"], f"{rel_path}.passed_date")
            p_prov = _validate_prov(rec.get("passed_date_provenance"), rel_path, "passed_date_provenance")
            if not p_prov["file"].endswith(("/序言.md", "/全文.md", "/README.md")):
                raise ValueError(f"passed_date_provenance must come from header file for {rel_path}")
            if p_prov["quote"] != clause[:PROVENANCE_QUOTE_MAX]:
                raise ValueError(f"passed_date_provenance quote mismatch for {rel_path}")
            quote_passages = _extract_committee_passages(p_prov["quote"])
            if not quote_passages or max(p["passed_date"] for p in quote_passages) != rec["passed_date"]:
                raise ValueError(f"passed_date does not match passed_date_provenance quote for {rel_path}")
        elif rec.get("passed_date_provenance") is not None:
            raise ValueError(f"Unexpected passed_date_provenance without passed_date for {rel_path}")
    else:
        if (
            clause
            or passages != []
            or rec["committee_name"]
            or rec["committee_session"]
            or rec["passed_date"]
            or rec.get("passed_date_provenance") is not None
        ):
            raise ValueError(f"Non-empty committee/passed_date fields when passed_committee=False for {rel_path}")

    # Replay the same issuer rule only after validating both committees' evidence.
    doc_issuer = classify_doc_series(rec["document_number"])[1]
    expected_joint = detect_joint_issuers(rec["title"], [], doc_issuer, passages)
    if "joint_issuer_provenance" in rec:
        prov = _validate_prov(rec["joint_issuer_provenance"], rel_path, "joint_issuer_provenance")
        if expected_joint or prov["file"] not in {f"{rel_path}/{fn}" for fn in _HEADER_FILES}:
            raise ValueError(f"Unexpected joint_issuer_provenance for {rel_path}")
        header = _own_header(prov["file"], [(prov["line"], prov["quote"])])
        expected_joint = detect_joint_issuers(rec["title"], header, doc_issuer, passages)
        if not expected_joint:
            raise ValueError(f"Invalid joint_issuer_provenance for {rel_path}")
    if rec["joint_issuers"] != expected_joint or rec["is_joint_issuance"] != bool(expected_joint):
        raise ValueError(f"Invalid joint_issuers / is_joint_issuance state for {rel_path}")

    # 2. Promulgation date
    if rec["promulgated_date"]:
        _validate_iso_date(rec["promulgated_date"], f"{rel_path}.promulgated_date")
        prom_prov = _validate_prov(rec.get("promulgated_date_provenance"), rel_path, "promulgated_date_provenance")
        is_hdr = prom_prov["file"].endswith(("/序言.md", "/全文.md", "/README.md"))
        re_prom = _extract_promulgated_date_from_line(prom_prov["quote"], is_header=is_hdr, self_title=rec["title"])
        if re_prom != rec["promulgated_date"]:
            raise ValueError(
                f"promulgated_date {rec['promulgated_date']!r} != provenance extraction {re_prom!r} for {rel_path}"
            )
    elif rec.get("promulgated_date_provenance") is not None:
        raise ValueError(f"Unexpected promulgated_date_provenance without promulgated_date for {rel_path}")

    # 3. Effective date & source
    if rec["effective_date"]:
        _validate_iso_date(rec["effective_date"], f"{rel_path}.effective_date")
        eff_src = rec["effective_date_source"]
        if eff_src not in EFF_SOURCE_ORDER:
            raise ValueError(f"Invalid effective_date_source {eff_src!r} for {rel_path}")
        eff_prov = _validate_prov(rec.get("effective_date_provenance"), rel_path, "effective_date_provenance")
        eff_file = eff_prov["file"]
        if eff_src in {"committee_clause", "announcement_clause"} and not eff_file.endswith(("/序言.md", "/全文.md", "/README.md")):
            raise ValueError(f"effective_date_source={eff_src} requires header file for {rel_path}")
        if eff_src == "closing_fulltext" and not eff_file.endswith("/全文.md"):
            raise ValueError(f"effective_date_source=closing_fulltext requires 全文.md for {rel_path}")
        if eff_src == "last_article" and not re.search(r"/第[^/]+\.md$", eff_file):
            raise ValueError(f"effective_date_source=last_article requires numbered article file for {rel_path}")
        re_eff = _extract_effective_date_from_quote(eff_prov["quote"], eff_src)
        if re_eff != rec["effective_date"]:
            raise ValueError(
                f"effective_date {rec['effective_date']!r} != provenance extraction {re_eff!r} for {rel_path}"
            )
        eff_quote_passages = _extract_committee_passages(eff_prov["quote"])
        if eff_src == "committee_clause":
            if not rec["passed_committee"]:
                raise ValueError(f"effective_date_source=committee_clause requires passed_committee=True for {rel_path}")
            if eff_prov["quote"] != clause[:PROVENANCE_QUOTE_MAX]:
                raise ValueError(f"effective_date_provenance quote mismatch against committee_clause for {rel_path}")
            if (
                not eff_quote_passages
                or eff_quote_passages != passages[:len(eff_quote_passages)]
                or max(p["passed_date"] for p in eff_quote_passages) != rec["passed_date"]
            ):
                raise ValueError(
                    f"effective_date_provenance committee passages mismatch against passed_date/committee_passages for {rel_path}"
                )
        elif rec["passed_committee"] and eff_quote_passages:
            if eff_quote_passages != passages[:len(eff_quote_passages)] or (
                len(eff_prov["quote"]) < PROVENANCE_QUOTE_MAX and eff_quote_passages != passages
            ):
                raise ValueError(
                    f"effective_date_provenance embedded committee passages mismatch against committee_passages for {rel_path}"
                )
    elif rec["effective_date_source"] or rec.get("effective_date_provenance") is not None:
        raise ValueError(f"Unexpected effective_date metadata without effective_date for {rel_path}")

    # 4. Explicit enacting parent laws & document provenance URL
    if not isinstance(rec.get("explicit_parent_laws"), list):
        raise ValueError(f"explicit_parent_laws must be a list for {rel_path}")
    for ep in rec["explicit_parent_laws"]:
        if type(ep) is not dict or set(ep.keys()) != {"title_zh", "national_law_id", "source_file", "line", "quote"}:
            raise ValueError(f"Invalid explicit_parent_laws item schema for {rel_path}: {ep!r}")
        if type(ep["title_zh"]) is not str or type(ep["national_law_id"]) is not str:
            raise ValueError(f"Invalid explicit_parent_laws string types for {rel_path}: {ep!r}")
        if not isinstance(ep["source_file"], str) or not ep["source_file"].startswith(f"{rel_path}/") or not ep["source_file"].endswith(
            ("/序言.md", "/全文.md", "/第001条.md")
        ):
            raise ValueError(f"Invalid explicit_parent_laws source_file for {rel_path}: {ep['source_file']!r}")
        if type(ep["line"]) is not int or ep["line"] < 1:
            raise ValueError(f"Invalid explicit_parent_laws line number for {rel_path}: {ep['line']!r}")
        if not isinstance(ep["quote"], str) or not ep["quote"].strip():
            raise ValueError(f"Empty explicit_parent_laws quote for {rel_path}")
        parsed_titles = _extract_enacting_laws_from_sentence(ep["quote"])
        if ep["title_zh"] not in parsed_titles:
            raise ValueError(f"Enacting law {ep['title_zh']!r} not backed by quote for {rel_path}")
        expected_id = national_aliases.get(ep["title_zh"], "")
        if ep["national_law_id"] != expected_id:
            raise ValueError(
                f"Enacting law ID mismatch for {ep['title_zh']!r} in {rel_path}: {ep['national_law_id']!r} != {expected_id!r}"
            )

    doc_url = rec.get("doc_provenance_url", "")
    if not isinstance(doc_url, str) or not doc_url.startswith(_github_url(rel_path + "/")):
        raise ValueError(f"Invalid doc_provenance_url for {rel_path}: {doc_url!r}")
    if rec["document_number"]:
        lm = re.search(r"#L(\d+)$", doc_url)
        if not lm or int(lm.group(1)) < 1:
            raise ValueError(f"doc_provenance_url must anchor #L<line> when document_number present for {rel_path}")


def build_exports_payload(
    records: list[dict[str, Any]],
    summary: dict[str, Any],
    crosswalk: dict[str, Any],
) -> tuple[bytes, bytes, bytes, bytes, bytes]:
    """Build deterministic UTF-8 LF bytes for all 5 Stage-3 deliverables."""
    records_bytes = _serialize_records_bytes(records)
    summary_bytes = encode_json_bytes(summary)
    crosswalk_bytes = encode_json_bytes(crosswalk)
    report_bytes = render_audit_report(summary, crosswalk).encode("utf-8")
    lean_text = generate_lean_certificate(records, summary)
    live_records = [r for r in records if r["reconciled_status"] == "live_active"]
    verify_witnesses_against_lean(summary["live_formal_anomalies"], live_records, lean_text)
    return records_bytes, summary_bytes, crosswalk_bytes, report_bytes, lean_text.encode("utf-8")


def verify_committed_artifacts(
    *,
    records_path: Path = OUT_RECORDS_PATH,
    summary_path: Path = OUT_SUMMARY_PATH,
    crosswalk_path: Path = OUT_CROSSWALK_PATH,
    report_path: Path = OUT_REPORT_PATH,
    lean_path: Path = OUT_LEAN_PATH,
) -> dict[str, Any]:
    """Offline fail-closed integrity and Lean witness verification of committed Stage-3 outputs."""
    _, sources_rows, citations_rows = verify_judicial_links_pins()
    national_aliases, _ = jl.laws()
    records_raw = records_path.read_bytes()
    records = [
        _strict_json_loads(ln, label=f"{records_path}:{idx}")
        for idx, ln in enumerate(records_raw.decode("utf-8").splitlines(), 1)
        if ln.strip()
    ]
    summary_raw = summary_path.read_bytes()
    summary = _strict_json_loads(summary_raw.decode("utf-8"), label=str(summary_path))
    if type(summary) is not dict:
        raise ValueError(f"Summary {summary_path} must be a JSON object")
    crosswalk_raw = crosswalk_path.read_bytes()
    crosswalk = _strict_json_loads(crosswalk_raw.decode("utf-8"), label=str(crosswalk_path))
    if type(crosswalk) is not dict:
        raise ValueError(f"Crosswalk {crosswalk_path} must be a JSON object")
    report_text = report_path.read_text(encoding="utf-8")
    lean_text = lean_path.read_text(encoding="utf-8")

    tips_by_path = {r["path"]: r for r in sources_rows if r["tip"]}
    actual_record_paths = [r.get("path") for r in records if isinstance(r, dict)]
    if len(actual_record_paths) != len(records) or any(type(p) is not str for p in actual_record_paths):
        raise ValueError(f"Invalid record path entry in {records_path}")
    if len(actual_record_paths) != len(set(actual_record_paths)):
        raise ValueError(f"Duplicate directory paths detected in {records_path}")
    if sorted(actual_record_paths) != sorted(tips_by_path):
        raise ValueError(f"Directory paths in {records_path} do not match results/judicial_links/sources.jsonl")

    citations_by_path = _collect_tip_citations(sources_rows, citations_rows)

    # Zero-bypass per-record evidence consistency + field-by-field recomputation
    for rec in records:
        validate_record_evidence_consistency(rec, national_aliases)

        rel_path = rec["path"]
        snap = tips_by_path[rel_path]
        expected_title = rel_path.rsplit("/", 1)[-1]
        if rec["title"] != expected_title:
            raise ValueError(f"title mismatch for {rel_path}: {rec['title']!r} != {expected_title!r}")
        if rec["mirror_provenance_url"] != snap.get("provenance", ""):
            raise ValueError(f"mirror_provenance_url mismatch for {rel_path}")
        expected_court = rel_path.split("/")[1]
        expected_issuer = "supremeCourt" if expected_court == "最高人民法院" else "supremeProcuratorate"
        expected_carrier = classify_carrier_form(rec["title"])
        expected_series, expected_doc_issuer = classify_doc_series(rec["document_number"])
        expected_reconciled, expected_override_auth = reconcile_status(snap)
        expected_parent_rel, expected_cite_count, expected_body_count, expected_enacting_count = (
            compute_parent_citation_relation(rel_path, rec["explicit_parent_laws"], citations_by_path.get(rel_path, []))
        )
        expected_unverified = compute_unverified(rec)
        expected_anomalies = compute_formal_anomalies(rec)

        if rec.get("record_id") != expected_record_id(rel_path):
            raise ValueError(f"record_id mismatch for {rel_path}")
        if rec["court"] != expected_court or rec["issuer_tier"] != expected_issuer:
            raise ValueError(f"court/issuer_tier mismatch for {rel_path}")
        if rec["carrier_form"] != expected_carrier or rec["formal_carrier_recognized"] != (expected_carrier in FORMAL_CARRIERS):
            raise ValueError(f"carrier classification mismatch for {rel_path}")
        if rec["doc_series"] != expected_series or rec["doc_number_issuer"] != expected_doc_issuer:
            raise ValueError(f"doc_series/doc_number_issuer mismatch for {rel_path}")
        if (
            rec["mirror_status"] != snap["status"]
            or rec["mirror_event_date"] != snap["event_date"]
            or rec["mirror_label_date"] != snap["label_date"]
            or rec["reconciled_status"] != expected_reconciled
            or rec["override_authority"] != expected_override_auth
        ):
            raise ValueError(f"status/date snapshot mismatch for {rel_path}")
        if (
            rec["parent_citation_relation"] != expected_parent_rel
            or rec["mirror_citation_count"] != expected_cite_count
            or rec.get("body_citation_count") != expected_body_count
            or rec.get("enacting_citation_count") != expected_enacting_count
        ):
            raise ValueError(f"citation relation/count mismatch for {rel_path}")
        if rec["kernel_finding"] != "pendingVerification":
            raise ValueError(f"Mirror record {rel_path} must preserve fail-closed kernel_finding=pendingVerification")
        if rec["unverified"] != expected_unverified:
            raise ValueError(f"unverified dimensions mismatch for {rel_path}: {rec['unverified']} != {expected_unverified}")
        if rec["formal_anomalies"] != expected_anomalies:
            raise ValueError(f"formal_anomalies mismatch for {rel_path}")

    actual_records_sha256 = sha256(records_raw).hexdigest()
    if summary.get("records_sha256") != actual_records_sha256:
        raise ValueError(f"records_sha256 mismatch: {summary.get('records_sha256')} != {actual_records_sha256}")

    historical_count = sum(1 for r in sources_rows if not r["tip"])
    expected_summary, expected_crosswalk = _aggregate_summary_and_crosswalk(
        records, citations_by_path, historical_trees_excluded=historical_count
    )
    if records_raw != _serialize_records_bytes(records):
        raise ValueError(f"Records {records_path} not in canonical UTF-8 JSONL serialization")
    if summary != expected_summary or summary_raw != encode_json_bytes(expected_summary):
        raise ValueError(f"Summary {summary_path} out of sync with canonical recomputed summary bytes")
    if crosswalk != expected_crosswalk or crosswalk_raw != encode_json_bytes(expected_crosswalk):
        raise ValueError(f"Crosswalk {crosswalk_path} out of sync with canonical recomputed crosswalk bytes")

    expected_report = render_audit_report(summary, crosswalk)
    if report_text != expected_report:
        raise ValueError(f"Report {report_path} out of sync with summary/crosswalk JSON")

    for forbidden in ("sorry", "admit", "native_decide", "maxRecDepth"):
        if re.search(rf"\b{forbidden}\b", lean_text):
            raise ValueError(f"Forbidden Lean token {forbidden!r} in {lean_path}")

    live_records = [r for r in records if r["reconciled_status"] == "live_active"]
    verify_witnesses_against_lean(summary["live_formal_anomalies"], live_records, lean_text)
    if lean_text != generate_lean_certificate(records, summary):
        raise ValueError(f"Lean certificate {lean_path} out of sync with records.jsonl / summary.json")

    expected_full = sorted(f"{LEAN_MODULE}.{t}" for t in EXPECTED_THEOREMS)
    if lean_path.is_relative_to(ROOT):
        discovered = sr.discover_public_theorems_by_module(ROOT).get(LEAN_MODULE, [])
        if sorted(discovered) != expected_full:
            raise ValueError(
                f"sync_registry public theorem mismatch for {LEAN_MODULE}: {discovered}"
            )
    else:
        scanned = sr.scan_public_theorems_in_source(lean_text)
        if sorted(scanned) != expected_full:
            raise ValueError(f"Public theorem scan mismatch: {scanned}")

    return summary


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mirror", type=Path, help="Path to pinned read-only lexifina/china-law checkout")
    parser.add_argument("--write", action="store_true", help="Write results/ji_authority/, report, and Lean cert")
    parser.add_argument("--check", action="store_true", help="Verify committed outputs (and mirror parity if --mirror given)")
    args = parser.parse_args()

    if args.write and args.check:
        raise ValueError("Cannot combine --write and --check")

    if args.mirror:
        records, summary, crosswalk = audit_mirror_ji_authority(args.mirror)
        rec_b, sum_b, cw_b, rep_b, lean_b = build_exports_payload(records, summary, crosswalk)
        if args.write:
            OUT_RESULTS_DIR.mkdir(parents=True, exist_ok=True)
            OUT_REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
            OUT_LEAN_PATH.parent.mkdir(parents=True, exist_ok=True)
            OUT_RECORDS_PATH.write_bytes(rec_b)
            OUT_SUMMARY_PATH.write_bytes(sum_b)
            OUT_CROSSWALK_PATH.write_bytes(cw_b)
            OUT_REPORT_PATH.write_bytes(rep_b)
            OUT_LEAN_PATH.write_bytes(lean_b)
            print(json.dumps(summary, ensure_ascii=False, indent=2))
            return 0
        if args.check:
            pairs = [
                (OUT_RECORDS_PATH, rec_b),
                (OUT_SUMMARY_PATH, sum_b),
                (OUT_CROSSWALK_PATH, cw_b),
                (OUT_REPORT_PATH, rep_b),
                (OUT_LEAN_PATH, lean_b),
            ]
            for path, expected in pairs:
                if path.read_bytes() != expected:
                    raise ValueError(f"Out-of-date generated artifact vs mirror: {path.as_posix()}")
            verify_committed_artifacts()
            print(
                f"JI authority mirror + offline check passed "
                f"({summary['mirror_directories_total']} dirs, "
                f"{summary['reconciled_status_counts']['live_active']} live, "
                f"{summary['live_date_coverage']['with_effective_date']} eff_dates, "
                f"{summary['crosswalk_mirror_matched_total']}/{summary['crosswalk_curated_total']} crosswalk, "
                f"{summary['live_formal_anomalies_count']} formal anomalies)."
            )
            return 0
        print(json.dumps(summary, ensure_ascii=False, indent=2))
        return 0

    if args.check:
        summary = verify_committed_artifacts()
        print(
            f"JI authority offline check passed "
            f"({summary['mirror_directories_total']} dirs, "
            f"{summary['reconciled_status_counts']['live_active']} live, "
            f"{summary['live_date_coverage']['with_effective_date']} eff_dates, "
            f"{summary['crosswalk_mirror_matched_total']}/{summary['crosswalk_curated_total']} crosswalk, "
            f"{summary['live_formal_anomalies_count']} formal anomalies)."
        )
        return 0

    parser.print_help()
    return 2


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RuntimeError) as exc:
        sys.exit(str(exc))
