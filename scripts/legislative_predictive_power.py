#!/usr/bin/env python3
"""Git-History Legislative Predictive Power Evaluation (STANDARDS.md Section 5).

"Let the legislature act as referee."

Uses the pinned historical Git timeline of `lexifina/china-law` (`415` statutory amendment
commits) to evaluate whether PRC national statutes flagged by our deterministic static
verifiers at an earlier historical anchor date T0 were subsequently amended or repealed
by the National People's Congress at a higher rate than unflagged statutes over 1-, 3-,
and 5-year horizons—and tracks exact word-level repair rates of flagged defects!

Usage:
  python scripts/legislative_predictive_power.py --mirror <path-to-china-law>
"""

from __future__ import annotations

import argparse
import collections
import json
import math
import os
import re
import subprocess
import sys
from io import BytesIO
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from national_batch_audit import (  # noqa: E402
    REPEALED_STATUTES,
    REPEAL_CLAUSE_RE,
    STALE_INSTITUTION_PATTERNS,
    TRANSITIONAL_CLAUSE_RE,
)

# Historical evaluation anchors (ISO dates):
# 2019-01-01: immediately after the 2018 State Council Institutional Reform (7-year window -> 2026)
# 2021-01-02: immediately after the Civil Code took effect repealing 9 civil laws (5-year window -> 2026)
ANCHORS = ("2019-01-01", "2021-01-02")


def git_out(mirror: Path, *args: str) -> str:
    return subprocess.check_output(
        ["git", "-C", str(mirror), *args],
        text=True, encoding="utf-8", errors="replace",
    )


def prefetch_blobs(mirror: Path, blob_oids: list[str], chunk_size: int = 3000) -> dict[str, str]:
    """Bulk-prefetch missing blobs via single-packfile git fetch --stdin, then read locally."""
    import time

    unique = sorted(set(blob_oids))
    if not unique:
        return {}

    # 1. Identify which OIDs are missing locally (zero network)
    rev = subprocess.run(
        ["git", "-C", str(mirror), "rev-list", "--objects", "--missing=print", "--no-object-names", "--stdin"],
        input=("\n".join(unique) + "\n").encode("utf-8"),
        capture_output=True,
        check=True,
    )
    missing = [
        ln[1:]
        for ln in rev.stdout.decode("utf-8", errors="replace").splitlines()
        if ln.startswith("?")
    ]

    # 2. Fetch missing blobs in large packfile batches (avoids per-blob promisor connections!)
    for start in range(0, len(missing), chunk_size):
        batch = missing[start:start + chunk_size]
        payload = ("\n".join(batch) + "\n").encode("utf-8")
        proc = None
        for attempt in range(3):
            proc = subprocess.run(
                ["git", "-C", str(mirror), "fetch", "--no-tags", "--no-write-fetch-head", "origin", "--stdin"],
                input=payload,
                capture_output=True,
            )
            if proc.returncode == 0:
                break
            time.sleep(2.0 * (attempt + 1))
        assert proc is not None
        if proc.returncode != 0:
            err = proc.stderr.decode("utf-8", errors="replace")
            raise RuntimeError(f"git fetch --stdin failed on chunk {start}:{start+len(batch)} (rc={proc.returncode}): {err}")

    # 3. Read all requested blobs 100% locally via git cat-file --batch
    proc = subprocess.run(
        ["git", "-C", str(mirror), "cat-file", "--batch"],
        input=("\n".join(unique) + "\n").encode("utf-8"),
        capture_output=True,
        check=True,
    )
    # Git can report a missing object in the stream even when the command succeeds.
    stream = BytesIO(proc.stdout)
    out: dict[str, str] = {}
    for oid in unique:
        header = stream.readline()
        match = re.fullmatch(rb"([0-9a-f]+) blob ([0-9]+)\n", header)
        if not match or match[1] != oid.encode("ascii"):
            raise RuntimeError(f"Expected blob {oid}, got {header[:100]!r}")
        size = int(match[2])
        if size > len(proc.stdout):
            raise RuntimeError(f"Truncated blob {oid} (expected {size} bytes)")
        data = stream.read(size)
        if len(data) != size or stream.read(1) != b"\n":
            raise RuntimeError(f"Incomplete or malformed response for blob {oid}")
        try:
            out[oid] = data.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise RuntimeError(f"Invalid UTF-8 in blob {oid}") from exc
    if stream.read(1):
        raise RuntimeError("Unexpected trailing data in git cat-file response")
    return out


def list_law_blobs_at_commit(mirror: Path, sha: str, law: str) -> tuple[str | None, list[str]]:
    """Return (readme_oid, [article_blob_oids]) using local tree objects only (zero network!)."""
    ls = git_out(mirror, "ls-tree", "-r", sha, "--", f"法律/{law}")
    readme_oid: str | None = None
    art_oids: list[str] = []
    for line in ls.splitlines():
        if not line.strip():
            continue
        meta, _, path = line.partition("\t")
        parts = meta.split()
        if len(parts) < 3 or parts[1] != "blob":
            continue
        oid = parts[2]
        p = unquote_git_path(path)
        name = Path(p).name
        if p == f"法律/{law}/README.md":
            readme_oid = oid
        elif name.startswith("第") and name.endswith(".md"):
            art_oids.append(oid)
    return readme_oid, art_oids


def unquote_git_path(p: str) -> str:
    p = p.strip()
    if p.startswith('"') and p.endswith('"'):
        return p[1:-1].encode("latin1").decode("unicode_escape").encode("latin1").decode("utf-8", errors="replace")
    return p


def _is_statutory_version_commit(subject: str) -> bool:
    """Filter out repository layout/tooling/docs commits; keep genuine statutory version commits."""
    s = subject.strip()
    if not s:
        return False
    # Repo maintenance commits in lexifina/china-law start with ASCII prefixes like "Layout:", "Fix:", "Add:", "Update:"
    if re.match(r"^[A-Za-z0-9_\-\[]", s):
        return False
    # Exclude non-substantive README/metadata maintenance if any
    if "Layout:" in s or "README" in s:
        return False
    return True


def build_statute_commit_timeline(mirror: Path) -> dict[str, list[tuple[str, str, str]]]:
    """Return {law_dir_name: [(date_iso, sha, subject), ...]} sorted by true statutory effective date."""
    # Note: china-law backfills historical versions via `更正（补入...）` / `恢复...` commits whose
    # author date (%ad) records the statutory effective date, even when committed later in git topology.
    raw = git_out(
        mirror, "log", "--reverse",
        "--format=@@@%ad\t%H\t%s", "--date=short", "--name-only",
        "--", "法律",
    )
    by_law_date: dict[str, dict[str, tuple[str, str, str]]] = collections.defaultdict(dict)
    cur_meta: tuple[str, str, str] | None = None
    keep_commit = False
    seen_in_commit: set[str] = set()
    for line in raw.splitlines():
        if line.startswith("@@@"):
            parts = line[3:].split("\t", 2)
            subj = parts[2] if len(parts) > 2 else ""
            keep_commit = _is_statutory_version_commit(subj)
            cur_meta = (parts[0], parts[1], subj)
            seen_in_commit = set()
            continue
        if not keep_commit or not line.strip() or cur_meta is None:
            continue
        p = unquote_git_path(line)
        segs = p.split("/")
        if len(segs) >= 2 and segs[0] == "法律":
            law = segs[1]
            if law not in seen_in_commit:
                # Keep the latest commit for each (law, effective_date) pair
                by_law_date[law][cur_meta[0]] = cur_meta
                seen_in_commit.add(law)
    timeline: dict[str, list[tuple[str, str, str]]] = {}
    for law, dt_map in by_law_date.items():
        timeline[law] = [dt_map[d] for d in sorted(dt_map.keys())]
    return timeline


def _assemble_law_text(
    rm_oid: str | None, art_oids: list[str], blobs: dict[str, str],
) -> tuple[bool, str]:
    """An absent path is distinct from a listed object missing from the cache."""
    try:
        if rm_oid is not None and re.search(r"^已废止。|^Repealed from ", blobs[rm_oid], re.M):
            return True, ""
        if not art_oids:
            return True, ""
        return False, "\n".join(blobs[oid] for oid in art_oids)
    except KeyError as exc:
        raise RuntimeError(f"Missing statute blob {exc.args[0]}") from exc


def read_law_text_at_commit(mirror: Path, sha: str, law: str) -> tuple[bool, str]:
    """Read one version with the same complete-blob checks as the cohort backtest."""
    rm_oid, art_oids = list_law_blobs_at_commit(mirror, sha, law)
    blobs = prefetch_blobs(mirror, ([rm_oid] if rm_oid else []) + art_oids)
    return _assemble_law_text(rm_oid, art_oids, blobs)


def scan_text_at_date(law: str, text: str, anchor_iso: str) -> dict[str, set[str]]:
    """Detect repealed-statute citations (repealed <= anchor) and stale org names (if anchor >= 2018-04-01)."""
    anchor_int = int(anchor_iso.replace("-", ""))
    active_repealed = {
        k: v for k, v in REPEALED_STATUTES.items() if v["repealed_int"] <= anchor_int
    }
    found_repealed: set[str] = set()
    found_stale: set[str] = set()

    if active_repealed:
        names = sorted(active_repealed.keys(), key=len, reverse=True)
        rep_re = re.compile(
            r"(?:《(?:中华人民共和国)?(?P<bname>" + "|".join(re.escape(n) for n in names) + r")》|"
            r"(?:依照|依据|根据|适用|违反|按照)(?:中华人民共和国)?"
            r"(?P<uname>" + "|".join(re.escape(n) for n in names) + r")(?![典理规制律学]))"
        )
    else:
        rep_re = None

    for sent in re.split(r"(?<=[。；;！？\n])", text):
        sent = sent.strip()
        if not sent:
            continue
        if rep_re and not REPEAL_CLAUSE_RE.search(sent) and not TRANSITIONAL_CLAUSE_RE.search(sent):
            for m in rep_re.finditer(sent):
                nm = m.group("bname") or m.group("uname")
                if nm and nm != law:
                    found_repealed.add(nm)
        if anchor_int >= 20180401:
            for old_org, pat, _, reform in STALE_INSTITUTION_PATTERNS:
                if "2023年" in reform and anchor_int < 20230401:
                    continue
                if pat.search(sent):
                    found_stale.add(old_org)

    return {"refToInactive": found_repealed, "staleName": found_stale}


def fisher_exact_one_sided(a: int, b: int, c: int, d: int) -> float:
    """Exact one-sided Fisher's test p-value for P(X >= a) in 2x2 table [[a, b], [c, d]]."""
    # a = flagged & amended, b = flagged & not amended
    # c = unflagged & amended, d = unflagged & not amended
    n1 = a + b
    n2 = c + d
    k = a + c
    total = n1 + n2
    if total == 0 or n1 == 0 or n2 == 0:
        return 1.0
    denom = math.comb(total, k)
    pval = 0.0
    for x in range(a, min(n1, k) + 1):
        y = k - x
        if 0 <= y <= n2:
            pval += (math.comb(n1, x) * math.comb(n2, y)) / denom
    return min(1.0, pval)


def evaluate_anchor(
    mirror: Path,
    timeline: dict[str, list[tuple[str, str, str]]],
    anchor: str,
    blob_cache: dict[str, str],
) -> dict[str, Any]:
    """Run predictive-power cohort evaluation from historical date `anchor` forward to HEAD."""
    anchor_yr = int(anchor[:4])
    horizons = {
        "1y": f"{anchor_yr + 1}{anchor[4:]}",
        "3y": f"{anchor_yr + 3}{anchor[4:]}",
        "5y": f"{anchor_yr + 5}{anchor[4:]}",
        "all": "2026-12-31",
    }

    # Pass 1: collect all needed blob OIDs from local trees (instant, zero network!)
    plan = []
    missing_oids: list[str] = []
    for law, commits in sorted(timeline.items()):
        prior = [c for c in commits if c[0] <= anchor]
        if not prior:
            continue
        last_dt, last_sha, _ = prior[-1]
        later = [c for c in commits if c[0] > anchor]
        rm0, arts0 = list_law_blobs_at_commit(mirror, last_sha, law)
        for oid in ([rm0] if rm0 else []) + arts0:
            if oid not in blob_cache:
                missing_oids.append(oid)
        rm1, arts1 = (None, [])
        if later:
            rm1, arts1 = list_law_blobs_at_commit(mirror, commits[-1][1], law)
            for oid in ([rm1] if rm1 else []) + arts1:
                if oid not in blob_cache:
                    missing_oids.append(oid)
        plan.append((law, last_dt, later, rm0, arts0, rm1, arts1))

    if missing_oids:
        blob_cache.update(prefetch_blobs(mirror, missing_oids))

    records = []
    for law, last_dt, later, rm0, arts0, rm1, arts1 in plan:
        is_rep, text_t0 = _assemble_law_text(rm0, arts0, blob_cache)
        if is_rep or not text_t0.strip():
            continue

        flags_t0 = scan_text_at_date(law, text_t0, anchor)
        flagged_any = bool(flags_t0["refToInactive"] or flags_t0["staleName"])
        first_later_dt = later[0][0] if later else None

        rep_final = False
        repaired_repealed = 0
        repaired_stale = 0
        if later:
            rep_final, text_final = _assemble_law_text(rm1, arts1, blob_cache)
            if flagged_any:
                if rep_final:
                    repaired_repealed = len(flags_t0["refToInactive"])
                    repaired_stale = len(flags_t0["staleName"])
                else:
                    flags_final = scan_text_at_date(law, text_final, anchor)
                    repaired_repealed = len(flags_t0["refToInactive"] - flags_final["refToInactive"])
                    repaired_stale = len(flags_t0["staleName"] - flags_final["staleName"])

        records.append({
            "law": law,
            "t0_date": last_dt,
            "flagged_any": flagged_any,
            "flagged_repealed": sorted(flags_t0["refToInactive"]),
            "flagged_stale": sorted(flags_t0["staleName"]),
            "amended_after": bool(later),
            "first_later_date": first_later_dt,
            "repealed_by_end": rep_final,
            "repaired_repealed": repaired_repealed,
            "repaired_stale": repaired_stale,
        })

    # Compute horizon metrics
    horizon_stats = {}
    for hlabel, cutoff in horizons.items():
        fa = sum(1 for r in records if r["flagged_any"] and r["first_later_date"] and r["first_later_date"] <= cutoff)
        fn = sum(1 for r in records if r["flagged_any"] and not (r["first_later_date"] and r["first_later_date"] <= cutoff))
        ua = sum(1 for r in records if not r["flagged_any"] and r["first_later_date"] and r["first_later_date"] <= cutoff)
        un = sum(1 for r in records if not r["flagged_any"] and not (r["first_later_date"] and r["first_later_date"] <= cutoff))
        f_rate = fa / (fa + fn) if (fa + fn) else 0.0
        u_rate = ua / (ua + un) if (ua + un) else 0.0
        rr = (f_rate / u_rate) if u_rate > 0 else 0.0
        odds = ((fa * un) / (fn * ua)) if (fn > 0 and ua > 0) else 0.0
        pval = fisher_exact_one_sided(fa, fn, ua, un)
        horizon_stats[hlabel] = {
            "cutoff": cutoff,
            "flagged_amended": fa,
            "flagged_total": fa + fn,
            "flagged_rate": round(f_rate, 4),
            "unflagged_amended": ua,
            "unflagged_total": ua + un,
            "unflagged_rate": round(u_rate, 4),
            "relative_risk": round(rr, 3),
            "odds_ratio": round(odds, 3),
            "fisher_p_one_sided": round(pval, 6),
        }

    # Exact word-level repair rate among amended flagged statutes
    amended_flagged = [r for r in records if r["flagged_any"] and r["amended_after"]]
    total_flagged_tokens_in_amended = sum(len(r["flagged_repealed"]) + len(r["flagged_stale"]) for r in amended_flagged)
    total_repaired_tokens = sum(r["repaired_repealed"] + r["repaired_stale"] for r in amended_flagged)

    examples_repaired = [
        {
            "law": r["law"],
            "amended_date": r["first_later_date"],
            "repealed_by_end": r["repealed_by_end"],
            "flagged_repealed": r["flagged_repealed"],
            "flagged_stale": r["flagged_stale"],
            "repaired_count": r["repaired_repealed"] + r["repaired_stale"],
        }
        for r in amended_flagged
        if (r["repaired_repealed"] + r["repaired_stale"]) > 0
    ][:15]

    return {
        "anchor_date": anchor,
        "cohort_live_statutes": len(records),
        "flagged_statutes": sum(1 for r in records if r["flagged_any"]),
        "unflagged_statutes": sum(1 for r in records if not r["flagged_any"]),
        "horizons": horizon_stats,
        "word_level_repair_in_amended_flagged": {
            "amended_flagged_statutes": len(amended_flagged),
            "total_flagged_defect_types": total_flagged_tokens_in_amended,
            "repaired_or_repealed_defect_types": total_repaired_tokens,
            "repair_rate": round(total_repaired_tokens / total_flagged_tokens_in_amended, 4) if total_flagged_tokens_in_amended else 0.0,
        },
        "repaired_examples": examples_repaired,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mirror", type=Path, required=True, help="Path to lexifina/china-law checkout with git history")
    args = parser.parse_args()

    timeline = build_statute_commit_timeline(args.mirror)
    blob_cache: dict[str, str] = {}
    results = {
        "source_repo": "lexifina/china-law",
        "total_laws_in_history": len(timeline),
        "anchors": [evaluate_anchor(args.mirror, timeline, a, blob_cache) for a in ANCHORS],
    }

    out_json = ROOT / "reports" / "legislative_predictive_power.json"
    out_json.write_text(json.dumps(results, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")

    lines = [
        "# 基于 `lexifina/china-law` 立法史的修法预测力实证回测报告",
        "",
        "> 遵循 [`lexifina/awesome-formal-law/STANDARDS.md`](https://github.com/lexifina/awesome-formal-law/blob/main/STANDARDS.md) 第 5 节「Let the legislature act as referee」评测范式：将确定性静态扫描器回放到历史立法快照，检验被机器标红的法律在 1 年、3 年、5 年后被全国人大修订或废止的比例是否显著高于未标红基线，并追踪被修法律对标红词句的精确修复率。",
        "",
    ]
    for a in results["anchors"]:
        rep_stat = a["word_level_repair_in_amended_flagged"]
        lines.extend([
            f"## 历史锚点：`{a['anchor_date']}`（当时现行队列 {a['cohort_live_statutes']} 部：标红 {a['flagged_statutes']} 部 vs 未标红 {a['unflagged_statutes']} 部）",
            "",
            "| 观测窗口 | 标红法律修订/废止率 | 未标红基线修订/废止率 | 相对风险 (RR) | 优势比 (OR) | Fisher 单侧 $p$ 值 |",
            "|---|---:|---:|---:|---:|---:|",
        ])
        for hkey in ("1y", "3y", "5y", "all"):
            h = a["horizons"][hkey]
            lines.append(
                f"| `{hkey}` (至 `{h['cutoff']}`) | **{h['flagged_rate']*100:.1f}%** ({h['flagged_amended']}/{h['flagged_total']}) | "
                f"{h['unflagged_rate']*100:.1f}% ({h['unflagged_amended']}/{h['unflagged_total']}) | "
                f"**{h['relative_risk']:.2f}×** | {h['odds_ratio']:.2f} | `{h['fisher_p_one_sided']:.4f}` |"
            )
        lines.extend([
            "",
            f"- **精确词句修复率**：在后续实际获全国人大修订/废止的 **{rep_stat['amended_flagged_statutes']}** 部标红法律中，原先被机器检出的 **{rep_stat['total_flagged_defect_types']}** 项过时引用/过时机构名称缺陷里，有 **{rep_stat['repaired_or_repealed_defect_types']}** 项（**{rep_stat['repair_rate']*100:.1f}%**）在后续修法中被全国人大直接删除、替换或随整法重编消除。",
            "",
            "### 典型「机器历史预言 → 全国人大后续修复」实证样例",
            "",
            "| 法律名称 | 后续修法/废止日期 | 锚点日被机器标红的过时项 |",
            "|---|---|---|",
        ])
        for ex in a["repaired_examples"][:10]:
            items = [f"旧法《{x}》" for x in ex["flagged_repealed"]] + [f"旧机构「{x}」" for x in ex["flagged_stale"]]
            tag = "（随新法废止）" if ex["repealed_by_end"] else "（修订修复）"
            lines.append(f"| 《{ex['law']}》 | `{ex['amended_date']}` {tag} | {'、'.join(items)} |")
        lines.append("")

    out_md = ROOT / "reports" / "legislative_predictive_power.md"
    out_md.write_text("\n".join(lines), encoding="utf-8", newline="\n")
    print(json.dumps(results, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
