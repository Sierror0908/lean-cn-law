#!/usr/bin/env python3
"""离线回查同主体张力候选，仅定位证据，不判断法律冲突。

    lake build CnLawNational
    python scripts/national_tension_evidence.py > evidence.jsonl

An optional JSONL path selects a subset from the same pinned edition. Each
original object gains candidate_id, pinned_mirror_commit, as_of_date and
evidence_a/b. Each side lists every match, including ambiguous rules.
Statuses are unique, ambiguous or missing. line_no marks the start of the
section in the mirror, idx is zero-based. Output is sorted by candidate_id.
The input must use the same edition as the compiled library. Original rows
without version fields cannot independently attest to their edition.
"""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
CANDIDATES = ROOT / "results/national_300_norms/norm_tension_candidates.jsonl"
REPORTS = ROOT / "reports"
VERSION = ("pinned_mirror_commit", "as_of_date")


def canonical(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False)


def distinct_fields(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON field")
    return obj


def compiled_items(statutes):
    build = subprocess.run(["lake", "build", "CnLawNormVerify.NationalTensionEvidence"], cwd=ROOT,
                           capture_output=True, encoding="utf-8")
    if build.returncode:
        raise ValueError("Lean evidence tool build failed:\n" + build.stdout + build.stderr)
    source = "import CnLawNormVerify.NationalTensionEvidence\nopen CnLawNormVerify.NationalTensionEvidence\n#eval emitHeader\n"
    calls = []
    for law in statutes:
        module = law["module"]
        if not re.fullmatch(r"CnLawNational\.S\.[A-Za-z]+\.S[0-9]{3}", module):
            raise ValueError(f"invalid statute module: {module}")
        norms = module.replace(".S.", ".N.")
        calls.append(f"#eval dumpRules {module}.statute {module}.sha256 {norms}.items")
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=ROOT, input=source + "\n".join(calls) + "\n",
        stdout=subprocess.PIPE, encoding="utf-8",
    )
    if result.returncode:
        errors = [line for line in result.stdout.split("\n") if not line.startswith("{")]
        raise ValueError("Lean query failed (build CnLawNational first)\n" + "\n".join(errors[:12]))
    return (json.loads(line) for line in result.stdout.split("\n") if line)


def key(law_id, actor, norm):
    # screen_tensions groups by national_norm_extract.norm_ws, but stores A's original who.
    who = re.sub(r"[\s\u3000\u00a0\u200b]+", "", actor)
    return law_id, norm["article"], norm["para"], who, norm["kind"], norm["what"], norm["quote"]


def build_index(skeleton, coverage, records):
    version = next(records, None)
    if any(version != {k: report[k] for k in VERSION} for report in (skeleton, coverage)):
        raise ValueError("national edition mismatch")
    laws = {s["law_id"]: s for s in skeleton["statutes"]}
    seen = set()
    index = defaultdict(list)
    law = None
    locations = set()
    rule_count = 0
    for row in records:
        if "location" not in row:
            law_id = row["law_id"]
            law = laws[law_id]
            if law_id in seen or row != {k: law[k] for k in ("law_id", "title_zh", "sha256", "effective_date")}:
                raise ValueError(f"statute mismatch: {law_id}")
            seen.add(law_id)
            continue
        loc = row["location"]
        if not law or loc["law_id"] != law["law_id"] or not re.fullmatch("[1-9][0-9]*", loc["path"]):
            raise ValueError(f"invalid rule location: {loc}")
        position = (loc["law_id"], loc["article"], loc["path"])
        if position in locations or not row["rules"]:
            raise ValueError(f"duplicate or empty rule item: {position}")
        locations.add(position)
        for rule in row["rules"]:
            rule_count += 1
            match = {**loc, "para": int(loc["path"]), **rule,
                     "sha256": law["sha256"], "effective_date": law["effective_date"]}
            index[key(loc["law_id"], rule["who"], match)].append(match)
    totals = coverage["totals"]
    if (seen != laws.keys() or len(seen) != totals["statutes_total"]
            or len(locations) != totals["paragraphs_covered"] or rule_count != totals["norms_compiled"]):
        raise ValueError("incomplete national rule index")
    return version, laws, index


def evidence(candidate, version, laws, index):
    if not isinstance(candidate, dict):
        raise ValueError("expected candidate object")
    if any(k in candidate for k in ("candidate_id", "evidence_a", "evidence_b")):
        raise ValueError("expected original candidate")
    if any(candidate.get(k, v) != v for k, v in version.items()):
        raise ValueError("candidate edition mismatch")
    law_id, actor = candidate["law_id"], candidate["actor"]
    law = laws.get(law_id)
    if law and any(candidate[k] != law[k] for k in ("title_zh", "department")):
        raise ValueError(f"candidate statute mismatch: {law_id}")
    result = dict(candidate, **version, candidate_id=sha256(canonical(candidate).encode("utf-8")).hexdigest())
    for side in ("a", "b"):
        norm = candidate["norm_" + side]
        if (type(norm["para"]) is not int or norm["para"] < 1
                or not re.fullmatch(r"0|[1-9][0-9]*(?:_[1-9][0-9]*)?", norm["article"])
                or not all(isinstance(s, str) and s.strip() for s in
                           (actor, law_id, norm["kind"], norm["what"], norm["quote"]))):
            raise ValueError(f"invalid norm_{side}")
        matches = sorted(index.get(key(law_id, actor, norm), []), key=canonical)
        status = "missing" if not matches else "unique" if len(matches) == 1 else "ambiguous"
        result["evidence_" + side] = {"status": status, "matches": matches}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("candidates", type=Path, nargs="?", default=CANDIDATES)
    args = parser.parse_args()
    try:
        skeleton = json.loads((REPORTS / "national_300_skeleton_index.json").read_bytes())
        coverage = json.loads((REPORTS / "national_300_norm_coverage.json").read_bytes())
        lookup = build_index(skeleton, coverage, compiled_items(skeleton["statutes"]))
        rows = {}
        with args.candidates.open(encoding="utf-8") as stream:
            for number, line in enumerate(stream, 1):
                try:
                    row = evidence(json.loads(line, object_pairs_hook=distinct_fields), *lookup)
                    if row["candidate_id"] in rows:
                        raise ValueError("duplicate candidate")
                    rows[row["candidate_id"]] = canonical(row)
                except (KeyError, TypeError, ValueError, AttributeError) as error:
                    raise ValueError(f"{args.candidates}:{number}: {error}") from error
        expected = coverage["totals"]["norm_tension_candidates"]
        if not rows or (args.candidates.samefile(CANDIDATES) and len(rows) != expected):
            raise ValueError("empty or incomplete candidate file")
        sys.stdout.buffer.write("".join(rows[k] + "\n" for k in sorted(rows)).encode("utf-8"))
    except (OSError, KeyError, TypeError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
