"""Show per-task public regression evidence. No Lean execution, scoring or agent comparison.

Use a trusted checkout for the existing downstream verifier. Imported observations,
including supplemental claims, remain reports even when their inputs match.

    python3 scripts/bench_evidence_view.py --probe probe.json --search search.json \
        --join join.json --tasks tasks.json --run run --base SHA --checkout CLEAN

Omit --base, --tasks and --run together to leave compilation missing. An optional
--supplement JSON array binds each claim to task_id, task_sha256, source and scope.
For kind=fixed, scope identifies the exact suite and outcome is passed or rejected.
For kind=equivalence provide statement. For kind=witness provide input, expected,
observed and domain (accepted_input, rejected_input or unknown). The last two kinds
use scope all_nat, valid or model. Scope is the sender's label. comparison_scope
binds a particular observation to a proof domain, without verifying either report.
For explicitly scoped model or valid supplements, require an accepted point and
the bound declaration as the call head. For the unguarded doubleWagePenaltyMonths
identity a Nat literal needs no validator. Compare result strings literally.
A conflict pauses that task, never the others.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import re
import subprocess
import sys

import leanlawbench_tasks as spec
import semantic_agent_runtime as rt
from semantic_survivor_cases import PROBES


def load(path):
    return rt.decode(path.read_bytes())


def verify_run(checkout, base, tasks, folder):
    """Use the original clean-checkout verifier, never a caller's summary JSON."""
    cmd = [sys.executable, "-B", "scripts/downstream_evidence.py", "verify",
           "--base", base, "--tasks", str(tasks.resolve()), "--run", str(folder.resolve())]
    proc = subprocess.run(cmd, cwd=checkout, capture_output=True)
    if proc.returncode:
        raise ValueError(proc.stderr.decode("utf-8", "replace").strip() or "run verification failed")
    report = rt.decode(proc.stdout)
    rt.require(report["verification"] == "record_consistency_only", "unexpected verification")
    return report


def fields(row, *names):
    return all(isinstance(row.get(k), str) and row[k].strip() for k in names)


def supplements(rows, pairs):
    """Explicit task binding and closed vocabulary. Repeated claims do not add tasks."""
    grouped = defaultdict(list)
    seen = set()
    rt.require(isinstance(rows, list), "expected supplemental array")
    for row in rows:
        rt.require(isinstance(row, dict) and fields(row, "task_id", "source", "scope", "kind"),
                   "missing supplemental provenance")
        key = row["task_id"]
        rt.require(key in pairs and row.get("task_sha256") == pairs[key]["task_sha256"],
                   "supplement task mismatch")
        kind = row["kind"]
        required = {"fixed": {"outcome"}, "equivalence": {"statement"},
                    "witness": {"input", "expected", "observed", "domain"}}
        rt.require(kind in required and set(row) == required[kind] | {
            "task_id", "task_sha256", "source", "scope", "kind"
        } and fields(row, *required[kind]), "invalid supplemental claim")
        if kind == "fixed":
            rt.require(row["outcome"] in ("passed", "rejected"), "invalid fixed outcome")
        else:
            rt.require(row["scope"] in ("valid", "all_nat", "model"), "unknown scope")
        if kind == "witness":
            rt.require(row["domain"] in ("accepted_input", "rejected_input", "unknown")
                       and row["expected"] != row["observed"], "invalid witness")
        digest = spec.digest(row)
        if digest not in seen:
            grouped[key].append(dict(row, evidence_sha256=digest, verification="reported"))
            seen.add(digest)
    return grouped


def comparison_scope(declaration, point):
    """Only compare the exact input form supported by the relevant contract."""
    name, _, arg = point["input"].partition(" ")
    if name != declaration or not arg.strip():
        return None
    domain = point["domain"]
    if (declaration == "doubleWagePenaltyMonths" and domain != "rejected_input"
            and point["scope"] in (None, "all_nat")
            and all(re.fullmatch(r"0|[1-9][0-9]*", v)
                    for v in (arg, point["expected"], point["observed"]))):
        return "all_nat"
    if domain == "accepted_input":
        if declaration == "specialAdditionalTotalFen" and point["scope"] is None:
            return "valid"
        if point["scope"] in ("valid", "model"):
            return point["scope"]
    return None


def point_conflicts(points):
    """Same task, exact expression. Unknown applicability is not a contrary claim."""
    for a, b in combinations(points, 2):
        if a["input"] != b["input"]:
            continue
        different = [k for k in ("expected", "observed") if a[k] != b[k]]
        if {a["domain"], b["domain"]} == {"accepted_input", "rejected_input"}:
            different.append("domain")
        if different:
            yield dict(input=a["input"], fields=different,
                       evidence=[a["evidence_sha256"], b["evidence_sha256"]])


def observations(probe, search, extra):
    """Keep distinct points. A rejected input says nothing about the next point."""
    witnesses, proofs, fixed, missing = [], [], [], []
    contract = PROBES[probe["fingerprint"]]

    def claim(source, row, **values):
        return dict(source=source, scope=row.get("scope"), evidence_sha256=spec.digest(row),
                    verification="reported", **values)

    def witness(source, row, domain):
        if not fields(row, "input", "expected", "observed") or row["expected"] == row["observed"]:
            missing.append(source + ":incomplete_witness")
            return
        witnesses.append(claim(source, row, input=row["input"], expected=row["expected"],
                               observed=row["observed"], domain=domain))

    verdict = probe["verdict"]
    if verdict in ("equivalent", "outside_valid_only"):
        required_scope = "all_nat" if verdict == "equivalent" else "outside_valid"
        if (probe.get("scope") == contract.scope == required_scope and
                probe.get("control") == contract.control and contract.control and
                probe.get("input") == contract.expression and probe.get("expected") == contract.expected):
            proofs.append(claim("probe", probe, kind="equivalence", statement=contract.control,
                                comparison_scope="valid" if required_scope == "outside_valid" else "all_nat"))
        else:
            missing.append("probe:unbound_proof_scope")
    if verdict in ("changed", "outside_valid_only"):
        outside = verdict == "outside_valid_only" and bool(proofs)
        witness("probe", probe, "rejected_input" if outside else "unknown")

    status = search["status"]
    if status in ("strengthened", "witness_only", "rejected_input"):
        domain = search.get("domain", "unknown")
        if (domain not in ("accepted_input", "rejected_input", "unknown") or
                (status == "rejected_input") != (domain == "rejected_input") or
                (domain != "unknown" and not fields(search, "validator"))):
            missing.append("search:inconsistent_domain")
            domain = "unknown"
        if domain != "unknown":
            # The historical search grammar currently emits just this validator.
            validator, _, arg = search["validator"].partition(" ")
            if (search["declaration"] != "specialAdditionalTotalFen" or
                    validator != "SpecialAdditionalDeductions.valid" or not arg.strip() or
                    search.get("input") != "specialAdditionalTotalFen " + arg):
                missing.append("search:validator_input_mismatch")
                domain = "unknown"
        witness("search", search, domain)
    if status == "strengthened":
        if fields(search, "theorem", "refutation"):
            proofs.append(claim("search", search, kind="generated_regression", comparison_scope=None,
                                statement=search["theorem"], refutation=search["refutation"]))
        else:
            missing.append("search:missing_regression")
    for row in extra:
        {"witness": witnesses, "equivalence": proofs, "fixed": fixed}[row["kind"]].append(row)

    for point in witnesses:
        point["comparison_scope"] = comparison_scope(probe["declaration"], point)
    conflicts = []
    for proof in proofs:
        if proof["kind"] == "equivalence":
            for point in witnesses:
                scope = proof.get("comparison_scope", proof["scope"])
                if scope and point["comparison_scope"] == scope:
                    conflicts.append(dict(scope=scope, proof=proof["evidence_sha256"],
                                          witness=point["evidence_sha256"]))
    conflicts.extend(point_conflicts(witnesses))
    for label in sorted({r["scope"] for r in fixed}):
        rows = [r for r in fixed if r["scope"] == label]
        if len({r["outcome"] for r in rows}) > 1:
            conflicts.append(dict(scope=label, fixed=[r["evidence_sha256"] for r in rows]))
    return dict(behavior=dict(verification="reported", probe=verdict, search=status, tested=search.get("tested"),
                              probe_scope=probe.get("scope"), witnesses=witnesses),
                domain=dict(verification="reported", validator=search.get("validator"),
                            reported_search_domain=search.get("domain"),
                            accepted=[w["evidence_sha256"] for w in witnesses
                                      if w["domain"] == "accepted_input"],
                            rejected=[w["evidence_sha256"] for w in witnesses
                                      if w["domain"] == "rejected_input"]),
                proofs=proofs, fixed=dict(verification="reported" if fixed else "missing", claims=fixed),
                missing=missing, conflicts=conflicts, statistics="paused" if conflicts else "not_computed")


def compilation(name, report):
    if report is None:
        return dict(local=None, downstream=None, verification="missing")
    row = report["records"][name]
    local, checks = row["checks"][:1], row["checks"][1:]
    return dict(verification=report["verification"], run_id=report["run_id"],
                record_sha256=report["references"][name + ".json"],
                local=local[0] if local else None,
                downstream=dict(status=row["status"], reason=row["reason"], baseline=row["baseline"],
                                planned=len(checks) + len(row["skipped"]), checks=checks,
                                skipped=row["skipped"], gaps=row["gaps"]))


def view(tasks, probe, search, joined, extra, report=None):
    computed = spec.join(tasks, probe, search)
    rt.require(rt.encode(joined) == rt.encode(computed), "join mismatch")
    pairs = spec.index(computed["pairs"])
    by_task = supplements(extra, pairs)
    probes = {r["id"]: r for r in probe["cases"]}
    searches = {r["id"]: r for r in search["cases"]}
    rows = []
    for key, pair in pairs.items():
        name = key.split("/", 1)[1]
        p, s = probes[name], searches[name]
        rows.append(dict(**pair, target=tasks[key]["target"], reported_local=p.get("existing"),
                         compilation=compilation(name, report),
                         **observations(p, s, by_task[key])))
    return dict(schema="bench-evidence-view/0.1-draft", alignment=computed["verification"],
                join_sha256=spec.digest(computed), property_control_excluded=computed["property_control_excluded"],
                run_id=report["run_id"] if report else None, tasks=rows,
                paused=[row["task_id"] for row in rows if row["conflicts"]])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("probe", "search", "join"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--supplement", type=Path)
    parser.add_argument("--checkout", type=Path, default=Path.cwd(), help="trusted clean verifier checkout")
    parser.add_argument("--base")
    parser.add_argument("--tasks", type=Path)
    parser.add_argument("--run", type=Path)
    args = parser.parse_args()
    try:
        tasks = spec.catalog("mutation")
        report = None
        if any(v is not None for v in (args.base, args.tasks, args.run)):
            rt.require(args.base and args.tasks and args.run, "supply --base, --tasks and --run together")
            spec.validate(load(args.tasks), tasks)
            report = verify_run(args.checkout, args.base, args.tasks, args.run)
        result = view(tasks, load(args.probe), load(args.search), load(args.join),
                      load(args.supplement) if args.supplement else [], report)
        result["base"] = args.base
        print(rt.encode(result))
    except (ValueError, KeyError, TypeError, OSError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
