"""Generate and refute candidate regression theorems in a trusted Lean checkout."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import hashlib
import json
import re
import subprocess
import sys

import semantic_mutation_check as engine
from semantic_agent_domains import NAMESPACES, Slice, points, query, slices
from verify import verify_axiom_output_allowlist


@dataclass(frozen=True)
class Task:
    name: str
    namespace: str
    source: str
    edit: engine.MutantSpec


def sha(source: str) -> str:
    return hashlib.sha256(source.encode()).hexdigest()


def tasks(data: dict, extra: bool) -> list[Task]:
    """Rebuild edits from trusted modules, never execute snippets from JSON."""
    errors = engine.validate_benchmark_payload(data)
    if errors:
        raise ValueError("; ".join(errors))
    paths = {b.dept_slug: b.module_rel for b in engine.BENCHMARK_MODULES}
    result = []
    for module in data["modules"]:
        rows = module["mutants"]
        names = {r["decl_name"] for r in rows if r["status"] == "SURVIVED"}
        if not names:
            continue
        slug = module["dept_slug"]
        path = paths[slug]
        if slug not in NAMESPACES or module["module_rel"] != path:
            raise ValueError(f"Unsupported module: {slug}")
        source = (engine.ROOT / path).read_bytes().decode()
        if sha(source) != module["module_sha256"]:
            raise ValueError(f"Source drift: {path}")
        _, edits = engine.generate_mutants_for_source(source, path)
        batch = engine.select_stratified_mutants(
            edits, data["selection_policy"]["max_mutants_per_module"], id_prefix=slug)
        if len(batch) != len(rows) or len({e.fingerprint for e in edits}) != len(edits):
            raise ValueError(f"Ambiguous or changed selection: {path}")
        for row, edit in zip(rows, batch):
            if (any(row[k] != getattr(edit, k) for k in
                    ("fingerprint", "mutant_id", "decl_name", "line", "operator", "sub_operator"))
                    or any(row[k] != engine._compact_snippet(getattr(edit, k)) for k in
                           ("original", "replacement"))):
                raise ValueError(f"Edit drift: {edit.mutant_id}")
            if not extra and row["status"] == "SURVIVED":
                result.append(Task(edit.mutant_id, NAMESPACES[slug], source, edit))
        if extra:
            seen = {e.fingerprint for e in batch}
            for e in edits:
                if e.decl_name in names and e.fingerprint not in seen:
                    result.append(Task(f"{slug}-{e.fingerprint}", NAMESPACES[slug], source, e))
    return result


def lean(source: str) -> tuple[int, str]:
    try:
        proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=engine.ROOT, input=source,
                              text=True, encoding="utf-8", timeout=90, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
    except subprocess.TimeoutExpired:
        return 124, "Lean timeout"
    return proc.returncode, proc.stdout.strip()


def observations(log: str, groups: list[Slice], definition: str) -> list[list[str]]:
    decoder = json.JSONDecoder()
    out = []
    for group in groups:
        values, end = decoder.raw_decode(log)
        if (not isinstance(values, list) or len(values) != len(points(group.axis, definition))
                or any(type(x) is not int or x < 0 for x in values)):
            raise ValueError("Invalid observation vector")
        try:
            out.append([group.output(n) for n in values])
        except IndexError as exc:
            raise ValueError("Invalid constructor index") from exc
        log = log[end:].lstrip()
    if log:
        raise ValueError("Unexpected output after observations")
    return out


@dataclass(frozen=True)
class Rule:
    statement: str
    tactic: str
    arguments: str


def fact(group: Slice, x: str, value: str) -> str:
    term = group.at(x)
    if group.result == "Prop":
        return term if value == "True" else f"¬ ({term})"
    return f"{term} = {value}"


def feedback_bounds(log: str, witness: int) -> list[str]:
    """Use only simple one-variable omega hints. Never splice a diagnostic into Lean."""
    lo, hi = 0, None
    for block in log.split("a possible counterexample may satisfy the constraints\n")[1:]:
        hint = re.match(r"  (.{1,80})\nwhere\n a := ↑x(?:\n|$)", block)
        if not hint:
            continue
        line = hint[1]
        interval = re.fullmatch(r"([0-9]+) ≤ a ≤ ([0-9]+)", line)
        lower = re.fullmatch(r"a ≥ ([0-9]+)", line)
        if interval and int(interval[2]) < witness:
            lo = max(lo, int(interval[2]) + 1)
        elif interval or lower:
            start = int((interval or lower)[1])
            if start > witness:
                hi = start - 1 if hi is None else min(hi, start - 1)
    if hi == lo:
        return []
    return ([f"{lo} ≤ x"] if lo else []) + ([f"x ≤ {hi}"] if hi is not None else [])


def rules(group: Slice, xs: list[str], ys: list[str], i: int):
    """Try a total law first. On proof failure infer supported adjacent regions."""
    axis = group.axis
    domain = [group.valid.replace("$", "x") + " = true"] if group.valid else []
    if axis != "Nat":
        branches = " ".join(f"| {x} => {y}" for x, y in zip(xs, ys))
        guard = ""
        args = f"({xs[i]} : {axis})"
        tactic = "intro x; cases x <;> decide"
        if axis == "ContractKind":
            guard = "(∀ m, x ≠ .fixedTerm m) → "
            branches += " | .fixedTerm _ => 0"
            args += " (by intro m; simp)"
            tactic = "intro x h; cases x <;> first | decide | exact (h _ rfl).elim"
        body = fact(group, "x", f"(match x with {branches})")
        yield Rule(f"∀ x : {axis}, {guard}" + " → ".join([*domain, body]),
                   tactic, args + " (by decide)" * len(domain))
        return

    name = group.template.split()[0]
    defs = name + (", " + group.unfold if group.unfold else "")
    proof = f"simp [{defs}] <;> (repeat' split) <;> omega"
    def region(rhs, bounds, prefix=""):
        bounds = domain + bounds
        goal = " → ".join([*bounds, fact(group, "x", rhs)])
        return Rule("∀ x : Nat, " + goal, "intro x; " + "intro; " * len(bounds) + prefix + proof,
                    xs[i] + " (by decide)" * len(bounds))

    diagnostic = yield region(ys[i], [])
    hints = feedback_bounds(diagnostic or "", int(xs[i]))
    if hints:
        yield region(ys[i], hints)
    # An isolated boolean result can characterize the whole slice. Guarding
    # the claim by x = witness would just repackage a point observation.
    if group.result == "Bool" and ys.count(ys[i]) == 1:
        op = "=" if ys[i] == "true" else "≠"
        yield region(f"decide (x {op} {xs[i]})", [], "apply Bool.eq_iff_iff.mpr; ")
    if group.result == "Nat" and "100" in xs:
        rate = int(ys[xs.index("100")])
        if 0 < rate < 100 and all(int(y) == int(x) * rate // 100 for x, y in zip(xs, ys)):
            yield region(f"x * {rate} / 100", [])

    # Fit a constant or an integer slope using neighbours on either side.
    # Explicit guards describe the proposed interval, never a change to the model.
    ns = list(map(int, xs))
    slopes = [0]
    if group.result == "Nat":
        for j in (i + 1, i - 1):
            if 0 <= j < len(ns) and abs(ns[j] - ns[i]) == 1:
                slopes.append((int(ys[j]) - int(ys[i])) * (ns[j] - ns[i]))
    for slope in dict.fromkeys(slopes):
        if slope < 0:
            continue
        rhs = ys[i]
        if slope:
            offset = int(ys[i]) - slope * ns[i]
            rhs = "x" if slope == 1 else f"{slope} * x"
            if offset:
                rhs += f" {'+' if offset > 0 else '-'} {abs(offset)}"

        def fits(j):
            if not slope:
                return ys[j] == ys[i]
            return int(ys[j]) == max(0, slope * ns[j] + offset)

        lo = hi = i
        while lo > 0 and fits(lo - 1):
            lo -= 1
        while hi + 1 < len(ns) and fits(hi + 1):
            hi += 1
        if lo == hi:
            continue
        bounds = []
        if lo:
            bounds.append(f"{ns[lo]} ≤ x")
        if hi < len(ns) - 1:
            bounds.append(f"x ≤ {ns[hi]}")
        if not bounds and not slope:
            continue
        if slope or bounds != hints:
            yield region(rhs, bounds)


def certify(source: str, claims: dict[str, str]) -> tuple[bool, str]:
    block = "\n".join(f"theorem {k} : {v}\n#print axioms {k}" for k, v in claims.items())
    rc, log = lean(source + "\n" + block + "\n")
    if rc:
        if rc != 1 or not re.search(r"(?m)^<stdin>:\d+:\d+: error:", log):
            raise RuntimeError(f"Lean verification failed ({rc}): {log[:300]}")
        return False, log[:1200]
    verify_axiom_output_allowlist(log, set(claims))
    return True, log


def solve(task: Task) -> dict:
    e, source = task.edit, task.source
    mutant = engine.apply_mutant(source, e)
    row = dict(id=task.name, fingerprint=e.fingerprint, module=e.module_rel, line=e.line,
               declaration=e.decl_name, source_sha256=sha(source), mutant_sha256=sha(mutant),
               before=e.original, after=e.replacement, namespace=task.namespace, attempts=[])

    def stop(stage, log, status="inconclusive"):
        return dict(row, status=status, stage=stage, diagnostic=log[:500])

    groups = slices(e.decl_name)
    definition = engine.mask_lean_source("\n".join(source.splitlines()[e.decl_start_line - 1:e.decl_end_line]))
    validators = {j: Slice(g.valid, g.axis, "Bool") for j, g in enumerate(groups) if g.valid}
    probes = [*groups, *validators.values()]
    search = query(probes, definition)
    suffix = f"\nopen {task.namespace}\n"
    matrices = []
    for stage, text in (("original", source), ("mutant", mutant)):
        rc, log = lean(text + suffix + search + "\n")
        if rc:
            if stage == "mutant" and rc == 1:
                result, _, _, killed, _ = engine.classify_compile_result(
                    rc, log, e, engine.parse_declarations(source),
                    line_delta=e.replacement.count("\n") - e.original.count("\n"))
                if result == "KILLED" and killed:
                    return dict(row, status="existing_rejection", rejected_by=killed)
            return stop(stage, log)
        matrices.append(observations(log, probes, definition))

    original, changed = matrices
    if original[len(groups):] != changed[len(groups):]:
        return stop("validator", "Input domain changed between models")
    validity = dict(zip(validators, original[len(groups):]))
    original, changed = original[:len(groups)], changed[:len(groups)]
    row["tested"] = sum(map(len, original))
    # Prefer a witness on a non-singleton plateau if one exists.
    def priority(pair):
        j, i = pair
        ys = original[j]
        isolated = groups[j].axis == "Nat" and not any(
            0 <= k < len(ys) and ys[k] == ys[i] for k in (i - 1, i + 1))
        return (j in validity and validity[j][i] == "false", isolated)

    diff = min(((j, i) for j, (a, b) in enumerate(zip(original, changed))
                for i, (u, v) in enumerate(zip(a, b)) if u != v), key=priority, default=None)
    if diff is None:
        return stop("search", "Bounded search exhausted. Equivalence unknown.", "no_witness")

    j, i = diff
    group = groups[j]
    xs = points(group.axis, definition)
    x, a, b = xs[i], original[j][i], changed[j][i]
    tactic = "decide" if group.result != "Prop" else f"unfold {e.decl_name}; decide"
    target = fact(group, x, a)
    proof = f"{target} := by {tactic}"
    counter = f"({fact(group, x, b)}) ∧ ¬ ({target}) := by {tactic}"
    if group.valid:
        valid = group.valid.replace("$", x)
        row["validator"] = valid
        bit = validity[j][i]
        label = "agentValid" if bit == "true" else "agentInvalid"
        for text in (source, mutant):
            ok, log = certify(text + suffix, {label: f"{valid} = {bit} := by decide"})
            if not ok:
                return stop("validator", log)
        row["domain"] = "accepted_input" if bit == "true" else "rejected_input"

    ok, log = certify(source + suffix, {"agentOriginal": proof})
    if not ok:
        return stop("original_witness", log)
    ok, log = certify(mutant + suffix, {"agentDifference": counter})
    if not ok:
        return stop("mutant_witness", log)
    row.update(input=group.at(x), expected=a, observed=b, original_proof=proof, counterexample=counter)
    if row.get("domain") == "rejected_input":
        return dict(row, status="rejected_input")
    proposals = rules(group, xs, original[j], i)
    candidate = next(proposals)
    while candidate:
        name = "regression_" + e.fingerprint
        theorem = f"{candidate.statement} := by\n  {candidate.tactic}"
        ok, log = certify(source + suffix, {name: theorem})
        if not ok:
            row["attempts"].append(dict(stage="generalize", statement=candidate.statement, error=log))
            try:
                candidate = proposals.send(log)
            except StopIteration:
                break
            continue
        negation = (f"¬ ({candidate.statement}) := by\n  intro h\n"
                    f"  exact (by {tactic} : ¬ ({target})) (h {candidate.arguments})")
        ok, log = certify(mutant + suffix, {"agentRefutation": negation})
        if not ok:
            row["attempts"].append(dict(stage="refute", statement=candidate.statement, error=log))
            candidate = next(proposals, None)
            continue
        return dict(row, status="strengthened", theorem=f"theorem {name} : {theorem}",
                    refutation=f"theorem agentRefutation : {negation}")
    return dict(row, status="witness_only")


def run(task: Task) -> dict:
    try:
        return solve(task)
    except (OSError, ValueError, RuntimeError) as exc:
        return dict(id=task.name, status="inconclusive", diagnostic=str(exc)[:500])


def bundle(rows: list[dict]) -> str:
    """Export only verified suggestions from this run. Replay imports as a final gate."""
    unique = {}
    for row in rows:
        if row["status"] == "inconclusive":
            raise ValueError(f"Incomplete verification: {row['id']}. Inspect the JSON report.")
        if row["status"] == "strengthened":
            body = row["theorem"].split(" : ", 1)[1]
            unique.setdefault((row["module"], body), []).append(row)
    if not unique:
        raise ValueError("No verified theorem to export")
    imports = sorted({engine._module_name_from_rel(module) for module, _ in unique})
    lines = [f"import {module}" for module in imports]
    names = set()
    for group in unique.values():
        row = group[0]
        name = "regression_" + row["fingerprint"]
        names.add(name)
        lines += ["", "-- " + ", ".join(r["id"] for r in group), "section",
                  "open " + row["namespace"], row["theorem"], "#print axioms " + name, "end"]
    source = "\n".join(lines) + "\n"
    rc, log = lean(source)
    if rc:
        raise ValueError(f"Bundle failed. Build the original modules before exporting. {log[:400]}")
    verify_axiom_output_allowlist(log, names)
    return source


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", action="append", help="repeatable ID, see --list")
    parser.add_argument("--extra", action="store_true", help="non-benchmark edits in the same declarations")
    parser.add_argument("--jobs", type=int, choices=range(1, 9), default=2)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--list", action="store_true")
    mode.add_argument("--emit-lean", action="store_true", help="recheck and print a deduplicated Lean file")
    args = parser.parse_args(argv)
    try:
        raw = engine.OUT_JSON.read_bytes()
        cases = tasks(json.loads(raw), args.extra)
        if args.case:
            cases = [c for c in cases if c.name in args.case]
            if len(cases) != len(args.case):
                parser.error("Duplicate or unknown ID. See --list.")
        if args.list:
            for task in cases:
                print(task.name, task.edit.decl_name, task.edit.fingerprint)
            return 0
        version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=engine.ROOT,
                                          encoding="utf-8", timeout=90).strip()
        pin = (engine.ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
        if not version.startswith(f"Lean (version {pin},"):
            raise ValueError(f"Expected Lean {pin}, got {version}")
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        parser.error(str(exc))
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = list(pool.map(run, cases))
    if args.emit_lean:
        try:
            sys.stdout.buffer.write(bundle(rows).encode())
        except (OSError, RuntimeError, ValueError) as exc:
            parser.error(str(exc))
        return 0
    result = dict(schema_version=1, lean_version=version, benchmark_sha256=hashlib.sha256(raw).hexdigest(),
                  cohort="extra" if args.extra else "historical", scope="module_local",
                  counts=dict(Counter(r["status"] for r in rows)), cases=rows)
    sys.stdout.buffer.write((json.dumps(result, ensure_ascii=False, indent=2) + "\n").encode())
    return int("inconclusive" in result["counts"])


if __name__ == "__main__":
    raise SystemExit(main())
