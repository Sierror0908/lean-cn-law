"""Collect or verify one LeanLawBench direct-import run. No score or external dispatch."""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import asdict
from functools import lru_cache
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import tempfile

import leanlawbench_tasks as spec
import semantic_agent_runtime as rt
import semantic_mutation_check as engine

ROOT = spec.ROOT
PROTOCOL = "leanlawbench/direct-import/1"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def same(actual, expected, label):
    require(rt.encode(actual) == rt.encode(expected), label)


def canonical(obj):
    return (rt.encode(obj) + "\n").encode()


def read(path):
    raw = path.read_bytes()
    obj = rt.decode(raw)
    require(raw == canonical(obj), f"noncanonical record: {path.name}")
    return obj


def checkout(base):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=ROOT).strip()

    require(re.fullmatch("[a-f0-9]{40}", base) and
            git("rev-parse", "--verify", "HEAD^{commit}").decode() == base, "wrong base")
    require(not git("status", "--porcelain=v1", "--untracked-files=all"), "dirty checkout")


def module(path):
    return path[:-5].replace("/", ".")


def dependency_plan(groups):
    """Trace project imports, excluding aggregate roots from the direct consumer set."""
    hashes = {}
    unsupported = set()

    @lru_cache(None)
    def imports(path):
        raw = (ROOT / path).read_bytes()
        hashes[path] = sha(raw)
        found = []
        masked = engine.mask_lean_source(raw.decode())
        for line in masked.splitlines():
            match = re.match(r"^\s*((?:(?:public|meta|private)\s+)*)import\s+(.+)", line)
            if not match:
                continue
            if match[1]:
                unsupported.add(path)
            for name in match[2].split():
                if name.startswith("CnLaw"):
                    rel = name.replace(".", "/") + ".lean"
                    if not (ROOT / rel).is_file():
                        unsupported.add(path)
                    else:
                        found.append(rel)
        return found

    def trace(path, target, issues, seen, route):
        if path == target and len(route) > 1:
            issues.append(["indirect", *route, path])
        if path in seen:
            return
        seen.add(path)
        for dep in imports(path):
            trace(dep, target, issues, seen, route + [path])
        if path in unsupported:
            issues.append(["unsupported_import", path])

    # The upstream scanner recognises plain imports only. Flag qualified imports
    # even when the file is absent from its returned plan.
    qualified = []
    for folder in ("CnLaw", "CnLawNormVerify", "scripts/judgments"):
        for path in (ROOT / folder).rglob("*.lean"):
            text = path.read_text(encoding="utf-8")
            pattern = r"(?m)^\s*(?:(?:public|meta|private)\s+)+import\s+([^\n]+)"
            if "import" in text and re.search(r"\b(?:public|meta|private)\b", text):
                for names in re.findall(pattern, engine.mask_lean_source(text)):
                    qualified.append((path.relative_to(ROOT).as_posix(), names.split()))

    for target, group in groups.items():
        gaps = group["gaps"] = [["unchecked", path] for path in group["unchecked"]]
        for path, names in qualified:
            if module(target) in names:
                gaps.append(["unsupported_import", path])
        trace(target, target, gaps, set(), [])
        for consumer in group["planned"]:
            require(target in imports(consumer), f"import drift: {consumer}")
            # A direct edge must not hide another route to the same target.
            for dep in imports(consumer):
                if dep != target:
                    trace(dep, target, gaps, set(), [consumer])
            if consumer in unsupported:
                gaps.append(["unsupported_import", consumer])
    return hashes


def prepare(rows):
    plan = spec.downstream_plan(rows)
    cases = spec.replay.benchmark_cases(rt.decode(engine.OUT_JSON.read_bytes()))
    edits = {"semantic_mutation/" + c.name: c.edit for c in cases}
    require(set(edits) == set(spec.index(rows)), "selection drift")
    sources = dependency_plan(plan["modules"])
    plan["sources"] = sources
    plan["scripts"] = {p.name: sha(p.read_bytes()) for p in
                       (Path(__file__), Path(engine.__file__), Path(spec.__file__))}
    plan["targets"] = sorted(module(p) for p in sources if not p.startswith("scripts/"))
    return plan, edits


def _native(path: Path) -> Path:
    path = path.resolve(strict=True)
    fs = subprocess.check_output(
        ["findmnt", "-n", "-o", "FSTYPE", "--target", str(path)], text=True
    ).strip()
    if fs not in {"ext2", "ext3", "ext4", "xfs", "btrfs", "tmpfs", "zfs"}:
        raise ValueError(f"unverified Linux filesystem: {path} ({fs})")
    return path


class Compiler:
    """One clean dependency build. Each baseline or mutant gets its own library."""

    def __init__(self, out: Path, timeout: int):
        if sys.platform != "linux" or not Path("/proc/self/maps").is_file():
            raise ValueError("collect requires native Linux or WSL2 with /proc")
        _native(ROOT)
        parent = _native(out.parent)
        if out.exists():
            _native(out)
        if ":" in str(parent) or "\n" in str(parent):
            raise ValueError("output parent cannot be represented in LEAN_PATH or /proc/maps")
        self.tmp = tempfile.TemporaryDirectory(prefix="downstream-", dir=parent)
        self.work = Path(self.tmp.name)
        self.src = self.work / "src"
        self.lib = self.src / ".lake/build/lib/lean"
        self.timeout = timeout
        self.targets = {}
        self.env = {k: v for k, v in os.environ.items()
                    if not k.startswith(("LEAN_", "LAKE_", "ELAN_TOOLCHAIN"))}
        self.env.update(LAKE_ARTIFACT_CACHE="false", TMPDIR=str(self.work), LEAN_NUM_THREADS="1")

    def close(self):
        self.tmp.cleanup()

    def prepare(self, modules: list[str]) -> dict:
        if not modules or any(not all(s.isidentifier() for s in m.split(".")) for m in modules):
            raise ValueError("invalid or empty module list")
        self.src.mkdir()
        subprocess.run(["git", "checkout-index", "--all", f"--prefix={self.src}/"],
                       cwd=ROOT, check=True)
        if os.path.lexists(self.src / ".lake"):
            raise ValueError("expected an empty Lake workspace")

        def command(*args):
            return subprocess.check_output(args, cwd=self.src, env=self.env,
                                           stderr=subprocess.STDOUT, text=True).strip()

        def inputs():
            return {f: sha((self.src / f).read_bytes())
                    for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}

        names = sorted(set(modules))
        sources = {m: m.replace(".", "/") + ".lean" for m in names}
        locked = inputs()
        initial = {m: sha((self.src / f).read_bytes()) for m, f in sources.items()}
        self.lean = str(Path(command("lean", "--print-prefix")) / "bin/lean")
        version = command(self.lean, "--version").splitlines()[0]
        if "version 4.36.0," not in version or "611c117b" not in version:
            raise ValueError(f"unexpected Lean toolchain: {version}")

        def snapshot():
            rows = {}
            if inputs() != locked:
                raise ValueError("build inputs changed")
            for m, f in sources.items():
                rel = Path(f).with_suffix(".olean").as_posix()
                obj = self.lib / rel
                if sha((self.src / f).read_bytes()) != initial[m] or not obj.is_file() or obj.is_symlink():
                    raise ValueError(f"changed source or missing build output: {m}")
                rows[m] = dict(source=f, source_sha256=initial[m], olean=rel,
                               olean_sha256=sha(obj.read_bytes()))
            return rows

        targets = [f"+{m}:olean" for m in names]
        command("lake", "build", "--no-cache", *targets)
        self.rows = snapshot()
        command("lake", "--no-build", "build", *targets)
        if snapshot() != self.rows:
            raise ValueError("dependency build changed during no-build preflight")
        return dict(modules=self.rows, inputs=locked, lean=version, no_build=0)

    def compile(self, key: str, source: str, text: str, consumer: str | None) -> dict:
        rel = Path(source).with_suffix(".olean")
        if source not in {r["source"] for r in self.rows.values()}:
            raise ValueError(f"unprepared source: {source}")
        if consumer is None:
            if key in self.targets:
                raise ValueError("duplicate local compile")
            work = Path(tempfile.mkdtemp(dir=self.work))
            lib = work / "lib"
            for row in self.rows.values():
                if row["source"] != source:
                    dst = lib / row["olean"]
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    dst.hardlink_to(self.lib / row["olean"])
            obj = lib / rel
            obj.parent.mkdir(parents=True, exist_ok=True)
            dest = work / source
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(text.encode())
            args = ["-o", str(obj), source]
            cwd = work
            digest = None
        else:
            work, previous, digest = self.targets[key]
            lib = work / "lib"
            obj = lib / rel
            if previous != source or (work / source).read_bytes() != text.encode():
                raise ValueError("target source mismatch")
            if not digest or obj.is_symlink() or sha(obj.read_bytes()) != digest:
                raise ValueError("target object mismatch before consumer")
            args = [consumer]
            cwd = self.src
        with tempfile.TemporaryFile(dir=self.work) as log:
            start = time.monotonic_ns()
            with subprocess.Popen([self.lean, "-j1", *args], cwd=cwd,
                                  env=dict(self.env, LEAN_PATH=str(lib)),
                                  stdout=log, stderr=subprocess.STDOUT) as proc:
                code, mapped = self._wait(proc, obj if consumer else None, start)
            elapsed_ns = time.monotonic_ns() - start
            log.seek(0)
            output = log.read().decode("utf-8", errors="replace")
        if consumer is None:
            if code == 0:
                digest = sha(obj.read_bytes())
            self.targets[key] = (work, source, digest)
        elif obj.is_symlink() or sha(obj.read_bytes()) != digest:
            raise ValueError("target object changed during consumer")
        return dict(code=code, log=output, elapsed_ns=elapsed_ns, olean=digest,
                    loaded=rel.as_posix() if mapped else None)

    def _wait(self, proc, obj: Path | None, start: int):
        # Observe the actual Lean process, not the elan launcher or its planned search path.
        maps = Path(f"/proc/{proc.pid}/maps")
        mapped = False
        while proc.poll() is None:
            if time.monotonic_ns() - start >= self.timeout * 1_000_000_000:
                proc.kill()
                proc.wait()
                return None, mapped
            if obj and not mapped:
                try:
                    with maps.open("rb") as stream:
                        mapped = any(line.rstrip(b"\n").split(None, 5)[-1] == os.fsencode(obj)
                                     for line in stream)
                except (FileNotFoundError, ProcessLookupError):
                    pass
            time.sleep(0.01 if obj and not mapped else 0.025)
        return proc.returncode, mapped


def check_build(build, plan):
    same(sorted(build), ["inputs", "lean", "modules", "no_build"], "build schema")
    same(build["no_build"], 0, "preflight")
    require("version 4.36.0," in build["lean"] and "611c117b" in build["lean"], "Lean version")
    same(build["inputs"], {p: sha((ROOT / p).read_bytes())
                          for p in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")},
         "build inputs")
    same(sorted(build["modules"]), plan["targets"], "dependency set")
    for name, row in build["modules"].items():
        stem = name.replace(".", "/")
        path = stem + ".lean"
        require(re.fullmatch("[0-9a-f]{64}", row["olean_sha256"]), name)
        same(row, dict(source=path, source_sha256=plan["sources"][path],
                       olean=stem + ".olean", olean_sha256=row["olean_sha256"]), name)


def classify(edit, text, consumer, code, log):
    """Only the engine may attribute a failed downstream invocation to a proof."""
    if code is None:
        return "timeout", [], None
    if code == 0:
        return "passed", [], None
    diagnostic = next((m for line in log.splitlines()
                       if (m := engine._LEAN_ERROR_RE.match(line.strip()))), None)
    line = int(diagnostic["line"]) if diagnostic else None
    if not edit or code != 1:
        return "baseline_error" if not edit else "environment_error", [], line
    kwargs = {}
    if consumer:
        decls = engine.parse_declarations((ROOT / consumer).read_text(encoding="utf-8"))
        kwargs = dict(killed_downstream_rel=consumer, downstream_output=log,
                      downstream_declarations=decls)
    status, stage, reason, owners, _ = engine.classify_compile_result(
        0 if consumer else code, "" if consumer else log, edit, engine.parse_declarations(text),
        line_delta=edit.replacement.count("\n") - edit.original.count("\n"),
        allow_stdin=False, **kwargs)
    if status == "KILLED" and stage == "downstream" and owners and consumer:
        return "downstream_proof_rejected", owners, line
    return reason, owners, line


class Run:
    """One deterministic walk. Collection supplies observations; verification replays them."""

    def __init__(self, path, context, compiler=None):
        self.path = path
        self.compiler = compiler
        self.context = context
        self.plan = context["plan"]
        self.index = {}
        self.sequence = 0
        self.files = {"manifest.json"}
        self.records = {}
        if compiler:
            self.started = time.time_ns()
            self.origin = time.monotonic_ns()
            self.build = compiler.prepare(self.plan["targets"])
        else:
            manifest = read(path / "manifest.json")
            same(manifest["context"], context, "checkout, task or plan mismatch")
            self.build = manifest["build"]
            self.started = manifest["started_ns"]
            require(type(self.started) is int and self.started > 0, "start time")
        check_build(self.build, self.plan)
        self.previous = self.started

    def observe(self, key, source, text, consumer, obj):
        self.sequence += 1
        stem = f"call-{self.sequence:04}"
        path = self.path / (stem + ".json")
        log_path = self.path / (stem + ".log")
        self.files.update((path.name, log_path.name))
        if self.compiler:
            # Anchor once to wall time. Clock corrections must not reorder calls.
            start = self.started + (time.monotonic_ns() - self.origin)
            obs = self.compiler.compile(key, source, text, consumer)
            obs["start_ns"] = start
            log_path.write_bytes(obs.pop("log").encode())
        else:
            obs = read(path)["observation"]
        log = log_path.read_bytes()
        same(sorted(obs), ["code", "elapsed_ns", "loaded", "olean", "start_ns"], stem)
        require(type(obs["elapsed_ns"]) is int and obs["elapsed_ns"] > 0 and
                type(obs["start_ns"]) is int and obs["start_ns"] >= self.previous, stem + " timing")
        self.previous = obs["start_ns"]
        code = obs["code"]
        require(code is None or type(code) is int, stem + " exit")
        if consumer:
            require(obs["olean"] == obj and obs["loaded"] in (None, source[:-5] + ".olean"),
                    stem + " load")
        else:
            require(obs["loaded"] is None, stem + " local")
            if code == 0:
                require(re.fullmatch("[0-9a-f]{64}", obs["olean"] or ""), stem + " object")
            else:
                require(obs["olean"] is None, stem + " failed output")
        call = dict(started_ns=self.started, sequence=self.sequence, key=key, source=source,
                    path=consumer or source, stage="downstream" if consumer else "local",
                    input_sha256=sha(text.encode()), log_sha256=sha(log), observation=obs)
        self.record(path, call)
        return obs, log.decode()

    def record(self, path, row):
        self.files.add(path.name)
        data = canonical(row)
        if self.compiler:
            path.write_bytes(data)
        else:
            require(path.read_bytes() == data, path.name + " record mismatch")
        self.index[path.name] = sha(data)

    def evaluate(self, key, source, edit=None, baseline=None):
        group = self.plan["modules"][source]
        planned = group["planned"]
        text = (ROOT / source).read_bytes().decode()
        if edit:
            text = engine.apply_mutant(text, edit)
        checks = []
        obj = None
        status = "incomplete"
        reason = "baseline_failed"
        if not baseline or baseline["status"] == "baseline_passed":
            for consumer in [None, *planned]:
                obs, log = self.observe(key, source, text, consumer, obj)
                obj = obs["olean"]
                reason, owners, line = classify(edit, text, consumer, obs["code"], log)
                if consumer and not obs["loaded"] and obs["code"] in (0, 1):
                    reason = "target_load_unverified"
                checks.append(dict(call=self.sequence, path=consumer or source, reason=reason,
                                   declarations=owners, first_error_line=line))
                if reason != "passed":
                    if reason == "downstream_proof_rejected" and not group["gaps"]:
                        status = reason
                    break
            else:
                if not edit:
                    status = "baseline_passed"
                elif group["gaps"]:
                    reason = "coverage_gap"
                else:
                    status = "complete_no_new_rejection" if planned else "no_direct_importers"
        stopped = "protocol_stop" if status == "downstream_proof_rejected" else reason
        skipped = [dict(path=p, reason=stopped) for p in planned[len(checks[1:]):]]
        row = dict(key=key, source=source, started_ns=self.started,
                   edit=asdict(edit) if edit else None, checks=checks, status=status,
                   reason=reason, skipped=skipped, gaps=group["gaps"],
                   baseline=baseline["key"] if baseline else None)
        self.record(self.path / (key + ".json"), row)
        self.records[key] = row
        return row

    def finish(self, edits):
        groups = self.plan["modules"]
        bases = {p: self.evaluate(f"base-{i}", p) for i, p in enumerate(sorted(groups))}
        by_status = {k: [] for k in ("no_direct_importers", "incomplete",
                                     "complete_no_new_rejection", "downstream_proof_rejected")}
        counts = Counter()
        for item in self.plan["receipt"]["records"]:
            task = item["task_id"]
            edit = edits[task]
            row = self.evaluate(edit.mutant_id, edit.module_rel, edit, bases[edit.module_rel])
            by_status[row["status"]].append(task)
            counts["planned"] += len(groups[edit.module_rel]["planned"])
            counts["executed"] += len(row["checks"][1:])
            for skipped in row["skipped"]:
                counts["stopped" if skipped["reason"] == "protocol_stop" else "unexecuted"] += 1
        manifest = dict(context=self.context, build=self.build, started_ns=self.started,
                        records=self.index)
        run_id = spec.digest(manifest)
        manifest["run_id"] = run_id
        if self.compiler:
            (self.path / "manifest.json").write_bytes(canonical(manifest))
        else:
            same(read(self.path / "manifest.json"), manifest, "manifest or run mismatch")
        require({p.name for p in self.path.iterdir()} == self.files, "unexpected or missing files")
        return dict(run_id=run_id, verification="record_consistency_only", groups=by_status,
                    counts={k: len(v) for k, v in by_status.items()},
                    baseline_calls=sum(len(r["checks"][1:]) for r in bases.values()),
                    downstream={k: counts[k] for k in ("planned", "executed", "stopped", "unexecuted")},
                    records=self.records, references=self.index)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    for name in ("collect", "verify"):
        command = commands.add_parser(name)
        command.add_argument("--base", required=True)
        command.add_argument("--tasks", type=Path, required=True)
        if name == "collect":
            command.add_argument("--out", type=Path, required=True)
            command.add_argument("--timeout", type=int, default=120)
        else:
            command.add_argument("--run", type=Path, required=True)
    args = parser.parse_args()
    checkout(args.base)
    plan, edits = prepare(rt.decode(args.tasks.read_bytes()))
    collecting = args.action == "collect"
    folder = (args.out if collecting else args.run).resolve()
    if collecting:
        require(not folder.is_relative_to(ROOT), "choose an output outside the checkout")
        folder.mkdir()
        timeout = args.timeout
    else:
        timeout = read(folder / "manifest.json")["context"]["timeout"]
    require(type(timeout) is int and timeout > 0, "timeout must be positive")
    context = dict(protocol=PROTOCOL, base=args.base, clean=True, timeout=timeout, jobs=1,
                   plan=plan, plan_sha256=spec.digest(plan))
    compiler = Compiler(folder, timeout) if collecting else None
    try:
        run = Run(folder, context, compiler)
        report = run.finish(edits)
        checkout(args.base)
        print(rt.encode(report))
    finally:
        if compiler:
            compiler.close()


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"downstream evidence: {error}")
