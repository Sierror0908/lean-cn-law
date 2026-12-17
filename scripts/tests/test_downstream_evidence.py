"""Small protocol controls. The release exercise separately runs the full Lean batch."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import downstream_evidence as d

SOURCE = "CnLaw/Target.lean"
CONSUMER = "CnLaw/Use.lean"
ERROR = f"{CONSUMER}:2:21: error: unsolved goals\n"
EDIT = d.engine.MutantSpec("change", "fp", SOURCE, "f", 1, 1, 1, "op", "sub", 15, 16, "1", "2")


class Observations:
    def __init__(self, faults):
        self.faults = faults

    def prepare(self, modules):
        return dict(inputs={p: d.sha(b"x") for p in ("lakefile.toml", "lean-toolchain", "lake-manifest.json")},
                    lean="Lean (version 4.36.0, commit 611c117b)", no_build=0,
                    modules={m: dict(source=m.replace(".", "/") + ".lean",
                                     source_sha256=d.sha((d.ROOT / (m.replace(".", "/") + ".lean")).read_bytes()),
                                     olean=m.replace(".", "/") + ".olean", olean_sha256="b" * 64)
                             for m in modules})

    def compile(self, key, source, text, consumer):
        code, log = self.faults.get((key, consumer), (0, "warning: example\n"))
        return dict(code=code, log=log, elapsed_ns=1, olean=d.sha(text.encode()) if consumer or code == 0 else None,
                    loaded="CnLaw/Target.olean" if consumer else None)


class EvidenceTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / "CnLaw").mkdir()
        for p in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"):
            (root / p).write_text("x", encoding="utf-8")
        (root / SOURCE).write_text("def f : Nat := 1\n", encoding="utf-8")
        (root / CONSUMER).write_text("import CnLaw.Target\ntheorem ok : f = 1 := rfl\n", encoding="utf-8")
        self.tail = "CnLaw/Last.lean"
        (root / self.tail).write_text("import CnLaw.Target\n", encoding="utf-8")
        self.enterContext(patch.object(d, "ROOT", root))
        self.edits = {"task": EDIT}
        self.folder = root / "batch"
        self.group = dict(planned=[CONSUMER, self.tail], unchecked=[])
        self.plan = dict(modules={SOURCE: self.group}, receipt=dict(records=[dict(task_id="task")]))
        self.context = dict(plan=self.plan, base="a" * 40)
        self.replan()

    def replan(self):
        self.plan["sources"] = d.dependency_plan(self.plan["modules"])
        self.plan["targets"] = sorted(map(d.module, self.plan["sources"]))

    def collect(self, faults=None, folder=None):
        folder = folder or self.folder
        folder.mkdir()
        return d.Run(folder, self.context, Observations(faults or {})).finish(self.edits)

    def verify(self):
        return d.Run(self.folder, self.context).finish(self.edits)

    def test_evidence_not_plan(self):
        self.folder.mkdir()
        with self.assertRaises(FileNotFoundError):
            self.verify()

    def test_replay_and_mixed_run(self):
        first = self.collect()
        self.assertEqual(self.verify(), first)
        self.assertEqual(first["counts"]["complete_no_new_rejection"], 1)
        other = self.folder.with_name("second")
        self.assertNotEqual(first["run_id"], self.collect(folder=other)["run_id"])
        name = "call-0005.json"
        (self.folder / name).write_bytes((other / name).read_bytes())
        with self.assertRaises(ValueError):
            self.verify()

    def test_baseline_timeout(self):
        self.collect({("base-0", CONSUMER): (None, "")})
        result = self.verify()
        self.assertEqual(result["records"]["change"]["reason"], "baseline_failed")
        self.assertEqual(result["downstream"]["unexecuted"], 2)

    def test_empty_plan(self):
        self.group["planned"] = []
        self.replan()
        self.collect()
        self.assertEqual(self.verify()["counts"]["no_direct_importers"], 1)

    def test_false_empty_plan_and_wrong_revision(self):
        self.collect()
        for key, wrong in (("base", "b" * 40), ("plan", {})):
            with patch.dict(self.context, {key: wrong}), self.assertRaises(ValueError):
                self.verify()
        self.group["planned"] = []
        with self.assertRaises(ValueError):
            self.verify()

    def test_local_rejection_is_not_downstream(self):
        self.collect({("change", None): (1, f"{SOURCE}:1:1: error: invalid\n")})
        self.assertEqual(self.verify()["counts"]["incomplete"], 1)

    def test_first_rejection_and_missing_prefix(self):
        self.collect({("change", CONSUMER): (1, ERROR)})
        result = self.verify()
        self.assertEqual(result["counts"]["downstream_proof_rejected"], 1)
        self.assertEqual(result["downstream"]["stopped"], 1)
        self.assertEqual(result["records"]["change"]["checks"][-1]["declarations"], ["ok"])
        (self.folder / "call-0004.json").unlink()
        with self.assertRaises(FileNotFoundError):
            self.verify()

    def test_lost_or_reordered_evidence(self):
        self.collect()
        call = self.folder / "call-0005.json"
        data = call.read_bytes()
        call.write_bytes((self.folder / "call-0006.json").read_bytes())
        with self.assertRaises(ValueError):
            self.verify()
        call.write_bytes(data)
        (self.folder / "change.json").unlink()
        with self.assertRaises(FileNotFoundError):
            self.verify()

    def test_changed_source(self):
        self.collect()
        with (d.ROOT / CONSUMER).open("a", encoding="utf-8") as f:
            f.write("-- change")
        self.replan()
        with self.assertRaises(ValueError):
            self.verify()

    def test_unchecked_and_indirect(self):
        self.group["unchecked"] = ["scripts/norm_verify_witnesses.lean"]
        (d.ROOT / self.tail).write_text("import CnLaw.Target CnLaw.Use\n", encoding="utf-8")
        self.replan()
        self.assertEqual(self.group["gaps"][1], ["indirect", self.tail, CONSUMER, SOURCE])
        self.collect()
        self.assertEqual(self.verify()["counts"]["incomplete"], 1)

    def test_diagnostics_follow_engine(self):
        decls = d.engine.parse_declarations((d.ROOT / CONSUMER).read_text(encoding="utf-8"))
        for log in (ERROR, ERROR.replace(CONSUMER, SOURCE), ERROR.replace(":2:", ":1:"),
                    "warning: only", "timeout"):
            status, stage, reason, owners, _ = d.engine.classify_compile_result(
                0, "", EDIT, [], killed_downstream_rel=CONSUMER, downstream_output=log,
                downstream_declarations=decls, allow_stdin=False)
            actual = d.classify(EDIT, "", CONSUMER, 1, log)
            self.assertEqual(actual[:2], (reason, owners))
            self.assertEqual((status, stage) == ("KILLED", "downstream"), log == ERROR)

    def test_wrong_preflight(self):
        build = Observations({}).prepare(self.plan["targets"])
        for field in ("inputs", "modules", "no_build"):
            with patch.dict(build, {field: {}}), self.assertRaises(ValueError):
                d.check_build(build, self.plan)

    def test_duplicate_task(self):
        with self.assertRaisesRegex(ValueError, "duplicate_task"):
            d.prepare([{"task_id": "task"}] * 2)

    def test_unplanned_qualified_import(self):
        (d.ROOT / "CnLaw/Extra.lean").write_text("public import CnLaw.Target\n", encoding="utf-8")
        self.replan()
        self.assertIn(["unsupported_import", "CnLaw/Extra.lean"], self.group["gaps"])
        self.collect()
        self.assertEqual(self.verify()["counts"]["incomplete"], 1)

    def test_old_artifact_rejected_before_consumer(self):
        compiler = object.__new__(d.Compiler)
        compiler.rows = {"CnLaw.Target": {"source": SOURCE}}
        obj = d.ROOT / "lib/CnLaw/Target.olean"
        obj.parent.mkdir(parents=True)
        obj.write_bytes(b"stale")
        compiler.targets = {"change": (d.ROOT, SOURCE, d.sha(b"expected"))}
        with self.assertRaisesRegex(ValueError, "target object mismatch"):
            compiler.compile("change", SOURCE, (d.ROOT / SOURCE).read_bytes().decode(), CONSUMER)

    def test_log_loss_and_mixed_manifest(self):
        self.collect()
        log = self.folder / "call-0001.log"
        log.write_bytes(b"unrelated output")
        with self.assertRaises(ValueError):
            self.verify()

    def test_qualified_import_with_nested_comment(self):
        path = d.ROOT / "CnLaw/Extra.lean"
        path.write_text("module\npublic /- outer /- note -/ -/ import CnLaw.Target\n", encoding="utf-8")
        self.replan()
        self.assertIn(["unsupported_import", "CnLaw/Extra.lean"], self.group["gaps"])
        path.write_text("-- public import CnLaw.Target\n", encoding="utf-8")
        self.replan()
        self.assertEqual(self.group["gaps"], [])

    def test_wall_clock_rollback_keeps_call_order(self):
        ticks = [1000, 2000, 1900, 3200, 3300, 3400, 3500]
        with patch.object(d.time, "time_ns", side_effect=ticks), \
                patch.object(d.time, "monotonic_ns", side_effect=range(7)):
            report = self.collect()
        self.assertEqual(self.verify(), report)
        calls = sorted(self.folder.glob("call-*.json"))
        self.assertEqual([d.read(p)["observation"]["start_ns"] for p in calls],
                         list(range(1001, 1007)))
        bad = d.read(calls[1])
        bad["observation"]["start_ns"] = 1000
        calls[1].write_bytes(d.canonical(bad))
        with self.assertRaisesRegex(ValueError, "call-0002 timing"):
            self.verify()
