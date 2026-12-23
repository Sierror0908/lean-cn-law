"""Protocol tests for the optional Lean extractor. No toolchain or build required."""

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import review_declarations  # noqa: E402


@patch.object(review_declarations.subprocess, "run")
class DeclarationTests(unittest.TestCase):
    def test_digest_and_inputs(self, run):
        theorem = {"name": "t", "type": "prop", "value": None, "deps": ["z", "a", "z"]}
        rows = [theorem, *[dict(theorem, name=n, value=n, deps=[]) for n in ("z", "a")]]
        run.return_value = subprocess.CompletedProcess([], 0, stdout=json.dumps(rows))
        unknown = '«中文»\n#eval IO.println "test"'
        data = review_declarations.collect(["t", unknown, "t"])
        self.assertEqual(list(data), ["a", "t", "z"])
        self.assertEqual(data["t"], {
            "type": hashlib.sha256(b"prop").hexdigest(), "value": None, "deps": ["a", "z"],
        })
        self.assertEqual(data["z"]["value"], hashlib.sha256(b"z").hexdigest())
        prefix, request = run.call_args.kwargs["input"].split("\0")
        self.assertEqual(prefix, "")
        self.assertEqual(json.loads(request), [["t", unknown], []])
        self.assertNotIn(unknown, " ".join(run.call_args.args[0]))

    def test_normalized_modules_stay_out_of_shell_command(self, run):
        run.return_value = subprocess.CompletedProcess([], 0, stdout="[]")
        modules = ["CnLaw.Semantics.Z", "CnLaw.Semantics.A", "CnLaw.Semantics.Z"]
        for theorems, anchors in ((["t"], []), ([], ["model"])):
            with self.subTest(theorems=theorems, anchors=anchors):
                review_declarations.collect(theorems, modules=modules, anchors=anchors)
                self.assertNotIn("CnLaw.Semantics.", " ".join(run.call_args.args[0]))
                prefix, request = run.call_args.kwargs["input"].split("\0")
                self.assertEqual(prefix, "CnLaw.Semantics.A CnLaw.Semantics.Z")
                self.assertEqual(json.loads(request), [theorems, anchors])

    def test_invalid_module_is_rejected_before_subprocess(self, run):
        for name in ("CnLaw.Other", "CnLaw.Semantics.", "CnLaw.Semantics.Bad-Name",
                     "CnLaw.Semantics.Extra; echo bad", "CnLaw.Semantics.Extra\n"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "invalid model module"):
                review_declarations.collect(["t"], modules=[name])
        run.assert_not_called()

    def test_failed_custom_build_keeps_diagnostics_and_rejects_output(self, run):
        rows = [{"name": "t", "type": "old prop", "value": None, "deps": []}]
        run.return_value = subprocess.CompletedProcess(
            [], 1, stdout=json.dumps(rows), stderr="CnLaw/Semantics/Extra.lean: build failed\n")
        with self.assertRaises(RuntimeError) as failure:
            review_declarations.collect(["t"], modules=["CnLaw.Semantics.Extra"])
        self.assertIn("CnLaw/Semantics/Extra.lean: build failed", str(failure.exception))
        self.assertIn("old prop", str(failure.exception))

    def test_no_roots(self, run):
        self.assertEqual(review_declarations.collect([]), {})
        self.assertEqual(review_declarations.collect([], modules=["CnLaw.Semantics.Extra"]), {})
        run.assert_not_called()

    def test_duplicate_fields_do_not_mask_dependencies(self, run):
        payload = '[{"name":"t","type":"prop","value":null,"deps":["lost"],"deps":[]}]'
        run.return_value = subprocess.CompletedProcess([], 0, stdout=payload)
        with self.assertRaisesRegex(RuntimeError, "duplicate JSON field"):
            review_declarations.collect(["t"])

    def test_failed_or_incomplete_extraction(self, run):
        run.return_value = subprocess.CompletedProcess([], 1, stdout="", stderr="build failed")
        with self.assertRaisesRegex(RuntimeError, "build failed"):
            review_declarations.collect(["t"])
        row = {"name": "t", "type": "prop", "value": None, "deps": []}
        for payload in ({}, [row, row], [dict(row, deps=["lost"])], [dict(row, type=None)], [None]):
            with self.subTest(payload=payload), self.assertRaises(RuntimeError):
                run.return_value = subprocess.CompletedProcess([], 0, stdout=json.dumps(payload))
                review_declarations.collect(["t"])


@unittest.skipUnless(os.name == "posix" and shutil.which("bash"), "requires native Bash")
class DeclarationTransportTests(unittest.TestCase):
    """Exercise the real shell boundary without building thousands of Lean files."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        lake = self.root / "lake"
        lake.write_text("""#!/usr/bin/env python3
import json
import sys
from pathlib import Path

root = Path(__file__).parent
with (root / "calls").open("a", encoding="utf-8") as log:
    print(json.dumps([sys.argv[1:], sys.stdin.read()]), file=log)
if sys.argv[1] == "build":
    print("build diagnostic")
    if (root / "fail").exists():
        sys.exit(1)
else:
    print("[]")
""", encoding="utf-8")
        lake.chmod(0o700)
        env = patch.dict(os.environ, CNLAW_CI_LAKE="1", PATH=str(self.root) + os.pathsep + os.environ["PATH"])
        env.start()
        self.addCleanup(env.stop)

    def calls(self):
        return [json.loads(line) for line in (self.root / "calls").read_text(encoding="utf-8").splitlines()]

    def test_large_module_list_reaches_both_commands_and_only_lean_reads_json(self):
        names = [f"CnLaw.Semantics.Constitutional.Generated.Module{i:04d}" for i in range(3000)]
        names.append("CnLaw.Semantics.中文")
        self.assertGreater(len(" ".join(names).encode("utf-8")), 128 * 1024)
        anchor = '模型\n"quoted"'
        result = review_declarations.collect(["t"], modules=[*reversed(names), names[0]], anchors=[anchor])
        self.assertEqual(result, {})
        (build, build_input), (extract, payload) = self.calls()
        self.assertEqual(build, ["build", "CnLaw", *names])
        self.assertEqual(build_input, "")
        self.assertEqual(extract, ["env", "lean", "--run", review_declarations.EXTRACTOR, *names])
        self.assertEqual(json.loads(payload), [["t"], [anchor]])

    def test_empty_list_adds_no_empty_argument(self):
        review_declarations.collect(["t"])
        (build, _), (extract, payload) = self.calls()
        self.assertEqual(build, ["build", "CnLaw"])
        self.assertEqual(extract, ["env", "lean", "--run", review_declarations.EXTRACTOR])
        self.assertEqual(json.loads(payload), [["t"], []])

    def test_failed_build_stops_extraction(self):
        (self.root / "fail").touch()
        with self.assertRaisesRegex(RuntimeError, "build diagnostic"):
            review_declarations.collect(["t"], modules=["CnLaw.Semantics.Extra"])
        self.assertEqual(self.calls(), [[["build", "CnLaw", "CnLaw.Semantics.Extra"], ""]])


if __name__ == "__main__":
    unittest.main()
