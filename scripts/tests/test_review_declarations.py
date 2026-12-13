"""Protocol tests for the optional Lean extractor. No toolchain or build required."""

import hashlib
import json
import subprocess
import sys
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
        self.assertEqual(json.loads(run.call_args.kwargs["input"]), ["t", unknown])
        self.assertNotIn(unknown, " ".join(run.call_args.args[0]))

    def test_no_roots(self, run):
        self.assertEqual(review_declarations.collect([]), {})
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


if __name__ == "__main__":
    unittest.main()
