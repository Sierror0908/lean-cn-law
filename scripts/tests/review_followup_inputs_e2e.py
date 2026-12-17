"""Opt-in REAL Lean include_str replay; never builds the full repository.

Run: python3 scripts/tests/review_followup_inputs_e2e.py -v
Requires the repository's pinned Lean toolchain already installed. No network
setup is performed. Public question collection uses a fixture; Git endpoints,
registration, isolated builds, declaration extraction and comparison are real.
"""

import json
import os
from pathlib import Path
import shutil
import unittest

from test_review_followup import ReplayFixture, data
import review_followup as followup


class CompiledExternalInputs(ReplayFixture):
    def setUp(self):
        super().setUp()
        self.real_worker = followup.worker
        self.write("lakefile.toml", 'name = "CnLaw"\n[[lean_lib]]\nname = "CnLaw"\n')
        self.write("README.md", "before embedded text\n")
        self.write("CnLaw/Semantics/Shared/Demo.lean", '''import Lean
namespace Example
def helper : String := (include_str "../../../README.md")
theorem main : helper = helper := rfl
theorem control : True := True.intro
end Example
''')
        self.baseline = self.commit(["lakefile.toml", "README.md", "CnLaw/Semantics/Shared/Demo.lean"])

    def fake_worker(self, root, sha, mode, timeout, roots=None):
        if mode == "collect":
            return super().fake_worker(root, sha, mode, timeout, roots)
        self.calls.append((Path(root), sha, mode, tuple(roots or ())))
        return self.real_worker(root, sha, mode, timeout, roots)

    def check_replay(self, after):
        planned = followup.plan(self.repo, self.baseline, after)
        self.assertTrue(planned["needs_lean"])
        report, output = self.replay(self.baseline, after)
        self.assertEqual(report["status"], "completed", report.get("error"))
        self.assertEqual(report["compare"]["declaration_changes"], {"Example.helper": ["value"]})
        self.assertEqual(report["per_question"]["main"]["before_paths"], [["Example.main", "Example.helper"]])
        self.assertEqual(report["per_question"]["main"]["after_paths"], [["Example.main", "Example.helper"]])
        self.assertEqual(followup.recompute(output), report["compare"])
        cost = json.loads((output / "cost.json").read_text(encoding="utf-8"))
        self.assertEqual((cost["lean_builds"], cost["declaration_reuses"]), (2, 0))
        print(json.dumps(dict(test=self._testMethodName, before=self.baseline, after=after,
                              cost=cost), ensure_ascii=False, sort_keys=True))
        if os.environ.get("M33_REPLAY_RESULTS"):
            target = Path(os.environ["M33_REPLAY_RESULTS"]) / self._testMethodName
            shutil.copytree(output, target)  # Existing output is deliberately refused.
        return report

    def test_real_data_only_change_never_skips_lean(self):
        self.write("README.md", "after embedded text\n")
        after = self.commit(["README.md"])
        report = self.check_replay(after)
        self.assertEqual(report["compare"]["affected"]["main"]["material"], [])

    def test_real_data_plus_material_never_reuses_before_graph(self):
        self.write("README.md", "after embedded text\n")
        self.current["groups"][0][0]["summary"] = "changed public evidence"
        self.current = data(*self.current["groups"][0])
        self.save_fixture()
        after = self.commit(["README.md", "data/replay-fixture.json"])
        report = self.check_replay(after)
        self.assertIn("primary.summary", report["compare"]["affected"]["main"]["material"])

    def test_real_documentation_examples_are_not_dependencies(self):
        path = "CnLaw/Semantics/Shared/Demo.lean"
        source = (self.repo / path).read_text(encoding="utf-8")
        self.write(path, source + r'''
-- Documentation example: (include_str "draft-input.txt")
/- outer (include_str "draft-input.txt") /- nested (include_str "draft-input.txt") -/ -/
def documentation := "example: (include_str \"draft-input.txt\")"
def rawDocumentation := r#"example: (include_str "draft-input.txt")"#
''')
        after = self.commit([path])
        report, _ = self.replay(self.baseline, after)
        self.assertEqual(report["status"], "completed", report.get("error"))
        self.assertEqual(report["compare"]["affected"], {})
        self.write(path, (self.repo / path).read_text(encoding="utf-8") +
                   '\ndef missingInput : String := (include_str "actually-missing.txt")\n')
        missing = self.commit([path])
        report, _ = self.replay(after, missing, name="missing")
        self.assertEqual(report["status"], "incomplete")
        self.assertEqual(report["reason"], "external_input_not_tracked")

    def test_real_quoted_audit_import_retains_shared_definition_change(self):
        audit = "CnLaw/AxiomAudit.lean"
        source = "CnLaw/Semantics/Shared/Demo.lean"
        self.write(audit, "namespace Example\ndef helper : Nat := 5\nend Example\n")
        self.write(source, '''import «CnLaw».AxiomAudit
namespace Example
theorem main : helper = helper := rfl
theorem control : True := True.intro
end Example
''')
        self.baseline = self.commit([audit, source])
        self.write(audit, "namespace Example\ndef helper : Nat := 6\nend Example\n")
        after = self.commit([audit])
        report = self.check_replay(after)
        for side in report["sides"].values():
            self.assertIn(audit, side["inputs"]["compile"])
            self.assertNotIn(audit, side["inputs"]["omitted_build_files"])


if __name__ == "__main__":
    unittest.main()
