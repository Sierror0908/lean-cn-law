#!/usr/bin/env python3
"""Tests for fixed-tree verification coverage, independent-layer evidence, and transitive conformance."""

from __future__ import annotations

import copy
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import check_semantics_conformance  # noqa: E402
import verify_coverage  # noqa: E402


def _git(root: Path, *args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=root, text=True)


def _init_mini_repo(root: Path) -> None:
    _git(root, "init", "-q")
    _git(root, "config", "user.email", "test@example.invalid")
    _git(root, "config", "user.name", "test")
    files = {
        "CnLaw.lean": "import CnLaw.Kernel.Sample\n",
        "Main.lean": "def main : IO Unit := pure ()\n",
        "CnLaw/Kernel/Sample.lean": "theorem sample : True := True.intro\n",
        "CnLaw/AxiomAudit.lean": "#print axioms sample\n",
        "CnLawNational.lean": "import CnLawNational.Sample\n",
        "CnLawNational/Sample.lean": "theorem nat_sample : True := True.intro\n",
        "CnLawNational/AxiomAudit.lean": "#print axioms nat_sample\n",
        "CnLawNormVerify.lean": "import CnLawNormVerify.Comparison\n",
        "CnLawNormVerify/Comparison.lean": "theorem cmp_ok : True := True.intro\n",
        "CnLawNormVerify/Pairing.lean": "theorem pair_ok : True := True.intro\n",
        "CnLawNormVerify/NationalTool.lean": "import CnLawNational\ndef nat_tool : Nat := 1\n",
        "CnLaw/Generated/CivilCommercial/NormVerify.lean": (
            "-- @norm-verify-advisory\n"
            "theorem nv_ok : True := True.intro\n"
        ),
        "scripts/judgments/sample_replay.lean": "def main : IO Unit := pure ()\n",
        "results/draft_labor/Replay.lean": "example : True := True.intro\n",
        "results/draft_schedule/Replay.lean": "example : True := True.intro\n",
        "scripts/norm_verify_witnesses.lean": "-- template\n",
        "results/norm_pilot/NormPilotCheck.lean": "example : True := True.intro\n",
        "scripts/tests/test_sample.py": "import unittest\n",
        "scripts/tests/norm_verify_lookup_e2e.py": "# opt-in e2e\n",
        "scripts/tests/review_declarations_e2e.py": "# opt-in e2e\n",
    }
    for rel, content in files.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8", newline="\n")
    _git(root, "add", *sorted(files))
    _git(root, "commit", "-qm", "baseline")


class VerificationCoverageClassificationTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        _init_mini_repo(self.root)

    def _baseline_plan_and_evidence(self):
        snap = verify_coverage.git_tree_snapshot("HEAD", self.root)
        plan = verify_coverage.classify_tree(snap, self.root)
        verify_coverage.assert_all_classified(plan)
        built = {
            mod: {"path": path, "blob_sha": plan.independent_blobs[mod], "status": "passed"}
            for mod, path in sorted(plan.independent_norm_verify.items())
        }
        expected_theorems = {
            "cmp_ok": "CnLawNormVerify.Comparison",
            "pair_ok": "CnLawNormVerify.Pairing",
            "nv_ok": "CnLaw.Generated.CivilCommercial.NormVerify",
        }
        audited = {
            name: {
                "module": mod,
                "path": plan.independent_norm_verify[mod],
                "blob_sha": plan.independent_blobs[mod],
                "status": "passed",
            }
            for name, mod in expected_theorems.items()
        }
        explicit = {
            rel: {
                "commit_sha": snap.commit_sha,
                "blob_sha": spec["blob_sha"],
                "trigger_globs": list(spec["trigger_globs"]),
                "matched_paths": [],
                "reason": "trigger paths untouched",
                "status": "not_run",
            }
            for rel, spec in sorted(plan.explicit_e2e_tests.items())
        }
        evidence = verify_coverage.build_evidence_record(
            plan,
            built_targets=built,
            audited_theorems=audited,
            explicit_tests=explicit,
        )
        return plan, expected_theorems, evidence

    def test_classifies_all_buckets_and_rejects_unclassified_files(self) -> None:
        plan, expected_theorems, evidence = self._baseline_plan_and_evidence()
        self.assertEqual(
            set(plan.independent_norm_verify),
            {
                "CnLawNormVerify",
                "CnLawNormVerify.Comparison",
                "CnLawNormVerify.Pairing",
                "CnLawNormVerify.NationalTool",
                "CnLaw.Generated.CivilCommercial.NormVerify",
            },
        )
        core_mods = set(plan.independent_modules_for_layer("core"))
        nat_mods = set(plan.independent_modules_for_layer("national"))
        self.assertEqual(core_mods & nat_mods, set())
        self.assertEqual(core_mods | nat_mods, set(plan.independent_norm_verify))
        self.assertEqual(nat_mods, {"CnLawNormVerify.NationalTool"})
        verify_coverage.verify_evidence_record(evidence, plan, expected_theorems)

        # Unclassified .lean file fails closed with exact path.
        sneaky_lean = self.root / "Scratch" / "Unverified.lean"
        sneaky_lean.parent.mkdir(parents=True)
        sneaky_lean.write_text("theorem hidden : True := True.intro\n", encoding="utf-8", newline="\n")
        _git(self.root, "add", "Scratch/Unverified.lean")
        _git(self.root, "commit", "-qm", "add unclassified lean")
        plan2 = verify_coverage.classify_tree(verify_coverage.git_tree_snapshot("HEAD", self.root), self.root)
        with self.assertRaisesRegex(RuntimeError, r"Scratch/Unverified\.lean"):
            verify_coverage.assert_all_classified(plan2)

        # Unclassified scripts/tests/*.py file also fails closed with exact path.
        sneaky_test = self.root / "scripts" / "tests" / "orphan_e2e.py"
        sneaky_test.write_text("# orphan\n", encoding="utf-8", newline="\n")
        _git(self.root, "rm", "-q", "Scratch/Unverified.lean")
        _git(self.root, "add", "scripts/tests/orphan_e2e.py")
        _git(self.root, "commit", "-qm", "add unclassified test")
        plan3 = verify_coverage.classify_tree(verify_coverage.git_tree_snapshot("HEAD", self.root), self.root)
        with self.assertRaisesRegex(RuntimeError, r"scripts/tests/orphan_e2e\.py"):
            verify_coverage.assert_all_classified(plan3)

    def test_classification_reads_fixed_git_blob_not_dirty_worktree(self) -> None:
        advisory = self.root / "CnLaw/Generated/CivilCommercial/NormVerify.lean"
        advisory.write_text("-- marker removed only in dirty working tree\n", encoding="utf-8", newline="\n")
        snap = verify_coverage.git_tree_snapshot("HEAD", self.root)
        plan = verify_coverage.classify_tree(snap, self.root)
        self.assertIn("CnLaw.Generated.CivilCommercial.NormVerify", plan.independent_norm_verify)
        with self.assertRaisesRegex(RuntimeError, r"Working tree diverges[\s\S]*CivilCommercial/NormVerify\.lean"):
            verify_coverage.assert_worktree_matches_blobs(
                {"CnLaw/Generated/CivilCommercial/NormVerify.lean": plan.independent_blobs["CnLaw.Generated.CivilCommercial.NormVerify"]},
                root=self.root,
            )

    def test_rejects_misplaced_advisory_marker_outside_generated_norm_verify(self) -> None:
        sneaky = self.root / "CnLaw/Semantics/Sneaky.lean"
        sneaky.parent.mkdir(parents=True, exist_ok=True)
        sneaky.write_text(
            "-- @norm-verify-advisory\ntheorem bypass : True := True.intro\n",
            encoding="utf-8",
            newline="\n",
        )
        _git(self.root, "add", "CnLaw/Semantics/Sneaky.lean")
        _git(self.root, "commit", "-qm", "add misplaced advisory marker")
        plan = verify_coverage.classify_tree(verify_coverage.git_tree_snapshot("HEAD", self.root), self.root)
        with self.assertRaisesRegex(RuntimeError, r"Unexpected '-- @norm-verify-advisory'[\s\S]*CnLaw/Semantics/Sneaky\.lean"):
            verify_coverage.assert_all_classified(plan)

    def test_evidence_rejects_tampered_counts_or_exemptions(self) -> None:
        plan, expected_theorems, evidence = self._baseline_plan_and_evidence()
        bad_counts = copy.deepcopy(evidence)
        bad_counts["counts"]["independent_public_theorems"] = 999
        with self.assertRaisesRegex(RuntimeError, r"Evidence counts mismatch"):
            verify_coverage.verify_evidence_record(bad_counts, plan, expected_theorems)

        bad_exempt = copy.deepcopy(evidence)
        bad_exempt["exemptions"].pop("scripts/norm_verify_witnesses.lean")
        with self.assertRaisesRegex(RuntimeError, r"Evidence exemptions differ"):
            verify_coverage.verify_evidence_record(bad_exempt, plan, expected_theorems)

    def test_evidence_rejects_removed_build_target(self) -> None:
        plan, expected_theorems, evidence = self._baseline_plan_and_evidence()
        mutated = copy.deepcopy(evidence)
        del mutated["built_targets"]["CnLawNormVerify.Pairing"]
        with self.assertRaisesRegex(RuntimeError, r"Missing built targets:.*CnLawNormVerify\.Pairing"):
            verify_coverage.verify_evidence_record(mutated, plan, expected_theorems)

    def test_evidence_rejects_omitted_audited_theorem(self) -> None:
        plan, expected_theorems, evidence = self._baseline_plan_and_evidence()
        mutated = copy.deepcopy(evidence)
        del mutated["audited_theorems"]["pair_ok"]
        with self.assertRaisesRegex(RuntimeError, r"Missing audited theorems:.*pair_ok"):
            verify_coverage.verify_evidence_record(mutated, plan, expected_theorems)

    def test_evidence_rejects_same_count_swapped_target_and_theorem(self) -> None:
        plan, expected_theorems, evidence = self._baseline_plan_and_evidence()
        swapped_target = copy.deepcopy(evidence)
        pairing_rec = swapped_target["built_targets"].pop("CnLawNormVerify.Pairing")
        swapped_target["built_targets"]["CnLawNormVerify.Decoy"] = pairing_rec
        self.assertEqual(len(swapped_target["built_targets"]), len(evidence["built_targets"]))
        with self.assertRaisesRegex(
            RuntimeError,
            r"Missing built targets:.*CnLawNormVerify\.Pairing[\s\S]*Unexpected built targets:.*CnLawNormVerify\.Decoy",
        ):
            verify_coverage.verify_evidence_record(swapped_target, plan, expected_theorems)

        swapped_thm = copy.deepcopy(evidence)
        pair_thm_rec = swapped_thm["audited_theorems"].pop("pair_ok")
        swapped_thm["audited_theorems"]["decoy_ok"] = pair_thm_rec
        self.assertEqual(len(swapped_thm["audited_theorems"]), len(evidence["audited_theorems"]))
        with self.assertRaisesRegex(
            RuntimeError,
            r"Missing audited theorems:.*pair_ok[\s\S]*Unexpected audited theorems:.*decoy_ok",
        ):
            verify_coverage.verify_evidence_record(swapped_thm, plan, expected_theorems)

    def test_evidence_rejects_stale_commit_tree_and_blob(self) -> None:
        _, expected_theorems, old_evidence = self._baseline_plan_and_evidence()
        pairing = self.root / "CnLawNormVerify/Pairing.lean"
        pairing.write_text("theorem pair_ok : True := True.intro\n-- edited\n", encoding="utf-8", newline="\n")
        _git(self.root, "add", "CnLawNormVerify/Pairing.lean")
        _git(self.root, "commit", "-qm", "edit pairing")
        new_plan = verify_coverage.classify_tree(verify_coverage.git_tree_snapshot("HEAD", self.root), self.root)
        with self.assertRaisesRegex(
            RuntimeError,
            r"Stale evidence commit_sha[\s\S]*Stale evidence tree_oid[\s\S]*Stale build target blob_sha for CnLawNormVerify\.Pairing",
        ):
            verify_coverage.verify_evidence_record(old_evidence, new_plan, expected_theorems)

    def test_explicit_e2e_triggers_and_required_status_enforcement(self) -> None:
        plan, expected_theorems, evidence = self._baseline_plan_and_evidence()
        sel_pairing = verify_coverage.select_explicit_e2e_tests(
            plan, changed_paths=["CnLawNormVerify/Pairing.lean"],
        )
        self.assertTrue(sel_pairing["scripts/tests/norm_verify_lookup_e2e.py"]["should_run"])
        self.assertFalse(sel_pairing["scripts/tests/review_declarations_e2e.py"]["should_run"])

        sel_review = verify_coverage.select_explicit_e2e_tests(
            plan, changed_paths=["scripts/review_impact.py"],
        )
        self.assertFalse(sel_review["scripts/tests/norm_verify_lookup_e2e.py"]["should_run"])
        self.assertTrue(sel_review["scripts/tests/review_declarations_e2e.py"]["should_run"])

        # Triggered E2E cannot pass validation with status='not_run'.
        with self.assertRaisesRegex(RuntimeError, r"Triggered explicit E2E test must have status 'passed'"):
            verify_coverage.verify_evidence_record(
                evidence,
                plan,
                expected_theorems,
                required_e2e={"scripts/tests/norm_verify_lookup_e2e.py"},
            )
        evidence["explicit_tests"]["scripts/tests/norm_verify_lookup_e2e.py"]["status"] = "passed"
        verify_coverage.verify_evidence_record(
            evidence,
            plan,
            expected_theorems,
            required_e2e={"scripts/tests/norm_verify_lookup_e2e.py"},
        )


class IncrementalConformanceSelectionTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        _git(self.root, "init", "-q")
        _git(self.root, "config", "user.email", "test@example.invalid")
        _git(self.root, "config", "user.name", "test")

    def _write(self, rel: str, content: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8", newline="\n")

    def test_changed_modules_expands_transitive_tagged_dependents_and_skips_legacy(self) -> None:
        self._write("CnLaw/Semantics/Shared/Base.lean", "@[legal_model] def baseRule : Nat := 1\n")
        self._write("CnLaw/Semantics/Shared/Mid.lean", "import CnLaw.Semantics.Shared.Base\ndef mid : Nat := baseRule\n")
        self._write(
            "CnLaw/Semantics/Shared/Top.lean",
            "import CnLaw.Semantics.Shared.Mid\n@[legal_model] def topRule : Nat := mid\n",
        )
        self._write(
            "CnLaw/Semantics/Shared/LegacyUntagged.lean",
            "import CnLaw.Semantics.Shared.Base\ndef legacyVal : Nat := baseRule\n",
        )
        self._write(
            "CnLaw/Semantics/Shared/CommentedOnly.lean",
            "/- import CnLaw.Semantics.Shared.Base -/\n@[legal_model] def independent : Nat := 2\n",
        )
        _git(self.root, "add", "CnLaw/Semantics")
        _git(self.root, "commit", "-qm", "initial semantics")
        base = _git(self.root, "rev-parse", "HEAD").strip()

        self._write("CnLaw/Semantics/Shared/Base.lean", "@[legal_auxiliary \"helper\"] def baseRule : Nat := 1\n")
        _git(self.root, "add", "CnLaw/Semantics/Shared/Base.lean")
        _git(self.root, "commit", "-qm", "modify base only")

        direct = check_semantics_conformance.changed_modules(base, root=self.root, include_reverse_deps=False)
        self.assertEqual(direct, ["CnLaw.Semantics.Shared.Base"])
        expanded = check_semantics_conformance.changed_modules(base, root=self.root, include_reverse_deps=True)
        self.assertEqual(
            expanded,
            ["CnLaw.Semantics.Shared.Base", "CnLaw.Semantics.Shared.Top"],
        )

    def test_migrating_untagged_legacy_shared_does_not_pull_in_untouched_importers(self) -> None:
        self._write("CnLaw/Semantics/Shared/LegacyBase.lean", "def legacyFine : Nat := 100\n")
        self._write(
            "CnLaw/Semantics/Shared/PartialImporter.lean",
            "import CnLaw.Semantics.Shared.LegacyBase\n@[legal_model] def importedVal : Nat := legacyFine\n",
        )
        _git(self.root, "add", "CnLaw/Semantics")
        _git(self.root, "commit", "-qm", "legacy base with partial importer")
        base = _git(self.root, "rev-parse", "HEAD").strip()

        self._write("CnLaw/Semantics/Shared/LegacyBase.lean", "@[legal_model] def legacyFine : Nat := 100\n")
        _git(self.root, "add", "CnLaw/Semantics/Shared/LegacyBase.lean")
        _git(self.root, "commit", "-qm", "migrate legacy base")

        self.assertEqual(
            check_semantics_conformance.changed_modules(base, root=self.root, include_reverse_deps=True),
            ["CnLaw.Semantics.Shared.LegacyBase"],
        )

    def test_changed_modules_includes_git_type_change_T(self) -> None:
        target_blob = _git(self.root, "hash-object", "-w", "--stdin") if False else subprocess.check_output(
            ["git", "hash-object", "-w", "--stdin"],
            cwd=self.root,
            input="Other.lean",
            text=True,
        ).strip()
        _git(self.root, "update-index", "--add", "--cacheinfo", f"120000,{target_blob},CnLaw/Semantics/TypeSwap.lean")
        _git(self.root, "commit", "-qm", "symlink entry")
        base = _git(self.root, "rev-parse", "HEAD").strip()

        file_blob = subprocess.check_output(
            ["git", "hash-object", "-w", "--stdin"],
            cwd=self.root,
            input="def swapped : Nat := 1\n",
            text=True,
        ).strip()
        _git(self.root, "update-index", "--cacheinfo", f"100644,{file_blob},CnLaw/Semantics/TypeSwap.lean")
        _git(self.root, "commit", "-qm", "replace symlink with regular file")
        status = _git(self.root, "diff", "--name-status", base, "HEAD").strip()
        self.assertTrue(status.startswith("T\t"), f"Expected Git type change T, got: {status!r}")
        self.assertEqual(
            check_semantics_conformance.changed_modules(base, root=self.root, include_reverse_deps=False),
            ["CnLaw.Semantics.TypeSwap"],
        )


@unittest.skipUnless(shutil.which("lake"), "Lake is required for real Lean 3-layer conformance counterexample")
class TransitiveConformanceExperimentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        subprocess.run(
            ["lake", "build", "CnLawNormVerify.Conformance", "CnLaw.Kernel.LegalModel.Attributes",
             "CnLaw.Semantics.Shared.ActionVocabulary"],
            cwd=ROOT,
            check=True,
        )

    def _run_audit(self, root: Path, modules: list[str]) -> subprocess.CompletedProcess[str]:
        driver = root / "AuditTransitive.lean"
        driver.write_text(
            "".join(f"import {m}\n" for m in modules)
            + "import CnLawNormVerify.Conformance\n"
            + f'\n#eval auditSemantics [{", ".join(f"{m!r}" for m in modules).replace(chr(39), chr(34))}] "{root.as_posix()}"\n',
            encoding="utf-8",
        )
        env = os.environ.copy()
        lean_path = subprocess.check_output(
            ["lake", "env", sys.executable, "-c", "import os; print(os.environ.get('LEAN_PATH', ''))"],
            cwd=ROOT,
            text=True,
        ).strip()
        env["LEAN_PATH"] = str(root) + os.pathsep + lean_path
        return subprocess.run(
            ["lean", str(driver)],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )

    def test_three_layer_shared_dependency_regression_escaped_direct_only_check(self) -> None:
        """Empirical #2034 counterexample: changing Base breaks Top even when Base alone passes."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pkg = root / "CnLaw" / "Semantics" / "Shared"
            pkg.mkdir(parents=True)
            for entry in (ROOT / ".lake/build/lib/lean/CnLaw").iterdir():
                if entry.name != "Semantics":
                    (root / "CnLaw" / entry.name).symlink_to(entry, target_is_directory=entry.is_dir())
            (pkg / "ActionVocabulary.olean").symlink_to(
                ROOT / ".lake/build/lib/lean/CnLaw/Semantics/Shared/ActionVocabulary.olean"
            )

            base_mod = "CnLaw.Semantics.Shared.TransitiveBaseFixture"
            mid_mod = "CnLaw.Semantics.Shared.TransitiveMidFixture"
            top_mod = "CnLaw.Semantics.Shared.TransitiveTopFixture"

            def compile_mod(mod: str, body: str) -> None:
                src = root / (mod.replace(".", "/") + ".lean")
                src.write_text(body, encoding="utf-8", newline="\n")
                env = os.environ.copy()
                lean_path = subprocess.check_output(
                    ["lake", "env", sys.executable, "-c", "import os; print(os.environ.get('LEAN_PATH', ''))"],
                    cwd=ROOT,
                    text=True,
                ).strip()
                env["LEAN_PATH"] = str(root) + os.pathsep + lean_path
                subprocess.run(
                    ["lean", "--root=" + str(root), "-o", str(src.with_suffix(".olean")), str(src)],
                    cwd=ROOT,
                    env=env,
                    check=True,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                )

            base_before = """import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.ActionVocabulary
open CnLaw
namespace TransitiveProbe
@[legal_model] def baseRule : Nat := 1
@[legal_model] def baseBinding : LegalModel Nat :=
  ⟨{ source := ⟨⟨.pending "fixture" "Fixture only", "2025-01-01", (.ordinary 1), "1"⟩, "第一条 基准规则"⟩
     methods := [.literal]
     conclusion := "基准规则结论"
     scopeNote := "对照范围" }, baseRule⟩
end TransitiveProbe
"""
            mid_src = f"""import {base_mod}
namespace TransitiveProbe
def midPassthrough : Nat := baseRule
end TransitiveProbe
"""
            top_src = f"""import {mid_mod}
open CnLaw
namespace TransitiveProbe
@[legal_source] def topSource : LawSource.SourceText :=
  ⟨⟨.pending "fixture" "Fixture only", "2025-01-01", (.ordinary 2), "1"⟩, "第二条 引用规则"⟩
theorem topJudgment : baseRule = 1 := rfl
end TransitiveProbe
"""
            compile_mod(base_mod, base_before)
            compile_mod(mid_mod, mid_src)
            compile_mod(top_mod, top_src)

            # Baseline: both Base and Top pass conformance.
            baseline = self._run_audit(root, [base_mod, top_mod])
            self.assertEqual(baseline.returncode, 0, baseline.stdout + baseline.stderr)

            # Mutate ONLY Base: drop LegalModel binding and reclassify baseRule as auxiliary.
            base_after = """import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.ActionVocabulary
open CnLaw
namespace TransitiveProbe
@[legal_auxiliary "refactored pure helper"] def baseRule : Nat := 1
end TransitiveProbe
"""
            compile_mod(base_mod, base_after)
            compile_mod(mid_mod, mid_src)
            compile_mod(top_mod, top_src)

            # Direct-only incremental check misses the breakage in untouched Top!
            direct_only = self._run_audit(root, [base_mod])
            self.assertEqual(direct_only.returncode, 0, direct_only.stdout + direct_only.stderr)

            # Checking reverse-dependent tagged Top catches the exact violation!
            with_reverse_dep = self._run_audit(root, [base_mod, top_mod])
            self.assertNotEqual(with_reverse_dep.returncode, 0)
            self.assertIn("TransitiveProbe.topJudgment: theorem statement has no bound legal model", with_reverse_dep.stdout)

    def test_collect_module_theorems_accepts_scoped_mutual_and_rejects_macro_and_rec_depth(self) -> None:
        subprocess.run(["lake", "build", "CnLawNormVerify.Inventory"], cwd=ROOT, check=True)
        env = os.environ.copy()
        lean_path = subprocess.check_output(
            ["lake", "env", sys.executable, "-c", "import os; print(os.environ.get('LEAN_PATH', ''))"],
            cwd=ROOT,
            text=True,
        ).strip()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            env["LEAN_PATH"] = str(root) + os.pathsep + lean_path

            def compile_and_collect(mod: str, body: str) -> subprocess.CompletedProcess[str]:
                src = root / f"{mod}.lean"
                src.write_text(body, encoding="utf-8", newline="\n")
                subprocess.run(
                    ["lean", "--root=" + str(root), "-o", str(src.with_suffix(".olean")), str(src)],
                    cwd=ROOT,
                    env=env,
                    check=True,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                )
                driver = (
                    f"import {mod}\n"
                    "import CnLawNormVerify.Inventory\n"
                    "open Lean Elab Command\n"
                    f'run_cmd CnLawAudit.collectModuleTheorems "{root.as_posix()}" #[`{mod}]\n'
                )
                return subprocess.run(
                    ["lean", "--stdin"],
                    cwd=ROOT,
                    env=env,
                    input=driver,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                )

            ok_res = compile_and_collect(
                "ValidLayerProbe",
                "set_option pp.universes true in\ntheorem scoped_ok : True := True.intro\n"
                "mutual\n  theorem mutual_ok : True := True.intro\nend\n"
                "@[simp] theorem attr_ok : True := True.intro\n",
            )
            self.assertEqual(ok_res.returncode, 0, ok_res.stdout + ok_res.stderr)
            for name in ("scoped_ok", "mutual_ok", "attr_ok"):
                self.assertIn(f'"{name}"', ok_res.stdout)

            macro_res = compile_and_collect(
                "MacroBypassProbe",
                'macro "sneaky_thm" : command => `(theorem hidden_public : True := True.intro)\nsneaky_thm\n',
            )
            self.assertNotEqual(macro_res.returncode, 0)
            self.assertIn("Unsupported public theorem declaration", macro_res.stdout + macro_res.stderr)

            rec_res = compile_and_collect(
                "RecDepthProbe",
                "set_option maxRecDepth 4096\ntheorem rec_ok : True := True.intro\n",
            )
            self.assertNotEqual(rec_res.returncode, 0)
            self.assertIn("module-level set_option maxRecDepth is forbidden", rec_res.stdout + rec_res.stderr)


if __name__ == "__main__":
    unittest.main()
