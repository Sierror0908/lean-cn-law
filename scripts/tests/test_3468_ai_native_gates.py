#!/usr/bin/env python3
"""Unit and integration tests for Issue #3468 AI-Native deterministic gates.

Covers positive and negative controls for:
  1. Two-class generated-content isolation (Class A pure generated & Class B marker blocks).
  2. Cross-file `(law_id, article)` dedup index & duplicate-module detection.
  3. `*Evidence.lean` / zero-definition test-routing guard under `CnLaw/Semantics/`.
  4. Conservative anti-tautology guard for pure `FactStatus` tuple/echo models.
  5. Compute compass pivot & `(law_id, article)` existing-coverage lookup in `contribution_brief.py`.
"""

from __future__ import annotations

from contextlib import redirect_stderr, redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import article_dedup_index  # noqa: E402
import contribution_brief  # noqa: E402
import generated_hotspots  # noqa: E402
import preflight_pr  # noqa: E402


def _git(root: Path, *args: str) -> str:
    return subprocess.check_output(
        [
            "git",
            "-c",
            "core.autocrlf=false",
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.invalid",
            "-c",
            "commit.gpgsign=false",
            *args,
        ],
        cwd=root,
        text=True,
    ).strip()


def _write_lf(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")


class TwoClassHotspotIsolationTests(unittest.TestCase):
    def test_dispatch_only_allows_builtin_sync_on_matching_repository_and_branch(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _git(root, "init", "-q")
            _git(root, "commit", "--allow-empty", "-qm", "base")
            _write_lf(root / "site/assets/contributors.json", "[]\n")
            _git(root, "add", ".")
            _git(root, "commit", "-qm", "refresh")
            event = root / ".git/event.json"
            repo = "lean-cn-law/lean-cn-law"
            bot = "github-actions[bot]"
            for branch in ("bot/sync-contributors", "bot/sync-status"):
                payload = {"ref": branch, "repository": {"full_name": repo}, "sender": {"login": bot}}
                _write_lf(event, json.dumps(payload))
                env = dict(GITHUB_EVENT_PATH=str(event), GITHUB_EVENT_NAME="workflow_dispatch",
                           GITHUB_REF=f"refs/heads/{branch}", GITHUB_REPOSITORY=repo, GITHUB_ACTOR=bot)
                args = ["--check-topic", "--base", "HEAD^"]
                for override, ci, expected in [
                    ({}, True, 0), ({}, False, 1), ({"GITHUB_ACTOR": "contributor"}, True, 1),
                    ({"GITHUB_REPOSITORY": "fork/lean-cn-law"}, True, 1),
                    ({"GITHUB_REF": "refs/heads/topic"}, True, 1), ({"GITHUB_EVENT_NAME": "push"}, True, 1),
                ]:
                    with (
                        self.subTest(branch=branch, override=override, ci=ci),
                        patch.object(generated_hotspots, "ROOT", root),
                        patch.dict(os.environ, env | override),
                        redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()),
                    ):
                        self.assertEqual(generated_hotspots.main(args + (["--ci"] if ci else [])), expected)

    def test_only_local_preflight_opt_in_forwards_hotspot_exception(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _git(root, "init", "-q")
            _git(root, "commit", "--allow-empty", "-qm", "base")
            _write_lf(root / "site/assets/contributors.json", "[]\n")
            for fast in (True, False):
                for allow in (True, False):
                    with self.subTest(fast=fast, allow=allow), patch.object(
                        preflight_pr, "_run_subprocess", return_value=(0, "")
                    ) as run:
                        code, _ = preflight_pr.run_preflight(
                            root, "HEAD", fast=fast, skip_mutation=True, allow_hotspots=allow, jobs=1
                        )
                        self.assertEqual(code, 0 if allow else 1)
                        commands = [c.args[0] for c in run.call_args_list if "scripts/verify_all.py" in c.args[0]]
                        self.assertEqual(len(commands), 1)
                        self.assertEqual("--allow-hotspots" in commands[0], allow)

    def test_hotspot_class_sets_and_backward_compatibility(self) -> None:
        self.assertEqual(len(generated_hotspots.CLASS_A_GENERATED_HOTSPOTS), 37)
        self.assertEqual(len(generated_hotspots.CLASS_B_MARKER_HOTSPOTS), 10)
        self.assertEqual(
            generated_hotspots.CLASS_A_GENERATED_HOTSPOTS & generated_hotspots.CLASS_B_MIXED_HOTSPOTS,
            frozenset(),
        )
        self.assertEqual(
            preflight_pr.FORBIDDEN_TOPIC_HOTSPOTS,
            generated_hotspots.CLASS_A_GENERATED_HOTSPOTS | generated_hotspots.CLASS_B_MIXED_HOTSPOTS,
        )
        for path in (
            "CnLaw.lean",
            "CnLaw/AxiomAudit.lean",
            "CnLaw/Generated/SkeletonProofs.lean",
            "CnLaw/Generated/CorpusDigests.lean",
            "reports/skeleton_audit.json",
            "reports/outdated_references.json",
            "results/faults.json",
            "results/unified_defects_ledger.json",
            "site/assets/theorem-map/progress-data.js",
            "site/assets/theorem-map/explain-data.js",
            "reports/norm_verify_article_conclusions.json",
            "CnLaw/Generated/NormVerify.lean",
        ):
            self.assertIn(path, generated_hotspots.CLASS_A_GENERATED_HOTSPOTS)
        for path in (
            "README.md",
            "README_EN.md",
            "docs/README.md",
            "docs/en/README.md",
            "docs/STATUS.md",
            "docs/en/STATUS.md",
            "docs/legal-mapping.md",
            "docs/en/legal-mapping.md",
            "site/index.html",
            "site/en/index.html",
        ):
            self.assertIn(path, generated_hotspots.CLASS_B_MARKER_HOTSPOTS)

    def test_class_a_rejected_on_topic_pr_with_restore_command_and_allowed_for_generator(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _git(root, "init", "-q")
            _git(root, "commit", "--allow-empty", "-qm", "base")
            base_sha = _git(root, "rev-parse", "HEAD")
            # Ordinary topic PR touching Class A files must fail with ready-to-copy restore command.
            errors = generated_hotspots.check_generated_hotspot_isolation(
                root,
                base_sha,
                ["CnLaw.lean", "results/unified_defects_ledger.json", "CnLaw/Semantics/Social/Demo.lean"],
            )
            self.assertEqual(len(errors), 1)
            self.assertIn("Class A", errors[0])
            self.assertIn(
                f"git checkout {base_sha} -- CnLaw.lean results/unified_defects_ledger.json",
                errors[0],
            )

            # Modifying the corresponding generator script permits regenerating its owned Class A files.
            self.assertEqual(
                generated_hotspots.check_generated_hotspot_isolation(
                    root,
                    base_sha,
                    ["scripts/sync_registry.py", "CnLaw.lean", "CnLaw/AxiomAudit.lean"],
                ),
                [],
            )
            self.assertEqual(
                generated_hotspots.check_generated_hotspot_isolation(
                    root,
                    base_sha,
                    ["scripts/build_defect_ledger.py", "results/unified_defects_ledger.json", "site/assets/defects_ledger.json"],
                ),
                [],
            )
            self.assertEqual(
                generated_hotspots.check_generated_hotspot_isolation(
                    root,
                    base_sha,
                    ["scripts/theorem_map_build.py", "site/assets/theorem-map/progress-data.js", "site/assets/theorem-map/explain-data.js"],
                ),
                [],
            )
            self.assertEqual(
                generated_hotspots.check_generated_hotspot_isolation(
                    root,
                    base_sha,
                    ["scripts/build_norm_verify.py", "CnLaw/Generated/NormVerify.lean", "reports/norm_verify_article_conclusions.json"],
                ),
                [],
            )

            # Modifying an UNRELATED generator script must still reject unowned Class A files.
            unrelated = generated_hotspots.check_generated_hotspot_isolation(
                root,
                base_sha,
                ["scripts/sync_contributors.py", "CnLaw.lean"],
            )
            self.assertEqual(len(unrelated), 1)
            self.assertIn(f"git checkout {base_sha} -- CnLaw.lean", unrelated[0])

    def test_class_b_allows_prose_outside_markers_and_rejects_marker_edits_or_corruption(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _git(root, "init", "-q")
            readme_base = (
                "# Lean CN Law\n\n"
                "Intro prose v1.\n\n"
                "<!-- status-summary:start -->\n| Dim | Val |\n|---|---|\n| Laws | 293 |\n<!-- status-summary:end -->\n\n"
                "Middle prose.\n\n"
                "<!-- contributors:start -->\n<p>@alice</p>\n<!-- contributors:end -->\n\n"
                "Footer prose.\n"
            )
            site_base = (
                "<html><body>\n<h1>Portal v1</h1>\n"
                "<!-- portal-progress:start -->\n<div>progress</div>\n<!-- portal-progress:end -->\n"
                "</body></html>\n"
            )
            _write_lf(root / "README.md", readme_base)
            _write_lf(root / "site/index.html", site_base)
            _git(root, "add", "--", "README.md", "site/index.html")
            _git(root, "commit", "-qm", "base")
            base_sha = _git(root, "rev-parse", "HEAD")

            # 1. Manual prose edit OUTSIDE marker blocks is ALLOWED!
            _write_lf(root / "README.md", readme_base.replace("Intro prose v1.", "Improved intro prose v2."))
            _write_lf(root / "site/index.html", site_base.replace("<h1>Portal v1</h1>", "<h1>Portal v2</h1>"))
            self.assertEqual(
                generated_hotspots.check_generated_hotspot_isolation(
                    root, base_sha, ["README.md", "site/index.html"]
                ),
                [],
            )
            hygiene_res = preflight_pr.check_hygiene(
                root,
                {"committed": [], "uncommitted": ["README.md", "site/index.html"], "all": ["README.md", "site/index.html"]},
                base_sha=base_sha,
            )
            self.assertEqual(hygiene_res.status, "PASS", hygiene_res.items)

            # 2. Altering content INSIDE an auto-sync marker block is REJECTED on ordinary PRs!
            _write_lf(root / "README.md", readme_base.replace("| Laws | 293 |", "| Laws | 294 |"))
            inside_err = generated_hotspots.check_generated_hotspot_isolation(root, base_sha, ["README.md"])
            self.assertEqual(len(inside_err), 1)
            self.assertIn("<!-- status-summary:start -->", inside_err[0])
            self.assertIn(f"git checkout {base_sha} -- README.md", inside_err[0])

            # 3. Same edit inside status-summary marker IS allowed when scripts/sync_registry.py is changed.
            self.assertEqual(
                generated_hotspots.check_generated_hotspot_isolation(
                    root, base_sha, ["README.md", "scripts/sync_registry.py"]
                ),
                [],
            )

            # 4. Missing marker fails closed!
            _write_lf(root / "README.md", readme_base.replace("<!-- contributors:end -->", ""))
            missing_err = generated_hotspots.check_generated_hotspot_isolation(root, base_sha, ["README.md"])
            self.assertEqual(len(missing_err), 1)
            self.assertIn("missing required auto-sync marker pair", missing_err[0])

            # 5. Duplicated marker fails closed!
            _write_lf(
                root / "README.md",
                readme_base + "\n<!-- status-summary:start -->\nextra\n<!-- status-summary:end -->\n",
            )
            dup_err = generated_hotspots.check_generated_hotspot_isolation(root, base_sha, ["README.md"])
            self.assertEqual(len(dup_err), 1)
            self.assertIn("duplicated auto-sync marker pair", dup_err[0])

            # 6. Reversed marker fails closed!
            _write_lf(
                root / "site/index.html",
                "<html><!-- portal-progress:end -->\n<div>x</div>\n<!-- portal-progress:start --></html>\n",
            )
            rev_err = generated_hotspots.check_generated_hotspot_isolation(root, base_sha, ["site/index.html"])
            self.assertEqual(len(rev_err), 1)
            self.assertIn("reversed/corrupted", rev_err[0])

    def test_preflight_compares_generated_blocks_at_the_topic_fork(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _git(root, "init", "-q")
            status = root / "docs/STATUS.md"

            def update(prose: str, count: int) -> None:
                _write_lf(status, f"{prose}\n<!-- status:start -->\n{count}\n<!-- status:end -->\n")
                _git(root, "add", "--", "docs/STATUS.md")
                _git(root, "commit", "-qm", prose)

            update("Original", 1)
            fork = _git(root, "rev-parse", "HEAD")
            update("Original", 2)
            upstream = _git(root, "rev-parse", "HEAD")
            _git(root, "checkout", "-qb", "topic", fork)
            update("Edited prose", 1)
            errors = generated_hotspots.check_generated_hotspot_isolation(root, upstream, ["CnLaw.lean"])
            self.assertIn(f"git checkout {fork} -- CnLaw.lean", errors[0])

            # An upstream refresh must neither implicate prose nor excuse a manual edit.
            for count, expected in [(1, "PASS"), (2, "FAIL"), (3, "FAIL")]:
                with self.subTest(count=count):
                    if count != 1:
                        update("Edited prose", count)
                    changes = preflight_pr.collect_git_changes(root, upstream)
                    result = preflight_pr.check_hygiene(root, changes, base_sha=upstream)
                    self.assertEqual(result.status, expected, result.items)
                    if expected == "FAIL":
                        self.assertIn("INSIDE", result.items[0])
                        self.assertIn(f"git checkout {fork} -- docs/STATUS.md", result.items[0])

    def test_class_b_status_and_mapping_markers_and_cross_generator_scoping(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _git(root, "init", "-q")
            status_base = (
                "# Status\n\nIntro note.\n\n"
                "<!-- status:start -->\n| Metric | Value |\n<!-- status:end -->\n"
            )
            mapping_base = (
                "# Mapping\n\nManual intro.\n\n"
                "<!-- mapping-shards:start -->\nShard table\n<!-- mapping-shards:end -->\n"
            )
            readme_base = (
                "# README\n"
                "<!-- status-summary:start -->\nsummary-v1\n<!-- status-summary:end -->\n"
                "<!-- contributors:start -->\ncontrib-v1\n<!-- contributors:end -->\n"
            )
            _write_lf(root / "docs/STATUS.md", status_base)
            _write_lf(root / "docs/legal-mapping.md", mapping_base)
            _write_lf(root / "README.md", readme_base)
            _git(root, "add", "--", "docs/STATUS.md", "docs/legal-mapping.md", "README.md")
            _git(root, "commit", "-qm", "base")
            base_sha = _git(root, "rev-parse", "HEAD")

            # Prose edits outside status & mapping-shards markers are allowed.
            _write_lf(root / "docs/STATUS.md", status_base.replace("Intro note.", "Clarified intro."))
            _write_lf(root / "docs/legal-mapping.md", mapping_base.replace("Manual intro.", "Updated intro."))
            self.assertEqual(
                generated_hotspots.check_generated_hotspot_isolation(
                    root, base_sha, ["docs/STATUS.md", "docs/legal-mapping.md"]
                ),
                [],
            )

            # Modifying sync_contributors.py does NOT permit editing status-summary block in README.md.
            _write_lf(root / "README.md", readme_base.replace("summary-v1", "summary-v2"))
            cross_err = generated_hotspots.check_generated_hotspot_isolation(
                root, base_sha, ["README.md", "scripts/sync_contributors.py"]
            )
            self.assertEqual(len(cross_err), 1)
            self.assertIn("<!-- status-summary:start -->", cross_err[0])


class ArticleDedupAndTestRoutingTests(unittest.TestCase):
    def test_duplicate_module_across_zero_path_overlap_shards_detected_while_same_module_allowed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _git(root, "init", "-q")
            _write_lf(
                root / "CnLaw/Semantics/Economic/SecuritiesBrokerage/ClientOrders.lean",
                "namespace CnLaw.Semantics.Economic.SecuritiesBrokerage.ClientOrders\n"
                "def retentionYears : Nat := 20\n"
                "end CnLaw.Semantics.Economic.SecuritiesBrokerage.ClientOrders\n",
            )
            _write_lf(
                root / "data/semantic_coverage/securities-client-orders.json",
                json.dumps(
                    [
                        {
                            "law_id": "cn_03_013",
                            "article": "137",
                            "module": "CnLaw.Semantics.Economic.SecuritiesBrokerage.ClientOrders",
                            "theorem": "CnLaw.Semantics.Economic.SecuritiesBrokerage.ClientOrders.retention_floor",
                        }
                    ]
                )
                + "\n",
            )
            _git(root, "add", "--", ".")
            _git(root, "commit", "-qm", "base")
            base_sha = _git(root, "rev-parse", "HEAD")

            # Case 1 (FAIL): Zero-path-overlap new shard registers (cn_03_013, 137) in a DIFFERENT non-importing module.
            _write_lf(
                root / "CnLaw/Semantics/CivilCommercial/SecuritiesBrokerage/CustomerOrders.lean",
                "namespace CnLaw.Semantics.CivilCommercial.SecuritiesBrokerage.CustomerOrders\n"
                "def years : Nat := 20\n"
                "end CnLaw.Semantics.CivilCommercial.SecuritiesBrokerage.CustomerOrders\n",
            )
            _write_lf(
                root / "data/semantic_coverage/securities-customer-orders.json",
                json.dumps(
                    [
                        {
                            "law_id": "cn_03_013",
                            "article": "137",
                            "module": "CnLaw.Semantics.CivilCommercial.SecuritiesBrokerage.CustomerOrders",
                            "theorem": "CnLaw.Semantics.CivilCommercial.SecuritiesBrokerage.CustomerOrders.years_ok",
                        }
                    ]
                )
                + "\n",
            )
            dups = article_dedup_index.find_duplicate_article_registrations(
                root, base_sha, ["data/semantic_coverage/securities-customer-orders.json"]
            )
            self.assertEqual(len(dups), 1)
            self.assertEqual(dups[0]["law_id"], "cn_03_013")
            self.assertEqual(dups[0]["article"], "137")
            self.assertEqual(
                dups[0]["existing_modules"],
                ["CnLaw.Semantics.Economic.SecuritiesBrokerage.ClientOrders"],
            )

            # Preflight gate fails on duplicate module registration.
            check_res = preflight_pr.check_article_dedup_and_quality(
                root, base_sha, ["data/semantic_coverage/securities-customer-orders.json"]
            )
            self.assertEqual(check_res.status, "FAIL")
            self.assertTrue(any("cn_03_013#137" in item for item in check_res.items))

            # Case 2 (ALLOWED): New module explicitly imports/extends the existing base module.
            _write_lf(
                root / "CnLaw/Semantics/CivilCommercial/SecuritiesBrokerage/CustomerOrders.lean",
                "import CnLaw.Semantics.Economic.SecuritiesBrokerage.ClientOrders\n"
                "def extendedCheck : Nat := 20\n",
            )
            self.assertEqual(
                article_dedup_index.find_duplicate_article_registrations(
                    root, base_sha, ["data/semantic_coverage/securities-customer-orders.json"]
                ),
                [],
            )

            # Case 3 (ALLOWED): In-place evolution adding a new theorem to the SAME module.
            _write_lf(
                root / "data/semantic_coverage/securities-client-orders.json",
                json.dumps(
                    [
                        {
                            "law_id": "cn_03_013",
                            "article": "137",
                            "module": "CnLaw.Semantics.Economic.SecuritiesBrokerage.ClientOrders",
                            "theorem": "CnLaw.Semantics.Economic.SecuritiesBrokerage.ClientOrders.retention_floor",
                        },
                        {
                            "law_id": "cn_03_013",
                            "article": "137",
                            "module": "CnLaw.Semantics.Economic.SecuritiesBrokerage.ClientOrders",
                            "theorem": "CnLaw.Semantics.Economic.SecuritiesBrokerage.ClientOrders.retention_boundary",
                        },
                    ]
                )
                + "\n",
            )
            self.assertEqual(
                article_dedup_index.find_duplicate_article_registrations(
                    root, base_sha, ["data/semantic_coverage/securities-client-orders.json"]
                ),
                [],
            )

    def test_qualified_module_imports_recognized_while_commented_imports_still_flagged(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _git(root, "init", "-q")
            _write_lf(
                root / "CnLaw/Semantics/Test/Sample.lean",
                "module\n\nnamespace CnLaw.Semantics.Test.Sample\n"
                "public def threshold : Nat := 10\n"
                "end CnLaw.Semantics.Test.Sample\n",
            )
            _write_lf(
                root / "data/semantic_coverage/sample.json",
                json.dumps(
                    [
                        {
                            "law_id": "cn_03_013",
                            "article": "137",
                            "module": "CnLaw.Semantics.Test.Sample",
                            "theorem": "CnLaw.Semantics.Test.Sample.threshold_ok",
                        }
                    ]
                )
                + "\n",
            )
            _git(root, "add", "--", ".")
            _git(root, "commit", "-qm", "base")
            base_sha = _git(root, "rev-parse", "HEAD")

            other_shard = "data/semantic_coverage/other.json"
            _write_lf(
                root / other_shard,
                json.dumps(
                    [
                        {
                            "law_id": "cn_03_013",
                            "article": "137",
                            "module": "CnLaw.Semantics.Test.Other",
                            "theorem": "CnLaw.Semantics.Test.Other.other_ok",
                        }
                    ]
                )
                + "\n",
            )

            cases = [
                (
                    "commented_line_import",
                    "-- import CnLaw.Semantics.Test.Sample\n"
                    "/- public import CnLaw.Semantics.Test.Sample -/\n"
                    'def s : String := "public import CnLaw.Semantics.Test.Sample"\n'
                    "def otherVal : Nat := 10\n",
                    1,
                ),
                (
                    "plain_import",
                    "import CnLaw.Semantics.Test.Sample\ndef otherVal : Nat := 10\n",
                    0,
                ),
                (
                    "module_public_import",
                    "module\n\npublic import CnLaw.Semantics.Test.Sample\n"
                    "def otherVal : Nat := CnLaw.Semantics.Test.Sample.threshold\n",
                    0,
                ),
                (
                    "module_private_import",
                    "module\n\nprivate import CnLaw.Semantics.Test.Sample\ndef otherVal : Nat := 10\n",
                    0,
                ),
                (
                    "module_meta_and_all_import",
                    "module\n\npublic meta import all CnLaw.Semantics.Test.Sample\ndef otherVal : Nat := 10\n",
                    0,
                ),
            ]
            for label, source, expected_count in cases:
                with self.subTest(case=label):
                    _write_lf(root / "CnLaw/Semantics/Test/Other.lean", source)
                    dups = article_dedup_index.find_duplicate_article_registrations(
                        root, base_sha, [other_shard]
                    )
                    self.assertEqual(len(dups), expected_count, f"{label}: {dups}")

    def test_git_deletions_and_renames_detected_consistently_across_committed_staged_and_unstaged(self) -> None:
        status_base = (
            "# Status\n\nIntro prose.\n\n"
            "<!-- status:start -->\n| Metric | Value |\n<!-- status:end -->\n"
        )
        sample_base = "theorem only_thm : True := trivial\n"

        for mode in ("committed", "staged", "unstaged"):
            # Scenario A: deleting docs/STATUS.md must be caught by both path collectors & check_hygiene.
            with self.subTest(scenario="delete_class_b_hotspot", mode=mode):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    _git(root, "init", "-q")
                    _write_lf(root / "docs/STATUS.md", status_base)
                    _write_lf(root / "CnLaw/Semantics/Test/Sample.lean", sample_base)
                    _git(root, "add", "--", ".")
                    _git(root, "commit", "-qm", "base")
                    base_sha = _git(root, "rev-parse", "HEAD")

                    if mode == "unstaged":
                        (root / "docs/STATUS.md").unlink()
                    else:
                        _git(root, "rm", "-q", "docs/STATUS.md")
                        if mode == "committed":
                            _git(root, "commit", "-qm", "delete status")

                    changes = preflight_pr.collect_git_changes(root, base_sha)
                    cli_paths = article_dedup_index._collect_topic_changed_paths(root, base_sha)
                    self.assertEqual(changes["all"], cli_paths)
                    self.assertIn("docs/STATUS.md", changes["all"])

                    hygiene = preflight_pr.check_hygiene(root, changes, base_sha=base_sha)
                    self.assertEqual(hygiene.status, "FAIL", hygiene.items)
                    self.assertTrue(
                        any("docs/STATUS.md" in item and "missing/deleted" in item for item in hygiene.items),
                        hygiene.items,
                    )

            # Scenario B: renaming Sample.lean -> SampleEvidence.lean (R100) must be caught by BOTH entrypoints.
            with self.subTest(scenario="rename_to_evidence_module", mode=mode):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    _git(root, "init", "-q")
                    _write_lf(root / "docs/STATUS.md", status_base)
                    _write_lf(root / "CnLaw/Semantics/Test/Sample.lean", sample_base)
                    _git(root, "add", "--", ".")
                    _git(root, "commit", "-qm", "base")
                    base_sha = _git(root, "rev-parse", "HEAD")

                    src = "CnLaw/Semantics/Test/Sample.lean"
                    dst = "CnLaw/Semantics/Test/SampleEvidence.lean"
                    if mode == "unstaged":
                        (root / src).rename(root / dst)
                    else:
                        _git(root, "mv", src, dst)
                        if mode == "committed":
                            _git(root, "commit", "-qm", "rename sample to evidence")

                    changes = preflight_pr.collect_git_changes(root, base_sha)
                    cli_paths = article_dedup_index._collect_topic_changed_paths(root, base_sha)
                    self.assertEqual(changes["all"], cli_paths)
                    self.assertIn(src, changes["all"])
                    self.assertIn(dst, changes["all"])

                    preflight_res = preflight_pr.check_article_dedup_and_quality(root, base_sha, changes["all"])
                    self.assertEqual(preflight_res.status, "FAIL", preflight_res.items)
                    self.assertTrue(any(dst in item for item in preflight_res.items), preflight_res.items)

                    cli_report = article_dedup_index.run_topic_checks(root, base_sha, cli_paths)
                    self.assertEqual(len(cli_report["evidence_only_modules"]), 1)
                    self.assertEqual(cli_report["evidence_only_modules"][0]["path"], dst)

                    # Also verify CLI entrypoint (`article_dedup_index.main`) matches `preflight_pr`.
                    buf = io.StringIO()
                    with patch.object(article_dedup_index, "ROOT", root), redirect_stdout(buf):
                        rc = article_dedup_index.main(["--check-topic", "--base", base_sha, "--json"])
                    self.assertEqual(rc, 1)
                    payload = json.loads(buf.getvalue())
                    self.assertEqual(len(payload["evidence_only_modules"]), 1)
                    self.assertEqual(payload["evidence_only_modules"][0]["path"], dst)

            # Scenario C: Class B prose edit outside markers still passes; inside markers fails in all modes.
            with self.subTest(scenario="class_b_outside_vs_inside", mode=mode):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    _git(root, "init", "-q")
                    _write_lf(root / "docs/STATUS.md", status_base)
                    _git(root, "add", "--", ".")
                    _git(root, "commit", "-qm", "base")
                    base_sha = _git(root, "rev-parse", "HEAD")

                    _write_lf(root / "docs/STATUS.md", status_base.replace("Intro prose.", "Updated intro prose."))
                    if mode in ("staged", "committed"):
                        _git(root, "add", "--", "docs/STATUS.md")
                    if mode == "committed":
                        _git(root, "commit", "-qm", "prose outside markers")
                    changes = preflight_pr.collect_git_changes(root, base_sha)
                    self.assertEqual(
                        preflight_pr.check_hygiene(root, changes, base_sha=base_sha).status,
                        "PASS",
                    )

                    _write_lf(root / "docs/STATUS.md", status_base.replace("| Metric | Value |", "| Metric | 999 |"))
                    if mode in ("staged", "committed"):
                        _git(root, "add", "--", "docs/STATUS.md")
                    if mode == "committed":
                        _git(root, "commit", "-qm", "edit inside marker")
                    changes2 = preflight_pr.collect_git_changes(root, base_sha)
                    hygiene2 = preflight_pr.check_hygiene(root, changes2, base_sha=base_sha)
                    self.assertEqual(hygiene2.status, "FAIL", hygiene2.items)
                    self.assertTrue(any("<!-- status:start -->" in item for item in hygiene2.items))

    def test_evidence_only_and_zero_def_semantics_files_flagged_while_tests_semantics_allowed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_lf(
                root / "CnLaw/Semantics/Social/Demo/RuleEvidence.lean",
                "import CnLaw.Semantics.Social.Demo.Rule\n"
                "theorem boundary_neg : True := trivial\n",
            )
            _write_lf(
                root / "CnLaw/Semantics/Social/Demo/OnlyTheorems.lean",
                "import CnLaw.Semantics.Social.Demo.Rule\n"
                "theorem neg_check : True := trivial\n",
            )
            _write_lf(
                root / "CnLaw/Semantics/Social/Demo/Barrel.lean",
                "import CnLaw.Semantics.Social.Demo.Rule\n",
            )
            _write_lf(
                root / "CnLaw/Semantics/Administrative/Reconsideration/EvidenceDefault.lean",
                "@[legal_model] def replyDays (summary : Bool) : Nat := if summary then 5 else 10\n"
                "theorem reply_ok : replyDays true = 5 := rfl\n",
            )
            _write_lf(
                root / "tests/semantics/RuleEvidence.lean",
                "import CnLaw.Semantics.Social.Demo.Rule\n"
                "theorem boundary_neg : True := trivial\n",
            )

            flagged = article_dedup_index.find_evidence_only_semantics_modules(
                root,
                [
                    "CnLaw/Semantics/Social/Demo/RuleEvidence.lean",
                    "CnLaw/Semantics/Social/Demo/OnlyTheorems.lean",
                    "CnLaw/Semantics/Social/Demo/Barrel.lean",
                    "CnLaw/Semantics/Administrative/Reconsideration/EvidenceDefault.lean",
                    "tests/semantics/RuleEvidence.lean",
                ],
            )
            flagged_paths = [item["path"] for item in flagged]
            self.assertEqual(
                flagged_paths,
                [
                    "CnLaw/Semantics/Social/Demo/OnlyTheorems.lean",
                    "CnLaw/Semantics/Social/Demo/RuleEvidence.lean",
                ],
            )
            for item in flagged:
                self.assertIn("tests/semantics", item["message"])

            # Verify preflight fails when a newly added *Evidence.lean file is present.
            res = preflight_pr.check_article_dedup_and_quality(
                root, None, ["CnLaw/Semantics/Social/Demo/RuleEvidence.lean"]
            )
            self.assertEqual(res.status, "FAIL")

    def test_existing_legacy_evidence_file_at_base_is_not_flagged_as_newly_added(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _git(root, "init", "-q")
            legacy = "CnLaw/Semantics/Social/Demo/LegacyEvidence.lean"
            fresh = "CnLaw/Semantics/Social/Demo/FreshEvidence.lean"
            _write_lf(root / legacy, "theorem old_thm : True := trivial\n")
            _git(root, "add", "--", legacy)
            _git(root, "commit", "-qm", "base")
            base_sha = _git(root, "rev-parse", "HEAD")

            _write_lf(root / legacy, "-- updated comment\ntheorem old_thm : True := trivial\n")
            _write_lf(root / fresh, "theorem new_thm : True := trivial\n")
            flagged = article_dedup_index.find_evidence_only_semantics_modules(
                root, [legacy, fresh], base_sha=base_sha
            )
            self.assertEqual([item["path"] for item in flagged], [fresh])

    def test_live_index_lookup_and_fragmentation_report(self) -> None:
        index = article_dedup_index.build_article_index(ROOT)
        res = article_dedup_index.lookup_article(index, "cn_03_013", "137")
        self.assertEqual(res["law_id"], "cn_03_013")
        self.assertEqual(res["article"], "137")
        self.assertGreaterEqual(len(res["modules"]), 2)
        self.assertIn("CnLaw.Semantics.Economic.SecuritiesBrokerage.ClientOrders", res["modules"])
        self.assertIn("CnLaw.Semantics.CivilCommercial.SecuritiesBrokerage.CustomerOrders", res["modules"])
        self.assertTrue(res["fragmentation"]["fragmented"])
        self.assertGreater(res["fragmentation"]["directory_count"], 1)

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = article_dedup_index.main(["--lookup", "cn_03_013", "137", "--json"])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["law_id"], "cn_03_013")
        self.assertEqual(parsed["article"], "137")
        self.assertGreaterEqual(len(parsed["modules"]), 2)

        buf2 = io.StringIO()
        with redirect_stdout(buf2):
            rc2 = article_dedup_index.main(["--fragmentation-report", "--top", "5", "--json"])
        self.assertEqual(rc2, 0)
        frag_payload = json.loads(buf2.getvalue())
        self.assertGreater(frag_payload["fragmented_laws"], 0)
        self.assertEqual(len(frag_payload["top"]), 5)


class AntiTautologyTests(unittest.TestCase):
    def test_flags_factstatus_tuple_and_identity_echo_tautologies(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rel = "CnLaw/Semantics/Economic/Demo/Tautology.lean"
            _write_lf(
                root / rel,
                "open CnLaw CnLaw.Organization\n"
                "@[legal_model] def tupleEcho : LegalModel\n"
                "    (FactStatus → FactStatus → FactStatus × FactStatus × FactStatus × FactStatus) :=\n"
                "  ⟨{ source := s, methods := [.literal], conclusion := \"c\" },\n"
                "   fun a b => ⟨a.and b, a, b, a.or b⟩⟩\n\n"
                "@[legal_model] def directEcho (x : FactStatus) : FactStatus := x\n\n"
                "@[legal_model] def wrappedEcho : LegalModel (FactStatus → FactStatus) :=\n"
                "  ⟨{ source := s, methods := [.literal], conclusion := \"c\" }, fun x => x⟩\n",
            )
            hits = article_dedup_index.find_trivial_tautology_models(root, [rel])
            by_decl = {item["declaration"]: item["kind"] for item in hits}
            self.assertEqual(
                by_decl,
                {
                    "tupleEcho": "tuple_echo",
                    "directEcho": "identity_echo",
                    "wrappedEcho": "identity_echo",
                },
            )
            res = preflight_pr.check_article_dedup_and_quality(root, None, [rel])
            self.assertEqual(res.status, "FAIL")
            self.assertEqual(len(res.items), 3)

    def test_zero_false_positives_on_real_domain_models(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rel = "CnLaw/Semantics/Economic/Demo/RealDomain.lean"
            _write_lf(
                root / rel,
                "open CnLaw CnLaw.Organization\n"
                "structure Filing where\n"
                "  submitted : FactStatus\n"
                "  daysLate : Nat\n\n"
                "inductive Tier where\n"
                "  | warning\n"
                "  | fine (fen : Nat)\n\n"
                "@[legal_model] def fineByDays (days : Nat) (paid : FactStatus) : Option Nat :=\n"
                "  if days ≤ 15 then some 0 else none\n\n"
                "@[legal_model] def dateBoundary (start : Ymd) (notice : FactStatus) : FactStatus × FactStatus :=\n"
                "  (notice, notice)\n\n"
                "@[legal_model] def filingOutcome (f : Filing) : FactStatus × FactStatus :=\n"
                "  (f.submitted, f.submitted)\n\n"
                "@[legal_model] def tierCheck (t : Tier) (ok : FactStatus) : FactStatus := ok\n\n"
                "@[legal_model] def gatedScope : LegalModel\n"
                "    (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=\n"
                "  ⟨{ source := s, methods := [.literal], conclusion := \"c\" },\n"
                "   fun scope a b => if scope = .established then (a, a.and b) else (.undetermined, .undetermined)⟩\n\n"
                "@[legal_model] def conjunctionRule (a b : FactStatus) : FactStatus := a.and b\n",
            )
            hits = article_dedup_index.find_trivial_tautology_models(root, [rel])
            self.assertEqual(hits, [], hits)


class ComputeCompassContributionBriefTests(unittest.TestCase):
    def test_dynamic_priority_compass_reads_defect_ledger_and_fragmentation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_lf(
                root / "results/unified_defects_ledger.json",
                json.dumps(
                    {
                        "summary": {
                            "total_deduplicated": 500,
                            "confirmed_total": 20,
                            "candidate_to_review_total": 480,
                            "candidate_with_lean_proof": 310,
                        }
                    }
                )
                + "\n",
            )
            _write_lf(
                root / "data/semantic_coverage/a.json",
                json.dumps(
                    [
                        {"law_id": "cn_03_013", "article": "137", "module": "CnLaw.Semantics.Economic.DirA.Mod1", "theorem": "CnLaw.Semantics.Economic.DirA.Mod1.t1"},
                        {"law_id": "cn_03_013", "article": "138", "module": "CnLaw.Semantics.CivilCommercial.DirB.Mod2", "theorem": "CnLaw.Semantics.CivilCommercial.DirB.Mod2.t2"},
                    ]
                )
                + "\n",
            )
            compass = contribution_brief.compute_compass_priorities(root)
            self.assertEqual(compass["candidate_to_review"], 480)
            self.assertEqual(compass["candidate_with_lean_proof"], 310)
            self.assertEqual(compass["fragmented_law_count"], 1)
            self.assertEqual([p["key"] for p in compass["priorities"]], [
                "defect_candidate_review",
                "cross_hierarchy_and_guiding_case_calibration",
                "consolidate_fragmented_modules",
                "normverify_and_confirmed_bugs",
            ])
            self.assertIn("480", compass["priorities"][0]["summary"])
            self.assertIn("cross-hierarchy", compass["priorities"][1]["summary"].lower())
            self.assertIn("consolidate", compass["priorities"][2]["summary"].lower())

    def test_contribution_brief_existing_coverage_lookup_and_concise_output(self) -> None:
        # Verify live repo lookup via explicit --law-id/--article, --focus id#art, and Chinese title.
        live_compass = contribution_brief.compute_compass_priorities(ROOT)
        ledger = json.loads((ROOT / "results/unified_defects_ledger.json").read_text(encoding="utf-8"))
        self.assertEqual(
            live_compass["candidate_to_review"],
            ledger["summary"]["candidate_to_review_total"],
        )

        cov = contribution_brief.lookup_existing_coverage(ROOT, law_id="cn_03_013", article="137")
        self.assertIsNotNone(cov)
        assert cov is not None
        self.assertIn("CnLaw.Semantics.Economic.SecuritiesBrokerage.ClientOrders", cov["modules"])
        self.assertIn("CnLaw.Semantics.CivilCommercial.SecuritiesBrokerage.CustomerOrders", cov["modules"])

        cov_focus = contribution_brief.lookup_existing_coverage(ROOT, focus="cn_03_013#137")
        self.assertIsNotNone(cov_focus)
        assert cov_focus is not None
        self.assertEqual(cov_focus["modules"], cov["modules"])

        cov_zh = contribution_brief.lookup_existing_coverage(ROOT, focus="《证券法》第137条")
        self.assertIsNotNone(cov_zh)
        assert cov_zh is not None
        self.assertEqual(cov_zh["law_id"], "cn_03_013")
        self.assertEqual(cov_zh["article"], "137")

        # Verify concise() renders both Phase-3 priorities and existing coverage cleanly.
        data = {
            "roadmap": [],
            "seed": "fixed",
            "priorities": live_compass,
            "existing_coverage": cov,
            "batches": [],
            "github": "offline",
            "next": "Done.",
        }
        rendered = "\n".join(contribution_brief.concise(data, "cn_03_013#137"))
        self.assertIn("Phase-3 deep priorities", rendered)
        self.assertIn(str(ledger["summary"]["candidate_to_review_total"]), rendered)
        self.assertIn("Existing coverage for cn_03_013#137", rendered)
        self.assertIn("ClientOrders", rendered)
        self.assertIn("CustomerOrders", rendered)

        # Verify main() calls article_dedup_index.build_article_index and emits valid JSON with new fields.
        buf = io.StringIO()
        with patch.object(contribution_brief.sys, "stdout", new=type("S", (), {"buffer": io.BytesIO()})()) as fake_out:
            contribution_brief.main(["--law-id", "cn_03_013", "--article", "137", "--seed", "fixed", "--json"])
            payload = json.loads(fake_out.buffer.getvalue().decode("utf-8"))
        self.assertEqual(
            payload["priorities"]["candidate_to_review"],
            ledger["summary"]["candidate_to_review_total"],
        )
        self.assertEqual(payload["existing_coverage"]["law_id"], "cn_03_013")
        self.assertEqual(payload["existing_coverage"]["article"], "137")
        self.assertGreaterEqual(len(payload["existing_coverage"]["modules"]), 2)
        self.assertEqual(buf.getvalue(), "")

    def test_canonical_directory_one_way_ratchet_blocks_new_law_dirs_and_allows_existing_or_findings(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_lf(
                root / "data/semantic_coverage/sec_base.json",
                json.dumps(
                    [
                        {
                            "law_id": "cn_03_013",
                            "article": "132",
                            "module": "CnLaw.Semantics.CivilCommercial.Securities.Brokerage",
                            "theorem": "CnLaw.Semantics.CivilCommercial.Securities.Brokerage.t1",
                        }
                    ]
                ),
            )
            # 1. Inventing a brand-new topic dir for cn_03_013 -> BLOCKED
            frag_path = root / "data/semantic_coverage/sec_new_frag.json"
            _write_lf(
                frag_path,
                json.dumps(
                    [
                        {
                            "law_id": "cn_03_013",
                            "article": "140",
                            "module": "CnLaw.Semantics.Economic.RandomNewSecuritiesDir.Rule140",
                            "theorem": "CnLaw.Semantics.Economic.RandomNewSecuritiesDir.Rule140.t",
                        }
                    ]
                ),
            )
            bad = article_dedup_index.find_new_fragmented_law_directories(
                root, None, ["data/semantic_coverage/sec_new_frag.json"]
            )
            self.assertEqual(len(bad), 1)
            self.assertEqual(bad[0]["canonical_directory"], "CnLaw/Semantics/CivilCommercial/Securities")
            frag_path.unlink()

            # 2. Putting new module inside canonical dir -> ALLOWED
            _write_lf(
                root / "data/semantic_coverage/sec_canonical.json",
                json.dumps(
                    [
                        {
                            "law_id": "cn_03_013",
                            "article": "140",
                            "module": "CnLaw.Semantics.CivilCommercial.Securities.Rule140",
                            "theorem": "CnLaw.Semantics.CivilCommercial.Securities.Rule140.t",
                        }
                    ]
                ),
            )
            ok_canonical = article_dedup_index.find_new_fragmented_law_directories(
                root, None, ["data/semantic_coverage/sec_canonical.json"]
            )
            self.assertEqual(ok_canonical, [])

            # 3. Cross-law proof under CnLaw.Findings.* -> EXEMPT
            _write_lf(
                root / "data/semantic_coverage/sec_finding.json",
                json.dumps(
                    [
                        {
                            "law_id": "cn_03_013",
                            "article": "140",
                            "module": "CnLaw.Findings.NationalAudit.SecuritiesCliff",
                            "theorem": "CnLaw.Findings.NationalAudit.SecuritiesCliff.t",
                        }
                    ]
                ),
            )
            ok_finding = article_dedup_index.find_new_fragmented_law_directories(
                root, None, ["data/semantic_coverage/sec_finding.json"]
            )
            self.assertEqual(ok_finding, [])

    def test_blocking_tautology_ratchet_and_trusted_sync_pr_guard(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # Tuple-echo (#2982 pattern) is blocking=True even inside a multi-def file.
            _write_lf(
                root / "CnLaw/Semantics/Social/Family/Echo.lean",
                "import CnLaw.Kernel.Organization\n"
                "@[legal_model] def realRule (n : Nat) : Bool := n >= 10\n"
                "@[legal_model] def tupleEcho : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=\n"
                "  ⟨meta1, fun a b => ⟨a.and b, a⟩⟩\n",
            )
            hits = article_dedup_index.find_trivial_tautology_models(
                root, ["CnLaw/Semantics/Social/Family/Echo.lean"]
            )
            self.assertEqual(len(hits), 1)
            self.assertTrue(hits[0]["blocking"])

            # Single identity_echo helper inside a rich file (1 of 3 defs) is advisory (blocking=False).
            _write_lf(
                root / "CnLaw/Semantics/Social/Family/Rich.lean",
                "import CnLaw.Kernel.Organization\n"
                "@[legal_model] def r1 (n : Nat) : Bool := n >= 1\n"
                "@[legal_model] def r2 (n : Nat) : Bool := n >= 2\n"
                "@[legal_model] def helper (x : FactStatus) : FactStatus := x\n",
            )
            rich_hits = article_dedup_index.find_trivial_tautology_models(
                root, ["CnLaw/Semantics/Social/Family/Rich.lean"]
            )
            self.assertEqual(len(rich_hits), 1)
            self.assertFalse(rich_hits[0]["blocking"])

            # Pure-tautology newly added file (1 of 1 def is identity_echo) is blocking=True.
            _write_lf(
                root / "CnLaw/Semantics/Social/Family/EmptyShell.lean",
                "import CnLaw.Kernel.Organization\n"
                "@[legal_model] def onlyShell (x : FactStatus) : FactStatus := x\n",
            )
            shell_hits = article_dedup_index.find_trivial_tautology_models(
                root, ["CnLaw/Semantics/Social/Family/EmptyShell.lean"]
            )
            self.assertEqual(len(shell_hits), 1)
            self.assertTrue(shell_hits[0]["blocking"])

            # Trusted same-repo sync bot PR allowed; fork spoofing `bot/sync-status` BLOCKED.
            same_repo_evt = root / "evt_same.json"
            same_repo_evt.write_text(
                json.dumps(
                    {
                        "repository": {"full_name": "lean-cn-law/lean-cn-law"},
                        "pull_request": {
                            "head": {
                                "ref": "bot/sync-status",
                                "repo": {"full_name": "lean-cn-law/lean-cn-law"},
                            },
                            "user": {"login": "github-actions[bot]"},
                        },
                    }
                ),
                encoding="utf-8",
            )
            with patch.dict(os.environ, GITHUB_EVENT_NAME="pull_request"):
                self.assertTrue(generated_hotspots.is_trusted_sync_event(same_repo_evt))

            fork_evt = root / "evt_fork.json"
            fork_evt.write_text(
                json.dumps(
                    {
                        "repository": {"full_name": "lean-cn-law/lean-cn-law"},
                        "pull_request": {
                            "head": {
                                "ref": "bot/sync-status",
                                "repo": {"full_name": "attacker/lean-cn-law"},
                            },
                            "user": {"login": "github-actions[bot]"},
                        },
                    }
                ),
                encoding="utf-8",
            )
            with patch.dict(os.environ, GITHUB_EVENT_NAME="pull_request"):
                self.assertFalse(generated_hotspots.is_trusted_sync_event(fork_evt))


if __name__ == "__main__":
    unittest.main()
