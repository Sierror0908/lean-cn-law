"""Offline adversarial unit tests for scripts/rsi_self_evolution.py and preflight parity upgrades."""

from __future__ import annotations

import datetime as dt
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import preflight_pr  # noqa: E402
import rsi_self_evolution as rse  # noqa: E402


NOW = dt.datetime(2026, 12, 23, 0, 0, tzinfo=dt.timezone.utc)


def _iso_days_ago(days: float) -> str:
    return (NOW - dt.timedelta(days=days)).isoformat().replace("+00:00", "Z")


def _base_ready_pr(
    number: int = 100,
    *,
    head: str = "a" * 40,
    checks: dict[str, str] | None = None,
    labels: list[str] | None = None,
    reviews: list[dict] | None = None,
    threads: list[dict] | None = None,
    mergeable: str = "MERGEABLE",
    files: list[str] | None = None,
    threads_truncated: bool = False,
    reviews_truncated: bool = False,
) -> dict:
    return {
        "number": number,
        "title": f"feat: PR #{number}",
        "body": "",
        "isDraft": False,
        "createdAt": _iso_days_ago(3),
        "updatedAt": _iso_days_ago(1),
        "lastCommitAt": _iso_days_ago(1),
        "mergeable": mergeable,
        "headRefOid": head,
        "author": "alice",
        "labels": labels or [],
        "files": files or [],
        "comments": [],
        "reviews": reviews or [],
        "reviewThreads": threads or [],
        "commentsTruncated": False,
        "reviewsTruncated": reviews_truncated,
        "threadsTruncated": threads_truncated,
        "checks": checks if checks is not None else {"verify": "SUCCESS", "verify-national": "SUCCESS"},
    }


class MicroRsiExtractionTests(unittest.TestCase):
    def test_extracts_chinese_and_legacy_bullets_ignoring_fences_and_verdict(self) -> None:
        body = (
            "### 独立 PR 审查（`aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa`）\n\n"
            "```markdown\n"
            "**流程改进建议**\n"
            "- 示例代码块内的假建议不应被提取。\n"
            "```\n\n"
            "<!-- **Micro-RSI**\n- HTML 注释里的假建议不应被提取。\n-->\n\n"
            "**流程改进建议**\n"
            "- 把 build_norm_verify.py --report 版别诊断接入 preflight_pr.py 拦截。\n"
            "- 建议把单 PR 规模控制在单法或 1-2 章，避免多轮往返。\n\n"
            "**VERDICT: CONVERGED**\n"
            "- 结论之后的杂项不应被提取。\n"
        )
        items = rse.extract_micro_rsi_items(body)
        self.assertEqual(len(items), 2)
        self.assertIn("build_norm_verify.py", items[0])
        self.assertIn("多轮往返", items[1])

    def test_promotion_requires_distinct_prs(self) -> None:
        prs = [
            {
                "number": 10,
                "reviews": [
                    {
                        "author": "rev1",
                        "submittedAt": _iso_days_ago(1),
                        "body": "**Micro-RSI**\n- 将 NormVerify 版别键诊断接入本地预检。\n- 补充 mapped=0 的报错提示。\n",
                    }
                ],
                "comments": [],
            },
            {
                "number": 11,
                "reviews": [
                    {
                        "author": "rev2",
                        "submittedAt": _iso_days_ago(0.5),
                        "body": "**流程改进建议**\n- 建议在 preflight 检查 NormVerify 整条覆盖。\n",
                    }
                ],
                "comments": [],
            },
        ]
        harvested = rse.harvest_micro_rsi_from_prs(prs)
        clusters = rse.cluster_suggestions(harvested, promote_threshold=2)
        self.assertEqual(len(clusters), 1)
        self.assertTrue(clusters[0]["promote_to_infra_pr"])
        self.assertEqual(clusters[0]["pr_numbers"], [10, 11])

        # Two bullets in only ONE PR must NOT trigger PROMOTE_TO_INFRA_PR.
        single_pr_clusters = rse.cluster_suggestions(
            rse.harvest_micro_rsi_from_prs(prs[:1]),
            promote_threshold=2,
        )
        self.assertFalse(single_pr_clusters[0]["promote_to_infra_pr"])


class DeadlockAndDraftLifecycleTests(unittest.TestCase):
    def test_bot_thread_deadlock_fail_closed_boundaries(self) -> None:
        head = "1" * 40
        approved = [{"databaseId": 1, "state": "APPROVED", "author": "zaenzhang", "commitOid": head, "submittedAt": _iso_days_ago(1), "body": ""}]

        # Positive case: outdated + active copilot threads only -> only outdated ID eligible for auto-resolve.
        pr_ok = _base_ready_pr(
            101,
            head=head,
            reviews=approved,
            threads=[
                {"id": "T_OLD", "isResolved": False, "isOutdated": True, "author": "copilot-pull-request-reviewer"},
                {"id": "T_NEW", "isResolved": False, "isOutdated": False, "author": "copilot-pull-request-reviewer"},
            ],
        )
        # Negative 1: human unresolved thread present -> must NOT enter bot_thread_deadlocks.
        pr_human = _base_ready_pr(
            102,
            head=head,
            reviews=approved,
            threads=[
                {"id": "T_OLD", "isResolved": False, "isOutdated": True, "author": "copilot-pull-request-reviewer"},
                {"id": "T_HUM", "isResolved": False, "isOutdated": True, "author": "reviewer1"},
            ],
        )
        # Negative 2: blocking label present (including needs-decision) -> fail closed.
        pr_blocked_lbl = _base_ready_pr(
            103,
            head=head,
            labels=["needs-legal-review"],
            reviews=approved,
            threads=[{"id": "T_OLD", "isResolved": False, "isOutdated": True, "author": "copilot-pull-request-reviewer"}],
        )
        pr_blocked_dec = _base_ready_pr(
            105,
            head=head,
            labels=["needs-decision"],
            reviews=approved,
            threads=[{"id": "T_OLD", "isResolved": False, "isOutdated": True, "author": "copilot-pull-request-reviewer"}],
        )
        # Negative 3: reviewThreads truncated -> fail closed.
        pr_trunc = _base_ready_pr(
            104,
            head=head,
            reviews=approved,
            threads=[{"id": "T_OLD", "isResolved": False, "isOutdated": True, "author": "copilot-pull-request-reviewer"}],
            threads_truncated=True,
        )

        analysis = rse.analyze_collaboration_friction([pr_ok, pr_human, pr_blocked_lbl, pr_blocked_dec, pr_trunc], now_utc=NOW)
        self.assertEqual([x["number"] for x in analysis["bot_thread_deadlocks"]], [101])
        self.assertEqual(analysis["bot_thread_deadlocks"][0]["outdated_bot_thread_ids"], ["T_OLD"])

    def test_stale_cr_and_multi_round_and_hotspots(self) -> None:
        head = "2" * 40
        pr_stale = _base_ready_pr(
            201,
            head=head,
            reviews=[
                {"databaseId": 10, "state": "CHANGES_REQUESTED", "author": "revA", "commitOid": "0" * 40, "submittedAt": _iso_days_ago(4), "body": ""},
                {"databaseId": 11, "state": "CHANGES_REQUESTED", "author": "revB", "commitOid": "1" * 40, "submittedAt": _iso_days_ago(3), "body": ""},
                {"databaseId": 12, "state": "CHANGES_REQUESTED", "author": "revB", "commitOid": "3" * 40, "submittedAt": _iso_days_ago(2), "body": ""},
                {"databaseId": 13, "state": "APPROVED", "author": "revB", "commitOid": head, "submittedAt": _iso_days_ago(1), "body": ""},
            ],
            mergeable="CONFLICTING",
            files=["corpus/manifest.json", "docs/README.md"],
        )
        pr_conf2 = _base_ready_pr(202, mergeable="CONFLICTING", files=["docs/README.md"])

        analysis = rse.analyze_collaboration_friction([pr_stale, pr_conf2], now_utc=NOW)
        self.assertEqual([x["number"] for x in analysis["stale_cr_deadlocks"]], [201])
        self.assertEqual(analysis["stale_cr_deadlocks"][0]["stale_crs"][0]["reviewer"], "revA")
        self.assertEqual(analysis["multi_round_prs"][0]["cr_rounds"], 3)
        self.assertTrue(analysis["multi_round_prs"][0]["circuit_breaker"])
        self.assertEqual(analysis["conflict_hotspots"][0]["path"], "docs/README.md")
        self.assertEqual(analysis["conflict_hotspots"][0]["conflict_prs"], 2)

    def test_stale_draft_lifecycle_protection_warning_and_grace_close(self) -> None:
        def _iso_hours_ago(hours: float) -> str:
            return (NOW - dt.timedelta(hours=hours)).isoformat().replace("+00:00", "Z")

        def make_draft(num: int, hours_idle: float, *, title: str = "wip", comments: list[dict] | None = None, truncated: bool = False) -> dict:
            return {
                "number": num,
                "title": title,
                "body": "",
                "isDraft": True,
                "createdAt": _iso_hours_ago(hours_idle + 2),
                "updatedAt": _iso_hours_ago(hours_idle),
                "lastCommitAt": _iso_hours_ago(hours_idle),
                "mergeable": "MERGEABLE",
                "headRefOid": "f" * 40,
                "author": "bob",
                "labels": [],
                "files": [],
                "comments": comments or [],
                "reviews": [],
                "reviewThreads": [],
                "commentsTruncated": truncated,
                "reviewsTruncated": False,
                "threadsTruncated": False,
                "checks": {},
            }

        # 1. Reserved keep-draft idle 72h -> protected.
        d_reserved = make_draft(301, 72, title="docs: research keep-draft")
        # 2. Idle 14h without warning -> warn eligible (>= 12h).
        d_warn = make_draft(302, 14, title="feat: unreserved draft")
        # 3. Idle 28h with warning only 6h ago -> 12h grace period NOT elapsed, must NOT close yet.
        d_grace = make_draft(
            303,
            28,
            comments=[{"author": "github-actions[bot]", "createdAt": _iso_hours_ago(6), "body": rse.STALE_DRAFT_REMINDER_MARKER}],
        )
        # 4. Idle 28h with warning 13h ago and no subsequent author activity -> close eligible (>= 24h idle & >= 12h grace).
        d_close = make_draft(
            304,
            28,
            comments=[{"author": "github-actions[bot]", "createdAt": _iso_hours_ago(13), "body": rse.STALE_DRAFT_REMINDER_MARKER}],
        )
        # 5. Idle 30h with warning 14h ago BUT author commented 8h ago -> relay only (6h..12h idle), NOT close.
        d_replied = make_draft(
            305,
            30,
            comments=[
                {"author": "github-actions[bot]", "createdAt": _iso_hours_ago(14), "body": rse.STALE_DRAFT_REMINDER_MARKER},
                {"author": "bob", "createdAt": _iso_hours_ago(8), "body": "还在整理补充材料"},
            ],
        )
        # 6. Warning 30h ago, author commented 14h ago, then silent again >= 12h -> fresh warning (NOT immediate close).
        d_replied_then_stale = make_draft(
            306,
            32,
            comments=[
                {"author": "github-actions[bot]", "createdAt": _iso_hours_ago(30), "body": rse.STALE_DRAFT_REMINDER_MARKER},
                {"author": "bob", "createdAt": _iso_hours_ago(14), "body": "已收到"},
            ],
        )
        # 7. Reminder posted by a human maintainer containing instruction words ('keep-draft'/'保留草稿'/'负控')
        #    must NOT self-exempt the draft once 12h grace elapses.
        d_human_warn_close = make_draft(
            307,
            30,
            comments=[
                {
                    "author": "YinkaiYu",
                    "createdAt": _iso_hours_ago(13),
                    "body": (
                        f"{rse.STALE_DRAFT_REMINDER_MARKER}\n"
                        "如负控/依赖等待，请加入 keep-draft / 保留草稿"
                    ),
                }
            ],
        )
        # 8. Truncated comments -> fail closed (protected).
        d_trunc = make_draft(308, 72, truncated=True)

        analysis = rse.analyze_collaboration_friction(
            [d_reserved, d_warn, d_grace, d_close, d_replied, d_replied_then_stale, d_human_warn_close, d_trunc],
            now_utc=NOW,
        )
        dl = analysis["draft_lifecycle"]
        self.assertEqual([x["number"] for x in dl["active_or_reserved"]], [301, 308])
        self.assertEqual([x["number"] for x in dl["stale_warn_eligible"]], [302, 306])
        self.assertEqual([x["number"] for x in dl["stale_close_eligible"]], [304, 307])
        self.assertEqual(sorted(x["number"] for x in dl["relay_eligible"]), [303, 305])


class PreflightParityAndWorkflowSafetyTests(unittest.TestCase):
    def test_normverify_input_paths_include_registrations_and_generated(self) -> None:
        self.assertTrue(preflight_pr.is_normverify_input_path("scripts/norm_verify_registrations/cn_05_045.json"))
        self.assertTrue(preflight_pr.is_normverify_input_path("CnLaw/Generated/Economic/S045/NormVerify.lean"))
        self.assertTrue(preflight_pr.is_normverify_input_path("CnLaw/Semantics/Economic/Tourism/ComplaintHandling.lean"))
        self.assertFalse(preflight_pr.is_normverify_input_path("docs/ROADMAP.md"))

    def test_normverify_report_diagnostics_parser(self) -> None:
        sample = (
            "MATCHED cn_05_045 art 1 mapped=12 material=12\n"
            "REVIEW cn_06_019 art 26 mapped=22 material=53\n"
            "TEXT COVERAGE cn_05_045 art 94 mapped=0 material=40\n"
            "ERROR: unregistered edition 2006-08-27 for Partnership\n"
        )
        issues = preflight_pr.parse_norm_verify_report_diagnostics(sample)
        self.assertEqual(len(issues), 3)
        self.assertFalse(any("art 1" in x for x in issues))

    def test_batch_size_and_parity_tracks(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            cov = root / "data" / "semantic_coverage" / "mega.json"
            cov.parent.mkdir(parents=True)
            rows = [{"law_id": f"cn_05_00{i}", "article": "1"} for i in range(5)]
            cov.write_text(json.dumps(rows), encoding="utf-8")
            res = preflight_pr.check_author_reviewer_parity(
                root,
                ["data/semantic_coverage/mega.json", "scripts/build_skeleton.py", "docs/ROADMAP.md"],
            )
            self.assertEqual(res.status, "WARN")
            self.assertTrue(any("5 statute(s)" in item for item in res.items))
            self.assertTrue(any("Engineering/Automation parity" in item for item in res.items))
            self.assertTrue(any("Docs/Roadmap parity" in item for item in res.items))

    def test_rsi_workflow_fork_safety_contract(self) -> None:
        wf = (ROOT / ".github" / "workflows" / "rsi-self-diagnosis.yml").read_text(encoding="utf-8")
        self.assertIn("ref: main", wf)
        self.assertIn("persist-credentials: false", wf)
        self.assertIn("concurrency:", wf)
        self.assertNotIn("pull_request_target", wf)
        self.assertIn("default: false", wf)
        self.assertIn("--publish-queue-dir", wf)
        self.assertNotIn("--update-radar-issue", wf)
        self.assertIn("paths:", wf)
        self.assertIn("refs/heads/agent-queue", wf)

    def test_upsert_radar_issue_ignores_untrusted_author_spoofing(self) -> None:
        fake_response = {
            "data": {
                "search": {
                    "nodes": [
                        {
                            "number": 9999,
                            "title": rse.RADAR_TITLE,
                            "body": rse.RADAR_MARKER,
                            "author": {"login": "random-external-user"},
                            "authorAssociation": "NONE",
                        }
                    ]
                }
            }
        }
        with patch.object(rse, "_gh_graphql", return_value=fake_response):
            res = rse.upsert_radar_issue("lean-cn-law/lean-cn-law", "# test", apply=False)
        self.assertEqual(res["action"], "create")

        trusted_response = {
            "data": {
                "search": {
                    "nodes": [
                        {
                            "number": 4242,
                            "title": rse.RADAR_TITLE,
                            "body": rse.RADAR_MARKER,
                            "author": {"login": "github-actions"},
                            "authorAssociation": "NONE",
                        }
                    ]
                }
            }
        }
        with patch.object(rse, "_gh_graphql", return_value=trusted_response):
            res2 = rse.upsert_radar_issue("lean-cn-law/lean-cn-law", "# test", apply=False)
        self.assertEqual(res2, {"action": "update", "issue_number": 4242, "applied": False})

    def test_preserved_agenda_roundtrip_and_default_fallback(self) -> None:
        self.assertEqual(rse.extract_preserved_agenda(None), rse.DEFAULT_EVOLUTION_AGENDA)
        self.assertEqual(rse.extract_preserved_agenda("old body without markers"), rse.DEFAULT_EVOLUTION_AGENDA)
        custom_agenda = "1. **构建全国法自动形式化编译器**：面向 23,249 条推进新一代批量验证引擎。"
        body = f"header\n{rse.AGENDA_START}\n{custom_agenda}\n{rse.AGENDA_END}\nfooter\n"
        self.assertEqual(rse.extract_preserved_agenda(body), custom_agenda)

    def test_emerging_signals_and_evolution_header_and_full_control_tower_render(self) -> None:
        body = (
            "**仓库自进化建议**\n"
            "- 探索把跨省市地方性法规的冲突图谱做成交互式网页时间轴。\n"
        )
        items = rse.extract_micro_rsi_items(body)
        self.assertEqual(len(items), 1)
        self.assertEqual(rse.classify_friction_cluster(items[0]), rse.EMERGING_CLUSTER)

        harvested = rse.harvest_micro_rsi_from_prs(
            [{"number": 500, "state": "MERGED", "reviews": [{"author": "rev", "submittedAt": _iso_days_ago(1), "body": body}], "comments": []}]
        )
        clusters = rse.cluster_suggestions(harvested, promote_threshold=2)
        self.assertTrue(clusters[0]["is_emerging"])

        pulse = rse.collect_repo_evolution_pulse(ROOT, now_utc=NOW)
        self.assertTrue(pulse["available"])
        self.assertIsNotNone(pulse["norm_verify"])
        self.assertIsNotNone(pulse["defects"])
        self.assertGreater(pulse["lean_modules"].get("core", 0), 100)

        comm = rse.analyze_community_ecosystem(
            {
                "issues_total": 12,
                "issues": [
                    {"number": 900, "title": "长期未答议题", "body": "", "createdAt": _iso_days_ago(5), "author": "u1", "labels": ["roadmap"], "commentCount": 0},
                    {"number": 3670, "title": rse.RADAR_TITLE, "body": rse.RADAR_MARKER, "createdAt": _iso_days_ago(10), "author": "YinkaiYu", "labels": [], "commentCount": 0},
                ],
                "discussions_total": 4,
                "discussions": [
                    {"number": 88, "title": "路线图大讨论", "closed": False, "isAnswered": False, "author": "u2", "category": "Ideas", "commentCount": 3},
                ],
                "radar_comments": [
                    {"author": "alice", "createdAt": _iso_days_ago(0.2), "body": "建议把形式化内核进一步抽成跨法通用模块。\n补充说明"},
                    {"author": "github-actions[bot]", "createdAt": _iso_days_ago(0.1), "body": "bot noise"},
                ],
                "merged_prs_scanned": 25,
            },
            now_utc=NOW,
        )
        self.assertEqual(len(comm["unresponded_issues"]), 1)
        self.assertEqual(comm["unresponded_issues"][0]["number"], 900)
        self.assertEqual(len(comm["radar_proposals"]), 1)
        self.assertIn("形式化内核", comm["radar_proposals"][0]["summary"])

        md = rse.render_radar_markdown(
            rse.analyze_collaboration_friction([], now_utc=NOW),
            clusters,
            agenda_markdown="1. **自定义战略方向**：保留不被覆盖。",
            repo_pulse=pulse,
            community=comm,
        )
        self.assertIn(rse.AGENDA_START, md)
        self.assertIn("自定义战略方向", md)
        self.assertIn(rse.EMERGING_CLUSTER, md)
        self.assertIn("本帖评论区最新演进想法", md)
        self.assertIn("Discussion #88", md)
        self.assertIn("<details>", md)

    def test_auto_merge_reconciliation_fail_closed_matrix(self) -> None:
        head = "a" * 40
        old_head = "b" * 40
        clean_pr = {
            "id": "PR_node_1",
            "number": 901,
            "isDraft": False,
            "headRefOid": head,
            "headRefName": "feat/civil-art-40",
            "mergeable": "MERGEABLE",
            "reviewDecision": "APPROVED",
            "autoMergeEnabled": False,
            "author": "alice",
            "labels": ["dept:civil-commercial", "kind:formalization"],
            "files": ["CnLaw/Semantics/CivilCommercial/Art40.lean"],
            "filesTruncated": False,
            "reviewThreads": [{"id": "T1", "isResolved": True, "isOutdated": False, "author": "rev"}],
            "threadsTruncated": False,
            "opinionatedTruncated": False,
            "reviewsTruncated": False,
            "latestOpinionatedReviews": [
                {
                    "state": "APPROVED",
                    "authorAssociation": "COLLABORATOR",
                    "author": "zaenzhang",
                    "authorType": "User",
                    "commitOid": head,
                    "body": "### 独立 PR 审查\n**VERDICT: CONVERGED**",
                }
            ],
        }
        # Clean HEAD-approved PR enables auto-merge
        self.assertEqual(rse.classify_auto_merge_action(clean_pr), ("enable", "trusted_head_approved_clean"))

        # Already enabled -> noop; blocked while enabled -> disable
        self.assertEqual(rse.classify_auto_merge_action({**clean_pr, "autoMergeEnabled": True}), ("noop", "already_enabled"))
        self.assertEqual(
            rse.classify_auto_merge_action({**clean_pr, "autoMergeEnabled": True, "labels": ["needs-legal-review"]}),
            ("disable", "blocking_label_present"),
        )
        self.assertEqual(
            rse.classify_auto_merge_action({**clean_pr, "autoMergeEnabled": True, "labels": ["do-not-merge"]}),
            ("disable", "blocking_label_present"),
        )

        # Negative fail-closed cases must NOT enable
        self.assertEqual(rse.classify_auto_merge_action({**clean_pr, "isDraft": True})[0], "noop")
        self.assertEqual(rse.classify_auto_merge_action({**clean_pr, "headRefName": "bot/sync-status"})[0], "noop")
        self.assertEqual(rse.classify_auto_merge_action({**clean_pr, "mergeable": "CONFLICTING"})[0], "noop")
        self.assertEqual(rse.classify_auto_merge_action({**clean_pr, "labels": ["needs-decision"]})[0], "noop")
        self.assertEqual(rse.classify_auto_merge_action({**clean_pr, "threadsTruncated": True})[0], "noop")
        self.assertEqual(rse.classify_auto_merge_action({**clean_pr, "filesTruncated": True})[0], "noop")
        self.assertEqual(
            rse.classify_auto_merge_action({**clean_pr, "reviewThreads": [{"id": "T2", "isResolved": False}]})[0],
            "noop",
        )
        # Stale-head approval or untrusted/self approval must NOT enable
        stale_rev = [{**clean_pr["latestOpinionatedReviews"][0], "commitOid": old_head}]
        self.assertEqual(rse.classify_auto_merge_action({**clean_pr, "latestOpinionatedReviews": stale_rev})[0], "noop")
        self_rev = [{**clean_pr["latestOpinionatedReviews"][0], "author": "alice"}]
        self.assertEqual(rse.classify_auto_merge_action({**clean_pr, "latestOpinionatedReviews": self_rev})[0], "noop")
        external_rev = [{**clean_pr["latestOpinionatedReviews"][0], "authorAssociation": "CONTRIBUTOR"}]
        self.assertEqual(rse.classify_auto_merge_action({**clean_pr, "latestOpinionatedReviews": external_rev})[0], "noop")

        # High-impact PR requires explicit High-Impact declaration (or 2 distinct trusted approvers)
        hi_pr = {**clean_pr, "files": [".github/workflows/ci.yml"], "labels": ["high-impact", "kind:infra"]}
        self.assertEqual(rse.classify_auto_merge_action(hi_pr), ("noop", "high_impact_audit_required"))
        hi_rev = [{
            **clean_pr["latestOpinionatedReviews"][0],
            "body": "**高影响基建**：必查\n\n**VERDICT: CONVERGED**",
        }]
        self.assertEqual(
            rse.classify_auto_merge_action({**hi_pr, "latestOpinionatedReviews": hi_rev}),
            ("enable", "trusted_head_approved_clean"),
        )

    def test_workflow_health_detects_startup_and_main_failures_ignoring_pr_ci(self) -> None:
        sample = [
            {
                "path": ".github/workflows/pr-governance.yml",
                "name": "PR Governance",
                "runs": [
                    {"status": "completed", "conclusion": "startup_failure", "event": "pull_request_target", "head_branch": "feat/x", "created_at": "2026-12-23T10:00:00Z"},
                    {"status": "completed", "conclusion": "startup_failure", "event": "pull_request_target", "head_branch": "feat/y", "created_at": "2026-12-23T09:00:00Z"},
                ],
            },
            {
                "path": ".github/workflows/ci.yml",
                "name": "Verify",
                "runs": [
                    {"status": "completed", "conclusion": "failure", "event": "pull_request", "head_branch": "feat/broken-contrib", "created_at": "2026-12-23T10:00:00Z"},
                    {"status": "completed", "conclusion": "cancelled", "event": "push", "head_branch": "main", "created_at": "2026-12-23T09:30:00Z"},
                    {"status": "completed", "conclusion": "success", "event": "push", "head_branch": "main", "created_at": "2026-12-23T09:00:00Z"},
                ],
            },
            {
                "path": ".github/workflows/national-z3-replay.yml",
                "name": "National Z3 replay",
                "runs": [
                    {"status": "completed", "conclusion": "failure", "event": "schedule", "head_branch": "main", "created_at": "2026-12-23T08:00:00Z"},
                    {"status": "completed", "conclusion": "success", "event": "schedule", "head_branch": "main", "created_at": "2026-12-22T08:00:00Z"},
                ],
            },
        ]
        health = rse.analyze_workflow_health(sample)
        by_path = {h["path"]: h for h in health}
        self.assertTrue(by_path[".github/workflows/pr-governance.yml"]["broken"])
        self.assertEqual(by_path[".github/workflows/pr-governance.yml"]["consecutive_failures"], 2)
        self.assertFalse(by_path[".github/workflows/ci.yml"]["broken"])
        self.assertTrue(by_path[".github/workflows/national-z3-replay.yml"]["broken"])
        self.assertEqual(by_path[".github/workflows/national-z3-replay.yml"]["consecutive_failures"], 1)

        # Once a newer pull_request_target run succeeds (runs main workflow), recovery must clear broken=True.
        recovered = [
            {
                "path": ".github/workflows/pr-governance.yml",
                "name": "PR Governance",
                "runs": [
                    {"status": "completed", "conclusion": "success", "event": "pull_request_target", "head_branch": "feat/any-pr", "created_at": "2026-12-23T21:37:00Z"},
                    {"status": "completed", "conclusion": "startup_failure", "event": "pull_request_target", "head_branch": "feat/old", "created_at": "2026-12-23T21:29:00Z"},
                ],
            }
        ]
        rec_health = rse.analyze_workflow_health(recovered)
        self.assertFalse(rec_health[0]["broken"])
        self.assertEqual(rec_health[0]["consecutive_failures"], 0)

    def test_build_agent_evolution_queue_prioritizes_and_embeds_parseable_json(self) -> None:
        analysis = {
            "generated_at": NOW.isoformat(),
            "open_total": 10,
            "open_ready": 8,
            "open_drafts": 2,
            "bot_thread_deadlocks": [{"number": 401, "author": "a", "outdated_bot_thread_ids": ["T1"]}],
            "stale_cr_deadlocks": [{"number": 402, "author": "b", "stale_crs": [{"reviewer": "r", "old_sha": "abc"}]}],
            "multi_round_prs": [{"number": 403, "author": "c", "cr_rounds": 3, "circuit_breaker": True, "title": "stuck"}],
            "conflict_hotspots": [{"path": "docs/README.md", "conflict_prs": 3, "pr_numbers": [404, 405, 406]}],
            "draft_lifecycle": {"active_or_reserved": [], "relay_eligible": [], "stale_warn_eligible": [{"number": 407}], "stale_close_eligible": []},
        }
        pulse = {
            "available": True,
            "transition_windows": [
                {"path": "scripts/verification/semantics_conformance_transition.json", "expires_on": "2026-12-20", "days_left": -3, "expired": True, "pr_count": 25},
                {"path": "scripts/verification/normverify_transition.json", "expires_on": "2026-12-25", "days_left": 2, "expired": False, "pr_count": 10},
            ],
            "subtraction_candidates": {
                "skills_near_cap": [{"path": ".agents/skills/demo/SKILL.md", "lines": 152}],
                "large_scripts": [{"path": "scripts/giant.py", "lines": 2500}],
            },
        }
        wf_health = [
            {"path": ".github/workflows/pr-governance.yml", "name": "PR Governance", "broken": True, "latest_conclusion": "startup_failure", "latest_at": "2026-12-23T10:00", "consecutive_failures": 3, "latest_url": ""}
        ]
        clusters = [
            {"cluster": "作者审稿对等与一次收敛", "is_emerging": False, "pr_count": 3, "suggestion_count": 3, "pr_numbers": [1, 2, 3], "promote_to_infra_pr": True, "samples": [{"pr": 1, "author": "r", "state": "OPEN", "text": "预检漏检某项"}]},
            {"cluster": rse.EMERGING_CLUSTER, "is_emerging": True, "pr_count": 1, "suggestion_count": 1, "pr_numbers": [4], "promote_to_infra_pr": False, "samples": [{"pr": 4, "author": "r", "state": "MERGED", "text": "新创意方向"}]},
        ]
        comm = {
            "open_issues_total": 5,
            "unresponded_issues": [{"number": 900, "author": "u", "age_days": 4.0, "title": "无人回复"}],
            "open_discussions_total": 2,
            "unanswered_discussions": [{"number": 88, "title": "讨论"}],
            "active_discussions": [{"number": 88, "title": "讨论", "category": "Ideas", "comment_count": 0}],
            "radar_proposals": [],
        }

        queue = rse.build_agent_evolution_queue(
            analysis, clusters, repo_pulse=pulse, community=comm, workflow_health=wf_health
        )
        ids = [t["id"] for t in queue]
        self.assertEqual(queue[0]["priority"], "P0")
        self.assertEqual(queue[1]["priority"], "P0")
        self.assertIn("P0-WF-pr-governance", ids)
        self.assertIn("P0-DEBT-semantics_conformance", ids)
        self.assertIn("P1-BOT-DEADLOCK", ids)
        self.assertIn("P1-STALE-CR", ids)
        self.assertIn("P1-CIRCUIT-BREAKER", ids)
        self.assertIn("P1-HOTSPOT-1", ids)
        self.assertIn("P1-EVOL-1", ids)
        self.assertIn("P2-EXPIRING-normverify", ids)
        self.assertIn("P2-SKILL-CAP", ids)
        self.assertIn("P2-SCRIPT-SUBTRACT", ids)

        md = rse.render_radar_markdown(
            analysis, clusters, repo_pulse=pulse, community=comm, workflow_health=wf_health, queue=queue
        )
        self.assertIn(rse.QUEUE_JSON_START, md)
        self.assertIn(rse.QUEUE_JSON_END, md)
        start = md.index(rse.QUEUE_JSON_START) + len(rse.QUEUE_JSON_START)
        end = md.index(rse.QUEUE_JSON_END)
        fenced = md[start:end].strip()
        raw_json = fenced.removeprefix("```json").removesuffix("```").strip()
        parsed = json.loads(raw_json)
        self.assertEqual([t["id"] for t in parsed], ids)

        compact = rse.render_agent_queue_markdown(queue, generated_at=NOW.isoformat(), offline=False)
        self.assertIn("P0-WF-pr-governance", compact)

    def test_agent_queue_offline_cli_runs_without_github_calls(self) -> None:
        import io
        from contextlib import redirect_stdout

        buf = io.StringIO()
        with patch.object(rse, "_gh_graphql", side_effect=AssertionError("must not call GitHub")):
            with redirect_stdout(buf):
                rc = rse.main(["--agent-queue", "--offline", "--format", "json", "--repo-root", str(ROOT)])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertTrue(payload["offline"])
        self.assertIsInstance(payload["tasks"], list)

    def test_write_agent_queue_snapshot_and_cached_fast_read(self) -> None:
        import io
        from contextlib import redirect_stdout

        tasks = [
            {
                "id": "P1-HOTSPOT-1",
                "priority": "P1",
                "category": "conflict_hotspot",
                "target": "`CnLaw.lean`",
                "fact": "2 conflicting PRs",
                "acceptance": "isolate hotspot",
                "action_hint": "fix",
            }
        ]
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "pub"
            paths = rse.write_agent_queue_snapshot(
                out,
                tasks,
                generated_at=NOW.isoformat(),
                analysis={"open_total": 10, "open_ready": 8, "open_drafts": 2},
                workflow_health=[{"path": ".github/workflows/ci.yml", "broken": False}],
            )
            data = json.loads(Path(paths["queue_json"]).read_text(encoding="utf-8"))
            self.assertEqual(data["counts"], {"total": 1, "P0": 0, "P1": 1, "P2": 0})
            self.assertEqual(data["branch"], "agent-queue")
            self.assertIn("P1-HOTSPOT-1", Path(paths["queue_md"]).read_text(encoding="utf-8"))
            self.assertIn("queue.json", Path(paths["readme"]).read_text(encoding="utf-8"))

            # Cached --agent-queue must NOT call GraphQL when agent-queue branch snapshot is available.
            buf = io.StringIO()
            with (
                patch.object(rse, "fetch_cached_agent_queue", return_value=data),
                patch.object(rse, "_gh_graphql", side_effect=AssertionError("must use cached queue")),
            ):
                with redirect_stdout(buf):
                    rc = rse.main(["--agent-queue", "--format", "json"])
            self.assertEqual(rc, 0)
            self.assertEqual(json.loads(buf.getvalue())["tasks"][0]["id"], "P1-HOTSPOT-1")


if __name__ == "__main__":
    unittest.main()
