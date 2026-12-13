"""Offline regression tests for the Project #1 archiver."""

import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import call, patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import archive_project_done as archive  # noqa: E402


def row(key, status="Done / 已完成", archived=False, project="P"):
    return {"id": key, "project": {"id": project}, "isArchived": archived,
            "status": {"name": status} if status else None}


def page(*rows, cursor=None):
    info = {"hasNextPage": cursor is not None, "endCursor": cursor}
    return {"organization": {"projectV2": {
        "id": "P", "items": {"nodes": list(rows), "pageInfo": info},
    }}}


def success(key):
    return {"archiveProjectV2Item": {"item": row(key, archived=True)}}


class ArchiveTests(unittest.TestCase):
    def test_preview_by_default_and_exact_status(self):
        rows = [row("done"), row("old", archived=True), row("other", project="Q")]
        rows.extend(row(str(i), status) for i, status in enumerate(
            [None, "Done", "已完成", "Done / 已完成 ", "Legal Review / 待法学复核"]
        ))
        with patch.object(archive, "graphql", return_value=page(*rows)) as api, \
                patch("builtins.print") as output:
            self.assertEqual(archive.main([]), 0)
            api.assert_called_once_with(archive.LIST, after=None)
            self.assertEqual(output.call_args_list[1:], [call("Would archive done")])

    def test_collect_before_writing_and_recheck_each_batch(self):
        replies = [
            page(row("a"), row("b"), cursor="next"),
            page(row("b"), row("c"), row("d"), row("e")),
            {"nodes": [row("a"), row("b", "In Progress / 进行中")]},
            success("a"),
            {"nodes": [row("c", archived=True), row("d", project="Q")]},
            {"nodes": [row("e")]}, success("e"),
            page(row("a", archived=True), row("e", archived=True)),
        ]
        with patch.object(archive, "BATCH", 2), \
                patch.object(archive, "graphql", side_effect=replies) as api:
            self.assertEqual(archive.main(["--apply"]), 0)
            self.assertEqual(archive.main(["--apply"]), 0)
            self.assertEqual(api.call_args_list, [
                call(archive.LIST, after=None), call(archive.LIST, after="next"),
                call(archive.READ, ids=["a", "b"]),
                call(archive.ARCHIVE, project="P", item="a"),
                call(archive.READ, ids=["c", "d"]),
                call(archive.READ, ids=["e"]),
                call(archive.ARCHIVE, project="P", item="e"),
                call(archive.LIST, after=None),
            ])

    def test_incomplete_listing_or_unconfirmed_item_stops_before_mutation(self):
        for replies in [
            [page(row("a"), cursor="x"), page(cursor="x")],
            [page(row("a"), cursor="x"), RuntimeError("listing failed")],
            [page(row("a")), {"nodes": [None]}],
            [page(row("a")), {"nodes": [row("b")]}],
        ]:
            with self.subTest(replies=replies), \
                    patch.object(archive, "graphql", side_effect=replies) as api:
                self.assertEqual(archive.main(["--apply"]), 1)
                self.assertTrue(all(c.args[0] != archive.ARCHIVE for c in api.call_args_list))

    def test_unconfirmed_archive_fails(self):
        with patch.object(archive, "graphql", side_effect=[
            page(row("a")), {"nodes": [row("a")]}, success("wrong"),
        ]):
            self.assertEqual(archive.main(["--apply"]), 1)

    def test_gh_failure_or_partial_graphql_result_fails(self):
        for result in [subprocess.CalledProcessError(1, "gh"),
                       subprocess.CompletedProcess([], 0, json.dumps(
                           {"data": page(), "errors": [{"message": "denied"}]}
                       ))]:
            with patch("subprocess.run", side_effect=[result]) as gh:
                self.assertEqual(archive.main(["--apply"]), 1)
                self.assertEqual(gh.call_args.args[0], ["gh", "api", "graphql", "--input", "-"])
                self.assertTrue(gh.call_args.kwargs["check"])

    def test_scheduled_job_is_isolated(self):
        text = (ROOT / ".github/workflows/triage-and-label.yml").read_text(encoding="utf-8")
        triage, job = text.split("\n  archive-done:\n")
        self.assertNotIn("PROJECT_ARCHIVE_TOKEN", triage)
        self.assertIn("if: github.event_name == 'schedule' && github.repository == 'lean-cn-law/lean-cn-law'", job)
        self.assertIn("permissions:\n      contents: read", job)
        self.assertNotIn(": write", job)
        self.assertNotIn("needs:", job)
        self.assertIn("ref: main", job)
        self.assertIn("persist-credentials: false", job)
        self.assertIn("GH_TOKEN: ${{ secrets.PROJECT_ARCHIVE_TOKEN }}", job)
        self.assertIn('if [ -z "$GH_TOKEN" ]; then', job)
        self.assertLess(job.index("exit 0"), job.index("python3 scripts/archive_project_done.py --apply"))


if __name__ == "__main__":
    unittest.main()
