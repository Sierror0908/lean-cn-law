"""Offline checks for complete Git snapshots in the legislative backtest."""

from pathlib import Path
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import legislative_predictive_power as history  # noqa: E402


def frame(oid, text):
    data = text.encode("utf-8")
    return f"{oid} blob {len(data)}\n".encode("ascii") + data + b"\n"


class HistoryBlobTests(unittest.TestCase):
    def prefetch(self, payload, *oids):
        # Simulate a successful rev-list and cat-file, including in-band errors.
        responses = [SimpleNamespace(stdout=b""), SimpleNamespace(stdout=payload)]
        with patch.object(history.subprocess, "run", side_effect=responses):
            return history.prefetch_blobs(Path("."), list(oids))

    def test_byte_lengths_empty_blob_and_duplicate_request(self):
        text = "第一行\n第二行。\n"
        actual = self.prefetch(frame("a", text) + frame("b", ""), "b", "a", "a")
        self.assertEqual(actual, {"a": text, "b": ""})

    def test_incomplete_or_mismatched_batch_fails(self):
        first = frame("a", "甲")
        for tail in (
            b"", b"b missing\n", b"b tree 0\n\n", b"b blob 0", b"b blob -1\n\n",
            frame("a", "甲"), frame("c", "乙"), b"b blob 4\nxy\n", b"b blob 3\nxyz",
            b"b blob 1\nxy\n", b"b blob 1\n\xff\n", frame("b", "乙") + frame("c", ""),
        ):
            with self.subTest(tail=tail), self.assertRaises(RuntimeError):
                self.prefetch(first + tail, "a", "b")

    def test_missing_snapshot_objects_cannot_imply_repair(self):
        anchor = "2021-01-02"
        timeline = {"测试法": [(anchor, "v1", ""), ("2022-01-01", "v2", "")]}
        versions = [("r1", ["a1"]), ("r2", ["a2"])]
        cache = {"r1": "", "a1": "工商行政管理部门。", "r2": "", "a2": "工商行政管理部门。"}

        def evaluate(objects):
            with (
                patch.object(history, "list_law_blobs_at_commit", side_effect=versions),
                patch.object(history, "prefetch_blobs", return_value={}),
            ):
                result = history.evaluate_anchor(Path("."), timeline, anchor, objects)
            return result["word_level_repair_in_amended_flagged"]

        for omitted in cache:
            with self.subTest(omitted=omitted), self.assertRaisesRegex(RuntimeError, omitted):
                evaluate({key: text for key, text in cache.items() if key != omitted})
        self.assertEqual(evaluate(cache)["repair_rate"], 0.0)
        self.assertEqual(evaluate(dict(cache, a2="替换后的正文。"))["repair_rate"], 1.0)
        self.assertEqual(evaluate(dict(cache, r2="已废止。"))["repair_rate"], 1.0)

    def test_single_version_uses_root_readme_and_preserves_article_order(self):
        listing = (
            "100644 blob a\t法律/测试法/README.md\n"
            "100644 blob b\t法律/测试法/附件/README.md\n"
            "100644 blob c\t法律/测试法/第1条.md\n"
            "100644 blob d\t法律/测试法/第2条.md\n"
        )
        cache = {"a": "", "b": "已废止。", "c": "甲", "d": "乙"}
        with (
            patch.object(history, "git_out", return_value=listing),
            patch.object(history, "prefetch_blobs", return_value=cache),
        ):
            self.assertEqual(history.read_law_text_at_commit(Path("."), "v1", "测试法"), (False, "甲\n乙"))
            del cache["d"]
            with self.assertRaisesRegex(RuntimeError, "blob d"):
                history.read_law_text_at_commit(Path("."), "v1", "测试法")
