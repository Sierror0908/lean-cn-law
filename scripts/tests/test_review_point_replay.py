"""Replay the published labour demo across point validation and whole-question export."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import build_review
import review_exchange as exchange
import review_points as points


class LaborPointReplayTests(unittest.TestCase):
    def setUp(self):
        fixtures = ROOT / "scripts/tests/fixtures/review_points"
        self.manifest = points.read_json((fixtures / "points.json").read_text(encoding="utf-8"))
        self.lines = (fixtures / "records.jsonl").read_text(encoding="utf-8").splitlines()
        batch = ROOT / "docs/review/cross-review/demo-labor/questions.jsonl"
        self.data = dict(edition=self.manifest["edition"], groups=[[] for _ in build_review.GROUP_NAMES])
        for line in batch.read_text(encoding="utf-8").splitlines():
            row = json.loads(line)
            group = build_review.GROUP_NAMES.index(row.pop("group"))
            del row["choices"], row["question_url"]
            self.assertEqual(build_review.question_key(row), row["key"])
            self.data["groups"][group].append(row)

    def test_partial_coverage_and_replay_are_not_whole_question_answers(self):
        by_point = {}
        for line in self.lines:
            by_point.setdefault(points.read_json(line)["point_id"], []).append(line)
        self.assertEqual(set(by_point), {"one-year", "double-wage"})
        with self.assertRaisesRegex(ValueError, "demo requires"):
            points.validate(self.data, self.manifest, self.lines)
        with self.assertRaisesRegex(ValueError, "records is empty"):
            points.validate(self.data, self.manifest, [], allow_demo=True)
        for lines in by_point.values():
            first = points.validate(self.data, self.manifest, lines, allow_demo=True)
            self.assertEqual(first["covered"], 1)
            self.assertEqual(points.validate(self.data, self.manifest, lines, allow_demo=True), first)
            with self.assertRaisesRegex(ValueError, "expected revision"):
                points.validate(self.data, self.manifest, lines + lines, allow_demo=True)
            with self.assertRaisesRegex(ValueError, "check result fields"):
                exchange.prepare(self.data, map(json.dumps, exchange.packets(self.data, self.manifest["id"])),
                                 lines[:1], "demo")
        self.assertEqual(points.validate(self.data, self.manifest, self.lines, allow_demo=True)["covered"], 2)

    def test_coverage_includes_unresolved_points_without_sources(self):
        unresolved = [points.read_json(line) for line in self.lines]
        unresolved = [r for r in unresolved if r["assessment"] == "unknown" and not r["sources"]]
        summary = points.validate(self.data, self.manifest, map(json.dumps, unresolved), allow_demo=True)
        self.assertEqual(summary["covered"], 2)
        unsupported = dict(unresolved[0], assessment="yes")
        with self.assertRaisesRegex(ValueError, "without sources use unknown"):
            points.validate(self.data, self.manifest, [json.dumps(unsupported)], allow_demo=True)

    def test_unchanged_anchors_do_not_authorize_another_edition(self):
        other = deepcopy(self.data)
        other["edition"] = "b" * 40
        for group in other["groups"]:
            for row in group:
                row["edition"] = other["edition"]
                row["key"] = build_review.question_key(row)
        with self.assertRaisesRegex(ValueError, "stale corpus edition"):
            points.validate(other, self.manifest, self.lines, allow_demo=True)
        packet, = exchange.packets(other, self.manifest["id"])
        current = dict(self.manifest, edition=other["edition"], key=packet["key"])
        self.assertNotEqual(current["key"], self.manifest["key"])
        with self.assertRaisesRegex(ValueError, "record does not match the point list"):
            points.validate(other, current, self.lines, allow_demo=True)
        self.assertEqual(points.validate(self.data, self.manifest, self.lines, allow_demo=True)["covered"], 2)

    def test_stale_selection_does_not_prevent_a_separate_neighbor_export(self):
        target, = exchange.packets(self.data, self.manifest["id"])
        neighbor, = exchange.packets(self.data, "54190c21107c")
        row = next(r for group in self.data["groups"] for r in group if r["id"] == target["id"])
        # Controlled offset change in memory. Keep the published corpus and point list intact.
        row["quote"] = " " + row["quote"]
        row["key"] = build_review.question_key(row)
        current = dict(self.manifest, key=row["key"])
        with self.assertRaisesRegex(ValueError, "anchor does not match"):
            points.validate(self.data, current, self.lines, allow_demo=True)

        def prepare(*batch):
            answers = [dict(id=p["id"], key=p["key"], assessment="unknown", reason="演示", sources=[])
                       for p in batch]
            return exchange.prepare(self.data, map(json.dumps, batch), map(json.dumps, answers), "demo")

        with self.assertRaisesRegex(ValueError, "questions line 2 changed"):
            prepare(neighbor, target)
        fresh, = exchange.packets(self.data, neighbor["id"])
        self.assertEqual(fresh, neighbor)
        note, = prepare(fresh)["records"]
        self.assertEqual(note["id"], neighbor["id"])
        self.assertFalse(note["finished"])
