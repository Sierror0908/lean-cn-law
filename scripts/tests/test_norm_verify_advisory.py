"""Selection checks belong to the advisory bridge, not the shared parser."""

import contextlib
import io
import json
import pathlib
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))

from build_norm_verify import (REGISTRATIONS, load_national_index, registered_sources,
                               registration_candidates, resolve_discovered, render)
from legal_numeric_parse import parse_at
from norm_verify_advisory import anchor, parse_diagnostic_span


class NormVerifyAdvisoryTest(unittest.TestCase):
    def test_negation_boundaries(self):
        cases = [
            ("不", "满十日", "lt", "ge"),
            ("未", "满十日", "lt", "ge"),
            ("未", "达到十日", "lt", "ge"),
            ("不得", "超过十日", "le", "gt"),
            ("不", "少于十日", "ge", "lt"),
        ]
        for neg, positive, neg_op, pos_op in cases:
            with self.subTest(neg=neg, positive=positive):
                text = f"期限{neg}{positive}。"
                end = len(text) - 1
                clipped = 2 + len(neg)
                full = parse_diagnostic_span(text, 2, end)
                self.assertIsNotNone(full)
                self.assertEqual((full.op, full.span), (neg_op, (2, end)))
                self.assertIsNone(parse_diagnostic_span(text, clipped, end))
                self.assertEqual(parse_at(text, clipped, end).op, pos_op)
                with self.assertRaises(AssertionError):
                    anchor(text, positive)
                independent = f"期限：{positive}。"
                self.assertEqual(anchor(independent, positive).op, pos_op)

    def test_snapshot_registration_uses_actual_skeleton_dependency(self):
        regs = json.loads(REGISTRATIONS.read_text(encoding="utf-8"))
        source, other, *_ = regs["sources"]
        source["items"] = other["items"]
        with self.assertRaisesRegex(ValueError, "does not import the registered skeleton"):
            render(regs)

    def test_snapshot_registration_requires_owner_binding(self):
        regs = json.loads(REGISTRATIONS.read_text(encoding="utf-8"))
        source = regs["sources"][0]
        owner = next(g for g in regs["groups"] if g["module"] == source["owner"])
        owner["sources"].remove(source["declaration"])
        with self.assertRaisesRegex(ValueError, "Snapshot not registered by its owning module"):
            render(regs)

    def test_unregistered_candidate_does_not_confirm_even_identical_key(self):
        regs = json.loads(REGISTRATIONS.read_text(encoding="utf-8"))
        index = load_national_index()
        source = next(s for s in regs["sources"] if s["law"] == "cn_01_001")
        meta = next(m for m in index if m["law_id"] == source["law"])
        claim = {"declaration": "Fixture.provisional", "registration": "pending", "law": source["law"],
                 "title": meta["title_zh"], "edition": source["edition"], "article": 34, "suffix": 0,
                 "paragraph": "1", "quotation": "fixture", "kind": "value"}
        found = registration_candidates(claim, index)
        self.assertEqual([r["law_id"] for r in found], [source["law"]])
        self.assertTrue(found[0]["norm_module"])
        with contextlib.redirect_stdout(io.StringIO()) as report:
            self.assertEqual(resolve_discovered([claim], registered_sources(regs), regs), {})
        self.assertIn("human confirmation required", report.getvalue())
        self.assertNotIn("MATCHED", report.getvalue())
        self.assertEqual(registration_candidates(dict(claim, title="未登记测试法"), index), [])
        with patch("build_norm_verify.norm_data_module", return_value=None):
            with contextlib.redirect_stdout(io.StringIO()) as report:
                self.assertEqual(resolve_discovered([dict(claim, registration="registered")], registered_sources(regs), regs), {})
            self.assertIn("Norm unavailable", report.getvalue())

    def test_same_source_requires_distinct_explicit_model_associations(self):
        regs = json.loads(REGISTRATIONS.read_text(encoding="utf-8"))
        anchor = {"registration": "pending", "law": "fixture", "title": "测试法",
                  "edition": "2000-01-01", "article": 1, "suffix": 0,
                  "paragraph": "1", "quotation": "fixture", "kind": "value"}
        first = dict(anchor, declaration="Fixture.first", models=["Fixture.ruleA"])
        second = dict(anchor, declaration="Fixture.second", models=["Fixture.ruleB"])
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(resolve_discovered([first, second], registered_sources(regs), regs), {})
            for models in (["Fixture.ruleA"], ["Fixture.ruleA", "Fixture.ruleB"], []):
                with self.subTest(models=models), self.assertRaisesRegex(ValueError, "Duplicate or overlapping"):
                    resolve_discovered([first, dict(second, models=models)], registered_sources(regs), regs)
            # Two different typed aspects may legitimately derive from one
            # legal model; same typed aspect still rejects overlap.
            a = dict(first, meaningType="List Seat")
            b = dict(second, meaningType="List NumberSpecified", models=["Fixture.ruleA"])
            self.assertEqual(resolve_discovered([a, b], registered_sources(regs), regs), {})
            with self.assertRaisesRegex(ValueError, "Duplicate or overlapping"):
                resolve_discovered([a, dict(b, meaningType="List Seat")], registered_sources(regs), regs)
