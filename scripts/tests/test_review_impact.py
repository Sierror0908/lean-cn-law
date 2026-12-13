"""Public evidence differences, with and without the optional Lean graph."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import review_impact as impact


def declaration(*deps, signature="a", value=None):
    return {"type": signature * 64, "value": value and value * 64, "deps": list(deps)}


def question(rid, *names):
    return dict(id=rid, edition="edition", aliases=[], other=[], title="Example",
                theorems=list(names), evidence=dict(files=[], sources=[["channel", rid]],
                                                    theorems=list(names)))


class ImpactTests(unittest.TestCase):
    def setUp(self):
        self.data = {"edition": "edition", "groups": [[question("first", "a", "b"),
                     dict(question("control", "c"), status="confirmed")], [{"id": "pair"}]]}
        self.base = impact.snapshot(self.data, "base")
        self.base["declarations"] = {"a": declaration("helper"), "b": declaration(),
                                     "c": declaration(), "helper": declaration("leaf", value="d"),
                                     "leaf": declaration("helper", value="b")}

    def test_material_uses_all_ledger_questions_only(self):
        data = deepcopy(self.data)
        first = data["groups"][0][0]
        first["theorems"].reverse()
        first["line"] = 37
        first["reason"] = "private note"
        current = impact.snapshot(data, "head")
        self.assertNotIn("private note", impact.encode(current))
        self.assertEqual(set(current["questions"]), {"first", "control"})
        report = impact.compare(self.base, current)
        self.assertFalse(report["compared_declarations"])
        self.assertEqual(report["affected"], {
            "first": {"material": ["primary.support", "primary.theorem"], "paths": []}})
        first["theorems"].reverse()
        self.assertEqual(impact.compare(self.base, impact.snapshot(data, "head"))["affected"], {})

    def test_transitive_and_direct_changes(self):
        current = deepcopy(self.base)
        graph = current["declarations"]
        graph["leaf"]["value"] = "e" * 64
        graph["b"]["type"] = "c" * 64
        report = impact.compare(self.base, current)
        self.assertTrue(report["compared_declarations"])
        self.assertEqual(report["declaration_changes"], {"b": ["type"], "leaf": ["value"]})
        self.assertEqual(report["affected"], {
            "first": {"material": [], "paths": [["a", "helper", "leaf"], ["b"]]}})
        self.assertEqual(impact.compare(current, current)["affected"], {})

    def test_removed_dependencies_and_unresolved_references(self):
        newer = deepcopy(self.base)
        g = newer["declarations"]
        g["a"]["deps"] = []
        for name in ("b", "helper", "leaf"):
            del g[name]
        report = impact.compare(self.base, newer)
        self.assertEqual(report["unresolved"], {"first": {"after": ["b"]}})
        self.assertEqual(report["declaration_changes"]["helper"], ["removed"])
        self.assertEqual(report["affected"]["first"]["paths"], [["a"], ["b"]])
        self.assertIn("first", impact.compare(newer, newer)["unresolved"])

    def test_unlinked_is_independent_of_resolution_and_compilation(self):
        data = {"edition": "edition", "groups": [[question("bare"), question("linked", "t")]]}
        plain = impact.snapshot(data, "head")
        empty = dict(plain, declarations={})
        full = dict(plain, declarations={"t": declaration()})
        for before, after, uncompiled, missing in (
            (plain, plain, ["before", "after"], {}),
            (plain, empty, ["before"], {"linked": {"after": ["t"]}}),
            (full, plain, ["after"], {}),
            (empty, empty, [], {"linked": {"before": ["t"], "after": ["t"]}}),
            (full, full, [], {}),
        ):
            with self.subTest(uncompiled=uncompiled, missing=missing):
                report = impact.compare(before, after)
                self.assertEqual(report["uncompiled_sides"], uncompiled)
                self.assertEqual(report["compared_declarations"], not uncompiled)
                self.assertEqual(report["unlinked"], {"bare": ["before", "after"]})
                self.assertEqual(report["unresolved"], missing)
                self.assertEqual(report["affected"], {})

    def test_evidence_without_a_display_card_can_supply_a_root(self):
        row = question("first")
        row["aliases"] = ["extra"]
        row["evidence"]["sources"].append(["channel", "extra"])
        row["evidence"]["extra"] = [dict(id="extra", support=["t"])]
        data = impact.snapshot({"edition": "edition", "groups": [[row]]}, "head")
        data["declarations"] = {}
        report = impact.compare(data, impact.decode(impact.encode(data)))
        self.assertEqual(report["unlinked"], {})
        self.assertEqual(report["unresolved"], {"first": {"before": ["t"], "after": ["t"]}})

    def test_unlinked_only_on_existing_side_without_roots(self):
        data = {"edition": "edition", "groups": [[question("first"), question("new")]]}
        report = impact.compare(self.base, impact.snapshot(data, "head"))
        self.assertEqual(report["unlinked"], {"first": ["after"], "new": ["after"]})
        self.assertIn("primary.theorem", report["affected"]["first"]["material"])

    def test_new_and_dropped_questions_and_secondary_roots(self):
        data = deepcopy(self.data)
        data["groups"][0][1] = question("new", "t")
        first = data["groups"][0][0]
        first["other"] = [dict(id="merged", theorems=["support"])]
        first["aliases"] = ["merged"]
        first["evidence"]["sources"].append(["channel", "merged"])
        with patch("review_declarations.collect", return_value={}) as collect:
            current = impact.snapshot(data, "head", lean=True)
        collect.assert_called_once_with(["a", "b", "support", "t"])
        changed = impact.compare(self.base, impact.decode(impact.encode(current)))["affected"]
        self.assertEqual(changed["control"]["material"], ["removed"])
        self.assertEqual(changed["new"]["material"], ["added"])
        self.assertEqual(changed["first"]["material"], ["aliases", "other", "sources"])

    def test_invalid_or_damaged_snapshots(self):
        text = impact.encode(self.base)
        self.assertEqual(impact.decode(text), self.base)
        for bad in (text.replace('"head":"base"', '"head":"other"'), text[:-3],
                    '{"snapshot":{},"snapshot":{}}', '{"records":[]}', impact.encode({})):
            with self.assertRaises(ValueError):
                impact.decode(bad)
        for path in (("declarations", "leaf"), ("questions", "first", "primary")):
            data = deepcopy(self.base)
            node = data
            for key in path[:-1]:
                node = node[key]
            del node[path[-1]]
            with self.assertRaises(ValueError):
                impact.decode(impact.encode(data))

    def test_incomplete_evidence_with_recomputed_digest(self):
        for field in ("quote", "proof", "date", "related"):
            data = deepcopy(self.base)
            del data["questions"]["first"]["primary"][field]
            with self.subTest(field=field), self.assertRaises(ValueError):
                impact.decode(impact.encode(data))
        for key, value in (("sources", []), ("sources", [["channel"]]), ("files", [None]),
                           ("theorems", [[]]), ("changes", [None]), ("aliases", ["unknown"])):
            data = deepcopy(self.base)
            data["questions"]["first"][key] = value
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                impact.decode(impact.encode(data))

    def test_invalid_declaration_shapes(self):
        for field, value in (("deps", [[]]), ("type", None), ("value", 42)):
            data = deepcopy(self.base)
            data["declarations"]["a"][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                impact.decode(impact.encode(data))

    def test_paths_are_shortest_and_deterministic(self):
        graph = self.base["declarations"]
        graph["a"]["deps"] = ["helper", "leaf"]
        current = deepcopy(self.base)
        for name in ("leaf", "helper"):
            current["declarations"][name]["value"] = "f" * 64
        reordered = dict(current, declarations=dict(reversed(current["declarations"].items())))
        report = impact.compare(self.base, current)
        self.assertEqual(report, impact.compare(self.base, reordered))
        self.assertEqual(report["affected"]["first"]["paths"], [["a", "helper"]])
        current["declarations"]["helper"] = graph["helper"]
        self.assertEqual(impact.compare(self.base, current)["affected"]["first"]["paths"], [["a", "leaf"]])

    def test_cli_snapshot_and_diff(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = str(Path(tmp) / "snap.json")
            with patch.object(impact.review, "collect", return_value=self.data), \
                    patch.object(impact.subprocess, "check_output", side_effect=["abc", ""]), \
                    patch.object(sys, "argv", ["tool", "snapshot", "-o", out]):
                impact.main()
            with patch.object(sys, "argv", ["tool", "diff", out, out]), patch("builtins.print") as show:
                impact.main()
            report = json.loads(show.call_args.args[0])
            self.assertEqual(report["before"], "abc")
            self.assertEqual(report["affected"], {})
            self.assertFalse(report["compared_declarations"])
