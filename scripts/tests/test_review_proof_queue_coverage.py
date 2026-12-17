"""Coverage events are diagnostic; only comparable content adds queue work."""
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_review as review
import review_impact as impact
import review_proof_queue as queue
import review_proof_version as proof
from proof_version_fixtures import SyntheticIndex, fixture, replay_fixture, trusted_fixture


class ChangedIndex(SyntheticIndex):
    def describe(self, roots, graph):
        return {"fixture": "changed binding content"}, []


class CoverageTests(unittest.TestCase):
    def setUp(self):
        self.data, self.snapshot, _ = fixture()
        self.before = trusted_fixture(self.snapshot)
        self.assertEqual(self.version(self.before)["state"], "known")
        adapter = patch.object(proof, "extension", return_value=None)
        adapter.start()
        self.addCleanup(adapter.stop)

    def version(self, evidence):
        return proof.Versions(evidence).material(evidence.snapshot["questions"]["main"])

    def coverage_only(self, before, after):
        manifest, packets = queue.build_bundle(before, after, self.data)
        self.assertEqual((manifest["proof_changes"], manifest["queue"], packets), ({}, [], []))
        self.assert_coverage(manifest, before, after)
        self.assertNotEqual(manifest["proof_coverage"]["before"], manifest["proof_coverage"]["after"])
        return manifest

    def assert_coverage(self, manifest, before, after):
        self.assertEqual(set(manifest), {"purpose", "comparison", "queue", "excluded", "evidence",
            "declaration_evidence", "coverage", "proof_changes", "proof_coverage"})
        for side, evidence in (("before", before), ("after", after)):
            version = self.version(evidence)
            self.assertEqual(manifest["proof_coverage"][side], dict(
                known=int(version["state"] == "known"), none=int(version["state"] == "none"),
                unknown={"main": version["gaps"]} if version["state"] == "unknown" else {}))

    def test_origins_loss_recovery_and_changed_gap_reasons(self):
        lost = replace(self.before, origins={})
        partial = replace(self.before, origins={"Example.main": "CnLaw/Fixture.lean"})
        for before, after in ((self.before, lost), (lost, self.before), (lost, partial)):
            with self.subTest(states=(self.version(before)["state"], self.version(after)["state"])):
                for key in ("graphDigest", "observedDigest"):
                    self.assertEqual(self.version(before)[key], self.version(after)[key])
                self.coverage_only(before, after)

    def test_missing_graph_or_bindings_is_not_content_loss_or_recovery(self):
        for missing in (replace(self.before, snapshot=dict(self.snapshot, declarations=None)),
                        replace(self.before, bindings=None)):
            for before, after in ((self.before, missing), (missing, self.before)):
                with self.subTest(gaps=self.version(missing)["gaps"], recovery=after is self.before):
                    self.coverage_only(before, after)

    def test_partial_graph_loss_and_recovery_only_record_coverage(self):
        partial = {name: node for name, node in self.snapshot["declarations"].items() if name != "Example.support"}
        for graph in ({}, partial):
            missing = replace(self.before, snapshot=dict(self.snapshot, declarations=graph))
            for before, after in ((self.before, missing), (missing, self.before)):
                with self.subTest(nodes=sorted(graph), recovery=after is self.before):
                    manifest = self.coverage_only(before, after)
                    self.assertIn(dict(id="main", reason="unverified_proof_graph"), manifest["excluded"])

    def test_material_change_remains_queued_with_an_unverified_graph(self):
        data = deepcopy(self.data)
        row = data["groups"][0][0]
        row["proof"] = "CnLaw/Changed.lean"
        row["evidence"]["files"] = [row["proof"]]
        row["key"] = review.question_key(row)
        for graph in (None, {}):
            snapshot = dict(self.snapshot, declarations=graph, questions={"main": review.evidence_material(row)})
            manifest, packets = queue.build_bundle(self.before, trusted_fixture(snapshot), data)
            self.assertEqual(manifest["proof_changes"], {})
            self.assertEqual([p["id"] for p in packets], ["main"])
            self.assertTrue(manifest["queue"][0]["material"])
            self.assertEqual(manifest["queue"][0]["paths"], [])
            self.assertEqual(packets[0]["key"], row["key"])
            self.assertEqual(packets[0]["proofVersion"]["state"], "unknown")
            self.assertNotIn(dict(id="main", reason="unverified_proof_graph"), manifest["excluded"])

    def test_missing_root_does_not_hide_a_changed_complete_common_root(self):
        for change in ("none", "unrelated", "helper"):
            snapshot = deepcopy(self.snapshot)
            del snapshot["declarations"]["Example.support"]
            if change == "helper":
                snapshot["declarations"]["Example.helper"]["value"] = "d" * 64
            elif change == "unrelated":
                snapshot["declarations"]["Unrelated.value"] = dict(type="a" * 64, value="d" * 64, deps=[])
            partial = trusted_fixture(snapshot)
            for before, after in ((self.before, partial), (partial, self.before)):
                with self.subTest(change=change, recovery=after is self.before):
                    paths = [["Example.main", "Example.helper"]] if change == "helper" else []
                    raw = impact.compare(before.snapshot, after.snapshot)["affected"]["main"]
                    self.assertEqual(raw, dict(material=[], paths=paths + [["Example.support"]]))
                    manifest, packets = queue.build_bundle(before, after, self.data)
                    self.assert_coverage(manifest, before, after)
                    self.assertEqual(manifest["evidence"]["main"]["paths"], paths)
                    self.assertIn("Example.support", manifest["declaration_evidence"])
                    if not paths:
                        self.assertEqual((manifest["proof_changes"], manifest["queue"], packets), ({}, [], []))
                        continue
                    self.assertEqual(set(manifest["proof_changes"]), {"main"})
                    self.assertEqual([p["id"] for p in packets], ["main"])
                    self.assertEqual(len(manifest["queue"]), 1)
                    self.assertEqual(manifest["queue"][0]["paths"], paths)
                    self.assertEqual(manifest["queue"][0]["material"], [])
                    self.assertEqual(packets[0]["proofVersion"]["state"], self.version(after)["state"])
                    self.assertNotIn(dict(id="main", reason="unverified_proof_graph"), manifest["excluded"])

    def test_common_root_change_requires_both_sources_to_be_trusted(self):
        snapshot = deepcopy(self.snapshot)
        del snapshot["declarations"]["Example.support"]
        snapshot["declarations"]["Example.helper"]["value"] = "d" * 64
        for untrusted in ((0,), (1,), (0, 1)):
            with self.subTest(untrusted=untrusted):
                pair = [self.before, trusted_fixture(snapshot)]
                for side in untrusted:
                    pair[side] = replace(pair[side], gaps=("source_unverified",))
                manifest, packets = queue.build_bundle(*pair, self.data)
                self.assertEqual((manifest["proof_changes"], manifest["queue"], packets), ({}, [], []))
                self.assertIn(dict(id="main", reason="unverified_proof_graph"), manifest["excluded"])

    def test_complete_common_root_binding_change_survives_another_missing_root(self):
        data, cases = replay_fixture()
        for label in ("source-edition", "reading", "unrelated"):
            partial = deepcopy(cases[label])
            del partial.snapshot["declarations"]["Example.support"]
            for before, after in ((cases["before"], partial), (partial, cases["before"])):
                with self.subTest(case=label, recovery=after is cases["before"]):
                    manifest, packets = queue.build_bundle(before, after, data)
                    changed = label != "unrelated"
                    self.assertEqual([p["id"] for p in packets], ["main"] if changed else [])
                    self.assertEqual(set(manifest["proof_changes"]), {"main"} if changed else set())
                    if changed:
                        self.assertEqual(len(manifest["queue"]), 1)
                        self.assertEqual(manifest["queue"][0]["material"], [])
                        self.assertEqual(manifest["queue"][0]["paths"], [])
                        self.assertNotIn(dict(id="main", reason="unverified_proof_graph"), manifest["excluded"])

    def test_dependency_enumeration_is_never_a_dispatch_reason(self):
        for changed in (False, True):
            snapshot = deepcopy(self.snapshot)
            snapshot["declarations"]["Example.main"]["deps"].reverse()
            snapshot["declarations"]["Example.support"]["deps"] *= 2
            if changed:
                snapshot["declarations"]["Example.helper"]["value"] = "d" * 64
            manifest, packets = queue.build_bundle(self.before, trusted_fixture(snapshot), self.data)
            self.assertEqual([p["id"] for p in packets], ["main"] if changed else [])
            self.assertEqual(set(manifest["proof_changes"]), {"main"} if changed else set())
            if changed:
                self.assertEqual(manifest["queue"][0]["paths"], [["Example.main", "Example.helper"]])

    def test_identical_known_and_incomplete_inputs_have_no_events(self):
        for evidence in (self.before, replace(self.before, origins={}),
                         replace(self.before, bindings=None),
                         replace(self.before, snapshot=dict(self.snapshot, declarations=None))):
            with self.subTest(gaps=self.version(evidence)["gaps"]):
                manifest, packets = queue.build_bundle(evidence, evidence, self.data)
                self.assertEqual((manifest["proof_changes"], manifest["queue"], packets), ({}, [], []))
                self.assert_coverage(manifest, evidence, evidence)
                self.assertEqual(manifest["proof_coverage"]["before"], manifest["proof_coverage"]["after"])

    def test_graph_change_survives_simultaneous_origins_or_bindings_loss(self):
        snapshot = deepcopy(self.snapshot)
        snapshot["declarations"]["Example.helper"]["value"] = "d" * 64
        for missing in (dict(origins={}), dict(bindings=None)):
            with self.subTest(missing=missing):
                after = replace(trusted_fixture(snapshot), **missing)
                manifest, packets = queue.build_bundle(self.before, after, self.data)
                self.assertEqual(set(manifest["proof_changes"]), {"main"})
                self.assert_coverage(manifest, self.before, after)
                self.assertEqual([p["id"] for p in packets], ["main"])
                self.assertEqual(packets[0]["key"], self.data["groups"][0][0]["key"])
                self.assertEqual(packets[0]["proofVersion"]["state"], "unknown")

    def test_verified_binding_change_survives_origins_loss(self):
        after = replace(self.before, bindings=ChangedIndex(), origins={})
        manifest, packets = queue.build_bundle(self.before, after, self.data)
        self.assertEqual(self.version(self.before)["graphDigest"], self.version(after)["graphDigest"])
        self.assertEqual(set(manifest["proof_changes"]), {"main"})
        self.assert_coverage(manifest, self.before, after)
        self.assertEqual([p["id"] for p in packets], ["main"])

    def test_unverified_binding_difference_remains_unresolved(self):
        after = replace(self.before, bindings=ChangedIndex(), gaps=("source_unverified",))
        self.assertNotEqual(self.version(self.before)["observedDigest"], self.version(after)["observedDigest"])
        manifest = self.coverage_only(self.before, after)
        self.assertIn("source_unverified", manifest["proof_coverage"]["after"]["unknown"]["main"])


if __name__ == "__main__":
    unittest.main()
