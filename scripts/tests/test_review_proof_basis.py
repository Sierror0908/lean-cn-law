"""Current proof witnesses are strict; historical receipts keep five fields."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_review as review
import review_exchange as exchange
import review_proof_version as proof
import review_proof_queue as queue
from proof_version_fixtures import d_witnesses, fixture, replay_fixture, trusted_fixture


class BasisTests(unittest.TestCase):
    def setUp(self):
        self.data, self.snapshot, _ = fixture()
        self.known = proof.attach(self.data, trusted_fixture(self.snapshot))
        self.packet = next(exchange.packets(self.known))
        self.assertEqual(proof.basis(self.packet)["state"], "known")
        self.answer = dict(id=self.packet["id"], key=self.packet["key"],
                           assessment="unknown", reason="Research only", sources=[])

    def test_invalid_known_cannot_reuse_even_an_identical_export(self):
        version = self.packet["proofVersion"]
        mutations = [("schema", "review-proof/1"), ("gaps", None), ("gaps", ["missing"]),
                     ("gaps", {}), ("coverage", None), ("coverage", []), ("coverage", {})]
        for field in ("digest", "observedDigest", "graphDigest"):
            mutations.extend((field, value) for value in (None, "A" * 64, "a" * 63, "a" * 64 + "\n"))
        different = ("0" if version["digest"][0] != "0" else "1") * 64
        mutations.append(("observedDigest", different))
        for field in ("graph", "files", "sources"):
            coverage = dict(version["coverage"], **{field: "unverified"})
            mutations.append(("coverage", coverage))
            mutations.append(("coverage", {k: v for k, v in version["coverage"].items() if k != field}))
        for field, value in mutations:
            with self.subTest(field=field, value=value):
                data = deepcopy(self.known)
                data["groups"][0][0]["proofVersion"][field] = value
                packet = next(exchange.packets(data))
                self.assertEqual(proof.basis(packet), dict(proof.basis(self.packet), state="unknown", proof=None))
                for left, right in ((packet, deepcopy(packet)), (packet, self.packet), (self.packet, packet)):
                    self.assertFalse(exchange.same_packet(left, right))
                with self.assertRaises(ValueError):
                    exchange.prepare(data, [review.canonical(packet)], [review.canonical(self.answer)], "Tool")
                packet["proofSource"] = dict(repository=proof.REPOSITORY, revision="a" * 40)
                other = dict(packet, proofSource=dict(packet["proofSource"], revision="b" * 40))
                self.assertFalse(exchange.same_packet(packet, other))
        for value in (None, [], "known"):
            packet = dict(self.packet, proofVersion=value)
            self.assertEqual(proof.basis(packet)["state"], "unknown")
            self.assertFalse(exchange.same_packet(packet, deepcopy(packet)))

    def test_valid_receipt_and_source_revision_equivalence_remain_compatible(self):
        receipt = proof.basis(self.packet)
        self.assertEqual(set(receipt), {"id", "key", "edition", "state", "proof"})
        self.assertEqual(receipt["proof"], self.packet["proofVersion"]["digest"])
        self.assertTrue(exchange.same_packet(self.packet, deepcopy(self.packet)))
        current = dict(self.packet, proofSource=dict(repository=proof.REPOSITORY, revision="a" * 40))
        exported = dict(current, proofSource=dict(current["proofSource"], revision="b" * 40))
        self.assertTrue(exchange.same_packet(current, exported))
        self.assertEqual(proof.basis(current), proof.basis(exported))

    def test_default_five_field_answers_and_unknown_preparation_still_work(self):
        unknown = trusted_fixture(self.snapshot)
        unknown.origins = {}
        for data in (self.data, proof.attach(self.data, unknown)):
            with self.subTest(explicit="proofVersion" in data["groups"][0][0]):
                packet = next(exchange.packets(data))
                self.assertTrue(exchange.same_packet(packet, deepcopy(packet)))
                result = exchange.prepare(data, [review.canonical(packet)], [review.canonical(self.answer)], "Tool")
                record = result["records"][0]
                self.assertEqual((record["choice"], record["reason"], record["finished"]), ("", "", False))
                self.assertEqual(record["basis"]["state"], "unknown")
                self.assertEqual(set(self.answer), {"id", "key", "assessment", "reason", "sources"})
        self.assertNotIn("proofVersion", next(exchange.packets(self.data)))


class ReplayTests(unittest.TestCase):
    def test_d_matrix_checks_both_sides_before_equal_packet_shortcut(self):
        data, cases = replay_fixture()
        packet = next(exchange.packets(proof.attach(data, cases["before"])))
        for label, version in d_witnesses(packet["proofVersion"]).items():
            with self.subTest(case=label):
                altered = dict(packet, proofVersion=version)
                valid = label == "valid"
                self.assertEqual(proof.basis(altered)["state"], "known" if valid else "unknown")
                for left, right in ((altered, deepcopy(altered)), (altered, packet), (packet, altered)):
                    self.assertEqual(exchange.same_packet(left, right), valid)

    def test_d_evidence_changes_and_rollbacks_keep_the_question_packet(self):
        data, cases = replay_fixture()
        old = next(exchange.packets(proof.attach(data, cases["before"])))
        with patch.object(proof, "extension", return_value=None):
            for label, evidence in cases.items():
                with self.subTest(case=label):
                    packet = next(exchange.packets(proof.attach(data, evidence)))
                    self.assertEqual({k: v for k, v in packet.items() if k != "proofVersion"},
                                     {k: v for k, v in old.items() if k != "proofVersion"})
                    changed = label in ("after", "source-edition", "reading", "relation")
                    self.assertEqual(proof.basis(packet) != proof.basis(old), changed or label == "unknown")
                    for before, after in ((cases["before"], evidence), (evidence, cases["before"])):
                        manifest, packets = queue.build_bundle(before, after, data)
                        self.assertEqual([p["id"] for p in packets], ["main"] if changed else [])
                        self.assertEqual(set(manifest["proof_changes"]), {"main"} if changed else set())
                        if changed:
                            self.assertEqual(len(manifest["queue"]), 1)
                            self.assertEqual(manifest["queue"][0]["material"], [])
                    restored = next(exchange.packets(proof.attach(data, cases["before"])))
                    self.assertEqual(proof.basis(restored), proof.basis(old))


if __name__ == "__main__":
    unittest.main()
