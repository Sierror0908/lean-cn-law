"""Root attribution regressions over the public synthetic fixture."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import review_proof_version as proof
from proof_version_fixtures import fixture, trusted_fixture


class RootCoverageTests(unittest.TestCase):
    def setUp(self):
        _, self.snapshot, _ = fixture()

    def version(self, snapshot):
        return proof.Versions(trusted_fixture(snapshot)).material(snapshot["questions"]["main"])

    def add_part(self, question, theorem):
        part = dict(question["primary"], id="supplement", theorem=theorem, support=[])
        question["other"].append(part)
        question["aliases"].append("supplement")
        question["sources"].append(["scan", "supplement"])
        return part

    def test_existing_graph_node_is_not_an_attributed_root(self):
        changed = deepcopy(self.snapshot)
        changed["questions"]["main"]["theorems"].append("Example.helper")
        engine = proof.Versions(trusted_fixture(changed))
        original = engine.material(self.snapshot["questions"]["main"])
        self.assertEqual(original["state"], "known")
        version = engine.material(changed["questions"]["main"])
        self.assertEqual(version["state"], "unknown")
        self.assertIsNone(version["digest"])
        self.assertIn("root_without_part:Example.helper", version["gaps"])
        self.assertEqual(engine.material(self.snapshot["questions"]["main"]), original)

    def test_two_parts_may_share_the_same_attributed_root(self):
        changed = deepcopy(self.snapshot)
        self.add_part(changed["questions"]["main"], "Example.main")
        self.assertEqual(self.version(changed)["state"], "known")

    def test_auxiliary_root_need_not_be_duplicated_in_global_roots(self):
        changed = deepcopy(self.snapshot)
        question = changed["questions"]["main"]
        question["theorems"] = ["Example.main"]
        question["primary"]["support"] = []
        self.add_part(question, "Example.support")
        version = self.version(changed)
        self.assertEqual(version["state"], "known")
        self.assertEqual(version["graphDigest"], self.version(self.snapshot)["graphDigest"])

    def test_part_name_without_file_still_cannot_establish_ownership(self):
        changed = deepcopy(self.snapshot)
        question = changed["questions"]["main"]
        question["theorems"].append("Example.helper")
        self.add_part(question, "Example.helper")["proof"] = None
        version = self.version(changed)
        self.assertEqual(version["state"], "unknown")
        self.assertIn("root_file_unattributed:supplement", version["gaps"])


if __name__ == "__main__":
    unittest.main()
