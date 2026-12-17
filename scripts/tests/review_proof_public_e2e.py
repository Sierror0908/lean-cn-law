"""Explicit integration over freshly collected public compiler output, not fixtures.

PROOF_PUBLIC_CHECKOUT and PROOF_PUBLIC_EVIDENCE must name the clean public source
checkout and output of review_proof_version.py --sample --bindings --verify-public.
Only a newly created local clone is mutated for the stale-source counterexample.
"""
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_review as review
import review_exchange as exchange
import review_proof_sample as sample
import review_proof_version as proof


@unittest.skipUnless(os.environ.get("PROOF_PUBLIC_CHECKOUT") and os.environ.get("PROOF_PUBLIC_EVIDENCE"),
                     "explicit real public compiled evidence is required; no synthetic substitute")
class PublicCompiledEvidence(unittest.TestCase):
    def setUp(self):
        self.root = Path(os.environ["PROOF_PUBLIC_CHECKOUT"])
        self.path = Path(os.environ["PROOF_PUBLIC_EVIDENCE"])
        self.data = sample.sample_data(self.root)

    def test_real_public_root_and_file_verified_source_corpus_gap_remains_explicit(self):
        evidence = proof.read_evidence(self.path, root=self.root)
        self.assertEqual(evidence.gaps, ())
        data = proof.attach(self.data, evidence)
        packet = next(exchange.packets(data))
        self.assertEqual(packet["proofVersion"]["state"], "unknown")
        self.assertEqual(packet["proofVersion"]["gaps"], ["source_corpus_unavailable:cn_07_021"])
        self.assertEqual(packet["proofVersion"]["coverage"], dict(graph="verified", files="verified", sources="unverified"))
        self.assertEqual(evidence.origins[sample.THEOREM], sample.PROOF)
        self.assertEqual(packet["proofSource"]["revision"], evidence.source["head"])
        self.assertIn("CnLaw.Semantics.BlackSoil.ban", evidence.snapshot["declarations"][sample.THEOREM]["deps"])
        answer = dict(id=packet["id"], key=packet["key"], assessment="unknown", reason="Synthetic tool text, not a legal opinion", sources=[])
        prepared = exchange.prepare(data, [review.canonical(packet)], [review.canonical(answer)], "Synthetic smoke test")
        record = prepared["records"][0]
        self.assertIsNone(record["basis"]["proof"])
        self.assertEqual(record["basis"]["state"], "unknown")
        self.assertEqual((record["choice"], record["reason"], record["finished"]), ("", "", False))

    def test_real_compiled_old_graph_is_refused_after_helper_edit_and_new_commit(self):
        with tempfile.TemporaryDirectory() as temp:
            clone = Path(temp)/"checkout"
            subprocess.run(["git", "clone", "--quiet", "--shared", str(self.root), str(clone)], check=True,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            clean = proof.read_evidence(self.path, root=clone)
            clean_version = proof.attach(self.data, clean)["groups"][0][0]["proofVersion"]
            self.assertEqual(clean_version["gaps"], ["source_corpus_unavailable:cn_07_021"])
            self.assertEqual(clean_version["coverage"]["files"], "verified")
            path = clone/sample.PROOF
            text = path.read_text(encoding="utf-8")
            old = "(theft.or excessive).or illegalTrade"
            self.assertEqual(text.count(old), 1)
            path.write_text(text.replace(old, "(theft.and excessive).or illegalTrade"), encoding="utf-8", newline="\n")
            data = sample.sample_data(clone)
            self.assertEqual(data["groups"][0][0]["key"], self.data["groups"][0][0]["key"])
            dirty = proof.attach(data, proof.read_evidence(self.path, root=clone))["groups"][0][0]
            self.assertEqual(dirty["proofVersion"]["state"], "unknown")
            self.assertIn("checkout_dirty", dirty["proofVersion"]["gaps"])
            self.assertNotIn("proofSource", dirty)
            subprocess.run(["git", "add", sample.PROOF], cwd=clone, check=True)
            subprocess.run(["git", "-c", "user.name=Public sample test", "-c", "user.email=test@example.invalid",
                            "commit", "-qm", "local stale-source counterexample"], cwd=clone, check=True)
            stale = proof.read_evidence(self.path, root=clone)
            self.assertIn("checkout_mismatch", stale.gaps)
            self.assertIsNone(proof.attach(data, stale)["groups"][0][0]["proofVersion"]["digest"])


if __name__ == "__main__":
    unittest.main()
