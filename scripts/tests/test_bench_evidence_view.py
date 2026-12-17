"""Exercise actual input binding and the offline view without Lean or external reports."""
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import bench_evidence_view as evidence
import leanlawbench_tasks as spec


class ViewTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tasks = spec.catalog("mutation")

    def setUp(self):
        version = evidence.load(spec.replay.engine.OUT_JSON)["lean_version"]
        meta = dict(schema_version=1, lean_version=version, benchmark_sha256=spec.BENCHMARK,
                    scope="module_local")
        self.probe = dict(meta, cases=[])
        self.search = dict(meta, cases=[], cohort="historical")
        for key, task in self.tasks.items():
            name = key.split("/")[1]
            target = task["target"]
            contract = evidence.PROBES[target["fingerprint"]]
            p = dict(id=name, **target, verdict="inconclusive", scope=contract.scope,
                     input=contract.expression, expected=contract.expected, control=contract.control)
            s = dict(id=name, **target, status="no_witness", tested=12)
            if name == "social-24":
                p.update(verdict="equivalent", observed=contract.expected)
            if name == "economic-14":
                p.update(verdict="outside_valid_only", observed=contract.alternative)
                s.update(status="rejected_input", domain="rejected_input", input=contract.expression,
                         validator=contract.expression.replace("specialAdditionalTotalFen",
                                                               "SpecialAdditionalDeductions.valid"),
                         expected=contract.expected, observed=contract.alternative)
            self.probe["cases"].append(p)
            self.search["cases"].append(s)
        self.search["cases"].reverse()
        self.joined = spec.join(self.tasks, self.probe, self.search)

    def supplement(self, name, **details):
        key = "semantic_mutation/" + name
        return dict(task_id=key, task_sha256=spec.digest(self.tasks[key]), source="fixture", **details)

    def read(self, *extra):
        return evidence.view(self.tasks, self.probe, self.search, self.joined, list(extra))

    def test_alignment_is_not_verification(self):
        result = self.read()
        self.assertEqual(len(result["tasks"]), 32)
        row = spec.index(result["tasks"])["semantic_mutation/social-24"]
        self.assertEqual(result["alignment"], "inputs_only")
        self.assertEqual(row["behavior"]["search"], "no_witness")
        self.assertEqual(row["proofs"][0]["scope"], "all_nat")
        self.assertEqual(row["proofs"][0]["verification"], "reported")
        self.assertEqual(row["fixed"]["verification"], "missing")
        self.assertIsNone(row["compilation"]["downstream"])
        self.assertFalse(result["paused"])
        self.search["cases"][0]["tested"] += 1
        with self.assertRaisesRegex(ValueError, "join mismatch"):
            self.read()

    def test_invalid_point_does_not_hide_later_valid_witness(self):
        key = "semantic_mutation/economic-14"
        original = spec.index(self.read()["tasks"])[key]
        self.assertFalse(original["domain"]["accepted"])
        self.assertEqual(len(original["domain"]["rejected"]), 2)
        self.assertEqual(original["proofs"][0]["comparison_scope"], "valid")
        for w in original["behavior"]["witnesses"]:
            self.assertIsNone(w["comparison_scope"])
        point = self.supplement("economic-14", kind="witness", scope="valid",
                                input=original["behavior"]["witnesses"][0]["input"].replace("13,", "12,"),
                                expected="1", observed="2",
                                domain="accepted_input")
        result = self.read(point, point)
        self.assertEqual(result["paused"], [key])
        row = spec.index(result["tasks"])[key]
        self.assertEqual(row["statistics"], "paused")
        self.assertEqual(len(row["domain"]["accepted"]), 1)
        self.assertEqual(row["domain"]["rejected"], original["domain"]["rejected"])
        self.assertEqual(row["conflicts"][0]["proof"], row["proofs"][0]["evidence_sha256"])
        self.assertEqual(row["conflicts"][0]["witness"], spec.digest(point))
        for changed in (dict(point, scope="model"), dict(point, domain="unknown")):
            self.assertFalse(self.read(changed)["paused"])

    def test_scopes_are_source_specific(self):
        counts = {"proposal": 0, "validator": 0, "outside_valid": 0}
        for p in self.probe["cases"]:
            if p["scope"] in counts:
                counts[p["scope"]] += 1
                p.update(observed=evidence.PROBES[p["fingerprint"]].alternative)
                if p["scope"] != "outside_valid":
                    p.update(verdict="changed")
                s = next(r for r in self.search["cases"] if r["id"] == p["id"])
                if p["scope"] != "outside_valid":
                    s.update(status="strengthened", input=p["input"], expected=p["expected"],
                             observed=p["observed"], theorem="fixture", refutation="fixture")
        self.assertEqual(counts, {"proposal": 3, "validator": 3, "outside_valid": 1})
        self.joined = spec.join(self.tasks, self.probe, self.search)
        for row in self.read()["tasks"]:
            scope = row["behavior"]["probe_scope"]
            if scope in counts:
                a, b = row["behavior"]["witnesses"]
                self.assertEqual(a["scope"], scope)
                self.assertIsNone(b["scope"])
                if scope != "outside_valid":
                    self.assertIsNone(row["proofs"][0]["scope"])
                    self.assertIsNone(row["proofs"][0]["comparison_scope"])

    def test_nat_search_needs_no_validator_but_requires_matching_typed_call(self):
        key = "semantic_mutation/social-24"
        s = next(r for r in self.search["cases"] if r["id"] == "social-24")
        for expression, observed, pause in [
                ("doubleWagePenaltyMonths 2", "2", True),
                ("doubleWagePenaltyMonths -1", "2", False),
                ("other 2", "2", False),
                ("doubleWagePenaltyMonths 2", "true", False)]:
            s.update(status="strengthened", input=expression, expected="1", observed=observed,
                     theorem="fixture", refutation="fixture")
            self.joined = spec.join(self.tasks, self.probe, self.search)
            result = self.read()
            self.assertEqual(result["paused"], [key] if pause else [])
            row = spec.index(result["tasks"])[key]
            self.assertEqual(row["domain"]["accepted"], [])
            point, = row["behavior"]["witnesses"]
            self.assertEqual(point["comparison_scope"], "all_nat" if pause else None)

    def test_same_input_disagreements_retain_both_sources(self):
        key = "semantic_mutation/economic-14"
        s = next(r for r in self.search["cases"] if r["id"] == "economic-14")
        p = next(r for r in self.probe["cases"] if r["id"] == "economic-14")
        for field in ("observed", "domain"):
            if field == "observed":
                s.update(observed="520001")
            else:
                s.update(status="witness_only", domain="accepted_input", observed=p["observed"])
            self.joined = spec.join(self.tasks, self.probe, self.search)
            result = self.read()
            self.assertEqual(result["paused"], [key])
            row = spec.index(result["tasks"])[key]
            self.assertIn(dict(input=p["input"], fields=[field], evidence=[spec.digest(p), spec.digest(s)]),
                          row["conflicts"])
        del s["validator"]
        self.joined = spec.join(self.tasks, self.probe, self.search)
        row = spec.index(self.read()["tasks"])[key]
        self.assertEqual(row["domain"]["accepted"], [])
        self.assertIn("search:inconsistent_domain", row["missing"])
        s["validator"] = s["input"]
        self.joined = spec.join(self.tasks, self.probe, self.search)
        row = spec.index(self.read()["tasks"])[key]
        self.assertEqual(row["domain"]["accepted"], [])
        self.assertIn("search:validator_input_mismatch", row["missing"])

    def test_explicit_supplements_bind_scope_and_declaration(self):
        for name in ("economic-02", "economic-03"):
            for scope in ("model", "valid"):
                proof = self.supplement(name, kind="equivalence", scope=scope, statement="fixture")
                point = self.supplement(name, kind="witness", scope=scope, domain="accepted_input",
                                        input="rentDeductionMonthlyFen .tier800", expected="1", observed="2")
                self.assertEqual(self.read(proof, point)["paused"], [point["task_id"]])
                for bad in (dict(point, input="anotherFunction .tier800"), dict(point, domain="unknown")):
                    self.assertFalse(self.read(proof, bad)["paused"])

    def test_supplements_are_reports_bound_to_one_task(self):
        record = self.supplement("social-24", kind="fixed", scope="suite/1", outcome="passed")
        with self.assertRaisesRegex(ValueError, "task mismatch"):
            self.read(dict(record, task_sha256="0" * 64))
        with self.assertRaisesRegex(ValueError, "invalid supplemental"):
            self.read(dict(record, verification="verified"))
        other = dict(record, source="another", outcome="rejected")
        result = self.read(record, other)
        self.assertEqual(result["paused"], [record["task_id"]])
        row = spec.index(result["tasks"])[record["task_id"]]
        self.assertEqual(row["fixed"]["verification"], "reported")
        self.assertEqual(len(row["fixed"]["claims"]), 2)
        self.assertIsNone(row["compilation"]["local"])

    def test_first_rejection_preserves_protocol_stop(self):
        name = "social-24"
        local = dict(path="Source.lean", reason="passed")
        first = dict(path="Consumer.lean", reason="downstream_proof_rejected", first_error_line=77)
        stopped = dict(path="Other.lean", reason="protocol_stop")
        record = dict(checks=[local, first], skipped=[stopped], baseline="base-0",
                      status=first["reason"], reason=first["reason"], gaps=[])
        report = dict(verification="record_consistency_only", run_id="run", records={name: record},
                      references={name + ".json": "digest"})
        row = evidence.compilation(name, report)
        self.assertEqual(row["local"], local)
        self.assertEqual(row["downstream"]["planned"], 2)
        self.assertEqual(row["downstream"]["checks"], [first])
        self.assertEqual(row["downstream"]["skipped"], [stopped])
        self.assertEqual(row["verification"], "record_consistency_only")
        record.update(checks=[], status="incomplete", reason="baseline_failed")
        self.assertIsNone(evidence.compilation(name, report)["local"])

    def test_failed_verifier_cannot_promote_a_summary(self):
        failed = subprocess.CompletedProcess([], 1, b'{"verification":"record_consistency_only"}',
                                             b"missing call")
        with patch.object(subprocess, "run", return_value=failed) as run:
            with self.assertRaisesRegex(ValueError, "missing call"):
                evidence.verify_run(Path.cwd(), "a" * 40, Path("tasks"), Path("run"))
        self.assertIn("verify", run.call_args.args[0])


if __name__ == "__main__":
    unittest.main()
