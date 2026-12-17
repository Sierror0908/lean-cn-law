"""Generated evidence must survive independent Lean checks in both directions."""
from dataclasses import replace
import json
from pathlib import Path
import shutil
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import semantic_counterexample_agent as agent
from semantic_agent_domains import Slice, points, slices


SOURCE = """import Init
namespace Toy
def cap (n : Nat) : Nat := if n < 57 then 0 else 3
example : cap 0 = 0 := by decide
end Toy
"""
PATH = "CnLaw/Semantics/Social/LaborContract/Basic.lean"
GROUP = Slice("cap $")


def fixture():
    _, edits = agent.engine.generate_mutants_for_source(SOURCE, PATH)
    edit, = [e for e in edits if e.original == "<"]
    return agent.Task("toy", "Toy", SOURCE, edit)


def vector(mutated=False):
    return json.dumps([3 if int(x) >= 57 + mutated else 0 for x in points("Nat", "57")])


def audit(name):
    return 0, f"'{name}' does not depend on any axioms"


class SearchTests(unittest.TestCase):
    def setUp(self):
        self.task = fixture()
        grammar = patch.object(agent, "slices", return_value=[GROUP])
        grammar.start()
        self.addCleanup(grammar.stop)

    def run_steps(self, *outputs):
        with patch.object(agent, "lean", side_effect=outputs) as runner:
            result = agent.run(self.task)
        self.assertEqual(runner.call_count, len(outputs))
        return result

    def test_empty_search_is_not_equivalence(self):
        result = self.run_steps((0, vector()), (0, vector()))
        self.assertEqual(result["status"], "no_witness")
        self.assertNotIn("theorem", result)

    def test_evaluation_is_not_a_certificate(self):
        for failure in [(124, "timeout"), (0, ""), (0, "warning"),
                        (0, "'agentDifference' depends on axioms: [sorryAx]"),
                        (1, "<stdin>:12:1: error: failed")]:
            with self.subTest(failure=failure):
                row = self.run_steps((0, vector()), (0, vector(True)), audit("agentOriginal"), failure)
                self.assertEqual(row["status"], "inconclusive")
                self.assertNotIn("theorem", row)

    def test_existing_failure_and_timeout_do_not_count(self):
        for error in [(124, "timeout"), (1, "<stdin>:3:1: error: type mismatch")]:
            self.assertEqual(self.run_steps((0, vector()), error)["status"], "inconclusive")

    def test_refutation_is_mandatory(self):
        claim = agent.Rule("∀ x : Nat, cap x = 3", "intro; decide", "57")
        with patch.object(agent, "rules", return_value=iter([claim])):
            result = self.run_steps((0, vector()), (0, vector(True)), audit("agentOriginal"),
                                    audit("agentDifference"), audit("regression_" + self.task.edit.fingerprint),
                                    (1, "<stdin>:11:2: error: no proof"))
        self.assertEqual(result["status"], "witness_only")
        self.assertEqual(result["attempts"][0]["stage"], "refute")
        self.assertNotIn("theorem", result)

    def test_rejected_inputs_are_quarantined(self):
        invalid = "\n" + json.dumps([0] * len(points("Nat", "57")))
        with patch.object(agent, "slices", return_value=[replace(GROUP, valid="allowed $")]):
            result = self.run_steps((0, vector() + invalid), (0, vector(True) + invalid),
                                    audit("agentInvalid"), audit("agentInvalid"),
                                    audit("agentOriginal"), audit("agentDifference"))
        self.assertEqual(result["status"], "rejected_input")
        self.assertNotIn("theorem", result)

    def test_warning_before_error_allows_repair(self):
        failure = (1, "lake info\n<stdin>:2:4: warning: unused\n<stdin>:8:2: error: failed")
        row = self.run_steps((0, vector()), (0, vector(True)), audit("agentOriginal"),
                             audit("agentDifference"), failure,
                             audit("regression_" + self.task.edit.fingerprint), audit("agentRefutation"))
        self.assertEqual(row["status"], "strengthened")
        with patch.object(agent, "lean", return_value=(1, "<stdin>:2:4: warning: error: bad")):
            with self.assertRaises(RuntimeError):
                agent.certify("", {})

    @unittest.skipUnless(shutil.which("lake"), "Lean toolchain required")
    def test_valid_difference_wins_and_guards_generalization(self):
        groups = [replace(GROUP, valid="decide ($ < 10)"), replace(GROUP, valid="decide ($ ≤ 60)")]
        with patch.object(agent, "slices", return_value=groups):
            row = agent.run(self.task)
        self.assertEqual(row["status"], "strengthened", row)
        self.assertEqual(row["domain"], "accepted_input")
        for key in ("theorem", "refutation"):
            self.assertIn("decide (x ≤ 60) = true →", row[key])

    def test_enum_and_nat_rules_require_validity(self):
        group = Slice("value $", "Bool", valid="allowed $")
        rule = next(agent.rules(group, ["false", "true"], ["0", "1"], 1))
        self.assertIn("allowed x = true →", rule.statement)
        self.assertEqual(rule.arguments, "(true : Bool) (by decide)")
        for rule in agent.rules(replace(GROUP, valid="allowed $"), ["0", "1", "2"], ["0", "1", "1"], 1):
            self.assertIn("allowed x = true →", rule.statement)

    def test_strict_observations(self):
        for payload in ("", "[0]", vector() + "warning", vector().replace("0", "false", 1),
                        vector().replace("0", "-1", 1), vector().replace("0", '"#eval bad"', 1)):
            with self.assertRaises(ValueError):
                agent.observations(payload, [GROUP], "57")
        with self.assertRaises(ValueError):
            agent.observations("[0,2]", [Slice("flip $", "Bool", "Bool")], "")

    def test_omega_hints_use_only_numbers_and_retain_the_witness(self):
        hint = "a possible counterexample may satisfy the constraints\n  {}\nwhere\n a := ↑x\n"
        log = hint.format("0 ≤ a ≤ 56") + hint.format("a ≥ 123456")
        self.assertEqual(agent.feedback_bounds(log, 57), ["57 ≤ x", "x ≤ 123455"])
        self.assertEqual(agent.feedback_bounds(hint.format("a ≥ 0"), 57), [])
        self.assertEqual(agent.feedback_bounds(hint.format("a ≥ 60; #eval bad"), 57), [])
        self.assertEqual(agent.feedback_bounds(log.replace("↑x", "↑y"), 57), [])

    def test_isolated_boolean_predicts_the_entire_axis(self):
        group = Slice("allowed $", result="Bool")
        for bit, other, op in (("true", "false", "="), ("false", "true", "≠")):
            proposals = agent.rules(group, ["0", "1", "2"], [other, bit, other], 1)
            next(proposals)
            repaired = proposals.send("omega could not prove the goal")
            self.assertEqual(repaired.statement, f"∀ x : Nat, allowed x = decide (x {op} 1)")

    @unittest.skipUnless(shutil.which("lake"), "Lean toolchain required")
    def test_real_loop_discovers_unseen_threshold_and_refutes_theorem(self):
        row = agent.run(self.task)
        self.assertEqual(row["status"], "strengthened", row)
        self.assertEqual((row["input"], row["expected"], row["observed"]), ("cap 57", "3", "0"))
        self.assertEqual(row["attempts"][0]["stage"], "generalize")
        self.assertIn("∀ x : Nat, 57 ≤ x → cap x = 3", row["theorem"])
        self.assertIn("¬ (∀ x : Nat, 57 ≤ x → cap x = 3)", row["refutation"])


class BindingTests(unittest.TestCase):
    def test_record_sweeps_reach_conditional_fields(self):
        groups = slices("specialAdditionalTotalFen")
        self.assertTrue(all(group.valid for group in groups))
        self.assertTrue(any(group.axis == "Bool" and "[], [], 0, $" in group.template for group in groups))
        self.assertTrue(any("1, .tier1500, $" in group.template for group in groups))
        self.assertTrue(any("true, $, 1" in group.template for group in groups))
        for group in groups:
            self.assertEqual(group.template.count("$"), 1)
            self.assertEqual(group.valid.split(" ", 1)[1], group.template.split(" ", 1)[1])

    def test_extra_excludes_every_benchmark_edit(self):
        data = json.loads(agent.engine.OUT_JSON.read_bytes())
        seen = {r["fingerprint"] for m in data["modules"] for r in m["mutants"]}
        extra = agent.tasks(data, True)
        self.assertTrue(extra)
        self.assertTrue(seen.isdisjoint(t.edit.fingerprint for t in extra))

    def test_reject_source_identity_or_edit_drift(self):
        data = json.loads(agent.engine.OUT_JSON.read_bytes())
        module = next(m for m in data["modules"] if any(r["status"] == "SURVIVED" for r in m["mutants"]))
        row = next(r for r in module["mutants"] if r["status"] == "SURVIVED")
        for obj, key in ((module, "module_sha256"), (module, "module_rel"),
                         (row, "fingerprint"), (row, "replacement")):
            with patch.dict(obj, {key: "unexpected"}), self.assertRaises(ValueError):
                agent.tasks(data, False)

    def test_bundle_deduplicates_and_rechecks(self):
        row = dict(status="strengthened", id="toy", module=PATH, namespace="Toy",
                   fingerprint="abc", theorem="theorem regression_abc : cap 0 = 0 := by decide")
        duplicate = dict(row, id="other", fingerprint="def", theorem=row["theorem"].replace("abc", "def"))
        with patch.object(agent, "lean", return_value=audit("regression_abc")):
            source = agent.bundle([row, duplicate, dict(status="no_witness")])
        self.assertEqual(source.count("#print axioms"), 1)
        self.assertIn("-- toy, other", source)
        with patch.object(agent, "lean", return_value=(0, "")), self.assertRaises(RuntimeError):
            agent.bundle([row])
        for status in ("rejected_input", "witness_only", "no_witness", "inconclusive"):
            with self.assertRaises(ValueError):
                agent.bundle([dict(id="toy", status=status)])
