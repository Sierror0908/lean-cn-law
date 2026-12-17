"""Independent composition tests; synthetic graphs are NOT Lean execution."""
from copy import deepcopy
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_review as review
import review_exchange as exchange
import review_impact as impact
import review_queue as queue
import review_binding_followup as followup


def fixture():
    row = dict(id="primary", edition="fixture", dep="example", title="same title",
               headline="same question", summary="same material", aliases=[], other=[],
               theorems=["Example.proof"], evidence=dict(files=["Example.lean"],
                   sources=[["fixture", "primary"]], theorems=["Example.proof"]))
    row["key"] = review.question_key(row)
    data = dict(edition="fixture", groups=[[row], [], [], []])
    graph = {name: dict(type="a" * 64, value="b" * 64, deps=deps) for name, deps in (
        ("Example.proof", ["Example.binding"]), ("Example.binding", []))}
    pair = []
    for head in ("1" * 40, "2" * 40):
        snap = impact.snapshot(data, head)
        snap["declarations"] = deepcopy(graph)
        pair.append(impact.decode(impact.encode(snap)))
    binding = dict(module="Example", declaration="Example.binding", kind="scope",
                   registration="pending", law="fixture", title="fixture only", edition="v1",
                   article=1, suffix=0, paragraph="", quotation="synthetic", reading="declared",
                   models=[], modelTypes=[], supporting=[], readingDetail=dict(
                       methods=["literal"], conclusion="fixture", scopeNote="old scope",
                       assumptions=[], externalFacts=[], supports=[]))
    rows = [[binding], [deepcopy(binding)]]
    rows[1][0]["readingDetail"]["scopeNote"] = "new scope"
    return pair, rows, list(exchange.packets(data))


def simulated_report(pair):
    """Hand-written expected association; no replacement binding algorithm."""
    match = dict(binding="Example.binding", anchor="Example.binding",
                 relation="binding_dependency", path=["Example.proof", "Example.binding"],
                 reasons=["reading_detail_changed"], definitions=[], via_definitions=[])
    return dict(before={key: pair[0][key] for key in ("head", "edition")},
                after={key: pair[1][key] for key in ("head", "edition")},
                affected=[dict(question="primary", before=[deepcopy(match)], after=[deepcopy(match)])],
                changes=[dict(binding="Example.binding", reasons=["reading_detail_changed"])],
                unmatched_changes=[], assessment="review_required", coverage_complete=True,
                definition_comparison="available", uncompiled_sides=[], limits={},
                coverage={side: dict(question_count=1, unresolved={}) for side in ("before", "after")})


class CompositionTests(unittest.TestCase):
    def setUp(self):
        self.pair, self.rows, self.packets = fixture()
        self.report = simulated_report(self.pair)
        self.base = impact.compare(*self.pair)

    def bundle(self, packets=None):
        with patch.object(followup, "compare_bindings", return_value=self.report):
            return queue.build_bundle(*self.pair, None, self.packets if packets is None else packets,
                                      binding_pair=tuple(zip(self.pair, self.rows)))

    def replay(self, packets):
        with patch.object(followup, "compare_bindings", return_value=self.report):
            return followup.replay(tuple(zip(self.pair, self.rows)), packets)

    def assert_rejected_packets(self, packets, *, jsonl=True):
        # A bare Mock could cause an unrelated unpacking ValueError and hide the bug.
        with patch.object(queue, "build_bundle", side_effect=AssertionError("queue must not run")) as build:
            with self.assertRaises(ValueError) as error:
                self.replay(packets)
            self.assertNotIn("PRIVATE_SENTINEL", str(error.exception))
            build.assert_not_called()
        if jsonl:
            text = "\n".join(json.dumps(packet) for packet in packets)
            with self.assertRaises(ValueError) as error:
                followup.public_packets(text)
            self.assertNotIn("PRIVATE_SENTINEL", str(error.exception))

    def test_replay_and_jsonl_reject_missing_evidence_in_either_order(self):
        bad = self.packets + [{"id": "primary"}]
        self.assert_rejected_packets(bad)
        self.assert_rejected_packets(list(reversed(bad)))

    def test_replay_and_jsonl_share_required_fields_and_public_validation(self):
        invalid = [None, [], {}, {"evidence": {}}]
        invalid += [dict(id=value, evidence={}) for value in ("", " \t\n\u3000", None, 1, True, [])]
        invalid += [dict(id="primary", evidence=value) for value in (None, [], "", 1, True)]
        invalid += [dict(self.packets[0], number=True),
                    dict(id="unmatched", evidence={}, reviewer="PRIVATE_SENTINEL"),
                    dict(self.packets[0], evidence={"extra": [{"reviewer": "PRIVATE_SENTINEL"}]}),
                    dict(self.packets[0], choices={"note": "PRIVATE_SENTINEL"}),
                    dict(self.packets[0], links=[dict(kind="reopened", source="PRIVATE_SENTINEL")])]
        for value in (float("nan"), float("inf"), -float("inf")):
            invalid += [dict(self.packets[0], number=value),
                        dict(self.packets[0], evidence={"extra": [{"number": value}]})]
        for index, packet in enumerate(invalid):
            with self.subTest(case=index):
                self.assert_rejected_packets(self.packets + [packet])

    def test_replay_rejects_python_only_values_without_normalizing(self):
        invalid = [dict(self.packets[0], aliases=("alias",)),
                   dict(self.packets[0], evidence={"sources": [("fixture", "primary")]}),
                   dict(self.packets[0], evidence={1: "PRIVATE_SENTINEL"})]
        invalid += [dict(self.packets[0], title=value)
                    for value in (b"PRIVATE_SENTINEL", {"PRIVATE_SENTINEL"}, object())]
        cycle = dict(self.packets[0])
        cycle["choices"] = cycle
        invalid.append(cycle)
        for index, packet in enumerate(invalid):
            with self.subTest(case=index):
                self.assert_rejected_packets(self.packets + [packet], jsonl=False)

    def test_canonical_failures_are_value_errors_without_private_details(self):
        for error in (TypeError, ValueError, RecursionError):
            with self.subTest(error=error.__name__), \
                    patch.object(review, "canonical", side_effect=error("PRIVATE_SENTINEL")):
                self.assert_rejected_packets(self.packets)

    def test_replay_and_jsonl_reject_non_utf8_strings(self):
        for value in (chr(0xd800), chr(0xdc00)):
            packets = self.packets + [dict(id=value, evidence={})]
            text = "\n".join(json.dumps(p) for p in packets)
            with self.subTest(codepoint=ord(value)), \
                    patch.object(queue, "build_bundle",
                                 side_effect=AssertionError("queue must not run")) as build:
                for call in (lambda: self.replay(packets),
                             lambda: followup.public_packets(text)):
                    with self.assertRaisesRegex(
                            ValueError, "^expected a canonical public question packet$"):
                        call()
                build.assert_not_called()

    def test_non_bmp_and_paired_json_escapes_remain_public(self):
        packets = self.packets + [dict(id="\U0001f642", evidence={})]
        result = self.replay(packets)
        self.assertEqual(result[0]["status"], "review_required")
        for ensure_ascii in (False, True):
            with self.subTest(ensure_ascii=ensure_ascii):
                text = "\n".join(json.dumps(p, ensure_ascii=ensure_ascii) for p in packets)
                if ensure_ascii:
                    self.assertIn("\\ud83d\\ude42", text)
                loaded = followup.public_packets(text)
                self.assertEqual(loaded, packets)
                self.assertEqual(self.replay(loaded), result)

    def test_valid_packets_replay_unchanged_from_both_entries(self):
        original = deepcopy(self.packets)
        loaded = followup.public_packets("\n".join(json.dumps(p) for p in self.packets))
        result = self.replay(self.packets)
        self.assertEqual(self.replay(loaded), result)
        self.assertEqual(self.replay(iter(self.packets)), result)
        manifest, accepted = result
        self.assertEqual(manifest["status"], "review_required")
        self.assertEqual([row["id"] for row in manifest["queue"]], ["primary"])
        self.assertEqual(accepted, original)
        self.assertEqual(self.packets, original)

    def test_valid_duplicates_still_reach_queue_and_make_replay_incomplete(self):
        packets = self.packets * 2
        loaded = followup.public_packets("\n".join(json.dumps(p) for p in packets))
        self.assertEqual(loaded, packets)
        result = self.replay(packets)
        self.assertEqual(self.replay(loaded), result)
        manifest, accepted = result
        self.assertEqual((manifest["status"], accepted), ("incomplete", []))
        self.assertEqual(manifest["excluded"], [dict(id="primary", reason="duplicate_packet")])
        self.assertIn("public_queue_incomplete", manifest["incomplete_reasons"])

    def test_empty_evidence_is_public_but_does_not_establish_coverage(self):
        packets = [dict(self.packets[0], evidence={})]
        self.assertEqual(followup.public_packets(json.dumps(packets[0])), packets)
        manifest, accepted = self.replay(packets)
        self.assertEqual((manifest["status"], accepted), ("incomplete", []))
        self.assertIn("public_queue_incomplete", manifest["incomplete_reasons"])

    def test_missing_packets_and_incomplete_coverage_are_not_no_observed_change(self):
        for packets in (None, []):
            manifest, accepted = self.replay(packets)
            self.assertEqual((manifest["status"], accepted), ("incomplete", []))
            self.assertEqual("public_packets_not_supplied" in manifest["incomplete_reasons"],
                             packets is None)
        self.report.update(affected=[], changes=[], assessment="no_observed_change")
        self.assertEqual(self.replay([])[0]["status"], "no_observed_change")
        manifest, _ = self.replay(None)
        self.assertEqual(manifest["status"], "incomplete")
        self.assertIn("public_packets_not_supplied", manifest["incomplete_reasons"])
        self.report["coverage_complete"] = False
        manifest, _ = self.replay([])
        self.assertEqual(manifest["status"], "incomplete")
        self.assertIn("binding_coverage_incomplete", manifest["incomplete_reasons"])

    def test_minimal_scope_only_change_adds_one_question_with_both_paths(self):
        self.assertEqual(self.base["affected"], {})
        old, _ = queue.build_bundle(*self.pair, None, self.packets)
        new, packets = self.bundle()
        self.assertEqual(old["queue"], [])
        self.assertEqual([row["id"] for row in new["queue"]], ["primary"])
        self.assertEqual(packets, self.packets)
        self.assertEqual(new["queue"][0]["key"], self.packets[0]["key"])
        self.assertEqual(new["queue"][0]["material"], [])
        for side in ("before", "after"):
            self.assertEqual(new["queue"][0]["bindings"][side][0]["path"],
                             ["Example.proof", "Example.binding"])

    def test_material_and_multiple_binding_reasons_are_one_primary(self):
        self.pair[1]["questions"]["primary"]["primary"]["headline"] = "changed"
        self.base = impact.compare(*self.pair)
        second = deepcopy(self.report["affected"][0]["after"][0])
        second.update(binding="Example.other", relation="model_candidate", anchor="Example.model",
                      path=["Example.proof", "Example.model"], reasons=["source_edition_changed"])
        self.report["affected"][0]["after"].append(second)
        result = followup.combine(self.base, self.report)
        self.assertEqual(list(result["affected"]), ["primary"])
        row = result["affected"]["primary"]
        self.assertEqual(row["material"], ["primary.headline"])
        self.assertEqual([r["relation"] for r in row["bindings"]["after"]],
                         ["binding_dependency", "model_candidate"])
        self.assertEqual(row["bindings"]["before"][0]["path"], ["Example.proof", "Example.binding"])

    def test_original_report_validation_is_not_bypassed(self):
        bad = deepcopy(self.base)
        bad["affected"] = {"invented": dict(material=[], paths=[])}
        with self.assertRaisesRegex(ValueError, "report does not match"), \
                patch.object(followup, "compare_bindings") as comparison:
            queue.build_bundle(*self.pair, bad, self.packets, binding_pair=(1, 2))
        comparison.assert_not_called()

    def test_binding_only_uses_existing_packet_exclusions(self):
        for field, value, reason in (("reviewer", "private", "personal_record"),
                                    ("key", "old", "stale_key"),
                                    ("status", "confirmed", "unavailable"),
                                    ("claimed", True, "unavailable")):
            with self.subTest(field=field):
                packet = dict(self.packets[0], **{field: value})
                manifest, packets = self.bundle([packet])
                self.assertEqual(packets, [])
                self.assertEqual(manifest["excluded"], [dict(id="primary", reason=reason)])
        for packets, reason in (([], "missing_or_unavailable"),
                                (self.packets * 2, "duplicate_packet")):
            manifest, accepted = self.bundle(packets)
            self.assertEqual(accepted, [])
            self.assertEqual(manifest["excluded"][0]["reason"], reason)
        manifest, accepted = self.bundle([dict(self.packets[0], status="reopened", claimed=True)])
        self.assertEqual(len(accepted), 1)

    def test_unmatched_and_unresolved_are_retained_without_inventing_question(self):
        self.report["affected"] = []
        self.report["unmatched_changes"] = ["Pending.binding"]
        self.report["coverage_complete"] = False
        self.report["assessment"] = "incomplete"
        self.report["coverage"]["after"]["unresolved"] = {"primary": ["Missing.root"]}
        manifest, packets = self.bundle()
        self.assertEqual(packets, [])
        self.assertEqual(manifest["coverage"]["bindings"]["unmatched_changes"], ["Pending.binding"])
        combined = followup.combine(self.base, self.report)
        self.assertEqual(followup.unresolved_questions(combined), {"primary"})

    def test_unchanged_evidence_has_no_synthetic_reason(self):
        self.report.update(affected=[], changes=[], assessment="no_observed_change")
        result, packets = self.bundle()
        self.assertEqual(result["queue"], [])
        self.assertEqual(packets, [])
        self.assertEqual(result["coverage"]["bindings"]["assessment"], "no_observed_change")

    def test_wrong_interval_coverage_duplicates_and_relation_fail(self):
        mutations = [lambda r: r["before"].update(head="wrong"),
                     lambda r: r["coverage"]["before"].update(question_count=2),
                     lambda r: r["affected"].append(deepcopy(r["affected"][0])),
                     lambda r: r["affected"][0]["after"][0].update(relation="proved")]
        for mutate in mutations:
            report = deepcopy(self.report)
            mutate(report)
            with self.assertRaises(ValueError):
                followup.combine(self.base, report)

    def test_cache_identity_includes_duplicate_evidence_coverage_and_context(self):
        inputs = list(zip(self.pair, self.rows))
        result = followup.combine(self.base, self.report)
        original = followup.cache_identity(inputs, result, {"packets": self.packets})
        altered = deepcopy(inputs)
        altered[1][1][0]["readingDetail"]["methods"].append("literal")
        self.assertNotEqual(original, followup.cache_identity(altered, result, {"packets": self.packets}))
        result["binding_comparison"]["coverage_complete"] = False
        self.assertNotEqual(original, followup.cache_identity(inputs, result, {"packets": self.packets}))
        self.assertNotEqual(original, followup.cache_identity(inputs, result, {"packets": []}))

    def test_inputs_and_side_paths_are_not_mutated(self):
        originals = deepcopy((self.base, self.report, self.pair, self.rows, self.packets))
        manifest, _ = self.bundle()
        manifest["queue"][0]["bindings"]["after"][0]["path"].append("edit")
        self.assertEqual(originals, (self.base, self.report, self.pair, self.rows, self.packets))

    def test_absent_predecessor_is_incomplete_not_zero(self):
        with patch.object(followup.importlib, "import_module", side_effect=ModuleNotFoundError), \
                redirect_stdout(io.StringIO()) as out:
            self.assertEqual(followup.main(), 2)
        self.assertEqual(json.loads(out.getvalue()), dict(status="incomplete",
            reason="binding_prerequisites_missing", binding_comparison=None))


if __name__ == "__main__":
    unittest.main()
