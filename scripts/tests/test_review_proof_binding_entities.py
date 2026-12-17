"""Independent wiring regression for the Discovery entity contract.

ContractTests supplies the decoded/projected entity boundary only. It is not a
replacement codec and is not compiled evidence. Ordinary rows still use the real
predecessors; Index, Sources, Versions and the queue run without substitution.
UpdatedPredecessorTests separately requires the real updated #1924/#1918 APIs.
"""
from copy import deepcopy
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_review as review
import review_bindings as bindings
import review_binding_impact as association
import review_proof_bindings as adapter
import review_proof_version as proof
import review_proof_queue as queue
import review_exchange as exchange
import test_review_proof_bindings as legacy

ENTITY_KINDS = {"edition_family", "historical_projection"}


class EntityFixture(unittest.TestCase):
    setUp = legacy.IntegrationTests.setUp
    evidence = legacy.IntegrationTests.evidence
    version = legacy.IntegrationTests.version
    write_temporary_corpus = legacy.IntegrationTests.write_temporary_corpus

    def entities(self):
        primary = {key: deepcopy(self.rows[0][key]) for key in bindings.SOURCE_FIELDS}
        support = deepcopy(self.rows[0]["supporting"][0])
        name = {key: primary[key] for key in ("law", "edition", "title")}
        return [dict(module="CnLaw.Fixture", declaration="Example.family", kind="edition_family",
                     names=[name, dict(name, edition="2010-10-28"), deepcopy(name)]),
                dict(module="CnLaw.Fixture", declaration="Example.history", kind="historical_projection",
                     sources=[primary, support, deepcopy(primary)])]

    def linked(self, rows):
        snapshot = deepcopy(self.snapshot)
        for row in rows:
            name = row["declaration"]
            snapshot["declarations"][name] = dict(type="a" * 64, value="b" * 64, deps=[])
            snapshot["declarations"]["Example.main"]["deps"].append(name)
        return snapshot

    def described(self, rows, snapshot=None):
        snapshot = snapshot or self.linked(rows)
        index = adapter.Index([*self.rows, *rows], root=self.root)
        return index, index.describe({"Example.main": set(snapshot["declarations"])}, snapshot["declarations"])


class ContractTests(EntityFixture):
    def setUp(self):
        super().setUp()
        normalize, project, anchors = bindings._bindings, association._bindings, association._anchors

        def normalized(rows):
            ordinary = [row for row in rows if row["kind"] not in ENTITY_KINDS]
            result = normalize(ordinary) if ordinary else []
            return sorted(result + [deepcopy(row) for row in rows if row["kind"] in ENTITY_KINDS],
                          key=lambda row: row["declaration"])

        def projected(rows):
            ordinary = [row for row in rows if row["kind"] not in ENTITY_KINDS]
            result = project(ordinary)
            result.update((row["declaration"], deepcopy(row)) for row in rows if row["kind"] in ENTITY_KINDS)
            return result

        def entity_anchors(row):
            if row["kind"] in ENTITY_KINDS:
                return [(row["declaration"], "binding_dependency")]
            return anchors(row)

        for target, name, implementation in ((bindings, "_bindings", normalized),
                                             (association, "_bindings", projected),
                                             (association, "_anchors", entity_anchors)):
            mock = patch.object(target, name, side_effect=implementation)
            mock.start()
            self.addCleanup(mock.stop)

    def test_exact_family_keeps_names_and_cannot_sign(self):
        family = self.entities()[0]
        _, (metadata, gaps) = self.described([family])
        self.assertIn(family, metadata["bindings"])
        self.assertIn("binding_kind_unverified:edition_family:Example.family", gaps)
        self.assertIn(["Example.main", "Example.family", "binding_dependency"], metadata["associations"])
        self.assertNotIn("reading_incomplete", gaps)
        self.assertEqual(set(family), {"module", "declaration", "kind", "names"})
        version = self.version(self.linked([family]), [*self.rows, family])
        self.assertEqual(version["state"], "unknown")
        self.assertIsNone(version["digest"])
        self.assertEqual(version["coverage"], dict(graph="verified", files="verified", sources="unverified"))

    def test_exact_projection_keeps_sources_occurrences_and_checked_witnesses(self):
        history = self.entities()[1]
        index, (metadata, gaps) = self.described([history])
        self.assertIn(history, metadata["bindings"])
        self.assertEqual(gaps, ["binding_kind_unverified:historical_projection:Example.history"])
        witnesses = [x for x in metadata["sourceEvidence"] if x["binding"] == history["declaration"]]
        self.assertEqual({x["role"] for x in witnesses}, {"historical_projection:0", "historical_projection:1", "historical_projection:2"})
        self.assertEqual(len(witnesses), 3)
        self.assertEqual(len(index.sources.cache), 1)
        self.assertEqual(len(index.sources.results), 2)
        self.assertNotIn("supporting", next(x for x in metadata["bindings"] if x["kind"] == "historical_projection"))

    def test_empty_entities_are_unknown_not_empty_models(self):
        for entity, field in zip(self.entities(), ("names", "sources")):
            with self.subTest(kind=entity["kind"]):
                entity[field] = []
                version = self.version(self.linked([entity]), [*self.rows, entity])
                self.assertEqual(version["state"], "unknown")
                self.assertIsNone(version["digest"])

    def test_zero_and_dotted_article_are_preserved_with_position_gap(self):
        for article in (0, "1.2", "1.2.3"):
            with self.subTest(article=article):
                history = self.entities()[1]
                history["sources"][1]["article"] = article
                _, (metadata, gaps) = self.described([history])
                actual = next(x for x in metadata["bindings"] if x["kind"] == "historical_projection")
                self.assertEqual(actual["sources"][1]["article"], article)
                self.assertIn("source_position_unverified", gaps)
                self.assertNotIn("historical_projection:1", [x["role"] for x in metadata["sourceEvidence"]])

    def test_projection_registration_and_source_gaps_are_not_hidden(self):
        changes = [("registration", "pending", "source_registration_pending"),
                   ("law", "absent-law", "registration_unresolved"),
                   ("edition", "9999-nonexistent", "source_edition_invalid"),
                   ("edition", "9999-12-31", "source_edition_unverified"),
                   ("quotation", "No such quotation", "source_quote_mismatch")]
        for field, value, gap in changes:
            with self.subTest(field=field, value=value):
                history = self.entities()[1]
                history["sources"][1][field] = value
                _, (metadata, gaps) = self.described([history])
                self.assertIn(history, metadata["bindings"])
                self.assertIn(gap, gaps)
                self.assertNotIn("historical_projection:1", [x["role"] for x in metadata["sourceEvidence"]])

    def test_unrelated_entities_and_invalid_sources_do_not_change_known_question(self):
        before = self.version()
        self.assertEqual(before["state"], "known")
        rows = self.entities()
        rows[1]["sources"][1].update(article=0, edition="unavailable", registration="pending")
        self.assertEqual(self.version(rows=[*rows, *self.rows]), before)
        self.assertEqual(self.version(rows=[*self.rows, *reversed(rows)]), before)

    def test_shared_index_does_not_leak_entity_gaps_into_an_unrelated_root(self):
        entities = self.entities()
        graph = self.linked(entities)["declarations"]
        index = adapter.Index([*self.rows, *entities], root=self.root)
        ordinary = {"Example.support": {"Example.support", "Example.binding"}}
        expected = adapter.Index(self.rows, root=self.root).describe(ordinary, graph)
        for _ in range(2):
            _, gaps = index.describe({"Example.main": set(graph)}, graph)
            self.assertIn("binding_kind_unverified:edition_family:Example.family", gaps)
            self.assertEqual(index.describe(ordinary, graph), expected)
        self.assertEqual(expected[1], [])

    def test_names_and_source_laws_are_never_model_anchors(self):
        rows = self.entities()
        rows[0]["names"][0]["law"] = "Example.helper"
        rows[1]["sources"][0]["law"] = "Example.helper"
        self.assertEqual(self.version(rows=[*self.rows, *rows]), self.version())
        index = adapter.Index([*self.rows, *rows], root=self.root)
        self.assertEqual(index.owners["Example.helper"], {"Example.binding"})

    def test_array_order_and_multiplicity_change_observed_digest(self):
        for entity, field in zip(self.entities(), ("names", "sources")):
            snapshot = self.linked([entity])
            before = self.version(snapshot, [*self.rows, entity])
            for change in ("order", "count"):
                with self.subTest(kind=entity["kind"], change=change):
                    changed = deepcopy(entity)
                    if change == "order":
                        changed[field][0], changed[field][1] = changed[field][1], changed[field][0]
                    else:
                        changed[field].append(deepcopy(changed[field][0]))
                    after = self.version(snapshot, [*self.rows, changed])
                    self.assertEqual(after["state"], "unknown")
                    self.assertEqual(before["graphDigest"], after["graphDigest"])
                    self.assertNotEqual(before["observedDigest"], after["observedDigest"])

    def test_binding_enumeration_is_stable_and_does_not_mutate_input(self):
        rows = [*self.rows, *self.entities()]
        before = deepcopy(rows)
        snapshot = self.linked(self.entities())
        self.assertEqual(self.version(snapshot, rows), self.version(snapshot, list(reversed(rows))))
        self.assertEqual(rows, before)

    def test_reference_fields_are_observed_even_when_unverified(self):
        for entity, field, key in ((self.entities()[0], "names", "title"),
                                   (self.entities()[0], "names", "edition"),
                                   (self.entities()[1], "sources", "quotation")):
            with self.subTest(kind=entity["kind"], key=key):
                snapshot = self.linked([entity])
                before = self.version(snapshot, [*self.rows, entity])
                changed = deepcopy(entity)
                changed[field][0][key] = "Changed input, not a statutory claim"
                after = self.version(snapshot, [*self.rows, changed])
                self.assertIsNone(after["digest"])
                self.assertNotEqual(before["observedDigest"], after["observedDigest"])

    def test_projection_clause_content_and_only_selected_clause_enter_observation(self):
        history = self.entities()[1]
        history["sources"] = [dict(history["sources"][0], article=4, paragraph="2", quotation="依法享受")]
        snapshot = self.linked([history])
        before = self.version(snapshot, [*self.rows, history])
        original = (self.root / "corpus/social_insurance_law.md").read_text(encoding="utf-8")
        self.assertEqual(original.count("个人依法享受社会保险待遇"), 1)
        self.write_temporary_corpus(original.replace("个人依法享受社会保险待遇", "个人依法享受不同社会保险待遇"))
        after = self.version(snapshot, [*self.rows, history])
        self.assertNotEqual(before["observedDigest"], after["observedDigest"])
        self.assertIsNone(after["digest"])
        self.write_temporary_corpus("\n" + original.replace("国家对社会保险基金实行严格监管", "国家对社会保险基金不实行严格监管"))
        self.assertEqual(before, self.version(snapshot, [*self.rows, history]))

    def test_entity_only_exact_match_stays_unknown(self):
        for entity in self.entities():
            with self.subTest(kind=entity["kind"]):
                snapshot = self.linked([entity])
                for root in ("Example.main", "Example.support"):
                    snapshot["declarations"][root]["deps"] = [entity["declaration"]]
                version = self.version(snapshot, [entity])
                self.assertEqual(version["state"], "unknown")
                self.assertNotIn("binding_unmatched", version["gaps"])
                self.assertIsNone(version["digest"])

    def test_kind_switch_is_not_reused(self):
        family, history = self.entities()
        history["declaration"] = family["declaration"]
        snapshot = self.linked([family])
        old = self.version(snapshot, [*self.rows, family])
        new = self.version(snapshot, [*self.rows, history])
        self.assertNotEqual(old["observedDigest"], new["observedDigest"])
        self.assertIsNone(old["digest"])
        self.assertIsNone(new["digest"])

    def test_unknown_evidence_exchange_never_creates_a_finished_judgment(self):
        for entity in self.entities():
            with self.subTest(kind=entity["kind"]):
                data = proof.attach(self.data, self.evidence(self.linked([entity]), [*self.rows, entity]))
                packet = next(exchange.packets(data))
                answer = dict(id=packet["id"], key=packet["key"], assessment="unknown", reason="Fixture preparation", sources=[])
                result = exchange.prepare(data, [review.canonical(packet)], [review.canonical(answer)], "Contract test")
                record = result["records"][0]
                self.assertEqual(record["basis"]["state"], "unknown")
                self.assertIsNone(record["basis"]["proof"])
                self.assertEqual((record["choice"], record["reason"], record["finished"]), ("", "", False))

    def test_queue_retains_unverified_change_in_report_only(self):
        history = self.entities()[1]
        snapshot = self.linked([history])
        changed = deepcopy(history)
        changed["sources"].append(deepcopy(changed["sources"][0]))
        before, after = self.evidence(snapshot, [*self.rows, history]), self.evidence(snapshot, [*self.rows, changed])
        # This assertion is about delegation, not a simulated successful #1918 report.
        report = dict(assessment="incomplete", coverage_complete=False, unmatched_changes=[{"fixture": "retained"}])
        with patch.object(association, "compare", return_value=report) as compare:
            manifest, packets = queue.build_bundle(before, after, self.data)
        compare.assert_called_once_with((snapshot, before.bindings.raw), (snapshot, after.bindings.raw))
        self.assertEqual(manifest["binding_report"], report)
        # Historical projections are not verified binding dependencies.
        # Retain both observations and the raw report without dispatching.
        self.assertNotEqual(proof.Versions(before).material(snapshot["questions"]["main"])["observedDigest"],
                            proof.Versions(after).material(snapshot["questions"]["main"])["observedDigest"])
        self.assertEqual(packets, [])
        self.assertNotIn("main", manifest["proof_changes"])
        for side in ("before", "after"):
            self.assertIn("main", manifest["proof_coverage"][side]["unknown"])

    def test_predecessor_rejection_propagates_without_fabricated_fallback(self):
        with patch.object(bindings, "_bindings", side_effect=ValueError("fixture codec rejection")):
            with self.assertRaisesRegex(ValueError, "fixture codec rejection"):
                adapter.Index(self.entities(), root=self.root)


class UpdatedPredecessorTests(EntityFixture):
    @unittest.skipUnless(os.environ.get("PROOF_ENTITY_PREDECESSORS") == "1",
                         "set PROOF_ENTITY_PREDECESSORS=1 with updated #1924/#1918; contract tests are separate")
    def test_real_updated_codecs_and_exact_anchors(self):
        entities = self.entities()
        entities[1]["sources"][0]["article"] = 0
        entities[1]["sources"][1]["article"] = "1.2"
        decoded = bindings._bindings([*self.rows, *entities])
        projected = association._bindings(decoded)
        snapshot = self.linked(entities)
        # Execute the real checksum codecs, not only their row helper.
        decoded_snapshot, decoded_rows = bindings.decode(bindings.encode(snapshot, decoded))
        self.assertEqual(decoded_snapshot, snapshot)
        for entity in entities:
            self.assertEqual(projected[entity["declaration"]], entity)
            self.assertEqual(association._anchors(projected[entity["declaration"]]),
                             [(entity["declaration"], "binding_dependency")])
        version = self.version(snapshot, decoded_rows)
        self.assertEqual(version["state"], "unknown")
        self.assertIn("source_position_unverified", version["gaps"])
        self.assertIsNone(version["digest"])
        self.assertEqual(self.version(rows=decoded_rows), self.version())
        changed = deepcopy(decoded_rows)
        for entity in changed:
            if entity["kind"] in ENTITY_KINDS:
                field = "names" if entity["kind"] == "edition_family" else "sources"
                entity[field].append(deepcopy(entity[field][0]))
        before, after = self.evidence(snapshot, decoded_rows), self.evidence(snapshot, changed)
        manifest, packets = queue.build_bundle(before, after, self.data)
        self.assertEqual({x["binding"] for x in manifest["binding_report"]["changes"]},
                         {x["declaration"] for x in entities})
        self.assertNotEqual(proof.Versions(before).material(snapshot["questions"]["main"])["observedDigest"],
                            proof.Versions(after).material(snapshot["questions"]["main"])["observedDigest"])
        self.assertEqual(packets, [])
        self.assertNotIn("main", manifest["proof_changes"])
        for side in ("before", "after"):
            self.assertIn("main", manifest["proof_coverage"][side]["unknown"])
        unmatched = adapter.compare(self.evidence(rows=decoded_rows), self.evidence(rows=changed))
        self.assertEqual(set(unmatched["unmatched_changes"]), {x["declaration"] for x in entities})
        # A reject-everything decoder must fail the positive path above, not pass
        # these malformed-input checks on its own.
        invalid = []
        missing = deepcopy(entities)
        del missing[0]["names"]
        invalid.append(missing)
        wrong_array = deepcopy(entities)
        wrong_array[1]["sources"] = {}
        invalid.append(wrong_array)
        wrong_name = deepcopy(entities)
        del wrong_name[0]["names"][0]["title"]
        invalid.append(wrong_name)
        for field, value in (("registration", "not-a-state"), ("article", True), ("article", "1..2")):
            rows = deepcopy(entities)
            rows[1]["sources"][0][field] = value
            invalid.append(rows)
        invalid.append([*entities, deepcopy(entities[0])])
        for rows in invalid:
            with self.subTest(invalid=rows), self.assertRaises(ValueError):
                adapter.Index(rows, root=self.root)


if __name__ == "__main__":
    unittest.main()
