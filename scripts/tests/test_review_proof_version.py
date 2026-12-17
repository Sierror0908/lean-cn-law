"""Bare-main tests: actual Python/Git, explicitly synthetic graph inputs."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_review as review
import build_review_proof as builder
import review_exchange as exchange
import review_impact as impact
import review_proof_version as proof
import review_proof_queue as proof_queue
import review_queue as queue
from proof_version_fixtures import SyntheticIndex, browser_fixture, fixture, trusted_fixture


class CoreTests(unittest.TestCase):
    def setUp(self):
        self.data, self.snapshot, _ = fixture()

    def version(self, snapshot=None):
        return proof.Versions(trusted_fixture(snapshot or self.snapshot)).material(
            (snapshot or self.snapshot)["questions"]["main"])

    def test_known_receipt_requires_attributed_roots_and_files(self):
        data = proof.attach(self.data, trusted_fixture(self.snapshot))
        row = data["groups"][0][0]
        self.assertEqual(proof.basis(row)["state"], "known")
        for field in ("theorems", "files"):
            changed = deepcopy(data)
            item = changed["groups"][0][0]
            item["evidence"][field].append("Other")
            for key in (row["key"], review.question_key(item)):
                item["key"] = key
                packet = next(exchange.packets(changed))
                answer = dict(id=item["id"], key=key, assessment="unknown", reason="Synthetic", sources=[])
                result = exchange.prepare(changed, [review.canonical(packet)], [review.canonical(answer)], "Tool")
                record = result["records"][0]
                self.assertEqual(record["basis"]["state"], "unknown")
                self.assertIsNone(record["basis"]["proof"])
                self.assertFalse(record["finished"])
        row["evidence"]["extra"] = [dict(id="extra", supportFile=row["proof"], support=[row["theorems"].pop()])]
        self.assertEqual(proof.basis(row)["state"], "known")

    def test_dependency_only_change_preserves_path_and_may_keep_the_key(self):
        after = deepcopy(self.snapshot)
        after["declarations"]["Example.helper"]["value"] = "d" * 64
        self.assertEqual(impact.compare(self.snapshot, after)["affected"]["main"],
                         dict(material=[], paths=[["Example.main", "Example.helper"]]))
        self.assertNotEqual(self.version()["digest"], self.version(after)["digest"])
        self.assertEqual(proof.attach(self.data, trusted_fixture(after))["groups"][0][0]["key"],
                         self.data["groups"][0][0]["key"])

    def test_independent_graph_digest_sorted_deduplicated_and_reachable_only(self):
        snapshot = deepcopy(self.snapshot)
        snapshot["declarations"]["Unrelated.name"] = dict(type="1"*64, value="2"*64, deps=[])
        snapshot["declarations"]["Example.main"]["deps"] *= 2
        expected = deepcopy(self.snapshot["declarations"])
        expected["Example.main"]["deps"].sort()
        raw = json.dumps(dict(roots=["Example.main", "Example.support"], declarations=expected),
                         ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        self.assertEqual(self.version(snapshot)["graphDigest"], sha256(raw.encode()).hexdigest())
        self.assertEqual(self.version(snapshot), self.version())

    def test_same_name_new_premise_shared_definition_or_edge_changes_version(self):
        for name, field, value in [("Example.main", "type", "0"*64), ("Example.helper", "value", "d"*64),
                                   ("Example.support", "deps", ["Example.binding", "Example.helper"])]:
            with self.subTest(field=field):
                snapshot = deepcopy(self.snapshot)
                snapshot["declarations"][name][field] = value
                self.assertNotEqual(self.version(snapshot)["digest"], self.version()["digest"])

    def test_commit_and_enumeration_are_not_versions(self):
        snapshot = deepcopy(self.snapshot)
        snapshot["head"] = "another-input-source"
        snapshot["declarations"] = dict(reversed(list(snapshot["declarations"].items())))
        for node in snapshot["declarations"].values():
            node["deps"] = list(reversed(node["deps"]))
        self.assertEqual(self.version(snapshot), self.version())

    def test_uncovered_supplement_cannot_borrow_the_primary_root_or_cached_result(self):
        index = proof.Versions(trusted_fixture(self.snapshot))
        before = index.material(self.snapshot["questions"]["main"])
        row = deepcopy(self.data["groups"][0][0])
        row["other"] = [dict(id="supplement", proof="CnLaw/Unresolved.lean")]
        row["aliases"] = ["supplement"]
        row["evidence"]["sources"].append(["scan", "supplement"])
        row["evidence"]["files"].append("CnLaw/Unresolved.lean")
        row["key"] = review.question_key(row)
        question = review.evidence_material(row)
        changed = index.material(question)
        self.assertEqual(before["state"], "known")
        self.assertEqual(changed["state"], "unknown")
        self.assertIn("part_without_roots:supplement", changed["gaps"])
        self.assertIsNone(changed["digest"])
        self.assertNotEqual(changed["observedDigest"], before["observedDigest"])

    def test_primary_extra_reference_and_unattributed_files_each_need_roots(self):
        row = self.data["groups"][0][0]
        for variant in ("primary", "extra", "file"):
            with self.subTest(variant=variant):
                copy = deepcopy(row)
                if variant == "primary":
                    copy["theorems"] = []
                elif variant == "extra":
                    copy["evidence"]["extra"] = [dict(id="extra", supportFile="CnLaw/Missing.lean")]
                    copy["aliases"].append("extra")
                    copy["evidence"]["sources"].append(["scan", "extra"])
                else:
                    copy["evidence"]["files"].append("CnLaw/Missing.lean")
                version = proof.Versions(trusted_fixture(self.snapshot)).material(review.evidence_material(copy))
                self.assertEqual(version["state"], "unknown")

    def test_supplement_cannot_borrow_roots_even_for_the_same_covered_file(self):
        question = deepcopy(self.snapshot["questions"]["main"])
        part = review.source_material(dict(id="supplement", proof="CnLaw/Fixture.lean"))
        question["other"].append(part)
        version = proof.Versions(trusted_fixture(self.snapshot)).material(question)
        self.assertIn("part_without_roots:supplement", version["gaps"])
        self.assertFalse(any(g.startswith("file_without_roots:") for g in version["gaps"]))
        self.assertIsNone(version["digest"])

    def test_unresolved_declared_root_missing_graph_and_absent_binding_provider(self):
        question = self.snapshot["questions"]["main"]
        for snapshot in (dict(self.snapshot, declarations=None), dict(self.snapshot, declarations={})):
            self.assertEqual(self.version(snapshot)["state"], "unknown")
        version = proof.Versions(proof.Evidence(self.snapshot, gaps=())).material(question)
        self.assertIn("bindings_unavailable", version["gaps"])
        self.assertIsNone(version["digest"])

    def test_nonproof_material_remains_none(self):
        question = deepcopy(self.snapshot["questions"]["main"])
        question.update(files=[], theorems=[])
        question["primary"].update(proof=None, theorem=None, support=[])
        self.assertEqual(proof.Versions().material(question)["state"], "none")

    def test_cycles_and_shared_root_sets_reuse_calculation(self):
        self.snapshot["declarations"]["Example.helper"]["deps"] = ["Example.main"]
        engine = proof.Versions(trusted_fixture(self.snapshot))
        with patch.object(engine, "closure", wraps=engine.closure) as closure:
            for _ in range(100):
                self.assertEqual(engine.material(self.snapshot["questions"]["main"])["state"], "known")
        self.assertEqual(closure.call_count, 2)

    def test_different_question_ids_share_graph_and_binding_calculation(self):
        engine = proof.Versions(trusted_fixture(self.snapshot))
        second = deepcopy(self.snapshot["questions"]["main"])
        second["primary"]["id"] = "second"
        with patch.object(review, "digest", wraps=review.digest) as digest:
            first_version = engine.material(self.snapshot["questions"]["main"])
            second_version = engine.material(second)
        self.assertEqual(digest.call_count, 4)  # graph + binding once, two part associations
        self.assertEqual(first_version["graphDigest"], second_version["graphDigest"])

    def test_malformed_graph_rejected(self):
        for value in (True, "x", [], None):
            with self.subTest(value=value), self.assertRaises((ValueError, TypeError)):
                snapshot = deepcopy(self.snapshot)
                snapshot["declarations"]["Example.main"]["type"] = value
                proof.Versions(trusted_fixture(snapshot))

    def test_default_plain_queue_exchange_remains_importable(self):
        after = deepcopy(self.snapshot)
        after["declarations"]["Example.helper"]["value"] = "d"*64
        _, packets = queue.build_bundle(self.snapshot, after, None, exchange.packets(self.data))
        packet = packets[0]
        self.assertEqual(packet, next(exchange.packets(self.data)))
        self.assertNotIn("proofVersion", packet)
        answer = dict(id=packet["id"], key=packet["key"], assessment="unknown", reason="Synthetic result", sources=[])
        result = exchange.prepare(self.data, [review.canonical(packet)], [review.canonical(answer)], "Synthetic tool")
        self.assertEqual(set(answer), {"id", "key", "assessment", "reason", "sources"})
        self.assertFalse(result["records"][0]["finished"])
        self.assertEqual(result["records"][0]["choice"], "")

    def test_direct_note_checks_primary_id(self):
        packet = next(exchange.packets(self.data))
        result = dict(id="another", key=packet["key"], assessment="unknown", reason="Synthetic", sources=[])
        with self.assertRaises(ValueError):
            exchange.note(packet, result, "Synthetic")

    def test_default_packets_unchanged_and_explicit_packets_checked_independently(self):
        self.assertEqual(proof.attach(self.data), self.data)
        decorated = proof.attach(self.data, trusted_fixture(self.snapshot))
        packet = next(exchange.packets(decorated))
        answer = dict(id=packet["id"], key=packet["key"], assessment="unknown", reason="Synthetic", sources=[])
        self.assertFalse(exchange.prepare(decorated, [review.canonical(packet)], [review.canonical(answer)], "Tool")["records"][0]["finished"])
        with self.assertRaises(ValueError):
            exchange.prepare(self.data, [review.canonical(packet)], [review.canonical(answer)], "Tool")

    def test_same_known_evidence_uses_current_source_and_marks_external_revisions_unverified(self):
        data = proof.attach(self.data, trusted_fixture(self.snapshot))
        row = data["groups"][0][0]
        row["proofSource"] = dict(repository=proof.REPOSITORY, revision="b"*40)
        for revision in ("a"*40, "0"*40, "b"*40):
            with self.subTest(revision=revision):
                packet = deepcopy(next(exchange.packets(data)))
                packet["proofSource"]["revision"] = revision
                answer = dict(id=packet["id"], key=packet["key"], assessment="unknown", reason="Synthetic", sources=[])
                record = exchange.prepare(data, [review.canonical(packet)], [review.canonical(answer)], "Tool")["records"][0]
                self.assertEqual(record["proofSource"], row["proofSource"])
                self.assertEqual(record["basis"], proof.basis(row))
                self.assertEqual(record["sourceClaims"], [dict(packet["proofSource"], files=packet["evidence"]["files"], status="unverified")])
                self.assertEqual((record["choice"], record["reason"], record["finished"]), ("", "", False))

    def test_direct_note_does_not_authenticate_an_external_revision(self):
        packet = next(exchange.packets(proof.attach(self.data, trusted_fixture(self.snapshot))))
        packet["proofSource"] = dict(repository=proof.REPOSITORY, revision="0"*40)
        answer = dict(id=packet["id"], key=packet["key"], assessment="unknown", reason="Synthetic", sources=[])
        record = exchange.note(packet, answer, "Tool")
        self.assertNotIn("proofSource", record)
        self.assertEqual(record["sourceClaims"][0]["status"], "unverified")
        packet["proofSource"]["revision"] = "main"
        with self.assertRaisesRegex(ValueError, "reported proof source"):
            exchange.note(packet, answer, "Tool")

    def test_source_revision_exception_does_not_ignore_other_evidence_or_invalid_witnesses(self):
        data = proof.attach(self.data, trusted_fixture(self.snapshot))
        row = data["groups"][0][0]
        row["proofSource"] = dict(repository=proof.REPOSITORY, revision="b"*40)
        packet = next(exchange.packets(data))
        packet["proofSource"] = dict(packet["proofSource"], revision="a"*40)
        mutations = [dict(summary="changed"), dict(edition="changed"), dict(evidence={}),
                     dict(proof="CnLaw/Other.lean"), dict(choices={}), dict(question_url="https://example.invalid"),
                     dict(proofSource=dict(repository=proof.REPOSITORY, revision="main")),
                     dict(proofSource=dict(repository="other/repo", revision="a"*40)),
                     dict(proofVersion=dict(packet["proofVersion"], graphDigest="e"*64)),
                     dict(proofVersion=dict(packet["proofVersion"], observedDigest="e"*64)),
                     dict(proofVersion=dict(packet["proofVersion"], coverage=dict(graph="verified", files="unverified", sources="verified"))),
                     dict(proofVersion=dict(packet["proofVersion"], state="unknown", digest=None))]
        answer = dict(id=packet["id"], key=packet["key"], assessment="unknown", reason="Synthetic", sources=[])
        for mutation in mutations:
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                exchange.prepare(data, [review.canonical(dict(packet, **mutation))], [review.canonical(answer)], "Tool")
        for field in ("edition", "proofSource"):
            missing = dict(packet)
            del missing[field]
            with self.subTest(missing=field), self.assertRaises(ValueError):
                exchange.prepare(data, [review.canonical(missing)], [review.canonical(answer)], "Tool")

    def test_unknown_basis_does_not_gain_source_revision_equivalence(self):
        data = proof.attach(self.data, proof.Evidence(self.snapshot))
        row = data["groups"][0][0]
        row["proofSource"] = dict(repository=proof.REPOSITORY, revision="b"*40)
        packet = next(exchange.packets(data))
        packet["proofSource"] = dict(packet["proofSource"], revision="a"*40)
        self.assertFalse(exchange.same_packet(next(exchange.packets(data)), packet))

    def test_file_ownership_uses_declarations_not_imports_comments_or_strings(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root/"CnLaw").mkdir()
            path = root/"CnLaw/Other.lean"
            path.write_text('import CnLaw.Fixture\n-- theorem Example.main : True := True.intro\n'
                            'def message := "theorem Example.main : True := True.intro"\n'
                            'namespace Other\ntheorem main : True := True.intro\nend Other\n')
            checker = proof.ProofFiles(root, {"Other.main":"CnLaw/Other.lean"})
            part = dict(id="primary", file="CnLaw/Other.lean", roots=["Example.main"])
            self.assertEqual(checker.check([part]), ["root_not_owned:primary:Example.main", "root_module_unverified:Example.main"])
            part["roots"] = ["Other.main"]
            self.assertEqual(checker.check([part]), [])
            for name in ("../Other.lean", "CnLaw/../Other.lean", "CnLaw//Other.lean", "/tmp/Other.lean"):
                with self.subTest(name=name):
                    self.assertTrue(checker.check([dict(part, file=name)])[0].startswith("proof_file_invalid:"))

    def test_generation_gate_and_render_are_explicit_and_no_partial_output(self):
        with tempfile.TemporaryDirectory() as temp:
            dest = Path(temp) / "pages"
            with self.assertRaisesRegex(ValueError, "unverified"):
                builder.build(data=self.data, destination=dest, require_known=True)
            self.assertFalse(dest.exists())
            result = builder.build(data=self.data, destination=dest)
            self.assertEqual(result["groups"], self.data["groups"])
            for name in ("pilot.html", "en/pilot.html"):
                self.assertIn('review-data', (dest/name).read_text())

    def test_bare_core_does_not_import_predecessors(self):
        code = "import sys;sys.path.insert(0,'scripts');import review_proof_version;assert not {'review_bindings','review_binding_impact'} & sys.modules.keys()"
        subprocess.run([sys.executable, "-c", code], cwd=review.ROOT, check=True)

    def test_explicit_queue_separate_from_default_and_stale_metadata_rejected(self):
        after = deepcopy(self.snapshot)
        after["declarations"]["Example.helper"]["value"] = "d"*64
        before_input, after_input = trusted_fixture(self.snapshot), trusted_fixture(after)
        manifest, packets = proof_queue.build_bundle(before_input, after_input, self.data)
        self.assertEqual(len(packets), 1)
        self.assertNotEqual(manifest["proof_changes"]["main"]["before"]["digest"], packets[0]["proofVersion"]["digest"])
        bad, packets = proof_queue.build_bundle(before_input, after_input, proof.attach(self.data, before_input))
        self.assertEqual(packets, [])
        self.assertIn(dict(id="main", reason="stale_proof_version"), bad["excluded"])

    def test_empty_explicit_queue_retains_unknown_coverage(self):
        evidence = proof.Evidence(self.snapshot)
        manifest, packets = proof_queue.build_bundle(evidence, evidence, self.data)
        self.assertEqual(packets, [])
        self.assertIn("bindings_unavailable", manifest["proof_coverage"]["after"]["unknown"]["main"])


class SourceTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name) / "checkout"
        self.root.mkdir()
        self.git("init", "-q")
        self.file = self.root / "helper.lean"
        self.file.write_text("def helper := 5\n", encoding="utf-8")
        fixture_file = self.root / "CnLaw/Fixture.lean"
        fixture_file.parent.mkdir()
        fixture_file.write_text("namespace Example\ntheorem main : True := True.intro\ntheorem support : True := True.intro\nend Example\n")
        self.commit()
        self.data, self.snapshot, _ = fixture()
        self.snapshot["head"] = self.git("rev-parse", "HEAD").strip()
        self.source = dict(proof.git_state(self.root), public=None)
        self.path = Path(self.temp.name) / "evidence.json"
        self.write()

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.root), *args], text=True, stderr=subprocess.PIPE)

    def commit(self):
        self.git("add", "helper.lean", "CnLaw/Fixture.lean")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "commit", "-qm", "fixture")

    def write(self):
        self.path.write_text(proof.envelope(json.loads(impact.encode(self.snapshot)), self.source,
            {name:"CnLaw/Fixture.lean" for name in ("Example.main", "Example.support")}), encoding="utf-8")

    def test_clean_matching_checkout_validates_input_but_does_not_invent_bindings(self):
        evidence = proof.read_evidence(self.path, root=self.root)
        self.assertEqual(evidence.gaps, ())
        self.assertIn("bindings_unavailable", proof.Versions(evidence).row(self.data["groups"][0][0])["gaps"])

    def test_stale_graph_dirty_and_new_commit_degrade_without_changing_graph_digest(self):
        current = proof.read_evidence(self.path, root=self.root)
        current.bindings = SyntheticIndex()
        before = proof.Versions(current).row(self.data["groups"][0][0])
        self.assertEqual(before["state"], "known")
        self.file.write_text("def helper := 6\n", encoding="utf-8")
        # Also catches changes after read_evidence, before generation.
        dirty = proof.Versions(current).row(self.data["groups"][0][0])
        self.assertIn("checkout_dirty", dirty["gaps"])
        self.assertIsNone(dirty["digest"])
        self.assertEqual(dirty["coverage"], dict(graph="unverified", files="unverified", sources="unverified"))
        self.assertEqual(dirty["graphDigest"], before["graphDigest"])
        self.commit()
        stale = proof.read_evidence(self.path, root=self.root)
        self.assertIn("checkout_mismatch", stale.gaps)

    def test_untracked_files_dirty_collection_and_unverifiable_root(self):
        (self.root/"untracked.lean").write_text("def untracked := 1\n")
        self.assertIn("checkout_dirty", proof.read_evidence(self.path, root=self.root).gaps)
        with self.assertRaisesRegex(ValueError, "clean checkout"):
            proof.collect_evidence(self.root, Path(self.temp.name)/"new.json")
        self.assertIn("checkout_unverified", proof.read_evidence(self.path).gaps)

    def test_legacy_snapshot_is_not_stamped_with_current_source(self):
        self.path.write_text(impact.encode(self.snapshot))
        self.assertIn("source_unverified", proof.read_evidence(self.path, root=self.root).gaps)

    def test_old_envelope_without_compiled_owners_cannot_sign_existing_source_text(self):
        self.path.write_text(proof.envelope(json.loads(impact.encode(self.snapshot)), self.source))
        evidence = proof.read_evidence(self.path, root=self.root)
        evidence.bindings = SyntheticIndex()
        version = proof.Versions(evidence).row(self.data["groups"][0][0])
        self.assertEqual(version["state"], "unknown")
        self.assertIsNone(version["digest"])
        self.assertEqual(version["gaps"], ["root_module_unverified:Example.main", "root_module_unverified:Example.support"])

    def test_dirty_source_or_mismatched_collector_head_is_not_current_evidence(self):
        self.source["clean"] = False
        self.write()
        self.assertIn("collection_not_clean", proof.read_evidence(self.path, root=self.root).gaps)
        self.source["clean"] = True
        self.snapshot["head"] = "old+local"
        self.write()
        self.assertIn("collection_source_mismatch", proof.read_evidence(self.path, root=self.root).gaps)

    def test_bad_envelope_duplicate_members_and_non_json_values_rejected(self):
        original = self.path.read_text()
        for text in (original.replace('"clean":true','"clean":false'), original.replace('"clean":true','"clean":true,"clean":true'), '{"x":NaN}'):
            self.path.write_text(text)
            with self.assertRaises(ValueError):
                proof.read_evidence(self.path, root=self.root)

    def test_unavailable_adapter_does_not_import_predecessor_or_invent_coverage(self):
        self.path.write_text('{"format":"review-bindings-v1"}')
        with patch.object(proof, "extension", return_value=None):
            evidence = proof.read_evidence(self.path, root=self.root)
        self.assertIsNone(evidence.snapshot)
        self.assertIn("bindings_adapter_unavailable", evidence.gaps)

    def test_collection_rejects_movement_and_discards_output(self):
        actual_run = subprocess.run
        def fake_compile(*args, **kwargs):
            if args[0][0] == "git":
                return actual_run(*args, **kwargs)
            command = args[0][-1]
            import shlex
            target = Path(shlex.split(command.split('; ', 1)[-1])[-1])
            target.write_text(impact.encode(self.snapshot))
            self.file.write_text("def helper := 6\n")
            return subprocess.CompletedProcess(args[0], 0)
        output = Path(self.temp.name)/"never-created.json"
        with patch.object(proof.subprocess, "run", side_effect=fake_compile), self.assertRaisesRegex(ValueError, "changed during"):
            proof.collect_evidence(self.root, output)
        self.assertFalse(output.exists())

    def test_generation_checks_checkout_again_before_writing(self):
        evidence = proof.read_evidence(self.path, root=self.root)
        evidence.bindings = SyntheticIndex()
        render = review.render
        def move_checkout(*args, **kwargs):
            self.file.write_text("def helper := 6\n")
            return render(*args, **kwargs)
        destination = Path(self.temp.name)/"pages"
        with patch.object(proof, "read_evidence", return_value=evidence), patch.object(review, "render", side_effect=move_checkout):
            with self.assertRaisesRegex(ValueError, "changed during generation"):
                builder.build(root=self.root, data=self.data, destination=destination,
                              evidence_path=self.path, require_known=True)
        self.assertFalse(destination.exists())


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--browser-fixture":
        Path(sys.argv[2]).write_text(review.canonical(browser_fixture())+"\n", encoding="utf-8", newline="\n")
    else:
        unittest.main()
