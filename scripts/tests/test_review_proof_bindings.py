"""Integration tests using the real pinned predecessor codecs; inputs are fixtures."""
from copy import deepcopy
import builtins
from hashlib import sha256
import json
from pathlib import Path
import sys
import shutil
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_review as review
import review_proof_version as proof
import review_proof_bindings as adapter
import review_proof_queue as explicit_queue
import review_binding_impact as association
import review_bindings
import review_exchange as exchange
from proof_version_fixtures import binding, fixture


class IntegrationTests(unittest.TestCase):
    def setUp(self):
        self.data, self.snapshot, self.rows = fixture()
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        # Existing upstream corpus bytes and edition; no made-up statutory text.
        for name in ("corpus/manifest.json", "corpus/social_insurance_law.md",
                     "reports/national_300_skeleton_index.json", "CnLawNational/N/Social/S020.lean"):
            target = self.root/name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(review.ROOT/name, target)
        target = self.root/"CnLaw/Fixture.lean"
        target.parent.mkdir()
        shutil.copyfile(Path(__file__).resolve().parents[2]/"tests/fixtures/review-proof/CnLaw/Fixture.lean", target)
        primary = dict(registration="registered", law="cn_06_020", title="中华人民共和国社会保险法",
                       edition="2018-12-29", article=3, suffix=0, paragraph="1",
                       quotation="社会保险制度坚持广覆盖、保基本、多层次、可持续的方针，社会保险水平应当与经济社会发展水平相适应。")
        supporting = dict(primary, article=4,
                          quotation="中华人民共和国境内的用人单位和个人依法缴纳社会保险费，有权查询缴费记录、个人权益记录，要求社会保险经办机构提供社会保险咨询等相关服务。")
        for row in self.rows:
            row.update(primary)
            for source in row["supporting"]:
                source.update(supporting)
            for support in row["readingDetail"]["supports"]:
                support["source"].update(supporting)

    def evidence(self, snapshot=None, rows=None):
        return proof.Evidence(snapshot or self.snapshot, adapter.Index(self.rows if rows is None else rows, root=self.root), gaps=(),
                              origins={name:"CnLaw/Fixture.lean" for name in ("Example.main", "Example.support")})

    def version(self, snapshot=None, rows=None):
        return proof.Versions(self.evidence(snapshot, rows)).row(self.data["groups"][0][0])

    def short_quotes(self):
        self.rows[0]["quotation"] = "保基本"
        self.rows[0]["supporting"][0]["quotation"] = "依法缴纳社会保险费"
        self.rows[0]["readingDetail"]["supports"][0]["source"]["quotation"] = "依法缴纳社会保险费"

    def write_temporary_corpus(self, text):
        # Deliberate mutations live only in this test's temporary public copy.
        raw = text.encode("utf-8")
        (self.root/"corpus/social_insurance_law.md").write_bytes(raw)
        path = self.root/"corpus/manifest.json"
        manifest = json.loads(path.read_text(encoding="utf-8"))
        entry = next(e for e in manifest["corpora"] if e["id"] == "social_insurance_law")
        entry.update(sha256=sha256(raw).hexdigest(), bytes=len(raw), lines=len(raw.splitlines()))
        path.write_text(json.dumps(manifest, ensure_ascii=False), encoding="utf-8", newline="\n")

    def test_selected_main_and_support_clause_surrounding_text_enters_version(self):
        self.short_quotes()
        before = self.version()
        self.assertEqual(before["state"], "known")
        original = (self.root/"corpus/social_insurance_law.md").read_text(encoding="utf-8")
        for old, new in (("社会保险制度坚持广覆盖", "社会保险制度不坚持广覆盖"),
                         ("有权查询缴费记录", "无权查询缴费记录")):
            with self.subTest(changed=old):
                self.assertEqual(original.count(old), 1)
                self.write_temporary_corpus(original.replace(old, new))
                after = self.version()
                self.assertEqual(after["state"], "known")
                self.assertEqual(before["graphDigest"], after["graphDigest"])
                self.assertNotEqual(before["digest"], after["digest"])

    def test_other_paragraph_article_and_line_offsets_do_not_enter_clause_version(self):
        self.short_quotes()
        before = self.version()
        original = (self.root/"corpus/social_insurance_law.md").read_text(encoding="utf-8")
        for old, new in (("个人依法享受社会保险待遇", "个人依法获得社会保险待遇"),
                         ("国家对社会保险基金实行严格监管", "国家对社会保险基金不实行严格监管")):
            with self.subTest(outside=old):
                self.assertEqual(original.count(old), 1)
                self.write_temporary_corpus("\n" + original.replace(old, new))
                self.assertEqual(self.version(), before)

    def test_clause_content_witnesses_are_exact_role_scoped_sorted_and_cached(self):
        main_text, support_text = self.rows[0]["quotation"], self.rows[0]["supporting"][0]["quotation"]
        self.short_quotes()
        index = adapter.Index(self.rows, root=self.root)
        metadata, gaps = index.describe({"Example.main":set(self.snapshot["declarations"])}, self.snapshot["declarations"])
        self.assertEqual(gaps, [])
        expected = [dict(binding="Example.binding", role=role, law="cn_06_020", edition="2018-12-29",
                         article=article, suffix=0, paragraph="1", contentDigest=review.digest(review.canonical([text])))
                    for role, article, text in (("primary", 3, main_text), ("supporting:historicalText", 4, support_text))]
        self.assertEqual(metadata["sourceEvidence"], sorted(expected, key=review.canonical))
        duplicate = deepcopy(self.rows)
        duplicate[0]["supporting"] *= 2
        duplicate[0]["readingDetail"]["supports"] *= 2
        repeated, _ = adapter.Index(duplicate, root=self.root).describe(
            {"Example.main":set(reversed(self.snapshot["declarations"]))}, self.snapshot["declarations"])
        self.assertEqual(repeated["sourceEvidence"], metadata["sourceEvidence"])
        self.assertEqual(len(index.sources.cache), 1)
        self.assertEqual(len(index.sources.results), 2)

    def test_same_edition_books_must_unique_match_before_quote_check(self):
        sources = adapter.Index([], root=review.ROOT).sources
        entries = [e for e in sources.entries if e.get("china_law_path") == "法律/民法典"
                   and e.get("amended_date") == "2020-05-28"]
        self.assertGreater(len(entries), 1)
        book = next(e for e in entries if e["id"] == "civil_code_contracts")
        raw, offsets = sources.parsed(book)[533, 0]
        start, stop = offsets[(1,)][0]
        source = dict(law="cn_03_001", edition="2020-05-28", article=533, suffix=0,
                      paragraph="1", quotation=raw[start:stop])
        self.assertTrue(source["quotation"])
        self.assertEqual(sources.check(source), ())
        self.assertIn("source_quote_mismatch", sources.check(dict(source, quotation="wrong")))
        other = next(e for e in entries if e is not book)
        # A second match or an unreadable book makes ownership uncertain.
        for replacement, gap in ((sources.parsed(book), "source_article_ambiguous"),
                                 (None, "source_corpus_invalid")):
            sources.results.clear()
            sources.cache[other["id"]] = replacement
            self.assertEqual(sources.describe(source), (None, (gap,)))

    def test_invalid_source_never_publishes_a_checked_clause_witness(self):
        rows = deepcopy(self.rows)
        rows[0]["quotation"] = "No such quotation"
        metadata, gaps = adapter.Index(rows, root=self.root).describe(
            {"Example.main":set(self.snapshot["declarations"])}, self.snapshot["declarations"])
        self.assertIn("source_quote_mismatch", gaps)
        self.assertEqual([x["role"] for x in metadata["sourceEvidence"]], ["supporting:historicalText"])

    def test_registered_source_and_pending_main_or_support_are_distinct(self):
        self.assertEqual(self.version()["state"], "known")
        for which in ("main", "support"):
            rows = deepcopy(self.rows)
            if which == "main":
                rows[0]["registration"] = "pending"
            else:
                rows[0]["supporting"][0]["registration"] = "pending"
                rows[0]["readingDetail"]["supports"][0]["source"]["registration"] = "pending"
            with self.subTest(which=which):
                version = self.version(rows=rows)
                self.assertIn("source_registration_pending", version["gaps"])
                self.assertIsNone(version["digest"])

    def test_nonempty_bogus_registered_id_and_missing_registration_evidence_are_unknown(self):
        rows = deepcopy(self.rows)
        rows[0]["law"] = "not-a-national-registration"
        self.assertIn("registration_unresolved", self.version(rows=rows)["gaps"])
        engine = proof.Versions(proof.Evidence(self.snapshot, adapter.Index(self.rows), gaps=()))
        self.assertIn("registration_unverified", engine.row(self.data["groups"][0][0])["gaps"])

    def test_uncovered_other_part_with_known_main_cannot_be_signed(self):
        before = self.version()
        row = self.data["groups"][0][0]
        row["other"] = [dict(id="supplement", proof="CnLaw/Unresolved.lean")]
        row["aliases"] = ["supplement"]
        row["evidence"]["sources"].append(["scan", "supplement"])
        row["evidence"]["files"].append("CnLaw/Unresolved.lean")
        row["key"] = review.question_key(row)
        self.snapshot["questions"]["main"] = review.evidence_material(row)
        version = self.version()
        self.assertEqual(before["state"], "known")
        self.assertEqual(version["state"], "unknown")
        self.assertIn("part_without_roots:supplement", version["gaps"])
        self.assertNotEqual(before["observedDigest"], version["observedDigest"])

    def test_main_support_roles_interpretation_and_model_sources_change_version(self):
        changes = [("edition",), ("readingDetail", "conclusion"), ("readingDetail", "supports", 0, "role"),
                   ("supporting", 0, "edition"), ("modelTypes",)]
        for path in changes:
            with self.subTest(path=path):
                rows = deepcopy(self.rows)
                item = rows[0]
                for key in path[:-1]:
                    item = item[key]
                item[path[-1]] = ["Fixture.Other"] if path == ("modelTypes",) else "Changed"
                if path == ("supporting", 0, "edition"):
                    rows[0]["readingDetail"]["supports"][0]["source"]["edition"] = "Changed"
                self.assertNotEqual(self.version(rows=rows)["digest"], self.version()["digest"])

    def test_exact_binding_does_not_hide_another_model_candidate(self):
        other = deepcopy(self.rows[0])
        other["declaration"] = "Other.binding"
        self.snapshot["declarations"]["Other.binding"] = dict(type="a"*64, value="b"*64, deps=[])
        version = self.version(rows=[*self.rows, other])
        self.assertIn("model_candidate", version["gaps"])
        self.assertIn("ambiguous_binding", version["gaps"])
        self.assertIsNone(version["digest"])

    def test_candidate_only_paths_match_the_real_predecessor_rule(self):
        self.snapshot["declarations"]["Example.main"]["deps"] = ["Example.helper"]
        self.snapshot["declarations"]["Example.support"]["deps"] = ["Example.helper"]
        version = self.version()
        self.assertIn("model_candidate", version["gaps"])
        _, matches, _ = association._side(self.snapshot, association._bindings(self.rows), set())
        self.assertEqual(matches["Example.binding"][0][1]["relation"], "model_candidate")

    def test_binding_only_change_enters_explicit_queue_and_unmatched_report_is_retained(self):
        after = deepcopy(self.rows)
        after[0]["readingDetail"]["conclusion"] = "Changed interpretation"
        manifest, packets = explicit_queue.build_bundle(self.evidence(), self.evidence(rows=after), self.data)
        self.assertEqual(len(packets), 1)
        self.assertIn("main", manifest["proof_changes"])
        self.assertEqual(manifest["queue"][0]["paths"], [])
        self.assertIn("unmatched_changes", manifest["binding_report"])

    def test_unrelated_binding_and_enumeration_do_not_change_version(self):
        rows = deepcopy(self.rows)
        rows[0]["models"] *= 2
        rows[0]["modelTypes"] *= 2
        unrelated = binding("Unrelated.binding")
        unrelated["models"] = ["Unrelated.model"]
        self.assertEqual(self.version(rows=[unrelated, *rows]), self.version())

    def test_actual_codec_rejects_bad_support_pair_duplicate_or_malformed_input(self):
        for change in ("pair", "duplicate", "registration"):
            with self.subTest(change=change), self.assertRaises(ValueError):
                rows = deepcopy(self.rows)
                if change == "pair":
                    rows[0]["readingDetail"]["supports"][0]["source"]["edition"] = "unpaired"
                elif change == "duplicate":
                    rows *= 2
                else:
                    rows[0]["registration"] = "not-a-state"
                adapter.Index(rows, root=review.ROOT)

    def test_missing_reading_and_unresolved_anchor_stay_unknown(self):
        for change in ("reading", "model"):
            rows = deepcopy(self.rows)
            if change == "reading":
                rows[0]["readingDetail"]["conclusion"] = " "
            else:
                rows[0]["models"].append("Missing.model")
            self.assertEqual(self.version(rows=rows)["state"], "unknown")

    def workbench_fixture(self, *, archive=False):
        try:
            import build_cross_review
        except ModuleNotFoundError as error:
            if error.name != "build_cross_review":
                raise
            self.skipTest("optional #1853 workbench is not installed; absence is tested separately")
        source = Path(build_cross_review.__file__).resolve().parents[1]
        names = ["scripts/build_cross_review.py", *["site/assets/" + name for name in
                 (build_cross_review.STYLESHEET, *build_cross_review.SCRIPTS)]]
        for name in names:
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source / name, target)
        data = deepcopy(self.data)
        if archive:
            batch = Path(build_cross_review.BATCH_ROOT) / "demo-labor"
            shutil.copytree(source / batch, self.root / batch)
            packets = build_cross_review.read_batch(self.root / batch)["questions"]
            data = dict(groups=[[] for _ in review.GROUP_NAMES], edition=packets[0]["edition"])
            for packet in packets:
                data["groups"][review.GROUP_NAMES.index(packet["group"])].append(deepcopy(packet))
            self.assertEqual(list(exchange.packets(data)), packets)
        return build_cross_review, data

    def workspace_files(self):
        return {p.relative_to(self.root): (p.read_bytes(), p.stat().st_mtime_ns)
                for p in self.root.rglob("*") if p.is_file()}

    def test_workbench_original_packets_and_archive_bytes_are_unchanged(self):
        try:
            import build_cross_review
        except ModuleNotFoundError as error:
            if error.name != "build_cross_review":
                raise
            self.skipTest("optional #1853 workbench is not installed; absence is tested separately")
        data = review.collect()
        built = build_cross_review.collect_batches(review.ROOT, data)
        self.assertIn("demo-labor", [b["id"] for b in built["batches"]])
        archive = review.ROOT / "docs/review/cross-review/demo-labor"
        before = {p.name: (p.read_bytes(), p.stat().st_mtime_ns) for p in archive.iterdir() if p.is_file()}
        with patch.object(build_cross_review, "render_outputs", wraps=build_cross_review.render_outputs) as render:
            adapter.workspace(review.ROOT, proof.attach(data), None, True)
        render.assert_called_once_with(review.ROOT, data, destination=None)
        self.assertEqual({p.name: (p.read_bytes(), p.stat().st_mtime_ns) for p in archive.iterdir() if p.is_file()}, before)
        self.assertEqual(build_cross_review.collect_batches(review.ROOT, data), built)
        questions = (archive / "questions.jsonl").read_bytes()
        self.assertNotIn(b"\r", questions)
        self.assertFalse(questions.startswith(b"\xef\xbb\xbf"))

    def test_legacy_workspace_receives_only_archive_material(self):
        build, data = self.workbench_fixture(archive=True)
        decorated = proof.attach(data, proof.Evidence(None))
        decorated["proofReview"] = proof.SCHEMA
        with patch.object(build, "PROOF_REVIEW_SCHEMA", None, create=True), \
                patch.object(build, "render_outputs", return_value=[]) as render:
            adapter.workspace(self.root, decorated, None, True)
            render.assert_called_once_with(self.root, data, destination=None)
        with patch.object(build, "PROOF_REVIEW_SCHEMA", proof.SCHEMA, create=True), \
                patch.object(build, "render_outputs", return_value=[]) as render:
            adapter.workspace(self.root, decorated, None, True)
            render.assert_called_once_with(self.root, decorated, destination=None)
        self.assertIn("proofReview", decorated)

    def test_workspace_absent_does_not_import_or_write(self):
        importer = builtins.__import__
        def guarded(name, *args, **kwargs):
            if name in {"build_cross_review", "generation.site_output"}:
                raise AssertionError("absent workbench must not import optional dependencies")
            return importer(name, *args, **kwargs)
        before = self.workspace_files()
        self.assertFalse((self.root / "scripts/build_cross_review.py").exists())
        for check in (True, False):
            with self.subTest(check=check), patch("builtins.__import__", side_effect=guarded):
                adapter.workspace(self.root, self.data, self.root / "output", check)
            self.assertEqual(self.workspace_files(), before)

    def test_workspace_check_consumes_all_outputs_without_writing(self):
        build_cross_review, data = self.workbench_fixture()
        from generation import site_output
        original = build_cross_review.render_outputs
        for destination in (None, self.root / "portable"):
            seen = []
            def observed(*args, **kwargs):
                for output in original(*args, **kwargs):
                    seen.append(output[0])
                    yield output
                seen.append("fully consumed")
            before = self.workspace_files()
            with self.subTest(portable=destination is not None), \
                    patch.object(build_cross_review, "render_outputs", side_effect=observed), \
                    patch.object(site_output, "write_if_changed", side_effect=AssertionError("check must not write")):
                adapter.workspace(self.root, data, destination, True)
            expected = [path for path, _ in original(self.root, data, destination=destination)]
            self.assertEqual(seen, [*expected, "fully consumed"])
            self.assertEqual(len(expected), 2 if destination else 3)
            self.assertEqual(self.workspace_files(), before)
            if destination is not None:
                self.assertFalse(destination.exists())

    def test_workspace_generation_uses_returned_paths_and_shared_writer(self):
        build_cross_review, data = self.workbench_fixture(archive=True)
        from generation import site_output
        for destination in (None, self.root / "portable"):
            with self.subTest(portable=destination is not None):
                expected = list(build_cross_review.render_outputs(self.root, data, destination=destination))
                before = self.workspace_files()
                with patch.object(site_output, "write_if_changed", wraps=site_output.write_if_changed) as write:
                    adapter.workspace(self.root, data, destination, False)
                self.assertEqual(write.call_args_list, [unittest.mock.call(path, text) for path, text in expected])
                after = self.workspace_files()
                self.assertEqual(after.keys() - before.keys(), {path.relative_to(self.root) for path, _ in expected})
                for path, text in expected:
                    self.assertEqual(path.read_bytes(), text.encode("utf-8"))
                    self.assertNotIn(b"\r", path.read_bytes())
                    self.assertFalse(path.read_bytes().startswith(b"\xef\xbb\xbf"))
                for path, value in before.items():
                    self.assertEqual(after[path], value)
                adapter.workspace(self.root, data, destination, False)
                self.assertEqual(self.workspace_files(), after)  # shared writer preserves unchanged mtimes

    def test_workspace_render_failures_do_not_leave_partial_outputs(self):
        build_cross_review, data = self.workbench_fixture()
        destination = self.root / "portable"
        asset = self.root / "site/assets" / build_cross_review.STYLESHEET
        raw = asset.read_bytes()
        asset.unlink()
        for check in (True, False):
            before = self.workspace_files()
            with self.subTest(missing_asset=True, check=check), self.assertRaisesRegex(ValueError, "missing cross-review asset"):
                adapter.workspace(self.root, data, destination, check)
            self.assertEqual(self.workspace_files(), before)
            self.assertFalse(destination.exists())
        asset.write_bytes(raw)
        original = build_cross_review.render_outputs
        def failing(*args, **kwargs):
            yield next(iter(original(*args, **kwargs)))
            raise ValueError("injected failure after the first rendered output")
        for check in (True, False):
            before = self.workspace_files()
            with self.subTest(late_failure=True, check=check), \
                    patch.object(build_cross_review, "render_outputs", side_effect=failing), \
                    self.assertRaisesRegex(ValueError, "injected failure"):
                adapter.workspace(self.root, data, destination, check)
            self.assertEqual(self.workspace_files(), before)
            self.assertFalse(destination.exists())

    def test_public_sample_skips_installed_workbench(self):
        build_cross_review, data = self.workbench_fixture()
        data["edition"] = "compiled-public-example/1"
        before = self.workspace_files()
        with patch.object(build_cross_review, "render_outputs", side_effect=AssertionError("sample must not render workspace")):
            for check in (True, False):
                adapter.workspace(self.root, data, self.root / "portable", check)
        self.assertEqual(self.workspace_files(), before)
        self.assertFalse((self.root / "portable").exists())

    def test_real_corpus_edition_article_paragraph_quote_checked_independently_for_main_and_support(self):
        self.assertEqual(self.version()["state"], "known")
        changes = [("edition", "9999-nonexistent", "source_edition_invalid"),
                   ("edition", "9999-12-31", "source_edition_unverified"),
                   ("article", 999999, "source_position_unverified"),
                   ("paragraph", "unavailable", "source_paragraph_invalid"),
                   ("paragraph", "99999", "source_position_unverified"),
                   ("quotation", "No such clause", "source_quote_mismatch")]
        for which in ("main", "support"):
            for key, value, gap in changes:
                with self.subTest(which=which, field=key, value=value):
                    rows = deepcopy(self.rows)
                    if which == "main":
                        rows[0][key] = value
                    else:
                        rows[0]["supporting"][0][key] = value
                        rows[0]["readingDetail"]["supports"][0]["source"][key] = value
                    version = self.version(rows=rows)
                    self.assertIn(gap, version["gaps"])
                    self.assertEqual(version["state"], "unknown")
                    self.assertIsNone(version["digest"])

    def test_pinned_corpus_missing_or_modified_never_inherits_a_registration_success(self):
        source = self.root/"corpus/social_insurance_law.md"
        source.write_text(source.read_text()+"\nNot a pinned clause\n")
        self.assertIn("source_corpus_invalid", self.version()["gaps"])
        source.unlink()
        self.assertIn("source_corpus_invalid", self.version()["gaps"])

    def test_existing_but_wrong_primary_and_supplement_file_cannot_borrow_valid_roots(self):
        for name in ("CnLaw/Unresolved.lean", "CnLaw/Other.lean"):
            if name.endswith("Other.lean"):
                (self.root/name).write_text("namespace Other\ntheorem main : True := True.intro\nend Other\n")
            for auxiliary in (False, True):
                with self.subTest(file=name, auxiliary=auxiliary):
                    data = deepcopy(self.data)
                    row = data["groups"][0][0]
                    if auxiliary:
                        row["other"] = [dict(id="extra", proof=name, theorems=["Example.main"])]
                        row["aliases"] = ["extra"]
                        row["evidence"]["files"].append(name)
                        row["evidence"]["sources"].append(["scan", "extra"])
                    else:
                        row["proof"] = name
                        row["evidence"]["files"] = [name]
                    row["key"] = review.question_key(row)
                    snapshot = deepcopy(self.snapshot)
                    snapshot["questions"]["main"] = review.evidence_material(row)
                    version = proof.Versions(self.evidence(snapshot)).row(row)
                    self.assertEqual(version["state"], "unknown")
                    prefix = "proof_file_missing:" if "Unresolved" in name else "root_not_owned:"
                    self.assertTrue(any(g.startswith(prefix) for g in version["gaps"]))

    def test_unavailable_blacksoil_corpus_is_partial_not_falsely_verified(self):
        rows = deepcopy(self.rows)
        rows[0].update(law="cn_07_021", edition="2022-06-24", article=20)
        target = self.root/"CnLawNational/N/Ecology/S021.lean"
        target.parent.mkdir(parents=True)
        shutil.copyfile(review.ROOT/"CnLawNational/N/Ecology/S021.lean", target)
        version = self.version(rows=rows)
        self.assertIn("source_corpus_unavailable:cn_07_021", version["gaps"])
        self.assertEqual(version["coverage"], dict(graph="verified", files="verified", sources="unverified"))
        self.assertIsNone(version["digest"])


if __name__ == "__main__":
    unittest.main()
