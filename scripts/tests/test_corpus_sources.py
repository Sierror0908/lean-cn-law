"""Offline official-source pins must survive a regenerated manifest checksum."""
from __future__ import annotations

from copy import deepcopy
from dataclasses import replace
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from corpus_checksums import read_verified_corpus
from corpus_sources import BODY_MARKER, BODY_SEPARATOR, verify_official_corpus
from court_sources import OfficialSource
from fetch_corpus import CorpusSpec, SPECS, fetch_markdown
import verify


class OfficialCorpusTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        (self.root / "corpus").mkdir()
        self.body = "第一条 固定的测试正文。\n".encode("utf-8")
        source = OfficialSource(
            "https://www.court.gov.cn/fixture", "第一条", "第一条",
            expected_text_sha256=hashlib.sha256(self.body).hexdigest(),
        )
        self.current = CorpusSpec(
            id="example", local_file="example.md", lawrefbook_path="", china_law_path="",
            title_zh="测试文本", title_en="Fixture text", norm_level="nationalLaw",
            enacted_date="2020-01-01", amended_date="2024-01-01", effective_date="2024-02-01",
            expected_start_article=1, document_number="测试文号", official_source=source,
        )
        self.old = replace(
            self.current, id="example_old", local_file="example_old.md",
            amended_date="2020-01-01", effective_date="2020-02-01",
            historical_edition_of="example",
        )
        self.mirror = replace(self.current, id="mirror", local_file="mirror.md", official_source=None)
        self.specs = [self.current, self.old, self.mirror]
        self.manifest = {"corpora": [], "historical_editions": []}
        for spec in self.specs:
            if spec.official_source:
                with patch("fetch_corpus.fetch_official_text", return_value=self.body.decode("utf-8")):
                    raw = fetch_markdown(spec, None)[0].encode("utf-8")
            else:
                raw = b"# Fixture\n\n" + BODY_SEPARATOR + self.body
            (self.root / "corpus" / spec.local_file).write_bytes(raw)
            entry = {
                "id": spec.id, "local_file": f"corpus/{spec.local_file}",
                "source_url": source.url if spec.official_source else "https://example.invalid/mirror",
                "title_zh": spec.title_zh, "title_en": spec.title_en, "norm_level": spec.norm_level,
                "enacted_date": spec.enacted_date, "amended_date": spec.amended_date,
                "effective_date": spec.effective_date, "document_number": spec.document_number,
                "expected_start_article": 1, "parent_law_id": None,
                "sha256": hashlib.sha256(raw).hexdigest(),
            }
            group = "corpora"
            if spec.historical_edition_of:
                entry["historical_edition_of"] = spec.historical_edition_of
                group = "historical_editions"
            self.manifest[group].append(entry)

    def check(self):
        return verify_official_corpus(self.root, self.manifest, self.specs)

    def test_current_and_historical_official_editions_are_checked(self):
        self.assertEqual(self.check(), 2)

    def test_all_registered_official_sources_pass_offline(self):
        manifest = json.loads((ROOT / "corpus/manifest.json").read_text(encoding="utf-8"))
        expected = sum(spec.official_source is not None or spec.pinned_source is not None for spec in SPECS)
        self.assertGreater(expected, 0)
        self.assertEqual(verify_official_corpus(ROOT, manifest), expected)

    def test_rehashed_header_drift_is_rejected_for_current_and_historical_editions(self):
        for group in ("corpora", "historical_editions"):
            entry = self.manifest[group][0]
            path = self.root / entry["local_file"]
            original = path.read_bytes()
            for field in ("title_zh", "source_url", "document_number", "amended_date", "effective_date"):
                with self.subTest(group=group, field=field):
                    changed = original.replace(entry[field].encode("utf-8"), b"changed", 1)
                    self.assertNotEqual(changed, original)
                    self.assertEqual(changed.partition(BODY_SEPARATOR)[2], self.body)
                    path.write_bytes(changed)
                    entry["sha256"] = hashlib.sha256(changed).hexdigest()
                    read_verified_corpus(self.root, entry)
                    with self.assertRaisesRegex(ValueError, f"{entry['id']}: official Markdown header"):
                        self.check()
            path.write_bytes(original)
            entry["sha256"] = hashlib.sha256(original).hexdigest()

    def test_rehashed_body_drift_is_rejected_in_both_manifest_groups(self):
        for group in ("corpora", "historical_editions"):
            with self.subTest(group=group):
                entry = self.manifest[group][0]
                path = self.root / entry["local_file"]
                original = path.read_bytes()
                changed = original.replace("固定".encode(), "改写".encode())
                path.write_bytes(changed)
                entry["sha256"] = hashlib.sha256(changed).hexdigest()
                with self.assertRaisesRegex(ValueError, "pinned official body"):
                    self.check()
                path.write_bytes(original)
                entry["sha256"] = hashlib.sha256(original).hexdigest()

    def test_missing_current_or_historical_record_is_rejected(self):
        for group in ("corpora", "historical_editions"):
            with self.subTest(group=group):
                manifest = deepcopy(self.manifest)
                manifest[group].pop(0)
                with self.assertRaisesRegex(ValueError, "missing registered official edition"):
                    verify_official_corpus(self.root, manifest, self.specs)

    def test_missing_or_invalid_configured_pin_is_rejected(self):
        for pin in (None, "", "0" * 63, "z" * 64):
            with self.subTest(pin=pin):
                source = replace(self.current.official_source, expected_text_sha256=pin)
                specs = [replace(self.current, official_source=source), self.old, self.mirror]
                with self.assertRaisesRegex(ValueError, "requires a valid SHA-256 body pin"):
                    verify_official_corpus(self.root, self.manifest, specs)

    def test_source_version_and_path_metadata_drift_is_rejected(self):
        for key in (
            "source_url", "title_zh", "title_en", "norm_level", "enacted_date",
            "amended_date", "effective_date", "document_number", "expected_start_article",
            "parent_law_id", "local_file", "format",
        ):
            with self.subTest(key=key):
                manifest = deepcopy(self.manifest)
                manifest["corpora"][0][key] = "changed"
                with self.assertRaisesRegex(ValueError, f"registered {key}"):
                    verify_official_corpus(self.root, manifest, self.specs)
        manifest = deepcopy(self.manifest)
        manifest["historical_editions"][0]["historical_edition_of"] = "wrong_instrument"
        with self.assertRaisesRegex(ValueError, "registered historical_edition_of"):
            verify_official_corpus(self.root, manifest, self.specs)

    def test_historical_edition_cannot_be_reclassified_as_current(self):
        self.manifest["corpora"].append(self.manifest["historical_editions"].pop())
        with self.assertRaisesRegex(ValueError, "must be in historical_editions"):
            self.check()

    def test_duplicate_manifest_or_spec_ids_are_rejected(self):
        manifest = deepcopy(self.manifest)
        manifest["historical_editions"].append(deepcopy(manifest["corpora"][0]))
        with self.assertRaisesRegex(ValueError, "Duplicate corpus ID in manifest"):
            verify_official_corpus(self.root, manifest, self.specs)
        with self.assertRaisesRegex(ValueError, "Duplicate corpus IDs in source specifications"):
            verify_official_corpus(self.root, self.manifest, self.specs + [self.current])

    def test_raw_body_bytes_are_not_newline_normalized(self):
        path = self.root / "corpus/example.md"
        path.write_bytes(path.read_bytes().replace(self.body, self.body.replace(b"\n", b"\r\n")))
        with self.assertRaisesRegex(ValueError, "pinned official body"):
            self.check()

    def test_missing_or_ambiguous_separator_is_rejected(self):
        path = self.root / "corpus/example.md"
        for raw in (
            self.body,
            BODY_SEPARATOR + self.body + BODY_SEPARATOR,
            BODY_MARKER + b"\n" + self.body + b"\n" + BODY_SEPARATOR + self.body,
            b"Not a standalone delimiter: " + BODY_SEPARATOR + self.body,
        ):
            with self.subTest(raw=raw):
                path.write_bytes(raw)
                with self.assertRaisesRegex(ValueError, "exactly one official body separator"):
                    self.check()

    def test_invalid_utf8_and_bom_are_rejected(self):
        path = self.root / "corpus/example.md"
        for prefix, message in ((b"\xff", "not valid UTF-8"), (b"\xef\xbb\xbf", "without BOM")):
            with self.subTest(prefix=prefix):
                path.write_bytes(prefix + BODY_SEPARATOR + self.body)
                with self.assertRaisesRegex(ValueError, message):
                    self.check()

    def test_mirror_only_text_is_not_counted_as_independently_pinned(self):
        (self.root / "corpus/mirror.md").write_bytes(b"No independent official body pin.\n")
        self.assertEqual(self.check(), 2)

    def test_verification_entry_point_rejects_rehashed_official_body(self):
        manifest_path = ROOT / "corpus/manifest.json"
        target = ROOT / "corpus/bankruptcy_interp2.md"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        original = target.read_bytes()
        changed = original.replace("均应认定".encode(), "均不认定".encode(), 1)
        self.assertNotEqual(changed, original)
        entry = next(row for row in manifest["corpora"] if row["id"] == "bankruptcy_interp2")
        entry["sha256"] = hashlib.sha256(changed).hexdigest()
        read_bytes, read_text = Path.read_bytes, Path.read_text

        def mock_bytes(path):
            return changed if path == target else read_bytes(path)

        def mock_text(path, *args, **kwargs):
            if path == manifest_path:
                return json.dumps(manifest, ensure_ascii=False)
            return read_text(path, *args, **kwargs)

        with patch.object(Path, "read_bytes", mock_bytes), patch.object(Path, "read_text", mock_text):
            with self.assertRaisesRegex(ValueError, "bankruptcy_interp2: pinned official body"):
                verify.verify_corpus_checksums()


if __name__ == "__main__":
    unittest.main()
