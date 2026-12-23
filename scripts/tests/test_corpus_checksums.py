import hashlib
import json
import re
import stat
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_skeleton
import verify
from corpus_checksums import (
    _RESERVED_DOS_NAMES, _relative_path, article_directory_digest, read_verified_corpus,
)
from extract_definitions import definition_report
from norm_sources import CorpusIndex, Position, Rejection


class CorpusChecksumsTests(unittest.TestCase):
    invalid_paths = (
        "/corpus/test.md", "//share/corpus/test.md", "C:/corpus/test.md",
        "C:corpus/test.md", "C:\\corpus\\test.md", "\\\\share\\corpus\\test.md",
        "../test.md", "corpus/../test.md", "corpus/./test.md", "corpus//test.md",
        "corpus/test.md/", "corpus/test.md:stream", "corpus/CON.md",
        "corpus/nul.md", "corpus/COM1.md", "corpus/LPT9.txt", "corpus/CONIN$.md",
        "corpus/alias./test.md", "corpus/alias /test.md", "corpus/test\x00.md",
    )

    # Representative device-name sample for the path-level guard; the exhaustive 30-name set is
    # pinned separately by test_reserved_device_name_set_matches_the_documented_names, so a future
    # edit cannot silently narrow the accepted filename space.
    reserved_device_paths = tuple(
        f"corpus/{device}{extension}"
        for device in ("CON", "PRN", "AUX", "NUL", "con", "nul", "CoN",
                       "COM1", "COM9", "com2", "LPT1", "LPT9", "CONIN$", "CONOUT$",
                       "COM\u00b9", "COM\u00b2", "COM\u00b3", "LPT\u00b9")
        for extension in ("", ".md", ".tar.gz")
    )

    # Names that merely resemble a device must stay readable, otherwise the guard over-rejects
    # and a legitimate corpus filename becomes unverifiable.
    device_lookalike_paths = (
        "corpus/CONGRESS.md", "corpus/content.md", "corpus/console.md", "corpus/COM0.md",
        "corpus/COM10.md", "corpus/LPT0.md", "corpus/LPT10.md", "corpus/NULLE.md",
        "corpus/auxiliary.md", "corpus/principal.md", "corpus/CONX.md", "corpus/第001条.md",
    )

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        directory = self.root / "corpus" / "demo"
        (directory / "attachments").mkdir(parents=True)
        self.first = directory / "第001条.md"
        self.second = directory / "第二条.md"
        self.attachment = directory / "attachments" / "notice.bin"
        self.first.write_bytes("# 第一条\n甲的记录。\n\n第二条规定应同时适用。\n".encode())
        self.second.write_bytes("# 第二条\n乙的说明。\n".encode())
        self.attachment.write_bytes(b"\xff\xfe\x00")
        # Insert the entries in reverse filename order to exercise canonical sorting.
        pins = {path.relative_to(directory).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
                for path in (self.second, self.first, self.attachment)}
        self.current = {
            "id": "demo", "local_file": "corpus/demo", "format": "per_article_dir",
            "effective_date": "2026-01-01", "files_sha256": pins,
            "sha256": article_directory_digest(pins),
        }
        self.single_file = directory.parent / "single.md"
        self.single_file.write_bytes("第一条 单文件说明。\n".encode())
        self.single = {
            "id": "single", "local_file": "corpus/single.md", "effective_date": "2026-01-01",
            "sha256": hashlib.sha256(self.single_file.read_bytes()).hexdigest(),
        }
        self.old_file = directory.parent / "old.md"
        self.old_file.write_bytes("第一条 旧的说明。\n".encode())
        self.historical = {
            "id": "old", "local_file": "corpus/old.md", "effective_date": "2024-01-01",
            "sha256": hashlib.sha256(self.old_file.read_bytes()).hexdigest(),
        }
        (directory.parent / "edition_events.json").write_text("[]", encoding="utf-8")

    def write_manifest(self):
        manifest = {"corpora": [self.current, self.single], "historical_editions": [self.historical]}
        (self.root / "corpus" / "manifest.json").write_text(
            json.dumps(manifest, ensure_ascii=False), encoding="utf-8"
        )

    def check(self):
        self.write_manifest()
        # The synthetic corpus has no registered official editions.
        with (patch.object(verify, "ROOT", self.root),
              patch("corpus_sources.verify_official_corpus", return_value=0),
              patch("civil_sources.verify_civil_corpus")):
            verify.verify_corpus_checksums()

    def assert_rejected_before_read(self, entry, error_pattern):
        with (patch.object(Path, "read_bytes", side_effect=AssertionError("unexpected corpus read")),
              self.assertRaisesRegex(ValueError, error_pattern)):
            read_verified_corpus(self.root, entry)

    def symlink_or_skip(self, link, target):
        try:
            link.symlink_to(target, target_is_directory=target.is_dir())
        except (NotImplementedError, OSError) as error:
            self.skipTest(f"Cannot create a symlink on this host: {error}")

    def test_rejects_noncanonical_local_file_paths(self):
        for entry in (self.single, self.current):
            for name in self.invalid_paths:
                with self.subTest(format=entry.get("format", "single_md"), name=name):
                    self.assert_rejected_before_read(dict(entry, local_file=name), r"local_file: invalid relative path")

    def test_rejects_noncanonical_directory_pin_paths(self):
        for name in self.invalid_paths:
            with self.subTest(name=name):
                entry = dict(self.current, files_sha256={name: "0" * 64})
                self.assert_rejected_before_read(entry, r"corpus/demo/files_sha256: invalid relative path")

    def test_device_name_guard_matches_the_removed_standard_library_check(self):
        for name in self.reserved_device_paths:
            with self.subTest(name=name):
                self.assertRaisesRegex(
                    ValueError, "local_file: invalid relative path", _relative_path, name, "local_file",
                )
        for name in self.device_lookalike_paths:
            with self.subTest(name=name):
                self.assertEqual(str(_relative_path(name, "local_file")), name)

    def test_reserved_device_name_set_matches_the_documented_names(self):
        expected = frozenset(
            {"CON", "PRN", "AUX", "NUL", "CONIN$", "CONOUT$"}
            | {f"COM{suffix}" for suffix in "123456789\u00b9\u00b2\u00b3"}
            | {f"LPT{suffix}" for suffix in "123456789\u00b9\u00b2\u00b3"}
        )
        self.assertEqual(_RESERVED_DOS_NAMES, expected)

    def test_rejects_linked_entries_and_ancestors(self):
        linked_file = self.root / "linked.md"
        linked_dir = self.root / "linked"
        self.symlink_or_skip(linked_file, self.single_file)
        self.symlink_or_skip(linked_dir, self.first.parent)
        for entry, name, label in (
            (self.single, "linked.md", "linked.md"),
            (self.current, "linked", "linked"),
            (self.single, f"linked/{self.first.name}", "linked"),
        ):
            with self.subTest(name=name):
                self.assert_rejected_before_read(
                    dict(entry, local_file=name), rf"Links and reparse points .*: {re.escape(label)}$",
                )

    def test_rejects_linked_members_even_if_not_pinned(self):
        for target in (self.single_file, self.attachment.parent):
            with self.subTest(target=target.name):
                link = self.first.parent / f"link-{target.name}"
                self.symlink_or_skip(link, target)
                try:
                    self.assert_rejected_before_read(
                        self.current, rf"Links and reparse points .*: corpus/demo/{re.escape(link.name)}$",
                    )
                finally:
                    if sys.platform == "win32" and target.is_dir():
                        link.rmdir()
                    else:
                        link.unlink()

    def test_rejects_directory_reparse_points_at_entry_ancestor_and_member(self):
        lstat = Path.lstat
        iterdir = Path.iterdir
        for entry, point, label in (
            (self.current, self.first.parent, "corpus/demo"),
            (self.single, self.single_file.parent, "corpus"),
            (self.current, self.attachment.parent, "corpus/demo/attachments"),
        ):
            with self.subTest(label=label):
                def reparse_stat(path):
                    info = lstat(path)
                    if path == point:
                        return SimpleNamespace(
                            st_mode=info.st_mode, st_file_attributes=stat.FILE_ATTRIBUTE_REPARSE_POINT,
                        )
                    return info

                def reject_traversal(path):
                    self.assertNotEqual(path, point)
                    return iterdir(path)

                with (patch.object(Path, "lstat", reparse_stat),
                      patch.object(Path, "iterdir", reject_traversal)):
                    self.assert_rejected_before_read(entry, rf"Links and reparse points .*: {label}$")

    def test_generators_reject_unsafe_paths_before_parsing(self):
        manifest_path = self.root / "corpus" / "manifest.json"
        unsafe = dict(self.single, local_file="C:/unavailable.md", norm_level="nationalLaw")
        for corpus_group, sources in (("corpora", {"corpora": [unsafe]}),
                                      ("historical", {"corpora": [], "historical_editions": [unsafe]})):
            with self.subTest(group=corpus_group):
                manifest_path.write_text(json.dumps(sources), encoding="utf-8")
                with (patch.object(build_skeleton, "ROOT", self.root),
                      patch.object(sys, "argv", ["build_skeleton.py", "--check"]),
                      patch.object(build_skeleton, "parse_single_markdown",
                                   side_effect=AssertionError("unexpected corpus parse")),
                      self.assertRaisesRegex(ValueError, r"local_file: invalid relative path")):
                    build_skeleton.main()
        manifest_path.write_text(json.dumps({"corpora": [unsafe]}), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, r"local_file: invalid relative path"):
            definition_report(self.root)

    def test_valid_directory_and_legacy_markdown(self):
        self.check()

    def test_reports_changed_file_even_when_parsed_text_is_identical(self):
        self.second.write_bytes(self.second.read_bytes().replace(b"\n", b"\r\n"))
        with self.assertRaisesRegex(RuntimeError, r"Checksum mismatch for corpus/demo/第二条\.md"):
            self.check()

    def test_reports_deleted_file(self):
        self.first.unlink()
        with self.assertRaisesRegex(RuntimeError, r"Missing corpus file: corpus/demo/第001条\.md"):
            self.check()

    def test_reports_added_article(self):
        (self.first.parent / "第三条.md").write_bytes("第三条 丙。\n".encode())
        with self.assertRaisesRegex(RuntimeError, r"Unexpected corpus file: corpus/demo/第三条\.md"):
            self.check()

    def test_reports_unregistered_readme_and_nested_attachment(self):
        (self.first.parent / "README.md").write_bytes(b"Supplementary information.\n")
        (self.attachment.parent / "extra.bin").write_bytes(b"more data")
        with self.assertRaises(RuntimeError) as error:
            self.check()
        self.assertEqual(str(error.exception).splitlines(), [
            "Unexpected corpus file: corpus/demo/README.md",
            "Unexpected corpus file: corpus/demo/attachments/extra.bin",
        ])

    def test_reports_changed_registered_attachment(self):
        self.attachment.write_bytes(b"changed")
        with self.assertRaisesRegex(RuntimeError, r"Checksum mismatch for corpus/demo/attachments/notice\.bin"):
            self.check()

    def test_rejects_directory_without_member_pins(self):
        del self.current["files_sha256"]
        with self.assertRaisesRegex(RuntimeError, r"corpus/demo: per_article_dir requires.*files_sha256"):
            self.check()

    def test_rejects_unrelated_edition_pin(self):
        self.current["sha256"] = "0" * 64
        with self.assertRaisesRegex(RuntimeError, r"Checksum mismatch for corpus/demo:"):
            self.check()

    def test_legacy_markdown_uses_whole_file_digest(self):
        for path in (self.single_file, self.old_file):
            with self.subTest(path=path.name):
                original = path.read_bytes()
                try:
                    path.write_bytes(original + b"\n")
                    with self.assertRaisesRegex(RuntimeError, f"Checksum mismatch for corpus/{re.escape(path.name)}:"):
                        self.check()
                finally:
                    path.write_bytes(original)

    def test_directory_fingerprint_is_sorted_compact_utf8_json(self):
        digest = hashlib.sha256(('{"第一条.md":"' + "1" * 64
                                 + '","第二条.md":"' + "2" * 64 + '"}').encode()).hexdigest()
        self.assertEqual(article_directory_digest({"第二条.md": "2" * 64, "第一条.md": "1" * 64}), digest)

    def test_norm_quote_checks_use_the_matching_article_file(self):
        self.write_manifest()
        index = CorpusIndex(self.root)
        position = Position("demo", self.current["sha256"], 2, 0, (1,))
        self.assertEqual(index.articles[("demo", 2, 0)].source_file, "corpus/demo/第二条.md")
        self.assertNotIn("corpus/demo/attachments/notice.bin", index.raw)
        index.check_quote(position, "乙的说明。", 20260101)
        reference = Position("demo", self.current["sha256"], 1, 0, (2,))
        index.check_quote(reference, "第二条规定应同时适用。", 20260101)
        with self.assertRaisesRegex(Rejection, "quote_mismatch"):
            index.check_quote(position, "甲的记录。", 20260101)

    def test_multiple_article_headings_in_one_file_are_rejected_after_pin_check(self):
        pins = self.current["files_sha256"]
        for heading in ("第二条", "# 第二条", "#第二条"):
            with self.subTest(heading=heading):
                data = f"第一条 甲的记录。\n{heading} 乙的说明。\n".encode()
                self.first.write_bytes(data)
                pins[self.first.name] = hashlib.sha256(data).hexdigest()
                self.current["sha256"] = article_directory_digest(pins)
                self.write_manifest()
                with self.assertRaisesRegex(ValueError, r"corpus/demo/第001条\.md:2: expected one article"):
                    CorpusIndex(self.root)

    def test_article_member_filter_matches_china_law_article_paths_and_hashes_non_articles(self):
        from parsers import china_law_article_paths

        def make_entry(folder_name: str, files: dict[str, bytes]) -> tuple[Path, dict]:
            folder = self.root / folder_name
            folder.mkdir(parents=True, exist_ok=True)
            pins: dict[str, str] = {}
            for name, content in files.items():
                p = folder / name
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(content)
                pins[name] = hashlib.sha256(content).hexdigest()
            return folder, {
                "local_file": folder_name,
                "format": "per_article_dir",
                "files_sha256": pins,
                "sha256": article_directory_digest(pins),
            }

        # Valid single-article directories: ordinary and inserted article
        for fname in ("第一条.md", "第一条之一.md"):
            with self.subTest(valid=fname):
                folder, entry = make_entry(f"valid_{fname[:-3]}", {fname: "第一条 正文。\n".encode("utf-8")})
                verified = read_verified_corpus(self.root, entry)
                expected = {p.relative_to(self.root).as_posix() for p in china_law_article_paths(folder)}
                self.assertEqual(set(verified.keys()), expected)
                self.assertEqual(len(verified), 1)

        # Non-article-only directories (including `附条.md` lacking leading `第` and `手册.md`) MUST fail closed
        for fname in ("附条.md", "手册.md"):
            with self.subTest(invalid=fname):
                folder, entry = make_entry(f"invalid_{fname[:-3]}", {fname: b"test\n"})
                self.assertEqual(china_law_article_paths(folder), [])
                with self.assertRaisesRegex(ValueError, "No article Markdown files"):
                    read_verified_corpus(self.root, entry)

        # Mixed directory (`第一条.md` + `附条.md`): returns ONLY parser-selected article, yet still verifies `附条.md` digest
        folder, entry = make_entry(
            "mixed_articles",
            {"第一条.md": "第一条 正文。\n".encode("utf-8"), "附条.md": b"supplementary\n"},
        )
        verified = read_verified_corpus(self.root, entry)
        expected = {p.relative_to(self.root).as_posix() for p in china_law_article_paths(folder)}
        self.assertEqual(set(verified.keys()), expected)
        self.assertEqual(set(verified.keys()), {"mixed_articles/第一条.md"})

        # Tampering the unselected `附条.md` without updating digest MUST still raise Checksum mismatch
        (folder / "附条.md").write_bytes(b"tampered\n")
        with self.assertRaisesRegex(ValueError, r"Checksum mismatch for mixed_articles/附条\.md"):
            read_verified_corpus(self.root, entry)


if __name__ == "__main__":
    unittest.main()
