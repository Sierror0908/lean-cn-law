"""Invalid Unicode must reject one Norm without losing its valid neighbours."""

from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import sys
import threading
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import compile_national_norms as compiler
import national_norm_extract as extractor
import test_national_norm_dedup as fixtures
from test_national_norm_dedup import A, B, QUOTE, read_rows, write_rows


class NationalNormUnicodeTests(unittest.TestCase):
    def setUp(self):
        self.fixture = fixtures.NationalNormDedup()
        self.fixture.setUp()
        self.addCleanup(self.fixture.doCleanups)
        self.root = self.fixture.root

    def bad_rows(self):
        for value in ("\ud800", "\udfff"):
            for field in ("who", "what", "when", "amt", "scope", "quote", "kind"):
                yield field, dict(A, **{field: value})
            for field in ("cond", "exc"):
                yield field, dict(A, **{field: value})
                # A late invalid member must reject the rule, not be truncated.
                yield field, dict(A, **{field: ["有效"] * 8 + [value]})

    def run_extractor(self, out, replies, *, repair=False):
        argv = ["extract", "--mirror", str(self.root), "--out-dir", str(out),
                "--deepseek-workers", "1"]
        if not repair:
            argv.append("--skip-repair")
        worker_errors = []
        output = io.StringIO()
        with (
            patch.object(extractor, "ROOT", self.root),
            patch.object(extractor, "load_live_300_complete", return_value=self.fixture.live),
            patch.object(extractor, "load_keys", return_value={"deepseek": {}}),
            patch.object(extractor, "call_llm", side_effect=replies) as call,
            patch.object(sys, "argv", argv),
            patch.object(threading, "excepthook", side_effect=lambda args:
                         worker_errors.append(type(args.exc_value).__name__)),
            redirect_stdout(output),
        ):
            self.assertEqual(extractor.main(), 0)
        self.assertEqual(worker_errors, [])
        return call.call_count, output.getvalue()

    def compile_rows(self, rows):
        source = self.root / "unicode.jsonl"
        # Escaped surrogate input is valid UTF-8 JSON text; the decoded value is not.
        write_rows(source, rows)
        argv = ["compile", "--mirror", str(self.root), "--input", str(source), "--no-lean"]
        with (
            patch.object(compiler, "ROOT", self.root),
            patch.object(compiler, "load_live_300_complete", return_value=self.fixture.live),
            patch.object(sys, "argv", argv),
            redirect_stdout(io.StringIO()),
        ):
            self.assertEqual(compiler.main(), 0)
        report = self.fixture.reports / "national_300_norm_coverage.json"
        catalog = self.root / "results/national_300_norms/numeric_penalty_catalog.jsonl"
        return json.loads(report.read_text(encoding="utf-8"))["totals"], read_rows(catalog)

    def test_all_rule_text_and_list_members_reject_surrogates(self):
        for field, row in self.bad_rows():
            with self.subTest(field=field, value=repr(row[field])):
                clean, error = extractor.validate_norm(row, "demo", self.fixture.art_map)
                self.assertIsNone(clean)
                self.assertEqual(error, f"invalid_unicode:{field}")
                error.encode("utf-8")

    def test_first_pass_keeps_valid_neighbours_and_records_rejections(self):
        bad = [row for _, row in self.bad_rows()]
        out = self.root / "first"
        calls, _ = self.run_extractor(out, [({"norms": [A, *bad, B]}, "offline")])
        self.assertEqual(calls, 1)
        self.fixture.assert_rules(read_rows(out / "verified_norms.jsonl"), [A, B])
        record, = read_rows(out / "batches.jsonl")
        self.assertEqual(record["rejected_reasons"], {"invalid_unicode": len(bad)})
        self.assertEqual(record["rejected_count"], len(bad))
        calls, _ = self.run_extractor(out, [])
        self.assertEqual(calls, 0)
        self.fixture.assert_rules(read_rows(out / "verified_norms.jsonl"), [A, B])

    def test_repair_keeps_valid_neighbours_and_records_rejections(self):
        bad = [row for _, row in self.bad_rows()]
        out = self.root / "repair"
        calls, _ = self.run_extractor(out, [({"norms": []}, "first"),
                                          ({"norms": [A, *bad, B]}, "repair")], repair=True)
        self.assertEqual(calls, 2)
        self.fixture.assert_rules(read_rows(out / "verified_norms.jsonl"), [A, B])
        record, = read_rows(out / "repair.jsonl")
        self.assertEqual(record["rejected_reasons"], {"invalid_unicode": len(bad)})
        self.assertEqual(record["rejected_count"], len(bad))

    def test_compiler_counts_bad_rows_and_writes_valid_neighbours(self):
        bad = [row for _, row in self.bad_rows()]
        totals, catalog = self.compile_rows([A, *bad, B])
        self.assertEqual(totals["rejected_at_compile"], {"invalid_unicode": len(bad)})
        self.assertEqual(totals["norms_compiled"], 2)
        self.fixture.assert_rules(catalog, [A, B])

    def test_supplementary_characters_survive_literal_and_escaped_json(self):
        text = "𠀀🚀"
        self.fixture.art_map["1"].paragraphs[0].text = QUOTE + text
        row = dict(A, who="甲" + text, what="通知" + text, quote=QUOTE + text,
                   when="三日内" + text, amt=text, scope=text, cond=[text], exc=[text])
        for ascii_only in (False, True):
            with self.subTest(ascii_only=ascii_only):
                # json.loads combines a valid escaped surrogate pair into one scalar.
                decoded = json.loads(json.dumps(row, ensure_ascii=ascii_only))
                clean, error = extractor.validate_norm(decoded, "demo", self.fixture.art_map)
                self.assertIsNone(error)
                self.assertEqual({key: clean[key] for key in row}, row)
                self.assertEqual(extractor.validate_norm(clean, "demo", self.fixture.art_map), (clean, None))
        out = self.root / "supplementary"
        self.run_extractor(out, [({"norms": [row]}, "offline")])
        self.fixture.assert_rules(read_rows(out / "verified_norms.jsonl"), [row])
        totals, catalog = self.compile_rows([row])
        self.assertEqual(totals["rejected_at_compile"], {})
        self.assertEqual(totals["norms_compiled"], 1)
        self.fixture.assert_rules(catalog, [row])

    def test_bad_cached_norm_is_revalidated_and_reextracted(self):
        for repair in (False, True):
            with self.subTest(repair=repair):
                out = self.root / f"cached-{repair}"
                replies = [({"norms": [A, B]}, "offline")]
                if repair:
                    replies.insert(0, ({"norms": []}, "first"))
                self.run_extractor(out, replies, repair=repair)
                checkpoint = out / ("repair.jsonl" if repair else "batches.jsonl")
                record, = read_rows(checkpoint)
                record["accepted"][0]["what"] = "\ud800"
                write_rows(checkpoint, [record])
                calls, logs = self.run_extractor(out, [({"norms": [A, B]}, "fresh")], repair=repair)
                self.assertEqual(calls, 1)
                self.assertIn("ignored 1 stale or unverifiable checkpoints", logs)
                self.fixture.assert_rules(read_rows(out / "verified_norms.jsonl"), [A, B])

    def test_cached_metadata_must_also_be_safe_to_write_unchanged(self):
        for n, extra in enumerate(({"model": "\ud800"}, {"prompt": "\udfff"},
                                   {"extra": {"value": "\ud800"}}, {"\ud800": "value"})):
            for repair in (False, True):
                with self.subTest(extra=repr(extra), repair=repair):
                    out = self.root / f"metadata-{n}-{repair}"
                    replies = [({"norms": [A, B]}, "offline")]
                    if repair:
                        replies.insert(0, ({"norms": []}, "first"))
                    self.run_extractor(out, replies, repair=repair)
                    checkpoint = out / ("repair.jsonl" if repair else "batches.jsonl")
                    record, = read_rows(checkpoint)
                    record["accepted"][0].update(extra)
                    write_rows(checkpoint, [record])
                    calls, logs = self.run_extractor(out, [({"norms": [A, B]}, "fresh")], repair=repair)
                    self.assertEqual(calls, 1)
                    self.assertIn("ignored 1 stale or unverifiable checkpoints", logs)
                    self.fixture.assert_rules(read_rows(out / "verified_norms.jsonl"), [A, B])

    def test_valid_cached_metadata_is_preserved_without_a_new_request(self):
        out = self.root / "valid-metadata"
        self.run_extractor(out, [({"norms": [A, B]}, "offline")])
        checkpoint = out / "batches.jsonl"
        record, = read_rows(checkpoint)
        record["accepted"][0]["metadata"] = {"备注🚀": "𠀀"}
        write_rows(checkpoint, [record])
        calls, _ = self.run_extractor(out, [])
        self.assertEqual(calls, 0)
        self.assertEqual(read_rows(out / "verified_norms.jsonl"), record["accepted"])


if __name__ == "__main__":
    unittest.main()
