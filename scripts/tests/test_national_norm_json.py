"""Ambiguous JSON must not erase conditions before national Norm validation."""

from contextlib import redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import MagicMock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import compile_national_norms as compiler
import national_norm_extract as extractor
from norm_sources import Rejection
from parsers import Article, Paragraph


def encoded(value):
    return json.dumps(value, ensure_ascii=False)


def duplicate_exception(row, key='"exc"'):
    return '{' + key + ':["已提交"],' + encoded(row)[1:]


class NationalNormJsonTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.quote = "甲应在十日内提交材料，但已提交的除外。"
        self.article = Article("demo", 1, "第一条", [Paragraph(1, self.quote)],
                               [], "demo.md", 1)
        self.row = dict(law_id="demo", article="1", para=1, kind="duty", who="甲",
                        what="提交材料", cond=[], exc=[], when="十日内", amt="", scope="",
                        quote=self.quote)
        self.meta = dict(law_id="demo", mirror_path="demo.md", title_zh="合成示例",
                         serial=1, department="行政法", department_en="Administrative",
                         module="CnLawNational.S.Administrative.S001")
        self.live = SimpleNamespace(mirror_path="demo.md", articles={1: self.article})
        (self.root / "reports").mkdir()
        (self.root / "reports/national_300_skeleton_index.json").write_text(encoded(dict(
            statutes=[self.meta], totals=dict(live_statutes=1, articles_and_bodies=1, paragraphs=1))),
            encoding="utf-8")
        self.config = dict(base_url="https://example.invalid", api_key="synthetic-test-only",
                           model="synthetic-test")

    def http_response(self, content):
        response = MagicMock()
        response.__enter__.return_value.read.return_value = encoded({
            "choices": [{"finish_reason": "stop", "message": {"content": content}}]
        }).encode()
        return response

    def test_content_rejects_nested_duplicate_and_escaped_names(self):
        row = encoded(self.row)
        for content in (
            '{"norms":[' + duplicate_exception(self.row) + ']}',
            '{"norms":[' + duplicate_exception(self.row, r'"\u0065xc"') + ']}',
            '{"norms":[],"norms":[' + row + ']}',
            '{"norms":[' + row + '],"metadata":{"source":1,"source":1}}',
        ):
            for wrapped in (content, '```json\n' + content + '\n```'):
                with self.subTest(content=wrapped):
                    with self.assertRaises(Rejection) as raised:
                        extractor.extract_json_object(wrapped)
                    self.assertEqual(raised.exception.code, "duplicate_key")

    def test_independent_objects_can_repeat_field_names(self):
        other = dict(self.row, who="乙", exc=["已提交"])
        content = encoded({"norms": [self.row, other]})
        self.assertEqual(extractor.extract_json_object(content), {"norms": [self.row, other]})
        self.assertEqual(extractor.extract_json_object("not JSON"), {})

    def test_http_envelope_retries_before_accepting_unambiguous_content(self):
        content = encoded({"norms": [dict(self.row, exc=["已提交"])]})
        bad = self.http_response(content)
        bad.__enter__.return_value.read.return_value = (
            '{"choices":[{"finish_reason":"length","finish_reason":"stop",'
            '"message":{"content":' + encoded(content) + '}}]}'
        ).encode()
        with patch.object(extractor.urllib.request, "urlopen",
                          side_effect=[bad, self.http_response(content)]) as request, \
                patch.object(extractor.time, "sleep"):
            result, _ = extractor.call_llm("deepseek", self.config, "synthetic", max_retries=2)
        self.assertEqual(request.call_count, 2)
        self.assertEqual(result["norms"][0]["exc"], ["已提交"])

    def test_batch_and_repair_do_not_checkpoint_ambiguous_responses(self):
        bad = '{"norms":[' + duplicate_exception(self.row) + ']}'
        for repair in (False, True):
            with self.subTest(repair=repair), tempfile.TemporaryDirectory(dir=self.root) as out:
                contents = ([encoded({"norms": []})] if repair else []) + [bad] * 4
                argv = ["extract", "--mirror", str(self.root), "--out-dir", out,
                        "--deepseek-workers", "1"] + ([] if repair else ["--skip-repair"])
                output = io.StringIO()
                with patch.object(extractor, "ROOT", self.root), \
                        patch.object(extractor, "load_live_300_complete", return_value=[self.live]), \
                        patch.object(extractor, "load_keys", return_value={"deepseek": self.config}), \
                        patch.object(extractor.urllib.request, "urlopen",
                                     side_effect=[self.http_response(c) for c in contents]) as request, \
                        patch.object(extractor.time, "sleep"), patch.object(sys, "argv", argv), \
                        redirect_stdout(output):
                    self.assertEqual(extractor.main(), 0)
                self.assertEqual(request.call_count, len(contents))
                self.assertEqual((Path(out) / "verified_norms.jsonl").read_text(), "")
                if repair:
                    self.assertIn("err=1", output.getvalue())
                    self.assertFalse((Path(out) / "repair.jsonl").exists())
                else:
                    saved = json.loads((Path(out) / "batches.jsonl").read_text())
                    self.assertEqual(saved["status"], "error")
                    self.assertIn("duplicate_key", saved["error"])

    def test_compiler_rejects_only_ambiguous_lines_and_preserves_good_rules(self):
        good = dict(self.row, exc=["已提交"])
        other = dict(good, who="乙")
        source = self.root / "input.jsonl"
        invalid_key = '{"\\ud800":0,' + encoded(self.row)[1:]
        source.write_text("\n".join([encoded(good), duplicate_exception(self.row),
            duplicate_exception(self.row, r'"\u0065xc"'), invalid_key, encoded(other)]) + "\n",
            encoding="utf-8")
        with patch.object(compiler, "ROOT", self.root), \
                patch.object(compiler, "load_live_300_complete", return_value=[self.live]), \
                patch.object(sys, "argv", ["compile", "--input", str(source),
                                           "--mirror", str(self.root)]), redirect_stdout(io.StringIO()):
            self.assertEqual(compiler.main(), 0)
        totals = json.loads((self.root / "reports/national_300_norm_coverage.json").read_text())["totals"]
        self.assertEqual(totals["rejected_at_compile"], {"duplicate_key": 2, "invalid_unicode": 1})
        self.assertEqual(totals["norms_compiled"], 2)
        lean = (self.root / "CnLawNational/N/Administrative/S001.lean").read_text()
        self.assertIn(compiler.format_norm_expr(good), lean)
        self.assertIn(compiler.format_norm_expr(other), lean)
        self.assertNotIn(compiler.format_norm_expr(self.row), lean)

    def test_checkpoint_reader_skips_ambiguous_batch_and_repair_records(self):
        for id_key in ("batch_id", "repair_id"):
            with self.subTest(id_key=id_key):
                path = self.root / (id_key + ".jsonl")
                job = {id_key: "job", "law_id": "demo", "title_zh": "合成示例",
                       "articles": [self.article]}
                sources = {"demo": ("pinned", "demo.md", "digest", "digest", "2000-01-01")}
                extractor.current_checkpoints(path, [job], id_key, sources)
                clean, _ = extractor.validate_norm(self.row, "demo", {"1": self.article})
                record = {id_key: "job", "law_id": "demo", "status": "ok",
                          "request_sha256": job["request_sha256"], "accepted": [clean]}
                bad = encoded(record).replace(encoded(clean), duplicate_exception(clean))
                path.write_text(bad + "\n", encoding="utf-8")
                with redirect_stdout(io.StringIO()) as output:
                    self.assertEqual(extractor.current_checkpoints(path, [job], id_key, sources), {})
                self.assertIn("ignored 1", output.getvalue())
                # A later broken line cannot erase a previously verified job.
                path.write_text(encoded(record) + "\n" + bad + "\n", encoding="utf-8")
                with redirect_stdout(io.StringIO()):
                    self.assertEqual(extractor.current_checkpoints(path, [job], id_key, sources), {"job": record})

    def test_pre_strict_validation_cache_is_not_reused(self):
        path = self.root / "legacy.jsonl"
        sources = {"demo": ("pinned", "demo.md", "digest", "digest", "2000-01-01")}
        for id_key in ("batch_id", "repair_id"):
            with self.subTest(id_key=id_key):
                job = {id_key: "job", "law_id": "demo", "title_zh": "合成示例",
                       "articles": [self.article]}
                legacy_payload = [extractor.SCHEMA, extractor.PROMPT_VERSION, extractor.SYSTEM_PROMPT,
                                  id_key, sources["demo"], "demo", "合成示例",
                                  [("1", 1, self.quote, [])]]
                legacy_digest = hashlib.sha256(encoded(legacy_payload).encode()).hexdigest()
                clean, _ = extractor.validate_norm(self.row, "demo", {"1": self.article})
                record = {id_key: "job", "law_id": "demo", "status": "ok",
                          "request_sha256": legacy_digest, "accepted": [clean]}
                path.write_text(encoded(record) + "\n", encoding="utf-8")
                with redirect_stdout(io.StringIO()) as output:
                    self.assertEqual(extractor.current_checkpoints(path, [job], id_key, sources), {})
                self.assertIn("ignored 1", output.getvalue())


if __name__ == "__main__":
    unittest.main()
