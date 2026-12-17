"""Verify published batches, current question eligibility, and page output."""
from contextlib import redirect_stderr
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_cross_review as cross
import build_review as review
from cross_review import merge


class CrossReviewBuildTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.demo = self.root / cross.BATCH_ROOT / "demo-labor"
        shutil.copytree(review.ROOT / cross.BATCH_ROOT / "demo-labor", self.demo)
        self.batches = self.demo.parent
        self.replay = self.demo / "replay.json"
        self.questions = self.demo / "questions.jsonl"
        self.prompts = self.demo / "prompts.json"
        rows = [json.loads(line) for line in self.questions.read_bytes().splitlines()]
        groups = [[] for _ in review.GROUP_NAMES]
        for row in rows:
            group = review.GROUP_NAMES.index(row.pop("group"))
            del row["choices"], row["question_url"]
            groups[group].append(row)
        self.data = {"groups": groups}

    def test_demo_has_divergence_consensus_and_missing_evidence(self):
        self.assertNotIn(b"\r", self.questions.read_bytes())
        self.assertNotIn(b"\r", self.replay.read_bytes())
        batch, = cross.collect_batches(self.root, self.data)["batches"]
        replay = batch["replay"]
        self.assertTrue(batch["demo"])
        self.assertEqual(batch["sha256"], sha256(self.replay.read_bytes()).hexdigest())
        first = batch["questions"][0]["id"]
        self.assertEqual(first, "54190c21107c")
        self.assertCountEqual([row["assessment"] for row in replay["annotations"] if row["id"] == first],
                              ["yes", "yes", "depends"])
        results, _ = merge(self.questions.read_bytes(), cross.jsonl_bytes(replay["annotations"]),
                           replay["participants"], replay["round"])
        self.assertEqual([row["assessment"] for row in results], ["unknown", "yes", "unknown"])

    def test_order_and_current_packet_match(self):
        shutil.copytree(self.demo, self.batches / "labor")
        payload = cross.collect_batches(self.root, self.data)
        self.assertEqual([(batch["id"], batch["demo"]) for batch in payload["batches"]],
                         [("labor", False), ("demo-labor", True)])
        self.data["groups"][0][0]["title"] += " changed"
        self.assertEqual(cross.collect_batches(self.root, self.data),
                         {"portable": False, "batches": [], "stale": ["labor", "demo-labor"]})
        self.data["groups"][0].clear()
        self.assertEqual(cross.collect_batches(self.root, self.data)["stale"], ["labor", "demo-labor"])

    def test_prompts_are_optional_and_leave_the_replay_unchanged(self):
        batch, = cross.collect_batches(self.root, self.data)["batches"]
        keys = [question["key"] for question in batch["questions"]]
        self.assertEqual(set(batch["prompts"]), set(keys))
        self.assertIn("补签期限", batch["prompts"][keys[1]])
        self.assertIn("第82条", batch["questions"][1]["headline"])
        self.prompts.unlink()
        without_prompts, = cross.collect_batches(self.root, self.data)["batches"]
        self.assertEqual(without_prompts, {key: value for key, value in batch.items() if key != "prompts"})

    def rewrite_first_question_key(self, new_key):
        questions = [json.loads(line) for line in self.questions.read_bytes().splitlines()]
        replay = json.loads(self.replay.read_bytes())
        first = questions[0]
        first["key"] = new_key
        for annotation in replay["annotations"]:
            if annotation["id"] == first["id"]:
                annotation["key"] = new_key
        questions_bytes = cross.jsonl_bytes(questions)
        annotations_bytes = cross.jsonl_bytes(replay["annotations"])
        results, _ = merge(questions_bytes, annotations_bytes, replay["participants"], replay["round"])
        replay["sha256"] = {
            "questions": sha256(questions_bytes).hexdigest(),
            "annotations": sha256(annotations_bytes).hexdigest(),
            "results": sha256(cross.jsonl_bytes(results)).hexdigest(),
        }
        self.questions.write_bytes(questions_bytes)
        self.replay.write_bytes(cross.jsonl_bytes([replay]))
        return questions

    def test_prompts_reject_stale_and_ambiguous_material_keys(self):
        prompts = self.prompts.read_bytes()
        former = json.loads(self.questions.read_bytes().splitlines()[0])["key"]
        revised = "f" * 24
        questions = self.rewrite_first_question_key(revised)
        self.data["groups"][0][0]["key"] = revised
        with self.assertRaisesRegex(ValueError, "prompts.json: unknown or stale question key"):
            cross.collect_batches(self.root, self.data)
        self.prompts.write_bytes(prompts.replace(former.encode(), revised.encode()))
        batch, = cross.collect_batches(self.root, self.data)["batches"]
        self.assertIn(revised, batch["prompts"])
        shared_key = questions[1]["key"]
        self.rewrite_first_question_key(shared_key)
        self.prompts.write_bytes(cross.jsonl_bytes([{shared_key: "这个问题适用哪些条件？"}]))
        with self.assertRaisesRegex(ValueError, "prompts.json: ambiguous question key"):
            cross.read_batch(self.demo)

    def test_invalid_prompts_fail_with_a_file_specific_error(self):
        key = json.loads(self.questions.read_bytes().splitlines()[0])["key"]
        for payload, message in (
            (b"\n \n", "Expecting value"),
            (b"{}", "expected a non-empty object"),
            (b"[]", "expected a non-empty object"),
            (b"\xff", "utf-8"),
            (b"\xef\xbb\xbf{}", "no BOM"),
            (b"{\r\n}", "LF line endings"),
            (b" " * (cross.PROMPTS_LIMIT + 1), "exceeds"),
            (b"[" * 2_000 + b"]" * 2_000, "(?:recursion|expected a non-empty object)"),
            (f'{{"{key}":"one","{key}":"two"}}'.encode(), "duplicate JSON field"),
            (f'{{"{key}":"\\udc00"}}'.encode(), "single-line prompt"),
            (f'{{"{key}":"\\u0000"}}'.encode(), "single-line prompt"),
        ):
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, "prompts.json: .*" + message):
                self.prompts.write_bytes(payload)
                cross.collect_batches(self.root, self.data)
        for value in (None, False, [], {"x": "y"}, "", "   ", " padded ", "two\nlines", "x" * (cross.PROMPT_LENGTH + 1)):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "prompts.json: .*single-line prompt"):
                self.prompts.write_bytes(cross.jsonl_bytes([{key: value}]))
                cross.read_batch(self.demo)
        self.prompts.unlink()
        self.prompts.mkdir()
        with self.assertRaisesRegex(ValueError, r"demo-labor.*prompts\.json"):
            cross.collect_batches(self.root, self.data)

    def test_invalid_metadata_and_replay_are_rejected(self):
        original = self.replay.read_bytes()
        for field, value, message in (
            ("schema", "unexpected", "schema"),
            ("round", True, "round"),
            ("round", 2, "wrong round"),
            ("participants", ["model-a", 5], "roster"),
            ("participants", ["model-a", "model-a"], "unique"),
            ("annotations", {}, "annotations"),
        ):
            with self.subTest(field=field, value=value):
                replay = json.loads(original)
                replay[field] = value
                self.replay.write_bytes(cross.jsonl_bytes([replay]))
                with self.assertRaisesRegex(ValueError, "demo-labor.*" + message):
                    cross.collect_batches(self.root, self.data)
        for field, message in (("id", "stale question"), ("key", "stale question"),
                               ("reason", "results SHA-256 mismatch")):
            with self.subTest(annotation_field=field):
                replay = json.loads(original)
                replay["annotations"][0][field] = "changed"
                self.replay.write_bytes(cross.jsonl_bytes([replay]))
                with self.assertRaisesRegex(ValueError, "demo-labor.*" + message):
                    cross.collect_batches(self.root, self.data)
        self.replay.write_bytes(original.replace(b'{"annotations":', b'{"round":1,"annotations":', 1))
        with self.assertRaisesRegex(ValueError, "duplicate JSON field"):
            cross.collect_batches(self.root, self.data)

    def test_links_to_original_annotation_bytes_are_self_reported(self):
        replay = json.loads(self.replay.read_bytes())
        replay["sha256"]["annotations"] = "0" * 64
        self.replay.write_bytes(cross.jsonl_bytes([replay]))
        self.assertEqual(len(cross.collect_batches(self.root, self.data)["batches"]), 1)
        self.questions.write_bytes(self.questions.read_bytes().replace(b"\n", b"\r\n"))
        with self.assertRaisesRegex(ValueError, "questions SHA-256 mismatch"):
            cross.collect_batches(self.root, self.data)
        replay["sha256"]["questions"] = sha256(self.questions.read_bytes()).hexdigest()
        self.replay.write_bytes(cross.jsonl_bytes([replay]))
        with self.assertRaisesRegex(ValueError, "LF line endings"):
            cross.collect_batches(self.root, self.data)

    def test_invalid_slug_and_oversize_batch_are_rejected(self):
        invalid = self.batches / "bad_slug"
        self.demo.rename(invalid)
        with self.assertRaisesRegex(ValueError, "invalid cross-review batch slug"):
            cross.collect_batches(self.root, self.data)
        invalid.rename(self.demo)
        with patch.object(cross, "BATCH_LIMIT", 4), self.assertRaisesRegex(ValueError, "exceed"):
            cross.collect_batches(self.root, self.data)

    def build_pages(self, **kwargs):
        with (
            patch("build_defect_ledger.build_ledger", return_value={"items": []}),
            patch("practice_portal.read_verdicts", return_value={}),
            patch.object(review, "collect", return_value=dict(self.data)),
            patch.object(review, "render", return_value=""),
        ):
            review.build(self.root, **kwargs)

    def test_assets_and_snapshot_in_normal_check_and_portable_builds(self):
        assets = self.root / "site/assets"
        assets.mkdir(parents=True)
        (assets / cross.STYLESHEET).write_text(".sample {}", encoding="utf-8")
        (assets / cross.SCRIPTS[0]).write_text('const probe = "</ScRiPt>";', encoding="utf-8")
        for index, script in enumerate(cross.SCRIPTS[1:], 1):
            (assets / script).write_text(f"void probe_{index};", encoding="utf-8")
        probe = "</script><p>"
        replay = json.loads(self.replay.read_bytes())
        replay["python"] = probe
        self.replay.write_bytes(cross.jsonl_bytes([replay]))
        question_key = json.loads(self.questions.read_bytes().splitlines()[0])["key"]
        prompt_probe = "</script>这份题面导读可安全读取？"
        self.prompts.write_bytes(cross.jsonl_bytes([{question_key: prompt_probe}]))
        index = self.root / "site/cross-review-index.json"
        self.build_pages(check=True)
        self.assertFalse(index.exists())
        with patch.object(cross, "INDEX_LIMIT", 4), self.assertRaisesRegex(ValueError, "index exceeds"):
            self.build_pages(check=True)
        self.build_pages()
        expected = json.loads(index.read_bytes())
        destination = self.root / "portable"
        source = "owner/lean-cn-law@" + "A" * 40
        self.build_pages(destination=destination, cross_source=source)
        self.assertFalse((destination / index.name).exists())
        with self.assertRaisesRegex(ValueError, "requires --portable"):
            self.build_pages(check=True, cross_source=source)
        for prefix, lang, links in (("", "zh-CN", ""), ("en/", "en", "../")):
            relative = prefix + "cross-review.html"
            for portable, directory in ((False, self.root / "site"), (True, destination)):
                page = (directory / relative).read_text(encoding="utf-8")
                self.assertIn(f'<html lang="{lang}">', page)
                self.assertIn('<div id="cross-review"></div>', page)
                self.assertNotIn(probe, page)
                self.assertNotIn(prompt_probe, page)
                payload = re.search(r'id="cross-data">(.*?)</script>', page).group(1)
                self.assertEqual(json.loads(payload), (
                    dict(expected, portable=True, source=source.lower()) if portable else expected))
                self.assertEqual(json.loads(payload)["batches"][0]["prompts"], {question_key: prompt_probe})
                if portable:
                    self.assertIn(r'const probe = "<\/ScRiPt>";', page)
                    scripts = [page.index("const probe")] + [
                        page.index(f"void probe_{index};") for index in range(1, len(cross.SCRIPTS))
                    ]
                    self.assertNotIn("assets/", page)
                else:
                    self.assertIn(f'{links}assets/{cross.STYLESHEET}', page)
                    scripts = [page.index(f'{links}assets/{script}') for script in cross.SCRIPTS]
                self.assertEqual(scripts, sorted(scripts))
        self.data["groups"][0].clear()
        for check in (True, False):
            warning = StringIO()
            with redirect_stderr(warning):
                self.build_pages(check=check)
            self.assertIn("stale cross-review batches: demo-labor", warning.getvalue())
        self.assertEqual(json.loads(index.read_bytes())["stale"], ["demo-labor"])

    def test_override_source_is_a_github_repo_and_sha(self):
        source = "owner/.github@" + "a" * 40
        self.assertEqual(cross.github_source(source), source)
        for source in ("https://github.com/owner/repo@" + "a" * 40, "owner/repo@main",
                       "owner/repo@" + "g" * 40, "owner/..@" + "a" * 40,
                       "owner/a/b@" + "a" * 40, "ow--ner/repo@" + "a" * 40):
            with self.subTest(source=source), self.assertRaisesRegex(ValueError, "40-digit"):
                cross.github_source(source)


if __name__ == "__main__":
    unittest.main()
