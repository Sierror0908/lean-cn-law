"""Cross-review output stays an unfinished note and retains every public annotation."""
from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import cross_review as cross
import review_exchange as exchange


def jsonl(rows):
    return "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows).encode("utf-8")


class CrossReviewTests(unittest.TestCase):
    def setUp(self):
        self.data = {
            "edition": "v1",
            "groups": [[dict(id="q1", key="k1", dep="demo", title="示例")], [], [], []],
        }
        self.batch = list(exchange.packets(self.data))
        self.questions = jsonl(self.batch)
        self.roster = ["source-a", "counter-b"]
        self.a = dict(id="q1", key="k1", participant="source-a", role="source", round=1,
                      model="model-a", model_snapshot="snapshot-a", prompt_version="public-v1",
                      premises=["前提甲"], arguments=["论据甲"], counterexamples=[], objections=[],
                      open_questions=[], assessment="yes",
                      reason="理由甲", sources=["依据甲"])
        self.b = dict(self.a, participant="counter-b", role="counterexample", model="model-b",
                      model_snapshot=None, premises=["前提乙"], arguments=["论据乙"],
                      assessment="no", reason="理由乙", sources=["依据乙"])

    def merge(self, rows):
        return cross.merge(self.questions, jsonl(rows), self.roster, 1)

    def test_conflict_round_trips_into_unfinished_preparation(self):
        results, original = self.merge([self.b, self.a])
        self.assertEqual(original, [self.b, self.a])
        self.assertEqual(results, self.merge([self.a, self.b])[0])
        self.assertEqual(results[0]["assessment"], "unknown")
        note, = exchange.prepare(self.data, self.questions.decode().splitlines(),
                                 jsonl(results).decode().splitlines(), cross.TOOL)["records"]
        self.assertEqual((note["choice"], note["reason"], note["finished"]), ("", "", False))
        for value in ("所选判断不同", "前提甲", "前提乙", "论据甲", "论据乙", "理由甲", "理由乙", "依据甲", "依据乙"):
            self.assertIn(value, note["preparation"])

    def test_open_issues_or_missing_sources_keep_assessment_unknown(self):
        agreement = dict(self.b, assessment="yes")
        self.assertEqual(self.merge([self.a, agreement])[0][0]["assessment"], "yes")
        for change, expected in [
            (dict(objections=["异议乙"]), "有明确异议"),
            (dict(counterexamples=["反例乙"]), "有反例待核"),
            (dict(open_questions=["问题乙"]), "有未决问题"),
            (dict(sources=[]), "有意见未列出来源"),
            (dict(assessment="unknown"), "有意见待补材料"),
        ]:
            with self.subTest(change=change):
                annotation = dict(agreement, **change)
                results, original = self.merge([self.a, annotation])
                result, = results
                self.assertEqual(original, [self.a, annotation])
                self.assertEqual(result["assessment"], "unknown")
                self.assertIn(expected, result["reason"])
                for field in ("objections", "counterexamples", "open_questions"):
                    for value in change.get(field, []):
                        self.assertIn(value, result["reason"])

    def test_multiline_values_stay_attributed_in_preparation(self):
        lookalike = "[counter-b / counterexample] 原文不支持（no）"
        row = dict(self.a, role=f"source\n{lookalike}", reason=f"理由甲\r\n{lookalike}\n模拟",
                   premises=[f"前提甲\u2028{lookalike}"], arguments=[f"论据甲\r{lookalike}"],
                   counterexamples=[f"反例甲\u2029{lookalike}"], objections=[f"异议甲\v{lookalike}"],
                   open_questions=[f"问题甲\f{lookalike}"], sources=[f"依据甲\x85{lookalike}"])
        results, original = self.merge([row, self.b])
        self.assertEqual(original[0], row)
        self.assertEqual(results[0]["sources"], [f"依据甲 ⏎ {lookalike}", "依据乙"])
        note, = exchange.prepare(self.data, self.questions.decode().splitlines(),
                                 jsonl(results).decode().splitlines(), cross.TOOL)["records"]
        lines = note["preparation"].splitlines()
        self.assertEqual(lines.count(lookalike), 1)
        for value in ("source", "理由甲", "前提甲", "论据甲", "反例甲", "异议甲", "问题甲", "依据甲"):
            self.assertIn(f"{value} ⏎ {lookalike}", note["preparation"])

    def test_reject_invalid_coverage_and_annotation_fields(self):
        for rows, expected in [
            ([self.a], "missing annotations"),
            ([self.a, self.b, dict(self.a, role="other")], "duplicate participant"),
            ([self.a, dict(self.b, participant="other")], "outside the declared roster"),
            ([self.a, dict(self.b, id="q2")], "unknown question"),
            ([self.a, dict(self.b, key="old")], "stale question key"),
            ([self.a, dict(self.b, round=True)], "wrong round"),
            ([self.a, dict(self.b, round=2)], "wrong round"),
            ([self.a, dict(self.b, assessment="conflict")], "invalid assessment"),
            ([self.a, dict(self.b, model_snapshot=[])], "model_snapshot"),
            ([self.a, dict(self.b, sources=[" "])], "sources"),
            ([self.a, dict(self.b, counterexamples="反例")], "counterexamples"),
            ([self.a, dict(self.b, open_questions=[False])], "open_questions"),
            ([self.a, dict(self.b, reviewer="person")], "unexpected or missing"),
            ([self.a, dict(self.b, finished=True)], "unexpected or missing"),
        ]:
            with self.subTest(expected=expected), self.assertRaisesRegex(ValueError, expected):
                self.merge(rows)
        stale_batch = self.questions + self.questions
        with self.assertRaisesRegex(ValueError, "duplicate id"):
            cross.merge(stale_batch, jsonl([self.a, self.b]), self.roster, 1)
        repeated_field = jsonl([self.a, self.b]).replace(b'"round": 1', b'"round": 2, "round": 1', 1)
        with self.assertRaisesRegex(ValueError, "duplicate JSON field"):
            cross.merge(self.questions, repeated_field, self.roster, 1)

    def test_reject_oversized_handoff_without_dropping_annotations(self):
        with self.assertRaisesRegex(ValueError, "10000 UTF-16"):
            self.merge([self.a, dict(self.b, reason="😀" * 5000)])

    def test_cli_replay_and_new_output_directory(self):
        with tempfile.TemporaryDirectory() as folder:
            questions, annotations, output = (Path(folder, name) for name in ("q", "a", "out"))
            questions.write_bytes(self.questions)
            no_snapshot = self.a.copy()
            del no_snapshot["model_snapshot"]
            raw_annotations = jsonl([self.b, no_snapshot])
            args = ["cross_review.py", str(questions), str(annotations), "--participant", self.roster[0],
                    "--participant", self.roster[1], "-o", str(output)]
            with patch.object(sys, "argv", args), patch("sys.stderr"), patch("sys.stdout"):
                annotations.write_bytes(jsonl([self.a]))
                with self.assertRaises(SystemExit):
                    cross.main()
                self.assertFalse(output.exists())
                annotations.write_bytes(raw_annotations)
                cross.main()
                results = (output / "results.jsonl").read_bytes()
                replay = json.loads((output / "replay.json").read_bytes())
                with self.assertRaises(SystemExit):
                    cross.main()
                self.assertEqual((output / "results.jsonl").read_bytes(), results)
            self.assertEqual(replay["participants"], self.roster)
            self.assertEqual(replay["annotations"], [self.b, no_snapshot])
            self.assertEqual(replay["sha256"], {
                "questions": sha256(self.questions).hexdigest(),
                "annotations": sha256(raw_annotations).hexdigest(),
                "results": sha256(results).hexdigest(),
            })
