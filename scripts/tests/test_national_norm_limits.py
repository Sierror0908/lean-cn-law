"""Offline controls for the legacy field limit report."""

import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import national_norm_limits as limits
from parsers import Article, Paragraph


def rule(**changes):
    return dict(
        {
            "law_id": "cn_08_001",
            "article": "140",
            "para": 1,
            "kind": "penalty",
            "who": "甲",
            "what": "行为",
            "cond": [],
            "exc": [],
            "scope": "",
            "amt": "",
            "when": "",
            "quote": "甲有下列行为之一的：",
        },
        **changes,
    )


class LimitTests(unittest.TestCase):
    def setUp(self):
        self.values = list("甲乙丙丁戊己")
        self.items = [f"（{n}）{v}；" for n, v in zip("一二三四五六", self.values)]

    def test_prefix_complete_and_unresolved(self):
        compare = limits.compare_list
        self.assertEqual(compare(self.values, self.items)["status"], "complete")
        self.assertEqual(
            compare(self.values, self.items + ["（七）庚；", "（八）辛。"]),
            {"status": "prefix", "remaining_items": ["庚", "辛"]},
        )
        for tail in (
            "（八）庚。",
            "（七七）庚。",
            "（七） 。",
            "（七）庚",
            "（七）庚\n续。",
            "庚。",
        ):
            self.assertEqual(
                compare(self.values, self.items + [tail]), {"status": "review"}
            )
        for items in (
            [],
            self.items[:-1],
            self.items[::-1],
            ["（一）改；"] + self.items[1:],
        ):
            self.assertEqual(compare(self.values, items), {"status": "review"})

    def test_each_limit_and_both_sides(self):
        paragraph = Paragraph(1, "甲")
        for key, cap in limits.LIMITS.items():
            for delta in (-1, 0, 1):
                text = "甲" * (cap + delta)
                value = [text] if key in ("cond", "exc") else text
                hits = list(limits.signals(rule(**{key: value}), paragraph))
                self.assertEqual(len(hits), int(delta == 0), key)
        for field in ("cond", "exc"):
            for count in (5, 6, 7):
                hits = list(limits.signals(rule(**{field: ["甲"] * count}), paragraph))
                self.assertEqual(len(hits), int(count == 6))

    def test_full_quote_and_list_member_are_separate_signals(self):
        paragraph = Paragraph(1, "甲" * 220)
        n = rule(
            quote=paragraph.text, amt="乙" * 180, cond=["丙" * 180] + self.values[:5]
        )
        hits = list(limits.signals(n, paragraph))
        self.assertEqual(
            [(h["field"], h["unit"]) for h in hits],
            [
                ("cond", "items"),
                ("cond", "characters"),
                ("amt", "characters"),
                ("quote", "characters"),
            ],
        )
        self.assertEqual(hits[1]["item"], 1)
        self.assertEqual(hits[-1]["status"], "whole_paragraph")
        paragraph.text += "。"
        self.assertEqual(list(limits.signals(n, paragraph))[-1]["status"], "review")

    def test_read_multiple_rules_with_escaped_strings(self):
        n = rule(what='甲⟩, ⟨.right, "乙"\\丙', cond=["甲\n乙", "丙"])
        raw = limits.format_norm_expr(n)
        parsed = limits.parse_rules(raw + ", " + raw)
        self.assertEqual(len(parsed), 2)
        self.assertEqual(parsed[1]["what"], n["what"])
        self.assertEqual(parsed[0]["cond"], n["cond"])
        for bad in (
            "",
            raw[:-1],
            raw + ", ",
            raw + "junk",
            raw.replace('[], "甲有', '[1], "甲有'),
        ):
            with self.assertRaises(ValueError):
                limits.parse_rules(bad)

    def test_numeric_link_requires_unique_matching_content(self):
        n = rule(scope="甲地")
        old = {k: v for k, v in n.items() if k != "scope"}
        rows = [("file", 1, rule(kind="definition", cond=["另一条件"])), ("file", 2, n)]
        records = [{"rule": old, "catalog_lines": [19]}]
        self.assertEqual(
            limits.catalog_links(records, rows),
            {("file", 2): {"lines": [19], "includes_scope": False}},
        )
        with self.assertRaises(ValueError):
            limits.catalog_links(records, rows[:1])
        rows.append(("file", 3, rule(scope="乙地")))
        with self.assertRaises(ValueError):
            limits.catalog_links(records, rows)
        records[0]["rule"] = n
        records.append({"rule": rows[2][2], "catalog_lines": [20]})
        self.assertEqual(
            limits.catalog_links(records, rows)[("file", 2)]["lines"], [19]
        )

    def test_catalog_rejects_equal_count_substitution(self):
        penalty = rule()
        numeric = rule(kind="permission", amt="五年")
        unrelated = rule(kind="definition", what="术语定义")
        rows = [("file", 1, penalty), ("file", 2, numeric), ("file", 3, unrelated)]
        for exported in ([penalty, numeric], [unrelated, numeric], [penalty, unrelated]):
            records = [
                {"rule": n, "catalog_lines": [i]} for i, n in enumerate(exported, 1)
            ]
            if unrelated in exported:
                with self.assertRaisesRegex(ValueError, "catalog membership"):
                    limits.catalog_links(records, rows)
            else:
                self.assertEqual(len(limits.catalog_links(records, rows)), 2)

    def test_catalog_quote_whitespace_uses_export_generation(self):
        rows = [
            ("file", 1, rule()),
            ("file", 2, rule(kind="permission", quote="期限为五 年。")),
        ]
        old = {k: v for k, v in rows[0][2].items() if k != "scope"}
        legacy = [{"rule": old, "catalog_lines": [1]}]
        current = [{"rule": n, "catalog_lines": [i]} for _, i, n in rows]
        self.assertEqual(len(limits.catalog_links(legacy, rows)), 1)
        self.assertEqual(len(limits.catalog_links(current, rows)), 2)
        with self.assertRaisesRegex(ValueError, "catalog membership"):
            limits.catalog_links(current[:1], rows)
        with self.assertRaisesRegex(ValueError, "mixed"):
            limits.catalog_links(legacy + current[1:], rows)

    def test_generated_item_round_trip_and_stale_membership(self):
        meta = {
            "module": "CnLawNational.S.Criminal.S001",
            "law_id": "cn_08_001",
            "department_en": "Criminal",
            "serial": 1,
            "title_zh": "测试",
            "effective_date": "2020-01-01",
        }
        n = rule(exc=self.values)
        paragraph = Paragraph(1, n["quote"], self.items + ["（七）庚。"], line_no=2)
        article = Article("demo", 140, "第一百四十条", [paragraph], [], "test.md", 2)
        files, _, _ = limits.render_statute_norms(meta, {"140": article}, [rule(), n])
        with (
            tempfile.TemporaryDirectory() as tmp,
            patch.object(limits, "ROOT", Path(tmp)),
            patch.object(limits.review, "load_law", return_value={(140, 0): article}),
            patch.object(limits.review, "pinned_source_bytes", return_value=b"test"),
        ):
            path, content = next(iter(files.items()))
            target = Path(tmp) / path
            target.parent.mkdir(parents=True)
            target.write_bytes(content.encode())
            grouped, count = limits.read_rules(Path(tmp), {meta["module"]: meta})
            self.assertEqual(count, 1)
            rows = grouped[n["law_id"]]
            (result,) = limits.inspect_law(Path(tmp), meta, {}, rows, {})
            self.assertEqual(result["rank"], 2)
            self.assertEqual(result["signals"][0]["remaining_items"], ["庚"])
            target.write_bytes(content.replace("[i_0]", "[]").encode())
            with self.assertRaisesRegex(ValueError, "round-trip"):
                limits.inspect_law(Path(tmp), meta, {}, rows, {})
            target.write_bytes(
                (
                    content
                    + next(x for x in content.splitlines() if x.startswith("def i_"))
                ).encode()
            )
            with self.assertRaisesRegex(ValueError, "duplicate position"):
                limits.read_rules(Path(tmp), {meta["module"]: meta})

    def test_failure_prints_no_partial_report(self):
        out, err = io.StringIO(), io.StringIO()
        with (
            patch.object(sys, "argv", ["limits", "--mirror", "."]),
            patch.object(limits, "audit", side_effect=ValueError("bad snapshot")),
            contextlib.redirect_stdout(out),
            contextlib.redirect_stderr(err),
        ):
            self.assertEqual(limits.main(), 1)
        self.assertEqual(out.getvalue(), "")
        self.assertIn("bad snapshot", err.getvalue())
