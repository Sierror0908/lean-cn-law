"""Offline reconstruction of the fixed NPC catalogue and its effective-date join."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from npc_catalog import DEPARTMENTS, REPEAL_NOTE, effective_dates, records, validate
from statute_catalog import CATALOG, dated_report, load_catalog


class NpcCatalogueDatesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = load_catalog(CATALOG)
        cls.dates = {row["title"]: row["effective"] for row in cls.rows}
        # Replay the numbered PDF layout from the checked-in records offline.
        lines = ["现行有效法律目录（310件）", "截至2026年3月12日", REPEAL_NOTE]
        for group, count in DEPARTMENTS.items():
            lines.append(f"{group}（{count}件）")
            for row in cls.rows:
                if row["department"] == group:
                    prefix = "" if group == "宪法" else row["serial"] + "."
                    lines.append(prefix + row["title"] + row["history"] + row["related"])
        cls.pdf_text = "\n".join(lines)

    def test_complete_table_reconstructs_the_snapshot(self):
        rebuilt = records(self.pdf_text, self.dates)
        self.assertEqual(len(rebuilt), 310)
        self.assertEqual([dict(row, serial=str(row["serial"])) for row in rebuilt], self.rows)

    def test_missing_or_unmatched_title_does_not_become_an_unknown_date(self):
        dates = self.dates.copy()
        title = "中华人民共和国国旗法"
        day = dates.pop(title)
        with self.assertRaisesRegex(ValueError, title):
            records(self.pdf_text, dates)
        dates[title + "（误）"] = day
        with self.assertRaisesRegex(ValueError, title):
            records(self.pdf_text, dates)

    def test_snapshot_requires_canonical_calendar_dates(self):
        for value in (None, "", "2026-02-29", "2024-2-9", "20240209", "2024-W06-5"):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "中华人民共和国宪法"):
                validate([dict(self.rows[0], effective=value), *self.rows[1:]])

    def test_dated_table_reports_the_title_for_an_impossible_day(self):
        html = ('<div id="xilan_cont"><p>2026年3月12日</p><table><tr>'
                '<td>1</td><td>示例法</td><td>2024.1.1</td><td>2024.2.29</td></tr></table></div>')
        self.assertEqual(effective_dates(html), {"示例法": "2024-02-29"})
        with self.assertRaisesRegex(ValueError, "示例法"):
            effective_dates(html.replace("2024.2.29", "2025.2.29"))

    def test_unknown_mirror_date_still_needs_review(self):
        law = self.rows[0]
        mirror = dict(title=law["title"], path="宪法", effective="", state="text")
        self.assertEqual(dated_report([law], [mirror])["counts"], {"date_unknown": 1})


if __name__ == "__main__":
    unittest.main()
