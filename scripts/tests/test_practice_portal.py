"""Practice evidence must never promote or reclassify a review question."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import practice_portal as portal


class PracticePortalTests(unittest.TestCase):
    def test_strict_identity_and_missing(self):
        record = {"id": "audit:key", "slug": "failed"}
        ledger = {"items": [{"id": prefix + ":key", "primary_id": "key"}
                            for prefix in ("audit", "other")]}
        output = portal.summary(ledger, {"key": record}, True)
        self.assertIn("1 / 2", output)
        self.assertIn('practice=failed"><strong>1</strong>', output)
        self.assertIn('practice=missing"><strong>1</strong>', output)
        self.assertIn('practice=insufficient"><strong>0</strong>', output)

    def test_same_short_id_from_another_source_is_not_review_evidence(self):
        ledger = {"items": [{"id": "audit:key", "primary_id": "key"}]}
        records = {"key": {"id": "other:key", "slug": "failed"}}
        self.assertEqual(portal.matched_verdicts(ledger, records), {})
        self.assertIn("0 / 1", portal.summary(ledger, records, False))
        records["key"]["id"] = "audit:key"
        self.assertEqual(portal.matched_verdicts(ledger, records), records)
        self.assertIn("does not establish intent", portal.summary(ledger, records, False))

    def test_review_pages_filter_by_live_ledger_and_keep_pilot_blind(self):
        import build_review

        ledger = {"items": [{"id": "audit:key", "primary_id": "key"},
                            {"id": "audit:valid", "primary_id": "valid"}]}
        records = {"key": {"id": "other:key"}, "valid": {"id": "audit:valid"}}
        with (tempfile.TemporaryDirectory() as tmp,
              patch("build_defect_ledger.build_ledger", return_value=ledger),
              patch.object(build_review, "collect", return_value={
                  "pilot": [], "groups": [[] for _ in build_review.GROUP_NAMES]}),
              patch.object(portal, "read_verdicts", return_value=records)):
            build_review.build(destination=Path(tmp))
            for lang in ("", "en"):
                for page in ("review.html", "pilot.html"):
                    text = (Path(tmp) / lang / page).read_text(encoding="utf-8")
                    payload = json.loads(text.split('id="review-data">')[1].split("</script>")[0])
                    if page == "review.html":
                        self.assertEqual(payload["verdicts"], {"valid": records["valid"]})
                    else:
                        self.assertNotIn("verdicts", payload)

    def test_report_and_invalid_rows(self):
        root = Path(__file__).resolve().parents[2]
        rows = portal.read_verdicts(root)
        self.assertEqual(rows["7656e5a94321"]["slug"], "failed")
        self.assertNotIn("review_bucket", rows["7656e5a94321"])
        first = json.loads((root / portal.REPORT).read_text(encoding="utf-8").splitlines()[0])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / portal.REPORT
            path.parent.mkdir(parents=True)
            for batch in ([first, first], [dict(first, status="confirmed")],
                          [dict(first, public_sources=["javascript:alert(1)"])]):
                path.write_text("\n".join(map(json.dumps, batch)), encoding="utf-8")
                with self.assertRaises(ValueError):
                    portal.read_verdicts(Path(tmp))
