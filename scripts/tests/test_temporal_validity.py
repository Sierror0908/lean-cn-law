"""Generator tests use existing reviewed data, never a second list of laws/dates."""
from pathlib import Path
import json
import hashlib
import copy
from datetime import date, timedelta
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from corpus_manifest import load_corpus_manifest
from generation.temporal_validity import render_validity_events, exact_commencement_date
from parsers import (
    PINNED_SPANS,
    UNNUMBERED_PARSERS,
    extract_refs_for_corpus,
    parse_china_law_dir,
    parse_single_markdown,
)


def _parse_edition(row):
    path = ROOT / row["local_file"]
    corpus_format = row.get("format", "single_md")
    if corpus_format == "per_article_dir":
        return parse_china_law_dir(row["id"], path, rel_root=ROOT)
    if corpus_format in UNNUMBERED_PARSERS:
        return UNNUMBERED_PARSERS[corpus_format](row["id"], path, row["local_file"])
    if corpus_format in ("single_md", "enumerated_md"):
        return parse_single_markdown(
            row["id"],
            path,
            row["local_file"],
            enumerated=corpus_format == "enumerated_md",
        )
    raise ValueError(f"Unsupported corpus format for {row['id']}: {corpus_format}")


def _shard_is_present_in_actual(row, actual):
    cid_lit = json.dumps(row["id"], ensure_ascii=False)
    if f".corpus {cid_lit}" in actual or f".provision {cid_lit}" in actual:
        return True
    edition = row.get("amended_date") or row.get("enacted_date")
    if edition:
        identity_lit = json.dumps(row.get("historical_edition_of", row["id"]), ensure_ascii=False)
        edition_lit = json.dumps(edition, ensure_ascii=False)
        if f"⟨{identity_lit}, {edition_lit}⟩" in actual:
            return True
    return False


class TemporalValidityGeneratorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        base_manifest = json.loads((ROOT / "corpus/manifest.json").read_text(encoding="utf-8"))
        cls.base_ids = {
            r["id"] for r in base_manifest["corpora"] + base_manifest.get("historical_editions", [])
        }
        manifest = load_corpus_manifest(ROOT)
        cls.editions = manifest["corpora"] + manifest.get("historical_editions", [])
        registered_authorities = {
            repeal["authority_id"]
            for row in cls.editions
            for repeal in row.get("repealed_paragraphs", [])
            if repeal.get("authority_evidence")
        }
        needed = {r["id"] for r in cls.editions if r.get("commencement_provisions")}
        needed |= registered_authorities
        needed |= {r["id"] for r in cls.editions if r.get("repealed_paragraphs")}
        cls.parsed = {
            r["id"]: _parse_edition(r)
            for r in cls.editions
            if r["id"] in needed or r.get("format", "single_md") == "single_md"
        }
        cls.refs = [
            r
            for r in extract_refs_for_corpus(
                {cid: {a.article_no: a for a in arts} for cid, arts in cls.parsed.items()}
            )
            if not r.is_external and r.resolved
        ]
        cls.digests = {
            r["id"]: (
                r["sha256"]
                if r["id"] in PINNED_SPANS
                else hashlib.sha256((ROOT / r["local_file"]).read_bytes()).hexdigest()
            )
            for r in cls.editions
            if r["id"] in registered_authorities
        }

    def _assert_generation_reproducible(self, actual, *, editions=None, base_ids=None):
        editions = self.editions if editions is None else editions
        base_ids = self.base_ids if base_ids is None else base_ids
        rendered_unified = render_validity_events(ROOT, editions, self.parsed, self.refs, self.digests)
        self.assertEqual(
            rendered_unified,
            render_validity_events(ROOT, editions, self.parsed, self.refs, self.digests),
        )
        if actual == rendered_unified:
            return
        synced_editions = [
            row
            for row in editions
            if row["id"] in base_ids or _shard_is_present_in_actual(row, actual)
        ]
        if len(synced_editions) < len(editions):
            rendered_synced = render_validity_events(
                ROOT, synced_editions, self.parsed, self.refs, self.digests
            )
            self.assertEqual(rendered_synced, actual)
            return
        self.assertEqual(rendered_unified, actual)

    def test_registered_generation_is_reproducible(self):
        actual = (ROOT / "CnLaw/Generated/ValidityEvents.lean").read_text(encoding="utf-8")
        self._assert_generation_reproducible(actual)

    def test_reproducibility_supports_synced_and_pending_manifest_shards(self):
        rendered_unified = render_validity_events(
            ROOT, self.editions, self.parsed, self.refs, self.digests
        )
        # Synced state (e.g. post-merge bot/sync-status): exact match against unified manifest.
        self._assert_generation_reproducible(rendered_unified)

        # Current corpus/manifest.d pending-sync state (when shards exist outside manifest.json).
        if len(self.base_ids) < len(self.editions):
            base_only_editions = [r for r in self.editions if r["id"] in self.base_ids]
            rendered_base_only = render_validity_events(
                ROOT, base_only_editions, self.parsed, self.refs, self.digests
            )
            self._assert_generation_reproducible(rendered_base_only)

        # Mixed k-synced + m-pending shard state: one shard synced, one pending.
        simulated_base_ids = set(self.base_ids) - {"annual_leave_regulation", "company_law"}
        mixed_editions = [r for r in self.editions if r["id"] != "company_law"]
        rendered_mixed = render_validity_events(
            ROOT, mixed_editions, self.parsed, self.refs, self.digests
        )
        self._assert_generation_reproducible(rendered_mixed, base_ids=simulated_base_ids)

    def test_reproducibility_rejects_tampering_and_missing_base_entry(self):
        rendered_unified = render_validity_events(
            ROOT, self.editions, self.parsed, self.refs, self.digests
        )
        # Negative control 1: 1-byte mutation in synced state must fail closed.
        mutated_synced = rendered_unified.replace("本条例自2008年1月1日起施行。", "本条例自2008年1月2日起施行。", 1)
        self.assertNotEqual(mutated_synced, rendered_unified)
        with self.assertRaises(AssertionError):
            self._assert_generation_reproducible(mutated_synced)

        # Negative control 2: 1-byte mutation in pending-shard state must fail closed.
        simulated_base_ids = set(self.base_ids) - {"company_law"}
        pending_editions = [r for r in self.editions if r["id"] != "company_law"]
        rendered_pending = render_validity_events(
            ROOT, pending_editions, self.parsed, self.refs, self.digests
        )
        mutated_pending = rendered_pending.replace("本条例自2008年1月1日起施行。", "本条例自2008年1月2日起施行。", 1)
        self.assertNotEqual(mutated_pending, rendered_pending)
        with self.assertRaises(AssertionError):
            self._assert_generation_reproducible(mutated_pending, base_ids=simulated_base_ids)

        # Negative control 3: deleting a base entry must fail closed (both synced and pending-shard).
        without_base_editions = [r for r in self.editions if r["id"] != "annual_leave_regulation"]
        rendered_without_base = render_validity_events(
            ROOT, without_base_editions, self.parsed, self.refs, self.digests
        )
        with self.assertRaises(AssertionError):
            self._assert_generation_reproducible(rendered_without_base)
        with self.assertRaises(AssertionError):
            self._assert_generation_reproducible(
                rendered_without_base, base_ids=simulated_base_ids
            )

        # Negative control 4: mutating a synced shard entry must fail closed.
        simulated_two_shard_base_ids = set(self.base_ids) - {"annual_leave_regulation", "company_law"}
        mutated_synced_shard = rendered_pending.replace(
            "本条例自2008年1月1日起施行。", "本条例自2008年1月2日起施行。", 1
        )
        with self.assertRaises(AssertionError):
            self._assert_generation_reproducible(
                mutated_synced_shard, base_ids=simulated_two_shard_base_ids
            )

    def test_unregistered_exact_commencement_is_found_without_model_quote(self):
        rendered = render_validity_events(ROOT, self.editions, self.parsed, self.refs, self.digests)
        row = next(r for r in self.editions if r["id"] == "annual_leave_regulation")
        self.assertFalse(row.get("commencement_provisions"))
        self.assertIn("review_annual_leave_regulation_2007_12_14_10_1", rendered)
        self.assertIn("本条例自2008年1月1日起施行。", rendered)
        self.assertIn("exact clause and version commencement metadata disagree", rendered)
        # Ordinary deadlines, other instruments and compound clauses are not
        # automatically classified by a date or a substring.
        for text in ("当事人应当自2026年7月1日起十日内申请。",
                     "该法自2026年7月1日起施行。",
                     "本法自2026年7月1日起施行。原规定同时废止。"):
            self.assertIsNone(exact_commencement_date(text), text)
        self.assertEqual(exact_commencement_date("本法自2026年7月1日起施行。"), "2026-07-01")

    def test_independent_date_and_blob_evidence_reject_mutations(self):
        for field in ("edition", "quotation", "mirror_blob", "article"):
            with self.subTest(field=field), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                shutil.copytree(ROOT / "corpus/catalog", root / "corpus/catalog")
                (root / "reports").mkdir()
                shutil.copy2(ROOT / "reports/national_300_skeleton_index.json", root / "reports/national_300_skeleton_index.json")
                p = root / "corpus/catalog/sources.json"
                data = json.loads(p.read_text(encoding="utf-8"))
                anchor = data["commencement_provisions"][0]
                if field == "edition":
                    index = json.loads((root / "reports/national_300_skeleton_index.json").read_text(encoding="utf-8"))
                    anchor[field] = next(r["effective_date"] for r in index["statutes"] if r["law_id"] == anchor["law_id"])
                elif field == "quotation":
                    anchor[field] += "?"
                elif field == "mirror_blob":
                    anchor[field] = "0" * 40
                else:
                    anchor[field] -= 1
                p.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
                with self.assertRaises(ValueError):
                    render_validity_events(root, self.editions, self.parsed, self.refs, self.digests, source_root=ROOT)

    def test_simultaneous_repeal_cannot_be_shifted(self):
        editions = copy.deepcopy(self.editions)
        rows = [r for law in editions for r in law.get("repealed_paragraphs", [])
                if r.get("authority_evidence", {}).get("timing") == "simultaneous_commencement"]
        self.assertTrue(rows)
        for row in rows:
            old = row["effective_date"]
            row["effective_date"] = (date.fromisoformat(old) + timedelta(days=1)).isoformat()
            with self.assertRaisesRegex(ValueError, "Simultaneous repeal"):
                render_validity_events(ROOT, editions, self.parsed, self.refs, self.digests)
            row["effective_date"] = old
            timing = row["authority_evidence"].pop("timing")
            with self.assertRaisesRegex(ValueError, "Simultaneous repeal"):
                render_validity_events(ROOT, editions, self.parsed, self.refs, self.digests)
            row["authority_evidence"]["timing"] = timing

    def test_partial_repeal_requires_exact_target_and_reason(self):
        for field in ("paragraph", "end_reason"):
            with self.subTest(field=field):
                editions = copy.deepcopy(self.editions)
                row = next(r for law in editions for r in law.get("repealed_paragraphs", []) if r.get("authority_evidence"))
                if field == "paragraph":
                    row["paragraph"] += 1
                    row["path"] = [row["paragraph"]]
                else:
                    row["end_reason"] = "expired"
                with self.assertRaisesRegex(ValueError, "Unverified partial repeal authority/target"):
                    render_validity_events(ROOT, editions, self.parsed, self.refs, self.digests)

    def test_catalog_date_conflict_cannot_silently_become_commencement(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copytree(ROOT / "corpus/catalog", root / "corpus/catalog")
            (root / "reports").mkdir()
            p = root / "reports/national_300_skeleton_index.json"
            data = json.loads((ROOT / "reports/national_300_skeleton_index.json").read_text(encoding="utf-8"))
            anchor = json.loads((root / "corpus/catalog/sources.json").read_text(encoding="utf-8"))["commencement_provisions"][0]
            next(r for r in data["statutes"] if r["law_id"] == anchor["law_id"])["effective_date"] = anchor["edition"]
            p.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Unresolved national date/source claim"):
                render_validity_events(root, self.editions, self.parsed, self.refs, self.digests, source_root=ROOT)


if __name__ == "__main__":
    unittest.main()
