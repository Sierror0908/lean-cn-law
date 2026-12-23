#!/usr/bin/env python3
"""Unit and integration tests for eliminating secondary merge-conflict hotspots:

1. Hotspot A: auto-synced `<!-- topic-notes:start/end -->` blocks in `docs/{,en/}README.md`.
2. Hotspot B: sharded `corpus/manifest.d/*.json` manifests, deterministic Lean module name
   derivation (zero `MODULE_NAMES` edits), `build_skeleton.py --only` / `--exclude-global` /
   `--check-topic`, Class A protection on global skeleton outputs, and `corpus/manifest.json`
   anti-append guard.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import build_skeleton  # noqa: E402
import corpus_manifest  # noqa: E402
import generated_hotspots  # noqa: E402
import sync_registry  # noqa: E402


def _git(root: Path, *args: str) -> str:
    return subprocess.check_output(
        [
            "git",
            "-c",
            "core.autocrlf=false",
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.invalid",
            "-c",
            "commit.gpgsign=false",
            *args,
        ],
        cwd=root,
        text=True,
    ).strip()


def _write_lf(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")


class DocsReadmeTopicNotesHotspotTests(unittest.TestCase):
    def test_topic_notes_block_renders_deterministically_and_syncs_docs_readme(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_lf(root / "docs/topics/economic/zeta.md", "# Zeta\n")
            _write_lf(root / "docs/topics/economic/alpha.md", "# Alpha\n")
            _write_lf(root / "docs/topics/criminal/beta.md", "# Beta\n")
            _write_lf(root / "docs/en/topics/economic/alpha.md", "# Alpha\n")
            _write_lf(
                root / "docs/README.md",
                "# Docs\n\nManual intro.\n\n<!-- topic-notes:start -->\nold\n<!-- topic-notes:end -->\n",
            )
            _write_lf(
                root / "docs/en/README.md",
                "# Docs EN\n\nManual intro.\n\n<!-- topic-notes:start -->\nold\n<!-- topic-notes:end -->\n",
            )

            zh_rendered = sync_registry.render_docs_readme(root, lang="zh")
            en_rendered = sync_registry.render_docs_readme(root, lang="en")
            self.assertIn(
                "- **经济法专题**（`docs/topics/economic/`）：[`alpha.md`](topics/economic/alpha.md)、[`zeta.md`](topics/economic/zeta.md)",
                zh_rendered,
            )
            self.assertIn(
                "- **刑法专题**（`docs/topics/criminal/`）：[`beta.md`](topics/criminal/beta.md)",
                zh_rendered,
            )
            self.assertLess(zh_rendered.index("经济法专题"), zh_rendered.index("刑法专题"))
            self.assertIn(
                "- **Economic Law** (`docs/en/topics/economic/`): [`alpha.md`](topics/economic/alpha.md)",
                en_rendered,
            )

            # Idempotence
            _write_lf(root / "docs/README.md", zh_rendered)
            self.assertEqual(sync_registry.render_docs_readme(root, lang="zh"), zh_rendered)

    def test_class_b_marker_isolation_for_docs_readme(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _git(root, "init", "-q")
            base_zh = (
                "# 文档导航\n\n导语一。\n\n"
                "<!-- topic-notes:start -->\n- **刑法专题**（`docs/topics/criminal/`）：[`a.md`](topics/criminal/a.md)\n<!-- topic-notes:end -->\n"
            )
            _write_lf(root / "docs/README.md", base_zh)
            _git(root, "add", "--", "docs/README.md")
            _git(root, "commit", "-qm", "base")
            base_sha = _git(root, "rev-parse", "HEAD")

            # Prose edit OUTSIDE marker block is allowed.
            _write_lf(root / "docs/README.md", base_zh.replace("导语一。", "导语二。"))
            self.assertEqual(
                generated_hotspots.check_generated_hotspot_isolation(root, base_sha, ["docs/README.md"]),
                [],
            )

            # Edit INSIDE topic-notes marker block is rejected on ordinary topic PRs.
            _write_lf(root / "docs/README.md", base_zh.replace("a.md", "b.md"))
            errs = generated_hotspots.check_generated_hotspot_isolation(root, base_sha, ["docs/README.md"])
            self.assertEqual(len(errs), 1)
            self.assertIn("<!-- topic-notes:start -->", errs[0])

            # Same edit IS allowed when scripts/sync_registry.py is modified.
            self.assertEqual(
                generated_hotspots.check_generated_hotspot_isolation(
                    root, base_sha, ["docs/README.md", "scripts/sync_registry.py"]
                ),
                [],
            )


class CorpusManifestShardingTests(unittest.TestCase):
    def test_missing_directory_is_distinct_from_dangling_link(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.assertEqual(corpus_manifest.iter_manifest_shards(root), [])
            directory = root / "corpus/manifest.d"
            directory.parent.mkdir()
            try:
                directory.symlink_to("missing", target_is_directory=True)
            except OSError as exc:
                self.skipTest(f"Cannot create symlinks on this host: {exc}")
            with self.assertRaisesRegex(ValueError, "Links"):
                corpus_manifest.iter_manifest_shards(root)

    def test_cleanup_stays_with_selected_statutes_when_switching_to_single_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            generated = Path(tmp).resolve()
            stale = generated / "Administrative/CustomProbe/Part001.lean"
            other = generated / "CompanyLaw/Part001.lean"
            for path in (stale, other):
                _write_lf(path, "-- Generated by scripts/build_skeleton.py; edit the source corpus.\n")
            output = generated / "Administrative/CustomProbe.lean"
            build_skeleton.sync_generated_outputs(generated, {output: "new\n"}, False, sharded_modules=set())
            self.assertTrue(other.is_file())
            build_skeleton.sync_generated_outputs(generated, {output: "new\n"}, False,
                                                  sharded_modules={"CustomProbe"})
            self.assertFalse(stale.exists())
            self.assertTrue(other.is_file())

    def test_custom_module_name_used_in_generated_batch_owner(self):
        import norm_batch
        from types import SimpleNamespace

        p = SimpleNamespace(corpus="review_probe", article=1, suffix=0, path=[])
        index = SimpleNamespace(meta={p.corpus: {"id": p.corpus, "module_name": "CustomProbe"}})
        self.assertIn("Generated.CustomProbe.sec_1", norm_batch.owner_loc(p, index))

    def test_cli_refuses_collisions_before_writing_any_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            _write_lf(root / "corpus/manifest.json", '{"corpora":[]}')
            generated = root / "CnLaw/Generated"
            for name in ("CorpusDigests", "NormVerify", "SkeletonProofs"):
                _write_lf(generated / f"{name}.lean", "-- reserved\n")

            def snapshot():
                return {p.relative_to(root): p.read_bytes() for p in root.rglob("*") if p.is_file()}

            for cid, name, options in [
                ("review_probe", "NormVerify", {"module_name": "NormVerify"}),
                ("corpus_digests", "CorpusDigests", {}),
                ("skeleton_proofs", "SkeletonProofs", {"sharded": True}),
            ]:
                entry = self._sample_shard(cid, **options)
                entry.pop("department")
                shard = root / f"corpus/manifest.d/{cid}.json"
                _write_lf(shard, json.dumps(entry))
                before = snapshot()
                for args in ([], ["--only", cid]):
                    with self.subTest(cid=cid, args=args):
                        result = subprocess.run(
                            [sys.executable, "-B", "-c",
                             "import build_skeleton as b, sys; from pathlib import Path; "
                             "b.ROOT = Path(sys.argv[1]); sys.exit(b.main(sys.argv[2:]))", str(root), *args],
                            cwd=ROOT / "scripts", capture_output=True, text=True,
                        )
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn(f"CnLaw/Generated/{name}.lean", result.stderr)
                        self.assertEqual(snapshot(), before)
                shard.unlink()

    def test_generated_names_are_reserved_even_before_any_output_exists(self):
        for cid, options in [
            ("example_law", {"module_name": "CorpusDigests"}),
            ("norm_verify", {"sharded": True}),
            ("example_law", {"department": "Constitutional", "module_name": "NormVerify"}),
            ("skeleton_proofs", {}), ("validity_events", {}), ("dated_reference_data", {}),
            ("edition_history", {}), ("boundary_witnesses", {}),
        ]:
            with self.subTest(cid=cid, options=options), self.assertRaisesRegex(ValueError, "collision"):
                corpus_manifest.build_module_name_map([{"id": cid, **options}])
        self.assertEqual(corpus_manifest.build_module_name_map([{"id": "review_probe"}]),
                         {"review_probe": "ReviewProbe"})

    def test_shard_is_visible_to_source_attestation_and_reference_scan(self):
        import norm_verify_registrations as registrations
        import normverify_fast
        import scan_outdated_references
        from generation import build_norm_verify as generator

        cid = "consumer_protection_law"
        entry = next(c for c in json.loads((ROOT / "corpus/manifest.json").read_text(encoding="utf-8"))["corpora"]
                     if c["id"] == cid)
        source = json.loads((ROOT / "scripts/norm_verify_registrations/cn_03_006.json").read_text(encoding="utf-8"))
        index = "reports/national_300_skeleton_index.json"
        record = next(r for r in json.loads((ROOT / index).read_text(encoding="utf-8"))["statutes"]
                      if r["law_id"] == source["law"])
        source.update(sha256=record["sha256"], effective=entry["effective_date"])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            _write_lf(root / index, json.dumps({"statutes": [record]}))
            skeleton = "CnLawNational/S/CivilCommercial/S006.lean"
            (root / skeleton).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / skeleton, root / skeleton)
            _write_lf(root / "corpus/manifest.json", '{"corpora":[]}')
            shutil.copyfile(ROOT / entry["local_file"], root / entry["local_file"])
            shard = root / f"corpus/manifest.d/{cid}.json"
            _write_lf(shard, json.dumps(dict(entry, historical_edition_of=None)))
            loaded = corpus_manifest.load_corpus_manifest(root)["corpora"]
            self.assertEqual(loaded, [entry])
            self.assertEqual(normverify_fast._load_manifest_data(root)["corpora"], loaded)
            self.assertEqual(scan_outdated_references.load_manifest(root)[0], loaded)
            self.assertEqual(generator._derive_shard_edition(source["law"], source["complete_text"], root),
                             "2013-10-25")
            articles = registrations.complete_source_articles(source, root)
            self.assertGreater(len(articles), 0)
            self.assertEqual([a.article_no for a in generator._complete_source_articles_inline(source, root)],
                             [a.article_no for a in articles])
            _write_lf(shard, '{"id":"shadow",' + json.dumps(entry)[1:])
            with self.assertRaisesRegex(ValueError, "Duplicate JSON key"):
                registrations.complete_source_articles(source, root)

    def _sample_shard(self, cid: str = "demo_food_law", **overrides: object) -> dict[str, object]:
        body = "第一条 为了保障食品安全，制定本法。\n".encode("utf-8")
        entry: dict[str, object] = {
            "id": cid,
            "department": "Administrative",
            "local_file": f"corpus/{cid}.md",
            "china_law_path": "",
            "title_zh": "中华人民共和国示例法",
            "title_en": "Demo Food Law",
            "norm_level": "nationalLaw",
            "enacted_date": "2020-01-01",
            "effective_date": "2020-07-01",
            "expected_start_article": 1,
            "sha256": hashlib.sha256(body).hexdigest(),
        }
        entry.update(overrides)
        return entry

    def test_snake_to_pascal_and_module_collision_detection(self) -> None:
        self.assertEqual(corpus_manifest.snake_to_pascal("food_safety_law"), "FoodSafetyLaw")
        self.assertEqual(corpus_manifest.snake_to_pascal("cac_cross_border_flows_2024"), "CacCrossBorderFlows2024")
        self.assertEqual(
            corpus_manifest.resolve_module_name({"id": "food_safety_law"}, {}),
            "FoodSafetyLaw",
        )
        self.assertEqual(
            corpus_manifest.resolve_module_name({"id": "food_safety_law", "module_name": "CustomFood"}, {}),
            "CustomFood",
        )
        with self.assertRaisesRegex(ValueError, "collision"):
            corpus_manifest.build_module_name_map(
                [
                    {"id": "foo_bar", "module_name": "SharedMod"},
                    {"id": "baz_qux", "module_name": "SharedMod"},
                ],
                {},
            )

    def test_load_corpus_manifest_merges_shards_and_rejects_bad_shards(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base_entry = self._sample_shard("base_law")
            _write_lf(
                root / "corpus/manifest.json",
                json.dumps({"schema_version": "0.1.0", "corpora": [base_entry], "historical_editions": []}, ensure_ascii=False, indent=2),
            )
            shard_a = self._sample_shard("demo_food_law")
            shard_hist = self._sample_shard(
                "base_law_2015",
                historical_edition_of="base_law",
            )
            _write_lf(root / "corpus/manifest.d/README.md", "# Shards\n")
            _write_lf(root / "corpus/manifest.d/demo_food_law.json", json.dumps(shard_a, ensure_ascii=False, indent=2))
            _write_lf(root / "corpus/manifest.d/base_law_2015.json", json.dumps(shard_hist, ensure_ascii=False, indent=2))

            merged = corpus_manifest.load_corpus_manifest(root)
            self.assertEqual([e["id"] for e in merged["corpora"]], ["base_law", "demo_food_law"])
            self.assertEqual([e["id"] for e in merged["historical_editions"]], ["base_law_2015"])

            # Stem mismatch fails closed.
            _write_lf(root / "corpus/manifest.d/wrong_name.json", json.dumps(self._sample_shard("other_id")))
            with self.assertRaisesRegex(ValueError, "stem"):
                corpus_manifest.load_corpus_manifest(root)
            (root / "corpus/manifest.d/wrong_name.json").unlink()

            # Duplicate corpus ID against manifest.json fails closed.
            _write_lf(root / "corpus/manifest.d/base_law.json", json.dumps(self._sample_shard("base_law", local_file="corpus/base_law_dup.md")))
            with self.assertRaisesRegex(ValueError, "Duplicate corpus id"):
                corpus_manifest.load_corpus_manifest(root)
            (root / "corpus/manifest.d/base_law.json").unlink()

            # Duplicate local_file fails closed.
            _write_lf(root / "corpus/manifest.d/dup_file.json", json.dumps(self._sample_shard("dup_file", local_file="corpus/base_law.md")))
            with self.assertRaisesRegex(ValueError, "Duplicate local_file"):
                corpus_manifest.load_corpus_manifest(root)
            (root / "corpus/manifest.d/dup_file.json").unlink()

    def test_manifest_anti_append_guard_blocks_new_ids_but_allows_existing_checksum_update(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _git(root, "init", "-q")
            base_doc = {"schema_version": "0.1.0", "corpora": [self._sample_shard("existing_law")], "historical_editions": []}
            _write_lf(root / "corpus/manifest.json", json.dumps(base_doc, indent=2))
            _git(root, "add", "--", "corpus/manifest.json")
            _git(root, "commit", "-qm", "base")
            base_sha = _git(root, "rev-parse", "HEAD")

            # Updating an existing entry's checksum in place is allowed.
            updated = json.loads(json.dumps(base_doc))
            updated["corpora"][0]["sha256"] = "b" * 64
            _write_lf(root / "corpus/manifest.json", json.dumps(updated, indent=2))
            self.assertEqual(
                generated_hotspots.check_generated_hotspot_isolation(root, base_sha, ["corpus/manifest.json"]),
                [],
            )

            # Appending a new corpus entry to central corpus/manifest.json is rejected.
            appended = json.loads(json.dumps(base_doc))
            appended["corpora"].append(self._sample_shard("brand_new_law"))
            _write_lf(root / "corpus/manifest.json", json.dumps(appended, indent=2))
            errs = generated_hotspots.check_generated_hotspot_isolation(root, base_sha, ["corpus/manifest.json"])
            self.assertEqual(len(errs), 1)
            self.assertIn("corpus/manifest.d/brand_new_law.json", errs[0])
            errors = generated_hotspots.check_generated_hotspot_isolation(
                root, base_sha, ["corpus/manifest.json", "CnLaw.lean"], allow_hotspots=True)
            self.assertEqual(len(errors), 1)
            self.assertIn("brand_new_law.json", errors[0])

    def test_global_skeleton_outputs_are_class_a_and_covered_by_sync_status_workflow(self) -> None:
        wf = (ROOT / ".github/workflows/sync-status.yml").read_text(encoding="utf-8")
        self.assertIn("python3 scripts/build_skeleton.py\n", wf)
        self.assertIn("python3 scripts/build_skeleton.py --check\n", wf)
        for rel in sorted(build_skeleton.GLOBAL_SKELETON_OUTPUTS):
            if rel.endswith(".lean"):
                self.assertIn(Path(rel).stem, corpus_manifest.RESERVED_MODULES)
            self.assertIn(rel, generated_hotspots.CLASS_A_GENERATED_HOTSPOTS)
            self.assertGreaterEqual(wf.count(rel), 2, f"Expected {rel} in both allowlist and git add in sync-status.yml")
        for rel in ("docs/README.md", "docs/en/README.md"):
            self.assertIn(rel, generated_hotspots.CLASS_B_MARKER_HOTSPOTS)
            self.assertGreaterEqual(wf.count(rel), 2, f"Expected {rel} in both allowlist and git add in sync-status.yml")


if __name__ == "__main__":
    unittest.main()
