"""Explicit real Chromium regression for local review receipts and page modes.

Run with REVIEW_CHROMIUM=/path/to/chrome python3 scripts/tests/review_progress_e2e.py -v.
Synthetic question/version data; real production rendering, browser, files and storage.
REVIEW_JS may select the pinned pre-fix script for the same counterexamples.
No Lean build, external requests, personal profile, or automatic test-runner changes.
"""
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from threading import Thread
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import build_review as review
import build_review_proof as proof_builder
import review_exchange as exchange

DONE = "cnlaw.review.done"
PROOF_DONE = "cnlaw.review.proof-done/1"
OLD_DRAFTS = "cnlaw.review.unverified/2"
SCHEMA = "review-proof/2"


def browser_executable():
    if importlib.util.find_spec("playwright"):
        for name in (os.environ.get("REVIEW_CHROMIUM", ""), "google-chrome", "chromium", "chrome"):
            path = shutil.which(name)
            if path and subprocess.run([path, "--version"], capture_output=True, timeout=10).returncode == 0:
                return path
    return None


def fixture(mode="default"):
    a = dict(id="proof-A", key="a" * 24, edition="edition-v1", title="Proof A", dep="Test",
             headline="Question A", proof="CnLaw/Fixture.lean", line=17, aliases=["retired-A"],
             url=review.REPO + "blob/main/corpus/fixture.md#L7")
    b = dict(id="plain-B", key="b" * 24, edition=a["edition"], title="Plain B", dep="Test", headline="Question B")
    data = dict(groups=[[a, b], [], [], []], pilot=[a], edition=a["edition"], date="synthetic", repo=review.REPO)
    if mode != "default":
        data["proofReview"] = SCHEMA
        a["proofVersion"] = dict(schema=SCHEMA, state="unknown", digest=None, graphDigest=None, gaps=["missing_graph"])
    if mode.startswith("known") or mode == "edition-two":
        a["proofVersion"].update(state="known", digest=("2" if mode == "known-two" else "1") * 64,
                                 observedDigest=("2" if mode == "known-two" else "1") * 64,
                                 graphDigest="3" * 64, gaps=[],
                                 coverage=dict(graph="verified", files="verified", sources="verified"))
    if mode == "edition-two":
        data["edition"] = a["edition"] = b["edition"] = "edition-v2"
    if mode in ("missing", "invalid-marker", "partial"):
        del a["proofVersion"]
    if mode == "invalid-marker":
        data["proofReview"] = False  # Presence still requests proof-aware handling.
    if mode == "partial":
        del data["proofReview"]
        b["proofVersion"] = dict(schema=SCHEMA, state="none", digest=None, gaps=[])
    if mode == "malformed":
        a["proofVersion"] = None
    return data


def receipt(mode="known-one"):
    a = fixture(mode)["groups"][0][0]
    return dict(id=a["id"], key=a["key"], edition=a["edition"], state="known", proof=a["proofVersion"]["digest"])


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *_):
        pass


@unittest.skipUnless(browser_executable(), "Runnable Chromium/Playwright unavailable; no browser simulation substituted")
class BrowserHarness(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from playwright.sync_api import sync_playwright
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.directory = Path(temp.name)
        cls.script = Path(os.environ.get("REVIEW_JS", ROOT / "site/assets/review.js"))
        read = review.read
        def selected(path):
            return cls.script.read_text(encoding="utf-8") if path == ROOT / "site/assets/review.js" else read(path)
        with patch.object(review, "read", selected):
            for mode in ("default", "unknown", "missing", "invalid-marker", "partial", "malformed", "known-one", "known-two", "edition-two"):
                for lang in ("zh", "en"):
                    folder = cls.directory / mode / lang
                    folder.mkdir(parents=True)
                    for pilot in (False, True):
                        (folder / ("pilot.html" if pilot else "review.html")).write_text(
                            review.render(ROOT, fixture(mode), lang, pilot, portable=True), encoding="utf-8", newline="\n")
        (cls.directory / "blank.html").write_text("<!doctype html><title>Isolated storage origin</title>", encoding="utf-8")
        server = ThreadingHTTPServer(("127.0.0.1", 0), partial(QuietHandler, directory=cls.directory))
        Thread(target=server.serve_forever, daemon=True).start()
        cls.addClassCleanup(server.server_close)
        cls.addClassCleanup(server.shutdown)
        cls.url = f"http://127.0.0.1:{server.server_port}/"
        playwright = sync_playwright().start()
        cls.addClassCleanup(playwright.stop)
        cls.browser = playwright.chromium.launch(executable_path=browser_executable(), args=["--no-sandbox"])
        cls.addClassCleanup(cls.browser.close)

    def setUp(self):
        self.context = self.browser.new_context(accept_downloads=True)
        self.addCleanup(self.context.close)
        self.context.route("**/*", lambda route: route.continue_() if route.request.url.startswith(self.url) else route.abort())
        self.context.add_init_script("""window.receiptReads=[];
          const get=Storage.prototype.getItem;
          Storage.prototype.getItem=function(key){receiptReads.push(key);return get.call(this,key);};
          window.readReceipt=key=>get.call(localStorage,key);
        """)
        self.page = self.context.new_page()
        self.page.on("dialog", lambda dialog: dialog.accept() if dialog.type == "beforeunload" else dialog.dismiss())

    def seed(self, values):
        self.page.goto(self.url + "blank.html")
        self.page.evaluate("values=>{localStorage.clear();for(const [k,v] of Object.entries(values))localStorage.setItem(k,v);}", values)

    def raw(self, key):
        return self.page.evaluate("key=>readReceipt(key)", key)

    def visit(self, mode="default", target="", lang="en", pilot=True):
        self.page.goto(self.url + mode + "/" + lang + ("/pilot.html" if pilot else "/review.html") + ("#" + target if target else ""))

    def answer(self, text="Private current opinion"):
        self.page.locator("#why").fill(text)
        self.page.locator('input[name="decision"][value="yes"]').check()
        self.page.locator("#finish").click()

    def export(self):
        with self.page.expect_download() as downloaded:
            self.page.locator("#save").click()
        return json.loads(Path(downloaded.value.path()).read_text(encoding="utf-8"))

    def load(self, payload):
        self.page.locator("#file").set_input_files(dict(name="review.json", mimeType="application/json", buffer=json.dumps(payload).encode()))
        self.page.wait_for_function("document.getElementById('file').value === ''")

    def history_note(self):
        b = receipt()
        return dict(version="review-2/edition-v1", records=[dict(id=b["id"], key=b["key"], edition=b["edition"],
                    basis=b, choice="yes", reason="Historical private opinion", finished=True)])

    def assert_no_notes_read_or_written(self):
        self.assertNotIn(OLD_DRAFTS, self.page.evaluate("receiptReads"))
        for key in (DONE, PROOF_DONE):
            self.assertNotIn("Private", self.raw(key) or "")


class BrowserProgress(BrowserHarness):
    def test_single_question_import_retains_other_opinions_in_both_languages(self):
        for lang in ("zh", "en"):
            with self.subTest(lang=lang):
                self.seed({})
                self.visit("known-one", "plain-B", lang)
                self.answer("Other completed opinion")
                self.export()
                self.load(self.history_note())
                self.assertEqual(self.page.locator("#done .filled").count(), 2)
                self.assertEqual({x["id"] for x in self.export()["records"]}, {"proof-A", "plain-B"})
                self.page.locator("#history").select_option("plain-B")
                self.page.locator("#why").fill("Other unsaved opinion")
                self.load(self.history_note())
                self.assertIn("未导出" if lang == "zh" else "Not exported", self.page.locator("#message").inner_text())
                other = next(x for x in self.export()["records"] if x["id"] == "plain-B")
                self.assertEqual(other["reason"], "Other unsaved opinion")
                self.assertFalse(other["finished"])

    def test_plain_save_preserves_other_and_historical_receipts(self):
        for lang in ("zh", "en"):
            with self.subTest(lang=lang):
                legacy = ["a" * 24, "f" * 24, "retired-key", {"future": "opaque"}, None]
                proofs = json.dumps([receipt(), receipt("known-two"), receipt("edition-two"), {"future": 1}])
                self.seed({DONE: json.dumps(legacy), PROOF_DONE: proofs, OLD_DRAFTS: '["Private old plaintext"]'})
                self.visit("unknown", "plain-B", lang)
                self.answer()
                self.assertEqual(json.loads(self.raw(DONE)), legacy + ["b" * 24])
                self.assertEqual(self.raw(PROOF_DONE), proofs)
                self.assertEqual(self.raw(OLD_DRAFTS), '["Private old plaintext"]')
                self.assert_no_notes_read_or_written()
                self.page.reload()
                self.assertEqual(self.page.locator("#why").input_value(), "")
                self.visit("unknown")
                self.assertTrue(self.page.locator("#task").is_visible())
                self.assertEqual(json.loads(self.raw(DONE)), legacy + ["b" * 24])

    def test_plain_cancel_only_removes_its_own_receipt(self):
        legacy = ["a" * 24, "b" * 24, "f" * 24, "retired-key"]
        proofs = json.dumps([receipt(), receipt("known-two")])
        self.seed({DONE: json.dumps(legacy), PROOF_DONE: proofs})
        self.visit("missing", "plain-B")
        self.page.locator("#why").fill("Edit B cancels B only")
        self.assertEqual(json.loads(self.raw(DONE)), [legacy[0], *legacy[2:]])
        self.assertEqual(self.raw(PROOF_DONE), proofs)
        self.page.reload()
        self.assertEqual(json.loads(self.raw(DONE)), [legacy[0], *legacy[2:]])
        self.assertEqual(self.page.locator("#why").input_value(), "")

    def test_proof_save_cancel_preserves_other_versions_and_unrecognized_rows(self):
        kept = [receipt("known-two"), receipt("edition-two"), {"future": 1}, "old-format", None]
        self.seed({DONE: '["opaque-legacy"]', PROOF_DONE: json.dumps(kept)})
        self.visit("known-one", "proof-A")
        self.answer()
        self.assertEqual(json.loads(self.raw(PROOF_DONE)), kept + [receipt()])
        self.page.locator("#why").fill("Editing only this version")
        self.assertEqual(json.loads(self.raw(PROOF_DONE)), kept)
        self.assertEqual(self.raw(DONE), '["opaque-legacy"]')
        for mode, completed in (("known-one", False), ("known-two", True), ("edition-two", True), ("unknown", False)):
            self.visit(mode)
            self.assertEqual(self.page.locator("#task").is_visible(), not completed, mode)

    def test_refresh_rollbacks_and_cancel_keep_exact_version_associations(self):
        self.seed({DONE: '["legacy-history"]'})
        for mode in ("known-one", "known-two", "edition-two"):
            self.visit(mode)
            self.assertTrue(self.page.locator("#task").is_visible())
            self.answer(mode)
            self.export()
            self.page.reload()
            self.assertFalse(self.page.locator("#task").is_visible())
        self.assertEqual(json.loads(self.raw(PROOF_DONE)), [receipt(mode) for mode in ("known-one", "known-two", "edition-two")])
        self.visit("known-two", "proof-A")
        self.page.locator("#why").fill("Cancel version two")
        for mode, completed in (("known-one", True), ("known-two", False), ("edition-two", True)):
            self.visit(mode)
            self.assertEqual(self.page.locator("#task").is_visible(), not completed, mode)
        self.assertEqual(self.raw(DONE), '["legacy-history"]')

    def test_missing_or_malformed_versions_keep_history_read_only(self):
        for mode in ("unknown", "missing", "invalid-marker", "partial", "malformed", "default"):
            with self.subTest(mode=mode):
                self.seed({DONE: '["opaque-history"]', PROOF_DONE: json.dumps([receipt()])})
                self.visit(mode, "proof-A")
                self.load(self.history_note())
                self.page.locator("#earlier details summary").first.click()
                self.assertIn("Historical private opinion", self.page.locator("#earlier").inner_text())
                self.assertEqual(self.page.locator("#why").input_value(), "")
                self.assertEqual(self.page.locator("#done .filled").count(), 0)
                self.assertTrue(self.page.locator("#save").is_disabled())
                if mode != "default":
                    self.answer("New but unverified")
                    record = self.export()["records"][0]
                    self.assertFalse(record["finished"])
                    self.assertEqual(record["basis"]["state"], "unknown")
                self.assertEqual(json.loads(self.raw(PROOF_DONE)), [receipt()])

    def test_default_save_file_revisit_and_five_field_exchange_are_material_only(self):
        for lang in ("zh", "en"):
            with self.subTest(lang=lang):
                self.seed({DONE: '["earlier-material"]', PROOF_DONE: json.dumps([receipt("known-two")]), OLD_DRAFTS: '["Private old plaintext"]'})
                self.visit("default", "proof-A", lang)
                self.assertIn("未启用" if lang == "zh" else "not enabled", self.page.locator(".rv-proof-version").inner_text())
                self.answer()
                saved = self.export()
                record = saved["records"][0]
                self.assertTrue(record["finished"])
                self.assertNotIn("basis", record)
                self.assertNotIn("proofSource", record)
                self.assertEqual(json.loads(self.raw(DONE)), ["earlier-material", "a" * 24])
                self.visit("default", lang=lang)
                self.assertFalse(self.page.locator("#task").is_visible())
                self.visit("default", "proof-A", lang)
                self.assertEqual(self.page.locator("#why").input_value(), "")
                self.load(saved)
                self.assertEqual(self.page.locator("#why").input_value(), "Private current opinion")
                self.assertEqual(self.page.locator("#done .filled").count(), 1)
                data = fixture()
                packet = next(exchange.packets(data))
                answer = dict(id=packet["id"], key=packet["key"], assessment="unknown", reason="AI preparation", sources=[])
                ai = exchange.prepare(data, [review.canonical(packet)], [review.canonical(answer)], "Synthetic tool")
                self.load(ai)
                self.assertIn("AI preparation", self.page.locator("#preparation").inner_text())
                self.assertEqual(self.page.locator("#why").input_value(), "Private current opinion")
                self.assertEqual(self.page.locator("#done .filled").count(), 1)
                self.assertEqual(json.loads(self.raw(PROOF_DONE)), [receipt("known-two")])
                self.assert_no_notes_read_or_written()
                self.visit("known-one", "proof-A", lang)
                self.load(saved)
                self.page.locator("#earlier details summary").first.click()
                self.assertIn("Private current opinion", self.page.locator("#earlier").inner_text())
                self.assertEqual(self.page.locator("#why").input_value(), "")
                self.assertEqual(self.page.locator("#done .filled").count(), 0)

    def test_default_unfinished_human_note_with_preparation_is_revisited_without_a_proof_signature(self):
        self.seed({})
        self.visit("default", "proof-A")
        note = dict(version="review-2/edition-v1", records=[dict(id="proof-A", key="a" * 24,
                    choice="no", reason="Private unfinished opinion", preparation="AI context", finished=False)])
        self.load(note)
        self.assertEqual(self.page.locator("#why").input_value(), "Private unfinished opinion")
        self.assertTrue(self.page.locator('input[value="no"]').is_checked())
        self.assertEqual(self.page.locator("#preparation").inner_text(), "AI context")
        self.assertEqual(self.page.locator("#done .filled").count(), 0)
        self.assertIsNone(self.raw(PROOF_DONE))

    def test_invalid_store_is_not_overwritten_and_late_receipts_survive(self):
        for mode, target, key in (("unknown", "plain-B", DONE), ("known-one", "proof-A", PROOF_DONE)):
            for raw in ('{broken', '{"future-format":[]}', 'null'):
                with self.subTest(mode=mode, raw=raw):
                    self.seed({key: raw})
                    self.visit(mode, target)
                    self.answer()
                    self.assertEqual(self.raw(key), raw)
                    self.assertTrue(self.export()["records"][0]["finished"])
        self.seed({DONE: '["history"]'})
        self.visit("unknown", "plain-B")
        self.page.evaluate("key=>localStorage.setItem(key,JSON.stringify(['history','added-after-load']))", DONE)
        self.answer()
        self.assertEqual(json.loads(self.raw(DONE)), ["history", "added-after-load", "b" * 24])

    def test_explicit_builder_without_evidence_keeps_strict_mode(self):
        dest = self.directory / "explicit-output"
        result = proof_builder.build(data=fixture(), destination=dest)
        self.assertEqual(result.get("proofReview"), SCHEMA)
        self.assertNotIn("proofVersion", result["groups"][0][0])
        self.seed({DONE: '["aaaaaaaaaaaaaaaaaaaaaaaa"]'})
        self.page.goto(self.url + "explicit-output/en/pilot.html")
        self.assertTrue(self.page.locator("#task").is_visible())
        self.answer("Unverified explicit output")
        record = self.export()["records"][0]
        self.assertFalse(record["finished"])
        self.assertEqual(record["basis"]["state"], "unknown")
        self.assertEqual(self.raw(DONE), '["aaaaaaaaaaaaaaaaaaaaaaaa"]')


@unittest.skipUnless(os.environ.get("REVIEW_UPSTREAM_ROOT"), "Set REVIEW_UPSTREAM_ROOT to the clean pinned upstream checkout")
class UpstreamDefaults(BrowserHarness):
    def test_locked_default_build_and_render_outputs_preserve_material_workflow(self):
        upstream = Path(os.environ["REVIEW_UPSTREAM_ROOT"]).resolve()
        self.assertEqual(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=upstream, text=True).strip(),
                         "3ba66d0d29f6d04df1a7f740c4efb9d10f079d52")
        self.assertEqual(subprocess.check_output(["git", "status", "--porcelain"], cwd=upstream, text=True), "")
        data_file = self.directory / "synthetic-input.json"
        data = fixture()
        data["groups"][0][0].update(other=[], theorems=["Example.main"], evidence=dict(
            sources=[["fixture", "proof-A"]], files=["CnLaw/Fixture.lean"], theorems=["Example.main"]))
        data_file.write_text(json.dumps(data), encoding="utf-8")
        # Import upstream dependencies in a separate interpreter. Only collect's
        # input data is simulated; render_outputs, build and the writer are real.
        code = r'''
from copy import deepcopy
from pathlib import Path
import json, shutil, sys
from unittest.mock import patch
upstream, root, script, data_file = map(Path, sys.argv[1:])
sys.path.insert(0, str(upstream / "scripts"))
import build_review as target
for name in ("site/index.html", "site/en/index.html", "site/assets/style.css", "site/assets/review.css",
             "site/assets/app.js", "site/figures/neuvillette-silhouette-light.png", "site/figures/neuvillette-silhouette-dark.png"):
    dest=root/name;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(upstream/name,dest)
shutil.copyfile(script, root/"site/assets/review.js")
data=json.loads(data_file.read_text())
for group in data["groups"]:
    for row in group:
        row["key"]=target.question_key(row)
data["pilot"]=[data["groups"][0][0]]
with patch.object(target,"collect",side_effect=lambda _root:deepcopy(data)):
    for destination in (None, root/"portable"):
        expected=list(target.render_outputs(root,destination))
        assert len(expected)==(5 if destination is None else 4)
        if destination is None:assert expected[-1][0].name=="review-version.json"
        target.build(root,destination)
        assert all(path.read_text(encoding="utf-8")==text for path,text in expected)
        before={path:path.stat().st_mtime_ns for path,_ in expected}
        target.build(root,destination,check=True)
        assert before=={path:path.stat().st_mtime_ns for path,_ in expected}
        for path,text in expected:
            if path.suffix!=".html":continue
            payload=json.loads(text.split('<script type="application/json" id="review-data">',1)[1].split('</script>',1)[0])
            assert "proofReview" not in payload
            assert all("proofVersion" not in r for g in payload["groups"] for r in g)
print(json.dumps(dict(mode="real locked build/render_outputs; synthetic collect input",outputs=9,data=data)))
'''
        result = subprocess.run([sys.executable, "-c", code, str(upstream), str(self.directory / "upstream"),
                                 str(self.script), str(data_file)], capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        summary = json.loads(result.stdout)
        self.assertEqual(summary["outputs"], 9)
        key = summary["data"]["groups"][0][0]["key"]
        print(json.dumps({k:v for k,v in summary.items() if k != "data"}))
        for folder in ("site", "portable"):
            for lang in ("zh", "en"):
                with self.subTest(folder=folder, lang=lang):
                    self.seed({DONE: '["older-material"]', PROOF_DONE: json.dumps([receipt()])})
                    relative = "upstream/" + folder + ("/en" if lang == "en" else "")
                    self.page.goto(self.url + relative + "/pilot.html#proof-A")
                    self.assertIn("未启用" if lang == "zh" else "not enabled", self.page.locator(".rv-proof-version").inner_text())
                    self.assertEqual(self.page.locator('a[href$="CnLaw/Fixture.lean#L17"]').count(), 1)
                    self.answer("Private default-entry opinion")
                    record = self.export()["records"][0]
                    self.assertEqual(record["key"], key)
                    self.assertTrue(record["finished"])
                    self.assertNotIn("basis", record)
                    self.assertEqual(json.loads(self.raw(DONE)), ["older-material", key])
                    self.assertEqual(json.loads(self.raw(PROOF_DONE)), [receipt()])
                    self.page.goto(self.url + relative + "/review.html#proof-A")
                    self.assertEqual(self.page.locator("#r-proof-A .rv-label").inner_text(), "我已记录" if lang == "zh" else "Done by me")


if __name__ == "__main__":
    unittest.main()
