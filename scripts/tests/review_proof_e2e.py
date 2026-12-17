"""Explicit real compiler/browser gates; never substitute fixtures for execution.

Run python scripts/tests/review_proof_e2e.py -v. Needs Lean from lean-toolchain
and Python Playwright with a runnable Chromium. All writes use isolated temps.
"""
from copy import deepcopy
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
import importlib.util
import os
from pathlib import Path
import shutil
import shlex
import subprocess
import sys
import tempfile
from threading import Thread
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import build_review as review
import review_declarations
import review_proof_version as versions
import verify
from proof_version_fixtures import browser_fixture, fixture, trusted_fixture


def browser_executable():
    if importlib.util.find_spec("playwright") is None:
        return None
    for name in (os.environ.get("REVIEW_CHROMIUM", ""), "google-chrome", "chromium", "chrome"):
        path = shutil.which(name)
        if path and subprocess.run([path, "--version"], capture_output=True).returncode == 0:
            return path
    return None


def compiler_available():
    # Match the repository's Linux/WSL toolchain lookup, including Elan outside PATH.
    try:
        return subprocess.run(verify.lean_cmd("lean --version && lake --version"), cwd=ROOT,
                              capture_output=True, timeout=30).returncode == 0
    except (OSError, subprocess.TimeoutExpired):
        return False


@unittest.skipUnless(compiler_available(), "Lean/Lake unavailable; no compilation performed")
class CompiledVersions(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        extractor = self.root / review_declarations.EXTRACTOR
        extractor.parent.mkdir()
        shutil.copy(ROOT / review_declarations.EXTRACTOR, extractor)
        shutil.copy(ROOT / "lean-toolchain", self.root)
        (self.root / "lakefile.toml").write_text('name = "CnLaw"\n[[lean_lib]]\nname = "CnLaw"\n', encoding="utf-8")
        for module in (verify, review_declarations):
            patcher = patch.object(module, "ROOT", self.root)
            patcher.start()
            self.addCleanup(patcher.stop)

    def collect(self, source, roots):
        (self.root / "CnLaw.lean").write_text(source, encoding="utf-8", newline="\n")
        return review_declarations.collect(roots)

    def test_real_compiler_ignores_strategy_and_unrelated_but_detects_premise_and_definition(self):
        source = """namespace Example
def helper : Nat := 5
def allowed (n : Nat) : Prop := helper ≤ n
theorem main (n : Nat) : allowed n → allowed n := by intro h; exact h
theorem support : helper = helper := rfl
end Example
"""
        _, snapshot, _ = fixture()
        roots = ["Example.main", "Example.support"]
        def version(src):
            snapshot["declarations"] = self.collect(src, roots)
            return versions.Versions(trusted_fixture(snapshot)).material(snapshot["questions"]["main"])["graphDigest"]
        old = version(source)
        self.assertEqual(version(source.replace("intro h; exact h", "exact id") + "\ndef unrelated := 99\n"), old)
        self.assertNotEqual(version(source.replace(":= 5", ":= 6")), old)
        self.assertNotEqual(version(source.replace("main (n : Nat)", "main (n : Nat) (_h : n < 10)")), old)

    def test_real_public_labor_window_definition_changes_without_changing_theorem_name(self):
        source = (ROOT / "CnLaw/Findings/NationalAudit/Social.lean").read_text(encoding="utf-8")
        name = "CnLaw.Findings.NationalAudit.Social.laborContract_art97_month_boundary"
        helper = "CnLaw.Findings.NationalAudit.Social.inArt82DoubleWageWindow"
        old = self.collect(source, [name])
        self.assertIn("hireMonth + 1 ≤ m", source)
        new = self.collect(source.replace("hireMonth + 1 ≤ m", "hireMonth + 1 < m"), [name])
        self.assertEqual(old[name], new[name])
        self.assertNotEqual(old[helper]["value"], new[helper]["value"])

    def test_compiled_module_owner_rejects_an_unimported_file_with_the_same_theorem_name(self):
        source = "namespace Example\ntheorem main : True := True.intro\nend Example\n"
        self.collect(source, ["Example.main"])
        (self.root/"CnLaw").mkdir()
        (self.root/"CnLaw/Decoy.lean").write_text(source, encoding="utf-8")
        command = "lake env lean --run " + shlex.quote(str(ROOT/"CnLawNormVerify/ReviewProofOrigins.lean"))
        output = subprocess.run(verify.lean_cmd(command), cwd=self.root, check=True, text=True, capture_output=True,
                                input=json.dumps(dict(roots=["Example.main"], modules=["CnLaw"])))
        owners = json.loads(output.stdout)
        self.assertEqual(owners, {"Example.main":"CnLaw"})
        files = versions.ProofFiles(self.root, {name:module.replace(".", "/")+".lean" for name,module in owners.items()})
        part = dict(id="primary", file="CnLaw.lean", roots=["Example.main"])
        self.assertEqual(files.check([part]), [])
        part["file"] = "CnLaw/Decoy.lean"
        self.assertEqual(files.check([part]), ["root_module_unverified:Example.main"])


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *_):
        pass


@unittest.skipUnless(browser_executable(), "Runnable Chromium unavailable; set REVIEW_CHROMIUM; no real browser executed")
class BrowserVersions(unittest.TestCase):
    def setUp(self):
        from playwright.sync_api import sync_playwright
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        directory = Path(temp.name)
        self.fixture = browser_fixture()
        for name, data in self.fixture.items():
            data = deepcopy(data)
            data["pilot"] = [data["groups"][0][0]]
            html = review.render(ROOT, data, "en", True, portable=True)
            (directory / (name + ".html")).write_text(html, encoding="utf-8", newline="\n")
        server = ThreadingHTTPServer(("127.0.0.1", 0), partial(QuietHandler, directory=directory))
        Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        self.url = f"http://127.0.0.1:{server.server_port}/"
        self.playwright = sync_playwright().start()
        self.addCleanup(self.playwright.stop)
        self.browser = self.playwright.chromium.launch(executable_path=browser_executable(), args=["--no-sandbox"])
        self.addCleanup(self.browser.close)
        self.page = self.browser.new_page(accept_downloads=True)
        self.page.route("**/*", lambda route: route.continue_() if route.request.url.startswith(self.url) else route.abort())

    def answer(self):
        self.page.locator("#why").fill("Synthetic human note")
        self.page.locator('input[name="decision"][value="yes"]').check()
        self.page.locator("#finish").click()
        with self.page.expect_download() as downloaded:
            self.page.locator("#save").click()
        return json.loads(Path(downloaded.value.path()).read_text(encoding="utf-8"))

    def load(self, note):
        self.page.locator("#file").set_input_files(dict(name="fixture.json", mimeType="application/json",
                                                      buffer=json.dumps(note).encode()))
        self.page.wait_for_function("document.getElementById('message').textContent.startsWith('Imported')")

    def test_refresh_changed_graph_and_original_graph_restore(self):
        self.page.goto(self.url + "before.html")
        self.answer()
        self.page.reload()
        self.assertFalse(self.page.locator("#task").is_visible())
        self.page.goto(self.url + "after.html")
        self.assertTrue(self.page.locator("#task").is_visible())
        self.page.goto(self.url + "before.html")
        self.assertFalse(self.page.locator("#task").is_visible())

    def test_import_history_then_restore_only_at_matching_version(self):
        self.page.goto(self.url + "before.html")
        note = self.answer()
        self.page.goto(self.url + "after.html")
        self.load(note)
        self.page.locator("#earlier details summary").first.click()
        self.assertIn("Synthetic human note", self.page.locator("#earlier").inner_text())
        self.assertEqual(self.page.locator("#why").input_value(), "")
        self.assertEqual(self.page.locator("#done .filled").count(), 0)
        self.page.goto(self.url + "before.html#main")
        self.load(note)
        self.assertEqual(self.page.locator("#why").input_value(), "Synthetic human note")
        self.assertEqual(self.page.locator("#done .filled").count(), 1)


if __name__ == "__main__":
    unittest.main()
