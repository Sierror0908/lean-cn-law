"""Run unchanged test_review_pages probes through jsdom, not Chromium."""
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

root = Path(sys.argv[1]).resolve()
runner = Path(__file__).with_name('review_pages_dom.cjs')
sys.path.insert(0, str(root/'scripts'))
spec = importlib.util.spec_from_file_location('page_tests', root/'scripts/tests/test_review_pages.py')
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)

def run_pilot(self, data, probe, lang='zh', setup=''):
    payload = json.dumps(data, ensure_ascii=False).replace('<', r'\u003c')
    script = (root/'site/assets/review.js').read_text()
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp)/'probe.html'
        path.write_text(f'<html lang="{lang}"><body><main id="review"></main>'
                        f'<script id="review-data" type="application/json">{payload}</script>'
                        f'<script>{setup}</script><script>{script}</script><script>{probe}</script></body></html>')
        result = subprocess.run(['node', str(runner), str(path)], text=True, capture_output=True, timeout=15)
        self.assertEqual(result.returncode, 0, f'{lang}: {result.stdout}\n{result.stderr}')
        self.assertEqual(result.stdout.strip(), 'passed')

module.ReviewTests.run_pilot = run_pilot
suite = unittest.TestSuite(module.ReviewTests(name) for name in (
    'test_browser_changed_evidence_is_read_only', 'test_browser_handoff_and_cross_group_notes'))
result = unittest.TextTestRunner(verbosity=2).run(suite)
print('MODE=jsdom simulation; original full probe functions executed, not a real browser')
raise SystemExit(not result.wasSuccessful())
