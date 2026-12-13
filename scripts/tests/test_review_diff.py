"""Small offline renderer checks. Run: python -m unittest discover -s scripts/tests -p test_review_diff.py -v"""
from copy import deepcopy
from base64 import b64encode
from hashlib import sha256
from html import escape
from html.parser import HTMLParser
import io
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import review_diff
import review_impact as impact


class Page(HTMLParser):
    """Inspect markup without executing input or relying on a browser package."""
    def __init__(self, source):
        super().__init__(convert_charrefs=True)
        self.tags = []
        self.data = []
        self.visible = []
        self.details = []
        self.feed(source)

    def handle_starttag(self, tag, attrs):
        self.tags.append((tag, dict(attrs)))
        if tag == 'details':
            self.details.append({'open': 'open' in dict(attrs), 'summary': False})
        elif tag == 'summary' and self.details:
            self.details[-1]['summary'] = True

    def handle_endtag(self, tag):
        if tag == 'details':
            self.details.pop()
        elif tag == 'summary' and self.details:
            self.details[-1]['summary'] = False

    def handle_data(self, data):
        self.data.append(data)
        if all(item['open'] or item['summary'] for item in self.details):
            self.visible.append(data)


def snapshot(head, *, updated=False):
    first = "Example.month_boundary" if updated else "Example.legacy_employee_sanction_vacuum"
    names = [first, "Example.patched_window"]
    if updated:
        names.append("Example.legacy_employee_sanction_vacuum")
    row = dict(id="primary-id", edition="edition", aliases=[], other=[],
               title="示例法第97条", headline="New question" if updated else "Old question",
               summary="New scope" if updated else "Old scope", proof="Example.lean",
               theorems=names,
               evidence=dict(files=["Example.lean"], sources=[["test", "primary-id"]], theorems=names))
    data = impact.snapshot(dict(edition="edition", groups=[[row]]), head)
    return impact.decode(impact.encode(data))


def declaration(*deps, signature="a", value=None):
    return dict(type=signature * 64, value=value * 64 if value else None, deps=list(deps))


def render_pair(before, after, *, lang="en"):
    before, after = (impact.decode(impact.encode(data)) for data in (before, after))
    report = impact.compare(before, after)
    return report, review_diff.render(before, after, report, lang=lang)


class ReviewDiffTests(unittest.TestCase):
    def setUp(self):
        self.before = snapshot("before")
        self.after = snapshot("after", updated=True)
        self.report = impact.compare(self.before, self.after)

    def test_selected_proof_titles_summaries_and_reasons(self):
        html = review_diff.render(self.before, self.after, self.report)
        page = Page(html)
        # The sorted set still starts with the legacy theorem in the new snapshot.
        self.assertEqual(self.after["questions"]["primary-id"]["theorems"][0],
                         "Example.legacy_employee_sanction_vacuum")
        first_field = html.split('<section class="field changed">', 1)[1].split('</section>', 1)[0]
        before_cell, after_cell = first_field.split('<div class="value after">')
        self.assertIn("Example.legacy_employee_sanction_vacuum", before_cell)
        self.assertIn("Example.month_boundary", after_cell)
        self.assertNotIn("Example.legacy_employee_sanction_vacuum", after_cell)
        for value in ("primary-id", "Old question", "New question", "Old scope", "New scope", "示例法第97条"):
            self.assertIn(value, page.data)
        for name in self.report["affected"]["primary-id"]["material"]:
            self.assertIn(name, page.data)
        self.assertEqual(sum(tag == "article" for tag, _ in page.tags), 1)
        self.assertIn("支持定理列表调整", ''.join(page.data))

    def test_empty_state_keeps_uncompiled_warning(self):
        for lang, title, warning in (("zh", "本次比较未报告变化", "不能据此判断证明等价"),
                                     ("en", "No changes reported in this comparison", "Proof equivalence has not been established")):
            with self.subTest(lang=lang):
                html = review_diff.render(self.after, self.after, impact.compare(self.after, self.after), lang=lang)
                self.assertIn(title, html)
                self.assertIn(warning, html)
                self.assertEqual(sum(tag == "article" for tag, _ in Page(html).tags), 0)
                for side in ("before", "after"):
                    self.assertIn(review_diff._TEXT[lang][side], html)

    def test_english_labels_preserve_source_and_reject_unknown_language(self):
        html = review_diff.render(self.before, self.after, self.report, lang="en")
        self.assertIn('<html lang="en">', html)
        for label in ("First proof theorem", "Review question title", "Proof summary", "Reasons for comparison"):
            self.assertIn(label, html)
        self.assertIn("示例法第97条", html)
        with self.assertRaises(ValueError):
            review_diff.render(self.before, self.after, self.report, lang="fr")

    def test_primary_id_join_ignores_aliases_and_dictionary_position(self):
        control = deepcopy(self.before["questions"]["primary-id"])
        control["primary"].update(id="control", headline="CONTROL TITLE", theorem="Control.proof", support=[])
        control["aliases"] = ["primary-id"]
        control["sources"] = [["test", "control"], ["test", "primary-id"]]
        control["theorems"] = ["Control.proof"]
        for data in (self.before, self.after):
            question = data["questions"].pop("primary-id")
            data["questions"]["control"] = deepcopy(control)
            data["questions"]["primary-id"] = question
            self.assertEqual(impact.decode(impact.encode(data)), data)
        report = impact.compare(self.before, self.after)
        self.assertEqual(list(report["affected"]), ["primary-id"])
        html = review_diff.render(self.before, self.after, report)
        self.assertNotIn("CONTROL TITLE", html)
        self.assertNotIn("Control.proof", html)
        self.assertIn("Example.month_boundary", html)
        self.assertEqual(sum(tag == "article" for tag, _ in Page(html).tags), 1)

    def test_render_is_deterministic_and_does_not_mutate_inputs(self):
        original = deepcopy((self.before, self.after, self.report))
        html = review_diff.render(self.before, self.after, self.report)
        self.assertEqual(html, review_diff.render(self.before, self.after, self.report))
        self.assertEqual((self.before, self.after, self.report), original)
        for stale in ("本步", "留待后续", "This step", "deferred"):
            self.assertNotIn(stale, html)

    def test_untrusted_text_stays_text_and_has_no_external_resources(self):
        marker = '<b data-check="untrusted"> & \' https://example.invalid/ </b>'
        before, after = deepcopy(self.before), deepcopy(self.before)
        for index, data in enumerate((before, after)):
            data["head"] += marker
            data["edition"] = marker
            question = data["questions"].pop("primary-id")
            question["edition"] = marker
            question["primary"].update({key: marker for key in ("id", "title", "headline", "summary", "proof", "theorem")})
            question["primary"].update(support=[marker + '.unresolved'], url=marker, related=[marker])
            question.update(theorems=[marker], sources=[[marker, marker]], files=[marker],
                            changes=[dict(kind="revision", source=marker)])
            data["questions"][marker] = question
            data["declarations"] = {marker: declaration(marker + '.helper'),
                                    marker + '.helper': declaration(value="b" if index else "a")}
        after["questions"][marker]["primary"]["summary"] += " revised"
        report, html = render_pair(before, after)
        self.assertTrue(report["unresolved"])
        self.assertTrue(report["affected"][marker]["paths"])
        self.assertNotIn(marker, html)
        self.assertIn(escape(marker, quote=True), html)
        page = Page(html)
        self.assertIn(marker, page.data)
        ids = {attrs["id"] for _, attrs in page.tags if "id" in attrs}
        for tag, attrs in page.tags:
            self.assertNotIn(tag, ("b", "script", "iframe", "object", "embed", "img", "link", "form", "base"))
            for name, value in attrs.items():
                self.assertFalse(name.lower().startswith("on"))
                self.assertNotIn(name, ("src", "srcset", "action", "style"))
                if name == "href":
                    self.assertTrue(value.startswith('#'))
                    self.assertIn(value[1:], ids)
        policies = [a["content"] for t, a in page.tags if t == "meta" and a.get("http-equiv") == "Content-Security-Policy"]
        self.assertEqual(len(policies), 1)
        self.assertIn("default-src 'none'", policies[0])
        self.assertIn("style-src 'sha256-", policies[0])
        css = html.split('<style>', 1)[1].split('</style>', 1)[0]
        digest = b64encode(sha256(css.encode('utf-8')).digest()).decode('ascii')
        self.assertIn("style-src 'sha256-" + digest + "'", policies[0])

    def test_all_material_fields_show_actual_values(self):
        before, after = deepcopy(self.before), deepcopy(self.before)
        for prefix, data in (("old", before), ("new", after)):
            q = data["questions"]["primary-id"]
            data["edition"] = q["edition"] = prefix + ':edition'
            for key in ("date", "title", "headline", "quote", "example", "summary", "objection", "kind", "proof", "url", "theorem"):
                q["primary"][key] = prefix + ':' + key
            q["primary"].update(support=[prefix + ':support'], related=[prefix + ':related'])
            q.update(aliases=[prefix + ':alias'], files=[prefix + ':file'], theorems=[prefix + ':theorem'],
                     sources=[[prefix + ':channel', 'primary-id'], [prefix + ':channel', prefix + ':alias']],
                     changes=[dict(kind="revision", source=prefix + ':change')],
                     other=[impact.review.source_material(dict(id=prefix + ':alias', summary=prefix + ':other-summary'))])
        report, html = render_pair(before, after)
        text = ''.join(Page(html).data)
        for key in ("date", "title", "headline", "quote", "example", "summary", "objection", "kind", "proof", "url", "theorem", "support", "related",
                    "edition", "alias", "file", "channel", "change", "other-summary"):
            for prefix in ("old", "new"):
                self.assertIn(prefix + ':' + key, text)
        for field in ("edition", "other", "sources", "files", "aliases", "changes", "primary.related", "primary.objection"):
            self.assertIn(field, report["affected"]["primary-id"]["material"])

    def test_associated_evidence_matches_id_and_preserves_duplicate_order(self):
        for duplicate in (False, True):
            with self.subTest(duplicate=duplicate):
                before, after = deepcopy(self.before), deepcopy(self.before)
                parts = [impact.review.source_material(dict(id=rid, summary=summary))
                         for rid, summary in (("alias-a", "first-source"),
                                              ("alias-a" if duplicate else "alias-b", "second-source"))]
                for data in (before, after):
                    q = data["questions"]["primary-id"]
                    q["aliases"] = sorted({part['id'] for part in parts})
                    q["sources"] = [["test", rid] for rid in ['primary-id', *q['aliases']]]
                    q["other"] = deepcopy(parts)
                new = after["questions"]["primary-id"]["other"]
                new.reverse()
                if not duplicate:
                    new[0]["summary"] = "changed-second-source"
                report, html = render_pair(before, after)
                self.assertEqual(report["affected"]["primary-id"]["material"], ["other"])
                if duplicate:
                    self.assertEqual(html.count('first-source'), 2)
                    self.assertEqual(html.count('second-source'), 2)
                    field = html.split('<section class="field changed">', 1)[1].split('</section>', 1)[0]
                    left, right = field.split('<div class="value after">')
                    self.assertLess(left.index('first-source'), left.index('second-source'))
                    self.assertLess(right.index('second-source'), right.index('first-source'))
                else:
                    visible = html.split('<summary>Complete associated evidence', 1)[0]
                    self.assertIn('other[alias-b].summary', visible)
                    self.assertIn('changed-second-source', visible)
                    self.assertNotIn('first-source', visible)
                    self.assertIn('Associated evidence order', visible)

    def test_change_record_order_is_not_treated_as_a_set(self):
        before, after = deepcopy(self.before), deepcopy(self.before)
        records = [dict(kind='revision', source='revision-source'), dict(kind='reopened', source='reopen-source')]
        before['questions']['primary-id']['changes'] = records
        after['questions']['primary-id']['changes'] = records[::-1]
        report, html = render_pair(before, after)
        self.assertEqual(report['affected']['primary-id']['material'], ['changes'])
        field = html.split('<section class="field changed">', 1)[1].split('</section>', 1)[0]
        left, right = field.split('<div class="value after">')
        self.assertLess(left.index('revision-source'), left.index('reopen-source'))
        self.assertLess(right.index('reopen-source'), right.index('revision-source'))

    def test_added_removed_and_absent_null_empty_values(self):
        before, after = deepcopy(self.before), deepcopy(self.before)
        q = after['questions'].pop('primary-id')
        q['primary'].update(id='new-id', headline='', summary=None, theorem=None, support=[])
        q.update(theorems=[], files=[], sources=[['test', 'new-id']])
        after['questions']['new-id'] = q
        report, html = render_pair(before, after)
        self.assertEqual(report['affected']['primary-id']['material'], ['removed'])
        self.assertEqual(report['affected']['new-id']['material'], ['added'])
        for label in ('Question added', 'Question removed', 'Not present on this side',
                      'Not supplied (null)', 'Empty text', 'Empty list', 'Other added or removed materials'):
            self.assertIn(label, html)
        self.assertEqual(sum(tag == 'article' for tag, _ in Page(html).tags), 2)

    def test_pure_declaration_change_long_path_and_fingerprints(self):
        before = deepcopy(self.before)
        root = before['questions']['primary-id']['primary']['theorem']
        chain = ['Example.' + 'long_name_' * 30 + str(i) for i in range(12)]
        graph = {name: declaration() for name in impact.roots(before['questions']['primary-id'])}
        for a, b in zip([root, *chain], chain):
            graph[a] = declaration(b)
        graph[chain[-1]] = declaration(value='b')
        before['declarations'] = graph
        after = deepcopy(before)
        after['declarations'][chain[-1]]['value'] = 'c' * 64
        report, html = render_pair(before, after)
        self.assertEqual(report['affected']['primary-id'], dict(material=[], paths=[[root, *chain]]))
        self.assertIn('Material fields are unchanged', html)
        self.assertEqual(html.count('<ol class="path">'), 1)
        self.assertEqual(html.count('This dependency edge exists in: Before, After'), 12)
        for value in (root, *chain, 'b' * 64, 'c' * 64):
            self.assertIn(value, html)
        self.assertIn('snapshot fingerprints, not source code', html)
        self.assertIn('a whole path need not exist on either side alone', html)
        self.assertIn('Unchanged materials (shown once)', html)

    def test_all_declaration_kinds_without_affected_questions(self):
        before = deepcopy(self.before)
        before['declarations'] = {name: declaration() for name in impact.roots(before['questions']['primary-id'])}
        before['declarations'].update({
            'Orphan.type': declaration(), 'Orphan.value': declaration(value='b'),
            'Orphan.deps': declaration('Orphan.remove'), 'Orphan.remove': declaration(),
        })
        after = deepcopy(before)
        after['declarations']['Orphan.type']['type'] = 'c' * 64
        after['declarations']['Orphan.value']['value'] = None
        after['declarations']['Orphan.deps']['deps'] = ['Orphan.add']
        after['declarations']['Orphan.add'] = declaration()
        del after['declarations']['Orphan.remove']
        for lang in ('zh', 'en'):
            report, html = render_pair(before, after, lang=lang)
            self.assertEqual(report['affected'], {})
            self.assertEqual({kind for kinds in report['declaration_changes'].values() for kind in kinds},
                             {'type', 'value', 'deps', 'added', 'removed'})
            self.assertEqual(sum(tag == 'article' for tag, _ in Page(html).tags), 0)
            self.assertIn(review_diff._TEXT[lang]['no_affected'], html)
            self.assertNotIn(review_diff._TEXT[lang]['empty_title'], html)
            self.assertIn(review_diff._TEXT[lang]['value_null'], html)
            for name in report['declaration_changes']:
                self.assertIn(name, html)
            self.assertIn('b' * 64, html)
            self.assertIn('c' * 64, html)

    def test_coverage_is_separate_from_changes_and_labels_each_side(self):
        for mode in ('unlinked', 'unresolved', 'mixed', 'complete'):
            with self.subTest(mode=mode):
                before, after = deepcopy(self.before), deepcopy(self.before)
                for data in (before, after):
                    q = data['questions']['primary-id']
                    if mode == 'unlinked':
                        q['primary'].update(theorem=None, support=[])
                        q['theorems'] = []
                    else:
                        data['declarations'] = ({name: declaration() for name in impact.roots(q)}
                                                if mode == 'complete' else {})
                if mode == 'mixed':
                    before['declarations'] = None
                report, html = render_pair(before, after)
                self.assertEqual(report['affected'], {})
                self.assertEqual(sum(tag == 'article' for tag, _ in Page(html).tags), 0)
                coverage = html.split('<section class="coverage"', 1)[1].split('<section class="empty">', 1)[0]
                for side in ('before', 'after'):
                    block = coverage.split(f'<section class="coverage-side {side}">', 1)[1].split('</section>', 1)[0]
                    uncompiled = side in report['uncompiled_sides']
                    self.assertEqual('Uncompiled; no declaration graph' in block, uncompiled)
                    self.assertEqual('Resolution was not checked' in block, uncompiled)
                    identified = (side in report['unlinked'].get('primary-id', []) or
                                  side in report['unresolved'].get('primary-id', {}))
                    self.assertEqual('primary-id' in block, identified)
                if mode == 'mixed':
                    self.assertEqual(set(report['unresolved']['primary-id']), {'after'})
                if mode == 'unlinked':
                    self.assertEqual(report['unlinked'], {'primary-id': ['before', 'after']})
                self.assertIn('A gap is not itself a change', coverage)

    def test_large_coverage_is_collapsed_and_does_not_precede_results(self):
        base = deepcopy(self.before)
        template = base['questions'].pop('primary-id')
        for i in range(726):
            rid = f'question-{i:03d}'
            question = deepcopy(template)
            names = [] if i < 210 else [f'Example.Root{i}']
            question['primary'].update(id=rid, theorem=names[0] if names else None, support=[])
            question.update(theorems=names, sources=[['test', rid]])
            base['questions'][rid] = question
        for mode, left, right in (('uncompiled', None, None), ('unresolved', {}, {}), ('mixed', None, {})):
            for changed in (False, True):
                before, after = deepcopy(base), deepcopy(base)
                before['declarations'], after['declarations'] = left, right
                if changed:
                    after['questions']['question-725']['primary']['headline'] = 'Changed question'
                for lang in ('zh', 'en'):
                    with self.subTest(mode=mode, changed=changed, lang=lang):
                        report, html = render_pair(before, after, lang=lang)
                        labels = review_diff._TEXT[lang]
                        self.assertEqual(len(report['affected']), int(changed))
                        self.assertEqual(len(report['unlinked']), 210)
                        self.assertEqual(len(report['unresolved']), 0 if mode == 'uncompiled' else 516)
                        result_at = html.index('<div id="results" tabindex="-1">')
                        content_at = html.index('<article ' if changed else '<section class="empty">')
                        coverage_at = html.index('<section class="coverage"')
                        self.assertLess(result_at, content_at)
                        self.assertLess(content_at, coverage_at)
                        self.assertIn(('a', {'class': 'result-jump', 'href': '#results'}), Page(html[:result_at]).tags)
                        coverage = html[coverage_at:]
                        for side in ('before', 'after'):
                            block = coverage.split(f'<section class="coverage-side {side}">', 1)[1].split('</section>', 1)[0]
                            parsed = Page(block)
                            visible = ''.join(parsed.visible)
                            self.assertIn(labels['unlinked_count'].format(questions=210), visible)
                            self.assertIn(labels['coverage_details'], visible)
                            self.assertNotIn('question-', visible)
                            self.assertNotIn('Example.Root', visible)
                            self.assertIn('question-000', block)
                            self.assertIn('question-209', block)
                            details = [attrs for tag, attrs in parsed.tags if tag == 'details']
                            self.assertEqual(len(details), 1)
                            self.assertNotIn('open', details[0])
                            if side in report['uncompiled_sides']:
                                self.assertIn(labels['graph_missing'], visible)
                                self.assertIn(labels['not_checked'], visible)
                                self.assertNotIn(labels['unresolved_count'].format(questions=0, references=0), visible)
                            else:
                                self.assertIn(labels['unresolved_count'].format(questions=516, references=516), visible)
                                self.assertNotIn(labels['not_checked'], visible)
                                for value in ('question-210', 'question-725', 'Example.Root210', 'Example.Root725'):
                                    self.assertIn(value, block)

    def test_native_keyboard_structure_and_wrapping(self):
        page = Page(review_diff.render(self.before, self.after, self.report))
        ids = [attrs["id"] for _, attrs in page.tags if "id" in attrs]
        self.assertEqual(len(ids), len(set(ids)))
        self.assertIn(("a", {"class": "skip", "href": "#results"}), page.tags)
        self.assertIn(("a", {"class": "result-jump", "href": "#results"}), page.tags)
        self.assertIn(("div", {"id": "results", "tabindex": "-1"}), page.tags)
        self.assertIn(("main", {"id": "comparison", "tabindex": "-1"}), page.tags)
        self.assertTrue(any(tag == "summary" for tag, _ in page.tags))
        for tag, attrs in page.tags:
            if "aria-labelledby" in attrs:
                self.assertIn(attrs["aria-labelledby"], ids)
        self.assertIn("overflow-wrap: anywhere", review_diff._CSS)
        self.assertIn("minmax(0, 1fr)", review_diff._CSS)
        self.assertIn(":focus-visible", review_diff._CSS)

    def test_reject_report_for_other_heads_or_absent_primary_id(self):
        report = deepcopy(self.report)
        report["before"] = "different-head"
        with self.assertRaises(ValueError):
            review_diff.render(self.before, self.after, report)
        report = deepcopy(self.report)
        report["affected"]["absent-id"] = report["affected"].pop("primary-id")
        with self.assertRaises(ValueError):
            review_diff.render(self.before, self.after, report)

    def test_cli_uses_existing_decode_compare_and_refuses_overwrite(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            before, after, output = (root / name for name in ("before.json", "after.json", "nested/report.html"))
            before.write_text(impact.encode(self.before), encoding="utf-8")
            after.write_text(impact.encode(self.after), encoding="utf-8")
            args = [str(before), str(after), "-o", str(output), "--lang", "en"]
            with patch.object(impact, "decode", wraps=impact.decode) as decode, \
                    patch.object(impact, "compare", wraps=impact.compare) as compare:
                review_diff.main(args)
                self.assertEqual(decode.call_count, 2)
                compare.assert_called_once_with(self.before, self.after)
            written = output.read_bytes()
            self.assertIn(b'<html lang="en">', written)
            self.assertFalse(written.startswith(b'\xef\xbb\xbf'))
            self.assertNotIn(b'\r', written)
            with patch("sys.stderr", new_callable=io.StringIO), self.assertRaises(SystemExit) as failure:
                review_diff.main(args)
            self.assertEqual(failure.exception.code, 2)
            self.assertEqual(output.read_bytes(), written)

    def test_cli_rejects_bad_snapshot_without_output(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            before, after, output = (root / name for name in ("before.json", "after.json", "report.html"))
            before.write_text(impact.encode(self.before), encoding="utf-8")
            after.write_text(impact.encode(self.after).replace('"head":"after"', '"head":"altered"'), encoding="utf-8")
            with patch("sys.stderr", new_callable=io.StringIO) as stderr, self.assertRaises(SystemExit) as failure:
                review_diff.main([str(before), str(after), "-o", str(output)])
            self.assertEqual(failure.exception.code, 2)
            self.assertIn("snapshot SHA-256 mismatch", stderr.getvalue())
            self.assertFalse(output.exists())

    def test_cli_script_runs_from_unrelated_working_directory(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, data in (("before.json", self.before), ("after.json", self.after)):
                (root / name).write_text(impact.encode(data), encoding="utf-8")
            result = subprocess.run([sys.executable, str(Path(review_diff.__file__).resolve()),
                                     "before.json", "after.json", "-o", "report.html"],
                                    cwd=root, capture_output=True, text=True, timeout=20)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn('<html lang="zh-CN">', (root / "report.html").read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
