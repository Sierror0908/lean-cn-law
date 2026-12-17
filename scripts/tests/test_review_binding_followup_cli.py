"""Offline CLI regression; no collector, compiler or replacement comparator.

Optional original predecessor scripts: REVIEW_BINDING_PREDECESSOR_SCRIPTS.
PublicFixtureReplayTests encode the existing synthetic fixture with the original
codec and run the actual comparator/CLI; these are not Lean collection tests.
Real captured replay additionally needs REVIEW_BINDING_BEFORE, REVIEW_BINDING_AFTER and
REVIEW_BINDING_PACKETS, pointing to public evidence captured by those scripts.
Absent evidence is a skip, never a successful real replay.
"""
from contextlib import redirect_stdout
from copy import deepcopy
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import review_binding_followup as followup

PREDECESSORS = os.environ.get("REVIEW_BINDING_PREDECESSOR_SCRIPTS", "")
REAL_INPUTS = [os.environ.get("REVIEW_BINDING_" + name, "")
               for name in ("BEFORE", "AFTER", "PACKETS")]
# A complete predecessor tree includes its own queue. Pin the two modules
# under test and the predecessor codec/comparator even if imports reorder sys.path.
SETUP = """
import sys
from pathlib import Path
from importlib.util import spec_from_file_location

scripts = Path(scripts).resolve()
sys.path.insert(0, str(scripts))
if predecessors:
    sys.path.insert(0, predecessors)

    class ReplayModules:
        @staticmethod
        def find_spec(name, path=None, target=None):
            if name in ("review_queue", "review_binding_followup"):
                return spec_from_file_location(name, scripts / (name + ".py"))
            if name in ("review_impact", "review_bindings", "review_binding_impact"):
                source = Path(predecessors) / (name + ".py")
                if source.is_file():
                    return spec_from_file_location(name, source)

    sys.meta_path.insert(0, ReplayModules)
    import review_impact
"""

LAUNCH = """
import runpy, sys
from pathlib import Path
script, predecessors, *args = sys.argv[1:]
scripts = Path(script).parent
""" + SETUP + """
sys.argv = [script, *args]
runpy.run_path(script, run_name="__main__")
"""


def cli(*args, predecessors="", legacy_streams=False, raw=False):
    launch = LAUNCH
    if legacy_streams:
        launch = ("import sys\nfor stream in (sys.stdout, sys.stderr):\n"
                  "    stream.reconfigure(encoding='gbk', errors='strict', newline='\\r\\n')\n"
                  + launch)
    return subprocess.run(
        [sys.executable, "-I", "-c", launch,
         str(SCRIPTS / "review_binding_followup.py"), predecessors, *map(str, args)],
        text=not raw, encoding=None if raw else "utf-8", capture_output=True, check=False)


def public_fixture(case, *, history=None):
    """Use the public fixture and untouched #1918 codec in an isolated process."""
    source = r'''
import sys
scripts, predecessors, case, history_text = sys.argv[1:]
''' + SETUP + r'''
from copy import deepcopy
import json
sys.path.insert(0, str(scripts / "tests"))
from test_review_binding_followup import fixture
from review_bindings import encode, decode
from review_binding_impact import compare
import build_review
pair, rows, packets = fixture()
if case == "unresolved":
    for snapshot in pair:
        del snapshot["declarations"]["Example.proof"]
if case == "unicode":
    packets[0]["headline"] = "第一段\u2028第二段\u2029尾"
    packets[0]["key"] = build_review.question_key(packets[0])
    for snapshot in pair:
        snapshot["questions"]["primary"] = build_review.evidence_material(packets[0])
if case in ("two_questions", "removed"):
    retained = deepcopy(packets[0])
    retained["id"] = "retained"
    retained["evidence"]["sources"] = [["fixture", "retained"]]
    retained["key"] = build_review.question_key(retained)
    packets.append(retained)
    for snapshot in pair:
        snapshot["questions"]["retained"] = build_review.evidence_material(retained)
    if case == "removed":
        del pair[1]["questions"]["primary"]
        packets = [retained]
if case.startswith("history_"):
    field, side = case.removeprefix("history_").split("_")
    change = dict(kind="reopened", source="issues/1", ids=["primary"], edition="fixture", pr=7)
    if field in ("witness", "marker"):
        change["source"] = "anonymous-comparison-witness"
        if field == "witness":
            change["original_change_sha256"] = "a" * 64
    elif field != "public":
        change[field] = "PRIVATE_SENTINEL"
        if field in ("author", "reviewer"):
            change["reason"] = "PRIVATE_SENTINEL"
    original = deepcopy(packets[0])
    for index, name in enumerate(("before", "after")):
        if side not in (name, "both"):
            continue
        packet = deepcopy(original)
        packet["links"] = [change]
        packet["key"] = build_review.question_key(packet)
        pair[index]["questions"]["primary"] = build_review.evidence_material(packet)
        if name == "after":
            packets = [packet]
if case == "public_nested":
    packet = packets[0]
    packet.update(issue=443, status="reopened", claimed=True, high=True, overlap=False,
                  number=1, line=None, aliases=["alias", "extra"],
                  other=[dict(id="alias", title="public source", dep="example",
                              theorems=["Example.proof"], related=[])])
    packet["evidence"]["sources"] += [["fixture", "alias"], ["fixture", "extra"]]
    packet["evidence"]["extra"] = [dict(id="extra", supportFile="Example.lean",
                                         support=["Example.proof"])]
    packet["key"] = build_review.question_key(packet)
    for snapshot in pair:
        snapshot["questions"]["primary"] = build_review.evidence_material(packet)
if history_text != "null":
    selected_side, change = json.loads(history_text)
    original = deepcopy(packets[0])
    for snapshot, side in zip(pair, ("before", "after")):
        if selected_side not in (side, "both"):
            continue
        packet = deepcopy(original)
        packet["links"] = [change]
        packet["key"] = build_review.question_key(packet)
        snapshot["questions"]["primary"] = build_review.evidence_material(packet)
        if side == "after":
            packets = [packet]
texts = [encode(snapshot, bindings) for snapshot, bindings in zip(pair, rows)]
print(build_review.canonical(dict(before=texts[0], after=texts[1], packets=packets,
    comparison=compare(*(decode(text) for text in texts)))))
'''
    # This helper transports fixture JSON, not the CLI under test. -X works in
    # isolated mode; environment-only UTF-8 settings would be ignored by -I.
    result = subprocess.run([sys.executable, "-I", "-X", "utf8", "-c", source,
        str(SCRIPTS), PREDECESSORS, case, json.dumps(history)],
        text=True, encoding="utf-8", capture_output=True, check=True)
    return json.loads(result.stdout)


class CommandTests(unittest.TestCase):
    def test_predecessor_queue_does_not_shadow_checkout(self):
        with tempfile.TemporaryDirectory() as directory:
            queue = SCRIPTS / "review_queue.py"
            (Path(directory) / queue.name).write_bytes(queue.read_bytes())
            probe = LAUNCH.replace('runpy.run_path(script, run_name="__main__")',
                                   'import review_queue; print(Path(review_queue.__file__).resolve())')
            result = subprocess.run([sys.executable, "-I", "-X", "utf8", "-c", probe,
                str(SCRIPTS / "review_binding_followup.py"), directory],
                text=True, encoding="utf-8", capture_output=True, check=True)
            self.assertEqual(Path(result.stdout.strip()), queue)

    def test_no_arguments_preserve_programmatic_probe(self):
        with redirect_stdout(io.StringIO()) as output:
            code = followup.main()
        result = cli()
        self.assertEqual((result.returncode, result.stdout), (code, output.getvalue()))
        self.assertIsNone(json.loads(result.stdout)["binding_comparison"])

    def test_missing_prerequisites_still_block_replay(self):
        probe = cli()
        if json.loads(probe.stdout)["status"] == "available":
            self.skipTest("predecessors are present in this checkout")
        result = cli("before.json", "after.json")
        self.assertEqual((result.returncode, result.stdout), (probe.returncode, probe.stdout))

    def test_one_side_is_usage_error(self):
        result = cli("before.json")
        self.assertEqual(result.returncode, 2)
        self.assertIn("both before and after", result.stderr)

    def test_unknown_option_is_usage_error(self):
        result = cli("--unknown")
        self.assertEqual(result.returncode, 2)
        self.assertIn("unrecognized arguments", result.stderr)

    def test_help_names_explicit_public_inputs(self):
        result = cli("--help")
        self.assertEqual(result.returncode, 0)
        for word in ("before", "after", "--packets", "--bundle"):
            self.assertIn(word, result.stdout)

    def test_cli_stderr_is_utf8_even_with_legacy_pipe_encoding(self):
        option = "--未知参数☃"
        result = cli(option, legacy_streams=True, raw=True)
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn(option, result.stderr.decode("utf-8"))
        self.assertNotIn(b"\r\n", result.stderr)

    def test_packet_loader_retains_duplicates_and_rejects_notes(self):
        row = dict(id="public-question", evidence={})
        text = json.dumps(row) + "\n" + json.dumps(row) + "\n"
        self.assertEqual(followup.public_packets(text), [row, row])
        self.assertEqual(followup.public_packets(""), [])
        for invalid in ('{"id":"note","choice":"yes"}', '[]',
                        '{"id":"a","id":"b","evidence":{}}',
                        '{"id":"a","evidence":{},"value":NaN}', '\u2028',
                        json.dumps(row) + "\r" + json.dumps(row)):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                followup.public_packets(invalid)


@unittest.skipUnless(PREDECESSORS, "original predecessor scripts not supplied")
class OriginalProtocolTests(unittest.TestCase):
    def test_available_probe_is_unchanged(self):
        result = cli(predecessors=PREDECESSORS)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout), dict(status="available",
            reason="predecessor_interfaces_present", binding_comparison=None))

    def test_original_codec_with_incompatible_main_impact_is_blocked(self):
        import review_impact
        if callable(getattr(review_impact, "validate", None)):
            self.skipTest("checkout already contains the predecessor impact protocol")
        launch = LAUNCH.replace("if predecessors:\n", "import review_impact\nif predecessors:\n")
        result = subprocess.run([sys.executable, "-I", "-c", launch,
            str(SCRIPTS / "review_binding_followup.py"), PREDECESSORS, "before.json", "after.json"],
            text=True, encoding="utf-8", capture_output=True, check=False)
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertEqual(json.loads(result.stdout), dict(status="incomplete",
            reason="binding_protocol_incompatible", binding_comparison=None))

    def test_missing_files_are_incomplete_not_available(self):
        with tempfile.TemporaryDirectory() as directory:
            result = cli(Path(directory) / "before.json", Path(directory) / "after.json",
                         predecessors=PREDECESSORS)
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertEqual(json.loads(result.stdout), dict(status="incomplete",
            reason="binding_inputs_unreadable", binding_comparison=None))

    def test_original_decoder_rejects_old_empty_duplicate_and_non_json_evidence(self):
        texts = ('{"snapshot":{},"sha256":"old"}', '{}', '[]', '',
                 '{"format":"a","format":"b"}', '{"impact":NaN}')
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "invalid.json"
            for text in texts:
                with self.subTest(text=text):
                    path.write_text(text, encoding="utf-8", newline="\n")
                    result = cli(path, path, predecessors=PREDECESSORS)
                    self.assertEqual(result.returncode, 2, result.stdout)
                    self.assertEqual(json.loads(result.stdout), dict(status="incomplete",
                        reason="binding_evidence_invalid", binding_comparison=None))

    def test_bad_encoding_is_not_silently_normalized(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "invalid.json"
            for content, reason in ((b"\xff", "binding_inputs_unreadable"),
                                    (b"\xef\xbb\xbf{}", "binding_evidence_invalid")):
                with self.subTest(content=content):
                    path.write_bytes(content)
                    result = cli(path, path, predecessors=PREDECESSORS)
                    self.assertEqual(result.returncode, 2)
                    self.assertEqual(json.loads(result.stdout)["reason"], reason)

    def test_invalid_inputs_do_not_write_or_replace_bundle(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            path = root / "invalid.json"
            path.write_text("{}\n", encoding="utf-8", newline="\n")
            for destination in (root / "new", root):
                result = cli(path, path, "--bundle", destination, predecessors=PREDECESSORS)
                self.assertEqual(result.returncode, 2)
            self.assertEqual(sorted(p.name for p in root.iterdir()), ["invalid.json"])
            self.assertEqual(path.read_bytes(), b"{}\n")


@unittest.skipUnless(PREDECESSORS, "original predecessor scripts not supplied")
class PublicFixtureReplayTests(unittest.TestCase):
    """Real Python replay of synthetic public inputs, without a mocked compare."""

    @classmethod
    def setUpClass(cls):
        cls.samples = {case: public_fixture(case)
                       for case in ("scope", "unicode", "two_questions", "removed", "unresolved")}

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.directory = Path(directory.name)

    def run_fixture(self, packets=None, *, case="scope", newline="\n", bundle=False,
                    legacy_streams=False, raw=False):
        sample = self.samples[case]
        for side in ("before", "after"):
            (self.directory / (side + ".json")).write_bytes(sample[side].encode("utf-8"))
        if packets is None:
            packets = sample["packets"]
        text = "".join(followup.build_review.canonical(packet) + newline for packet in packets)
        path = self.directory / "packets.jsonl"
        path.write_bytes(text.encode("utf-8"))
        args = [self.directory / "before.json", self.directory / "after.json", "--packets", path]
        if bundle:
            args.extend(["--bundle", self.directory / "bundle"])
        return cli(*args, predecessors=PREDECESSORS, legacy_streams=legacy_streams, raw=raw)

    def assert_queue_incomplete(self, result, excluded, queued=()):
        self.assertEqual(result.returncode, 2, result.stdout)
        document = json.loads(result.stdout)
        self.assertEqual(document["status"], "incomplete")
        self.assertEqual(document["excluded"], excluded)
        self.assertIn("public_queue_incomplete", document["incomplete_reasons"])
        self.assertEqual([row["id"] for row in document["queue"]], list(queued))

    def test_complete_packet_scope_change_replays_one_question(self):
        result = self.run_fixture()
        self.assertEqual(result.returncode, 0, result.stdout)
        document = json.loads(result.stdout)
        self.assertEqual(document["status"], "review_required")
        self.assertEqual(document["incomplete_reasons"], [])
        self.assertEqual(document["binding_comparison"], self.samples["scope"]["comparison"])
        self.assertEqual([row["id"] for row in document["queue"]], ["primary"])
        for side in ("before", "after"):
            match, = document["queue"][0]["bindings"][side]
            self.assertEqual(match["reasons"], ["reading_detail_changed"])
            self.assertEqual(match["path"], ["Example.proof", "Example.binding"])

    def test_same_snapshot_and_valid_packet_keep_partial_coverage_incomplete(self):
        sample = self.samples["unresolved"]
        snapshot = self.directory / "same.json"
        snapshot.write_bytes(sample["before"].encode("utf-8"))
        packet = self.directory / "packet.jsonl"
        text = followup.build_review.canonical(sample["packets"][0]) + "\n"
        self.assertEqual(followup.public_packets(text), sample["packets"])
        packet.write_bytes(text.encode("utf-8"))
        result = cli(snapshot, snapshot, "--packets", packet, predecessors=PREDECESSORS)
        self.assertEqual(result.returncode, 2, result.stdout)
        manifest = json.loads(result.stdout)
        self.assertEqual(manifest["status"], "incomplete")
        self.assertEqual(manifest["binding_comparison"]["changes"], [])
        self.assertFalse(manifest["binding_comparison"]["coverage_complete"])
        self.assertIn("binding_coverage_incomplete", manifest["incomplete_reasons"])
        self.assertEqual(manifest["queue"], [])

    def test_empty_packet_file_is_incomplete(self):
        self.assert_queue_incomplete(self.run_fixture([]),
            [dict(id="primary", reason="missing_or_unavailable")])

    def test_truncated_confirmed_packet_cannot_establish_unavailability(self):
        packet = dict(id="primary", status="confirmed", evidence={})
        self.assert_queue_incomplete(self.run_fixture([packet]),
            [dict(id="primary", reason="unavailable")])

    def test_stale_confirmed_packet_cannot_establish_unavailability(self):
        packet = dict(self.samples["scope"]["packets"][0],
                      status="confirmed", headline="stale material", key="stale")
        self.assert_queue_incomplete(self.run_fixture([packet]),
            [dict(id="primary", reason="unavailable")])

    def test_complete_unavailable_packet_still_needs_verification(self):
        packet = dict(self.samples["scope"]["packets"][0], status="confirmed")
        self.assert_queue_incomplete(self.run_fixture([packet]),
            [dict(id="primary", reason="unavailable")])

    def test_unavailable_packet_does_not_remove_other_matched_questions(self):
        packets = [dict(id="primary", status="confirmed", evidence={}),
                   self.samples["two_questions"]["packets"][1]]
        self.assert_queue_incomplete(self.run_fixture(packets, case="two_questions"),
            [dict(id="primary", reason="unavailable")], queued=["retained"])

    def test_removed_in_after_snapshot_is_not_a_packet_coverage_gap(self):
        result = self.run_fixture(case="removed")
        self.assertEqual(result.returncode, 0, result.stdout)
        document = json.loads(result.stdout)
        self.assertEqual(document["excluded"], [dict(id="primary", reason="removed")])
        self.assertEqual(document["incomplete_reasons"], [])
        self.assertEqual([row["id"] for row in document["queue"]], ["retained"])
        self.assertIsNone(document["evidence"]["primary"]["after"])

    def assert_unicode_replay(self, newline):
        result = self.run_fixture(case="unicode", newline=newline, bundle=True)
        self.assertEqual(result.returncode, 0, result.stdout)
        document = json.loads(result.stdout)
        self.assertEqual(document["queue"][0]["headline"], "第一段\u2028第二段\u2029尾")
        saved = (self.directory / "bundle/questions.jsonl").read_bytes().decode("utf-8")
        self.assertEqual(json.loads(saved), self.samples["unicode"]["packets"][0])
        self.assertEqual(document["input_sha256"]["packets"],
                         sha256((self.directory / "packets.jsonl").read_bytes()).hexdigest())

    def test_unicode_separators_are_string_values_with_lf_records(self):
        self.assert_unicode_replay("\n")

    def test_unicode_separators_are_string_values_with_crlf_records(self):
        self.assert_unicode_replay("\r\n")

    def test_cli_stdout_matches_utf8_bundle_with_legacy_pipe_encoding(self):
        result = self.run_fixture(bundle=True, legacy_streams=True, raw=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        document = json.loads(result.stdout.decode("utf-8"))
        self.assertEqual([row["id"] for row in document["queue"]], ["primary"])
        self.assertEqual(result.stdout, (self.directory / "bundle/manifest.json").read_bytes())
        self.assertFalse(result.stdout.startswith(b"\xef\xbb\xbf"))
        self.assertNotIn(b"\r\n", result.stdout)


@unittest.skipUnless(PREDECESSORS, "original predecessor scripts not supplied")
class PublicPrivacyTests(unittest.TestCase):
    """Sentinels are synthetic; the original codec and comparison are real."""

    @classmethod
    def setUpClass(cls):
        cases = ["scope", "two_questions", "public_nested", "history_public_both",
                 "history_extraPrivate_before", "history_witness_both", "history_marker_both"]
        cases += ["history_" + field + "_" + side
                  for field in ("author", "reviewer") for side in ("both", "before", "after")]
        cls.samples = {case: public_fixture(case) for case in cases}

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.directory = Path(directory.name)

    def run_case(self, case="scope", *, packets=None, omit_packets=False,
                 packet_text=None, same_snapshot=False, bundle=True):
        sample = self.samples[case]
        for side in ("before", "after"):
            text = sample["before" if same_snapshot else side]
            (self.directory / (side + ".json")).write_bytes(text.encode("utf-8"))
        args = [self.directory / "before.json", self.directory / "after.json"]
        if not omit_packets:
            if packet_text is None:
                packets = sample["packets"] if packets is None else packets
                packet_text = "".join(followup.build_review.canonical(p) + "\n" for p in packets)
            path = self.directory / "packets.jsonl"
            path.write_bytes(packet_text.encode("utf-8"))
            args.extend(["--packets", path])
        if bundle:
            args.extend(["--bundle", self.directory / "bundle"])
        original = {p.name: p.read_bytes() for p in self.directory.iterdir()}
        result = cli(*args, predecessors=PREDECESSORS)
        for name, data in original.items():
            self.assertEqual((self.directory / name).read_bytes(), data)
        return result

    def assert_rejected(self, result, reason="non_public_input"):
        self.assertNotIn("PRIVATE_SENTINEL", result.stdout)
        self.assertNotIn("PRIVATE_SENTINEL", result.stderr)
        output = self.directory / "bundle"
        if output.exists():
            for path in output.rglob("*"):
                if path.is_file():
                    self.assertNotIn(b"PRIVATE_SENTINEL", path.read_bytes())
        self.assertEqual(result.returncode, 2)
        self.assertEqual(json.loads(result.stdout), dict(
            status="incomplete", reason=reason, binding_comparison=None))
        self.assertEqual(result.stderr, "")
        self.assertFalse(output.exists())

    def test_unknown_packet_field_cannot_export_nested_private_data(self):
        packet = deepcopy(self.samples["scope"]["packets"][0])
        packet["extraPrivate"] = dict(reviewer="PRIVATE_SENTINEL", reason="PRIVATE_SENTINEL")
        self.assert_rejected(self.run_case(packets=[packet]))

    def test_author_history_with_valid_original_key_is_rejected(self):
        self.assert_rejected(self.run_case("history_author_both"))

    def test_reviewer_history_with_valid_original_key_is_rejected(self):
        self.assert_rejected(self.run_case("history_reviewer_both"))

    def test_before_author_history_without_packets_is_rejected(self):
        self.assert_rejected(self.run_case("history_author_before", omit_packets=True))

    def test_before_reviewer_history_without_packets_is_rejected(self):
        self.assert_rejected(self.run_case("history_reviewer_before", omit_packets=True))

    def test_after_author_history_without_packets_is_rejected(self):
        self.assert_rejected(self.run_case("history_author_after", omit_packets=True))

    def test_after_reviewer_history_without_packets_is_rejected(self):
        self.assert_rejected(self.run_case("history_reviewer_after", omit_packets=True))

    def test_unknown_snapshot_history_field_without_packets_is_rejected(self):
        self.assert_rejected(self.run_case("history_extraPrivate_before", omit_packets=True))

    def test_unchanged_private_snapshot_is_not_reported_as_zero_impact(self):
        self.assert_rejected(self.run_case("history_author_before", omit_packets=True,
                                          same_snapshot=True))

    def test_private_metadata_inside_evidence_extra_is_rejected(self):
        packet = deepcopy(self.samples["public_nested"]["packets"][0])
        packet["evidence"]["extra"][0]["extraPrivate"] = dict(author="PRIVATE_SENTINEL")
        self.assert_rejected(self.run_case("public_nested", packets=[packet]))

    def test_private_object_in_known_display_field_is_rejected(self):
        packet = deepcopy(self.samples["scope"]["packets"][0])
        packet["issue"] = dict(author="PRIVATE_SENTINEL")
        self.assert_rejected(self.run_case(packets=[packet]))

    def test_personal_packet_links_with_public_snapshots_are_rejected(self):
        for field in ("author", "reviewer"):
            with self.subTest(field=field):
                packet = deepcopy(self.samples["scope"]["packets"][0])
                packet["links"] = [dict(kind="reopened", source="issues/1",
                                         **{field: "PRIVATE_SENTINEL"})]
                self.assert_rejected(self.run_case(packets=[packet]))

    def test_private_row_outside_affected_ids_rejects_entire_file(self):
        packets = deepcopy(self.samples["scope"]["packets"])
        packets.append(dict(id="unmatched", evidence={}, author="PRIVATE_SENTINEL"))
        self.assert_rejected(self.run_case(packets=packets))

    def test_private_choices_cannot_pass_as_display_metadata(self):
        packet = deepcopy(self.samples["scope"]["packets"][0])
        packet["choices"]["unknown"] = "PRIVATE_SENTINEL"
        self.assert_rejected(self.run_case(packets=[packet]))

    def test_stdout_only_rejects_private_snapshot_without_packets(self):
        self.assert_rejected(self.run_case("history_author_after", omit_packets=True, bundle=False))

    def test_anonymous_comparison_witness_is_not_an_original_exchange_key(self):
        self.assert_rejected(self.run_case("history_witness_both"))

    def test_anonymous_witness_marker_alone_is_not_an_original_key(self):
        self.assert_rejected(self.run_case("history_marker_both"))

    def test_direct_replay_checks_packets_before_queue(self):
        packet = dict(self.samples["scope"]["packets"][0],
                      extraPrivate=dict(reviewer="PRIVATE_SENTINEL"))
        # Write the same explicit files, then call the API without public_packets.
        self.assert_rejected(self.run_case(packets=[packet]))
        launch = LAUNCH.replace('runpy.run_path(script, run_name="__main__")', '''
import json
from review_binding_followup import decode_pair, replay, NonPublicInput
root = Path(args[0])
pair = decode_pair([(root / (side + ".json")).read_text(encoding="utf-8")
                    for side in ("before", "after")])
packets = [json.loads((root / "packets.jsonl").read_text(encoding="utf-8"))]
try:
    replay(pair, packets)
except NonPublicInput:
    print("non_public_input")
else:
    raise SystemExit(1)
''')
        result = subprocess.run([sys.executable, "-I", "-c", launch,
            str(SCRIPTS / "review_binding_followup.py"), PREDECESSORS, str(self.directory)],
            text=True, encoding="utf-8", capture_output=True, check=False)
        self.assertEqual((result.returncode, result.stdout, result.stderr),
                         (0, "non_public_input\n", ""))

    def test_public_history_preserves_original_material_and_key(self):
        sample = self.samples["history_public_both"]
        result = self.run_case("history_public_both")
        self.assertEqual(result.returncode, 0, result.stdout)
        manifest = json.loads(result.stdout)
        packet, = sample["packets"]
        self.assertEqual(manifest["queue"][0]["key"], packet["key"])
        for side in ("before", "after"):
            material = json.loads(sample[side])["impact"]["questions"]["primary"]
            self.assertEqual(manifest["evidence"]["primary"][side]["material"], material)
            self.assertEqual(manifest["evidence"]["primary"][side]["key"], packet["key"])
        self.assertEqual(json.loads((self.directory / "bundle/questions.jsonl").read_text(
            encoding="utf-8")), packet)
        self.assertEqual(manifest["binding_comparison"], sample["comparison"])

    def test_public_nested_packet_fields_are_preserved(self):
        result = self.run_case("public_nested")
        self.assertEqual(result.returncode, 0, result.stdout)
        packet = json.loads((self.directory / "bundle/questions.jsonl").read_text(encoding="utf-8"))
        self.assertEqual(packet, self.samples["public_nested"]["packets"][0])

    def test_bad_jsonl_after_valid_row_rejects_entire_file(self):
        valid = followup.build_review.canonical(self.samples["scope"]["packets"][0])
        self.assert_rejected(self.run_case(packet_text=valid + '\n{"PRIVATE_SENTINEL":\n'),
                             reason="public_packets_invalid")

    def test_missing_evidence_after_valid_row_rejects_entire_file(self):
        valid = followup.build_review.canonical(self.samples["scope"]["packets"][0])
        self.assert_rejected(self.run_case(packet_text=valid + '\n{"id":"PRIVATE_SENTINEL"}\n'),
                             reason="public_packets_invalid")

    def test_public_stale_row_keeps_other_valid_question(self):
        packets = deepcopy(self.samples["two_questions"]["packets"])
        packets[0]["key"] = "stale"
        result = self.run_case("two_questions", packets=packets)
        self.assertEqual(result.returncode, 2)
        manifest = json.loads(result.stdout)
        self.assertEqual(manifest["excluded"], [dict(id="primary", reason="stale_key")])
        self.assertEqual([row["id"] for row in manifest["queue"]], ["retained"])
        self.assertIn("public_queue_incomplete", manifest["incomplete_reasons"])
        self.assertEqual(json.loads((self.directory / "bundle/questions.jsonl").read_text(
            encoding="utf-8")), packets[1])


@unittest.skipUnless(PREDECESSORS, "original predecessor scripts not supplied")
class PublicSourceTests(unittest.TestCase):
    """Original codec/CLI runs; history sources follow their real public producers."""

    setUp = PublicPrivacyTests.setUp
    run_case = PublicPrivacyTests.run_case
    assert_rejected = PublicPrivacyTests.assert_rejected

    @classmethod
    def setUpClass(cls):
        cls.samples = {"scope": public_fixture("scope")}
        private = dict(kind="reopened", source="PRIVATE_SENTINEL")
        for side in ("before", "after", "both"):
            cls.samples[side] = public_fixture("scope", history=(side, private))
        for name, source in (("pull", "pull/2063#issuecomment-123"),
                             ("discussion", "discussions/1833#discussioncomment-456")):
            cls.samples[name] = public_fixture("scope", history=("both",
                dict(kind="reopened", source=source)))
        cls.samples["revision"] = public_fixture("scope", history=("both",
            dict(kind="revision", source="issues/442#issuecomment-345", pr=99)))
        for side in ("before", "after"):
            cls.samples["revision_" + side] = public_fixture("scope", history=(side,
                dict(kind="revision", source="pull/99", pr=99)))

    def test_before_invalid_source_without_packets_is_rejected(self):
        self.assert_rejected(self.run_case("before", omit_packets=True))

    def test_after_invalid_source_without_packets_is_rejected(self):
        self.assert_rejected(self.run_case("after", omit_packets=True))

    def test_both_invalid_sources_with_original_key_are_rejected(self):
        self.assert_rejected(self.run_case("both"))

    def test_packet_invalid_source_with_public_snapshots_is_rejected(self):
        packet = deepcopy(self.samples["scope"]["packets"][0])
        packet["links"] = [dict(kind="reopened", source="PRIVATE_SENTINEL")]
        self.assert_rejected(self.run_case(packets=[packet]))

    def test_reopened_source_boundary_matches_build_review_evidence(self):
        valid = ["issues/1", "pull/2063", "discussions/1833", "issues/1#issuecomment-23",
                 "pull/2063#r1_2", "discussions/1#discussioncomment-2", "issues/1#公开"]
        invalid = ["PRIVATE_SENTINEL", "https://github.com/x/y/issues/1", "/issues/1",
                   "issues/0", "issues/01", "pull/", "issue/1", "issues/-1", "issues/1#",
                   "issues/1?x=1", "issues/1/extra", "../issues/1", " issues/1",
                   "issues/1 ", "issues/1\n", "issues/1#bad/name"]
        folder = self.directory / "docs/review/links"
        folder.mkdir(parents=True)
        mismatches = []
        for source in [*valid, *invalid]:
            change = dict(kind="reopened", source=source)
            # Call the untouched producer's real path rule, not a copied test regex.
            link = dict(change, ids=["primary"], edition="fixture",
                        reviewer="synthetic", reason="synthetic")
            (folder / "source.jsonl").write_bytes(
                (followup.build_review.canonical(link) + "\n").encode("utf-8"))
            try:
                followup.build_review.evidence(self.directory,
                    [dict(id="primary", aliases=[], edition="fixture")])
                producer_accepts = True
            except ValueError:
                producer_accepts = False
            self.assertEqual(producer_accepts, source in valid)
            packet = dict(self.samples["scope"]["packets"][0], links=[change])
            try:
                followup.public_packets(followup.build_review.canonical(packet))
                replay_accepts = True
            except followup.NonPublicInput:
                replay_accepts = False
            if producer_accepts != replay_accepts:
                mismatches.append(source)
        self.assertEqual(mismatches, [])

    def assert_public_source_replay(self, case):
        sample = self.samples[case]
        result = self.run_case(case)
        self.assertEqual(result.returncode, 0, result.stdout)
        manifest = json.loads(result.stdout)
        packet, = sample["packets"]
        self.assertEqual(manifest["queue"][0]["key"], packet["key"])
        for side in ("before", "after"):
            self.assertEqual(manifest["evidence"]["primary"][side], dict(
                key=packet["key"], material=json.loads(sample[side])["impact"]["questions"]["primary"]))
        self.assertEqual(manifest["binding_comparison"], sample["comparison"])
        self.assertEqual(json.loads((self.directory / "bundle/questions.jsonl").read_text(
            encoding="utf-8")), packet)

    def test_valid_pull_source_preserves_original_material_and_key(self):
        self.assert_public_source_replay("pull")

    def test_valid_discussion_source_preserves_original_material_and_key(self):
        self.assert_public_source_replay("discussion")

    def test_revision_source_comes_from_events_and_note_is_still_refused(self):
        import review_ledger

        event = dict(kind="revision", ids=["primary"], issue=442, comment=345,
                     pr=99, note="synthetic event; not a real review")
        rows = {"primary": dict(issue=442)}
        grouped = review_ledger.group_events([event], rows)
        followup.build_review.attach_events(rows, grouped)
        link, = rows["primary"]["links"]
        change, = self.samples["revision"]["packets"][0]["links"]
        self.assertEqual((change["source"], change["pr"]), (link["source"], link["pr"]))
        packet = dict(self.samples["scope"]["packets"][0], links=[link])
        with self.assertRaises(followup.NonPublicInput):
            followup.public_packets(followup.build_review.canonical(packet))
        # This anonymous fixture had no note in its original material. The actual
        # event above remains refused whole; do not strip its note and re-key it.
        self.assert_public_source_replay("revision")

    def test_revision_rejects_non_event_sources_and_missing_positive_pr(self):
        changes = [dict(kind="revision", source=source, pr=99) for source in (
            "PRIVATE_SENTINEL", "issues/442", "pull/99", "discussions/1#discussioncomment-2",
            "issues/442#issuecomment-0", "issues/0442#issuecomment-345",
            "issues/442#issuecomment-0345", "issues/442#issuecomment-345-extra",
            "issues/442#issuecomment-345\n")]
        valid = dict(kind="revision", source="issues/442#issuecomment-345")
        changes += [valid, *(dict(valid, pr=value) for value in (0, -1, True))]
        accepted = []
        for change in changes:
            packet = dict(self.samples["scope"]["packets"][0], links=[change])
            try:
                followup.public_packets(followup.build_review.canonical(packet))
            except followup.NonPublicInput:
                continue
            accepted.append(change)
        self.assertEqual(accepted, [])

    def test_before_revision_non_event_source_without_packets_is_rejected(self):
        self.assert_rejected(self.run_case("revision_before", omit_packets=True))

    def test_after_revision_non_event_source_without_packets_is_rejected(self):
        self.assert_rejected(self.run_case("revision_after", omit_packets=True))


@unittest.skipUnless(PREDECESSORS and all(REAL_INPUTS),
                     "two real public binding snapshots and public packets not supplied")
class RealReplayTests(unittest.TestCase):
    def run_replay(self, before=None, after=None, *options):
        return cli(before or REAL_INPUTS[0], after or REAL_INPUTS[1],
                   "--packets", REAL_INPUTS[2], *options, predecessors=PREDECESSORS)

    def test_replay_is_deterministic_and_retains_all_coverage(self):
        first, second = self.run_replay(), self.run_replay()
        self.assertEqual((first.returncode, first.stdout), (second.returncode, second.stdout))
        result = json.loads(first.stdout)
        report = result["binding_comparison"]
        compare = LAUNCH.replace('runpy.run_path(script, run_name="__main__")',
            'from review_binding_impact import main\nraise SystemExit(main(args))')
        original = subprocess.run([sys.executable, "-I", "-X", "utf8", "-c", compare,
            str(SCRIPTS / "review_binding_followup.py"), PREDECESSORS, *REAL_INPUTS[:2]],
            text=True, encoding="utf-8", capture_output=True, check=False)
        self.assertEqual(original.returncode, 0, original.stderr)
        self.assertEqual(report, json.loads(original.stdout))
        for change in report["affected"]:
            expected = {side: change[side] for side in ("before", "after")}
            self.assertEqual(result["evidence"][change["question"]]["bindings"], expected)
        for row in result["queue"]:
            self.assertEqual(row["bindings"], result["evidence"][row["id"]]["bindings"])
        self.assertEqual(result["coverage"]["bindings"]["unmatched_changes"],
                         report["unmatched_changes"])
        self.assertEqual(result["coverage"]["bindings"]["coverage"], report["coverage"])
        if report["unmatched_changes"] or not report["coverage_complete"]:
            self.assertEqual((first.returncode, result["status"]), (2, "incomplete"))
        self.assertEqual(len(result["queue"]), len({row["id"] for row in result["queue"]}))
        self.assertEqual(result["input_sha256"], dict(zip(("before", "after", "packets"),
            (sha256(Path(path).read_bytes()).hexdigest() for path in REAL_INPUTS))))

    def test_same_snapshot_preserves_partial_coverage(self):
        process = self.run_replay(REAL_INPUTS[1], REAL_INPUTS[1])
        result = json.loads(process.stdout)
        self.assertEqual(result["binding_comparison"]["changes"], [])
        self.assertEqual(result["queue"], [])
        if not result["binding_comparison"]["coverage_complete"]:
            self.assertEqual((process.returncode, result["status"]), (2, "incomplete"))

    def test_missing_public_packets_does_not_hide_comparison(self):
        result = cli(*REAL_INPUTS[:2], predecessors=PREDECESSORS)
        self.assertEqual(result.returncode, 2)
        document = json.loads(result.stdout)
        self.assertEqual(document["status"], "incomplete")
        self.assertIn("public_packets_not_supplied", document["incomplete_reasons"])
        self.assertIsInstance(document["binding_comparison"], dict)

    def test_bundle_is_the_same_report_and_never_overwritten(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "bundle"
            first = self.run_replay(None, None, "--bundle", output)
            self.assertIn(first.returncode, (0, 2))
            self.assertEqual((output / "manifest.json").read_text(encoding="utf-8"), first.stdout)
            saved = {path.name: path.read_bytes() for path in output.iterdir()}
            second = self.run_replay(None, None, "--bundle", output)
            self.assertEqual(second.returncode, 2)
            self.assertEqual(json.loads(second.stdout)["reason"], "bundle_unwritable")
            self.assertEqual(saved, {path.name: path.read_bytes() for path in output.iterdir()})


if __name__ == "__main__":
    unittest.main()
