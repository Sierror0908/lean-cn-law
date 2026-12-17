"""Real temporary Git: original #2043 fixture mocks the worker, not verification."""
from contextlib import redirect_stdout, redirect_stderr
import io
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_review_followup_live as fixture
import review_binding_auto as auto


class LocalTests(fixture.BindingFixture):
    def invoke(self, before, after, out, *, worker=None, ref="refs/heads/main", prepare=False):
        event = self.home / "event.json"
        event.write_text(json.dumps(dict(ref=ref, before=before, after=after)))
        stdout, stderr = io.StringIO(), io.StringIO()
        with patch.object(auto.driver, "worker", side_effect=worker or self.fake_worker), \
                redirect_stdout(stdout), redirect_stderr(stderr):
            rc = auto.main(["--repo", str(self.repo), "--event", str(event),
                            "--output", str(out), "--timeout", "30"] + (["--prepare-only"] if prepare else []))
        result = json.loads(stdout.getvalue() or stderr.getvalue())
        result.pop("preparation_seconds", None)
        result.pop("collection_seconds", None)
        return rc, result

    def test_local_pair_without_queue(self):
        import review_binding_impact
        self.bindings[0]["readingDetail"]["scopeNote"] = "new scope"
        after = self.changed(graph=False, source=None)
        output = self.home / "raw"
        with patch.object(auto.live, "run", side_effect=AssertionError("unexpected dispatch")):
            code, result = self.invoke(self.base, after, output, prepare=True)
        self.assertEqual((code, result["status"]), (0, "prepared"))
        self.assertEqual(sorted(p.name for p in output.iterdir()), ["after.json", "before.json"])
        pair = [auto.codec.decode((output / name).read_text(encoding="utf-8"))
                for name in ("before.json", "after.json")]
        self.assertEqual([x[0]["head"] for x in pair], [self.base, after])
        self.assertEqual([row["question"] for row in review_binding_impact.compare(*pair)["affected"]], ["main"])
        self.assertEqual([x[1] for x in self.calls if x[2] == "bindings"], [self.base, after])
        self.assertEqual(self.invoke(self.base, after, output, prepare=True)[1]["reason"],
                         "output_already_exists")

    def test_missing_prerequisites_never_falls_back_to_raw(self):
        output = self.home / "review"
        with patch.object(auto.driver, "ROOT", self.home):
            code, result = self.invoke(self.base, self.base, output)
        self.assertEqual((code, result["reason"]), (2, "binding_prerequisites_missing"))
        self.assertFalse(output.exists())
        self.assertFalse(self.calls)

    def test_second_collection_failure_does_not_save_half_a_pair(self):
        after = self.changed(binding_error="collector_failed")
        out = self.home / "broken"
        code, result = self.invoke(self.base, after, out, prepare=True)
        self.assertEqual((code, result["reason"]), (2, "collector_failed"))
        self.assertFalse(out.exists())

    @unittest.skipUnless(fixture.HAS_BINDINGS, "needs binding queue")
    def test_auto_change_recompute_reverse_repeat(self):
        self.bindings[0]["edition"] = "CONTROLLED-v2"
        after = self.changed(graph=False, source=None)
        a = self.home / "first"
        code, first = self.invoke(self.base, after, a)
        self.assertEqual((code, first["packet_count"], first["status"]), (0, 1, "review_required"))
        self.assertEqual(first["execution_status"], "verified")
        attempts = [(p, h) for p, h, m, _ in self.calls if m == "bindings"]
        self.assertEqual([h for p, h in attempts], [self.base, after] * 2)
        self.assertEqual(len(set(p for p, h in attempts)), 4)
        report = json.loads((a / "report.json").read_bytes())
        self.assertEqual(list(report["compare"]["affected"]), ["main"])
        self.assertEqual(auto.driver.recompute(a), report["compare"])
        self.assertEqual(self.invoke(self.base, after, self.home / "repeat"), (code, first))
        back = self.invoke(after, self.base, self.home / "reverse")[1]
        self.assertEqual(back["packet_count"], 1)
        self.assertNotEqual(back["artifact_key"], first["artifact_key"])
        self.assertEqual(self.invoke(after, after, self.home / "self")[1]["packet_count"], 0)
        self.assertEqual(self.invoke(self.base, after, a)[1]["reason"], "output_already_exists")
        self.assertEqual(auto.driver.recompute(a), report["compare"])

    @unittest.skipUnless(fixture.HAS_BINDINGS, "needs binding queue")
    def test_auto_missing_material(self):
        after = self.changed(packet_problem="missing")
        rc, result = self.invoke(self.base, after, self.home / "missing")
        self.assertEqual((rc, result["reason"]), (2, "distribution_packet_coverage_mismatch"))
        self.assertNotIn("bindings", [a[2] for a in self.calls])

    @unittest.skipUnless(fixture.HAS_BINDINGS, "needs binding queue")
    def test_auto_different_recollection(self):
        after = self.changed()
        def bad(root, sha, mode, timeout, roots=None):
            value = self.fake_worker(root, sha, mode, timeout, roots)
            if mode == "bindings" and sum(a[2] == mode for a in self.calls) == 1:
                doc = json.loads((root / "data/replay-fixture.json").read_bytes())
                doc["bindings"][0]["edition"] = "CONTROLLED-tampered"
                snap = fixture.fixtures.snapshot(doc["current"], sha, doc["graph"])
                value["binding"] = json.loads(fixture.codec.encode(snap, doc["bindings"]))
            return value
        rc, result = self.invoke(self.base, after, self.home / "blocked", worker=bad)
        self.assertEqual((rc, result["reason"]), (2, "binding_collector_input_mismatch"))

    def test_auto_no_collection_before_admission(self):
        self.write("scripts/review_bindings.py", "raise RuntimeError\n")
        after = self.commit(["scripts/review_bindings.py"])
        rc, result = self.invoke(self.base, after, self.home / "incompatible", prepare=True)
        self.assertEqual((rc, result["reason"]), (2, "incompatible_binding_protocol"))
        rc, result = self.invoke(self.base, after, self.home / "invalid", ref="refs/heads/sibling")
        self.assertEqual((rc, result["reason"]), (2, "unsupported_event"))
        self.assertEqual(self.calls, [])

    @unittest.skipUnless(fixture.HAS_BINDINGS, "needs binding queue")
    def test_auto_unmatched_stays_incomplete(self):
        self.bindings.append(dict(self.bindings[0], declaration="Example.off_path"))
        self.graph["Example.off_path"] = fixture.fixtures.declaration()
        a = self.changed(graph=False, source=None)
        self.bindings[-1]["edition"] = "CONTROLLED-v2"
        b = self.changed(graph=False, source=None)
        rc, result = self.invoke(a, b, self.home / "unmatched")
        self.assertEqual((rc, result["status"], result["packet_count"]), (2, "incomplete", 0))
        self.assertEqual(result["execution_status"], "verified")

    @unittest.skipUnless(fixture.HAS_BINDINGS, "needs binding queue")
    def test_auto_recompute_failure_is_not_reported_as_verified(self):
        self.bindings[0]["edition"] = "CONTROLLED-v2"
        after = self.changed(graph=False, source=None)
        with patch.object(auto.driver, "recompute", return_value={}):
            code, result = self.invoke(self.base, after, self.home / "divergent")
        self.assertEqual(code, 2)
        self.assertEqual(result, {"reason": "binding_recompute_mismatch", "status": "incomplete"})
