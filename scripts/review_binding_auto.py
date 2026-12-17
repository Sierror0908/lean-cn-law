"""Opt-in local push replay on trusted Git history. No network or publication."""
from pathlib import Path
import argparse
import sys
import tempfile
import time

import review_bindings as codec
import review_followup as driver
import review_followup_live as live


def run(repo, before, after, output, timeout=1200, *, prepare_only=False):
    """Prepare two clean inputs, independently verify both, then recompute."""
    started = time.monotonic()
    repo, output = Path(repo).resolve(), Path(output)
    if output.exists() or output.is_symlink():
        raise driver.ReplayError("output_already_exists")
    if type(timeout) is not int or timeout <= 0:
        raise driver.ReplayError("positive_timeout_required")
    if not prepare_only:
        driver.require_binding_prerequisites()
    plan = driver.plan(repo, before, after)
    if plan["status"] != "ready":
        raise driver.ReplayError(plan["reason"])
    protocol = (live.endpoint_protocol(driver, repo, plan) if prepare_only
                else live.preflight(driver, repo, plan)["protocol"])
    with tempfile.TemporaryDirectory(prefix="binding-source-") as temp:
        sides = []
        for name, sha in (("before", before), ("after", after)):
            side = driver.prepare_endpoint(repo, sha, Path(temp) / name, timeout)
            if driver.file_hashes(side["root"], protocol) != protocol:
                raise driver.ReplayError("incompatible_binding_protocol")
            if side["derived"]["paths"]:
                raise driver.ReplayError("binding_registry_requires_committed_endpoint")
            if not prepare_only:
                live.project_endpoint_packets(driver, side)
                live.validate_public_inputs(driver, [], side["packets"])
                live.validate_endpoint_packets(driver, side)
            sides.append(side)
        paths, seconds = [], []
        for side in sides:
            root = side["root"]
            begin = time.monotonic()
            evidence = driver.worker(root, side["sha"], "bindings", timeout)
            seconds.append(round(time.monotonic() - begin, 6))
            if driver.git(root, "status", "--porcelain", "--untracked-files=all").strip():
                raise driver.ReplayError("dirty_binding_collection")
            snapshot, _ = codec.decode(driver.canonical(evidence["binding"]))
            if dict(snapshot, declarations=None) != side["snapshot"]:
                raise driver.ReplayError("binding_material_snapshot_mismatch")
            path = root.with_suffix(".json")
            driver.write_json(path, evidence["binding"])
            paths.append(path)
        # Keep the existing independent recollection, full comparison and key.
        preparation = round(time.monotonic() - started, 6)
        if prepare_only:
            # Raw collector inputs only. Never publish or reuse them as a verified result.
            output.mkdir(mode=0o700)
            for path in paths:
                (output / path.name).write_bytes(path.read_bytes())
            return dict(status="prepared", before=before, after=after,
                        collection_seconds=seconds, preparation_seconds=preparation)
        report = live.run(driver, repo, before, after, paths, output, timeout)
    if report.get("execution_status") != "verified":
        raise driver.ReplayError(report["reason"])
    if driver.recompute(output) != report["compare"]:
        raise driver.ReplayError("binding_recompute_mismatch")
    summary = {k: report[k] for k in ("before", "after", "status", "reason",
                                    "execution_status", "packet_count", "artifact_key",
                                    "evidence_sha256")}
    summary.update(preparation_seconds=preparation, collection_seconds=seconds)
    return summary


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("repo", "event", "output"):
        parser.add_argument("--" + arg, required=True, type=Path)
    parser.add_argument("--timeout", type=int, default=1200)
    parser.add_argument("--prepare-only", action="store_true",
                        help="save local before.json and after.json only; no public validation or queue")
    args = parser.parse_args(argv)
    try:
        event = driver.artifact_json(args.event.read_bytes())
        pair = driver.interval_from_event("push", event)
        result = run(args.repo, *pair, args.output, args.timeout, prepare_only=args.prepare_only)
    except (RuntimeError, ValueError, TypeError, KeyError, OSError, AttributeError) as exc:
        reason = exc.details["code"] if isinstance(exc, driver.ReplayError) else "binding_input_failed"
        print(driver.canonical(dict(status="incomplete", reason=reason)), file=sys.stderr)
        return 2
    print(driver.canonical(result))
    return 2 if result["status"] == "incomplete" else 0


if __name__ == "__main__":
    raise SystemExit(main())
