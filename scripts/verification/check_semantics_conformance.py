"""Required incremental architecture check; semantic agreement is a separate advisory."""
import argparse
from datetime import date, datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
TRANSITION_MANIFEST = Path(__file__).resolve().with_name("semantics_conformance_transition.json")
sys.path.insert(0, str(ROOT / "scripts"))


def _is_positive_int(value) -> bool:
    return isinstance(value, int) and not isinstance(value, bool) and value > 0


def load_transition_config(manifest_path: Path = TRANSITION_MANIFEST) -> dict | None:
    """Load and validate the bounded pre-#1864 transition manifest; None restores full strictness."""
    if not manifest_path.is_file():
        return None
    data = json.loads(manifest_path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"Transition manifest must be a JSON object: {manifest_path}")
    expires_raw = data.get("expires_on")
    if not isinstance(expires_raw, str):
        raise ValueError(f"Transition manifest missing string expires_on: {manifest_path}")
    date.fromisoformat(expires_raw)
    grandfathered = data.get("grandfathered_prs", [])
    excluded = data.get("excluded_negative_controls", [])
    if not isinstance(grandfathered, list) or not all(_is_positive_int(n) for n in grandfathered):
        raise ValueError(f"Transition manifest grandfathered_prs must be positive ints: {manifest_path}")
    if not isinstance(excluded, list) or not all(_is_positive_int(n) for n in excluded):
        raise ValueError(f"Transition manifest excluded_negative_controls must be positive ints: {manifest_path}")
    overlap = sorted(set(grandfathered) & set(excluded))
    if overlap:
        raise ValueError(f"Transition manifest lists excluded negative controls as grandfathered: {overlap}")
    return {
        "expires_on": expires_raw,
        "grandfathered_prs": frozenset(grandfathered),
        "excluded_negative_controls": frozenset(excluded),
    }


def detect_pr_number(explicit_pr: int | None = None, environ: dict[str, str] | None = None) -> int | None:
    """Resolve the current PR number from CLI override or GitHub Actions pull_request payload."""
    if explicit_pr is not None:
        if not _is_positive_int(explicit_pr):
            raise ValueError(f"--pr-number must be a positive integer, got {explicit_pr!r}")
        return explicit_pr
    env = os.environ if environ is None else environ
    if env.get("GITHUB_EVENT_NAME") not in {"pull_request", "pull_request_target"}:
        return None
    event_path = env.get("GITHUB_EVENT_PATH")
    if not event_path:
        return None
    path = Path(event_path)
    if not path.is_file():
        return None
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    pr = payload.get("pull_request") if isinstance(payload, dict) else None
    number = pr.get("number") if isinstance(pr, dict) else None
    return number if _is_positive_int(number) else None


def is_grandfathered_pr(
    pr_number: int | None,
    *,
    today: date | None = None,
    manifest_path: Path = TRANSITION_MANIFEST,
) -> tuple[bool, str | None]:
    """Return (True, expires_on) only for an explicitly listed pre-#1864 PR within the active window."""
    if pr_number is None:
        return (False, None)
    config = load_transition_config(manifest_path)
    if config is None:
        return (False, None)
    current_day = datetime.now(timezone.utc).date() if today is None else today
    expires = date.fromisoformat(config["expires_on"])
    if current_day > expires:
        return (False, None)
    if pr_number in config["excluded_negative_controls"]:
        return (False, None)
    if pr_number in config["grandfathered_prs"]:
        return (True, config["expires_on"])
    return (False, None)


def changed_modules(base):
    output = subprocess.check_output(
        ["git", "diff", "--name-only", "-z", "--diff-filter=ACMR", base, "HEAD", "--", "CnLaw/Semantics"],
        cwd=ROOT,
    )
    return sorted({p[:-5].replace("/", ".") for p in output.decode().split("\0") if p.endswith(".lean")})


def scripts_lean_violations(base, root=ROOT, head="HEAD"):
    """Legacy Lean scripts can shrink; new Lean belongs to a library or test target."""
    changes = subprocess.check_output(
        ["git", "diff", "--no-renames", "--name-only", "-z", "--diff-filter=AMT",
         base, head, "--", ":(icase,glob)scripts/**/*.lean"], cwd=root,
    )
    violations = []
    for path in filter(None, changes.decode().split("\0")):
        before = subprocess.run(["git", "show", f"{base}:{path}"], cwd=root,
                                capture_output=True, check=False)
        after = subprocess.check_output(["git", "show", f"{head}:{path}"], cwd=root)
        # Require an ordered byte-line subsequence, so migrations can remove
        # legacy material but cannot add or rewrite Lean inside scripts.
        old_lines = iter(before.stdout.splitlines(keepends=True))
        if before.returncode or not all(
            any(new == old for old in old_lines) for new in after.splitlines(keepends=True)
        ):
            violations.append(path)
    return violations


def main(argv: list[str] | None = None):
    parser = argparse.ArgumentParser(__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--base")
    mode.add_argument("--inventory", action="store_true", help="report all existing Semantics files; advisory")
    parser.add_argument(
        "--pr-number",
        type=int,
        default=None,
        help="PR number for bounded pre-#1864 transition check; auto-detected in GitHub Actions PR runs",
    )
    parser.add_argument(
        "--transition-manifest",
        type=Path,
        default=TRANSITION_MANIFEST,
        help=argparse.SUPPRESS,
    )
    args = parser.parse_args(argv)
    advisory_transition = False
    expires_on = None
    pr_number = None
    if args.inventory:
        modules = sorted(".".join(p.relative_to(ROOT).with_suffix("").parts)
                         for p in (ROOT / "CnLaw/Semantics").rglob("*.lean"))
    else:
        violations = scripts_lean_violations(args.base)
        if violations:
            raise SystemExit(
                "New or rewritten Lean is not allowed in scripts; move it to its owning "
                "Lean library or reviewed test module:\n" + "\n".join(violations)
            )
        modules = changed_modules(args.base)
        pr_number = detect_pr_number(args.pr_number)
        advisory_transition, expires_on = is_grandfathered_pr(
            pr_number, manifest_path=args.transition_manifest
        )
    if not modules:
        print("No added or modified Semantics modules.")
        return 0
    if any(not all(part.isidentifier() for part in m.split(".")) for m in modules):
        raise ValueError("Unsupported module name in Semantics change")
    subprocess.run(["lake", "build", "CnLawNormVerify.Conformance", *modules], cwd=ROOT, check=True)
    advisory = args.inventory or advisory_transition
    with tempfile.TemporaryDirectory() as tmp:
        driver = Path(tmp) / "Audit.lean"
        driver.write_text("".join(f"import {m}\n" for m in modules)
                          + "import CnLawNormVerify.Conformance\n"
                          + "\n#eval auditSemantics [" + ", ".join(f'"{m}"' for m in modules) + "]"
                          + (' "." true' if advisory else "") + "\n",
                          encoding="utf-8")
        if advisory_transition:
            proc = subprocess.run(
                ["lake", "env", "lean", str(driver)],
                cwd=ROOT,
                check=False,
                stdout=subprocess.PIPE,
                text=True,
                encoding="utf-8",
            )
            sys.stdout.write(proc.stdout)
            if proc.returncode:
                raise subprocess.CalledProcessError(proc.returncode, proc.args, output=proc.stdout)
            error_count = sum(1 for line in proc.stdout.splitlines() if line.startswith("ERROR "))
            if error_count:
                warning = (
                    f"Pre-#1864 grandfathered PR #{pr_number}: {error_count} Semantics conformance "
                    f"diagnostic(s) recorded as migration debt under bounded transition window "
                    f"(expires {expires_on})."
                )
                print(f"::warning::{warning}")
                summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
                if summary_path:
                    with open(summary_path, "a", encoding="utf-8") as fh:
                        fh.write(
                            f"\n### Semantics 架构过渡期提示（PR #{pr_number}）\n"
                            f"- 过渡窗口截止日期：`{expires_on}`（到期自动恢复严格门禁）\n"
                            f"- 本次记录存量迁移诊断：**{error_count}** 项（详见步骤日志）\n"
                        )
            else:
                print(
                    f"Pre-#1864 grandfathered PR #{pr_number} passed strict Semantics conformance "
                    f"with 0 structural issues."
                )
        else:
            subprocess.run(["lake", "env", "lean", str(driver)], cwd=ROOT, check=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
