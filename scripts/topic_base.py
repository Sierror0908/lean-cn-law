"""Read generated files from a topic validation base commit."""

import subprocess
from pathlib import Path


class TopicBaseError(ValueError):
    """The base commit or one of its generated files could not be read."""


def topic_merge_base(root: Path, base: str) -> str:
    """Compare generated files with the same fork point as the committed topic diff."""
    try:
        return subprocess.check_output(
            ["git", "merge-base", "--end-of-options", base, "HEAD"],
            cwd=root, text=True, stderr=subprocess.PIPE,
        ).strip()
    except (OSError, subprocess.CalledProcessError) as exc:
        raise TopicBaseError(f"Cannot read --base {base}: git merge-base failed: {exc}") from exc


def read_base_file(root: Path, base: str, rel: str) -> str | None:
    """Return UTF-8 content, or None when the path is absent from the commit."""
    label = f"--base {base}, {rel}"

    def git(*args: str) -> bytes:
        try:
            return subprocess.run(
                ["git", "--literal-pathspecs", *args], cwd=root, check=True, capture_output=True
            ).stdout
        except subprocess.CalledProcessError as exc:
            detail = exc.stderr.decode("utf-8", errors="replace").strip()
            raise TopicBaseError(f"Cannot read {label}: git {args[0]} failed: {detail}") from exc
        except OSError as exc:
            raise TopicBaseError(f"Cannot read {label}: {exc}") from exc

    # A successful tree lookup with no entry is the only missing-file case.
    entry = git("ls-tree", "--full-tree", "-z", "--end-of-options", f"{base}^{{commit}}", "--", rel)
    if not entry:
        return None
    _, kind, oid, _ = entry.split(maxsplit=3)
    if kind != b"blob":
        raise TopicBaseError(f"Cannot read {label}: expected a blob, found {kind.decode('ascii')}")
    content = git("cat-file", "blob", oid.decode("ascii"))
    try:
        return content.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise TopicBaseError(f"Cannot read {label}: invalid UTF-8") from exc
