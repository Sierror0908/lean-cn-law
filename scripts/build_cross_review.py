"""Build the public cross-review workspace from published CLI batches."""
from __future__ import annotations

from collections import Counter
from hashlib import sha256
import json
import re
import sys

import review_exchange as exchange
from cross_review import SCHEMA, TOOL, invalid_constant, merge, question_batch, text


BATCH_ROOT = "docs/review/cross-review"
BATCH_LIMIT = 1_000_000
INDEX_LIMIT = 5_000_000
PROMPTS_LIMIT = 64_000
PROMPT_LENGTH = 120
SLUG = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")
SHA256 = re.compile(r"[0-9a-f]{64}")
SOURCE = re.compile(r"([a-zA-Z0-9]+(?:-[a-zA-Z0-9]+)*)/([a-zA-Z0-9_.-]{1,100})@([a-fA-F0-9]{40})")
REPLAY_FIELDS = {"schema", "python", "round", "participants", "import_tool", "sha256", "annotations"}
DIGEST_FIELDS = {"questions", "annotations", "results"}
STYLESHEET = "cross-review.css"
SCRIPTS = ("cross-comments.js", "cross-records.js", "cross-stats.js", "cross-tree.js",
           "cross-pitfalls.js", "cross-review.js")
canonical = exchange.build_review.canonical


def github_source(value):
    match = SOURCE.fullmatch(value)
    if not match or len(match[1]) > 39 or match[2] in {".", ".."}:
        raise ValueError("use OWNER/REPO@ followed by a full 40-digit GitHub commit SHA")
    owner, repo, commit = match.groups()
    return f"{owner}/{repo}@{commit.lower()}"


def jsonl_bytes(rows):
    return ("\n".join(map(canonical, rows)) + "\n").encode("utf-8")


def read_prompts(path, questions):
    """Read optional display text bound to the exact question material."""
    try:
        with path.open("rb") as stream:
            raw = stream.read(PROMPTS_LIMIT + 1)
    except FileNotFoundError:
        return None
    try:
        if len(raw) > PROMPTS_LIMIT:
            raise ValueError(f"exceeds {PROMPTS_LIMIT:,} bytes")
        if b"\r" in raw or raw.startswith(b"\xef\xbb\xbf"):
            raise ValueError("use UTF-8 with LF line endings and no BOM")
        prompts = json.loads(raw.decode("utf-8"), object_pairs_hook=exchange.unique_fields,
                             parse_constant=invalid_constant)
        if not isinstance(prompts, dict) or not prompts:
            raise ValueError("expected a non-empty object of question keys and prompts")
        key_counts = Counter(question["key"] for question in questions)
        for key, prompt in prompts.items():
            if not key_counts[key]:
                raise ValueError("unknown or stale question key")
            if key_counts[key] > 1:
                raise ValueError("ambiguous question key")
            if (not text(prompt) or prompt != prompt.strip() or len(prompt) > PROMPT_LENGTH
                    or not prompt.isprintable()):
                raise ValueError(f"expected a non-empty single-line prompt up to {PROMPT_LENGTH} characters")
        return prompts
    except (ValueError, RecursionError) as exc:
        raise ValueError(f"{path.name}: {exc}") from exc


def read_batch(path):
    question_path = path / "questions.jsonl"
    replay_path = path / "replay.json"
    if question_path.stat().st_size + replay_path.stat().st_size > BATCH_LIMIT:
        raise ValueError(f"questions and replay exceed {BATCH_LIMIT:,} bytes")
    questions_raw = question_path.read_bytes()
    replay_raw = replay_path.read_bytes()
    replay = json.loads(replay_raw.decode("utf-8"), object_pairs_hook=exchange.unique_fields,
                        parse_constant=invalid_constant)
    if (not isinstance(replay, dict) or replay.keys() != REPLAY_FIELDS
            or replay["schema"] != SCHEMA or replay["import_tool"] != TOOL
            or not text(replay["python"])):
        raise ValueError("invalid replay schema or metadata")
    roster, round_number, annotations = replay["participants"], replay["round"], replay["annotations"]
    if (not isinstance(roster, list) or not all(isinstance(item, str) for item in roster)
            or type(round_number) is not int or not isinstance(annotations, list)):
        raise ValueError("invalid replay roster, round or annotations")
    digests = replay["sha256"]
    if (not isinstance(digests, dict) or digests.keys() != DIGEST_FIELDS
            or not all(isinstance(value, str) and SHA256.fullmatch(value) for value in digests.values())):
        raise ValueError("invalid replay digests")
    if sha256(questions_raw).hexdigest() != digests["questions"]:
        raise ValueError("questions SHA-256 mismatch")
    if b"\r" in questions_raw or b"\r" in replay_raw or questions_raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError("publish UTF-8 with LF line endings and no BOM")
    # Replay stores annotation objects. The original annotation JSONL byte
    # digest remains producer metadata even when these objects can be replayed.
    results, _ = merge(questions_raw, jsonl_bytes(annotations), roster, round_number)
    if sha256(jsonl_bytes(results)).hexdigest() != digests["results"]:
        raise ValueError("recomputed results SHA-256 mismatch")
    questions = list(question_batch(questions_raw).values())
    batch = dict(id=path.name, demo=path.name.startswith("demo-"), sha256=sha256(replay_raw).hexdigest(),
                 questions=questions, replay=replay)
    prompts = read_prompts(path / "prompts.json", questions)
    if prompts is not None:
        batch["prompts"] = prompts
    return batch


def collect_batches(root, data, portable=False, source=None):
    """Keep complete batches of current exported questions, listing stale slugs separately."""
    directory = root / BATCH_ROOT
    paths = list(directory.iterdir()) if directory.is_dir() else []
    batches, stale = [], []
    for path in sorted(paths, key=lambda path: (path.name.startswith("demo-"), path.name)):
        if not path.is_dir():
            continue
        if len(path.name) > 48 or not SLUG.fullmatch(path.name):
            raise ValueError(f"{path.relative_to(root)}: invalid cross-review batch slug")
        try:
            batches.append(read_batch(path))
        except (OSError, ValueError) as exc:
            raise ValueError(f"{path.relative_to(root)}: {exc}") from exc
    needed = {packet["id"] for batch in batches for packet in batch["questions"]}
    current = {packet["id"]: canonical(packet) for packet in exchange.packets(data)
               if packet["id"] in needed}
    available = []
    for batch in batches:
        if any(current.get(packet["id"]) != canonical(packet) for packet in batch["questions"]):
            stale.append(batch["id"])
        else:
            available.append(batch)
    payload = dict(portable=portable, batches=available, stale=stale)
    if source is not None:
        payload["source"] = github_source(source)
    return payload


def render(root, raw, lang, portable=False):
    en = lang == "en"
    prefix = "../" if en else ""
    title = "Cross-review workspace" if en else "交叉复核工作台"
    snapshot = raw.replace("<", r"\u003c")
    assets = root / "site/assets"
    if portable:
        stylesheet = (assets / STYLESHEET).read_text(encoding="utf-8")
        style = f"<style>{stylesheet}</style>"
    else:
        style = f'<link rel="stylesheet" href="{prefix}assets/{STYLESHEET}">'
    scripts = []
    for name in SCRIPTS:
        if portable:
            script = (assets / name).read_text(encoding="utf-8")
            script = re.sub(r"</script", lambda match: "<\\/" + match[0][2:], script, flags=re.IGNORECASE)
            scripts.append(f"<script>{script}</script>")
        else:
            scripts.append(f'<script src="{prefix}assets/{name}"></script>')
    noscript = "Enable JavaScript to view cross-review batches." if en else "请启用 JavaScript 查看交叉复核批次。"
    script_tags = "\n".join(scripts)
    return f"""<!doctype html>
<html lang="{'en' if en else 'zh-CN'}">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title} · LEAN-CHINA-LAW</title>
{style}
</head>
<body>
<div id="cross-review"></div>
<noscript>{noscript}</noscript>
<script type="application/json" id="cross-data">{snapshot}</script>
{script_tags}
</body>
</html>
"""


def render_outputs(root, data, destination=None, source=None):
    portable = destination is not None
    if source is not None and not portable:
        raise ValueError("--cross-source requires --portable")
    for name in (STYLESHEET, *SCRIPTS):
        if not (root / "site/assets" / name).is_file():
            raise ValueError(f"missing cross-review asset: {name}")
    payload = collect_batches(root, data, portable=portable, source=source)
    if payload["stale"]:
        print("Warning: stale cross-review batches: " + ", ".join(payload["stale"]), file=sys.stderr)
    raw = canonical(payload)
    if len(raw.encode("utf-8")) + 1 > INDEX_LIMIT:
        raise ValueError(f"cross-review index exceeds {INDEX_LIMIT:,} bytes")
    output = destination if portable else root / "site"
    for lang in ("zh", "en"):
        page = render(root, raw, lang, portable)
        directory = output / "en" if lang == "en" else output
        yield directory / "cross-review.html", page
    if not portable:
        yield output / "cross-review-index.json", raw + "\n"
