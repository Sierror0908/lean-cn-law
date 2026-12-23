"""Report date and edition evidence gaps for citations in one pinned paragraph."""

import argparse
from bisect import bisect_right
import json
from pathlib import Path
import re
import sys

from dated_references import day_key
from edition_history import validate_history
from norm_sources import CorpusIndex, Position, ROOT
from parsers import CLAUSE_GROUP_RE, CROSS_STATUTE_PREFIXES, NUMERAL, article_parts, extract_refs_for_corpus


DEEP_QUALIFIER = rf"第(?:{NUMERAL}|（{NUMERAL}）|\({NUMERAL}\))(?:项|子项|目)"
DEEP_IN_MENTION = re.compile(DEEP_QUALIFIER)
DEEP_AFTER_MENTION = re.compile(rf"\s*{DEEP_QUALIFIER}")
REASONS_ZH = {
    "historical_edition_end_date": "已定位历史版本，尚缺该版的终止日期。",
    "unique_target_edition_for_document_number": "引文文号尚无法对应到唯一的库内版本。",
    "target_provision_in_named_edition": "已定位文号所指版本，尚缺被引条款的位置。",
    "unique_target_edition_at_source_start": "来源版本生效时对应的目标版本尚不能唯一确定。",
    "target_provision_at_source_start": "尚未在来源生效时对应的目标版本中定位到被引条款。",
    "provision_mapping": "该修法事件尚缺被引条款在修法前后的对应关系。",
    "unique_provision_successor": "该修法事件记录了多个后续条款，尚无法确定单一对应位置。",
}


def locate_supported_mention(raw, spans, words):
    """Find a literal article/paragraph mention without widening a deeper one."""
    if DEEP_IN_MENTION.search(words):
        return None
    for start, stop in spans:
        offset = raw.find(words, start, stop)
        while offset >= 0:
            if not DEEP_AFTER_MENTION.match(raw, offset + len(words), stop):
                return offset
            # The parser can return the same prefix for a qualified and an
            # unqualified occurrence in the same paragraph.
            offset = raw.find(words, offset + len(words), stop)
    return None


def describe_position(index, position):
    edition, article, suffix, path = position
    meta = index.meta[edition]
    provision = index.articles.get((edition, article, suffix))
    line = None
    if provision is not None:
        if len(path) > 1:
            spans = index.excerpts((edition, article, suffix)).get(path, [])
            if spans:
                _, offsets = index.line_data[provision.source_file]
                line = bisect_right(offsets, spans[0][0])
        elif path:
            line = next((p.line_no for p in provision.paragraphs if p.para_no == path[0]), None)
        else:
            line = provision.line_no
    return {
        "edition": edition,
        "sha256": meta["sha256"],
        "article": article,
        "suffix": suffix,
        "path": list(path),
        "file": provision.source_file if line is not None else None,
        "line": line,
        "source_url": meta["source_url"],
    }


def describe_edition_position(index, position, endings):
    edition = position[0]
    return {
        **describe_position(index, position),
        "document_number": index.meta[edition].get("document_number"),
        "effective_date": index.meta[edition]["effective_date"],
        "recorded_end_date": endings[edition]["effective"] if edition in endings else None,
    }


def provision_ended(index, position, day):
    edition, article, suffix, path = position
    for length in range(len(path) + 1):
        window = index.windows.get((edition, 1, article, suffix, path[:length]))
        if window is not None and window[1][0] <= day:
            return True
    return False


def change_position(row):
    edition, article, suffix, path = row
    return edition, article, suffix, tuple(path)


def date_gap(index, position):
    return {
        "code": "date_evidence_missing",
        "reason": "The historical edition is identified, but its end date is unrecorded.",
        "missing": "historical_edition_end_date",
        "position": describe_position(index, position),
        "effective_date": index.meta[position[0]]["effective_date"],
    }


def version_gap(missing, reason, **details):
    return {"code": "target_edition_unresolved", "reason": reason, "missing": missing, **details}


def named_target_gap(index, target, family, starts, endings, document_number, query_day):
    matches = [
        edition for edition in family if index.meta[edition].get("document_number") == document_number
    ]
    if len(matches) != 1:
        return version_gap(
            "unique_target_edition_for_document_number",
            "The cited document number does not identify one registered target edition.",
            candidate_editions=matches,
        )
    edition, = matches
    position = (edition, *target[1:])
    if describe_position(index, position)["line"] is None:
        return version_gap(
            "target_provision_in_named_edition",
            "The cited provision is not located in the identified edition.",
            edition=edition,
        )
    if (starts[edition] <= query_day and not provision_ended(index, position, query_day)
            and index.meta[edition].get("historical_edition_of") and edition not in endings):
        return date_gap(index, position)
    return None


def target_gap(index, target, family, starts, endings, anchor, query_day, trace):
    # Compare the editions recorded at the source's start and on the query day.
    # The number printed in the source is a lookup clue at the first date only.
    eligible = [
        edition for edition in family
        if starts[edition] <= anchor
        and (edition not in endings or anchor < day_key(endings[edition]["effective"]))
    ]
    if len(eligible) != 1:
        return version_gap(
            "unique_target_edition_at_source_start",
            "The records do not identify one target edition at the source edition's start.",
            candidate_editions=eligible,
        )
    position = (eligible[0], *target[1:])
    if describe_position(index, position)["line"] is None:
        return version_gap(
            "target_provision_at_source_start",
            "The cited article or paragraph is not located in the edition recorded at the source's start.",
            edition=position[0],
        )
    while True:
        trace.append(position)
        edition = position[0]
        event = endings.get(edition)
        if provision_ended(index, position, query_day):
            return None
        if event is None:
            if index.meta[edition].get("historical_edition_of"):
                return date_gap(index, position)
            return None
        cutoff = day_key(event["effective"])
        if cutoff > query_day:
            return None
        if event["kind"] != "amendment":
            return None
        changes = [
            change for change in event["changes"]
            if position in map(change_position, change["from"])
        ]
        if not changes:
            return version_gap(
                "provision_mapping",
                "The amendment has no mapping for the cited provision at the requested scope.",
                event_id=event["event_id"], from_position=describe_position(index, position),
            )
        successors = {
            change_position(successor) for change in changes for successor in change["to"]
        }
        if not successors:  # The event explicitly records removal.
            return None
        if len(successors) != 1:
            return version_gap(
                "unique_provision_successor",
                "The recorded changes map the provision to multiple successors.",
                event_id=event["event_id"], from_position=describe_position(index, position),
                successors=[describe_position(index, successor) for successor in sorted(successors)],
            )
        position = next(iter(successors))


def query(root, source, article, suffix, paragraph, as_of):
    from corpus_manifest import load_corpus_manifest

    query_day = day_key(as_of)
    index = CorpusIndex(root)
    manifest = load_corpus_manifest(root)
    events = json.loads((root / "corpus/edition_events.json").read_text(encoding="utf-8"))
    entries = list(index.meta.values())
    archived = manifest.get("historical_editions", [])
    instruments = {entry["id"]: entry["id"] for entry in manifest["corpora"]}
    for entry in archived:
        if entry["historical_edition_of"] not in instruments:
            raise ValueError(f"Unknown instrument for historical edition {entry['id']!r}")
    instruments.update((entry["id"], entry["historical_edition_of"]) for entry in archived)
    articles = {edition: list(provisions.values()) for edition, provisions in index.parsed.items()}
    validate_history(entries, archived, articles, events)
    for edition, provisions in index.parsed.items():
        if not provisions:
            raise ValueError(f"No parsed provisions in edition {edition!r}")
    starts = {entry["id"]: day_key(entry["effective_date"]) for entry in entries}
    endings = {edition: event for event in events for edition in event["old_editions"]}
    origin = (source, article, suffix, (paragraph,))
    if source not in index.meta:
        raise ValueError(f"Unknown source edition: {source!r}")
    spans = index.locate(Position(source, index.meta[source]["sha256"], article, suffix, (paragraph,)), "source")
    source_info = describe_position(index, origin)
    source_info["effective_date"] = index.meta[source]["effective_date"]
    source_end = endings.get(source)
    source_info["recorded_end_date"] = source_end["effective"] if source_end else None
    result = {"as_of": as_of, "source": source_info, "gaps": []}
    if (query_day < starts[source] or provision_ended(index, origin, query_day)
            or (source_end and day_key(source_end["effective"]) <= query_day)):
        return result

    source_end_missing = bool(index.meta[source].get("historical_edition_of")) and source not in endings
    inventories = {
        edition: provisions for edition, provisions in index.parsed.items()
        if edition == source or not index.meta[edition].get("historical_edition_of")
    }
    source_file = source_info["file"]
    raw = index.raw[source_file]
    _, offsets = index.line_data[source_file]
    seen = set()
    for ref in extract_refs_for_corpus(inventories, preserve_mentions=True):
        if (ref.is_external or ref.source_law_id != source or ref.target_law_id not in instruments
                or article_parts(ref.source_article) != (article, suffix) or ref.source_para != paragraph):
            continue
        match = CLAUSE_GROUP_RE.fullmatch(ref.words)
        if not ref.resolved and (match is None or match["statute"] not in CROSS_STATUTE_PREFIXES):
            continue
        literal = locate_supported_mention(raw, spans, ref.words)
        if literal is None:
            continue
        target = (
            ref.target_law_id, *article_parts(ref.target_article),
            () if ref.target_para is None else (ref.target_para,),
        )
        key = (target, ref.words)
        if key in seen:
            continue
        seen.add(key)
        instrument = instruments[target[0]]
        family = sorted(edition for edition, owner in instruments.items() if owner == instrument)
        editions = [describe_edition_position(index, (edition, *target[1:]), endings) for edition in family]
        if not any(record["line"] is not None for record in editions):
            continue
        document_number = match["document_number"] if match else None
        trace = []
        if source_end_missing:
            gap = {**date_gap(index, origin), "endpoint": "source"}
        elif target[0] == source and document_number is None:
            # A self-reference is already pinned to the same snapshot.
            continue
        else:
            if document_number is None:
                gap = target_gap(index, target, family, starts, endings, starts[source], query_day, trace)
            else:
                gap = named_target_gap(index, target, family, starts, endings, document_number, query_day)
            if gap is None:
                continue
            gap["endpoint"] = "target"
        involved = set(family) | {source} | {position[0] for position in trace}
        result["gaps"].append({
            **gap,
            "status_zh": "待查",
            "reason_zh": REASONS_ZH[gap["missing"]],
            "citation": {"text": ref.words, "line": bisect_right(offsets, literal),
                         "document_number": document_number},
            "parsed_target": describe_position(index, target),
            "editions": editions,
            "trace": [describe_edition_position(index, position, endings) for position in trace],
            "events": sorted(
                (event for event in events if involved.intersection(event["old_editions"] + event["new_editions"])),
                key=lambda event: (event["effective"], event["event_id"]),
            ),
        })
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", required=True, help="Pinned source edition ID from corpus/manifest.json")
    parser.add_argument("--article", type=int, required=True, help="Source article number")
    parser.add_argument("--suffix", type=int, default=0, help="Inserted article suffix, if any")
    parser.add_argument("--paragraph", type=int, required=True, help="Source paragraph number, starting at 1")
    parser.add_argument("--as-of", required=True, help="Review date in YYYY-MM-DD format")
    parser.add_argument("--root", type=Path, default=ROOT, help="Root of a checked corpus")
    args = parser.parse_args()
    if args.article < 0 or args.suffix < 0 or args.paragraph < 1:
        parser.error("article and suffix must be nonnegative and paragraph must be positive")
    try:
        result = query(args.root, args.source, args.article, args.suffix, args.paragraph, args.as_of)
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.exit(2, f"{parser.prog}: {error}\n")
    payload = json.dumps(result, ensure_ascii=False, sort_keys=True, indent=2)
    sys.stdout.buffer.write((payload + "\n").encode("utf-8"))


if __name__ == "__main__":
    main()
