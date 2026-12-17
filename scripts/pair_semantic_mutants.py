"""Pair complete mutation inventories across two source trees before sampling.

Usage: python scripts/pair_semantic_mutants.py OLD NEW CnLaw/...lean [...]
Output is JSON. Matching is a review aid, never a proof of semantic equivalence.
Repeated edits are numbered in source order. Inspect moved or repeated branches.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path, PureWindowsPath

from semantic_mutation_check import generate_mutants_for_source


def inventory(source, module):
    """Keep location evidence separate from the cross-revision key."""
    _, mutants = generate_mutants_for_source(source, module)
    lines = source.split("\n")
    counts = Counter()
    entries = {}
    for edit in sorted(mutants, key=lambda m: m.start_offset):
        kind = (edit.decl_name, edit.operator, edit.sub_operator, edit.original, edit.replacement)
        counts[kind] += 1
        key = (*kind, counts[kind])
        entries[key] = dict(line=edit.line, offset=edit.start_offset, fingerprint=edit.fingerprint,
                            text=lines[edit.line - 1].strip())
    return entries


def pair_module(module, before, after):
    left, right = (inventory(source, module) for source in (before, after))
    if left.keys() != right.keys():
        raise ValueError(f"{module}: inventory changed, removed={sorted(left.keys() - right.keys())}, "
                         f"added={sorted(right.keys() - left.keys())}")
    pairs = []
    for key, old in left.items():
        new = right[key]
        if old["text"] != new["text"]:
            raise ValueError(f"{module}: inspect changed line {old['line']} -> {new['line']} for {key}")
        name, operator, sub, original, replacement, ordinal = key
        pairs.append(dict(declaration=name, operator=operator, sub_operator=sub, original=original,
                          replacement=replacement, ordinal=ordinal, before=old, after=new))
    return dict(module=module, before_sha256=hashlib.sha256(before.encode()).hexdigest(),
                after_sha256=hashlib.sha256(after.encode()).hexdigest(), pairs=pairs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("modules", nargs="+", type=Path)
    args = parser.parse_args()
    if len(set(args.modules)) != len(args.modules):
        parser.error("duplicate module")
    result = []
    for path in args.modules:
        windows_path = PureWindowsPath(path.as_posix())
        if windows_path.anchor or ".." in windows_path.parts or path.suffix != ".lean":
            parser.error(f"expected a relative Lean source path: {path}")
        try:
            texts = [(root / path).read_bytes().decode("utf-8") for root in (args.before, args.after)]
            result.append(pair_module(path.as_posix(), *texts))
        except (OSError, ValueError) as error:
            parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
