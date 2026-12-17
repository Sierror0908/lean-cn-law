"""Per-question versions over supplied compiled graphs, with checkout validation.

The bare-main core depends only on main's impact codec. Optional binding support
is supplied by review_proof_bindings for compiled binding snapshots. A source
commit validates an input; it never enters a per-question evidence digest.
"""
from __future__ import annotations

import argparse
from copy import deepcopy
from dataclasses import dataclass, replace
import importlib.util
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile
from urllib.request import urlopen

import build_review as review
import review_impact as impact
from review_exchange import unique_fields

SCHEMA = "review-proof/2"
FORMAT = "review-proof-input/2"
REPOSITORY = "lean-cn-law/lean-cn-law"


def required(row):
    parts = [row, *row.get("other", []), *row.get("evidence", {}).get("extra", [])]
    return bool(row.get("evidence", {}).get("files") or row.get("evidence", {}).get("theorems") or
                any(p.get("proof") or p.get("supportFile") or p.get("theorems") or p.get("support") for p in parts))


def unknown(*gaps):
    return dict(schema=SCHEMA, state="unknown", digest=None, graphDigest=None, observedDigest=None,
                gaps=sorted(set(gaps)))


def extension():
    # No predecessor imports at all in the bare-main deployment.
    if importlib.util.find_spec("review_proof_bindings") is None:
        return None
    import review_proof_bindings
    return review_proof_bindings


def git_state(root):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(root), *args], stderr=subprocess.PIPE,
                                       text=True, encoding="utf-8").strip()
    return dict(head=git("rev-parse", "HEAD"), tree=git("rev-parse", "HEAD^{tree}"),
                clean=not git("status", "--porcelain", "--untracked-files=all"))


def check_source(snapshot, source, root):
    if not isinstance(source, dict) or set(source) != {"head", "tree", "clean", "public"}:
        return ["source_unverified"]
    if (source["clean"] is not True or any(not isinstance(source[k], str) or
            re.fullmatch(r"[0-9a-f]{40}", source[k]) is None for k in ("head", "tree"))):
        return ["collection_not_clean"]
    if snapshot is None or snapshot["head"] != source["head"]:
        return ["collection_source_mismatch"]
    if source["public"] is not None and not valid_public(source):
        return ["public_source_invalid"]
    if root is None:
        return ["checkout_unverified"]
    try:
        current = git_state(root)
    except (OSError, subprocess.SubprocessError):
        return ["checkout_unverified"]
    gaps = []
    if not current["clean"]:
        gaps.append("checkout_dirty")
    if any(current[k] != source[k] for k in ("head", "tree")):
        gaps.append("checkout_mismatch")
    return gaps


def valid_public(source):
    public = source.get("public") if isinstance(source, dict) else None
    return (isinstance(public, dict) and set(public) == {"repository", "revision"} and
            public["repository"] == REPOSITORY and public["revision"] == source.get("head") and
            isinstance(public["revision"], str) and re.fullmatch(r"[0-9a-f]{40}", public["revision"]) is not None)


@dataclass
class Evidence:
    snapshot: dict | None
    bindings: object = None
    source: dict | None = None
    gaps: tuple = ("source_unverified",)
    root: Path | None = None
    origins: dict | None = None


def loads(text):
    def invalid(value):
        raise ValueError(f"non-JSON constant: {value}")
    return json.loads(text, object_pairs_hook=unique_fields, parse_constant=invalid)


def decode_payload(payload, *, root=None):
    if isinstance(payload, dict) and payload.get("format") == "review-bindings-v1":
        adapter = extension()
        if adapter is None:
            return None, None, ["bindings_adapter_unavailable"]
        snapshot, bindings = adapter.decode(review.canonical(payload))
        return snapshot, adapter.Index(bindings, root=root), []
    return impact.decode(review.canonical(payload)), None, []


def read_evidence(path, *, root=None):
    payload = loads(Path(path).read_text(encoding="utf-8"))
    source, origins = None, None
    if isinstance(payload, dict) and payload.get("format") == FORMAT:
        if set(payload) not in ({"format", "source", "evidence", "sha256"},
                               {"format", "source", "evidence", "sha256", "origins"}):
            raise ValueError("invalid proof input envelope")
        checksum = payload.pop("sha256")
        if checksum != review.digest(review.canonical(payload)):
            raise ValueError("proof input checksum mismatch")
        origins = payload.get("origins")
        if origins is not None and (not isinstance(origins, dict) or
                any(not isinstance(k, str) or not k or not isinstance(v, str) or not v for k,v in origins.items())):
            raise ValueError("invalid declaration origins")
        source, payload = payload["source"], payload["evidence"]
    snapshot, bindings, gaps = decode_payload(payload, root=root)
    return Evidence(snapshot, bindings, source, tuple(gaps + check_source(snapshot, source, root)), root, origins)


def envelope(payload, source, origins=None):
    result = dict(format=FORMAT, source=source, evidence=payload)
    if origins is not None:
        result["origins"] = origins
    result["sha256"] = review.digest(review.canonical(result))
    return review.canonical(result) + "\n"


def coverage_parts(question):
    """Require attribution for every root; distinct parts may share roots."""
    covered_files, covered_roots, parts, gaps = set(), set(), [], []
    for part in [question["primary"], *question["other"]]:
        roots = sorted(set(part["support"]) | ({part["theorem"]} if part["theorem"] else set()))
        covered_roots.update(roots)
        if part["proof"] and not roots:
            gaps.append("part_without_roots:" + part["id"])
        if part["proof"] and roots:
            covered_files.add(part["proof"])
        if roots or part["proof"]:
            parts.append(dict(id=part["id"], file=part["proof"], roots=roots))
    gaps.extend("file_without_roots:" + name for name in sorted(set(question["files"]) - covered_files))
    gaps.extend("root_without_part:" + name for name in sorted(set(question["theorems"]) - covered_roots))
    return sorted(parts, key=review.canonical), gaps


class ProofFiles:
    """Check only referenced files, using the existing public-theorem inventory.

    The compiler establishes the root/type; this checks its explicit source
    declaration in the claimed file. Imports alone never establish ownership.
    """
    def __init__(self, root, origins=None):
        self.root = Path(root).resolve() if root is not None else None
        self.origins = origins
        self.files = {}

    def declarations(self, name):
        if name not in self.files:
            gap, names = None, []
            if self.root is None:
                gap = "proof_files_unverified"
            elif (not isinstance(name, str) or not name.endswith(".lean") or
                  "\\" in name or any(p in ("", ".", "..") for p in name.split("/")) or
                  not (name.startswith("CnLaw/") or name in ("CnLaw.lean", "Main.lean"))):
                gap = "proof_file_invalid:" + str(name)
            else:
                path = self.root
                for part in name.split("/"):
                    path = path / part
                    if path.is_symlink():
                        gap = "proof_file_invalid:" + name
                        break
                if gap is None:
                    try:
                        from sync_registry import scan_public_theorems_in_source
                        names = scan_public_theorems_in_source(path.read_text(encoding="utf-8"))
                    except (OSError, UnicodeError, ValueError):
                        gap = "proof_file_missing:" + name
            self.files[name] = names, gap
        return self.files[name]

    def check(self, parts):
        gaps = []
        for part in parts:
            if not part["file"]:
                gaps.append("root_file_unattributed:" + part["id"])
                continue
            names, gap = self.declarations(part["file"])
            if gap:
                gaps.append(gap)
            else:
                gaps.extend("root_not_owned:" + part["id"] + ":" + root
                            for root in part["roots"] if names.count(root) != 1)
                gaps.extend("root_module_unverified:" + root for root in part["roots"]
                            if self.origins is None or self.origins.get(root) != part["file"])
        return gaps


class Versions:
    def __init__(self, evidence=None):
        self.evidence = evidence or Evidence(None)
        if self.evidence.source is not None:
            self.evidence = replace(self.evidence, gaps=tuple(sorted(set(self.evidence.gaps) | set(
                check_source(self.evidence.snapshot, self.evidence.source, self.evidence.root)))))
        self.snapshot = self.evidence.snapshot
        self.graph = None
        self.closures, self.root_results, self.results = {}, {}, {}
        self.files = ProofFiles(self.evidence.root or getattr(self.evidence.bindings, "root", None), self.evidence.origins)
        if self.snapshot is not None:
            # Main and the pinned predecessor share this authoritative codec.
            impact.decode(impact.encode(self.snapshot))
            if self.snapshot["declarations"] is not None:
                self.graph = {name: dict(type=node["type"], value=node["value"], deps=sorted(set(node["deps"])))
                              for name, node in self.snapshot["declarations"].items()}

    def closure(self, root):
        if root not in self.closures:
            reached, missing, pending = set(), set(), [root]
            while pending:
                name = pending.pop()
                if name in reached or name in missing:
                    continue
                if name not in self.graph:
                    missing.add(name)
                else:
                    reached.add(name)
                    pending.extend(self.graph[name]["deps"])
            self.closures[root] = frozenset(reached), frozenset(missing)
        return self.closures[root]

    def material(self, question):
        roots = tuple(sorted(impact.roots(question)))
        parts, missing_parts = coverage_parts(question)
        missing_parts = sorted(set(missing_parts + self.files.check(parts)))
        cache_key = (roots, review.canonical(parts), tuple(missing_parts))
        if cache_key in self.results:
            return deepcopy(self.results[cache_key])
        if not roots:
            return unknown("no_resolved_roots", *missing_parts) if parts or question["files"] else dict(
                schema=SCHEMA, state="none", digest=None, graphDigest=None, observedDigest=None, gaps=[])
        if self.graph is None:
            return unknown("graph_unavailable", *missing_parts, *self.evidence.gaps)
        if roots not in self.root_results:
            base_gaps, reached_by_root = set(self.evidence.gaps), {}
            for root in roots:
                reached, missing = self.closure(root)
                reached_by_root[root] = reached
                base_gaps.update("unresolved_root:" + name for name in missing)
            reached = set().union(*reached_by_root.values())
            graph = dict(roots=list(roots), declarations={name: self.graph[name] for name in sorted(reached)})
            graph_digest = review.digest(review.canonical(graph))
            metadata = None
            binding_gaps = []
            if self.evidence.bindings is None:
                binding_gaps = ["bindings_unavailable"]
            else:
                metadata, binding_gaps = self.evidence.bindings.describe(reached_by_root, self.graph)
            base_gaps.update(binding_gaps)
            binding_digest = review.digest(review.canonical(metadata))
            self.root_results[roots] = graph_digest, binding_digest, frozenset(base_gaps), not binding_gaps
        graph_digest, binding_digest, base_gaps, bindings_verified = self.root_results[roots]
        gaps = set(base_gaps) | set(missing_parts)
        observed = review.digest(review.canonical(dict(schema=SCHEMA, graphDigest=graph_digest,
                                                       bindingDigest=binding_digest, parts=parts)))
        result = dict(schema=SCHEMA, state="unknown" if gaps else "known", digest=None if gaps else observed,
                      graphDigest=graph_digest, observedDigest=observed, gaps=sorted(gaps),
                      coverage=dict(graph="unverified" if self.evidence.gaps or any(g.startswith("unresolved_root:") for g in gaps) else "verified",
                                    files="unverified" if self.evidence.gaps or missing_parts else "verified",
                                    sources="verified" if not self.evidence.gaps and bindings_verified else "unverified"))
        self.results[cache_key] = result
        return deepcopy(result)

    def row(self, row):
        if not required(row):
            return None
        if self.snapshot is None:
            return unknown("graph_unavailable", *self.evidence.gaps)
        if row.get("edition") != self.snapshot["edition"]:
            return unknown("edition_mismatch")
        if "evidence" not in row or row["id"] not in self.snapshot["questions"]:
            return unknown("question_unavailable")
        material = review.evidence_material(row)
        if material != self.snapshot["questions"][row["id"]] or row.get("key") != review.question_key(row):
            return unknown("material_mismatch")
        return self.material(material)


def attach(data, evidence=None):
    result = deepcopy(data)
    engine = Versions(evidence) if evidence is not None else None
    for group in result["groups"]:
        for row in group:
            row.pop("proofVersion", None)
            row.pop("proofSource", None)
            if engine is not None and required(row):
                row["proofVersion"] = engine.row(row)
                if not engine.evidence.gaps and valid_public(evidence.source):
                    row["proofSource"] = deepcopy(evidence.source["public"])
    return result


def known_version(version):
    """Validate current evidence, not the historical five-field receipt."""
    return (isinstance(version, dict) and version.get("schema") == SCHEMA and
            version.get("state") == "known" and
            all(isinstance(version.get(k), str) and re.fullmatch(r"[0-9a-f]{64}", version[k])
                for k in ("digest", "observedDigest", "graphDigest")) and
            version["digest"] == version["observedDigest"] and version.get("gaps") == [] and
            isinstance(version.get("coverage"), dict) and
            all(version["coverage"].get(k) == "verified" for k in ("graph", "files", "sources")))


def basis(row):
    version = row.get("proofVersion")
    state = "unknown" if required(row) else "none"
    if state == "unknown" and known_version(version) and row.get("evidence"):
        parts, gaps = coverage_parts(review.evidence_material(row))
        if parts and not gaps and all(part["file"] for part in parts):
            state = "known"
    return dict(id=row["id"], key=row["key"], edition=row["edition"], state=state,
                proof=version["digest"] if state == "known" else None)


def collect_evidence(root, output, *, sample=False, bindings=False, verify_public=False):
    """Fresh compilation bracketed by clean checkout checks; no stamp-old-file API."""
    from verify import lean_cmd
    root, output = Path(root).resolve(), Path(output).resolve()
    if output.is_relative_to(root):
        raise ValueError("write proof evidence outside the checkout")
    if output.exists():
        raise FileExistsError(output)
    before = git_state(root)
    if not before["clean"]:
        raise ValueError("collection requires a clean checkout, including untracked files")
    data = None
    if sample:
        from review_proof_sample import sample_data
        data = sample_data(root, bound=sample == "bound")
    with tempfile.TemporaryDirectory() as temp:
        target = Path(temp) / "collected.json"
        adapter = extension() if bindings else None
        if bindings and adapter is None:
            raise ValueError("binding integration is unavailable; collect the main graph without --bindings")
        if adapter is not None:
            command, input_text = adapter.collection(root, target, data, before["head"])
        elif data is None:
            command = [sys.executable, str(root / "scripts/review_impact.py"), "snapshot", "--lean", "-o", str(target)]
            input_text = None
        else:
            code = ("import sys,json;from pathlib import Path;sys.path.insert(0,sys.argv[1]+'/scripts');"
                    "import review_impact;data=json.load(sys.stdin);"
                    "Path(sys.argv[2]).write_text(review_impact.encode(review_impact.snapshot(data,sys.argv[3],lean=True)),encoding='utf-8')")
            command = [sys.executable, "-c", code, str(root), str(target), before["head"]]
            input_text = review.canonical(data)
        subprocess.run(lean_cmd(shlex.join(command)), cwd=root, input=input_text, text=True, encoding="utf-8", check=True)
        payload = loads(target.read_text(encoding="utf-8"))
    after = git_state(root)
    if before != after or not after["clean"]:
        raise ValueError("checkout changed during compilation; evidence discarded")
    snapshot, index, gaps = decode_payload(payload, root=root)
    if gaps or snapshot is None or snapshot["head"] != before["head"]:
        raise ValueError("collector output does not match the clean source checkout")
    requested = sorted({name for q in snapshot["questions"].values() for name in impact.roots(q)})
    modules = sorted({"CnLaw"} | {r["module"] for r in getattr(index, "raw", [])})
    script = Path(__file__).resolve().parents[1] / "CnLawNormVerify/ReviewProofOrigins.lean"
    result = subprocess.run(lean_cmd("lake env lean --run " + shlex.quote(str(script))), cwd=root,
                            input=review.canonical(dict(roots=requested, modules=modules)),
                            text=True, encoding="utf-8", capture_output=True, check=True)
    owners = loads(result.stdout)
    if not isinstance(owners, dict) or any(k not in requested or not isinstance(v, str) or not v for k,v in owners.items()):
        raise ValueError("invalid compiled declaration origins")
    origins = {k:v.replace(".", "/")+".lean" for k,v in owners.items()}
    if git_state(root) != before:
        raise ValueError("checkout changed during origin collection; evidence discarded")
    public = None
    if verify_public:
        # Explicit public read only; never send notes or perform external writes.
        with urlopen(f"https://api.github.com/repos/{REPOSITORY}/git/commits/{before['head']}", timeout=20) as response:
            remote = loads(response.read().decode("utf-8"))
        if remote.get("sha") != before["head"]:
            raise ValueError("public commit could not be verified")
        public = dict(repository=REPOSITORY, revision=before["head"])
    source = dict(before, public=public)
    with output.open("x", encoding="utf-8", newline="\n") as file:
        file.write(envelope(payload, source, origins))
    return source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=review.ROOT)
    parser.add_argument("--output", "-o", type=Path, required=True)
    parser.add_argument("--bindings", action="store_true", help="include registered bindings and verified source witnesses")
    examples = parser.add_mutually_exclusive_group()
    examples.add_argument("--bound-sample", action="store_const", const="bound", dest="sample",
                          help="compile a theorem directly using a registered Civil Code binding")
    examples.add_argument("--sample", action="store_true", help="compile the real public BlackSoil.ban_iff example")
    parser.add_argument("--verify-public", action="store_true", help="verify the exact source commit through public GitHub")
    args = parser.parse_args()
    try:
        source = collect_evidence(args.root, args.output, sample=args.sample, bindings=args.bindings,
                                  verify_public=args.verify_public)
        print(review.canonical(source))
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
