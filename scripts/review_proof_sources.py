"""Check selected binding quotations against existing pinned corpus editions.

No network, corpus edits, invented editions, Norm-as-text substitution, or
current-validity inference. Only referenced corpus entries are parsed/cached.
"""
from datetime import date
from pathlib import Path
import re

from corpus_checksums import read_verified_corpus
from norm_sources import indexed_excerpts
from parsers import article_parts, parse_china_law_dir, parse_single_markdown


class Sources:
    def __init__(self, root, laws):
        from review_proof_version import loads
        self.root, self.laws = Path(root) if root is not None else None, laws
        self.entries, self.cache, self.results = None, {}, {}
        if self.root is not None:
            try:
                manifest = loads((self.root/"corpus/manifest.json").read_text(encoding="utf-8"))
                entries = manifest["corpora"] + manifest.get("historical_editions", [])
                if len({e["id"] for e in entries}) != len(entries):
                    raise ValueError("duplicate corpus identity")
                self.entries = entries
            except (OSError, ValueError, KeyError, TypeError):
                pass

    def parsed(self, entry):
        key = entry["id"]
        if key not in self.cache:
            try:
                verified = read_verified_corpus(self.root, entry)
                path = self.root/entry["local_file"]
                kind = entry.get("format", "single_md")
                if kind in ("single_md", "enumerated_md"):
                    articles = parse_single_markdown(key, path, entry["local_file"],
                        source_bytes=verified[entry["local_file"]], enumerated=kind == "enumerated_md")
                elif kind == "per_article_dir":
                    articles = parse_china_law_dir(key, path, rel_root=self.root)
                else:
                    raise ValueError("unverified corpus format")
                result = {}
                for article in articles:
                    identity = article_parts(article.article_no)
                    if identity in result:
                        raise ValueError("duplicate article")
                    raw = verified[article.source_file].decode("utf-8")
                    lines = raw.splitlines(keepends=True)
                    offsets, offset = [], 0
                    for line in lines:
                        offsets.append(offset)
                        offset += len(line)
                    result[identity] = raw, indexed_excerpts(article, raw, lines, offsets)
                self.cache[key] = result
            except (OSError, ValueError, KeyError, TypeError):
                self.cache[key] = None
        return self.cache[key]

    def describe(self, source):
        """Return the checked clause content witness and gaps, never a file digest.

        Preserve source order within a selected clause; offsets and other clauses
        do not enter its digest. The full-file pin is still validated above.
        """
        from build_review import canonical, digest
        key = canonical({k:source[k] for k in ("law", "edition", "article", "suffix", "paragraph", "quotation")})
        if key in self.results:
            return self.results[key]
        gaps, witness = [], None
        try:
            if date.fromisoformat(source["edition"]).isoformat() != source["edition"]:
                raise ValueError()
        except ValueError:
            gaps.append("source_edition_invalid")
        if re.fullmatch(r"[1-9][0-9]*(?:\.[1-9][0-9]*)*", source["paragraph"]) is None:
            gaps.append("source_paragraph_invalid")
        law = self.laws.get(source["law"]) if self.laws is not None else None
        entries = []
        if law is not None and self.entries is not None:
            path = law.get("mirror_path")
            current = [e for e in self.entries if isinstance(path, str) and path and e.get("china_law_path") == path]
            ids = {e["id"] for e in current}
            entries = current + [e for e in self.entries if e.get("historical_edition_of") in ids and e not in current]
        if not entries:
            gaps.append("source_corpus_unavailable:" + source["law"])
        else:
            # The pinned corpus amended_date identifies this text's edition;
            # effective/enacted dates of another text are not alternative keys.
            candidates = [e for e in entries if e.get("amended_date") == source["edition"]]
            if not candidates:
                gaps.append("source_edition_unverified")
            elif not gaps:
                # A single edition may span multiple books. Every shard must
                # verify before article identity can establish uniqueness.
                books = [self.parsed(entry) for entry in candidates]
                identity = (source["article"], source["suffix"])
                matches = [book[identity] for book in books if book is not None and identity in book]
                if any(book is None for book in books):
                    gaps.append("source_corpus_invalid")
                elif len(matches) > 1:
                    gaps.append("source_article_ambiguous")
                else:
                    article = matches[0] if matches else None
                    path = tuple(map(int, source["paragraph"].split(".")))
                    if article is None or path not in article[1]:
                        gaps.append("source_position_unverified")
                    elif not source["quotation"] or not any(source["quotation"] in article[0][start:stop]
                                                           for start, stop in article[1][path]):
                        gaps.append("source_quote_mismatch")
                    else:
                        segments = [article[0][start:stop] for start, stop in article[1][path]]
                        witness = {k:source[k] for k in ("law", "edition", "article", "suffix", "paragraph")}
                        witness["contentDigest"] = digest(canonical(segments))
        self.results[key] = witness, tuple(gaps)
        return self.results[key]

    def check(self, source):
        return self.describe(source)[1]
