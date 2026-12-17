"""Synthetic inputs only. No digest here is presented as compiler output."""
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import build_review as review
import review_impact as impact
import review_proof_version as proof


def source(registration="registered", edition="2026-03-17", article=1):
    return dict(registration=registration, law="fixture-only", title="Synthetic test source", edition=edition,
                article=article, suffix=0, paragraph="1", quotation="Fixture text")


def binding(name="Example.binding"):
    support = source(edition="2020-12-25", article=2)
    return dict(module="CnLaw.Fixture", declaration=name, kind="value", **source(), reading="declared",
                models=["Example.helper"], modelTypes=["Nat"], supporting=[support],
                readingDetail=dict(methods=["literal"], conclusion="Fixture conclusion", scopeNote="Fixture scope",
                                   assumptions=[], externalFacts=[],
                                   supports=[dict(source=deepcopy(support), role="historicalText", scopeNote="Background only")]))


def fixture():
    row = dict(id="main", edition="edition", dep="Test", title="Public fixture", headline="Question",
               summary="Unchanged material", proof="CnLaw/Fixture.lean", aliases=[], other=[],
               theorems=["Example.main", "Example.support"],
               evidence=dict(files=["CnLaw/Fixture.lean"], sources=[["scan", "main"]],
                             theorems=["Example.main", "Example.support"]))
    row["key"] = review.question_key(row)
    data = dict(groups=[[row], [], [], []], edition="edition", pilot=[row], date="test", repo=review.REPO)
    snapshot = impact.snapshot(data, "fixture-head")
    snapshot["declarations"] = {
        "Example.main": dict(type="a" * 64, value=None, deps=["Example.helper", "Example.binding"]),
        "Example.support": dict(type="b" * 64, value=None, deps=["Example.binding"]),
        "Example.helper": dict(type="a" * 64, value="c" * 64, deps=[]),
        "Example.binding": dict(type="a" * 64, value="f" * 64, deps=[]),
    }
    return data, snapshot, [binding()]


class SyntheticIndex:
    """A test-only stand-in for an available binding provider, never a codec."""
    def describe(self, roots, graph):
        return {"fixture": "independent of graph"}, []


def trusted_fixture(snapshot):
    return proof.Evidence(snapshot, SyntheticIndex(), gaps=(), root=Path(__file__).resolve().parents[2] / "tests/fixtures/review-proof",
                          origins={name:"CnLaw/Fixture.lean" for name in ("Example.main", "Example.support")})


class FixtureBindings:
    """Synthetic reachability-aware metadata, not the optional binding codec."""
    def __init__(self, rows):
        self.rows = deepcopy(rows)

    def describe(self, roots, graph):
        return {root: [row for row in self.rows if row["declaration"] in reached]
                for root, reached in roots.items()}, []


def replay_fixture():
    """D scenarios: question material is fixed; only reached evidence changes."""
    data, snapshot, bindings = fixture()
    cases = {}
    for label in ("before", "after", "source-edition", "reading", "relation", "unrelated", "same-graph", "unknown"):
        graph, rows = deepcopy(snapshot), deepcopy(bindings)
        if label == "after":
            graph["declarations"]["Example.helper"]["value"] = "d" * 64
        elif label == "source-edition":
            rows[0]["edition"] = "2027-01-01"
        elif label == "reading":
            rows[0]["readingDetail"]["assumptions"] = ["Synthetic extra premise"]
        elif label == "relation":
            graph["declarations"]["Example.binding"]["value"] = "e" * 64
        elif label == "unrelated":
            graph["declarations"]["Unrelated.binding"] = dict(type="a" * 64, value="b" * 64, deps=[])
            rows.append(binding("Unrelated.binding"))
        elif label == "same-graph":
            graph["head"] = "another-public-revision"
            graph["declarations"]["Example.main"]["deps"].reverse()
        elif label == "unknown":
            graph["declarations"] = None
        cases[label] = replace(trusted_fixture(graph), bindings=FixtureBindings(rows))
    return data, cases


def d_witnesses(version):
    """The same D witness matrix is consumed by Python and JavaScript."""
    return {label: dict(deepcopy(version), **change) for label, change in (
        ("valid", {}), ("coverage-empty", dict(coverage={})), ("coverage-null", dict(coverage=None)),
        ("sources-unverified", dict(coverage=dict(version["coverage"], sources="unverified"))),
        ("digest-mismatch", dict(observedDigest=("0" if version["digest"][0] != "0" else "1") * 64)),
        ("nonempty-gaps", dict(gaps=["source_unverified"])))}


def browser_fixture():
    data, cases = replay_fixture()
    result = {}
    for label, evidence in cases.items():
        page = proof.attach(data, evidence)
        page.update(practice=True, pilot=["main"], revision="fixture", reviewCenter="defects/index.html")
        result[label] = page
    for label, version in d_witnesses(result["before"]["groups"][0][0]["proofVersion"]).items():
        page = deepcopy(result["before"])
        page["groups"][0][0]["proofVersion"] = version
        result["D-" + label] = page
    return result
