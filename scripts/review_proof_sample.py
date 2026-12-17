"""Executable example over an existing public theorem; never a ledger entry.

Collect first with review_proof_version.py --sample, then render with this file.
The bare-main graph stays unverified for reuse without the binding integration.
"""
from __future__ import annotations

import argparse
from pathlib import Path

import build_review as review

THEOREM = "CnLaw.Semantics.BlackSoil.ban_iff"
PROOF = "CnLaw/Semantics/Ecology/BlackSoil/Trade.lean"


BOUND_PROOF = "CnLaw/Semantics/CivilCommercial/Contracts/FixedPriceAdjustment.lean"
BOUND_THEOREM = "CnLaw.Semantics.FixedPriceAdjustment.hardship_substantive_iff"


def sample_data(root=review.ROOT, *, bound=False):
    if bound:
        if not (Path(root) / BOUND_PROOF).is_file():
            raise ValueError("the bound example source is unavailable")
        row = dict(id="sample-hardship", edition="compiled-public-example/1", dep="民商法",
                   title="公开编译样例：hardship_substantive_iff", headline="检查命题实际引用的解释与条文版本",
                   summary="本项只验证编译依赖，不是正式账本题、法律判断或复核意见。",
                   proof=BOUND_PROOF, theorems=[BOUND_THEOREM], aliases=[], other=[],
                   evidence=dict(files=[BOUND_PROOF], theorems=[BOUND_THEOREM], sources=[["example", "sample-hardship"]]))
        row["key"] = review.question_key(row)
        return dict(groups=[[row], [], [], []], pilot=[row], edition=row["edition"],
                    date="2026-12-15", repo=review.REPO)
    if not (Path(root) / PROOF).is_file():
        raise ValueError("the public BlackSoil example source is unavailable")
    row = dict(id="sample-blacksoil-ban", edition="compiled-public-example/1", dep="生态环境法",
               title="公开编译样例：BlackSoil.ban_iff", headline="证明与已登记绑定的实际可达关系",
               summary="本项是可执行接口样例，不是正式账本题、法律判断或复核意见。",
               proof=PROOF, theorems=[THEOREM], aliases=[], other=[],
               evidence=dict(files=[PROOF], theorems=[THEOREM], sources=[["example", "sample-blacksoil-ban"]]))
    row["key"] = review.question_key(row)
    return dict(groups=[[row], [], [], []], pilot=[row], edition=row["edition"],
                date="2026-12-14", repo=review.REPO)


def main():
    from build_review_proof import build
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=review.ROOT)
    parser.add_argument("--proof-evidence", type=Path)
    parser.add_argument("--portable", type=Path, required=True)
    parser.add_argument("--require-known", action="store_true")
    parser.add_argument("--bound-sample", action="store_true")
    args = parser.parse_args()
    try:
        build(root=args.root, destination=args.portable, evidence_path=args.proof_evidence,
              data=sample_data(args.root, bound=args.bound_sample), require_known=args.require_known)
    except (OSError, ValueError, RuntimeError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
