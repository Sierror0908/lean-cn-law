# How multiple persons share liability: boundaries of Civil Code Arts. 177–178 on several and joint liability

[中文](../../../topics/civil-commercial/civil-joint-several-liability.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilJointSeveralLiability.lean) · [Mapping](../../mapping/civil-commercial/civil-joint-several-liability.md)

When two or more persons are liable for the same obligation, whether liability is several or joint, how shares are determined, whether the creditor may claim against only one debtor, and whether a debtor who paid more than its share has recourse are core rules in the Civil Code General Part on civil liability. This topic models Articles 177 and 178.

## Sources and scope

- [Civil Code of the PRC](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml) (adopted 2020-05-28, effective 2021-01-01, `cn_03_001`), Articles 177–178.
- Not covered: concrete grounds and scope of several or joint liability, calculation of responsibility size, share proportions, actual payment amounts, scope of recourse, internal relations and interaction with external creditors, suretyship or other liabilities.

## Boundaries proved by the model

- **Several liability (Article 177)**: where two or more persons bear several liability according to law, they bear corresponding liability where responsibility size can be determined and equal shares where it cannot; the model separates the two allocation rules and proves they are complementary when several liability is established; both rules are negated when several liability is not established.
- **Basis of joint liability (Article 178(3))**: joint liability arises from law or parties' agreement and requires two or more persons; where either legal provision or agreement holds and there are two or more persons, joint liability is established.
- **Effects of joint liability (Article 178(1)–(2))**: where joint liability is established, the creditor may request part or all joint debtors to perform; shares follow responsibility size where determinable and are equal where not; a debtor paying more than its share may seek recourse against the other joint debtors. The model separates claim for part or all, shares by responsibility size, equal shares and recourse for excess payment.

## Examples and boundaries

- Two or more persons bear several liability and responsibility size is determinable: corresponding liability according to size; size not determinable: equal shares; several liability not established: both rules are negated.
- Two or more persons and either law or agreement establishes joint liability: joint liability established; both negated or fewer than two persons: joint liability not established.
- Joint liability established: creditor may claim against part or all joint debtors; responsibility size determinable: shares by size; not determinable: equal shares; actual payment exceeds one's share: recourse established.
- If joint and several liability is ruled out, uncertainty about excess payment cannot give rise to recourse. An unresolved excess payment leaves recourse open when joint and several liability is established. No excess payment means no recourse.

## Questions for legal review

1. Concrete grounds for several or joint liability, standards for calculating responsibility size and methods of determining shares.
2. Scope of the right to claim “part or all” joint debtors and the relationship between internal shares and external claims.
3. Scope of recourse, findings of actual payment exceeding one's share and interaction with other liability forms.

## Scope and verification

- Proofs establish logical consequences of Articles 177–178 on given facts; responsibility size, shares, payment amounts and scope of recourse are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilJointSeveralLiability` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilJointSeveralLiability.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 47 candidates (0 invalid, 47 valid), killed 47 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
- All quotations were checked verbatim against `corpus/civil_code_general.md`; national coverage entries are in [`data/semantic_coverage/civil-joint-several-liability.json`](../../../../data/semantic_coverage/civil-joint-several-liability.json).
