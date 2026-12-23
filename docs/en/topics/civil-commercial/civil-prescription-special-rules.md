# When installment limitation starts, whether courts may apply limitation sua sponte, and how arbitration limitation links: boundaries of Civil Code Arts. 189, 193 and 198

[中文](../../../topics/civil-commercial/civil-prescription-special-rules.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilPrescriptionSpecialRules.lean) · [Mapping](../../mapping/civil-commercial/civil-prescription-special-rules.md)

Beyond the three-year period and ordinary start date, limitation law includes special rules for installment obligations, judicial application on the court's own motion, and arbitration limitation. Articles 189, 193 and 198 of the Civil Code General Part address these three questions. This topic models each article and complements existing topics on limitation periods, special start dates and suspension/interruption.

## Sources and scope

- [Civil Code of the PRC](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml) (adopted 2020-05-28, effective 2021-01-01, `cn_03_001`), Articles 189, 193 and 198.
- Articles 188, 192, 195 and 199 in existing `CivilTimeLimits` and Articles 190, 191, 194, 196 and 197 in existing topics are separate.
- Not covered: existence of an installment agreement for the same obligation and identification of the same obligation, due dates and last due date calculation; whether a party raises a limitation defence and whether a court applies it on its own motion; whether law provides for arbitration limitation, concrete arbitration limitation periods and start dates, and specific period calculation.

## Boundaries proved by the model

- **Installment start (Article 189)**: where the parties agree that the same obligation is payable in installments, the limitation period runs from the due date of the last installment. The model separates whether the installment rule is triggered from whether the start date equals the last due date, and no last-installment anchor applies where there is no installment agreement.
- **No application on the court’s own motion (Article 193)** A court may not apply the limitation period on its own motion. For the same claim at the same point in time, the first column records whether a party raised a limitation defence. Its merits require separate review. The second column records whether the court applied the limitation period on its own motion without that defence.
- **Arbitration limitation (Article 198)**: where law provides for arbitration limitation, those provisions govern; otherwise the limitation provisions apply. The model proves the special and general rules are complementary in established, negated and undetermined states.

## Examples and boundaries

- The parties agree to installment payment of the same obligation and the start date equals the last installment due date: Article 189 is satisfied; start date differs: not satisfied; no installment agreement: the rule is not triggered.
- For the same claim at the same point in time, suppose it is unclear whether a party raised the defence. If the court clearly did not act on its own motion, the first column is undetermined and the second is no. If it did act on its own motion, both columns are undetermined until the defence is clarified. Confirming that no party raised the defence then gives no in the first column and yes in the second.
- Law provides for arbitration limitation: the special rule applies; no provision: the limitation provisions apply; whether such provision exists is pending: both components are undetermined.

## Questions for legal review

1. Scope of “same obligation payable in installments,” installment due dates and calculation of the last due date.
2. Boundary between “court may not apply limitation on its own motion,” party defence, clarification duties, and application in appeal or retrial.
3. Interaction between special arbitration limitation provisions and general limitation provisions, including specific periods and start dates.

## Scope and verification

- Proofs establish logical consequences of Articles 189, 193 and 198 on given facts; installment and limitation-application facts are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilPrescriptionSpecialRules` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilPrescriptionSpecialRules.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 23 candidates (0 invalid, 23 valid), killed 23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
- All quotations were checked verbatim against `corpus/civil_code_general.md`; national coverage entries are in [`data/semantic_coverage/civil-prescription-special-rules.json`](../../../../data/semantic_coverage/civil-prescription-special-rules.json).
