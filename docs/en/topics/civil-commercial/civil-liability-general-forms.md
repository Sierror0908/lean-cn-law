# Where civil obligations come from and what forms civil liability takes: boundaries of Civil Code Arts. 176 and 179

[中文](../../../topics/civil-commercial/civil-liability-general-forms.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilLiabilityGeneralForms.lean) · [Mapping](../../mapping/civil-commercial/civil-liability-general-forms.md)

Civil obligations may arise from law or parties' agreement, and civil liability takes statutory principal forms. Liability forms may be applied alone or in combination, but combination does not mean each form is substantively established. Articles 176 and 179 of the Civil Code General Part address these general questions. This topic models each article.

## Sources and scope

- [Civil Code of the PRC](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml) (adopted 2020-05-28, effective 2021-01-01, `cn_03_001`), Articles 176 and 179.
- Existing property-service and obstruction topics cite Article 179 only as supporting authority; this topic models the general enumeration and mode of application without duplicating concrete scenario determinations.
- Not covered: concrete content of civil obligations, performance or breach, damage and scope of liability; substantive elements and enforcement of each liability form; statutory conditions, base, multiplier and cap for punitive damages.

## Boundaries proved by the model

- **Basis of civil obligations (Article 176)**: civil subjects perform civil obligations and bear civil liability according to law or parties' agreement; either statutory provision or agreement establishes a basis, both negated mean no basis under this article, and a pending fact with no established ground remains undetermined.
- **Enumeration of liability forms (Article 179(1))**: eleven principal forms—cessation of infringement, removal of obstruction, elimination of danger, return of property, restoration to original state, repair/rework/replacement, continued performance, compensation for loss, payment of liquidated damages, elimination of impact and restoration of reputation, and apology—fixed by enumeration and mapping.
- **Basis of punitive damages (Article 179(2))**: where law provides for punitive damages, those provisions govern; the model only checks whether a statutory basis exists and does not create or calculate punitive damages.
- **Alone or in combination (Article 179(3))**: the forms in Article 179 may be applied alone or in combination; an empty list selects no form, while a non-empty list (one or more) satisfies the mode-of-application requirement without implying any form's substantive elements hold.

## Examples and boundaries

- Either law or agreement suffices under Article 176. An established statutory basis settles the issue even if agreement is unresolved. Two negative findings rule out a basis. Only when neither basis is established and at least one remains open is the result unresolved.
- Selecting cessation of infringement alone: satisfies separate application; selecting return of property and compensation for loss together: satisfies combined application; empty list: no application.
- Law provides for punitive damages: special basis established; no statutory provision: punitive damages cannot be inferred directly from Article 179(1) general forms.
- Even where multiple forms are selected in combination, each form's substantive elements must still be satisfied separately.

## Questions for legal review

1. Statutory and agreed sources of “civil obligations” under Article 176 and their relationship with liability elements.
2. Systematic classification of the eleven forms under Article 179, their relationships and application conditions.
3. Statutory basis and calculation standards for punitive damages and their relationship with general civil liability forms.

## Scope and verification

- Proofs establish logical consequences of Articles 176 and 179 on given facts; sources of obligations, selection of liability forms and substantive elements are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilLiabilityGeneralForms` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilLiabilityGeneralForms.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 17 candidates (0 invalid, 17 valid), killed 17 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
- All quotations were checked verbatim against `corpus/civil_code_general.md`; national coverage entries are in [`data/semantic_coverage/civil-liability-general-forms.json`](../../../../data/semantic_coverage/civil-liability-general-forms.json).
