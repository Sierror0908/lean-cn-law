## Civil Code Articles 68–73 · Dissolution, liquidation duties and termination of legal persons

[Civil Code of the PRC](https://www.court.gov.cn/zixun/xiangqing/233181.html), adopted 28 May 2020, effective 1 January 2021 (`cn_03_001`).

Module `CnLaw.Semantics.CivilCommercial.GeneralProvisions.LegalPersonLiquidation` · namespace `CnLaw.Semantics.CivilCommercial.LegalPersonLiquidation`.

Dissolution, the duty to organise liquidation, delay-related harm, residual assets and termination are distinct questions. Registration-exempt entities follow a separate termination route.

| Provision | Conditions and limits | Proofs |
| --- | --- | --- |
| Art. 68 | For entities requiring registration and liquidation, a statutory ground, lawful liquidation, deregistration and any required approval must coincide. | `art68_registered_termination_established_iff`, `art68_registered_termination_negated_iff` |
| Art. 69 | Any of the five grounds suffices for dissolution. A proposed merger alone does not establish a need to dissolve. | `art69_dissolution_ground_established_iff`, `art69_dissolution_ground_negated_iff` |
| Art. 70 | Ordinary dissolution triggers the duty to organise liquidation. Merger or division displaces this route. | `art70_liquidation_group_duty_established_iff`, `art70_liquidation_group_duty_negated_iff` |
| Art. 70(2) | Membership of an executive or decision-making organ supplies the default duty holder unless special legislation governs. | `art70_default_liquidator_established_iff`, `art70_default_liquidator_negated_iff` |
| Art. 70(3) | Civil liability requires a duty holder, delay and damage caused by that delay. | `art70_liquidator_liability_established_iff`, `art70_liquidator_liability_negated_iff` |
| Art. 70(3) | The authority or an interested party can apply for court appointment on a failure to act promptly. The application limb is read separately from damages. | `art70_seek_judicial_appointment_established_iff`, `art70_seek_judicial_appointment_negated_iff` |
| Art. 71 | For a question of procedure or powers, company law supplies a reference only where the relevant law has no rule. | `art71_company_law_reference_established_iff`, `art71_company_law_reference_negated_iff` |
| Art. 72 | The entity continues during liquidation. This prohibition targets unrelated activities and does not decide transaction validity. | `art72_unrelated_activity_established_iff`, `art72_unrelated_activity_negated_iff` |
| Art. 72(2) | In the absence of special legislation, residual assets after liquidation follow the charter or a resolution of the governing body. | `art72_residual_default_established_iff`, `art72_residual_default_negated_iff` |
| Art. 72(3) | Given a valid ground and any necessary approval, completion suffices for an exempt entity. Otherwise deregistration is also needed. | `art72_completion_route_established_iff`, `art72_completion_route_negated_iff` |
| Art. 73 | Bankruptcy requires a declaration, lawful bankruptcy liquidation and completed deregistration, assuming all necessary approvals. | `art73_bankruptcy_end_established_iff`, `art73_bankruptcy_end_negated_iff` |

Each pair of theorems characterises when a result is established and when it is negated. Every remaining input yields an undetermined result. A known failure defeats a conjunction even with an unknown input. A known alternative suffices in a disjunction. Negation leaves an unknown fact unknown.

Each of the 10 typed term lists shares a citation with its decision rule. Lean checks the presence and decoding of 26 selected phrases. A list of examples does not exhaust the legal categories. For instance, `art68EndGroundTermsMap` decodes “法人解散” as `.dissolution`.

Article 68 tests the ordinary registered route and Article 72 handles entities exempt from registration. Succession after a merger or division, insolvency procedure and special rules on liquidators require separate review.

[Source](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/LegalPersonLiquidation.lean) · [Evidence](../../../../data/semantic_coverage/civil-entity-liquidation.json) · [Worked cases](../../topics/civil-commercial/civil-entity-liquidation.md)

Local mutation run without a sample cap produced 148 candidates, 15 invalid and 133 valid. All valid mutants were killed.

```sh
python3 scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/LegalPersonLiquidation.lean --max-mutants-per-module 0 --check-downstream --fail-on-survived
```
