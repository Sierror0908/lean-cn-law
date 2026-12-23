## Civil Code Articles 40–45 · Declaration of absence, property custody and revocation

[Civil Code of the PRC](https://www.court.gov.cn/zixun/xiangqing/233181.html), adopted 28 May 2020, effective 1 January 2021 (`cn_03_001`).

Module `CnLaw.Semantics.CivilCommercial.GeneralProvisions.MissingPersonCustody` · namespace `CnLaw.Semantics.CivilCommercial.MissingPersonCustody`.

A returning person can seek an accounting without waiting for a revocation order. The court’s duty to revoke requires an application. Separate rules address the initial application, appointment, loss and replacement.

| Provision | Conditions and limits | Proofs |
| --- | --- | --- |
| Art. 40 | An interested party may apply after two completed years of absence. Defer the count if the starting point is unknown. | `art40_absence_application_established_iff`, `art40_absence_application_negated_iff` |
| Art. 41 | Match the candidate date to loss of contact in ordinary cases or either statutory wartime basis. No priority is inferred. | `art41_absence_start_established_iff`, `art41_absence_start_negated_iff` |
| Art. 42(2) | A dispute, no candidate or inability of the statutory candidates triggers court designation. Other willing persons count. | `art42_court_custodian_established_iff`, `art42_court_custodian_negated_iff` |
| Art. 43(2) | The custodian pays taxes, debts and other sums due from the missing person’s assets. No priority between creditors is inferred. | `art43_custody_payment_established_iff`, `art43_custody_payment_negated_iff` |
| Art. 43(3) | Intent or gross negligence must cause the identified property loss. Ordinary negligence alone does not trigger this paragraph. | `art43_custody_loss_established_iff`, `art43_custody_loss_negated_iff` |
| Art. 44 | An interested party can seek replacement for failure of duty, infringement or loss of capacity. Filing does not establish replacement. | `art44_interested_replacement_established_iff`, `art44_interested_replacement_negated_iff` |
| Art. 44(2) | The custodian may apply for replacement for good reason without proving a third party’s grounds. | `art44_custodian_replacement_established_iff`, `art44_custodian_replacement_negated_iff` |
| Art. 44(3) | After a court replacement the successor can demand prompt transfer and an account from the former custodian. | `art44_successor_account_established_iff`, `art44_successor_account_negated_iff` |
| Art. 45 | A returning person’s or interested party’s application triggers revocation upon reappearance. This tests the court’s duty. | `art45_revoke_absence_established_iff`, `art45_revoke_absence_negated_iff` |
| Art. 45(2) | The returning person can demand transfer and an account independently of a revocation application or order. | `art45_return_account_established_iff`, `art45_return_account_negated_iff` |

Each pair of theorems characterises when a result is established and when it is negated. Every remaining input yields an undetermined result. A known failure defeats a conjunction even with an unknown input. A known alternative suffices in a disjunction. Negation leaves an unknown fact unknown.

Each of the 10 typed term lists shares a citation with its decision rule. Lean checks the presence and decoding of 26 selected phrases. A list of examples does not exhaust the legal categories. For instance, `art40AbsenceRequestTermsMap` decodes “自然人下落不明” as `.missing`.

The caller supplies completed statutory years. Article 41 tests the basis for the start date without ranking the two wartime alternatives. Calendar arithmetic, declarations of death and procedural rules are outside this module.

[Source](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/MissingPersonCustody.lean) · [Evidence](../../../../data/semantic_coverage/civil-missing-property.json) · [Worked cases](../../topics/civil-commercial/civil-missing-property.md)

Local mutation run without a sample cap produced 119 candidates, 7 invalid and 112 valid. All valid mutants were killed.

```sh
python3 scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/MissingPersonCustody.lean --max-mutants-per-module 0 --check-downstream --fail-on-survived
```
