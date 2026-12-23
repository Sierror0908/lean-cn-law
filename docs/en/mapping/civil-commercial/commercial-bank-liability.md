---

## Loan fraud and commercial bank staff liability

Module `CnLaw.Semantics.CivilCommercial.CommercialBank.Liability`, namespace `CnLaw.Semantics.CommercialBank.Liability`.

[Commercial Bank Law of the PRC](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_35aff5bda2374572b8eb87cafcd1541a.html) (`cn_03_008`), amended 2015-08-29, effective 2015-10-01. Checked Arts. 82–87 on 2026-12-19 against the fixed mirror `lexifina/china-law@8cfb75cf/法律/商业银行法`. The quotations match. The [State Council financial work report](https://dfjrjgj.hlj.gov.cn/hljjrjd/c113136/202611/c00_31991899.shtml) lists revision in progress. A search for decisions after 2026-08-28 found no adopted replacement.

| Provision | Facts that affect liability | Theorems |
| --- | --- | --- |
| 82–87 | An unconfirmed or excluded role leaves attribution and liability unresolved. A positive crime finding that contradicts a negative conduct finding leaves criminal liability, administrative sanctions and discipline unresolved. | `bank_liability_core_status` |
| 82 | The borrower must obtain a loan by fraud. Criminal liability also requires a crime. The conduct finding is independent. | `bank_fraud_conduct`, `bank_fraud_prosecution`, `bank_fraud_status` |
| 83 | For established Art. 82 conduct, confiscation of illegal gains and a fine require a finding of no crime. Unknown criminal status leaves both routes open. | `bank_fraud_admin`, `bank_fraud_joint`, `bank_fraud_status` |
| 83 | No range without known gains and confirmed applicability. Zero or gains below CNY 500,000 yield CNY 500,000–2,000,000. From CNY 500,000 the fine is 1–5 times gains. | `bank_fraud_no_range`, `bank_fraud_fine`, `bank_fraud_pending`, `bank_sanction_range` |
| 84(1) | Using one’s position to solicit or accept bribes or to take rebates or fees against state rules leads to criminal liability if a crime is established and mandatory discipline if crime is ruled out. | `bank_benefit_basis`, `bank_benefit_routes`, `bank_benefit_criminal_status`, `bank_benefit_status` |
| 84(2) | The preceding conduct plus loss caused by the associated loan or guarantee triggers full or partial compensation even while criminal status is unknown. | `bank_benefit_damage`, `bank_benefit_loss_status` |
| 85 | Embezzling, diverting or appropriating bank or customer funds through one’s position requires discipline if noncriminal. A positive crime finding inconsistent with a denial of either use of office or the required ownership of funds leaves both routes unresolved. | `bank_funds_discipline`, `bank_funds_conflict`, `bank_funds_criminal_status`, `bank_funds_discipline_status` |
| 86(1) | Neglect in violation of this law causing loss requires discipline, with criminal liability if criminal. | `bank_neglect_discipline`, `bank_neglect_criminal_status`, `bank_neglect_discipline_status` |
| 86(2) | Improper favoritism in lending or guaranteeing for a relative or friend must cause loss for full or partial compensation. Relationship alone is insufficient. | `bank_favor_damage`, `bank_favor_loss_status` |
| 87 | Disclosing state or trade secrets learned during tenure requires discipline. Tenure qualifies acquisition of knowledge. Staff status after departure requires separate review. | `bank_secret_discipline`, `bank_secret_criminal_status`, `bank_secret_discipline_status` |
| 84–87 | With conduct established and crime unresolved, discipline is unresolved under Arts. 84–85 and required under Arts. 86–87. Without confirmed staff status both compensation paths and disclosure liability remain unresolved. | `bank_staff_routes`, `bank_staff_unconfirmed` |

Each assessment concerns one actor and act. An unconfirmed or inapplicable role leaves liability unresolved. A positive crime finding contradicting a negative conduct finding suspends the corresponding criminal and alternative routes. Compensation depends separately on conduct and loss. No shares are allocated. Art. 86(2) carries forward staff status from paragraph 1. Criminal classification, violations, causation and secrecy require external findings. Art. 83 excludes the Art. 81 route from this study. No grounds were identified for a defect or competing interpretation.

Amounts use integer fen. Lower and upper bounds are inclusive, while “below” is strict. For gains of CNY 499,999.99, 500,000 and 500,000.01 the ceilings are CNY 2,000,000, 2,500,000 and 2,500,000.05 respectively. Zero gains leave nothing to confiscate and still trigger the fixed band. The range does not determine an individual fine.
