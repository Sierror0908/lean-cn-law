---

## Military Insurance Law · Contributions, subsidies and transfer to employee medical insurance

[PRC Military Insurance Law](https://rsj.gz.gov.cn/zcfg/flfg/content/post_7993648.html) (cn_06_021, adopted 2012-04-27, effective 2012-07-01). Module `CnLaw.Semantics.Social.MilitaryInsurance.Medical`. Theorem prefix `CnLaw.Semantics.MilitaryInsurance`.

| Provision | Decision and limits | Public theorems |
| --- | --- | --- |
| Art. 20(1) | Enrolled officers, civilian cadres and noncommissioned officers must contribute. The state matches their contributions. Unknown status or unverified enrollment for these groups leaves the decision pending. | `matching_iff`, `pending_iff` |
| Art. 20(2) | Conscripts and cadets under the supply system pay no premium and receive the prescribed subsidy. Art. 21 supports using externally determined standards. The model computes no rate. | `exemption_iff` |
| Art. 32(1) | The member’s unit must withhold and remit premiums due under this scheme even when the amount remains unverified. | `withholding_iff` |
| Art. 23(1) | Upon discharge and subsequent enrollment in basic medical insurance for employees, the military logistics (joint logistics) finance department transfers the insurance relationship and funds to the local social insurance agency, which handles continuation. Either condition being false defeats this trigger alone. | `transfer_iff`, `transfer_pending_iff` |
| Art. 23(2) | Active service counts with pre-service and post-service employee coverage contributions for duration purposes. Any unknown period leaves the total pending. Omitting service preserves the total only for zero service. | `service_credit`, `missing_period_iff`, `service_omission_iff` |

Synthetic checks match 0 and 1 fen to 0 and 1 fen respectively without judging payment sufficiency. A conscript paying 0 receives 9 fen given a 9-fen standard. Periods of 0, 1 and 0 months total 1 month, while 2, 3 and 4 months total 9 months. Months illustrate a common unit without a rounding rule. Benefit eligibility, actual performance and changes to personnel classifications require separate review.

### Registration of earlier evidence

[PR #1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) supplied `CnLaw.Findings.NationalAudit.Social.militaryInsurance_art39_art43_spouse_confidentiality_gap`, registered once under Art. 43. Art. 39(1) expressly includes accompanying unemployed spouses in recordkeeping. Art. 43 does not separately name them for confidentiality. [Social law lead #27](https://github.com/lean-cn-law/lean-cn-law/issues/446) also mentions Art. 45(5), which the earlier theorem does not independently model. The comparison cannot establish absence of protection.
