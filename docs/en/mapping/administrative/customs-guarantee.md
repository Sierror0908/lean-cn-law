---

## Customs Law · Security for customs matters and release

Chapter VI of the Customs Law of the PRC (cn_04_010), sixth amendment effective 2021-04-29. Articles 66–69 in the [Ministry of Finance text](https://gss.mof.gov.cn/gszhs/falvlagui/202603/t20260313_3985268.htm) match lexifina/china-law@8cfb75cf in wording and punctuation. [Model and quotations](../../../../CnLaw/Semantics/Administrative/Customs/Guarantee.lean) use the namespace `CnLaw.Semantics.Customs.Guarantee`.

| Provision | Scenario and boundary | Public theorems |
| --- | --- | --- |
| Art. 66(3) | Customs must refuse release against security for restricted inbound or outbound goods or articles when a required licence cannot be supplied. Other bars under laws or administrative regulations suffice independently. | `barred_iff`, `bar_blocks` |
| Art. 66(1)–(3) | Before completion of the specified formalities, Customs must release goods on the consignor’s or consignee’s request after adequate security is furnished, absent an exemption, special rule or bar. For restricted goods requiring a licence, ability, inability and unresolved ability to provide it yield a duty, a bar and an unresolved result respectively, all else fixed. | `ordinaryDuty_iff` (the anonymous `example` after `bar_blocks` checks the three licence scenarios) |
| Art. 67 | Legal persons, other organizations and citizens need capacity to perform. A statutory prohibition overrides even established capacity. | `eligible_iff`, `prohibition_controls` |
| Art. 68(1)–(4) | Currencies, instruments and guarantees follow the enumerated categories. Other property or rights require lawful recognition by Customs. An unknown category or unresolved recognition of other property remains open. | `form_iff`, `form_pending_iff` |
| Art. 69 | Test the liability period separately from non-discharge. Even when assessed after expiry, performance by the guarantor alone does not discharge the principal’s existing obligation to complete customs formalities. | `outsideTerm_iff`, `performance_preserves` |

Cross-checked against Articles 4, 10, 12–16 and 18 of the [Regulations on Security for Customs Matters](https://xzfg.moj.gov.cn/front/law/detail?LawID=1118). Eligibility to apply for an exemption does not establish its application. A listed form alone proves neither adequacy nor acceptance. Exemptions and special rules require separate assessment outside the ordinary route. The model neither computes dates nor infers discharge on expiry or determines other grounds for discharge.
