## When must a state-invested enterprise obtain an appraisal and report the engagement?

[Law of the People's Republic of China on State-Owned Assets of Enterprises](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_6a3dd482326441218db10e2fff8af13b.html) (adopted 2008-10-28, effective 2009-05-01, `cn_05_042`). The [National People's Congress list of laws in force, page 20](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=20) identifies this edition. On 2026-12-16, the text of all five articles in the pinned mirror matched the full text viewed on the State Administration for Market Regulation website.

The module and namespace share the name `CnLaw.Semantics.Economic.EnterpriseValuation.AppraisalDuties`.

| Article | Scenario and result | Proof |
| --- | --- | --- |
| 5, 47 | Of the four categories in Article 5, only companies with a non-controlling state stake fall outside the Article 47 list. Even liquidation cannot bring them within that article. | `scope_difference`, `participation_limit` |
| 47 | For wholly state-owned enterprises, wholly state-owned companies and state-controlled companies, any merger, division, restructuring, transfer of major property, outward investment with non-monetary property, liquidation or other applicable appraisal requirement triggers the rule. A transfer alone leaves the result open if significance is unknown and no other ground applies. | `triggers_iff`, `transfer_boundary`, `unknown_kind` |
| 48 | The enterprise must engage a lawfully established, qualified appraisal agency. If the matter requires a decision by the body performing investor duties, the enterprise must also report the engagement to that body. A proper appointment cannot cure an omitted report. | `proper_appointment`, `omitted_report`, `independent_report`, `unknown_client` |
| 47, 48 | Liquidation of a state-controlled company triggers appraisal. The reporting duty depends on who must decide the matter and remains open if that authority is unresolved. | `liquidation_and_report` |
| 49 | Check each covered enterprise and each of its directors, supervisors and senior managers separately. Truthful information and materials can coexist with collusion over valuation. | `collusion_iff`, `distinct_breaches`, `unknown_employer` |
| 50 | The agency and its staff must follow laws, administrative regulations and professional standards and act independently, objectively and impartially. The second sentence assigns the agency responsibility for its own reports without requiring prior proof of misconduct. | `practice_breach`, `report_responsibility` |

The enterprise is known to be state-invested. Its category may remain unknown. Other grounds under Article 47 require separate verification under applicable laws, administrative regulations and the enterprise's charter. The model sets no monetary threshold for significance and infers no general exemption from a negative result. Articles 48 and 49 are checked in an appraisal context independently of whether Article 47 triggered it.

Article 48 concerns reporting the engagement, distinct from submitting appraisal results. The Article 50 check leaves staff liability under other rules open. The proofs cover the stated readings. Independent machine comparison with statutory records and legal review remain pending. No legislative defect is claimed.
