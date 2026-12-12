# When may one judge hear a civil appeal and when must a panel take over?

[中文](../../../topics/procedural/civil-appeal-panel.md) · [Lean model and proofs](../../../../CnLaw/Semantics/Procedural/CivilProcedure/AppealPanel.lean)

The model covers Articles 41–43 of the [Civil Procedure Law of the People’s Republic of China](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5220330/content.html), as amended for the fifth time on 1 September 2023, [effective 1 January 2024](https://www.court.gov.cn/xinshidai/xiangqing/410562.html). The national corpus entries run from `cn_09_003#art41` through `#art43`. These proofs establish statutory boundaries and make no finding of a legislative defect.

## Changing only the source of the appeal

Assume a civil appeal properly before an intermediate people’s court. The facts are clear, the rights and obligations are clearly defined, both sides consent to a single judge and all Article 42 grounds have been ruled out.

| Decision under appeal | Does Article 41(2) allow a single judge? |
| --- | --- |
| Judgment under ordinary procedure | No |
| Appealable judgment concluding summary proceedings | Yes |
| Appealable ruling, even under ordinary procedure | Yes |

`source_switch` proves this distinction for every case satisfying the remaining conditions. Use the procedure at disposition. The caller must establish appealability separately. Summary procedure alone confers no right of appeal. Under Article 41(1) the default is an odd-numbered panel of judges. The court may still use a panel when a single judge is permitted. Paragraphs 3 and 4 require fresh panels on remand and retrial, both outside the table.

`permission` assesses only the intermediate court route in paragraph 2. The [Supreme People’s Court implementation notice](https://www.court.gov.cn/fabu/xiangqing/339051.html) also addresses specialized courts and directs panels for the designated “four categories” of cases. Assess specialized courts separately and check all other panel requirements and grounds of unsuitability before supplying inputs.

## What still bars a single judge after both sides consent?

`permission_iff` checks each side’s consent and the six grounds below. Any established bar rules out a single judge even if other facts remain unresolved. Where no condition definitively fails but a necessary condition remains unresolved, `pending_iff` yields an undetermined result. Assessments such as social impact belong to the competent authority.

1. State interests or the public interest are involved.
2. A group dispute may affect social stability. With the other conditions in the table satisfied and a group dispute established, `group_boundary` proves that an established, excluded or unresolved risk respectively bars, permits or leaves unresolved single-judge review of an appealable ruling.
3. Widespread public attention or another substantial social impact.
4. A new type of case or a difficult or complex case.
5. A panel is required by law.
6. Other circumstances make a single judge unsuitable.

## Once a single judge is hearing the case

Under Article 43(1), if the court discovers that a single judge is unsuitable, it must order transfer to a panel by ruling. Under paragraph 2, a party who considers single-judge proceedings unlawful may object. The court must review the objection and rule to transfer if it succeeds or dismiss it by ruling if it fails. `response` tracks the objection, while `transfer_iff` accounts for both independent discovery and a successful objection. Filing alone does not compel transfer. Dismissal cannot override an independent finding of unsuitability.
