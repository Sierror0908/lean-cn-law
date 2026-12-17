## Mangrove restoration and approval of plans for important wetlands

[Wetland Protection Law of the People’s Republic of China](https://www.forestry.gov.cn/c/www/gkbmgz/300024.jhtml) (national catalogue `cn_07_020`, adopted 2021-12-24, effective 2022-06-01). The [list of laws in force](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html) as of 2026-08-28 includes this edition. The paragraphs below match the National Forestry and Grassland Administration text and the repository mirror verbatim.

Module `CnLaw.Semantics.Ecology.WetlandRestoration.Plan`, namespace `CnLaw.Semantics.WetlandRestoration.Plan`.

| Provision | Question and result | Theorems |
| --- | --- | --- |
| 14.1 | Either national or provincial importance suffices. Ordinary status requires ruling out both. | `important_iff`, `general_iff` |
| 34.2, 42.1 | Mangroves must be listed as important wetlands. Meeting the national standard also gives priority for national listing. When both grades are unresolved, the listing duty alone cannot establish the plan requirement for a restoration project. | `national_priority_iff`, `listing_does_not_settle_grade` |
| 40 | Local governments at county level or above give mangroves priority in areas of ecological importance, elevated marine disaster risk, endangered species protection or favorable planting conditions. Severe degradation requires emergency restoration even if all four grounds fail. Both duties can apply. | `priority_iff`, `rescue_iff`, `rescue_without_priority` |
| 42.1 | Restoration of either grade requires a plan. Uncertain drafting status cannot establish omission. | `missing_plan_iff` |
| 42.2 | Submit the plan to the forestry and grassland authority at provincial level or above for approval. Before approval it must consult relevant peer departments including natural resources, water administration, housing and urban-rural development, ecology and environment, and agriculture and rural affairs. Missing, simultaneous or late consultation in any named field fails the test. Check other relevant departments separately. | `review_iff`, `omitted_sector`, `late_consultation` |
| 42.2 | Compare the first qualifying consultation and approval in one event sequence. Test immediately before, simultaneous and immediately after. If both occurred on the same day with no evidence of order, timing remains unresolved. | `strictly_before`, `adjacent_events`, `missing_order` |
| 43.1 | The plan must already be approved when implemented and the work must follow that plan. | `implementation_iff` |
| 43.2 | After completion, the work must pass acceptance by the forestry and grassland authority at provincial level or above and restoration information must be disclosed according to law. Authorities at that level must strengthen subsequent management and dynamic monitoring. Later evaluation depends on need. | `acceptance_iff`, `oversight_and_need`, `evaluation_iff` |

Each assessment concerns one wetland within Article 2. The Article 40 test covers priority and emergency restoration only. Other grounds such as Article 37 remain possible. No quota is inferred for using local tree species where possible. Article 42(2) checks one plan with a recorded approval. Consultation requires no proof of assent. Competence, actual grade, severity, other relevant departments and evaluation need require external findings. A procedural failure alone does not determine the validity of approval.

The counterexamples test misreadings. No legislative defect is claimed. Independent machine comparison against the statutory text and legal review remain pending.
