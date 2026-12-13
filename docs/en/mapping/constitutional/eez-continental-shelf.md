## Approvals for activities in the exclusive economic zone and on the continental shelf

PRC Law on the Exclusive Economic Zone and the Continental Shelf, adopted, promulgated and effective on 1998-06-26 under Article 16. [Statute](https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019568.shtml) · [Presidential Order and text](https://www.mfa.gov.cn/web//wjb_673085/zzjg_673183/bjhysws_674671/bhflfg/hyfxzhxfl/202303/P020230313590134788658.pdf)

Module `CnLaw.Semantics.Constitutional.EEZContinentalShelf.Approval`, namespace `CnLaw.Semantics.EEZContinentalShelf`.

Under `actor_iff`, the three provisions cover international organizations, foreign organizations and foreign individuals. One actor may conduct several activities at the same site. Each provision requires approval by the competent PRC authority and compliance with PRC laws and regulations. Supply evidence for each activity separately.

| Provision | Public theorem | Rule and boundary |
| --- | --- | --- |
| Art. 5 para. 1 | `fishery_satisfied_iff` | Entry into China's EEZ for fisheries activities also requires compliance with treaties and agreements between China and the countries concerned. Even with approval and domestic compliance, unresolved treaty compliance leaves overall satisfaction open. |
| Art. 7 | `resources_required_iff` | Exploration or exploitation of natural resources in either area triggers the duty. Drilling on China's continental shelf independently triggers it for any purpose, even without either resource activity. |
| Art. 9 | `research_satisfied_iff` | Marine scientific research in either area triggers the duty. Compliance with domestic law cannot substitute for approval known to be absent. |
| Arts. 7 and 9 | `scientific_drilling` | Scientific drilling on the shelf triggers both provisions. Whether one approval covers both activities requires separate assessment. This result does not establish a two-document requirement. |

`review_bounds` separates an inapplicable provision, an unresolved trigger and assessment of compliance after triggering. Inapplicability grants no permission. Verify identity, location, activity classification, approval scope and applicable treaties externally. Evaluate sites separately. Delimitation and penalties are outside scope. Synthetic examples serve as regression tests. The scope of “foreign” and approval coverage for mixed activities await legal review.
