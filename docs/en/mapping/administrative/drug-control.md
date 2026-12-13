---

## Anti-Drug Law, Articles 47 and 48(1) — duration of compulsory isolation for drug rehabilitation and subsequent community rehabilitation

[PRC Anti-Drug Law](https://www.sz.gov.cn/cn/xxgk/zfxxgj/zcfg/content/post_8979670.html), adopted 29 December 2007, effective 1 June 2008 (`cn_04_051`).
Cross-checked against Articles 32, 33, 37 and 38 of the [Regulations on Drug Rehabilitation](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=1852), second revision of 29 October 2026.
Module `CnLaw.Semantics.Administrative.DrugControl.Release` uses theorem namespace `CnLaw.Semantics.DrugControl`.

| Provision | Scenario and result | Public theorems |
| --- | --- | --- |
| Art. 47(2), Regulations Arts. 32 and 38(2) | During enforcement, the facility may propose early release after one completed year and a favorable diagnostic assessment. Clearance also checks the actual proposal, approval by the deciding authority and absence of both bars. Recapture after escape bars early release. For a person ordered into community rehabilitation, refusal or serious breach triggers the second bar only in conjunction with a new compulsory isolation decision for renewed drug use or injection. | `earlyClearance_iff`, `recapture_blocks`, `earlyExamples` |
| Art. 47(1), (3) | The ordinary term is 24 months. Before expiry, assessment must establish need and the facility must submit its proposal for approval by the deciding authority. A cumulative extension cap of 12 months gives a maximum total of 36 months. | `extension_iff`, `extendedCeiling` |
| Art. 48(1) | After actual release, the original deciding authority may separately order up to 36 months of community rehabilitation. Unverified release leaves authority undetermined even when the actor and duration qualify. | `mayOrder_iff`, `release_unknown`, `durationExamples` |

Synthetic controls vary one fact at a time. At 11 months the time test fails and at 12 it passes. Unknown approval or recapture remains unresolved. A 12-month extension meets the cap, 13 exceeds it, and a proposal at expiry fails. Community rehabilitation terms of 1 and 36 months pass, 37 fails, and either lack of release or the wrong authority defeats the test.

Service counts completed calendar months excluding time at large. Cumulative proposed extension and proposed community terms round up solely for comparison with whole-year caps. Zero represents no added period. There is no one-month minimum. Dates, assessments and official acts require external evidence. Approval under Article 47 does not establish actual release. The model omits the deadlines in Regulation 33, implementation by reference under Article 48(2) and local assessment rules. Review is requested on the one-year boundary and cumulative cap. No permission for successive extensions is inferred. Independent Norm comparison and legal review remain pending. No defect is claimed.
