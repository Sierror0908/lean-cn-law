## Mobilization decisions, civilian resources and special measures

[National Defense Mobilization Law of the People’s Republic of China](https://www.mod.gov.cn/gfbw/fgwx/16482045.html) · cn_04_055 · Revised 2026-08-28 · Effective 2026-10-01

Module `CnLaw.Semantics.Administrative.DefenseMobilization.ResourceMeasures` · Namespace `CnLaw.Semantics.DefenseMobilization.ResourceMeasures`

The quoted passages and Article 82 matched the fixed mirror against text returned by search from the Ministry of National Defense page. Articles 57–58 on civilian duty are covered separately.

| Provision | Conditions and limits | Proofs |
| --- | --- | --- |
| 13 | The statutory threat and a lawful general or partial mobilization decision by the NPC Standing Committee must both be established. A proposal alone cannot establish the decision. | `decision_iff` |
| 14(1) | The State Council and Central Military Commission need both the decision and the President’s corresponding mobilization order for ordinary implementation. | `implementation_iff` |
| 14(2) | Emergency authority requires a direct threat, immediate response imperative, emergency need and a necessary statutory measure. For action taken on that basis, check concurrent reporting to the NPC Standing Committee separately. | `emergency_basis`, `report_missing` |
| 42 | After the decision, check joint approval by the two central bodies or approval by an agency with authority covering this specific release of strategic reserves. Agency approval alone leaves an uncertain delegation unresolved. | `reserve_iff`, `uncertain_grant` |
| 63(1)–(2) | For a verified civilian resource, the decision, inability of reserves to meet needs in time and absence of every exemption are required. Approval to release reserves does not establish a shortfall. | `available_iff` |
| 65(1.1)–(1.3) | Check each ground in full, covering household necessities, institutional provision for protected groups and other exemptions under laws or administrative regulations. Any ground blocks both acquisition and requisition. One unresolved ground leaves an otherwise qualifying case open. | `exemption_blocks`, `unresolved_exemption` |
| 64(2) | For listed units needing the resource, check substantive conditions, submission of demand and lawful coordination by a government at or above county level. Leave this route unresolved for other actors or unverified need. | `procedure_iff`, `outside_procedure` |
| 64(2) | After actual acquisition or requisition, the government at or above county level must both register the resource and issue a certificate. | `records_iff`, `no_assumed_compliance` |
| 67(1) | After use, the government must promptly arrange return of requisitioned property, restoring original functionality first if modified. Damage or loss of requisitioned property or direct economic loss caused by acquisition or requisition triggers fair and reasonable compensation. Restoration can coexist with direct loss. | `restoration_pending`, `compensation_iff`, `restored_with_loss` |
| 73(1) | Check only the common conditions of a national decision, need and location within the mobilization area. Classification of specific measures is separate. | `special_iff` |
| 74 | Nationwide or across selected provincial-level jurisdictions, the two central bodies decide and organize implementation. Within part of one such jurisdiction, they still decide, while the provincial government and military authority at the same level organize implementation. Unknown scope leaves only the decision check available. | `allocation_iff`, `unknown_area`, `different_organizers` |

Each check concerns the same event and resource. Verify institutional identities, authority, need and timing externally. An emergency action does not establish a mobilization decision. Unverified facts remain open unless other evidence decides the particular test. Failure of one route does not rule out other legal grounds.

Article 67 tests triggers only. It does not set a deadline, determine substitute performance after destruction or calculate compensation. Separate review is needed for any application of [Civil Code Article 245](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html). Independent comparison with extracted rules and legal review remain pending.
