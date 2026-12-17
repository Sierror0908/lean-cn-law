---

## Criminal Procedure Law · Article 117 complaint/control and procuratorial review linkage

[PRC Criminal Procedure Law](https://flk.npc.gov.cn/) (effective 2018-10-26, current text `cn_09_001`, checked 2026-12-15).
Module `CnLaw.Semantics.Procedural.CriminalProcedure.ReviewReview`, namespace `CnLaw.Semantics.CriminalProcedureReview`. Tracks [legal review claim #449](https://github.com/lean-cn-law/lean-cn-law/issues/449).

| Provision | Rule and scope of proof | Public theorems |
|---|---|---|
| Art. 117(1) | The four statutory actor categories may complain or accuse regarding one of the five acts listed in items (一)–(五) of a judicial organ or its staff. The five acts are enumerated and mapped; whether particular conduct falls within them remains an external factual input. | `complaintRight_iff`, `listedMisconducts_exact` |
| Art. 117(2), first sentence | Once a complaint or accusation is accepted, the receiving organ owes a prompt-handling duty. | `handlingObligation_iff` |
| Art. 117(2), second sentence | Dissatisfaction with handling may be appealed to the same-level procuratorate; a case directly accepted by a procuratorate and dissatisfied with its handling may be appealed to the next higher procuratorate. The two routes are modeled separately. | `firstAppeal_routes_spec` |
| Art. 117(2), second sentence | Where the original organ fails to reply within the prescribed time, the same-level procuratorate appeal route still lies under Article 555(1) of the Rules of the People's Procuratorate for Criminal Procedure even though no handling has yet been made. | `overdue_reply_route_spec` |
| Art. 117(2), second sentence | Applying the second sentence of paragraph 2 again to a procuratorate's review decision on a public-security case outside direct acceptance leaves only a same-level route back to the reviewing procuratorate; the upper-level route fails. | `police_review_decision_routes` |
| Art. 117(2), third sentence | The procuratorate's duty to review accepted appeals promptly and, where well founded, notify the relevant organ to correct. | `procuratorateReview_iff` |
| Art. 117(2), second sentence | Strict-literal and broad readings of the upper-level appeal route for a procuratorate's review decision are recorded side by side, both `unverified`, diverging where a public-security case was reviewed at the same level and is not directly accepted. | `review_candidates_unverified_and_disagree` |

**Synthetic comparison** Where a public-security case was reviewed by the same-level procuratorate, the person is dissatisfied with that review decision, and the case is not directly accepted, reapplying the second sentence of paragraph 2 literally gives a same-level route and negates the upper-level route. The candidate reading that broadly interprets direct acceptance supplies an upper-level route; the two candidates diverge on the same facts. Where the original organ fails to reply within the prescribed time, the same-level route lies independently under Article 555(1), not negated by the absence of a handling decision.

**Pending review** Items (一)–(五) of Art. 117(1) are now supplied from the official text and registered with an enumeration mapping. The second sentence of Art. 117(2) does not specify further relief from a procuratorate's review decision. Strict-literal and broad readings are recorded through `Interpretation.Candidate`, both `unverified` and outside the current rule set. Whether this is a legislative defect, interpretive gap or deliberate leave, and whether supplementary rules provide otherwise, requires legal review. Article 555(1)'s overdue-acceptance route does not itself resolve further review of a procuratorate's review decision. Defect-prevention only; not entered as a defect; pending legal review.
