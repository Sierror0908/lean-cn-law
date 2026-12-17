---

## Organic Law of Local People's Congresses and Local People's Governments, Articles 33, 34 and 38: special-committee term termination continuity (pending legal review)

[PRC Organic Law of Local People's Congresses and Local People's Governments](https://flk.npc.gov.cn/) (amended 11 March 2022, effective 12 March 2022, `cn_02_001`; verified 15 December 2026; source edition key registered as `2022-03-11`).
Module `CnLaw.Semantics.Constitutional.LocalOrganization.CommitteeTermination`. Linked to [legal review claim #442](https://github.com/lean-cn-law/lean-cn-law/issues/442).

| Provision | Check and result | Public theorems |
| --- | --- | --- |
| Art. 9 | Each local people's congress has a five-year term, equivalent to 60 calendar months. | `termYears_spec` |
| Art. 33(1) | Provincial-level, prefecture-level and autonomous-prefecture congresses, and county-level/district-level congresses, may establish special committees as needed within their tier scope. "May establish" is an authorization, not a mandate; the next congress need not create one. | `mayEstablishCommittee_iff` |
| Art. 33(2) | During the session the committee is led by the congress; between sessions by its standing committee. Unknown session status retains both leadership facts. | `leadershipCompliant_spec` |
| Art. 34(1) | Chair, vice-chairs and members are nominated by the presidium from deputies and approved by the congress; between sessions the standing committee may appoint or remove individual vice-chairs and some members on nomination of the chairmen's meeting and approval of the standing committee meeting. | `selectionValid_iff`, `interimChangeValid_iff` |
| Art. 34(2) | Each committee's term equals the congress term, and it performs duties until the next congress produces a new special committee; expiry of the current congress term alone does not change that termination condition. | `committeeDutiesEnded_iff`, `termExpiry_not_termination` |
| Art. 38 | A deputy's term starts at the first session of the current congress and ends at the first session of the next congress; once the next first session is held, the term no longer continues. | `deputyTermActive_iff`, `nextSession_ends_deputy_term` |
| Continuity across Arts. 33, 34 and 38 | If the next congress has held its first session but has not produced a new special committee, the deputy term is negated while under the literal text of Art. 34 the old committee remains in performance. Two candidate readings—strict literal and session-bound—are stated side by side; they diverge only when the next first session is held and no new committee is produced. Both candidates are `unverified` and outside the current rule set. | `expiry_tension_iff`, `committee_candidates_disagree_iff`, `committeeGapExamples` |

**Synthetic controls.** Art. 33 authorization holds within a qualifying tier when needed, fails without need or outside tier scope, and stays undetermined when need is unknown. Selection and between-session appointment check their respective nominating and approving organs; termination is negated when no new committee is produced. Under Art. 38, once the next first session is held the deputy term is negated; where the next session is held without a new special committee, the strict reading keeps the old committee in performance while the session-bound candidate finds it ended.

**Pending legal review.** The termination rule when the next congress creates no new special committee, whether duties should end before the next first session or a new committee must be formed, and whether the continuity tension is a legislative defect, interpretive gap or constructive leave all await legal review. The model does not enter clue `dad00ec86c9b` as a defect and does not assess the concrete duties under Art. 35 or the standing-committee termination rule under Art. 48. No independent Norm comparison has been performed.
