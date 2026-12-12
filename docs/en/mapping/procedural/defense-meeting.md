## When may defense lawyers verify evidence during a meeting? (`CnLaw/Semantics/Procedural/CriminalProcedure/DefenseMeeting.lean`)

The model follows [Article 39(1)–(5) of the Criminal Procedure Law of the People's Republic of China](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_48b3b0c3f954448e996602a71fc6f878.html), as amended for the third time on 26 October 2018 and [effective that day](https://www.spp.gov.cn/spp/zdgz/201810/t20181026_396789.shtml). It uses the national skeleton entry `cn_09_001#art39` and covers defense lawyers meeting suspects or defendants. Other defenders and correspondence are outside its scope.

- **Evidence**. Starting on the day the case is transferred for review for prosecution, lawyers may verify relevant evidence with the suspect or defendant during a meeting. Before that day, paragraph 4's timing condition is unmet. Lawyers may still learn about the case and give legal advice. Meetings are free from monitoring. `evidence_boundary` assumes a forward sequence and excludes returns for supplementary investigation.
- **Custody**. Lawyers need both their practicing certificate and proof from their law firm, plus a letter of authorization or an official legal aid letter or both. During investigation of crimes endangering national security or involving terrorist activities, meeting a detained suspect also requires the investigating authority's permission. A legal aid letter cannot replace it. The authority separately owes advance notice to the detention center.
- **Scheduling cap**. `assess` reports missing papers first, then checks required permission. For a complete request, supply the externally determined number of whole seconds counted toward the cap. The model leaves the applicability of Article 105, the starting point and holiday adjustments to external assessment. In an ordinary case, 48 hours (172800 seconds) is within the cap. One second later and 49 hours are both over it. Staying within the cap alone does not establish promptness. The model leaves open how to count time awaiting papers or permission and excludes requests still awaiting arrangements.
- **Residential surveillance**. Paragraph 5 incorporates paragraphs 1, 3 and 4. Use `needsPermission` and `mayVerifyEvidence` separately. The result from `assess` only excludes paragraph 2. It grants no exemption from approval. Approval by the executing authority under other provisions is outside scope.

These proofs check rule boundaries and make no finding of a legislative defect.

Proofs by paragraph

| § | Lean |
|---|---|
| 1–5 | `article39_live` |
| 2 | `complete_iff`, `aid_substitution`, `missing_papers_iff`, `within_iff`, `over_iff`, `ordinary_boundaries` |
| 3 | `permission_iff`, `aid_still_needs_permission`, `missing_permission_iff` |
| 4 | `evidence_boundary` |
| 5 | `surveillance_excluded` |
