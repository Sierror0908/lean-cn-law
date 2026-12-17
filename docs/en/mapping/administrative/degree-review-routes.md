---

## Academic Degrees Law, Arts. 37 and 39–41 · Prior safeguards and two review procedures

[Statutory text](https://szeb.sz.gov.cn/home/jyfw/fwxx/fwgx/content/post_11573738.html) (cn_04_079), adopted 2024-04-26, in force from 2025-01-01, checked 2026-12-16.

Module and namespace `CnLaw.Semantics.Administrative.Degree.ReviewRoutes`.

| Article and proof | Facts, conclusions and boundaries | Theorems |
| --- | --- | --- |
| [37](../../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L42) | Any one of the three grounds during study, together with the degree evaluation committee’s resolution, supports refusal or revocation. The grounds are established misconduct in the thesis or practical work, unlawful acquisition of admission or a graduation certificate, or another legally disqualifying serious violation. A confirmed ground leaves the result open if the resolution is unknown. | `basis_iff`, `missing_resolution`, `alternative_ground` |
| [39](../../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L76) | Before refusing or revoking a degree, the unit must disclose the proposed decision, facts, reasons and basis and hear the person’s statement and defence. A committee resolution cannot cure a missing opportunity to present a defence. | `process_iff`, `resolution_cannot_replace_hearing`, `incomplete_basis_notice` |
| [40](../../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L116) | An applicant disputing an academic assessment by the relevant body or person may request academic review from the awarding unit. | `academic_route_iff` |
| [41](../../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L121) | An applicant or holder challenging non-acceptance, refusal, revocation or another covered act may seek review by the unit or request lawful handling by the relevant authority. Holder status alone does not establish Art. 40 standing. An applicant can raise both kinds of objection. | `act_routes_iff`, `holder_alone`, `distinct_objections` |
| [41](../../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L151) | Paragraph 2 checks the order of acceptance, review and decision and the 30-day limit from acceptance. | `act_window_iff` |
| [40](../../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L165) | Academic review also requires the unit to organize experts anew. Meeting the deadline leaves compliance open if that fact remains unverified. | `academic_check_iff`, `experts_independent` |
| [41](../../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L182) | A decision on counted day 30 from acceptance is timely under both procedures. A timely review cannot save a late decision. | `thirtieth_day`, `late_decision` |
| [40](../../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L193) | Counting from an earlier submission can misclassify a decision on the last day. Both checks reject review before acceptance or a decision before review. | `earlier_filing`, `reversed_records` |

Status, statutory grounds, objections and procedural facts are assessed separately. Unresolved facts remain open. Article 37 tests the grounds and resolution. Article 39 separately tests the proposal stage. Certificate validity following an unlawful award or issuance under Art. 38 lies outside this model.

Timing checks cover accepted cases already decided by the unit. Day indices share a legally adjusted scale. Counting rules, extensions and within-day ordering are verified externally. Under Art. 40 the unit sets academic review procedures and the review decision is final. We do not transfer that wording to Art. 41, decide whether other remedies remain available or impose the same deadline on external authorities. See the [Ministry of Education explanation](https://qspfw.moe.gov.cn/html/edudoc/20240528/21774.html).
