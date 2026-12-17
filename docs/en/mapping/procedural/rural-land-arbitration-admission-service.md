---

## Rural Land Contract Dispute Mediation and Arbitration Law, Arts. 20–24 · Admission and notice

[Statutory text](https://xxgk.qinshui.gov.cn/xzf/qszrzyj/fdzdgknr/gzdt/202312/t20231208_1900079.shtml) · `cn_09_008` · Checked 2026-12-16

Module `CnLaw.Semantics.Procedural.RuralLandArbitration.AdmissionService`, namespace `CnLaw.Semantics.RuralLandArbitration.AdmissionService`.

Adopted 2009-06-27 and effective 2010-01-01. Compare Arts. 16 and 58 of the [Arbitration Rules](https://www.forestry.gov.cn/c/www/gkbmgz/300092.jhtml), effective the same day. Fix one dispute and committee. Unresolved facts stay open. Check Art. 2 jurisdiction, limitation, service method, packet completeness, order of events and a common working-day calendar externally. Exclude the starting day. Later acts that day use zero elapsed days. Both packets require the notice of acceptance, rules and arbitrator list. The respondent also receives a copy of the application.

**Open question**　Rule 16 starts both clocks at receipt. Article 24 starts the respondent’s clock at acceptance. Whether Rule 16 imposes a tighter operating deadline remains for legal review. Neither calculation determines the validity of service. Replies, hearings and counterclaims are separate.

| Article and proof | Findings and limits | Theorems |
| --- | --- | --- |
| [20](../../../../CnLaw/Semantics/Procedural/RuralLandArbitration/AdmissionService.lean#L57) | Direct interest, an identified respondent, specific claims with facts and grounds, and jurisdiction are cumulative. A confirmed failure differs from an unknown. | `CnLaw.Semantics.RuralLandArbitration.AdmissionService.qualification_iff`, `uncertain_scope` |
| [21](../../../../CnLaw/Semantics/Procedural/RuralLandArbitration/AdmissionService.lean#L85) | Under para. 2, actual difficulty writing permits an oral application. Separately check recording, verification and a subsequent signature, seal or fingerprint. A procedural omission alone does not decide Art. 20. | `oral_complete_iff`, `fingerprint_after_check` |
| [22](../../../../CnLaw/Semantics/Procedural/RuralLandArbitration/AdmissionService.lean#L133) | Failure to qualify, court acceptance, statutory assignment elsewhere or an effective disposition leads to refusal before admission or termination after it. Filing suit alone does not establish court acceptance. | `CnLaw.Semantics.RuralLandArbitration.AdmissionService.refusal_iff`, `CnLaw.Semantics.RuralLandArbitration.AdmissionService.acceptance_iff`, `refusal_becomes_termination`, `court_bar`, `pending_court_record` |
| [23](../../../../CnLaw/Semantics/Procedural/RuralLandArbitration/AdmissionService.lean#L187) | For refusal use receipt. For termination use discovery. Both require written notice with reasons to the applicant within five working days. A negative interval flags reverse order. A missing start with all other checks met remains unresolved. | `CnLaw.Semantics.RuralLandArbitration.AdmissionService.termination_iff`, `CnLaw.Semantics.RuralLandArbitration.AdmissionService.refusal_notice_iff`, `missing_start`, `adverse_boundaries` |
| [24](../../../../CnLaw/Semantics/Procedural/RuralLandArbitration/AdmissionService.lean#L226) | Let L run from receipt to acceptance and D from acceptance to service, both in working days. Art. 23 uses L+D for the applicant. For the respondent, Art. 24 uses D and Rule 16 uses L+D. Results differ exactly when D ≤ 5 < L+D, e.g. L=1 and D=5. Use each party’s own service event. | `CnLaw.Semantics.RuralLandArbitration.AdmissionService.divergence_iff`, `rule_implies_statute`, `aligned_on_receipt`, `respondent_endpoints` |
