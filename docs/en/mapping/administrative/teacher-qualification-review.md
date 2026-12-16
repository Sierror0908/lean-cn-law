---

## Teachers Law of the PRC · Qualifications, appointments and performance reviews

[Statutory text](https://www.gjxfj.gov.cn/gjxfj/fgwj/flfg/webinfo/2014/05/1601761496653503.htm) (`cn_04_020`, effective 2009-08-27, checked 2026-12-15).

Module `CnLaw.Semantics.Administrative.Teachers.QualificationReview` · Namespace `CnLaw.Semantics.Teachers.QualificationReview`

Intent and sentence are verified for each offense. Allocation in combined sentences, judgment validity and suspended sentences require separate assessment. Completeness concerns only the list of counts. Deprivation of political rights is separately evidenced. [Articles 18–19 of the qualification regulations](https://xzfg.moj.gov.cn/law/download?LawID=1443&t=1776399433271&type=pdf#page=6) distinguish permanent inability to reacquire after loss from the five-year reapplication bar after revocation. The model covers Article 14 loss and disqualification only.

Appointment concerns a school and teacher already under the appointment system. Review coverage, quality and actual use are distinct checks. A defect does not establish contract invalidity here, nor does the review automatically grant a raise or terminate employment.

| Article | Inputs | Result and limits | Public theorems |
|---|---|---|---|
| 14 | Complete record without deprivation of political rights | Intent and a sentence of at least fixed-term imprisonment must coincide on one count. Separate partial matches fail. | `bar_iff`, `no_cross_count` |
| 14 | Deprivation of political rights or incomplete record | Deprivation suffices independently. An incomplete record without a known trigger remains open. | `independent_deprivation`, `incomplete_record` |
| 14 | Qualification held before the event | Loss requires prior qualification and a statutory bar. | `loss_requires_prior` |
| 10(2) | Chinese applicant with law observance, commitment, character, teaching ability and recognition checked | Education or the national exam suffices for that branch. Recognition, all other requirements and clearance of Article 14 remain necessary. | `entry_iff`, `exam_without_recognition` |
| 14 | Same person and evidence at one time | Proved loss precludes passing the entry check under the same bar. | `loss_excludes_entry` |
| 17(1) | Signed appointment contract | Equal standing and express rights, duties and liabilities of both sides remain necessary. | `terms_after_signature`, `unequal_terms` |
| 22(1) | Institutional review | Political outlook, professional level, work attitude and performance must all be covered. Performance cannot replace attitude. | `coverage_iff`, `scores_alone` |
| 23 | Objectivity, fairness and accuracy established | The teacher, peers and students must each be fully heard. | `voices_iff` |
| 24 | Appointment, salary increase, reward or disciplinary decision | Actual reliance on an existing result can coexist with failure to hear students fully. | `basis_independent`, `result_despite_omitted_students` |
