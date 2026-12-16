---

## Compulsory Education Law of the PRC · School access, inclusive classes and the expulsion ban

[Statutory text](https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3517364.html) (`cn_04_008`, effective 2018-12-29, checked 2026-12-15).

Module `CnLaw.Semantics.Administrative.CompulsoryEducation.SchoolAccess` · Namespace `CnLaw.Semantics.CompulsoryEducation.SchoolAccess`

Compare the registration and guardian links with the same place of education. No particular school is assigned. Article 11 age, school districts, provincial rules and Article 12(3) are assessed separately. Inclusion concerns a mainstream school responsible for the child’s enrollment. Missing evidence remains open, while an independent ground can still trigger correction.

[Article 10 of the trial disciplinary rules](https://www.moe.gov.cn/srcsite/A02/s5911/moe_621/202012/t20201228_507882.html) confines its expulsion measure to senior secondary education. This model covers compulsory education. For Article 57, severity and personal responsibility must relate to the same school conduct under review. The severity of a pupil’s misconduct cannot establish the severity of the school’s act.

| Article | Inputs | Result and limits | Public theorems |
|---|---|---|---|
| 12(1) | School age and local registration | Admission without exams and a local government guarantee of nearby access. | `home_access` |
| 12(2) | Guardian links to the place of education | Work or residence suffices for equal conditions outside the registration area. Exam-free access survives missing registration evidence. Both location branches cannot hold together. | `nonlocal_links`, `unknown_home`, `no_double_location` |
| 19(2) | School-age pupil with disability, capacity for mainstream education and actual refusal | All three facts are required for this refusal. Unverified capacity remains open. Learning and rehabilitation support are separate. | `refusal_iff`, `missing_capacity`, `support_separate` |
| 27 | School response to a rule breach | Expulsion remains barred after corrective education. Both measures can be absent. | `education_no_defence`, `omission_without_expulsion` |
| 57 | County education authority must order correction within a deadline | Personal sanctions also require seriousness and direct responsibility. | `sanction_iff` |
| 57 | Refusal of qualifying mainstream attendance or expulsion for a rule breach | Either triggers correction despite uncertainty about other grounds. | `refusal_correction`, `expulsion_correction` |
| 57 | Selective class divisions or unapproved textbooks | A non-serious division still requires correction. For a serious textbook violation with responsibility unknown, the individual sanction remains open. | `correction_without_sanction`, `textbook_missing_responsibility` |
