---

## People's Police Law, Articles 26–28 — Eligibility, recruitment and leadership posts

The PRC People's Police Law (`cn_04_023`) was adopted on 28 February 1995 and amended on 26 October 2012. The amending decision took effect on 1 January 2013. The model uses the national catalogue's effective date and quotes the [amended text, p. 4](https://www.hengyang.jcy.gov.cn/ycyw1/fgwj/202312/P020231215499452341460.pdf#page=4).

Module `CnLaw.Semantics.Administrative.PeoplePolice.Appointment` uses the theorem prefix `CnLaw.Semantics.PeoplePolice`. Facts are assessed separately. One known failure defeats the test, all requirements must be established to pass, and other cases remain undetermined. Passing these provisions alone creates no entitlement to appointment.

| Provision | Test and synthetic regression | Public theorems |
| --- | --- | --- |
| Art. 26(1)–(2) | All six requirements apply. With all other conditions met and both bars excluded, 17 fails, 18 and 19 pass, and unknown age remains undetermined. Citizenship is still required at 18. | `eligible_iff`, `age_unknown` |
| Art. 26(2) | Prior criminal punishment for a crime or prior dismissal from public office independently bars appointment even if age is unknown. | `either_bar` |
| Art. 27 | Recruitment requires compliance with national rules, an open examination, rigorous assessment and selection on merit. An open examination cannot compensate for an omitted assessment. | `recruitment_iff` |
| Art. 28 with Art. 26 | Leadership also requires legal knowledge, political and legal work experience, organizational, management and command skills, at least a junior college qualification, and police academy training with a passing exam result. Missing training fails. With other requirements met, an unknown exam result stays undetermined. | `leadership_iff`, `leadership_exclusion` |

The high school education level in Article 26 and the credential in Article 28 are separate inputs. Review should address how evidence for these relates and whether Article 27 applies to transfers. Compare [Articles 24–26 of the regulations on public security organ organization and management](https://gaj.cq.gov.cn/zwgk/zfxxgkml/zcwj/xzfg/202402/t20240201_12890437.html). The model does not extend public security post qualifications or examination authority to all police. No new defect is asserted. Independent Norm comparison remains pending.

### Previously proved finding

[PR #1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) supplied `CnLaw.Findings.NationalAudit.Administrative.policeLaw_art2_art18_lists_abolished_rtl_branch` for Articles 2(2) and 18 (`b1f6c33e8fca`). It checks the value assigned to the re-education through labour administration branch after abolition in the existing classification. The registry permits one entry per theorem, under Article 2 here, with Article 18 cross-referenced above. The original review item remains unchanged.
