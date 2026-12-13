---

## Prohibitions and fine ranges under the Population and Family Planning Law

[PRC Population and Family Planning Law and amending decision](https://www.xinxing.gov.cn/yfxxwsj/gkmlpt/content/1/1937/post_1937759.html), second amendment effective 2021-08-20, `cn_04_039`. The new module `CnLaw.Semantics.Administrative.PopulationFamilyPlanning.Sanctions` evaluates one act at a time and preserves unresolved facts.

| Provision | Inputs and effects | Public theorems |
| --- | --- | --- |
| Article 39 | Both technical identification of fetal sex and sex-selective termination of pregnancy require absence of medical necessity for the prohibition to apply. | `prohibited_iff` |
| Article 40(1) and (2), enumerated items | Illegal family planning surgery for another person or either technical act above for another person. Article 39 alone cannot establish the recipient condition. | `covered_iff`, `for_others_boundary` |
| Article 40 | The competent health authority orders correction, warns, confiscates unlawful gains and imposes a fine. Serious circumstances trigger revocation by the original issuer. Criminal liability depends separately on an offence. | `assessment_range`, `additional_effects` |
| Article 40 | No range without established applicability and known gains. Confirmed absence of gains counts as zero. Confiscation is separate. | `no_range_iff`, `fine_permitted_iff`, `endpoints_monotone`, `threshold_jump` |

**Boundary checks in integer fen**. Gains of 0, 1 or 999999 give [1000000, 3000000]. Gains of 1000000 give [2000000, 6000000], and 1000001 gives [2000002, 6000006]. Both endpoints are monotone. Adjacent bands overlap. The model selects no individual fine and does not resolve concurrent sanctions.

**Legal review queue**. Both endpoints jump at CNY 10,000. Review this as a possible policy step (`constructiveLeave`), the scope of medical necessity across both acts in item (2), and the recipient condition. See [Article 2 of Order No. 9 of 2016](https://www.nhc.gov.cn/wjw/c100221/202201/f8cfceffaf1847db863ccc8a89b7684f/files/e4204699529f49f4a9dd040ac0afbf18.pdf). Medical necessity is external. Diagnostic procedures are outside scope.

**Backfill for Article 25, paragraph 1**. [PR #1765](https://github.com/lean-cn-law/lean-cn-law/pull/1765) introduced `CnLaw.Semantics.Social.LocalComparison.SixProvinceFamilyLeave`. With local rules effective and at least one infant, `compliant_birth_strictly_exceeds_national_floor` proves at least 30 extra days for compliant first through third births across six jurisdictions. `noncompliant_birth_keeps_national_floor` preserves the baseline and applicable local difficult-birth increments for noncompliant births. Article 25 itself specifies no uniform national extension.
