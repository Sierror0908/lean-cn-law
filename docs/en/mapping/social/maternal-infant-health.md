---

## Maternal and Infant Health Care Law · Medical technical appraisal under Chapter IV

[PRC Law on Maternal and Infant Health Care](https://banshi.beijing.gov.cn/pubtask/bhyjs/baby/mybjf.pdf)
(`cn_06_011`, second amendment adopted 4 November 2017, effective 5 November 2017)
and its [Implementing Measures](https://xzfg.moj.gov.cn/front/law/detail?LawID=1680)
(Ministry of Justice LawID 1680, third revision of 20 July 2023).

The new module and namespace are `CnLaw.Semantics.Social.MaternalInfantHealth.Appraisal`.
Facts may be established, negated or undetermined.

| Provision | Decision and limits | Public theorems |
| --- | --- | --- |
| Art. 25 | Local people's governments at or above county level may establish an appraisal body. An objection to a premarital examination, genetic disease diagnosis or prenatal diagnosis result falls within scope. An unknown category leaves scope open unless the objection is negated. | `establishment_iff`, `disputed_result_iff`, `unknown_result` |
| Art. 26(1) and Measures Art. 31(2)(1)–(2) | Both clinical experience and medical genetics knowledge are required. The minimum rank is attending physician at county level and associate chief physician at districted city and provincial levels. For an attending physician below the higher threshold, an unknown tier leaves the rank test open. | `rank_iff`, `rank_unresolved_iff`, `qualification_iff`, `credential_examples` |
| Art. 26(2) | Both nomination by the health administration and appointment by the people's government at the same level are required. | `appointment_iff` |
| Art. 27 | An interest involving a party coupled with a possible effect on impartiality requires recusal. If the interest is established but the risk is unresolved, the duty remains undetermined. | `recusal_iff`, `recusal_pending_iff` |
| Art. 27 and Measures Art. 33(1) | With 3 other relevant specialists, 1 more is insufficient. With 4 others, participation, required recusal and unresolved recusal respectively yield sufficient, insufficient and undetermined headcounts. At least 5 others suffice independently of the duty to recuse. | `quorum_cases`, `quorum_pending_iff`, `quorum_examples` |

The projection counts distinct participating committee members in the relevant specialties.
One further such member participates unless required to withdraw under Art. 27.
Interest, risk to impartiality, rank and specialty require external assessment.
Application acceptance, deadlines, other barriers to participation and validity of opinions are outside scope.
Review is requested on the two recusal elements and counting assumptions.
The synthetic examples await independent Norm comparison and legal review.

Art. 10 also receives a retrospective entry for
`CnLaw.Findings.NationalAudit.Social.maternalHealth_art10_stale_marriage_law_ref`
from [PR #1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718).
It compares the disease-related marriage bar under the former law cited in the proviso with the Civil Code
(review ID `fb08a5bb7034`). It does not determine the validity of a particular marriage.
