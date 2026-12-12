## Collective decisions and legal review of administrative penalties

[Administrative Penalty Law of the PRC](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_76d37c09bd594d67b80ec2aa6fababcc.html) (2021 revision, effective 15 July 2021), Arts. 57(2) and 58. `CnLaw/Semantics/Administrative/AdministrativePenalty/AdministrativePenaltyReview.lean` covers proposed penalties after investigation under the ordinary procedure.

| Provision | Test | Theorems |
|---|---|---|
| Art. 57(2) | Complex circumstances or a major violation require the heads of the administrative authority to discuss and decide collectively. | `collective_iff`, `collective_required` |
| Art. 58(1) | Any of four grounds requires clearance by personnel responsible for legal review of penalty decisions before the head decides. The grounds are (i) major public interests, (ii) a direct bearing on major rights or interests of a party or third party together with a completed hearing procedure, (iii) a difficult and complex case involving multiple legal relationships, or (iv) another review requirement under laws or regulations. | `review_iff`, `review_required` |
| Art. 58(2) | First-time reviewers in the authority must obtain legal professional qualifications by passing the national unified legal professional qualification examination. | `qualification_violation_iff` |

Holding other facts fixed, `hearing_changes_review_iff` proves that completing the hearing adds a review duty exactly when the specified major rights or interests are directly affected and grounds (i), (iii) and (iv) are absent. `third_party_hearing_boundary` isolates third-party interests across all collective decision triggers and all three review states. Notice of hearing rights or a request alone does not establish completion.

Significance, complexity, hearing completion and the applicability of other laws and regulations are external determinations. `procedures_iff` checks only the two decision procedures. The separate qualification test leaves the effects of missing qualifications, compliance with other procedures and overall legality open.
