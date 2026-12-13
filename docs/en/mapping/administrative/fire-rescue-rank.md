---

## Approval of firefighters’ initial ranks, promotions and disciplinary reductions

[PRC Regulations on Fire and Rescue Ranks](https://www.mem.gov.cn/fw/flfgbz/201810/t20181026_231786.shtml), adopted 26 October 2018, effective 27 October 2018 under Article 28 (`cn_04_068`).
Module `CnLaw.Semantics.Administrative.FireRescueRank.Approval`, theorem namespace `CnLaw.Semantics.FireRescueRank`.

The model covers firefighters only. Initial awards and promotions use the target rank. Disciplinary reductions refer to the original rank. Each authority denotes the principal head. Command bodies are those for fire rescue and forest firefighting under the State Council’s emergency management department. Affiliation, institutional identity and office must be verified separately.

| Tier (Art. 9) | Rank | Initial award (Art. 17) | Promotion to rank (Art. 21) |
|---|---|---|---|
| Senior | 消防长 classes 1–3 | Command bodies | Command bodies |
| Intermediate | 消防士 classes 1–2 | Corps-level unit | Corps-level unit |
| Junior | 消防士 classes 3–4 | Corps-level unit | Detachment-level unit |
| Junior | Probationary firefighter | Corps-level unit | Unlisted target |

- `tier_partition`, `initial_partition` and `promotion_partition` characterize all eight ranks across three tiers and both approval tables. By `distinct_authorities_iff`, precisely classes 3 and 4 of 消防士 have two listed but different authorities. `junior_boundary` tests probationary rank and classes 4, 3 and 2. An unlisted target neither inherits initial-award authority nor establishes a procedural defect.
- `reduction_partition` covers both paragraphs of Article 25. Disciplinary demotion or removal from office requires a corresponding reduction except for probationary firefighters. Class 4 command officers belong to another track. Class 4 firefighters remain subject to reduction. Other sanctions fall outside this trigger. `reduction_boundary` distinguishes exemption on removal from missing authority information, which leaves the duty intact.
- **For legal review** — How should the original approval authority be established for classes 3 and 4 of 消防士? For class 4, supplying the initial-award or promotion entry yields a corps or detachment head respectively. The model carries forward the externally verified authority without choosing a default table or treating the actual signatory as legally competent. The procedural difference alone establishes neither competing interpretations nor a legislative defect.

Service time, eligibility, size of reduction and lawfulness of individual sanctions are outside scope. Source readings are linked. Independent semantic comparison is pending.
