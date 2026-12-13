---

## Mental Health Law Articles 42–43 — Surgical prohibitions and special treatment procedures

The Mental Health Law of the People's Republic of China (`cn_04_059`) was adopted on 2012-10-26 and took effect on 2013-05-01. This topic uses the [2018-04-27 amended text](https://wjw.nmg.gov.cn/ztlm/dqzt/fzjs/flfg/gjflfg/202606/t20260602_2911179.html). The [Lean module](../../../../CnLaw/Semantics/Administrative/MentalHealth/Treatment.lean) uses the theorem prefix `CnLaw.Semantics.MentalHealth.Treatment`.

For a patient with a mental disorder, check prohibitions, procedural scope and procedural facts separately for the same measure. Facts may be established, negated or undetermined. Admission grounds, medical assessments, guardianship and authenticity of approvals require external verification.

| Provision | Test and boundary | Public theorems |
|---|---|---|
| Art. 42 | Surgery to treat the mental disorder is prohibited for patients hospitalized under Art. 30(2). Both approvals under Art. 43(2) can coexist with this prohibition. | `surgeryBan_iff`, `approvals_do_not_lift_ban` |
| Art. 43(1), items 1–2 | Surgery causing loss of organ function or experimental clinical care related to treatment of the mental disorder. The categories can overlap. | `listed_iff` |
| Art. 43(1) | The institution informs the patient or guardian and obtains the patient's written consent. If the patient's views cannot be obtained, check written guardian consent and institutional ethics committee approval. Changing inability to express a view to express refusal makes these two safeguards insufficient. Missing evidence leaves the route unresolved. | `ordinary_iff`, `consent_boundaries` |
| Art. 43(2) | Only item 1 surgery where urgency prevents locating the guardian triggers this duty. Check the trigger separately from approvals by both the institution's head and ethics committee. Related experimental care alone does not trigger it. Either approval alone is insufficient. | `urgentDuty_iff`, `urgent_iff` |
| Art. 43(3) | Experimental clinical care unrelated to treating this patient's mental disorder is prohibited. Unknown relevance remains unresolved. | `experimentBan_iff` |

`listed` and `urgentDuty` check scope. Each of `ordinary` and `urgent` checks scope together with the corresponding procedural facts. No result grants treatment permission. Legal review is pending on how paragraph 2 affects disclosure and written consent under paragraph 1, particularly when the patient can express a view. No new defect is asserted.

### Previously proved results registered here

- [#1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716), [national audit](../../../../CnLaw/Findings/NationalAudit/Administrative.lean). Art. 44 discharge procedure (`mentalHealth_art44_para5_item2_discharge_gap`, `29edd307e42e`) and Art. 83 legacy guardianship reference (`mentalHealth_art83_stale_gpcl_guardian_ref`, `99b360c24e69`). The original scope and pending review status remain unchanged. These results do not identify a patient's guardian.
- [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771), [fixed fines](../../../../CnLaw/Semantics/Administrative/FixedFines/Administrative.lean). Art. 76(1), item 1, psychological counsellors exceeding their remit. The fine ranges from 500000 to 1000000 fen inclusive (`Counselling.admissible_iff`, `Counselling.edges1`).
