---

## Railway carrier liability and exemptions (Railway Law, Arts. 17–18)

Module and namespace `CnLaw.Semantics.Economic.Railway.LossCompensation`. Coverage shard `data/semantic_coverage/railway-loss.json` (`cn_05_009`).

### Scope and sources checked on 2026-12-13

- [Railway Law of the PRC](https://source.nra.gov.cn/xxgk/gkml/ztjg/gfzd/fl/202111/t20211111_261214.shtml), both items of Art. 17(1) and all three items of Art. 18. The [second amendment](https://source.nra.gov.cn/jglz/apjc/zcfg/202106/t20210624_198499.shtml) was promulgated and took effect on 2015-04-24. Four separate findings concern a railway transport enterprise, goods/parcels/baggage, the period from acceptance for carriage through delivery, and loss, shortage, deterioration, contamination or damage.
- [Supreme People's Court interpretation on railway transport damages](https://www.sdcourt.gov.cn/bzzhfy/373858/373864/6722096/index.html), amended on 2020-12-23 under Fa Shi [2020] No. 17, effective 2021-01-01. Section III, second paragraph, extends the exception for loss caused by intent or gross negligence to declared-value carriage. The pending source key is `spc-railway-damages-2020`. Actual loss and gross negligence under sections I and II, and causation, require external findings.
- Cross-checked against [Railway Freight Transport Rules](https://xxgk.mot.gov.cn/2020/jigou/fgs/202602/t20260226_4200973.html), Art. 25, effective 2026-05-01. Declared-value carriage requires a voluntary application by the consignor or passenger. Cargo insurance is separate. For ordinary carriage, supply the applicable ceiling set by the railway authority under the State Council. Insurance payments, subrogation, deemed loss following delay and valuation are outside this calculation.

### From facts to outcome

Evaluate one loss in integer fen. Each causal finding concerns that same loss. Art. 18 covers force majeure, inherent nature of the contents, reasonable wastage and fault of the consignor, consignee or passenger. Any established ground suffices to identify an exemption ground. All six must be ruled out to exclude exemption. Otherwise the evidence remains unresolved.

| Theorem | Property |
| --- | --- |
| `scope_iff` | All four scope findings under Art. 17(1) are required. |
| `capped_full_iff`, `fault_removes_limit` | The lower of loss and ceiling applies, including full payment at equality. Intent or gross negligence causing the loss removes either ceiling. |
| `declared_difference_iff` | With such fault established, the interpretation changes the amount relative to item (i) read alone exactly when loss exceeds declared value. The isolated reading is a comparison only. |
| `pending_iff` | Defer calculation if qualifying fault is unresolved or if it is ruled out but the mode or necessary ceiling is unknown. |
| `exemption_iff`, `no_exemption_iff` | Conditions for establishing or excluding the six Art. 18 causal grounds. |
| `liable_iff`, `exempt_iff`, `competing_iff` | Distinguish liability (possibly unquantified), exemption and concurrent exemption grounds and qualifying carrier fault requiring review. |
| `amount_edges`, `claim_edges` | With a hypothetical ceiling of 100 fen, losses of 0, 99, 100 and 101 yield 0, 99, 100 and 100 absent qualifying fault. Gross negligence causing 101 yields 101. Also test a loss of 1 with zero or missing ceiling, an event outside the period and unresolved or established consignee fault. |

### Review and prior work

The judicial interpretation addresses the declared-value exception. No new legislative defect is established. Concurrent exemption grounds and intentional or grossly negligent causation remain visible without choosing priority. Mark other unresolved mixed causes as undetermined. Review loss severability, applicable ceilings and temporal scope.

Art. 60 only registers the existing [PR #1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) theorem `CnLaw.Findings.NationalAudit.Economic.railway_art60_unit_fine_unbacked_by_criminal_art136` (national audit #27, `b4926de37cc4`). The fine for entities appears in paragraph 1, sentence 2. The original comment cites paragraph 3. The unchanged theorem distinguishes entities from individuals within its subject model. The pinpoint and Criminal Law interaction await review.
