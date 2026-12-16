---

## Private Education Promotion Law of the PRC · Closure, student placement and payment priority

[Statutory text](https://www.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620261.html) (`cn_04_040`, effective 2018-12-29, checked 2026-12-15).

Module `CnLaw.Semantics.Administrative.PrivateEducation.SchoolClosure` · Namespace `CnLaw.Semantics.PrivateEducation.SchoolClosure`

The grounds requiring closure and proof of actual closure are separate inputs. Each organizer under Article 58 has an independent output. Multiple causes may coexist without a priority rule in this model. Unverified facts remain undetermined.

[Article 50 of the implementing regulations](https://mzj.gz.gov.cn/attachment/7/7018/7018251/8876872.pdf#page=18) separately covers six months’ advance notice for voluntary closure, the closure plan, automatic permit expiry, bankruptcy filings, public notice and deregistration where applicable. For Article 59, the verified distributable pool is applied once, in integer fen, up to each tier’s claim. Security interests, liquidation expenses and allocation within a tier require separate review. A nonprofit school’s surplus funds other nonprofit schools, while the Company Law governs for-profit schools. Only the surplus amount is calculated.

| Article | Inputs | Result and limits | Public theorems |
|---|---|---|---|
| 56 | Charter request, approval, permit revocation and insolvency effects | A charter request needs approval. Revocation suffices independently. Insolvency must prevent continued operation. | `grounds_iff`, `pending_request`, `revocation_suffices` |
| 57 | Closure with enrolled students | Placement applies even if the stage is unknown. Compulsory education adds assistance by the approving authority. | `assistance_requires_placement`, `placement_without_assistance` |
| 58(2) | Closure and its causes independently documented | School for voluntary closure, approving authority for lawful annulment, court for inability to operate due to insolvency. Permit revocation alone does not establish annulment. | `cause_controls_organizer`, `unverified_annulment`, `debt_termination` |
| 59(1) | Funds, student refunds, wages with social insurance and other debt | Payments plus surplus equal the pool. If funds cannot exceed refunds, neither junior tier receives anything. | `funds_conserved`, `refund_shortfall` |
| 59(1) | Positive other debt | Payment requires a strict excess over the first two tiers. One extra fen pays one fen of other debt. | `other_debt_positive`, `one_fen_for_other` |
| 59(2) | Compare funds with total claims | Only funds strictly exceeding all three tiers leave a positive surplus. | `surplus_iff` |
| 60 | Deregistration proved, permit recovery and seal destruction checked separately | Both are required. Recovery and deregistration leave the result open if destruction is unknown. | `cancellation_alone`, `seal_evidence` |
