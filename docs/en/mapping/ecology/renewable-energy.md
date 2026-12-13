---

## Renewable Energy Law · Grid purchases and connection costs

[Renewable Energy Law of the PRC](https://www.nea.gov.cn/2011-11/21/c_131260380.htm) (`cn_07_014`), amended on 2009-12-26, [amendment effective](https://www.hlj.gov.cn/hlj/c108203/201101/c00_30643542.shtml) on 2010-04-01. Module `CnLaw.Semantics.Ecology.RenewableEnergy.GridCosts`, namespace `CnLaw.Semantics.RenewableEnergy`.

| Article | Rule and public theorems | Effect of changing the facts |
| --- | --- | --- |
| 20 | `purchaseGap` · `positive_gap_iff`, `zero_gap_iff`, `purchase_status` | A grid enterprise purchases renewable electricity at an Article 19 tariff. If the same quantity costs 1 fen at the average conventional feed-in tariff, purchase costs of 0, 1 and 2 fen give surcharge-funded differences of 0, 0 and 1 fen respectively. Any disproved prerequisite excludes the transaction. Otherwise an unresolved prerequisite leaves it pending. |
| 21 | `mayRecover` · `recovery_iff` | A grid enterprise may include reasonable connection or other reasonable related expenses paid for renewable electricity purchases in transmission costs and recover them through retail tariffs. An unreasonable connection expense fails the test. |
| 24(3) | `mayApply` · `application_iff`, `application_boundary` | For an eligible Article 21 expense, inability to recover through retail tariffs permits a fund application. Recoverability excludes this route. Unresolved recoverability leaves it pending. Permission to apply does not guarantee approval. |

Article 21 eligibility is independent of the Article 20 difference. Inputs are assessed totals in integer fen. Project pricing, reasonableness and recoverability require external findings. Allocation after partial recovery and evidentiary standards await legal review. These synthetic tests have no independent Norm comparison yet.

**Prior evidence**　[#1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) supplied `CnLaw.Findings.NationalAudit.Ecological.renewableEnergy_art29_to_31_zero_loss_collapse` for the shared zero-loss model of Articles 29–31 (review item 24, `7f2b18d2f13b`). Registered once under Article 30 following the original definitions. Zero loss leaves the modeled correction trigger unsatisfied and precludes a positive fine. Other regulatory grounds remain open. No legislative defect is established.
