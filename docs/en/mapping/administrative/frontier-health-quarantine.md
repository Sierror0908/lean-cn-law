---

## Frontier Health and Quarantine Law · Person in charge of a conveyance at a port

The PRC Frontier Health and Quarantine Law (cn_04_009) was revised on 2024-06-28 and took effect on 2025-01-01. Checked against the [Liaoning Health Commission](https://wsjk.ln.gov.cn/wsjk/zfxxgk/fdzdgknr/lzyj/fl/2025102214401822065/index.shtml) and the [Ministry of Education legal education portal](https://qspfw.moe.gov.cn/html/sublaws/20240701/21890.html). The [model and verbatim Chinese sources](../../../../CnLaw/Semantics/Administrative/FrontierHealthQuarantine/Carrier.lean) use namespace `CnLaw.Semantics.FrontierHealthQuarantine`.

| Provision | Scenario and limits | Public theorems |
| --- | --- | --- |
| Art. 14(2) | Before inbound inspection ends or after outbound inspection ends but before exit, absent an emergency or Customs permission, the conveyance may not leave the designated inspection site, load or unload goods or articles, or let anyone other than a pilot board or disembark. Assess each person separately. | `movement_iff` |
| Art. 17 | During a port stay after inspection, discovery of either a confirmed or a suspected case of a quarantinable disease requires immediate reporting to Customs. The death branch requires both death unrelated to accidental injury and an unknown cause for the same person. Missing evidence alone cannot establish an unknown cause. | `reportDue_iff` |
| Art. 45(1)(4)–(5) | The opening violation requirement refers back to the duties above. Pilot-only boarding or disembarkation and emergency departure do not trigger the modeled item (4). Item (5) also requires failure to report immediately. Only the person in charge is assessed. | `exceptions`, `failure_iff`, `pending_iff`, `penalty_iff` |
| Art. 45(1) fines | Customs orders correction and issues a warning. An additional fine is optional up to CNY 50,000 in ordinary cases and mandatory from CNY 50,000 to 300,000 in serious cases. Unresolved severity leaves the fine tier open while preserving correction and warning. | `fine_iff`, `fine_edges` |

Amounts are in fen. Zero means omission. In ordinary cases 1 fen meets the amount constraint and 5,000,001 exceeds it. In serious cases 4,999,999 falls short, 30,000,000 qualifies and 30,000,001 exceeds the ceiling. Both tiers accept 5,000,000, so the amount alone cannot establish severity. Each item is assessed separately. Emergency stops outside ports, other grounds, relief and concurrent penalties are out of scope. Review is pending on the reach of item (4), immediacy and severity. No legislative defect is asserted.

**Prior work registered here.** [PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) modeled [Article 46 fines for goods and articles](../../../../CnLaw/Semantics/Administrative/FixedFines/Administrative.lean). The unchanged `CnLaw.Semantics.FixedFine.BorderGoods` theorems are `admissible_iff`, `edges1`, `edges2` and `common_positive_iff`. The ordinary CNY 10,000–500,000 and serious CNY 500,000–2,000,000 ranges share only CNY 500,000.
