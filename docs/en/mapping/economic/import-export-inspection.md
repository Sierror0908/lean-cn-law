---

## Import and Export Commodity Inspection Law, Chapter III and prior Article 34 evidence

[PRC Law on Import and Export Commodity Inspection](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_c7eb1ede24c3424795bbcf3c7e6bb60a.html), fifth amendment effective 2021-04-29 (`cn_05_008`).
Module `CnLaw.Semantics.Economic.ImportExportInspection.Export`, namespace `CnLaw.Semantics.ImportExportInspection`.
Each model binds paragraph 1 of the respective article to its reading. Unknown evidence remains unresolved. Established non-inspection or failure negates a pass.

| Article | Model and public theorems | Scope and boundaries |
| --- | --- | --- |
| 15 | `inspection` · `filing_iff`, `agency_iff`, `wrong_place` | Determine mandatory inspection after exemptions. The consignor or its agent must file with the inspection authority at the prescribed place and within the prescribed time. Timely completion under the uniform deadline and certificate issuance are checked separately from filing. A timely agent filing at the right place can coexist with no certificate. |
| 16 | `renewal` · `refile_iff`, `deadline_edges`, `missing_times` | For goods that passed inspection and received a certificate, declaration at the verified cutoff d is timely. At d + 1 a fresh filing is required. Missing times cannot establish lateness. |
| 17 | `dangerousGoods` · `packaging_bar_iff`, `dual_manufacturer`, `distinct_manufacturers` | The packaging maker must apply for performance appraisal and the producer of dangerous goods for use appraisal. Both duties apply to a dual-role enterprise. Dangerous goods using packaging that has not passed appraisal are barred from export. |
| 18 | `shipment` · `application_order`, `shipment_bar_iff`, `loading_edges` | For ship holds or containers carrying perishable food for export, a carrier or packer applying at 0 before loading at 1 meets the timing requirement. Shipment remains barred without a pass. Application and loading both at 1 fail the timing test even with a pass. |

Times use a common unit without a fixed day count. Same-day events of unknown order remain unresolved. Absence of one prohibition does not establish clearance.
[Implementing Regulations](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=1829) (sixth revision dated 2026-08-08), Articles 24, 27, 29 and 30 also address documentation, reinspection after technical treatment, performance certificates, agents and other vehicles. The models cover only the express statutory tests. Article 27 reinspection is distinct from Article 16 refiling.

Article 34(1) records the existing [PR #1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) theorem
`CnLaw.Findings.NationalAudit.Economic.commodityInspection_art34_zero_goods_value_collapses`
(national review items #38 and #41). Given a goods value of 0, the statutory cap excludes every positive fine. Whether goods value can be set to 0 without associated goods remains open. The theorem establishes no exemption.
