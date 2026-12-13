---

## 进出口商品检验法第三章与第34条既有证明

[《中华人民共和国进出口商品检验法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_c7eb1ede24c3424795bbcf3c7e6bb60a.html)（2021-04-29 第五次修正并施行，`cn_05_008`）。
模块 `CnLaw.Semantics.Economic.ImportExportInspection.Export`，命名空间 `CnLaw.Semantics.ImportExportInspection`。
第15至18条各第1款原文及解释分别绑定于下列模型。未核定的事实保留未定，已查明未检或不合格才可据此否定检验合格。

| 条款 | 模型与公开定理 | 适用条件和边界 |
| --- | --- | --- |
| 第15条 | `inspection` · `filing_iff`、`agency_iff`、`wrong_place` | 先核实是否必须经商检机构检验（含免验影响）。同次报检须由发货人或其代理人向商检机构在规定地点、期限内办理。另核机构在统一期限内完检及出证。代理人及时在指定地点报检，仍可能尚未出证。 |
| 第16条 | `renewal` · `refile_iff`、`deadline_edges`、`missing_times` | 检验合格且获证的出口商品在核定截止点 d 报关未超期，d + 1 须重新报检。时点缺失时不能据此认定超期。 |
| 第17条 | `dangerousGoods` · `packaging_bar_iff`、`dual_manufacturer`、`distinct_manufacturers` | 生产出口危险货物包装容器的企业申请性能鉴定，生产出口危险货物的企业申请使用鉴定，兼具两种身份须分别申请。危险货物使用未经鉴定合格的容器时禁止出口。 |
| 第18条 | `shipment` · `application_order`、`shipment_bar_iff`、`loading_edges` | 装运出口易腐烂变质食品的船舱或集装箱，承运人或装箱单位在时点 0 申请、1 装货符合先后要求，未经检验合格仍禁止装运。1 申请、1 装货不满足“前”，即使已合格。 |

时点使用统一单位，不预设天数。同日先后不明按缺证处理。否定单项禁令不能推出放行。
[实施条例](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=1829)（2026-08-08 第六次修订）第24、27、29、30条另涉凭证、技术处理后重新检验、性能鉴定证书、代理人及其他运载工具等。本专题只判断主法明列条件，不将第27条重新检验与主法第16条重新报检合并。

第34条第1款补登记 [PR #1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) 的
`CnLaw.Findings.NationalAudit.Economic.commodityInspection_art34_zero_goods_value_collapses`
（全国复核线索 #38、#41）。给定货值为 0，等值以下的罚款区间排除任意正数。无关联货物时能否认定货值为 0 尚待复核，不能从定理推出免罚。
