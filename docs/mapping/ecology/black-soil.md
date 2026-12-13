---

## 黑土地保护法 · 盗挖、滥挖与非法买卖黑土

[《中华人民共和国黑土地保护法》](https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019525.shtml)（2022-06-24 通过，2022-08-01 施行）。模块 `CnLaw.Semantics.Ecology.BlackSoil.Trade`，定理前缀 `CnLaw.Semantics.BlackSoil`。

| 条款 | 可核验的判断 | 定理 |
| --- | --- | --- |
| 第20条第二句 | 任何组织或个人盗挖、滥挖、非法买卖黑土，任一成立即触及该句禁令。 | `ban_iff` |
| 第37条 | 林地等范围内，有关法律对该行为未作规定才参照第32条。未查明时保留待核。 | `access_iff`、`special_boundary`、`special_pending` |
| 第32条第1款 | 盗挖或滥挖转致土地管理等法律法规从重处罚，不从交易罚款推算。 | `digging_iff` |
| 第32条第2款前段 | 非法出售没收黑土及违法所得，并处每立方米500至5000元罚款。 | `seller_iff`、`volume_iff`、`volume_endpoints` |
| 第32条第2款后段 | 明知是非法出售的黑土而购买，没收购买的黑土，并处货值1至3倍罚款。明知未定与已否定分开。 | `buyer_iff`、`knowledge_boundary`、`value_outside_iff`、`value_endpoints` |

体积按正分母有理数同比例计算。半立方米的两端25000分、250000分均在区间内，24999分、250001分均在区间外。货值1分时3分在内、4分在外。基数由外部核定，零基数仅验算。未决定计量舍入、具体执法分工、数行为处罚合并或一般免责。

**补登记**　[PR #1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) 的 `CnLaw.Findings.NationalAudit.Ecological.blackSoil_art21_art33_unfiled_plan_unpenalized` 按第33条登记一次。第21条要求的方案未备案、已剥离且达标时，旧模型未触发第33条两项罚则。全国审计第29项仍待复核，不能据此断定无其他责任。

**待法学复核 · 第32条第2款计量精度**　`subFen_no_amount` 证明，若体积大于零且小于 1/500000 立方米，在同比例、不舍入、只取整数分的模型中，没有金额能落入区间。例如 1 立方厘米对应 0.05 至 0.5 分。请核实执法计量精度、舍入和裁量依据。这是合成算例中计量约定导致的边界，尚不能认定立法缺陷。
