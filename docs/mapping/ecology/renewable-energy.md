---

## 可再生能源法 · 电网企业购电与接网费用

[《中华人民共和国可再生能源法》](https://www.nea.gov.cn/2011-11/21/c_131260380.htm)（`cn_07_014`）2009-12-26 修正，[修改决定](https://www.hlj.gov.cn/hlj/c108203/201101/c00_30643542.shtml)自 2010-04-01 施行。模块 `CnLaw.Semantics.Ecology.RenewableEnergy.GridCosts`，命名空间 `CnLaw.Semantics.RenewableEnergy`。

| 条款 | 判断及公开定理 | 改变事实后的结果 |
| --- | --- | --- |
| 第20条 | `purchaseGap` · `positive_gap_iff`、`zero_gap_iff`、`purchase_status` | 电网企业按第19条确定的价格收购可再生能源电量。以同量常规能源平均上网电价核算的费用为 1 分，购电费用为 0、1、2 分时，电价附加补偿差额分别为 0、0、1 分。任一资格条件被否定则在本条范围外，无否定但有未定则待核。 |
| 第21条 | `mayRecover` · `recovery_iff` | 电网企业为收购可再生能源电量支付的合理接网费用或其他合理相关费用，均可计入输电成本并从销售电价回收。不合理的接网费用不满足条件。 |
| 第24条第3款 | `mayApply` · `application_iff`、`application_boundary` | 对第21条合格费用，不能通过销售电价回收时可申请基金补助，能回收时不满足本款，回收能力未核定时待定。申请许可不保证获批。 |

第20条差额不限制第21条费用资格。输入为已核算的整数分，项目定价、费用合理性和回收能力由外部核定。部分回收时的费用划分及证明标准待法学复核。以上为合成边界，未作独立 Norm 语义对照。

**补登记**　[#1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) 的 `CnLaw.Findings.NationalAudit.Ecological.renewableEnergy_art29_to_31_zero_loss_collapse` 对应第29至31条共用的零损失模型（复核线索 24，`7f2b18d2f13b`）。按原定义第30条登记一次。模型中零损失不触发该责令改正条件且无正额罚款，未排除其他监管依据，未认定立法缺陷。
