---

## 骗取贷款与商业银行工作人员的责任分流

模块 `CnLaw.Semantics.CivilCommercial.CommercialBank.Liability`，命名空间 `CnLaw.Semantics.CommercialBank.Liability`。

[《中华人民共和国商业银行法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_35aff5bda2374572b8eb87cafcd1541a.html)（`cn_03_008`）2015-08-29第二次修正，2015-10-01施行。2026-12-19核对第82至87条，引文与固定镜像 `lexifina/china-law@8cfb75cf/法律/商业银行法` 一致。[国务院关于金融工作情况的报告](https://dfjrjgj.hlj.gov.cn/hljjrjd/c113136/202611/c00_31991899.shtml)将修法列为推进中，检索2026-08-28后公布的决定未见新版通过。

| 条款 | 哪些事实改变责任 | 定理 |
| --- | --- | --- |
| 82–87 | 主体未确认或不符时，行为归属和责任均待核。行为明确为否却录入构罪时，刑责、行政处罚适用性和处分均待核。 | `bank_liability_core_status` |
| 82 | 借款人以欺诈手段取得贷款，另须构罪才追究刑责。行为判断独立于构罪。 | `bank_fraud_conduct`、`bank_fraud_prosecution`、`bank_fraud_status` |
| 83 | 第82条行为已确认，尚不构罪才转入监管机构没收违法所得和罚款的规定。构罪未明时两路均待核。 | `bank_fraud_admin`、`bank_fraud_joint`、`bank_fraud_status` |
| 83 | 所得未知或适用未确认，不给罚款区间。无所得或不足50万元，罚50万至200万元。达到50万元，罚所得的1至5倍。 | `bank_fraud_no_range`、`bank_fraud_fine`、`bank_fraud_pending`、`bank_sanction_range` |
| 84(1) | 利用职务便利索贿、受贿或违反国家规定收取回扣、手续费。构罪追刑责，尚不构罪应处分。 | `bank_benefit_basis`、`bank_benefit_routes`、`bank_benefit_criminal_status`、`bank_benefit_status` |
| 84(2) | 前款行为加上相关贷款或担保造成的损失即可触发全部或部分赔偿，无须先确定构罪。 | `bank_benefit_damage`、`bank_benefit_loss_status` |
| 85 | 利用职务便利贪污、挪用或侵占本行或客户资金，尚不构罪应处分。职务便利或资金归属已否却认定构罪时，刑责与处分均待核。 | `bank_funds_discipline`、`bank_funds_conflict`、`bank_funds_criminal_status`、`bank_funds_discipline_status` |
| 86(1) | 违反本法玩忽职守造成损失应处分，构罪另追刑责。 | `bank_neglect_discipline`、`bank_neglect_criminal_status`、`bank_neglect_discipline_status` |
| 86(2) | 违规徇私向亲属或朋友贷款或提供担保并造成损失，承担全部或部分赔偿。单有亲友关系不足。 | `bank_favor_damage`、`bank_favor_loss_status` |
| 87 | 泄露任职期间知悉的国家秘密或商业秘密应处分。时间限定知悉，离职后主体资格另核。 | `bank_secret_discipline`、`bank_secret_criminal_status`、`bank_secret_discipline_status` |
| 84–87 | 行为均成立时，构罪待核使第84、85条处分待核，第86、87条仍应处分。另查主体不符时两项赔偿及泄密责任均待核。 | `bank_staff_routes`、`bank_staff_unconfirmed` |

每次只核同一主体和行为。主体不符或未知，责任待核。构罪认定与行为否定冲突时，相关刑责和分流结果待核。赔偿独立核对行为和损失，不分配份额。第86条第2款承接首款的工作人员主体。构罪、违规、因果关系及秘密性质由外部核定。第83条未核第81条路径。未发现足以认定法律缺陷或竞争解释的依据。

金额按分。按“以上”“以下”含本数、“不足”不含本数计算。所得499,999.99元、500,000元、500,000.01元时，罚款上限分别为2,000,000元、2,500,000元、2,500,000.05元。零所得无可没收金额，仍适用定额档。区间不决定个案罚款。
