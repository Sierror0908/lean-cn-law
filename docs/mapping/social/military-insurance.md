---

## 军人保险法 · 退役医疗保险缴费、补助与职工医保接续

[《中华人民共和国军人保险法》](https://rsj.gz.gov.cn/zcfg/flfg/content/post_7993648.html)（cn_06_021，2012-04-27 通过，2012-07-01 施行）。模块 `CnLaw.Semantics.Social.MilitaryInsurance.Medical`，定理前缀 `CnLaw.Semantics.MilitaryInsurance`。

| 条款 | 判断及边界 | 公开定理 |
| --- | --- | --- |
| 第20条第1款 | 参保军官、文职干部、士官应缴费，国家等额补助。身份未核或这三类人参保待核时保留未定。 | `matching_iff`、`pending_iff` |
| 第20条第2款 | 义务兵、供给制学员免缴，国家按规定标准补助。第21条是标准来源依据，本模型不推算费率。 | `exemption_iff` |
| 第32条第1款 | 军人所在单位对本险种应缴保险费代扣代缴，金额未核不消灭义务。 | `withholding_iff` |
| 第23条第1款 | 退出现役且其后参加职工基本医保，军队后勤（联勤）机关财务部门转移关系和相应资金，地方社保经办机构接续。任一条件已否定则本款不触发，不能由此推断其他险种。 | `transfer_iff`、`transfer_pending_iff` |
| 第23条第2款 | 服现役年限视同缴费，和入伍前、退役后两段职工医保缴费年限合计。任何一段未核则总数待核。遗漏服役段仅在该段为零时无影响。 | `service_credit`、`missing_period_iff`、`service_omission_iff` |

合成检验中，等额分支输入 0、1 分分别返回 0、1 分，不判断缴费是否足额。义务兵个人缴费为 0、标准为 9 分时补助为 9 分。前、服役、后三段为 0、1、0 个月时合计 1 个月，2、3、4 个月合计 9 个月。月仅为统一计量示例，不设取整规则。取得待遇、实际办理和身份沿革仍需另核。

### 存量证据补登记

[PR #1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) 的 `CnLaw.Findings.NationalAudit.Social.militaryInsurance_art39_art43_spouse_confidentiality_gap` 按第43条登记一次。第39条第1款建档对象明列随军未就业配偶，第43条保密对象未单列配偶。[社会法线索 #27](https://github.com/lean-cn-law/lean-cn-law/issues/446) 还涉及第45条第5项，旧定理未独立证明该项，不据此断言配偶信息不受保护。
