---

## 农民专业合作社的退出与内部结算

[《中华人民共和国农民专业合作社法》](https://nyncw.sh.gov.cn/fl/20190621/0009-117708.html) · cn_03_021 · 施行日 2018-07-01 · 核对日 2026-12-15

模块 `CnLaw.Semantics.CivilCommercial.Cooperative.MembershipExit` · 命名空间 `CnLaw.Semantics.Cooperative.MembershipExit`

| 条文 | 前提、结果与边界 | 定理 |
| --- | --- | --- |
| 25 | 无章程另规时，向理事长或理事会书面申请。仅满足三个月提前期时，公民符合，企业、事业单位或社会组织不符合，身份不明则待定。两档均逾期时均不符合。章程另规适用时，审查替代后的整套条件。 | `different_notice`, `special_controls`, `missed_both` |
| 51 | 申请合规还须排除第48条第1款解散及法院受理破产申请。法院受理即阻却办理。仅知提出申请，无法判为已受理。 | `processing_iff`, `acceptance_blocks`, `unresolved_petition` |
| 26.1–3 | 违反章程、成员大会或成员代表大会决议，或严重危及其他成员及本社利益，始进入除名审查。任一有权大会通过仍须提供陈述机会。允许除名不强制实施。 | `hearing_necessary`, `vote_alone`, `delegates_can_approve` |
| 26.4 | 与第25条联读。退社或除名已确定，年度未终了则资格尚未因此终止，终了时方发生该效果。 | `before_close`, `either_at_close` |
| 27 | 资格终止前与本社订立的合同继续履行。章程或与本社的另约各可排除默认规则，未核实的例外不能当作不存在。 | `continuation_iff`, `agreement_overrides` |
| 28.1 | 除名年度终了即可衔接结算。依章程方式、期限分别退还账户出资额和公积金份额。终止前可分配盈余依第44条处理，亏损待查不影响其识别。 | `account_entries`, `allocation_at_close`, `independent_balances` |
| 28.2 | 成员按章程分摊终止前本社的亏损及债务，两项分开核查。终止后新债不在本款范围内。 | `debt_scope` |

限普通合作社，联合社另见第62条。按已核验的会计年度、日历月截止点和章程适用范围输入，不把月折算为固定天数。退社或除名须独立认定，程序核验不裁定效力。结算仅识别范围，金额、到期、抵销及对外责任另核。

独立 Norm 对照和法学复核均待开展。本专题不主张立法缺陷。
