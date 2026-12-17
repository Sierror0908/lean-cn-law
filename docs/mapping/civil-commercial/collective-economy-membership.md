# 获得收益分配权，是否就成了成员？

[《中华人民共和国农村集体经济组织法》](https://zcggs.moa.gov.cn/tzgg/202407/t20240702_6458184.htm)（2024-06-28 通过，2025-05-01 施行）。第11、12条分开核验居民条件和增员指令。第15条只允许赋予部分权利，不据此确认资格。第16至18条比较离开后的后果。

第26条第1款以全体具有完全民事行为能力的成员组成成员大会。第27条第3款规定一般三分之二门槛和更严规定的优先适用。这里以全体大会成员数为分母，赞成票须有效。更严规定是否满足另核，无更严规定则该项通过。

Lean · `CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership`

| 条号与证明 | 命题 | 定理 |
|---|---|---|
| [11](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L47) | 户籍现在或曾经在该组织，还须有稳定关系和基本生活保障 | `resident_basis_iff` |
| [11](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L52) | 曾有户籍可满足联系条件，保障未核则待定 | `former_registration_boundary` |
| [12](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L74) | 结婚、收养、政策性移民增员对应一般应当 | `CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership.general_addition_iff` |
| [12](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L79) | 生育与结婚所触发的指令强度不同 | `birth_and_marriage_differ` |
| [15](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L132) | 非成员长期在此工作并贡献、其余更严要求满足，限第七、九、十项且须达全体四分之三 | `CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership.extension_iff` |
| [15](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L146) | 全体4k人，3k票刚好，少一票不够 | `exact_three_quarters` |
| [15](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L153) | 8/12不足，全票也不能据此赋予第八项土地补偿费分配权 | `two_thirds_and_unlisted_right` |
| [15](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L159) | 零分母或超额票数使计票条件待核 | `defective_ballots` |
| [16](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L184) | 书面申请和组织同意共同构成退出许可 | `CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership.permission_iff` |
| [16](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L188) | 许可后尚未退出，与已经退出的后果不同 | `permission_before_exit` |
| [17](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L224) | 死亡、丧失国籍、另取身份、非聘任制公务员及其他有据事由取并集 | `CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership.loss_iff` |
| [17](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L232) | 聘任制仅排除公务员这一项，聘任事实不明则保留待核 | `appointment_limits` |
| [17](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L252) | 因第三或四项丧失，依规协商后才有既有相关权益的限期保留路径 | `CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership.retention_iff` |
| [17](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L260) | 单独丧失国籍不打开该保留路径 | `CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership.loss_alone_insufficient` |
| [18](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L287) | 成员结婚且未取得其他身份时，原组织不得据此取消身份 | `marriage_shield_iff` |
| [18](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L292) | 第17条另取身份事由成立时，第18条结婚保护条件不满足 | `acquired_elsewhere` |
| [18](../../../CnLaw/Semantics/CivilCommercial/CollectiveEconomy/Membership.lean#L301) | 另取身份不明时，不能机械认定结婚保护或丧失 | `marriage_needs_evidence` |

每行只核列明条件。第12条的地方规则、合法性审查、确认和备案结果另核。第66条规定改革中已确认的存量成员无需重认。第13条第十项的内容仍需查具体规定，缺失票数保留待定。程序另见[MemberAssembly](https://github.com/lean-cn-law/lean-cn-law/pull/2159)。

第16条退出后可协商适当补偿或限期保留既有财产权益，不得要求分割集体财产。第17条第2款针对既有相关权益，许可不代表已谈妥。第18条第1款就学、服役、务工、经商、离婚、丧偶、服刑等保护原因须另核，不得把这些原因本身录作独立丧失事由。
