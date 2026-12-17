---

## 《中华人民共和国民事诉讼法》第 178、180、198、200、201 条：裁定上诉、撤回上诉期限与民事行为能力判决衔接

[《中华人民共和国民事诉讼法》](https://flk.npc.gov.cn/)（`cn_09_003`，2024-01-01 施行，核对日期 2026-12-15）。
本案对应法学复核认领 [#449](https://github.com/lean-cn-law/lean-cn-law/issues/449) 与线索 `d73bfd5204f3`、`18e8d539d02d`。
模块 `CnLaw.Semantics.Procedural.CivilProcedure.AppealAndCapacity`，命名空间 `CnLaw.Semantics.CivilProcedure.AppealAndCapacity`。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第 178 条 | 对第一审裁定的上诉处理一律使用裁定；属于裁定上诉时须以裁定处理且不得以判决处理，非裁定上诉不由本条约束。 | `conforms178_ruling_iff`、`conforms178_other` |
| 第 180 条 | 对判决上诉，以第二审判决宣告前为撤回上诉节点，是否准许由第二审法院裁定。对裁定上诉，第 180 条字面使用“判决宣告”节点而无对应事件；扩张候选读法将节点解释为终局裁定作出前。节点字段记录申请时是否尚未宣告或作出；若申请时判决已宣告或终局裁定已作出，期限条件与准许结果均不成立。申请本身不等于准许。 | `withdrawalGateLiteral_judgment`、`withdrawalGateLiteral_ruling`、`withdrawalOutcomeLiteral_ruling_pending`、`withdrawalOutcomeExtension_iff`、`ruling_appeal_withdrawal_contrast`、`withdrawal_after_deadline_negated`、`withdrawal_candidates_pending`、`withdrawal_scope_readings_disagree` |
| 第 198 条 | 认定无民事行为能力或者限制民事行为能力的申请由利害关系人或者有关组织提出；与第 201 条允许本人申请相比，仅本人申请时第 198 条主体不成立。 | `applicant198_iff`、`applicant201_broader_than_198` |
| 第 200 条第 2 款 | 申请有事实根据的判决认定，没有事实根据的判决驳回，两种结果互斥。 | `conforms200_iff` |
| 第 201 条 | 本人、利害关系人或有关组织申请且证实原因已经消除的，应作新判决撤销原判决；无民事行为能力与限制民事行为能力之间的程度变更未在条文明列。程度变更的申请与经证实的恢复、反向加重事实分别取证：仅申请不足以触发扩张读法，恢复与反向加重各设外部事实（恢复另涉《民法典》第 24 条第 2 款，待复核）。字面撤销读法与经证实的程度变更扩张读法并列；第 201 条路径不成立而另有新判决时存在新旧判决并存风险，该风险仅由两个判决状态与第 201 条路径组合得出，不推断新判决是否经第 198 条程序作出。 | `applicant201_iff`、`art201Duty_iff`、`revocationDutyExtended_iff`、`coexistenceRisk_iff`、`degree_change_contrast`、`degree_change_unproven_not_revoked`、`capacity_candidates_pending`、`capacity_scope_readings_disagree` |

合成回归：对裁定上诉并在终局裁定作出前申请撤回且法院准许的情形，字面节点结果为未定，扩张节点结果为成立，两项候选读法相反；若申请时判决已宣告或终局裁定已作出，期限条件与准许结果均为否定。申请由无民事行为能力变更为限制民事行为能力且恢复事实经证实而原因消除未获证实时，第 201 条字面撤销义务为否定，但程度变更扩张读法为肯定；恢复事实未定或否定时扩张撤销义务分别为未定与否定，仅申请本身不触发。新旧判决并存风险由原判决存在、新判决已作出与第 201 条路径不成立组合得出。第 178 条在裁定上诉中以判决处理时不符合要求，第 200 条有事实根据时判决驳回亦不符合要求。撤回上诉与行为能力两项候选解释均标为 `unverified`，不进入现行规则集。

上诉对象类型、判决宣告、终局裁定作出、撤回申请、法院准许、申请主体、原因消除及新旧判决状态均为外部核定事实。本模块只证明条文列明条件和候选解释差异，不判断应否准许撤回上诉、程度变更应如何裁判及新旧判决效力，不认定 `legislativeDefect`、`interpretiveGap` 或 `constructiveLeave`。请复核第 180 条对裁定上诉撤回的期限节点、第 201 条对能力程度变更的适用及新旧判决衔接程序。尚未进行独立 Norm 对照与法学复核定性。
