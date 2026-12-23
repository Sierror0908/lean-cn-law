# 政府采购法总则、当事人、单一来源原则与实施授权补齐映射

[《中华人民共和国政府采购法》](https://www.sac.gov.cn/xxgk/flfg/art/2015/art_554940d0594a40a6a877dfebf36f9f44.html)（2002 年 6 月 29 日通过，2003 年 1 月 1 日施行，2014 年 8 月 31 日修正，`cn_05_032`）。模块及命名空间为 `CnLaw.Semantics.Economic.GovernmentProcurementCompletion.GeneralPrinciplesAndOversight`。

本分片补齐《政府采购法》此前在仓库全国法律语义覆盖中尚未登记的最后 7 条条款（第 1、3、9、13、14、39、87 条），与既有 81 条衔接后使全法 88 条全部达到可验证覆盖（88/88）。模型统一使用三态事实状态（已证实、已否定、未决），不将未核定事实降格为否定，并对三处跨条款或开放列举解释分歧并列登记未核验候选读法。

| 条文与证明 | 场景与关键边界 | 定理 |
| --- | --- | --- |
| [第 1 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L120) | 五项立法宗旨枚举映射，全称刻画五项目标合取一致与目的冲突双字段三态边界，任一项否定即构成背离宗旨，未核定保持未决。 | `art1_purpose_full_characterization` |
| [第 3 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L210) | 公开透明、公平竞争、公正、诚实信用四项基本原则纯合取三态全称刻画（成立、否定与未决充要条件）。 | `art3_principles_observed_full_characterization` |
| [第 3 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L222) | 区分是否落入本法范围；仅在适用本法时施加原则义务与违责判定，不适用本法时既不误判合规亦不误判违规。 | `art3_duty_full_characterization` |
| [第 9 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L381) | 保护环境、扶持不发达地区和少数民族地区、促进中小企业发展及“等”字开放目标；按目标类别直接锁定两读法范围判定（明列恒成立、开放目标严格等于外部核定字段），并证出“直接目标”与“政策工具中介”两读法精确分歧域。 | `art9_full_characterization_and_exact_disagreement` |
| [第 9 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L418) | 开放目标外部核定对照：非明列目标在外部认定否定或未核定时两读法均不放行，明列目标不依赖外部认定。 | `art9_open_goal_requires_external_recognition` |
| [第 9 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L435) | 非空真分歧见证：项目实质助力环境保护但尚无专门制定政策工具时，两候选读法得出相反结论。 | `art9_policy_reading_disagree` |
| [第 13 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L519) | 区分第 1 款各级人民政府财政部门（专门监管部门）与第 2 款其他有关部门（有关监管职责）四字段职权矩阵，全面排斥非政府主体。 | `art13_supervision_full_characterization` |
| [第 13 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L554) | 专门监管通道与相关监管通道分离见证，锁定财政部门与其他有关部门两款职权互不混同。 | `art13_finance_vs_other_dept_distinct` |
| [第 14 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L662) | 采购人、供应商、采购代理机构三类明列主体与“等”字开放列举，结合权利义务属概念要件证出“等外等”与“等内等”两读法精确分歧域。 | `art14_full_characterization_and_exact_disagreement` |
| [第 14 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L699) | 非空真分歧见证：未明列主体（如评审专家）在政府采购活动中享有权利并承担义务时，开放定义读法与三类闭合读法给出相反结论。 | `art14_party_reading_disagree` |
| [第 39 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L811) | 单一来源采购中“保证采购项目质量和双方商定合理价格”拆分为质量保证、双方合意与价格合理三要件，与两种原则读法分别作全称刻画。 | `art39_components_full_characterization` |
| [第 39 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L855) | 全部 8 项三态输入的综合合规全称刻画，并证出严格四原则读法与单一来源适配三原则读法在公平竞争要件上的精确分歧域。 | `art39_compliant_full_and_exact_disagreement` |
| [第 39 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L960) | 非空真分歧见证：单一来源采购满足其余全部要件但无多供应商竞价公平竞争时，严格四原则读法与适配读法结论相反。 | `art39_principles_reading_disagree` |
| [第 87 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L1062) | 国务院专属授权制定本法实施的具体步骤和办法；财政部等部委、地方政府及其他主体均不具第 87 条授权主体身份。 | `art87_delegation_full_characterization` |
| [第 87 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L1127) | 基于精确公历日期全称刻画《政府采购法》施行、国务院实施条例施行及实施条例空窗期三字段三态条件（非法日期失败关闭返回未决）。 | `art87_temporal_window_full_characterization` |
| [第 87 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L1148) | 证明 2003-01-01 至 2015-03-01 实施条例空窗期精确为 4,442 个公历日，并锁定生效前后临界日及非法闰日 2015-02-29 边界。 | `art87_pre_regulation_gap_exact_days_and_boundaries` |
| [第 3 条 ↔ 第 39 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L1162) | 跨条联动证明：单一来源满足四项原则与质价要件时第 3 条与第 39 条两读法完全一致；仅公平竞争否定时第 3 条违规且第 39 条两读法分化。 | `cross_art3_art39_alignment_and_divergence` |
| [第 13 条 ↔ 第 14 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L1181) | 跨条边界证明：非政府主体的三类采购当事人即使完全符合第 14 条资格，亦不得行使第 13 条行政监督管理职权。 | `cross_art13_art14_party_cannot_exercise_gov_supervision` |
| [第 87 条 ↔ 第 9 条](../../../CnLaw/Semantics/Economic/GovernmentProcurementCompletion/GeneralPrinciplesAndOversight.lean#L1192) | 跨条时间联动证明：2014-08-31 修法当日实施条例尚未施行（仍处 4,442 日空窗期），实施条例第 6 条政策工具读法尚未生效而第 9 条直接目标读法已生效。 | `cross_art87_art9_2014_amendment_window` |

## 边界说明与复核提示

- 本模块不修改仓库既有 `CnLaw/Semantics/Economic/GovernmentProcurement/` 下的任何模块；单一来源适用事由与 10% 添购上限仍见 `MethodGrounds`，达标唯一来源 5 个工作日事前公示仍见 `Fulfil.Procedure`，具体采购人/供应商/代理机构资格与政策价格扣除仍见既有 `Party` 与 `Policy` 模块。
- 第 9 条、第 14 条与第 39 条登记的三组候选解释均标为未核验状态，不预断有权解释口径；三处规范张力究竟定性为待补解释空白还是立法有意留白，交由具备法学背景的复核者结合实务与配套规章裁断。
