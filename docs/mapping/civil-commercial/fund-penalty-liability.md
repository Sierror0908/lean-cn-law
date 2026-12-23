## 基金财产违法行为的罚则分工与罚款区间

[模型](../../../CnLaw/Semantics/CivilCommercial/SecuritiesFunds/FundPenaltyLiability.lean)补充《证券投资基金法》（2015 年修正）第 129 条第 1 款与第 130 条对第 73 条各项及第 2 款的分工与罚款区间。第 73 条禁止行为与关联交易程序由 [ProhibitedActs 模型](../../../CnLaw/Semantics/CivilCommercial/SecuritiesFunds/ProhibitedActs.lean)承担。[登记分片](../../../data/semantic_coverage/fund-penalty-liability.json)登记第 129、130 条。

| 来源 | 规则 | Lean 证明 |
|---|---|---|
| 第 129 条第 1 款 | 覆盖第 73 条第 1 款第（一）至（五）、（七）项及违反第 2 款的行为，走第 129 条通道。 | `article129_covers_six_items`、`related_party_not_under_article130` |
| 第 130 条 | 只覆盖第 73 条第 1 款第（六）项，走第 130 条通道。 | `item6_only_uses_article130` |
| 第 130 条后果 | 依证券法处罚与对责任人员暂停或撤销基金从业资格并列，缺一不可；基金管理人本身不是资格处分对象。 | `article130_complete_iff`、`article130_requires_both`、`article130_applies_iff`、`article130_not_for_manager_entity` |
| 第 129 条罚款区间 | 单位十万元以上一百万元以下；责任人员三万元以上三十万元以下；两端含本数，差一分即出界。 | `fine_band_constants`、`entity_fine_band_iff`、`person_fine_band_iff`、`fine_band_includes_lower_bound`、`fine_band_excludes_one_fen_above`、`person_band_ceiling_below_entity_ceiling`、`entity_floor_above_person_floor` |
| 综合入口分量对应 | `fineBandRule.expected` 对任意两个独立金额分别返回两项已证区间函数的结果；第一分量只读单位金额，第二分量只读责任人员金额。 | `fineBandRule_expected_eq_components`、`fineBandRule_entity_component_iff`、`fineBandRule_person_component_iff`、`fineBandRule_component_examples` |

判定入口是 `penaltyChannel : ProhibitedKind → PenaltyChannel`；第 2 款由 `relatedPartyPenaltyChannel` 单独记为第 129 条；责任人员主体范围由 `article130AppliesTo` 与 `article130Rule` 承担。金额统一按人民币分计。本模块只证明罚则通道、主体范围和罚款区间；第 129 条还包含责令改正、警告等内容，本模块不对整改期限作形式化结论。