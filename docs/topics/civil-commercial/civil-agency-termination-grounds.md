# 委托代理和法定代理在什么情况下终止：民法典第173、175条的边界

[English](../../en/topics/civil-commercial/civil-agency-termination-grounds.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencyTerminationGrounds.lean) · [映射分片](../../mapping/civil-commercial/civil-agency-termination-grounds.md)

代理关系不会无限持续，法律分别规定了委托代理和法定代理的终止事由。本专题把《民法典》总则编第173、175条列出的终止事由逐项枚举并合并为终止状态；被代理人死亡后代理行为是否有效（第174条）另见既有 `AgencyAfterDeath` 专题，本专题不重复判断。

## 法源与范围

- [《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百七十三、一百七十五条。
- 被代理人死亡后代理行为效力（第174条）由既有 `AgencyAfterDeath` 负责，本专题不重复。
- 未纳入：各终止事由的具体事实认定、终止时间点、法人或非法人组织终止参照适用、法定代理中“法律规定的其他情形”的具体范围。

## 模型核到的边界

- **委托代理终止（第173条）**：五类事由——代理期限届满或者代理事务完成；被代理人取消委托或者代理人辞去委托；代理人丧失民事行为能力；代理人或者被代理人死亡；作为代理人或者被代理人的法人、非法人组织终止。任一成立即终止，全部否定则不终止，存在待查且无成立项时保持待定。
- **法定代理终止（第175条）**：四类事由——被代理人取得或者恢复完全民事行为能力；代理人丧失民事行为能力；代理人或者被代理人死亡；法律规定的其他情形。任一成立即终止，全部否定则不终止，存在待查且无成立项时保持待定。

## 算例与边界

- 代理期限届满或代理事务完成：委托代理终止；两者均否定且其他终止事由也否定：委托代理不终止；某终止选项待查且无其他成立事由：终止状态待定。
- 被代理人取消委托或代理人辞去委托：委托代理终止；代理人丧失民事行为能力、代理人或者被代理人死亡、组织终止：均为第173条终止事由。
- 被代理人取得或者恢复完全民事行为能力：法定代理终止；代理人丧失民事行为能力、代理人或者被代理人死亡、法律规定其他情形：均为第175条终止事由。
- 各法定终止事由均被否定：法定代理不终止；存在待查事由且无成立事由：终止状态待定。

## 待法学复核的问题

1. 代理期限届满与代理事务完成、取消委托与辞去委托的具体认定和竞合。
2. 被代理人死亡后代理行为效力（第174条）与第173条终止事由的关系。
3. 法定代理中“法律规定的其他情形”的范围及被代理人行为能力恢复的认定。

## 范围与验证

- 模型证明的是第173、175条所写终止事由在给定事实输入下的逻辑后果；各事实认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencyTerminationGrounds`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencyTerminationGrounds.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 10 个候选，0 个无效，10 个有效，拦截 10 个，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/civil_code_general.md`；全国覆盖登记见 [`data/semantic_coverage/civil-agency-termination-grounds.json`](../../../data/semantic_coverage/civil-agency-termination-grounds.json)。
