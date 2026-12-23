# 遇到不可抗力、正当防卫或紧急避险时谁承担责任：民法典第180至182条的边界

[English](../../en/topics/civil-commercial/civil-code-defense-grounds.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilCodeDefenses.lean) · [映射分片](../../mapping/civil-commercial/civil-code-defense-grounds.md)

不可抗力、正当防卫和紧急避险是《民法典》总则编规定的民事责任免责或责任分配事由。什么情况构成不可抗力、正当防卫过当时如何承担责任、紧急避险造成损害时由谁承担，需要把每一项要件和例外写清楚。本专题逐条建模。

## 法源与范围

- [《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百八十至一百八十二条。
- 未纳入：不可抗力四个要素的具体认定、不能履行与不可抗力之间的因果、法律另有规定的具体内容；正当防卫的防卫意图与必要限度、损害程度与“适当”责任幅度；紧急避险危险来源、措施是否适当、是否超过必要限度、损害与补偿数额、第三人过错及多主体责任分配。

## 模型核到的边界

- **不可抗力（第180条）**：不可抗力须同时具备客观情况、不能预见、不能避免且不能克服；因不可抗力不能履行民事义务且法律未另作规定的，不承担民事责任。任一要素被否定即排除不可抗力。只有四项要素均未被排除且至少一项待核时，不可抗力才待核。
- **正当防卫（第181条）**：因正当防卫造成损害且未超过必要限度或未造成不应有损害的，不承担民事责任；超过必要限度并造成不应有损害的，正当防卫人承担适当民事责任；两项结果互斥。
- **紧急避险（第182条）**：四个分量依次记录引起险情人的责任、紧急避险人的适当责任、紧急避险人不承担责任、自然原因下可以给予适当补偿。紧急避险人适当责任须措施不当或超过必要限度并造成不应有损害；自然原因下的免责与补偿以不落入第三款适当责任为前提。

## 算例与边界

- 假定不可抗力已经成立。法律未另作规定时，因不可抗力不能履行民事义务的，依第180条免责。若不能履行与不可抗力的因果关系待查，免责待核。若法律另有规定，即使因果关系待查，也应转按特别规定处理。
- 正当防卫造成损害但未超过必要限度：不承担民事责任；超过必要限度但未造成不应有损害：仍不承担过当责任；超过必要限度且造成不应有损害：承担适当责任。
- 紧急避险造成损害且危险由他人引起：引起险情的人承担责任；危险由自然原因引起且无过当：紧急避险人不承担责任，并产生可以给予适当补偿的许可；措施不当或超过必要限度并造成不应有损害：紧急避险人承担适当责任。
- 紧急避险危险来源或措施是否适当待查，且没有其他明确路径：相应的责任分量保持待定。

## 待法学复核的问题

1. 不可抗力的客观情况、不能预见、不能避免、不能克服各要素及与不能履行之间的因果判断。
2. 正当防卫的防卫意图、必要限度与“适当”民事责任的具体幅度。
3. 紧急避险中危险来源、措施相当性、自然原因补偿的性质与数额，以及多主体之间的责任分担。

## 范围与验证

- 模型证明的是第180至182条所写要件在给定事实输入下的逻辑后果；不可抗力、正当防卫、紧急避险及损害事实由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilCodeDefenses`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilCodeDefenses.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 73 个候选，4 个无效，69 个有效，拦截 69 个，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/civil_code_general.md`；全国覆盖登记见 [`data/semantic_coverage/civil-code-defense-grounds.json`](../../../data/semantic_coverage/civil-code-defense-grounds.json)。
