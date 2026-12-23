# 见义勇为受损、英烈人格利益与民事优先承担：民法典第183、185、187条的边界

[English](../../en/topics/civil-commercial/civil-liability-special-rules.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilLiabilitySpecialRules.lean) · [映射分片](../../mapping/civil-commercial/civil-liability-special-rules.md)

保护他人权益自己受伤时怎么补偿、侵害英雄烈士姓名肖像名誉荣誉何时担责、同一行为同时面临民事行政刑事责任时财产不足如何排序，是《民法典》总则编民事责任章的特别规则。本专题逐条建模；第184条自愿紧急救助免责与第186条责任竞合另见既有专题。

## 法源与范围

- [《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百八十三条、第一百八十五条、第一百八十七条。
- 第184条自愿紧急救助免责、第186条违约责任与侵权责任竞合分别由既有 `GoodSamaritanImmunity`、`VictimChoiceElection` 处理，本专题不重复。
- 未纳入：保护他人民事权益的认定、侵权人责任、逃逸或无力承担的判断、受益人范围与补偿数额；英雄烈士等的主体范围、侵害行为与损害社会公共利益的认定；财产不足支付的具体认定、行政责任与刑事责任范围及不同民事责任之间的顺位。

## 模型核到的边界

- **保护他人权益受损（第183条）**：因保护他人民事权益使自己受到损害的，侵权人承担民事责任，受益人可以给予适当补偿；没有侵权人、侵权人逃逸或者无力承担民事责任且受害人请求补偿的，受益人应当给予适当补偿。模型将侵权人责任、受益人裁量补偿、受益人应当补偿分列。
- **英烈人格利益（第185条）**：侵害英雄烈士等的姓名、肖像、名誉、荣誉四项中任一并损害社会公共利益的，应当承担民事责任；四项人格利益均未受侵害或已排除公共利益损害时不成立。两个要件均未被排除且至少一个待核时，责任才待核。
- **民事优先承担（第187条）**：同一行为应承担民事责任的，承担行政责任或者刑事责任不影响民事责任；同时存在行政责任或刑事责任且财产不足以支付时，民事责任优先承担。

## 算例与边界

- 因保护他人权益受伤且侵权人承担责任：侵权人责任成立，受益人可给予适当补偿；没有侵权人或侵权人逃逸、无力承担且受害人请求补偿：受益人应当给予补偿。
- 已确认因保护他人民事权益受损，受害人也已请求补偿。侵权人逃逸已查明，即使偿付能力待查，受益人仍应当给予适当补偿。没有侵权人、侵权人逃逸、无力承担责任三项均未成立且至少一项待核时，义务才待核。未请求时不产生该义务，受益人仍可以适当补偿。
- 侵害英雄烈士名誉并损害社会公共利益：民事责任成立；仅存在侵害但公共利益损害待查：责任待定；四项人格利益均否定或公共利益明确否定：责任不成立。
- 同一行为应承担民事责任并存在行政或刑事责任：民事责任仍承担；财产不足以支付且存在行政或刑事责任：民事责任优先承担；仅民事责任而财产不足或不存在行政、刑事责任：本款优先规则不触发。

## 待法学复核的问题

1. 第183条“保护他人民事权益”的范围、受益人认定、适当补偿数额及侵权人逃逸或无力承担的判断。
2. 第185条“英雄烈士等”的主体范围、侵害行为样态与损害社会公共利益的认定。
3. 第187条行政责任、刑事责任与民事责任的竞合范围，财产不足以支付时民事优先的具体适用与执行衔接。

## 范围与验证

- 模型证明的是第183、185、187条所写要件在给定事实输入下的逻辑后果；保护他人权益、侵权人责任、英烈人格利益与财产不足等事实由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilLiabilitySpecialRules`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilLiabilitySpecialRules.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 60 个候选，2 个无效，58 个有效，拦截 58 个，存活 0 个。此前 `4b1335f1` 的 CI 从 60 个候选中分层抽取 6 个，样本内拦截 6 个，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/civil_code_general.md`；全国覆盖登记见 [`data/semantic_coverage/civil-liability-special-rules.json`](../../../data/semantic_coverage/civil-liability-special-rules.json)。
