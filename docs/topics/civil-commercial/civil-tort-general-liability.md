# 侵权责任何时成立：民法典第1165至1167条的基本规则

[English](../../en/topics/civil-commercial/civil-tort-general-liability.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Tort/GeneralLiabilityRules.lean) · [映射分片](../../mapping/civil-commercial/civil-tort-general-liability.md)

侵权责任以过错责任为基本形态，同时法律可以规定过错推定和无过错责任；侵权行为尚未造成实际损害但危及人身、财产安全时，还有预防性侵权责任。《民法典》侵权责任编第1165至1167条规定了这些一般规则。本专题逐条建模。

## 法源与范围

- [《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一千一百六十五至一千一百六十七条。
- 未纳入：过错、侵害民事权益、损害与因果关系的具体认定；法定过错推定与无过错责任的具体法律条文与免责事由；危及人身、财产安全的具体判断及停止侵害、排除妨碍、消除危险等措施的适用与执行。

## 模型核到的边界

- **过错责任与过错推定（第1165条）**：一般过错责任须有过错、侵害他人民事权益并造成损害；依照法律规定推定行为人有过错，其不能证明自己没有过错的，应承担侵权责任。模型把一般过错责任与法定过错推定两个分量分列。
- **无过错责任（第1166条）**：行为人造成他人民事权益损害，不论有无过错，法律规定应当承担侵权责任的，依照其规定；无过错责任须有法律明确规定，不以过错为要件。
- **预防性侵权责任（第1167条）**：侵权行为危及他人人身、财产安全的，被侵权人有权请求侵权人承担停止侵害、排除妨碍、消除危险等侵权责任；须侵权行为与危及安全两项成立，不要求已造成实际损害。

## 算例与边界

- 行为人有过错、侵害民事权益并造成损害：一般过错责任成立；过错否定或未查清：责任分别否定或待定。
- 法律推定过错、行为人不能证明自己没有过错、侵害民事权益并造成损害：过错推定责任成立；行为人能够证明没有过错：不成立。
- 无过错责任：损害与法律规定均成立时成立；即使没有过错也不影响；无法律规定时不成立。
- 侵权行为危及他人人身或财产安全，即使尚未发生实际损害，被侵权人也可以提出预防性请求。任一要件明确为否，请求条件就不成立。例如，侵权行为仍待查，但已排除对人身和财产安全的危险，结论为否。若危险已确认而侵权行为仍待查，结论才待核。

## 待法学复核的问题

1. 第1165条过错、侵害民事权益、损害及因果关系的认定标准与过错推定的具体法定情形。
2. 第1166条无过错责任的法定情形、免责事由及其与过错责任的关系。
3. 第1167条“危及人身、财产安全”的判断与预防性责任方式的适用。

## 范围与验证

- 模型证明的是第1165至1167条所写要件在给定事实输入下的逻辑后果；过错、损害、法定依据与危险事实由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Tort.GeneralLiabilityRules`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Tort/GeneralLiabilityRules.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 35 个候选，2 个无效，33 个有效，拦截 33 个，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/civil_code_tort.md`；全国覆盖登记见 [`data/semantic_coverage/civil-tort-general-liability.json`](../../../data/semantic_coverage/civil-tort-general-liability.json)。
