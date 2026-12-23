# 分期履行从哪天起算、法院能否主动适用时效、仲裁时效怎么衔接：民法典第189、193、198条的边界

[English](../../en/topics/civil-commercial/civil-prescription-special-rules.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilPrescriptionSpecialRules.lean) · [映射分片](../../mapping/civil-commercial/civil-prescription-special-rules.md)

诉讼时效除了三年期间和一般起算点，还有分期履行起算、法院不得主动适用以及仲裁时效衔接等特别规则。《民法典》总则编第189、193、198条分别处理这三类问题。本专题逐条建模，与已有的诉讼时效期间、特殊起算点、中止中断等专题互补。

## 法源与范围

- [《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百八十九、一百九十三、一百九十八条。
- 第188、192、195、199条等既有 `CivilTimeLimits` 及第190、191、194、196、197条既有专题另核，本专题不重复。
- 未纳入：同一债务分期履行约定的存在与同一债务判断、各期期限及最后一期届满日计算；当事人是否提出时效抗辩、法院是否主动适用；法律是否规定仲裁时效、具体仲裁时效期间与起算及具体期间计算。

## 模型核到的边界

- **分期履行起算（第189条）**：当事人约定同一债务分期履行的，诉讼时效期间自最后一期履行期限届满之日起计算。模型把“分期履行规则是否触发”和“起算日是否符合最后一期届满日”分列，未约定分期履行时不以最后一期为起算锚点。
- **法院不得主动适用（第193条）** 人民法院不得主动适用诉讼时效。对同一请求，在同一判断时点，第一列只看当事人是否提出时效抗辩，抗辩能否成立另核。第二列判断法院是否在当事人未提出抗辩时主动适用了诉讼时效。
- **仲裁时效衔接（第198条）**：法律对仲裁时效有规定的，依照其规定；没有规定的，适用诉讼时效的规定。模型证明特别规定与一般规定在成立、否定、待定三态下互补。

## 算例与边界

- 当事人约定同一债务分期履行，起算日等于最后一期履行期限届满日：符合第189条；起算日不是最后一期届满日：不符合；未约定分期履行：第189条规则不触发。
- 对同一请求，在同一判断时点，若抗辩是否提出仍待查，但已确认法院未主动适用时效，第一列待核，第二列为否。若法院已主动适用，抗辩仍待查，两列均待核。若再查明当事人没有提出抗辩，第一列为否，第二列为是。
- 法律对仲裁时效有规定：适用特别规定；没有规定：适用诉讼时效规定；是否有规定待查：两项适用分量均待定。

## 待法学复核的问题

1. “同一债务分期履行”的范围、各期期限与最后一期届满日的具体计算。
2. “人民法院不得主动适用诉讼时效”与当事人抗辩、释明义务及二审、再审中的适用边界。
3. 仲裁时效特别规定与诉讼时效规定的衔接、具体仲裁时效期间与起算规则。

## 范围与验证

- 模型证明的是第189、193、198条所写要件在给定事实输入下的逻辑后果；分期履行与时效适用事实由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilPrescriptionSpecialRules`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilPrescriptionSpecialRules.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 23 个候选，0 个无效，23 个有效，拦截 23 个，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/civil_code_general.md`；全国覆盖登记见 [`data/semantic_coverage/civil-prescription-special-rules.json`](../../../data/semantic_coverage/civil-prescription-special-rules.json)。
