# 多个人怎么分担责任：民法典第177、178条按份责任与连带责任边界

[English](../../en/topics/civil-commercial/civil-joint-several-liability.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilJointSeveralLiability.lean) · [映射分片](../../mapping/civil-commercial/civil-joint-several-liability.md)

两个以上主体对同一债务承担责任时，是按份承担还是连带承担、份额怎么确定、权利人能否只找其中一人、超额承担后能否追偿，是《民法典》总则编民事责任章的核心规则。本专题逐条建模第177、178条。

## 法源与范围

- [《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百七十七、一百七十八条。
- 未纳入：按份责任与连带责任的具体发生依据及适用范围、责任大小的具体计算、份额比例、实际支付数额、追偿范围、内部关系及与外部债权人、保证或其他责任的衔接。

## 模型核到的边界

- **按份责任（第177条）**：二人以上依法承担按份责任的，能够确定责任大小的各自承担相应责任，难以确定责任大小的平均承担责任；模型把两项分配规则分列，并证明按份责任成立时二者互补；按份责任不成立时两项规则均不成立。
- **连带责任依据（第178条第3款）**：连带责任由法律规定或者当事人约定，并须二人以上主体；法律规定或约定任一成立且主体为二人以上时连带责任成立。
- **连带责任效果（第178条第1、2款）**：连带责任成立时，权利人可请求部分或者全部连带责任人承担责任；责任大小能够确定的按各自责任大小确定份额，难以确定的平均承担；实际承担责任超过自己责任份额的，有权向其他连带责任人追偿。模型将请求全部或部分、按责任大小确定份额、平均承担、超额追偿四个分量分列。

## 算例与边界

- 二人以上承担按份责任且能够确定责任大小：按各自责任大小承担相应责任；难以确定责任大小：平均承担；按份责任不成立：两项规则均不成立。
- 二人以上且法律规定或当事人约定连带责任之一成立：连带责任成立；二者均否定或主体不是二人以上：连带责任不成立。
- 连带责任成立：权利人可请求部分或全部连带责任人承担责任；责任大小确定：按责任大小确定份额；难以确定：平均承担；实际承担超过自己份额：追偿权成立。
- 已排除连带责任，即使是否超额承担待查，追偿权也不成立。已确认连带责任时，超额承担待查才使追偿权待核。未超额承担时无追偿权。

## 待法学复核的问题

1. 按份责任与连带责任的具体发生依据、责任大小的计算标准及份额确定方法。
2. 连带责任中“部分或者全部”请求权的范围、内部份额与外部请求的关系。
3. 追偿权的范围、实际承担超过份额的认定以及与其他责任形态的衔接。

## 范围与验证

- 模型证明的是第177、178条所写要件在给定事实输入下的逻辑后果；责任大小、份额、支付数额与追偿范围由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilJointSeveralLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilJointSeveralLiability.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 47 个候选，0 个无效，47 个有效，拦截 47 个，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/civil_code_general.md`；全国覆盖登记见 [`data/semantic_coverage/civil-joint-several-liability.json`](../../../data/semantic_coverage/civil-joint-several-liability.json)。
