# 民事义务从哪里来、民事责任有哪些方式：民法典第176、179条的边界

[English](../../en/topics/civil-commercial/civil-liability-general-forms.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilLiabilityGeneralForms.lean) · [映射分片](../../mapping/civil-commercial/civil-liability-general-forms.md)

民事义务可以来自法律规定或者当事人约定，承担民事责任则有法定的主要方式。责任方式可以单独适用，也可以合并适用，但合并适用不等于每种责任当然成立。《民法典》总则编第176、179条对这些一般问题作出规定。本专题逐条建模。

## 法源与范围

- [《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一百七十六、一百七十九条。
- 既有物业服务、妨害排除等专题将第179条作为辅助来源，本专题只一般枚举与适用方式建模，不重复具体场景判断。
- 未纳入：具体民事义务内容、是否履行或违反义务、损害与责任范围；各责任方式实体构成与执行；惩罚性赔偿的具体法定条件、计算基数、倍数与上限。

## 模型核到的边界

- **民事义务依据（第176条）**：依照法律规定或者按照当事人约定履行民事义务、承担民事责任；法律规定与当事人约定任一成立即有义务依据，均否定时无本条义务依据，存在待查且无成立项时待定。
- **责任方式枚举（第179条第1款）**：十一种主要方式：停止侵害、排除妨碍、消除危险、返还财产、恢复原状、修理重作更换、继续履行、赔偿损失、支付违约金、消除影响恢复名誉、赔礼道歉；以枚举与映射固定。
- **惩罚性赔偿依据（第179条第2款）**：法律规定惩罚性赔偿的，依照其规定；模型只核法定依据是否存在，不自行创设或计算惩罚性赔偿。
- **单独或合并适用（第179条第3款）**：第179条所列责任方式可以单独适用，也可以合并适用；空列表不产生适用，非空列表（一项或多项）符合适用方式要求，但不推定任一责任方式实体成立。

## 算例与边界

- 法律规定或当事人约定任一成立，就有第176条的义务依据。法定依据已成立时，约定待核不影响结论。两项均否定时无此依据。两项都未成立且至少一项待核时，结论才待核。
- 选择停止侵害一项：符合单独适用方式；同时选择返还财产和赔偿损失：符合合并适用方式；空列表：不产生适用。
- 有法律规定惩罚性赔偿：特别依据成立；没有法律规定：不得依第179条第1款一般责任方式直接推定惩罚性赔偿。
- 即使合并选择多项责任方式，各项责任是否成立仍须分别满足实体要件。

## 待法学复核的问题

1. 第176条“民事义务”的法定与约定来源、与责任构成要件的关系。
2. 第179条第十一种责任方式的体系分类、各责任方式之间的关系与适用条件。
3. 惩罚性赔偿的法定依据、计算标准与一般民事责任方式的关系。

## 范围与验证

- 模型证明的是第176、179条所写要件在给定事实输入下的逻辑后果；义务来源、责任方式选择与实体要件由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilLiabilityGeneralForms`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilLiabilityGeneralForms.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 17 个候选，0 个无效，17 个有效，拦截 17 个，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/civil_code_general.md`；全国覆盖登记见 [`data/semantic_coverage/civil-liability-general-forms.json`](../../../data/semantic_coverage/civil-liability-general-forms.json)。
