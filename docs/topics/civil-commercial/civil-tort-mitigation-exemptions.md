# 哪些情形可以减轻或免除侵权责任：民法典第1173至1175、1178条的边界

[English](../../en/topics/civil-commercial/civil-tort-mitigation-exemptions.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Tort/MitigationAndExemptions.lean) · [映射分片](../../mapping/civil-commercial/civil-tort-mitigation-exemptions.md)

侵权责任成立后，被侵权人自身过错可能减轻责任，受害人故意可能使行为人不承担责任，第三人原因可能使第三人承担责任，其他法律还可能规定免责或减责情形。《民法典》侵权责任编第1173至1175、1178条处理这些减轻与免责事由。本专题逐条建模。

## 法源与范围

- [《中华人民共和国民法典》](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml)（2020-05-28 通过，2021-01-01 施行，`cn_03_001`）第一千一百七十三、一千一百七十四、一千一百七十五、一千一百七十八条。
- 未纳入：被侵权人过错、同一损害、受害人故意、第三人原因及其他法定免责减责规定的具体认定与因果关系；减轻幅度、与其他责任路径的关系及具体法律条文内容。

## 模型核到的边界

- **与有过失减轻责任（第1173条）**：被侵权人对同一损害的发生或者扩大有过错的，可以减轻侵权人的责任；对发生或扩大任一有过错即产生减轻许可，二者均否定则无许可，待查且无成立项时保持待定。
- **受害人故意免责（第1174条）**：损害是因受害人故意造成的，行为人不承担责任；须受害人故意且损害系因该故意造成。
- **第三人原因（第1175条）**：损害是因第三人造成的，第三人应当承担侵权责任；须有损害且损害系因第三人造成；本条不直接免除其他主体责任，其他责任路径另行判断。
- **其他法定免责减责规定（第1178条）**：本法和其他法律对不承担责任或者减轻责任另有规定的，依照其规定；模型把法定免责规定适用与法定减责规定适用分列。

## 算例与边界

- 被侵权人对损害发生或扩大有过错，任一项成立即可减轻侵权人责任。发生过错成立时，扩大过错待核不影响许可。两项均否定时无此许可。仅在无成立项且至少一项待核时，许可才待核。
- 受害人故意且损害系因该故意造成：行为人不承担责任；受害人故意或因果关系任一项否定：行为人不免责；待查时保持待定。
- 损害因第三人造成：第三人责任成立；无损害或非第三人造成：第三人责任不成立；待查时保持待定。
- 其他法律另有免责规定：法定免责分量成立；另有减责规定：法定减责分量成立；没有相应规定：分别否定；待查：待定。

## 待法学复核的问题

1. 第1173条“同一损害的发生或者扩大”与被侵权人过错的认定及减轻幅度。
2. 第1174条受害人故意的认定及因果关系判断。
3. 第1175条第三人原因与其他责任路径（共同侵权、分别侵权、安全保障义务）的衔接。
4. 第1178条其他法定免责减责规定与一般侵权规则的关系。

## 范围与验证

- 模型证明的是第1173至1175、1178条所写要件在给定事实输入下的逻辑后果；过错、故意、第三人原因及其他法定规定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Tort.MitigationAndExemptions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Tort/MitigationAndExemptions.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 23 个候选，0 个无效，23 个有效，拦截 23 个，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/civil_code_tort.md`；全国覆盖登记见 [`data/semantic_coverage/civil-tort-mitigation-exemptions.json`](../../../data/semantic_coverage/civil-tort-mitigation-exemptions.json)。
