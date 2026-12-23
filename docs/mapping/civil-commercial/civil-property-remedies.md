## 《民法典》第233至239条 · 物权保护请求与救济并用

[《中华人民共和国民法典》](https://www.court.gov.cn/zixun/xiangqing/233181.html)（`cn_03_001`，2020 年 5 月 28 日通过，2021 年 1 月 1 日施行）。

模块 `CnLaw.Semantics.CivilCommercial.Property.RealRightRemedies` · 命名空间 `CnLaw.Semantics.CivilCommercial.RealRightRemedies`。

区分程序途径、利害关系人请求确认、权利人请求返还或消除危险、实物修复与损害赔偿。单项请求逐一判断后再核两项并用的依据。

| 条款 | 判断对象与适用边界 | 证明 |
| --- | --- | --- |
| 第233条 | 物权受侵害时权利人可以通过和解、调解、仲裁、诉讼等途径解决。只核一般途径入口，具体仲裁协议、受案与诉讼条件另查。 | `art233_resolution_route_established_iff`, `art233_resolution_route_negated_iff` |
| 第234条 | 利害关系人遇有物权归属或内容争议可以请求确认权利。请求人不必先取得确认结论，本条也未要求先有财产损害。 | `art234_confirmation_established_iff`, `art234_confirmation_negated_iff` |
| 第235条 | `holder` 只核请求人是否对该物享有物权。对方实际占有且已查明无可对抗请求人的占有依据时，三项事实通过初筛。占有依据待核时不能按无依据处理。具体请求权能、返还方向与受领人另核，不能由抵押权直接推定应向抵押权人交付。 | `art235_recovery_established_iff`, `art235_recovery_negated_iff` |
| 第236条 | 已经妨害或者可能妨害物权时，权利人可请求排除妨害或消除危险。本项只判断请求入口，具体应采用何种措施仍取决于事实。 | `art236_interference_relief_established_iff`, `art236_interference_relief_negated_iff` |
| 第237条 | 造成动产或不动产毁损时，权利人可以依法请求修理、重作、更换或恢复原状。只核同一物的毁损与因果关联，不判断每种措施是否可行。 | `art237_physical_restoration_established_iff`, `art237_physical_restoration_negated_iff` |
| 第238条 | 侵害物权并因此造成权利人损害时，可以依法请求损害赔偿或其他民事责任。仅核本条明列的损害与因果条件，归责原则和金额另核。 | `art238_property_damages_established_iff`, `art238_property_damages_negated_iff` |
| 第239条 | 排除妨害或消除危险与赔偿各有依据且侵害情形支持并用时，两项可合并适用。复用第236、238条模型核对同一权利人的单项请求，并用受阻不消灭单项救济。 | `art239_concurrent_relief_established_iff`, `art239_concurrent_relief_negated_iff` |

每组定理分别给出成立与否定的充要条件，其余输入为待核。必要条件中有一项被明确否定时，其他条件待核也不改变否定结果。备选条件中有一项成立时，其他条件待核也不改变成立结果。否定待核事实仍得到待核。

7 份类型化词表沿用相应判断的引文。Lean 核查 18 个词项的出处和解码。词表保留明示例举的开放性。例如，`art233DisputeRouteTermsMap` 将“和解”解码为 `.negotiation`。

只判断本章明示的请求入口。具体途径的程序前提、无权占有的认定、责任归属、时效与重复受偿另核。第239条对并用保留个案判断。

[源码](../../../CnLaw/Semantics/CivilCommercial/Property/RealRightRemedies.lean) · [覆盖登记](../../../data/semantic_coverage/civil-property-remedies.json) · [专题算例](../../topics/civil-commercial/civil-property-remedies.md)

本地全量变异生成 91 个候选，其中 5 个无效，86 个有效，有效变异全部拦截，存活 0 个。

```sh
python3 scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Property/RealRightRemedies.lean --max-mutants-per-module 0 --check-downstream --fail-on-survived
```
