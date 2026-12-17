# 已知受遗赠，75 天后才知道遗赠人去世，60 日从哪天算？

假设算例，起算依据待复核。受遗赠人在遗赠人去世前就知道遗赠安排，去世 75 天后才获悉死讯，次日表示接受。若从死亡日起算，声明逾期。若按征求意见稿从获悉死讯日起算，声明在期内。

## 同一份声明，两个截止日

遗赠人以有效遗嘱把个人财产留给法定继承人以外的朋友。朋友在遗赠人去世前就知道这项安排。假设遗赠人于 2026 年 1 月 10 日去世，朋友于 3 月 26 日才获悉死讯，3 月 27 日作出并送达接受声明。

假定知悉日期有证据支持，此前没有接受或放弃行为，声明本身符合要求，两个末日都无须顺延。只改变起算依据，起算当日不计入。

| 假设的起算依据 | 第 1 日 | 第 60 日 | 3 月 27 日的声明 |
| --- | --- | --- | --- |
| 1 月 10 日死亡（个案释法外推，待核） | 1 月 11 日 | 3 月 11 日 | 第 76 日，逾期 |
| 3 月 26 日获悉死讯（拟议规则） | 3 月 27 日 | 5 月 25 日 | 第 1 日，期内 |

## 哪些依据能回答这个问题？

**现行条文。** [《民法典》](https://www.court.gov.cn/zixun/xiangqing/233181.html)于 2020 年 5 月 28 日通过，2021 年 1 月 1 日施行。第 1121 条第 1 款规定继承从死亡时开始。[第 1124 条第 2 款](https://sdcourt.gov.cn/dyzy/372897/xfsd57/6177965/index.html)规定受遗赠人知道受遗赠后有六十日表示接受或放弃，到期没有表示视为放弃。第 201、203 条规定计日和末日处理。死亡日期本身无法证明朋友何时获悉死讯。

**个案释法。** 据[北京市石景山区人民法院 2024 年 2 月 27 日发布的案例](https://sjsqfy.bjcourt.gov.cn/article/detail/2024/02/id/7818576.shtml)，遗赠人于 2022 年 7 月 3 日去世，受遗赠人于 7 月 5 日在葬礼上出示遗嘱。将该案死亡日起算的解释用于迟知 75 天的情形，仍需直接依据。

**拟议规则。** 最高人民法院于 2026 年 11 月 10 日公布的[继承编解释（二）征求意见稿第 12 条第 1 款](https://www.court.gov.cn/hudong/xiangqing/516691.html)提出，继承开始前已知遗赠的，从知道被继承人死亡之日起算。这里只比较该稿，不赋予草案法律效力。

## Lean 证明了什么？

把 1 月 10 日记为第 0 日，知悉和声明分别落在第 75、76 日。下列两行取自[算例证明 `march_declaration`](https://github.com/lean-cn-law/lean-cn-law/blob/22a3141e50847fce61c74cdf86687ae5d0c270b2/CnLaw/Semantics/CivilCommercial/Succession/LegacyAcceptance.lean#L215-L223)，分别表示逾期和期内。

```lean
assess some .caseDeath 0 (.beforeDeath (some 75)) 76 = .late ∧
assess some .draftNotice 0 (.beforeDeath (some 75)) 76 = .within
```

[分歧证明 `disputed_readings_disagree`](https://github.com/lean-cn-law/lean-cn-law/blob/22a3141e50847fce61c74cdf86687ae5d0c270b2/CnLaw/Semantics/CivilCommercial/Succession/LegacyAcceptance.lean#L225-L229)给出同一声明产生不同结果的例子。[两种读法的适用范围](https://github.com/lean-cn-law/lean-cn-law/blob/22a3141e50847fce61c74cdf86687ae5d0c270b2/CnLaw/Semantics/CivilCommercial/Succession/LegacyAcceptance.lean#L31-L38)明确将这两种迟知假设排除在模型的现行规则集之外。证明只能比较给定前提下的结果，无法替法院认定证据或选择起点。

## 还缺哪一种裁判？

[向遗赠期限复核讨论补充依据](https://github.com/lean-cn-law/lean-cn-law/issues/172)。请提供生效裁判原文、日期和相关段落，分开列明法院认定的事实与说理。尤其想核对生前已知遗赠、死亡逾六十日后才首次得知死讯、此前未作表示，且起算点直接决定结果的案件。

- **法源核对（2026-12-16）**　按上述版本比较。若公布正式解释，保留这份草案对照，按[法源变更影响追踪](https://github.com/lean-cn-law/lean-cn-law/issues/2147)另核条文差异、施行日期和受影响的结论。
- **证明核验（2026-12-16）**　固定版本的遗赠期限模块已通过 Lean 4.36.0 编译。
- **人工复核（2026-12-16）**　迟知情形的起算依据与本页表述仍待独立法学复核。
