---

## 民法典 · 同日遗嘱的设立先后与抵触范围

两份自书遗嘱都写着同一天，甲将同一套房屋全部给一人，乙全部给另一人。假定两项处分均有效且未撤回。若录像等证据足以证明乙在后，房屋这一项以乙为准。若只能证明同日，单凭日期无法指定在后者。另有一笔存款的处分互不抵触时，房屋的争议不决定存款归属。

[《中华人民共和国民法典》](https://www.court.gov.cn/zixun/xiangqing/233181.html)（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）第 1142 条第 3 款为主，第 1134 条仅提供自书遗嘱的日期记载要求。[逐项比较模型](../../../CnLaw/Semantics/CivilCommercial/Succession/WillPriority.lean)与[同日遗嘱复核意见](https://github.com/lean-cn-law/lean-cn-law/issues/2263#issuecomment-7757024888)对应。

| 核验问题 | 判断范围 | 公开定理 |
| --- | --- | --- |
| 何时需要比较 | 候选处分与至少一项仍可参与比较的处分抵触。受益人不同不能替代抵触认定。 | `applies_iff`、`no_rival`、`irrelevant_item` |
| 先后能否确定 | 同日可补充已查明的顺序。顺序未知与确属同时分列。已核实的异日日期与其他顺序认定不一致时退回待核。 | `pair_order`、`same_date_evidence`、`later_date_check`、`earlier_date` |
| 三份以上如何处理 | 逐项核对所有可能抵触的处分。另一项已撤回则排除，撤回待核且可能在后则保留争议。输入顺序不影响结果。 | `strictly_last_iff`、`third_will`、`permutation`、`strict_priority_asymmetric` |

`priority` 每次只问一项处分能否据本款严格在后而优先。调用方须列全同一争议部分的其他处分并核定效力、撤回、变更与抵触范围。顺序以候选相对另一项为准，跨次比较须一致。`datedRival` 仅接收已经核实的实际设立日期。日期待核时直接使用全案查明的顺序，仍不明则留空。

[既有日期比较与一期修法设想](../../../CnLaw/Semantics/CivilCommercial/Succession/Basic.lean)保留用于研究。未证实严格在后，不自动推定另一份在后、遗嘱无效、均分或转为法定继承。真实意思解释、举证后果、跨期适用及财产分配另审。
