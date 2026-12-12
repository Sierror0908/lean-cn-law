## 行政处罚法第二十八条的没收与退赔

[《中华人民共和国行政处罚法》](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_76d37c09bd594d67b80ec2aa6fababcc.html)于 2021 年 1 月 22 日修订，依第八十六条自 2021 年 7 月 15 日施行。[第二十八条两款](../../../corpus/administrative_penalty_law/第028条.md)对应 `CnLaw/Semantics/Administrative/AdministrativePenalty/AdministrativePenaltyProceeds.lean`。

- 第一款限定行政机关实施行政处罚的场景。`correction_required` 证明责令改正或者限期改正的义务独立于金额结果。
- 第二款以实施违法行为取得的款项为一般口径。法律、行政法规、部门规章另有计算规定时，`special_priority` 转交特别规则。例如[市场监管总局令第 118 号](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2026/art_53dd6551a84e4300babb0a8e6025fbb1.html)（2026 年 3 月 20 日施行）第二、四条涉及市场监管案件中合法必要支出的扣除，本模型不计算该扣除。
- 款项归属、特别规则适用及每笔依法应退赔部分由外部认定。逐笔标记是核算假设，不裁断民事赔偿总额。以分计，无所得用空表表示。`invalid_iff` 排除零额行或退赔标记超过该笔所得的清单。即使两笔各收 1 分，分别标记 2 分和 0 分，合计相等也不能通过。
- `valid_conserves` 证明任意有效清单均有核算结果，没收额加应退赔额等于取得款项总额。`zero_iff_all_due` 将零没收精确对应到逐笔全额应退赔。`regroup` 保证分拆、合并前后均有效且分别保留取得和应退赔两项合计时，结果相同。
