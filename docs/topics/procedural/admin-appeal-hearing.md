# 行政上诉案件何时可以不开庭

[English](../../en/topics/procedural/admin-appeal-hearing.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/AdministrativeLitigation/AdminAppealHearing.lean) · [既有规范条目 i_142、i_143](../../../CnLawNational/N/Procedural/S002/Part002.lean)

## 法条与适用范围

仅讨论依法受理的行政上诉。依据[《中华人民共和国行政诉讼法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_ba3b20d736d14aeeb1ace665f0f51a21.html)（2017 年 6 月 27 日第二次修正，[该次修改自 7 月 1 日起施行](https://www.yixing.gov.cn/doc/2017/06/28/609033.shtml)）。

> 第八十六条　人民法院对上诉案件，应当组成合议庭，开庭审理。经过阅卷、调查和询问当事人，对没有提出新的事实、证据或者理由，合议庭认为不需要开庭审理的，也可以不开庭审理。
>
> 第八十七条　人民法院审理上诉案件，应当对原审人民法院的判决、裁定和被诉行政行为进行全面审查。

模型按第八十六条的“和”累积检查三个步骤。[最高法繁简分流意见](https://www.court.gov.cn/shenpan/xiangqing/306061.html)（法发〔2021〕17号，2021 年 6 月 1 日施行）第十六条第一款对不服一审行政裁定、当事人认为一审裁判适用法律法规错误两类上诉使用“阅卷、调查或者询问当事人”，仍要求没有提出新的事实、证据或者理由。第二款另规定简便询问方式及例外。涉及这些情形须另核意见，模型不裁断两种表述的适用关系，也不据此认定漏洞。

## 逐项核验

`Appeal` 记录选择审理方式时的七项事实。是否属于新增事项、合议庭如何判断由外部提供。`mayOmit_iff` 和 `hearingRequired_iff` 分别给出许可和阻断的充要条件。任一新增事项已确认，即使其他情况待核，也阻断例外（`newMatter_requires_hearing`）。

假定阅卷、调查、询问均已完成，合议庭认为无需开庭，也没有提出新事实或新证据。`groundsOnly` 证明下表覆盖新理由的全部状态。

| 新理由 | 此时的选择 |
|---|---|
| 已提出 | 须开庭 |
| 确认未提出 | 可开庭，也可不开庭 |
| 尚待核实 | 可开庭，能否省略开庭待核 |

`check` 以已知的审理记录核验这两条。无论是否开庭，未组成合议庭、未全面审查原审裁判（按案为判决或裁定）、未全面审查被诉行政行为，任一项都导致核验不通过（`missingDuty_rejected`）。三项均完成时，开庭通过核验，不开庭则取决于 `mayOmit`（`check_iff`、`bothModes_iff`、`unresolved_iff`）。核验不涉及受理条件、合议庭具体组成或案件实体结论。
