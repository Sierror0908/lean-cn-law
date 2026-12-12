## 保险事故迟延通知的免责范围

[《中华人民共和国保险法》第二十一条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4c715a53f3d4402c89f62ae77809f638.html)（2015 年 4 月 24 日第三次修正，限该版本适用的事故）规定，投保人、被保险人或者受益人知道保险事故发生后负及时通知义务。[InsuranceNotice](../../../CnLaw/Semantics/CivilCommercial/Insurance/InsuranceNotice.lean) 只处理其他给付条件已满足的事故。及时性、过错、多人之间的归责、因果关系和另途知情均须事先查明，待查时不能把未知填作否定。模型不设固定报案时限。

`Notice.late` 包括知情后未通知。`Impact.difficulty` 表示迟延导致事故性质、原因、损失程度等难以确定，参数只计最终因此无法确定的部分，可以为零。按分将索赔额分成已确定、其他原因无法确定和迟延导致无法确定三项，不重复计算。`positive_iff` 和 `qualifying_exact` 证明，只有故意或重大过失迟报、保险人没有通过其他途径及时知道也不应当及时知道事故发生，且第三项为正时，本条免责上限才为正，此时恰等于第三项。`protected_remainder` 保护前两项免受本条扣减，`full_iff` 刻画正额索赔全部落入免责范围的条件。
