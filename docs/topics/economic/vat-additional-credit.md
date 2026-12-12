# 增值税加计抵减 2D01 → 0B09 / Additional VAT Credit

[国家税务总局公告2026年第24号](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5254020/content.html)自2027年1月1日起施行。本切片依据附件1《附列资料（二）附1》表内公式和附件2主表（十三）、七（四）第1至8项。只核验一般项目 2D01，第6列＝1＋2−4−5；第7列取第6列与主表0B07较小值；第8列＝6−7。主表一般项目0B09取2D01第7列。第2列取已经核实的“本期发生额”，不是已扣除第4列的净额。

Under [SAT Announcement No. 24 of 2026](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5254020/content.html), effective 1 January 2027, this slice follows the formulas in Annex 1 and the main-return item (13) and section VII(4) of Annex 2, columns 1–8. General-item detail 2D01 column 6 = 1 + 2 − 4 − 5, column 7 is the lesser of column 6 and main-return 0B07, and column 8 = 6 − 7. Column 7 maps to general-item 0B09. Column 2 is the confirmed reported accrual, not a net amount already reduced by column 4.

起始余额可为负；0B07 为核实后的非负金额。第4、5列在本模型中只能传非负扣减金额，不传带减号的变化量。若这两列不满足该约定，或第6列为负，入口返回无结果，需人工核实，不能视为零或不合法申报，也不能丢弃余额。金额用整数分；资格、计提比例、原始金额符号口径、舍入和最终应纳税额均未形式化。

The opening balance may be negative; confirmed 0B07 is nonnegative. Columns 4 and 5 are supplied as nonnegative magnitudes, not signed changes. Unsupported inputs, including negative computed column 6, return no result and require review. This must not be treated as a zero, an invalid return or a discarded balance. Eligibility, accrual rates, upstream sign requirements, rounding and final liability are outside the model.

[财政部、税务总局2023年第43号第三条](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5212095/content.html)支持先进制造业非负可抵减额的分段抵减与零税结转，不是所有主体的资格依据。[税务总局旧表答疑](https://fgk.chinatax.gov.cn/zcfgk/c100024/c5236982/content.html)将负可抵减额计入期末余额，而新表字面孰小公式在负数域会产生不同的栏目结果。这里不推断新表负数申报口径。

[MOF/SAT Announcement No. 43 of 2023, Art. 3](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5212095/content.html) supports the nonnegative branches for advanced manufacturers, not eligibility for all taxpayers. [Official guidance for the old form](https://fgk.chinatax.gov.cn/zcfgk/c100024/c5236982/content.html) carries a negative available amount into the ending balance; the literal new-form minimum would produce different cells in that case. This model does not decide the new-form filing treatment for negative balances.
