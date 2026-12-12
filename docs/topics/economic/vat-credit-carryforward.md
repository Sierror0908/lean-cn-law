# 正式新表连续所属期的留抵结转 / Credit carryforward

[国家税务总局公告2026年第24号](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5254020/content.html)自2027年1月1日起施行。附件1「主表」L12–L15 与附件2主表填写说明（七）至（十二）为本模型来源。0B03 填上一税款所属期 0B08，单期 0B05 = 0B02 + 0B03 − 0B04，0B06 = min(0B05, 0B01)，0B07 = 0B01 − 0B06，0B08 = 0B05 − 0B06。没有把负的 0B05 或 0B06 截为零。

SAT Announcement No. 24 of 2026 takes effect on 1 January 2027. The model uses main-return Annex 1 cells L12–L15 and the corresponding instructions in Annex 2, items (7)–(12). The formulas above preserve the signed values of rows 0B05 and 0B06.

仅复算同一纳税人连续两个适用正式新表的所属期、一般计税的“一般项目本期数”列。期间、纳税人身份、适用表式、凭证资格和有效期初余额由调用方确认；0B01、0B02、0B04 和起始 0B03 均须是已确认的非负整数分。出现负的 0B04（例如转出明细的负数调整导致合计为负）或其他超出该输入域的情形时，模型不接收该输入，不表示申报无效，也不能把负数强行归零。负的 0B06 是表内有符号中间值，不是新信用额度。0B07 不含后续抵减、退税、预缴等，不能用作最终应缴。模型未涵盖旧表、试点、即征即退、出口、简易计税、退税资格或申报更正。

The model takes independently validated figures in exact fen for consecutive periods of the same taxpayer in the general-items column. Input rows 0B01, 0B02, 0B04 and the initial 0B03 must be nonnegative. Negative input aggregates, including negative row 0B04 after adjustments, are outside scope and must not be clamped to zero or treated as legally invalid. It does not decide return applicability, invoice eligibility, refund entitlement, amended filings or final liability. A negative row 0B06 is a signed form intermediate, not newly available credit.

[`VatCreditCarryforward.lean`](../../../CnLaw/Semantics/Economic/Taxation/VatCreditCarryforward.lean) 核验 0B07 和 0B08 非负、负数分支结果、第二期期初非负，以及两期有符号金额守恒；算例覆盖部分使用、首期用尽、两期未用和负数分支。不证明外部系统的防重复申报。
