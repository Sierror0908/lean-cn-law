# 一般项目主表应补税额 / Current general-item VAT settlement

**法源 / Source.** [国家税务总局公告2026年第24号](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5254020/content.html)，自2027年1月1日起施行。附件1主表 0B11、0B20、0C01、0C02 各栏公式，以及附件2主表填写说明（十三）至（十八）。本模块只核验一般项目本期数，表内 0B10 整栏为零；不把“不发生简易计税”当作本栏必为零，因为有关汇总纳税分支机构预征税额也可能取到该栏。金额以已核实的非负整数分传入。

SAT Announcement No. 24 of 2026 applies from 1 January 2027. The slice checks the current-period general-items column, Annex 1 form rows 0B11, 0B20, 0C01 and 0C02 and Annex 2 instructions (13)–(18), only when the entire 0B10 cell is zero. Absence of simplified-method activity alone does not establish this, since certain branch prelevies can also feed that cell. Inputs are already verified nonnegative fen amounts.

**衔接 / Mapping.** 在 0B10 = 0 时，0B09 不得超过 0B07；0B11 不得超过 0B07−0B09；0B20 = 0B07−0B09−0B11；0C01 不得超过 0B20；0C02 = 0B20−0C01。0B09、0B11、0C01 都是已核实的实际填报额，不是资格、池内余额或已缴款的同义词。拒算返回无结果，不截断，也不判申报无效。

When 0B10 is zero, the calculation verifies each of those caps before producing 0B20 and 0C02. The adjustments are confirmed amounts actually entered, not general entitlement, outstanding balances or total prepayment. An out-of-scope input is not silently clamped and is not a ruling of legal invalidity.

**核验 / Verification.** [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/VatCurrentSettlement.lean)证明接收／拒算充要条件和两段金额守恒，算例覆盖零值、超限与恰好抵完。本切片的 0C02 只表示非负应补额，不推断退税、预缴余额结转或具体政策资格。

The model proves the acceptance/rejection characterization and conservation at both stages. Zero, exact offsets and over-cap inputs are tested. The result is a nonnegative amount due in this bounded slice, not an eligibility or refund determination.
