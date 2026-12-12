# 普通正税率境内销项精确复算 / Exact check of domestic output tax

[《中华人民共和国增值税法》](https://szs.mof.gov.cn/zhengcefabu/202412/t20241225_3950494.htm)第7、10、16–18条为本切片依据。只检查已核实的人民币不含税销售额与已确定的普通正税率 6%、9%、13%。不根据商品、服务或合同自动判税率，不覆盖含税换算、外币、红字、零税率、简易计税和额外扣除。

Arts. 7, 10 and 16–18 of the VAT Law anchor this bounded arithmetic. The inputs are validated tax-exclusive RMB sales and an already assigned ordinary positive rate (6%, 9% or 13%). The module does not classify supplies/contracts or cover gross-price conversion, foreign currency, red invoices, zero rates, simplified methods or schedule deductions.

[Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/VatDomesticOutput.lean)的精确内部单位是百分之一分；整分入口仅当结果可整除 100 时转换，不能整分则不提供栏次金额。汇总入口只接受每条复算行都能整分的列表；即使分数凑在一起能成整分，也不替各行决定舍入。这是程序范围，不是法定舍入规则。空清单的算术合计为零，不证明该纳税人确实没有业务。

The exact value uses hundredths of a fen. Conversion to fen is available only if exact. The checked aggregate requires each input line to be independently fen-exact; fractional results are not netted as a substitute for a rounding policy. An empty input list sums to zero, but does not establish an absence of taxable transactions.

[国家税务总局公告2026年第24号](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5254020/content.html)附件2填写说明（五）：一般项目主表 0B01 取附列资料（一）正表第1A行“全部业务”、第12列扣除后销项（应纳）税额的相应合计；即征即退另走第1B。此模块不生成整份附表、不直接写 0B01；仅在无额外扣除、金额已核对且附表结果一致时作交叉复算。

Under SAT Announcement No. 24 of 2026, Annex 2 main-form item (5), general-item 0B01 takes the corresponding sum of post-deduction output tax in schedule (I), row 1A, column 12; immediate refund items use 1B. This module does not generate that schedule or populate 0B01. It checks arithmetic only where no additional deduction applies and the schedule and validated inputs agree.
