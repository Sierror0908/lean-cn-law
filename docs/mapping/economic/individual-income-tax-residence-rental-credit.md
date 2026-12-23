## 个人所得税法居民个人判定、财产租赁所得应纳税所得额、公益慈善捐赠扣除、境外所得抵免与扣缴手续费

《中华人民共和国个人所得税法》 · cn_05_002 · 2018-08-31 第七次修正，2019-01-01 起全面施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.Taxation.ResidenceRentalDonationCredit` · 命名空间 `CnLaw.Semantics.Economic.Taxation.ResidenceRentalDonationCredit`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 1 | 在中国境内有住所，或者无住所而一个纳税年度内在中国境内居住累计满一百八十三天的个人，为居民个人；无住所而累计不满一百八十三天的个人，为非居民个人。恰满一百八十三天在内、一百八十二天半在外；住所未定而天数已满一百八十三天时居民身份仍成立，天数未满时保持未定；住所确立时居住天数不再参与判定，即使天数输入非法也不改变结论；负天数或者超过三百六十六天且住所未确立时，对任意此类天数结果恒未定。 | `residentStatus_established_iff`, `residentStatus_negated_iff`, `residentStatus_boundary`, `residentStatus_domicile_established_any_days`, `residentStatus_invalid_days_undetermined`, `residentStatus_invalid_days_undetermined_all` |
| 6.1（四） | 财产租赁所得每次收入不超过四千元的，减除费用八百元；四千元以上的，减除百分之二十的费用，其余额为应纳税所得额。恰为四千元时两档公式同为三千二百元，无断崖；三千九百九十九元九角九分时为三千一百九十九元九角九分，四千元零一分时为三千二百元零八厘（舍入前精确值）；收入为零时余额为负八百元，条文未规定钳制为零，如实给出，收入为八百元时余额为零；任意负收入恒不产生结果；应纳税所得额随收入单调不减。输出为应纳税所得额而非应纳税额。 | `rentalTaxableIncome_low_formula`, `rentalTaxableIncome_high_formula`, `rentalTaxableIncome_at_threshold`, `rentalTaxableIncome_below_expense_negative`, `rentalTaxableIncome_monotone`, `rentalTaxableIncome_negative_none` |
| 6.3 | 个人将其所得对教育、扶贫、济困等公益慈善事业进行捐赠，捐赠额未超过纳税人申报的应纳税所得额百分之三十的部分，可以从其应纳税所得额中扣除；国务院规定实行全额税前扣除的，从其规定。恰达百分之三十上限时全额可扣，超过一分时只扣上限；全额扣除确立时扣除捐赠额全额，申报应纳税所得额不再参与判定；全额扣除未定且捐赠额非负时，对任意申报额，扣除额为捐赠额全额当且仅当十倍捐赠额不超过三倍申报额，否则恒无结果（申报二十万元、捐五万元时全额可扣，捐六万零一分时待核；全额扣除确立时申报额为负仍全额可扣）；任意负捐赠额恒无结果，全额扣除未确立时任意负申报额恒无结果；非公益慈善捐赠或者性质未定时本条不适用，不编码为零扣除。输出为可扣除金额而非应纳税额。 | `donationDeduction_capped_formula`, `donationDeduction_at_cap_boundary`, `donationDeduction_full_overrides_cap`, `donationDeduction_undetermined_under_cap_determined`, `donationDeduction_not_charitable_none`, `donationDeduction_invalid_none`, `donationDeduction_undetermined_iff`, `donationDeduction_undetermined_declared_200000`, `donationDeduction_negative_donation_none`, `donationDeduction_negative_declared_none_without_full` |
| 7 | 居民个人从中国境外取得的所得，可以抵免已在境外缴纳的个人所得税税额，但抵免额不得超过境外所得依照本法规定计算的应纳税额。抵免额为境外已缴税额与上限两者较小者，境外已缴超过上限的部分不予抵免；恰达上限时全额抵免；非居民个人或者居民身份未定时本条不适用，不编码为零抵免；境外已缴税额或者上限任一为负时恒不产生结果；抵免额随境外已缴税额单调不减。 | `foreignTaxCredit_formula`, `foreignTaxCredit_over_cap_not_credited`, `foreignTaxCredit_under_and_at_cap`, `foreignTaxCredit_not_resident_none`, `foreignTaxCredit_invalid_none`, `foreignTaxCredit_monotone_paid`, `foreignTaxCredit_negative_none` |
| 17 | 对扣缴义务人按照所扣缴的税款，付给百分之二的手续费。所扣缴税款五十元时手续费一元，为零时手续费为零，一分时手续费为百分之二分（舍入前精确值）；非扣缴义务人或者身份未定时本条不适用，不编码为零手续费；任意负税款恒不产生结果；手续费恒小于所扣缴税款（税款为正时）且随税款单调不减。 | `withholdingFee_formula`, `withholdingFee_concrete`, `withholdingFee_not_agent_none`, `withholdingFee_lt_withheld`, `withholdingFee_monotone`, `withholdingFee_negative_none` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S002）并与语料 corpus/income_tax_law.md 对照，全法共22条。既有登记仅第4条不重证；第3条税率表与年终奖单独计税已有既有模块与在审专题，不在本专题内。金额输入以整数分计，比例计算结果为有理数分的舍入前精确值。事实未定时按强克莱尼三值语义传播，未定只在可能影响结果时使结果未定或者无结果。待法学复核：居住天数计算口径；财产租赁收入低于八百元时负余额的征管处理；境外抵免超过上限部分的结转；公益慈善事业范围与全额扣除目录。
