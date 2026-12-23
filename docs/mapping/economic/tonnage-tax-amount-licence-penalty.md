## 船舶吨税应纳税额、执照填发与继续有效、执照副本与罚款幅度

《中华人民共和国船舶吨税法》 · cn_05_051 · 2017-12-27 通过，2018-07-01 施行，2018-10-26 修正版为现行版本 · 核对 2026-12-17

模块 `CnLaw.Semantics.Economic.TonnageTax.AmountLicencePenalty` · 命名空间 `CnLaw.Semantics.Economic.TonnageTax.AmountLicencePenalty`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 2、4 第1款、5、21 净吨位定义 | 税目、税率依照所附《吨税税目税率表》执行，按照净吨位和执照期限征收；净吨位以船籍国（地区）政府签发或者授权签发的吨位证明书标明者为准，应纳税额为净吨位乘以适用税率，净吨位越大税额不减，净吨位为零时税额为零；净吨位来源未确认、净吨位为负或者税率为负时不产生金额，不编码为零。附表各档具体税率数值不在本专题内，适用税率由外部核定。 | `taxPayable_of_established`, `taxPayable_unestablished_none`, `taxPayable_invalid_none`, `taxPayable_monotone_tonnage`, `taxPayable_zero_tonnage` |
| 6 第2款 | 应税船舶负责人缴纳吨税或者提供担保后，海关负有按照其申领的执照期限填发吨税执照的义务。义务触发与期限履行分列：第一分量只取决于主体与缴纳、担保至少其一，填发期限相符、未核或者错发均不影响义务已发生；第二分量为履行合规，期限相符时合规、错发时不合规、未核时未定。义务未触发时两分量均保留未定，不推定海关不得填发。 | `licenceIssuance_duty_iff`, `licenceIssuance_duty_independent_of_term`, `licenceIssuance_compliance_iff`, `licenceIssuance_compliance_negated_iff`, `licenceIssuance_never_negated`, `licenceIssuance_undetermined_propagates` |
| 15 | 执照期限内因税目税率调整或者船籍改变导致适用税率变化的，执照继续有效；因船籍改变的，办理出入境手续时应当提供船籍改变的证明文件。第2款未明写第1款的有效期限制，证明义务并列两读法：第二分量文义读法只按第2款明文（因船籍改变导致适用税率变化且办理出入境手续），第三分量体系读法另加仍在执照期限内的推定条件；有效期未核时文义读法可成立而体系读法未定。仅因税目税率调整的，两读法均不给出证明义务结论；不触发本条不等于执照失效；何种读法为准待法学复核。 | `rateChangeContinuation_continues_iff`, `rateChangeContinuation_proof_literal_iff`, `rateChangeContinuation_proof_systematic_iff`, `rateChangeContinuation_schedule_only` |
| 16 | 吨税执照在期满前毁损或者遗失的，应当向原发照海关书面申请核发吨税执照副本，不再补税。书面申请义务与申请后效果分列：第一分量申请义务在期满前毁损或者遗失时即成立，不以已经申请为前提；第二、第三分量另须已书面申请，核发副本义务成立且补税被明确否定。条文未限定申请主体，不另设主体门控；未申请时不推定仍须补税。 | `duplicateLicence_applicationDuty_iff`, `duplicateLicence_iff`, `duplicateLicence_undetermined_propagates` |
| 18 | 有列明行为之一的，罚款二千元以上三万元以下，含两端；幅度外为否定，行为被否定或者未定时保留未定（成立、否定、未定三者均有全称充要）。不缴或者少缴应纳税款是与列明行为并列的独立触发情形，不以列明行为成立为前提，罚款为该税款百分之五十以上五倍以下且不低于二千元，含各端，同样三者全称充要。该税款为正数但低于四百元时五倍上限低于二千元下限，三项约束无共同取值；达到四百元时幅度非空，恰为四百元时幅度内罚款唯一为二千元。两路径独立核对属解释前提，竞合时是否并罚、法定最低额与五倍上限冲突时谁优先，条文未明示，本模型只核各自幅度纯交集，不虚构优先顺序。 | `baseFine_established_iff`, `baseFine_negated_iff`, `baseFine_undetermined_iff`, `baseFine_boundaries`, `unpaidFine_established_iff`, `unpaidFine_negated_iff`, `unpaidFine_undetermined_iff`, `unpaidFine_boundaries`, `unpaidFine_empty_below_400`, `unpaidFine_nonempty_at_least_400`, `unpaidFine_unique_at_400` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S051）。第1、3、4条第2款、8、10、12、14、17条已有既有模块登记，第9条免征已有既有证明，本专题不重证；附表各档具体税率数值、拖船与游艇折合净吨位及百分之五十计征不在本专题内。第18条不缴或者少缴税款低于四百元时三项约束无共同取值，属于有待司法解释、行政解释或实施细则填补的规范空白还是有意设计，待法学复核，未主张立法缺陷；第16条申请主体条文未明示，本模型不另设主体门控，实务申请资格待法学复核；第15条证明义务文义与体系两读法何者为准、第18条两路径竞合与最低额优先序均属解释前提，待法学复核。
