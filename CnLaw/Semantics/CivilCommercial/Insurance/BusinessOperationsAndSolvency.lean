import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.Insurance.Common

/-!
# 《中华人民共和国保险法》第四章保险经营规则（第95至116条）

- **正式法名**：《中华人民共和国保险法》（全国目录 `cn_03_010`）
- **版本与施行**：2015 年 4 月 24 日第三次修正并施行（逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/保险法`，共 22 条，全部属于未覆盖目标条款）。
- **已建模条款**（22 条）：第 95 条人身与财产业务分业经营及产险经批兼营短期健康/意外险但书、
  第 96 条再保险分出/分入业务（含明列词表映射）、第 97 条注册资本 20% 保证金精确整数比例与清算专用禁动、
  第 98 条责任准备金提取、第 99 条依法提取公积金、第 100 条保险保障基金缴纳及三项统筹救济用途、
  第 101 条最低偿付能力（认可资产减认可负债精确整数分校验）、第 102 条产险当年自留保费不得超实有资本金加公积金四倍、
  第 103 条每一危险单位承担责任不得超实有资本金加公积金 10% 及超额强制再保险、第 104 条危险单位划分与巨灾方案备案、
  第 105 条审慎再保险、第 106 条资金运用安全性与四类法定形式（含明列词表映射）、
  第 107 条保险资产管理公司保监/证监联合审批与证券法合规、第 108 条关联交易管理与披露制度、
  第 109 条控股股东/实控人/董监高禁止利用关联交易损害公司利益、第 110 条重大事项真实准确完整披露、
  第 111 条销售人员品行与专业能力、第 112 条代理人登记培训及禁止唆使诱导违背诚信、
  第 113 条许可证禁止转让出租出借、第 114 条公平合理拟订条款费率与及时理赔、
  第 115 条公平竞争禁止不正当竞争、第 116 条保险公司及其工作人员十三项禁止经营行为（含明列词表映射）。
-/

namespace CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.BusinessOperationsAndSolvency

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint

/-- 第95条：人身险与财产险分业经营、产险经批兼营短期健康/意外险但书及核准范围合规。 -/
@[legal_model] structure Art95Facts where
  operatesPersonalBusiness : FactStatus
  operatesPropertyBusiness : FactStatus
  personalPartOnlyShortTermHealthOrAccident : FactStatus
  approvedCrossOperationByStateCouncilRegulator : FactStatus
  withinApprovedBusinessScope : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art95BusinessScopeAndSeparation : LegalModel (Art95Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 95) "2"
      "保险人不得兼营人身保险业务和财产保险业务。但是，经营财产保险业务的保险公司经国务院保险监督管理机构批准，可以经营短期健康保险业务和意外伤害保险业务。")
    "保险公司须在核准范围内经营，原则禁止兼营人身与财产保险；仅产险公司经国务院保险监管机构批准可兼营短期健康险与意外伤害险。"
    "超出批准业务范围经营的处罚由第160条规定。"
    (fun f =>
      let both := f.operatesPersonalBusiness.and f.operatesPropertyBusiness
      let crossException :=
        f.personalPartOnlyShortTermHealthOrAccident.and
          f.approvedCrossOperationByStateCouncilRegulator
      f.withinApprovedBusinessScope.and (both.not.or crossException))
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 95) "1"
        "保险公司的业务范围：\n（一）人身保险业务，包括人寿保险、健康保险、意外伤害保险等保险业务；\n（二）财产保险业务，包括财产损失保险、责任保险、信用保险、保证保险等保险业务；\n（三）国务院保险监督管理机构批准的与保险有关的其他业务。")
        "第95条第1款三类业务范围",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 95) "3"
        "保险公司应当在国务院保险监督管理机构依法批准的业务范围内从事保险经营活动。")
        "第95条第3款核准范围经营义务"
    ])
    (externalFacts := ["是否同时经营人身与财产险、人身部分是否限于短期健康/意外、是否获批及是否在核准范围内"])

theorem art95_business_scope_full_spec (f : Art95Facts) :
    (art95BusinessScopeAndSeparation.expected f = .established ↔
      f.withinApprovedBusinessScope = .established ∧
      ((f.operatesPersonalBusiness = .negated ∨ f.operatesPropertyBusiness = .negated) ∨
       (f.personalPartOnlyShortTermHealthOrAccident = .established ∧
        f.approvedCrossOperationByStateCouncilRegulator = .established))) ∧
    (art95BusinessScopeAndSeparation.expected f = .negated ↔
      f.withinApprovedBusinessScope = .negated ∨
      (f.operatesPersonalBusiness = .established ∧ f.operatesPropertyBusiness = .established ∧
       (f.personalPartOnlyShortTermHealthOrAccident = .negated ∨
        f.approvedCrossOperationByStateCouncilRegulator = .negated))) := by
  simp [art95BusinessScopeAndSeparation, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, and_assoc]

/-- 第96条明列的两类再保险业务。 -/
@[legal_model, legal_non_action] inductive Art96ReinsuranceKind where
  | cededInsurance
  | assumedInsurance
  deriving DecidableEq, Repr

@[legal_model] def art96ReinsuranceKinds : LegalModel (List Art96ReinsuranceKind) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 96) "1"
      "经国务院保险监督管理机构批准，保险公司可以经营本法第九十五条规定的保险业务的下列再保险业务：\n（一）分出保险；\n（二）分入保险。")
    "第96条明列保险公司经批准可经营的分出保险与分入保险两类再保险业务。"
    "再保险业务前提仍受第95条基础业务范围及国务院保险监管机构批准约束。"
    [.cededInsurance, .assumedInsurance]

@[legal_model] def art96ReinsuranceKindsMap : EnumerationMapping art96ReinsuranceKinds :=
  art96ReinsuranceKinds.mapAtoms [("分出保险", .cededInsurance), ("分入保险", .assumedInsurance)]

@[legal_model] structure Art96Facts where
  approvedByStateCouncilRegulator : FactStatus
  relatesToArt95Business : FactStatus
  isCededOrAssumedReinsurance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art96ReinsuranceAuthorization : LegalModel (Art96Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 96) "1"
      "经国务院保险监督管理机构批准，保险公司可以经营本法第九十五条规定的保险业务的下列再保险业务：\n（一）分出保险；\n（二）分入保险。")
    "经国务院保险监管机构批准，保险公司可就第95条业务经营分出保险或分入保险。"
    "审慎选择再保险接受人另见第105条。"
    (fun f => fsAnd3 f.approvedByStateCouncilRegulator f.relatesToArt95Business
      f.isCededOrAssumedReinsurance)
    (externalFacts := ["监管批准、是否属第95条业务及是否分出或分入再保险"])

theorem art96_reinsurance_full_spec (f : Art96Facts) :
    (art96ReinsuranceAuthorization.expected f = .established ↔
      f.approvedByStateCouncilRegulator = .established ∧
      f.relatesToArt95Business = .established ∧
      f.isCededOrAssumedReinsurance = .established) ∧
    (art96ReinsuranceAuthorization.expected f = .negated ↔
      f.approvedByStateCouncilRegulator = .negated ∨
      f.relatesToArt95Business = .negated ∨
      f.isCededOrAssumedReinsurance = .negated) := by
  simp [art96ReinsuranceAuthorization, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第97条：法定资本保证金按注册资本总额20%精确提取、存指定银行及清算专用禁动事实输入。
`statutoryGuaranteeDepositFen` 仅指依法按本条提取并专户管理的法定资本保证金金额（分），不含公司在银行账户中留存的其他自有或业务资金。 -/
@[legal_model] structure Art97Facts where
  registeredCapitalFen : Option Nat
  statutoryGuaranteeDepositFen : Option Nat
  depositedInDesignatedBank : FactStatus
  usedDeposit : FactStatus
  usedForLiquidationDebtSettlement : FactStatus
  deriving DecidableEq, Repr

/-- 第97条结构化输出：
- `exactTwentyPercentRatio`：法定保证金提取额是否精确等于注册资本总额的 20%（仅在 `r % 5 = 0` 时以 `5 * d = r` 双向锁定，拒绝少提与上侧多提的比例等同；分币不可被 5 整除时保持 `.undetermined`）；
- `noUnderDeposit`：法定保证金提取额是否不低于 20% 下界（`r ≤ 5 * d`，仅表达“未少提”，不等同于精确 20% 比例合规，亦不从上侧超额直接推定第 164 条行政处罚）；
- `exactStatutoryCompliance`：精确 20% 比例、存入指定银行与清算专用禁动三项要件的整体合取。 -/
@[legal_model] structure Art97Outcome where
  exactTwentyPercentRatio : FactStatus
  noUnderDeposit : FactStatus
  exactStatutoryCompliance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art97GuaranteeDepositCompliance : LegalModel (Art97Facts → Art97Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 97) "1"
      "保险公司应当按照其注册资本总额的百分之二十提取保证金，存入国务院保险监督管理机构指定的银行，除公司清算时用于清偿债务外，不得动用。")
    "保险公司须按注册资本总额的20%提取法定保证金存入指定银行，除公司清算时用于清偿债务外不得动用；模型区分“精确等于20%比例（5*d = r）”与“未少提（r ≤ 5*d）”。"
    "输入 `statutoryGuaranteeDepositFen` 仅计法定保证金提取额，不含账户另有资金；当注册资本以分为单位可被 5 整除（如以元或角计价）时，以 `5 * d = r` 双向锁定精确 20%（拒绝 25% 或多提 1 分的比例等同）；分币不可被 5 整除时，因《保险法》第 97 条及金融监管总局《保险公司资本保证金管理办法》第 3 条未规定分以下舍入规则，精确比例项保持 `.undetermined`。超额提取不构成少提，亦不直接推定第 164 条第（一）项行政处罚。"
    (fun f =>
      let exactRatio : FactStatus :=
        match f.registeredCapitalFen, f.statutoryGuaranteeDepositFen with
        | some r, some d =>
          if r % 5 = 0 then FactStatus.ofBool (decide (5 * d = r))
          else .undetermined
        | _, _ => .undetermined
      let noUnder : FactStatus :=
        match f.registeredCapitalFen, f.statutoryGuaranteeDepositFen with
        | some r, some d => FactStatus.ofBool (decide (r ≤ 5 * d))
        | _, _ => .undetermined
      let useOk := f.usedDeposit.not.or f.usedForLiquidationDebtSettlement
      let compliant := fsAnd3 exactRatio f.depositedInDesignatedBank useOk
      ⟨exactRatio, noUnder, compliant⟩)
    (externalFacts := ["注册资本总额与法定资本保证金提取额（分，不含账户另有资金）、是否存入指定银行及动用是否限于清算清偿债务"])

theorem art97_guarantee_deposit_full_spec (f : Art97Facts) :
    ((art97GuaranteeDepositCompliance.expected f).exactTwentyPercentRatio = .established ↔
      ∃ r d, f.registeredCapitalFen = some r ∧ f.statutoryGuaranteeDepositFen = some d ∧
        r % 5 = 0 ∧ 5 * d = r) ∧
    ((art97GuaranteeDepositCompliance.expected f).exactTwentyPercentRatio = .negated ↔
      ∃ r d, f.registeredCapitalFen = some r ∧ f.statutoryGuaranteeDepositFen = some d ∧
        r % 5 = 0 ∧ 5 * d ≠ r) ∧
    ((art97GuaranteeDepositCompliance.expected f).noUnderDeposit = .established ↔
      ∃ r d, f.registeredCapitalFen = some r ∧ f.statutoryGuaranteeDepositFen = some d ∧
        r ≤ 5 * d) ∧
    ((art97GuaranteeDepositCompliance.expected f).noUnderDeposit = .negated ↔
      ∃ r d, f.registeredCapitalFen = some r ∧ f.statutoryGuaranteeDepositFen = some d ∧
        5 * d < r) ∧
    ((art97GuaranteeDepositCompliance.expected f).exactStatutoryCompliance = .established ↔
      (∃ r d, f.registeredCapitalFen = some r ∧ f.statutoryGuaranteeDepositFen = some d ∧
        r % 5 = 0 ∧ 5 * d = r) ∧
      f.depositedInDesignatedBank = .established ∧
      (f.usedDeposit = .negated ∨ f.usedForLiquidationDebtSettlement = .established)) ∧
    ((art97GuaranteeDepositCompliance.expected f).exactStatutoryCompliance = .negated ↔
      (∃ r d, f.registeredCapitalFen = some r ∧ f.statutoryGuaranteeDepositFen = some d ∧
        r % 5 = 0 ∧ 5 * d ≠ r) ∨
      f.depositedInDesignatedBank = .negated ∨
      (f.usedDeposit = .established ∧ f.usedForLiquidationDebtSettlement = .negated)) := by
  cases hr : f.registeredCapitalFen <;> cases hd : f.statutoryGuaranteeDepositFen
  · simp [art97GuaranteeDepositCompliance, LegalModel.literal, hr, hd, fsAnd3_est, fsAnd3_neg,
      fs_or_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_established_iff,
      fs_not_eq_negated_iff]
  · simp [art97GuaranteeDepositCompliance, LegalModel.literal, hr, hd, fsAnd3_est, fsAnd3_neg,
      fs_or_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_established_iff,
      fs_not_eq_negated_iff]
  · simp [art97GuaranteeDepositCompliance, LegalModel.literal, hr, hd, fsAnd3_est, fsAnd3_neg,
      fs_or_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_established_iff,
      fs_not_eq_negated_iff]
  · case some.some r d =>
    have hle1 : FactStatus.ofBool (decide (r ≤ 5 * d)) = .established ↔ r ≤ 5 * d := by
      by_cases h : r ≤ 5 * d <;> simp [FactStatus.ofBool, h]
    have hle2 : FactStatus.ofBool (decide (r ≤ 5 * d)) = .negated ↔ 5 * d < r := by
      by_cases h : r ≤ 5 * d
      · have hlt : ¬ 5 * d < r := by omega
        simp [FactStatus.ofBool, h, hlt]
      · have hlt : 5 * d < r := by omega
        simp [FactStatus.ofBool, h, hlt]
    by_cases hmod : r % 5 = 0
    · have heq1 : FactStatus.ofBool (decide (5 * d = r)) = .established ↔ 5 * d = r := by
        by_cases h : 5 * d = r <;> simp [FactStatus.ofBool, h]
      have heq2 : FactStatus.ofBool (decide (5 * d = r)) = .negated ↔ 5 * d ≠ r := by
        by_cases h : 5 * d = r <;> simp [FactStatus.ofBool, h]
      simp [art97GuaranteeDepositCompliance, LegalModel.literal, hr, hd, hmod, fsAnd3_est,
        fsAnd3_neg, fs_or_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_established_iff,
        fs_not_eq_negated_iff, hle1, hle2, heq1, heq2]
    · simp [art97GuaranteeDepositCompliance, LegalModel.literal, hr, hd, hmod, fsAnd3_est,
        fsAnd3_neg, fs_or_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_established_iff,
        fs_not_eq_negated_iff, hle1, hle2]

/-- 第97条精确20%保证金双侧边界与缺额/不可整除见证（注册资本 2 亿元 = 20,000,000,000 分）：
1. 恰提 40 亿元分（4,000,000,000 分 = 4000 万元）：精确比例、未少提与整体合规均为 `.established`；
2. 少提 1 分（3,999,999,999 分）：精确比例、未少提与整体合规均为 `.negated`；
3. 多提 1 分（4,000,000,001 分）及提 5000 万元（5,000,000,000 分 = 25%）：精确比例与整体精确合规均为 `.negated`（拒绝上侧多提的比例等同），但 `noUnderDeposit` 为 `.established`（未少提，不推定行政处罚）；
4. 提取额缺失（`none`）：三项均保持 `.undetermined`；
5. 注册资本以分为单位不能被 5 整除（`20,000,000,001` 分）：精确比例与整体合规保持 `.undetermined`。 -/
theorem art97_exact_twenty_percent_boundary_witnesses :
    let mk (r d : Option Nat) : Art97Facts :=
      { registeredCapitalFen := r
        statutoryGuaranteeDepositFen := d
        depositedInDesignatedBank := .established
        usedDeposit := .negated
        usedForLiquidationDebtSettlement := .negated }
    let oExact := art97GuaranteeDepositCompliance.expected (mk (some 20000000000) (some 4000000000))
    let oUnder := art97GuaranteeDepositCompliance.expected (mk (some 20000000000) (some 3999999999))
    let oOver1 := art97GuaranteeDepositCompliance.expected (mk (some 20000000000) (some 4000000001))
    let oOver25 := art97GuaranteeDepositCompliance.expected (mk (some 20000000000) (some 5000000000))
    let oMissing := art97GuaranteeDepositCompliance.expected (mk (some 20000000000) none)
    let oIndiv := art97GuaranteeDepositCompliance.expected (mk (some 20000000001) (some 4000000000))
    oExact = ⟨.established, .established, .established⟩ ∧
    oUnder = ⟨.negated, .negated, .negated⟩ ∧
    oOver1 = ⟨.negated, .established, .negated⟩ ∧
    oOver25 = ⟨.negated, .established, .negated⟩ ∧
    oMissing = ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    oIndiv = ⟨.undetermined, .negated, .undetermined⟩ := by
  decide

/-- 第98条：依保障被保险人利益、保证偿付能力原则及监管办法提取和结转各项责任准备金。 -/
@[legal_model] structure Art98Facts where
  followsInsuredProtectionAndSolvencyPrinciple : FactStatus
  extractedAndCarriedForwardPerRegulatorRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art98LiabilityReserves : LegalModel (Art98Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 98) "1"
      "保险公司应当根据保障被保险人利益、保证偿付能力的原则，提取各项责任准备金。")
    "保险公司须依保障被保险人利益与保证偿付能力原则，并按国务院保险监管机构制定之具体办法提取和结转各项责任准备金。"
    "未按规定提取结转的限期改正见第139条，行政罚款见第164条第（二）项。"
    (fun f => f.followsInsuredProtectionAndSolvencyPrinciple.and
      f.extractedAndCarriedForwardPerRegulatorRules)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 98) "2"
        "保险公司提取和结转责任准备金的具体办法，由国务院保险监督管理机构制定。")
      "第98条第2款责任准备金具体办法授权"])
    (externalFacts := ["是否符合法定原则及是否按监管具体办法提取和结转责任准备金"])

theorem art98_liability_reserves_full_spec (f : Art98Facts) :
    (art98LiabilityReserves.expected f = .established ↔
      f.followsInsuredProtectionAndSolvencyPrinciple = .established ∧
      f.extractedAndCarriedForwardPerRegulatorRules = .established) ∧
    (art98LiabilityReserves.expected f = .negated ↔
      f.followsInsuredProtectionAndSolvencyPrinciple = .negated ∨
      f.extractedAndCarriedForwardPerRegulatorRules = .negated) := by
  simp [art98LiabilityReserves, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第99条：保险公司应当依法提取公积金。 -/
@[legal_model] structure Art99Facts where
  isInsuranceCompany : FactStatus
  extractedReserveFundAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art99StatutoryReserveFund : LegalModel (Art99Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 99) "1"
      "保险公司应当依法提取公积金。")
    "保险公司负有依法提取公积金的强制义务。"
    "提取比例与用途衔接公司法；未依法提取处罚见第164条第（三）项。"
    (fun f => f.isInsuranceCompany.not.or f.extractedReserveFundAccordingToLaw)
    (externalFacts := ["主体是否保险公司及是否依法提取公积金"])

theorem art99_reserve_fund_full_spec (f : Art99Facts) :
    (art99StatutoryReserveFund.expected f = .established ↔
      f.isInsuranceCompany = .negated ∨ f.extractedReserveFundAccordingToLaw = .established) ∧
    (art99StatutoryReserveFund.expected f = .negated ↔
      f.isInsuranceCompany = .established ∧ f.extractedReserveFundAccordingToLaw = .negated) := by
  simp [art99StatutoryReserveFund, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第100条：保险保障基金缴纳、集中管理及三项法定统筹使用情形。 -/
@[legal_model] structure Art100Facts where
  contributedToProtectionFund : FactStatus
  centrallyManaged : FactStatus
  reliefToClaimantsOnRevocationOrBankruptcy : FactStatus
  reliefToTransfereeLifeInsurer : FactStatus
  otherStateCouncilCircumstance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art100Outcome where
  contributionDutyMet : FactStatus
  pooledUseAuthorized : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art100InsuranceProtectionFund : LegalModel (Art100Facts → Art100Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 100) "2"
      "保险保障基金应当集中管理，并在下列情形下统筹使用：\n（一）在保险公司被撤销或者被宣告破产时，向投保人、被保险人或者受益人提供救济；\n（二）在保险公司被撤销或者被宣告破产时，向依法接受其人寿保险合同的保险公司提供救济；\n（三）国务院规定的其他情形。")
    "保险公司须缴纳保险保障基金；基金须集中管理，且仅限于向受撤销/破产影响之投保人/被保险人/受益人救济、向接受寿险合同转让之公司救济或国务院规定其他情形统筹使用。"
    "筹集、管理与使用的具体费率办法由第100条第3款授权国务院制定。"
    (fun f =>
      ⟨f.contributedToProtectionFund,
       f.centrallyManaged.and
         (fsOr3 f.reliefToClaimantsOnRevocationOrBankruptcy f.reliefToTransfereeLifeInsurer
           f.otherStateCouncilCircumstance)⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 100) "1"
        "保险公司应当缴纳保险保障基金。")
        "第100条第1款缴纳义务",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 100) "3"
        "保险保障基金筹集、管理和使用的具体办法，由国务院制定。")
        "第100条第3款国务院管理办法授权"
    ])
    (externalFacts := ["是否缴纳保险保障基金、是否集中管理及动用是否符合三项法定情形之一"])

theorem art100_protection_fund_full_spec (f : Art100Facts) :
    ((art100InsuranceProtectionFund.expected f).contributionDutyMet = .established ↔
      f.contributedToProtectionFund = .established) ∧
    ((art100InsuranceProtectionFund.expected f).contributionDutyMet = .negated ↔
      f.contributedToProtectionFund = .negated) ∧
    ((art100InsuranceProtectionFund.expected f).pooledUseAuthorized = .established ↔
      f.centrallyManaged = .established ∧
      (f.reliefToClaimantsOnRevocationOrBankruptcy = .established ∨
       f.reliefToTransfereeLifeInsurer = .established ∨
       f.otherStateCouncilCircumstance = .established)) ∧
    ((art100InsuranceProtectionFund.expected f).pooledUseAuthorized = .negated ↔
      f.centrallyManaged = .negated ∨
      (f.reliefToClaimantsOnRevocationOrBankruptcy = .negated ∧
       f.reliefToTransfereeLifeInsurer = .negated ∧
       f.otherStateCouncilCircumstance = .negated)) := by
  simp [art100InsuranceProtectionFund, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsOr3_est, fsOr3_neg]

/-- 第101条：最低偿付能力（认可资产 − 认可负债 ≥ 监管规定数额，采用无下溢精确整数加法 `L + M ≤ A`）。 -/
@[legal_model] structure Art101Facts where
  admittedAssetsFen : Option Nat
  admittedLiabilitiesFen : Option Nat
  requiredMinSolvencyFen : Option Nat
  tookRegulatorRequiredRemedialMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art101Outcome where
  meetsMinimumSolvency : FactStatus
  remedialActionRequiredAndMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art101MinimumSolvency : LegalModel (Art101Facts → Art101Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 101) "1"
      "保险公司应当具有与其业务规模和风险程度相适应的最低偿付能力。保险公司的认可资产减去认可负债的差额不得低于国务院保险监督管理机构规定的数额；低于规定数额的，应当按照国务院保险监督管理机构的要求采取相应措施达到规定的数额。")
    "认可资产减去认可负债之差额不得低于监管规定最低偿付能力数额（以无自然数减法下溢之 `liabilities + minReq ≤ assets` 精确校验）；低于规定数额的，须按监管要求采取相应措施达标。"
    "任一资产/负债/监管门槛未核定时保持未定；偿付能力不足的监管措施见第138条。"
    (fun f =>
      let meets : FactStatus :=
        match f.admittedAssetsFen, f.admittedLiabilitiesFen, f.requiredMinSolvencyFen with
        | some a, some l, some m => FactStatus.ofBool (decide (l + m ≤ a))
        | _, _, _ => .undetermined
      ⟨meets, meets.not.and f.tookRegulatorRequiredRemedialMeasures⟩)
    (externalFacts := ["认可资产、认可负债与监管最低偿付能力数额（分）及不达标时是否采取监管要求措施"])

theorem art101_minimum_solvency_full_spec (f : Art101Facts) :
    ((art101MinimumSolvency.expected f).meetsMinimumSolvency = .established ↔
      ∃ a l m, f.admittedAssetsFen = some a ∧ f.admittedLiabilitiesFen = some l ∧
        f.requiredMinSolvencyFen = some m ∧ l + m ≤ a) ∧
    ((art101MinimumSolvency.expected f).meetsMinimumSolvency = .negated ↔
      ∃ a l m, f.admittedAssetsFen = some a ∧ f.admittedLiabilitiesFen = some l ∧
        f.requiredMinSolvencyFen = some m ∧ a < l + m) ∧
    ((art101MinimumSolvency.expected f).remedialActionRequiredAndMet = .established ↔
      (∃ a l m, f.admittedAssetsFen = some a ∧ f.admittedLiabilitiesFen = some l ∧
        f.requiredMinSolvencyFen = some m ∧ a < l + m) ∧
      f.tookRegulatorRequiredRemedialMeasures = .established) ∧
    ((art101MinimumSolvency.expected f).remedialActionRequiredAndMet = .negated ↔
      (∃ a l m, f.admittedAssetsFen = some a ∧ f.admittedLiabilitiesFen = some l ∧
        f.requiredMinSolvencyFen = some m ∧ l + m ≤ a) ∨
      f.tookRegulatorRequiredRemedialMeasures = .negated) := by
  cases ha : f.admittedAssetsFen <;> cases hl : f.admittedLiabilitiesFen <;>
  cases hm : f.requiredMinSolvencyFen <;>
    simp [art101MinimumSolvency, LegalModel.literal, ha, hl, hm, fs_and_eq_established_iff,
      fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]
  case some.some.some a l m =>
    have h1 : FactStatus.ofBool (decide (l + m ≤ a)) = .established ↔ l + m ≤ a := by
      by_cases h : l + m ≤ a <;> simp [FactStatus.ofBool, h]
    have h2 : FactStatus.ofBool (decide (l + m ≤ a)) = .negated ↔ a < l + m := by
      by_cases h : l + m ≤ a
      · have hlt : ¬ a < l + m := by omega
        simp [FactStatus.ofBool, h, hlt]
      · have hlt : a < l + m := by omega
        simp [FactStatus.ofBool, h, hlt]
    simp [h1, h2]

/-- 第102条：财产保险公司当年自留保费不得超过其实有资本金加公积金总和的四倍。 -/
@[legal_model] structure Art102Facts where
  isPropertyInsurer : FactStatus
  annualRetainedPremiumFen : Option Nat
  paidInCapitalFen : Option Nat
  reserveFundFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] def art102RetainedPremiumFourTimesCap : LegalModel (Art102Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 102) "1"
      "经营财产保险业务的保险公司当年自留保险费，不得超过其实有资本金加公积金总和的四倍。")
    "经营财产保险业务的保险公司当年自留保费不得超过 `4 * (实有资本金 + 公积金)`（精确整数分校验）。"
    "仅适用于经营财产保险业务的保险公司；任一金额未核定时保持未定。"
    (fun f =>
      let capOk : FactStatus :=
        match f.annualRetainedPremiumFen, f.paidInCapitalFen, f.reserveFundFen with
        | some ret, some cap, some res => FactStatus.ofBool (decide (ret ≤ 4 * (cap + res)))
        | _, _, _ => .undetermined
      f.isPropertyInsurer.not.or capOk)
    (externalFacts := ["是否经营财产险、当年自留保费、实有资本金与公积金（分）"])

theorem art102_retained_premium_cap_full_spec (f : Art102Facts) :
    (art102RetainedPremiumFourTimesCap.expected f = .established ↔
      f.isPropertyInsurer = .negated ∨
      ∃ ret cap res, f.annualRetainedPremiumFen = some ret ∧ f.paidInCapitalFen = some cap ∧
        f.reserveFundFen = some res ∧ ret ≤ 4 * (cap + res)) ∧
    (art102RetainedPremiumFourTimesCap.expected f = .negated ↔
      f.isPropertyInsurer = .established ∧
      ∃ ret cap res, f.annualRetainedPremiumFen = some ret ∧ f.paidInCapitalFen = some cap ∧
        f.reserveFundFen = some res ∧ 4 * (cap + res) < ret) := by
  cases hr : f.annualRetainedPremiumFen <;> cases hc : f.paidInCapitalFen <;>
  cases hs : f.reserveFundFen <;>
    simp [art102RetainedPremiumFourTimesCap, LegalModel.literal, hr, hc, hs,
      fs_or_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_established_iff,
      fs_not_eq_negated_iff]
  case some.some.some ret cap res =>
    have h1 : FactStatus.ofBool (decide (ret ≤ 4 * (cap + res))) = .established ↔
        ret ≤ 4 * (cap + res) := by
      by_cases h : ret ≤ 4 * (cap + res) <;> simp [FactStatus.ofBool, h]
    have h2 : FactStatus.ofBool (decide (ret ≤ 4 * (cap + res))) = .negated ↔
        4 * (cap + res) < ret := by
      by_cases h : ret ≤ 4 * (cap + res)
      · have hlt : ¬ 4 * (cap + res) < ret := by omega
        simp [FactStatus.ofBool, h, hlt]
      · have hlt : 4 * (cap + res) < ret := by omega
        simp [FactStatus.ofBool, h, hlt]
    simp [h1, h2]

/-- 第103条：每一危险单位承担责任不得超过实有资本金加公积金总和的10%（`10 * exposure ≤ cap + res`），超过部分强制再保险。 -/
@[legal_model] structure Art103Facts where
  singleRiskUnitExposureFen : Option Nat
  paidInCapitalFen : Option Nat
  reserveFundFen : Option Nat
  excessReinsured : FactStatus
  riskUnitDivisionCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art103SingleRiskUnitTenPercentCap : LegalModel (Art103Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 103) "1"
      "保险公司对每一危险单位，即对一次保险事故可能造成的最大损失范围所承担的责任，不得超过其实有资本金加公积金总和的百分之十；超过的部分应当办理再保险。")
    "每一危险单位承担责任不超过实有资本金加公积金总和10%（`10 * exposure ≤ cap + res`）或已就超过部分办理再保险，且危险单位划分符合监管规定的，始为合规。"
    "未按规定办理再保险的限期改正见第139条，罚款见第164条第（四）项。"
    (fun f =>
      let within10 : FactStatus :=
        match f.singleRiskUnitExposureFen, f.paidInCapitalFen, f.reserveFundFen with
        | some exp, some cap, some res => FactStatus.ofBool (decide (10 * exp ≤ cap + res))
        | _, _, _ => .undetermined
      (within10.or f.excessReinsured).and f.riskUnitDivisionCompliant)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 103) "2"
        "保险公司对危险单位的划分应当符合国务院保险监督管理机构的规定。")
      "第103条第2款危险单位划分合规要求"])
    (externalFacts := ["单一危险单位最大损失责任、实有资本金与公积金（分）、超额再保险及划分合规事实"])

theorem art103_single_risk_unit_full_spec (f : Art103Facts) :
    (art103SingleRiskUnitTenPercentCap.expected f = .established ↔
      ((∃ exp cap res, f.singleRiskUnitExposureFen = some exp ∧ f.paidInCapitalFen = some cap ∧
          f.reserveFundFen = some res ∧ 10 * exp ≤ cap + res) ∨
       f.excessReinsured = .established) ∧
      f.riskUnitDivisionCompliant = .established) ∧
    (art103SingleRiskUnitTenPercentCap.expected f = .negated ↔
      ((∃ exp cap res, f.singleRiskUnitExposureFen = some exp ∧ f.paidInCapitalFen = some cap ∧
          f.reserveFundFen = some res ∧ cap + res < 10 * exp) ∧
       f.excessReinsured = .negated) ∨
      f.riskUnitDivisionCompliant = .negated) := by
  cases he : f.singleRiskUnitExposureFen <;> cases hc : f.paidInCapitalFen <;>
  cases hs : f.reserveFundFen <;>
    simp [art103SingleRiskUnitTenPercentCap, LegalModel.literal, he, hc, hs,
      fs_and_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_established_iff,
      fs_or_eq_negated_iff]
  case some.some.some exp cap res =>
    have h1 : FactStatus.ofBool (decide (10 * exp ≤ cap + res)) = .established ↔
        10 * exp ≤ cap + res := by
      by_cases h : 10 * exp ≤ cap + res <;> simp [FactStatus.ofBool, h]
    have h2 : FactStatus.ofBool (decide (10 * exp ≤ cap + res)) = .negated ↔
        cap + res < 10 * exp := by
      by_cases h : 10 * exp ≤ cap + res
      · have hlt : ¬ cap + res < 10 * exp := by omega
        simp [FactStatus.ofBool, h, hlt]
      · have hlt : cap + res < 10 * exp := by omega
        simp [FactStatus.ofBool, h, hlt]
    simp [h1, h2]

/-- 第104条：危险单位划分方法与巨灾风险安排方案报国务院保险监管机构备案。 -/
@[legal_model] structure Art104Facts where
  riskUnitDivisionMethodFiled : FactStatus
  catastropheRiskPlanFiled : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art104RiskAndCatastropheFiling : LegalModel (Art104Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 104) "1"
      "保险公司对危险单位的划分方法和巨灾风险安排方案，应当报国务院保险监督管理机构备案。")
    "危险单位划分方法与巨灾风险安排方案两项均须报国务院保险监督管理机构备案。"
    "本条为备案制而非事前核准制。"
    (fun f => f.riskUnitDivisionMethodFiled.and f.catastropheRiskPlanFiled)
    (externalFacts := ["危险单位划分方法与巨灾风险安排方案是否均已备案"])

theorem art104_risk_catastrophe_filing_full_spec (f : Art104Facts) :
    (art104RiskAndCatastropheFiling.expected f = .established ↔
      f.riskUnitDivisionMethodFiled = .established ∧ f.catastropheRiskPlanFiled = .established) ∧
    (art104RiskAndCatastropheFiling.expected f = .negated ↔
      f.riskUnitDivisionMethodFiled = .negated ∨ f.catastropheRiskPlanFiled = .negated) := by
  simp [art104RiskAndCatastropheFiling, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第105条：按监管规定办理再保险并审慎选择再保险接受人。 -/
@[legal_model] structure Art105Facts where
  reinsuranceCompliesWithRegulatorRules : FactStatus
  prudentlySelectedReinsurer : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art105PrudentReinsurance : LegalModel (Art105Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 105) "1"
      "保险公司应当按照国务院保险监督管理机构的规定办理再保险，并审慎选择再保险接受人。")
    "保险公司办理再保险须同时符合国务院保险监管机构规定并审慎选择再保险接受人。"
    "审慎性评估结合再保险人偿付能力评级与监管黑名单核定。"
    (fun f => f.reinsuranceCompliesWithRegulatorRules.and f.prudentlySelectedReinsurer)
    (externalFacts := ["再保险安排是否符合监管规定以及是否审慎选择再保险接受人"])

theorem art105_prudent_reinsurance_full_spec (f : Art105Facts) :
    (art105PrudentReinsurance.expected f = .established ↔
      f.reinsuranceCompliesWithRegulatorRules = .established ∧
      f.prudentlySelectedReinsurer = .established) ∧
    (art105PrudentReinsurance.expected f = .negated ↔
      f.reinsuranceCompliesWithRegulatorRules = .negated ∨
      f.prudentlySelectedReinsurer = .negated) := by
  simp [art105PrudentReinsurance, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第106条第2款明列的四类保险公司资金运用法定形式。 -/
@[legal_model, legal_non_action] inductive Art106FundUseForm where
  | bankDeposit
  | marketableSecurities
  | realEstateInvestment
  | otherStateCouncilApproved
  deriving DecidableEq, Repr

@[legal_model] def art106FundUseForms : LegalModel (List Art106FundUseForm) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 106) "2"
      "保险公司的资金运用限于下列形式：\n（一）银行存款；\n（二）买卖债券、股票、证券投资基金份额等有价证券；\n（三）投资不动产；\n（四）国务院规定的其他资金运用形式。")
    "第106条第2款完整明列保险公司资金运用的四类法定允许形式。"
    "超出该四类法定形式或不遵循稳健安全原则均属违规资金运用。"
    [.bankDeposit, .marketableSecurities, .realEstateInvestment, .otherStateCouncilApproved]

@[legal_model] def art106FundUseFormsMap : EnumerationMapping art106FundUseForms :=
  art106FundUseForms.mapAtoms
    [("银行存款", .bankDeposit),
     ("买卖债券、股票、证券投资基金份额等有价证券", .marketableSecurities),
     ("投资不动产", .realEstateInvestment),
     ("国务院规定的其他资金运用形式", .otherStateCouncilApproved)]

@[legal_model] structure Art106Facts where
  soundAndFollowsSafetyPrinciple : FactStatus
  inPermittedFourForms : FactStatus
  compliesWithRegulatorManagementRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art106FundUtilizationCompliance : LegalModel (Art106Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 106) "1"
      "保险公司的资金运用必须稳健，遵循安全性原则。")
    "资金运用须同时满足稳健安全原则、限于法定四种形式且符合国务院保险监管机构具体管理办法。"
    "违规运用资金的限期改正见第139条，罚款见第164条第（五）项。"
    (fun f => fsAnd3 f.soundAndFollowsSafetyPrinciple f.inPermittedFourForms
      f.compliesWithRegulatorManagementRules)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 106) "3"
        "保险公司资金运用的具体管理办法，由国务院保险监督管理机构依照前两款的规定制定。")
      "第106条第3款资金运用具体管理办法授权"])
    (externalFacts := ["是否稳健遵循安全性原则、是否落入四类法定形式及是否符合监管具体办法"])

theorem art106_fund_utilization_full_spec (f : Art106Facts) :
    (art106FundUtilizationCompliance.expected f = .established ↔
      f.soundAndFollowsSafetyPrinciple = .established ∧
      f.inPermittedFourForms = .established ∧
      f.compliesWithRegulatorManagementRules = .established) ∧
    (art106FundUtilizationCompliance.expected f = .negated ↔
      f.soundAndFollowsSafetyPrinciple = .negated ∨
      f.inPermittedFourForms = .negated ∨
      f.compliesWithRegulatorManagementRules = .negated) := by
  simp [art106FundUtilizationCompliance, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第107条：设立保险资产管理公司双监管联合批准及证券投资适用证券法合规。 -/
@[legal_model] structure Art107Facts where
  approvedJointlyByInsuranceAndSecuritiesRegulators : FactStatus
  engagesInSecuritiesInvestment : FactStatus
  compliesWithSecuritiesLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art107InsuranceAssetManagementCompany : LegalModel (Art107Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 107) "1"
      "经国务院保险监督管理机构会同国务院证券监督管理机构批准，保险公司可以设立保险资产管理公司。")
    "设立保险资产管理公司须经国务院保险监管机构会同国务院证券监管机构联合批准；其从事证券投资活动须遵守《证券法》等法律、行政法规。"
    "擅自设立保险资产管理公司的行政取缔与罚则见第158条。"
    (fun f =>
      f.approvedJointlyByInsuranceAndSecuritiesRegulators.and
        (f.engagesInSecuritiesInvestment.not.or f.compliesWithSecuritiesLaw))
    (supporting := [
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 107) "2"
        "保险资产管理公司从事证券投资活动，应当遵守《中华人民共和国证券法》等法律、行政法规的规定。")
        "第107条第2款证券投资遵守证券法",
      .related (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 107) "3"
        "保险资产管理公司的管理办法，由国务院保险监督管理机构会同国务院有关部门制定。")
        "第107条第3款管理办法联合制定授权"
    ])
    (externalFacts := ["是否获保监与证监联合批准、是否从事证券投资及是否遵守证券法"])

theorem art107_asset_management_company_full_spec (f : Art107Facts) :
    (art107InsuranceAssetManagementCompany.expected f = .established ↔
      f.approvedJointlyByInsuranceAndSecuritiesRegulators = .established ∧
      (f.engagesInSecuritiesInvestment = .negated ∨ f.compliesWithSecuritiesLaw = .established)) ∧
    (art107InsuranceAssetManagementCompany.expected f = .negated ↔
      f.approvedJointlyByInsuranceAndSecuritiesRegulators = .negated ∨
      (f.engagesInSecuritiesInvestment = .established ∧ f.compliesWithSecuritiesLaw = .negated)) := by
  simp [art107InsuranceAssetManagementCompany, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第108条：建立关联交易管理制度和信息披露制度。 -/
@[legal_model] structure Art108Facts where
  establishedRelatedPartyManagementSystem : FactStatus
  establishedRelatedPartyDisclosureSystem : FactStatus
  conformsToRegulatorRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art108RelatedPartySystems : LegalModel (Art108Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 108) "1"
      "保险公司应当按照国务院保险监督管理机构的规定，建立对关联交易的管理和信息披露制度。")
    "保险公司须按监管规定同时建立关联交易管理制度与信息披露制度。"
    "关联交易比例上限与披露频次依监管配套办法核定。"
    (fun f => fsAnd3 f.establishedRelatedPartyManagementSystem
      f.establishedRelatedPartyDisclosureSystem f.conformsToRegulatorRules)
    (externalFacts := ["是否建立关联交易管理与信息披露制度且符合监管规定"])

theorem art108_related_party_systems_full_spec (f : Art108Facts) :
    (art108RelatedPartySystems.expected f = .established ↔
      f.establishedRelatedPartyManagementSystem = .established ∧
      f.establishedRelatedPartyDisclosureSystem = .established ∧
      f.conformsToRegulatorRules = .established) ∧
    (art108RelatedPartySystems.expected f = .negated ↔
      f.establishedRelatedPartyManagementSystem = .negated ∨
      f.establishedRelatedPartyDisclosureSystem = .negated ∨
      f.conformsToRegulatorRules = .negated) := by
  simp [art108RelatedPartySystems, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第109条：控股股东、实际控制人、董监高禁止利用关联交易损害公司利益。 -/
@[legal_model] structure Art109Facts where
  isControllerOrDirectorSupervisorOfficer : FactStatus
  usesRelatedPartyTransaction : FactStatus
  harmsCompanyInterests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art109ProhibitedAbusiveRelatedTransaction : LegalModel (Art109Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 109) "1"
      "保险公司的控股股东、实际控制人、董事、监事、高级管理人员不得利用关联交易损害公司的利益。")
    "控股股东、实际控制人及董监高利用关联交易损害公司利益的，构成第109条禁止行为。"
    "股东利用关联交易严重损害公司利益危及偿付能力的监管限制与强制转股措施见第151条。"
    (fun f => fsAnd3 f.isControllerOrDirectorSupervisorOfficer f.usesRelatedPartyTransaction
      f.harmsCompanyInterests)
    (externalFacts := ["主体身份、是否利用关联交易及是否损害公司利益"])

theorem art109_abusive_related_transaction_full_spec (f : Art109Facts) :
    (art109ProhibitedAbusiveRelatedTransaction.expected f = .established ↔
      f.isControllerOrDirectorSupervisorOfficer = .established ∧
      f.usesRelatedPartyTransaction = .established ∧
      f.harmsCompanyInterests = .established) ∧
    (art109ProhibitedAbusiveRelatedTransaction.expected f = .negated ↔
      f.isControllerOrDirectorSupervisorOfficer = .negated ∨
      f.usesRelatedPartyTransaction = .negated ∨
      f.harmsCompanyInterests = .negated) := by
  simp [art109ProhibitedAbusiveRelatedTransaction, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第110条：按监管规定真实、准确、完整披露重大事项。 -/
@[legal_model] structure Art110Facts where
  disclosedPerRegulatorRules : FactStatus
  truthfulDisclosure : FactStatus
  accurateDisclosure : FactStatus
  completeDisclosure : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art110MajorInformationDisclosure : LegalModel (Art110Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 110) "1"
      "保险公司应当按照国务院保险监督管理机构的规定，真实、准确、完整地披露财务会计报告、风险管理状况、保险产品经营情况等重大事项。")
    "保险公司须按监管规定真实、准确、完整披露财务、风控与产品经营等重大事项。"
    "未按规定披露信息的限期改正与逾期罚款由第169条第（三）项规范。"
    (fun f => fsAnd4 f.disclosedPerRegulatorRules f.truthfulDisclosure
      f.accurateDisclosure f.completeDisclosure)
    (externalFacts := ["披露是否合规且同时具备真实性、准确性与完整性"])

theorem art110_major_disclosure_full_spec (f : Art110Facts) :
    (art110MajorInformationDisclosure.expected f = .established ↔
      f.disclosedPerRegulatorRules = .established ∧
      f.truthfulDisclosure = .established ∧
      f.accurateDisclosure = .established ∧
      f.completeDisclosure = .established) ∧
    (art110MajorInformationDisclosure.expected f = .negated ↔
      f.disclosedPerRegulatorRules = .negated ∨
      f.truthfulDisclosure = .negated ∨
      f.accurateDisclosure = .negated ∨
      f.completeDisclosure = .negated) := by
  simp [art110MajorInformationDisclosure, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-- 第111条：保险公司销售人员品行良好与销售专业能力要件。 -/
@[legal_model] structure Art111Facts where
  goodCharacter : FactStatus
  hasRequiredSalesProfessionalCapability : FactStatus
  compliesWithRegulatorConductRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art111SalesPersonnelQualification : LegalModel (Art111Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 111) "1"
      "保险公司从事保险销售的人员应当品行良好，具有保险销售所需的专业能力。保险销售人员的行为规范和管理办法，由国务院保险监督管理机构规定。")
    "保险公司销售人员须品行良好、具备销售所需专业能力并遵守监管机构制定的行为规范。"
    "2015年修法已取消销售人员行政许可资格证，改为品行与专业能力实体标准。"
    (fun f => fsAnd3 f.goodCharacter f.hasRequiredSalesProfessionalCapability
      f.compliesWithRegulatorConductRules)
    (externalFacts := ["销售人员品行、专业能力及行为规范遵守情况"])

theorem art111_sales_personnel_full_spec (f : Art111Facts) :
    (art111SalesPersonnelQualification.expected f = .established ↔
      f.goodCharacter = .established ∧
      f.hasRequiredSalesProfessionalCapability = .established ∧
      f.compliesWithRegulatorConductRules = .established) ∧
    (art111SalesPersonnelQualification.expected f = .negated ↔
      f.goodCharacter = .negated ∨
      f.hasRequiredSalesProfessionalCapability = .negated ∨
      f.compliesWithRegulatorConductRules = .negated) := by
  simp [art111SalesPersonnelQualification, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第112条：建立保险代理人登记管理制度、培训管理及禁止唆使诱导违背诚信义务。 -/
@[legal_model] structure Art112Facts where
  establishedAgentRegistrationSystem : FactStatus
  conductsAgentTrainingAndManagement : FactStatus
  instigatesOrInducesBreachOfGoodFaith : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art112AgentManagementDuty : LegalModel (Art112Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 112) "1"
      "保险公司应当建立保险代理人登记管理制度，加强对保险代理人的培训和管理，不得唆使、诱导保险代理人进行违背诚信义务的活动。")
    "保险公司须建立代理人登记管理制度、加强培训管理，且不得唆使或诱导代理人从事违背诚信义务的活动。"
    "代理人自身的十项禁止行为由第131条规范。"
    (fun f => fsAnd3 f.establishedAgentRegistrationSystem f.conductsAgentTrainingAndManagement
      f.instigatesOrInducesBreachOfGoodFaith.not)
    (externalFacts := ["是否建立登记制度、开展培训管理及是否存在唆使诱导违背诚信"])

theorem art112_agent_management_full_spec (f : Art112Facts) :
    (art112AgentManagementDuty.expected f = .established ↔
      f.establishedAgentRegistrationSystem = .established ∧
      f.conductsAgentTrainingAndManagement = .established ∧
      f.instigatesOrInducesBreachOfGoodFaith = .negated) ∧
    (art112AgentManagementDuty.expected f = .negated ↔
      f.establishedAgentRegistrationSystem = .negated ∨
      f.conductsAgentTrainingAndManagement = .negated ∨
      f.instigatesOrInducesBreachOfGoodFaith = .established) := by
  simp [art112AgentManagementDuty, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第113条：依法使用经营保险业务许可证，严禁转让、出租或出借。 -/
@[legal_model] structure Art113Facts where
  lawfullyUsesLicense : FactStatus
  transfersLicense : FactStatus
  leasesLicense : FactStatus
  lendsLicense : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art113LicenseUseCompliance : LegalModel (Art113Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 113) "1"
      "保险公司及其分支机构应当依法使用经营保险业务许可证，不得转让、出租、出借经营保险业务许可证。")
    "保险公司及其分支机构须依法使用许可证，禁止任何转让、出租或出借行为。"
    "第132条将本条准用于保险代理机构与保险经纪人；违者处罚见第168条。"
    (fun f => fsAnd4 f.lawfullyUsesLicense f.transfersLicense.not
      f.leasesLicense.not f.lendsLicense.not)
    (externalFacts := ["是否依法使用许可证及是否存在转让、出租或出借行为"])

theorem art113_license_use_full_spec (f : Art113Facts) :
    (art113LicenseUseCompliance.expected f = .established ↔
      f.lawfullyUsesLicense = .established ∧
      f.transfersLicense = .negated ∧
      f.leasesLicense = .negated ∧
      f.lendsLicense = .negated) ∧
    (art113LicenseUseCompliance.expected f = .negated ↔
      f.lawfullyUsesLicense = .negated ∨
      f.transfersLicense = .established ∨
      f.leasesLicense = .established ∨
      f.lendsLicense = .established) := by
  simp [art113LicenseUseCompliance, LegalModel.literal, fsAnd4_est, fsAnd4_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第114条：按监管规定公平合理拟订条款费率不损权益，并依法依约及时理赔。 -/
@[legal_model] structure Art114Facts where
  fairReasonableClausesAndRatesPerRules : FactStatus
  harmsClaimantLawfulRights : FactStatus
  timelyIndemnityOrPayoutPerformed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art114FairClausesAndTimelyClaims : LegalModel (Art114Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 114) "1"
      "保险公司应当按照国务院保险监督管理机构的规定，公平、合理拟订保险条款和保险费率，不得损害投保人、被保险人和受益人的合法权益。")
    "保险公司须按监管规定公平合理拟订条款费率且不损害投保人、被保险人和受益人合法权益，并依约依法及时履行赔偿或给付义务。"
    "条款费率的审批与备案路径见第135条，具体理赔核定期限由第23条（在途另案）细化。"
    (fun f => fsAnd3 f.fairReasonableClausesAndRatesPerRules f.harmsClaimantLawfulRights.not
      f.timelyIndemnityOrPayoutPerformed)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 114) "2"
        "保险公司应当按照合同约定和本法规定，及时履行赔偿或者给付保险金义务。")
      "第114条第2款及时履行赔偿或给付义务"])
    (externalFacts := ["条款费率公平合理性、是否损害合法权益及是否及时理赔"])

theorem art114_fair_clauses_timely_claims_full_spec (f : Art114Facts) :
    (art114FairClausesAndTimelyClaims.expected f = .established ↔
      f.fairReasonableClausesAndRatesPerRules = .established ∧
      f.harmsClaimantLawfulRights = .negated ∧
      f.timelyIndemnityOrPayoutPerformed = .established) ∧
    (art114FairClausesAndTimelyClaims.expected f = .negated ↔
      f.fairReasonableClausesAndRatesPerRules = .negated ∨
      f.harmsClaimantLawfulRights = .established ∨
      f.timelyIndemnityOrPayoutPerformed = .negated) := by
  simp [art114FairClausesAndTimelyClaims, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第115条：遵循公平竞争原则，不得从事不正当竞争。 -/
@[legal_model] structure Art115Facts where
  followsFairCompetition : FactStatus
  engagesInUnfairCompetition : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art115FairCompetitionCompliance : LegalModel (Art115Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 115) "1"
      "保险公司开展业务，应当遵循公平竞争的原则，不得从事不正当竞争。")
    "保险公司开展业务须遵循公平竞争原则且不得从事不正当竞争行为。"
    "商业诋毁等具体不正当竞争情形由第116条第（十一）项及反不正当竞争法细化。"
    (fun f => f.followsFairCompetition.and f.engagesInUnfairCompetition.not)
    (externalFacts := ["是否遵循公平竞争原则及是否从事不正当竞争"])

theorem art115_fair_competition_full_spec (f : Art115Facts) :
    (art115FairCompetitionCompliance.expected f = .established ↔
      f.followsFairCompetition = .established ∧ f.engagesInUnfairCompetition = .negated) ∧
    (art115FairCompetitionCompliance.expected f = .negated ↔
      f.followsFairCompetition = .negated ∨ f.engagesInUnfairCompetition = .established) := by
  simp [art115FairCompetitionCompliance, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第116条明列的保险公司及其工作人员十三项禁止行为。 -/
@[legal_model, legal_non_action] inductive Art116ProhibitedConduct where
  | deceiveClaimants
  | concealMaterialContractInfo
  | obstructOrInduceNonDisclosure
  | extraContractualKickbackOrBenefit
  | refuseLawfulClaimPayment
  | fabricateClaimOrExaggerateLoss
  | misappropriateOrEmbezzlePremium
  | entrustUnqualifiedSalesOrg
  | seekImproperBenefitForOthers
  | fakeIntermediaryOrSurrenderFeeExtraction
  | commercialDefamationOrMarketDisruption
  | discloseTradeSecrets
  | otherIllegalOrRegulatoryViolation
  deriving DecidableEq, Repr

@[legal_model] def art116ProhibitedConducts : LegalModel (List Art116ProhibitedConduct) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 116) "1"
      "保险公司及其工作人员在保险业务活动中不得有下列行为：\n（一）欺骗投保人、被保险人或者受益人；\n（二）对投保人隐瞒与保险合同有关的重要情况；\n（三）阻碍投保人履行本法规定的如实告知义务，或者诱导其不履行本法规定的如实告知义务；\n（四）给予或者承诺给予投保人、被保险人、受益人保险合同约定以外的保险费回扣或者其他利益；\n（五）拒不依法履行保险合同约定的赔偿或者给付保险金义务；\n（六）故意编造未曾发生的保险事故、虚构保险合同或者故意夸大已经发生的保险事故的损失程度进行虚假理赔，骗取保险金或者牟取其他不正当利益；\n（七）挪用、截留、侵占保险费；\n（八）委托未取得合法资格的机构从事保险销售活动；\n（九）利用开展保险业务为其他机构或者个人牟取不正当利益；\n（十）利用保险代理人、保险经纪人或者保险评估机构，从事以虚构保险中介业务或者编造退保等方式套取费用等违法活动；\n（十一）以捏造、散布虚假事实等方式损害竞争对手的商业信誉，或者以其他不正当竞争行为扰乱保险市场秩序；\n（十二）泄露在业务活动中知悉的投保人、被保险人的商业秘密；\n（十三）违反法律、行政法规和国务院保险监督管理机构规定的其他行为。")
    "第116条完整明列保险公司及其工作人员在保险业务活动中的十三项禁止行为。"
    "实施本条任一行为的行政处罚见第161条及第171条双罚制。"
    [.deceiveClaimants, .concealMaterialContractInfo, .obstructOrInduceNonDisclosure,
     .extraContractualKickbackOrBenefit, .refuseLawfulClaimPayment,
     .fabricateClaimOrExaggerateLoss, .misappropriateOrEmbezzlePremium,
     .entrustUnqualifiedSalesOrg, .seekImproperBenefitForOthers,
     .fakeIntermediaryOrSurrenderFeeExtraction, .commercialDefamationOrMarketDisruption,
     .discloseTradeSecrets, .otherIllegalOrRegulatoryViolation]

@[legal_model] def art116ProhibitedConductsMap : EnumerationMapping art116ProhibitedConducts :=
  art116ProhibitedConducts.mapAtoms
    [("欺骗投保人、被保险人或者受益人", .deceiveClaimants),
     ("对投保人隐瞒与保险合同有关的重要情况", .concealMaterialContractInfo),
     ("阻碍投保人履行本法规定的如实告知义务，或者诱导其不履行本法规定的如实告知义务",
      .obstructOrInduceNonDisclosure),
     ("给予或者承诺给予投保人、被保险人、受益人保险合同约定以外的保险费回扣或者其他利益",
      .extraContractualKickbackOrBenefit),
     ("拒不依法履行保险合同约定的赔偿或者给付保险金义务", .refuseLawfulClaimPayment),
     ("故意编造未曾发生的保险事故、虚构保险合同或者故意夸大已经发生的保险事故的损失程度进行虚假理赔，骗取保险金或者牟取其他不正当利益",
      .fabricateClaimOrExaggerateLoss),
     ("挪用、截留、侵占保险费", .misappropriateOrEmbezzlePremium),
     ("委托未取得合法资格的机构从事保险销售活动", .entrustUnqualifiedSalesOrg),
     ("利用开展保险业务为其他机构或者个人牟取不正当利益", .seekImproperBenefitForOthers),
     ("利用保险代理人、保险经纪人或者保险评估机构，从事以虚构保险中介业务或者编造退保等方式套取费用等违法活动",
      .fakeIntermediaryOrSurrenderFeeExtraction),
     ("以捏造、散布虚假事实等方式损害竞争对手的商业信誉，或者以其他不正当竞争行为扰乱保险市场秩序",
      .commercialDefamationOrMarketDisruption),
     ("泄露在业务活动中知悉的投保人、被保险人的商业秘密", .discloseTradeSecrets),
     ("违反法律、行政法规和国务院保险监督管理机构规定的其他行为", .otherIllegalOrRegulatoryViolation)]

@[legal_model] structure Art116Facts where
  isInsurerOrStaffInBusinessActivity : FactStatus
  deceptionConcealmentOrObstruction : FactStatus
  kickbackRefusalOrFalseClaim : FactStatus
  premiumEmbezzlementUnqualifiedOrgOrFeeExtraction : FactStatus
  improperBenefitDefamationSecretLeakOrOtherViolation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art116ProhibitedBusinessViolation : LegalModel (Art116Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 116) "1"
      "保险公司及其工作人员在保险业务活动中不得有下列行为：\n（一）欺骗投保人、被保险人或者受益人；\n（二）对投保人隐瞒与保险合同有关的重要情况；\n（三）阻碍投保人履行本法规定的如实告知义务，或者诱导其不履行本法规定的如实告知义务；\n（四）给予或者承诺给予投保人、被保险人、受益人保险合同约定以外的保险费回扣或者其他利益；\n（五）拒不依法履行保险合同约定的赔偿或者给付保险金义务；\n（六）故意编造未曾发生的保险事故、虚构保险合同或者故意夸大已经发生的保险事故的损失程度进行虚假理赔，骗取保险金或者牟取其他不正当利益；\n（七）挪用、截留、侵占保险费；\n（八）委托未取得合法资格的机构从事保险销售活动；\n（九）利用开展保险业务为其他机构或者个人牟取不正当利益；\n（十）利用保险代理人、保险经纪人或者保险评估机构，从事以虚构保险中介业务或者编造退保等方式套取费用等违法活动；\n（十一）以捏造、散布虚假事实等方式损害竞争对手的商业信誉，或者以其他不正当竞争行为扰乱保险市场秩序；\n（十二）泄露在业务活动中知悉的投保人、被保险人的商业秘密；\n（十三）违反法律、行政法规和国务院保险监督管理机构规定的其他行为。")
    "保险公司及其工作人员在业务活动中实施十三项禁止行为中任一项的，即构成第116条违法行为。"
    "本条违法行为构成第161条行政处罚的直接前提。"
    (fun f =>
      f.isInsurerOrStaffInBusinessActivity.and
        (fsOr4 f.deceptionConcealmentOrObstruction f.kickbackRefusalOrFalseClaim
          f.premiumEmbezzlementUnqualifiedOrgOrFeeExtraction
          f.improperBenefitDefamationSecretLeakOrOtherViolation))
    (externalFacts := ["是否保险公司及其工作人员业务活动及是否实施十三项禁止行为之一"])

theorem art116_prohibited_conduct_full_spec (f : Art116Facts) :
    (art116ProhibitedBusinessViolation.expected f = .established ↔
      f.isInsurerOrStaffInBusinessActivity = .established ∧
      (f.deceptionConcealmentOrObstruction = .established ∨
       f.kickbackRefusalOrFalseClaim = .established ∨
       f.premiumEmbezzlementUnqualifiedOrgOrFeeExtraction = .established ∨
       f.improperBenefitDefamationSecretLeakOrOtherViolation = .established)) ∧
    (art116ProhibitedBusinessViolation.expected f = .negated ↔
      f.isInsurerOrStaffInBusinessActivity = .negated ∨
      (f.deceptionConcealmentOrObstruction = .negated ∧
       f.kickbackRefusalOrFalseClaim = .negated ∧
       f.premiumEmbezzlementUnqualifiedOrgOrFeeExtraction = .negated ∧
       f.improperBenefitDefamationSecretLeakOrOtherViolation = .negated)) := by
  simp [art116ProhibitedBusinessViolation, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsOr4_est, fsOr4_neg]

end CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.BusinessOperationsAndSolvency
