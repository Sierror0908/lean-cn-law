import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitutional.PublicOffice.HkBasicLawCommon
import CnLaw.Semantics.Constitutional.PublicOffice.HkBasicLawGeneralAndCentralRelations

/-!
# 《中华人民共和国香港特别行政区基本法》财政金融贸易与土地契约（第105至123条）

- **正式法名**：《中华人民共和国香港特别行政区基本法》（全国目录 `cn_02_017`）
- **版本与施行**：1990 年 4 月 4 日通过，1997 年 7 月 1 日施行（版本键 `1997-07-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/香港特别行政区基本法`）。
- **已建模条款**：第五章第一节财政、金融、贸易和工商业（第 105 至 119 条）与
  第二节土地契约（第 120 至 123 条），共 19 条。
- **阅读导航**：
  1. 第 105 至 113 条：私人和法人财产保护与征用实际价值/自由兑换/无故迟延补偿、财政独立与中央不在港征税、
     量入为出预算原则、独立低税制、国际金融中心环境、货币金融政策与监管、港元法定货币与 100% 准备金及发钞银行双要件、
     无外汇管制与资金进出自由、外汇基金支配与调节港元汇价；
  2. 第 114 至 119 条：自由港与除法律另有规定外不征关税、自由贸易与要素流动、单独关税地区与“中国香港”名义、
     产地来源证、投资与新兴产业环境、八大行业协调发展与环保兼顾；
  3. 第 120 至 123 条：超越 1997-06-30 原有土地契约承继、1985-05-27 至 1997-06-30 批出/续期且不超 2047-06-30 契约
     不补地价及 3% 应课差饷租值精确整数年租（附与第 5 条 2047-06-30/2047-07-01 公历精确对齐定理）、
     1984-06-30 与 1898 年原有乡村居民父系继承农村土地原定租金不变、成立后满期无续期权契约特区自行处理。
- **共用计算口径与边界**：
  - 所有金额与比例计算（第 105 条实际价值补偿、第 111 条 100% 准备金、第 121 条 3% 差饷租值年租 `100 * rent == 3 * rateableValue`、
    第 122 条原定租金不变）均采用整数“分”（`Nat`）精确运算，零浮点误差；
  - 所有公历边界日期（`1984-06-30`、`1985-05-27`、`1997-06-30`、`1997-07-01`、`2047-06-30`）均使用 `CnLaw.Kernel.TimePeriod.Ymd`，
    非法日期 fail-closed 保持 `.undetermined`。
-/

namespace CnLaw.Semantics.Constitutional.HongKongBasicLaw.EconomyAndFinance

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Constitutional.HongKongBasicLaw
open CnLaw.Semantics.Constitutional.HongKongBasicLaw.GeneralAndCentralRelations

/-! ## 第五章第一节 财政、金融、贸易和工商业（第 105 至 119 条） -/

/-- 第 105 条：私人和法人财产权利、征用实际价值自由兑换及时补偿及企业/外来投资保护要件。 -/
@[legal_model] structure Art105Facts where
  propertyRightsProtected : FactStatus
  isLawfulExpropriation : FactStatus
  compensationFen : Nat
  actualValueAtTimeFen : Nat
  compensationFreelyConvertible : FactStatus
  paidWithoutUndueDelay : FactStatus
  enterpriseOwnershipAndOutsideInvestmentProtected : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art105PropertyAndExpropriationCompensation : LegalModel (Art105Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 105) "2"
      "征用财产的补偿应相当于该财产当时的实际价值，可自由兑换，不得无故迟延支付。")
    "私人和法人财产的取得、使用、处置、继承以及企业所有权和外来投资均受法律保护；依法征用时补偿必须不少于当时实际价值、可自由兑换且不得无故迟延支付。"
    "金额采用整数“分”精确核对 `actualValueAtTimeFen ≤ compensationFen`。"
    (fun f =>
      let valOk := FactStatus.ofBool (decide (f.actualValueAtTimeFen ≤ f.compensationFen))
      let expropGate := f.isLawfulExpropriation.not.or
        (FactStatus.all [valOk, f.compensationFreelyConvertible, f.paidWithoutUndueDelay])
      FactStatus.all [f.propertyRightsProtected, expropGate,
        f.enterpriseOwnershipAndOutsideInvestmentProtected])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 105) "1"
        "香港特别行政区依法保护私人和法人财产的取得、使用、处置和继承的权利，以及依法征用私人和法人财产时被征用财产的所有人得到补偿的权利。")
        "第1款保障私人和法人财产四项权能及征用受偿权。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 105) "3" "企业所有权和外来投资均受法律保护。")
        "第3款保障企业所有权和外来投资。"
    ])
    (externalFacts := ["财产四项权能与企业外来投资保护状态", "是否发生依法征用", "补偿额与财产当时实际价值（分）", "是否可自由兑换及无故迟延支付"])

theorem art105_under_value_compensation_violates_art105 (f : Art105Facts)
    (hexp : f.isLawfulExpropriation = .established)
    (hlow : f.compensationFen < f.actualValueAtTimeFen) :
    art105PropertyAndExpropriationCompensation.expected f = .negated := by
  have hn : ¬ f.actualValueAtTimeFen ≤ f.compensationFen := by omega
  simp [art105PropertyAndExpropriationCompensation, LegalModel.literal, hexp, hn,
    FactStatus.ofBool, fs_not_established, fs_negated_or, FactStatus.all,
    fs_negated_and, fs_and_negated]

/-- 第 106 条：财政独立、收入不上缴中央及中央不在香港特区征税要件。 -/
@[legal_model] structure Art106Facts where
  financesIndependent : FactStatus
  revenuesUsedExclusivelyForHksar : FactStatus
  handedOverToCpg : FactStatus
  cpgLeviesTaxInHksar : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art106IndependentFinances : LegalModel (Art106Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 106) "2"
      "香港特别行政区的财政收入全部用于自身需要，不上缴中央人民政府。")
    "香港特区保持财政独立，财政收入全部用于自身需要且不上缴中央人民政府，且中央人民政府不在香港特区征税。"
    "三款合取，任一项违背即违反第106条。"
    (fun f => FactStatus.all [f.financesIndependent, f.revenuesUsedExclusivelyForHksar,
      f.handedOverToCpg.not, f.cpgLeviesTaxInHksar.not])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 106) "1" "香港特别行政区保持财政独立。")
        "第1款确立财政独立。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 106) "3" "中央人民政府不在香港特别行政区征税。")
        "第3款禁止中央人民政府在香港特区征税。"
    ])
    (externalFacts := ["财政是否独立", "财政收入是否全部用于自身且不上缴中央", "中央人民政府是否在港征税"])

theorem art106_cpg_tax_in_hksar_prohibited (f : Art106Facts)
    (htax : f.cpgLeviesTaxInHksar = .established) :
    art106IndependentFinances.expected f = .negated := by
  simp [art106IndependentFinances, LegalModel.literal, htax, FactStatus.all,
    fs_not_established, fs_and_negated, fs_negated_and]

/-- 第 107 条：量入为出、收支平衡、避免赤字及与本地生产总值增长率相适应预算原则要件。 -/
@[legal_model] structure Art107Facts where
  expenditureWithinRevenueLimits : FactStatus
  strivesForFiscalBalanceAndAvoidsDeficit : FactStatus
  commensurateWithGdpGrowthRate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art107FiscalBudgetPrinciple : LegalModel (Art107Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 107) "1"
      "香港特别行政区的财政预算以量入为出为原则，力求收支平衡，避免赤字，并与本地生产总值的增长率相适应。")
    "财政预算须遵循量入为出、力求收支平衡避免赤字、以及与本地生产总值增长率相适应三项原则。"
    "属宏观财政政策指导原则，不预设单一年度临时赤字的绝对刚性违法结论。"
    (fun f => FactStatus.all [f.expenditureWithinRevenueLimits,
      f.strivesForFiscalBalanceAndAvoidsDeficit, f.commensurateWithGdpGrowthRate])
    (externalFacts := ["预算是否遵循量入为出原则", "是否力求收支平衡避免赤字", "是否与本地生产总值增长率相适应"])

theorem art107_budget_principle_conjunction (f : Art107Facts) :
    art107FiscalBudgetPrinciple.expected f = .established ↔
      f.expenditureWithinRevenueLimits = .established ∧
      f.strivesForFiscalBalanceAndAvoidsDeficit = .established ∧
      f.commensurateWithGdpGrowthRate = .established := by
  simp [art107FiscalBudgetPrinciple, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 108 条：独立税收制度与参照原有低税政策自行立法要件。 -/
@[legal_model] structure Art108Facts where
  independentTaxSystemMaintained : FactStatus
  enactedOnOwnTaxTypesRatesAndExemptions : FactStatus
  takesPreviousLowTaxPolicyAsReference : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art108IndependentTaxation : LegalModel (Art108Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 108) "2"
      "香港特别行政区参照原在香港实行的低税政策，自行立法规定税种、税率、税收宽免和其他税务事项。")
    "香港特区实行独立税收制度，并参照原在香港实行的低税政策自行立法规定税种、税率、宽免及其他税务事项。"
    "征税须同时满足第64条、第73条第3项经立法会批准的程序要求。"
    (fun f => FactStatus.all [f.independentTaxSystemMaintained,
      f.enactedOnOwnTaxTypesRatesAndExemptions, f.takesPreviousLowTaxPolicyAsReference])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 108) "1" "香港特别行政区实行独立的税收制度。")
        "第1款确立独立税收制度。"
    ])
    (externalFacts := ["是否实行独立税收制度", "是否自行立法规定税务事项", "是否参照原有低税政策"])

theorem art108_taxation_system_conjunction (f : Art108Facts) :
    art108IndependentTaxation.expected f = .established ↔
      f.independentTaxSystemMaintained = .established ∧
      f.enactedOnOwnTaxTypesRatesAndExemptions = .established ∧
      f.takesPreviousLowTaxPolicyAsReference = .established := by
  simp [art108IndependentTaxation, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 109 条：提供适当经济和法律环境以保持国际金融中心地位要件。 -/
@[legal_model] structure Art109Facts where
  providesAppropriateEconomicEnvironment : FactStatus
  providesAppropriateLegalEnvironment : FactStatus
  aimedAtMaintainingIntlFinancialCentre : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art109IntlFinancialCentre : LegalModel (Art109Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 109) "1"
      "香港特别行政区政府提供适当的经济和法律环境，以保持香港的国际金融中心地位。")
    "香港特区政府须提供适当的经济与法律环境以维持国际金融中心地位。"
    "属制度性政策职责，具体货币金融与外汇制度由第110至113条展开。"
    (fun f => FactStatus.all [f.providesAppropriateEconomicEnvironment,
      f.providesAppropriateLegalEnvironment, f.aimedAtMaintainingIntlFinancialCentre])
    (externalFacts := ["是否提供适当经济环境", "是否提供适当法律环境", "是否旨在保持国际金融中心地位"])

theorem art109_requires_economic_and_legal_environment (f : Art109Facts) :
    art109IntlFinancialCentre.expected f = .established ↔
      f.providesAppropriateEconomicEnvironment = .established ∧
      f.providesAppropriateLegalEnvironment = .established ∧
      f.aimedAtMaintainingIntlFinancialCentre = .established := by
  simp [art109IntlFinancialCentre, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 110 条：货币金融制度法定化、自行制定政策、保障经营自由及依法管理监督要件。 -/
@[legal_model] structure Art110Facts where
  monetaryAndFinancialSystemByLaw : FactStatus
  govFormulatesMonetaryPoliciesOnOwn : FactStatus
  safeguardsFreeOperationOfFinancialBusinessAndMarkets : FactStatus
  regulatesAndSupervisesPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art110MonetaryAndFinancialSystem : LegalModel (Art110Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 110) "2"
      "香港特别行政区政府自行制定货币金融政策，保障金融企业和金融市场的经营自由，并依法进行管理和监督。")
    "货币金融制度由法律规定，特区政府自行制定货币金融政策，同时兼顾保障金融经营自由与依法监管。"
    "保障经营自由与依法管理监督为并列合取要件。"
    (fun f => FactStatus.all [f.monetaryAndFinancialSystemByLaw,
      f.govFormulatesMonetaryPoliciesOnOwn,
      f.safeguardsFreeOperationOfFinancialBusinessAndMarkets,
      f.regulatesAndSupervisesPerLaw])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 110) "1" "香港特别行政区的货币金融制度由法律规定。")
        "第1款规定货币金融制度法定化。"
    ])
    (externalFacts := ["制度是否由法律规定", "政府是否自行制定货币金融政策", "是否保障金融企业市场经营自由", "是否依法管理和监督"])

theorem art110_monetary_system_conjunction (f : Art110Facts) :
    art110MonetaryAndFinancialSystem.expected f = .established ↔
      f.monetaryAndFinancialSystemByLaw = .established ∧
      f.govFormulatesMonetaryPoliciesOnOwn = .established ∧
      f.safeguardsFreeOperationOfFinancialBusinessAndMarkets = .established ∧
      f.regulatesAndSupervisesPerLaw = .established := by
  simp [art110MonetaryAndFinancialSystem, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 111 条：港元法定货币、特区政府发行权、100% 准备金精确底线、发行及准备金制度法定与授权指定银行发钞要件。 -/
@[legal_model] structure Art111Facts where
  hkdIsLegalTender : FactStatus
  issuanceAuthorityVestedInHksarGov : FactStatus
  issuedCurrencyFen : Nat
  reserveBackingFen : Nat
  issuanceAndReserveSystemPrescribedByLaw : FactStatus
  authorizesDesignatedBank : FactStatus
  govSatisfiedSoundBasisAndStability : FactStatus
  basisForIssueIsSound : FactStatus
  arrangementsConsistentWithCurrencyStability : FactStatus
  bankActsUnderStatutoryAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art111Outcome where
  hundredPercentReserveMet : FactStatus
  designatedBankAuthValid : FactStatus
  overallArt111Compliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art111HkdAndFullReserve : LegalModel (Art111Facts → Art111Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 111) "2"
      "港币的发行权属于香港特别行政区政府。港币的发行须有百分之百的准备金。港币的发行制度和准备金制度，由法律规定。")
    "港元为法定货币，港币发行权属于香港特区政府，发行须具备不低于100%的准备金（`issuedCurrencyFen ≤ reserveBackingFen`），发行制度和准备金制度须由法律规定；授权指定银行发钞须由特区政府确知发行基础健全和发行安排符合保持港币稳定目的，并依据法定权限发行。"
    "准备金不足100%（哪怕少1分）即独立违反 `hundredPercentReserveMet` 与总项；银行法定权限不能替代第2款发行制度和准备金制度由法律规定的独立要件，亦不能替代特区政府发行权及第3款政府确知要件。"
    (fun f =>
      let resOk := FactStatus.ofBool (decide (f.issuedCurrencyFen ≤ f.reserveBackingFen))
      let bankOk := f.authorizesDesignatedBank.not.or
        (FactStatus.all [f.govSatisfiedSoundBasisAndStability, f.basisForIssueIsSound,
          f.arrangementsConsistentWithCurrencyStability, f.bankActsUnderStatutoryAuthority])
      let overall := FactStatus.all [f.hkdIsLegalTender, f.issuanceAuthorityVestedInHksarGov,
        resOk, f.issuanceAndReserveSystemPrescribedByLaw, bankOk]
      ⟨resOk, bankOk, overall⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 111) "1" "港元为香港特别行政区法定货币，继续流通。")
        "第1款确认港元为法定货币继续流通。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 111) "3"
        "香港特别行政区政府，在确知港币的发行基础健全和发行安排符合保持港币稳定的目的的条件下，可授权指定银行根据法定权限发行或继续发行港币。")
        "第3款设定政府确知健全基础、稳定安排与银行法定权限要件。"
    ])
    (externalFacts := ["港元是否作为法定货币流通", "港币发行权是否属于香港特区政府", "已发行港币总额与准备金总额（分）", "发行制度和准备金制度是否由法律规定", "是否授权指定银行以及特区政府确知状态、发行基础健全、稳定安排与银行法定权限"])

theorem art111_reserve_shortfall_by_one_fen_violates_full_backing (n : Nat) :
    (art111HkdAndFullReserve.expected
      ⟨.established, .established, n + 1, n, .established, .negated,
       .established, .established, .established, .established⟩).hundredPercentReserveMet = .negated ∧
    (art111HkdAndFullReserve.expected
      ⟨.established, .established, n, n, .established, .negated,
       .established, .established, .established, .established⟩).overallArt111Compliant = .established := by
  have h1 : ¬ n + 1 ≤ n := by omega
  simp [art111HkdAndFullReserve, LegalModel.literal, h1, FactStatus.ofBool,
    fs_not_negated, fs_established_or, FactStatus.all, FactStatus.and]

/-- 第 111 条制度法定、发行权归属与政府确知独立必要要件定理：
即使 100% 准备金与指定银行法定权限均已满足，发行及准备金制度非法定（或未明）仍分别使总项为 `.negated`（或 `.undetermined`），
同时保留 `hundredPercentReserveMet = .established`；授权指定银行时特区政府未确知亦使银行授权项与总项为 `.negated`。 -/
theorem art111_statutory_system_and_gov_satisfaction_required (f : Art111Facts)
    (hres : f.issuedCurrencyFen ≤ f.reserveBackingFen)
    (htender : f.hkdIsLegalTender = .established)
    (hauth : f.issuanceAuthorityVestedInHksarGov = .established)
    (hbank : (art111HkdAndFullReserve.expected f).designatedBankAuthValid = .established) :
    (art111HkdAndFullReserve.expected f).hundredPercentReserveMet = .established ∧
    (art111HkdAndFullReserve.expected f).overallArt111Compliant = f.issuanceAndReserveSystemPrescribedByLaw := by
  simp only [art111HkdAndFullReserve, LegalModel.literal, FactStatus.all,
    FactStatus.and_established] at hbank ⊢
  simp [hres, htender, hauth, hbank, FactStatus.ofBool,
    FactStatus.established_and, FactStatus.and_established]

/-- 第 112 条：不实行外汇管制、港币自由兑换、金融市场开放与资金进出自由要件。 -/
@[legal_model] structure Art112Facts where
  imposesForeignExchangeControl : FactStatus
  hkdFreelyConvertible : FactStatus
  fxGoldSecuritiesFuturesMarketsOpen : FactStatus
  freeCapitalFlowSafeguarded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art112NoFxControlAndCapitalFreedom : LegalModel (Art112Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 112) "1"
      "香港特别行政区不实行外汇管制政策。港币自由兑换。继续开放外汇、黄金、证券、期货等市场。")
    "香港特区不得实行外汇管制政策，且须确保港币自由兑换、继续开放外汇黄金证券期货等市场并保障资金流动和进出自由。"
    "依法执行反洗钱或制裁合规措施与一般外汇管制政策的边界须由外部法学认定。"
    (fun f => FactStatus.all [f.imposesForeignExchangeControl.not, f.hkdFreelyConvertible,
      f.fxGoldSecuritiesFuturesMarketsOpen, f.freeCapitalFlowSafeguarded])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 112) "2" "香港特别行政区政府保障资金的流动和进出自由。")
        "第2款保障资金流动和进出自由。"
    ])
    (externalFacts := ["是否实行外汇管制政策", "港币是否自由兑换", "四大类金融市场是否开放", "资金进出自由是否受保障"])

theorem art112_fx_control_violates_art112 (f : Art112Facts)
    (hctrl : f.imposesForeignExchangeControl = .established) :
    art112NoFxControlAndCapitalFreedom.expected f = .negated := by
  simp [art112NoFxControlAndCapitalFreedom, LegalModel.literal, hctrl, FactStatus.all,
    fs_not_established, fs_negated_and]

/-- 第 113 条：外汇基金由香港特区政府管理支配并主要用于调节港元汇价要件。 -/
@[legal_model] structure Art113Facts where
  managedAndControlledByHksarGov : FactStatus
  primarilyUsedToRegulateHkdExchangeValue : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art113ExchangeFund : LegalModel (Art113Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 113) "1"
      "香港特别行政区的外汇基金，由香港特别行政区政府管理和支配，主要用于调节港元汇价。")
    "外汇基金须由香港特区政府管理和支配，并主要用于调节港元汇价。"
    "不排除在维护香港金融体系稳定和完整性的法定配套范围内依法动用外汇基金。"
    (fun f => f.managedAndControlledByHksarGov.and f.primarilyUsedToRegulateHkdExchangeValue)
    (externalFacts := ["外汇基金是否由特区政府管理支配", "是否主要用于调节港元汇价"])

theorem art113_exchange_fund_iff (f : Art113Facts) :
    art113ExchangeFund.expected f = .established ↔
      f.managedAndControlledByHksarGov = .established ∧
      f.primarilyUsedToRegulateHkdExchangeValue = .established := by
  simp [art113ExchangeFund, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 114 条：自由港地位与除法律另有规定外不征收关税要件。 -/
@[legal_model] structure Art114Facts where
  maintainsFreePortStatus : FactStatus
  leviesTariff : FactStatus
  tariffPrescribedByLawException : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art114FreePortAndNoTariff : LegalModel (Art114Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 114) "1"
      "香港特别行政区保持自由港地位，除法律另有规定外，不征收关税。")
    "香港特区保持自由港地位；原则上不征收关税，仅在法律另有明文规定时方可征收。"
    "无明确法律规定而行政加征关税违反第114条。"
    (fun f => f.maintainsFreePortStatus.and (f.leviesTariff.not.or f.tariffPrescribedByLawException))
    (externalFacts := ["是否保持自由港地位", "是否征收关税", "该关税是否属于法律另有规定的例外"])

theorem art114_tariff_without_statutory_exception_prohibited (f : Art114Facts)
    (hlevy : f.leviesTariff = .established)
    (hnolaw : f.tariffPrescribedByLawException = .negated) :
    art114FreePortAndNoTariff.expected f = .negated := by
  simp [art114FreePortAndNoTariff, LegalModel.literal, hlevy, hnolaw,
    fs_not_established, fs_negated_or, fs_and_negated]

/-- 第 115 条：自由贸易政策与货物、无形财产和资本流动自由要件。 -/
@[legal_model] structure Art115Facts where
  pursuesFreeTradePolicy : FactStatus
  freeMovementOfGoods : FactStatus
  freeMovementOfIntangibleAssets : FactStatus
  freeMovementOfCapital : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art115FreeTradePolicy : LegalModel (Art115Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 115) "1"
      "香港特别行政区实行自由贸易政策，保障货物、无形财产和资本的流动自由。")
    "香港特区实行自由贸易政策，并同时保障货物、无形财产和资本三类要素流动自由。"
    "不含依据国际义务或法定管制实施的特定违禁品进出口限制。"
    (fun f => FactStatus.all [f.pursuesFreeTradePolicy, f.freeMovementOfGoods,
      f.freeMovementOfIntangibleAssets, f.freeMovementOfCapital])
    (externalFacts := ["是否实行自由贸易政策", "货物、无形财产与资本流动自由是否均获保障"])

theorem art115_requires_all_three_element_freedoms (f : Art115Facts) :
    art115FreeTradePolicy.expected f = .established ↔
      f.pursuesFreeTradePolicy = .established ∧
      f.freeMovementOfGoods = .established ∧
      f.freeMovementOfIntangibleAssets = .established ∧
      f.freeMovementOfCapital = .established := by
  simp [art115FreeTradePolicy, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 116 条：单独关税地区、“中国香港”名义参与国际贸易组织协定及专属配额关税优惠要件。 -/
@[legal_model] structure Art116Facts where
  isSeparateCustomsTerritory : FactStatus
  participatesUsingHongKongChinaName : FactStatus
  quotasAndPreferencesEnjoyedExclusivelyByHksar : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art116SeparateCustomsTerritory : LegalModel (Art116Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 116) "1" "香港特别行政区为单独的关税地区。")
    "香港特区为单独关税地区，可以“中国香港”名义参加有关国际贸易组织与协定，并独占享有其取得及原有继续有效的出口配额、关税优惠及类似安排。"
    "使用“中国香港”以外不当名义参加国际贸易协定不符合第116条第2款。"
    (fun f => FactStatus.all [f.isSeparateCustomsTerritory, f.participatesUsingHongKongChinaName,
      f.quotasAndPreferencesEnjoyedExclusivelyByHksar])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 116) "2"
        "香港特别行政区可以“中国香港”的名义参加《关税和贸易总协定》、关于国际纺织品贸易安排等有关国际组织和国际贸易协定，包括优惠贸易安排。")
        "第2款规定“中国香港”参会缔约名义。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 116) "3"
        "香港特别行政区所取得的和以前取得仍继续有效的出口配额、关税优惠和达成的其他类似安排，全由香港特别行政区享有。")
        "第3款确立出口配额与关税优惠的香港特区专享权。"
    ])
    (externalFacts := ["是否保持单独关税地区地位", "是否以“中国香港”名义参与", "配额及优惠是否全归香港特区享有"])

theorem art116_separate_customs_conjunction (f : Art116Facts) :
    art116SeparateCustomsTerritory.expected f = .established ↔
      f.isSeparateCustomsTerritory = .established ∧
      f.participatesUsingHongKongChinaName = .established ∧
      f.quotasAndPreferencesEnjoyedExclusivelyByHksar = .established := by
  simp [art116SeparateCustomsTerritory, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 117 条：根据当时产地规则签发产品产地来源证要件。 -/
@[legal_model] structure Art117Facts where
  issuedByHksar : FactStatus
  conformsToPrevailingRulesOfOrigin : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art117CertificatesOfOrigin : LegalModel (Art117Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 117) "1"
      "香港特别行政区根据当时的产地规则，可对产品签发产地来源证。")
    "香港特区可对符合当时产地规则的产品签发产地来源证。"
    "具体产地规则标准随国际贸易协定与当时规则确定。"
    (fun f => f.issuedByHksar.and f.conformsToPrevailingRulesOfOrigin)
    (externalFacts := ["是否由香港特区签发", "产品是否符合当时的产地规则"])

theorem art117_certificate_requires_prevailing_rules_of_origin (f : Art117Facts) :
    art117CertificatesOfOrigin.expected f = .established ↔
      f.issuedByHksar = .established ∧ f.conformsToPrevailingRulesOfOrigin = .established := by
  simp [art117CertificatesOfOrigin, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 118 条：提供鼓励投资、技术进步与开发新兴产业的经济和法律环境要件。 -/
@[legal_model] structure Art118Facts where
  providesEconomicAndLegalEnvironment : FactStatus
  encouragesInvestmentAndTechProgress : FactStatus
  developsNewIndustries : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art118InvestmentAndInnovationEnvironment : LegalModel (Art118Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 118) "1"
      "香港特别行政区政府提供经济和法律环境，鼓励各项投资、技术进步并开发新兴产业。")
    "香港特区政府提供经济和法律环境，鼓励投资、技术进步并开发新兴产业。"
    "属产业发展政策指引条款。"
    (fun f => FactStatus.all [f.providesEconomicAndLegalEnvironment,
      f.encouragesInvestmentAndTechProgress, f.developsNewIndustries])
    (externalFacts := ["是否提供经济和法律环境", "是否鼓励投资与技术进步", "是否开发新兴产业"])

theorem art118_environment_conjunction (f : Art118Facts) :
    art118InvestmentAndInnovationEnvironment.expected f = .established ↔
      f.providesEconomicAndLegalEnvironment = .established ∧
      f.encouragesInvestmentAndTechProgress = .established ∧
      f.developsNewIndustries = .established := by
  simp [art118InvestmentAndInnovationEnvironment, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 119 条明列的香港特别行政区政府促进和协调发展的八大经济行业。 -/
@[legal_model, legal_non_action] inductive Art119EconomicSector where
  | manufacturing
  | commerce
  | tourism
  | realEstate
  | transport
  | publicUtilities
  | services
  | agricultureAndFisheries
  deriving DecidableEq, Repr

@[legal_model] def art119EconomicSectors : LegalModel (List Art119EconomicSector) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 119) "1"
      "香港特别行政区政府制定适当政策，促进和协调制造业、商业、旅游业、房地产业、运输业、公用事业、服务性行业、渔农业等各行业的发展，并注意环境保护。")
    "第119条明列八大经济行业并要求政府制定适当政策促进协调发展同时注意环境保护。"
    "原文含“等各行业”，表示开放列举；本映射严格覆盖明列的八项行业。"
    [.manufacturing, .commerce, .tourism, .realEstate,
     .transport, .publicUtilities, .services, .agricultureAndFisheries]

@[legal_model] def art119EconomicSectorTerms : LegalModel.EnumerationMapping art119EconomicSectors :=
  art119EconomicSectors.mapAtoms [
    ("制造业", .manufacturing),
    ("商业", .commerce),
    ("旅游业", .tourism),
    ("房地产业", .realEstate),
    ("运输业", .transport),
    ("公用事业", .publicUtilities),
    ("服务性行业", .services),
    ("渔农业", .agricultureAndFisheries)
  ]

/-- 第 119 条：行业促进协调发展与环境保护兼顾要件。 -/
@[legal_model] structure Art119Facts where
  sector : Art119EconomicSector
  appropriatePolicyFormulated : FactStatus
  paysRegardToEnvironmentalProtection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art119SectorPolicyAndEnvironment : LegalModel (Art119Facts → FactStatus) :=
  art119EconomicSectors.withExpected
    (fun f =>
      let listed := FactStatus.ofBool (art119EconomicSectors.expected.contains f.sector)
      FactStatus.all [listed, f.appropriatePolicyFormulated, f.paysRegardToEnvironmentalProtection])
    "特区政府促进和协调各行业发展的政策须同时注意环境保护。"
    "开放列举中的其他行业同样受环境保护兼顾原则约束。"

theorem art119_sector_policy_requires_environmental_regard (f : Art119Facts) :
    art119SectorPolicyAndEnvironment.expected f = .established ↔
      f.appropriatePolicyFormulated = .established ∧
      f.paysRegardToEnvironmentalProtection = .established := by
  have hmem : f.sector ∈ art119EconomicSectors.expected := by
    cases h : f.sector <;> decide
  simp [art119SectorPolicyAndEnvironment, LegalModel.withExpected, hmem, FactStatus.ofBool,
    FactStatus.all_eq_established_iff]

/-! ## 第五章第二节 土地契约（第 120 至 123 条） -/

/-- 第 120 条：成立前批出/决定/续期且超越 1997-06-30 的原有土地契约承继与保护要件。 -/
@[legal_model] structure Art120Facts where
  grantedDecidedOrRenewedDate : Ymd
  leaseExpiryDate : Ymd
  recognizedAndProtectedUnderHksarLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art120Outcome where
  coveredByArt120 : FactStatus
  art120Compliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art120PreEstablishmentLandLeases : LegalModel (Art120Facts → Art120Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 120) "1"
      "香港特别行政区成立以前已批出、决定、或续期的超越一九九七年六月三十日年期的所有土地契约和与土地契约有关的一切权利，均按香港特别行政区的法律继续予以承认和保护。")
    "凡于1997年7月1日之前批出、决定或续期，且年期超越1997年6月30日的土地契约及相关一切权利，均按香港特区法律继续承认和保护。"
    "日期无效时保持未决（fail-closed）。"
    (fun f =>
      if !f.grantedDecidedOrRenewedDate.valid || !f.leaseExpiryDate.valid then
        ⟨.undetermined, .undetermined⟩
      else
        let cov := FactStatus.ofBool
          (f.grantedDecidedOrRenewedDate.lt ⟨1997, 7, 1⟩ && (⟨1997, 6, 30⟩ : Ymd).lt f.leaseExpiryDate)
        ⟨cov, cov.not.or f.recognizedAndProtectedUnderHksarLaw⟩)
    (externalFacts := ["契约批出决定或续期公历日期", "契约届满公历日期", "是否按香港特区法律继续予以承认和保护"])

theorem art120_boundary_dates :
    (art120PreEstablishmentLandLeases.expected ⟨⟨1997, 6, 30⟩, ⟨1997, 7, 1⟩, .established⟩) =
      ⟨.established, .established⟩ ∧
    (art120PreEstablishmentLandLeases.expected ⟨⟨1997, 6, 30⟩, ⟨1997, 6, 30⟩, .negated⟩).coveredByArt120 =
      .negated ∧
    (art120PreEstablishmentLandLeases.expected ⟨⟨1997, 7, 1⟩, ⟨2047, 6, 30⟩, .negated⟩).coveredByArt120 =
      .negated := by
  decide

/-- 第 121 条：1985-05-27 至 1997-06-30 批出或无续期权获续期、超 1997-06-30 且不超 2047-06-30 契约
不补地价及每年 3% 应课差饷租值租金要件。 -/
@[legal_model] structure Art121Facts where
  grantOrRenewalDate : Ymd
  isNewGrantOrRenewalWithoutOriginalRight : FactStatus
  leaseExpiryDate : Ymd
  additionalPremiumChargedFen : Nat
  rateableValueFen : Nat
  annualRentChargedFen : Nat
  adjustedWithRateableValueChanges : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art121Outcome where
  fallsInArt121Window : FactStatus
  zeroPremiumAndThreePercentRentCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art121LandLeaseThreePercentRent : LegalModel (Art121Facts → Art121Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 121) "1"
      "从一九八五年五月二十七日至一九九七年六月三十日期间批出的，或原没有续期权利而获得续期的，超出一九九七年六月三十日年期而不超过二零四七年六月三十日的一切土地契约，承租人从一九九七年七月一日起不补地价，但需每年缴纳相当于当日该土地应课差饷租值百分之三的租金。此后，随应课差饷租值的改变而调整租金。")
    "凡于1985年5月27日至1997年6月30日（两端含当日）期间批出或原无续期权获续期、且年期超过1997年6月30日但不超过2047年6月30日的土地契约，自1997年7月1日起不补地价（`additionalPremiumChargedFen = 0`），每年缴纳精确等于应课差饷租值3%（`100 * annualRent = 3 * rateableValue`）并随差饷租值调整的地租。"
    "精确3%租金以整数交叉相乘校验；若应课差饷租值无法被100整除，实务舍入取分规则须由本地地租条例另行衔接。"
    (fun f =>
      if !f.grantOrRenewalDate.valid || !f.leaseExpiryDate.valid then
        ⟨.undetermined, .undetermined⟩
      else
        let inGrantWin := (⟨1985, 5, 27⟩ : Ymd).le f.grantOrRenewalDate &&
          f.grantOrRenewalDate.le ⟨1997, 6, 30⟩
        let inExpiryWin := (⟨1997, 6, 30⟩ : Ymd).lt f.leaseExpiryDate &&
          f.leaseExpiryDate.le ⟨2047, 6, 30⟩
        let inWin := FactStatus.ofBool (inGrantWin && inExpiryWin) |>.and
          f.isNewGrantOrRenewalWithoutOriginalRight
        let zeroPrem := FactStatus.ofBool (decide (f.additionalPremiumChargedFen == 0))
        let rent3Pct := FactStatus.ofBool (decide (100 * f.annualRentChargedFen == 3 * f.rateableValueFen))
        let compliant := inWin.not.or (FactStatus.all [zeroPrem, rent3Pct, f.adjustedWithRateableValueChanges])
        ⟨inWin, compliant⟩)
    (externalFacts := ["批出或续期日期", "是否属批出或原无续期权获续期", "契约届满日期", "是否加收地价（分）", "应课差饷租值与年租（分）", "是否随差饷租值调整"])

/-- 跨条公历对齐定理（第 5 条五十年期限 vs 第 121 条 2047-06-30 土地契约上限）：
1997-07-01 起满 50 公历年为 2047-07-01，故 2047-06-30 既是第 5 条五十年期间的最后一日，
亦恰为第 121 条 3% 地租土地契约的最高届满边界日；2047-07-01 同时越出两条文的上限边界。 -/
theorem art5_art121_2047_calendar_alignment :
    (art5FiftyYearSystemGuarantee.expected ⟨⟨2047, 6, 30⟩, .negated, .established⟩).withinFiftyYearPeriod = .established ∧
    (art5FiftyYearSystemGuarantee.expected ⟨⟨2047, 7, 1⟩, .negated, .established⟩).withinFiftyYearPeriod = .negated ∧
    (art121LandLeaseThreePercentRent.expected
      ⟨⟨1985, 5, 27⟩, .established, ⟨2047, 6, 30⟩, 0, 100000, 3000, .established⟩) =
      ⟨.established, .established⟩ ∧
    (art121LandLeaseThreePercentRent.expected
      ⟨⟨1985, 5, 27⟩, .established, ⟨2047, 7, 1⟩, 0, 100000, 3000, .established⟩).fallsInArt121Window =
      .negated := by
  decide

/-- 第 122 条：原旧批约地段、乡村屋地、丁屋地等农村土地 1898 年原有乡村居民父系承租人原定租金不变要件。 -/
@[legal_model] structure Art122Facts where
  isOldScheduleVillageSmallHouseOrRuralLot : FactStatus
  lesseeOn19840630Was1898MaleLineDescendant : FactStatus
  isSmallHouseGrantedAfter19840630 : FactStatus
  smallHouseGranteeWas1898MaleLineDescendant : FactStatus
  currentLesseeRemainsThatPersonOrLawfulMaleLineSuccessor : FactStatus
  currentRentFen : Nat
  originalRentFen : Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art122Outcome where
  qualifiesForFrozenOriginalRent : FactStatus
  art122Compliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art122RuralLandFrozenRent : LegalModel (Art122Facts → Art122Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 122) "1"
      "原旧批约地段、乡村屋地、丁屋地和类似的农村土地，如该土地在一九八四年六月三十日的承租人，或在该日以后批出的丁屋地承租人，其父系为一八九八年在香港的原有乡村居民，只要该土地的承租人仍为该人或其合法父系继承人，原定租金维持不变。")
    "符合农村土地类型、具备两路父系渊源之一（1984年6月30日承租人为1898年原有乡村居民父系后裔，或1984年6月30日后批出丁屋地承租人为该父系后裔）、且现承租人仍为该人或其合法父系继承人的，原定租金维持不变。"
    "一旦土地转让予非该人及其合法父系继承人，即不再享有第122条原定租金冻结保护。"
    (fun f =>
      let ancestralPath := f.lesseeOn19840630Was1898MaleLineDescendant.or
        (f.isSmallHouseGrantedAfter19840630.and f.smallHouseGranteeWas1898MaleLineDescendant)
      let qual := FactStatus.all [
        f.isOldScheduleVillageSmallHouseOrRuralLot,
        ancestralPath,
        f.currentLesseeRemainsThatPersonOrLawfulMaleLineSuccessor
      ]
      let sameRent := FactStatus.ofBool (decide (f.currentRentFen == f.originalRentFen))
      ⟨qual, qual.not.or sameRent⟩)
    (externalFacts := ["是否属旧批约地段/乡村屋地/丁屋地等农村土地", "1984-06-30承租人是否为1898年原有乡村居民父系后裔", "是否属1984-06-30后批出丁屋地且承租人为1898年父系后裔", "现承租人是否仍为该人或其合法父系继承人", "现行租金与原定租金（分）"])

theorem art122_rent_increase_violates_frozen_rent_guarantee (f : Art122Facts)
    (hlot : f.isOldScheduleVillageSmallHouseOrRuralLot = .established)
    (h1898 : f.lesseeOn19840630Was1898MaleLineDescendant = .established)
    (hsucc : f.currentLesseeRemainsThatPersonOrLawfulMaleLineSuccessor = .established)
    (hneq : f.currentRentFen ≠ f.originalRentFen) :
    (art122RuralLandFrozenRent.expected f).qualifiesForFrozenOriginalRent = .established ∧
    (art122RuralLandFrozenRent.expected f).art122Compliant = .negated := by
  simp [art122RuralLandFrozenRent, LegalModel.literal, hlot, h1898, hsucc, hneq,
    fs_established_or, FactStatus.all, FactStatus.and, FactStatus.ofBool,
    fs_not_established, fs_negated_or]

/-- 第 123 条：成立以后满期而没有续期权利的土地契约由香港特区自行制定法律和政策处理要件。 -/
@[legal_model] structure Art123Facts where
  expiryDate : Ymd
  hasRightOfRenewal : FactStatus
  handledByHksarOwnLawsAndPolicies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art123ExpiredLeaseWithoutRenewalRight : LegalModel (Art123Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 123) "1"
      "香港特别行政区成立以后满期而没有续期权利的土地契约，由香港特别行政区自行制定法律和政策处理。")
    "凡于1997年7月1日及以后满期且无续期权利的土地契约，均由香港特区自行制定法律和政策处理。"
    "日期无效时返回未决（fail-closed）。"
    (fun f =>
      if !f.expiryDate.valid then .undetermined
      else
        let postEst := FactStatus.ofBool (hksarEstablishmentDate.le f.expiryDate)
        let inScope := postEst.and f.hasRightOfRenewal.not
        inScope.not.or f.handledByHksarOwnLawsAndPolicies)
    (externalFacts := ["契约满期公历日期", "契约是否具有续期权利", "是否由香港特区自行制定法律和政策处理"])

theorem art123_post_1997_non_renewable_lease_under_hksar_autonomy (f : Art123Facts)
    (hval : f.expiryDate.valid = true)
    (hpost : hksarEstablishmentDate.le f.expiryDate = true)
    (hnoren : f.hasRightOfRenewal = .negated) :
    art123ExpiredLeaseWithoutRenewalRight.expected f = .established ↔
      f.handledByHksarOwnLawsAndPolicies = .established := by
  simp [art123ExpiredLeaseWithoutRenewalRight, LegalModel.literal, hval, hpost, hnoren,
    FactStatus.ofBool, fs_not_negated, FactStatus.and, fs_not_established, fs_negated_or]

/-! ## 全输出字段三态普遍刻画定理（第 105 至 123 条） -/

theorem art105_to_art123_full_tristate_spec
    (f105 : Art105Facts) (f106 : Art106Facts) (f107 : Art107Facts) (f108 : Art108Facts)
    (f109 : Art109Facts) (f110 : Art110Facts) (f111 : Art111Facts) (f112 : Art112Facts)
    (f113 : Art113Facts) (f114 : Art114Facts) (f115 : Art115Facts) (f116 : Art116Facts)
    (f117 : Art117Facts) (f118 : Art118Facts) (f119 : Art119Facts) (f120 : Art120Facts)
    (f121 : Art121Facts) (f122 : Art122Facts) (f123 : Art123Facts) :
    (art105PropertyAndExpropriationCompensation.expected f105 = .established ↔
      f105.propertyRightsProtected = .established ∧
      (f105.isLawfulExpropriation = .negated ∨
        (f105.actualValueAtTimeFen ≤ f105.compensationFen ∧
         f105.compensationFreelyConvertible = .established ∧ f105.paidWithoutUndueDelay = .established)) ∧
      f105.enterpriseOwnershipAndOutsideInvestmentProtected = .established) ∧
    (art105PropertyAndExpropriationCompensation.expected f105 = .negated ↔
      f105.propertyRightsProtected = .negated ∨
      (f105.isLawfulExpropriation = .established ∧
        (f105.compensationFen < f105.actualValueAtTimeFen ∨
         f105.compensationFreelyConvertible = .negated ∨ f105.paidWithoutUndueDelay = .negated)) ∨
      f105.enterpriseOwnershipAndOutsideInvestmentProtected = .negated) ∧
    (art106IndependentFinances.expected f106 = .established ↔
      f106.financesIndependent = .established ∧ f106.revenuesUsedExclusivelyForHksar = .established ∧
      f106.handedOverToCpg = .negated ∧ f106.cpgLeviesTaxInHksar = .negated) ∧
    (art106IndependentFinances.expected f106 = .negated ↔
      f106.financesIndependent = .negated ∨ f106.revenuesUsedExclusivelyForHksar = .negated ∨
      f106.handedOverToCpg = .established ∨ f106.cpgLeviesTaxInHksar = .established) ∧
    (art107FiscalBudgetPrinciple.expected f107 = .negated ↔
      f107.expenditureWithinRevenueLimits = .negated ∨
      f107.strivesForFiscalBalanceAndAvoidsDeficit = .negated ∨
      f107.commensurateWithGdpGrowthRate = .negated) ∧
    (art108IndependentTaxation.expected f108 = .negated ↔
      f108.independentTaxSystemMaintained = .negated ∨
      f108.enactedOnOwnTaxTypesRatesAndExemptions = .negated ∨
      f108.takesPreviousLowTaxPolicyAsReference = .negated) ∧
    (art109IntlFinancialCentre.expected f109 = .negated ↔
      f109.providesAppropriateEconomicEnvironment = .negated ∨
      f109.providesAppropriateLegalEnvironment = .negated ∨
      f109.aimedAtMaintainingIntlFinancialCentre = .negated) ∧
    (art110MonetaryAndFinancialSystem.expected f110 = .negated ↔
      f110.monetaryAndFinancialSystemByLaw = .negated ∨
      f110.govFormulatesMonetaryPoliciesOnOwn = .negated ∨
      f110.safeguardsFreeOperationOfFinancialBusinessAndMarkets = .negated ∨
      f110.regulatesAndSupervisesPerLaw = .negated) ∧
    ((art111HkdAndFullReserve.expected f111).hundredPercentReserveMet = .established ↔
      f111.issuedCurrencyFen ≤ f111.reserveBackingFen) ∧
    ((art111HkdAndFullReserve.expected f111).hundredPercentReserveMet = .negated ↔
      f111.reserveBackingFen < f111.issuedCurrencyFen) ∧
    ((art111HkdAndFullReserve.expected f111).designatedBankAuthValid =
      f111.authorizesDesignatedBank.not.or
        (FactStatus.all [f111.govSatisfiedSoundBasisAndStability, f111.basisForIssueIsSound,
          f111.arrangementsConsistentWithCurrencyStability, f111.bankActsUnderStatutoryAuthority])) ∧
    ((art111HkdAndFullReserve.expected f111).overallArt111Compliant =
      FactStatus.all [f111.hkdIsLegalTender, f111.issuanceAuthorityVestedInHksarGov,
        (art111HkdAndFullReserve.expected f111).hundredPercentReserveMet,
        f111.issuanceAndReserveSystemPrescribedByLaw,
        (art111HkdAndFullReserve.expected f111).designatedBankAuthValid]) ∧
    (art112NoFxControlAndCapitalFreedom.expected f112 = .established ↔
      f112.imposesForeignExchangeControl = .negated ∧ f112.hkdFreelyConvertible = .established ∧
      f112.fxGoldSecuritiesFuturesMarketsOpen = .established ∧ f112.freeCapitalFlowSafeguarded = .established) ∧
    (art112NoFxControlAndCapitalFreedom.expected f112 = .negated ↔
      f112.imposesForeignExchangeControl = .established ∨ f112.hkdFreelyConvertible = .negated ∨
      f112.fxGoldSecuritiesFuturesMarketsOpen = .negated ∨ f112.freeCapitalFlowSafeguarded = .negated) ∧
    (art113ExchangeFund.expected f113 = .negated ↔
      f113.managedAndControlledByHksarGov = .negated ∨
      f113.primarilyUsedToRegulateHkdExchangeValue = .negated) ∧
    (art114FreePortAndNoTariff.expected f114 = .established ↔
      f114.maintainsFreePortStatus = .established ∧
      (f114.leviesTariff = .negated ∨ f114.tariffPrescribedByLawException = .established)) ∧
    (art114FreePortAndNoTariff.expected f114 = .negated ↔
      f114.maintainsFreePortStatus = .negated ∨
      (f114.leviesTariff = .established ∧ f114.tariffPrescribedByLawException = .negated)) ∧
    (art115FreeTradePolicy.expected f115 = .negated ↔
      f115.pursuesFreeTradePolicy = .negated ∨ f115.freeMovementOfGoods = .negated ∨
      f115.freeMovementOfIntangibleAssets = .negated ∨ f115.freeMovementOfCapital = .negated) ∧
    (art116SeparateCustomsTerritory.expected f116 = .negated ↔
      f116.isSeparateCustomsTerritory = .negated ∨
      f116.participatesUsingHongKongChinaName = .negated ∨
      f116.quotasAndPreferencesEnjoyedExclusivelyByHksar = .negated) ∧
    (art117CertificatesOfOrigin.expected f117 = .negated ↔
      f117.issuedByHksar = .negated ∨ f117.conformsToPrevailingRulesOfOrigin = .negated) ∧
    (art118InvestmentAndInnovationEnvironment.expected f118 = .negated ↔
      f118.providesEconomicAndLegalEnvironment = .negated ∨
      f118.encouragesInvestmentAndTechProgress = .negated ∨
      f118.developsNewIndustries = .negated) ∧
    (art119SectorPolicyAndEnvironment.expected f119 = .negated ↔
      f119.appropriatePolicyFormulated = .negated ∨
      f119.paysRegardToEnvironmentalProtection = .negated) ∧
    (art120PreEstablishmentLandLeases.expected f120 =
      if !f120.grantedDecidedOrRenewedDate.valid || !f120.leaseExpiryDate.valid then
        ⟨.undetermined, .undetermined⟩
      else
        let cov := FactStatus.ofBool
          (f120.grantedDecidedOrRenewedDate.lt ⟨1997, 7, 1⟩ && (⟨1997, 6, 30⟩ : Ymd).lt f120.leaseExpiryDate)
        ⟨cov, cov.not.or f120.recognizedAndProtectedUnderHksarLaw⟩) ∧
    (art121LandLeaseThreePercentRent.expected f121 =
      if !f121.grantOrRenewalDate.valid || !f121.leaseExpiryDate.valid then
        ⟨.undetermined, .undetermined⟩
      else
        let inGrantWin := (⟨1985, 5, 27⟩ : Ymd).le f121.grantOrRenewalDate &&
          f121.grantOrRenewalDate.le ⟨1997, 6, 30⟩
        let inExpiryWin := (⟨1997, 6, 30⟩ : Ymd).lt f121.leaseExpiryDate &&
          f121.leaseExpiryDate.le ⟨2047, 6, 30⟩
        let inWin := (FactStatus.ofBool (inGrantWin && inExpiryWin)).and
          f121.isNewGrantOrRenewalWithoutOriginalRight
        let zeroPrem := FactStatus.ofBool (decide (f121.additionalPremiumChargedFen == 0))
        let rent3Pct := FactStatus.ofBool (decide (100 * f121.annualRentChargedFen == 3 * f121.rateableValueFen))
        ⟨inWin, inWin.not.or (FactStatus.all [zeroPrem, rent3Pct, f121.adjustedWithRateableValueChanges])⟩) ∧
    ((art122RuralLandFrozenRent.expected f122).qualifiesForFrozenOriginalRent = .established ↔
      f122.isOldScheduleVillageSmallHouseOrRuralLot = .established ∧
      (f122.lesseeOn19840630Was1898MaleLineDescendant = .established ∨
        (f122.isSmallHouseGrantedAfter19840630 = .established ∧
         f122.smallHouseGranteeWas1898MaleLineDescendant = .established)) ∧
      f122.currentLesseeRemainsThatPersonOrLawfulMaleLineSuccessor = .established) ∧
    ((art122RuralLandFrozenRent.expected f122).qualifiesForFrozenOriginalRent = .negated ↔
      f122.isOldScheduleVillageSmallHouseOrRuralLot = .negated ∨
      (f122.lesseeOn19840630Was1898MaleLineDescendant = .negated ∧
        (f122.isSmallHouseGrantedAfter19840630 = .negated ∨
         f122.smallHouseGranteeWas1898MaleLineDescendant = .negated)) ∨
      f122.currentLesseeRemainsThatPersonOrLawfulMaleLineSuccessor = .negated) ∧
    ((art122RuralLandFrozenRent.expected f122).art122Compliant =
      (art122RuralLandFrozenRent.expected f122).qualifiesForFrozenOriginalRent.not.or
        (FactStatus.ofBool (decide (f122.currentRentFen == f122.originalRentFen)))) ∧
    (art123ExpiredLeaseWithoutRenewalRight.expected f123 =
      if !f123.expiryDate.valid then .undetermined
      else
        let inScope := (FactStatus.ofBool (hksarEstablishmentDate.le f123.expiryDate)).and f123.hasRightOfRenewal.not
        inScope.not.or f123.handledByHksarOwnLawsAndPolicies) := by
  have h119 : f119.sector ∈ art119EconomicSectors.expected := by
    cases h : f119.sector <;> decide
  simp [art105PropertyAndExpropriationCompensation, art106IndependentFinances,
    art107FiscalBudgetPrinciple, art108IndependentTaxation, art109IntlFinancialCentre,
    art110MonetaryAndFinancialSystem, art111HkdAndFullReserve, art112NoFxControlAndCapitalFreedom,
    art113ExchangeFund, art114FreePortAndNoTariff, art115FreeTradePolicy,
    art116SeparateCustomsTerritory, art117CertificatesOfOrigin, art118InvestmentAndInnovationEnvironment,
    art119SectorPolicyAndEnvironment, art120PreEstablishmentLandLeases,
    art121LandLeaseThreePercentRent, art122RuralLandFrozenRent, art123ExpiredLeaseWithoutRenewalRight,
    LegalModel.literal, LegalModel.withExpected, h119,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff, Nat.not_le]

end CnLaw.Semantics.Constitutional.HongKongBasicLaw.EconomyAndFinance
