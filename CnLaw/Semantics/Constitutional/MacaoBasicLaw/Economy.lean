import CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common

/-!
# 《中华人民共和国澳门特别行政区基本法》第五章：经济（第 103–120 条）

- **正式法名**：中华人民共和国澳门特别行政区基本法（全国目录 `cn_02_024`）
- **版本与施行日期**：1993-03-31 通过并公布，1999-12-20 施行
- **已建模条款**：第 103 条至第 120 条（共 18 条）
- **阅读导航**：
  1. 第 103 条：私人和法人财产取得、使用、处置、继承四项权利及依法征用补偿（精确整数分 ≥ 实际价值、可自由兑换、无故不迟延支付）与企业所有权、外来投资保护；
  2. 第 104–106 条：财政独立（收入全额自配、零上缴中央、中央不在澳征税）、量入为出与避免赤字预算原则、独立低税制度与专营税制法律单列；
  3. 第 107–109 条：货币金融政策与监管、澳门元法定货币与 100% 准备金硬底线（精确整数分 `reserveFen ≥ issuedFen`）及发钞代理银行授权、无外汇管制与澳门元自由兑换及资金自由流动；
  4. 第 110–113 条：自由港与零关税原则（法律另有规定除外）、自由贸易政策（货物/无形财产/资本三类自由流动）、单独关税地区“中国澳门”名义及出口配额关税优惠独享、产地来源证签发；
  5. 第 114–119 条：工商企业自由经营、独立劳工政策与政府/雇主团体/雇员团体三方协调组织、航运制度与外国军用船只特别许可例外、民用航空经中央具体授权管理、旅游娱乐业本地整体利益政策、依法环保；
  6. 第 120 条：精确公历 `1999-12-19` 分界线——成立前已批出或决定的年期超过 1999-12-19 的合法土地契约依法承认保护，成立后新批或续批按特区土地法律政策处理。
-/

namespace CnLaw.Semantics.Constitutional.MacaoBasicLaw.Economy

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common

/-! ## 第 103 条：私人和法人财产权、征用补偿与外来投资保护 -/

/-- 第 103 条明列的私人和法人财产四项权能。 -/
@[legal_model, legal_non_action] inductive Art103PropertyRight where
  | acquisition -- 取得
  | use         -- 使用
  | disposal    -- 处置
  | inheritance -- 继承
  deriving DecidableEq, Repr

@[legal_model] def art103PropertyRights : LegalModel (List Art103PropertyRight) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 103) "1" "澳门特别行政区依法保护私人和法人财产的取得、使用、处置和继承的权利，以及依法征用私人和法人财产时被征用财产的所有人得到补偿的权利。")
    "第103条保护私人和法人财产的取得、使用、处置和继承四项权能，并要求征用补偿相当于当时实际价值、可自由兑换且不得无故迟延支付，同时保护企业所有权和外来投资。"
    "金额统一采用整数“分”精确核对。"
    [.acquisition, .use, .disposal, .inheritance]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 103) "2" "征用财产的补偿应相当于该财产当时的实际价值，可自由兑换，不得无故迟延支付。")
        "第103条第2款确立征用补偿三要件。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 103) "3" "企业所有权和外来投资均受法律保护。")
        "第103条第3款明定企业所有权和外来投资保护。"
    ])

@[legal_model] def art103PropertyRightsMap : LegalModel.EnumerationMapping art103PropertyRights :=
  art103PropertyRights.mapAtoms [
    ("取得", .acquisition),
    ("使用", .use),
    ("处置", .disposal),
    ("继承", .inheritance)
  ]

/-- 第 103 条依法征用补偿合规核定事实（金额均以精确整数“分”计）。 -/
@[legal_model] structure Art103ExpropriationFacts where
  expropriationLawful : FactStatus
  actualValueAtTimeFen : Nat
  compensationPaidFen : Nat
  freelyConvertible : FactStatus
  paidWithoutUndueDelay : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art103ExpropriationCompliant :
    LegalModel (Art103ExpropriationFacts → FactStatus) :=
  art103PropertyRights.withExpected
    (fun f => FactStatus.all [
      f.expropriationLawful,
      FactStatus.ofBool (decide (f.actualValueAtTimeFen ≤ f.compensationPaidFen)),
      f.freelyConvertible,
      f.paidWithoutUndueDelay
    ])
    (conclusion := "依法征用私人和法人财产，其补偿须至少相当于当时实际价值（compensation ≥ actualValue），且可自由兑换、无故不迟延支付。")

theorem art103_underpayment_by_one_fen_violates (f : Art103ExpropriationFacts) (v : Nat) :
    art103ExpropriationCompliant.expected f =
      FactStatus.all [f.expropriationLawful,
        FactStatus.ofBool (decide (f.actualValueAtTimeFen ≤ f.compensationPaidFen)),
        f.freelyConvertible, f.paidWithoutUndueDelay] ∧
    (art103ExpropriationCompliant.expected f = .established ↔
      f.expropriationLawful = .established ∧ f.actualValueAtTimeFen ≤ f.compensationPaidFen ∧
      f.freelyConvertible = .established ∧ f.paidWithoutUndueDelay = .established) ∧
    (art103ExpropriationCompliant.expected f = .negated ↔
      f.expropriationLawful = .negated ∨ f.compensationPaidFen < f.actualValueAtTimeFen ∨
      f.freelyConvertible = .negated ∨ f.paidWithoutUndueDelay = .negated) ∧
    art103ExpropriationCompliant.expected ⟨.established, v + 1, v, .established, .established⟩ = .negated ∧
    art103ExpropriationCompliant.expected ⟨.established, v, v, .established, .established⟩ = .established := by
  have h1 : ¬ (v + 1 ≤ v) := by omega
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp only [art103ExpropriationCompliant, LegalModel.withExpected, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    cases hle : decide (f.actualValueAtTimeFen ≤ f.compensationPaidFen) <;> simp_all [FactStatus.ofBool]
    intro _ h _; omega
  · simp only [art103ExpropriationCompliant, LegalModel.withExpected, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    cases hle : decide (f.actualValueAtTimeFen ≤ f.compensationPaidFen) <;>
      simp_all [FactStatus.ofBool, Nat.not_le]
    have hnotlt : ¬ f.compensationPaidFen < f.actualValueAtTimeFen := by omega
    simp [hnotlt]
  · simp [art103ExpropriationCompliant, LegalModel.withExpected, FactStatus.all,
      FactStatus.and, FactStatus.ofBool, h1]
  · simp [art103ExpropriationCompliant, LegalModel.withExpected, FactStatus.all,
      FactStatus.and, FactStatus.ofBool]

/-! ## 第 104、105、106 条：财政独立、预算原则与独立低税制 -/

/-- 第 104 条财政独立核定事实。 -/
@[legal_model] structure Art104FiscalIndependenceFacts where
  remittedToCentralFen : Nat
  allRevenueDisposedByMacaoSar : FactStatus
  centralGovtLeviesTaxInMacao : FactStatus
  deriving DecidableEq, Repr

/-- 第 104 条：澳门特区财政独立、收入全额自行支配且不上缴中央（`remittedToCentralFen = 0`）、中央不在澳征税。 -/
@[legal_model] def art104FiscalIndependenceCompliant :
    LegalModel (Art104FiscalIndependenceFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 104) "2" "澳门特别行政区财政收入全部由澳门特别行政区自行支配，不上缴中央人民政府。")
    "澳门特区财政收入全部自行支配、向中央上缴额必须为零，且中央人民政府不在澳门特区征税。"
    "三款合取构成特区财政独立完整边界。"
    (fun f => FactStatus.all [
      FactStatus.ofBool (decide (f.remittedToCentralFen = 0)),
      f.allRevenueDisposedByMacaoSar,
      FactStatus.not f.centralGovtLeviesTaxInMacao
    ])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 104) "1" "澳门特别行政区保持财政独立。") "第104条第1款确立财政独立原则。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 104) "3" "中央人民政府不在澳门特别行政区征税。") "第104条第3款禁止中央在澳征税。"
    ])

theorem art104_any_remittance_or_central_tax_violates (f : Art104FiscalIndependenceFacts) (k : Nat) (d t : FactStatus) :
    art104FiscalIndependenceCompliant.expected f =
      FactStatus.all [FactStatus.ofBool (decide (f.remittedToCentralFen = 0)),
        f.allRevenueDisposedByMacaoSar, FactStatus.not f.centralGovtLeviesTaxInMacao] ∧
    art104FiscalIndependenceCompliant.expected ⟨k + 1, d, t⟩ = .negated ∧
    art104FiscalIndependenceCompliant.expected ⟨0, d, .established⟩ = .negated ∧
    art104FiscalIndependenceCompliant.expected ⟨0, .established, .negated⟩ = .established := by
  refine ⟨rfl, ?_, ?_, by decide⟩
  · cases d <;> cases t <;>
      simp [art104FiscalIndependenceCompliant, LegalModel.literal, FactStatus.all,
        FactStatus.and, FactStatus.not, FactStatus.ofBool]
  · cases d <;>
      simp [art104FiscalIndependenceCompliant, LegalModel.literal, FactStatus.all,
        FactStatus.and, FactStatus.not, FactStatus.ofBool]

/-- 第 105 条预算编制原则核定事实。 -/
@[legal_model] structure Art105BudgetFacts where
  followsExpenditureWithinRevenue : FactStatus
  strivesForBalanceAvoidingDeficit : FactStatus
  commensurateWithGdpGrowthRate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art105BudgetPrincipleCompliant : LegalModel (Art105BudgetFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 105) "1" "澳门特别行政区的财政预算以量入为出为原则，力求收支平衡，避免赤字，并与本地生产总值的增长率相适应。")
    "财政预算须同时符合量入为出、力求收支平衡避免赤字、以及与本地生产总值增长率相适应三项宪制原则。"
    "属宏观预算指导原则，具体赤字是否构成违宪须结合经济周期综合评估。"
    (fun f => FactStatus.all [
      f.followsExpenditureWithinRevenue,
      f.strivesForBalanceAvoidingDeficit,
      f.commensurateWithGdpGrowthRate
    ])

theorem art105_budget_principles_conjunction (f : Art105BudgetFacts) :
    (art105BudgetPrincipleCompliant.expected f = .established ↔
      f.followsExpenditureWithinRevenue = .established ∧
      f.strivesForBalanceAvoidingDeficit = .established ∧
      f.commensurateWithGdpGrowthRate = .established) ∧
    (art105BudgetPrincipleCompliant.expected f = .negated ↔
      f.followsExpenditureWithinRevenue = .negated ∨
      f.strivesForBalanceAvoidingDeficit = .negated ∨
      f.commensurateWithGdpGrowthRate = .negated) := by
  constructor
  · simp only [art105BudgetPrincipleCompliant, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art105BudgetPrincipleCompliant, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 106 条独立税制与专营税制法律单列核定事实。 -/
@[legal_model] structure Art106TaxationFacts where
  isFranchiseMonopolyTax : FactStatus
  prescribedBySeparateFranchiseLaw : FactStatus
  legislatedIndependentlyReferencingLowTax : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art106TaxSystemCompliant : LegalModel (Art106TaxationFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 106) "2" "澳门特别行政区参照原在澳门实行的低税政策，自行立法规定税种、税率、税收宽免和其他税务事项。专营税制由法律另作规定。")
    "一般税制参照原有低税政策自行立法规定；专营税制则须由法律另作规定。"
    "第106条第1款确立独立税收制度总体框架。"
    (fun f =>
      whenStatus f.isFranchiseMonopolyTax f.prescribedBySeparateFranchiseLaw
        f.legislatedIndependentlyReferencingLowTax)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 106) "1" "澳门特别行政区实行独立的税收制度。") "第106条第1款确立独立税制。"
    ])

theorem art106_franchise_tax_separate_law_branch (f : Art106TaxationFacts) (s g : FactStatus) :
    art106TaxSystemCompliant.expected f =
      whenStatus f.isFranchiseMonopolyTax f.prescribedBySeparateFranchiseLaw
        f.legislatedIndependentlyReferencingLowTax ∧
    art106TaxSystemCompliant.expected ⟨.established, s, g⟩ = s ∧
    art106TaxSystemCompliant.expected ⟨.negated, s, g⟩ = g ∧
    art106TaxSystemCompliant.expected ⟨.undetermined, s, g⟩ = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 第 107、108、109 条：货币金融、澳门元 100% 准备金与无外汇管制 -/

/-- 第 107 条货币金融制度核定事实。 -/
@[legal_model] structure Art107MonetaryFacts where
  systemPrescribedByLaw : FactStatus
  policyFormulatedIndependently : FactStatus
  freeOperationSafeguarded : FactStatus
  supervisedInAccordanceWithLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art107MonetarySystemCompliant : LegalModel (Art107MonetaryFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 107) "2" "澳门特别行政区政府自行制定货币金融政策，保障金融市场和各种金融机构的经营自由，并依法进行管理和监督。")
    "货币金融制度由法律规定，特区政府自行制定政策、保障金融经营自由并依法管理监督。"
    "两款合并校验。"
    (fun f => FactStatus.all [
      f.systemPrescribedByLaw, f.policyFormulatedIndependently,
      f.freeOperationSafeguarded, f.supervisedInAccordanceWithLaw
    ])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 107) "1" "澳门特别行政区的货币金融制度由法律规定。") "第107条第1款确立法律保留。"
    ])

theorem art107_monetary_conjunction (f : Art107MonetaryFacts) :
    (art107MonetarySystemCompliant.expected f = .established ↔
      f.systemPrescribedByLaw = .established ∧ f.policyFormulatedIndependently = .established ∧
      f.freeOperationSafeguarded = .established ∧ f.supervisedInAccordanceWithLaw = .established) ∧
    (art107MonetarySystemCompliant.expected f = .negated ↔
      f.systemPrescribedByLaw = .negated ∨ f.policyFormulatedIndependently = .negated ∨
      f.freeOperationSafeguarded = .negated ∨ f.supervisedInAccordanceWithLaw = .negated) := by
  constructor
  · simp only [art107MonetarySystemCompliant, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art107MonetarySystemCompliant, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 108 条澳门元发行与 100% 准备金核定事实（金额均以精确整数“分”计）。 -/
@[legal_model] structure Art108CurrencyIssuanceFacts where
  isMacaoPataca : FactStatus
  issuedByGovOrAuthorizedAgentBank : FactStatus
  issuedAmountFen : Nat
  backingReserveFen : Nat
  systemPrescribedByLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 108 条：澳门元为法定货币，发行权属特区政府（可授权指定银行代理），且必须有 100% 准备金（`issuedAmountFen ≤ backingReserveFen`）。 -/
@[legal_model] def art108CurrencyIssuanceValid : LegalModel (Art108CurrencyIssuanceFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 108) "2" "澳门货币发行权属于澳门特别行政区政府。澳门货币的发行须有百分之百的准备金。澳门货币的发行制度和准备金制度，由法律规定。")
    "澳门货币发行须同时满足：法定货币澳门元、由特区政府或获授权指定代理银行发行、准备金不少于发行额100%（backingReserveFen ≥ issuedAmountFen）、且制度由法律规定。"
    "准备金不足1分即违反百分之百准备金硬约束。"
    (fun f => FactStatus.all [
      f.isMacaoPataca,
      f.issuedByGovOrAuthorizedAgentBank,
      FactStatus.ofBool (decide (f.issuedAmountFen ≤ f.backingReserveFen)),
      f.systemPrescribedByLaw
    ])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 108) "1" "澳门元为澳门特别行政区的法定货币，继续流通。") "第108条第1款确立澳门元法定货币地位。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 108) "3" "澳门特别行政区政府可授权指定银行行使或继续行使发行澳门货币的代理职能。")
        "第108条第3款允许授权指定银行行使代理发钞职能。"
    ])

theorem art108_hundred_percent_reserve_exact_fen_boundary (f : Art108CurrencyIssuanceFacts) (amt : Nat) :
    art108CurrencyIssuanceValid.expected f =
      FactStatus.all [f.isMacaoPataca, f.issuedByGovOrAuthorizedAgentBank,
        FactStatus.ofBool (decide (f.issuedAmountFen ≤ f.backingReserveFen)),
        f.systemPrescribedByLaw] ∧
    (art108CurrencyIssuanceValid.expected f = .established ↔
      f.isMacaoPataca = .established ∧ f.issuedByGovOrAuthorizedAgentBank = .established ∧
      f.issuedAmountFen ≤ f.backingReserveFen ∧ f.systemPrescribedByLaw = .established) ∧
    (art108CurrencyIssuanceValid.expected f = .negated ↔
      f.isMacaoPataca = .negated ∨ f.issuedByGovOrAuthorizedAgentBank = .negated ∨
      f.backingReserveFen < f.issuedAmountFen ∨ f.systemPrescribedByLaw = .negated) ∧
    art108CurrencyIssuanceValid.expected ⟨.established, .established, amt, amt, .established⟩ = .established ∧
    art108CurrencyIssuanceValid.expected ⟨.established, .established, amt + 1, amt, .established⟩ = .negated := by
  have h1 : ¬ (amt + 1 ≤ amt) := by omega
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp only [art108CurrencyIssuanceValid, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    cases hle : decide (f.issuedAmountFen ≤ f.backingReserveFen) <;> simp_all [FactStatus.ofBool]
    intro _ _ h _; omega
  · simp only [art108CurrencyIssuanceValid, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    cases hle : decide (f.issuedAmountFen ≤ f.backingReserveFen) <;>
      simp_all [FactStatus.ofBool, Nat.not_le]
    have hnotlt : ¬ f.backingReserveFen < f.issuedAmountFen := by omega
    simp [hnotlt]
  · simp [art108CurrencyIssuanceValid, LegalModel.literal, FactStatus.all,
      FactStatus.and, FactStatus.ofBool]
  · simp [art108CurrencyIssuanceValid, LegalModel.literal, FactStatus.all,
      FactStatus.and, FactStatus.ofBool, h1]

/-- 第 109 条无外汇管制与资金自由流动核定事实。 -/
@[legal_model] structure Art109ForeignExchangeFacts where
  imposesFxControl : FactStatus
  patacaFreelyConvertible : FactStatus
  fxReservesManagedBySarGov : FactStatus
  freeCapitalFlowSafeguarded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art109ForeignExchangeCompliant : LegalModel (Art109ForeignExchangeFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 109) "1" "澳门特别行政区不实行外汇管制政策。澳门元自由兑换。")
    "不实行外汇管制、澳门元自由兑换、外汇储备由特区政府依法管理支配、保障资金流动进出自由四项须同时满足。"
    "三款合并核对。"
    (fun f => FactStatus.all [
      FactStatus.not f.imposesFxControl,
      f.patacaFreelyConvertible,
      f.fxReservesManagedBySarGov,
      f.freeCapitalFlowSafeguarded
    ])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 109) "2" "澳门特别行政区的外汇储备由澳门特别行政区政府依法管理和支配。") "第109条第2款明定外汇储备管理。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 109) "3" "澳门特别行政区政府保障资金的流动和进出自由。") "第109条第3款明定资金流动自由。"
    ])

theorem art109_fx_control_prohibited (f : Art109ForeignExchangeFacts) (c m k : FactStatus) :
    art109ForeignExchangeCompliant.expected f =
      FactStatus.all [FactStatus.not f.imposesFxControl, f.patacaFreelyConvertible,
        f.fxReservesManagedBySarGov, f.freeCapitalFlowSafeguarded] ∧
    art109ForeignExchangeCompliant.expected ⟨.established, c, m, k⟩ = .negated ∧
    art109ForeignExchangeCompliant.expected ⟨.negated, .established, .established, .established⟩ = .established := by
  refine ⟨rfl, ?_, by decide⟩
  cases c <;> cases m <;> cases k <;> decide

/-! ## 第 110–113 条：自由港、自由贸易、单独关税地区与产地来源证 -/

/-- 第 110 条自由港免关税及法律例外核定事实。 -/
@[legal_model] structure Art110TariffFacts where
  tariffImposed : FactStatus
  expresslyPrescribedByLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 110 条：保持自由港地位，除法律另有规定外不征收关税。 -/
@[legal_model] def art110TariffCompliant : LegalModel (Art110TariffFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 110) "1" "澳门特别行政区保持自由港地位，除法律另有规定外，不征收关税。")
    "原则上不征收关税；确需征收关税的，必须有法律另有规定作为法定依据。"
    "未经法律明文规定征收关税即违背自由港条款。"
    (fun f => whenStatus f.tariffImposed f.expresslyPrescribedByLaw .established)

theorem art110_tariff_requires_statutory_exception (f : Art110TariffFacts) :
    (art110TariffCompliant.expected f = .established ↔
      f.tariffImposed = .negated ∨ (f.tariffImposed = .established ∧ f.expresslyPrescribedByLaw = .established)) ∧
    (art110TariffCompliant.expected f = .negated ↔
      f.tariffImposed = .established ∧ f.expresslyPrescribedByLaw = .negated) ∧
    art110TariffCompliant.expected ⟨.negated, .negated⟩ = .established ∧
    art110TariffCompliant.expected ⟨.established, .negated⟩ = .negated ∧
    art110TariffCompliant.expected ⟨.established, .established⟩ = .established := by
  cases f with | mk t p => cases t <;> cases p <;> decide

/-- 第 111 条明列的自由贸易三类自由流动要素。 -/
@[legal_model, legal_non_action] inductive Art111FlowElement where
  | goods            -- 货物
  | intangibleAssets -- 无形财产
  | capital          -- 资本
  deriving DecidableEq, Repr

@[legal_model] def art111FlowElements : LegalModel (List Art111FlowElement) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 111) "1" "澳门特别行政区实行自由贸易政策，保障货物、无形财产和资本的流动自由。")
    "第111条保障货物、无形财产和资本三类经济要素的流动自由。"
    "三类要素缺一即未完整落实自由贸易保障。"
    [.goods, .intangibleAssets, .capital]

@[legal_model] def art111FlowElementsMap : LegalModel.EnumerationMapping art111FlowElements :=
  art111FlowElements.mapAtoms [
    ("货物", .goods),
    ("无形财产", .intangibleAssets),
    ("资本", .capital)
  ]

@[legal_model] def art111FreeTradeCompliant :
    LegalModel ((Art111FlowElement → FactStatus) → FactStatus) :=
  art111FlowElements.withExpected
    (fun free => FactStatus.all (art111FlowElements.expected.map free))
    (conclusion := "货物、无形财产和资本三项流动自由均须得到保障。")

theorem art111_all_three_flows_required (free : Art111FlowElement → FactStatus) :
    (art111FreeTradeCompliant.expected free = .established ↔
      ∀ e : Art111FlowElement, free e = .established) ∧
    (art111FreeTradeCompliant.expected free = .negated ↔
      ∃ e : Art111FlowElement, free e = .negated) := by
  constructor
  · change FactStatus.all (art111FlowElements.expected.map free) = .established ↔ _
    rw [FactStatus.all_eq_established_iff]
    constructor
    · intro h e
      exact h (free e) (List.mem_map.mpr ⟨e, by cases e <;> decide, rfl⟩)
    · intro h x hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      exact h e
  · change FactStatus.all (art111FlowElements.expected.map free) = .negated ↔ _
    rw [all_eq_negated_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨e, _, he⟩ := List.mem_map.mp hx
      exact ⟨e, he⟩
    · rintro ⟨e, he⟩
      exact ⟨free e, List.mem_map.mpr ⟨e, by cases e <;> decide, rfl⟩, he⟩

/-- 第 112 条单独关税地区与出口配额关税优惠独享核定事实。 -/
@[legal_model] structure Art112CustomsTerritoryFacts where
  usesMacaoChinaName : FactStatus
  isRelevantTradeOrgOrAgreement : FactStatus
  quotasAndPreferencesExclusivelyByMacao : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art112SeparateCustomsCompliant :
    LegalModel (Art112CustomsTerritoryFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 112) "2" "澳门特别行政区可以“中国澳门”的名义参加《关税和贸易总协定》、关于国际纺织品贸易安排等有关国际组织和国际贸易协定，包括优惠贸易安排。")
    "澳门特区作为单独关税地区，可以“中国澳门”名义参加有关国际贸易组织与协定，并独享其取得及延续有效的出口配额、关税优惠和其他类似安排。"
    "三款合并校验。"
    (fun f => FactStatus.all [
      f.usesMacaoChinaName, f.isRelevantTradeOrgOrAgreement, f.quotasAndPreferencesExclusivelyByMacao
    ])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 112) "1" "澳门特别行政区为单独的关税地区。") "第112条第1款确立单独关税地区地位。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 112) "3" "澳门特别行政区取得的和以前取得仍继续有效的出口配额、关税优惠和其他类似安排，全由澳门特别行政区享有。")
        "第112条第3款确立出口配额和关税优惠专享。"
    ])

theorem art112_customs_territory_iff (f : Art112CustomsTerritoryFacts) :
    (art112SeparateCustomsCompliant.expected f = .established ↔
      f.usesMacaoChinaName = .established ∧
      f.isRelevantTradeOrgOrAgreement = .established ∧
      f.quotasAndPreferencesExclusivelyByMacao = .established) ∧
    (art112SeparateCustomsCompliant.expected f = .negated ↔
      f.usesMacaoChinaName = .negated ∨
      f.isRelevantTradeOrgOrAgreement = .negated ∨
      f.quotasAndPreferencesExclusivelyByMacao = .negated) := by
  constructor
  · simp only [art112SeparateCustomsCompliant, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art112SeparateCustomsCompliant, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 113 条签发产地来源证核定事实。 -/
@[legal_model] structure Art113OriginCertFacts where
  meetsPrevailingRulesOfOrigin : FactStatus
  issuedByMacaoSar : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art113CertificateOfOriginValid : LegalModel (Art113OriginCertFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 113) "1" "澳门特别行政区根据当时的产地规则，可对产品签发产地来源证。")
    "签发产地来源证须以符合当时适用的产地规则为前提。"
    "由澳门特区依法签发。"
    (fun f => FactStatus.and f.meetsPrevailingRulesOfOrigin f.issuedByMacaoSar)

theorem art113_origin_cert_iff (r i : FactStatus) :
    (art113CertificateOfOriginValid.expected ⟨r, i⟩ = .established ↔
      r = .established ∧ i = .established) ∧
    (art113CertificateOfOriginValid.expected ⟨r, i⟩ = .negated ↔
      r = .negated ∨ i = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff r i, and_eq_negated_iff r i⟩

/-! ## 第 114–119 条：工商自由、三方劳工协调、航运（外国军舰特别许可）、民航、旅游娱乐与环保 -/

/-- 第 114 条工商业发展核定事实。 -/
@[legal_model] structure Art114CommerceFacts where
  freeOperationProtectedByLaw : FactStatus
  policyFormulatedIndependently : FactStatus
  investmentTechNewIndustriesEncouraged : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art114CommercePolicyCompliant : LegalModel (Art114CommerceFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 114) "1" "澳门特别行政区依法保护工商企业的自由经营，自行制定工商业的发展政策。")
    "依法保护工商企业自由经营、自行制定工商业发展政策，并改善环境鼓励投资、技术进步与开发新产业新市场。"
    "两款合取刻画。"
    (fun f => FactStatus.all [
      f.freeOperationProtectedByLaw, f.policyFormulatedIndependently, f.investmentTechNewIndustriesEncouraged
    ])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 114) "2" "澳门特别行政区改善经济环境和提供法律保障，以促进工商业的发展，鼓励投资和技术进步，并开发新产业和新市场。")
        "第114条第2款明定促进工商业发展措施。"
    ])

theorem art114_commerce_conjunction (f : Art114CommerceFacts) :
    (art114CommercePolicyCompliant.expected f = .established ↔
      f.freeOperationProtectedByLaw = .established ∧
      f.policyFormulatedIndependently = .established ∧
      f.investmentTechNewIndustriesEncouraged = .established) ∧
    (art114CommercePolicyCompliant.expected f = .negated ↔
      f.freeOperationProtectedByLaw = .negated ∨
      f.policyFormulatedIndependently = .negated ∨
      f.investmentTechNewIndustriesEncouraged = .negated) := by
  constructor
  · simp only [art114CommercePolicyCompliant, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art114CommercePolicyCompliant, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 115 条第 2 款明列的劳工咨询协调组织三方代表。 -/
@[legal_model, legal_non_action] inductive Art115TripartiteSeat where
  | government     -- 政府
  | employerGroups -- 雇主团体
  | employeeGroups -- 雇员团体
  deriving DecidableEq, Repr

@[legal_model] def art115TripartiteSeats : LegalModel (List Art115TripartiteSeat) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 115) "2" "澳门特别行政区设立由政府、雇主团体、雇员团体的代表组成的咨询性的协调组织。")
    "第115条要求自行制定劳工政策、完善劳工法律，并设立由政府、雇主团体、雇员团体三方代表组成的咨询性协调组织。"
    "缺少任一方代表即不符合三方组成要求。"
    [.government, .employerGroups, .employeeGroups]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 115) "1" "澳门特别行政区根据经济发展的情况，自行制定劳工政策，完善劳工法律。")
        "第115条第1款确立独立劳工政策与立法权。"
    ])

@[legal_model] def art115TripartiteSeatsMap : LegalModel.EnumerationMapping art115TripartiteSeats :=
  art115TripartiteSeats.mapAtoms [
    ("政府", .government),
    ("雇主团体", .employerGroups),
    ("雇员团体", .employeeGroups)
  ]

@[legal_model] def art115TripartiteValid :
    LegalModel ((Art115TripartiteSeat → FactStatus) → FactStatus) :=
  art115TripartiteSeats.withExpected
    (fun present => FactStatus.all (art115TripartiteSeats.expected.map present))
    (conclusion := "咨询性协调组织必须同时包含政府、雇主团体和雇员团体三方代表。")

theorem art115_requires_all_three_parties (p : Art115TripartiteSeat → FactStatus) :
    (art115TripartiteValid.expected p = .established ↔
      p .government = .established ∧ p .employerGroups = .established ∧ p .employeeGroups = .established) ∧
    (art115TripartiteValid.expected p = .negated ↔
      p .government = .negated ∨ p .employerGroups = .negated ∨ p .employeeGroups = .negated) := by
  constructor
  · simp only [art115TripartiteValid, LegalModel.withExpected, art115TripartiteSeats, LegalModel.literal,
      List.map, FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [art115TripartiteValid, LegalModel.withExpected, art115TripartiteSeats, LegalModel.literal,
      List.map, all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]

/-- 第 116 条航运进港与船舶登记核定事实。
字段口径严格对照第 116 条第 2、3 款原文：
- 第 3 款外国军用船只特别许可明指**进入**澳门特别行政区（`isEnteringMacao`），非进入情形保留 `.undetermined`；
- 第 2 款船舶登记与发证除须中央人民政府授权与“中国澳门”名义外，还必须“依照澳门特别行政区的法律”（`certificatesIssuedPerMacaoLaw`）颁发有关证件。 -/
@[legal_model] structure Art116ShippingFacts where
  isForeignWarship : FactStatus
  isEnteringMacao : FactStatus
  hasCentralSpecialPermission : FactStatus
  compliesWithMacaoPortLaw : FactStatus
  centralAuthorizedShipRegistry : FactStatus
  usesMacaoChinaRegistryName : FactStatus
  certificatesIssuedPerMacaoLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 116 条评估结果：船舶是否允许进出澳门港口（外国军用船只仅判进入），以及船舶登记并依法发证是否合法。 -/
@[legal_model] structure Art116ShippingOutcome where
  portAccessPermitted : FactStatus
  shipRegistrationValid : FactStatus
  deriving DecidableEq, Repr

/-- 第 116 条：除外国军用船只进入澳门特区须经中央人民政府特别许可外，其他船舶依澳门法律进出港口；
船舶登记并以“中国澳门”名义依法颁发有关证件须同时满足中央人民政府授权、冠用“中国澳门”名义及依照澳门法律发证三要件。 -/
@[legal_model] def art116ShippingRegime : LegalModel (Art116ShippingFacts → Art116ShippingOutcome) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 116) "3" "除外国军用船只进入澳门特别行政区须经中央人民政府特别许可外，其他船舶可依照澳门特别行政区的法律进出其港口。")
    "普通船舶依照澳门法律进出港口，外国军用船只进入澳门特区须取得中央人民政府特别许可（非进入情形保留未决）；船舶登记及以“中国澳门”名义发证须同时具备中央人民政府授权、冠用“中国澳门”名义及依照澳门法律颁发证件。"
    "第116条第1、4款同时保障航运体制政策自主与私营航运及码头自由经营；外国军用船只特别许可严格限定于“进入”方向。"
    (fun f =>
      { portAccessPermitted :=
          whenStatus f.isForeignWarship
            (whenStatus f.isEnteringMacao f.hasCentralSpecialPermission .undetermined)
            f.compliesWithMacaoPortLaw
        shipRegistrationValid :=
          FactStatus.all [
            f.centralAuthorizedShipRegistry,
            f.usesMacaoChinaRegistryName,
            f.certificatesIssuedPerMacaoLaw
          ] })
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 116) "1" "澳门特别行政区保持和完善原在澳门实行的航运经营和管理体制，自行制定航运政策。")
        "第116条第1款明定航运体制和政策。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 116) "2" "澳门特别行政区经中央人民政府授权可进行船舶登记，并依照澳门特别行政区的法律以“中国澳门”的名义颁发有关证件。")
        "第116条第2款明定经中央授权并依照澳门法律以“中国澳门”名义发证的船舶登记制度。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 116) "4" "澳门特别行政区的私营的航运及与航运有关的企业和码头可继续自由经营。")
        "第116条第4款保障私营航运及码头自由经营。"
    ])

theorem art116_foreign_warship_requires_central_special_permission (c a n l : FactStatus) :
    (art116ShippingRegime.expected ⟨.established, .established, .negated, c, a, n, l⟩).portAccessPermitted = .negated ∧
    (art116ShippingRegime.expected ⟨.established, .established, .established, c, a, n, l⟩).portAccessPermitted = .established ∧
    (art116ShippingRegime.expected ⟨.established, .negated, .established, c, a, n, l⟩).portAccessPermitted = .undetermined ∧
    (art116ShippingRegime.expected ⟨.negated, .established, .negated, .established, a, n, l⟩).portAccessPermitted = .established ∧
    (art116ShippingRegime.expected ⟨.negated, .established, .negated, .established, .established, .established, .established⟩).shipRegistrationValid = .established ∧
    (art116ShippingRegime.expected ⟨.negated, .established, .negated, .established, .established, .established, .negated⟩).shipRegistrationValid = .negated ∧
    (art116ShippingRegime.expected ⟨.negated, .established, .negated, .established, .established, .established, .undetermined⟩).shipRegistrationValid = .undetermined := by
  cases c <;> cases a <;> cases n <;> cases l <;> decide

/-- 第 116 条双输出全称刻画与三态未决传播定理（锁定外国军用船只入境特别许可、普通船舶进出港与船舶登记依法发证全分支）。 -/
theorem art116_full_outcome_universal (f : Art116ShippingFacts) :
    let out := art116ShippingRegime.expected f
    out.portAccessPermitted =
      whenStatus f.isForeignWarship
        (whenStatus f.isEnteringMacao f.hasCentralSpecialPermission .undetermined)
        f.compliesWithMacaoPortLaw ∧
    out.shipRegistrationValid =
      FactStatus.all [f.centralAuthorizedShipRegistry, f.usesMacaoChinaRegistryName,
        f.certificatesIssuedPerMacaoLaw] ∧
    (art116ShippingRegime.expected
      ⟨.undetermined, f.isEnteringMacao, f.hasCentralSpecialPermission, f.compliesWithMacaoPortLaw,
       .established, .established, .undetermined⟩) =
      ⟨.undetermined, .undetermined⟩ := by
  refine ⟨rfl, rfl, rfl⟩

/-- 第 117 条：民用航空管理制度须经中央人民政府具体授权。 -/
@[legal_model] structure Art117AviationFacts where
  hasSpecificCentralAuthorization : FactStatus
  formulatedByMacaoSarGov : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art117CivilAviationValid : LegalModel (Art117AviationFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 117) "1" "澳门特别行政区政府经中央人民政府具体授权可自行制定民用航空的各项管理制度。")
    "特区政府自行制定民用航空管理制度以取得中央人民政府“具体授权”为前置要件。"
    "区别于第116条第1款一般航运政策的直接自行制定权。"
    (fun f => FactStatus.and f.hasSpecificCentralAuthorization f.formulatedByMacaoSarGov)

theorem art117_aviation_requires_specific_central_authorization (f : Art117AviationFacts) (g : FactStatus) :
    art117CivilAviationValid.expected f =
      FactStatus.and f.hasSpecificCentralAuthorization f.formulatedByMacaoSarGov ∧
    art117CivilAviationValid.expected ⟨.negated, g⟩ = .negated ∧
    art117CivilAviationValid.expected ⟨.established, g⟩ = g ∧
    art117CivilAviationValid.expected ⟨.undetermined, .established⟩ = .undetermined := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · cases g <;> decide
  · cases g <;> decide

/-- 第 118 条：根据本地整体利益自行制定旅游娱乐业政策。 -/
@[legal_model] structure Art118TourismFacts where
  basedOnLocalOverallInterest : FactStatus
  formulatedIndependentlyByMacaoSar : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art118TourismPolicyValid : LegalModel (Art118TourismFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 118) "1" "澳门特别行政区根据本地整体利益自行制定旅游娱乐业的政策。")
    "澳门特区旅游娱乐业政策由澳门特区自行制定，并以本地整体利益为依据。"
    "涵括博彩与旅游娱乐监管政策制定权。"
    (fun f => FactStatus.and f.basedOnLocalOverallInterest f.formulatedIndependentlyByMacaoSar)

theorem art118_tourism_policy_iff (i f : FactStatus) :
    (art118TourismPolicyValid.expected ⟨i, f⟩ = .established ↔
      i = .established ∧ f = .established) ∧
    (art118TourismPolicyValid.expected ⟨i, f⟩ = .negated ↔
      i = .negated ∨ f = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff i f, and_eq_negated_iff i f⟩

/-- 第 119 条：特区政府依法实行环境保护。 -/
@[legal_model] structure Art119EnvFacts where
  implementedByMacaoSarGov : FactStatus
  inAccordanceWithLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art119EnvProtectionCompliant : LegalModel (Art119EnvFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 119) "1" "澳门特别行政区政府依法实行环境保护。")
    "特区政府负有依法实行环境保护的宪制职责。"
    "具体环保标准由澳门本地法律规定。"
    (fun f => FactStatus.and f.implementedByMacaoSarGov f.inAccordanceWithLaw)

theorem art119_env_protection_iff (g l : FactStatus) :
    (art119EnvProtectionCompliant.expected ⟨g, l⟩ = .established ↔
      g = .established ∧ l = .established) ∧
    (art119EnvProtectionCompliant.expected ⟨g, l⟩ = .negated ↔
      g = .negated ∨ l = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff g l, and_eq_negated_iff g l⟩

/-! ## 第 120 条：1999-12-19 土地契约精确公历分界 -/

/-- 第 120 条土地契约保护与新批续批核定事实。 -/
@[legal_model] structure Art120LandLeaseFacts where
  grantedOrDecidedBeforeHandover : FactStatus
  isLawfulLease : FactStatus
  expiryDate : Ymd
  followsMacaoSarLandLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 120 条：成立前已批出或决定且年期超过 `1999-12-19`（严格晚于 `1999-12-19`，即自 `1999-12-20` 起）的合法土地契约依法承认和保护；
成立后新批或续批土地按澳门特区土地法律及政策处理。无效日期保持 `.undetermined`。 -/
@[legal_model] def art120LandLeaseProtected : LegalModel (Art120LandLeaseFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 120) "1" "澳门特别行政区依法承认和保护澳门特别行政区成立前已批出或决定的年期超过一九九九年十二月十九日的合法土地契约和与土地契约有关的一切权利。")
    "以精确公历日1999-12-19为界：成立前合法批出或决定且到期日严格晚于1999-12-19（即≥1999-12-20）的土地契约依法承认保护；成立后新批或续批按特区土地法律及政策处理。"
    "到期日恰为1999-12-19的契约在特区成立前已届满，不落入“超过一九九九年十二月十九日”的跨期保护分支。"
    (fun f =>
      if !f.expiryDate.valid then .undetermined
      else
        whenStatus f.grantedOrDecidedBeforeHandover
          (FactStatus.and f.isLawfulLease (FactStatus.ofBool (macaoPreHandoverCutoff.lt f.expiryDate)))
          f.followsMacaoSarLandLaw)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 120) "2" "澳门特别行政区成立后新批或续批土地，按照澳门特别行政区有关的土地法律及政策处理。")
        "第120条第2款规定成立后新批或续批土地适用特区土地法律政策。"
    ])

theorem art120_exact_1999_12_19_cutoff_boundary (f : Art120LandLeaseFacts) :
    (f.expiryDate.valid = false → art120LandLeaseProtected.expected f = .undetermined) ∧
    (f.expiryDate.valid = true →
      art120LandLeaseProtected.expected f =
        whenStatus f.grantedOrDecidedBeforeHandover
          (FactStatus.and f.isLawfulLease (FactStatus.ofBool (macaoPreHandoverCutoff.lt f.expiryDate)))
          f.followsMacaoSarLandLaw) ∧
    art120LandLeaseProtected.expected ⟨.established, .established, ⟨1999, 12, 19⟩, .negated⟩ = .negated ∧
    art120LandLeaseProtected.expected ⟨.established, .established, ⟨1999, 12, 20⟩, .negated⟩ = .established ∧
    art120LandLeaseProtected.expected ⟨.negated, .negated, ⟨2030, 1, 1⟩, .established⟩ = .established := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · intro h; simp [art120LandLeaseProtected, LegalModel.literal, h]
  · intro h; simp [art120LandLeaseProtected, LegalModel.literal, h]

end CnLaw.Semantics.Constitutional.MacaoBasicLaw.Economy
