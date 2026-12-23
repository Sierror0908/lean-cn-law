import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国企业破产法》第一章总则与第二章申请和受理（未覆盖条款，16条）

- 官方法源：《中华人民共和国企业破产法》（2006年8月27日第十届全国人民代表大会常务委员会第二十三次会议通过，
  2007年6月1日起施行；全国目录编号 `cn_03_020`，固定镜像 `lexifina/china-law@8cfb75cfc5/法律/企业破产法`）。
- 覆盖范围：第一章总则（第1、3、4、5、6条）与第二章申请和受理（第8、9、13、14、15、16、17、18、19、20、21条），
  严格跳过主分支已覆盖的第2、7、10、11、12条，共 16 条。
- 共用工具：提供本专题各模块共用的三值 `FactStatus` 逻辑展开引理与 `CnLaw.Kernel.TimePeriod` 精确公历辅助函数。
- 建模原则：
  1. 全部外部事实均采用三值 `FactStatus`（`.established` / `.negated` / `.undetermined`），绝不将未查明事实折叠为否定；
  2. 每条实质规则均给出覆盖全部输入与全部输出分量的全称 `= .established ↔ ...` 与 `= .negated ↔ ...`（或全状态）定理；
  3. 第14条（25日）、第18条（2个月与30日）均委托 `CnLaw.Kernel.TimePeriod.computePeriodEnd` 执行精确公历运算。
-/

namespace CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.GeneralAndAcceptance

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod

/-! ## 共用三值逻辑与精确公历辅助定义 -/

/-- 三值事实强克林合取否定的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实强克林合取否定的纯逻辑展开引理"]
theorem factAnd_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-- 三值事实强克林析取成立的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实强克林析取成立的纯逻辑展开引理"]
theorem factOr_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 三值事实强克林析取否定的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实强克林析取否定的纯逻辑展开引理"]
theorem factOr_eq_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-- 三值事实强克林否定成立的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实强克林否定成立的纯逻辑展开引理"]
theorem factNot_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 三值事实强克林否定为否的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实强克林否定为否的纯逻辑展开引理"]
theorem factNot_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

/-- 三值事实列表合取成立的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实列表合取成立的纯逻辑展开引理"]
theorem factAll_eq_established_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .established ↔ ∀ x ∈ xs, x = .established
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, FactStatus.and_eq_established_iff, List.mem_cons,
      forall_eq_or_imp]
    rw [factAll_eq_established_iff xs]

/-- 三值事实列表合取否定的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实列表合取否定的纯逻辑展开引理"]
theorem factAll_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, factAnd_eq_negated_iff, List.mem_cons, exists_eq_or_imp]
    rw [factAll_eq_negated_iff xs]

/-- 三值常量成立自反简化引理。 -/
@[legal_auxiliary "三值常量成立自反简化引理"]
theorem factEst_eq_est : (FactStatus.established = .established) ↔ True := by decide

/-- 三值常量成立不等否定简化引理。 -/
@[legal_auxiliary "三值常量成立不等否定简化引理"]
theorem factEst_eq_neg : (FactStatus.established = .negated) ↔ False := by decide

/-- 三值常量否定不等成立简化引理。 -/
@[legal_auxiliary "三值常量否定不等成立简化引理"]
theorem factNeg_eq_est : (FactStatus.negated = .established) ↔ False := by decide

/-- 三值常量否定自反简化引理。 -/
@[legal_auxiliary "三值常量否定自反简化引理"]
theorem factNeg_eq_neg : (FactStatus.negated = .negated) ↔ True := by decide

/-- 三值事实列表强克林析取（空列表返回 `.negated`）。 -/
@[legal_auxiliary "三值事实列表强克林析取函数"]
def factAny : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => x.or (factAny xs)

/-- 三值事实列表析取成立的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实列表析取成立的纯逻辑展开引理"]
theorem factAny_eq_established_iff : ∀ (xs : List FactStatus),
    factAny xs = .established ↔ ∃ x ∈ xs, x = .established
  | [] => by simp [factAny]
  | x :: xs => by
    simp only [factAny, factOr_eq_established_iff, List.mem_cons, exists_eq_or_imp]
    rw [factAny_eq_established_iff xs]

/-- 三值事实列表析取否定的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实列表析取否定的纯逻辑展开引理"]
theorem factAny_eq_negated_iff : ∀ (xs : List FactStatus),
    factAny xs = .negated ↔ ∀ x ∈ xs, x = .negated
  | [] => by simp [factAny]
  | x :: xs => by
    simp only [factAny, factOr_eq_negated_iff, List.mem_cons, forall_eq_or_imp]
    rw [factAny_eq_negated_iff xs]

/-- 纯自然日工作日历基线（不触发节假日顺延，用于精确公历到期日对照）。 -/
@[legal_auxiliary "无节假日纯公历到期日核验日历基线"]
def calendarOnlySchedule : DaySchedule := fun _ => .workday

/-- 两个公历日期的有效性校验与序数先后比较（`a ≤ b`）。 -/
@[legal_auxiliary "公历日期有效性校验与序数先后比较"]
def ymdLe? (a b : Ymd) : Option Bool :=
  if a.valid && b.valid then some (decide (a.toOrdinal ≤ b.toOrdinal)) else none

/-- 两个公历日期的有效性校验与严格先后比较（`a < b`）。 -/
@[legal_auxiliary "公历日期有效性校验与严格序数先后比较"]
def ymdLt? (a b : Ymd) : Option Bool :=
  if a.valid && b.valid then some (decide (a.toOrdinal < b.toOrdinal)) else none

/-- 将可选布尔值转换为三值 `FactStatus`（`none` 保留 `.undetermined`）。 -/
@[legal_auxiliary "可选布尔值转三值 FactStatus（none 保留未决）"]
def optBoolToFact : Option Bool → FactStatus
  | none => .undetermined
  | some true => .established
  | some false => .negated

/-- 按 `Option Nat` 核验计入数量不超过上限（`none` 保留 `.undetermined`）。 -/
@[legal_auxiliary "可选自然数上限三值核验（none 保留未决）"]
def withinMaxOpt (limit : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => if n ≤ limit then .established else .negated

/-- 按精确公历计算自 `startDate` 起经过 `spec`（起算日排除、法定休假日顺延）后 `eventDate` 是否在期内（`eventDate ≤ due` 且 `startDate ≤ eventDate`）。 -/
@[legal_auxiliary "精确公历期间内三值核验（起算日排除+休假日顺延，失败关闭）"]
def withinPeriodExcludeStart (startDate eventDate : Ymd) (spec : PeriodSpec)
    (sched : DaySchedule) : FactStatus :=
  match computePeriodEnd startDate spec .excludeStartDay .rolloverToNextWorkday sched with
  | .determined due =>
    match ymdLe? startDate eventDate, ymdLe? eventDate due with
    | some true, some true => .established
    | some false, _ => .negated
    | _, some false => .negated
    | _, _ => .undetermined
  | .unknown _ => .undetermined

/-- 按精确公历计算 `eventDate` 是否已届满超过自 `startDate` 起经过 `spec` 后的届满日（`due < eventDate`）。 -/
@[legal_auxiliary "精确公历期间届满逾期三值核验（起算日排除+休假日顺延，失败关闭）"]
def afterPeriodExcludeStart (startDate eventDate : Ymd) (spec : PeriodSpec)
    (sched : DaySchedule) : FactStatus :=
  match computePeriodEnd startDate spec .excludeStartDay .rolloverToNextWorkday sched with
  | .determined due => optBoolToFact (ymdLt? due eventDate)
  | .unknown _ => .undetermined

/-! ## 第一章 总则（第1、3、4、5、6条；跳过已覆盖第2条） -/

/-- 第1条明列的四项立法目的。 -/
@[legal_model, legal_non_action] inductive Art1LegislativePurpose where
  | standardizeBankruptcyProcedure
  | fairDebtLiquidation
  | protectCreditorAndDebtorRights
  | maintainSocialistMarketOrder
  deriving DecidableEq, Repr

/-- 第1条立法目的清单模型。 -/
@[legal_model] def art1Purposes : LegalModel (List Art1LegislativePurpose) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 1, "1"⟩,
      "为规范企业破产程序，公平清理债权债务，保护债权人和债务人的合法权益，维护社会主义市场经济秩序，制定本法。"⟩)
    "企业破产法确立规范破产程序、公平清理债权债务、保护债权人与债务人合法权益及维护社会主义市场经济秩序四项立法目的。"
    "四项目标构成解释与适用本法各章程序及实体规则的法定规范指引。"
    [.standardizeBankruptcyProcedure, .fairDebtLiquidation,
     .protectCreditorAndDebtorRights, .maintainSocialistMarketOrder]

/-- 第1条立法目的原文词项映射。 -/
@[legal_model] def art1PurposesMapping : LegalModel.EnumerationMapping art1Purposes :=
  art1Purposes.mapAtoms [
    ("规范企业破产程序", .standardizeBankruptcyProcedure),
    ("公平清理债权债务", .fairDebtLiquidation),
    ("保护债权人和债务人的合法权益", .protectCreditorAndDebtorRights),
    ("维护社会主义市场经济秩序", .maintainSocialistMarketOrder)
  ]

/-- 第1条合目的性审查事实输入。 -/
@[legal_model] structure Art1Facts where
  standardizesProcedure : FactStatus
  ensuresFairLiquidation : FactStatus
  protectsCreditorAndDebtorRights : FactStatus
  maintainsMarketOrder : FactStatus

/-- 第1条立法目的全项符合性模型。 -/
@[legal_model] def art1Model : LegalModel (Art1Facts → FactStatus) :=
  LegalModel.literal
    art1Purposes.reading.source
    "破产程序及处分措施完全契合第1条四项立法目的，须同时满足程序规范、公平清理、双方合法权益保护与市场经济秩序维护。"
    "仅衡量与第1条立法目的之符合度，不替代具体程序要件核验。"
    (fun f => FactStatus.all [
      f.standardizesProcedure,
      f.ensuresFairLiquidation,
      f.protectsCreditorAndDebtorRights,
      f.maintainsMarketOrder
    ])
    (externalFacts := ["案件措施是否符合程序规范、公平清理、双方权益保护与市场秩序四项目标。"])

/-- 第1条全称成立与否定充要条件定理。 -/
theorem art1_legislative_purpose_iff (f : Art1Facts) :
    (art1Model.expected f = .established ↔
      f.standardizesProcedure = .established ∧
      f.ensuresFairLiquidation = .established ∧
      f.protectsCreditorAndDebtorRights = .established ∧
      f.maintainsMarketOrder = .established) ∧
    (art1Model.expected f = .negated ↔
      f.standardizesProcedure = .negated ∨
      f.ensuresFairLiquidation = .negated ∨
      f.protectsCreditorAndDebtorRights = .negated ∨
      f.maintainsMarketOrder = .negated) := by
  simp only [art1Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第3条地域管辖事实输入。 -/
@[legal_model] structure Art3Facts where
  isBankruptcyCase : FactStatus
  courtAtDebtorDomicile : FactStatus

/-- 第3条：破产案件由债务人住所地人民法院管辖。 -/
@[legal_model] def art3Model : LegalModel (Art3Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 3, "1"⟩, "破产案件由债务人住所地人民法院管辖。"⟩)
    "破产案件专属由债务人住所地人民法院地域管辖。"
    "仅核验地域管辖连接点，级别管辖另依最高人民法院相关规定认定。"
    (fun f => f.isBankruptcyCase.and f.courtAtDebtorDomicile)
    (externalFacts := ["案件是否属于破产案件、受诉法院是否为债务人住所地人民法院。"])

/-- 第3条全称管辖成立与否定充要定理。 -/
theorem art3_territorial_jurisdiction_iff (f : Art3Facts) :
    (art3Model.expected f = .established ↔
      f.isBankruptcyCase = .established ∧ f.courtAtDebtorDomicile = .established) ∧
    (art3Model.expected f = .negated ↔
      f.isBankruptcyCase = .negated ∨ f.courtAtDebtorDomicile = .negated) := by
  simp [art3Model, LegalModel.literal, FactStatus.and_eq_established_iff, factAnd_eq_negated_iff]

/-- 第4条程序准用事实输入。 -/
@[legal_model] structure Art4Facts where
  isBankruptcyTrialProcedure : FactStatus
  bankruptcyLawHasProvision : FactStatus
  civilProcedureLawHasProvision : FactStatus

/-- 第4条程序准用结果：本法优先适用与民事诉讼法补充适用双轨输出。 -/
@[legal_model] structure Art4Result where
  applyBankruptcyLawDirectly : FactStatus
  applyCivilProcedureLawSupplement : FactStatus
  deriving DecidableEq, Repr

/-- 第4条：破产案件审理程序，本法没有规定的，适用民事诉讼法的有关规定。 -/
@[legal_model] def art4Model : LegalModel (Art4Facts → Art4Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 4, "1"⟩, "破产案件审理程序，本法没有规定的，适用民事诉讼法的有关规定。"⟩)
    "破产案件审理程序优先适用本法明文规定；仅在本法没有规定且民事诉讼法有相关规定时，补充适用民事诉讼法。"
    "本法有规定与本法无规定构成互斥优先顺位，保留未查明事实为未决。"
    (fun f =>
      { applyBankruptcyLawDirectly :=
          f.isBankruptcyTrialProcedure.and f.bankruptcyLawHasProvision
        applyCivilProcedureLawSupplement :=
          f.isBankruptcyTrialProcedure.and
            (f.bankruptcyLawHasProvision.not.and f.civilProcedureLawHasProvision) })
    (externalFacts := ["是否属于破产案件审理程序、本法是否有规定、民事诉讼法是否有相关规定。"])

/-- 第4条双轨全称成立与否定充要定理。 -/
theorem art4_civil_procedure_supplement_iff (f : Art4Facts) :
    ((art4Model.expected f).applyBankruptcyLawDirectly = .established ↔
      f.isBankruptcyTrialProcedure = .established ∧
      f.bankruptcyLawHasProvision = .established) ∧
    ((art4Model.expected f).applyBankruptcyLawDirectly = .negated ↔
      f.isBankruptcyTrialProcedure = .negated ∨
      f.bankruptcyLawHasProvision = .negated) ∧
    ((art4Model.expected f).applyCivilProcedureLawSupplement = .established ↔
      f.isBankruptcyTrialProcedure = .established ∧
      f.bankruptcyLawHasProvision = .negated ∧
      f.civilProcedureLawHasProvision = .established) ∧
    ((art4Model.expected f).applyCivilProcedureLawSupplement = .negated ↔
      f.isBankruptcyTrialProcedure = .negated ∨
      f.bankruptcyLawHasProvision = .established ∨
      f.civilProcedureLawHasProvision = .negated) := by
  simp only [art4Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第5条跨境破产事实输入。 -/
@[legal_model] structure Art5Facts where
  startedUnderThisLaw : FactStatus
  debtorHasForeignProperty : FactStatus
  effectiveForeignBankruptcyRuling : FactStatus
  involvesPropertyInPRC : FactStatus
  recognitionRequested : FactStatus
  hasInternationalTreaty : FactStatus
  hasReciprocity : FactStatus
  violatesPRCBasicPrinciples : FactStatus
  harmsSovereigntySecurityPublicInterest : FactStatus
  harmsPRCCreditorsLegitimateRights : FactStatus

/-- 第5条跨境破产双轨输出：向外域外效力与向内承认执行裁定。 -/
@[legal_model] structure Art5Result where
  outboundEffectOnForeignProperty : FactStatus
  inboundRecognizeAndEnforce : FactStatus
  deriving DecidableEq, Repr

/-- 第5条：破产程序域外效力及外国破产裁判的承认与执行。 -/
@[legal_model] def art5Model : LegalModel (Art5Facts → Art5Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 5, "2"⟩,
      "对外国法院作出的发生法律效力的破产案件的判决、裁定，涉及债务人在中华人民共和国领域内的财产，申请或者请求人民法院承认和执行的，人民法院依照中华人民共和国缔结或者参加的国际条约，或者按照互惠原则进行审查，认为不违反中华人民共和国法律的基本原则，不损害国家主权、安全和社会公共利益，不损害中华人民共和国领域内债权人的合法权益的，裁定承认和执行。"⟩)
    "依本法开始的破产程序及于债务人在我国领域外财产；外国生效破产裁判涉及我国境内财产的，须经申请或请求、具备条约或互惠基础且不触及三项公共秩序与境内债权人保护底线，方可裁定承认和执行。"
    "三项消极审查底线任一成立即排除承认和执行；条约与互惠择一满足。"
    (fun f =>
      { outboundEffectOnForeignProperty :=
          f.startedUnderThisLaw.and f.debtorHasForeignProperty
        inboundRecognizeAndEnforce :=
          FactStatus.all [
            f.effectiveForeignBankruptcyRuling,
            f.involvesPropertyInPRC,
            f.recognitionRequested,
            f.hasInternationalTreaty.or f.hasReciprocity,
            f.violatesPRCBasicPrinciples.not,
            f.harmsSovereigntySecurityPublicInterest.not,
            f.harmsPRCCreditorsLegitimateRights.not
          ] })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 5, "1"⟩, "依照本法开始的破产程序，对债务人在中华人民共和国领域外的财产发生效力。"⟩)
        "第5条第1款对外域外效力"
    ])
    (externalFacts := ["破产程序是否依本法启动、是否涉及境外/境内财产、是否提出承认执行请求、条约/互惠及三项公共秩序与境内债权人利益底线核验。"])

/-- 第5条跨境破产全称双轨成立与否定充要定理。 -/
theorem art5_cross_border_insolvency_iff (f : Art5Facts) :
    ((art5Model.expected f).outboundEffectOnForeignProperty = .established ↔
      f.startedUnderThisLaw = .established ∧ f.debtorHasForeignProperty = .established) ∧
    ((art5Model.expected f).outboundEffectOnForeignProperty = .negated ↔
      f.startedUnderThisLaw = .negated ∨ f.debtorHasForeignProperty = .negated) ∧
    ((art5Model.expected f).inboundRecognizeAndEnforce = .established ↔
      f.effectiveForeignBankruptcyRuling = .established ∧
      f.involvesPropertyInPRC = .established ∧
      f.recognitionRequested = .established ∧
      (f.hasInternationalTreaty = .established ∨ f.hasReciprocity = .established) ∧
      f.violatesPRCBasicPrinciples = .negated ∧
      f.harmsSovereigntySecurityPublicInterest = .negated ∧
      f.harmsPRCCreditorsLegitimateRights = .negated) ∧
    ((art5Model.expected f).inboundRecognizeAndEnforce = .negated ↔
      f.effectiveForeignBankruptcyRuling = .negated ∨
      f.involvesPropertyInPRC = .negated ∨
      f.recognitionRequested = .negated ∨
      (f.hasInternationalTreaty = .negated ∧ f.hasReciprocity = .negated) ∨
      f.violatesPRCBasicPrinciples = .established ∨
      f.harmsSovereigntySecurityPublicInterest = .established ∨
      f.harmsPRCCreditorsLegitimateRights = .established) := by
  simp only [art5Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, factEst_eq_neg,
    and_true, or_false, and_self]

/-- 第6条审判保障与追责事实输入。 -/
@[legal_model] structure Art6Facts where
  isBankruptcyCaseTrial : FactStatus
  enterpriseManagersAtFault : FactStatus

/-- 第6条双轨司法职责输出：保障职工合法权益与依法追究经营管理人员法律责任。 -/
@[legal_model] structure Art6Result where
  dutyProtectEmployeeRights : FactStatus
  dutyPursueManagerLiability : FactStatus
  deriving DecidableEq, Repr

/-- 第6条：审理破产案件应当依法保障职工合法权益并依法追究经营管理人员法律责任。 -/
@[legal_model] def art6Model : LegalModel (Art6Facts → Art6Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 6, "1"⟩,
      "人民法院审理破产案件，应当依法保障企业职工的合法权益，依法追究破产企业经营管理人员的法律责任。"⟩)
    "审理破产案件必然触发依法保障企业职工合法权益义务；经营管理人员存在法定违法失职情形时触发依法追责义务。"
    "追责责任的实体构成另依第十一章法律责任具体条文判定。"
    (fun f =>
      { dutyProtectEmployeeRights := f.isBankruptcyCaseTrial
        dutyPursueManagerLiability := f.isBankruptcyCaseTrial.and f.enterpriseManagersAtFault })
    (externalFacts := ["是否处于破产案件审理中、破产企业经营管理人员是否存在依法应追责情形。"])

/-- 第6条全称双轨成立与否定充要定理。 -/
theorem art6_employee_and_manager_duties_iff (f : Art6Facts) :
    ((art6Model.expected f).dutyProtectEmployeeRights = .established ↔
      f.isBankruptcyCaseTrial = .established) ∧
    ((art6Model.expected f).dutyProtectEmployeeRights = .negated ↔
      f.isBankruptcyCaseTrial = .negated) ∧
    ((art6Model.expected f).dutyPursueManagerLiability = .established ↔
      f.isBankruptcyCaseTrial = .established ∧ f.enterpriseManagersAtFault = .established) ∧
    ((art6Model.expected f).dutyPursueManagerLiability = .negated ↔
      f.isBankruptcyCaseTrial = .negated ∨ f.enterpriseManagersAtFault = .negated) := by
  simp [art6Model, LegalModel.literal, FactStatus.and_eq_established_iff, factAnd_eq_negated_iff]

/-! ## 第二章 申请和受理（第8、9、13—21条；跳过已覆盖第7、10、11、12条） -/

/-- 第8条第2款明列的破产申请书四项必备载明事项。 -/
@[legal_model, legal_non_action] inductive Art8PetitionItem where
  | basicInfoOfParties
  | purposeOfApplication
  | factsAndReasons
  | otherCourtRequiredMatters
  deriving DecidableEq, Repr

/-- 第8条第2款申请书必备事项清单。 -/
@[legal_model] def art8PetitionItems : LegalModel (List Art8PetitionItem) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 8, "2"⟩,
      "破产申请书应当载明下列事项：\n\n（一）申请人、被申请人的基本情况；\n\n（二）申请目的；\n\n（三）申请的事实和理由；\n\n（四）人民法院认为应当载明的其他事项。"⟩)
    "破产申请书必须载明当事方基本情况、申请目的、事实与理由及法院要求的其他事项。"
    "全部破产申请人均须提交完备申请书及有关证据。"
    [.basicInfoOfParties, .purposeOfApplication, .factsAndReasons, .otherCourtRequiredMatters]

/-- 第8条第2款申请书必备事项原文词项映射。 -/
@[legal_model] def art8PetitionItemsMapping : LegalModel.EnumerationMapping art8PetitionItems :=
  art8PetitionItems.mapAtoms [
    ("申请人、被申请人的基本情况", .basicInfoOfParties),
    ("申请目的", .purposeOfApplication),
    ("申请的事实和理由", .factsAndReasons),
    ("人民法院认为应当载明的其他事项", .otherCourtRequiredMatters)
  ]

/-- 第8条申请材料完备性事实输入。 -/
@[legal_model] structure Art8Facts where
  submittedPetitionAndEvidence : FactStatus
  hasBasicInfo : FactStatus
  hasPurpose : FactStatus
  hasFactsAndReasons : FactStatus
  hasOtherCourtItems : FactStatus
  applicantIsDebtor : FactStatus
  hasPropertyStatusExplanation : FactStatus
  hasDebtRoster : FactStatus
  hasClaimRoster : FactStatus
  hasFinancialReports : FactStatus
  hasEmployeeResettlementPlan : FactStatus
  hasWageAndSocialInsuranceRecords : FactStatus

/-- 第8条双轨输出：一般申请材料完备性、债务人申请专项材料与整体完备性。 -/
@[legal_model] structure Art8Result where
  generalMaterialsComplete : FactStatus
  debtorAdditionalMaterialsComplete : FactStatus
  overallFilingComplete : FactStatus
  deriving DecidableEq, Repr

/-- 第8条：提出破产申请的一般材料与债务人申请的六项附加材料要求。 -/
@[legal_model] def art8Model : LegalModel (Art8Facts → Art8Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 8, "1"⟩, "向人民法院提出破产申请，应当提交破产申请书和有关证据。"⟩)
    "提出破产申请须提交载明四项必备内容的申请书及有关证据；债务人自行申请的，还须提交财产状况说明、债务清册、债权清册、财务会计报告、职工安置预案及工资社保缴纳情况六项专项材料。"
    "非债务人（如债权人）申请时不要求提交第3款债务人专项材料；申请人身份未查明时整体完备性保留未决。"
    (fun f =>
      let general := FactStatus.all [
        f.submittedPetitionAndEvidence,
        f.hasBasicInfo,
        f.hasPurpose,
        f.hasFactsAndReasons,
        f.hasOtherCourtItems
      ]
      let debtorExtras := FactStatus.all [
        f.hasPropertyStatusExplanation,
        f.hasDebtRoster,
        f.hasClaimRoster,
        f.hasFinancialReports,
        f.hasEmployeeResettlementPlan,
        f.hasWageAndSocialInsuranceRecords
      ]
      let debtorRequirementMet := f.applicantIsDebtor.not.or debtorExtras
      { generalMaterialsComplete := general
        debtorAdditionalMaterialsComplete := debtorExtras
        overallFilingComplete := general.and debtorRequirementMet })
    (supporting := [
      .related art8PetitionItems.reading.source "第8条第2款申请书四项必备事项",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 8, "3"⟩,
        "债务人提出申请的，还应当向人民法院提交财产状况说明、债务清册、债权清册、有关财务会计报告、职工安置预案以及职工工资的支付和社会保险费用的缴纳情况。"⟩)
        "第8条第3款债务人申请附加提交材料"
    ])
    (externalFacts := ["申请书与证据提交情况、四项载明要素、是否债务人申请及六项附加材料提交情况。"])

/-- 第8条全称三轨成立与否定充要定理。 -/
theorem art8_petition_materials_iff (f : Art8Facts) :
    ((art8Model.expected f).generalMaterialsComplete = .established ↔
      f.submittedPetitionAndEvidence = .established ∧
      f.hasBasicInfo = .established ∧
      f.hasPurpose = .established ∧
      f.hasFactsAndReasons = .established ∧
      f.hasOtherCourtItems = .established) ∧
    ((art8Model.expected f).generalMaterialsComplete = .negated ↔
      f.submittedPetitionAndEvidence = .negated ∨
      f.hasBasicInfo = .negated ∨
      f.hasPurpose = .negated ∨
      f.hasFactsAndReasons = .negated ∨
      f.hasOtherCourtItems = .negated) ∧
    ((art8Model.expected f).debtorAdditionalMaterialsComplete = .established ↔
      f.hasPropertyStatusExplanation = .established ∧
      f.hasDebtRoster = .established ∧
      f.hasClaimRoster = .established ∧
      f.hasFinancialReports = .established ∧
      f.hasEmployeeResettlementPlan = .established ∧
      f.hasWageAndSocialInsuranceRecords = .established) ∧
    ((art8Model.expected f).debtorAdditionalMaterialsComplete = .negated ↔
      f.hasPropertyStatusExplanation = .negated ∨
      f.hasDebtRoster = .negated ∨
      f.hasClaimRoster = .negated ∨
      f.hasFinancialReports = .negated ∨
      f.hasEmployeeResettlementPlan = .negated ∨
      f.hasWageAndSocialInsuranceRecords = .negated) ∧
    ((art8Model.expected f).overallFilingComplete = .established ↔
      (art8Model.expected f).generalMaterialsComplete = .established ∧
      (f.applicantIsDebtor = .negated ∨
        (art8Model.expected f).debtorAdditionalMaterialsComplete = .established)) ∧
    ((art8Model.expected f).overallFilingComplete = .negated ↔
      (art8Model.expected f).generalMaterialsComplete = .negated ∨
      (f.applicantIsDebtor = .established ∧
        (art8Model.expected f).debtorAdditionalMaterialsComplete = .negated)) := by
  simp only [art8Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, factEst_eq_neg,
    and_true, or_false, and_self]

/-- 第9条撤回破产申请事实输入。 -/
@[legal_model] structure Art9Facts where
  petitionFiledByApplicant : FactStatus
  courtAcceptedPetition : FactStatus

/-- 第9条：人民法院受理破产申请前，申请人可以请求撤回申请。 -/
@[legal_model] def art9Model : LegalModel (Art9Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 9, "1"⟩, "人民法院受理破产申请前，申请人可以请求撤回申请。"⟩)
    "仅在已提出破产申请且人民法院尚未裁定受理前，申请人享有请求撤回申请之权利；一旦裁定受理，不得再依本条请求撤回。"
    "是否准许撤回由人民法院依法审查，本模型刻画请求权之时间窗口界限。"
    (fun f => f.petitionFiledByApplicant.and f.courtAcceptedPetition.not)
    (externalFacts := ["申请人是否已提出申请、人民法院是否已经受理破产申请。"])

/-- 第9条撤回申请权全称成立与否定充要定理。 -/
theorem art9_withdraw_petition_iff (f : Art9Facts) :
    (art9Model.expected f = .established ↔
      f.petitionFiledByApplicant = .established ∧ f.courtAcceptedPetition = .negated) ∧
    (art9Model.expected f = .negated ↔
      f.petitionFiledByApplicant = .negated ∨ f.courtAcceptedPetition = .established) := by
  simp [art9Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff]

/-- 第13条同时指定管理人事实输入。 -/
@[legal_model] structure Art13Facts where
  courtRuledToAccept : FactStatus
  administratorAppointedSimultaneously : FactStatus

/-- 第13条双轨输出：指定管理人法定义务触发、程序是否符合同时指定要求。 -/
@[legal_model] structure Art13Result where
  dutyToAppointAdministrator : FactStatus
  simultaneousAppointmentCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第13条：人民法院裁定受理破产申请的，应当同时指定管理人。 -/
@[legal_model] def art13Model : LegalModel (Art13Facts → Art13Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 13, "1"⟩, "人民法院裁定受理破产申请的，应当同时指定管理人。"⟩)
    "法院裁定受理破产申请时必然同时产生指定管理人的法定义务，且必须与受理裁定同时完成方为合规。"
    "仅核验同时指定要求，管理人资格条件见第24条。"
    (fun f =>
      { dutyToAppointAdministrator := f.courtRuledToAccept
        simultaneousAppointmentCompliant :=
          f.courtRuledToAccept.and f.administratorAppointedSimultaneously })
    (externalFacts := ["法院是否裁定受理破产申请、是否同时指定了管理人。"])

/-- 第13条全称双轨成立与否定充要定理。 -/
theorem art13_appoint_administrator_iff (f : Art13Facts) :
    ((art13Model.expected f).dutyToAppointAdministrator = .established ↔
      f.courtRuledToAccept = .established) ∧
    ((art13Model.expected f).dutyToAppointAdministrator = .negated ↔
      f.courtRuledToAccept = .negated) ∧
    ((art13Model.expected f).simultaneousAppointmentCompliant = .established ↔
      f.courtRuledToAccept = .established ∧
      f.administratorAppointedSimultaneously = .established) ∧
    ((art13Model.expected f).simultaneousAppointmentCompliant = .negated ↔
      f.courtRuledToAccept = .negated ∨
      f.administratorAppointedSimultaneously = .negated) := by
  simp [art13Model, LegalModel.literal, FactStatus.and_eq_established_iff, factAnd_eq_negated_iff]

/-- 第14条第2款明列的受理通知与公告七项必备载明事项。 -/
@[legal_model, legal_non_action] inductive Art14NoticeItem where
  | partyNames
  | acceptanceTime
  | claimFilingDetails
  | administratorInfo
  | debtorObligorsPayDeliverNotice
  | firstMeetingTimeAndPlace
  | otherCourtRequiredMatters
  deriving DecidableEq, Repr

/-- 第14条第2款通知和公告七项必备事项清单。 -/
@[legal_model] def art14NoticeItems : LegalModel (List Art14NoticeItem) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 14, "2"⟩,
      "通知和公告应当载明下列事项：\n\n（一）申请人、被申请人的名称或者姓名；\n\n（二）人民法院受理破产申请的时间；\n\n（三）申报债权的期限、地点和注意事项；\n\n（四）管理人的名称或者姓名及其处理事务的地址；\n\n（五）债务人的债务人或者财产持有人应当向管理人清偿债务或者交付财产的要求；\n\n（六）第一次债权人会议召开的时间和地点；\n\n（七）人民法院认为应当通知和公告的其他事项。"⟩)
    "受理破产申请的通知和公告必须完整载明七项法定事项。"
    "全部七项均须载明方构成内容完备。"
    [.partyNames, .acceptanceTime, .claimFilingDetails, .administratorInfo,
     .debtorObligorsPayDeliverNotice, .firstMeetingTimeAndPlace, .otherCourtRequiredMatters]

/-- 第14条第2款通知和公告事项原文词项映射。 -/
@[legal_model] def art14NoticeItemsMapping : LegalModel.EnumerationMapping art14NoticeItems :=
  art14NoticeItems.mapAtoms [
    ("申请人、被申请人的名称或者姓名", .partyNames),
    ("人民法院受理破产申请的时间", .acceptanceTime),
    ("申报债权的期限、地点和注意事项", .claimFilingDetails),
    ("管理人的名称或者姓名及其处理事务的地址", .administratorInfo),
    ("债务人的债务人或者财产持有人应当向管理人清偿债务或者交付财产的要求", .debtorObligorsPayDeliverNotice),
    ("第一次债权人会议召开的时间和地点", .firstMeetingTimeAndPlace),
    ("人民法院认为应当通知和公告的其他事项", .otherCourtRequiredMatters)
  ]

/-- 第14条受理后二十五日内通知已知债权人并公告事实输入。 -/
@[legal_model] structure Art14Facts where
  acceptanceRulingDate : Ymd
  noticeAndAnnouncementDate : Ymd
  schedule : DaySchedule
  notifiedKnownCreditors : FactStatus
  publishedAnnouncement : FactStatus
  hasPartyNames : FactStatus
  hasAcceptanceTime : FactStatus
  hasClaimFilingDetails : FactStatus
  hasAdministratorInfo : FactStatus
  hasObligorPaymentNotice : FactStatus
  hasFirstMeetingDetails : FactStatus
  hasOtherCourtItems : FactStatus

/-- 第14条输出：二十五日精确届满日、按期通知公告、七项内容完备与整体合规。 -/
@[legal_model] structure Art14Result where
  deadlineDate : TimeOutcome Ymd
  withinTwentyFiveDays : FactStatus
  contentsComplete : FactStatus
  fullyCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第14条：自裁定受理破产申请之日起二十五日内通知已知债权人并公告，载明七项内容。 -/
@[legal_model] def art14Model : LegalModel (Art14Facts → Art14Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 14, "1"⟩, "人民法院应当自裁定受理破产申请之日起二十五日内通知已知债权人，并予以公告。"⟩)
    "法院须自裁定受理之日起精确二十五日内同时通知已知债权人并公告，且载明第2款规定的七项全部事项。"
    "二十五日委托 `TimePeriod.computePeriodEnd` 按排除起算日与法定休假日顺延规则精确计算。"
    (fun f =>
      let due := computePeriodEnd f.acceptanceRulingDate (.days 25)
        .excludeStartDay .rolloverToNextWorkday f.schedule
      let timely := withinPeriodExcludeStart f.acceptanceRulingDate
        f.noticeAndAnnouncementDate (.days 25) f.schedule
      let contents := FactStatus.all [
        f.hasPartyNames, f.hasAcceptanceTime, f.hasClaimFilingDetails,
        f.hasAdministratorInfo, f.hasObligorPaymentNotice,
        f.hasFirstMeetingDetails, f.hasOtherCourtItems
      ]
      { deadlineDate := due
        withinTwentyFiveDays := timely
        contentsComplete := contents
        fullyCompliant := FactStatus.all [
          timely, f.notifiedKnownCreditors, f.publishedAnnouncement, contents
        ] })
    (supporting := [.related art14NoticeItems.reading.source "第14条第2款通知与公告七项必备内容"])
    (externalFacts := ["裁定受理日、通知公告完成日、法定休假日历、通知与公告实施及七项内容载明情况。"])

/-- 第14条全称四轨定理。 -/
theorem art14_notice_and_announcement_iff (f : Art14Facts) :
    (art14Model.expected f).deadlineDate =
      computePeriodEnd f.acceptanceRulingDate (.days 25)
        .excludeStartDay .rolloverToNextWorkday f.schedule ∧
    (art14Model.expected f).withinTwentyFiveDays =
      withinPeriodExcludeStart f.acceptanceRulingDate f.noticeAndAnnouncementDate (.days 25) f.schedule ∧
    ((art14Model.expected f).contentsComplete = .established ↔
      f.hasPartyNames = .established ∧ f.hasAcceptanceTime = .established ∧
      f.hasClaimFilingDetails = .established ∧ f.hasAdministratorInfo = .established ∧
      f.hasObligorPaymentNotice = .established ∧ f.hasFirstMeetingDetails = .established ∧
      f.hasOtherCourtItems = .established) ∧
    ((art14Model.expected f).contentsComplete = .negated ↔
      f.hasPartyNames = .negated ∨ f.hasAcceptanceTime = .negated ∨
      f.hasClaimFilingDetails = .negated ∨ f.hasAdministratorInfo = .negated ∨
      f.hasObligorPaymentNotice = .negated ∨ f.hasFirstMeetingDetails = .negated ∨
      f.hasOtherCourtItems = .negated) ∧
    ((art14Model.expected f).fullyCompliant = .established ↔
      (art14Model.expected f).withinTwentyFiveDays = .established ∧
      f.notifiedKnownCreditors = .established ∧
      f.publishedAnnouncement = .established ∧
      (art14Model.expected f).contentsComplete = .established) ∧
    ((art14Model.expected f).fullyCompliant = .negated ↔
      (art14Model.expected f).withinTwentyFiveDays = .negated ∨
      f.notifiedKnownCreditors = .negated ∨
      f.publishedAnnouncement = .negated ∨
      (art14Model.expected f).contentsComplete = .negated) := by
  simp only [art14Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第14条二十五日精确边界见证：2024-03-01 受理，2024-03-26 按期，2024-03-27 逾期。 -/
theorem art14_twenty_five_day_boundaries :
    let mk := fun d => art14Model.expected
      { acceptanceRulingDate := ⟨2024, 3, 1⟩
        noticeAndAnnouncementDate := d
        schedule := calendarOnlySchedule
        notifiedKnownCreditors := .established
        publishedAnnouncement := .established
        hasPartyNames := .established
        hasAcceptanceTime := .established
        hasClaimFilingDetails := .established
        hasAdministratorInfo := .established
        hasObligorPaymentNotice := .established
        hasFirstMeetingDetails := .established
        hasOtherCourtItems := .established }
    (mk ⟨2024, 3, 26⟩).deadlineDate = .determined ⟨2024, 3, 26⟩ ∧
    (mk ⟨2024, 3, 26⟩).fullyCompliant = .established ∧
    (mk ⟨2024, 3, 27⟩).fullyCompliant = .negated := by
  decide

/-- 第15条第1款明列的债务人有关人员五项法定义务。 -/
@[legal_model, legal_non_action] inductive Art15PersonnelDuty where
  | preserveAssetsSealsBooks
  | workAndAnswerCourtAdminInquiries
  | attendMeetingAndAnswerCreditors
  | noLeaveDomicileWithoutCourtPermission
  | noNewExecutiveRoleInOtherEnterprise
  deriving DecidableEq, Repr

/-- 第15条债务人有关人员五项法定义务清单。 -/
@[legal_model] def art15PersonnelDuties : LegalModel (List Art15PersonnelDuty) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 15, "1"⟩,
      "自人民法院受理破产申请的裁定送达债务人之日起至破产程序终结之日，债务人的有关人员承担下列义务：\n\n（一）妥善保管其占有和管理的财产、印章和账簿、文书等资料；\n\n（二）根据人民法院、管理人的要求进行工作，并如实回答询问；\n\n（三）列席债权人会议并如实回答债权人的询问；\n\n（四）未经人民法院许可，不得离开住所地；\n\n（五）不得新任其他企业的董事、监事、高级管理人员。"⟩)
    "自受理裁定送达债务人之日起至破产程序终结之日，债务人有关人员承担保管移交资料、配合询问、列席会议、未经许可不离住所地及不得新任他企董监高五项义务。"
    "义务期间始于受理裁定送达债务人，止于破产程序终结。"
    [.preserveAssetsSealsBooks, .workAndAnswerCourtAdminInquiries,
     .attendMeetingAndAnswerCreditors, .noLeaveDomicileWithoutCourtPermission,
     .noNewExecutiveRoleInOtherEnterprise]

/-- 第15条五项义务原文词项映射。 -/
@[legal_model] def art15PersonnelDutiesMapping : LegalModel.EnumerationMapping art15PersonnelDuties :=
  art15PersonnelDuties.mapAtoms [
    ("妥善保管其占有和管理的财产、印章和账簿、文书等资料", .preserveAssetsSealsBooks),
    ("根据人民法院、管理人的要求进行工作，并如实回答询问", .workAndAnswerCourtAdminInquiries),
    ("列席债权人会议并如实回答债权人的询问", .attendMeetingAndAnswerCreditors),
    ("未经人民法院许可，不得离开住所地", .noLeaveDomicileWithoutCourtPermission),
    ("不得新任其他企业的董事、监事、高级管理人员", .noNewExecutiveRoleInOtherEnterprise)
  ]

/-- 第15条债务人有关人员范围与义务期间事实输入。 -/
@[legal_model] structure Art15Facts where
  acceptanceRulingServedOnDebtor : FactStatus
  bankruptcyProcedureTerminated : FactStatus
  isLegalRepresentative : FactStatus
  isFinancialOrOtherManager : FactStatus
  courtDecidedToInclude : FactStatus

/-- 第15条双轨输出：是否属于法定“有关人员”、是否处于义务期间并承担五项义务。 -/
@[legal_model] structure Art15Result where
  isRelevantPersonnel : FactStatus
  boundByFiveDuties : FactStatus
  deriving DecidableEq, Repr

/-- 第15条：有关人员界定（法定代表人必然包含；财务及经营管理人员经法院决定包含）与义务存续期。 -/
@[legal_model] def art15Model : LegalModel (Art15Facts → Art15Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 15, "2"⟩,
      "前款所称有关人员，是指企业的法定代表人；经人民法院决定，可以包括企业的财务管理人员和其他经营管理人员。"⟩)
    "企业法定代表人当然属于债务人有关人员；财务管理人员及其他经营管理人员须经人民法院决定方纳入有关人员范围；自受理裁定送达至程序终结期间承担全部五项义务。"
    "义务期间须满足已送达且程序未终结；违反义务的罚则见第126、127、129条。"
    (fun f =>
      let personnel :=
        f.isLegalRepresentative.or (f.isFinancialOrOtherManager.and f.courtDecidedToInclude)
      let inWindow := f.acceptanceRulingServedOnDebtor.and f.bankruptcyProcedureTerminated.not
      { isRelevantPersonnel := personnel
        boundByFiveDuties := personnel.and inWindow })
    (supporting := [.related art15PersonnelDuties.reading.source "第15条第1款义务存续期间与五项义务"])
    (externalFacts := ["受理裁定是否已送达债务人、破产程序是否终结、人员身份及法院是否决定纳入。"])

/-- 第15条全称双轨成立与否定充要定理。 -/
theorem art15_relevant_personnel_duties_iff (f : Art15Facts) :
    ((art15Model.expected f).isRelevantPersonnel = .established ↔
      f.isLegalRepresentative = .established ∨
      (f.isFinancialOrOtherManager = .established ∧ f.courtDecidedToInclude = .established)) ∧
    ((art15Model.expected f).isRelevantPersonnel = .negated ↔
      f.isLegalRepresentative = .negated ∧
      (f.isFinancialOrOtherManager = .negated ∨ f.courtDecidedToInclude = .negated)) ∧
    ((art15Model.expected f).boundByFiveDuties = .established ↔
      (art15Model.expected f).isRelevantPersonnel = .established ∧
      f.acceptanceRulingServedOnDebtor = .established ∧
      f.bankruptcyProcedureTerminated = .negated) ∧
    ((art15Model.expected f).boundByFiveDuties = .negated ↔
      (art15Model.expected f).isRelevantPersonnel = .negated ∨
      f.acceptanceRulingServedOnDebtor = .negated ∨
      f.bankruptcyProcedureTerminated = .established) := by
  simp only [art15Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第16条受理后个别清偿无效事实输入。 -/
@[legal_model] structure Art16Facts where
  afterBankruptcyAcceptance : FactStatus
  debtorPaidIndividualCreditor : FactStatus

/-- 第16条：人民法院受理破产申请后，债务人对个别债权人的债务清偿无效。 -/
@[legal_model] def art16Model : LegalModel (Art16Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 16, "1"⟩, "人民法院受理破产申请后，债务人对个别债权人的债务清偿无效。"⟩)
    "受理破产申请后，债务人对个别债权人实施的债务清偿当然无效。"
    "限受理后之个别清偿；受理前六个月内个别清偿的撤销另依第32条。"
    (fun f => f.afterBankruptcyAcceptance.and f.debtorPaidIndividualCreditor)
    (externalFacts := ["清偿行为是否发生于受理破产申请后、是否属债务人对个别债权人的债务清偿。"])

/-- 第16条全称成立与否定充要定理。 -/
theorem art16_individual_repayment_void_iff (f : Art16Facts) :
    (art16Model.expected f = .established ↔
      f.afterBankruptcyAcceptance = .established ∧
      f.debtorPaidIndividualCreditor = .established) ∧
    (art16Model.expected f = .negated ↔
      f.afterBankruptcyAcceptance = .negated ∨
      f.debtorPaidIndividualCreditor = .negated) := by
  simp [art16Model, LegalModel.literal, FactStatus.and_eq_established_iff, factAnd_eq_negated_iff]

/-- 第17条债务人的债务人及财产持有人清偿交付义务事实输入。 -/
@[legal_model] structure Art17Facts where
  afterBankruptcyAcceptance : FactStatus
  isDebtorObligorOrPropertyHolder : FactStatus
  paidOrDeliveredToDebtorInsteadOfAdmin : FactStatus
  violationWasIntentional : FactStatus
  causedLossToCreditors : FactStatus

/-- 第17条双轨输出：应当向管理人清偿交付、故意向债务人清偿致损不免除义务。 -/
@[legal_model] structure Art17Result where
  mustPayOrDeliverToAdministrator : FactStatus
  obligationNotDischarged : FactStatus
  deriving DecidableEq, Repr

/-- 第17条：受理后应向管理人清偿或交付；故意违反向债务人清偿交付致债权人受损的，不免除义务。 -/
@[legal_model] def art17Model : LegalModel (Art17Facts → Art17Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 17, "2"⟩,
      "债务人的债务人或者财产持有人故意违反前款规定向债务人清偿债务或者交付财产，使债权人受到损失的，不免除其清偿债务或者交付财产的义务。"⟩)
    "受理破产申请后，债务人的债务人或财产持有人负有向管理人清偿交付的义务；故意向债务人清偿交付且造成债权人损失的，不免除其原义务。"
    "不免除义务须同时满足受理后、特定主体、向债务人违规履行、主观故意且造成债权人损失五项要件。"
    (fun f =>
      let duty := f.afterBankruptcyAcceptance.and f.isDebtorObligorOrPropertyHolder
      { mustPayOrDeliverToAdministrator := duty
        obligationNotDischarged := FactStatus.all [
          duty,
          f.paidOrDeliveredToDebtorInsteadOfAdmin,
          f.violationWasIntentional,
          f.causedLossToCreditors
        ] })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 17, "1"⟩,
        "人民法院受理破产申请后，债务人的债务人或者财产持有人应当向管理人清偿债务或者交付财产。"⟩)
        "第17条第1款向管理人清偿交付义务"
    ])
    (externalFacts := ["是否在受理后、主体身份、是否向债务人履行、是否主观故意及是否致使债权人受损。"])

/-- 第17条全称双轨成立与否定充要定理。 -/
theorem art17_obligor_payment_to_admin_iff (f : Art17Facts) :
    ((art17Model.expected f).mustPayOrDeliverToAdministrator = .established ↔
      f.afterBankruptcyAcceptance = .established ∧
      f.isDebtorObligorOrPropertyHolder = .established) ∧
    ((art17Model.expected f).mustPayOrDeliverToAdministrator = .negated ↔
      f.afterBankruptcyAcceptance = .negated ∨
      f.isDebtorObligorOrPropertyHolder = .negated) ∧
    ((art17Model.expected f).obligationNotDischarged = .established ↔
      f.afterBankruptcyAcceptance = .established ∧
      f.isDebtorObligorOrPropertyHolder = .established ∧
      f.paidOrDeliveredToDebtorInsteadOfAdmin = .established ∧
      f.violationWasIntentional = .established ∧
      f.causedLossToCreditors = .established) ∧
    ((art17Model.expected f).obligationNotDischarged = .negated ↔
      f.afterBankruptcyAcceptance = .negated ∨
      f.isDebtorObligorOrPropertyHolder = .negated ∨
      f.paidOrDeliveredToDebtorInsteadOfAdmin = .negated ∨
      f.violationWasIntentional = .negated ∨
      f.causedLossToCreditors = .negated) := by
  simp only [art17Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false,
    and_assoc, or_assoc, and_self]

/-- 第18条双方均未履行完毕合同的解除与继续履行事实输入。 -/
@[legal_model] structure Art18Facts where
  afterBankruptcyAcceptance : FactStatus
  formedBeforeAcceptance : FactStatus
  debtorUnfinished : FactStatus
  counterpartyUnfinished : FactStatus
  acceptanceDate : Ymd
  checkDate : Ymd
  counterpartyDemandDate : Option Ymd
  schedule : DaySchedule
  adminNotifiedElection : FactStatus
  adminElectedToContinue : FactStatus
  adminRepliedToDemand : FactStatus
  counterpartyDemandedSecurity : FactStatus
  adminProvidedSecurity : FactStatus

/-- 第18条三轨输出：管理人享有选择权、法定视为解除合同、对方当事人应当继续履行。 -/
@[legal_model] structure Art18Result where
  adminHasElectionRight : FactStatus
  deemedRescinded : FactStatus
  counterpartyMustPerform : FactStatus
  deriving DecidableEq, Repr

/-- 第18条：受理前成立且双方均未履行完毕合同的解除/继续履行、二个月/三十日默示解除及担保要求。 -/
@[legal_model] def art18Model : LegalModel (Art18Facts → Art18Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 18, "1"⟩,
      "人民法院受理破产申请后，管理人对破产申请受理前成立而债务人和对方当事人均未履行完毕的合同有权决定解除或者继续履行，并通知对方当事人。管理人自破产申请受理之日起二个月内未通知对方当事人，或者自收到对方当事人催告之日起三十日内未答复的，视为解除合同。"⟩)
    "对受理前成立且双方均未履行完毕的合同，管理人享有解除或继续履行选择权；自受理之日起精确二个月内未通知，或自收到催告之日起精确三十日内未答复，或决定继续履行但应对方要求未提供担保的，均视为解除合同。"
    "二个月（`.months 2`，含月末截断）与三十日（`.days 30`）均委托 `TimePeriod.computePeriodEnd` 精确计算。"
    (fun f =>
      let applicable := FactStatus.all [
        f.afterBankruptcyAcceptance,
        f.formedBeforeAcceptance,
        f.debtorUnfinished,
        f.counterpartyUnfinished
      ]
      let twoMonthsExpired :=
        afterPeriodExcludeStart f.acceptanceDate f.checkDate (.months 2) f.schedule
      let silenceTwoMonths := twoMonthsExpired.and f.adminNotifiedElection.not
      let thirtyDaysExpired :=
        match f.counterpartyDemandDate with
        | none => FactStatus.negated
        | some demandDate =>
          afterPeriodExcludeStart demandDate f.checkDate (.days 30) f.schedule
      let silenceAfterDemand := thirtyDaysExpired.and f.adminRepliedToDemand.not
      let noSecurity :=
        FactStatus.all [
          f.adminNotifiedElection,
          f.adminElectedToContinue,
          f.counterpartyDemandedSecurity,
          f.adminProvidedSecurity.not
        ]
      let deemed :=
        applicable.and (factAny [silenceTwoMonths, silenceAfterDemand, noSecurity])
      let securityConditionMet :=
        f.counterpartyDemandedSecurity.not.or f.adminProvidedSecurity
      let mustPerform :=
        FactStatus.all [
          applicable,
          f.adminNotifiedElection,
          f.adminElectedToContinue,
          deemed.not,
          securityConditionMet
        ]
      { adminHasElectionRight := applicable
        deemedRescinded := deemed
        counterpartyMustPerform := mustPerform })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 18, "2"⟩,
        "管理人决定继续履行合同的，对方当事人应当履行；但是，对方当事人有权要求管理人提供担保。管理人不提供担保的，视为解除合同。"⟩)
        "第18条第2款继续履行与担保视为解除"
    ])
    (externalFacts := ["合同成立与双方履行状态、受理日、核验日、催告收到日、通知/答复及担保提供情况。"])

/-- 第18条全称三轨成立与否定充要定理。 -/
theorem art18_executory_contract_iff (f : Art18Facts) :
    ((art18Model.expected f).adminHasElectionRight = .established ↔
      f.afterBankruptcyAcceptance = .established ∧
      f.formedBeforeAcceptance = .established ∧
      f.debtorUnfinished = .established ∧
      f.counterpartyUnfinished = .established) ∧
    ((art18Model.expected f).adminHasElectionRight = .negated ↔
      f.afterBankruptcyAcceptance = .negated ∨
      f.formedBeforeAcceptance = .negated ∨
      f.debtorUnfinished = .negated ∨
      f.counterpartyUnfinished = .negated) ∧
    ((art18Model.expected f).deemedRescinded = .established ↔
      (art18Model.expected f).adminHasElectionRight = .established ∧
      ((afterPeriodExcludeStart f.acceptanceDate f.checkDate (.months 2) f.schedule = .established ∧
          f.adminNotifiedElection = .negated) ∨
       ((match f.counterpartyDemandDate with
         | none => FactStatus.negated
         | some demandDate => afterPeriodExcludeStart demandDate f.checkDate (.days 30) f.schedule) = .established ∧
          f.adminRepliedToDemand = .negated) ∨
       (f.adminNotifiedElection = .established ∧
        f.adminElectedToContinue = .established ∧
        f.counterpartyDemandedSecurity = .established ∧
        f.adminProvidedSecurity = .negated))) ∧
    ((art18Model.expected f).deemedRescinded = .negated ↔
      (art18Model.expected f).adminHasElectionRight = .negated ∨
      ((afterPeriodExcludeStart f.acceptanceDate f.checkDate (.months 2) f.schedule = .negated ∨
          f.adminNotifiedElection = .established) ∧
       ((match f.counterpartyDemandDate with
         | none => FactStatus.negated
         | some demandDate => afterPeriodExcludeStart demandDate f.checkDate (.days 30) f.schedule) = .negated ∨
          f.adminRepliedToDemand = .established) ∧
       (f.adminNotifiedElection = .negated ∨
        f.adminElectedToContinue = .negated ∨
        f.counterpartyDemandedSecurity = .negated ∨
        f.adminProvidedSecurity = .established))) ∧
    ((art18Model.expected f).counterpartyMustPerform = .established ↔
      (art18Model.expected f).adminHasElectionRight = .established ∧
      f.adminNotifiedElection = .established ∧
      f.adminElectedToContinue = .established ∧
      (art18Model.expected f).deemedRescinded = .negated ∧
      (f.counterpartyDemandedSecurity = .negated ∨ f.adminProvidedSecurity = .established)) ∧
    ((art18Model.expected f).counterpartyMustPerform = .negated ↔
      (art18Model.expected f).adminHasElectionRight = .negated ∨
      f.adminNotifiedElection = .negated ∨
      f.adminElectedToContinue = .negated ∨
      (art18Model.expected f).deemedRescinded = .established ∨
      (f.counterpartyDemandedSecurity = .established ∧ f.adminProvidedSecurity = .negated)) := by
  simp only [art18Model, LegalModel.literal, FactStatus.all, factAny,
    FactStatus.and_eq_established_iff, factAnd_eq_negated_iff,
    factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff,
    factEst_eq_neg, factNeg_eq_est,
    and_true, or_false, and_self]

/-- 第18条二个月月末截断与三十日催告边界见证：2023-12-31 受理满二个月为 2024-02-29（闰年截断），3月1日未通知即视为解除。 -/
theorem art18_two_month_and_thirty_day_boundaries :
    let base : Art18Facts :=
      { afterBankruptcyAcceptance := .established
        formedBeforeAcceptance := .established
        debtorUnfinished := .established
        counterpartyUnfinished := .established
        acceptanceDate := ⟨2023, 12, 31⟩
        checkDate := ⟨2024, 2, 29⟩
        counterpartyDemandDate := none
        schedule := calendarOnlySchedule
        adminNotifiedElection := .negated
        adminElectedToContinue := .negated
        adminRepliedToDemand := .negated
        counterpartyDemandedSecurity := .negated
        adminProvidedSecurity := .negated }
    (art18Model.expected base).deemedRescinded = .negated ∧
    (art18Model.expected { base with checkDate := ⟨2024, 3, 1⟩ }).deemedRescinded = .established ∧
    (art18Model.expected { base with
        checkDate := ⟨2024, 2, 10⟩
        counterpartyDemandDate := some ⟨2024, 1, 10⟩ }).deemedRescinded = .established := by
  decide

/-- 第19条受理后解除保全与中止执行事实输入。 -/
@[legal_model] structure Art19Facts where
  afterBankruptcyAcceptance : FactStatus
  hasPreservationOnDebtorProperty : FactStatus
  hasExecutionProcedure : FactStatus

/-- 第19条双轨输出：保全措施应当解除、执行程序应当中止。 -/
@[legal_model] structure Art19Result where
  mustLiftPreservation : FactStatus
  mustStayExecution : FactStatus
  deriving DecidableEq, Repr

/-- 第19条：人民法院受理破产申请后，有关债务人财产的保全措施应当解除，执行程序应当中止。 -/
@[legal_model] def art19Model : LegalModel (Art19Facts → Art19Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 19, "1"⟩, "人民法院受理破产申请后，有关债务人财产的保全措施应当解除，执行程序应当中止。"⟩)
    "受理破产申请后，针对债务人财产的保全措施应当解除，针对债务人财产的执行程序应当中止。"
    "两项法律效果各自独立依对应程序存在与否触发。"
    (fun f =>
      { mustLiftPreservation := f.afterBankruptcyAcceptance.and f.hasPreservationOnDebtorProperty
        mustStayExecution := f.afterBankruptcyAcceptance.and f.hasExecutionProcedure })
    (externalFacts := ["是否在受理破产申请后、是否存在针对债务人财产的保全措施或执行程序。"])

/-- 第19条全称双轨成立与否定充要定理。 -/
theorem art19_lift_preservation_stay_execution_iff (f : Art19Facts) :
    ((art19Model.expected f).mustLiftPreservation = .established ↔
      f.afterBankruptcyAcceptance = .established ∧
      f.hasPreservationOnDebtorProperty = .established) ∧
    ((art19Model.expected f).mustLiftPreservation = .negated ↔
      f.afterBankruptcyAcceptance = .negated ∨
      f.hasPreservationOnDebtorProperty = .negated) ∧
    ((art19Model.expected f).mustStayExecution = .established ↔
      f.afterBankruptcyAcceptance = .established ∧
      f.hasExecutionProcedure = .established) ∧
    ((art19Model.expected f).mustStayExecution = .negated ↔
      f.afterBankruptcyAcceptance = .negated ∨
      f.hasExecutionProcedure = .negated) := by
  simp [art19Model, LegalModel.literal, FactStatus.and_eq_established_iff, factAnd_eq_negated_iff]

/-- 第20条未结诉讼仲裁中止与恢复事实输入。 -/
@[legal_model] structure Art20Facts where
  afterBankruptcyAcceptance : FactStatus
  pendingCivilLitigationOrArbitrationAboutDebtor : FactStatus
  adminTookOverDebtorProperty : FactStatus

/-- 第20条双轨输出：应当中止、管理人接管后应当继续进行。 -/
@[legal_model] structure Art20Result where
  mustStayProceeding : FactStatus
  mustResumeProceeding : FactStatus
  deriving DecidableEq, Repr

/-- 第20条：受理后已开始而未终结的有关债务人民事诉讼或仲裁应当中止，管理人接管财产后继续进行。 -/
@[legal_model] def art20Model : LegalModel (Art20Facts → Art20Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 20, "1"⟩,
      "人民法院受理破产申请后，已经开始而尚未终结的有关债务人的民事诉讼或者仲裁应当中止；在管理人接管债务人的财产后，该诉讼或者仲裁继续进行。"⟩)
    "受理后已开始尚未终结的涉债务人民事诉讼或仲裁在管理人接管债务人财产前应当中止；接管后自动转入继续进行状态。"
    "接管状态未查明时，中止与继续均保持未决，避免将未接管与已接管混淆。"
    (fun f =>
      let pending :=
        f.afterBankruptcyAcceptance.and f.pendingCivilLitigationOrArbitrationAboutDebtor
      { mustStayProceeding := pending.and f.adminTookOverDebtorProperty.not
        mustResumeProceeding := pending.and f.adminTookOverDebtorProperty })
    (externalFacts := ["是否受理后、是否存在已开始未终结的涉债务人民事诉讼或仲裁、管理人是否已接管财产。"])

/-- 第20条全称双轨成立与否定充要定理。 -/
theorem art20_pending_litigation_stay_and_resume_iff (f : Art20Facts) :
    ((art20Model.expected f).mustStayProceeding = .established ↔
      f.afterBankruptcyAcceptance = .established ∧
      f.pendingCivilLitigationOrArbitrationAboutDebtor = .established ∧
      f.adminTookOverDebtorProperty = .negated) ∧
    ((art20Model.expected f).mustStayProceeding = .negated ↔
      f.afterBankruptcyAcceptance = .negated ∨
      f.pendingCivilLitigationOrArbitrationAboutDebtor = .negated ∨
      f.adminTookOverDebtorProperty = .established) ∧
    ((art20Model.expected f).mustResumeProceeding = .established ↔
      f.afterBankruptcyAcceptance = .established ∧
      f.pendingCivilLitigationOrArbitrationAboutDebtor = .established ∧
      f.adminTookOverDebtorProperty = .established) ∧
    ((art20Model.expected f).mustResumeProceeding = .negated ↔
      f.afterBankruptcyAcceptance = .negated ∨
      f.pendingCivilLitigationOrArbitrationAboutDebtor = .negated ∨
      f.adminTookOverDebtorProperty = .negated) := by
  simp only [art20Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff,
    and_assoc, or_assoc, and_self]

/-- 第21条受理后涉债务人新诉集中管辖事实输入。 -/
@[legal_model] structure Art21Facts where
  afterBankruptcyAcceptance : FactStatus
  newCivilLawsuitAboutDebtor : FactStatus
  filedInAcceptingCourt : FactStatus

/-- 第21条双轨输出：仅限受理破产法院集中管辖、起诉法院是否适格。 -/
@[legal_model] structure Art21Result where
  centralizedJurisdictionApplies : FactStatus
  filingCourtJurisdictionValid : FactStatus
  deriving DecidableEq, Repr

/-- 第21条：人民法院受理破产申请后，有关债务人的民事诉讼，只能向受理破产申请的人民法院提起。 -/
@[legal_model] def art21Model : LegalModel (Art21Facts → Art21Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 21, "1"⟩, "人民法院受理破产申请后，有关债务人的民事诉讼，只能向受理破产申请的人民法院提起。"⟩)
    "受理破产申请后新提起的涉债务人民事诉讼适用专属集中管辖，只能向受理破产申请的人民法院提起。"
    "不涵盖第20条受理前已经开始的诉讼，亦不排除依法有效的仲裁协议情形。"
    (fun f =>
      let applies := f.afterBankruptcyAcceptance.and f.newCivilLawsuitAboutDebtor
      { centralizedJurisdictionApplies := applies
        filingCourtJurisdictionValid := applies.and f.filedInAcceptingCourt })
    (externalFacts := ["是否受理后、是否涉债务人新民事诉讼、是否向受理破产申请的法院提起。"])

/-- 第21条全称双轨成立与否定充要定理。 -/
theorem art21_centralized_jurisdiction_iff (f : Art21Facts) :
    ((art21Model.expected f).centralizedJurisdictionApplies = .established ↔
      f.afterBankruptcyAcceptance = .established ∧
      f.newCivilLawsuitAboutDebtor = .established) ∧
    ((art21Model.expected f).centralizedJurisdictionApplies = .negated ↔
      f.afterBankruptcyAcceptance = .negated ∨
      f.newCivilLawsuitAboutDebtor = .negated) ∧
    ((art21Model.expected f).filingCourtJurisdictionValid = .established ↔
      f.afterBankruptcyAcceptance = .established ∧
      f.newCivilLawsuitAboutDebtor = .established ∧
      f.filedInAcceptingCourt = .established) ∧
    ((art21Model.expected f).filingCourtJurisdictionValid = .negated ↔
      f.afterBankruptcyAcceptance = .negated ∨
      f.newCivilLawsuitAboutDebtor = .negated ∨
      f.filedInAcceptingCourt = .negated) := by
  simp only [art21Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_assoc, or_assoc, and_self]

end CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.GeneralAndAcceptance
