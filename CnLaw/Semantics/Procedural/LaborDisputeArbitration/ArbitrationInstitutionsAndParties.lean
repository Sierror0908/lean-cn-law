import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.LaborDisputeArbitration.Editions

/-!
# 《中华人民共和国劳动争议调解仲裁法》仲裁机构、管辖与当事人（第17至26条）

- 官方法源：《中华人民共和国劳动争议调解仲裁法》（2007年12月29日通过，2008年5月1日施行，
  `cn_09_007`，固定语料 `corpus/labor_arbitration_law.md`）。
- 覆盖范围：第三章第一节一般规定第17、18、19、20、21、22、23、24、25、26条。
- 通用口径：三值事实判断 `FactStatus` 不将 `.undetermined` 塌缩为 `.negated`；
  人数与执业/专业工作年限采用 `Option Nat` 输入，缺证时保持未决。
-/

namespace CnLaw.Semantics.Procedural.LaborDisputeArbitration.ArbitrationInstitutionsAndParties

open CnLaw CnLaw.Organization CnLaw.LawSource
open CnLaw.Semantics.Procedural.LaborDisputeArbitration.Editions

/-- 三值事实强克林否定辅助函数（`.established ↔ .negated`，`.undetermined ↦ .undetermined`）。 -/
@[legal_auxiliary "三值事实强克林逻辑否定，供第26条公开原则例外与第25条无法定代理人分支使用"]
def negateStatus : FactStatus → FactStatus
  | .established => .negated
  | .negated => .established
  | .undetermined => .undetermined

/-! ## 第17条：劳动争议仲裁委员会的设立原则与设立决定权 -/

/-- 第17条明列的劳动争议仲裁委员会设立决定与布局渠道。 -/
@[legal_model, legal_non_action] inductive CommissionSetupChannel where
  | provinceOrAutonomousRegionForCityCounty
  | municipalityForDistrictCounty
  | municipalityOrDistrictedCityOneOrMore
  deriving DecidableEq, Repr

/-- 第17条仲裁委员会设立渠道清单。 -/
@[legal_model] def art17SetupChannels : LegalModel (List CommissionSetupChannel) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 17) "1"
      "劳动争议仲裁委员会按照统筹规划、合理布局和适应实际需要的原则设立。省、自治区人民政府可以决定在市、县设立；直辖市人民政府可以决定在区、县设立。直辖市、设区的市也可以设立一个或者若干个劳动争议仲裁委员会。劳动争议仲裁委员会不按行政区划层层设立。")
    "第17条规定仲裁委员会遵循统筹规划、合理布局、适应实际需要三项原则，不按行政区划层层设立，并区分三类设立权限渠道。"
    "仅刻画法定设立权限与布局原则，不替代具体地方人民政府的设立批复核验。"
    [.provinceOrAutonomousRegionForCityCounty, .municipalityForDistrictCounty,
     .municipalityOrDistrictedCityOneOrMore]

/-- 第17条设立渠道原文词项映射。 -/
@[legal_model] def art17SetupChannelTerms : LegalModel.EnumerationMapping art17SetupChannels :=
  art17SetupChannels.mapAtoms [
    ("省、自治区人民政府可以决定在市、县设立", .provinceOrAutonomousRegionForCityCounty),
    ("直辖市人民政府可以决定在区、县设立", .municipalityForDistrictCounty),
    ("直辖市、设区的市也可以设立一个或者若干个劳动争议仲裁委员会", .municipalityOrDistrictedCityOneOrMore)
  ]

/-- 第17条仲裁委员会设立合法性事实输入。 -/
@[legal_model] structure Art17SetupFacts where
  channel : CommissionSetupChannel
  competentGovDecided : FactStatus
  followsPlanningLayoutAndNeed : FactStatus
  commissionCount : Option Nat
  forcedLayerByLayerWithoutNeed : FactStatus
  deriving DecidableEq, Repr

/-- 第17条：有权政府依统筹规划、合理布局、适应实际需要原则决定设立，且不按行政区划机械层层设立。 -/
@[legal_model] def art17CommissionSetupValid : LegalModel (Art17SetupFacts → FactStatus) :=
  LegalModel.literal
    art17SetupChannels.reading.source
    "设立劳动争议仲裁委员会须具相应省级或市级决定权、符合三项布局原则、设立数量至少为1个（直辖市/设区的市可设若干个），且不得以行政区划层层设立为由强制设立。"
    "单设与多设在直辖市、设区的市渠道下均合法；缺少实际数量证据时返回未决。"
    (externalFacts := ["决定机关层级、是否符合规划布局与需要原则、拟设机构数量及是否机械层层设立。"])
    (fun f =>
      let countOk : FactStatus := match f.commissionCount with
        | some n =>
          match f.channel with
          | .municipalityOrDistrictedCityOneOrMore => FactStatus.ofBool (decide (1 ≤ n))
          | .provinceOrAutonomousRegionForCityCounty | .municipalityForDistrictCounty =>
            FactStatus.ofBool (decide (1 ≤ n))
        | none => .undetermined
      FactStatus.all
        [f.competentGovDecided, f.followsPlanningLayoutAndNeed, countOk,
         negateStatus f.forcedLayerByLayerWithoutNeed])

/-- 第17条全称三态刻画：设立合法成立当且仅当四要件全成立；否定当且仅当任一否定、数量为0或机械层层设立（数量缺失保持未决）。 -/
theorem art17_setup_iff (f : Art17SetupFacts) :
    (art17CommissionSetupValid.expected f = .established ↔
      f.competentGovDecided = .established ∧
      f.followsPlanningLayoutAndNeed = .established ∧
      (∃ n, f.commissionCount = some n ∧ 1 ≤ n) ∧
      f.forcedLayerByLayerWithoutNeed = .negated) ∧
    (art17CommissionSetupValid.expected f = .negated ↔
      f.competentGovDecided = .negated ∨
      f.followsPlanningLayoutAndNeed = .negated ∨
      f.commissionCount = some 0 ∨
      f.forcedLayerByLayerWithoutNeed = .established) := by
  have hNegE : ∀ s : FactStatus, negateStatus s = .established ↔ s = .negated := by
    intro s; cases s <;> decide
  have hNegN : ∀ s : FactStatus, negateStatus s = .negated ↔ s = .established := by
    intro s; cases s <;> decide
  cases f with
  | mk ch gov prin cnt layer =>
    constructor
    · cases ch <;> cases cnt with
      | none =>
        simp only [art17CommissionSetupValid, LegalModel.literal,
          FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, reduceCtorEq, false_and, exists_false, and_false]
      | some n =>
        by_cases h : 1 ≤ n <;>
          simp [art17CommissionSetupValid, LegalModel.literal, h, FactStatus.ofBool,
            FactStatus.all_eq_established_iff, hNegE]
    · cases ch <;> cases cnt with
      | none =>
        simp [art17CommissionSetupValid, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff, hNegN]
      | some n =>
        by_cases h : 1 ≤ n
        · have hn0 : n ≠ 0 := by omega
          simp [art17CommissionSetupValid, LegalModel.literal, h, hn0, FactStatus.ofBool,
            FactStatus.all, factAnd_eq_negated_iff, hNegN]
        · have hn0 : n = 0 := by omega
          simp [art17CommissionSetupValid, LegalModel.literal, hn0, FactStatus.ofBool,
            FactStatus.all, factAnd_eq_negated_iff, hNegN]

/-- 第17条：直辖市或设区的市可设立一个或多个仲裁委员会；数量为0或机械按行政区划层层设立均不合法。 -/
theorem art17_setup_multiple_and_non_layer_by_layer :
    art17CommissionSetupValid.expected
      ⟨.municipalityOrDistrictedCityOneOrMore, .established, .established, some 3, .negated⟩ =
      .established ∧
    art17CommissionSetupValid.expected
      ⟨.municipalityOrDistrictedCityOneOrMore, .established, .established, some 0, .negated⟩ =
      .negated ∧
    art17CommissionSetupValid.expected
      ⟨.provinceOrAutonomousRegionForCityCounty, .established, .established, some 1, .established⟩ =
      .negated ∧
    art17CommissionSetupValid.expected
      ⟨.municipalityForDistrictCounty, .established, .established, none, .negated⟩ =
      .undetermined := by
  decide

/-! ## 第18条：仲裁规则制定权与省级指导权 -/

/-- 第18条明列的两类劳动行政部门职能（制定仲裁规则、指导本行政区域仲裁工作）。 -/
@[legal_model, legal_non_action] inductive Art18AuthorityKind where
  | formulateArbitrationRules
  | guideRegionalArbitration
  deriving DecidableEq, Repr

/-- 第18条劳动行政部门仲裁管理职能清单。 -/
@[legal_model] def art18Authorities : LegalModel (List Art18AuthorityKind) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 18) "1"
      "国务院劳动行政部门依照本法有关规定制定仲裁规则。省、自治区、直辖市人民政府劳动行政部门对本行政区域的劳动争议仲裁工作进行指导。")
    "第18条区分国务院劳动行政部门的仲裁规则制定权与省级劳动行政部门对本行政区域的指导权。"
    "不涵盖地市级以下部门的内部行政分工。"
    [.formulateArbitrationRules, .guideRegionalArbitration]

/-- 第18条职能原文词项映射。 -/
@[legal_model] def art18AuthorityTerms : LegalModel.EnumerationMapping art18Authorities :=
  art18Authorities.mapAtoms [
    ("制定仲裁规则", .formulateArbitrationRules),
    ("对本行政区域的劳动争议仲裁工作进行指导", .guideRegionalArbitration)
  ]

/-- 第18条职权归属核验输入。 -/
@[legal_model] structure Art18AuthorityFacts where
  authority : Art18AuthorityKind
  isStateCouncilLaborDept : FactStatus
  isProvincialLaborDept : FactStatus
  conformsToThisLaw : FactStatus
  withinOwnAdminRegion : FactStatus
  deriving DecidableEq, Repr

/-- 第18条：制定仲裁规则专属于国务院劳动行政部门且须依照本法；省级劳动行政部门仅对本行政区域实施指导。 -/
@[legal_model] def art18AuthorityValid : LegalModel (Art18AuthorityFacts → FactStatus) :=
  LegalModel.literal
    art18Authorities.reading.source
    "国务院劳动行政部门依照本法制定仲裁规则；省、自治区、直辖市人民政府劳动行政部门对本行政区域仲裁工作进行指导，不得越区或越权制定全国仲裁规则。"
    "省级政府制定的地方性规范性文件不等于第18条第1句所称全国统一仲裁规则。"
    (externalFacts := ["行为机关层级、规则是否依照本法、指导对象是否位于本行政区域内。"])
    (fun f =>
      match f.authority with
      | .formulateArbitrationRules => f.isStateCouncilLaborDept.and f.conformsToThisLaw
      | .guideRegionalArbitration => f.isProvincialLaborDept.and f.withinOwnAdminRegion)

/-- 第18条全称三态刻画：制定规则权与省级指导权在成立与否定两态的精确充要条件。 -/
theorem art18_authority_iff (f : Art18AuthorityFacts) :
    (art18AuthorityValid.expected f = .established ↔
      match f.authority with
      | .formulateArbitrationRules =>
        f.isStateCouncilLaborDept = .established ∧ f.conformsToThisLaw = .established
      | .guideRegionalArbitration =>
        f.isProvincialLaborDept = .established ∧ f.withinOwnAdminRegion = .established) ∧
    (art18AuthorityValid.expected f = .negated ↔
      match f.authority with
      | .formulateArbitrationRules =>
        f.isStateCouncilLaborDept = .negated ∨ f.conformsToThisLaw = .negated
      | .guideRegionalArbitration =>
        f.isProvincialLaborDept = .negated ∨ f.withinOwnAdminRegion = .negated) := by
  constructor
  · cases ha : f.authority <;>
      simp only [art18AuthorityValid, LegalModel.literal, ha, FactStatus.and_eq_established_iff]
  · cases ha : f.authority <;>
      simp only [art18AuthorityValid, LegalModel.literal, ha, factAnd_eq_negated_iff]

/-- 第18条：省级部门无权行使第18条仲裁规则制定权，亦不得跨行政区域指导。 -/
theorem art18_rulemaking_vs_regional_guidance :
    art18AuthorityValid.expected
      ⟨.formulateArbitrationRules, .negated, .established, .established, .established⟩ = .negated ∧
    art18AuthorityValid.expected
      ⟨.formulateArbitrationRules, .established, .negated, .established, .negated⟩ = .established ∧
    art18AuthorityValid.expected
      ⟨.guideRegionalArbitration, .negated, .established, .established, .negated⟩ = .negated ∧
    art18AuthorityValid.expected
      ⟨.guideRegionalArbitration, .negated, .established, .established, .established⟩ = .established := by
  decide

/-! ## 第19条：仲裁委员会三方组成、单数要求、四项职责与办事机构 -/

/-- 第19条第2款明列的劳动争议仲裁委员会四项法定职责。 -/
@[legal_model, legal_non_action] inductive CommissionDuty where
  | appointAndDismissArbitrators
  | acceptLaborDisputeCases
  | discussMajorOrDifficultCases
  | superviseArbitrationActivities
  deriving DecidableEq, Repr

/-- 第19条第2款四项法定职责清单。 -/
@[legal_model] def art19CommissionDuties : LegalModel (List CommissionDuty) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 19) "2"
      "劳动争议仲裁委员会依法履行下列职责：")
    "劳动争议仲裁委员会依法履行聘任解聘仲裁员、受理案件、讨论重大疑难案件与监督仲裁活动四项职责。"
    "具体裁决案件由依法组成的仲裁庭行使（见第31条）。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 19) "2.1" "（一）聘任、解聘专职或者兼职仲裁员；") "第19条第2款第1项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 19) "2.2" "（二）受理劳动争议案件；") "第19条第2款第2项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 19) "2.3" "（三）讨论重大或者疑难的劳动争议案件；") "第19条第2款第3项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 19) "2.4" "（四）对仲裁活动进行监督。") "第19条第2款第4项"
    ])
    [.appointAndDismissArbitrators, .acceptLaborDisputeCases,
     .discussMajorOrDifficultCases, .superviseArbitrationActivities]

/-- 第19条第2款职责原文词项映射。 -/
@[legal_model] def art19CommissionDutyTerms : LegalModel.EnumerationMapping art19CommissionDuties :=
  art19CommissionDuties.mapAtoms [
    ("聘任、解聘专职或者兼职仲裁员", .appointAndDismissArbitrators),
    ("受理劳动争议案件", .acceptLaborDisputeCases),
    ("讨论重大或者疑难的劳动争议案件", .discussMajorOrDifficultCases),
    ("对仲裁活动进行监督", .superviseArbitrationActivities)
  ]

/-- 第19条第1款与第3款仲裁委员会组成及常设办事机构事实输入。 -/
@[legal_model] structure Art19CompositionFacts where
  laborAdminRepCount : Option Nat
  tradeUnionRepCount : Option Nat
  enterpriseRepCount : Option Nat
  hasStandingSecretariat : FactStatus
  deriving DecidableEq, Repr

/-- 第19条第1、3款：委员会须由劳动行政部门、工会与企业三方代表共同组成、总人数为单数，并下设日常办事机构。 -/
@[legal_model] def art19CommissionValid : LegalModel (Art19CompositionFacts → FactStatus) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 19) "1"
      "劳动争议仲裁委员会由劳动行政部门代表、工会代表和企业方面代表组成。劳动争议仲裁委员会组成人员应当是单数。")
    "仲裁委员会须包含三方代表（每方至少1人）、组成总人数为单数，并依第3款下设负责日常工作的办事机构。"
    "任一方人数未知时无法核定总人数奇偶性，保持未决；已知任一方为0人即可立即判否。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 19) "3"
        "劳动争议仲裁委员会下设办事机构，负责办理劳动争议仲裁委员会的日常工作。")
        "第19条第3款规定下设办事机构。"
    ])
    (externalFacts := ["三方代表各自人数以及是否下设负责日常工作的办事机构。"])
    (fun f =>
      let positiveCheck : Option Nat → FactStatus
        | some n => FactStatus.ofBool (decide (1 ≤ n))
        | none => .undetermined
      let oddTotal : FactStatus := match f.laborAdminRepCount, f.tradeUnionRepCount, f.enterpriseRepCount with
        | some a, some b, some c => FactStatus.ofBool (decide ((a + b + c) % 2 = 1))
        | _, _, _ => .undetermined
      FactStatus.all
        [positiveCheck f.laborAdminRepCount, positiveCheck f.tradeUnionRepCount,
         positiveCheck f.enterpriseRepCount, oddTotal, f.hasStandingSecretariat])

/-- 第19条全称三态刻画：委员会组成成立与否定的完整充要条件（缺任一方人数且其余无否定时保持未决）。 -/
theorem art19_composition_iff (f : Art19CompositionFacts) :
    (art19CommissionValid.expected f = .established ↔
      (∃ a b c, f.laborAdminRepCount = some a ∧ f.tradeUnionRepCount = some b ∧
        f.enterpriseRepCount = some c ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ (a + b + c) % 2 = 1) ∧
      f.hasStandingSecretariat = .established) ∧
    (art19CommissionValid.expected f = .negated ↔
      f.laborAdminRepCount = some 0 ∨ f.tradeUnionRepCount = some 0 ∨
      f.enterpriseRepCount = some 0 ∨
      (∃ a b c, f.laborAdminRepCount = some a ∧ f.tradeUnionRepCount = some b ∧
        f.enterpriseRepCount = some c ∧ (a + b + c) % 2 ≠ 1) ∨
      f.hasStandingSecretariat = .negated) := by
  cases f with
  | mk la tu ent sec =>
    constructor
    · cases la with
      | none =>
        simp [art19CommissionValid, LegalModel.literal, FactStatus.all_eq_established_iff]
      | some a =>
        cases tu with
        | none =>
          simp [art19CommissionValid, LegalModel.literal, FactStatus.all_eq_established_iff]
        | some b =>
          cases ent with
          | none =>
            simp [art19CommissionValid, LegalModel.literal, FactStatus.all_eq_established_iff]
          | some c =>
            by_cases ha : 1 ≤ a <;> by_cases hb : 1 ≤ b <;> by_cases hc : 1 ≤ c <;>
              by_cases ho : (a + b + c) % 2 = 1 <;>
              simp [art19CommissionValid, LegalModel.literal, ha, hb, hc, ho,
                FactStatus.ofBool, FactStatus.all_eq_established_iff]
    · cases la with
      | none =>
        cases tu with
        | none =>
          cases ent with
          | none =>
            simp [art19CommissionValid, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff]
          | some c =>
            by_cases hc : 1 ≤ c
            · have hc0 : c ≠ 0 := by omega
              simp [art19CommissionValid, LegalModel.literal, hc, hc0, FactStatus.ofBool,
                FactStatus.all, factAnd_eq_negated_iff]
            · have hc0 : c = 0 := by omega
              simp [art19CommissionValid, LegalModel.literal, hc0, FactStatus.ofBool,
                FactStatus.all, factAnd_eq_negated_iff]
        | some b =>
          cases ent with
          | none =>
            by_cases hb : 1 ≤ b
            · have hb0 : b ≠ 0 := by omega
              simp [art19CommissionValid, LegalModel.literal, hb, hb0, FactStatus.ofBool,
                FactStatus.all, factAnd_eq_negated_iff]
            · have hb0 : b = 0 := by omega
              simp [art19CommissionValid, LegalModel.literal, hb0, FactStatus.ofBool,
                FactStatus.all, factAnd_eq_negated_iff]
          | some c =>
            by_cases hb : 1 ≤ b
            · have hb0 : b ≠ 0 := by omega
              by_cases hc : 1 ≤ c
              · have hc0 : c ≠ 0 := by omega
                simp [art19CommissionValid, LegalModel.literal, hb, hb0, hc, hc0, FactStatus.ofBool,
                  FactStatus.all, factAnd_eq_negated_iff]
              · have hc0 : c = 0 := by omega
                simp [art19CommissionValid, LegalModel.literal, hb, hc0, FactStatus.ofBool,
                  FactStatus.all, factAnd_eq_negated_iff]
            · have hb0 : b = 0 := by omega
              simp [art19CommissionValid, LegalModel.literal, hb0, FactStatus.ofBool,
                FactStatus.all, factAnd_eq_negated_iff]
      | some a =>
        cases tu with
        | none =>
          cases ent with
          | none =>
            by_cases ha : 1 ≤ a
            · have ha0 : a ≠ 0 := by omega
              simp [art19CommissionValid, LegalModel.literal, ha, ha0, FactStatus.ofBool,
                FactStatus.all, factAnd_eq_negated_iff]
            · have ha0 : a = 0 := by omega
              simp [art19CommissionValid, LegalModel.literal, ha0, FactStatus.ofBool,
                FactStatus.all, factAnd_eq_negated_iff]
          | some c =>
            by_cases ha : 1 ≤ a
            · have ha0 : a ≠ 0 := by omega
              by_cases hc : 1 ≤ c
              · have hc0 : c ≠ 0 := by omega
                simp [art19CommissionValid, LegalModel.literal, ha, ha0, hc, hc0, FactStatus.ofBool,
                  FactStatus.all, factAnd_eq_negated_iff]
              · have hc0 : c = 0 := by omega
                simp [art19CommissionValid, LegalModel.literal, ha, hc0, FactStatus.ofBool,
                  FactStatus.all, factAnd_eq_negated_iff]
            · have ha0 : a = 0 := by omega
              simp [art19CommissionValid, LegalModel.literal, ha0, FactStatus.ofBool,
                FactStatus.all, factAnd_eq_negated_iff]
        | some b =>
          cases ent with
          | none =>
            by_cases ha : 1 ≤ a
            · have ha0 : a ≠ 0 := by omega
              by_cases hb : 1 ≤ b
              · have hb0 : b ≠ 0 := by omega
                simp [art19CommissionValid, LegalModel.literal, ha, ha0, hb, hb0, FactStatus.ofBool,
                  FactStatus.all, factAnd_eq_negated_iff]
              · have hb0 : b = 0 := by omega
                simp [art19CommissionValid, LegalModel.literal, ha, hb0, FactStatus.ofBool,
                  FactStatus.all, factAnd_eq_negated_iff]
            · have ha0 : a = 0 := by omega
              simp [art19CommissionValid, LegalModel.literal, ha0, FactStatus.ofBool,
                FactStatus.all, factAnd_eq_negated_iff]
          | some c =>
            by_cases ha : 1 ≤ a
            · have ha0 : a ≠ 0 := by omega
              by_cases hb : 1 ≤ b
              · have hb0 : b ≠ 0 := by omega
                by_cases hc : 1 ≤ c
                · have hc0 : c ≠ 0 := by omega
                  by_cases ho : (a + b + c) % 2 = 1
                  · simp [art19CommissionValid, LegalModel.literal, ha, ha0, hb, hb0, hc, hc0, ho,
                      FactStatus.ofBool, FactStatus.all, factAnd_eq_negated_iff]
                  · have ho0 : (a + b + c) % 2 = 0 := by omega
                    simp [art19CommissionValid, LegalModel.literal, ha, ha0, hb, hb0, hc, hc0,
                      ho0, FactStatus.ofBool, FactStatus.all, factAnd_eq_negated_iff]
                · have hc0 : c = 0 := by omega
                  simp [art19CommissionValid, LegalModel.literal, ha, hb, hc0, FactStatus.ofBool,
                    FactStatus.all, factAnd_eq_negated_iff]
              · have hb0 : b = 0 := by omega
                simp [art19CommissionValid, LegalModel.literal, ha, hb0, FactStatus.ofBool,
                  FactStatus.all, factAnd_eq_negated_iff]
            · have ha0 : a = 0 := by omega
              simp [art19CommissionValid, LegalModel.literal, ha0, FactStatus.ofBool,
                FactStatus.all, factAnd_eq_negated_iff]

/-- 第19条：三方齐备但总人数为偶数（如2+2+2=6）不合法；总人数为奇数（如1+1+1=3）且设办事机构则合法。 -/
theorem art19_odd_tripartite_composition :
    art19CommissionValid.expected ⟨some 1, some 1, some 1, .established⟩ = .established ∧
    art19CommissionValid.expected ⟨some 2, some 2, some 2, .established⟩ = .negated ∧
    art19CommissionValid.expected ⟨some 3, some 0, some 2, .established⟩ = .negated ∧
    art19CommissionValid.expected ⟨some 1, none, some 1, .established⟩ = .undetermined := by
  decide

/-! ## 第20条：仲裁员名册与四项替代任职资格 -/

/-- 第20条第2款明列的仲裁员四条替代资格路径。 -/
@[legal_model, legal_non_action] inductive ArbitratorQualTrack where
  | formerJudge
  | legalResearchOrTeachingIntermediateTitle
  | legalKnowledgeAndHrOrUnionFiveYears
  | lawyerPracticeThreeYears
  deriving DecidableEq, Repr

/-- 第20条第2款仲裁员资格路径清单。 -/
@[legal_model] def art20QualTracks : LegalModel (List ArbitratorQualTrack) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 20) "2"
      "仲裁员应当公道正派并符合下列条件之一：")
    "仲裁员须在公道正派基础上符合曾任审判员、法学研究中级以上职称、满五年人事工会专业工作或满三年律师执业四项条件之一。"
    "第1款另规定劳动争议仲裁委员会应当设仲裁员名册。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 20) "1" "劳动争议仲裁委员会应当设仲裁员名册。") "第20条第1款",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 20) "2.1" "（一）曾任审判员的；") "第20条第2款第1项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 20) "2.2" "（二）从事法律研究、教学工作并具有中级以上职称的；") "第20条第2款第2项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 20) "2.3" "（三）具有法律知识、从事人力资源管理或者工会等专业工作满五年的；") "第20条第2款第3项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 20) "2.4" "（四）律师执业满三年的。") "第20条第2款第4项"
    ])
    [.formerJudge, .legalResearchOrTeachingIntermediateTitle,
     .legalKnowledgeAndHrOrUnionFiveYears, .lawyerPracticeThreeYears]

/-- 第20条第2款资格路径原文词项映射。 -/
@[legal_model] def art20QualTrackTerms : LegalModel.EnumerationMapping art20QualTracks :=
  art20QualTracks.mapAtoms [
    ("曾任审判员的", .formerJudge),
    ("从事法律研究、教学工作并具有中级以上职称的", .legalResearchOrTeachingIntermediateTitle),
    ("具有法律知识、从事人力资源管理或者工会等专业工作满五年的", .legalKnowledgeAndHrOrUnionFiveYears),
    ("律师执业满三年的", .lawyerPracticeThreeYears)
  ]

/-- 第20条仲裁员任职资格核验事实输入。 -/
@[legal_model] structure Art20ArbitratorFacts where
  commissionMaintainsRoster : FactStatus
  fairAndUpright : FactStatus
  track : ArbitratorQualTrack
  wasFormerJudge : FactStatus
  legalResearchOrTeaching : FactStatus
  intermediateOrAboveTitle : FactStatus
  hasLegalKnowledge : FactStatus
  hrOrUnionProfessionalWork : FactStatus
  hrOrUnionFullYears : Option Nat
  practicedAsLawyer : FactStatus
  lawyerFullYears : Option Nat
  deriving DecidableEq, Repr

/-- 第20条第1款与第2款并行结果：机构名册义务、所主张路径单项核查与个人四路综合资格（模型输出结构，非条文明列）。 -/
@[legal_auxiliary "第20条第1款机构名册义务、第2款所主张路径核查与个人四路综合资格并行结果"]
structure Art20ArbitratorOutcome where
  commissionRosterDutyMet : FactStatus
  claimedTrackQualified : FactStatus
  overallArbitratorQualified : FactStatus
  deriving DecidableEq, Repr

/-- 第20条：第1款仲裁委员会设名册义务单独判定；第2款保留所主张路径核查，并从同一事实对四项替代资格取析取后与公道正派合取，得出不随申报路径或名册状态变化的个人总资格（满五年≥5、满三年≥3）。 -/
@[legal_model] def art20ArbitratorQualified : LegalModel (Art20ArbitratorFacts → Art20ArbitratorOutcome) :=
  LegalModel.literal
    art20QualTracks.reading.source
    "第20条第1款机构设名册义务与第2款仲裁员个人任职资格分项判定：个人任职须以“公道正派”为共同前提并满足四项替代资格条件之一（满五年按≥5年、满三年按≥3年）；个人总资格基于同一事实对全部四项替代路径取强克林析取并与公道正派合取，不因申报路径切换或委员会是否设名册而翻转，同时保留所主张路径的单项核查结果。"
    "年数输入为已完整届满的整年数（`Option Nat`），缺证时保持未决，不推定不满；任一替代路径明确成立且公道正派成立时，个人总资格即成立，其余路径事实未决不影响该结论。"
    (methods := [.literal, .systematic])
    (supporting := art20QualTracks.reading.supporting)
    (assumptions := ["“满五年”“满三年”按完整届满整年数（≥ 5 / ≥ 3）判定，精确月日折算在外部事实核定阶段完成。"])
    (externalFacts := ["仲裁委员会是否设名册、候选人是否公道正派及全部四项资格路径的经历与完整满年数。"])
    (fun f =>
      let trackFormerJudge : FactStatus := f.wasFormerJudge
      let trackResearchTitle : FactStatus :=
        f.legalResearchOrTeaching.and f.intermediateOrAboveTitle
      let trackHrOrUnion : FactStatus :=
        let yrs : FactStatus := match f.hrOrUnionFullYears with
          | some y => FactStatus.ofBool (decide (5 ≤ y))
          | none => .undetermined
        FactStatus.all [f.hasLegalKnowledge, f.hrOrUnionProfessionalWork, yrs]
      let trackLawyer : FactStatus :=
        let yrs : FactStatus := match f.lawyerFullYears with
          | some y => FactStatus.ofBool (decide (3 ≤ y))
          | none => .undetermined
        f.practicedAsLawyer.and yrs
      let claimedTrackOk : FactStatus := match f.track with
        | .formerJudge => trackFormerJudge
        | .legalResearchOrTeachingIntermediateTitle => trackResearchTitle
        | .legalKnowledgeAndHrOrUnionFiveYears => trackHrOrUnion
        | .lawyerPracticeThreeYears => trackLawyer
      let anyTrackOk : FactStatus :=
        trackFormerJudge.or (trackResearchTitle.or (trackHrOrUnion.or trackLawyer))
      { commissionRosterDutyMet := f.commissionMaintainsRoster
        claimedTrackQualified := f.fairAndUpright.and claimedTrackOk
        overallArbitratorQualified := f.fairAndUpright.and anyTrackOk })

/-- 第20条全称三态刻画：独立刻画第1款机构名册义务、所主张路径单项核查及第2款个人四路综合资格在成立与否定两态的完整充要条件（年限缺失且其余无否定时保持未决）。 -/
theorem art20_arbitrator_iff (f : Art20ArbitratorFacts) :
    (art20ArbitratorQualified.expected f).commissionRosterDutyMet = f.commissionMaintainsRoster ∧
    ((art20ArbitratorQualified.expected f).claimedTrackQualified = .established ↔
      f.fairAndUpright = .established ∧
      (match f.track with
        | .formerJudge => f.wasFormerJudge = .established
        | .legalResearchOrTeachingIntermediateTitle =>
          f.legalResearchOrTeaching = .established ∧ f.intermediateOrAboveTitle = .established
        | .legalKnowledgeAndHrOrUnionFiveYears =>
          f.hasLegalKnowledge = .established ∧ f.hrOrUnionProfessionalWork = .established ∧
          (∃ y, f.hrOrUnionFullYears = some y ∧ 5 ≤ y)
        | .lawyerPracticeThreeYears =>
          f.practicedAsLawyer = .established ∧ (∃ y, f.lawyerFullYears = some y ∧ 3 ≤ y))) ∧
    ((art20ArbitratorQualified.expected f).claimedTrackQualified = .negated ↔
      f.fairAndUpright = .negated ∨
      (match f.track with
        | .formerJudge => f.wasFormerJudge = .negated
        | .legalResearchOrTeachingIntermediateTitle =>
          f.legalResearchOrTeaching = .negated ∨ f.intermediateOrAboveTitle = .negated
        | .legalKnowledgeAndHrOrUnionFiveYears =>
          f.hasLegalKnowledge = .negated ∨ f.hrOrUnionProfessionalWork = .negated ∨
          (∃ y, f.hrOrUnionFullYears = some y ∧ y < 5)
        | .lawyerPracticeThreeYears =>
          f.practicedAsLawyer = .negated ∨ (∃ y, f.lawyerFullYears = some y ∧ y < 3))) ∧
    ((art20ArbitratorQualified.expected f).overallArbitratorQualified = .established ↔
      f.fairAndUpright = .established ∧
      (f.wasFormerJudge = .established ∨
       (f.legalResearchOrTeaching = .established ∧ f.intermediateOrAboveTitle = .established) ∨
       (f.hasLegalKnowledge = .established ∧ f.hrOrUnionProfessionalWork = .established ∧
        (∃ y, f.hrOrUnionFullYears = some y ∧ 5 ≤ y)) ∨
       (f.practicedAsLawyer = .established ∧ (∃ y, f.lawyerFullYears = some y ∧ 3 ≤ y)))) ∧
    ((art20ArbitratorQualified.expected f).overallArbitratorQualified = .negated ↔
      f.fairAndUpright = .negated ∨
      (f.wasFormerJudge = .negated ∧
       (f.legalResearchOrTeaching = .negated ∨ f.intermediateOrAboveTitle = .negated) ∧
       (f.hasLegalKnowledge = .negated ∨ f.hrOrUnionProfessionalWork = .negated ∨
        (∃ y, f.hrOrUnionFullYears = some y ∧ y < 5)) ∧
       (f.practicedAsLawyer = .negated ∨ (∃ y, f.lawyerFullYears = some y ∧ y < 3)))) := by
  cases f with
  | mk ros fair trk jdg res tit lk hr hry law lawy =>
    have hHryEst :
        (match hry with
          | some y => FactStatus.ofBool (decide (5 ≤ y))
          | none => .undetermined) = .established ↔
        (∃ y, hry = some y ∧ 5 ≤ y) := by
      cases hry with
      | none => simp
      | some y => by_cases hy : 5 ≤ y <;> simp [hy, FactStatus.ofBool]
    have hLawyEst :
        (match lawy with
          | some y => FactStatus.ofBool (decide (3 ≤ y))
          | none => .undetermined) = .established ↔
        (∃ y, lawy = some y ∧ 3 ≤ y) := by
      cases lawy with
      | none => simp
      | some y => by_cases hy : 3 ≤ y <;> simp [hy, FactStatus.ofBool]
    have hHryNeg :
        (match hry with
          | some y => FactStatus.ofBool (decide (5 ≤ y))
          | none => .undetermined) = .negated ↔
        (∃ y, hry = some y ∧ y < 5) := by
      cases hry with
      | none => simp
      | some y =>
        by_cases hy : 5 ≤ y
        · have hlt : ¬ y < 5 := by omega
          simp [hy, hlt, FactStatus.ofBool]
        · have hlt : y < 5 := by omega
          simp [hy, hlt, FactStatus.ofBool]
    have hLawyNeg :
        (match lawy with
          | some y => FactStatus.ofBool (decide (3 ≤ y))
          | none => .undetermined) = .negated ↔
        (∃ y, lawy = some y ∧ y < 3) := by
      cases lawy with
      | none => simp
      | some y =>
        by_cases hy : 3 ≤ y
        · have hlt : ¬ y < 3 := by omega
          simp [hy, hlt, FactStatus.ofBool]
        · have hlt : y < 3 := by omega
          simp [hy, hlt, FactStatus.ofBool]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · cases trk <;>
        simp only [art20ArbitratorQualified, LegalModel.literal, FactStatus.and_eq_established_iff,
          FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hHryEst, hLawyEst]
    · cases trk <;>
        simp only [art20ArbitratorQualified, LegalModel.literal, FactStatus.all,
          factAnd_eq_negated_iff, reduceCtorEq, or_false, hHryNeg, hLawyNeg]
    · simp only [art20ArbitratorQualified, LegalModel.literal, FactStatus.and_eq_established_iff,
        factOr_eq_established_iff, FactStatus.all_eq_established_iff, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hHryEst, hLawyEst]
    · simp only [art20ArbitratorQualified, LegalModel.literal, FactStatus.all,
        factAnd_eq_negated_iff, FactStatus.or_eq_negated_iff, reduceCtorEq, or_false,
        hHryNeg, hLawyNeg]

/-- 第20条第2款总资格不变性与单路蕴含：同一候选人的个人总资格不随申报路径 `track` 或第1款机构名册状态变化，且任一所主张路径核查成立时个人总资格必成立。 -/
theorem art20_overall_invariant_under_track_and_roster
    (f : Art20ArbitratorFacts) (t1 t2 : ArbitratorQualTrack) (r1 r2 : FactStatus) :
    (art20ArbitratorQualified.expected
      { f with track := t1, commissionMaintainsRoster := r1 }).overallArbitratorQualified =
    (art20ArbitratorQualified.expected
      { f with track := t2, commissionMaintainsRoster := r2 }).overallArbitratorQualified ∧
    ((art20ArbitratorQualified.expected f).claimedTrackQualified = .established →
      (art20ArbitratorQualified.expected f).overallArbitratorQualified = .established) := by
  refine ⟨rfl, fun h => ?_⟩
  have hiff := art20_arbitrator_iff f
  have hClaim := hiff.2.1.mp h
  apply hiff.2.2.2.1.mpr
  refine ⟨hClaim.1, ?_⟩
  cases htrk : f.track with
  | formerJudge =>
    rw [htrk] at hClaim
    exact Or.inl hClaim.2
  | legalResearchOrTeachingIntermediateTitle =>
    rw [htrk] at hClaim
    exact Or.inr (Or.inl hClaim.2)
  | legalKnowledgeAndHrOrUnionFiveYears =>
    rw [htrk] at hClaim
    exact Or.inr (Or.inr (Or.inl hClaim.2))
  | lawyerPracticeThreeYears =>
    rw [htrk] at hClaim
    exact Or.inr (Or.inr (Or.inr hClaim.2))

/-- 第20条边界与分离核验：同一曾任审判员兼执业2年律师的候选人切换申报路径或机构未设名册时个人总资格恒成立；仅律师路径下2年否、3年成、年份不明未决；满5年边界与公道正派门槛严格区分。 -/
theorem art20_thresholds_and_integrity_gate :
    let judgeAndTwoYearLawyer (ros : FactStatus) (trk : ArbitratorQualTrack) :
        Art20ArbitratorFacts :=
      ⟨ros, .established, trk,
       .established, .negated, .negated, .negated, .negated, none, .established, some 2⟩
    let lawyerOnly (yrs : Option Nat) : Art20ArbitratorFacts :=
      ⟨.established, .established, .lawyerPracticeThreeYears,
       .negated, .negated, .negated, .negated, .negated, none, .established, yrs⟩
    art20ArbitratorQualified.expected (judgeAndTwoYearLawyer .established .formerJudge) =
      ⟨.established, .established, .established⟩ ∧
    art20ArbitratorQualified.expected
      (judgeAndTwoYearLawyer .established .lawyerPracticeThreeYears) =
      ⟨.established, .negated, .established⟩ ∧
    art20ArbitratorQualified.expected (judgeAndTwoYearLawyer .negated .formerJudge) =
      ⟨.negated, .established, .established⟩ ∧
    art20ArbitratorQualified.expected (lawyerOnly (some 2)) =
      ⟨.established, .negated, .negated⟩ ∧
    art20ArbitratorQualified.expected (lawyerOnly (some 3)) =
      ⟨.established, .established, .established⟩ ∧
    art20ArbitratorQualified.expected (lawyerOnly none) =
      ⟨.established, .undetermined, .undetermined⟩ ∧
    art20ArbitratorQualified.expected
      ⟨.established, .established, .legalKnowledgeAndHrOrUnionFiveYears,
       .negated, .negated, .negated, .established, .established, some 4, .negated, none⟩ =
      ⟨.established, .negated, .negated⟩ ∧
    art20ArbitratorQualified.expected
      ⟨.established, .established, .legalKnowledgeAndHrOrUnionFiveYears,
       .negated, .negated, .negated, .established, .established, some 5, .negated, none⟩ =
      ⟨.established, .established, .established⟩ ∧
    art20ArbitratorQualified.expected
      ⟨.established, .established, .legalKnowledgeAndHrOrUnionFiveYears,
       .negated, .negated, .negated, .established, .established, none, .negated, none⟩ =
      ⟨.established, .undetermined, .undetermined⟩ ∧
    art20ArbitratorQualified.expected
      ⟨.established, .negated, .formerJudge,
       .established, .negated, .negated, .negated, .negated, none, .negated, none⟩ =
      ⟨.established, .negated, .negated⟩ := by
  decide

/-! ## 第21条：地域管辖与双向分别申请时的履行地优先 -/

/-- 第21条管辖归属判定输出状态（模型输出标签，非条文直接明列词项）。 -/
@[legal_auxiliary "第21条管辖归属判定输出枚举，区分履行地、用人单位所在地、无申请与未决"]
inductive JurisdictionResult where
  | performancePlaceCommission
  | employerDomicileCommission
  | noFilingYet
  | undetermined
  deriving DecidableEq, Repr

/-- 第21条地域管辖与竞合申请的事实输入。 -/
@[legal_model] structure Art21JurisdictionFacts where
  disputeOccurredInRegion : FactStatus
  filedAtPerformancePlace : FactStatus
  filedAtEmployerDomicile : FactStatus
  deriving DecidableEq, Repr

/-- 第21条：劳动争议由劳动合同履行地或用人单位所在地仲裁委员会管辖；双方分别向两地申请的，由劳动合同履行地管辖。 -/
@[legal_model] def art21JurisdictionResolution :
    LegalModel (Art21JurisdictionFacts → JurisdictionResult) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 21) "2"
      "劳动争议由劳动合同履行地或者用人单位所在地的劳动争议仲裁委员会管辖。双方当事人分别向劳动合同履行地和用人单位所在地的劳动争议仲裁委员会申请仲裁的，由劳动合同履行地的劳动争议仲裁委员会管辖。")
    "凡已向劳动合同履行地仲裁委员会申请（无论对方是否同时向用人单位所在地申请），均由劳动合同履行地管辖；仅向用人单位所在地申请的，由用人单位所在地管辖。"
    "以第1款“本区域内发生的劳动争议”为前提；本区域发生事实未核定或被否定时不直接确定管辖地。多履行地或异地用工细则另见办案规则。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 21) "1" "劳动争议仲裁委员会负责管辖本区域内发生的劳动争议。")
        "第21条第1款界定本区域管辖前提。"
    ])
    (externalFacts := ["争议是否属于相应区域内发生，以及双方是否分别向履行地和用人单位所在地提出申请。"])
    (fun f =>
      match f.disputeOccurredInRegion with
      | .established =>
        match f.filedAtPerformancePlace, f.filedAtEmployerDomicile with
        | .established, _ => .performancePlaceCommission
        | .negated, .established => .employerDomicileCommission
        | .negated, .negated => .noFilingYet
        | _, _ => .undetermined
      | .negated | .undetermined => .undetermined)

/-- 第21条全称四态刻画：精确刻画履行地、用人单位所在地、未申请与未决四种管辖归属的充要条件。 -/
theorem art21_jurisdiction_full_spec (f : Art21JurisdictionFacts) :
    (art21JurisdictionResolution.expected f = .performancePlaceCommission ↔
      f.disputeOccurredInRegion = .established ∧ f.filedAtPerformancePlace = .established) ∧
    (art21JurisdictionResolution.expected f = .employerDomicileCommission ↔
      f.disputeOccurredInRegion = .established ∧ f.filedAtPerformancePlace = .negated ∧
      f.filedAtEmployerDomicile = .established) ∧
    (art21JurisdictionResolution.expected f = .noFilingYet ↔
      f.disputeOccurredInRegion = .established ∧ f.filedAtPerformancePlace = .negated ∧
      f.filedAtEmployerDomicile = .negated) ∧
    (art21JurisdictionResolution.expected f = .undetermined ↔
      f.disputeOccurredInRegion ≠ .established ∨
      f.filedAtPerformancePlace = .undetermined ∨
      (f.filedAtPerformancePlace = .negated ∧ f.filedAtEmployerDomicile = .undetermined)) := by
  cases f with
  | mk reg perf dom =>
    cases reg <;> cases perf <;> cases dom <;> decide

/-- 第21条：只要本区域发生事实成立且已向劳动合同履行地申请，无论是否同时向用人单位所在地申请，均归履行地管辖。 -/
theorem art21_performance_place_dominates (domicileStatus : FactStatus) :
    art21JurisdictionResolution.expected ⟨.established, .established, domicileStatus⟩ =
      .performancePlaceCommission := by
  cases domicileStatus <;> rfl

/-- 第21条：仅向用人单位所在地申请归用人单位所在地管辖；仅知用人单位所在地申请而履行地申请状态未决时保持未决。 -/
theorem art21_domicile_and_undetermined_cases :
    art21JurisdictionResolution.expected ⟨.established, .negated, .established⟩ =
      .employerDomicileCommission ∧
    art21JurisdictionResolution.expected ⟨.established, .undetermined, .established⟩ =
      .undetermined ∧
    art21JurisdictionResolution.expected ⟨.established, .negated, .negated⟩ =
      .noFilingYet := by
  decide

/-! ## 第22条：劳动争议仲裁当事人与劳务派遣共同当事人 -/

/-- 第22条当事人列明合规性事实输入。 -/
@[legal_model] structure Art22PartyFacts where
  workerIncluded : FactStatus
  isLaborDispatch : FactStatus
  ordinaryEmployerIncluded : FactStatus
  disputeWithDispatchUnit : FactStatus
  disputeWithHostUnit : FactStatus
  dispatchUnitIncluded : FactStatus
  hostUnitIncluded : FactStatus
  deriving DecidableEq, Repr

/-- 第22条：一般争议双方为劳动者与用人单位；劳务派遣单位或用工单位与劳动者发生争议的，二者均为共同当事人。 -/
@[legal_model] def art22PartiesComplete : LegalModel (Art22PartyFacts → FactStatus) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 22) "1"
      "发生劳动争议的劳动者和用人单位为劳动争议仲裁案件的双方当事人。")
    "一般劳动争议列劳动者与用人单位为双方当事人；劳务派遣争议中无论纠纷直接指向派遣单位抑或用工单位，劳务派遣单位和用工单位均为共同当事人。"
    "是否属于劳务派遣事实未决时保持未决，不静默按普通单方用人单位处理。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 22) "2"
        "劳务派遣单位或者用工单位与劳动者发生劳动争议的，劳务派遣单位和用工单位为共同当事人。")
        "第22条第2款强制共同当事人规则。"
    ])
    (externalFacts := ["是否属劳务派遣用工以及派遣单位、用工单位与劳动者是否均已列为当事人。"])
    (fun f =>
      match f.isLaborDispatch with
      | .negated => f.workerIncluded.and f.ordinaryEmployerIncluded
      | .established =>
        FactStatus.all
          [f.workerIncluded, f.disputeWithDispatchUnit.or f.disputeWithHostUnit,
           f.dispatchUnitIncluded, f.hostUnitIncluded]
      | .undetermined => .undetermined)

/-- 第22条全称三态刻画：完整刻画一般争议与劳务派遣共同当事人在成立、否定与未决三态的充要条件。 -/
theorem art22_parties_full_spec (f : Art22PartyFacts) :
    (art22PartiesComplete.expected f = .established ↔
      (f.isLaborDispatch = .negated ∧ f.workerIncluded = .established ∧
       f.ordinaryEmployerIncluded = .established) ∨
      (f.isLaborDispatch = .established ∧ f.workerIncluded = .established ∧
       (f.disputeWithDispatchUnit = .established ∨ f.disputeWithHostUnit = .established) ∧
       f.dispatchUnitIncluded = .established ∧ f.hostUnitIncluded = .established)) ∧
    (art22PartiesComplete.expected f = .negated ↔
      (f.isLaborDispatch = .negated ∧
       (f.workerIncluded = .negated ∨ f.ordinaryEmployerIncluded = .negated)) ∨
      (f.isLaborDispatch = .established ∧
       (f.workerIncluded = .negated ∨
        (f.disputeWithDispatchUnit = .negated ∧ f.disputeWithHostUnit = .negated) ∨
        f.dispatchUnitIncluded = .negated ∨ f.hostUnitIncluded = .negated))) ∧
    (f.isLaborDispatch = .undetermined → art22PartiesComplete.expected f = .undetermined) := by
  cases f with
  | mk w d ord dd dh di hi =>
    cases d <;> cases w <;> cases ord <;> cases dd <;> cases dh <;> cases di <;> cases hi <;> decide

/-- 第22条第2款：劳务派遣争议仅指向用工单位时，遗漏劳务派遣单位仍不符合共同当事人要求。 -/
theorem art22_dispatch_requires_both_units :
    art22PartiesComplete.expected
      ⟨.established, .established, .negated, .negated, .established, .negated, .established⟩ =
      .negated ∧
    art22PartiesComplete.expected
      ⟨.established, .established, .negated, .negated, .established, .established, .established⟩ =
      .established ∧
    art22PartiesComplete.expected
      ⟨.established, .undetermined, .established, .negated, .negated, .negated, .negated⟩ =
      .undetermined := by
  decide

/-! ## 第23条：有利害关系的第三人参加仲裁 -/

/-- 第23条明列的第三人参加仲裁两种启动方式。 -/
@[legal_model, legal_non_action] inductive ThirdPartyJoinMode where
  | selfApplication
  | commissionNotification
  deriving DecidableEq, Repr

/-- 第23条第三人参加仲裁方式清单。 -/
@[legal_model] def art23JoinModes : LegalModel (List ThirdPartyJoinMode) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 23) "1"
      "与劳动争议案件的处理结果有利害关系的第三人，可以申请参加仲裁活动或者由劳动争议仲裁委员会通知其参加仲裁活动。")
    "与案件处理结果有利害关系的第三人既可自行申请参加，也可由仲裁委员会通知参加。"
    "不涵盖第三人承担实体责任的具体裁判标准。"
    [.selfApplication, .commissionNotification]

/-- 第23条参加方式原文词项映射。 -/
@[legal_model] def art23JoinModeTerms : LegalModel.EnumerationMapping art23JoinModes :=
  art23JoinModes.mapAtoms [
    ("申请参加仲裁活动", .selfApplication),
    ("由劳动争议仲裁委员会通知其参加仲裁活动", .commissionNotification)
  ]

/-- 第23条第三人参加仲裁资格核验事实输入。 -/
@[legal_model] structure Art23ThirdPartyFacts where
  hasLegalInterestInOutcome : FactStatus
  mode : ThirdPartyJoinMode
  selfApplied : FactStatus
  notifiedByCommission : FactStatus
  deriving DecidableEq, Repr

/-- 第23条：与案件处理结果有利害关系且经本人申请或仲裁委员会通知的，具备参加仲裁活动资格。 -/
@[legal_model] def art23ThirdPartyEligible : LegalModel (Art23ThirdPartyFacts → FactStatus) :=
  LegalModel.literal
    art23JoinModes.reading.source
    "无利害关系者不得仅凭申请或通知成为第23条第三人；有利害关系者按对应启动方式（本人申请或委员会通知）可参加仲裁。"
    "利害关系是否存在须结合案件实体事实由外部核定。"
    (externalFacts := ["第三人与案件处理结果是否具有法律上利害关系，以及对应申请或通知是否已作出。"])
    (fun f =>
      let modeTriggered := match f.mode with
        | .selfApplication => f.selfApplied
        | .commissionNotification => f.notifiedByCommission
      f.hasLegalInterestInOutcome.and modeTriggered)

/-- 第23条全称三态刻画：第三人参加资格在成立与否定两态的精确充要条件。 -/
theorem art23_third_party_iff (f : Art23ThirdPartyFacts) :
    (art23ThirdPartyEligible.expected f = .established ↔
      f.hasLegalInterestInOutcome = .established ∧
      (match f.mode with
        | .selfApplication => f.selfApplied = .established
        | .commissionNotification => f.notifiedByCommission = .established)) ∧
    (art23ThirdPartyEligible.expected f = .negated ↔
      f.hasLegalInterestInOutcome = .negated ∨
      (match f.mode with
        | .selfApplication => f.selfApplied = .negated
        | .commissionNotification => f.notifiedByCommission = .negated)) := by
  constructor
  · cases hm : f.mode <;>
      simp only [art23ThirdPartyEligible, LegalModel.literal, hm, FactStatus.and_eq_established_iff]
  · cases hm : f.mode <;>
      simp only [art23ThirdPartyEligible, LegalModel.literal, hm, factAnd_eq_negated_iff]

/-- 第23条：缺乏利害关系时两种途径均不成立；具备利害关系时任一对应途径均成立。 -/
theorem art23_interest_required_for_both_modes :
    art23ThirdPartyEligible.expected ⟨.negated, .selfApplication, .established, .negated⟩ = .negated ∧
    art23ThirdPartyEligible.expected ⟨.negated, .commissionNotification, .negated, .established⟩ = .negated ∧
    art23ThirdPartyEligible.expected ⟨.established, .selfApplication, .established, .negated⟩ = .established ∧
    art23ThirdPartyEligible.expected ⟨.established, .commissionNotification, .negated, .established⟩ = .established := by
  decide

/-! ## 第24条：委托代理人及委托书形式与内容要件 -/

/-- 第24条委托代理授权核验事实输入。 -/
@[legal_model] structure Art24AgentFacts where
  submittedToCommission : FactStatus
  principalSigned : FactStatus
  principalSealed : FactStatus
  specifiesEntrustedMatters : FactStatus
  specifiesAuthorityScope : FactStatus
  deriving DecidableEq, Repr

/-- 第24条：委托他人参加仲裁，须提交有委托人签名或盖章且载明委托事项与权限的委托书。 -/
@[legal_model] def art24AgentAuthorizationValid : LegalModel (Art24AgentFacts → FactStatus) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 24) "1"
      "当事人可以委托代理人参加仲裁活动。委托他人参加仲裁活动，应当向劳动争议仲裁委员会提交有委托人签名或者盖章的委托书，委托书应当载明委托事项和权限。")
    "有效委托代理须同时满足向仲裁委员会提交委托书、委托人签名或盖章（二选一即可）、载明委托事项及载明权限四项要件。"
    "仅核对第24条法定授权形式与内容要件，不判断特别授权（如代为和解、撤回申请）的实体界限。"
    (externalFacts := ["委托书是否已向委员会提交、委托人签名或盖章情况及是否载明事项和权限。"])
    (fun f => FactStatus.all
      [f.submittedToCommission, f.principalSigned.or f.principalSealed,
       f.specifiesEntrustedMatters, f.specifiesAuthorityScope])

/-- 第24条全称三态刻画：委托代理有效在成立与否定两态的充要条件（签名或盖章择一即可，未决保持未决）。 -/
theorem art24_power_of_attorney_iff (f : Art24AgentFacts) :
    (art24AgentAuthorizationValid.expected f = .established ↔
      f.submittedToCommission = .established ∧
      (f.principalSigned = .established ∨ f.principalSealed = .established) ∧
      f.specifiesEntrustedMatters = .established ∧
      f.specifiesAuthorityScope = .established) ∧
    (art24AgentAuthorizationValid.expected f = .negated ↔
      f.submittedToCommission = .negated ∨
      (f.principalSigned = .negated ∧ f.principalSealed = .negated) ∨
      f.specifiesEntrustedMatters = .negated ∨
      f.specifiesAuthorityScope = .negated) := by
  constructor
  · simp only [art24AgentAuthorizationValid, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      factOr_eq_established_iff]
  · simp only [art24AgentAuthorizationValid, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff,
      reduceCtorEq, or_false, FactStatus.or_eq_negated_iff]

/-! ## 第25条：无/限制民事行为能力劳动者与死亡劳动者的代理 -/

/-- 第25条明列的两类特殊状态劳动者情形。 -/
@[legal_model, legal_non_action] inductive WorkerSpecialStatus where
  | lostOrPartiallyLostCapacity
  | deceased
  deriving DecidableEq, Repr

/-- 第25条特殊状态劳动者情形清单。 -/
@[legal_model] def art25WorkerStatuses : LegalModel (List WorkerSpecialStatus) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 25) "1"
      "丧失或者部分丧失民事行为能力的劳动者，由其法定代理人代为参加仲裁活动；无法定代理人的，由劳动争议仲裁委员会为其指定代理人。劳动者死亡的，由其近亲属或者代理人参加仲裁活动。")
    "第25条分别规定丧失或部分丧失民事行为能力劳动者以及死亡劳动者的仲裁代理顺位与方式。"
    "不涵盖民事行为能力鉴定程序及近亲属具体顺位范围。"
    [.lostOrPartiallyLostCapacity, .deceased]

/-- 第25条特殊状态劳动者原文词项映射。 -/
@[legal_model] def art25WorkerStatusTerms : LegalModel.EnumerationMapping art25WorkerStatuses :=
  art25WorkerStatuses.mapAtoms [
    ("丧失或者部分丧失民事行为能力的劳动者", .lostOrPartiallyLostCapacity),
    ("劳动者死亡的", .deceased)
  ]

/-- 第25条特殊代理合规性事实输入。 -/
@[legal_model] structure Art25SpecialAgentFacts where
  status : WorkerSpecialStatus
  hasStatutoryAgent : FactStatus
  statutoryAgentActs : FactStatus
  commissionDesignatedAgentActs : FactStatus
  closeRelativeActs : FactStatus
  deceasedWorkerAgentActs : FactStatus
  deriving DecidableEq, Repr

/-- 第25条：丧失/部分丧失行为能力者优先由法定代理人代为参加，无法定代理人时方由委员会指定；死亡者由近亲属或代理人参加。 -/
@[legal_model] def art25RepresentationValid : LegalModel (Art25SpecialAgentFacts → FactStatus) :=
  LegalModel.literal
    art25WorkerStatuses.reading.source
    "对丧失或部分丧失民事行为能力的劳动者，存在法定代理人时由法定代理人代为参加，确无法定代理人时由仲裁委员会指定代理人；是否存在法定代理人未决时保持未决。劳动者死亡的，近亲属或代理人任一参加即符合。"
    "本规则防止在尚有法定代理人或法定代理人存在与否未查明时径行以指定代理人替代。"
    (externalFacts := ["劳动者行为能力或死亡状态、是否存在法定代理人以及实际参与仲裁的代理主体。"])
    (fun f =>
      match f.status with
      | .lostOrPartiallyLostCapacity =>
        match f.hasStatutoryAgent with
        | .established => f.statutoryAgentActs
        | .negated => f.commissionDesignatedAgentActs
        | .undetermined => .undetermined
      | .deceased => f.closeRelativeActs.or f.deceasedWorkerAgentActs)

/-- 第25条全称三态刻画：精确刻画丧失行为能力两顺位与死亡劳动者代理在成立、否定与未决三态的充要条件。 -/
theorem art25_representation_full_spec (f : Art25SpecialAgentFacts) :
    (art25RepresentationValid.expected f = .established ↔
      match f.status with
      | .lostOrPartiallyLostCapacity =>
        (f.hasStatutoryAgent = .established ∧ f.statutoryAgentActs = .established) ∨
        (f.hasStatutoryAgent = .negated ∧ f.commissionDesignatedAgentActs = .established)
      | .deceased =>
        f.closeRelativeActs = .established ∨ f.deceasedWorkerAgentActs = .established) ∧
    (art25RepresentationValid.expected f = .negated ↔
      match f.status with
      | .lostOrPartiallyLostCapacity =>
        (f.hasStatutoryAgent = .established ∧ f.statutoryAgentActs = .negated) ∨
        (f.hasStatutoryAgent = .negated ∧ f.commissionDesignatedAgentActs = .negated)
      | .deceased =>
        f.closeRelativeActs = .negated ∧ f.deceasedWorkerAgentActs = .negated) ∧
    (f.status = .lostOrPartiallyLostCapacity → f.hasStatutoryAgent = .undetermined →
      art25RepresentationValid.expected f = .undetermined) := by
  cases f with
  | mk st hsa sa da rel ag =>
    cases st <;> cases hsa <;> cases sa <;> cases da <;> cases rel <;> cases ag <;> decide

/-- 第25条：存在法定代理人时委员会指定代理人不能替代法定代理人；无法定代理人时指定代理人合法；法定代理人存否未决则保持未决。 -/
theorem art25_statutory_agent_priority_and_deceased_branch :
    art25RepresentationValid.expected
      ⟨.lostOrPartiallyLostCapacity, .established, .negated, .established, .negated, .negated⟩ =
      .negated ∧
    art25RepresentationValid.expected
      ⟨.lostOrPartiallyLostCapacity, .negated, .negated, .established, .negated, .negated⟩ =
      .established ∧
    art25RepresentationValid.expected
      ⟨.lostOrPartiallyLostCapacity, .undetermined, .established, .established, .negated, .negated⟩ =
      .undetermined ∧
    art25RepresentationValid.expected
      ⟨.deceased, .negated, .negated, .negated, .established, .negated⟩ = .established := by
  decide

/-! ## 第26条：公开仲裁原则与四项不公开例外 -/

/-- 第26条明列的四项劳动争议仲裁不公开进行的例外事由。 -/
@[legal_model, legal_non_action] inductive NonPublicGround where
  | partiesAgreedNonPublic
  | stateSecrets
  | commercialSecrets
  | personalPrivacy
  deriving DecidableEq, Repr

/-- 第26条不公开仲裁例外事由清单。 -/
@[legal_model] def art26NonPublicGrounds : LegalModel (List NonPublicGround) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 26) "1"
      "劳动争议仲裁公开进行，但当事人协议不公开进行或者涉及国家秘密、商业秘密和个人隐私的除外。")
    "劳动争议仲裁以公开进行为原则，仅在当事人协议不公开或涉及国家秘密、商业秘密、个人隐私四种情形下例外不公开。"
    "不公开例外是否涵盖仅部分庭审环节不公开由个案程序另核。"
    [.partiesAgreedNonPublic, .stateSecrets, .commercialSecrets, .personalPrivacy]

/-- 第26条不公开例外事由原文词项映射。 -/
@[legal_model] def art26NonPublicGroundTerms : LegalModel.EnumerationMapping art26NonPublicGrounds :=
  art26NonPublicGrounds.mapAtoms [
    ("当事人协议不公开进行", .partiesAgreedNonPublic),
    ("国家秘密", .stateSecrets),
    ("商业秘密", .commercialSecrets),
    ("个人隐私", .personalPrivacy)
  ]

/-- 第26条是否应当公开进行的事实输入。 -/
@[legal_model] structure Art26PublicityFacts where
  partiesAgreedNonPublic : FactStatus
  involvesStateSecrets : FactStatus
  involvesCommercialSecrets : FactStatus
  involvesPersonalPrivacy : FactStatus
  deriving DecidableEq, Repr

/-- 第26条：四项例外均核定不存在时应当公开进行；任一项核定存在时适用不公开例外；无成立项但存在未决项时保持未决。 -/
@[legal_model] def art26PublicHearingRequired : LegalModel (Art26PublicityFacts → FactStatus) :=
  LegalModel.literal
    art26NonPublicGrounds.reading.source
    "采用强克林逻辑：四项不公开例外均被否定时应公开进行；任一例外成立时转为不公开（返回 `.negated`）；若无例外成立但至少一项涉密/隐私/协议事实未决，则返回 `.undetermined`。"
    "避免在是否涉及国家秘密、商业秘密或个人隐私尚未核查时强行推定公开进行。"
    (externalFacts := ["当事人是否协议不公开以及案件是否涉及国家秘密、商业秘密或个人隐私。"])
    (fun f => FactStatus.all
      [negateStatus f.partiesAgreedNonPublic, negateStatus f.involvesStateSecrets,
       negateStatus f.involvesCommercialSecrets, negateStatus f.involvesPersonalPrivacy])

/-- 第26条全称刻画：应当公开进行当且仅当四项例外全否定；不公开例外触发当且仅当任一项成立；其余情形保持未决。 -/
theorem art26_publicity_full_spec (f : Art26PublicityFacts) :
    (art26PublicHearingRequired.expected f = .established ↔
      f.partiesAgreedNonPublic = .negated ∧ f.involvesStateSecrets = .negated ∧
      f.involvesCommercialSecrets = .negated ∧ f.involvesPersonalPrivacy = .negated) ∧
    (art26PublicHearingRequired.expected f = .negated ↔
      f.partiesAgreedNonPublic = .established ∨ f.involvesStateSecrets = .established ∨
      f.involvesCommercialSecrets = .established ∨ f.involvesPersonalPrivacy = .established) := by
  cases f with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第26条：四项例外全否定方应公开；任一项成立即排除公开；涉密状态未决且无他项成立时保持未决。 -/
theorem art26_public_principle_and_exceptions :
    art26PublicHearingRequired.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art26PublicHearingRequired.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art26PublicHearingRequired.expected ⟨.negated, .negated, .established, .undetermined⟩ = .negated ∧
    art26PublicHearingRequired.expected ⟨.negated, .undetermined, .negated, .negated⟩ = .undetermined := by
  decide

end CnLaw.Semantics.Procedural.LaborDisputeArbitration.ArbitrationInstitutionsAndParties
