import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.OrganizationIdentity
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 中华人民共和国防沙治沙法（2018-10-26 修正）——总则、规划与预防（第1至9、11至14、18、19条）

法源与版本：采用 2018 年 10 月 26 日修正施行文本（全国法律目录 `cn_07_012`）。
注：第10、15–17、20–22、24–29、34–35、37–44条已由既有模块 `Desertification.{Treatment,Project,Remedies}` 覆盖，
本模块不重复或修改既有模块，专责补齐第一至三章其余全部 15 条：
- 第1、2条：立法目的、第2条四款完整输出（第1款适用、第2款广义输入对应、第3款主要因人类不合理活动之法定限缩及第4款含独立趋势地与全国规划范围之沙化土地）全称等式与肯定/未定对照证明；
- 第3条：防沙治沙七项法定原则枚举；
- 第4–9条：政府纳入计划/生态质量/任期目标考核与人大报告、中央与地方部门分工、土地使用者预防与治理义务、科研与国际合作、表彰与重奖分档、宣传教育；
- 第11–13条：全国/省级/市县三级防沙治沙规划编制审批与原批准机关修改锁、分类保护及**封禁保护区须由全国或省级规划确定（市县无权单设）之权限边界定理**、与土地利用总体规划衔接；
- 第14、18、19条：全国与地方土地沙化监测统计公布报告、**草原以产草量确定载畜量之精确有理/整数界限约束**、沙化地区流域与区域水资源调配须兼顾植被保护用水。

共同口径：采用 `FactStatus` 三值逻辑；载畜量比较以同口径非负整数精确表示。
-/

namespace CnLaw.Semantics.Ecology.DesertificationControl.GovernanceAndPlanning
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取成立的通用等价式，不承载法条判断"]
private theorem or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立的通用等价式，不承载法条判断"]
private theorem not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第1、2条：立法目的与「土地沙化」双重定义外延分离 -/

/-- 第1条明列的四项立法目的。 -/
@[legal_model, legal_non_action] inductive Art1Goal where
  | preventDesertification
  | treatDesertifiedLand
  | safeguardEcologicalSecurity
  | sustainableDevelopment
  deriving DecidableEq, Repr

@[legal_model] def art1Goals : LegalModel (List Art1Goal) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 1) "1"
        "为预防土地沙化，治理沙化土地，维护生态安全，促进经济和社会的可持续发展，制定本法。"
     methods := [.literal]
     conclusion := "第1条确立预防土地沙化、治理沙化土地、维护生态安全、促进经济社会可持续发展四项立法目的。"
     scopeNote := "仅作总则目的核对，不创设独立处罚依据。"
     externalFacts := ["待评估制度对四项立法目的的契合状态。"] },
   [.preventDesertification, .treatDesertifiedLand,
    .safeguardEcologicalSecurity, .sustainableDevelopment]⟩

@[legal_model] def art1GoalTerms : LegalModel.EnumerationMapping art1Goals :=
  { entries := [("预防土地沙化", [.preventDesertification]),
                ("治理沙化土地", [.treatDesertifiedLand]),
                ("维护生态安全", [.safeguardEcologicalSecurity]),
                ("促进经济和社会的可持续发展", [.sustainableDevelopment])] }

@[legal_model] def art1PurposeCheck : LegalModel ((Art1Goal → FactStatus) → FactStatus) :=
  ⟨{ source := art1Goals.reading.source
     methods := [.literal]
     conclusion := "四项立法目的维度均获证实方满足第1条整体目标要求。"
     scopeNote := "不替代具体行为条款审查。"
     externalFacts := ["四项目标维度的事实状态。"] },
   fun f => FactStatus.all (art1Goals.expected.map f)⟩

theorem art1_purpose_iff (f : Art1Goal → FactStatus) :
    art1PurposeCheck.expected f = .established ↔
      f .preventDesertification = .established ∧
      f .treatDesertifiedLand = .established ∧
      f .safeguardEcologicalSecurity = .established ∧
      f .sustainableDevelopment = .established := by
  simp [art1PurposeCheck, art1Goals, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] structure Art2DefinitionFacts where
  inPrcTerritory : FactStatus
  preventionTreatmentOrDevActivity : FactStatus
  /-- 气候变化和人类活动所致天然沙漠扩张或沙质土壤植被破坏、沙土裸露。 -/
  naturalOrHumanProcess : FactStatus
  /-- 主要因人类不合理活动所致。 -/
  primarilyUnreasonableHumanActivity : FactStatus
  /-- 形成流沙及沙土裸露（含植被及覆盖物被破坏）。 -/
  shiftingSandAndBareSand : FactStatus
  alreadyDesertified : FactStatus
  obviousDesertificationTrend : FactStatus
  inNationalPlanScope : FactStatus
  deriving DecidableEq, Repr

/-- 依次返回：(第1款本法适用, 第2款广义土地沙化, 第3款本法所称土地沙化, 第4款沙化土地)。 -/
@[legal_model] def art2ScopeAndDefinitions :
    LegalModel (Art2DefinitionFacts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 2) "3"
        "本法所称土地沙化，是指主要因人类不合理活动所导致的天然沙漠扩张和沙质土壤上植被及覆盖物被破坏，形成流沙及沙土裸露的过程。"
     supporting := [
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 2) "1"
          "在中华人民共和国境内，从事土地沙化的预防、沙化土地的治理和开发利用活动，必须遵守本法。",
        .relatedProvision, "第2条第1款界定空间与行为适用范围。"⟩,
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 2) "2"
          "土地沙化是指因气候变化和人类活动所导致的天然沙漠扩张和沙质土壤上植被破坏、沙土裸露的过程。",
        .relatedProvision, "第2条第2款给出包含气候变化的一般科学定义。"⟩,
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 2) "4"
          "本法所称沙化土地，包括已经沙化的土地和具有明显沙化趋势的土地。具体范围，由国务院批准的全国防沙治沙规划确定。",
        .relatedProvision, "第2条第4款界定沙化土地两类情形及国务院批准全国规划确定具体范围。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第1款判定境内防沙治沙与开发利用适用范围；第2款输出直接对应外部认定的广义土地沙化过程输入（`naturalOrHumanProcess`）；第3款「本法所称土地沙化」收窄至主要因人类不合理活动并形成流沙及沙土裸露；第4款沙化土地须已沙化或具明显沙化趋势（二者独立）并由全国防沙治沙规划确定具体范围。"
     scopeNote := "显性区分第2款广义输入与第3款法定限缩及第4款规划地块范围，不混同各分量；第2款「气候变化和人类活动」如何涵摄纯气候情形属外部法学/事实认定前提，模型给定 `naturalOrHumanProcess` 输入后仅证成第3款相对第2款输入的严格限缩，不以输入赋值反推第2款语义解释。"
     externalFacts := ["领域位置、活动类别、广义土地沙化过程认定、成因是否主要系人类不合理活动、流沙及沙土裸露形成、已沙化状态、明显沙化趋势及全国规划范围认定。"] },
   fun f =>
     let p1 := f.inPrcTerritory.and f.preventionTreatmentOrDevActivity
     let p2General := f.naturalOrHumanProcess
     let p3Statutory := (f.naturalOrHumanProcess.and f.primarilyUnreasonableHumanActivity).and
       f.shiftingSandAndBareSand
     let p4Land := (f.alreadyDesertified.or f.obviousDesertificationTrend).and f.inNationalPlanScope
     (p1, p2General, p3Statutory, p4Land)⟩

/-- 第2条第1款全称等式：本法适用分量恒等于领域位置与防沙治沙开发利用活动的合取。 -/
theorem art2_p1_applicability_eq (f : Art2DefinitionFacts) :
    (art2ScopeAndDefinitions.expected f).1 =
      f.inPrcTerritory.and f.preventionTreatmentOrDevActivity := rfl

/-- 第2条第2款全称等式：广义土地沙化分量直接对应外部输入 `naturalOrHumanProcess`。 -/
theorem art2_p2_general_input_eq (f : Art2DefinitionFacts) :
    (art2ScopeAndDefinitions.expected f).2.1 = f.naturalOrHumanProcess := rfl

/-- 第2条第3款全称等式：法定「土地沙化」分量恒等于广义过程、主要因人类不合理活动与形成流沙及沙土裸露三者合取。 -/
theorem art2_p3_statutory_narrowing_eq (f : Art2DefinitionFacts) :
    (art2ScopeAndDefinitions.expected f).2.2.1 =
      (f.naturalOrHumanProcess.and f.primarilyUnreasonableHumanActivity).and
        f.shiftingSandAndBareSand := rfl

/-- 第2条第4款全称等式：沙化土地分量恒等于「已沙化或具明显沙化趋势」（趋势地独立于已沙化地）与全国规划范围之合取。 -/
theorem art2_p4_planned_land_scope_eq (f : Art2DefinitionFacts) :
    (art2ScopeAndDefinitions.expected f).2.2.2 =
      (f.alreadyDesertified.or f.obviousDesertificationTrend).and f.inNationalPlanScope := rfl

/-- 第2条四项输出对照与防退化定理：
1. 在外部给定广义过程成立（`naturalOrHumanProcess = .established`）且非主要因人类不合理活动时，第2款分量为成立而第3款法定限缩分量为否定；
2. 主要因人类不合理活动且形成流沙及沙土裸露、广义过程为真时，第2、3款分量均为成立（拒绝将第3项恒置否的退化）；
3. 仅具明显沙化趋势（尚未沙化）之地块在获批全国规划范围内与范围外时，第4款分量由成立切换为否定（拒绝删去趋势项的退化）；
4. 仅具明显沙化趋势且全国规划范围未明（`.undetermined`）时，第4款分量保持 `.undetermined`（不折合为否定）。 -/
theorem art2_general_vs_statutory_desertification_separation :
    let nonHumanDriven : Art2DefinitionFacts :=
      ⟨.established, .established, .established, .negated, .established,
       .established, .negated, .established⟩
    let humanDrivenShifting : Art2DefinitionFacts :=
      ⟨.established, .established, .established, .established, .established,
       .established, .negated, .established⟩
    let trendOnlyInPlan : Art2DefinitionFacts :=
      ⟨.established, .established, .negated, .negated, .negated,
       .negated, .established, .established⟩
    let trendOnlyOutOfPlan : Art2DefinitionFacts :=
      ⟨.established, .established, .negated, .negated, .negated,
       .negated, .established, .negated⟩
    let trendOnlyUnknownPlan : Art2DefinitionFacts :=
      ⟨.established, .established, .negated, .negated, .negated,
       .negated, .established, .undetermined⟩
    ((art2ScopeAndDefinitions.expected nonHumanDriven).2.1 = .established ∧
     (art2ScopeAndDefinitions.expected nonHumanDriven).2.2.1 = .negated) ∧
    ((art2ScopeAndDefinitions.expected humanDrivenShifting).2.1 = .established ∧
     (art2ScopeAndDefinitions.expected humanDrivenShifting).2.2.1 = .established) ∧
    ((art2ScopeAndDefinitions.expected trendOnlyInPlan).2.2.2 = .established ∧
     (art2ScopeAndDefinitions.expected trendOnlyOutOfPlan).2.2.2 = .negated) ∧
    (art2ScopeAndDefinitions.expected trendOnlyUnknownPlan).2.2.2 = .undetermined := by
  decide

/-! ## 第3至9条：七项原则、政府考核报告、部门分工、使用人义务、科研奖励与宣传 -/

/-- 第3条明列的七项防沙治沙工作原则。 -/
@[legal_model, legal_non_action] inductive Art3Principle where
  | unifiedRegionalAndKeyPlanning
  | preventionFirstIntegrated
  | vegetationAndResourceBalance
  | ecologicalLawsAndScience
  | ecologyAndRuralProsperity
  | stateSupportAndParticipation
  | protectTreatmentRights
  deriving DecidableEq, Repr

@[legal_model] def art3Principles : LegalModel (List Art3Principle) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 3) "1"
        "防沙治沙工作应当遵循以下原则："
     supporting := [
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 3) "1.1"
          "（一）统一规划，因地制宜，分步实施，坚持区域防治与重点防治相结合；", .relatedProvision, "第3条第（一）项。"⟩,
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 3) "1.2"
          "（二）预防为主，防治结合，综合治理；", .relatedProvision, "第3条第（二）项。"⟩,
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 3) "1.3"
          "（三）保护和恢复植被与合理利用自然资源相结合；", .relatedProvision, "第3条第（三）项。"⟩,
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 3) "1.4"
          "（四）遵循生态规律，依靠科技进步；", .relatedProvision, "第3条第（四）项。"⟩,
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 3) "1.5"
          "（五）改善生态环境与帮助农牧民脱贫致富相结合；", .relatedProvision, "第3条第（五）项。"⟩,
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 3) "1.6"
          "（六）国家支持与地方自力更生相结合，政府组织与社会各界参与相结合，鼓励单位、个人承包防治；", .relatedProvision, "第3条第（六）项。"⟩,
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 3) "1.7"
          "（七）保障防沙治沙者的合法权益。", .relatedProvision, "第3条第（七）项。"⟩]
     methods := [.literal]
     conclusion := "防沙治沙工作须遵循七项法定原则。"
     scopeNote := "逐项对应第3条第（一）至（七）项。"
     externalFacts := ["各项原则在具体工作中的贯彻状态。"] },
   [.unifiedRegionalAndKeyPlanning, .preventionFirstIntegrated, .vegetationAndResourceBalance,
    .ecologicalLawsAndScience, .ecologyAndRuralProsperity,
    .stateSupportAndParticipation, .protectTreatmentRights]⟩

@[legal_model] def art3PrincipleTerms : LegalModel.EnumerationMapping art3Principles :=
  { entries := [("统一规划", [.unifiedRegionalAndKeyPlanning]),
                ("预防为主", [.preventionFirstIntegrated]),
                ("保护和恢复植被", [.vegetationAndResourceBalance]),
                ("遵循生态规律", [.ecologicalLawsAndScience]),
                ("帮助农牧民脱贫致富", [.ecologyAndRuralProsperity]),
                ("国家支持与地方自力更生", [.stateSupportAndParticipation]),
                ("保障防沙治沙者的合法权益", [.protectTreatmentRights])] }

@[legal_model] def art3PrincipleCompliance :
    LegalModel ((Art3Principle → FactStatus) → FactStatus) :=
  ⟨{ source := art3Principles.reading.source
     supporting := art3Principles.reading.supporting
     methods := [.literal]
     conclusion := "七项法定原则均获满足方构成全面遵循第3条原则要求。"
     scopeNote := "原则审查不替代后续具体许可或禁止条款。"
     externalFacts := ["七项原则各自落实事实。"] },
   fun f => FactStatus.all (art3Principles.expected.map f)⟩

theorem art3_all_principles_iff (f : Art3Principle → FactStatus) :
    art3PrincipleCompliance.expected f = .established ↔
      ∀ p ∈ art3Principles.expected, f p = .established := by
  simp [art3PrincipleCompliance, FactStatus.all_eq_established_iff]

/-- 第4条第1至3款确立的三类政府主体层级：国务院、县级以上地方人民政府、乡级地方人民政府。 -/
@[legal_model, legal_non_action] inductive Art4GovernmentTier where
  | stateCouncil
  | localCountyOrAbove
  | localTownship
  deriving DecidableEq, Repr

@[legal_model] def art4GovernmentTiers : LegalModel (List Art4GovernmentTier) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 4) "1"
        "国务院和沙化土地所在地区的县级以上地方人民政府，应当将防沙治沙纳入国民经济和社会发展计划，保障和支持防沙治沙工作的开展。"
     supporting := [
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 4) "2"
          "沙化土地所在地区的地方各级人民政府，应当采取有效措施，预防土地沙化，治理沙化土地，保护和改善本行政区域的生态质量。",
        .relatedProvision, "第4条第2款规定沙化土地所在地区地方各级人民政府（含乡级）采取有效措施的义务。"⟩,
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 4) "3"
          "国家在沙化土地所在地区，建立政府行政领导防沙治沙任期目标责任考核奖惩制度。沙化土地所在地区的县级以上地方人民政府，应当向同级人民代表大会及其常务委员会报告防沙治沙工作情况。",
        .relatedProvision, "第4条第3款规定沙化土地所在地区县级以上地方人民政府向同级人大及其常委会报告义务。"⟩]
     methods := [.literal]
     conclusion := "第4条分别确立国务院、沙化土地所在地区县级以上地方人民政府及乡级地方人民政府三类义务主体范围。"
     scopeNote := "第1款涵盖国务院与沙化区县级以上地方政府；第2款涵盖沙化区地方各级政府（含乡级）；第3款报告义务仅涵盖沙化区县级以上地方政府。"
     externalFacts := ["主体所属政府层级。"] },
   [.stateCouncil, .localCountyOrAbove, .localTownship]⟩

/-- `art4GovernmentTiers` 的互斥划分映射：县级以上地方政府已单独列为 `.localCountyOrAbove`，
故第2款「地方各级人民政府」在本互斥划分中对应其余基层层级 `.localTownship`（逻辑函数仍同时对 `.localCountyOrAbove` 与 `.localTownship` 适用第2款措施义务）。 -/
@[legal_model] def art4GovernmentTierTerms : LegalModel.EnumerationMapping art4GovernmentTiers :=
  { entries := [("国务院", [.stateCouncil]),
                ("县级以上地方人民政府", [.localCountyOrAbove]),
                ("地方各级人民政府", [.localTownship])] }

@[legal_model, legal_organization_use] def art4GovernmentTierRefs :
    OrganizationReferences art4GovernmentTierTerms :=
  ⟨fun
    | .stateCouncil => some (.organization CnLaw.Semantics.OrganizationAuthority.stateCouncilOrgId)
    | .localCountyOrAbove => some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localGovernmentType)
    | .localTownship => some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localGovernmentType)⟩

@[legal_model] structure Art4GovernmentFacts where
  governmentTier : Option Art4GovernmentTier
  inDesertifiedRegion : FactStatus
  includedInDevPlan : FactStatus
  tookEffectiveMeasures : FactStatus
  reportedToPeoplesCongress : FactStatus
  deriving DecidableEq, Repr

/-- 返回 `(纳入计划与/或采取有效措施义务合规, 第3款向同级人大及其常委会报告义务合规)`。
按主体层级精确区分适用范围：
- `stateCouncil`（国务院）：负第1款纳入计划义务，不属第2款地方各级政府及第3款地方报告义务主体；
- `localCountyOrAbove`（县级以上地方人民政府）：在沙化土地所在地区同时负第1款纳入计划、第2款采取措施与第3款向同级人大及其常委会报告义务；
- `localTownship`（乡级地方人民政府）：不负第1款纳入计划与第3款报告义务，但在沙化土地所在地区仍负第2款采取有效措施义务；
- `none`（层级未明）：两项均保持 `.undetermined`。 -/
@[legal_model] def art4GovernmentDuties :
    LegalModel (Art4GovernmentFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 4) "3"
        "国家在沙化土地所在地区，建立政府行政领导防沙治沙任期目标责任考核奖惩制度。沙化土地所在地区的县级以上地方人民政府，应当向同级人民代表大会及其常务委员会报告防沙治沙工作情况。"
     supporting := [
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 4) "1"
          "国务院和沙化土地所在地区的县级以上地方人民政府，应当将防沙治沙纳入国民经济和社会发展计划，保障和支持防沙治沙工作的开展。",
        .relatedProvision, "第4条第1款纳入计划义务。"⟩,
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 4) "2"
          "沙化土地所在地区的地方各级人民政府，应当采取有效措施，预防土地沙化，治理沙化土地，保护和改善本行政区域的生态质量。",
        .relatedProvision, "第4条第2款地方各级政府生态质量保障措施义务。"⟩]
     methods := [.literal]
     conclusion := "国务院负纳入计划义务；沙化土地所在地区县级以上地方政府同时负纳入计划、采取有效措施及向同级人大及其常委会报告义务；沙化土地所在地区乡级地方政府不负纳入计划与报告义务，但仍负第2款采取有效措施义务。"
     scopeNote := "按第1款国务院/沙化区县级以上地方政府、第2款当地各级地方政府、第3款当地县级以上地方政府分别判定；非对应义务主体在该项不适用时返回成立，层级未明时两项均保持未定。"
     externalFacts := ["政府层级、是否属沙化土地所在地区、纳入计划、有效措施及人大报告履行状态。"] },
   fun f =>
     match f.governmentTier with
     | some .stateCouncil => (f.includedInDevPlan, .established)
     | some .localCountyOrAbove =>
         (f.inDesertifiedRegion.not.or (f.includedInDevPlan.and f.tookEffectiveMeasures),
          f.inDesertifiedRegion.not.or f.reportedToPeoplesCongress)
     | some .localTownship =>
         (f.inDesertifiedRegion.not.or f.tookEffectiveMeasures, .established)
     | none => (.undetermined, .undetermined)⟩

theorem art4_county_report_duty_iff (i m r : FactStatus) :
    (art4GovernmentDuties.expected ⟨some .localCountyOrAbove, .established, i, m, r⟩).2 = .established ↔
      r = .established := by
  simp [art4GovernmentDuties, FactStatus.not, or_est]

/-- 第4条全主体与全三态双分量全称等式及关键对照见证：
1. 锁定国务院、县级以上地方政府、乡级地方政府与层级未明四类主体的两个最终输出；
2. 沙化区县级以上地方政府计划与措施均齐而未报告时返回 `(.established, .negated)`；
3. 沙化区乡级政府不负计划与报告义务，但其措施取 `.negated`/`.undetermined`/`.established` 时，首项依次精确返回 `.negated`/`.undetermined`/`.established`（次项恒 `.established`）。 -/
theorem art4_government_duties_eq (d i m r : FactStatus) :
    art4GovernmentDuties.expected ⟨some .stateCouncil, d, i, m, r⟩ = (i, .established) ∧
    art4GovernmentDuties.expected ⟨some .localCountyOrAbove, d, i, m, r⟩ =
      (d.not.or (i.and m), d.not.or r) ∧
    art4GovernmentDuties.expected ⟨some .localTownship, d, i, m, r⟩ =
      (d.not.or m, .established) ∧
    art4GovernmentDuties.expected ⟨none, d, i, m, r⟩ = (.undetermined, .undetermined) ∧
    art4GovernmentDuties.expected
      ⟨some .localCountyOrAbove, .established, .established, .established, .negated⟩ =
        (.established, .negated) ∧
    art4GovernmentDuties.expected
      ⟨some .localTownship, .established, .negated, .negated, .negated⟩ =
        (.negated, .established) ∧
    art4GovernmentDuties.expected
      ⟨some .localTownship, .established, .negated, .undetermined, .negated⟩ =
        (.undetermined, .established) ∧
    art4GovernmentDuties.expected
      ⟨some .localTownship, .established, .negated, .established, .negated⟩ =
        (.established, .established) := by
  exact ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

@[legal_model] def art5DepartmentCoordination :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 5) "2"
        "国务院林业草原、农业、水利、土地、生态环境等行政主管部门和气象主管机构，按照有关法律规定的职责和国务院确定的职责分工，各负其责，密切配合，共同做好防沙治沙工作。"
     supporting := [
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 5) "1"
          "在国务院领导下，国务院林业草原行政主管部门负责组织、协调、指导全国防沙治沙工作。",
        .relatedProvision, "第5条第1款国务院林草部门组织协调指导全国工作。"⟩,
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 5) "3"
          "县级以上地方人民政府组织、领导所属有关部门，按照职责分工，各负其责，密切配合，共同做好本行政区域的防沙治沙工作。",
        .relatedProvision, "第5条第3款县级以上地方政府组织领导本行政区域有关部门分工配合。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国务院林草部门统筹指导全国防沙治沙工作，中央与地方有关部门须依第46条所指有关法律职责及职责分工履职配合。"
     scopeNote := "「有关法律」由第46条闭合列举，详见 MeasuresAndLiability.art46RelatedLaws。"
     externalFacts := ["林草部门统筹协调、有关法律职责范围及职责分工密切配合事实。"] },
   fun forestryCoordinates withinStatuteAndDivision closeCooperation =>
     FactStatus.all [forestryCoordinates, withinStatuteAndDivision, closeCooperation]⟩

theorem art5_coordination_iff (f w c : FactStatus) :
    art5DepartmentCoordination.expected f w c = .established ↔
      f = .established ∧ w = .established ∧ c = .established := by
  simp [art5DepartmentCoordination, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第6条：依次返回 `(防止土地沙化义务触发, 治理该沙化土地义务触发)`。 -/
@[legal_model] def art6LandUserDuties :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 6) "1"
        "使用土地的单位和个人，有防止该土地沙化的义务。"
     supporting := [
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 6) "2"
          "使用已经沙化的土地的单位和个人，有治理该沙化土地的义务。",
        .relatedProvision, "第6条第2款规定使用已沙化土地的治理义务。"⟩]
     methods := [.literal]
     conclusion := "凡使用土地的单位和个人负防止沙化义务；使用已经沙化土地的另负治理该沙化土地义务。"
     scopeNote := "国有土地使用权人与集体承包经营权人具体治理义务另由第25条及第39条细化。"
     externalFacts := ["是否使用土地、该土地是否已经沙化。"] },
   fun usesLand alreadyDesertified => (usesLand, usesLand.and alreadyDesertified)⟩

theorem art6_land_user_duties_iff (u d : FactStatus) :
    (art6LandUserDuties.expected u d).1 = u ∧
    ((art6LandUserDuties.expected u d).2 = .established ↔ u = .established ∧ d = .established) :=
  ⟨rfl, FactStatus.and_eq_established_iff u d⟩

@[legal_model] def art7ScienceAndCooperation :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 7) "1"
        "国家支持防沙治沙的科学研究和技术推广工作，发挥科研部门、机构在防沙治沙工作中的作用，培养防沙治沙专门技术人员，提高防沙治沙的科学技术水平。"
     supporting := [
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 7) "2"
          "国家支持开展防沙治沙的国际合作。",
        .relatedProvision, "第7条第2款支持防沙治沙国际合作。"⟩]
     methods := [.literal]
     conclusion := "防沙治沙科学研究、技术推广或国际合作均属国家支持事项。"
     scopeNote := "具体科研资金补助与税费优惠衔接第36条。"
     externalFacts := ["是否属防沙治沙科研与技术推广活动、是否属防沙治沙国际合作。"] },
   fun scienceOrTechPromo internationalCoop => scienceOrTechPromo.or internationalCoop⟩

theorem art7_support_iff (s i : FactStatus) :
    art7ScienceAndCooperation.expected s i = .established ↔
      s = .established ∨ i = .established :=
  or_est s i

/-- 第8条两档奖励：依次返回 `(表彰和奖励触发, 应当给予重奖触发)`。 -/
@[legal_model] def art8TieredRewards :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 8) "1"
        "在防沙治沙工作中作出显著成绩的单位和个人，由人民政府给予表彰和奖励；对保护和改善生态质量作出突出贡献的应当给予重奖。"
     methods := [.literal]
     conclusion := "作出显著成绩的给予表彰和奖励；对保护和改善生态质量作出突出贡献的应当给予重奖。"
     scopeNote := "显著成绩与突出贡献属外部评定事实，模型保持两档分离。"
     externalFacts := ["单位或个人主体身份、是否作出显著成绩、是否对保护改善生态质量作出突出贡献。"] },
   fun isUnitOrPerson notableAchievement outstandingEcoContribution =>
     (isUnitOrPerson.and notableAchievement, isUnitOrPerson.and outstandingEcoContribution)⟩

theorem art8_tiered_rewards_iff (u n o : FactStatus) :
    ((art8TieredRewards.expected u n o).1 = .established ↔ u = .established ∧ n = .established) ∧
    ((art8TieredRewards.expected u n o).2 = .established ↔ u = .established ∧ o = .established) :=
  ⟨FactStatus.and_eq_established_iff u n, FactStatus.and_eq_established_iff u o⟩

@[legal_model] def art9PublicEducationDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 9) "1"
        "沙化土地所在地区的各级人民政府应当组织有关部门开展防沙治沙知识的宣传教育，增强公民的防沙治沙意识，提高公民防沙治沙的能力。"
     methods := [.literal]
     conclusion := "沙化土地所在地区各级人民政府均负组织有关部门开展防沙治沙宣传教育义务。"
     scopeNote := "覆盖各级人民政府，不限于县级以上。"
     externalFacts := ["是否位于沙化土地所在地区、是否组织有关部门开展宣传教育。"] },
   fun inDesertifiedRegion organizedEducation =>
     inDesertifiedRegion.not.or organizedEducation⟩

theorem art9_education_iff (r e : FactStatus) :
    art9PublicEducationDuty.expected r e = .established ↔
      r = .negated ∨ e = .established := by
  simp only [art9PublicEducationDuty, or_est, not_est]

/-! ## 第11至13条：三级防沙治沙规划、封禁保护区划定权限边界与土地规划衔接 -/

/-- 第11条确立的三级防沙治沙规划层级。 -/
@[legal_model, legal_non_action] inductive DesertificationPlanTier where
  | national
  | provincial
  | municipalOrCounty
  deriving DecidableEq, Repr

@[legal_model] def art11PlanTiers : LegalModel (List DesertificationPlanTier) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 11) "1"
        "国务院林业草原行政主管部门会同国务院农业、水利、土地、生态环境等有关部门编制全国防沙治沙规划，报国务院批准后实施。"
     supporting := [
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 11) "2"
          "省、自治区、直辖市人民政府依据全国防沙治沙规划，编制本行政区域的防沙治沙规划，报国务院或者国务院指定的有关部门批准后实施。",
        .relatedProvision, "第11条第2款省级防沙治沙规划。"⟩,
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 11) "3"
          "沙化土地所在地区的市、县人民政府，应当依据上一级人民政府的防沙治沙规划，组织编制本行政区域的防沙治沙规划，报上一级人民政府批准后实施。",
        .relatedProvision, "第11条第3款市、县防沙治沙规划。"⟩,
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 11) "4"
          "防沙治沙规划的修改，须经原批准机关批准；未经批准，任何单位和个人不得改变防沙治沙规划。",
        .relatedProvision, "第11条第4款原批准机关修改锁。"⟩]
     methods := [.literal]
     conclusion := "防沙治沙规划分为全国、省（自治区、直辖市）、市县三级编制与报批，且规划修改一律须经原批准机关批准。"
     scopeNote := "地方规划必须以上一级规划为依据。"
     externalFacts := ["规划层级、编制主体与上位依据、批准机关及修改审批情况。"] },
   [.national, .provincial, .municipalOrCounty]⟩

@[legal_model] def art11PlanTierTerms : LegalModel.EnumerationMapping art11PlanTiers :=
  { entries := [("全国防沙治沙规划", [.national]),
                ("省、自治区、直辖市人民政府", [.provincial]),
                ("市、县人民政府", [.municipalOrCounty])] }

/-- 返回 `(规划编制与批准合规, 修改或变更规划合法)`。 -/
@[legal_model] def art11PlanningAndModification :
    LegalModel (Option DesertificationPlanTier → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art11PlanTiers.reading.source
     supporting := art11PlanTiers.reading.supporting
     methods := [.literal]
     conclusion := "省级和市县规划须依据上位规划并报对应机关批准；任何修改未经原批准机关批准即属违法变更。"
     scopeNote := "层级未明时保持未定。"
     externalFacts := ["层级、合法编制、依据上位规划、适格批准机关批准、是否修改规划及原批准机关批准。"] },
   fun tier lawfullyDrafted followsSuperior approvedByTierOrgan isModifying originalApproverApproved =>
     let enactOk := match tier with
       | some .national => lawfullyDrafted.and approvedByTierOrgan
       | some .provincial | some .municipalOrCounty =>
           FactStatus.all [lawfullyDrafted, followsSuperior, approvedByTierOrgan]
       | none => .undetermined
     let modOk := isModifying.not.or originalApproverApproved
     (enactOk, modOk)⟩

theorem art11_modification_lock_iff (t : Option DesertificationPlanTier) (d s a m o : FactStatus) :
    (art11PlanningAndModification.expected t d s a m o).2 = .established ↔
      m = .negated ∨ o = .established := by
  simp only [art11PlanningAndModification, or_est, not_est]

/-- 第11条双分量全称等式：独立锁定全国、省级、市县及层级未明四类编制批准分支与第4款修改锁。 -/
theorem art11_planning_and_modification_eq (d s a m o : FactStatus) :
    art11PlanningAndModification.expected (some .national) d s a m o =
      (d.and a, m.not.or o) ∧
    art11PlanningAndModification.expected (some .provincial) d s a m o =
      (FactStatus.all [d, s, a], m.not.or o) ∧
    art11PlanningAndModification.expected (some .municipalOrCounty) d s a m o =
      (FactStatus.all [d, s, a], m.not.or o) ∧
    art11PlanningAndModification.expected none d s a m o =
      (.undetermined, m.not.or o) :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] structure Art12ClosedZoneFacts where
  contiguousDesertifiedLand : FactStatus
  lacksTreatmentConditionsInPlanPeriod : FactStatus
  unsuitableForDevForEcology : FactStatus
  determiningPlanTier : Option DesertificationPlanTier
  deriving DecidableEq, Repr

/-- 返回 `(应当规划为封禁保护区触发, 确定封禁保护区范围之规划层级适格)`。 -/
@[legal_model] def art12ClosedProtectionZone :
    LegalModel (Art12ClosedZoneFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 12) "2"
        "在规划期内不具备治理条件的以及因保护生态的需要不宜开发利用的连片沙化土地，应当规划为沙化土地封禁保护区，实行封禁保护。沙化土地封禁保护区的范围，由全国防沙治沙规划以及省、自治区、直辖市防沙治沙规划确定。"
     supporting := [
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 12) "1"
          "编制防沙治沙规划，应当根据沙化土地所处的地理位置、土地类型、植被状况、气候和水资源状况、土地沙化程度等自然条件及其所发挥的生态、经济功能，对沙化土地实行分类保护、综合治理和合理利用。",
        .relatedProvision, "第12条第1款分类保护、综合治理与合理利用原则。"⟩]
     methods := [.literal]
     conclusion := "连片沙化土地在规划期内不具备治理条件或因保护生态不宜开发利用的，应当规划为封禁保护区；但其范围仅得由全国或省级防沙治沙规划确定，市、县规划无权单独划定。"
     scopeNote := "第22条及第38、43条的封禁保护区禁止和责任以本条依法确定的范围为前提。"
     externalFacts := ["是否连片沙化土地、两项触发条件与划定范围所依据的规划层级。"] },
   fun f =>
     let mustDesignate := f.contiguousDesertifiedLand.and
       (f.lacksTreatmentConditionsInPlanPeriod.or f.unsuitableForDevForEcology)
     let tierCompetent := match f.determiningPlanTier with
       | some .national | some .provincial => FactStatus.established
       | some .municipalOrCounty => .negated
       | none => .undetermined
     (mustDesignate, tierCompetent)⟩

/-- 第12条第2款层级权限边界定理：市、县防沙治沙规划无权单独确定沙化土地封禁保护区范围，
仅有全国规划与省级规划具备该划定权限。 -/
theorem art12_municipal_county_cannot_set_closed_zone (c l u : FactStatus) :
    (art12ClosedProtectionZone.expected ⟨c, l, u, some .municipalOrCounty⟩).2 = .negated ∧
    (art12ClosedProtectionZone.expected ⟨c, l, u, some .provincial⟩).2 = .established ∧
    (art12ClosedProtectionZone.expected ⟨c, l, u, some .national⟩).2 = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第12条双分量全称等式：同时锁定应当划为封禁保护区之触发条件及四类层级输入（含未明）的权限判定。 -/
theorem art12_closed_protection_zone_eq (f : Art12ClosedZoneFacts) :
    (art12ClosedProtectionZone.expected f).1 =
      f.contiguousDesertifiedLand.and
        (f.lacksTreatmentConditionsInPlanPeriod.or f.unsuitableForDevForEcology) ∧
    (art12ClosedProtectionZone.expected f).2 =
      (match f.determiningPlanTier with
       | some .national | some .provincial => FactStatus.established
       | some .municipalOrCounty => .negated
       | none => .undetermined) :=
  ⟨rfl, rfl⟩

@[legal_model] def art13LandUseAlignment :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 13) "1"
        "防沙治沙规划应当与土地利用总体规划相衔接；防沙治沙规划中确定的沙化土地用途，应当符合本级人民政府的土地利用总体规划。"
     methods := [.literal]
     conclusion := "防沙治沙规划须与土地利用总体规划衔接，且确定的沙化土地用途必须符合本级政府土地利用总体规划。"
     scopeNote := "两项要求并列合取。"
     externalFacts := ["规划衔接状态及沙化土地用途与本级土地利用总体规划相符状态。"] },
   fun coordinatedWithLandPlan usesConformToSameLevelLandPlan =>
     coordinatedWithLandPlan.and usesConformToSameLevelLandPlan⟩

theorem art13_alignment_iff (c u : FactStatus) :
    art13LandUseAlignment.expected c u = .established ↔
      c = .established ∧ u = .established :=
  FactStatus.and_eq_established_iff c u

/-! ## 第14、18、19条：监测报告、草原以产草量定载畜量与流域水资源保植被义务 -/

@[legal_model] structure Art14MonitoringFacts where
  isCountyOrAboveLocalDept : FactStatus
  followedTechnicalRules : FactStatus
  reportedToSameLevelGov : FactStatus
  reportedToSuperiorDept : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14LocalMonitoringDuty : LegalModel (Art14MonitoringFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 14) "2"
        "县级以上地方人民政府林业草原或者其他有关行政主管部门，应当按照土地沙化监测技术规程，对沙化土地进行监测，并将监测结果向本级人民政府及上一级林业草原或者其他有关行政主管部门报告。"
     supporting := [
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 14) "1"
          "国务院林业草原行政主管部门组织其他有关行政主管部门对全国土地沙化情况进行监测、统计和分析，并定期公布监测结果。",
        .relatedProvision, "第14条第1款国务院林草部门组织全国监测并定期公布结果。"⟩]
     methods := [.literal]
     conclusion := "县级以上地方林草或其他有关行政主管部门须按监测技术规程开展监测，并将结果双线报告本级政府及上一级主管部门。"
     scopeNote := "仅向本级政府报告而未向上一级主管部门报告（或反之）均不完整。"
     externalFacts := ["主体资格、按技术规程监测、向本级政府报告与向上一级主管部门报告状态。"] },
   fun f =>
     if f.isCountyOrAboveLocalDept = .established then
       FactStatus.all [f.followedTechnicalRules, f.reportedToSameLevelGov, f.reportedToSuperiorDept]
     else .undetermined⟩

theorem art14_dual_reporting_iff (t g s : FactStatus) :
    art14LocalMonitoringDuty.expected ⟨.established, t, g, s⟩ = .established ↔
      t = .established ∧ g = .established ∧ s = .established := by
  simp [art14LocalMonitoringDuty, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第14条全称三态等式：县级以上地方主管部门精确等于三项合取，非该主体或主体未明均返回 `.undetermined`。 -/
theorem art14_local_monitoring_eq (f : Art14MonitoringFacts) :
    art14LocalMonitoringDuty.expected f =
      if f.isCountyOrAboveLocalDept = .established then
        FactStatus.all [f.followedTechnicalRules, f.reportedToSameLevelGov, f.reportedToSuperiorDept]
      else .undetermined := rfl

@[legal_model] structure Art18GrasslandFacts where
  inGrasslandArea : FactStatus
  jointStandardFormulated : FactStatus
  /-- 实际载畜量与按产草量核定的允许载畜量上限（同口径非负整数羊单位）。 -/
  stockingAndCapacity : Option (Nat × Nat)
  deriving DecidableEq, Repr

@[legal_model] def art18CarryingCapacity : LegalModel (Art18GrasslandFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 18) "2"
        "草原实行以产草量确定载畜量的制度。由林业草原行政主管部门会同畜牧业行政主管部门负责制定载畜量的标准和有关规定，并逐级组织实施，明确责任，确保完成。"
     supporting := [
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 18) "1"
          "草原地区的地方各级人民政府，应当加强草原的管理和建设，由林业草原行政主管部门会同畜牧业行政主管部门负责指导、组织农牧民建设人工草场，控制载畜量，调整牲畜结构，改良牲畜品种，推行牲畜圈养和草场轮牧，消灭草原鼠害、虫害，保护草原植被，防止草原退化和沙化。",
        .relatedProvision, "第18条第1款规定草原地区政府控制载畜量、圈养轮牧、防鼠虫害等保护措施。"⟩]
     methods := [.literal]
     conclusion := "草原地区须由林草与畜牧部门联合制定载畜量标准，实际载畜量不得超过按产草量确定的核定载畜量（含等于上限）。"
     scopeNote := "同口径整数精确比较；缺少核定载畜量数据时保持未定。"
     externalFacts := ["是否属草原地区、是否联合制定标准及同口径实际载畜量与核定上限。"] },
   fun f =>
     let withinCap := match f.stockingAndCapacity with
       | some (actual, cap) => FactStatus.ofBool (decide (actual ≤ cap))
       | none => .undetermined
     f.inGrasslandArea.not.or (f.jointStandardFormulated.and withinCap)⟩

theorem art18_carrying_capacity_edges (c : Nat) :
    art18CarryingCapacity.expected ⟨.established, .established, some (c, c)⟩ = .established ∧
    art18CarryingCapacity.expected ⟨.established, .established, some (c + 1, c)⟩ = .negated ∧
    art18CarryingCapacity.expected ⟨.established, .established, none⟩ = .undetermined := by
  have h2 : ¬ (c + 1 ≤ c) := by omega
  simp [art18CarryingCapacity, h2, FactStatus.ofBool, FactStatus.and, FactStatus.or, FactStatus.not]

/-- 第18条全称载畜量等式与严格小于上限合规证明：
对任意草原地区事实、联合定标状态及任意自然数实际载畜量与上限（含严格小于上限如 9 ≤ 10），精确刻画不超过上限即合规。 -/
theorem art18_carrying_capacity_eq (f : Art18GrasslandFacts) :
    art18CarryingCapacity.expected f =
      f.inGrasslandArea.not.or
        (f.jointStandardFormulated.and
          (match f.stockingAndCapacity with
           | some (actual, cap) => FactStatus.ofBool (decide (actual ≤ cap))
           | none => .undetermined)) := rfl

theorem art18_carrying_capacity_range_spec (actual cap : Nat) :
    (actual ≤ cap →
      art18CarryingCapacity.expected ⟨.established, .established, some (actual, cap)⟩ = .established) ∧
    (cap < actual →
      art18CarryingCapacity.expected ⟨.established, .established, some (actual, cap)⟩ = .negated) ∧
    art18CarryingCapacity.expected ⟨.established, .established, some (9, 10)⟩ = .established := by
  refine ⟨?_, ?_, by decide⟩
  · intro h
    simp [art18CarryingCapacity, h, FactStatus.ofBool, FactStatus.and, FactStatus.or, FactStatus.not]
  · intro h
    have hnot : ¬ (actual ≤ cap) := by omega
    simp [art18CarryingCapacity, hnot, FactStatus.ofBool, FactStatus.and, FactStatus.or, FactStatus.not]

@[legal_model] structure Art19WaterForVegetationFacts where
  inDesertifiedRegion : FactStatus
  draftingWaterPlanOrSupplySchedule : FactStatus
  consideredWholeBasinVegetationWater : FactStatus
  preventsGroundwaterAndUpstreamOveruse : FactStatus
  planApproved : FactStatus
  strictlyImplemented : FactStatus
  deriving DecidableEq, Repr

/-- 返回 `(水资源规划/供水计划编制保植被合规, 经批准后严格实施合规)`。 -/
@[legal_model] def art19WaterVegetationDuty :
    LegalModel (Art19WaterForVegetationFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 19) "1"
        "沙化土地所在地区的县级以上地方人民政府水行政主管部门，应当加强流域和区域水资源的统一调配和管理，在编制流域和区域水资源开发利用规划和供水计划时，必须考虑整个流域和区域植被保护的用水需求，防止因地下水和上游水资源的过度开发利用，导致植被破坏和土地沙化。该规划和计划经批准后，必须严格实施。"
     supporting := [
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 19) "2"
          "沙化土地所在地区的地方各级人民政府应当节约用水，发展节水型农牧业和其他产业。",
        .relatedProvision, "第19条第2款规定沙化土地所在地区地方各级政府节水义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "沙化土地所在地区县级以上水行政主管部门编制流域/区域水资源规划与供水计划时，必须统筹整个流域和区域植被保护用水需求并防地下水和上游过度开发，且经批准后必须严格实施。"
     scopeNote := "与《水法》第21条第2款干旱半干旱地区生态用水、第30条合理流量水位义务直接呼应。"
     externalFacts := ["是否沙化土地地区、是否处于编制规划/供水计划阶段、植被用水统筹、防过度开发及批后严格实施状态。"] },
   fun f =>
     let planOk := (f.inDesertifiedRegion.and f.draftingWaterPlanOrSupplySchedule).not.or
       (f.consideredWholeBasinVegetationWater.and f.preventsGroundwaterAndUpstreamOveruse)
     let execOk := (f.inDesertifiedRegion.and f.planApproved).not.or f.strictlyImplemented
     (planOk, execOk)⟩

theorem art19_water_vegetation_iff (f : Art19WaterForVegetationFacts) :
    ((art19WaterVegetationDuty.expected f).1 = .established ↔
      (f.inDesertifiedRegion = .negated ∨ f.draftingWaterPlanOrSupplySchedule = .negated) ∨
      (f.consideredWholeBasinVegetationWater = .established ∧
       f.preventsGroundwaterAndUpstreamOveruse = .established)) ∧
    ((art19WaterVegetationDuty.expected f).2 = .established ↔
      (f.inDesertifiedRegion = .negated ∨ f.planApproved = .negated) ∨
      f.strictlyImplemented = .established) := by
  have hneg : ∀ a b : FactStatus, a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  constructor
  · simp only [art19WaterVegetationDuty, or_est, not_est, hneg, FactStatus.and_eq_established_iff]
  · simp only [art19WaterVegetationDuty, or_est, not_est, hneg]

/-! ## 匿名回归核验 -/

example :
    (art6LandUserDuties.expected .established .negated) = (.established, .negated) ∧
    (art6LandUserDuties.expected .established .established) = (.established, .established) ∧
    (art8TieredRewards.expected .established .established .negated) = (.established, .negated) := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art1_purpose_negated_iff (f : Art1Goal → FactStatus) :
    art1PurposeCheck.expected f = .negated ↔
      f .preventDesertification = .negated ∨
      f .treatDesertifiedLand = .negated ∨
      f .safeguardEcologicalSecurity = .negated ∨
      f .sustainableDevelopment = .negated := by
  simp [art1PurposeCheck, art1Goals, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art3_all_principles_negated_iff (f : Art3Principle → FactStatus) :
    art3PrincipleCompliance.expected f = .negated ↔
      ∃ p ∈ art3Principles.expected, f p = .negated := by
  simp only [art3PrincipleCompliance, FactStatus.all_eq_negated_iff, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hneg⟩
    exact ⟨p, hp, hneg⟩
  · rintro ⟨p, hp, hneg⟩
    exact ⟨f p, ⟨p, hp, rfl⟩, hneg⟩

theorem art5_coordination_negated_iff (f w c : FactStatus) :
    art5DepartmentCoordination.expected f w c = .negated ↔
      f = .negated ∨ w = .negated ∨ c = .negated := by
  simp [art5DepartmentCoordination, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art6_land_user_duties_negated_iff (u d : FactStatus) :
    (art6LandUserDuties.expected u d).1 = u ∧
    ((art6LandUserDuties.expected u d).2 = .negated ↔ u = .negated ∨ d = .negated) := by
  refine ⟨rfl, ?_⟩
  simp [art6LandUserDuties, FactStatus.and_eq_negated_iff]

theorem art7_support_negated_iff (s i : FactStatus) :
    art7ScienceAndCooperation.expected s i = .negated ↔ s = .negated ∧ i = .negated := by
  simp [art7ScienceAndCooperation, FactStatus.or_eq_negated_iff]

theorem art8_tiered_rewards_negated_iff (u n o : FactStatus) :
    ((art8TieredRewards.expected u n o).1 = .negated ↔ u = .negated ∨ n = .negated) ∧
    ((art8TieredRewards.expected u n o).2 = .negated ↔ u = .negated ∨ o = .negated) := by
  simp [art8TieredRewards, FactStatus.and_eq_negated_iff]

theorem art9_education_negated_iff (r e : FactStatus) :
    art9PublicEducationDuty.expected r e = .negated ↔ r = .established ∧ e = .negated := by
  simp [art9PublicEducationDuty, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art13_alignment_negated_iff (c u : FactStatus) :
    art13LandUseAlignment.expected c u = .negated ↔ c = .negated ∨ u = .negated := by
  simp [art13LandUseAlignment, FactStatus.and_eq_negated_iff]

theorem art19_water_vegetation_negated_iff (f : Art19WaterForVegetationFacts) :
    ((art19WaterVegetationDuty.expected f).1 = .negated ↔
      f.inDesertifiedRegion = .established ∧
      f.draftingWaterPlanOrSupplySchedule = .established ∧
      (f.consideredWholeBasinVegetationWater = .negated ∨
       f.preventsGroundwaterAndUpstreamOveruse = .negated)) ∧
    ((art19WaterVegetationDuty.expected f).2 = .negated ↔
      f.inDesertifiedRegion = .established ∧
      f.planApproved = .established ∧
      f.strictlyImplemented = .negated) := by
  simp [art19WaterVegetationDuty, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, and_assoc]

end CnLaw.Semantics.Ecology.DesertificationControl.GovernanceAndPlanning
