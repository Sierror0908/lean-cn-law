import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitutional.Legislation.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国立法法》地方性法规、自治条例和单行条例（第80至81条、第83至90条）

对应 2023 年第二次修正文本（2023-03-13 修正，2023-03-15 施行，语料 `corpus/legislation_law.md`）。
本模块建模第四章第一节尚未覆盖的九条（第80、83至90条）并补充第81条设区的市地方性法规报批审查
期限程序模型与边界反例证明（第81条事项范围与第82条先行立法已由 `CompetenceReview` 覆盖）：
- **第81条报批期限不对称反例（反隐藏冲突）**：第81条第1款对省、自治区人大常委会“认为不抵触”情形
  设定明确的四个公历月批准期限（采用 `CnLaw.Kernel.TimePeriod`），但对“认为相抵触”情形未设定不批准
  决定期限（第81条第2款亦仅就同省政府规章抵触要求“作出处理决定”而无期限），本模块忠实建模两分支
  并证明抵触分支无静默法定终结期限（待法学复核定性）。
- **第84至85条**：经济特区法规（全国人大授权）、浦东新区法规（全国人大常委会授权）、海南自由贸易港
  法规（法律规定）三类授权路径及民族自治地方自治条例/单行条例分级报批与变通三道红线。
- **第86至90条**：特别重大事项大会通过保留、程序转致与统一审议报告、四类公布公告规则、地方公报
  标准文本及地方基层立法联系点。
-/
namespace CnLaw.Semantics.Constitutional.LegislationLaw.LocalLegislation

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Constitutional.Legislation.Editions
open CnLaw.Semantics.OrganizationAuthority

/-! ## 第80条：省级地方性法规制定权与不抵触前提 -/

@[legal_model] structure ProvincialRegulationFacts where
  enactedByProvincialPeopleCongressOrStandingCommittee : FactStatus
  fitsLocalConditionsAndActualNeeds : FactStatus
  noConflictWithConstitutionLawAdminReg : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art80ProvincialLocalRegulation :
    LegalModel (ProvincialRegulationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 80) "1"
       "省、自治区、直辖市的人民代表大会及其常务委员会根据本行政区域的具体情况和实际需要，在不同宪法、法律、行政法规相抵触的前提下，可以制定地方性法规。"
     methods := [.literal]
     conclusion := "省级人大及其常委会制定地方性法规须符合本行政区域具体情况和实际需要，且不同宪法、法律、行政法规相抵触。"
     scopeNote := "不受第81条第1款设区的市四方面事项范围限制；法律保留事项另见第11条与第82条第2款。"
     externalFacts := ["主体资格、地方具体情况与实际需要、是否同上位法相抵触。"] },
   fun f => FactStatus.all [f.enactedByProvincialPeopleCongressOrStandingCommittee,
     f.fitsLocalConditionsAndActualNeeds, f.noConflictWithConstitutionLawAdminReg]⟩

theorem art80_conflict_with_superior_law_blocks (p n : FactStatus) :
    art80ProvincialLocalRegulation.expected ⟨p, n, .negated⟩ = .negated := by
  cases p <;> cases n <;> decide

/-! ## 第81条：设区的市地方性法规报批四个月批准期限与抵触分支无期限反例 -/

/-- 第81条第1款省、自治区人大常委会合法性审查的法定结论类型。 -/
@[legal_model, legal_non_action] inductive LegalityReviewFinding where
  | noConflict
  | conflictWithSuperiorNorm
  deriving DecidableEq, Repr

@[legal_model] def legalityReviewFindings : LegalModel (List LegalityReviewFinding) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 81) "1"
       "设区的市的人民代表大会及其常务委员会根据本市的具体情况和实际需要，在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下，可以对城乡建设与管理、生态文明建设、历史文化保护、基层治理等方面的事项制定地方性法规，法律对设区的市制定地方性法规的事项另有规定的，从其规定。设区的市的地方性法规须报省、自治区的人民代表大会常务委员会批准后施行。省、自治区的人民代表大会常务委员会对报请批准的地方性法规，应当对其合法性进行审查，认为同宪法、法律、行政法规和本省、自治区的地方性法规不抵触的，应当在四个月内予以批准。"
     methods := [.literal]
     conclusion := "第81条第1款以“认为同宪法、法律、行政法规和本省、自治区的地方性法规不抵触”作为四个月批准义务的触发条件，与“相抵触”形成二分。"
     scopeNote := "同省政府规章抵触情形另见第81条第2款。" },
   [.noConflict, .conflictWithSuperiorNorm]⟩

@[legal_model] def legalityReviewFindingTerms :
    LegalModel.EnumerationMapping legalityReviewFindings :=
  { entries := [
      ("不抵触", [.noConflict]),
      ("相抵触", [.conflictWithSuperiorNorm])
    ] }

/-- 第81条第1款报批决定法定期限：仅“认为不抵触”分支存在自报批日起四个公历月
（`Ymd.addMonthsClamped? 4`）的明文批准期限；“认为相抵触”分支法条原文未设定不批准决定的法定终结期限，
忠实返回 `none`（反隐藏冲突铁律，不擅自补造四个月不批准期限）。 -/
@[legal_model] def art81ApprovalDecisionDeadline :
    LegalModel (Ymd → LegalityReviewFinding → Option Ymd) :=
  ⟨{ source := legalityReviewFindings.reading.source
     methods := [.literal]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 81) "2"
       "省、自治区的人民代表大会常务委员会在对报请批准的设区的市的地方性法规进行审查时，发现其同本省、自治区的人民政府的规章相抵触的，应当作出处理决定。",
       .relatedProvision, "第2款对同省政府规章抵触亦仅要求作出处理决定而未设定具体期限。"⟩]
     conclusion := "认为不抵触时法定期限为报批日加四个公历月（无对应日取月末）；认为相抵触时原文无不批准决定的法定终结期限（返回 none）。"
     scopeNote := "揭示第81条批准与不批准分支期限不对称的程序悬置风险，待法学专家定性（立法技术瑕疵或由地方立法条例填补的解释空白）。"
     assumptions := ["报批起算日须为有效公历日期；不作节假日顺延。"]
     externalFacts := ["省人大常委会收到报请批准之日及合法性审查初步结论。"] },
   fun submissionDate finding => match finding with
     | .noConflict => submissionDate.addMonthsClamped? 4
     | .conflictWithSuperiorNorm => none⟩

/-- 第81条报批期限不对称反例定理：任一有效报批日起，不抵触分支必有四个公历月的明确批准届满日，
而认为与上位法相抵触分支在立法法原文中无任何法定终结期限（`none`），程序可被无限期搁置。 -/
theorem art81_conflict_branch_has_no_statutory_deadline (sub : Ymd) (lim : Ymd)
    (hadd : sub.addMonthsClamped? 4 = some lim) :
    art81ApprovalDecisionDeadline.expected sub .noConflict = some lim ∧
    art81ApprovalDecisionDeadline.expected sub .conflictWithSuperiorNorm = none := by
  simp [art81ApprovalDecisionDeadline, hadd]

example : art81ApprovalDecisionDeadline.expected ⟨2024, 10, 31⟩ .noConflict = some ⟨2025, 2, 28⟩ ∧
    art81ApprovalDecisionDeadline.expected ⟨2024, 10, 31⟩ .conflictWithSuperiorNorm = none := by decide

/-- 第81条第3至5款：非豁免设区的市与自治州分步启动及既有较大市法规继续有效规则。 -/
@[legal_model] structure CityPhasingAndGrandfatherFacts where
  isProvincialCapitalSezOrApprovedLargerCity : Bool
  provincialNpcscFixedStartTime : FactStatus
  filedWithNpcscAndStateCouncil : FactStatus
  isPreExistingOutsideScope : Bool
  deriving DecidableEq, Repr

/-- 第81条第3至5款返回 `(具备启动制定资格, 既有超范围地方性法规继续有效)`。 -/
@[legal_model] def art81PhasingAndGrandfathering :
    LegalModel (CityPhasingAndGrandfatherFacts → FactStatus × FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 81) "3"
       "除省、自治区的人民政府所在地的市，经济特区所在地的市和国务院已经批准的较大的市以外，其他设区的市开始制定地方性法规的具体步骤和时间，由省、自治区的人民代表大会常务委员会综合考虑本省、自治区所辖的设区的市的人口数量、地域面积、经济社会发展情况以及立法需求、立法能力等因素确定，并报全国人民代表大会常务委员会和国务院备案。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 81) "4"
         "自治州的人民代表大会及其常务委员会可以依照本条第一款规定行使设区的市制定地方性法规的职权。自治州开始制定地方性法规的具体步骤和时间，依照前款规定确定。",
         .relatedProvision, "第4款规定自治州比照设区的市行使职权并依第3款确定启动步骤和时间。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 81) "5"
         "省、自治区的人民政府所在地的市，经济特区所在地的市和国务院已经批准的较大的市已经制定的地方性法规，涉及本条第一款规定事项范围以外的，继续有效。",
         .relatedProvision, "第5款确立原三类城市既有超范围地方性法规继续有效。"⟩]
     conclusion := "原三类城市直接具备启动资格且既有超范围法规继续有效；其余设区的市及自治州须由省级人大常委会确定启动时间并报全国人大常委会和国务院备案。"
     scopeNote := "仅核对启动步骤与存量继续有效规则，具体法规仍须个案报批。"
     externalFacts := ["城市类别、省级启动时间决定与双备案状态、是否属既有超范围法规。"] },
   fun f =>
     let startOk :=
       if f.isProvincialCapitalSezOrApprovedLargerCity then .established
       else f.provincialNpcscFixedStartTime.and f.filedWithNpcscAndStateCouncil
     let grandfathered :=
       FactStatus.ofBool (f.isProvincialCapitalSezOrApprovedLargerCity && f.isPreExistingOutsideScope)
     (startOk, grandfathered)⟩

theorem art81_non_exempt_city_needs_schedule_and_filing (s fl : FactStatus) (old : Bool) :
    (art81PhasingAndGrandfathering.expected ⟨false, s, fl, old⟩).1 = .established ↔
      s = .established ∧ fl = .established := by
  simp [art81PhasingAndGrandfathering, FactStatus.and_eq_established_iff]

/-! ## 第83条：区域协同立法 -/

@[legal_model] structure RegionalCoordinatedLegislationFacts where
  provincialOrMunicipalOrPrefectureLegislature : FactStatus
  regionalCoordinatedDevelopmentNeed : FactStatus
  enactedCollaboratively : FactStatus
  appliedWithinOwnOrDesignatedRegion : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art83RegionalCoordinatedLegislation :
    LegalModel (RegionalCoordinatedLegislationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 83) "1"
       "省、自治区、直辖市和设区的市、自治州的人民代表大会及其常务委员会根据区域协调发展的需要，可以协同制定地方性法规，在本行政区域或者有关区域内实施。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 83) "2"
       "省、自治区、直辖市和设区的市、自治州可以建立区域协同立法工作机制。",
       .relatedProvision, "第2款规定可建立区域协同立法工作机制。"⟩]
     conclusion := "省级与设区的市、自治州人大及其常委会可根据区域协调发展需要协同制定地方性法规，并在本行政区域或有关区域内实施。"
     scopeNote := "协同制定仍须各自履行相应级别的法定通过、批准及备案程序。"
     externalFacts := ["参与主体资格、区域协调发展需要、协同制定状态及实施地域范围。"] },
   fun f => FactStatus.all [f.provincialOrMunicipalOrPrefectureLegislature,
     f.regionalCoordinatedDevelopmentNeed, f.enactedCollaboratively,
     f.appliedWithinOwnOrDesignatedRegion]⟩

theorem art83_regional_legislation_conjunction (p n c r : FactStatus) :
    art83RegionalCoordinatedLegislation.expected ⟨p, n, c, r⟩ = .established ↔
      p = .established ∧ n = .established ∧ c = .established ∧ r = .established := by
  cases p <;> cases n <;> cases c <;> cases r <;> decide

/-! ## 第84条：经济特区法规、浦东新区法规与海南自由贸易港法规 -/

@[legal_model, legal_non_action] inductive SpecialAuthorizedLocalReg where
  | specialEconomicZone
  | pudongNewArea
  | hainanFreeTradePort
  deriving DecidableEq, Repr

@[legal_model] def specialAuthorizedLocalRegs : LegalModel (List SpecialAuthorizedLocalReg) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 84) "1"
       "经济特区所在地的省、市的人民代表大会及其常务委员会根据全国人民代表大会的授权决定，制定法规，在经济特区范围内实施。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 84) "2"
         "上海市人民代表大会及其常务委员会根据全国人民代表大会常务委员会的授权决定，制定浦东新区法规，在浦东新区实施。",
         .relatedProvision, "第2款规定上海市人大及其常委会依全国人大常委会授权制定浦东新区法规。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 84) "3"
         "海南省人民代表大会及其常务委员会根据法律规定，制定海南自由贸易港法规，在海南自由贸易港范围内实施。",
         .relatedProvision, "第3款规定海南省人大及其常委会依法律规定制定海南自由贸易港法规。"⟩]
     conclusion := "第84条区分三类特殊授权法规，其上位授权来源分别为全国人大授权决定、全国人大常委会授权决定及法律直接规定，且均限各自特定区域实施。"
     scopeNote := "备案时均须说明变通情况（见第109条第5项）。" },
   [.specialEconomicZone, .pudongNewArea, .hainanFreeTradePort]⟩

@[legal_model] def specialAuthorizedLocalRegTerms :
    LegalModel.EnumerationMapping specialAuthorizedLocalRegs :=
  { entries := [
      ("经济特区", [.specialEconomicZone]),
      ("浦东新区法规", [.pudongNewArea]),
      ("海南自由贸易港法规", [.hainanFreeTradePort])
    ] }

@[legal_model] structure Art84AuthorizedRegFacts where
  kind : SpecialAuthorizedLocalReg
  hasNpcAuthorizationDecision : FactStatus
  hasNpcscAuthorizationDecision : FactStatus
  hasStatutoryAuthorization : FactStatus
  appliedOnlyInDesignatedZone : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art84SpecialAuthorizedRegValid :
    LegalModel (Art84AuthorizedRegFacts → FactStatus) :=
  ⟨{ source := specialAuthorizedLocalRegs.reading.source
     methods := [.literal, .systematic]
     supporting := specialAuthorizedLocalRegs.reading.supporting
     conclusion := "经济特区法规须全国人大授权决定，浦东新区法规须全国人大常委会授权决定，海南自贸港法规须法律规定，且均须限定在对应特区/新区/自贸港范围内实施。"
     scopeNote := "三类授权来源彼此不可混用。"
     externalFacts := ["授权来源核定状态及法规实施地域范围。"] },
   fun f =>
     let authOk := match f.kind with
       | .specialEconomicZone => f.hasNpcAuthorizationDecision
       | .pudongNewArea => f.hasNpcscAuthorizationDecision
       | .hainanFreeTradePort => f.hasStatutoryAuthorization
     authOk.and f.appliedOnlyInDesignatedZone⟩

theorem art84_distinct_authorization_bases (zone : FactStatus) :
    art84SpecialAuthorizedRegValid.expected ⟨.specialEconomicZone, .negated, .established, .established, zone⟩ = .negated ∧
    art84SpecialAuthorizedRegValid.expected ⟨.pudongNewArea, .established, .negated, .established, zone⟩ = .negated ∧
    art84SpecialAuthorizedRegValid.expected ⟨.hainanFreeTradePort, .established, .established, .negated, zone⟩ = .negated := by
  cases zone <;> decide

/-! ## 第85条：自治条例和单行条例的分级批准生效与变通三道红线 -/

@[legal_model, legal_non_action] inductive EthnicAutonomousTier where
  | autonomousRegion
  | autonomousPrefecture
  | autonomousCounty
  deriving DecidableEq, Repr

@[legal_model] def ethnicAutonomousTiers : LegalModel (List EthnicAutonomousTier) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 85) "1"
       "民族自治地方的人民代表大会有权依照当地民族的政治、经济和文化的特点，制定自治条例和单行条例。自治区的自治条例和单行条例，报全国人民代表大会常务委员会批准后生效。自治州、自治县的自治条例和单行条例，报省、自治区、直辖市的人民代表大会常务委员会批准后生效。"
     methods := [.literal]
     conclusion := "自治区级报全国人大常委会批准生效；自治州、自治县级报省级人大常委会批准生效。"
     scopeNote := "仅民族自治地方的人民代表大会（而非其常委会）有权制定自治条例和单行条例。" },
   [.autonomousRegion, .autonomousPrefecture, .autonomousCounty]⟩

@[legal_model] def ethnicAutonomousTierTerms :
    LegalModel.EnumerationMapping ethnicAutonomousTiers :=
  { entries := [
      ("自治区", [.autonomousRegion]),
      ("自治州", [.autonomousPrefecture]),
      ("自治县", [.autonomousCounty])
    ] }

@[legal_model] structure AutonomousRegulationFacts where
  tier : EthnicAutonomousTier
  enactedByAutonomousPeoplesCongress : FactStatus
  approvedByNpcsc : FactStatus
  approvedByProvincialNpcsc : FactStatus
  adaptsLawOrAdminReg : Bool
  contravenesBasicPrinciples : FactStatus
  adaptsConstitutionOrAutonomyLaw : FactStatus
  adaptsEthnicSpecificProvisions : FactStatus
  deriving DecidableEq, Repr

/-- 第85条：分级报批生效，且依法作出变通规定时不得触碰三道禁止红线。 -/
@[legal_model] def art85AutonomousRegulationValid :
    LegalModel (AutonomousRegulationFacts → FactStatus) :=
  ⟨{ source := ethnicAutonomousTiers.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 85) "2"
       "自治条例和单行条例可以依照当地民族的特点，对法律和行政法规的规定作出变通规定，但不得违背法律或者行政法规的基本原则，不得对宪法和民族区域自治法的规定以及其他有关法律、行政法规专门就民族自治地方所作的规定作出变通规定。",
       .relatedProvision, "第2款设定变通规定的三项禁止边界。"⟩]
     conclusion := "须由民族自治地方人民代表大会制定、经对应层级常委会批准生效；若含变通规定，须同时不违背法律或行政法规基本原则、不变通宪法与民族区域自治法、不变通专门就民族自治地方所作规定。"
     scopeNote := "违反本条第2款的撤销权限归属见第108条第1、2项。"
     externalFacts := ["制定主体、批准机关批准状态、是否含变通及三项红线审查结果。"] },
   fun f =>
     let approvalOk := match f.tier with
       | .autonomousRegion => f.approvedByNpcsc
       | .autonomousPrefecture | .autonomousCounty => f.approvedByProvincialNpcsc
     let adaptOk :=
       if f.adaptsLawOrAdminReg then
         FactStatus.all [f.contravenesBasicPrinciples.not,
           f.adaptsConstitutionOrAutonomyLaw.not,
           f.adaptsEthnicSpecificProvisions.not]
       else .established
     FactStatus.all [f.enactedByAutonomousPeoplesCongress, approvalOk, adaptOk]⟩

theorem art85_three_adaptation_red_lines (t : EthnicAutonomousTier) (a1 a2 b1 b2 : FactStatus) :
    art85AutonomousRegulationValid.expected ⟨t, .established, a1, a2, true, .established, b1, b2⟩ = .negated ∧
    art85AutonomousRegulationValid.expected ⟨t, .established, a1, a2, true, b1, .established, b2⟩ = .negated ∧
    art85AutonomousRegulationValid.expected ⟨t, .established, a1, a2, true, b1, b2, .established⟩ = .negated := by
  cases t <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

/-! ## 第86至90条：特别重大事项大会通过、程序转致、四类公布公告、公报标准文本与地方联系点 -/

@[legal_model] def art86MajorLocalMatterReservedToCongress :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 86) "1"
       "规定本行政区域特别重大事项的地方性法规，应当由人民代表大会通过。"
     methods := [.literal]
     conclusion := "涉及本行政区域特别重大事项的地方性法规必须由本级人民代表大会通过，不得由常委会替代通过。"
     scopeNote := "非特别重大事项可由本级人大常委会通过。"
     externalFacts := ["是否属于本行政区域特别重大事项、是否由人民代表大会通过。"] },
   fun isMajorMatter passedByPeoplesCongress => isMajorMatter.not.or passedByPeoplesCongress⟩

theorem art86_major_matter_cannot_bypass_plenary :
    art86MajorLocalMatterReservedToCongress.expected .established .negated = .negated ∧
    art86MajorLocalMatterReservedToCongress.expected .established .established = .established ∧
    art86MajorLocalMatterReservedToCongress.expected .negated .negated = .established := by
  exact ⟨rfl, rfl, rfl⟩

@[legal_model] structure LocalProcedureFacts where
  prescribedBySameLevelPeoplesCongress : FactStatus
  conformsToLocalOrganicLawAndCh2Ref : FactStatus
  unifiedDeliberationBodySubmittedReportAndDraft : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art87LocalLegislativeProcedure : LegalModel (LocalProcedureFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 87) "1"
       "地方性法规案、自治条例和单行条例案的提出、审议和表决程序，根据中华人民共和国地方各级人民代表大会和地方各级人民政府组织法，参照本法第二章第二节、第三节、第五节的规定，由本级人民代表大会规定。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 87) "2"
       "地方性法规草案由负责统一审议的机构提出审议结果的报告和草案修改稿。",
       .relatedProvision, "第2款设定统一审议机构提出审议结果报告和草案修改稿的强制要求。"⟩]
     conclusion := "地方立法程序由本级人大依法规定，且地方性法规草案必须由负责统一审议的机构提出审议结果报告和草案修改稿。"
     scopeNote := "仅核对总体程序授权与统一审议报告要件。"
     externalFacts := ["本级人大立法程序规定、上位法参照符合性及统一审议报告提交状态。"] },
   fun f => FactStatus.all [f.prescribedBySameLevelPeoplesCongress,
     f.conformsToLocalOrganicLawAndCh2Ref,
     f.unifiedDeliberationBodySubmittedReportAndDraft]⟩

theorem art87_unified_deliberation_report_required (p c : FactStatus) :
    art87LocalLegislativeProcedure.expected ⟨p, c, .negated⟩ = .negated := by
  cases p <;> cases c <;> decide

/-- 第88条四类地方性法规及自治/单行条例的法定公告公布主体。 -/
@[legal_model, legal_non_action] inductive LocalNormOrigin where
  | provincialCongress
  | provincialStandingCommittee
  | municipalOrPrefectureLocalReg
  | autonomousOrSeparateReg
  deriving DecidableEq, Repr

@[legal_model] def localNormOrigins : LegalModel (List LocalNormOrigin) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 88) "1"
       "省、自治区、直辖市的人民代表大会制定的地方性法规由大会主席团发布公告予以公布。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 88) "2"
         "省、自治区、直辖市的人民代表大会常务委员会制定的地方性法规由常务委员会发布公告予以公布。",
         .relatedProvision, "第2款：省级人大常委会制定。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 88) "3"
         "设区的市、自治州的人民代表大会及其常务委员会制定的地方性法规报经批准后，由设区的市、自治州的人民代表大会常务委员会发布公告予以公布。",
         .relatedProvision, "第3款：设区的市、自治州地方性法规报经批准后公布。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 88) "4"
         "自治条例和单行条例报经批准后，分别由自治区、自治州、自治县的人民代表大会常务委员会发布公告予以公布。",
         .relatedProvision, "第4款：自治条例和单行条例报经批准后公布。"⟩]
     conclusion := "四类地方规范须分别由对应的大会主席团或本级人大常委会发布公告公布，后两类须以报经批准为前置条件。"
     scopeNote := "均采用发布公告形式，不使用行政命令或主席令。" },
   [.provincialCongress, .provincialStandingCommittee,
    .municipalOrPrefectureLocalReg, .autonomousOrSeparateReg]⟩

@[legal_model] def localNormOriginTerms : LegalModel.EnumerationMapping localNormOrigins :=
  { entries := [
      ("省、自治区、直辖市的人民代表大会制定的地方性法规", [.provincialCongress]),
      ("省、自治区、直辖市的人民代表大会常务委员会制定的地方性法规", [.provincialStandingCommittee]),
      ("设区的市、自治州的人民代表大会及其常务委员会制定的地方性法规", [.municipalOrPrefectureLocalReg]),
      ("自治条例和单行条例", [.autonomousOrSeparateReg])
    ] }

@[legal_model, legal_non_action] inductive LocalAnnouncementIssuer where
  | congressPresidium
  | sameLevelStandingCommittee
  deriving DecidableEq, Repr

@[legal_model] def localAnnouncementIssuers : LegalModel (List LocalAnnouncementIssuer) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 88) "1"
       "省、自治区、直辖市的人民代表大会制定的地方性法规由大会主席团发布公告予以公布。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 88) "2"
       "省、自治区、直辖市的人民代表大会常务委员会制定的地方性法规由常务委员会发布公告予以公布。",
       .relatedProvision, "第2款常务委员会发布公告。"⟩]
     conclusion := "省级大会制定的由大会主席团发布公告；其余三类均由本级常务委员会发布公告。"
     scopeNote := "仅区分大会主席团与常务委员会两类公告发布机关。" },
   [.congressPresidium, .sameLevelStandingCommittee]⟩

@[legal_model] def localAnnouncementIssuerTerms :
    LegalModel.EnumerationMapping localAnnouncementIssuers :=
  { entries := [("大会主席团", [.congressPresidium]), ("常务委员会", [.sameLevelStandingCommittee])] }

@[legal_model] def art88LocalPromulgationValid :
    LegalModel (LocalNormOrigin → LocalAnnouncementIssuer → FactStatus → FactStatus) :=
  ⟨{ source := localNormOrigins.reading.source
     methods := [.literal, .systematic]
     supporting := localNormOrigins.reading.supporting
     conclusion := "省级大会制定须由大会主席团公告；其余三类须由本级常委会公告，且设区市/自治州地方性法规及自治/单行条例必须先报经批准。"
     scopeNote := "未经批准提前发布公告不符合第88条第3、4款。"
     externalFacts := ["是否已报经法定上级机关批准。"] },
   fun origin issuer priorApprovalObtained => match origin with
     | .provincialCongress => FactStatus.ofBool (issuer == .congressPresidium)
     | .provincialStandingCommittee => FactStatus.ofBool (issuer == .sameLevelStandingCommittee)
     | .municipalOrPrefectureLocalReg | .autonomousOrSeparateReg =>
         (FactStatus.ofBool (issuer == .sameLevelStandingCommittee)).and priorApprovalObtained⟩

theorem art88_approval_required_before_municipal_or_autonomous_announcement (a : FactStatus) :
    art88LocalPromulgationValid.expected .provincialCongress .congressPresidium a = .established ∧
    art88LocalPromulgationValid.expected .municipalOrPrefectureLocalReg .sameLevelStandingCommittee .negated = .negated ∧
    art88LocalPromulgationValid.expected .autonomousOrSeparateReg .sameLevelStandingCommittee .negated = .negated := by
  exact ⟨rfl, rfl, rfl⟩

@[legal_model, legal_non_action] inductive LocalPublicationMedium where
  | localNpcscGazette
  | npcWebsite
  | localNpcWebsite
  | regionalNewspaper
  deriving DecidableEq, Repr

@[legal_model] def localPublicationMedia : LegalModel (List LocalPublicationMedium) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 89) "1"
       "地方性法规、自治条例和单行条例公布后，其文本以及草案的说明、审议结果报告等，应当及时在本级人民代表大会常务委员会公报和中国人大网、本地方人民代表大会网站以及在本行政区域范围内发行的报纸上刊载。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 89) "2"
       "在常务委员会公报上刊登的地方性法规、自治条例和单行条例文本为标准文本。",
       .relatedProvision, "第2款确立本级常委会公报文本的标准文本地位。"⟩]
     conclusion := "须在四类法定载体刊载，且以本级常务委员会公报刊登文本为标准文本。"
     scopeNote := "2023年修法新增中国人大网刊载要求。" },
   [.localNpcscGazette, .npcWebsite, .localNpcWebsite, .regionalNewspaper]⟩

@[legal_model] def localPublicationMediumTerms :
    LegalModel.EnumerationMapping localPublicationMedia :=
  { entries := [
      ("本级人民代表大会常务委员会公报", [.localNpcscGazette]),
      ("中国人大网", [.npcWebsite]),
      ("本地方人民代表大会网站", [.localNpcWebsite]),
      ("在本行政区域范围内发行的报纸", [.regionalNewspaper])
    ] }

@[legal_model] def art89IsStandardText : LegalModel (LocalPublicationMedium → Bool) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 89) "2"
       "在常务委员会公报上刊登的地方性法规、自治条例和单行条例文本为标准文本。"
     methods := [.literal]
     conclusion := "仅本级常务委员会公报刊登的地方性法规、自治条例和单行条例文本为标准文本。"
     scopeNote := "其余三类载体用于公开传播。" },
   fun m => m == .localNpcscGazette⟩

theorem art89_only_local_gazette_is_standard (m : LocalPublicationMedium) :
    art89IsStandardText.expected m = true ↔ m = .localNpcscGazette := by
  cases m <;> decide

@[legal_model] structure LocalOutreachFacts where
  establishedByProvincialOrMunicipalNpcsc : FactStatus
  actualNeedPresent : FactStatus
  gathersLocalDraftOpinions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art90LocalGrassrootsOutreach : LegalModel (LocalOutreachFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 90) "1"
       "省、自治区、直辖市和设区的市、自治州的人民代表大会常务委员会根据实际需要设立基层立法联系点，深入听取基层群众和有关方面对地方性法规、自治条例和单行条例草案的意见。"
     methods := [.literal]
     conclusion := "享有地方立法权的省级及设区的市、自治州人大常委会根据实际需要设立基层立法联系点。"
     scopeNote := "与第70条全国人大常委会工作机构联系点制度相呼应。"
     externalFacts := ["设立主体层级、实际需要及听取意见职能落实情况。"] },
   fun f => FactStatus.all [f.establishedByProvincialOrMunicipalNpcsc,
     f.actualNeedPresent, f.gathersLocalDraftOpinions]⟩

theorem art90_local_outreach_conjunction (e n g : FactStatus) :
    art90LocalGrassrootsOutreach.expected ⟨e, n, g⟩ = .established ↔
      e = .established ∧ n = .established ∧ g = .established := by
  cases e <;> cases n <;> cases g <;> decide

/-! ## NormVerify 逐条类型化对照投影（第80至90条）

本节使用 `CnLaw.Kernel.LegalModel.Builders` 为第四章第一节地方性法规、自治条例和单行条例
全部十一条（含与 `CompetenceReview` 互补的第82条，共 35 条 `CnLawNational.N.Constitutional.S035` 记录）
建立逐条 `LegalModel`、`EnumerationMapping` 与 `@[norm_projection]`。第82条第1款使用
`joinPrintedLines := true`；第81条第1、3款及第87条第2款中上游 `S035` 结构字段漏抽的原文片段
仅作原文忠实映射，不构造虚假结构化投影。
-/

/-- 第80至84条地方性法规权限与先行立法 NormVerify 要素枚举。 -/
@[legal_model, legal_non_action] inductive LocalLegStage1NormClause where
  | art80ProvincialLocalReg
  | art81MunicipalFourDomains
  | art81MunicipalApprovalRequired
  | art81ProvincialLegalityReview
  | art81ReviewWordThink
  | art81FourMonthApproveNoConflict
  | art81HigherLawHierarchyOmitted
  | art81ConflictWithProvincialRuleDecision
  | art81StepScheduleMain
  | art81StepScheduleConfirmAndFile
  | art81StepScheduleFiveFactorsOmitted
  | art81AutonomousPrefectureSamePower
  | art81AutonomousPrefectureStepSchedule
  | art81LegacyMunicipalRegContinuesValid
  | art82MattersTwoCategories
  | art82AdvanceLocalLegislation
  | art82ConflictingProvisionInvalid
  | art82TimelyAmendOrRepealDuty
  | art82MunicipalLimitedToArt81
  | art82NoRepetitiveProvisions
  | art83RegionalCoordinatedLegislation
  | art83RegionalCoordinationMechanism
  | art84SezLegislation
  | art84PudongNewAreaLegislation
  | art84HainanFtpLegislation
  deriving DecidableEq, Repr

/-- 第85至90条民族自治条例、审议程序、公布与联系点 NormVerify 要素枚举。 -/
@[legal_model, legal_non_action] inductive LocalLegStage2NormClause where
  | art85AutonomousLegislationPower
  | art85AutonomousRegionApproval
  | art85AutonomousPrefectureCountyApproval
  | art85AdaptationPermission
  | art85AdaptationRedLinesProhibition
  | art86MajorMatterPlenaryPassage
  | art87LocalLegislationProcedure
  | art87UnifiedDeliberationReport
  | art87LocalDraftSubjectOmitted
  | art88ProvincialPlenaryAnnouncement
  | art88ProvincialScAnnouncement
  | art88MunicipalPrefectureAnnouncement
  | art88AutonomousRegAnnouncement
  | art89MultiChannelPublication
  | art89LocalGazetteStandardText
  | art90LocalGrassrootsOutreach
  deriving DecidableEq, Repr

@[legal_model] def art80ProvincialNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 80) "1"
      "省、自治区、直辖市的人民代表大会及其常务委员会根据本行政区域的具体情况和实际需要，在不同宪法、法律、行政法规相抵触的前提下，可以制定地方性法规。")
    "第80条省级人大及其常委会制定地方性法规权限。" "对应 `S035` 第80条第1款。" [.art80ProvincialLocalReg]
@[legal_model] def art80ProvincialNormMapping : LegalModel.EnumerationMapping art80ProvincialNorm :=
  art80ProvincialNorm.mapSingle
    "省、自治区、直辖市的人民代表大会及其常务委员会根据本行政区域的具体情况和实际需要，在不同宪法、法律、行政法规相抵触的前提下，可以制定地方性法规"
@[norm_projection] def art80ProvincialNormProjection : LegalModel.EnumerationProjection art80ProvincialNorm :=
  art80ProvincialNormMapping.statement .authority "省、自治区、直辖市的人民代表大会及其常务委员会"
    (prerequisites := ["根据本行政区域的具体情况和实际需要", "在不同宪法、法律、行政法规相抵触的前提下"])
    (decode := art80ProvincialNormMapping.decodeWrapped
      "省、自治区、直辖市的人民代表大会及其常务委员会根据本行政区域的具体情况和实际需要，在不同宪法、法律、行政法规相抵触的前提下，可以" "")

@[legal_model] def art81P1DomainsNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 81) "1"
      "设区的市的人民代表大会及其常务委员会根据本市的具体情况和实际需要，在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下，可以对城乡建设与管理、生态文明建设、历史文化保护、基层治理等方面的事项制定地方性法规，法律对设区的市制定地方性法规的事项另有规定的，从其规定。")
    "第81条第1款第1句设区的市四大领域地方性法规权限及法律另有规定例外。" "对应 `S035` 第81条第1款第1条记录。"
    [.art81MunicipalFourDomains]
@[legal_model] def art81P1DomainsNormMapping : LegalModel.EnumerationMapping art81P1DomainsNorm :=
  art81P1DomainsNorm.mapSingle
    "设区的市的人民代表大会及其常务委员会根据本市的具体情况和实际需要，在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下，可以对城乡建设与管理、生态文明建设、历史文化保护、基层治理等方面的事项制定地方性法规，法律对设区的市制定地方性法规的事项另有规定的，从其规定"
@[norm_projection] def art81P1DomainsNormProjection : LegalModel.EnumerationProjection art81P1DomainsNorm :=
  art81P1DomainsNormMapping.statement .authority "设区的市的人民代表大会及其常务委员会"
    (prerequisites := ["根据本市的具体情况和实际需要", "在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下"])
    (exceptions := ["法律对设区的市制定地方性法规的事项另有规定的，从其规定"])
    (decode := art81P1DomainsNormMapping.decodeWrapped
      "设区的市的人民代表大会及其常务委员会根据本市的具体情况和实际需要，在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下，可以"
      "，法律对设区的市制定地方性法规的事项另有规定的，从其规定")

@[legal_model] def art81P1ApprovalNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 81) "1"
      "设区的市的地方性法规须报省、自治区的人民代表大会常务委员会批准后施行。")
    "第81条第1款第2句设区的市地方性法规须报省级人大常委会批准后施行。" "对应 `S035` 第81条第1款第2条记录。"
    [.art81MunicipalApprovalRequired]
@[legal_model] def art81P1ApprovalNormMapping : LegalModel.EnumerationMapping art81P1ApprovalNorm :=
  art81P1ApprovalNorm.mapSingle "设区的市的地方性法规须报省、自治区的人民代表大会常务委员会批准后施行"
@[norm_projection] def art81P1ApprovalNormProjection : LegalModel.EnumerationProjection art81P1ApprovalNorm :=
  art81P1ApprovalNormMapping.statement .procedure "设区的市的人民代表大会及其常务委员会"
    (decode := art81P1ApprovalNormMapping.decode)

@[legal_model] def art81P1ReviewNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 81) "1"
      "省、自治区的人民代表大会常务委员会对报请批准的地方性法规，应当对其合法性进行审查，认为同宪法、法律、行政法规和本省、自治区的地方性法规不抵触的，应当在四个月内予以批准。")
    "第81条第1款第3句省级人大常委会合法性审查与四个月批准期限（上位法列举由 `S035` 缩略，另行映射）。"
    "对应 `S035` 第81条第1款第3条记录。"
    [.art81ProvincialLegalityReview, .art81ReviewWordThink, .art81FourMonthApproveNoConflict]
@[legal_model] def art81P1ReviewNormMapping : LegalModel.EnumerationMapping art81P1ReviewNorm :=
  art81P1ReviewNorm.mapAtoms [
    ("省、自治区的人民代表大会常务委员会对报请批准的地方性法规，应当对其合法性进行审查", .art81ProvincialLegalityReview),
    ("认为", .art81ReviewWordThink),
    ("不抵触的，应当在四个月内予以批准", .art81FourMonthApproveNoConflict)
  ]
@[norm_projection] def art81P1ReviewNormProjection : LegalModel.EnumerationProjection art81P1ReviewNorm :=
  art81P1ReviewNormMapping.statement .duty "省、自治区的人民代表大会常务委员会"
    (prerequisites := ["报请批准的地方性法规"])
    (proceduralTiming := some "四个月内")
    (decode := fun text => do
      guard (text == "对报请批准的地方性法规进行合法性审查，认为不抵触的应当在四个月内予以批准")
      let a ← art81P1ReviewNormMapping.decode "省、自治区的人民代表大会常务委员会对报请批准的地方性法规，应当对其合法性进行审查"
      let b ← art81P1ReviewNormMapping.decode "认为"
      let c ← art81P1ReviewNormMapping.decode "不抵触的，应当在四个月内予以批准"
      return a ++ b ++ c)

@[legal_model] def art81P1HierarchyUnextracted : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal art81P1ReviewNorm.reading.source
    "第81条第1款第3句不抵触参照的上位法清单（上游 `S035` 缩略为「认为不抵触」）。" "仅作原文忠实映射。"
    [.art81HigherLawHierarchyOmitted]
@[legal_model] def art81P1HierarchyUnextractedMapping :
    LegalModel.EnumerationMapping art81P1HierarchyUnextracted :=
  art81P1HierarchyUnextracted.mapSingle "同宪法、法律、行政法规和本省、自治区的地方性法规"

@[legal_model] def art81P2ConflictRuleNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 81) "2"
      "省、自治区的人民代表大会常务委员会在对报请批准的设区的市的地方性法规进行审查时，发现其同本省、自治区的人民政府的规章相抵触的，应当作出处理决定。")
    "第81条第2款审查发现同省级政府规章相抵触时应当作出处理决定。" "对应 `S035` 第81条第2款。"
    [.art81ConflictWithProvincialRuleDecision]
@[legal_model] def art81P2ConflictRuleNormMapping : LegalModel.EnumerationMapping art81P2ConflictRuleNorm :=
  art81P2ConflictRuleNorm.mapSingle
    "省、自治区的人民代表大会常务委员会在对报请批准的设区的市的地方性法规进行审查时，发现其同本省、自治区的人民政府的规章相抵触的，应当作出处理决定"
@[norm_projection] def art81P2ConflictRuleNormProjection : LegalModel.EnumerationProjection art81P2ConflictRuleNorm :=
  art81P2ConflictRuleNormMapping.statement .duty "省、自治区的人民代表大会常务委员会"
    (prerequisites := ["在对报请批准的设区的市的地方性法规进行审查时"])
    (decode := art81P2ConflictRuleNormMapping.decodeExact
      "发现报请批准的设区的市的地方性法规同本省、自治区的人民政府的规章相抵触的，应当作出处理决定"
      "省、自治区的人民代表大会常务委员会在对报请批准的设区的市的地方性法规进行审查时，发现其同本省、自治区的人民政府的规章相抵触的，应当作出处理决定")

@[legal_model] def art81P3ScheduleNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 81) "3"
      "除省、自治区的人民政府所在地的市，经济特区所在地的市和国务院已经批准的较大的市以外，其他设区的市开始制定地方性法规的具体步骤和时间，由省、自治区的人民代表大会常务委员会综合考虑本省、自治区所辖的设区的市的人口数量、地域面积、经济社会发展情况以及立法需求、立法能力等因素确定，并报全国人民代表大会常务委员会和国务院备案。")
    "第81条第3款其他设区的市开始制定地方性法规具体步骤与时间确定及备案（五项考量因素由 `S035` 漏抽，另行映射）。"
    "对应 `S035` 第81条第3款。"
    [.art81StepScheduleMain, .art81StepScheduleConfirmAndFile]
@[legal_model] def art81P3ScheduleNormMapping : LegalModel.EnumerationMapping art81P3ScheduleNorm :=
  art81P3ScheduleNorm.mapAtoms [
    ("除省、自治区的人民政府所在地的市，经济特区所在地的市和国务院已经批准的较大的市以外，其他设区的市开始制定地方性法规的具体步骤和时间", .art81StepScheduleMain),
    ("确定，并报全国人民代表大会常务委员会和国务院备案", .art81StepScheduleConfirmAndFile)
  ]
@[norm_projection] def art81P3ScheduleNormProjection : LegalModel.EnumerationProjection art81P3ScheduleNorm :=
  art81P3ScheduleNormMapping.statement .procedure "省、自治区的人民代表大会常务委员会"
    (prerequisites := ["除省、自治区的人民政府所在地的市，经济特区所在地的市和国务院已经批准的较大的市以外", "其他设区的市"])
    (decode := fun text => do
      guard (text == "确定其他设区的市开始制定地方性法规的具体步骤和时间，并报全国人民代表大会常务委员会和国务院备案")
      let a ← art81P3ScheduleNormMapping.decode
        "除省、自治区的人民政府所在地的市，经济特区所在地的市和国务院已经批准的较大的市以外，其他设区的市开始制定地方性法规的具体步骤和时间"
      let b ← art81P3ScheduleNormMapping.decode "确定，并报全国人民代表大会常务委员会和国务院备案"
      return a ++ b)

@[legal_model] def art81P3FactorsUnextracted : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal art81P3ScheduleNorm.reading.source
    "第81条第3款人口数量、地域面积、经济社会发展情况、立法需求与立法能力五项考量因素（上游 `S035` 漏抽）。"
    "仅作原文忠实映射，不构造虚假投影。"
    [.art81StepScheduleFiveFactorsOmitted]
@[legal_model] def art81P3FactorsUnextractedMapping : LegalModel.EnumerationMapping art81P3FactorsUnextracted :=
  art81P3FactorsUnextracted.mapSingle
    "由省、自治区的人民代表大会常务委员会综合考虑本省、自治区所辖的设区的市的人口数量、地域面积、经济社会发展情况以及立法需求、立法能力等因素"

@[legal_model] def art81P4PowerNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 81) "4"
      "自治州的人民代表大会及其常务委员会可以依照本条第一款规定行使设区的市制定地方性法规的职权。")
    "第81条第4款前句自治州行使设区的市地方性法规职权。" "对应 `S035` 第81条第4款第1条记录。"
    [.art81AutonomousPrefectureSamePower]
@[legal_model] def art81P4PowerNormMapping : LegalModel.EnumerationMapping art81P4PowerNorm :=
  art81P4PowerNorm.mapSingle "自治州的人民代表大会及其常务委员会可以依照本条第一款规定行使设区的市制定地方性法规的职权"
@[norm_projection] def art81P4PowerNormProjection : LegalModel.EnumerationProjection art81P4PowerNorm :=
  art81P4PowerNormMapping.statement .authority "自治州的人民代表大会及其常务委员会"
    (decode := art81P4PowerNormMapping.decodeWrapped "自治州的人民代表大会及其常务委员会可以" "")

@[legal_model] def art81P4ScheduleNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 81) "4"
      "自治州开始制定地方性法规的具体步骤和时间，依照前款规定确定。")
    "第81条第4款后句自治州开始制定地方性法规具体步骤与时间确定。" "对应 `S035` 第81条第4款第2条记录。"
    [.art81AutonomousPrefectureStepSchedule]
@[legal_model] def art81P4ScheduleNormMapping : LegalModel.EnumerationMapping art81P4ScheduleNorm :=
  art81P4ScheduleNorm.mapSingle "自治州开始制定地方性法规的具体步骤和时间，依照前款规定确定"
@[norm_projection] def art81P4ScheduleNormProjection : LegalModel.EnumerationProjection art81P4ScheduleNorm :=
  art81P4ScheduleNormMapping.statement .procedure "自治州"
    (decode := art81P4ScheduleNormMapping.decodeWrapped "自治州" "")

@[legal_model] def art81P5LegacyNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 81) "5"
      "省、自治区的人民政府所在地的市，经济特区所在地的市和国务院已经批准的较大的市已经制定的地方性法规，涉及本条第一款规定事项范围以外的，继续有效。")
    "第81条第5款既有较大的市原制定范围外地方性法规继续有效。" "对应 `S035` 第81条第5款。"
    [.art81LegacyMunicipalRegContinuesValid]
@[legal_model] def art81P5LegacyNormMapping : LegalModel.EnumerationMapping art81P5LegacyNorm :=
  art81P5LegacyNorm.mapSingle
    "省、自治区的人民政府所在地的市，经济特区所在地的市和国务院已经批准的较大的市已经制定的地方性法规，涉及本条第一款规定事项范围以外的，继续有效"
@[norm_projection] def art81P5LegacyNormProjection : LegalModel.EnumerationProjection art81P5LegacyNorm :=
  art81P5LegacyNormMapping.statement .effect
    "省、自治区的人民政府所在地的市，经济特区所在地的市和国务院已经批准的较大的市已经制定的地方性法规"
    (decode := art81P5LegacyNormMapping.decodeWrapped
      "省、自治区的人民政府所在地的市，经济特区所在地的市和国务院已经批准的较大的市已经制定的地方性法规，" "")

@[legal_model] def art82P1MattersNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 82) "1"
      "地方性法规可以就下列事项作出规定：\n（一）为执行法律、行政法规的规定，需要根据本行政区域的实际情况作具体规定的事项；\n（二）属于地方性事务需要制定地方性法规的事项。")
    "第82条第1款地方性法规两类法定事项（启用 `joinPrintedLines` 覆盖两项正文）。" "对应 `S035` 第82条第1款。"
    [.art82MattersTwoCategories]
@[legal_model] def art82P1MattersNormMapping : LegalModel.EnumerationMapping art82P1MattersNorm :=
  art82P1MattersNorm.mapSingle
    "地方性法规可以就下列事项作出规定：\n（一）为执行法律、行政法规的规定，需要根据本行政区域的实际情况作具体规定的事项；\n（二）属于地方性事务需要制定地方性法规的事项"
@[norm_projection] def art82P1MattersNormProjection : LegalModel.EnumerationProjection art82P1MattersNorm :=
  art82P1MattersNormMapping.statement .authority "地方性法规制定机关"
    (joinPrintedLines := true)
    (decode := art82P1MattersNormMapping.decodeExact
      "就为执行法律、行政法规的规定需要根据本行政区域的实际情况作具体规定的事项，以及属于地方性事务需要制定地方性法规的事项作出规定"
      "地方性法规可以就下列事项作出规定：\n（一）为执行法律、行政法规的规定，需要根据本行政区域的实际情况作具体规定的事项；\n（二）属于地方性事务需要制定地方性法规的事项")

@[legal_model] def art82P2AdvanceNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 82) "2"
      "除本法第十一条规定的事项外，其他事项国家尚未制定法律或者行政法规的，省、自治区、直辖市和设区的市、自治州根据本地方的具体情况和实际需要，可以先制定地方性法规。")
    "第82条第2款第1句非法律保留事项先行制定地方性法规权限。" "对应 `S035` 第82条第2款第1条记录。"
    [.art82AdvanceLocalLegislation]
@[legal_model] def art82P2AdvanceNormMapping : LegalModel.EnumerationMapping art82P2AdvanceNorm :=
  art82P2AdvanceNorm.mapSingle
    "除本法第十一条规定的事项外，其他事项国家尚未制定法律或者行政法规的，省、自治区、直辖市和设区的市、自治州根据本地方的具体情况和实际需要，可以先制定地方性法规"
@[norm_projection] def art82P2AdvanceNormProjection : LegalModel.EnumerationProjection art82P2AdvanceNorm :=
  art82P2AdvanceNormMapping.statement .authority "省、自治区、直辖市和设区的市、自治州"
    (prerequisites := ["国家尚未制定法律或者行政法规"])
    (exceptions := ["本法第十一条规定的事项"])
    (decode := art82P2AdvanceNormMapping.decodeExact
      "对除本法第十一条规定的事项外，其他事项国家尚未制定法律或者行政法规的，根据本地方的具体情况和实际需要，可以先制定地方性法规"
      "除本法第十一条规定的事项外，其他事项国家尚未制定法律或者行政法规的，省、自治区、直辖市和设区的市、自治州根据本地方的具体情况和实际需要，可以先制定地方性法规")

@[legal_model] def art82P2InvalidNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 82) "2"
      "在国家制定的法律或者行政法规生效后，地方性法规同法律或者行政法规相抵触的规定无效，制定机关应当及时予以修改或者废止。")
    "第82条第2款第2句上位法生效后相抵触规定无效效果（后半句修废义务由 `art82P2AmendDutyNorm` 单独对照）。"
    "对应 `S035` 第82条第2款第2条记录。"
    [.art82ConflictingProvisionInvalid]
@[legal_model] def art82P2InvalidNormMapping : LegalModel.EnumerationMapping art82P2InvalidNorm :=
  art82P2InvalidNorm.mapSingle "在国家制定的法律或者行政法规生效后，地方性法规同法律或者行政法规相抵触的规定无效"
@[norm_projection] def art82P2InvalidNormProjection : LegalModel.EnumerationProjection art82P2InvalidNorm :=
  art82P2InvalidNormMapping.statement .effect "地方性法规"
    (prerequisites := ["在国家制定的法律或者行政法规生效后"])
    (decode := art82P2InvalidNormMapping.decodeWrapped "在国家制定的法律或者行政法规生效后，地方性法规" "")

@[legal_model] def art82P2AmendDutyNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 82) "2" "制定机关应当及时予以修改或者废止。")
    "第82条第2款第2句后半句制定机关及时修改或者废止义务。" "对应 `S035` 第82条第2款第3条记录。"
    [.art82TimelyAmendOrRepealDuty]
@[legal_model] def art82P2AmendDutyNormMapping : LegalModel.EnumerationMapping art82P2AmendDutyNorm :=
  art82P2AmendDutyNorm.mapSingle "制定机关应当及时予以修改或者废止"
@[norm_projection] def art82P2AmendDutyNormProjection : LegalModel.EnumerationProjection art82P2AmendDutyNorm :=
  art82P2AmendDutyNormMapping.statement .duty "制定机关"
    (prerequisites := ["地方性法规同法律或者行政法规相抵触的规定无效"])
    (proceduralTiming := some "及时")
    (decode := art82P2AmendDutyNormMapping.decodeWrapped "制定机关应当" "")

@[legal_model] def art82P3MunicipalLimitNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 82) "3"
      "设区的市、自治州根据本条第一款、第二款制定地方性法规，限于本法第八十一条第一款规定的事项。")
    "第82条第3款设区的市、自治州立法限于第81条第1款事项。" "对应 `S035` 第82条第3款。"
    [.art82MunicipalLimitedToArt81]
@[legal_model] def art82P3MunicipalLimitNormMapping : LegalModel.EnumerationMapping art82P3MunicipalLimitNorm :=
  art82P3MunicipalLimitNorm.mapSingle "设区的市、自治州根据本条第一款、第二款制定地方性法规，限于本法第八十一条第一款规定的事项"
@[norm_projection] def art82P3MunicipalLimitNormProjection : LegalModel.EnumerationProjection art82P3MunicipalLimitNorm :=
  art82P3MunicipalLimitNormMapping.statement .duty "设区的市、自治州"
    (decode := art82P3MunicipalLimitNormMapping.decodeWrapped "设区的市、自治州" "")

@[legal_model] def art82P4NoRepeatNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 82) "4"
      "制定地方性法规，对上位法已经明确规定的内容，一般不作重复性规定。")
    "第82条第4款对上位法明确规定内容一般不作重复性规定。" "对应 `S035` 第82条第4款。" [.art82NoRepetitiveProvisions]
@[legal_model] def art82P4NoRepeatNormMapping : LegalModel.EnumerationMapping art82P4NoRepeatNorm :=
  art82P4NoRepeatNorm.mapSingle "制定地方性法规，对上位法已经明确规定的内容，一般不作重复性规定"
@[norm_projection] def art82P4NoRepeatNormProjection : LegalModel.EnumerationProjection art82P4NoRepeatNorm :=
  art82P4NoRepeatNormMapping.statement .duty "地方性法规制定机关"
    (prerequisites := ["制定地方性法规"])
    (decode := art82P4NoRepeatNormMapping.decodeWrapped "制定地方性法规，" "")

@[legal_model] def art83P1CoordNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 83) "1"
      "省、自治区、直辖市和设区的市、自治州的人民代表大会及其常务委员会根据区域协调发展的需要，可以协同制定地方性法规，在本行政区域或者有关区域内实施。")
    "第83条第1款区域协同制定地方性法规权限。" "对应 `S035` 第83条第1款。" [.art83RegionalCoordinatedLegislation]
@[legal_model] def art83P1CoordNormMapping : LegalModel.EnumerationMapping art83P1CoordNorm :=
  art83P1CoordNorm.mapSingle
    "省、自治区、直辖市和设区的市、自治州的人民代表大会及其常务委员会根据区域协调发展的需要，可以协同制定地方性法规，在本行政区域或者有关区域内实施"
@[norm_projection] def art83P1CoordNormProjection : LegalModel.EnumerationProjection art83P1CoordNorm :=
  art83P1CoordNormMapping.statement .authority "省、自治区、直辖市和设区的市、自治州的人民代表大会及其常务委员会"
    (prerequisites := ["根据区域协调发展的需要"])
    (decode := art83P1CoordNormMapping.decodeWrapped
      "省、自治区、直辖市和设区的市、自治州的人民代表大会及其常务委员会根据区域协调发展的需要，可以" "")

@[legal_model] def art83P2MechanismNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 83) "2"
      "省、自治区、直辖市和设区的市、自治州可以建立区域协同立法工作机制。")
    "第83条第2款建立区域协同立法工作机制权限。" "对应 `S035` 第83条第2款。" [.art83RegionalCoordinationMechanism]
@[legal_model] def art83P2MechanismNormMapping : LegalModel.EnumerationMapping art83P2MechanismNorm :=
  art83P2MechanismNorm.mapSingle "省、自治区、直辖市和设区的市、自治州可以建立区域协同立法工作机制"
@[norm_projection] def art83P2MechanismNormProjection : LegalModel.EnumerationProjection art83P2MechanismNorm :=
  art83P2MechanismNormMapping.statement .authority "省、自治区、直辖市和设区的市、自治州"
    (decode := art83P2MechanismNormMapping.decodeWrapped "省、自治区、直辖市和设区的市、自治州可以" "")

@[legal_model] def art84P1SezNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 84) "1"
      "经济特区所在地的省、市的人民代表大会及其常务委员会根据全国人民代表大会的授权决定，制定法规，在经济特区范围内实施。")
    "第84条第1款经济特区法规授权制定与实施范围。" "对应 `S035` 第84条第1款。" [.art84SezLegislation]
@[legal_model] def art84P1SezNormMapping : LegalModel.EnumerationMapping art84P1SezNorm :=
  art84P1SezNorm.mapSingle "经济特区所在地的省、市的人民代表大会及其常务委员会根据全国人民代表大会的授权决定，制定法规，在经济特区范围内实施"
@[norm_projection] def art84P1SezNormProjection : LegalModel.EnumerationProjection art84P1SezNorm :=
  art84P1SezNormMapping.statement .authority "经济特区所在地的省、市的人民代表大会及其常务委员会"
    (prerequisites := ["根据全国人民代表大会的授权决定"])
    (territorialScope := some "经济特区范围内")
    (decode := art84P1SezNormMapping.decodeWrapped "经济特区所在地的省、市的人民代表大会及其常务委员会" "")

@[legal_model] def art84P2PudongNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 84) "2"
      "上海市人民代表大会及其常务委员会根据全国人民代表大会常务委员会的授权决定，制定浦东新区法规，在浦东新区实施。")
    "第84条第2款浦东新区法规授权制定与实施范围。" "对应 `S035` 第84条第2款。" [.art84PudongNewAreaLegislation]
@[legal_model] def art84P2PudongNormMapping : LegalModel.EnumerationMapping art84P2PudongNorm :=
  art84P2PudongNorm.mapSingle "上海市人民代表大会及其常务委员会根据全国人民代表大会常务委员会的授权决定，制定浦东新区法规，在浦东新区实施"
@[norm_projection] def art84P2PudongNormProjection : LegalModel.EnumerationProjection art84P2PudongNorm :=
  art84P2PudongNormMapping.statement .authority "上海市人民代表大会及其常务委员会"
    (prerequisites := ["根据全国人民代表大会常务委员会的授权决定"])
    (territorialScope := some "浦东新区")
    (decode := art84P2PudongNormMapping.decodeWrapped "上海市人民代表大会及其常务委员会" "")

@[legal_model] def art84P3HainanNorm : LegalModel (List LocalLegStage1NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 84) "3"
      "海南省人民代表大会及其常务委员会根据法律规定，制定海南自由贸易港法规，在海南自由贸易港范围内实施。")
    "第84条第3款海南自由贸易港法规制定与实施范围。" "对应 `S035` 第84条第3款。" [.art84HainanFtpLegislation]
@[legal_model] def art84P3HainanNormMapping : LegalModel.EnumerationMapping art84P3HainanNorm :=
  art84P3HainanNorm.mapSingle "海南省人民代表大会及其常务委员会根据法律规定，制定海南自由贸易港法规，在海南自由贸易港范围内实施"
@[norm_projection] def art84P3HainanNormProjection : LegalModel.EnumerationProjection art84P3HainanNorm :=
  art84P3HainanNormMapping.statement .authority "海南省人民代表大会及其常务委员会"
    (prerequisites := ["根据法律规定"])
    (territorialScope := some "海南自由贸易港范围内")
    (decode := art84P3HainanNormMapping.decodeWrapped "海南省人民代表大会及其常务委员会" "")

@[legal_model] def art85P1PowerNorm : LegalModel (List LocalLegStage2NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 85) "1"
      "民族自治地方的人民代表大会有权依照当地民族的政治、经济和文化的特点，制定自治条例和单行条例。")
    "第85条第1款第1句民族自治地方人大制定自治条例和单行条例权限。" "对应 `S035` 第85条第1款第1条记录。"
    [.art85AutonomousLegislationPower]
@[legal_model] def art85P1PowerNormMapping : LegalModel.EnumerationMapping art85P1PowerNorm :=
  art85P1PowerNorm.mapSingle "民族自治地方的人民代表大会有权依照当地民族的政治、经济和文化的特点，制定自治条例和单行条例"
@[norm_projection] def art85P1PowerNormProjection : LegalModel.EnumerationProjection art85P1PowerNorm :=
  art85P1PowerNormMapping.statement .authority "民族自治地方的人民代表大会"
    (prerequisites := ["依照当地民族的政治、经济和文化的特点"])
    (territorialScope := some "民族自治地方")
    (decode := art85P1PowerNormMapping.decodeWrapped "民族自治地方的人民代表大会有权依照当地民族的政治、经济和文化的特点，" "")

@[legal_model] def art85P1RegionApproveNorm : LegalModel (List LocalLegStage2NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 85) "1"
      "自治区的自治条例和单行条例，报全国人民代表大会常务委员会批准后生效。")
    "第85条第1款第2句自治区自治条例和单行条例报全国人大常委会批准生效。" "对应 `S035` 第85条第1款第2条记录。"
    [.art85AutonomousRegionApproval]
@[legal_model] def art85P1RegionApproveNormMapping : LegalModel.EnumerationMapping art85P1RegionApproveNorm :=
  art85P1RegionApproveNorm.mapSingle "自治区的自治条例和单行条例，报全国人民代表大会常务委员会批准后生效"
@[norm_projection] def art85P1RegionApproveNormProjection : LegalModel.EnumerationProjection art85P1RegionApproveNorm :=
  art85P1RegionApproveNormMapping.statement .procedure "自治区的人民代表大会"
    (territorialScope := some "自治区")
    (proceduralTiming := some "报批准后")
    (decode := art85P1RegionApproveNormMapping.decodeExact
      "自治条例和单行条例报全国人民代表大会常务委员会批准后生效"
      "自治区的自治条例和单行条例，报全国人民代表大会常务委员会批准后生效")

@[legal_model] def art85P1PrefCountyApproveNorm : LegalModel (List LocalLegStage2NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 85) "1"
      "自治州、自治县的自治条例和单行条例，报省、自治区、直辖市的人民代表大会常务委员会批准后生效。")
    "第85条第1款第3句自治州、自治县自治条例和单行条例报省级人大常委会批准生效。" "对应 `S035` 第85条第1款第3条记录。"
    [.art85AutonomousPrefectureCountyApproval]
@[legal_model] def art85P1PrefCountyApproveNormMapping : LegalModel.EnumerationMapping art85P1PrefCountyApproveNorm :=
  art85P1PrefCountyApproveNorm.mapSingle "自治州、自治县的自治条例和单行条例，报省、自治区、直辖市的人民代表大会常务委员会批准后生效"
@[norm_projection] def art85P1PrefCountyApproveNormProjection : LegalModel.EnumerationProjection art85P1PrefCountyApproveNorm :=
  art85P1PrefCountyApproveNormMapping.statement .procedure "自治州、自治县的人民代表大会"
    (territorialScope := some "自治州、自治县")
    (proceduralTiming := some "报批准后")
    (decode := art85P1PrefCountyApproveNormMapping.decodeExact
      "自治条例和单行条例报省、自治区、直辖市的人民代表大会常务委员会批准后生效"
      "自治州、自治县的自治条例和单行条例，报省、自治区、直辖市的人民代表大会常务委员会批准后生效")

@[legal_model] def art85P2AdaptNorm : LegalModel (List LocalLegStage2NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 85) "2"
      "自治条例和单行条例可以依照当地民族的特点，对法律和行政法规的规定作出变通规定")
    "第85条第2款前半句变通规定许可。" "对应 `S035` 第85条第2款第1条记录。" [.art85AdaptationPermission]
@[legal_model] def art85P2AdaptNormMapping : LegalModel.EnumerationMapping art85P2AdaptNorm :=
  art85P2AdaptNorm.mapSingle "自治条例和单行条例可以依照当地民族的特点，对法律和行政法规的规定作出变通规定"
@[norm_projection] def art85P2AdaptNormProjection : LegalModel.EnumerationProjection art85P2AdaptNorm :=
  art85P2AdaptNormMapping.statement .permission "自治条例和单行条例"
    (prerequisites := ["依照当地民族的特点"])
    (decode := art85P2AdaptNormMapping.decodeWrapped "自治条例和单行条例可以依照当地民族的特点，" "")

@[legal_model] def art85P2RedLinesNorm : LegalModel (List LocalLegStage2NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 85) "2"
      "但不得违背法律或者行政法规的基本原则，不得对宪法和民族区域自治法的规定以及其他有关法律、行政法规专门就民族自治地方所作的规定作出变通规定。")
    "第85条第2款后半句变通规定三项禁止红线。" "对应 `S035` 第85条第2款第2条记录。" [.art85AdaptationRedLinesProhibition]
@[legal_model] def art85P2RedLinesNormMapping : LegalModel.EnumerationMapping art85P2RedLinesNorm :=
  art85P2RedLinesNorm.mapSingle
    "但不得违背法律或者行政法规的基本原则，不得对宪法和民族区域自治法的规定以及其他有关法律、行政法规专门就民族自治地方所作的规定作出变通规定"
@[norm_projection] def art85P2RedLinesNormProjection : LegalModel.EnumerationProjection art85P2RedLinesNorm :=
  art85P2RedLinesNormMapping.statement .prohibition "自治条例和单行条例"
    (decode := art85P2RedLinesNormMapping.decodeWrapped "但" "")

@[legal_model] def art86MajorNorm : LegalModel (List LocalLegStage2NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 86) "1"
      "规定本行政区域特别重大事项的地方性法规，应当由人民代表大会通过。")
    "第86条特别重大事项地方性法规须由本级人大通过。" "对应 `S035` 第86条第1款。" [.art86MajorMatterPlenaryPassage]
@[legal_model] def art86MajorNormMapping : LegalModel.EnumerationMapping art86MajorNorm :=
  art86MajorNorm.mapSingle "规定本行政区域特别重大事项的地方性法规，应当由人民代表大会通过"
@[norm_projection] def art86MajorNormProjection : LegalModel.EnumerationProjection art86MajorNorm :=
  art86MajorNormMapping.statement .duty "人民代表大会"
    (prerequisites := ["规定本行政区域特别重大事项的地方性法规"])
    (decode := art86MajorNormMapping.decodeExact
      "通过规定本行政区域特别重大事项的地方性法规" "规定本行政区域特别重大事项的地方性法规，应当由人民代表大会通过")

@[legal_model] def art87P1ProcNorm : LegalModel (List LocalLegStage2NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 87) "1"
      "地方性法规案、自治条例和单行条例案的提出、审议和表决程序，根据中华人民共和国地方各级人民代表大会和地方各级人民政府组织法，参照本法第二章第二节、第三节、第五节的规定，由本级人民代表大会规定。")
    "第87条第1款地方性法规与自治条例案提出审议表决程序由本级人大规定。" "对应 `S035` 第87条第1款。"
    [.art87LocalLegislationProcedure]
@[legal_model] def art87P1ProcNormMapping : LegalModel.EnumerationMapping art87P1ProcNorm :=
  art87P1ProcNorm.mapSingle
    "地方性法规案、自治条例和单行条例案的提出、审议和表决程序，根据中华人民共和国地方各级人民代表大会和地方各级人民政府组织法，参照本法第二章第二节、第三节、第五节的规定，由本级人民代表大会规定"
@[norm_projection] def art87P1ProcNormProjection : LegalModel.EnumerationProjection art87P1ProcNorm :=
  art87P1ProcNormMapping.statement .procedure "本级人民代表大会"
    (prerequisites := ["根据中华人民共和国地方各级人民代表大会和地方各级人民政府组织法，参照本法第二章第二节、第三节、第五节的规定"])
    (decode := art87P1ProcNormMapping.decodeExact
      "规定地方性法规案、自治条例和单行条例案的提出、审议和表决程序"
      "地方性法规案、自治条例和单行条例案的提出、审议和表决程序，根据中华人民共和国地方各级人民代表大会和地方各级人民政府组织法，参照本法第二章第二节、第三节、第五节的规定，由本级人民代表大会规定")

@[legal_model] def art87P2ReportNorm : LegalModel (List LocalLegStage2NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 87) "2"
      "地方性法规草案由负责统一审议的机构提出审议结果的报告和草案修改稿。")
    "第87条第2款负责统一审议的机构提出审议结果报告和草案修改稿（主语「地方性法规草案由」由 `S035` 漏抽，另行映射）。"
    "对应 `S035` 第87条第2款。"
    [.art87UnifiedDeliberationReport]
@[legal_model] def art87P2ReportNormMapping : LegalModel.EnumerationMapping art87P2ReportNorm :=
  art87P2ReportNorm.mapSingle "负责统一审议的机构提出审议结果的报告和草案修改稿"
@[norm_projection] def art87P2ReportNormProjection : LegalModel.EnumerationProjection art87P2ReportNorm :=
  art87P2ReportNormMapping.statement .procedure "负责统一审议的机构"
    (decode := art87P2ReportNormMapping.decodeWrapped "负责统一审议的机构" "")

@[legal_model] def art87P2DraftSubjectUnextracted : LegalModel (List LocalLegStage2NormClause) :=
  LegalModel.literal art87P2ReportNorm.reading.source
    "第87条第2款「地方性法规草案由」宾语限定（上游 `S035` 结构字段漏抽）。" "仅作原文忠实映射。"
    [.art87LocalDraftSubjectOmitted]
@[legal_model] def art87P2DraftSubjectUnextractedMapping :
    LegalModel.EnumerationMapping art87P2DraftSubjectUnextracted :=
  art87P2DraftSubjectUnextracted.mapSingle "地方性法规草案由"

/-- 第88条第1款抽取记录对照（保留与第2款常委会自行公告的对照边界）：
按法定原文，省级人民代表大会制定的地方性法规由“大会主席团”发布公告，制定机关与公告机关分离
（仅第2款省级人大常委会制定时，制定机关与公告机关重合为常委会；既有实体规则
`art88LocalPromulgationValid` 与定理 `art88_approval_required_before_municipal_or_autonomous_announcement`
均严格保留“大会主席团”）。上游 `CnLawNational.N.Constitutional.S035/Part002.lean` 第88条第1款记录将
`actor` 抽取为制定机关“省、自治区、直辖市的人民代表大会”，故下方 `art88P1AnnounceNormProjection`
仅限定为对上游 `S035` 抽取记录的字段比对回归，**不证明**公告主体与法定“大会主席团”一致。 -/
@[legal_model] def art88P1AnnounceNorm : LegalModel (List LocalLegStage2NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 88) "1"
      "省、自治区、直辖市的人民代表大会制定的地方性法规由大会主席团发布公告予以公布。")
    "第88条第1款省级人大制定地方性法规由大会主席团公告公布（实体规则保留主席团）。"
    "仅限对上游 `S035` 第88条第1款抽取记录的字段比对；上游 `actor` 记为省级人大而非大会主席团，本投影不证明公告主体忠实。"
    [.art88ProvincialPlenaryAnnouncement]
@[legal_model] def art88P1AnnounceNormMapping : LegalModel.EnumerationMapping art88P1AnnounceNorm :=
  art88P1AnnounceNorm.mapSingle "省、自治区、直辖市的人民代表大会制定的地方性法规由大会主席团发布公告予以公布"
@[norm_projection] def art88P1AnnounceNormProjection : LegalModel.EnumerationProjection art88P1AnnounceNorm :=
  art88P1AnnounceNormMapping.statement .procedure "省、自治区、直辖市的人民代表大会"
    (prerequisites := ["制定的地方性法规"])
    (decode := art88P1AnnounceNormMapping.decodeExact
      "发布公告公布地方性法规" "省、自治区、直辖市的人民代表大会制定的地方性法规由大会主席团发布公告予以公布")

/-- 第88条第2款抽取记录对照：省级人大常委会制定的地方性法规由常务委员会自行发布公告，
制定机关与公告机关重合（与第1款大会制定、主席团公告形成对照）。 -/
@[legal_model] def art88P2AnnounceNorm : LegalModel (List LocalLegStage2NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 88) "2"
      "省、自治区、直辖市的人民代表大会常务委员会制定的地方性法规由常务委员会发布公告予以公布。")
    "第88条第2款省级人大常委会制定地方性法规由常委会自行公告公布。" "对应 `S035` 第88条第2款（制定机关与公告机关重合，与第1款主席团公告相对照）。"
    [.art88ProvincialScAnnouncement]
@[legal_model] def art88P2AnnounceNormMapping : LegalModel.EnumerationMapping art88P2AnnounceNorm :=
  art88P2AnnounceNorm.mapSingle "省、自治区、直辖市的人民代表大会常务委员会制定的地方性法规由常务委员会发布公告予以公布"
@[norm_projection] def art88P2AnnounceNormProjection : LegalModel.EnumerationProjection art88P2AnnounceNorm :=
  art88P2AnnounceNormMapping.statement .procedure "省、自治区、直辖市的人民代表大会常务委员会"
    (prerequisites := ["制定的地方性法规"])
    (decode := art88P2AnnounceNormMapping.decodeExact
      "发布公告公布地方性法规" "省、自治区、直辖市的人民代表大会常务委员会制定的地方性法规由常务委员会发布公告予以公布")

@[legal_model] def art88P3AnnounceNorm : LegalModel (List LocalLegStage2NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 88) "3"
      "设区的市、自治州的人民代表大会及其常务委员会制定的地方性法规报经批准后，由设区的市、自治州的人民代表大会常务委员会发布公告予以公布。")
    "第88条第3款设区的市、自治州地方性法规报批后由本级人大常委会公告公布。" "对应 `S035` 第88条第3款。"
    [.art88MunicipalPrefectureAnnouncement]
@[legal_model] def art88P3AnnounceNormMapping : LegalModel.EnumerationMapping art88P3AnnounceNorm :=
  art88P3AnnounceNorm.mapSingle
    "设区的市、自治州的人民代表大会及其常务委员会制定的地方性法规报经批准后，由设区的市、自治州的人民代表大会常务委员会发布公告予以公布"
@[norm_projection] def art88P3AnnounceNormProjection : LegalModel.EnumerationProjection art88P3AnnounceNorm :=
  art88P3AnnounceNormMapping.statement .procedure "设区的市、自治州的人民代表大会常务委员会"
    (prerequisites := ["报经批准后"])
    (proceduralTiming := some "报经批准后")
    (decode := art88P3AnnounceNormMapping.decodeExact
      "发布公告公布地方性法规"
      "设区的市、自治州的人民代表大会及其常务委员会制定的地方性法规报经批准后，由设区的市、自治州的人民代表大会常务委员会发布公告予以公布")

@[legal_model] def art88P4AnnounceNorm : LegalModel (List LocalLegStage2NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 88) "4"
      "自治条例和单行条例报经批准后，分别由自治区、自治州、自治县的人民代表大会常务委员会发布公告予以公布。")
    "第88条第4款自治条例和单行条例报批后由相应人大常委会公告公布。" "对应 `S035` 第88条第4款。"
    [.art88AutonomousRegAnnouncement]
@[legal_model] def art88P4AnnounceNormMapping : LegalModel.EnumerationMapping art88P4AnnounceNorm :=
  art88P4AnnounceNorm.mapSingle "自治条例和单行条例报经批准后，分别由自治区、自治州、自治县的人民代表大会常务委员会发布公告予以公布"
@[norm_projection] def art88P4AnnounceNormProjection : LegalModel.EnumerationProjection art88P4AnnounceNorm :=
  art88P4AnnounceNormMapping.statement .procedure "自治区、自治州、自治县的人民代表大会常务委员会"
    (prerequisites := ["报经批准后"])
    (proceduralTiming := some "报经批准后")
    (decode := art88P4AnnounceNormMapping.decodeExact
      "发布公告公布自治条例和单行条例" "自治条例和单行条例报经批准后，分别由自治区、自治州、自治县的人民代表大会常务委员会发布公告予以公布")

@[legal_model] def art89P1PublishNorm : LegalModel (List LocalLegStage2NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 89) "1"
      "地方性法规、自治条例和单行条例公布后，其文本以及草案的说明、审议结果报告等，应当及时在本级人民代表大会常务委员会公报和中国人大网、本地方人民代表大会网站以及在本行政区域范围内发行的报纸上刊载。")
    "第89条第1款地方性法规及自治条例公布后四渠道及时刊载义务。" "对应 `S035` 第89条第1款。"
    [.art89MultiChannelPublication]
@[legal_model] def art89P1PublishNormMapping : LegalModel.EnumerationMapping art89P1PublishNorm :=
  art89P1PublishNorm.mapSingle
    "地方性法规、自治条例和单行条例公布后，其文本以及草案的说明、审议结果报告等，应当及时在本级人民代表大会常务委员会公报和中国人大网、本地方人民代表大会网站以及在本行政区域范围内发行的报纸上刊载"
@[norm_projection] def art89P1PublishNormProjection : LegalModel.EnumerationProjection art89P1PublishNorm :=
  art89P1PublishNormMapping.statement .duty "本级人民代表大会常务委员会"
    (prerequisites := ["地方性法规、自治条例和单行条例公布后"])
    (territorialScope := some "本级人民代表大会常务委员会公报和中国人大网、本地方人民代表大会网站以及在本行政区域范围内发行的报纸")
    (proceduralTiming := some "公布后及时")
    (decode := art89P1PublishNormMapping.decodeExact
      "及时刊载地方性法规、自治条例和单行条例的文本以及草案的说明、审议结果报告等"
      "地方性法规、自治条例和单行条例公布后，其文本以及草案的说明、审议结果报告等，应当及时在本级人民代表大会常务委员会公报和中国人大网、本地方人民代表大会网站以及在本行政区域范围内发行的报纸上刊载")

@[legal_model] def art89P2StandardNorm : LegalModel (List LocalLegStage2NormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 89) "2"
      "在常务委员会公报上刊登的地方性法规、自治条例和单行条例文本为标准文本。")
    "第89条第2款本级常委会公报刊登文本为标准文本。" "对应 `S035` 第89条第2款。" [.art89LocalGazetteStandardText]
@[legal_model] def art89P2StandardNormMapping : LegalModel.EnumerationMapping art89P2StandardNorm :=
  art89P2StandardNorm.mapSingle "在常务委员会公报上刊登的地方性法规、自治条例和单行条例文本为标准文本"
@[norm_projection] def art89P2StandardNormProjection : LegalModel.EnumerationProjection art89P2StandardNorm :=
  art89P2StandardNormMapping.statement .effect "常务委员会公报"
    (decode := art89P2StandardNormMapping.decodeWrapped "在常务委员会公报上" "")

@[legal_model] def art90OutreachNorm : LegalModel (List LocalLegStage2NormClause) :=
  LegalModel.literal art90LocalGrassrootsOutreach.reading.source
    "第90条省级及设区的市、自治州人大常委会设立基层立法联系点权限。" "对应 `S035` 第90条第1款。"
    [.art90LocalGrassrootsOutreach]
@[legal_model] def art90OutreachNormMapping : LegalModel.EnumerationMapping art90OutreachNorm :=
  art90OutreachNorm.mapSingle
    "省、自治区、直辖市和设区的市、自治州的人民代表大会常务委员会根据实际需要设立基层立法联系点，深入听取基层群众和有关方面对地方性法规、自治条例和单行条例草案的意见"
@[norm_projection] def art90OutreachNormProjection : LegalModel.EnumerationProjection art90OutreachNorm :=
  art90OutreachNormMapping.statement .authority "省、自治区、直辖市和设区的市、自治州的人民代表大会常务委员会"
    (prerequisites := ["根据实际需要"])
    (decode := art90OutreachNormMapping.decodeWrapped
      "省、自治区、直辖市和设区的市、自治州的人民代表大会常务委员会根据实际需要" "")

end CnLaw.Semantics.Constitutional.LegislationLaw.LocalLegislation
