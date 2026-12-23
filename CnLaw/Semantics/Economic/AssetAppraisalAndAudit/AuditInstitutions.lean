import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Economic.Audit.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers

/-!
# 《中华人民共和国审计法》总则、审计机关体系、独立性保障、回避与保密义务
2021-10-23 第十三届全国人大常委会第三十一次会议修正，2022-01-01 施行。
全国目录编号 `cn_05_021`；复用既有 `auditFamily`（`CnLaw.Semantics.Economic.Audit.Organization`）
及宪法国家机构类型；条文逐字核对自固定官方镜像 `法律/审计法`（`lexifina/china-law@8cfb75cfc5`）。

## 模块范围与阅读导航
- **第 1–6 条（第一章 总则）**：立法目的与宪法依据、县级以上设立审计机关层级门槛与三项审计标准（真实、合法、效益）、法定职权与程序合法性、每年向本级人大常委会提出审计工作报告与整改报告、审计独立不受三类外部干涉、审计人员四项行为准则；
- **第 7–17 条（第二章 审计机关和审计人员）**：审计署组织领导（衔接第 7 条既有 `nationalAuditIdentity`）、九类地方人民政府审计机关与双重领导、审计业务以上级审计机关领导为主、派出机构设立审批与授权、预算经费保障、审计队伍监督、专业能力与外聘专业人员、利益冲突与不干预正常经营禁令、利害关系强制回避、五类受保护信息保密义务，以及第 17 条四层履职保护（含审计机关负责人无故不得撤换与地方负责人任免须事先征求上一级审计机关意见）。
-/

namespace CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditInstitutions

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Economic.Audit
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.Constitution.IndependentPowers

@[legal_auxiliary "三值核验门控：主体或适用场景未核实时保持未定"]
def gated (valid result : FactStatus) : FactStatus :=
  match valid with
  | .established => result
  | _ => .undetermined

@[legal_auxiliary "三值合取列表折算"]
def allEstablished : List FactStatus → FactStatus
  | [] => .established
  | x :: xs => x.and (allEstablished xs)

@[legal_auxiliary "三值析取列表折算"]
def anyEstablished : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => x.or (anyEstablished xs)

@[legal_auxiliary "三值析取成立的等价刻画"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的等价刻画"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第 1–3 条：立法目的、县级以上设立门槛、三项审计标准与职权程序合法性 -/

/-- 第 1 条明列的五项审计立法目的。 -/
@[legal_model, legal_non_action] inductive AuditPurpose where
  | strengthenAuditSupervision
  | maintainFiscalEconomicOrder
  | improveFiscalFundEfficiency
  | promoteCleanGovernance
  | safeguardHealthyDevelopment
  deriving DecidableEq, Repr

@[legal_model] def auditPurposes : LegalModel (List AuditPurpose) :=
  ⟨{ source := auditFamily.source .amended2021 1 "1"
        "为了加强国家的审计监督，维护国家财政经济秩序，提高财政资金使用效益，促进廉政建设，保障国民经济和社会健康发展，根据宪法，制定本法。"
     methods := [.literal]
     conclusion := "第 1 条明示根据宪法制定本法，并确立加强审计监督等五项目标。"
     scopeNote := "供体系与目的解释参照，不直接替代具体审计职权条款。" },
   [.strengthenAuditSupervision, .maintainFiscalEconomicOrder,
    .improveFiscalFundEfficiency, .promoteCleanGovernance, .safeguardHealthyDevelopment]⟩

@[legal_model] def auditPurposeTerms : LegalModel.EnumerationMapping auditPurposes :=
  { entries := [
      ("加强国家的审计监督", [.strengthenAuditSupervision]),
      ("维护国家财政经济秩序", [.maintainFiscalEconomicOrder]),
      ("提高财政资金使用效益", [.improveFiscalFundEfficiency]),
      ("促进廉政建设", [.promoteCleanGovernance]),
      ("保障国民经济和社会健康发展", [.safeguardHealthyDevelopment])
    ] }

@[legal_model] def art1PurposeCheck : LegalModel (AuditPurpose → FactStatus → FactStatus) :=
  ⟨{ source := auditPurposes.reading.source
     methods := [.literal, .purposive]
     conclusion := "所审查事项须对应第 1 条明列立法目的之一并经外部核实实质契合。"
     scopeNote := "仅作立法目的校验，不替代个案职权依据。"
     externalFacts := ["拟评判措施与对应立法目的的实质契合事实。"] },
   fun p aligned => (FactStatus.ofBool (decide (p ∈ auditPurposes.expected))).and aligned⟩

theorem art1_audit_purpose_iff (p : AuditPurpose) (a : FactStatus) :
    art1PurposeCheck.expected p a = .established ↔ a = .established := by
  cases p <;> cases a <;> decide

/-- 第 2 条第 4 款明列的三项审计监督标准。 -/
@[legal_model, legal_non_action] inductive AuditCriterion where
  | truthfulness
  | legality
  | effectiveness
  deriving DecidableEq, Repr

@[legal_model] def auditCriteria : LegalModel (List AuditCriterion) :=
  ⟨{ source := auditFamily.source .amended2021 2 "4"
        "审计机关对前款所列财政收支或者财务收支的真实、合法和效益，依法进行审计监督。"
     methods := [.literal]
     conclusion := "审计监督同时覆盖财政收支或财务收支的真实、合法、效益三个维度。"
     scopeNote := "具体某次专项审计的侧重点可依项目计划确定，但法定监督标准涵盖全部三项。" },
   [.truthfulness, .legality, .effectiveness]⟩

@[legal_model] def auditCriterionTerms : LegalModel.EnumerationMapping auditCriteria :=
  { entries := [
      ("真实", [.truthfulness]),
      ("合法", [.legality]),
      ("效益", [.effectiveness])
    ] }

/-- 政府行政层级序数编码（用于判断第 2 条第 2 款“国务院和县级以上地方人民政府”设立审计机关门槛）。 -/
@[legal_auxiliary "政府行政层级序数编码，用于刻画县级以上设立审计机关门槛，非本款原文明列枚举"]
inductive GovernmentTier where
  | stateCouncil
  | provincial
  | prefectural
  | county
  | township
  deriving DecidableEq, Repr

@[legal_model] structure Art2SupervisionStatus where
  establishesAuditOrgan : FactStatus
  subjectToAuditSupervision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessArt2System :
    LegalModel (GovernmentTier → FactStatus → FactStatus → FactStatus →
      Art2SupervisionStatus) :=
  ⟨{ source := auditFamily.source .amended2021 2 "2"
        "国务院和县级以上地方人民政府设立审计机关。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨auditFamily.source .amended2021 2 "1"
         "国家实行审计监督制度。坚持中国共产党对审计工作的领导，构建集中统一、全面覆盖、权威高效的审计监督体系。",
        .relatedProvision, "第 2 条第 1 款确立审计监督制度与领导体制。"⟩,
       ⟨auditFamily.source .amended2021 2 "3"
         "国务院各部门和地方各级人民政府及其各部门的财政收支，国有的金融机构和企业事业组织的财务收支，以及其他依照本法规定应当接受审计的财政收支、财务收支，依照本法规定接受审计监督。",
        .relatedProvision, "第 2 条第 3 款界定法定接受审计监督的三类财政/财务收支范围。"⟩,
       ⟨auditCriteria.reading.source, .relatedProvision, "第 2 条第 4 款三项监督维度。"⟩]
     conclusion := "国务院与省级、设区的市级、县级地方人民政府依法设立审计机关，乡级人民政府不设立审计机关；落入第 3 款任一类财政/财务收支的均须接受审计监督。"
     scopeNote := "仅核对第 2 条设立层级与受审范围归属，具体各审计事项管辖见第三章。"
     externalFacts := ["政府行政层级、是否属于国务院各部门/地方各级政府财政收支、是否属于国有金融机构或企事业组织财务收支、是否属于本法规定的其他受审收支。"] },
   fun tier isGovFiscal isStateFinancial isOtherStatutory =>
     let hasOrgan := match tier with
       | .stateCouncil | .provincial | .prefectural | .county => FactStatus.established
       | .township => .negated
     ⟨hasOrgan, anyEstablished [isGovFiscal, isStateFinancial, isOtherStatutory]⟩⟩

theorem art2_township_has_no_audit_organ (a b c : FactStatus) :
    (assessArt2System.expected .township a b c).establishesAuditOrgan = .negated ∧
    (assessArt2System.expected .county a b c).establishesAuditOrgan = .established ∧
    (assessArt2System.expected .stateCouncil a b c).establishesAuditOrgan = .established := by
  exact ⟨rfl, rfl, rfl⟩

theorem art2_supervision_scope_iff (t : GovernmentTier) (a b c : FactStatus) :
    (assessArt2System.expected t a b c).subjectToAuditSupervision = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  simp [assessArt2System, anyEstablished, or_eq_established_iff]

@[legal_model] structure Art3LegalityInput where
  isAuditOrgan : FactStatus
  withinStatutoryPowers : FactStatus
  followsStatutoryProcedure : FactStatus
  basedOnFiscalFinancialNorms : FactStatus

@[legal_model] structure Art3LegalityResult where
  supervisionLawful : FactStatus
  decisionAuthorized : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessArt3Legality : LegalModel (Art3LegalityInput → Art3LegalityResult) :=
  ⟨{ source := auditFamily.source .amended2021 3 "2"
        "审计机关依据有关财政收支、财务收支的法律、法规和国家其他有关规定进行审计评价，在法定职权范围内作出审计决定。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨auditFamily.source .amended2021 3 "1"
         "审计机关依照法律规定的职权和程序，进行审计监督。",
        .relatedProvision, "第 3 条第 1 款职权与程序双重法定原则。"⟩]
     conclusion := "审计监督须同时符合法定职权与法定程序；审计评价须依据有关财政财务收支法律法规及国家其他有关规定，审计决定不得超越法定职权范围。"
     scopeNote := "仅作第 3 条职权程序合法性总控；具体救济与撤销见第 46、53 条。"
     externalFacts := ["审计机关身份、法定职权符合性、法定程序遵守性、审计评价规范依据。"] },
   fun inp =>
     ⟨gated inp.isAuditOrgan (inp.withinStatutoryPowers.and inp.followsStatutoryProcedure),
      gated inp.isAuditOrgan (inp.basedOnFiscalFinancialNorms.and inp.withinStatutoryPowers)⟩⟩

theorem art3_legality_iff (inp : Art3LegalityInput) (ha : inp.isAuditOrgan = .established) :
    ((assessArt3Legality.expected inp).supervisionLawful = .established ↔
      inp.withinStatutoryPowers = .established ∧ inp.followsStatutoryProcedure = .established) ∧
    ((assessArt3Legality.expected inp).decisionAuthorized = .established ↔
      inp.basedOnFiscalFinancialNorms = .established ∧ inp.withinStatutoryPowers = .established) := by
  cases inp with
  | mk o p pr n =>
    simp only at ha; subst ha
    exact ⟨FactStatus.and_eq_established_iff p pr, FactStatus.and_eq_established_iff n p⟩

/-! ## 第 4 条：每年向本级人大常委会作审计工作报告与整改处理报告 -/

@[legal_model] structure AnnualReportInput where
  tier : GovernmentTier
  submittedAnnually : FactStatus
  coversBudgetFinalAndFiscal : FactStatus
  highlightsBudgetExecutionPerformance : FactStatus
  coversStateResourcesAndAssets : FactStatus
  rectificationAndHandlingReported : FactStatus
  standingCommitteeFindsNecessary : FactStatus

@[legal_model] structure AnnualReportResult where
  workReportDutyMet : FactStatus
  rectificationReportDutyMet : FactStatus
  scResolutionPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessAnnualAuditReport :
    LegalModel (AnnualReportInput → AnnualReportResult) :=
  ⟨{ source := auditFamily.source .amended2021 4 "1"
        "国务院和县级以上地方人民政府应当每年向本级人民代表大会常务委员会提出审计工作报告。审计工作报告应当报告审计机关对预算执行、决算草案以及其他财政收支的审计情况，重点报告对预算执行及其绩效的审计情况，按照有关法律、行政法规的规定报告对国有资源、国有资产的审计情况。必要时，人民代表大会常务委员会可以对审计工作报告作出决议。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨auditFamily.source .amended2021 4 "2"
         "国务院和县级以上地方人民政府应当将审计工作报告中指出的问题的整改情况和处理结果向本级人民代表大会常务委员会报告。",
        .relatedProvision, "第 4 条第 2 款整改情况和处理结果专项报告义务。"⟩,
       ⟨stateCouncilIdentity.reading.source, .relatedProvision, "中央层面报告主体为国务院。"⟩,
       ⟨npcscIdentity.reading.source, .relatedProvision, "中央层面听取报告机关为全国人大常委会。"⟩,
       ⟨localStandingCommitteeClass.reading.source, .relatedProvision,
         "县级以上地方层面听取报告机关为本级人大常委会。"⟩]
     conclusion := "国务院和县级以上地方人民政府每年须向本级人大常委会提交包含预算执行与决算草案、预算执行绩效重点、国有资源资产审计情况的审计工作报告，并报告问题整改情况与处理结果；必要时本级人大常委会可作出决议。"
     scopeNote := "乡级人民政府不设人大常委会与审计机关，不适用本条。"
     externalFacts := ["政府层级、按年提交、报告涵盖内容完备性、整改与处理结果报告及人大常委会认为必要事实。"] },
   fun inp =>
     let applies := match inp.tier with
       | .township => FactStatus.negated
       | _ => .established
     ⟨gated applies (allEstablished [inp.submittedAnnually, inp.coversBudgetFinalAndFiscal,
        inp.highlightsBudgetExecutionPerformance, inp.coversStateResourcesAndAssets]),
      gated applies inp.rectificationAndHandlingReported,
      gated applies inp.standingCommitteeFindsNecessary⟩⟩

theorem art4_annual_report_iff (inp : AnnualReportInput)
    (ht : inp.tier = .county) :
    ((assessAnnualAuditReport.expected inp).workReportDutyMet = .established ↔
      inp.submittedAnnually = .established ∧ inp.coversBudgetFinalAndFiscal = .established ∧
      inp.highlightsBudgetExecutionPerformance = .established ∧
      inp.coversStateResourcesAndAssets = .established) ∧
    ((assessAnnualAuditReport.expected inp).rectificationReportDutyMet = .established ↔
      inp.rectificationAndHandlingReported = .established) := by
  cases inp with
  | mk t a b p r rec nec =>
    simp only at ht; subst ht
    simp [assessAnnualAuditReport, gated, allEstablished, FactStatus.and_eq_established_iff]

/-! ## 第 5–6 条：审计独立不受干涉与四项办案行为准则 -/

/-- 第 5 条明列不得干涉审计机关独立行使审计监督权的三类主体。 -/
@[legal_model, legal_non_action] inductive ProhibitedInterferer where
  | otherAdminOrgan
  | socialOrganization
  | individual
  deriving DecidableEq, Repr

@[legal_model] def prohibitedInterferers : LegalModel (List ProhibitedInterferer) :=
  ⟨{ source := auditFamily.source .amended2021 5 "1"
        "审计机关依照法律规定独立行使审计监督权，不受其他行政机关、社会团体和个人的干涉。"
     methods := [.literal]
     conclusion := "其他行政机关、社会团体和个人均不得干涉审计机关依法独立行使审计监督权。"
     scopeNote := "本条规范外部不当干涉，不否定第 7、8、9 条规定的法定领导体制。" },
   [.otherAdminOrgan, .socialOrganization, .individual]⟩

@[legal_model] def prohibitedInterfererTerms :
    LegalModel.EnumerationMapping prohibitedInterferers :=
  { entries := [
      ("其他行政机关", [.otherAdminOrgan]),
      ("社会团体", [.socialOrganization]),
      ("个人", [.individual])
    ] }

@[legal_model, legal_organization_use] def prohibitedInterfererRefs :
    OrganizationReferences prohibitedInterfererTerms :=
  ⟨fun
    | .socialOrganization => some (.organizationType socialGroupType)
    | _ => none⟩

@[legal_model] def art5UnlawfulInterference :
    LegalModel (FactStatus → Option ProhibitedInterferer → FactStatus → FactStatus) :=
  ⟨{ source := prohibitedInterferers.reading.source
     methods := [.literal]
     conclusion := "审计机关依法行使审计监督权时，三类明列主体中任一实施干涉行为即违反第 5 条独立原则。"
     scopeNote := "未核实审计机关是否依法履职或干涉主体不明时保留未定。"
     externalFacts := ["审计机关依法行使审计监督权、干涉主体类别、实际干涉行为事实。"] },
   fun lawfulAudit who interfered =>
     let actorOk := match who with
       | none => FactStatus.undetermined
       | some w => FactStatus.ofBool (decide (w ∈ prohibitedInterferers.expected))
     gated lawfulAudit (actorOk.and interfered)⟩

theorem art5_interference_iff (w : ProhibitedInterferer) (l i : FactStatus) :
    art5UnlawfulInterference.expected l (some w) i = .established ↔
      l = .established ∧ i = .established := by
  cases w <;> cases l <;> cases i <;> decide

/-- 第 6 条明列的四项办理审计事项行为准则。 -/
@[legal_model, legal_non_action] inductive AuditConductStandard where
  | objectiveAndImpartial
  | seekTruthFromFacts
  | honestAndPublicMinded
  | keepConfidentiality
  deriving DecidableEq, Repr

@[legal_model] def auditConductStandards : LegalModel (List AuditConductStandard) :=
  ⟨{ source := auditFamily.source .amended2021 6 "1"
        "审计机关和审计人员办理审计事项，应当客观公正，实事求是，廉洁奉公，保守秘密。"
     methods := [.literal]
     conclusion := "办理审计事项须同时遵循客观公正、实事求是、廉洁奉公与保守秘密四项准则。"
     scopeNote := "保密义务的五类具体受保护客体另由第 16 条细化。" },
   [.objectiveAndImpartial, .seekTruthFromFacts, .honestAndPublicMinded, .keepConfidentiality]⟩

@[legal_model] def auditConductStandardTerms :
    LegalModel.EnumerationMapping auditConductStandards :=
  { entries := [
      ("客观公正", [.objectiveAndImpartial]),
      ("实事求是", [.seekTruthFromFacts]),
      ("廉洁奉公", [.honestAndPublicMinded]),
      ("保守秘密", [.keepConfidentiality])
    ] }

@[legal_model] def art6ConductCompliance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditConductStandards.reading.source
     methods := [.literal]
     conclusion := "审计机关和审计人员办理审计事项，四项准则须全部满足，缺一不可。"
     scopeNote := "违反保密或廉洁纪律的处分与刑事责任见第 57 条。"
     externalFacts := ["办理审计事项事实及客观公正、实事求是、廉洁奉公、保守秘密四项履行状态。"] },
   fun handling o t h c => gated handling (allEstablished [o, t, h, c])⟩

theorem art6_conduct_iff (m o t h c : FactStatus) :
    art6ConductCompliance.expected m o t h c = .established ↔
      m = .established ∧ o = .established ∧ t = .established ∧
      h = .established ∧ c = .established := by
  cases m <;> simp [art6ConductCompliance, gated, allEstablished, FactStatus.and_eq_established_iff]

/-! ## 第 7–9 条：审计署全国主管地位、九类地方审计机关与双重领导体制 -/

/-- 第 7 条组织定位核查：直接复用 `CnLaw.Semantics.Economic.Audit.nationalAuditIdentity`，
校验中央主管全国审计工作的唯一法定主体为审计署（国务院总理领导，审计长为行政首长）。 -/
@[legal_model] def art7NationalAuditLeadership :
    LegalModel (OrgId → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 7 "1"
        "国务院设立审计署，在国务院总理领导下，主管全国的审计工作。审计长是审计署的行政首长。"
     methods := [.literal]
     conclusion := "主管全国审计工作的机关须为审计署（naoOrgId），且在国务院总理领导下、由审计长作为行政首长开展工作。"
     scopeNote := "仅校验中央全国审计主管机关身份与领导体制；具体中央预算及央行审计职权见第 19–20 条。"
     externalFacts := ["拟核验机关标识、是否在国务院总理领导下、审计长担任行政首长事实。"] },
   fun org underPremier headedByAuditorGeneral =>
     (FactStatus.ofBool (decide (org = nationalAuditIdentity.expected))).and
       (underPremier.and headedByAuditorGeneral)⟩

theorem art7_national_audit_leadership_iff (org : OrgId) (p h : FactStatus) :
    art7NationalAuditLeadership.expected org p h = .established ↔
      org = naoOrgId ∧ p = .established ∧ h = .established := by
  by_cases ho : org = naoOrgId
  · subst ho
    simp [art7NationalAuditLeadership, nationalAuditIdentity, FactStatus.ofBool,
      FactStatus.and_eq_established_iff]
  · simp [art7NationalAuditLeadership, nationalAuditIdentity, ho, FactStatus.ofBool, FactStatus.and]

/-- 第 8 条明列的九类设立地方审计机关的行政区划人民政府层级。 -/
@[legal_model, legal_non_action] inductive LocalAuditJurisdiction where
  | province
  | autonomousRegion
  | municipalityDirectlyUnderCentralGov
  | prefecturalCity
  | autonomousPrefecture
  | county
  | autonomousCounty
  | countyLevelCity
  | municipalDistrict
  deriving DecidableEq, Repr

@[legal_model] def localAuditJurisdictions : LegalModel (List LocalAuditJurisdiction) :=
  ⟨{ source := auditFamily.source .amended2021 8 "1"
        "省、自治区、直辖市、设区的市、自治州、县、自治县、不设区的市、市辖区的人民政府的审计机关，分别在省长、自治区主席、市长、州长、县长、区长和上一级审计机关的领导下，负责本行政区域内的审计工作。"
     methods := [.literal]
     conclusion := "第 8 条穷尽列举省、自治区、直辖市、设区的市、自治州、县、自治县、不设区的市与市辖区九类地方人民政府审计机关。"
     scopeNote := "乡、民族乡、镇人民政府不在九类行政区划之列。" },
   [.province, .autonomousRegion, .municipalityDirectlyUnderCentralGov,
    .prefecturalCity, .autonomousPrefecture, .county,
    .autonomousCounty, .countyLevelCity, .municipalDistrict]⟩

@[legal_model] def localAuditJurisdictionTerms :
    LegalModel.EnumerationMapping localAuditJurisdictions :=
  { entries := [
      ("省", [.province]),
      ("自治区", [.autonomousRegion]),
      ("直辖市", [.municipalityDirectlyUnderCentralGov]),
      ("设区的市", [.prefecturalCity]),
      ("自治州", [.autonomousPrefecture]),
      ("县", [.county]),
      ("自治县", [.autonomousCounty]),
      ("不设区的市", [.countyLevelCity]),
      ("市辖区", [.municipalDistrict])
    ] }

@[legal_model] def art8LocalDualLeadership :
    LegalModel (LocalAuditJurisdiction → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := localAuditJurisdictions.reading.source
     methods := [.literal]
     conclusion := "九类地方审计机关须同时在本级行政首长和上一级审计机关领导下负责本行政区域内的审计工作。"
     scopeNote := "仅核对双重领导与地域范围前提，业务领导主次由第 9 条规定。"
     externalFacts := ["地方行政区划类别、本级行政首长领导、上一级审计机关领导及事项属本行政区域内事实。"] },
   fun j underChief underSuperior inRegion =>
     (FactStatus.ofBool (decide (j ∈ localAuditJurisdictions.expected))).and
       (allEstablished [underChief, underSuperior, inRegion])⟩

theorem art8_local_dual_leadership_iff (j : LocalAuditJurisdiction) (c s r : FactStatus) :
    art8LocalDualLeadership.expected j c s r = .established ↔
      c = .established ∧ s = .established ∧ r = .established := by
  cases j <;> simp [art8LocalDualLeadership, localAuditJurisdictions, allEstablished,
    FactStatus.ofBool, FactStatus.and_eq_established_iff]

/-- 第 9 条双重负责与审计业务以上级审计机关领导为主规则。 -/
@[legal_model] structure Art9AccountabilityResult where
  dualReportingMet : FactStatus
  superiorBusinessPrimacyMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9LocalAuditAccountability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art9AccountabilityResult) :=
  ⟨{ source := auditFamily.source .amended2021 9 "1"
        "地方各级审计机关对本级人民政府和上一级审计机关负责并报告工作，审计业务以上级审计机关领导为主。"
     methods := [.literal, .systematic]
     supporting := [⟨localAuditClass.reading.source, .relatedProvision,
       "宪法第 109 条确立地方各级审计机关双重负责地位。"⟩]
     conclusion := "地方各级审计机关须同时向本级政府与上一级审计机关负责并报告工作；涉及审计业务分歧时以上级审计机关领导为主。"
     scopeNote := "不据此免除地方审计机关向本级人民政府报告工作的义务。"
     externalFacts := ["主体为地方各级审计机关、向本级政府负责并报告、向上一级审计机关负责并报告、审计业务服从上级审计机关为主导的领导。"] },
   fun isLocalAudit reportsSameGov reportsSuperior followsSuperiorOnBusiness =>
     ⟨gated isLocalAudit (reportsSameGov.and reportsSuperior),
      gated isLocalAudit followsSuperiorOnBusiness⟩⟩

theorem art9_accountability_iff (l g s b : FactStatus) :
    ((art9LocalAuditAccountability.expected l g s b).dualReportingMet = .established ↔
      l = .established ∧ g = .established ∧ s = .established) ∧
    ((art9LocalAuditAccountability.expected l g s b).superiorBusinessPrimacyMet = .established ↔
      l = .established ∧ b = .established) := by
  cases l <;> cases g <;> cases s <;> cases b <;> decide

/-! ## 第 10–13 条：派出机构设立与授权、预算保障、队伍监督与专业能力外聘 -/

@[legal_model] structure DispatchedAgencyResult where
  establishmentLawful : FactStatus
  auditWorkAuthorized : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10DispatchedAgency :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → DispatchedAgencyResult) :=
  ⟨{ source := auditFamily.source .amended2021 10 "1"
        "审计机关根据工作需要，经本级人民政府批准，可以在其审计管辖范围内设立派出机构。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨auditFamily.source .amended2021 10 "2"
         "派出机构根据审计机关的授权，依法进行审计工作。",
        .relatedProvision, "第 10 条第 2 款限定派出机构仅得依授权依法开展审计工作。"⟩]
     conclusion := "设立派出机构须同时满足工作需要、本级人民政府批准且位于本机关审计管辖范围内；派出机构开展具体审计须具备审计机关明确授权。"
     scopeNote := "未经本级政府批准或超出管辖范围设立不合法；未经审计机关授权，派出机构不得擅自对外行使审计职权。"
     externalFacts := ["工作需要、本级人民政府批准、位于本机关审计管辖范围内、审计机关明确授权。"] },
   fun workNeed govApproved inJurisdiction delegated =>
     let est := allEstablished [workNeed, govApproved, inJurisdiction]
     ⟨est, est.and delegated⟩⟩

theorem art10_dispatched_agency_iff (w g j d : FactStatus) :
    ((art10DispatchedAgency.expected w g j d).establishmentLawful = .established ↔
      w = .established ∧ g = .established ∧ j = .established) ∧
    ((art10DispatchedAgency.expected w g j d).auditWorkAuthorized = .established ↔
      (w = .established ∧ g = .established ∧ j = .established) ∧ d = .established) := by
  simp [art10DispatchedAgency, allEstablished, FactStatus.and_eq_established_iff]

@[legal_model] def art11BudgetGuarantee : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 11 "1"
        "审计机关履行职责所必需的经费，应当列入预算予以保证。"
     methods := [.literal]
     conclusion := "凡属审计机关履行职责所必需的经费，均应当列入预算并予以保证。"
     scopeNote := "仅核对必需经费列入预算并予保证的法定保障要求，不判断具体预算科目编列数额。"
     externalFacts := ["经费是否属审计机关履职所必需、是否列入预算并予以保证。"] },
   fun necessaryForDuty budgetedAndGuaranteed => gated necessaryForDuty budgetedAndGuaranteed⟩

theorem art11_budget_guarantee_iff (n b : FactStatus) :
    art11BudgetGuarantee.expected n b = .established ↔ n = .established ∧ b = .established := by
  cases n <;> cases b <;> decide

@[legal_model] def art12WorkforceSupervision :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 12 "2"
        "审计机关应当加强对审计人员遵守法律和执行职务情况的监督，督促审计人员依法履职尽责。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨auditFamily.source .amended2021 12 "1"
         "审计机关应当建设信念坚定、为民服务、业务精通、作风务实、敢于担当、清正廉洁的高素质专业化审计队伍。",
        .relatedProvision, "第 12 条第 1 款审计队伍建设目标。"⟩,
       ⟨auditFamily.source .amended2021 12 "3"
         "审计机关和审计人员应当依法接受监督。",
        .relatedProvision, "第 12 条第 3 款依法接受外部与内部监督义务。"⟩]
     conclusion := "审计机关须履行队伍建设、加强内部履职守法监督及依法接受监督三项义务。"
     scopeNote := "仅核对第 12 条三款内部治理与接受监督义务。"
     externalFacts := ["审计机关身份、队伍建设落实、内部守法履职监督落实、依法接受监督事实。"] },
   fun isOrgan buildsTeam supervisesStaff acceptsSupervision =>
     gated isOrgan (allEstablished [buildsTeam, supervisesStaff, acceptsSupervision])⟩

theorem art12_supervision_iff (o b s a : FactStatus) :
    art12WorkforceSupervision.expected o b s a = .established ↔
      o = .established ∧ b = .established ∧ s = .established ∧ a = .established := by
  cases o <;>
    simp [art12WorkforceSupervision, gated, allEstablished, FactStatus.and_eq_established_iff]

@[legal_model] structure Art13CompetenceResult where
  auditorQualified : FactStatus
  externalSpecialistPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13CompetenceAndSpecialists :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art13CompetenceResult) :=
  ⟨{ source := auditFamily.source .amended2021 13 "1"
        "审计人员应当具备与其从事的审计工作相适应的专业知识和业务能力。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨auditFamily.source .amended2021 13 "2"
         "审计机关根据工作需要，可以聘请具有与审计事项相关专业知识的人员参加审计工作。",
        .relatedProvision, "第 13 条第 2 款外聘相关专业知识人员许可。"⟩]
     conclusion := "审计人员须同时具备相适应的专业知识和业务能力；审计机关因工作需要可聘请具备与审计事项相关专业知识的人员参加审计工作。"
     scopeNote := "外聘人员参加审计仍受第 15 条回避、第 16 条保密等纪律约束。"
     externalFacts := ["具备相适应的专业知识、具备相适应的业务能力、工作需要、拟聘人员具备与审计事项相关专业知识。"] },
   fun hasKnowledge hasCapability workNeed specialistRelevantKnowledge =>
     ⟨hasKnowledge.and hasCapability, workNeed.and specialistRelevantKnowledge⟩⟩

theorem art13_competence_iff (k c w s : FactStatus) :
    ((art13CompetenceAndSpecialists.expected k c w s).auditorQualified = .established ↔
      k = .established ∧ c = .established) ∧
    ((art13CompetenceAndSpecialists.expected k c w s).externalSpecialistPermitted = .established ↔
      w = .established ∧ s = .established) := by
  exact ⟨FactStatus.and_eq_established_iff k c, FactStatus.and_eq_established_iff w s⟩

/-! ## 第 14–16 条：独立性禁令、利害关系强制回避与五类保密信息 -/

@[legal_model] def art14IndependenceProhibition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 14 "1"
        "审计机关和审计人员不得参加可能影响其依法独立履行审计监督职责的活动，不得干预、插手被审计单位及其相关单位的正常生产经营和管理活动。"
     methods := [.literal]
     conclusion := "审计机关或审计人员参加可能影响独立履职的活动，或干预插手被审计单位及相关单位正常生产经营与管理活动，任一即触发第 14 条禁止。"
     scopeNote := "两项禁止为析取关系；依法采取的第 38 条保全措施须另符合第 38 条第 4 款限制。"
     externalFacts := ["审计机关或审计人员身份、参加影响独立履职活动、干预插手正常生产经营或管理活动。"] },
   fun isAuditActor affectsIndependence interferesOperations =>
     gated isAuditActor (affectsIndependence.or interferesOperations)⟩

theorem art14_prohibition_iff (a i op : FactStatus) :
    art14IndependenceProhibition.expected a i op = .established ↔
      a = .established ∧ (i = .established ∨ op = .established) := by
  cases a <;> simp [art14IndependenceProhibition, gated, or_eq_established_iff]

@[legal_model] def art15MandatoryRecusal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 15 "1"
        "审计人员办理审计事项，与被审计单位或者审计事项有利害关系的，应当回避。"
     methods := [.literal]
     conclusion := "审计人员办理审计事项时，与被审计单位有利害关系，或与审计事项本身有利害关系，任一成立即应当回避。"
     scopeNote := "两类利害关系为析取关系；具体回避决定程序由实施条例与内部规定细化。"
     externalFacts := ["审计人员正在办理该审计事项、与被审计单位有利害关系、与审计事项有利害关系。"] },
   fun handlingAudit conflictWithAuditee conflictWithMatter =>
     gated handlingAudit (conflictWithAuditee.or conflictWithMatter)⟩

theorem art15_recusal_iff (h u m : FactStatus) :
    art15MandatoryRecusal.expected h u m = .established ↔
      h = .established ∧ (u = .established ∨ m = .established) := by
  cases h <;> simp [art15MandatoryRecusal, gated, or_eq_established_iff]

/-- 第 16 条明列的五类受保密保护信息（2021 年修正版明确涵盖“工作秘密”和“个人信息”）。 -/
@[legal_model, legal_non_action] inductive ProtectedInfoKind where
  | stateSecret
  | workSecret
  | tradeSecret
  | personalPrivacy
  | personalInformation
  deriving DecidableEq, Repr

@[legal_model] def protectedInfoKinds : LegalModel (List ProtectedInfoKind) :=
  ⟨{ source := auditFamily.source .amended2021 16 "1"
        "审计机关和审计人员对在执行职务中知悉的国家秘密、工作秘密、商业秘密、个人隐私和个人信息，应当予以保密，不得泄露或者向他人非法提供。"
     methods := [.literal]
     conclusion := "第 16 条保护国家秘密、工作秘密、商业秘密、个人隐私和个人信息五类在执行职务中知悉的信息。"
     scopeNote := "五类信息均同样受第 40 条第 2 款公开限制及第 57 条违纪违法追责约束。" },
   [.stateSecret, .workSecret, .tradeSecret, .personalPrivacy, .personalInformation]⟩

@[legal_model] def protectedInfoKindTerms :
    LegalModel.EnumerationMapping protectedInfoKinds :=
  { entries := [
      ("国家秘密", [.stateSecret]),
      ("工作秘密", [.workSecret]),
      ("商业秘密", [.tradeSecret]),
      ("个人隐私", [.personalPrivacy]),
      ("个人信息", [.personalInformation])
    ] }

@[legal_model] def art16ConfidentialityBreach :
    LegalModel (FactStatus → Option ProtectedInfoKind → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := protectedInfoKinds.reading.source
     methods := [.literal]
     conclusion := "在执行职务中知悉五类信息之一，若发生泄露或向他人非法提供任一行为，即违反第 16 条保密义务。"
     scopeNote := "依法向有权机关移送、报送审计报告等合法提供不属于“向他人非法提供”。"
     externalFacts := ["执行职务中知悉事实、信息所属五类之一、发生泄露事实、向他人非法提供事实。"] },
   fun learnedInDuty kind leaked unlawfullyProvided =>
     let kindOk := match kind with
       | none => FactStatus.undetermined
       | some k => FactStatus.ofBool (decide (k ∈ protectedInfoKinds.expected))
     gated (learnedInDuty.and kindOk) (leaked.or unlawfullyProvided)⟩

theorem art16_confidentiality_breach_iff (k : ProtectedInfoKind) (d l p : FactStatus) :
    art16ConfidentialityBreach.expected d (some k) l p = .established ↔
      d = .established ∧ (l = .established ∨ p = .established) := by
  cases k <;> cases d <;> cases l <;> cases p <;> decide

/-! ## 第 17 条：审计人员履职保护与审计机关负责人任免双重保障 -/

@[legal_model] structure HeadTenureInput where
  isLocalAuditHead : FactStatus
  followsStatutoryProcedure : FactStatus
  priorConsultedSuperiorAudit : FactStatus
  isRemovalOrReplacement : FactStatus
  hasMisconductOrDisqualification : FactStatus

@[legal_model] structure Art17ProtectionResult where
  protectedInDuty : FactStatus
  interferenceOrRetaliationBreach : FactStatus
  headAppointmentOrRemovalLawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessArt17Protection :
    LegalModel (FactStatus → FactStatus → FactStatus → HeadTenureInput → Art17ProtectionResult) :=
  ⟨{ source := auditFamily.source .amended2021 17 "3"
        "审计机关负责人依照法定程序任免。审计机关负责人没有违法失职或者其他不符合任职条件的情况的，不得随意撤换。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨auditFamily.source .amended2021 17 "1"
         "审计人员依法执行职务，受法律保护。", .relatedProvision, "第 17 条第 1 款依法履职受保护。"⟩,
       ⟨auditFamily.source .amended2021 17 "2"
         "任何组织和个人不得拒绝、阻碍审计人员依法执行职务，不得打击报复审计人员。",
        .relatedProvision, "第 17 条第 2 款反拒绝阻碍与反打击报复。"⟩,
       ⟨auditFamily.source .amended2021 17 "4"
         "地方各级审计机关负责人的任免，应当事先征求上一级审计机关的意见。",
        .relatedProvision, "第 17 条第 4 款地方审计机关负责人任免须事先征求上一级审计机关意见。"⟩]
     conclusion := "审计人员依法履职受保护，禁止任何组织个人拒绝阻碍或打击报复；审计机关负责人无违法失职或其他不符任职条件情况不得随意撤换，且地方各级审计机关负责人任免必须事先征求上一级审计机关意见。"
     scopeNote := "中央审计长任免按宪法程序进行，不适用第 4 款“地方各级”前置征求意见条款。"
     externalFacts := ["审计人员依法履职、拒绝阻碍或打击报复事实、负责人层级与法定任免程序、事先征求上一级审计机关意见及撤换事由事实。"] },
   fun lawfulDuty obstructed retaliated h =>
     let consultOk := match h.isLocalAuditHead with
       | .established => h.priorConsultedSuperiorAudit
       | .negated => .established
       | .undetermined => .undetermined
     let removalCauseOk := match h.isRemovalOrReplacement with
       | .established => h.hasMisconductOrDisqualification
       | .negated => .established
       | .undetermined => .undetermined
     ⟨lawfulDuty,
      gated lawfulDuty (obstructed.or retaliated),
      allEstablished [h.followsStatutoryProcedure, consultOk, removalCauseOk]⟩⟩

theorem art17_arbitrary_removal_and_missing_consultation_barred :
    -- 地方审计机关负责人无违法失职且未事先征求上一级审计机关意见，撤换直接不合法
    (assessArt17Protection.expected .established .negated .negated
      ⟨.established, .established, .established, .established, .negated⟩).headAppointmentOrRemovalLawful =
      .negated ∧
    (assessArt17Protection.expected .established .negated .negated
      ⟨.established, .established, .negated, .negated, .negated⟩).headAppointmentOrRemovalLawful =
      .negated ∧
    (assessArt17Protection.expected .established .negated .negated
      ⟨.established, .established, .established, .established, .established⟩).headAppointmentOrRemovalLawful =
      .established := by
  decide

example :
    [auditPurposes.reading.source, assessArt2System.reading.source,
     assessArt3Legality.reading.source, assessAnnualAuditReport.reading.source,
     prohibitedInterferers.reading.source, auditConductStandards.reading.source,
     art7NationalAuditLeadership.reading.source, localAuditJurisdictions.reading.source,
     art9LocalAuditAccountability.reading.source, art10DispatchedAgency.reading.source,
     art11BudgetGuarantee.reading.source, art12WorkforceSupervision.reading.source,
     art13CompetenceAndSpecialists.reading.source, art14IndependenceProhibition.reading.source,
     art15MandatoryRecusal.reading.source, protectedInfoKinds.reading.source,
     assessArt17Protection.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(1, "1"), (2, "2"), (3, "2"), (4, "1"), (5, "1"), (6, "1"),
     (7, "1"), (8, "1"), (9, "1"), (10, "1"), (11, "1"), (12, "2"),
     (13, "1"), (14, "1"), (15, "1"), (16, "1"), (17, "3")] := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art1_audit_purpose_negated_iff (p : AuditPurpose) (a : FactStatus) :
    art1PurposeCheck.expected p a = .negated ↔ a = .negated := by
  cases p <;>
    simp [art1PurposeCheck, auditPurposes, FactStatus.and_eq_negated_iff,
      FactStatus.ofBool_eq_negated_iff]

theorem art2_system_tristate_iff (t : GovernmentTier) (a b c : FactStatus) :
    ((assessArt2System.expected t a b c).establishesAuditOrgan = .established ↔ t ≠ .township) ∧
    ((assessArt2System.expected t a b c).establishesAuditOrgan = .negated ↔ t = .township) ∧
    ((assessArt2System.expected t a b c).subjectToAuditSupervision = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · cases t <;> simp [assessArt2System]
  · cases t <;> simp [assessArt2System]
  · simp [assessArt2System, anyEstablished, FactStatus.or_eq_negated_iff]

theorem art3_legality_tristate_iff (inp : Art3LegalityInput) :
    (inp.isAuditOrgan ≠ .established →
      assessArt3Legality.expected inp = ⟨.undetermined, .undetermined⟩) ∧
    ((assessArt3Legality.expected inp).supervisionLawful = .negated ↔
      inp.isAuditOrgan = .established ∧
      (inp.withinStatutoryPowers = .negated ∨ inp.followsStatutoryProcedure = .negated)) ∧
    ((assessArt3Legality.expected inp).decisionAuthorized = .negated ↔
      inp.isAuditOrgan = .established ∧
      (inp.basedOnFiscalFinancialNorms = .negated ∨ inp.withinStatutoryPowers = .negated)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    cases ha : inp.isAuditOrgan
    · exact absurd ha hne
    · simp [assessArt3Legality, gated, ha]
    · simp [assessArt3Legality, gated, ha]
  · cases ha : inp.isAuditOrgan <;>
      simp [assessArt3Legality, gated, ha, FactStatus.and_eq_negated_iff]
  · cases ha : inp.isAuditOrgan <;>
      simp [assessArt3Legality, gated, ha, FactStatus.and_eq_negated_iff]

theorem art4_annual_report_tristate_iff (inp : AnnualReportInput) :
    (inp.tier = .township →
      assessAnnualAuditReport.expected inp = ⟨.undetermined, .undetermined, .undetermined⟩) ∧
    ((assessAnnualAuditReport.expected inp).workReportDutyMet = .established ↔
      inp.tier ≠ .township ∧
      inp.submittedAnnually = .established ∧
      inp.coversBudgetFinalAndFiscal = .established ∧
      inp.highlightsBudgetExecutionPerformance = .established ∧
      inp.coversStateResourcesAndAssets = .established) ∧
    ((assessAnnualAuditReport.expected inp).workReportDutyMet = .negated ↔
      inp.tier ≠ .township ∧
      (inp.submittedAnnually = .negated ∨
       inp.coversBudgetFinalAndFiscal = .negated ∨
       inp.highlightsBudgetExecutionPerformance = .negated ∨
       inp.coversStateResourcesAndAssets = .negated)) ∧
    ((assessAnnualAuditReport.expected inp).rectificationReportDutyMet = .established ↔
      inp.tier ≠ .township ∧ inp.rectificationAndHandlingReported = .established) ∧
    ((assessAnnualAuditReport.expected inp).rectificationReportDutyMet = .negated ↔
      inp.tier ≠ .township ∧ inp.rectificationAndHandlingReported = .negated) ∧
    ((assessAnnualAuditReport.expected inp).scResolutionPermitted = .established ↔
      inp.tier ≠ .township ∧ inp.standingCommitteeFindsNecessary = .established) ∧
    ((assessAnnualAuditReport.expected inp).scResolutionPermitted = .negated ↔
      inp.tier ≠ .township ∧ inp.standingCommitteeFindsNecessary = .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ht
    simp [assessAnnualAuditReport, gated, ht]
  · cases ht : inp.tier <;>
      simp [assessAnnualAuditReport, gated, allEstablished, ht, FactStatus.and_eq_established_iff]
  · cases ht : inp.tier <;>
      simp [assessAnnualAuditReport, gated, allEstablished, ht, FactStatus.and_eq_negated_iff]
  · cases ht : inp.tier <;> simp [assessAnnualAuditReport, gated, ht]
  · cases ht : inp.tier <;> simp [assessAnnualAuditReport, gated, ht]
  · cases ht : inp.tier <;> simp [assessAnnualAuditReport, gated, ht]
  · cases ht : inp.tier <;> simp [assessAnnualAuditReport, gated, ht]

theorem art5_interference_tristate_iff (l : FactStatus) (who : Option ProhibitedInterferer)
    (i : FactStatus) :
    (l ≠ .established → art5UnlawfulInterference.expected l who i = .undetermined) ∧
    (art5UnlawfulInterference.expected l who i = .established ↔
      l = .established ∧ who.isSome = true ∧ i = .established) ∧
    (art5UnlawfulInterference.expected l who i = .negated ↔
      l = .established ∧ i = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    cases l
    · exact absurd rfl hne
    · rfl
    · rfl
  · cases l <;> cases who with
    | none => simp [art5UnlawfulInterference, gated, FactStatus.and_eq_established_iff]
    | some w =>
      cases w <;>
        simp [art5UnlawfulInterference, prohibitedInterferers, gated,
          FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff]
  · cases l <;> cases who with
    | none => simp [art5UnlawfulInterference, gated, FactStatus.and_eq_negated_iff]
    | some w =>
      cases w <;>
        simp [art5UnlawfulInterference, prohibitedInterferers, gated,
          FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]

theorem art6_conduct_negated_iff (m o t h c : FactStatus) :
    (art6ConductCompliance.expected m o t h c = .negated ↔
      m = .established ∧ (o = .negated ∨ t = .negated ∨ h = .negated ∨ c = .negated)) ∧
    (m ≠ .established → art6ConductCompliance.expected m o t h c = .undetermined) := by
  constructor
  · cases m <;> simp [art6ConductCompliance, gated, allEstablished, FactStatus.and_eq_negated_iff]
  · intro hne
    cases m
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art7_national_audit_leadership_negated_iff (org : OrgId) (p h : FactStatus) :
    art7NationalAuditLeadership.expected org p h = .negated ↔
      org ≠ naoOrgId ∨ p = .negated ∨ h = .negated := by
  by_cases horg : org = naoOrgId <;>
    simp [art7NationalAuditLeadership, nationalAuditIdentity, horg,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]

theorem art8_local_dual_leadership_negated_iff (j : LocalAuditJurisdiction) (c s r : FactStatus) :
    art8LocalDualLeadership.expected j c s r = .negated ↔
      c = .negated ∨ s = .negated ∨ r = .negated := by
  cases j <;>
    simp [art8LocalDualLeadership, localAuditJurisdictions, allEstablished,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]

theorem art9_accountability_negated_iff (l g s b : FactStatus) :
    (l ≠ .established → art9LocalAuditAccountability.expected l g s b = ⟨.undetermined, .undetermined⟩) ∧
    ((art9LocalAuditAccountability.expected l g s b).dualReportingMet = .negated ↔
      l = .established ∧ (g = .negated ∨ s = .negated)) ∧
    ((art9LocalAuditAccountability.expected l g s b).superiorBusinessPrimacyMet = .negated ↔
      l = .established ∧ b = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    cases l
    · exact absurd rfl hne
    · rfl
    · rfl
  · cases l <;> simp [art9LocalAuditAccountability, gated, FactStatus.and_eq_negated_iff]
  · cases l <;> simp [art9LocalAuditAccountability, gated]

theorem art10_dispatched_agency_negated_iff (w g j d : FactStatus) :
    ((art10DispatchedAgency.expected w g j d).establishmentLawful = .negated ↔
      w = .negated ∨ g = .negated ∨ j = .negated) ∧
    ((art10DispatchedAgency.expected w g j d).auditWorkAuthorized = .negated ↔
      w = .negated ∨ g = .negated ∨ j = .negated ∨ d = .negated) := by
  simp [art10DispatchedAgency, allEstablished, FactStatus.and_eq_negated_iff, or_assoc]

theorem art11_budget_guarantee_negated_iff (n b : FactStatus) :
    (art11BudgetGuarantee.expected n b = .negated ↔ n = .established ∧ b = .negated) ∧
    (n ≠ .established → art11BudgetGuarantee.expected n b = .undetermined) := by
  constructor
  · cases n <;> simp [art11BudgetGuarantee, gated]
  · intro hne
    cases n
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art12_supervision_negated_iff (o b s a : FactStatus) :
    (art12WorkforceSupervision.expected o b s a = .negated ↔
      o = .established ∧ (b = .negated ∨ s = .negated ∨ a = .negated)) ∧
    (o ≠ .established → art12WorkforceSupervision.expected o b s a = .undetermined) := by
  constructor
  · cases o <;> simp [art12WorkforceSupervision, gated, allEstablished, FactStatus.and_eq_negated_iff]
  · intro hne
    cases o
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art13_competence_negated_iff (k c w s : FactStatus) :
    ((art13CompetenceAndSpecialists.expected k c w s).auditorQualified = .negated ↔
      k = .negated ∨ c = .negated) ∧
    ((art13CompetenceAndSpecialists.expected k c w s).externalSpecialistPermitted = .negated ↔
      w = .negated ∨ s = .negated) := by
  simp [art13CompetenceAndSpecialists, FactStatus.and_eq_negated_iff]

theorem art14_prohibition_negated_iff (a i op : FactStatus) :
    (art14IndependenceProhibition.expected a i op = .negated ↔
      a = .established ∧ i = .negated ∧ op = .negated) ∧
    (a ≠ .established → art14IndependenceProhibition.expected a i op = .undetermined) := by
  constructor
  · cases a <;> simp [art14IndependenceProhibition, gated, FactStatus.or_eq_negated_iff]
  · intro hne
    cases a
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art15_recusal_negated_iff (h u m : FactStatus) :
    (art15MandatoryRecusal.expected h u m = .negated ↔
      h = .established ∧ u = .negated ∧ m = .negated) ∧
    (h ≠ .established → art15MandatoryRecusal.expected h u m = .undetermined) := by
  constructor
  · cases h <;> simp [art15MandatoryRecusal, gated, FactStatus.or_eq_negated_iff]
  · intro hne
    cases h
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art16_confidentiality_breach_tristate_iff (d : FactStatus)
    (kind : Option ProtectedInfoKind) (l p : FactStatus) :
    (art16ConfidentialityBreach.expected d kind l p = .established ↔
      d = .established ∧ kind.isSome = true ∧ (l = .established ∨ p = .established)) ∧
    (art16ConfidentialityBreach.expected d kind l p = .negated ↔
      d = .established ∧ kind.isSome = true ∧ l = .negated ∧ p = .negated) := by
  constructor
  · cases d <;> cases kind with
    | none => simp [art16ConfidentialityBreach, gated, FactStatus.and]
    | some k =>
      cases k <;>
        simp [art16ConfidentialityBreach, protectedInfoKinds, gated,
          FactStatus.or_eq_established_iff, FactStatus.ofBool, FactStatus.and]
  · cases d <;> cases kind with
    | none => simp [art16ConfidentialityBreach, gated, FactStatus.and]
    | some k =>
      cases k <;>
        simp [art16ConfidentialityBreach, protectedInfoKinds, gated,
          FactStatus.or_eq_negated_iff, FactStatus.ofBool, FactStatus.and]

theorem art17_protection_tristate_iff (d o r : FactStatus) (h : HeadTenureInput) :
    (assessArt17Protection.expected d o r h).protectedInDuty = d ∧
    ((assessArt17Protection.expected d o r h).interferenceOrRetaliationBreach = .established ↔
      d = .established ∧ (o = .established ∨ r = .established)) ∧
    ((assessArt17Protection.expected d o r h).interferenceOrRetaliationBreach = .negated ↔
      d = .established ∧ o = .negated ∧ r = .negated) ∧
    (d ≠ .established →
      (assessArt17Protection.expected d o r h).interferenceOrRetaliationBreach = .undetermined) ∧
    ((assessArt17Protection.expected d o r h).headAppointmentOrRemovalLawful = .established ↔
      h.followsStatutoryProcedure = .established ∧
      (h.isLocalAuditHead = .negated ∨
        (h.isLocalAuditHead = .established ∧ h.priorConsultedSuperiorAudit = .established)) ∧
      (h.isRemovalOrReplacement = .negated ∨
        (h.isRemovalOrReplacement = .established ∧ h.hasMisconductOrDisqualification = .established))) ∧
    ((assessArt17Protection.expected d o r h).headAppointmentOrRemovalLawful = .negated ↔
      h.followsStatutoryProcedure = .negated ∨
      (h.isLocalAuditHead = .established ∧ h.priorConsultedSuperiorAudit = .negated) ∨
      (h.isRemovalOrReplacement = .established ∧ h.hasMisconductOrDisqualification = .negated)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · cases d <;> simp [assessArt17Protection, gated, FactStatus.or_eq_established_iff]
  · cases d <;> simp [assessArt17Protection, gated, FactStatus.or_eq_negated_iff]
  · intro hne
    cases d
    · exact absurd rfl hne
    · rfl
    · rfl
  · cases hl : h.isLocalAuditHead <;> cases hr : h.isRemovalOrReplacement <;>
      simp [assessArt17Protection, allEstablished, hl, hr, FactStatus.and_eq_established_iff]
  · cases hl : h.isLocalAuditHead <;> cases hr : h.isRemovalOrReplacement <;>
      simp [assessArt17Protection, allEstablished, hl, hr, FactStatus.and_eq_negated_iff]

end CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditInstitutions
