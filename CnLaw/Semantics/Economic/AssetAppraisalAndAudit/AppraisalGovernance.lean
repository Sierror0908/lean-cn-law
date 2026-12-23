import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AppraisalGeneral

/-!
# 《中华人民共和国资产评估法》行业协会治理与行政监督管理
2016-07-02 通过，2016-12-01 施行。全国目录编号 `cn_05_047`；
条文逐字核对自固定官方镜像 `法律/资产评估法`（`lexifina/china-law@8cfb75cfc5`）。

## 模块范围与阅读导航
- **第 33–38 条（第五章 行业协会）**：自律组织性质与全国/地方分级设立、章程制定/核准/备案三步流程、会员平等权利义务与名单公开、行业协会九项法定职责枚举映射、跨协会沟通协作机制、会费标准通过公开及禁止以会费数额作为任职条件和禁止侵占私分挪用；
- **第 39–43 条（第六章 监督管理）**：国务院评估行政管理部门制定基本准则与监管办法、设区的市级以上地方监管与行政处罚通报公开、对行业协会的监督检查与投诉调查处理、禁止违法限制评估机构依法开展业务、禁止行政部门与协会/机构存在人员资金关联及利用职权招揽业务。
-/

namespace CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AppraisalGovernance

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AppraisalGeneral

@[legal_auxiliary "三值析取成立的等价刻画"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的等价刻画"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第 33 条：评估行业协会自律性质与全国/地方层级设立 -/

/-- 第 33 条第 2 款明列的两级行业协会类别。 -/
@[legal_model, legal_non_action] inductive AssociationTier where
  | national
  | localLevel
  deriving DecidableEq, Repr

@[legal_model] def associationTiers : LegalModel (List AssociationTier) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 33, "2"⟩,
        "评估行业按照专业领域设立全国性评估行业协会，根据需要设立地方性评估行业协会。"⟩
     methods := [.literal]
     conclusion := "评估行业按专业领域设全国性协会，并可根据需要设地方性协会。"
     scopeNote := "仅区分本款两级协会设立口径，不判断具体某专业领域已设立协会名单。" },
   [.national, .localLevel]⟩

@[legal_model] def associationTierTerms : LegalModel.EnumerationMapping associationTiers :=
  { entries := [
      ("全国性评估行业协会", [.national]),
      ("地方性评估行业协会", [.localLevel])
    ] }

@[legal_model] def selfRegulatoryGovernance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 33, "1"⟩,
        "评估行业协会是评估机构和评估专业人员的自律性组织，依照法律、行政法规和章程实行自律管理。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨associationTiers.reading.source, .relatedProvision,
       "第 33 条第 2 款区分全国性与地方性协会。"⟩]
     conclusion := "评估行业协会须同时依照法律、行政法规和章程实行自律管理。"
     scopeNote := "仅核对第 33 条自律管理依据完整性，不自动认定章程本身已获核准。"
     externalFacts := ["协会主体身份、依照法律、依照行政法规及依照章程实行自律管理。"] },
   fun isAssoc byLaw byAdminReg byCharter =>
     gated isAssoc (allEstablished [byLaw, byAdminReg, byCharter])⟩

theorem art33_self_regulation_iff (a l r c : FactStatus) :
    selfRegulatoryGovernance.expected a l r c = .established ↔
      a = .established ∧ l = .established ∧ r = .established ∧ c = .established := by
  cases a <;>
    simp [selfRegulatoryGovernance, gated, allEstablished, FactStatus.and_eq_established_iff]

/-! ## 第 34 条：行业协会章程三步生效程序（制定、核准、备案） -/

@[legal_model] structure CharterProcedureInput where
  adoptedByMemberAssembly : FactStatus
  approvedByRegistrationOrgan : FactStatus
  filedWithAppraisalAdminDept : FactStatus

@[legal_model] def charterProcedureValid : LegalModel (CharterProcedureInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 34, "1"⟩,
        "评估行业协会的章程由会员代表大会制定，报登记管理机关核准，并报有关评估行政管理部门备案。"⟩
     methods := [.literal]
     conclusion := "协会章程须经会员代表大会制定、登记管理机关核准及有关评估行政管理部门备案三道程序，缺一不可。"
     scopeNote := "仅核对三项程序节点是否齐备，不替代登记管理机关对章程合法性的实体审查。"
     externalFacts := ["会员代表大会制定、报登记管理机关核准、报有关评估行政管理部门备案事实。"] },
   fun inp =>
     allEstablished [inp.adoptedByMemberAssembly,
       inp.approvedByRegistrationOrgan, inp.filedWithAppraisalAdminDept]⟩

theorem art34_charter_procedure_iff (inp : CharterProcedureInput) :
    charterProcedureValid.expected inp = .established ↔
      inp.adoptedByMemberAssembly = .established ∧
      inp.approvedByRegistrationOrgan = .established ∧
      inp.filedWithAppraisalAdminDept = .established := by
  cases inp with
  | mk a b c =>
    simp [charterProcedureValid, allEstablished, FactStatus.and_eq_established_iff]

theorem art34_unapproved_charter_invalid (a c : FactStatus) :
    charterProcedureValid.expected ⟨a, .negated, c⟩ = .negated := by
  cases a <;> cases c <;> decide

/-! ## 第 35 条：会员平等权义与会员名单公开 -/

@[legal_model] structure MembershipEqualityResult where
  equalRightsAndDuties : FactStatus
  rosterPublished : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessMembershipAndRoster :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → MembershipEqualityResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 35, "1"⟩,
        "评估机构、评估专业人员加入有关评估行业协会，平等享有章程规定的权利，履行章程规定的义务。有关评估行业协会公布加入本协会的评估机构、评估专业人员名单。"⟩
     methods := [.literal]
     conclusion := "已加入协会的评估机构或专业人员平等享有章程权利并履行章程义务；协会须公布已加入的评估机构和专业人员名单。"
     scopeNote := "未加入协会者不适用本条章程内权义，且协会不得以非会员身份强行收缴会费。"
     externalFacts := ["主体为评估机构或评估专业人员、已加入该协会、章程权义平等落实、协会名单公开事实。"] },
   fun isMember equalTreatment institutionsPublished professionalsPublished =>
     ⟨gated isMember equalTreatment,
      institutionsPublished.and professionalsPublished⟩⟩

theorem art35_membership_iff (m e i p : FactStatus) :
    ((assessMembershipAndRoster.expected m e i p).equalRightsAndDuties = .established ↔
      m = .established ∧ e = .established) ∧
    ((assessMembershipAndRoster.expected m e i p).rosterPublished = .established ↔
      i = .established ∧ p = .established) := by
  constructor
  · cases m <;> cases e <;> simp [assessMembershipAndRoster, gated]
  · exact FactStatus.and_eq_established_iff i p

/-! ## 第 36 条：评估行业协会九项法定职责 -/

/-- 第 36 条明列的评估行业协会九项职责。 -/
@[legal_model, legal_non_action] inductive AssociationDuty where
  | selfRegulationRules
  | practiceAndEthicsStandards
  | continuingEducation
  | publicCreditArchive
  | inspectRiskMechanism
  | complaintsAppealsMediation
  | reportInspectionAndDiscipline
  | protectMemberLawfulRights
  | otherCharterAndStatutoryDuties
  deriving DecidableEq, Repr

@[legal_model] def associationDuties : LegalModel (List AssociationDuty) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 36, "1"⟩,
        "评估行业协会履行下列职责："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 36, "1.1"⟩,
         "（一）制定会员自律管理办法，对会员实行自律管理；"⟩, .relatedProvision, "第 36 条第 1 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 36, "1.2"⟩,
         "（二）依据评估基本准则制定评估执业准则和职业道德准则；"⟩, .relatedProvision, "第 36 条第 2 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 36, "1.3"⟩,
         "（三）组织开展会员继续教育；"⟩, .relatedProvision, "第 36 条第 3 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 36, "1.4"⟩,
         "（四）建立会员信用档案，将会员遵守法律、行政法规和评估准则的情况记入信用档案，并向社会公开；"⟩, .relatedProvision, "第 36 条第 4 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 36, "1.5"⟩,
         "（五）检查会员建立风险防范机制的情况；"⟩, .relatedProvision, "第 36 条第 5 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 36, "1.6"⟩,
         "（六）受理对会员的投诉、举报，受理会员的申诉，调解会员执业纠纷；"⟩, .relatedProvision, "第 36 条第 6 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 36, "1.7"⟩,
         "（七）规范会员从业行为，定期对会员出具的评估报告进行检查，按照章程规定对会员给予奖惩，并将奖惩情况及时报告有关评估行政管理部门；"⟩, .relatedProvision, "第 36 条第 7 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 36, "1.8"⟩,
         "（八）保障会员依法开展业务，维护会员合法权益；"⟩, .relatedProvision, "第 36 条第 8 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 36, "1.9"⟩,
         "（九）法律、行政法规和章程规定的其他职责。"⟩, .relatedProvision, "第 36 条第 9 项。"⟩]
     conclusion := "评估行业协会承担九项法定自律职责，其中执业准则与职业道德准则须依据评估基本准则制定，会员奖惩情况须及时报告有关评估行政管理部门。"
     scopeNote := "第 9 项其他职责须另有法律、行政法规或经核准章程依据。" },
   [.selfRegulationRules, .practiceAndEthicsStandards, .continuingEducation,
    .publicCreditArchive, .inspectRiskMechanism, .complaintsAppealsMediation,
    .reportInspectionAndDiscipline, .protectMemberLawfulRights,
    .otherCharterAndStatutoryDuties]⟩

@[legal_model] def associationDutyTerms : LegalModel.EnumerationMapping associationDuties :=
  { entries := [
      ("制定会员自律管理办法", [.selfRegulationRules]),
      ("制定评估执业准则和职业道德准则", [.practiceAndEthicsStandards]),
      ("组织开展会员继续教育", [.continuingEducation]),
      ("建立会员信用档案", [.publicCreditArchive]),
      ("检查会员建立风险防范机制的情况", [.inspectRiskMechanism]),
      ("调解会员执业纠纷", [.complaintsAppealsMediation]),
      ("定期对会员出具的评估报告进行检查", [.reportInspectionAndDiscipline]),
      ("维护会员合法权益", [.protectMemberLawfulRights]),
      ("法律、行政法规和章程规定的其他职责", [.otherCharterAndStatutoryDuties])
    ] }

/-- 第 36 条第 2、4、7 项关键合规律性核查：执业准则须依据基本准则、信用档案须向社会公开、奖惩须及时报行政部门。 -/
@[legal_model] def associationCoreDutyCompliance :
    LegalModel (FactStatus → AssociationDuty → FactStatus → FactStatus) :=
  ⟨{ source := associationDuties.reading.source
     methods := [.literal]
     supporting := associationDuties.reading.supporting
     conclusion := "经核实协会身份及对应法定职责项的履行前提，方可判定履行该项职责合规。"
     scopeNote := "仅核对单次职责项的法定归属与外部履行状态，不推定协会已全面履行其余八项职责。"
     externalFacts := ["协会主体身份、对应职责项的实质履行与法定前置要求（如依据基本准则、向社会公开、及时报告行政部门）。"] },
   fun isAssoc duty fulfilled =>
     gated isAssoc ((FactStatus.ofBool (decide (duty ∈ associationDuties.expected))).and fulfilled)⟩

theorem art36_duty_compliance_iff (a f : FactStatus) (d : AssociationDuty) :
    associationCoreDutyCompliance.expected a d f = .established ↔
      a = .established ∧ f = .established := by
  cases a <;> cases d <;> cases f <;> decide

/-! ## 第 37 条：跨行业协会沟通协作与信息共享机制 -/

@[legal_model] def interAssociationCoordination :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 37, "1"⟩,
        "有关评估行业协会应当建立沟通协作和信息共享机制，根据需要制定共同的行为规范，促进评估行业健康有序发展。"⟩
     methods := [.literal]
     conclusion := "有关评估行业协会负有建立沟通协作机制与信息共享机制两项法定强制义务，制定共同行为规范为根据需要进行的裁量项。"
     scopeNote := "仅判断沟通协作与信息共享两项必尽义务，不将“根据需要制定共同的行为规范”强行转为无条件义务。"
     externalFacts := ["主体为有关评估行业协会、已建立沟通协作机制、已建立信息共享机制。"] },
   fun isAssoc hasCommunication hasInfoSharing =>
     gated isAssoc (hasCommunication.and hasInfoSharing)⟩

theorem art37_coordination_iff (a c s : FactStatus) :
    interAssociationCoordination.expected a c s = .established ↔
      a = .established ∧ c = .established ∧ s = .established := by
  cases a <;> cases c <;> cases s <;> decide

/-! ## 第 38 条：会费标准公开、禁以会费定职务与禁侵占私分挪用 -/

@[legal_model] structure DuesGovernanceInput where
  isAssociation : FactStatus
  standardApprovedByAssembly : FactStatus
  standardPubliclyDisclosed : FactStatus
  duesTiedToOfficeHolding : FactStatus
  supervisedByAssemblyAndAuthority : FactStatus
  anyEmbezzlementOrMisappropriation : FactStatus

@[legal_model] structure DuesGovernanceResult where
  collectionStandardLawful : FactStatus
  officeConditionBreached : FactStatus
  custodyAndSupervisionLawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessDuesGovernance :
    LegalModel (DuesGovernanceInput → DuesGovernanceResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 38, "1"⟩,
        "评估行业协会收取会员会费的标准，由会员代表大会通过，并向社会公开。不得以会员交纳会费数额作为其在行业协会中担任职务的条件。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 38, "2"⟩,
         "会费的收取、使用接受会员代表大会和有关部门的监督，任何组织或者个人不得侵占、私分和挪用。"⟩,
        .relatedProvision, "第 38 条第 2 款会费监督及禁止侵占、私分和挪用。"⟩]
     conclusion := "会费标准须经会员代表大会通过并向社会公开；以交纳会费数额作为担任协会职务条件直接违法；会费收支须接受双重监督且零侵占私分挪用。"
     scopeNote := "即使会费标准已公开，只要将缴费数额与任职挂钩仍构成第 38 条第 1 款后句违反。"
     externalFacts := ["协会主体身份、会费标准通过与公开、是否以会费数额作为任职条件、接受监督及是否存在侵占/私分/挪用。"] },
   fun inp =>
     ⟨gated inp.isAssociation
        (inp.standardApprovedByAssembly.and inp.standardPubliclyDisclosed),
      gated inp.isAssociation inp.duesTiedToOfficeHolding,
      gated inp.isAssociation
        (inp.supervisedByAssemblyAndAuthority.and inp.anyEmbezzlementOrMisappropriation.not)⟩⟩

theorem art38_pay_to_play_breach (inp : DuesGovernanceInput)
    (ha : inp.isAssociation = .established) (ht : inp.duesTiedToOfficeHolding = .established) :
    (assessDuesGovernance.expected inp).officeConditionBreached = .established := by
  cases inp with
  | mk a s p t su em =>
    simp only at ha ht; subst ha; subst ht; rfl

theorem art38_custody_lawful_iff (inp : DuesGovernanceInput)
    (ha : inp.isAssociation = .established) :
    (assessDuesGovernance.expected inp).custodyAndSupervisionLawful = .established ↔
      inp.supervisedByAssemblyAndAuthority = .established ∧
      inp.anyEmbezzlementOrMisappropriation = .negated := by
  cases inp with
  | mk a s p t su em =>
    simp only at ha; subst ha
    simp [assessDuesGovernance, gated, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-! ## 第 39–43 条：行政监管立法权、处罚通报公开、协会检查及监管部门禁令 -/

@[legal_model] def stateCouncilRulemaking :
    LegalModel (SupervisionLevel → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 39, "1"⟩,
        "国务院有关评估行政管理部门组织制定评估基本准则和评估行业监督管理办法。"⟩
     methods := [.literal]
     conclusion := "仅国务院有关评估行政管理部门有权依据本条组织制定评估基本准则和评估行业监督管理办法，地方评估行政管理部门不具本条制定权。"
     scopeNote := "仅核对第 39 条制定主体层级与法定文本类别（评估基本准则或评估行业监督管理办法）。"
     externalFacts := ["制定主体行政层级、制定对象是否为评估基本准则或监督管理办法、是否属于职责分工范围。"] },
   fun lvl withinDivision isBasicStandardsOrMeasures =>
     match lvl with
     | .stateCouncil => withinDivision.and isBasicStandardsOrMeasures
     | _ => .negated⟩

theorem art39_only_state_council_formulates_basic_standards (d m : FactStatus) :
    (stateCouncilRulemaking.expected .stateCouncil d m = .established ↔
      d = .established ∧ m = .established) ∧
    stateCouncilRulemaking.expected .provincial d m = .negated ∧
    stateCouncilRulemaking.expected .prefecturalCity d m = .negated := by
  exact ⟨FactStatus.and_eq_established_iff d m, rfl, rfl⟩

@[legal_model] structure AdminPenaltyProcedureInput where
  level : SupervisionLevel
  withinDivision : FactStatus
  penaltyLawfullyImposed : FactStatus
  notifiedAssociationTimely : FactStatus
  disclosedPubliclyLawfully : FactStatus

@[legal_model] def adminSupervisionAndDisclosure :
    LegalModel (AdminPenaltyProcedureInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 40, "1"⟩,
        "设区的市级以上人民政府有关评估行政管理部门依据各自职责，负责监督管理评估行业，对评估机构和评估专业人员的违法行为依法实施行政处罚，将处罚情况及时通报有关评估行业协会，并依法向社会公开。"⟩
     methods := [.literal]
     conclusion := "行政处罚与后续治理须同时满足设区的市级以上（含国务院层面）层级权限、依据职责、依法处罚、及时通报有关行业协会并依法向社会公开。"
     scopeNote := "县级及以下部门不具备本条行政处罚与监管职权；未通报行业协会或未依法公开即未完整履行本条程序义务。"
     externalFacts := ["机关行政层级、职责分工、依法实施处罚、及时通报行业协会、依法向社会公开事实。"] },
   fun inp =>
     let levelOk := match inp.level with
       | .stateCouncil | .provincial | .prefecturalCity => FactStatus.established
       | .county | .township => .negated
     allEstablished [levelOk, inp.withinDivision, inp.penaltyLawfullyImposed,
       inp.notifiedAssociationTimely, inp.disclosedPubliclyLawfully]⟩

theorem art40_county_barred_and_disclosure_required (inp : AdminPenaltyProcedureInput) :
    (inp.level = .county → adminSupervisionAndDisclosure.expected inp = .negated) ∧
    (inp.level = .prefecturalCity →
      (adminSupervisionAndDisclosure.expected inp = .established ↔
        inp.withinDivision = .established ∧ inp.penaltyLawfullyImposed = .established ∧
        inp.notifiedAssociationTimely = .established ∧
        inp.disclosedPubliclyLawfully = .established)) := by
  constructor
  · intro hl
    cases inp with
    | mk l d p n pub =>
      simp only at hl; subst hl; rfl
  · intro hl
    cases inp with
    | mk l d p n pub =>
      simp only at hl; subst hl
      simp [adminSupervisionAndDisclosure, allEstablished, FactStatus.and_eq_established_iff]

@[legal_model] def associationInspectionDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 41, "1"⟩,
        "评估行政管理部门对有关评估行业协会实施监督检查，对检查发现的问题和针对协会的投诉、举报，应当及时调查处理。"⟩
     methods := [.literal]
     conclusion := "评估行政管理部门对检查发现的问题或针对协会的投诉举报，任一触发即负有及时调查处理义务。"
     scopeNote := "两类触发源（检查发现问题、投诉举报）为析取关系；未及时调查处理即构成履职缺失。"
     externalFacts := ["部门主体身份、检查发现问题、收到针对协会的投诉举报、已及时调查处理事实。"] },
   fun isDept issueFound complaintReceived timelyHandled =>
     gated isDept (gated (issueFound.or complaintReceived) timelyHandled)⟩

theorem art41_inspection_trigger_iff (i c h : FactStatus) :
    associationInspectionDuty.expected .established i c h = .established ↔
      (i = .established ∨ c = .established) ∧ h = .established := by
  cases i <;> cases c <;> cases h <;> decide

@[legal_model] def unlawfulBusinessRestriction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 42, "1"⟩,
        "评估行政管理部门不得违反本法规定，对评估机构依法开展业务进行限制。"⟩
     methods := [.literal]
     conclusion := "评估行政管理部门违反本法规定，对评估机构依法开展业务施加限制的，直接触发本条禁止。"
     scopeNote := "依法采取的责令停业等法定行政处罚不属于“违反本法规定”的限制，须先核定是否违反本法及机构是否依法开展业务。"
     externalFacts := ["主体为评估行政管理部门、限制行为违反本法规定、评估机构系依法开展业务。"] },
   fun isDept violatesThisLaw restrictsLawfulBusiness =>
     gated isDept (violatesThisLaw.and restrictsLawfulBusiness)⟩

theorem art42_unlawful_restriction_iff (d v r : FactStatus) :
    unlawfulBusinessRestriction.expected d v r = .established ↔
      d = .established ∧ v = .established ∧ r = .established := by
  cases d <;> cases v <;> cases r <;> decide

@[legal_model] structure RegulatorIntegrityInput where
  isDept : FactStatus
  personnelLinkWithAssocOrInst : FactStatus
  fundingLinkWithAssocOrInst : FactStatus
  usesPowerToSolicitBusiness : FactStatus

@[legal_model] def regulatorIntegrityBreach :
    LegalModel (RegulatorIntegrityInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 43, "1"⟩,
        "评估行政管理部门不得与评估行业协会、评估机构存在人员或者资金关联，不得利用职权为评估机构招揽业务。"⟩
     methods := [.literal]
     conclusion := "评估行政管理部门存在与行业协会/评估机构的人员关联、资金关联，或利用职权为评估机构招揽业务三者之一的，即构成第 43 条违反。"
     scopeNote := "三项禁止相互独立，满足任一项即触发违反，不要求同时具备。"
     externalFacts := ["部门主体身份、人员关联、资金关联及利用职权为机构招揽业务的各自事实。"] },
   fun inp =>
     gated inp.isDept (anyEstablished
       [inp.personnelLinkWithAssocOrInst, inp.fundingLinkWithAssocOrInst,
        inp.usesPowerToSolicitBusiness])⟩

theorem art43_integrity_breach_iff (inp : RegulatorIntegrityInput) :
    regulatorIntegrityBreach.expected inp = .established ↔
      inp.isDept = .established ∧
      (inp.personnelLinkWithAssocOrInst = .established ∨
       inp.fundingLinkWithAssocOrInst = .established ∨
       inp.usesPowerToSolicitBusiness = .established) := by
  cases inp with
  | mk d p f s =>
    cases d <;>
      simp [regulatorIntegrityBreach, gated, anyEstablished, or_eq_established_iff]

example :
    [associationTiers.reading.source, selfRegulatoryGovernance.reading.source,
     charterProcedureValid.reading.source, assessMembershipAndRoster.reading.source,
     associationDuties.reading.source, interAssociationCoordination.reading.source,
     assessDuesGovernance.reading.source, stateCouncilRulemaking.reading.source,
     adminSupervisionAndDisclosure.reading.source, associationInspectionDuty.reading.source,
     unlawfulBusinessRestriction.reading.source, regulatorIntegrityBreach.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(33, "2"), (33, "1"), (34, "1"), (35, "1"), (36, "1"), (37, "1"),
     (38, "1"), (39, "1"), (40, "1"), (41, "1"), (42, "1"), (43, "1")] := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art33_self_regulation_negated_iff (a l r c : FactStatus) :
    (selfRegulatoryGovernance.expected a l r c = .negated ↔
      a = .established ∧ (l = .negated ∨ r = .negated ∨ c = .negated)) ∧
    (a ≠ .established → selfRegulatoryGovernance.expected a l r c = .undetermined) := by
  constructor
  · cases a <;>
      simp [selfRegulatoryGovernance, gated, allEstablished, FactStatus.and_eq_negated_iff]
  · intro hne
    cases a
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art34_charter_procedure_negated_iff (inp : CharterProcedureInput) :
    charterProcedureValid.expected inp = .negated ↔
      inp.adoptedByMemberAssembly = .negated ∨
      inp.approvedByRegistrationOrgan = .negated ∨
      inp.filedWithAppraisalAdminDept = .negated := by
  simp [charterProcedureValid, allEstablished, FactStatus.and_eq_negated_iff]

theorem art35_membership_negated_iff (m e i p : FactStatus) :
    (m ≠ .established → (assessMembershipAndRoster.expected m e i p).equalRightsAndDuties = .undetermined) ∧
    ((assessMembershipAndRoster.expected m e i p).equalRightsAndDuties = .negated ↔
      m = .established ∧ e = .negated) ∧
    ((assessMembershipAndRoster.expected m e i p).rosterPublished = .negated ↔
      i = .negated ∨ p = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    cases m
    · exact absurd rfl hne
    · rfl
    · rfl
  · cases m <;> simp [assessMembershipAndRoster, gated]
  · simp [assessMembershipAndRoster, FactStatus.and_eq_negated_iff]

theorem art36_duty_compliance_negated_iff (a f : FactStatus) (d : AssociationDuty) :
    (associationCoreDutyCompliance.expected a d f = .negated ↔
      a = .established ∧ f = .negated) ∧
    (a ≠ .established → associationCoreDutyCompliance.expected a d f = .undetermined) := by
  constructor
  · cases a <;> cases d <;>
      simp [associationCoreDutyCompliance, associationDuties, gated,
        FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]
  · intro hne
    cases a
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art37_coordination_negated_iff (a c s : FactStatus) :
    (interAssociationCoordination.expected a c s = .negated ↔
      a = .established ∧ (c = .negated ∨ s = .negated)) ∧
    (a ≠ .established → interAssociationCoordination.expected a c s = .undetermined) := by
  constructor
  · cases a <;> simp [interAssociationCoordination, gated, FactStatus.and_eq_negated_iff]
  · intro hne
    cases a
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art38_dues_governance_tristate_iff (inp : DuesGovernanceInput) :
    (inp.isAssociation ≠ .established →
      assessDuesGovernance.expected inp = ⟨.undetermined, .undetermined, .undetermined⟩) ∧
    ((assessDuesGovernance.expected inp).collectionStandardLawful = .established ↔
      inp.isAssociation = .established ∧
      inp.standardApprovedByAssembly = .established ∧
      inp.standardPubliclyDisclosed = .established) ∧
    ((assessDuesGovernance.expected inp).collectionStandardLawful = .negated ↔
      inp.isAssociation = .established ∧
      (inp.standardApprovedByAssembly = .negated ∨
       inp.standardPubliclyDisclosed = .negated)) ∧
    ((assessDuesGovernance.expected inp).officeConditionBreached = .established ↔
      inp.isAssociation = .established ∧ inp.duesTiedToOfficeHolding = .established) ∧
    ((assessDuesGovernance.expected inp).officeConditionBreached = .negated ↔
      inp.isAssociation = .established ∧ inp.duesTiedToOfficeHolding = .negated) ∧
    ((assessDuesGovernance.expected inp).custodyAndSupervisionLawful = .negated ↔
      inp.isAssociation = .established ∧
      (inp.supervisedByAssemblyAndAuthority = .negated ∨
       inp.anyEmbezzlementOrMisappropriation = .established)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    cases ha : inp.isAssociation
    · exact absurd ha hne
    · simp [assessDuesGovernance, gated, ha]
    · simp [assessDuesGovernance, gated, ha]
  · cases ha : inp.isAssociation <;>
      simp [assessDuesGovernance, gated, ha, FactStatus.and_eq_established_iff]
  · cases ha : inp.isAssociation <;>
      simp [assessDuesGovernance, gated, ha, FactStatus.and_eq_negated_iff]
  · cases ha : inp.isAssociation <;> simp [assessDuesGovernance, gated, ha]
  · cases ha : inp.isAssociation <;> simp [assessDuesGovernance, gated, ha]
  · cases ha : inp.isAssociation <;>
      simp [assessDuesGovernance, gated, ha, FactStatus.and_eq_negated_iff,
        FactStatus.not_eq_negated_iff]

theorem art39_state_council_rulemaking_tristate_iff (lvl : SupervisionLevel) (d m : FactStatus) :
    (stateCouncilRulemaking.expected lvl d m = .established ↔
      lvl = .stateCouncil ∧ d = .established ∧ m = .established) ∧
    (stateCouncilRulemaking.expected lvl d m = .negated ↔
      lvl ≠ .stateCouncil ∨ d = .negated ∨ m = .negated) := by
  constructor
  · cases lvl <;> simp [stateCouncilRulemaking, FactStatus.and_eq_established_iff]
  · cases lvl <;> simp [stateCouncilRulemaking, FactStatus.and_eq_negated_iff]

theorem art40_admin_supervision_tristate_iff (inp : AdminPenaltyProcedureInput) :
    (adminSupervisionAndDisclosure.expected inp = .established ↔
      (inp.level = .stateCouncil ∨ inp.level = .provincial ∨ inp.level = .prefecturalCity) ∧
      inp.withinDivision = .established ∧
      inp.penaltyLawfullyImposed = .established ∧
      inp.notifiedAssociationTimely = .established ∧
      inp.disclosedPubliclyLawfully = .established) ∧
    (adminSupervisionAndDisclosure.expected inp = .negated ↔
      (inp.level = .county ∨ inp.level = .township) ∨
      inp.withinDivision = .negated ∨
      inp.penaltyLawfullyImposed = .negated ∨
      inp.notifiedAssociationTimely = .negated ∨
      inp.disclosedPubliclyLawfully = .negated) := by
  constructor
  · cases hl : inp.level <;>
      simp [adminSupervisionAndDisclosure, allEstablished, hl, FactStatus.and_eq_established_iff]
  · cases hl : inp.level <;>
      simp [adminSupervisionAndDisclosure, allEstablished, hl, FactStatus.and_eq_negated_iff]

theorem art41_inspection_trigger_tristate_iff (d i c h : FactStatus) :
    (d ≠ .established → associationInspectionDuty.expected d i c h = .undetermined) ∧
    (associationInspectionDuty.expected d i c h = .established ↔
      d = .established ∧ (i = .established ∨ c = .established) ∧ h = .established) ∧
    (associationInspectionDuty.expected d i c h = .negated ↔
      d = .established ∧ (i = .established ∨ c = .established) ∧ h = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    cases d
    · exact absurd rfl hne
    · rfl
    · rfl
  · cases d <;> cases i <;> cases c <;>
      simp [associationInspectionDuty, gated, FactStatus.or]
  · cases d <;> cases i <;> cases c <;>
      simp [associationInspectionDuty, gated, FactStatus.or]

theorem art42_unlawful_restriction_negated_iff (d v r : FactStatus) :
    (unlawfulBusinessRestriction.expected d v r = .negated ↔
      d = .established ∧ (v = .negated ∨ r = .negated)) ∧
    (d ≠ .established → unlawfulBusinessRestriction.expected d v r = .undetermined) := by
  constructor
  · cases d <;> simp [unlawfulBusinessRestriction, gated, FactStatus.and_eq_negated_iff]
  · intro hne
    cases d
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art43_integrity_breach_negated_iff (inp : RegulatorIntegrityInput) :
    (regulatorIntegrityBreach.expected inp = .negated ↔
      inp.isDept = .established ∧
      inp.personnelLinkWithAssocOrInst = .negated ∧
      inp.fundingLinkWithAssocOrInst = .negated ∧
      inp.usesPowerToSolicitBusiness = .negated) ∧
    (inp.isDept ≠ .established → regulatorIntegrityBreach.expected inp = .undetermined) := by
  constructor
  · cases hd : inp.isDept <;>
      simp [regulatorIntegrityBreach, gated, anyEstablished, hd, FactStatus.or_eq_negated_iff]
  · intro hne
    cases hd : inp.isDept
    · exact absurd hd hne
    · simp [regulatorIntegrityBreach, gated, hd]
    · simp [regulatorIntegrityBreach, gated, hd]

end CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AppraisalGovernance
