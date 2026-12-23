import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国国家安全法》职责分工与国家安全制度（第 39、41–58、61–63、65–68 条）

- 正式法名：《中华人民共和国国家安全法》（全国目录 `cn_02_040`）
- 版本与生效：2015 年 7 月 1 日通过、公布并施行（中华人民共和国主席令第二十九号）
  （官方全文见中国人大网 `http://www.npc.gov.cn/npc/c2/c10134/201905/t20190521_259980.html`，固定镜像 `lexifina/china-law@8cfb75cf/法律/国家安全法`）
- 已建模条款：第三章未覆盖条款（第 39、41–43 条）与第四章未覆盖条款（第 44–58、61–63、65–68 条），共 26 条；与既有 `Duties.lean`（第 35–38、40、59、60、64、83 条）无缝互补。
- 阅读导航：
  1. 中央部门、司法检察、专门机关与国家机关工作人员依法履职红线（第 39、41–43 条）
  2. 国家安全工作机制、会商、协同联动与决策咨询（第 44–50 条）
  3. 情报信息收集、研判、上报与“四不得”禁令（第 51–54 条）
  4. 风险预案、定期评估、监测预警与县级以上逐级/越级上报规则（第 55–58 条）
  5. 省级安全审查与危机管控：重大事件启动、紧急/战争/动员后特别措施门槛、比例与最小侵害原则、信息发布与及时解除（第 61–63、65–68 条）
  6. 跨条文边界证明：第 63 条“重大事件”不足以单独解锁第 65 条特别限权措施；第 58 条乡级政府未列入越级/逐级上报主体边界。
- 共用计算口径与边界：
  - 所有需外部认定的事实均采用三态 `CnLaw.Organization.FactStatus`，各条定理同步刻画 `= .established` 与 `= .negated` 充要条件以数学锁定 `.undetermined` 不塌缩。
  - 机关职责严格区分审判权（法院）、检察权（检察院）与侦查/拘留/预审/执行逮捕（国安、公安机关），绝不混同。
-/

namespace CnLaw.Semantics.Constitutional.NationalSecurity.OrgansAndMechanisms

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.LawSource

/-! ## 三值逻辑辅助引理 -/

@[legal_auxiliary "三值列表合取为 negated 的充要条件（数学锁定 undetermined 不塌缩）"]
private theorem all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, List.mem_cons, exists_eq_or_imp]
    rw [← all_eq_negated_iff xs]
    cases x <;> cases FactStatus.all xs <;> simp [FactStatus.and]

@[legal_auxiliary "三值二元合取为 negated 的充要条件"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值二元析取为 established 的充要条件"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定为 established 的充要条件"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值否定为 negated 的充要条件"]
private theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

/-! ## 一、中央部门、法检、专门机关与履职红线（第 39、41–43 条） -/

@[legal_model] structure CentralDeptDutyFacts where
  isCentralStateOrganDept : FactStatus
  withinDutyDivision : FactStatus
  implementsPoliciesAndLaws : FactStatus
  managesSectorNsWork : FactStatus

@[legal_model] def art39CentralDeptDuty : LegalModel (CentralDeptDutyFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 39 "1"
    "中央国家机关各部门按照职责分工，贯彻执行国家安全方针政策和法律法规，管理指导本系统、本领域国家安全工作。").literalModel
    "中央国家机关各部门须按职责分工，同时贯彻执行国家安全方针政策法律法规并管理指导本系统本领域工作。"
    "具体部门职能边界依国务院三定方案及有关法律另核。"
    (fun f => FactStatus.all [f.isCentralStateOrganDept, f.withinDutyDivision,
      f.implementsPoliciesAndLaws, f.managesSectorNsWork])

theorem art39_central_dept_duty_iff (f : CentralDeptDutyFacts) :
    (art39CentralDeptDuty.expected f = .established ↔
      f.isCentralStateOrganDept = .established ∧
      f.withinDutyDivision = .established ∧
      f.implementsPoliciesAndLaws = .established ∧
      f.managesSectorNsWork = .established) ∧
    (art39CentralDeptDuty.expected f = .negated ↔
      f.isCentralStateOrganDept = .negated ∨
      f.withinDutyDivision = .negated ∨
      f.implementsPoliciesAndLaws = .negated ∨
      f.managesSectorNsWork = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-- 第 41 条司法机关与检察机关的职能分工枚举。 -/
@[legal_model, legal_non_action] inductive JudicialOrganKind where
  | peoplesCourt
  | peoplesProcuratorate
  deriving DecidableEq, Repr

@[legal_model] def art41JudicialOrgans : LegalModel (List JudicialOrganKind) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 41 "1"
    "人民法院依照法律规定行使审判权，人民检察院依照法律规定行使检察权，惩治危害国家安全的犯罪。").literalModel
    "第 41 条明确人民法院与人民检察院两类司法机关。"
    "审判权与检察权严格分离，互不替代。"
    [.peoplesCourt, .peoplesProcuratorate]

@[legal_model] def art41JudicialOrgansMapping : EnumerationMapping art41JudicialOrgans :=
  art41JudicialOrgans.mapAtoms
    [("人民法院", .peoplesCourt),
     ("人民检察院", .peoplesProcuratorate)]

@[legal_model, legal_organization_use] def art41JudicialOrgansRefs :
    OrganizationReferences art41JudicialOrgansMapping :=
  art41JudicialOrgansMapping.orgRefs fun
    | .peoplesCourt => some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleCourtType)
    | .peoplesProcuratorate => some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleProcuratorateType)

@[legal_model, legal_non_action] inductive JudicialPowerKind where
  | adjudicationPower
  | procuratorialPower
  deriving DecidableEq, Repr

@[legal_model] def art41JudicialPowers : LegalModel (List JudicialPowerKind) :=
  art41JudicialOrgans.withExpected [.adjudicationPower, .procuratorialPower]
    (conclusion := "第 41 条分别规定审判权与检察权。")
    (scopeNote := "仅限本条明列两项职权。")

@[legal_model] def art41JudicialPowersMapping : EnumerationMapping art41JudicialPowers :=
  art41JudicialPowers.mapAtoms
    [("审判权", .adjudicationPower),
     ("检察权", .procuratorialPower)]

@[legal_model] structure JudicialExerciseFacts where
  organ : Option JudicialOrganKind
  power : JudicialPowerKind
  accordingToLaw : FactStatus
  involvesNsCrime : FactStatus

@[legal_model] def art41JudicialAuthority : LegalModel (JudicialExerciseFacts → FactStatus) :=
  art41JudicialOrgans.withExpected
    (fun f =>
      match f.organ with
      | none => .undetermined
      | some o =>
        let matchesPower := match o, f.power with
          | .peoplesCourt, .adjudicationPower => FactStatus.established
          | .peoplesProcuratorate, .procuratorialPower => FactStatus.established
          | _, _ => FactStatus.negated
        FactStatus.all [matchesPower, f.accordingToLaw, f.involvesNsCrime])
    (conclusion := "人民法院仅依法行使审判权、人民检察院仅依法行使检察权惩治危害国家安全犯罪，二者不得错位越权。")
    (scopeNote := "仅判定机关与职权对应关系，不替代刑事诉讼法级别与地域管辖规则。")

theorem art41_judicial_power_bijection (p : JudicialPowerKind) (law crime : FactStatus) :
    (art41JudicialAuthority.expected ⟨some .peoplesCourt, .adjudicationPower, law, crime⟩ = law.and crime) ∧
    (art41JudicialAuthority.expected ⟨some .peoplesCourt, .procuratorialPower, law, crime⟩ = .negated) ∧
    (art41JudicialAuthority.expected ⟨some .peoplesProcuratorate, .procuratorialPower, law, crime⟩ = law.and crime) ∧
    (art41JudicialAuthority.expected ⟨some .peoplesProcuratorate, .adjudicationPower, law, crime⟩ = .negated) ∧
    art41JudicialAuthority.expected ⟨none, p, law, crime⟩ = .undetermined := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;>
  · change FactStatus.all _ = _
    cases law <;> cases crime <;> decide

/-- 第 42 条第 1 款国安与公安机关的专门职权清单。 -/
@[legal_model, legal_non_action] inductive SpecializedSecurityPower where
  | intelligenceCollection
  | criminalInvestigation
  | detention
  | preliminaryExamination
  | arrestExecution
  | otherStatutoryPowers
  deriving DecidableEq, Repr

@[legal_model] def art42SpecializedPowers : LegalModel (List SpecializedSecurityPower) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 42 "1"
    "国家安全机关、公安机关依法搜集涉及国家安全的情报信息，在国家安全工作中依法行使侦查、拘留、预审和执行逮捕以及法律规定的其他职权。").literalModel
    "第 42 条第 1 款列举国安机关与公安机关的情报搜集与四项核心刑事侦查强制职权及法律规定的其他职权。"
    "不涵盖批准逮捕（检察院）与审判权（法院）；具体程序依刑事诉讼法另核。"
    [.intelligenceCollection, .criminalInvestigation, .detention,
     .preliminaryExamination, .arrestExecution, .otherStatutoryPowers]

@[legal_model] def art42SpecializedPowersMapping : EnumerationMapping art42SpecializedPowers :=
  art42SpecializedPowers.mapAtoms
    [("搜集涉及国家安全的情报信息", .intelligenceCollection),
     ("侦查", .criminalInvestigation),
     ("拘留", .detention),
     ("预审", .preliminaryExamination),
     ("执行逮捕", .arrestExecution),
     ("法律规定的其他职权", .otherStatutoryPowers)]

@[legal_model] structure SpecializedOrganFacts where
  isNsOrPublicSecurityOrgan : FactStatus
  isRelevantMilitaryOrgan : FactStatus
  inNsWork : FactStatus
  lawfulBasis : FactStatus

@[legal_model] def art42SpecializedOrganAuthority : LegalModel (SpecializedOrganFacts → FactStatus × FactStatus) :=
  art42SpecializedPowers.withExpected
    (fun f =>
      let nsPsAuth := FactStatus.all [f.isNsOrPublicSecurityOrgan, f.inNsWork, f.lawfulBasis]
      let milAuth := FactStatus.all [f.isRelevantMilitaryOrgan, f.inNsWork, f.lawfulBasis]
      (nsPsAuth, milAuth))
    (conclusion := "第一分量为第 42 条第 1 款国安/公安机关依法在国家安全工作中行使专门职权的条件；第二分量为第 42 条第 2 款有关军事机关依法行使相关职权的条件。")
    (scopeNote := "两类机关权限边界各自依法核定，互不当然扩张。")

theorem art42_specialized_authority_iff (f : SpecializedOrganFacts) :
    ((art42SpecializedOrganAuthority.expected f).1 = .established ↔
      f.isNsOrPublicSecurityOrgan = .established ∧ f.inNsWork = .established ∧ f.lawfulBasis = .established) ∧
    ((art42SpecializedOrganAuthority.expected f).1 = .negated ↔
      f.isNsOrPublicSecurityOrgan = .negated ∨ f.inNsWork = .negated ∨ f.lawfulBasis = .negated) ∧
    ((art42SpecializedOrganAuthority.expected f).2 = .established ↔
      f.isRelevantMilitaryOrgan = .established ∧ f.inNsWork = .established ∧ f.lawfulBasis = .established) ∧
    ((art42SpecializedOrganAuthority.expected f).2 = .negated ↔
      f.isRelevantMilitaryOrgan = .negated ∨ f.inNsWork = .negated ∨ f.lawfulBasis = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change FactStatus.all _ = .established ↔ _; rw [FactStatus.all_eq_established_iff]; simp
  · change FactStatus.all _ = .negated ↔ _; rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  · change FactStatus.all _ = .established ↔ _; rw [FactStatus.all_eq_established_iff]; simp
  · change FactStatus.all _ = .negated ↔ _; rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

@[legal_model] structure OfficialDutyRedLineFacts where
  upholdsNsPrincipleInDuty : FactStatus
  strictlyFollowsLaw : FactStatus
  exceedsAuthority : FactStatus
  abusesAuthority : FactStatus
  infringesLawfulRights : FactStatus

@[legal_model] def art43OfficialDutyCompliance : LegalModel (OfficialDutyRedLineFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 43 "2"
    "国家机关及其工作人员在国家安全工作和涉及国家安全活动中，应当严格依法履行职责，不得超越职权、滥用职权，不得侵犯个人和组织的合法权益。").literalModel
    "国家机关及其工作人员履职须贯彻维护国家安全原则、严格依法履职，且同时排除超越职权、滥用职权与侵犯个人和组织合法权益三项禁止情形。"
    "任一禁止情形成立即构成违法履职；未知情形保持未决。"
    (fun f => FactStatus.all [f.upholdsNsPrincipleInDuty, f.strictlyFollowsLaw,
      f.exceedsAuthority.not, f.abusesAuthority.not, f.infringesLawfulRights.not])
    (supporting := [.related (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 43 "1"
      "国家机关及其工作人员在履行职责时，应当贯彻维护国家安全的原则。")
      "第 43 条第 1 款规定一般履职贯彻维护国家安全原则。"])

theorem art43_official_red_lines_iff (f : OfficialDutyRedLineFacts) :
    (art43OfficialDutyCompliance.expected f = .established ↔
      f.upholdsNsPrincipleInDuty = .established ∧
      f.strictlyFollowsLaw = .established ∧
      f.exceedsAuthority = .negated ∧
      f.abusesAuthority = .negated ∧
      f.infringesLawfulRights = .negated) ∧
    (art43OfficialDutyCompliance.expected f = .negated ↔
      f.upholdsNsPrincipleInDuty = .negated ∨
      f.strictlyFollowsLaw = .negated ∨
      f.exceedsAuthority = .established ∨
      f.abusesAuthority = .established ∨
      f.infringesLawfulRights = .established) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  constructor
  · rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, not_eq_established_iff]
  · rw [all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, not_eq_negated_iff]

/-! ## 二、国家安全制度一般规定（第 44–50 条） -/

@[legal_model] structure UnifiedMechanismFacts where
  centralOrganLeads : FactStatus
  unifiedAndDivided : FactStatus
  coordinatedAndEfficient : FactStatus

@[legal_model] def art44UnifiedMechanism : LegalModel (UnifiedMechanismFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 44 "1"
    "中央国家安全领导机构实行统分结合、协调高效的国家安全制度与工作机制。").literalModel
    "中央国家安全领导机构运行制度须同时体现统分结合与协调高效。"
    "仅刻画第 44 条顶层制度特征。"
    (fun f => FactStatus.all [f.centralOrganLeads, f.unifiedAndDivided, f.coordinatedAndEfficient])

theorem art44_unified_mechanism_iff (f : UnifiedMechanismFacts) :
    (art44UnifiedMechanism.expected f = .established ↔
      f.centralOrganLeads = .established ∧ f.unifiedAndDivided = .established ∧ f.coordinatedAndEfficient = .established) ∧
    (art44UnifiedMechanism.expected f = .negated ↔
      f.centralOrganLeads = .negated ∨ f.unifiedAndDivided = .negated ∨ f.coordinatedAndEfficient = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

@[legal_model] structure KeyFieldCoordFacts where
  keyFieldMechanismBuilt : FactStatus
  centralFunctionalDeptsCoordinated : FactStatus

@[legal_model] def art45KeyFieldCoordination : LegalModel (KeyFieldCoordFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 45 "1"
    "国家建立国家安全重点领域工作协调机制，统筹协调中央有关职能部门推进相关工作。").literalModel
    "重点领域协调机制须统筹协调中央有关职能部门推进相关工作。"
    "不替代具体领域单行法部门权责。"
    (fun f => f.keyFieldMechanismBuilt.and f.centralFunctionalDeptsCoordinated)

theorem art45_key_field_coord_iff (f : KeyFieldCoordFacts) :
    (art45KeyFieldCoordination.expected f = .established ↔
      f.keyFieldMechanismBuilt = .established ∧ f.centralFunctionalDeptsCoordinated = .established) ∧
    (art45KeyFieldCoordination.expected f = .negated ↔
      f.keyFieldMechanismBuilt = .negated ∨ f.centralFunctionalDeptsCoordinated = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩

@[legal_model] structure SupervisionAccountabilityFacts where
  inspectionMechanismBuilt : FactStatus
  accountabilityMechanismBuilt : FactStatus
  strategyAndDeploymentsEnforced : FactStatus

@[legal_model] def art46SupervisionAccountability : LegalModel (SupervisionAccountabilityFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 46 "1"
    "国家建立国家安全工作督促检查和责任追究机制，确保国家安全战略和重大部署贯彻落实。").literalModel
    "督促检查机制与责任追究机制须共同运行以确保战略与重大部署落实。"
    "具体追责程序依党内法规与监察法、政务处分法另核。"
    (fun f => FactStatus.all [f.inspectionMechanismBuilt, f.accountabilityMechanismBuilt, f.strategyAndDeploymentsEnforced])

theorem art46_supervision_accountability_iff (f : SupervisionAccountabilityFacts) :
    (art46SupervisionAccountability.expected f = .established ↔
      f.inspectionMechanismBuilt = .established ∧
      f.accountabilityMechanismBuilt = .established ∧
      f.strategyAndDeploymentsEnforced = .established) ∧
    (art46SupervisionAccountability.expected f = .negated ↔
      f.inspectionMechanismBuilt = .negated ∨
      f.accountabilityMechanismBuilt = .negated ∨
      f.strategyAndDeploymentsEnforced = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

@[legal_model] structure DeptRegionImplementationFacts where
  isDeptOrRegion : FactStatus
  effectiveMeasuresTaken : FactStatus
  implementsNsStrategy : FactStatus

@[legal_model] def art47StrategyImplementation : LegalModel (DeptRegionImplementationFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 47 "1"
    "各部门、各地区应当采取有效措施，贯彻实施国家安全战略。").literalModel
    "各部门与各地区均负有采取有效措施贯彻实施国家安全战略的法定义务。"
    "不自动赋予各部门或地方超越其法定职权的措施权限。"
    (fun f => FactStatus.all [f.isDeptOrRegion, f.effectiveMeasuresTaken, f.implementsNsStrategy])

theorem art47_strategy_implementation_iff (f : DeptRegionImplementationFacts) :
    (art47StrategyImplementation.expected f = .established ↔
      f.isDeptOrRegion = .established ∧ f.effectiveMeasuresTaken = .established ∧ f.implementsNsStrategy = .established) ∧
    (art47StrategyImplementation.expected f = .negated ↔
      f.isDeptOrRegion = .negated ∨ f.effectiveMeasuresTaken = .negated ∨ f.implementsNsStrategy = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

@[legal_model] structure CrossDeptConsultationFacts where
  nsWorkRequires : FactStatus
  isMajorNsMatter : FactStatus
  crossDeptAssessmentAndAdvice : FactStatus

@[legal_model] def art48CrossDeptConsultation : LegalModel (CrossDeptConsultationFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 48 "1"
    "国家根据维护国家安全工作需要，建立跨部门会商工作机制，就维护国家安全工作的重大事项进行会商研判，提出意见和建议。").literalModel
    "跨部门会商机制针对维护国家安全重大事项开展会商研判并提出意见建议（非直接替代有权机关作出终局决定）。"
    "意见和建议的法律效力区别于有权机关的正式决定。"
    (fun f => FactStatus.all [f.nsWorkRequires, f.isMajorNsMatter, f.crossDeptAssessmentAndAdvice])

theorem art48_cross_dept_consultation_iff (f : CrossDeptConsultationFacts) :
    (art48CrossDeptConsultation.expected f = .established ↔
      f.nsWorkRequires = .established ∧ f.isMajorNsMatter = .established ∧ f.crossDeptAssessmentAndAdvice = .established) ∧
    (art48CrossDeptConsultation.expected f = .negated ↔
      f.nsWorkRequires = .negated ∨ f.isMajorNsMatter = .negated ∨ f.crossDeptAssessmentAndAdvice = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-- 第 49 条四类国家安全协同联动维度。 -/
@[legal_model, legal_non_action] inductive SynergyAxis where
  | centralAndLocal
  | interDepartmental
  | militaryAndCivilian
  | interRegional
  deriving DecidableEq, Repr

@[legal_model] def art49SynergyAxes : LegalModel (List SynergyAxis) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 49 "1"
    "国家建立中央与地方之间、部门之间、军地之间以及地区之间关于国家安全的协同联动机制。").literalModel
    "第 49 条明列四类国家安全协同联动维度。"
    "各维度协同须遵守各自法定职权边界。"
    [.centralAndLocal, .interDepartmental, .militaryAndCivilian, .interRegional]

@[legal_model] def art49SynergyAxesMapping : EnumerationMapping art49SynergyAxes :=
  art49SynergyAxes.mapAtoms
    [("中央与地方之间", .centralAndLocal),
     ("部门之间", .interDepartmental),
     ("军地之间", .militaryAndCivilian),
     ("地区之间", .interRegional)]

@[legal_model] structure SynergyMechanismFacts where
  axisActive : SynergyAxis → FactStatus

@[legal_model] def art49SynergyMechanism : LegalModel (SynergyMechanismFacts → FactStatus) :=
  art49SynergyAxes.withExpected
    (fun f => FactStatus.all (art49SynergyAxes.expected.map f.axisActive))
    (conclusion := "完整协同联动机制须同时覆盖中央与地方、部门间、军地间及地区间四个维度。")
    (scopeNote := "仅检验四维协同机制完备性。")

theorem art49_synergy_mechanism_iff (f : SynergyMechanismFacts) :
    (art49SynergyMechanism.expected f = .established ↔
      ∀ a ∈ art49SynergyAxes.expected, f.axisActive a = .established) ∧
    (art49SynergyMechanism.expected f = .negated ↔
      ∃ a ∈ art49SynergyAxes.expected, f.axisActive a = .negated) := by
  change (FactStatus.all (art49SynergyAxes.expected.map f.axisActive) = .established ↔ _) ∧
    (FactStatus.all (art49SynergyAxes.expected.map f.axisActive) = .negated ↔ _)
  constructor
  · rw [FactStatus.all_eq_established_iff]
    constructor
    · exact fun h a ha => h _ (List.mem_map_of_mem ha)
    · intro h x hx; rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩; exact h a ha
  · rw [all_eq_negated_iff]
    constructor
    · rintro ⟨x, hx, hneg⟩; rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩; exact ⟨a, ha, hneg⟩
    · rintro ⟨a, ha, hneg⟩; exact ⟨_, List.mem_map_of_mem ha, hneg⟩

@[legal_model] structure AdvisoryMechanismFacts where
  expertsAndStakeholdersEngaged : FactStatus
  situationAnalyzed : FactStatus
  supportsScientificDecision : FactStatus

@[legal_model] def art50AdvisoryMechanism : LegalModel (AdvisoryMechanismFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 50 "1"
    "国家建立国家安全决策咨询机制，组织专家和有关方面开展对国家安全形势的分析研判，推进国家安全的科学决策。").literalModel
    "决策咨询机制须组织专家和有关方面开展形势分析研判以推进科学决策。"
    "咨询意见本身不替代法定决策程序。"
    (fun f => FactStatus.all [f.expertsAndStakeholdersEngaged, f.situationAnalyzed, f.supportsScientificDecision])

theorem art50_advisory_mechanism_iff (f : AdvisoryMechanismFacts) :
    (art50AdvisoryMechanism.expected f = .established ↔
      f.expertsAndStakeholdersEngaged = .established ∧
      f.situationAnalyzed = .established ∧
      f.supportsScientificDecision = .established) ∧
    (art50AdvisoryMechanism.expected f = .negated ↔
      f.expertsAndStakeholdersEngaged = .negated ∨
      f.situationAnalyzed = .negated ∨
      f.supportsScientificDecision = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-! ## 三、情报信息制度（第 51–54 条） -/

@[legal_model] structure IntelSystemFacts where
  unifiedChannelAndResponsive : FactStatus
  coordAndSharingMechanism : FactStatus
  timelyCollectionAccurateAnalysisEffectiveUse : FactStatus

@[legal_model] def art51IntelSystem : LegalModel (IntelSystemFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 51 "1"
    "国家健全统一归口、反应灵敏、准确高效、运转顺畅的情报信息收集、研判和使用制度，建立情报信息工作协调机制，实现情报信息的及时收集、准确研判、有效使用和共享。").literalModel
    "情报信息制度须同时具备统一归口运转体系、协调机制以及及时收集准确研判有效使用和共享能力。"
    "具体情报工作手段与审批程序另见国家情报法。"
    (fun f => FactStatus.all [f.unifiedChannelAndResponsive, f.coordAndSharingMechanism,
      f.timelyCollectionAccurateAnalysisEffectiveUse])

theorem art51_intel_system_iff (f : IntelSystemFacts) :
    (art51IntelSystem.expected f = .established ↔
      f.unifiedChannelAndResponsive = .established ∧
      f.coordAndSharingMechanism = .established ∧
      f.timelyCollectionAccurateAnalysisEffectiveUse = .established) ∧
    (art51IntelSystem.expected f = .negated ↔
      f.unifiedChannelAndResponsive = .negated ∨
      f.coordAndSharingMechanism = .negated ∨
      f.timelyCollectionAccurateAnalysisEffectiveUse = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-- 第 52 条第 1 款依法搜集国家安全情报的三类专门机关。 -/
@[legal_model, legal_non_action] inductive IntelCollectionOrgan where
  | nationalSecurityOrgan
  | publicSecurityOrgan
  | relevantMilitaryOrgan
  deriving DecidableEq, Repr

@[legal_model] def art52CollectionOrgans : LegalModel (List IntelCollectionOrgan) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 52 "1"
    "国家安全机关、公安机关、有关军事机关根据职责分工，依法搜集涉及国家安全的情报信息。").literalModel
    "第 52 条第 1 款明列依法搜集国家安全情报信息的三类专门机关。"
    "须根据各自职责分工依法搜集；一般国家机关各部门按第 2 款负履行职责中获取后的及时上报义务。"
    [.nationalSecurityOrgan, .publicSecurityOrgan, .relevantMilitaryOrgan]

@[legal_model] def art52CollectionOrgansMapping : EnumerationMapping art52CollectionOrgans :=
  art52CollectionOrgans.mapAtoms
    [("国家安全机关", .nationalSecurityOrgan),
     ("公安机关", .publicSecurityOrgan),
     ("有关军事机关", .relevantMilitaryOrgan)]

@[legal_model, legal_organization_use] def art52CollectionOrgansRefs :
    OrganizationReferences art52CollectionOrgansMapping :=
  art52CollectionOrgansMapping.orgRefs fun
    | .publicSecurityOrgan => some (.organizationType CnLaw.Semantics.OrganizationAuthority.publicSecurityType)
    | _ => none

@[legal_model] structure Art52IntelFacts where
  collector : Option IntelCollectionOrgan
  withinDivisionAndLawful : FactStatus
  isStateOrganDept : FactStatus
  obtainedNsInfoInDuty : FactStatus

@[legal_model] def art52CollectionAndReporting : LegalModel (Art52IntelFacts → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 52 "2"
    "国家机关各部门在履行职责过程中，对于获取的涉及国家安全的有关信息应当及时上报。").literalModel
    "第一分量为第 52 条第 1 款三类专门机关依法搜集情报权限；第二分量为第 52 条第 2 款国家机关各部门履职中获取涉国安信息时触发的及时上报义务。"
    "严格区分主动专门情报搜集权与一般部门履职获取后的被动上报义务。"
    (fun f =>
      let collectAuth := match f.collector with
        | none => .undetermined
        | some c => (FactStatus.ofBool (art52CollectionOrgans.expected.contains c)).and f.withinDivisionAndLawful
      let reportDuty := f.isStateOrganDept.and f.obtainedNsInfoInDuty
      (collectAuth, reportDuty))
    (supporting := [.related art52CollectionOrgans.reading.source "第 52 条第 1 款规定三类专门搜集机关。"])

theorem art52_collection_and_reporting_iff (c : IntelCollectionOrgan) (mc : Option IntelCollectionOrgan)
    (law dept got : FactStatus) :
    (art52CollectionAndReporting.expected ⟨some c, law, dept, got⟩).1 = law ∧
    (art52CollectionAndReporting.expected ⟨none, law, dept, got⟩).1 = .undetermined ∧
    (art52CollectionAndReporting.expected ⟨mc, law, dept, got⟩).2 = dept.and got ∧
    ((art52CollectionAndReporting.expected ⟨mc, law, dept, got⟩).2 = .established ↔
      dept = .established ∧ got = .established) ∧
    ((art52CollectionAndReporting.expected ⟨mc, law, dept, got⟩).2 = .negated ↔
      dept = .negated ∨ got = .negated) := by
  have hmem : art52CollectionOrgans.expected.contains c = true := by cases c <;> decide
  refine ⟨?_, rfl, rfl, FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩
  change (FactStatus.ofBool (art52CollectionOrgans.expected.contains c)).and law = law
  rw [hmem]
  exact FactStatus.established_and law

/-- 第 53 条情报信息处理的四个法定环节。 -/
@[legal_model, legal_non_action] inductive IntelAnalysisStage where
  | verification
  | screening
  | synthesis
  | researchAndJudgment
  deriving DecidableEq, Repr

@[legal_model] def art53AnalysisStages : LegalModel (List IntelAnalysisStage) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 53 "1"
    "开展情报信息工作，应当充分运用现代科学技术手段，加强对情报信息的鉴别、筛选、综合和研判分析。").literalModel
    "第 53 条明列情报信息研判的四个环节并要求充分运用现代科学技术手段。"
    "仅刻画工作质量规范要件。"
    [.verification, .screening, .synthesis, .researchAndJudgment]

@[legal_model] def art53AnalysisStagesMapping : EnumerationMapping art53AnalysisStages :=
  art53AnalysisStages.mapAtoms
    [("鉴别", .verification),
     ("筛选", .screening),
     ("综合", .synthesis),
     ("研判分析", .researchAndJudgment)]

@[legal_model] structure IntelAnalysisFacts where
  usesModernSciTech : FactStatus
  stagePerformed : IntelAnalysisStage → FactStatus

@[legal_model] def art53IntelAnalysis : LegalModel (IntelAnalysisFacts → FactStatus) :=
  art53AnalysisStages.withExpected
    (fun f => f.usesModernSciTech.and (FactStatus.all (art53AnalysisStages.expected.map f.stagePerformed)))
    (conclusion := "开展情报信息工作须运用现代科技手段并完整落实鉴别、筛选、综合、研判分析四环节。")
    (scopeNote := "仅刻画第 53 条程序要求。")

theorem art53_intel_analysis_iff (f : IntelAnalysisFacts) :
    (art53IntelAnalysis.expected f = .established ↔
      f.usesModernSciTech = .established ∧
      (∀ s ∈ art53AnalysisStages.expected, f.stagePerformed s = .established)) ∧
    (art53IntelAnalysis.expected f = .negated ↔
      f.usesModernSciTech = .negated ∨
      (∃ s ∈ art53AnalysisStages.expected, f.stagePerformed s = .negated)) := by
  change (f.usesModernSciTech.and (FactStatus.all (art53AnalysisStages.expected.map f.stagePerformed)) = .established ↔ _) ∧
    (f.usesModernSciTech.and (FactStatus.all (art53AnalysisStages.expected.map f.stagePerformed)) = .negated ↔ _)
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨ht, hs⟩; exact ⟨ht, fun s hmem => hs _ (List.mem_map_of_mem hmem)⟩
    · rintro ⟨ht, hs⟩; refine ⟨ht, fun x hx => ?_⟩; rcases List.mem_map.mp hx with ⟨s, hmem, rfl⟩; exact hs s hmem
  · rw [and_eq_negated_iff, all_eq_negated_iff]
    constructor
    · rintro (ht | ⟨x, hx, hneg⟩)
      · exact Or.inl ht
      · rcases List.mem_map.mp hx with ⟨s, hmem, rfl⟩; exact Or.inr ⟨s, hmem, hneg⟩
    · rintro (ht | ⟨s, hmem, hneg⟩)
      · exact Or.inl ht
      · exact Or.inr ⟨_, List.mem_map_of_mem hmem, hneg⟩

/-- 第 54 条情报信息报送“四不得”禁止情形。 -/
@[legal_model, legal_non_action] inductive IntelReportProhibition where
  | delayedReport
  | omittedReport
  | concealedReport
  | falseReport
  deriving DecidableEq, Repr

@[legal_model] def art54Prohibitions : LegalModel (List IntelReportProhibition) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 54 "1"
    "情报信息的报送应当及时、准确、客观，不得迟报、漏报、瞒报和谎报。").literalModel
    "第 54 条明确禁止迟报、漏报、瞒报和谎报四类违法报送行为。"
    "与正面要求（及时、准确、客观）共同构成报送合规标准。"
    [.delayedReport, .omittedReport, .concealedReport, .falseReport]

@[legal_model] def art54ProhibitionsMapping : EnumerationMapping art54Prohibitions :=
  art54Prohibitions.mapAtoms
    [("迟报", .delayedReport),
     ("漏报", .omittedReport),
     ("瞒报", .concealedReport),
     ("谎报", .falseReport)]

@[legal_model] structure IntelReportComplianceFacts where
  timely : FactStatus
  accurate : FactStatus
  objective : FactStatus
  prohibitedActOccurred : IntelReportProhibition → FactStatus

@[legal_model] def art54IntelReportCompliance : LegalModel (IntelReportComplianceFacts → FactStatus) :=
  art54Prohibitions.withExpected
    (fun f =>
      let positiveOk := FactStatus.all [f.timely, f.accurate, f.objective]
      let noProhibition := FactStatus.all (art54Prohibitions.expected.map fun p => (f.prohibitedActOccurred p).not)
      positiveOk.and noProhibition)
    (conclusion := "情报报送合规须同时满足及时、准确、客观且排除迟报、漏报、瞒报、谎报全部四项禁止情形。")
    (scopeNote := "任一禁止行为成立即判定违规（negated）；任一要素待查明则保持未定。")

theorem art54_intel_report_compliance_iff (f : IntelReportComplianceFacts) :
    (art54IntelReportCompliance.expected f = .established ↔
      f.timely = .established ∧
      f.accurate = .established ∧
      f.objective = .established ∧
      (∀ p ∈ art54Prohibitions.expected, f.prohibitedActOccurred p = .negated)) ∧
    (art54IntelReportCompliance.expected f = .negated ↔
      f.timely = .negated ∨
      f.accurate = .negated ∨
      f.objective = .negated ∨
      (∃ p ∈ art54Prohibitions.expected, f.prohibitedActOccurred p = .established)) := by
  change ((FactStatus.all [f.timely, f.accurate, f.objective]).and
      (FactStatus.all (art54Prohibitions.expected.map fun p => (f.prohibitedActOccurred p).not)) = .established ↔ _) ∧
    ((FactStatus.all [f.timely, f.accurate, f.objective]).and
      (FactStatus.all (art54Prohibitions.expected.map fun p => (f.prohibitedActOccurred p).not)) = .negated ↔ _)
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff, FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨⟨ht, ha, ho⟩, hp⟩
      exact ⟨ht, ha, ho, fun p hmem => (not_eq_established_iff _).mp (hp _ (List.mem_map_of_mem hmem))⟩
    · rintro ⟨ht, ha, ho, hp⟩
      refine ⟨⟨ht, ha, ho⟩, fun x hx => ?_⟩
      rcases List.mem_map.mp hx with ⟨p, hmem, rfl⟩
      exact (not_eq_established_iff _).mpr (hp p hmem)
  · rw [and_eq_negated_iff, all_eq_negated_iff, all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro ((ht | ha | ho) | ⟨x, hx, hneg⟩)
      · exact Or.inl ht
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr (Or.inl ho))
      · rcases List.mem_map.mp hx with ⟨p, hmem, rfl⟩
        exact Or.inr (Or.inr (Or.inr ⟨p, hmem, (not_eq_negated_iff _).mp hneg⟩))
    · rintro (ht | ha | ho | ⟨p, hmem, hocc⟩)
      · exact Or.inl (Or.inl ht)
      · exact Or.inl (Or.inr (Or.inl ha))
      · exact Or.inl (Or.inr (Or.inr ho))
      · exact Or.inr ⟨_, List.mem_map_of_mem hmem, (not_eq_negated_iff _).mpr hocc⟩

theorem art54_any_prohibition_negates_compliance (f : IntelReportComplianceFacts)
    (p : IntelReportProhibition) (hp : p ∈ art54Prohibitions.expected)
    (hocc : f.prohibitedActOccurred p = .established) :
    art54IntelReportCompliance.expected f = .negated :=
  (art54_intel_report_compliance_iff f).2.mpr (Or.inr (Or.inr (Or.inr ⟨p, hp, hocc⟩)))

/-! ## 四、风险预防、评估、预警与分级上报（第 55–58 条） -/

@[legal_model] structure RiskPlanFacts where
  coversAllSecurityDomains : FactStatus
  continuouslyRefined : FactStatus

@[legal_model] def art55RiskPlans : LegalModel (RiskPlanFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 55 "1"
    "国家制定完善应对各领域国家安全风险预案。").literalModel
    "风险预案须覆盖各领域国家安全并持续完善。"
    "具体预案密级与启动条件另按第 63 条及有关规定核定。"
    (fun f => f.coversAllSecurityDomains.and f.continuouslyRefined)

theorem art55_risk_plans_iff (f : RiskPlanFacts) :
    (art55RiskPlans.expected f = .established ↔
      f.coversAllSecurityDomains = .established ∧ f.continuouslyRefined = .established) ∧
    (art55RiskPlans.expected f = .negated ↔
      f.coversAllSecurityDomains = .negated ∨ f.continuouslyRefined = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩

@[legal_model] structure RiskAssessmentFacts where
  periodicSurveyAcrossDomains : FactStatus
  relevantDeptSubmitsPeriodicReportToCentral : FactStatus

@[legal_model] def art56RiskAssessment : LegalModel (RiskAssessmentFacts → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 56 "1"
    "国家建立国家安全风险评估机制，定期开展各领域国家安全风险调查评估。").literalModel
    "第一分量为第 56 条第 1 款国家定期开展各领域风险调查评估；第二分量为第 56 条第 2 款有关部门定期向中央国家安全领导机构提交评估报告的义务履行情况。"
    "原文未规定固定日历周期（仅称“定期”），具体周期由中央国家安全领导机构或配套制度确定。"
    (fun f => (f.periodicSurveyAcrossDomains, f.relevantDeptSubmitsPeriodicReportToCentral))
    (supporting := [.related (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 56 "2"
      "有关部门应当定期向中央国家安全领导机构提交国家安全风险评估报告。")
      "第 56 条第 2 款规定有关部门定期报送义务。"])

theorem art56_risk_assessment_iff (f : RiskAssessmentFacts) :
    (art56RiskAssessment.expected f).1 = f.periodicSurveyAcrossDomains ∧
    (art56RiskAssessment.expected f).2 = f.relevantDeptSubmitsPeriodicReportToCentral := ⟨rfl, rfl⟩

@[legal_model] structure RiskWarningFacts where
  monitoringSystemBuilt : FactStatus
  riskLevelAssessed : FactStatus
  timelyMatchingWarningIssued : FactStatus

@[legal_model] def art57RiskWarning : LegalModel (RiskWarningFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 57 "1"
    "国家健全国家安全风险监测预警制度，根据国家安全风险程度，及时发布相应风险预警。").literalModel
    "监测预警合规须具备健全制度、已评估风险程度并及时发布与风险程度相对应的预警。"
    "预警分级标准依配套规定另核。"
    (fun f => FactStatus.all [f.monitoringSystemBuilt, f.riskLevelAssessed, f.timelyMatchingWarningIssued])

theorem art57_risk_warning_iff (f : RiskWarningFacts) :
    (art57RiskWarning.expected f = .established ↔
      f.monitoringSystemBuilt = .established ∧
      f.riskLevelAssessed = .established ∧
      f.timelyMatchingWarningIssued = .established) ∧
    (art57RiskWarning.expected f = .negated ↔
      f.monitoringSystemBuilt = .negated ∨
      f.riskLevelAssessed = .negated ∨
      f.timelyMatchingWarningIssued = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-- 第 58 条地方政府层级：`townshipOrBelow` 为未列入“县级以上”的基层层级，保留以显性检验行政层级边界。 -/
@[legal_model, legal_non_action] inductive LocalGovReportTier where
  | countyOrAboveGovAndDept
  | townshipOrBelow
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第58条明文限定“县级以上地方人民政府及其有关主管部门”，乡级政府未列入本条直报主体，保留以刻画层级边界"] LocalGovReportTier.townshipOrBelow

@[legal_model] def art58ReportSubjects : LegalModel (List LocalGovReportTier) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 58 "1"
    "对可能即将发生或者已经发生的危害国家安全的事件，县级以上地方人民政府及其有关主管部门应当立即按照规定向上一级人民政府及其有关主管部门报告，必要时可以越级上报。").literalModel
    "第 58 条将事件立即上报与必要时越级上报主体限定为县级以上地方人民政府及其有关主管部门。"
    "乡、民族乡、镇人民政府不在本条明列范围内，其报告路径依地方组织法及专项应急预案另核。"
    [.countyOrAboveGovAndDept]

@[legal_model] def art58ReportSubjectsMapping : EnumerationMapping art58ReportSubjects :=
  art58ReportSubjects.mapSingle "县级以上地方人民政府及其有关主管部门"

@[legal_model] structure EventReportFacts where
  tier : Option LocalGovReportTier
  eventImminent : FactStatus
  eventOccurred : FactStatus
  leapfrogNecessary : FactStatus

@[legal_model] def art58EventReporting : LegalModel (EventReportFacts → FactStatus × FactStatus) :=
  art58ReportSubjects.withExpected
    (fun f =>
      let trigger := f.eventImminent.or f.eventOccurred
      let subjectOk : FactStatus := match f.tier with
        | none => .undetermined
        | some .countyOrAboveGovAndDept => .established
        | some .townshipOrBelow => .negated
      let immediateDuty := subjectOk.and trigger
      let leapfrogPerm := immediateDuty.and f.leapfrogNecessary
      (immediateDuty, leapfrogPerm))
    (conclusion := "第一分量为县级以上地方政府及主管部门对即将发生或已发生危害事件负立即逐级上报义务；第二分量为必要时越级上报许可（未核定必要性时保持未定，不得自动推定可越级）。")
    (scopeNote := "乡级政府在第一、二分量均返回 negated，明确反映“县级以上”文本限定。")

theorem art58_reporting_and_leapfrog_iff (imm occ nec : FactStatus) :
    ((art58EventReporting.expected ⟨some .countyOrAboveGovAndDept, imm, occ, nec⟩).1 = .established ↔
      imm = .established ∨ occ = .established) ∧
    ((art58EventReporting.expected ⟨some .countyOrAboveGovAndDept, imm, occ, nec⟩).1 = .negated ↔
      imm = .negated ∧ occ = .negated) ∧
    ((art58EventReporting.expected ⟨some .countyOrAboveGovAndDept, imm, occ, nec⟩).2 = .established ↔
      (imm = .established ∨ occ = .established) ∧ nec = .established) ∧
    ((art58EventReporting.expected ⟨some .countyOrAboveGovAndDept, imm, occ, nec⟩).2 = .negated ↔
      (imm = .negated ∧ occ = .negated) ∨ nec = .negated) ∧
    (art58EventReporting.expected ⟨none, imm, occ, nec⟩).1 = FactStatus.undetermined.and (imm.or occ) := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · change FactStatus.established.and (imm.or occ) = .established ↔ _
    rw [FactStatus.established_and, or_eq_established_iff]
  · change FactStatus.established.and (imm.or occ) = .negated ↔ _
    rw [FactStatus.established_and, FactStatus.or_eq_negated_iff]
  · change (FactStatus.established.and (imm.or occ)).and nec = .established ↔ _
    rw [FactStatus.established_and, FactStatus.and_eq_established_iff, or_eq_established_iff]
  · change (FactStatus.established.and (imm.or occ)).and nec = .negated ↔ _
    rw [FactStatus.established_and, and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art58_township_excluded_boundary (imm occ nec : FactStatus) :
    art58EventReporting.expected ⟨some .townshipOrBelow, imm, occ, nec⟩ = (.negated, .negated) := by
  change (FactStatus.negated.and (imm.or occ), (FactStatus.negated.and (imm.or occ)).and nec) = (.negated, .negated)
  simp [FactStatus.and]

/-! ## 五、省级审查与危机管控体系（第 61–63、65–68 条） -/

/-- 第 61 条省级行政区划三类主体。 -/
@[legal_model, legal_non_action] inductive ProvincialUnit where
  | province
  | autonomousRegion
  | municipalityDirectlyUnderCentralGov
  deriving DecidableEq, Repr

@[legal_model] def art61ProvincialUnits : LegalModel (List ProvincialUnit) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 61 "1"
    "省、自治区、直辖市依法负责本行政区域内有关国家安全审查和监管工作。").literalModel
    "第 61 条明列省、自治区、直辖市负责本行政区域内有关国家安全审查和监管工作。"
    "与第 60 条中央国家机关各部门审查职责区分层级与地域管辖；不包含设区的市或县级单位自行设定审查事项。"
    [.province, .autonomousRegion, .municipalityDirectlyUnderCentralGov]

@[legal_model] def art61ProvincialUnitsMapping : EnumerationMapping art61ProvincialUnits :=
  art61ProvincialUnits.mapAtoms
    [("省", .province),
     ("自治区", .autonomousRegion),
     ("直辖市", .municipalityDirectlyUnderCentralGov)]

@[legal_model] structure ProvincialReviewFacts where
  unit : Option ProvincialUnit
  withinOwnRegion : FactStatus
  lawfulBasis : FactStatus

@[legal_model] def art61ProvincialReviewAuthority : LegalModel (ProvincialReviewFacts → FactStatus) :=
  art61ProvincialUnits.withExpected
    (fun f =>
      match f.unit with
      | none => .undetermined
      | some u =>
        FactStatus.all [FactStatus.ofBool (art61ProvincialUnits.expected.contains u),
          f.withinOwnRegion, f.lawfulBasis])
    (conclusion := "省、自治区、直辖市在法定依据下负责本行政区域内有关国家安全审查和监管工作。")
    (scopeNote := "跨省或全国性审查权限归第 60 条中央部门另核。")

theorem art61_provincial_review_iff (u : ProvincialUnit) (reg law : FactStatus) :
    (art61ProvincialReviewAuthority.expected ⟨some u, reg, law⟩ = .established ↔
      reg = .established ∧ law = .established) ∧
    (art61ProvincialReviewAuthority.expected ⟨some u, reg, law⟩ = .negated ↔
      reg = .negated ∨ law = .negated) ∧
    art61ProvincialReviewAuthority.expected ⟨none, reg, law⟩ = .undetermined := by
  have hmem : art61ProvincialUnits.expected.contains u = true := by cases u <;> decide
  refine ⟨?_, ?_, rfl⟩
  · change FactStatus.all [FactStatus.ofBool (art61ProvincialUnits.expected.contains u), reg, law] = .established ↔ _
    rw [hmem, FactStatus.all_eq_established_iff]; simp [FactStatus.ofBool]
  · change FactStatus.all [FactStatus.ofBool (art61ProvincialUnits.expected.contains u), reg, law] = .negated ↔ _
    rw [hmem, all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, FactStatus.ofBool, reduceCtorEq, false_or]

@[legal_model] structure CrisisSystemFacts where
  unifiedLeadership : FactStatus
  synergisticLinkage : FactStatus
  orderlyAndEfficient : FactStatus

@[legal_model] def art62CrisisSystem : LegalModel (CrisisSystemFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 62 "1"
    "国家建立统一领导、协同联动、有序高效的国家安全危机管控制度。").literalModel
    "危机管控制度须同时满足统一领导、协同联动与有序高效。"
    "仅刻画制度总要求，具体应急启动与限权门槛由第 63–68 条分别规制。"
    (fun f => FactStatus.all [f.unifiedLeadership, f.synergisticLinkage, f.orderlyAndEfficient])

theorem art62_crisis_system_iff (f : CrisisSystemFacts) :
    (art62CrisisSystem.expected f = .established ↔
      f.unifiedLeadership = .established ∧ f.synergisticLinkage = .established ∧ f.orderlyAndEfficient = .established) ∧
    (art62CrisisSystem.expected f = .negated ↔
      f.unifiedLeadership = .negated ∨ f.synergisticLinkage = .negated ∨ f.orderlyAndEfficient = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

@[legal_model] structure MajorEventControlFacts where
  majorNsEventOccurred : FactStatus
  underCentralOrganUnifiedDeployment : FactStatus
  isCentralDeptOrRelevantLocality : FactStatus
  lawfulActivation : FactStatus

@[legal_model] def art63MajorEventActivation : LegalModel (MajorEventControlFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 63 "1"
    "发生危及国家安全的重大事件，中央有关部门和有关地方根据中央国家安全领导机构的统一部署，依法启动应急预案，采取管控处置措施。").literalModel
    "发生重大事件时，中央有关部门与有关地方须在中央国家安全领导机构统一部署下依法启动应急预案并采取管控处置措施。"
    "本条适用于“重大事件”常态应急启动，不自动授予第 65 条以进入紧急状态/战争状态/国防动员为前提的特别限权增义措施。"
    (fun f => FactStatus.all [f.majorNsEventOccurred, f.underCentralOrganUnifiedDeployment,
      f.isCentralDeptOrRelevantLocality, f.lawfulActivation])

theorem art63_major_event_activation_iff (f : MajorEventControlFacts) :
    (art63MajorEventActivation.expected f = .established ↔
      f.majorNsEventOccurred = .established ∧
      f.underCentralOrganUnifiedDeployment = .established ∧
      f.isCentralDeptOrRelevantLocality = .established ∧
      f.lawfulActivation = .established) ∧
    (art63MajorEventActivation.expected f = .negated ↔
      f.majorNsEventOccurred = .negated ∨
      f.underCentralOrganUnifiedDeployment = .negated ∨
      f.isCentralDeptOrRelevantLocality = .negated ∨
      f.lawfulActivation = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-- 第 65 条前置国家决定类型枚举。 -/
@[legal_model, legal_non_action] inductive SpecialStateDecision where
  | emergencyState
  | warState
  | nationalDefenseMobilization
  deriving DecidableEq, Repr

@[legal_model] def art65StateDecisions : LegalModel (List SpecialStateDecision) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 65 "1"
    "国家决定进入紧急状态、战争状态或者实施国防动员后，履行国家安全危机管控职责的有关机关依照法律规定或者全国人民代表大会常务委员会规定，有权采取限制公民和组织权利、增加公民和组织义务的特别措施。").literalModel
    "第 65 条明列解锁特别限权增义措施的三类国家决定前提。"
    "国家决定本身须符合宪法及第 35–37、64 条的机关分工与程序。"
    [.emergencyState, .warState, .nationalDefenseMobilization]

@[legal_model] def art65StateDecisionsMapping : EnumerationMapping art65StateDecisions :=
  art65StateDecisions.mapAtoms
    [("紧急状态", .emergencyState),
     ("战争状态", .warState),
     ("国防动员", .nationalDefenseMobilization)]

@[legal_model] structure SpecialCrisisMeasureFacts where
  stateDecisionActive : SpecialStateDecision → FactStatus
  isCrisisControlOrgan : FactStatus
  authorizedByLaw : FactStatus
  authorizedByNpcscProvision : FactStatus

@[legal_model] def art65SpecialCrisisMeasures : LegalModel (SpecialCrisisMeasureFacts → FactStatus) :=
  art65StateDecisions.withExpected
    (fun f =>
      let stateTriggered := art65StateDecisions.expected.foldr (fun d acc => (f.stateDecisionActive d).or acc) .negated
      let legalAuthority := f.authorizedByLaw.or f.authorizedByNpcscProvision
      FactStatus.all [stateTriggered, f.isCrisisControlOrgan, legalAuthority])
    (conclusion := "采取第 65 条限制公民和组织权利、增加公民和组织义务的特别措施，必须同时满足：（1）国家已决定进入紧急状态、战争状态或实施国防动员；（2）实施主体为履行危机管控职责的有关机关；（3）具备法律规定或全国人大常委会规定授权。")
    (scopeNote := "行政法规或地方性法规未经法律或全国人大常委会授权不能单独满足本条授权要件；与第 83 条一般国家安全工作特别限权条款的适用边界留待法学复核。")

theorem art65_special_measures_iff (f : SpecialCrisisMeasureFacts) :
    (art65SpecialCrisisMeasures.expected f = .established ↔
      (f.stateDecisionActive .emergencyState = .established ∨
       f.stateDecisionActive .warState = .established ∨
       f.stateDecisionActive .nationalDefenseMobilization = .established) ∧
      f.isCrisisControlOrgan = .established ∧
      (f.authorizedByLaw = .established ∨ f.authorizedByNpcscProvision = .established)) ∧
    (art65SpecialCrisisMeasures.expected f = .negated ↔
      (f.stateDecisionActive .emergencyState = .negated ∧
       f.stateDecisionActive .warState = .negated ∧
       f.stateDecisionActive .nationalDefenseMobilization = .negated) ∨
      f.isCrisisControlOrgan = .negated ∨
      (f.authorizedByLaw = .negated ∧ f.authorizedByNpcscProvision = .negated)) := by
  change (FactStatus.all
      [(f.stateDecisionActive .emergencyState).or
        ((f.stateDecisionActive .warState).or ((f.stateDecisionActive .nationalDefenseMobilization).or .negated)),
       f.isCrisisControlOrgan,
       f.authorizedByLaw.or f.authorizedByNpcscProvision] = .established ↔ _) ∧
    (FactStatus.all
      [(f.stateDecisionActive .emergencyState).or
        ((f.stateDecisionActive .warState).or ((f.stateDecisionActive .nationalDefenseMobilization).or .negated)),
       f.isCrisisControlOrgan,
       f.authorizedByLaw.or f.authorizedByNpcscProvision] = .negated ↔ _)
  constructor
  · rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, or_eq_established_iff]
    simp
  · rw [all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, FactStatus.or_eq_negated_iff]
    simp

/-- 跨条文边界定理：仅触发第 63 条“重大事件”应急预案而国家未决定进入紧急状态、战争状态或国防动员时，第 65 条特别限权增义措施严格不成立（`.negated`）。 -/
theorem art63_major_event_without_art65_state_decision_blocks_special_measures
    (m : MajorEventControlFacts) (h63 : art63MajorEventActivation.expected m = .established)
    (organ law npcsc : FactStatus) :
    art63MajorEventActivation.expected m = .established ∧
    art65SpecialCrisisMeasures.expected ⟨fun _ => .negated, organ, law, npcsc⟩ = .negated := by
  refine ⟨h63, ?_⟩
  change FactStatus.all [.negated, organ, law.or npcsc] = .negated
  simp [FactStatus.all, FactStatus.and]

/-- 第 66 条危机管控比例原则与最小侵害选择原则。 -/
@[legal_model] structure CrisisProportionalityFacts where
  matchesHarmNature : FactStatus
  matchesHarmDegree : FactStatus
  matchesHarmScope : FactStatus
  multipleOptionsAvailable : FactStatus
  selectsMaxRightsProtectiveOption : FactStatus

@[legal_model] def art66CrisisProportionality : LegalModel (CrisisProportionalityFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 66 "1"
    "履行国家安全危机管控职责的有关机关依法采取处置国家安全危机的管控措施，应当与国家安全危机可能造成的危害的性质、程度和范围相适应；有多种措施可供选择的，应当选择有利于最大程度保护公民、组织权益的措施。").literalModel
    "危机管控措施须同时符合（1）与危害的性质、程度和范围相适应；（2）若存在多种可选措施，须选择最大程度保护公民、组织权益的措施；若已核定无多种可选措施则仅查第一项，若是否存在多种可选措施待核且最大保护未确立则保持未定。"
    "对“多种可选措施”保留严格三值逻辑：不把 `multipleOptionsAvailable = undetermined` 静默塌缩为无需最小侵害审查。"
    (fun f =>
      let commensurate := FactStatus.all [f.matchesHarmNature, f.matchesHarmDegree, f.matchesHarmScope]
      let leastIntrusive := match f.multipleOptionsAvailable with
        | .negated => .established
        | .established => f.selectsMaxRightsProtectiveOption
        | .undetermined =>
          match f.selectsMaxRightsProtectiveOption with
          | .established => .established
          | _ => .undetermined
      commensurate.and leastIntrusive)

theorem art66_proportionality_when_multiple_options (nat deg sco best : FactStatus) :
    (art66CrisisProportionality.expected ⟨nat, deg, sco, .established, best⟩ = .established ↔
      nat = .established ∧ deg = .established ∧ sco = .established ∧ best = .established) ∧
    (art66CrisisProportionality.expected ⟨nat, deg, sco, .established, best⟩ = .negated ↔
      nat = .negated ∨ deg = .negated ∨ sco = .negated ∨ best = .negated) ∧
    (art66CrisisProportionality.expected ⟨nat, deg, sco, .negated, best⟩ = FactStatus.all [nat, deg, sco]) ∧
    (art66CrisisProportionality.expected ⟨nat, deg, sco, .undetermined, best⟩ = .established ↔
      nat = .established ∧ deg = .established ∧ sco = .established ∧ best = .established) ∧
    (art66CrisisProportionality.expected ⟨nat, deg, sco, .undetermined, best⟩ = .negated ↔
      nat = .negated ∨ deg = .negated ∨ sco = .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (FactStatus.all [nat, deg, sco]).and best = .established ↔ _
    rw [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]; simp [and_assoc]
  · change (FactStatus.all [nat, deg, sco]).and best = .negated ↔ _
    rw [and_eq_negated_iff, all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc]
  · change (FactStatus.all [nat, deg, sco]).and .established = _
    exact FactStatus.and_established _
  · change (FactStatus.all [nat, deg, sco]).and (match best with | .established => .established | _ => .undetermined) = .established ↔ _
    rw [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
    cases best <;> simp
  · change (FactStatus.all [nat, deg, sco]).and (match best with | .established => .established | _ => .undetermined) = .negated ↔ _
    rw [and_eq_negated_iff, all_eq_negated_iff]
    cases best <;> simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, reduceCtorEq, or_false]

theorem art66_undetermined_options_does_not_collapse_when_best_negated :
    art66CrisisProportionality.expected ⟨.established, .established, .established, .undetermined, .negated⟩ = .undetermined := rfl

/-- 第 67 条第 2 款统一向社会发布危机信息的四个法定阶段。 -/
@[legal_model, legal_non_action] inductive CrisisDisclosureStage where
  | occurrence
  | development
  | controlAndDisposal
  | aftermath
  deriving DecidableEq, Repr

@[legal_model] def art67DisclosureStages : LegalModel (List CrisisDisclosureStage) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 67 "2"
    "国家安全危机事件发生后，履行国家安全危机管控职责的有关机关，应当按照规定准确、及时报告，并依法将有关国家安全危机事件发生、发展、管控处置及善后情况统一向社会发布。").literalModel
    "第 67 条第 2 款列明危机事件发生后须统一向社会发布的四个阶段信息，并要求准确及时报告。"
    "依法涉及国家秘密的发布边界另依保守国家秘密法及有关规定核定。"
    [.occurrence, .development, .controlAndDisposal, .aftermath]

@[legal_model] def art67DisclosureStagesMapping : EnumerationMapping art67DisclosureStages :=
  art67DisclosureStages.mapAtoms
    [("发生", .occurrence),
     ("发展", .development),
     ("管控处置", .controlAndDisposal),
     ("善后", .aftermath)]

@[legal_model] structure CrisisInfoReleaseFacts where
  crisisOccurred : FactStatus
  reportedAccuratelyAndTimely : FactStatus
  stageDisclosedUnifiedLawfully : CrisisDisclosureStage → FactStatus

@[legal_model] def art67CrisisInfoRelease : LegalModel (CrisisInfoReleaseFacts → FactStatus) :=
  art67DisclosureStages.withExpected
    (fun f =>
      FactStatus.all [f.crisisOccurred, f.reportedAccuratelyAndTimely,
        FactStatus.all (art67DisclosureStages.expected.map f.stageDisclosedUnifiedLawfully)])
    (conclusion := "危机事件发生后，有关机关须按规定准确及时报告并依法统一发布发生、发展、管控处置及善后全阶段信息。")
    (scopeNote := "同时承接第 67 条第 1 款关于国家健全危机信息报告和发布机制的总体要求。")

theorem art67_crisis_info_release_iff (f : CrisisInfoReleaseFacts) :
    (art67CrisisInfoRelease.expected f = .established ↔
      f.crisisOccurred = .established ∧
      f.reportedAccuratelyAndTimely = .established ∧
      (∀ s ∈ art67DisclosureStages.expected, f.stageDisclosedUnifiedLawfully s = .established)) ∧
    (art67CrisisInfoRelease.expected f = .negated ↔
      f.crisisOccurred = .negated ∨
      f.reportedAccuratelyAndTimely = .negated ∨
      (∃ s ∈ art67DisclosureStages.expected, f.stageDisclosedUnifiedLawfully s = .negated)) := by
  change (FactStatus.all [f.crisisOccurred, f.reportedAccuratelyAndTimely,
      FactStatus.all (art67DisclosureStages.expected.map f.stageDisclosedUnifiedLawfully)] = .established ↔ _) ∧
    (FactStatus.all [f.crisisOccurred, f.reportedAccuratelyAndTimely,
      FactStatus.all (art67DisclosureStages.expected.map f.stageDisclosedUnifiedLawfully)] = .negated ↔ _)
  constructor
  · rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨hc, hr, hs⟩; exact ⟨hc, hr, fun s hmem => hs _ (List.mem_map_of_mem hmem)⟩
    · rintro ⟨hc, hr, hs⟩; refine ⟨hc, hr, fun x hx => ?_⟩; rcases List.mem_map.mp hx with ⟨s, hmem, rfl⟩; exact hs s hmem
  · rw [all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rw [all_eq_negated_iff]
    constructor
    · rintro (hc | hr | ⟨x, hx, hneg⟩)
      · exact Or.inl hc
      · exact Or.inr (Or.inl hr)
      · rcases List.mem_map.mp hx with ⟨s, hmem, rfl⟩; exact Or.inr (Or.inr ⟨s, hmem, hneg⟩)
    · rintro (hc | hr | ⟨s, hmem, hneg⟩)
      · exact Or.inl hc
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr ⟨_, List.mem_map_of_mem hmem, hneg⟩)

@[legal_model] structure CrisisLiftFacts where
  threatAndHarmControlled : FactStatus
  threatAndHarmEliminated : FactStatus

@[legal_model] def art68LiftMeasuresDuty : LegalModel (CrisisLiftFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 68 "1"
    "国家安全威胁和危害得到控制或者消除后，应当及时解除管控处置措施，做好善后工作。").literalModel
    "国家安全威胁和危害得到控制或消除任一成立，即触发及时解除管控处置措施并做好善后工作的法定义务。"
    "不得在威胁危害已获控制或消除后无限期维持危机管控措施。"
    (fun f => f.threatAndHarmControlled.or f.threatAndHarmEliminated)

theorem art68_lift_measures_iff (f : CrisisLiftFacts) :
    (art68LiftMeasuresDuty.expected f = .established ↔
      f.threatAndHarmControlled = .established ∨ f.threatAndHarmEliminated = .established) ∧
    (art68LiftMeasuresDuty.expected f = .negated ↔
      f.threatAndHarmControlled = .negated ∧ f.threatAndHarmEliminated = .negated) :=
  ⟨or_eq_established_iff _ _, FactStatus.or_eq_negated_iff _ _⟩

/-! ## 六、匿名临界回归样例 -/

example :
    art58EventReporting.expected ⟨some .countyOrAboveGovAndDept, .established, .negated, .undetermined⟩ =
      (.established, .undetermined) := rfl

example :
    art65SpecialCrisisMeasures.expected
      ⟨fun | .emergencyState => .established | _ => .negated, .established, .negated, .established⟩ = .established := rfl

example :
    art68LiftMeasuresDuty.expected ⟨.negated, .established⟩ = .established := rfl

end CnLaw.Semantics.Constitutional.NationalSecurity.OrgansAndMechanisms
