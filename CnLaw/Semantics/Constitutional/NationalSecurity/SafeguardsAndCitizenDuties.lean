import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国国家安全法》国家安全保障与公民、组织的义务和权利（第 69–79、82 条）

- 正式法名：《中华人民共和国国家安全法》（全国目录 `cn_02_040`）
- 版本与生效：2015 年 7 月 1 日通过、公布并施行（中华人民共和国主席令第二十九号）
  （官方全文见中国人大网 `http://www.npc.gov.cn/npc/c2/c10134/201905/t20190521_259980.html`，固定镜像 `lexifina/china-law@8cfb75cf/法律/国家安全法`）
- 已建模条款：第五章全部 8 条（第 69–76 条）与第六章未覆盖 4 条（第 77–79、82 条），共 12 条；与既有 `Assistance.lean`（第 80、81 条）及 `Duties.lean`（第 83 条）互补且零重复。
- 阅读导航：
  1. 国家安全保障体系、法治建设、经费装备、战略物资储备全周期与科技创新（第 69–73 条）
  2. 专门人才与身份人身安置保护、专门工作手段与部门地方配合、双轨安全教育体系（第 74–76 条）
  3. 公民和组织七项维护国家安全义务、“任何个人和组织”双项绝对禁令及非中国公民积极义务非重言式双候选解释精确分歧域（第 77 条）
  4. 单位内部教育动员、企业事业组织配合安全措施与公民批评建议/申诉控告检举双轨监督权（第 78、79、82 条）
- 共用计算口径与边界：
  - 所有需外部认定的事实均采用三态 `CnLaw.Organization.FactStatus`，各条定理均同时刻画 `= .established` 与 `= .negated` 充要条件以数学锁定 `.undetermined` 不塌缩。
  - 第 77 条第 1 款（“公民和组织”）与第 2 款（“任何个人和组织”）对境内非中国籍自然人的适用存在真实文义边界；模块在 `(actor, physicallyInPrcTerritory)` 上并列严格文义读法与结合宪法第 32 条的属地法域体系读法（二者对境外外国自然人均返回 `false`，均非重言式 `True`），并全称证明其精确分歧域当且仅当 `⟨.foreignIndividual, true⟩`。
-/

namespace CnLaw.Semantics.Constitutional.NationalSecurity.SafeguardsAndCitizenDuties

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.LawSource CnLaw.Interpretation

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

@[legal_auxiliary "三值否定为 established 的充要条件"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值否定为 negated 的充要条件"]
private theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

/-! ## 一、国家安全保障体系（第 69–76 条） -/

@[legal_model] structure SafeguardSystemFacts where
  systemEstablished : FactStatus
  capabilityEnhanced : FactStatus

@[legal_model] def art69SafeguardSystem : LegalModel (SafeguardSystemFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 69 "1"
    "国家健全国家安全保障体系，增强维护国家安全的能力。").literalModel
    "国家安全保障须同时健全保障体系并增强维护能力。"
    "为第五章总领性保障义务，具体分项见第 70–76 条。"
    (fun f => f.systemEstablished.and f.capabilityEnhanced)

theorem art69_safeguard_system_iff (f : SafeguardSystemFacts) :
    (art69SafeguardSystem.expected f = .established ↔
      f.systemEstablished = .established ∧ f.capabilityEnhanced = .established) ∧
    (art69SafeguardSystem.expected f = .negated ↔
      f.systemEstablished = .negated ∨ f.capabilityEnhanced = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩

@[legal_model] structure LegalSystemFacts where
  legalFrameworkImproved : FactStatus
  ruleOfLawConstructionAdvanced : FactStatus

@[legal_model] def art70LegalSystem : LegalModel (LegalSystemFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 70 "1"
    "国家健全国家安全法律制度体系，推动国家安全法治建设。").literalModel
    "健全国家安全法律制度体系与推动法治建设并重。"
    "具体立法权限仍遵循宪法与立法法。"
    (fun f => f.legalFrameworkImproved.and f.ruleOfLawConstructionAdvanced)

theorem art70_legal_system_iff (f : LegalSystemFacts) :
    (art70LegalSystem.expected f = .established ↔
      f.legalFrameworkImproved = .established ∧ f.ruleOfLawConstructionAdvanced = .established) ∧
    (art70LegalSystem.expected f = .negated ↔
      f.legalFrameworkImproved = .negated ∨ f.ruleOfLawConstructionAdvanced = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩

@[legal_model] structure BudgetEquipmentFacts where
  investmentIncreased : FactStatus
  fundingGuaranteed : FactStatus
  equipmentGuaranteed : FactStatus

@[legal_model] def art71BudgetEquipment : LegalModel (BudgetEquipmentFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 71 "1"
    "国家加大对国家安全各项建设的投入，保障国家安全工作所需经费和装备。").literalModel
    "经费保障与装备保障须同时落实并持续加大投入。"
    "具体预算编制与审批仍遵循预算法。"
    (fun f => FactStatus.all [f.investmentIncreased, f.fundingGuaranteed, f.equipmentGuaranteed])

theorem art71_budget_equipment_iff (f : BudgetEquipmentFacts) :
    (art71BudgetEquipment.expected f = .established ↔
      f.investmentIncreased = .established ∧
      f.fundingGuaranteed = .established ∧
      f.equipmentGuaranteed = .established) ∧
    (art71BudgetEquipment.expected f = .negated ↔
      f.investmentIncreased = .negated ∨
      f.fundingGuaranteed = .negated ∨
      f.equipmentGuaranteed = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-- 第 72 条战略物资储备单位的四项周期履职环节。 -/
@[legal_model, legal_non_action] inductive ReserveManagementStage where
  | procurementAndStorage
  | safekeeping
  | maintenance
  | periodicRotationAndReplacement
  deriving DecidableEq, Repr

@[legal_model] def art72ReserveStages : LegalModel (List ReserveManagementStage) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 72 "1"
    "承担国家安全战略物资储备任务的单位，应当按照国家有关规定和标准对国家安全物资进行收储、保管和维护，定期调整更换，保证储备物资的使用效能和安全。").literalModel
    "第 72 条明确承担战略物资储备任务单位的收储、保管、维护与定期调整更换四项法定环节。"
    "具体轮换周期与技术标准按国家有关规定和标准另核。"
    [.procurementAndStorage, .safekeeping, .maintenance, .periodicRotationAndReplacement]

@[legal_model] def art72ReserveStagesMapping : EnumerationMapping art72ReserveStages :=
  art72ReserveStages.mapAtoms
    [("收储", .procurementAndStorage),
     ("保管", .safekeeping),
     ("维护", .maintenance),
     ("定期调整更换", .periodicRotationAndReplacement)]

@[legal_model] structure ReserveComplianceFacts where
  isTaskedReserveUnit : FactStatus
  followsNationalRulesAndStandards : FactStatus
  stageCompleted : ReserveManagementStage → FactStatus
  efficacyAndSafetyGuaranteed : FactStatus

@[legal_model] def art72ReserveCompliance : LegalModel (ReserveComplianceFacts → FactStatus) :=
  art72ReserveStages.withExpected
    (fun f =>
      FactStatus.all [f.isTaskedReserveUnit, f.followsNationalRulesAndStandards,
        FactStatus.all (art72ReserveStages.expected.map f.stageCompleted),
        f.efficacyAndSafetyGuaranteed])
    (conclusion := "承担战略物资储备任务的单位须按国家规定和标准完整履行收储、保管、维护、定期调整更换并保证效能与安全。")
    (scopeNote := "仅适用于承担国家安全战略物资储备任务的单位。")

theorem art72_reserve_compliance_iff (f : ReserveComplianceFacts) :
    (art72ReserveCompliance.expected f = .established ↔
      f.isTaskedReserveUnit = .established ∧
      f.followsNationalRulesAndStandards = .established ∧
      (∀ s ∈ art72ReserveStages.expected, f.stageCompleted s = .established) ∧
      f.efficacyAndSafetyGuaranteed = .established) ∧
    (art72ReserveCompliance.expected f = .negated ↔
      f.isTaskedReserveUnit = .negated ∨
      f.followsNationalRulesAndStandards = .negated ∨
      (∃ s ∈ art72ReserveStages.expected, f.stageCompleted s = .negated) ∨
      f.efficacyAndSafetyGuaranteed = .negated) := by
  change (FactStatus.all [f.isTaskedReserveUnit, f.followsNationalRulesAndStandards,
      FactStatus.all (art72ReserveStages.expected.map f.stageCompleted),
      f.efficacyAndSafetyGuaranteed] = .established ↔ _) ∧
    (FactStatus.all [f.isTaskedReserveUnit, f.followsNationalRulesAndStandards,
      FactStatus.all (art72ReserveStages.expected.map f.stageCompleted),
      f.efficacyAndSafetyGuaranteed] = .negated ↔ _)
  constructor
  · rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [FactStatus.all_eq_established_iff]
    constructor
    · rintro ⟨hu, hr, hs, he⟩; exact ⟨hu, hr, fun s hmem => hs _ (List.mem_map_of_mem hmem), he⟩
    · rintro ⟨hu, hr, hs, he⟩; refine ⟨hu, hr, fun x hx => ?_, he⟩; rcases List.mem_map.mp hx with ⟨s, hmem, rfl⟩; exact hs s hmem
  · rw [all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rw [all_eq_negated_iff]
    constructor
    · rintro (hu | hr | ⟨x, hx, hneg⟩ | he)
      · exact Or.inl hu
      · exact Or.inr (Or.inl hr)
      · rcases List.mem_map.mp hx with ⟨s, hmem, rfl⟩; exact Or.inr (Or.inr (Or.inl ⟨s, hmem, hneg⟩))
      · exact Or.inr (Or.inr (Or.inr he))
    · rintro (hu | hr | ⟨s, hmem, hneg⟩ | he)
      · exact Or.inl hu
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr (Or.inl ⟨_, List.mem_map_of_mem hmem, hneg⟩))
      · exact Or.inr (Or.inr (Or.inr he))

@[legal_model] structure SciTechInnovationFacts where
  innovationEncouraged : FactStatus
  techRoleLeveraged : FactStatus

@[legal_model] def art73SciTechInnovation : LegalModel (SciTechInnovationFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 73 "1"
    "鼓励国家安全领域科技创新，发挥科技在维护国家安全中的作用。").literalModel
    "鼓励科技创新与发挥科技维护国家安全作用共同构成第 73 条保障要求。"
    "为鼓励与引导条款，不直接设定具体财政补贴金额。"
    (fun f => f.innovationEncouraged.and f.techRoleLeveraged)

theorem art73_scitech_innovation_iff (f : SciTechInnovationFacts) :
    (art73SciTechInnovation.expected f = .established ↔
      f.innovationEncouraged = .established ∧ f.techRoleLeveraged = .established) ∧
    (art73SciTechInnovation.expected f = .negated ↔
      f.innovationEncouraged = .negated ∨ f.techRoleLeveraged = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩

@[legal_model] structure TalentAndProtectionFacts where
  recruitsTrainsManagesSpecialTalent : FactStatus
  nsWorkRequiresProtection : FactStatus
  isSpecializedNsStaff : FactStatus

@[legal_model] def art74TalentAndStaffProtection : LegalModel (TalentAndProtectionFacts → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 74 "2"
    "根据维护国家安全工作的需要，国家依法保护有关机关专门从事国家安全工作人员的身份和合法权益，加大人身保护和安置保障力度。").literalModel
    "第一分量为第 74 条第 1 款专门人才与特殊人才招录培养管理；第二分量为第 74 条第 2 款在工作需要且主体为专门从事国家安全工作人员时触发身份保护、合法权益、人身保护与安置保障。"
    "区别于第 80 条公民和组织支持协助的遇险保护，本条针对有关机关专门工作人员。"
    (fun f => (f.recruitsTrainsManagesSpecialTalent, f.nsWorkRequiresProtection.and f.isSpecializedNsStaff))
    (supporting := [.related (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 74 "1"
      "国家采取必要措施，招录、培养和管理国家安全工作专门人才和特殊人才。")
      "第 74 条第 1 款规定专门人才和特殊人才队伍建设。"])

theorem art74_talent_and_staff_protection_iff (f : TalentAndProtectionFacts) :
    (art74TalentAndStaffProtection.expected f).1 = f.recruitsTrainsManagesSpecialTalent ∧
    ((art74TalentAndStaffProtection.expected f).2 = .established ↔
      f.nsWorkRequiresProtection = .established ∧ f.isSpecializedNsStaff = .established) ∧
    ((art74TalentAndStaffProtection.expected f).2 = .negated ↔
      f.nsWorkRequiresProtection = .negated ∨ f.isSpecializedNsStaff = .negated) :=
  ⟨rfl, FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩

@[legal_model] structure SpecializedMeansSupportFacts where
  isSpecializedOrgan : FactStatus
  conductingSpecializedNsWork : FactStatus
  meansLawfulAndNecessary : FactStatus
  withinDeptOrLocalityDutyScope : FactStatus

@[legal_model] def art75SpecializedMeansAndSupport : LegalModel (SpecializedMeansSupportFacts → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 75 "1"
    "国家安全机关、公安机关、有关军事机关开展国家安全专门工作，可以依法采取必要手段和方式，有关部门和地方应当在职责范围内提供支持和配合。").literalModel
    "第一分量为专门机关开展专门工作时依法采取必要手段方式的条件；第二分量为有关部门和地方在各自职责范围内提供支持和配合的联动义务。"
    "支持配合以“在职责范围内”与“依法”为双重约束。"
    (fun f =>
      let meansPerm := FactStatus.all [f.isSpecializedOrgan, f.conductingSpecializedNsWork, f.meansLawfulAndNecessary]
      let supportDuty := meansPerm.and f.withinDeptOrLocalityDutyScope
      (meansPerm, supportDuty))

theorem art75_specialized_means_and_support_iff (f : SpecializedMeansSupportFacts) :
    ((art75SpecializedMeansAndSupport.expected f).1 = .established ↔
      f.isSpecializedOrgan = .established ∧
      f.conductingSpecializedNsWork = .established ∧
      f.meansLawfulAndNecessary = .established) ∧
    ((art75SpecializedMeansAndSupport.expected f).1 = .negated ↔
      f.isSpecializedOrgan = .negated ∨
      f.conductingSpecializedNsWork = .negated ∨
      f.meansLawfulAndNecessary = .negated) ∧
    ((art75SpecializedMeansAndSupport.expected f).2 = .established ↔
      f.isSpecializedOrgan = .established ∧
      f.conductingSpecializedNsWork = .established ∧
      f.meansLawfulAndNecessary = .established ∧
      f.withinDeptOrLocalityDutyScope = .established) ∧
    ((art75SpecializedMeansAndSupport.expected f).2 = .negated ↔
      f.isSpecializedOrgan = .negated ∨
      f.conductingSpecializedNsWork = .negated ∨
      f.meansLawfulAndNecessary = .negated ∨
      f.withinDeptOrLocalityDutyScope = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change FactStatus.all _ = .established ↔ _; rw [FactStatus.all_eq_established_iff]; simp
  · change FactStatus.all _ = .negated ↔ _; rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  · change (FactStatus.all _).and f.withinDeptOrLocalityDutyScope = .established ↔ _
    rw [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]; simp [and_assoc]
  · change (FactStatus.all _).and f.withinDeptOrLocalityDutyScope = .negated ↔ _
    rw [and_eq_negated_iff, all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc]

/-- 第 76 条法定纳入国家安全教育的两大制度体系。 -/
@[legal_model, legal_non_action] inductive EducationSystemTrack where
  | nationalEducationSystem
  | civilServantTrainingSystem
  deriving DecidableEq, Repr

@[legal_model] def art76EducationTracks : LegalModel (List EducationSystemTrack) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 76 "1"
    "国家加强国家安全新闻宣传和舆论引导，通过多种形式开展国家安全宣传教育活动，将国家安全教育纳入国民教育体系和公务员教育培训体系，增强全民国家安全意识。").literalModel
    "第 76 条要求将国家安全教育同时纳入国民教育体系和公务员教育培训体系。"
    "具体课程与课时安排由教育与公务员主管部门另行规定。"
    [.nationalEducationSystem, .civilServantTrainingSystem]

@[legal_model] def art76EducationTracksMapping : EnumerationMapping art76EducationTracks :=
  art76EducationTracks.mapAtoms
    [("国民教育体系", .nationalEducationSystem),
     ("公务员教育培训体系", .civilServantTrainingSystem)]

@[legal_model] structure EducationIntegrationFacts where
  publicityAndGuidanceCarriedOut : FactStatus
  trackIntegrated : EducationSystemTrack → FactStatus

@[legal_model] def art76EducationIntegration : LegalModel (EducationIntegrationFacts → FactStatus) :=
  art76EducationTracks.withExpected
    (fun f =>
      f.publicityAndGuidanceCarriedOut.and
        (FactStatus.all (art76EducationTracks.expected.map f.trackIntegrated)))
    (conclusion := "须同时开展宣传教育舆论引导并将国家安全教育纳入国民教育与公务员培训双体系。")
    (scopeNote := "任一体系未纳入即不完备。")

theorem art76_education_integration_iff (f : EducationIntegrationFacts) :
    (art76EducationIntegration.expected f = .established ↔
      f.publicityAndGuidanceCarriedOut = .established ∧
      f.trackIntegrated .nationalEducationSystem = .established ∧
      f.trackIntegrated .civilServantTrainingSystem = .established) ∧
    (art76EducationIntegration.expected f = .negated ↔
      f.publicityAndGuidanceCarriedOut = .negated ∨
      f.trackIntegrated .nationalEducationSystem = .negated ∨
      f.trackIntegrated .civilServantTrainingSystem = .negated) := by
  change (f.publicityAndGuidanceCarriedOut.and
      (FactStatus.all [f.trackIntegrated .nationalEducationSystem, f.trackIntegrated .civilServantTrainingSystem]) = .established ↔ _) ∧
    (f.publicityAndGuidanceCarriedOut.and
      (FactStatus.all [f.trackIntegrated .nationalEducationSystem, f.trackIntegrated .civilServantTrainingSystem]) = .negated ↔ _)
  exact ⟨by rw [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]; simp,
         by rw [and_eq_negated_iff, all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-! ## 二、公民与组织的七项义务、绝对禁令及权利（第 77–79、82 条） -/

/-- 第 77 条第 1 款明列的七项公民和组织维护国家安全义务。 -/
@[legal_model, legal_non_action] inductive CitizenOrgObligation where
  | obeyNsConstitutionAndLaws
  | reportEndangeringCluesTimely
  | provideKnownEvidenceTruthfully
  | provideFacilitationOrAssistance
  | supportSpecializedOrgans
  | keepKnownStateSecrets
  | otherLawAdminRegObligations
  deriving DecidableEq, Repr

@[legal_model] def art77Obligations : LegalModel (List CitizenOrgObligation) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 77 "1"
    "公民和组织应当履行下列维护国家安全的义务：\n（一）遵守宪法、法律法规关于国家安全的有关规定；\n（二）及时报告危害国家安全活动的线索；\n（三）如实提供所知悉的涉及危害国家安全活动的证据；\n（四）为国家安全工作提供便利条件或者其他协助；\n（五）向国家安全机关、公安机关和有关军事机关提供必要的支持和协助；\n（六）保守所知悉的国家秘密；\n（七）法律、行政法规规定的其他义务。").literalModel
    "第 77 条第 1 款明列公民和组织应当履行的七项维护国家安全义务，其中第（七）项以“法律、行政法规”为限（不含地方性法规或规章自行增设）。"
    "各项义务均以实际知悉、必要或依法为前提，具体范围依各单行法核定。"
    [.obeyNsConstitutionAndLaws, .reportEndangeringCluesTimely, .provideKnownEvidenceTruthfully,
     .provideFacilitationOrAssistance, .supportSpecializedOrgans, .keepKnownStateSecrets,
     .otherLawAdminRegObligations]

@[legal_model] def art77ObligationsMapping : EnumerationMapping art77Obligations :=
  art77Obligations.mapAtoms
    [("遵守宪法、法律法规关于国家安全的有关规定", .obeyNsConstitutionAndLaws),
     ("及时报告危害国家安全活动的线索", .reportEndangeringCluesTimely),
     ("如实提供所知悉的涉及危害国家安全活动的证据", .provideKnownEvidenceTruthfully),
     ("为国家安全工作提供便利条件或者其他协助", .provideFacilitationOrAssistance),
     ("向国家安全机关、公安机关和有关军事机关提供必要的支持和协助", .supportSpecializedOrgans),
     ("保守所知悉的国家秘密", .keepKnownStateSecrets),
     ("法律、行政法规规定的其他义务", .otherLawAdminRegObligations)]

/-- 第 77 条主体分类：区分中国公民/组织与外国自然人，以显性刻画第 1 款“公民和组织”与第 2 款“任何个人和组织”的文本分歧。 -/
@[legal_model, legal_non_action] inductive Art77ActorKind where
  | prcCitizen
  | organization
  | foreignIndividual
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第77条第1款仅称“公民和组织”，第2款改称“任何个人和组织”，保留外国自然人以显性区分两款文本外延"] Art77ActorKind.foreignIndividual

@[legal_model] def art77P1Actors : LegalModel (List Art77ActorKind) :=
  art77Obligations.withExpected [.prcCitizen, .organization]
    (conclusion := "第 77 条第 1 款明列主体为公民和组织。")
    (scopeNote := "外国自然人不在第 1 款“公民”严格文义范围内，但明确受第 2 款“任何个人和组织”约束。")

@[legal_model] def art77P1ActorsMapping : EnumerationMapping art77P1Actors :=
  art77P1Actors.mapAtoms
    [("公民", .prcCitizen),
     ("组织", .organization)]

@[legal_model] structure Art77ComplianceFacts where
  actor : Option Art77ActorKind
  obligationFulfilled : CitizenOrgObligation → FactStatus
  commitsEndangeringAct : FactStatus
  fundsOrAssistsEndangerer : FactStatus

@[legal_model] def art77DutiesAndProhibitions : LegalModel (Art77ComplianceFacts → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 77 "2"
    "任何个人和组织不得有危害国家安全的行为，不得向危害国家安全的个人或者组织提供任何资助或者协助。").literalModel
    "第一分量为第 77 条第 1 款积极义务履行合规判定（对外国自然人因第 1 款称“公民”而保持未定，见下方非重言式双候选解释）；第二分量为第 77 条第 2 款绝对双项禁令合规判定（对任何个人和组织均适用，不得危害国家安全且不得向危害者提供任何资助或协助）。"
    "遵循反隐藏冲突铁律：不在主模型中单边推定第 1 款“公民”是否扩张至境内外国自然人，同时确保第 2 款双项绝对禁令对任何主体毫不含糊适用。"
    (fun f =>
      let p1 := match f.actor with
        | none => .undetermined
        | some .foreignIndividual => .undetermined
        | some .prcCitizen | some .organization =>
          FactStatus.all (art77Obligations.expected.map f.obligationFulfilled)
      let p2 := f.commitsEndangeringAct.not.and f.fundsOrAssistsEndangerer.not
      (p1, p2))
    (supporting := [.related art77Obligations.reading.source "第 77 条第 1 款列明公民和组织的七项积极义务。"])

theorem art77_prohibition_applies_to_any_actor (ma : Option Art77ActorKind) (ob : CitizenOrgObligation → FactStatus)
    (endg fund : FactStatus) :
    (art77DutiesAndProhibitions.expected ⟨ma, ob, endg, fund⟩).2 = endg.not.and fund.not ∧
    ((art77DutiesAndProhibitions.expected ⟨ma, ob, endg, fund⟩).2 = .established ↔
      endg = .negated ∧ fund = .negated) ∧
    ((art77DutiesAndProhibitions.expected ⟨ma, ob, endg, fund⟩).2 = .negated ↔
      endg = .established ∨ fund = .established) ∧
    (art77DutiesAndProhibitions.expected ⟨none, ob, endg, fund⟩).1 = .undetermined := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · change endg.not.and fund.not = .established ↔ _
    rw [FactStatus.and_eq_established_iff, not_eq_established_iff, not_eq_established_iff]
  · change endg.not.and fund.not = .negated ↔ _
    rw [and_eq_negated_iff, not_eq_negated_iff, not_eq_negated_iff]

theorem art77_citizen_obligations_iff (ob : CitizenOrgObligation → FactStatus) (endg fund : FactStatus) :
    ((art77DutiesAndProhibitions.expected ⟨some .prcCitizen, ob, endg, fund⟩).1 = .established ↔
      ∀ o ∈ art77Obligations.expected, ob o = .established) ∧
    ((art77DutiesAndProhibitions.expected ⟨some .prcCitizen, ob, endg, fund⟩).1 = .negated ↔
      ∃ o ∈ art77Obligations.expected, ob o = .negated) ∧
    ((art77DutiesAndProhibitions.expected ⟨some .organization, ob, endg, fund⟩).1 = .established ↔
      ∀ o ∈ art77Obligations.expected, ob o = .established) ∧
    ((art77DutiesAndProhibitions.expected ⟨some .organization, ob, endg, fund⟩).1 = .negated ↔
      ∃ o ∈ art77Obligations.expected, ob o = .negated) ∧
    (art77DutiesAndProhibitions.expected ⟨some .organization, ob, endg, fund⟩).1 =
      FactStatus.all (art77Obligations.expected.map ob) ∧
    (art77DutiesAndProhibitions.expected ⟨some .foreignIndividual, ob, endg, fund⟩).1 = .undetermined := by
  have hallEst : FactStatus.all (art77Obligations.expected.map ob) = .established ↔
      ∀ o ∈ art77Obligations.expected, ob o = .established := by
    rw [FactStatus.all_eq_established_iff]
    constructor
    · exact fun h o ho => h _ (List.mem_map_of_mem ho)
    · intro h x hx; rcases List.mem_map.mp hx with ⟨o, ho, rfl⟩; exact h o ho
  have hallNeg : FactStatus.all (art77Obligations.expected.map ob) = .negated ↔
      ∃ o ∈ art77Obligations.expected, ob o = .negated := by
    rw [all_eq_negated_iff]
    constructor
    · rintro ⟨x, hx, hneg⟩; rcases List.mem_map.mp hx with ⟨o, ho, rfl⟩; exact ⟨o, ho, hneg⟩
    · rintro ⟨o, ho, hneg⟩; exact ⟨_, List.mem_map_of_mem ho, hneg⟩
  exact ⟨hallEst, hallNeg, hallEst, hallNeg, rfl, rfl⟩

/-- 针对第 77 条第 1 款积极义务适用主体的情形输入：显式区分主体类别与是否身处中国境内（避免任一候选解释退化为重言式 `True`）。 -/
@[legal_model] structure Art77ScopeCase where
  actor : Art77ActorKind
  physicallyInPrcTerritory : Bool
  deriving DecidableEq, Repr

/-- 针对第 77 条第 1 款的两条 `.unverified` 非重言式候选解释结果：
- 严格文义读法（`strictLiteralAppliesP1`）：第 1 款用“公民和组织”（对照第 11 条第 1 款“中华人民共和国公民”与第 77 条第 2 款“任何个人和组织”），故仅适用于中国公民和组织，不适用于外国自然人（无论在境内或境外）。
- 属地宪法体系读法（`territorialSystematicAppliesP1`）：结合宪法第 32 条在华外国人必须遵守中国法律，对身处中国境内的外国自然人适用第 77 条第 1 款积极义务，但对身处中国境外的外国自然人同样返回 `false`。 -/
@[legal_model] structure Art77ScopeReadingResult where
  strictLiteralAppliesP1 : Bool
  territorialSystematicAppliesP1 : Bool
  deriving DecidableEq, Repr

@[legal_model] def art77ForeignP1Readings : LegalModel (Art77ScopeCase → Art77ScopeReadingResult) :=
  art77DutiesAndProhibitions.withExpected
    (fun c =>
      match c.actor with
      | .prcCitizen | .organization => ⟨true, true⟩
      | .foreignIndividual => ⟨false, c.physicallyInPrcTerritory⟩)
    (conclusion := "并列对比第 77 条第 1 款的严格文义读法与结合宪法第 32 条的属地体系读法：二者对身处境外的外国自然人均返回 false，对中国公民与组织均返回 true，精确分歧域当且仅当身处中国境内的外国自然人。")
    (scopeNote := "两条候选均非重言式且标记为 `.unverified`，不改变主模型中第 2 款绝对禁令对任何主体适用的确定结论。")

@[legal_auxiliary "第77条第1款严格文义候选解释封装（unverified，供精确分歧域与DisagreeOn证明）"]
def art77StrictLiteralCandidate : Candidate Art77ScopeCase where
  id := "cn_02_040_art77p1_strict_literal"
  provisionId := "cn_02_040#77.1"
  methods := [.literal, .systematic]
  basis := { kind := .statutoryText, sourceTitle := "中华人民共和国国家安全法第77条第1款与第2款对照", effectiveDate := some 20150701 }
  status := .unverified
  applies := fun _ => True
  holds := fun c => (art77ForeignP1Readings.expected c).strictLiteralAppliesP1 = true

@[legal_auxiliary "第77条第1款属地宪法体系候选解释封装（unverified，供精确分歧域与DisagreeOn证明）"]
def art77TerritorialSystematicCandidate : Candidate Art77ScopeCase where
  id := "cn_02_040_art77p1_territorial_systematic"
  provisionId := "cn_02_040#77.1"
  methods := [.systematic, .constitutional]
  basis := { kind := .statutoryText, sourceTitle := "中华人民共和国国家安全法第77条第1款结合宪法第32条", effectiveDate := some 20150701 }
  status := .unverified
  applies := fun _ => True
  holds := fun c => (art77ForeignP1Readings.expected c).territorialSystematicAppliesP1 = true

theorem art77_foreign_individual_p1_disagreement :
    DisagreeOn (fun _ => True) art77StrictLiteralCandidate.holds art77TerritorialSystematicCandidate.holds ∧
    (∀ c : Art77ScopeCase,
      (art77StrictLiteralCandidate.holds c ↔ ¬ art77TerritorialSystematicCandidate.holds c) ↔
        c = ⟨.foreignIndividual, true⟩) ∧
    (¬ art77StrictLiteralCandidate.holds ⟨.foreignIndividual, false⟩ ∧
     ¬ art77TerritorialSystematicCandidate.holds ⟨.foreignIndividual, false⟩) ∧
    art77StrictLiteralCandidate.status = .unverified ∧
    art77TerritorialSystematicCandidate.status = .unverified := by
  refine ⟨⟨⟨.foreignIndividual, true⟩, trivial, Or.inr ⟨rfl, by simp [art77StrictLiteralCandidate, art77ForeignP1Readings, LegalModel.withExpected]⟩⟩, ?_,
    ⟨by simp [art77StrictLiteralCandidate, art77ForeignP1Readings, LegalModel.withExpected],
     by simp [art77TerritorialSystematicCandidate, art77ForeignP1Readings, LegalModel.withExpected]⟩, rfl, rfl⟩
  intro c
  rcases c with ⟨a, inPrc⟩
  cases a <;> cases inPrc <;>
  simp [art77StrictLiteralCandidate, art77TerritorialSystematicCandidate, art77ForeignP1Readings, LegalModel.withExpected]

/-- 第 78 条负有本单位教育与动员义务的四类组织。 -/
@[legal_model, legal_non_action] inductive UnitEducationBearer where
  | stateOrgan
  | peoplesOrganization
  | enterpriseOrInstitution
  | otherSocialOrganization
  deriving DecidableEq, Repr

@[legal_model] def art78UnitBearers : LegalModel (List UnitEducationBearer) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 78 "1"
    "机关、人民团体、企业事业组织和其他社会组织应当对本单位的人员进行维护国家安全的教育，动员、组织本单位的人员防范、制止危害国家安全的行为。").literalModel
    "第 78 条明列四类负有本单位人员国家安全教育与防范制止动员义务的组织。"
    "义务对象限于“本单位的人员”。"
    [.stateOrgan, .peoplesOrganization, .enterpriseOrInstitution, .otherSocialOrganization]

@[legal_model] def art78UnitBearersMapping : EnumerationMapping art78UnitBearers :=
  art78UnitBearers.mapAtoms
    [("机关", .stateOrgan),
     ("人民团体", .peoplesOrganization),
     ("企业事业组织", .enterpriseOrInstitution),
     ("其他社会组织", .otherSocialOrganization)]

@[legal_model] structure UnitEducationFacts where
  bearer : Option UnitEducationBearer
  educatesOwnStaff : FactStatus
  mobilizesStaffToPreventAndStop : FactStatus

@[legal_model] def art78UnitEducationDuty : LegalModel (UnitEducationFacts → FactStatus) :=
  art78UnitBearers.withExpected
    (fun f =>
      match f.bearer with
      | none => .undetermined
      | some b =>
        FactStatus.all [FactStatus.ofBool (art78UnitBearers.expected.contains b),
          f.educatesOwnStaff, f.mobilizesStaffToPreventAndStop])
    (conclusion := "机关、人民团体、企业事业组织和其他社会组织须同时开展本单位安全教育并动员组织本单位人员防范、制止危害行为。")
    (scopeNote := "仅判定单位内部义务履行情况。")

theorem art78_unit_education_iff (b : UnitEducationBearer) (ed mob : FactStatus) :
    (art78UnitEducationDuty.expected ⟨some b, ed, mob⟩ = .established ↔
      ed = .established ∧ mob = .established) ∧
    (art78UnitEducationDuty.expected ⟨some b, ed, mob⟩ = .negated ↔
      ed = .negated ∨ mob = .negated) ∧
    art78UnitEducationDuty.expected ⟨none, ed, mob⟩ = .undetermined := by
  have hmem : art78UnitBearers.expected.contains b = true := by cases b <;> decide
  refine ⟨?_, ?_, rfl⟩
  · change FactStatus.all [FactStatus.ofBool (art78UnitBearers.expected.contains b), ed, mob] = .established ↔ _
    rw [hmem, FactStatus.all_eq_established_iff]; simp [FactStatus.ofBool]
  · change FactStatus.all [FactStatus.ofBool (art78UnitBearers.expected.contains b), ed, mob] = .negated ↔ _
    rw [hmem, all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, FactStatus.ofBool, reduceCtorEq, false_or]

@[legal_model] structure EnterpriseCoopFacts where
  isEnterpriseOrInstitution : FactStatus
  nsWorkRequires : FactStatus
  cooperatesWithRelevantDepts : FactStatus

@[legal_model] def art79EnterpriseCooperation : LegalModel (EnterpriseCoopFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 79 "1"
    "企业事业组织根据国家安全工作的要求，应当配合有关部门采取相关安全措施。").literalModel
    "企业事业组织在国家安全工作要求下负有配合有关部门采取相关安全措施的义务。"
    "相关安全措施本身仍须符合第 7 条、第 43 条与第 83 条依法履职界限。"
    (fun f => FactStatus.all [f.isEnterpriseOrInstitution, f.nsWorkRequires, f.cooperatesWithRelevantDepts])

theorem art79_enterprise_cooperation_iff (f : EnterpriseCoopFacts) :
    (art79EnterpriseCooperation.expected f = .established ↔
      f.isEnterpriseOrInstitution = .established ∧
      f.nsWorkRequires = .established ∧
      f.cooperatesWithRelevantDepts = .established) ∧
    (art79EnterpriseCooperation.expected f = .negated ↔
      f.isEnterpriseOrInstitution = .negated ∨
      f.nsWorkRequires = .negated ∨
      f.cooperatesWithRelevantDepts = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-- 第 82 条公民和组织双轨监督权利输入：第一轨批评建议权不以违法失职为前提，第二轨申诉、控告、检举权以存在违法失职行为为触发前提。 -/
@[legal_model] structure CitizenSupervisionFacts where
  isCitizenOrOrg : FactStatus
  concernsNsWork : FactStatus
  officialUnlawfulOrDerelictAct : FactStatus

@[legal_model] def art82SupervisionRights : LegalModel (CitizenSupervisionFacts → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_040", "2015-07-01"⟩ 82 "1"
    "公民和组织对国家安全工作有向国家机关提出批评建议的权利，对国家机关及其工作人员在国家安全工作中的违法失职行为有提出申诉、控告和检举的权利。").literalModel
    "第一分量为批评建议权（公民和组织对国家安全工作即可行使，无须先证明机关违法失职）；第二分量为申诉、控告、检举权（须针对国家机关及其工作人员在国家安全工作中的违法失职行为）。"
    "两项监督权独立成立；无违法失职时不阻断公民提出批评建议的权利。"
    (fun f =>
      let criticismAndSuggestion := f.isCitizenOrOrg.and f.concernsNsWork
      let appealAccuseReport := criticismAndSuggestion.and f.officialUnlawfulOrDerelictAct
      (criticismAndSuggestion, appealAccuseReport))

theorem art82_dual_supervision_rights_iff (f : CitizenSupervisionFacts) :
    ((art82SupervisionRights.expected f).1 = .established ↔
      f.isCitizenOrOrg = .established ∧ f.concernsNsWork = .established) ∧
    ((art82SupervisionRights.expected f).1 = .negated ↔
      f.isCitizenOrOrg = .negated ∨ f.concernsNsWork = .negated) ∧
    ((art82SupervisionRights.expected f).2 = .established ↔
      f.isCitizenOrOrg = .established ∧ f.concernsNsWork = .established ∧
      f.officialUnlawfulOrDerelictAct = .established) ∧
    ((art82SupervisionRights.expected f).2 = .negated ↔
      f.isCitizenOrOrg = .negated ∨ f.concernsNsWork = .negated ∨
      f.officialUnlawfulOrDerelictAct = .negated) := by
  refine ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _, ?_, ?_⟩
  · change (f.isCitizenOrOrg.and f.concernsNsWork).and f.officialUnlawfulOrDerelictAct = .established ↔ _
    rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff, and_assoc]
  · change (f.isCitizenOrOrg.and f.concernsNsWork).and f.officialUnlawfulOrDerelictAct = .negated ↔ _
    rw [and_eq_negated_iff, and_eq_negated_iff, or_assoc]

theorem art82_criticism_right_independent_of_misconduct :
    art82SupervisionRights.expected ⟨.established, .established, .negated⟩ = (.established, .negated) := rfl

/-! ## 三、匿名临界回归样例 -/

example :
    (art77DutiesAndProhibitions.expected ⟨some .foreignIndividual, fun _ => .negated, .established, .negated⟩) =
      (.undetermined, .negated) := rfl

example :
    art82SupervisionRights.expected ⟨.established, .established, .undetermined⟩ = (.established, .undetermined) := rfl

end CnLaw.Semantics.Constitutional.NationalSecurity.SafeguardsAndCitizenDuties
