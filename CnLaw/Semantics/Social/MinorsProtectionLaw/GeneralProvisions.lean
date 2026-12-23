import CnLaw.Semantics.Social.MinorsProtectionLaw.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国未成年人保护法》第一章 总则与第九章 附则（第 1–14 条、第 130–132 条）

本模块形式化《中华人民共和国未成年人保护法》（2024-04-26 第二次修正版）第一章总则全部
14 个条文及第九章附则全部 3 个条文（共 17 条），涵盖：
- 立法目的与宪法依据（第 1 条）、未成年人法定年龄与公民身份界定（第 2 条）及境内外国与无国籍未成年人保护（第 131 条）；
- 四大基本权利与九类反歧视事由（第 3 条）、最有利于未成年人原则六项强制要求（第 4 条）；
- 思想品德与核心价值观教育（第 5 条）、多元共治与自我保护教育（第 6 条）、监护职责与国家支持（第 7 条）；
- 县级以上规划预算职责（第 8 条）、2024 年修正后的妇女儿童工作机构统筹职责（第 9 条）、人民团体协助职责（第 10 条）；
- 普遍检举控告权、特定主体在职强制报告义务及受理反馈闭环（第 11 条）；
- 科研与人才培养（第 12 条）、统计调查与信息发布（第 13 条）、表彰奖励（第 14 条）；
- 三项法定核心用语定义——密切接触未成年人的单位、学校、学生欺凌（第 130 条）与条文施行日期（第 132 条）。
-/

namespace CnLaw.Semantics.Social.MinorsProtectionLaw.GeneralProvisions

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Social.MinorsProtectionLaw

/-! ## 第 1 条：立法目的与宪法依据 -/

/-- 第 1 条立法目的与宪法依据的规范核验输入。 -/
@[legal_model] structure LegislativePurposeInput where
  protectsHealth : FactStatus
  safeguardsRights : FactStatus
  promotesAllRoundDevelopment : FactStatus
  constitutionalBasis : FactStatus

/-- 第 1 条：规范或措施符合本法立法目的与宪法依据的合取要件。 -/
@[legal_model] def legislativePurpose : LegalModel (LegislativePurposeInput → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 1) "1"
       "为了保护未成年人身心健康，保障未成年人合法权益，促进未成年人德智体美劳全面发展，培养有理想、有道德、有文化、有纪律的社会主义建设者和接班人，培养担当民族复兴大任的时代新人，根据宪法，制定本法。"
     methods := [.literal, .purposive]
     conclusion := "本法以宪法为制定依据，同时指向身心健康保护、合法权益保障与德智体美劳全面发展目标。"
     scopeNote := "仅表达立法目的与合宪依据的结构要件，不直接创设具体行政处罚。"
     externalFacts := ["待评估规范或制度的保护目标、发展导向与合宪依据事实。"] },
   fun x =>
     x.protectsHealth.and
       (x.safeguardsRights.and
         (x.promotesAllRoundDevelopment.and x.constitutionalBasis))⟩

theorem art1_legislative_purpose_iff (x : LegislativePurposeInput) :
    (legislativePurpose.expected x = .established ↔
      x.protectsHealth = .established ∧ x.safeguardsRights = .established ∧
      x.promotesAllRoundDevelopment = .established ∧ x.constitutionalBasis = .established) ∧
    (legislativePurpose.expected x = .negated ↔
      x.protectsHealth = .negated ∨ x.safeguardsRights = .negated ∨
      x.promotesAllRoundDevelopment = .negated ∨ x.constitutionalBasis = .negated) := by
  simp [legislativePurpose, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-! ## 第 2 条：未成年人法定定义 -/

/-- 第 2 条：未成年人为未满十八周岁的公民（`< 18` 且具公民身份）。 -/
@[legal_model] def isCitizenMinor : LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 2) "1"
       "本法所称未成年人是指未满十八周岁的公民。"
     methods := [.literal]
     conclusion := "年龄严格小于 18 周岁且具备中国公民身份者，构成第 2 条所称未成年人；满 18 周岁即排除。"
     scopeNote := "外国及无国籍未成年人的保护适用另见第 131 条；年龄未知时保持未决。"
     externalFacts := ["自然人核定周岁与国籍/公民身份。"] },
   fun age citizen =>
     match age with
     | none => .undetermined
     | some n => citizen.and (FactStatus.ofBool (decide (n < 18)))⟩

theorem art2_age_boundary (citizen : FactStatus) :
    isCitizenMinor.expected (some 17) .established = .established ∧
    isCitizenMinor.expected (some 18) .established = .negated ∧
    isCitizenMinor.expected none citizen = .undetermined := by
  cases citizen <;> decide

/-! ## 第 3 条：四大基本权利与平等反歧视 -/

/-- 第 3 条第 1 款所列四项核心权利及第 2 款反歧视核验输入。 -/
@[legal_model] structure EqualRightsInput where
  isMinor : FactStatus
  survivalProtected : FactStatus
  developmentProtected : FactStatus
  protectionGuaranteed : FactStatus
  participationGuaranteed : FactStatus
  discriminatedBySelfOrGuardianStatus : FactStatus

/-- 第 3 条：四项基本权利保障完整且无基于本人或监护人身份状况的歧视。 -/
@[legal_model] def equalRightsProtection :
    LegalModel (EqualRightsInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 3) "2"
       "未成年人依法平等地享有各项权利，不因本人及其父母或者其他监护人的民族、种族、性别、户籍、职业、宗教信仰、教育程度、家庭状况、身心健康状况等受到歧视。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 3) "1"
         "国家保障未成年人的生存权、发展权、受保护权、参与权等权利。",
        .relatedProvision, "第 3 条第 1 款列明国家保障的四项核心权利。 "⟩]
     methods := [.literal, .systematic]
     conclusion := "分别输出四项基本权利是否均获保障，以及是否构成第 2 款所禁止的平等权歧视。"
     scopeNote := "歧视事由既涵盖未成年人本人，也涵盖其父母或其他监护人的民族、户籍、职业等状况。"
     externalFacts := ["主体未成年人身份、四项权利保障情况及是否存在差别歧视对待。"] },
   fun x =>
     let fourRights :=
       x.survivalProtected.and
         (x.developmentProtected.and
           (x.protectionGuaranteed.and x.participationGuaranteed))
     (checked x.isMinor fourRights, checked x.isMinor x.discriminatedBySelfOrGuardianStatus)⟩

theorem art3_anti_discrimination_iff (x : EqualRightsInput) (hm : x.isMinor = .established) :
    equalRightsProtection.expected x = (.established, .negated) ↔
      (x.survivalProtected = .established ∧ x.developmentProtected = .established ∧
       x.protectionGuaranteed = .established ∧ x.participationGuaranteed = .established) ∧
      x.discriminatedBySelfOrGuardianStatus = .negated := by
  simp [equalRightsProtection, hm, checked, FactStatus.and_eq_established_iff]

/-! ## 第 4 条：最有利于未成年人原则（六项要求） -/

/-- 第 4 条处理涉及未成年人事项的六项法定要求。 -/
@[legal_model] structure BestInterestsInput where
  involvesMinor : FactStatus
  specialPriorityProtection : FactStatus
  respectsDignity : FactStatus
  protectsPrivacyAndInfo : FactStatus
  fitsDevelopmentalLaws : FactStatus
  listensToMinorOpinion : FactStatus
  combinesProtectionAndEducation : FactStatus

/-- 第 4 条：处理涉及未成年人事项须同时符合最有利于未成年人原则的六项要求。 -/
@[legal_model] def bestInterestsAssessment : LegalModel (BestInterestsInput → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 4) "1"
       "保护未成年人，应当坚持最有利于未成年人的原则。处理涉及未成年人事项，应当符合下列要求："
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 4) "1.1"
         "（一）给予未成年人特殊、优先保护；", .relatedProvision, "第一项特殊优先保护。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 4) "1.2"
         "（二）尊重未成年人人格尊严；", .relatedProvision, "第二项人格尊严。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 4) "1.3"
         "（三）保护未成年人隐私权和个人信息；", .relatedProvision, "第三项隐私与个人信息。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 4) "1.4"
         "（四）适应未成年人身心健康发展的规律和特点；", .relatedProvision, "第四项身心规律。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 4) "1.5"
         "（五）听取未成年人的意见；", .relatedProvision, "第五项听取意见。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 4) "1.6"
         "（六）保护与教育相结合。", .relatedProvision, "第六项保护与教育结合。"⟩]
     methods := [.literal]
     conclusion := "处理涉及未成年人事项须同时满足六项要求，缺一即不符合最有利于未成年人原则。"
     scopeNote := "仅判断六项要求的合取满足状态，不替代个案中多项利益的司法衡平。"
     externalFacts := ["是否涉及未成年人及六项法定要求的实际履行情况。"] },
   fun x =>
     checked x.involvesMinor
       (x.specialPriorityProtection.and
         (x.respectsDignity.and
           (x.protectsPrivacyAndInfo.and
             (x.fitsDevelopmentalLaws.and
               (x.listensToMinorOpinion.and x.combinesProtectionAndEducation)))))⟩

theorem art4_best_interests_iff (x : BestInterestsInput) (h : x.involvesMinor = .established) :
    (bestInterestsAssessment.expected x = .established ↔
      x.specialPriorityProtection = .established ∧ x.respectsDignity = .established ∧
      x.protectsPrivacyAndInfo = .established ∧ x.fitsDevelopmentalLaws = .established ∧
      x.listensToMinorOpinion = .established ∧ x.combinesProtectionAndEducation = .established) ∧
    (bestInterestsAssessment.expected x = .negated ↔
      x.specialPriorityProtection = .negated ∨ x.respectsDignity = .negated ∨
      x.protectsPrivacyAndInfo = .negated ∨ x.fitsDevelopmentalLaws = .negated ∨
      x.listensToMinorOpinion = .negated ∨ x.combinesProtectionAndEducation = .negated) := by
  simp [bestInterestsAssessment, h, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-! ## 第 5 条：八类教育与抵制腐朽思想 -/

/-- 第 5 条多主体教育义务核验输入。 -/
@[legal_model] structure ValuesEducationInput where
  obligatedSubject : FactStatus
  conductsEightDomainEducation : FactStatus
  resistsCorrosiveIdeologies : FactStatus
  guidesCoreValues : FactStatus

/-- 第 5 条：国家、社会、学校和家庭开展八类教育、抵制腐朽思想并引导核心价值观。 -/
@[legal_model] def valuesEducationDuty : LegalModel (ValuesEducationInput → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 5) "1"
       "国家、社会、学校和家庭应当对未成年人进行理想教育、道德教育、科学教育、文化教育、法治教育、国家安全教育、健康教育、劳动教育，加强爱国主义、集体主义和中国特色社会主义的教育，培养爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德，抵制资本主义、封建主义和其他腐朽思想的侵蚀，引导未成年人树立和践行社会主义核心价值观。"
     methods := [.literal]
     conclusion := "四类主体均负有开展多维素质与法治安全健康劳动教育、抵制腐朽思想与价值观引导义务。"
     scopeNote := "仅判定教育履职要件是否齐备，不替代教育部门具体课程评估。"
     externalFacts := ["主体是否属于国家、社会、学校或家庭，以及相应教育开展事实。"] },
   fun x =>
     checked x.obligatedSubject
       (x.conductsEightDomainEducation.and
         (x.resistsCorrosiveIdeologies.and x.guidesCoreValues))⟩

theorem art5_education_duty_iff (x : ValuesEducationInput) :
    (valuesEducationDuty.expected x = .established ↔
      x.obligatedSubject = .established ∧ x.conductsEightDomainEducation = .established ∧
      x.resistsCorrosiveIdeologies = .established ∧ x.guidesCoreValues = .established) ∧
    (valuesEducationDuty.expected x = .negated ↔
      x.obligatedSubject = .established ∧
      (x.conductsEightDomainEducation = .negated ∨ x.resistsCorrosiveIdeologies = .negated ∨
       x.guidesCoreValues = .negated)) := by
  cases hs : x.obligatedSubject
  · simp [valuesEducationDuty, checked, hs,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]
  · simp [valuesEducationDuty, checked, hs]
  · simp [valuesEducationDuty, checked, hs]

/-! ## 第 6 条：全社会共同责任与自我保护教育 -/

/-- 第 6 条共同责任与自我保护教育核验输入。 -/
@[legal_model] structure SharedResponsibilityInput where
  isCommonDutySubject : FactStatus
  isEducationSubject : FactStatus
  educatesRightsDefense : FactStatus
  enhancesSelfProtection : FactStatus

/-- 第 6 条：区分第 1 款九类共同责任主体与第 2 款四类自我保护教育主体。 -/
@[legal_model] def sharedResponsibility :
    LegalModel (SharedResponsibilityInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 6) "1"
       "保护未成年人，是国家机关、武装力量、政党、人民团体、企业事业单位、社会组织、城乡基层群众性自治组织、未成年人的监护人以及其他成年人的共同责任。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 6) "2"
         "国家、社会、学校和家庭应当教育和帮助未成年人维护自身合法权益，增强自我保护的意识和能力。",
        .relatedProvision, "第 2 款要求国家、社会、学校和家庭增强未成年人自我保护意识与能力。"⟩]
     methods := [.literal]
     conclusion := "前项确认共同保护责任主体归属，后项核验四类主体是否同时开展维权教育与自我保护能力培养。"
     scopeNote := "共同责任主体范围广于具体强制报告主体，不由此自动推出第 11 条第 2 款的强制报告义务。"
     externalFacts := ["主体类别及开展自我保护教育的客观事实。"] },
   fun x =>
     (x.isCommonDutySubject,
      checked x.isEducationSubject (x.educatesRightsDefense.and x.enhancesSelfProtection))⟩

theorem art6_shared_responsibility_iff (x : SharedResponsibilityInput) :
    ((sharedResponsibility.expected x).2 = .established ↔
      x.isEducationSubject = .established ∧
      x.educatesRightsDefense = .established ∧
      x.enhancesSelfProtection = .established) ∧
    ((sharedResponsibility.expected x).2 = .negated ↔
      x.isEducationSubject = .established ∧
      (x.educatesRightsDefense = .negated ∨ x.enhancesSelfProtection = .negated)) := by
  cases hs : x.isEducationSubject
  · simp [sharedResponsibility, checked, hs,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]
  · simp [sharedResponsibility, checked, hs]
  · simp [sharedResponsibility, checked, hs]

/-! ## 第 7 条：监护职责与国家指导监督 -/

/-- 第 7 条：父母或其他监护人依法担责，国家履行指导、支持、帮助和监督四项职责。 -/
@[legal_model] structure GuardianshipSupportInput where
  isGuardian : FactStatus
  stateGuides : FactStatus
  stateSupports : FactStatus
  stateAssists : FactStatus
  stateSupervises : FactStatus

@[legal_model] def guardianshipAndStateSupport :
    LegalModel (GuardianshipSupportInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 7) "1"
       "未成年人的父母或者其他监护人依法对未成年人承担监护职责。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 7) "2"
         "国家采取措施指导、支持、帮助和监督未成年人的父母或者其他监护人履行监护职责。",
        .relatedProvision, "第 2 款明确国家指导、支持、帮助、监督四重保障职责。"⟩]
     methods := [.literal]
     conclusion := "监护职责与国家四重支持监督义务并行不悖，国家支持不替代监护人的首要责任。"
     scopeNote := "仅刻画总则性双轨职责结构，具体十项职责见第 16 条。"
     externalFacts := ["监护人身份及国家相关指导支持措施落实情况。"] },
   fun x =>
     (x.isGuardian,
      x.stateGuides.and (x.stateSupports.and (x.stateAssists.and x.stateSupervises)))⟩

theorem art7_guardian_state_dual_duty (x : GuardianshipSupportInput) :
    guardianshipAndStateSupport.expected x = (.established, .established) ↔
      x.isGuardian = .established ∧ x.stateGuides = .established ∧
      x.stateSupports = .established ∧ x.stateAssists = .established ∧
      x.stateSupervises = .established := by
  simp [guardianshipAndStateSupport, FactStatus.and_eq_established_iff]

/-! ## 第 8 条：县级以上政府规划与预算保障 -/

/-- 第 8 条：县级以上人民政府须将未成年人保护纳入规划并将相关经费纳入本级预算。 -/
@[legal_model] def planningAndBudgetDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 8) "1"
       "县级以上人民政府应当将未成年人保护工作纳入国民经济和社会发展规划，相关经费纳入本级政府预算。"
     methods := [.literal]
     conclusion := "义务主体限定为县级以上人民政府，规划纳入与本级预算保障缺一不可。"
     scopeNote := "乡镇人民政府不在本条义务主体之列，其工作站职责见第 81 条第 2 款。"
     externalFacts := ["政府层级是否达到县级以上、规划及预算纳入事实。"] },
   fun countyOrAbove inPlan inBudget => checked countyOrAbove (inPlan.and inBudget)⟩

theorem art8_county_and_above_budget_iff (c p b : FactStatus) :
    (planningAndBudgetDuty.expected c p b = .established ↔
      c = .established ∧ p = .established ∧ b = .established) ∧
    (planningAndBudgetDuty.expected c p b = .negated ↔
      c = .established ∧ (p = .negated ∨ b = .negated)) := by
  cases c <;> cases p <;> cases b <;> decide

/-! ## 第 9 条（2024 年修正）：妇女儿童工作机构统筹协调职责 -/

/-- 第 9 条政府统筹与部门分工输入。 -/
@[legal_model] structure CoordinationOrganInput where
  countyOrAboveWomenChildrenOrgan : FactStatus
  organizes : FactStatus
  coordinates : FactStatus
  guides : FactStatus
  supervises : FactStatus
  relevantDeptWithinCompetence : FactStatus

/-- 第 9 条（2024-04-26 第二次修正）：县级以上负责妇女儿童工作的机构履行组织、协调、指导、督促职责。 -/
@[legal_model] def womenChildrenOrganCoordination :
    LegalModel (CoordinationOrganInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 9) "1"
       "各级人民政府应当重视和加强未成年人保护工作。县级以上人民政府负责妇女儿童工作的机构，负责未成年人保护工作的组织、协调、指导、督促，有关部门在各自职责范围内做好相关工作。"
     methods := [.literal, .historical]
     conclusion := "2024 年修正将县级以上未成年人保护协调统筹职责划归负责妇女儿童工作的机构，涵盖组织、协调、指导、督促四项职能，有关部门仍须在各自职责范围内履职。"
     scopeNote := "2024-04-26 修正删去原“未成年人保护工作协调机制”表述，与第 81 条第 1 款留存措辞的衔接见缺陷分析模块。"
     externalFacts := ["机构属性、四项统筹履职情况及有关部门职责范围。"] },
   fun x =>
     let fourFunctions :=
       x.organizes.and (x.coordinates.and (x.guides.and x.supervises))
     (checked x.countyOrAboveWomenChildrenOrgan fourFunctions, x.relevantDeptWithinCompetence)⟩

theorem art9_coordination_competence_iff (x : CoordinationOrganInput) :
    ((womenChildrenOrganCoordination.expected x).1 = .established ↔
      x.countyOrAboveWomenChildrenOrgan = .established ∧
      x.organizes = .established ∧ x.coordinates = .established ∧
      x.guides = .established ∧ x.supervises = .established) ∧
    ((womenChildrenOrganCoordination.expected x).1 = .negated ↔
      x.countyOrAboveWomenChildrenOrgan = .established ∧
      (x.organizes = .negated ∨ x.coordinates = .negated ∨
       x.guides = .negated ∨ x.supervises = .negated)) := by
  cases hc : x.countyOrAboveWomenChildrenOrgan
  · simp [womenChildrenOrganCoordination, checked, hc,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]
  · simp [womenChildrenOrganCoordination, checked, hc]
  · simp [womenChildrenOrganCoordination, checked, hc]

/-! ## 第 10 条：人民团体与社会组织协助义务 -/

/-- 第 10 条明列的人民团体、有关社会组织及其兜底类别。 -/
@[legal_model, legal_non_action] inductive MassOrganization where
  | youthLeague | womenFederation | tradeUnion | disabledFederation
  | careNextGenCommittee | youthFederation | studentFederation
  | youngPioneers | otherPeopleOrSocialOrg
  deriving DecidableEq, Repr

@[legal_model] def massOrganizations : LegalModel (List MassOrganization) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 10) "1"
       "共产主义青年团、妇女联合会、工会、残疾人联合会、关心下一代工作委员会、青年联合会、学生联合会、少年先锋队以及其他人民团体、有关社会组织，应当协助各级人民政府及其有关部门、人民检察院、人民法院做好未成年人保护工作，维护未成年人合法权益。"
     methods := [.literal]
     conclusion := "明列八类人民团体或组织及兜底的其他人民团体、有关社会组织均负有法定协助义务。"
     scopeNote := "兜底项须经核实属于人民团体或有关社会组织，不能扩张至一般营利主体。" },
   [.youthLeague, .womenFederation, .tradeUnion, .disabledFederation,
    .careNextGenCommittee, .youthFederation, .studentFederation,
    .youngPioneers, .otherPeopleOrSocialOrg]⟩

@[legal_model] def massOrganizationsMapping : LegalModel.EnumerationMapping massOrganizations where
  entries := [("共产主义青年团", [.youthLeague]),
              ("妇女联合会", [.womenFederation]),
              ("工会", [.tradeUnion]),
              ("残疾人联合会", [.disabledFederation]),
              ("关心下一代工作委员会", [.careNextGenCommittee]),
              ("青年联合会", [.youthFederation]),
              ("学生联合会", [.studentFederation]),
              ("少年先锋队", [.youngPioneers]),
              ("其他人民团体、有关社会组织", [.otherPeopleOrSocialOrg])]

/-- 第 10 条：所列人民团体及社会组织协助政府、检察院、法院并维护未成年人合法权益。 -/
@[legal_model] def peopleOrgsAssistanceDuty :
    LegalModel ((MassOrganization → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := massOrganizations.reading.source
     methods := [.literal]
     conclusion := "属于第 10 条任一明列或兜底组织类别的，即负有协助国家机关保护未成年人并维护其合法权益的义务。"
     scopeNote := "仅核验协助义务主体资格与履职要素，不赋予行政强制或司法裁决权。"
     externalFacts := ["组织归属类别、协助履职与权益维护事实。"] },
   fun orgMembership assistsAuthorities safeguardsRights =>
     checked (anyOf massOrganizations.expected orgMembership)
       (assistsAuthorities.and safeguardsRights)⟩

theorem art10_assistance_duty_iff (m : MassOrganization → FactStatus) (a s : FactStatus) :
    (peopleOrgsAssistanceDuty.expected m a s = .established ↔
      (anyOf massOrganizations.expected m = .established) ∧
      a = .established ∧ s = .established) ∧
    (peopleOrgsAssistanceDuty.expected m a s = .negated ↔
      (anyOf massOrganizations.expected m = .established) ∧
      (a = .negated ∨ s = .negated)) := by
  cases h : anyOf massOrganizations.expected m
  · simp [peopleOrgsAssistanceDuty, checked, h,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]
  · simp [peopleOrgsAssistanceDuty, checked, h]
  · simp [peopleOrgsAssistanceDuty, checked, h]

/-! ## 第 11 条：普遍检举权、特定主体在职强制报告义务与受理反馈 -/

/-- 第 11 条第 2 款强制报告义务的四类法定主体。 -/
@[legal_model, legal_non_action] inductive MandatoryReporter where
  | stateOrgan | residentsCommittee | villagersCommittee | closeContactUnitOrStaff
  deriving DecidableEq, Repr

@[legal_model] def mandatoryReporters : LegalModel (List MandatoryReporter) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 11) "2"
       "国家机关、居民委员会、村民委员会、密切接触未成年人的单位及其工作人员，在工作中发现未成年人身心健康受到侵害、疑似受到侵害或者面临其他危险情形的，应当立即向公安、民政、教育等有关部门报告。"
     methods := [.literal]
     conclusion := "强制报告主体限定为国家机关、居委会、村委会、密切接触未成年人的单位及其工作人员。"
     scopeNote := "密切接触未成年人的单位外延须结合第 130 条第 1 项认定。" },
   [.stateOrgan, .residentsCommittee, .villagersCommittee, .closeContactUnitOrStaff]⟩

@[legal_model] def mandatoryReportersMapping : LegalModel.EnumerationMapping mandatoryReporters where
  entries := [("国家机关", [.stateOrgan]),
              ("居民委员会", [.residentsCommittee]),
              ("村民委员会", [.villagersCommittee]),
              ("密切接触未成年人的单位及其工作人员", [.closeContactUnitOrStaff])]

/-- 第 11 条第 2 款中的居民委员会、村民委员会复用宪法第 111 条已登记的组织类别。 -/
@[legal_model, legal_organization_use] def mandatoryReportersOrgRefs :
    OrganizationReferences mandatoryReportersMapping :=
  ⟨fun
    | .residentsCommittee =>
      some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.residentCommitteeType)
    | .villagersCommittee =>
      some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.villageCommitteeType)
    | .stateOrgan | .closeContactUnitOrStaff => none⟩

/-- 第 11 条三款报告与受理框架的输入。 -/
@[legal_model] structure ReportingCase where
  discoveredAdverseOrInfringement : FactStatus
  reporterCategory : MandatoryReporter → FactStatus
  discoveredAtWork : FactStatus
  harmed : FactStatus
  suspectedHarm : FactStatus
  otherDanger : FactStatus
  authorityReceived : FactStatus

/-- 第 11 条：依次输出第 1 款普遍劝阻检举权、第 2 款强制立即报告义务与第 3 款有关部门受理反馈义务。 -/
@[legal_model] def reportingFramework :
    LegalModel (ReportingCase → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := mandatoryReporters.reading.source
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 11) "1"
         "任何组织或者个人发现不利于未成年人身心健康或者侵犯未成年人合法权益的情形，都有权劝阻、制止或者向公安、民政、教育等有关部门提出检举、控告。",
        .relatedProvision, "第 1 款赋予任何组织和个人普遍劝阻、制止与检举控告权。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 11) "3"
         "有关部门接到涉及未成年人的检举、控告或者报告，应当依法及时受理、处置，并以适当方式将处理结果告知相关单位和人员。",
        .relatedProvision, "第 3 款要求受理、处置并将结果告知相关单位和人员。"⟩]
     methods := [.literal, .systematic]
     conclusion := "普遍主体仅享有第 1 款权利；强制立即报告义务须同时满足特定主体身份、“在工作中发现”以及受侵害、疑似受侵害或面临其他危险之一；有关部门接报后即触发受理、处置与反馈义务。"
     scopeNote := "未履行第 2 款义务的法律责任另见第 117 条（须造成严重后果）。"
     externalFacts := ["发现情形、主体类别、是否系在工作中发现、是否受侵害或面临危险及部门接报事实。"] },
   fun c =>
     let universalRight := c.discoveredAdverseOrInfringement
     let isMandatorySubject := anyOf mandatoryReporters.expected c.reporterCategory
     let triggerHarm := c.harmed.or (c.suspectedHarm.or c.otherDanger)
     let mandatoryDuty := isMandatorySubject.and (c.discoveredAtWork.and triggerHarm)
     let authorityDuty := c.authorityReceived
     (universalRight, mandatoryDuty, authorityDuty)⟩

theorem art11_mandatory_report_iff (c : ReportingCase) :
    ((reportingFramework.expected c).2.1 = .established ↔
      anyOf mandatoryReporters.expected c.reporterCategory = .established ∧
      c.discoveredAtWork = .established ∧
      (c.harmed = .established ∨ c.suspectedHarm = .established ∨ c.otherDanger = .established)) ∧
    ((reportingFramework.expected c).2.1 = .negated ↔
      anyOf mandatoryReporters.expected c.reporterCategory = .negated ∨
      c.discoveredAtWork = .negated ∨
      (c.harmed = .negated ∧ c.suspectedHarm = .negated ∧ c.otherDanger = .negated)) := by
  simp [reportingFramework, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

/-- 第 11 条权利与义务的非对称性：非在职发现或普通公民虽有第 1 款检举权，但不触发第 2 款强制报告义务。 -/
theorem art11_right_vs_duty_asymmetry (cat : MandatoryReporter → FactStatus) (h s d r : FactStatus) :
    let c : ReportingCase := ⟨.established, cat, .negated, h, s, d, r⟩
    (reportingFramework.expected c).1 = .established ∧
    (reportingFramework.expected c).2.1 = .negated := by
  simp [reportingFramework, FactStatus.and]
  cases anyOf mandatoryReporters.expected cat <;> rfl

/-! ## 第 12–14 条：科研人才培养、统计调查与表彰奖励 -/

/-- 第 12 条：国家鼓励和支持科研、学科建设、专业设置与人才培养。 -/
@[legal_model] def researchAndTalentSupport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 12) "1"
       "国家鼓励和支持未成年人保护方面的科学研究，建设相关学科、设置相关专业，加强人才培养。"
     methods := [.literal]
     conclusion := "科研支持、学科建设、专业设置与人才培养构成国家学术与人才支撑四要件。"
     scopeNote := "属于促进与鼓励型条款，不创设个人可诉的具体给付请求权。"
     externalFacts := ["科研支持、学科专业建设及人才培养落实情况。"] },
   fun research discipline major talent =>
     research.and (discipline.and (major.and talent))⟩

theorem art12_research_support_iff (a b c d : FactStatus) :
    (researchAndTalentSupport.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established) ∧
    (researchAndTalentSupport.expected a b c d = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated) := by
  simp [researchAndTalentSupport, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 13 条：国家建立统计调查制度、开展健康与受教育等统计分析并发布有关信息。 -/
@[legal_model] def statisticalSurveyDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 13) "1"
       "国家建立健全未成年人统计调查制度，开展未成年人健康、受教育等状况的统计、调查和分析，发布未成年人保护的有关信息。"
     methods := [.literal]
     conclusion := "建立制度、开展统计调查分析与发布保护信息三环节并列。"
     scopeNote := "信息发布仍须遵循第 4 条第 3 项及第 103 条关于未成年人隐私保护的底线。"
     externalFacts := ["统计调查制度建立、分析开展与信息发布情况。"] },
   fun systemEstablished surveyAnalyzed infoPublished =>
     systemEstablished.and (surveyAnalyzed.and infoPublished)⟩

theorem art13_statistics_duty_iff (s a p : FactStatus) :
    (statisticalSurveyDuty.expected s a p = .established ↔
      s = .established ∧ a = .established ∧ p = .established) ∧
    (statisticalSurveyDuty.expected s a p = .negated ↔
      s = .negated ∨ a = .negated ∨ p = .negated) := by
  simp [statisticalSurveyDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 14 条：对保护未成年人有显著成绩的组织和个人给予表彰和奖励。 -/
@[legal_model] def commendationAndReward :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 14) "1"
       "国家对保护未成年人有显著成绩的组织和个人给予表彰和奖励。"
     methods := [.literal]
     conclusion := "组织或个人在未成年人保护工作中取得经核定的显著成绩，即符合表彰与奖励条件。"
     scopeNote := "“显著成绩”的评审标准由具体表彰办法确定，未核定时保持未决。"
     externalFacts := ["主体属于组织或个人、是否取得保护未成年人显著成绩。"] },
   fun validSubject outstandingAchievement =>
     checked validSubject outstandingAchievement⟩

theorem art14_commendation_iff (s a : FactStatus) :
    (commendationAndReward.expected s a = .established ↔
      s = .established ∧ a = .established) ∧
    (commendationAndReward.expected s a = .negated ↔
      s = .established ∧ a = .negated) := by
  cases s <;> cases a <;> decide

/-! ## 第 130 条：三项核心用语的法定定义 -/

/-- 第 130 条第 2 项明列的四类“学校”。 -/
@[legal_model, legal_non_action] inductive SchoolCategory where
  | ordinaryPrimarySecondary
  | specialEducation
  | secondaryVocational
  | specialized
  deriving DecidableEq, Repr

@[legal_model] def schoolCategories : LegalModel (List SchoolCategory) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 130) "1.2"
       "（二）学校，是指普通中小学、特殊教育学校、中等职业学校、专门学校。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 130) "1"
         "本法中下列用语的含义：", .relatedProvision, "第 130 条统领句。"⟩]
     methods := [.literal]
     conclusion := "本法所称“学校”严格限定为普通中小学、特殊教育学校、中等职业学校、专门学校四类，不含幼儿园与高等学校。"
     scopeNote := "幼儿园在第三章条文中均另行与学校并列出现，不得混入本项定义。" },
   [.ordinaryPrimarySecondary, .specialEducation, .secondaryVocational, .specialized]⟩

@[legal_model] def schoolCategoriesMapping : LegalModel.EnumerationMapping schoolCategories where
  entries := [("普通中小学", [.ordinaryPrimarySecondary]),
              ("特殊教育学校", [.specialEducation]),
              ("中等职业学校", [.secondaryVocational]),
              ("专门学校", [.specialized])]

/-- 第 130 条第 1 项“密切接触未成年人的单位”八类构成事实。 -/
@[legal_model] structure CloseContactUnitInput where
  educationInstitution : FactStatus
  offCampusTraining : FactStatus
  rescueOrWelfareInstitution : FactStatus
  infantCareOrEarlyEd : FactStatus
  offCampusDaycare : FactStatus
  domesticService : FactStatus
  minorMedicalInstitution : FactStatus
  otherDutyBearingOrg : FactStatus

/-- 第 130 条第 3 项“学生欺凌”法定构成要件。 -/
@[legal_model] structure StudentBullyingInput where
  betweenStudents : FactStatus
  intentionalOrMalicious : FactStatus
  physicalVerbalOrOnlineMeans : FactStatus
  bullyingOrInsultConduct : FactStatus
  physicalPropertyOrMentalHarm : FactStatus

/-- 第 130 条第 1 项：密切接触未成年人的单位认定（八项择一）。 -/
@[legal_model] def isCloseContactUnit : LegalModel (CloseContactUnitInput → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 130) "1.1"
       "（一）密切接触未成年人的单位，是指学校、幼儿园等教育机构；校外培训机构；未成年人救助保护机构、儿童福利机构等未成年人安置、救助机构；婴幼儿照护服务机构、早期教育服务机构；校外托管、临时看护机构；家政服务机构；为未成年人提供医疗服务的医疗机构；其他对未成年人负有教育、培训、监护、救助、看护、医疗等职责的企业事业单位、社会组织等。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 130) "1"
         "本法中下列用语的含义：", .relatedProvision, "第 130 条统领句。"⟩]
     methods := [.literal]
     conclusion := "具备明列七类机构之一或其他负有教育、培训、监护、救助、看护、医疗等职责的企业事业单位、社会组织，即构成密切接触未成年人的单位。"
     scopeNote := "同时服务于第 11 条第 2 款强制报告、第 62 条入职查询与第 126 条罚则。"
     externalFacts := ["单位实际业务属性与对未成年人的法定或约定职责。"] },
   fun u =>
     u.educationInstitution.or
       (u.offCampusTraining.or
         (u.rescueOrWelfareInstitution.or
           (u.infantCareOrEarlyEd.or
             (u.offCampusDaycare.or
               (u.domesticService.or
                 (u.minorMedicalInstitution.or u.otherDutyBearingOrg))))))⟩

/-- 第 130 条第 2 项：判断给定机构是否属于本法定义的“学校”。 -/
@[legal_model] def isStatutorySchool : LegalModel ((SchoolCategory → FactStatus) → FactStatus) :=
  ⟨{ source := schoolCategories.reading.source
     supporting := schoolCategories.reading.supporting
     methods := [.literal]
     conclusion := "属于四类明列学校之一者，适用本法中以“学校”为义务主体的条款。"
     scopeNote := "幼儿园、托育机构与高校不属于本项所称学校。"
     externalFacts := ["教育机构的办学类型与审批类别。"] },
   fun cat => anyOf schoolCategories.expected cat⟩

/-- 第 130 条第 3 项：学生欺凌的五要件合取认定。 -/
@[legal_model] def isStudentBullying : LegalModel (StudentBullyingInput → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 130) "1.3"
       "（三）学生欺凌，是指发生在学生之间，一方蓄意或者恶意通过肢体、语言及网络等手段实施欺压、侮辱，造成另一方人身伤害、财产损失或者精神损害的行为。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 130) "1"
         "本法中下列用语的含义：", .relatedProvision, "第 130 条统领句。"⟩]
     methods := [.literal]
     conclusion := "须同时满足主体为学生之间、主观蓄意或恶意、肢体语言网络等手段、实施欺压侮辱以及造成人身财产或精神损害五项要件。"
     scopeNote := "教职员工侵害学生适用第 27 条或第 40 条，不属于学生之间发生的学生欺凌。"
     externalFacts := ["当事方学生身份、主观状态、行为手段、欺压侮辱行为及损害结果。"] },
   fun b =>
     b.betweenStudents.and
       (b.intentionalOrMalicious.and
         (b.physicalVerbalOrOnlineMeans.and
           (b.bullyingOrInsultConduct.and b.physicalPropertyOrMentalHarm)))⟩

theorem art130_close_contact_unit_iff (u : CloseContactUnitInput) :
    (isCloseContactUnit.expected u = .established ↔
      u.educationInstitution = .established ∨ u.offCampusTraining = .established ∨
      u.rescueOrWelfareInstitution = .established ∨ u.infantCareOrEarlyEd = .established ∨
      u.offCampusDaycare = .established ∨ u.domesticService = .established ∨
      u.minorMedicalInstitution = .established ∨ u.otherDutyBearingOrg = .established) ∧
    (isCloseContactUnit.expected u = .negated ↔
      u.educationInstitution = .negated ∧ u.offCampusTraining = .negated ∧
      u.rescueOrWelfareInstitution = .negated ∧ u.infantCareOrEarlyEd = .negated ∧
      u.offCampusDaycare = .negated ∧ u.domesticService = .negated ∧
      u.minorMedicalInstitution = .negated ∧ u.otherDutyBearingOrg = .negated) := by
  simp [isCloseContactUnit, factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

theorem art130_school_definition_iff (cat : SchoolCategory → FactStatus) :
    (isStatutorySchool.expected cat = .established ↔
      cat .ordinaryPrimarySecondary = .established ∨ cat .specialEducation = .established ∨
      cat .secondaryVocational = .established ∨ cat .specialized = .established) ∧
    (isStatutorySchool.expected cat = .negated ↔
      cat .ordinaryPrimarySecondary = .negated ∧ cat .specialEducation = .negated ∧
      cat .secondaryVocational = .negated ∧ cat .specialized = .negated) := by
  simp [isStatutorySchool, schoolCategories, anyOf,
    factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

theorem art130_bullying_elements_iff (b : StudentBullyingInput) :
    (isStudentBullying.expected b = .established ↔
      b.betweenStudents = .established ∧ b.intentionalOrMalicious = .established ∧
      b.physicalVerbalOrOnlineMeans = .established ∧ b.bullyingOrInsultConduct = .established ∧
      b.physicalPropertyOrMentalHarm = .established) ∧
    (isStudentBullying.expected b = .negated ↔
      b.betweenStudents = .negated ∨ b.intentionalOrMalicious = .negated ∨
      b.physicalVerbalOrOnlineMeans = .negated ∨ b.bullyingOrInsultConduct = .negated ∨
      b.physicalPropertyOrMentalHarm = .negated) := by
  simp [isStudentBullying, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-! ## 第 131 条：中国境内外国与无国籍未成年人保护 -/

/-- 第 131 条：中国境内未满十八周岁的外国人、无国籍人依照本法有关规定予以保护。 -/
@[legal_model] def foreignAndStatelessMinors :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 131) "1"
       "对中国境内未满十八周岁的外国人、无国籍人，依照本法有关规定予以保护。"
     supporting := [
       ⟨isCitizenMinor.reading.source, .relatedProvision, "第 2 条界定中国公民未成年人，本条扩展至境内外国人与无国籍人。"⟩]
     methods := [.literal, .systematic]
     conclusion := "外国人或无国籍人须同时满足未满 18 周岁且身处中国境内，方受本法有关规定保护。"
     scopeNote := "仅判断适用保护范围，不涉及具体出入境或涉外民事法律适用法冲突规范。"
     externalFacts := ["周岁、外国人或无国籍人身份、是否位于中国境内。"] },
   fun age foreignOrStateless inPrcTerritory =>
     match age with
     | none => .undetermined
     | some n =>
       foreignOrStateless.and
         (inPrcTerritory.and (FactStatus.ofBool (decide (n < 18))))⟩

theorem art131_territorial_protection_iff (n : Nat) (f t : FactStatus) :
    (foreignAndStatelessMinors.expected (some n) f t = .established ↔
      f = .established ∧ t = .established ∧ n < 18) ∧
    (foreignAndStatelessMinors.expected (some n) f t = .negated ↔
      f = .negated ∨ t = .negated ∨ 18 ≤ n) := by
  by_cases h : n < 18
  · have hge : ¬ 18 ≤ n := Nat.not_le.mpr h
    simp [foreignAndStatelessMinors, h, hge,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, FactStatus.ofBool]
  · have hge : 18 ≤ n := Nat.le_of_not_lt h
    simp [foreignAndStatelessMinors, h, hge,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, FactStatus.ofBool]

/-- 第 2 条与第 131 条的属人/属地保护边界对照：境外 17 岁外国人不落入两款直接范围，境内 17 岁外国人落入第 131 条。 -/
theorem art2_art131_coverage_partition :
    isCitizenMinor.expected (some 17) .negated = .negated ∧
    foreignAndStatelessMinors.expected (some 17) .established .negated = .negated ∧
    foreignAndStatelessMinors.expected (some 17) .established .established = .established ∧
    foreignAndStatelessMinors.expected (some 18) .established .established = .negated := by
  decide

/-! ## 第 132 条：2020 年修订文本施行日期（与 2024 年修正版别对照） -/

/-- 第 132 条：核验给定公历日期是否已达条文原文所载施行日（2021 年 6 月 1 日）。 -/
@[legal_model] def revisedTextCommencedOn : LegalModel (Ymd → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 132) "1"
       "本法自2021年6月1日起施行。"
     methods := [.literal, .historical]
     conclusion := "有效公历日期不早于 2021-06-01 时，达到第 132 条原文所载 2020 年修订文本施行日；无效日期保持未决。"
     scopeNote := "2024 年 4 月 26 日第二次修正决定仅修改第 9 条并自公布日起施行，第 132 条正文仍保留 2021-06-01 原施行日，不自动代表全部条款自 2024-04-26 起溯及或重计。"
     assumptions := ["采用公历 Ymd 精确日历比较，拒绝无效日期。"]
     externalFacts := ["待核事件的准确公历日期。"] },
   fun d =>
     if !d.valid then .undetermined
     else FactStatus.ofBool (Ymd.le ⟨2021, 6, 1⟩ d)⟩

theorem art132_temporal_boundary :
    revisedTextCommencedOn.expected ⟨2021, 5, 31⟩ = .negated ∧
    revisedTextCommencedOn.expected ⟨2021, 6, 1⟩ = .established ∧
    revisedTextCommencedOn.expected ⟨2024, 4, 26⟩ = .established ∧
    revisedTextCommencedOn.expected ⟨2021, 2, 29⟩ = .undetermined := by
  decide

end CnLaw.Semantics.Social.MinorsProtectionLaw.GeneralProvisions
