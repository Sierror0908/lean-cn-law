import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.PrisonLaw.GeneralAndGovernance
import CnLaw.Semantics.Administrative.PrisonLaw.PoliceAndRights

/-!
# 《中华人民共和国监狱法》教育改造、未成年犯特别规定、法律责任与附则（第92–110、112–121条）

2026 年 4 月 30 日十四届全国人大常委会第二十二次会议修订，自 2026 年 11 月 1 日起施行
（全国目录 `cn_04_022`，官方文本锚点 `lexifina/china-law@8cfb75cfc5/法律/监狱法`）。

## 已建模条款与阅读导航
1. **第92–105条（第五章 · 对罪犯的教育改造与劳动保障）**：
   - 第92–96条：教育改造科学化专业化社会化、因人施教分类教育与定期评估调整、行为规范教育、思想教育、心理健康与危机干预矫治；
   - 第97–101条：扫盲/义务/职业/继续教育及学业与技能证书、教育设施与文体活动、社会各界协同帮教与专业人员参与、法治宣传与高校科研支持；
   - 第102–105条：按劳动能力与健康确定劳动任务、工时与法定节假日/休息日补休保障、劳动报酬与劳动保护、劳动致伤致残死亡处理及三部门联合制定办法。
2. **第106–110、112–116条（第六章 · 对未成年犯的特别规定，第111条由 `Prison.Leave` 覆盖）**：
   - 第106–107条：未成年犯管教所执行刑罚及“年满十八周岁时剩余刑期不超过二年仍可留所执行”的精确公历年规则（`TimePeriod.Ymd.addYearsClamped?`，零 730 天硬编码近似）；
   - 第108–110、112–114条：权益保障、专业警力配备、教育感化挽救方针、心理矫治机构与定期辅导、义务教育与刑满学籍衔接、监护人及共青团/妇联/工会等联动；
   - 第115–116条：未成年犯犯罪记录封存及严格限定司法办案/国家规定查询例外、本章未规定适用本法一般规定的衔接规则。
3. **第117–121条（第七章法律责任与第八章附则）**：
   - 第117条：直接衔接 `PoliceAndRights.art23ViolationModel` 刻画警察处分与刑责、其他国家机关工作人员追责及第3款四因素综合考量；
   - 第118条：七项单位/个人扰乱监管秩序违法行为（其中第（六）项直接衔接 `GeneralAndGovernance.art17ProhibitionModel`），区分公安机关治安管理处罚与刑事责任双轨；
   - 第119条：外国籍罪犯权益保障、探视与依《国际刑事司法协助法》移管；
   - 第120条：“以上、以下、以内，包括本数”全法法定边界解释准则；
   - 第121条：2026年11月1日精确公历施行日期边界。

## 共用计算口径与模型边界
- 全部事实前提采用三态 `FactStatus`，未知事实或无效公历日期严格失败关闭为 `.undetermined`。
- 全部规则均提供覆盖全输入与全输出字段的全称成立与否定双向充要定理。
-/

namespace CnLaw.Semantics.Administrative.PrisonLaw.EducationJuvenileAndLiability

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.TimePeriod
open CnLaw.Semantics.Administrative.PrisonLaw.GeneralAndGovernance
open CnLaw.Semantics.Administrative.PrisonLaw.PoliceAndRights

@[legal_auxiliary "三态析取肯定充要引理"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定肯定充要引理"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三态合取否定充要引理"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定之否定充要引理"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三态布尔转换肯定充要引理"]
private theorem ofBool_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三态布尔转换否定充要引理"]
private theorem ofBool_negated_iff (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide


/-! ## 第92–96条：教育改造宗旨、分类方案评估、行为规范、思想与心理教育 -/

/-- 第92条核查输入。 -/
@[legal_model] structure Art92EducationGoalFacts where
  innovatesAndModernizesMethods : FactStatus
  fostersHealthyPersonalityAndLawAbiding : FactStatus
  buildsReintegrationCapability : FactStatus
  deriving DecidableEq, Repr

/-- 第92条：推进教育改造科学化、专业化、社会化并培养守法意识与重新融入社会能力。 -/
@[legal_model] def art92EducationGoalModel : LegalModel (Art92EducationGoalFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 92) "1" "监狱应当创新教育改造方式方法，不断推进教育改造工作科学化、专业化、社会化。").literalModel
    "教育改造须推进科学化专业化社会化，并服务于重塑健康人格、培养守法意识与重新融入社会能力。"
    "两款要求共同构成教育改造总目标。"
    (fun f => FactStatus.all
      [f.innovatesAndModernizesMethods, f.fostersHealthyPersonalityAndLawAbiding, f.buildsReintegrationCapability])
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 92) "2"
      "监狱应当通过教育改造罪犯，帮助罪犯重塑健康人格，自立自强，改过自新，培养罪犯守法意识和重新融入社会的能力。")
      "第92条第2款规定教育改造宗旨目标。"])

theorem art92_education_goal_iff (f : Art92EducationGoalFacts) :
    (art92EducationGoalModel.expected f = .established ↔
      f.innovatesAndModernizesMethods = .established ∧
      f.fostersHealthyPersonalityAndLawAbiding = .established ∧
      f.buildsReintegrationCapability = .established) ∧
    (art92EducationGoalModel.expected f = .negated ↔
      f.innovatesAndModernizesMethods = .negated ∨
      f.fostersHealthyPersonalityAndLawAbiding = .negated ∨
      f.buildsReintegrationCapability = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art92EducationGoalModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第93条核查输入。 -/
@[legal_model] structure Art93ReformPlanFacts where
  individualizedClassifiedPersuasive : FactStatus
  combinesCollectiveIndividualAndInPrisonSocial : FactStatus
  targetedPlanFormulated : FactStatus
  periodicallyEvaluatedAndAdjusted : FactStatus
  deriving DecidableEq, Repr

/-- 第93条双输出：`(第1款原则方法合规, 第2款针对性改造方案与定期评估调整合规)`。 -/
@[legal_model] structure Art93ReformPlanResult where
  principlesAndMethodsCompliant : FactStatus
  planAndEvaluationCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第93条：因人施教分类教育以理服人、两结合方法及针对性改造方案与定期评估调整。 -/
@[legal_model] def art93ReformPlanModel : LegalModel (Art93ReformPlanFacts → Art93ReformPlanResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 93) "1"
    "教育改造罪犯，实行因人施教、分类教育、以理服人的原则，采取集体教育与个别教育相结合、狱内教育与社会教育相结合的方法。").literalModel
    "教育改造须贯彻因人施教分类教育以理服人原则与两结合方法，并按个体情况制定针对性改造方案、定期评估并动态调整。"
    "两款要求独立核验。"
    (fun f =>
      { principlesAndMethodsCompliant := f.individualizedClassifiedPersuasive.and
          f.combinesCollectiveIndividualAndInPrisonSocial
        planAndEvaluationCompliant := f.targetedPlanFormulated.and f.periodicallyEvaluatedAndAdjusted })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 93) "2"
      "监狱应当根据罪犯的犯罪类型、犯罪原因、刑罚种类、刑期和人身危险程度，结合其年龄、健康状况、心理特点、悔罪表现等情况，制定有针对性的改造方案，并定期对改造效果开展评估，根据评估的情况和改造需要作出相应调整。")
      "第93条第2款规定制定针对性改造方案、定期评估与调整。"])

theorem art93_reform_plan_iff (f : Art93ReformPlanFacts) :
    ((art93ReformPlanModel.expected f).principlesAndMethodsCompliant = .established ↔
      f.individualizedClassifiedPersuasive = .established ∧
      f.combinesCollectiveIndividualAndInPrisonSocial = .established) ∧
    ((art93ReformPlanModel.expected f).principlesAndMethodsCompliant = .negated ↔
      f.individualizedClassifiedPersuasive = .negated ∨
      f.combinesCollectiveIndividualAndInPrisonSocial = .negated) ∧
    ((art93ReformPlanModel.expected f).planAndEvaluationCompliant = .established ↔
      f.targetedPlanFormulated = .established ∧ f.periodicallyEvaluatedAndAdjusted = .established) ∧
    ((art93ReformPlanModel.expected f).planAndEvaluationCompliant = .negated ↔
      f.targetedPlanFormulated = .negated ∨ f.periodicallyEvaluatedAndAdjusted = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art93ReformPlanModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第94条核查输入。 -/
@[legal_model] structure Art94BehaviorEdFacts where
  behaviorNormEducationConducted : FactStatus
  supervisesDailyRulesAndGoodHabits : FactStatus
  deriving DecidableEq, Repr

/-- 第94条：对罪犯进行行为规范教育，督促遵守日常管理制度养成良好习惯。 -/
@[legal_model] def art94BehaviorEdModel : LegalModel (Art94BehaviorEdFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 94) "1" "监狱应当对罪犯进行行为规范教育，督促其遵守日常管理制度，养成良好的行为习惯。").literalModel
    "监狱须开展行为规范教育并督促遵守日常管理制度、养成良好行为习惯。"
    "日常教育基本义务。"
    (fun f => f.behaviorNormEducationConducted.and f.supervisesDailyRulesAndGoodHabits)

theorem art94_behavior_ed_iff (f : Art94BehaviorEdFacts) :
    (art94BehaviorEdModel.expected f = .established ↔
      f.behaviorNormEducationConducted = .established ∧ f.supervisesDailyRulesAndGoodHabits = .established) ∧
    (art94BehaviorEdModel.expected f = .negated ↔
      f.behaviorNormEducationConducted = .negated ∨ f.supervisesDailyRulesAndGoodHabits = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art94BehaviorEdModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第95条核查输入。 -/
@[legal_model] structure Art95IdeologicalEdFacts where
  lawMoralityPolicyFutureEdConducted : FactStatus
  patriotismCollectivismTraditionalCultureEdConducted : FactStatus
  guidesCoreValuesAndRemorse : FactStatus
  deriving DecidableEq, Repr

/-- 第95条：开展法治道德形势政策前途思想教育及爱国主义、集体主义、中华优秀传统文化教育。 -/
@[legal_model] def art95IdeologicalEdModel : LegalModel (Art95IdeologicalEdFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 95) "1"
    "监狱应当对罪犯进行法治、道德、形势、政策、前途等内容的思想教育，进行爱国主义、集体主义教育和中华优秀传统文化教育，引导罪犯树立社会主义核心价值观，增强法治意识、纪律意识、道德意识，认罪服法，自觉接受改造。").literalModel
    "思想教育须覆盖法治道德形势政策前途、爱国主义集体主义与中华优秀传统文化并引导树立社会主义核心价值观、认罪服法。"
    "思想教育法定内容核查。"
    (fun f => FactStatus.all
      [f.lawMoralityPolicyFutureEdConducted,
       f.patriotismCollectivismTraditionalCultureEdConducted,
       f.guidesCoreValuesAndRemorse])

theorem art95_ideological_ed_iff (f : Art95IdeologicalEdFacts) :
    (art95IdeologicalEdModel.expected f = .established ↔
      f.lawMoralityPolicyFutureEdConducted = .established ∧
      f.patriotismCollectivismTraditionalCultureEdConducted = .established ∧
      f.guidesCoreValuesAndRemorse = .established) ∧
    (art95IdeologicalEdModel.expected f = .negated ↔
      f.lawMoralityPolicyFutureEdConducted = .negated ∨
      f.patriotismCollectivismTraditionalCultureEdConducted = .negated ∨
      f.guidesCoreValuesAndRemorse = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art95IdeologicalEdModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第96条核查输入。 -/
@[legal_model] structure Art96MentalHealthFacts where
  mentalHealthEducationConducted : FactStatus
  needsCounselingInterventionOrCorrection : FactStatus
  interventionServicesProvided : FactStatus
  deriving DecidableEq, Repr

/-- 第96条双输出：`(普及性心理健康教育合规, 按需开展心理咨询危机干预矫治合规)`。 -/
@[legal_model] structure Art96MentalHealthResult where
  generalMentalHealthEdCompliant : FactStatus
  targetedInterventionCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第96条：普及心理健康教育，并根据需要进行心理咨询、危机干预和心理矫治。 -/
@[legal_model] def art96MentalHealthModel :
    LegalModel (Art96MentalHealthFacts → Art96MentalHealthResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 96) "1" "监狱应当对罪犯开展心理健康教育，根据需要进行心理咨询、危机干预和心理矫治。").literalModel
    "心理健康教育为普遍义务；存在心理咨询、危机干预或心理矫治需要时另须提供相应服务。"
    "两层义务独立核查。"
    (fun f =>
      { generalMentalHealthEdCompliant := f.mentalHealthEducationConducted
        targetedInterventionCompliant := f.needsCounselingInterventionOrCorrection.not.or f.interventionServicesProvided })

theorem art96_mental_health_iff (f : Art96MentalHealthFacts) :
    ((art96MentalHealthModel.expected f).generalMentalHealthEdCompliant = .established ↔
      f.mentalHealthEducationConducted = .established) ∧
    ((art96MentalHealthModel.expected f).generalMentalHealthEdCompliant = .negated ↔
      f.mentalHealthEducationConducted = .negated) ∧
    ((art96MentalHealthModel.expected f).targetedInterventionCompliant = .established ↔
      f.needsCounselingInterventionOrCorrection = .negated ∨ f.interventionServicesProvided = .established) ∧
    ((art96MentalHealthModel.expected f).targetedInterventionCompliant = .negated ↔
      f.needsCounselingInterventionOrCorrection = .established ∧ f.interventionServicesProvided = .negated) := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-! ## 第97–101条：文化与职业教育颁证、设施配备、社会帮教与法治科研支持 -/

/-- 第97条核查输入。 -/
@[legal_model] structure Art97CulturalEdFacts where
  literacyOrCompulsoryReqMet : FactStatus
  vocationalOrContinuingExamPassed : FactStatus
  literacyAndCompulsoryInLocalPlan : FactStatus
  deriving DecidableEq, Repr

/-- 第97条三输出：`(学校应当颁发学业证书, 有关部门单位颁发职业/继续教育证书, 纳入当地教育规划)`。 -/
@[legal_model] structure Art97CulturalEdResult where
  schoolAcademicCertEligible : FactStatus
  vocationalOrContinuingCertEligible : FactStatus
  includedInLocalEducationPlan : FactStatus
  deriving DecidableEq, Repr

/-- 第97条：扫盲与义务教育达标由学校颁证并列入所在地区教育规划；职业教育与学历继续教育考试合格由有关部门单位颁证。 -/
@[legal_model] def art97CulturalEdModel : LegalModel (Art97CulturalEdFacts → Art97CulturalEdResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 97) "1"
    "监狱应当根据不同情况，对罪犯进行扫盲教育、义务教育，对达到学业要求的，由学校颁发相应的学业证书。鼓励罪犯参加职业教育和学历继续教育，经考试合格的，由有关部门、单位颁发相应证书。").literalModel
    "扫盲、义务教育达标由学校颁发相应学业证书并列入所在地区教育规划；职业教育与学历继续教育考试合格由有关部门、单位颁发相应证书。"
    "两类证书颁发主体与第2款地方规划要求分别记账。"
    (fun f =>
      { schoolAcademicCertEligible := f.literacyOrCompulsoryReqMet
        vocationalOrContinuingCertEligible := f.vocationalOrContinuingExamPassed
        includedInLocalEducationPlan := f.literacyAndCompulsoryInLocalPlan })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 97) "2" "罪犯的扫盲教育、义务教育应当列入所在地区教育规划。")
      "第97条第2款规定扫盲和义务教育列入所在地区教育规划。"])

theorem art97_cultural_ed_iff (f : Art97CulturalEdFacts) :
    ((art97CulturalEdModel.expected f).schoolAcademicCertEligible = .established ↔
      f.literacyOrCompulsoryReqMet = .established) ∧
    ((art97CulturalEdModel.expected f).schoolAcademicCertEligible = .negated ↔
      f.literacyOrCompulsoryReqMet = .negated) ∧
    ((art97CulturalEdModel.expected f).vocationalOrContinuingCertEligible = .established ↔
      f.vocationalOrContinuingExamPassed = .established) ∧
    ((art97CulturalEdModel.expected f).vocationalOrContinuingCertEligible = .negated ↔
      f.vocationalOrContinuingExamPassed = .negated) ∧
    ((art97CulturalEdModel.expected f).includedInLocalEducationPlan = .established ↔
      f.literacyAndCompulsoryInLocalPlan = .established) ∧
    ((art97CulturalEdModel.expected f).includedInLocalEducationPlan = .negated ↔
      f.literacyAndCompulsoryInLocalPlan = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art97CulturalEdModel, LawSource.SourceText.literalModel, LegalModel.literal]

/-- 第98条核查输入。 -/
@[legal_model] structure Art98VocationalTrainingFacts where
  trainingOrganizedForEmployment : FactStatus
  passedSkillAssessment : FactStatus
  includedInLocalPlan : FactStatus
  deriving DecidableEq, Repr

/-- 第98条双输出：`(考核合格颁发职业技能证书, 职业技能培训列入当地规划)`。 -/
@[legal_model] structure Art98VocationalTrainingResult where
  skillCertificateEligible : FactStatus
  includedInLocalPlan : FactStatus
  deriving DecidableEq, Repr

/-- 第98条：组织职业技能培训、考核合格颁证并列入当地规划。 -/
@[legal_model] def art98VocationalTrainingModel :
    LegalModel (Art98VocationalTrainingFacts → Art98VocationalTrainingResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 98) "1"
    "监狱根据经济社会发展和罪犯释放后就业的需要，组织罪犯参加职业技能培训，经考核合格的，由有关部门、单位颁发相应证书。").literalModel
    "组织职业技能培训且经考核合格的颁发相应证书；罪犯职业技能培训应当列入当地规划。"
    "两款结果独立输出。"
    (fun f =>
      { skillCertificateEligible := f.trainingOrganizedForEmployment.and f.passedSkillAssessment
        includedInLocalPlan := f.includedInLocalPlan })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 98) "2" "罪犯的职业技能培训应当列入当地规划。")
      "第98条第2款规定职业技能培训列入当地规划。"])

theorem art98_vocational_training_iff (f : Art98VocationalTrainingFacts) :
    ((art98VocationalTrainingModel.expected f).skillCertificateEligible = .established ↔
      f.trainingOrganizedForEmployment = .established ∧ f.passedSkillAssessment = .established) ∧
    ((art98VocationalTrainingModel.expected f).skillCertificateEligible = .negated ↔
      f.trainingOrganizedForEmployment = .negated ∨ f.passedSkillAssessment = .negated) ∧
    ((art98VocationalTrainingModel.expected f).includedInLocalPlan = .established ↔
      f.includedInLocalPlan = .established) ∧
    ((art98VocationalTrainingModel.expected f).includedInLocalPlan = .negated ↔
      f.includedInLocalPlan = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art98VocationalTrainingModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第99条核查输入。 -/
@[legal_model] structure Art99EdFacilitiesFacts where
  classroomsReadingRoomsMediaEquipped : FactStatus
  sportsAndCulturalFacilitiesAndActivitiesProvided : FactStatus
  deriving DecidableEq, Repr

/-- 第99条双输出：`(第1款教学图书视听设施合规, 第2款文体设施与活动组织合规)`。 -/
@[legal_model] structure Art99EdFacilitiesResult where
  educationalFacilitiesCompliant : FactStatus
  sportsAndCulturalCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第99条：设立教室图书阅览室配备报刊视听设备，配备文体设施组织适当文体活动。 -/
@[legal_model] def art99EdFacilitiesModel : LegalModel (Art99EdFacilitiesFacts → Art99EdFacilitiesResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 99) "1"
    "监狱应当设立教室、图书阅览室等必要的教育设施和活动场所，配备必要的书籍、报刊杂志、广播电视接收设备。").literalModel
    "监狱须配备教学图书与广播电视设施，并配备文体设施组织适当体育和文化娱乐活动。"
    "两款设施与活动义务分别核验。"
    (fun f =>
      { educationalFacilitiesCompliant := f.classroomsReadingRoomsMediaEquipped
        sportsAndCulturalCompliant := f.sportsAndCulturalFacilitiesAndActivitiesProvided })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 99) "2"
      "监狱应当配备必要的体育、文化娱乐设施，组织罪犯开展适当的体育活动和文化娱乐活动。")
      "第99条第2款规定文体设施与文体活动。"])

theorem art99_ed_facilities_iff (f : Art99EdFacilitiesFacts) :
    ((art99EdFacilitiesModel.expected f).educationalFacilitiesCompliant = .established ↔
      f.classroomsReadingRoomsMediaEquipped = .established) ∧
    ((art99EdFacilitiesModel.expected f).educationalFacilitiesCompliant = .negated ↔
      f.classroomsReadingRoomsMediaEquipped = .negated) ∧
    ((art99EdFacilitiesModel.expected f).sportsAndCulturalCompliant = .established ↔
      f.sportsAndCulturalFacilitiesAndActivitiesProvided = .established) ∧
    ((art99EdFacilitiesModel.expected f).sportsAndCulturalCompliant = .negated ↔
      f.sportsAndCulturalFacilitiesAndActivitiesProvided = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art99EdFacilitiesModel, LawSource.SourceText.literalModel, LegalModel.literal]

/-- 第100条核查输入。 -/
@[legal_model] structure Art100SocialCoopEdFacts where
  prisonCoordinatesExternalEntities : FactStatus
  entitiesOrRelativesAssist : FactStatus
  socialWorkersOrVolunteersSupported : FactStatus
  professionalsOrganizedByNeed : FactStatus
  deriving DecidableEq, Repr

/-- 第100条双输出：`(社会协同帮教落实, 政策支持与专业力量组织到位)`。 -/
@[legal_model] structure Art100SocialCoopEdResult where
  externalAssistanceActive : FactStatus
  policyAndProfessionalSupportActive : FactStatus
  deriving DecidableEq, Repr

/-- 第100条：社会各方及罪犯亲属协助教育改造，国家鼓励支持社工志愿者并可组织专业人员参与。 -/
@[legal_model] def art100SocialCoopEdModel :
    LegalModel (Art100SocialCoopEdFacts → Art100SocialCoopEdResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 100) "1"
    "监狱应当加强同有关国家机关、社会团体、部队、企业事业单位和社会各界人士的联系和合作，为教育改造罪犯、促进刑满释放人员重新融入社会创造条件和提供帮助。").literalModel
    "监狱与社会各方及罪犯亲属协同开展教育改造，国家对社工和志愿者社会帮教依法给予政策支持，监狱可按需组织法律教育心理社工等专业人员参与。"
    "四款要求归并为外部协同与专业/政策支持两项输出。"
    (fun f =>
      { externalAssistanceActive := f.prisonCoordinatesExternalEntities.and f.entitiesOrRelativesAssist
        policyAndProfessionalSupportActive := f.socialWorkersOrVolunteersSupported.and f.professionalsOrganizedByNeed })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 100) "2"
         "有关国家机关、社会团体、部队、企业事业单位和社会各界人士以及罪犯亲属，应当协助监狱做好罪犯的教育改造工作。")
         "第100条第2款规定社会各方及亲属协助义务。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 100) "3"
         "国家鼓励和支持社会工作者、志愿者等社会力量参与对罪犯的社会帮教，并依法给予政策支持。")
         "第100条第3款规定社工与志愿者社会帮教政策支持。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 100) "4"
         "监狱可以根据教育改造罪犯的需要，组织具有法律、教育、心理、社会工作等专业知识或者实践经验的人员开展教育改造相关工作。")
         "第100条第4款规定组织专业人员参与教育改造。"])

theorem art100_social_coop_ed_iff (f : Art100SocialCoopEdFacts) :
    ((art100SocialCoopEdModel.expected f).externalAssistanceActive = .established ↔
      f.prisonCoordinatesExternalEntities = .established ∧ f.entitiesOrRelativesAssist = .established) ∧
    ((art100SocialCoopEdModel.expected f).externalAssistanceActive = .negated ↔
      f.prisonCoordinatesExternalEntities = .negated ∨ f.entitiesOrRelativesAssist = .negated) ∧
    ((art100SocialCoopEdModel.expected f).policyAndProfessionalSupportActive = .established ↔
      f.socialWorkersOrVolunteersSupported = .established ∧ f.professionalsOrganizedByNeed = .established) ∧
    ((art100SocialCoopEdModel.expected f).policyAndProfessionalSupportActive = .negated ↔
      f.socialWorkersOrVolunteersSupported = .negated ∨ f.professionalsOrganizedByNeed = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art100SocialCoopEdModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第101条核查输入。 -/
@[legal_model] structure Art101LegalPublicityFacts where
  supportsLegalPublicityAndCrimePrevention : FactStatus
  supportsUniversityResearchAndTalent : FactStatus
  deriving DecidableEq, Repr

/-- 第101条：利用自身设施配合法治宣传与预防犯罪教育，为高校研究机构提供理论研究和人才培养支持便利。 -/
@[legal_model] def art101LegalPublicityModel : LegalModel (Art101LegalPublicityFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 101) "1"
    "监狱应当利用自身的设施条件，配合有关方面开展法治宣传和预防犯罪教育，并为高等院校、研究机构等开展监狱和刑罚执行的理论研究和人才培养提供支持和便利。").literalModel
    "监狱须配合开展法治宣传和预防犯罪教育，并为高校、研究机构理论研究和人才培养提供支持便利。"
    "两项公共服务义务并列核查。"
    (fun f => f.supportsLegalPublicityAndCrimePrevention.and f.supportsUniversityResearchAndTalent)

theorem art101_legal_publicity_iff (f : Art101LegalPublicityFacts) :
    (art101LegalPublicityModel.expected f = .established ↔
      f.supportsLegalPublicityAndCrimePrevention = .established ∧ f.supportsUniversityResearchAndTalent = .established) ∧
    (art101LegalPublicityModel.expected f = .negated ↔
      f.supportsLegalPublicityAndCrimePrevention = .negated ∨ f.supportsUniversityResearchAndTalent = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art101LegalPublicityModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第102–105条：罪犯劳动分配、工时休息补休、报酬劳动保护及劳动致伤亡处理 -/

/-- 第102条核查输入。 -/
@[legal_model] structure Art102LaborAssignmentFacts where
  fitsLaborCapacityAndHealth : FactStatus
  fitsReformAndEmploymentNeeds : FactStatus
  deriving DecidableEq, Repr

/-- 第102条：根据劳动能力、身体健康状况等个人情况和教育改造需要合理确定劳动项目与任务。 -/
@[legal_model] def art102LaborAssignmentModel : LegalModel (Art102LaborAssignmentFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 102) "1"
    "监狱根据罪犯劳动能力、身体健康状况等个人情况和教育改造需要，合理确定劳动项目、任务，使其矫正恶习，养成劳动习惯，学习劳动技能，并为释放后就业创造条件。").literalModel
    "劳动项目与任务须兼顾罪犯劳动能力与身体健康状况及教育改造和释后就业需要。"
    "与第28条第2款有劳动能力前提相互衔接。"
    (fun f => f.fitsLaborCapacityAndHealth.and f.fitsReformAndEmploymentNeeds)

theorem art102_labor_assignment_iff (f : Art102LaborAssignmentFacts) :
    (art102LaborAssignmentModel.expected f = .established ↔
      f.fitsLaborCapacityAndHealth = .established ∧ f.fitsReformAndEmploymentNeeds = .established) ∧
    (art102LaborAssignmentModel.expected f = .negated ↔
      f.fitsLaborCapacityAndHealth = .negated ∨ f.fitsReformAndEmploymentNeeds = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art102LaborAssignmentModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第103条核查输入。 -/
@[legal_model] structure Art103LaborHoursFacts where
  hoursFollowStateRegulations : FactStatus
  restDayOccupiedForSpecialReason : FactStatus
  compensatoryRestArranged : FactStatus
  deriving DecidableEq, Repr

/-- 第103条双输出：`(第1款工时合规, 第2款法定节假日休息日保障或特殊占用补休合规)`。 -/
@[legal_model] structure Art103LaborHoursResult where
  workingHoursCompliant : FactStatus
  restAndCompLeaveCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第103条：工时参照国家有关劳动工时规定；法定节假日和休息日休息权受保障，因特殊情况占用的应当安排补休。 -/
@[legal_model] def art103LaborHoursModel : LegalModel (Art103LaborHoursFacts → Art103LaborHoursResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 103) "2"
    "罪犯有在法定节假日和休息日休息的权利，其休息时间应当予以保障，因特殊情况占用的，应当安排补休。").literalModel
    "劳动时间参照国家工时规定执行；法定节假日和休息日休息时间受保障，因特殊情况占用时必须安排补休。"
    "未占用休息日时补休义务不触发，占用但未补休即明确否定。"
    (fun f =>
      { workingHoursCompliant := f.hoursFollowStateRegulations
        restAndCompLeaveCompliant := f.restDayOccupiedForSpecialReason.not.or f.compensatoryRestArranged })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 103) "1" "监狱对罪犯的劳动时间，参照国家有关劳动工时的规定执行。")
      "第103条第1款规定劳动工时参照国家有关规定执行。"])

theorem art103_labor_hours_iff (f : Art103LaborHoursFacts) :
    ((art103LaborHoursModel.expected f).workingHoursCompliant = .established ↔
      f.hoursFollowStateRegulations = .established) ∧
    ((art103LaborHoursModel.expected f).workingHoursCompliant = .negated ↔
      f.hoursFollowStateRegulations = .negated) ∧
    ((art103LaborHoursModel.expected f).restAndCompLeaveCompliant = .established ↔
      f.restDayOccupiedForSpecialReason = .negated ∨ f.compensatoryRestArranged = .established) ∧
    ((art103LaborHoursModel.expected f).restAndCompLeaveCompliant = .negated ↔
      f.restDayOccupiedForSpecialReason = .established ∧ f.compensatoryRestArranged = .negated) := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- 第104条核查输入。 -/
@[legal_model] structure Art104RemunerationFacts where
  participatesInLabor : FactStatus
  remunerationPaidPerRules : FactStatus
  stateLaborProtectionEnforced : FactStatus
  deriving DecidableEq, Repr

/-- 第104条双输出：`(劳动报酬给付合规, 国家劳动保护执行合规)`。 -/
@[legal_model] structure Art104RemunerationResult where
  remunerationCompliant : FactStatus
  laborProtectionCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第104条：对参加劳动的罪犯应当按规定给予报酬并执行国家有关劳动保护规定。 -/
@[legal_model] def art104RemunerationModel :
    LegalModel (Art104RemunerationFacts → Art104RemunerationResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 104) "1" "监狱对参加劳动的罪犯，应当按照有关规定给予报酬并执行国家有关劳动保护的规定。").literalModel
    "参加劳动的罪犯同时享有按规定获酬权与国家劳动保护保障，两项义务均不可偏废。"
    "未参加劳动者不触发本条两项义务。"
    (fun f =>
      { remunerationCompliant := f.participatesInLabor.not.or f.remunerationPaidPerRules
        laborProtectionCompliant := f.participatesInLabor.not.or f.stateLaborProtectionEnforced })

theorem art104_remuneration_iff (f : Art104RemunerationFacts) :
    ((art104RemunerationModel.expected f).remunerationCompliant = .established ↔
      f.participatesInLabor = .negated ∨ f.remunerationPaidPerRules = .established) ∧
    ((art104RemunerationModel.expected f).remunerationCompliant = .negated ↔
      f.participatesInLabor = .established ∧ f.remunerationPaidPerRules = .negated) ∧
    ((art104RemunerationModel.expected f).laborProtectionCompliant = .established ↔
      f.participatesInLabor = .negated ∨ f.stateLaborProtectionEnforced = .established) ∧
    ((art104RemunerationModel.expected f).laborProtectionCompliant = .negated ↔
      f.participatesInLabor = .established ∧ f.stateLaborProtectionEnforced = .negated) := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- 第105条核查输入。 -/
@[legal_model] structure Art105WorkInjuryFacts where
  injuredDisabledOrDiedInLabor : FactStatus
  handledByPrisonPerRules : FactStatus
  rulesJointlyByJusticeFinanceHrss : FactStatus
  deriving DecidableEq, Repr

/-- 第105条双输出：`(劳动伤亡处理合规, 具体规定三部门联合制定合规)`。 -/
@[legal_model] structure Art105WorkInjuryResult where
  injuryHandlingCompliant : FactStatus
  rulemakingAuthorityCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第105条：罪犯在劳动中致伤、致残或者死亡由监狱按规定处理，具体规定由国务院司法行政部门会同财政、人力资源社会保障部门制定。 -/
@[legal_model] def art105WorkInjuryModel : LegalModel (Art105WorkInjuryFacts → Art105WorkInjuryResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 105) "1"
    "罪犯在劳动中致伤、致残或者死亡的，由监狱按照有关规定处理，具体规定由国务院司法行政部门会同财政、人力资源社会保障部门制定。").literalModel
    "劳动中致伤致残或死亡触发监狱按规定处理义务，具体规定须由国务院司法行政部门会同财政、人力资源社会保障部门制定。"
    "两项义务独立核验。"
    (fun f =>
      { injuryHandlingCompliant := f.injuredDisabledOrDiedInLabor.not.or f.handledByPrisonPerRules
        rulemakingAuthorityCompliant := f.rulesJointlyByJusticeFinanceHrss })

theorem art105_work_injury_iff (f : Art105WorkInjuryFacts) :
    ((art105WorkInjuryModel.expected f).injuryHandlingCompliant = .established ↔
      f.injuredDisabledOrDiedInLabor = .negated ∨ f.handledByPrisonPerRules = .established) ∧
    ((art105WorkInjuryModel.expected f).injuryHandlingCompliant = .negated ↔
      f.injuredDisabledOrDiedInLabor = .established ∧ f.handledByPrisonPerRules = .negated) ∧
    ((art105WorkInjuryModel.expected f).rulemakingAuthorityCompliant = .established ↔
      f.rulesJointlyByJusticeFinanceHrss = .established) ∧
    ((art105WorkInjuryModel.expected f).rulemakingAuthorityCompliant = .negated ↔
      f.rulesJointlyByJusticeFinanceHrss = .negated) := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-! ## 第106–110、112–116条：未成年犯管教所、满18周岁余刑不超过二年留所规则与犯罪记录封存 -/

/-- 第106条核查输入。 -/
@[legal_model] structure Art106JuvenileFacilityFacts where
  isJuvenilePrisoner : FactStatus
  servesInJuvenileCorrectionalFacility : FactStatus
  deriving DecidableEq, Repr

/-- 第106条：未成年犯应当在未成年犯管教所执行刑罚。 -/
@[legal_model] def art106JuvenileFacilityModel : LegalModel (Art106JuvenileFacilityFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 106) "1" "未成年犯应当在未成年犯管教所执行刑罚。").literalModel
    "未成年犯须在未成年犯管教所执行刑罚；年满18周岁后的留所过渡另依第107条。"
    "非未成年犯不触发本条专属场所强制要求。"
    (fun f => f.isJuvenilePrisoner.not.or f.servesInJuvenileCorrectionalFacility)

theorem art106_juvenile_facility_iff (f : Art106JuvenileFacilityFacts) :
    (art106JuvenileFacilityModel.expected f = .established ↔
      f.isJuvenilePrisoner = .negated ∨ f.servesInJuvenileCorrectionalFacility = .established) ∧
    (art106JuvenileFacilityModel.expected f = .negated ↔
      f.isJuvenilePrisoner = .established ∧ f.servesInJuvenileCorrectionalFacility = .negated) := by
  rcases f with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- 第107条核查输入（使用精确公历 `Ymd.addYearsClamped?`，零 730 天近似）。 -/
@[legal_model] structure Art107RetentionFacts where
  wasJuvenilePrisoner : FactStatus
  birthDate : Ymd
  sentenceEndDate : Ymd
  deriving DecidableEq, Repr

/-- 第107条：未成年犯年满十八周岁时，剩余刑期不超过二年的（含恰满二年，精确公历年），仍可以留在未成年犯管教所执行剩余刑期。 -/
@[legal_model] def art107RetentionModel : LegalModel (Art107RetentionFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 107) "1"
    "未成年犯年满十八周岁时，剩余刑期不超过二年的，仍可以留在未成年犯管教所执行剩余刑期。").literalModel
    "以精确公历 `birthDate.addYearsClamped? 18` 确定年满18周岁日，再以 `age18.addYearsClamped? 2` 确定二年界限（依第120条含本数）；若18周岁时已无余刑（刑期早于18周岁日届满）或日期无效则返回 `.undetermined`。"
    "使用精确公历年算术，杜绝 730 天近似误差（跨闰年 2 年为 731 天）。"
    (fun f =>
      if !f.birthDate.valid || !f.sentenceEndDate.valid then .undetermined
      else
        match f.birthDate.addYearsClamped? 18 with
        | none => .undetermined
        | some age18 =>
          if f.sentenceEndDate.lt age18 then .undetermined
          else
            match age18.addYearsClamped? 2 with
            | none => .undetermined
            | some limitDate => f.wasJuvenilePrisoner.and (FactStatus.ofBool (f.sentenceEndDate.le limitDate)))
    (assumptions := ["闰年2月29日出生者按 `Ymd.addYearsClamped?` 规则对应至非闰年2月28日，其余日期按精确同月同日计。"])
    (externalFacts := ["是否为未成年犯、法定出生日期、经减刑折抵后的实际刑期届满日。"])

theorem art107_retention_iff (f : Art107RetentionFacts) :
    (art107RetentionModel.expected f = .established ↔
      f.birthDate.valid = true ∧ f.sentenceEndDate.valid = true ∧
      f.wasJuvenilePrisoner = .established ∧
      ∃ age18 lim,
        f.birthDate.addYearsClamped? 18 = some age18 ∧
        f.sentenceEndDate.lt age18 = false ∧
        age18.addYearsClamped? 2 = some lim ∧
        f.sentenceEndDate.le lim = true) ∧
    (art107RetentionModel.expected f = .negated ↔
      f.birthDate.valid = true ∧ f.sentenceEndDate.valid = true ∧
      ∃ age18 lim,
        f.birthDate.addYearsClamped? 18 = some age18 ∧
        f.sentenceEndDate.lt age18 = false ∧
        age18.addYearsClamped? 2 = some lim ∧
        (f.wasJuvenilePrisoner = .negated ∨ f.sentenceEndDate.le lim = false)) := by
  rcases f with ⟨juv, bd, ed⟩
  simp only [art107RetentionModel, LawSource.SourceText.literalModel, LegalModel.literal]
  cases hbv : bd.valid <;> cases hev : ed.valid
  all_goals try simp
  cases h18 : bd.addYearsClamped? 18
  · simp
  · rename_i a18
    cases hlt : ed.lt a18
    · cases h2 : a18.addYearsClamped? 2
      · simp [hlt, h2]
      · rename_i lim
        simp [hlt, h2, FactStatus.and_eq_established_iff, and_negated_iff,
          ofBool_established_iff, ofBool_negated_iff]
    · simp [hlt]

/-- 第108条核查输入。 -/
@[legal_model] structure Art108JuvenileRightsFacts where
  lawfulRightsProtected : FactStatus
  dignityRespected : FactStatus
  healthyPositiveEnvironmentCreated : FactStatus
  deriving DecidableEq, Repr

/-- 第108条：未成年犯管教所保障合法权益、尊重人格尊严、创造有益身心健康积极向上的改造环境。 -/
@[legal_model] def art108JuvenileRightsModel : LegalModel (Art108JuvenileRightsFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 108) "1"
    "未成年犯管教所应当依法保障未成年犯的合法权益，尊重未成年犯的人格尊严，创造有益于未成年犯身心健康、积极向上的改造环境。").literalModel
    "未成年犯管教所须同时履行权益保障、人格尊严尊重与积极健康改造环境营造三项义务。"
    "三项要求缺一不合本条。"
    (fun f => FactStatus.all [f.lawfulRightsProtected, f.dignityRespected, f.healthyPositiveEnvironmentCreated])

theorem art108_juvenile_rights_iff (f : Art108JuvenileRightsFacts) :
    (art108JuvenileRightsModel.expected f = .established ↔
      f.lawfulRightsProtected = .established ∧
      f.dignityRespected = .established ∧
      f.healthyPositiveEnvironmentCreated = .established) ∧
    (art108JuvenileRightsModel.expected f = .negated ↔
      f.lawfulRightsProtected = .negated ∨
      f.dignityRespected = .negated ∨
      f.healthyPositiveEnvironmentCreated = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art108JuvenileRightsModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第109条核查输入。 -/
@[legal_model] structure Art109JuvenilePoliceFacts where
  hasLawEducationOrPsychBackground : FactStatus
  completedSpecializedTraining : FactStatus
  familiarWithJuvenileTraits : FactStatus
  deriving DecidableEq, Repr

/-- 第109条：未成年犯管教所配备具备法学/教育学/心理学背景、专门培训且熟悉未成年人身心特点的人民警察。 -/
@[legal_model] def art109JuvenilePoliceModel : LegalModel (Art109JuvenilePoliceFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 109) "1"
    "未成年犯管教所应当配备具有法学、教育学、心理学等相关专业背景，经过专门培训，熟悉未成年人身心特点的人民警察。").literalModel
    "配备于未成年犯管教所的人民警察须同时满足相关专业背景、专门培训及熟悉未成年人身心特点三项条件。"
    "警力资质要求。"
    (fun f => FactStatus.all
      [f.hasLawEducationOrPsychBackground, f.completedSpecializedTraining, f.familiarWithJuvenileTraits])

theorem art109_juvenile_police_iff (f : Art109JuvenilePoliceFacts) :
    (art109JuvenilePoliceModel.expected f = .established ↔
      f.hasLawEducationOrPsychBackground = .established ∧
      f.completedSpecializedTraining = .established ∧
      f.familiarWithJuvenileTraits = .established) ∧
    (art109JuvenilePoliceModel.expected f = .negated ↔
      f.hasLawEducationOrPsychBackground = .negated ∨
      f.completedSpecializedTraining = .negated ∨
      f.familiarWithJuvenileTraits = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art109JuvenilePoliceModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第110条核查输入。 -/
@[legal_model] structure Art110JuvenilePolicyFacts where
  educationPersuasionSalvationPrimary : FactStatus
  laborFitsJuvenileCharacteristics : FactStatus
  laborFocusedOnCultureAndSkills : FactStatus
  deriving DecidableEq, Repr

/-- 第110条双输出：`(教育感化挽救方针与教育为主合规, 未成年犯劳动特点与学文化技能为主合规)`。 -/
@[legal_model] structure Art110JuvenilePolicyResult where
  policyCompliant : FactStatus
  juvenileLaborCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第110条：对未成年犯实行教育、感化、挽救方针并以教育改造为主；劳动须符合未成年人特点并以学习文化和劳动技能为主。 -/
@[legal_model] def art110JuvenilePolicyModel :
    LegalModel (Art110JuvenilePolicyFacts → Art110JuvenilePolicyResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 110) "1"
    "对未成年犯执行刑罚应当实行教育、感化、挽救的方针，以教育改造为主。未成年犯的劳动，应当符合未成年人的特点，以学习文化和劳动技能为主。").literalModel
    "未成年犯执行刑罚以教育、感化、挽救和教育改造为主，劳动须符合未成年人特点并以学习文化和劳动技能为主。"
    "方针与劳动要求分别核验。"
    (fun f =>
      { policyCompliant := f.educationPersuasionSalvationPrimary
        juvenileLaborCompliant := f.laborFitsJuvenileCharacteristics.and f.laborFocusedOnCultureAndSkills })

theorem art110_juvenile_policy_iff (f : Art110JuvenilePolicyFacts) :
    ((art110JuvenilePolicyModel.expected f).policyCompliant = .established ↔
      f.educationPersuasionSalvationPrimary = .established) ∧
    ((art110JuvenilePolicyModel.expected f).policyCompliant = .negated ↔
      f.educationPersuasionSalvationPrimary = .negated) ∧
    ((art110JuvenilePolicyModel.expected f).juvenileLaborCompliant = .established ↔
      f.laborFitsJuvenileCharacteristics = .established ∧ f.laborFocusedOnCultureAndSkills = .established) ∧
    ((art110JuvenilePolicyModel.expected f).juvenileLaborCompliant = .negated ↔
      f.laborFitsJuvenileCharacteristics = .negated ∨ f.laborFocusedOnCultureAndSkills = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art110JuvenilePolicyModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第112条核查输入。 -/
@[legal_model] structure Art112JuvenilePsychFacts where
  psychCorrectionOrganEstablished : FactStatus
  psychTestingConducted : FactStatus
  regularCounselingAndGuidanceConducted : FactStatus
  deriving DecidableEq, Repr

/-- 第112条：建立心理矫治机构，开展心理测试并定期心理辅导、心理咨询。 -/
@[legal_model] def art112JuvenilePsychModel : LegalModel (Art112JuvenilePsychFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 112) "1"
    "未成年犯管教所应当建立心理矫治机构，对未成年犯进行心理测试，根据未成年犯的心理特征，定期开展心理辅导、心理咨询等活动，促进其身心健康发展。").literalModel
    "未成年犯管教所须建立心理矫治机构、进行心理测试并按心理特征定期开展心理辅导和心理咨询。"
    "三项具体措施均须落实。"
    (fun f => FactStatus.all
      [f.psychCorrectionOrganEstablished, f.psychTestingConducted, f.regularCounselingAndGuidanceConducted])

theorem art112_juvenile_psych_iff (f : Art112JuvenilePsychFacts) :
    (art112JuvenilePsychModel.expected f = .established ↔
      f.psychCorrectionOrganEstablished = .established ∧
      f.psychTestingConducted = .established ∧
      f.regularCounselingAndGuidanceConducted = .established) ∧
    (art112JuvenilePsychModel.expected f = .negated ↔
      f.psychCorrectionOrganEstablished = .negated ∨
      f.psychTestingConducted = .negated ∨
      f.regularCounselingAndGuidanceConducted = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art112JuvenilePsychModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第113条核查输入。 -/
@[legal_model] structure Art113JuvenileEdTransitionFacts where
  cooperatesWithSchoolsForEducation : FactStatus
  juvenileReleasedOnExpiry : FactStatus
  assistedEducationAdminWithArchivesAndRoll : FactStatus
  deriving DecidableEq, Repr

/-- 第113条双输出：`(第1款配合学校提供教育条件合规, 第2款刑满释放协助学籍档案衔接合规)`。 -/
@[legal_model] structure Art113JuvenileEdTransitionResult where
  inCustodyEducationCoopCompliant : FactStatus
  releaseArchiveAndRollTransitionCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第113条：服刑中配合学校提供义务教育及其他教育条件；刑满释放时协助教育行政部门衔接教育档案与学籍。 -/
@[legal_model] def art113JuvenileEdTransitionModel :
    LegalModel (Art113JuvenileEdTransitionFacts → Art113JuvenileEdTransitionResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 113) "1" "未成年犯管教所应当配合学校等教育机构，为未成年犯接受义务教育和其他教育提供必要的条件。").literalModel
    "未成年犯管教所服刑中须配合学校提供教育必要条件，刑满释放时须协助户籍地或居住地教育行政部门衔接教育档案与学籍。"
    "两款分阶段核验。"
    (fun f =>
      { inCustodyEducationCoopCompliant := f.cooperatesWithSchoolsForEducation
        releaseArchiveAndRollTransitionCompliant :=
          f.juvenileReleasedOnExpiry.not.or f.assistedEducationAdminWithArchivesAndRoll })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 113) "2"
      "未成年犯刑满释放时，未成年犯管教所应当协助其户籍所在地或者居住地教育行政部门做好教育档案、学籍等衔接工作。")
      "第113条第2款规定刑满释放教育档案与学籍衔接。"])

theorem art113_juvenile_ed_transition_iff (f : Art113JuvenileEdTransitionFacts) :
    ((art113JuvenileEdTransitionModel.expected f).inCustodyEducationCoopCompliant = .established ↔
      f.cooperatesWithSchoolsForEducation = .established) ∧
    ((art113JuvenileEdTransitionModel.expected f).inCustodyEducationCoopCompliant = .negated ↔
      f.cooperatesWithSchoolsForEducation = .negated) ∧
    ((art113JuvenileEdTransitionModel.expected f).releaseArchiveAndRollTransitionCompliant = .established ↔
      f.juvenileReleasedOnExpiry = .negated ∨ f.assistedEducationAdminWithArchivesAndRoll = .established) ∧
    ((art113JuvenileEdTransitionModel.expected f).releaseArchiveAndRollTransitionCompliant = .negated ↔
      f.juvenileReleasedOnExpiry = .established ∧ f.assistedEducationAdminWithArchivesAndRoll = .negated) := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- 第114条第2款明列协同改造未成年犯的五类社会/群团组织。 -/
@[legal_model, legal_non_action] inductive JuvenileCoopOrg where
  | juvenileProtectionOrg
  | educationalInstitution
  | communistYouthLeague
  | womensFederation
  | tradeUnion
  deriving DecidableEq, Repr

@[legal_model] def art114CoopOrgs : LegalModel (List JuvenileCoopOrg) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 114) "2"
    "未成年犯管教所同未成年人保护组织、教育机构、共产主义青年团、妇女联合会、工会等有关单位应当相互加强联系，共同做好对未成年犯的教育改造工作。").literalModel
    "未成年犯管教所应加强与监护人、家庭成员及五类明列群团和保护教育单位的协同联动。"
    "“等有关单位”保留开放性。"
    [.juvenileProtectionOrg, .educationalInstitution, .communistYouthLeague, .womensFederation, .tradeUnion]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 114) "1"
      "未成年犯管教所应当加强同未成年犯的监护人、家庭成员和有利于未成年犯教育改造的其他人员的联系，引导他们协同做好未成年犯教育改造工作。")
      "第114条第1款规定与监护人及家庭成员协同。"])

@[legal_model] def art114CoopOrgsMap : EnumerationMapping art114CoopOrgs :=
  art114CoopOrgs.mapAtoms
    [("未成年人保护组织", .juvenileProtectionOrg), ("教育机构", .educationalInstitution),
     ("共产主义青年团", .communistYouthLeague), ("妇女联合会", .womensFederation), ("工会", .tradeUnion)]

/-- 第114条核查输入。 -/
@[legal_model] structure Art114JuvenileLinkageFacts where
  familyAndGuardianLinkageActive : FactStatus
  partnerOrg : JuvenileCoopOrg
  orgLinkageActive : FactStatus
  deriving DecidableEq, Repr

/-- 第114条双输出：`(第1款家庭监护人协同, 第2款有关单位联动)`。 -/
@[legal_model] structure Art114JuvenileLinkageResult where
  familyLinkageCompliant : FactStatus
  orgLinkageCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第114条：分别核验监护人家庭协同与明列五类组织联动。 -/
@[legal_model] def art114JuvenileLinkageModel :
    LegalModel (Art114JuvenileLinkageFacts → Art114JuvenileLinkageResult) :=
  art114CoopOrgs.withExpected
    (fun f =>
      { familyLinkageCompliant := f.familyAndGuardianLinkageActive
        orgLinkageCompliant := f.orgLinkageActive })

theorem art114_juvenile_linkage_iff (f : Art114JuvenileLinkageFacts) :
    ((art114JuvenileLinkageModel.expected f).familyLinkageCompliant = .established ↔
      f.familyAndGuardianLinkageActive = .established) ∧
    ((art114JuvenileLinkageModel.expected f).familyLinkageCompliant = .negated ↔
      f.familyAndGuardianLinkageActive = .negated) ∧
    ((art114JuvenileLinkageModel.expected f).orgLinkageCompliant = .established ↔
      f.orgLinkageActive = .established) ∧
    ((art114JuvenileLinkageModel.expected f).orgLinkageCompliant = .negated ↔
      f.orgLinkageActive = .negated) := by
  rcases f with ⟨a, p, b⟩
  cases p <;> simp [art114JuvenileLinkageModel, LegalModel.withExpected]

/-- 第115条核查输入。 -/
@[legal_model] structure Art115RecordSealingFacts where
  isJuvenilePrisoner : FactStatus
  meetsStatutorySealingConditions : FactStatus
  judicialOrganCaseNeedQuery : FactStatus
  relevantUnitUnderStateRulesQuery : FactStatus
  deriving DecidableEq, Repr

/-- 第115条双输出：`(应当封存犯罪记录及相关案件信息, 不得向查询方提供该记录)`。 -/
@[legal_model] structure Art115RecordSealingResult where
  sealingRequired : FactStatus
  disclosureProhibited : FactStatus
  deriving DecidableEq, Repr

/-- 第115条：符合封存条件的未成年犯犯罪记录应当封存；除司法机关办案需要或有关单位根据国家规定查询外，严禁向任何单位或个人提供。 -/
@[legal_model] def art115RecordSealingModel :
    LegalModel (Art115RecordSealingFacts → Art115RecordSealingResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 115) "1"
    "监狱应当依照有关法律规定对符合封存条件的未成年犯的犯罪记录及相关案件信息予以封存，除司法机关为办案需要或者有关单位根据国家规定查询外，不得将未成年犯的犯罪记录及相关案件信息提供给任何单位或者个人。").literalModel
    "符合法定封存条件即触发强制封存；两项法定查询例外（司法机关办案需要或有关单位依国家规定查询）均不成立时严格禁止对外提供。"
    "封存具体条件（如刑诉法第286条五年以下有期徒刑）由外部法律核定。"
    (fun f =>
      let sealed := f.isJuvenilePrisoner.and f.meetsStatutorySealingConditions
      let allowedQuery := f.judicialOrganCaseNeedQuery.or f.relevantUnitUnderStateRulesQuery
      { sealingRequired := sealed
        disclosureProhibited := sealed.and allowedQuery.not })

theorem art115_record_sealing_iff (f : Art115RecordSealingFacts) :
    ((art115RecordSealingModel.expected f).sealingRequired = .established ↔
      f.isJuvenilePrisoner = .established ∧ f.meetsStatutorySealingConditions = .established) ∧
    ((art115RecordSealingModel.expected f).sealingRequired = .negated ↔
      f.isJuvenilePrisoner = .negated ∨ f.meetsStatutorySealingConditions = .negated) ∧
    ((art115RecordSealingModel.expected f).disclosureProhibited = .established ↔
      f.isJuvenilePrisoner = .established ∧
      f.meetsStatutorySealingConditions = .established ∧
      f.judicialOrganCaseNeedQuery = .negated ∧
      f.relevantUnitUnderStateRulesQuery = .negated) ∧
    ((art115RecordSealingModel.expected f).disclosureProhibited = .negated ↔
      f.isJuvenilePrisoner = .negated ∨
      f.meetsStatutorySealingConditions = .negated ∨
      f.judicialOrganCaseNeedQuery = .established ∨
      f.relevantUnitUnderStateRulesQuery = .established) := by
  rcases f with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第116条核查输入。 -/
@[legal_model] structure Art116FallbackFacts where
  involvesJuvenileManagementOrEducation : FactStatus
  chapter6HasSpecialProvision : FactStatus
  deriving DecidableEq, Repr

/-- 第116条双输出：`(适用第六章特别规定, 补充适用本法一般规定)`。 -/
@[legal_model] structure Art116FallbackResult where
  chapter6SpecialApplies : FactStatus
  generalProvisionsApply : FactStatus
  deriving DecidableEq, Repr

/-- 第116条：未成年犯管理与教育改造，第六章有特别规定的优先适用，未作规定的适用本法有关规定（严格互斥）。 -/
@[legal_model] def art116FallbackModel : LegalModel (Art116FallbackFacts → Art116FallbackResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 116) "1" "对未成年犯的管理和教育改造，本章未作规定的，适用本法的有关规定。").literalModel
    "特别法优先、一般法兜底：第六章有规定时适用特别规定，未作规定时补充适用本法一般规定，两分支互斥。"
    "两分支互补，无规则真空。"
    (fun f =>
      { chapter6SpecialApplies := f.involvesJuvenileManagementOrEducation.and f.chapter6HasSpecialProvision
        generalProvisionsApply := f.involvesJuvenileManagementOrEducation.and f.chapter6HasSpecialProvision.not })

theorem art116_fallback_iff (f : Art116FallbackFacts) :
    ((art116FallbackModel.expected f).chapter6SpecialApplies = .established ↔
      f.involvesJuvenileManagementOrEducation = .established ∧ f.chapter6HasSpecialProvision = .established) ∧
    ((art116FallbackModel.expected f).chapter6SpecialApplies = .negated ↔
      f.involvesJuvenileManagementOrEducation = .negated ∨ f.chapter6HasSpecialProvision = .negated) ∧
    ((art116FallbackModel.expected f).generalProvisionsApply = .established ↔
      f.involvesJuvenileManagementOrEducation = .established ∧ f.chapter6HasSpecialProvision = .negated) ∧
    ((art116FallbackModel.expected f).generalProvisionsApply = .negated ↔
      f.involvesJuvenileManagementOrEducation = .negated ∨ f.chapter6HasSpecialProvision = .established) ∧
    ¬ ((art116FallbackModel.expected f).chapter6SpecialApplies = .established ∧
       (art116FallbackModel.expected f).generalProvisionsApply = .established) := by
  rcases f with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-! ## 第117–118条：监狱警察与其他国家机关人员责任、单位或个人扰乱秩序责任 -/

/-- 第117条核查输入（直接复用 `PoliceAndRights.Art23ViolationFacts`）。 -/
@[legal_model] structure Art117OfficialLiabilityFacts where
  art23Facts : Art23ViolationFacts
  policeActConstitutesCrime : FactStatus
  isOtherStateOrganStaff : FactStatus
  failedStatutoryDutyUnderThisLaw : FactStatus
  consideredFactsNatureHarmAndFault : FactStatus
  deriving DecidableEq, Repr

/-- 第117条四输出：`(警察处分, 警察刑责, 其他国家机关人员追责, 第3款四因素综合考量合规)`。 -/
@[legal_model] structure Art117OfficialLiabilityResult where
  policeDisciplinarySanctionRequired : FactStatus
  policeCriminalLiabilityRequired : FactStatus
  otherOfficialLiabilityRequired : FactStatus
  proportionateAssessmentCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第117条：警察违反第23条依法处分、构罪追刑责；其他国家机关人员未依法履职追责；追责须综合考虑事实、性质、危害后果和主观过错。 -/
@[legal_model] def art117OfficialLiabilityModel :
    LegalModel (Art117OfficialLiabilityFacts → Art117OfficialLiabilityResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 117) "1"
    "监狱人民警察有本法第二十三条所列行为之一的，依法给予处分；构成犯罪的，依法追究刑事责任。").literalModel
    "直接衔接第23条认定警察违法行为并分列处分与刑责；同步刻画其他国家机关人员失职追责与第3款四因素综合裁量要求。"
    "第3款综合考量仅在实际触发追责时构成强制要求。"
    (fun f =>
      let art23Viol := art23ViolationModel.expected f.art23Facts
      let otherViol := f.isOtherStateOrganStaff.and f.failedStatutoryDutyUnderThisLaw
      let anyLiability := art23Viol.or otherViol
      { policeDisciplinarySanctionRequired := art23Viol
        policeCriminalLiabilityRequired := art23Viol.and f.policeActConstitutesCrime
        otherOfficialLiabilityRequired := otherViol
        proportionateAssessmentCompliant := anyLiability.not.or f.consideredFactsNatureHarmAndFault })
    (methods := [.literal, .systematic])
    (supporting :=
      [.related art23ProhibitedActs.reading.source "第117条第1款明文转致第23条所列十四项行为。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 117) "2" "其他国家机关工作人员未按照本法规定履行相关职责或者义务的，依法追究法律责任。")
         "第117条第2款规定其他国家机关工作人员失职责任。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 117) "3"
         "依照前两款规定追究责任，应当综合考虑行为的事实、性质、危害后果和行为人主观上的过错等因素，依法处理。")
         "第117条第3款规定追责综合考量四因素。"])

theorem art117_official_liability_iff (f : Art117OfficialLiabilityFacts) :
    ((art117OfficialLiabilityModel.expected f).policeDisciplinarySanctionRequired = .established ↔
      art23ViolationModel.expected f.art23Facts = .established) ∧
    ((art117OfficialLiabilityModel.expected f).policeDisciplinarySanctionRequired = .negated ↔
      art23ViolationModel.expected f.art23Facts = .negated) ∧
    ((art117OfficialLiabilityModel.expected f).policeCriminalLiabilityRequired = .established ↔
      art23ViolationModel.expected f.art23Facts = .established ∧ f.policeActConstitutesCrime = .established) ∧
    ((art117OfficialLiabilityModel.expected f).policeCriminalLiabilityRequired = .negated ↔
      art23ViolationModel.expected f.art23Facts = .negated ∨ f.policeActConstitutesCrime = .negated) ∧
    ((art117OfficialLiabilityModel.expected f).otherOfficialLiabilityRequired = .established ↔
      f.isOtherStateOrganStaff = .established ∧ f.failedStatutoryDutyUnderThisLaw = .established) ∧
    ((art117OfficialLiabilityModel.expected f).otherOfficialLiabilityRequired = .negated ↔
      f.isOtherStateOrganStaff = .negated ∨ f.failedStatutoryDutyUnderThisLaw = .negated) ∧
    ((art117OfficialLiabilityModel.expected f).proportionateAssessmentCompliant = .established ↔
      (art23ViolationModel.expected f.art23Facts = .negated ∧
       (f.isOtherStateOrganStaff = .negated ∨ f.failedStatutoryDutyUnderThisLaw = .negated)) ∨
      f.consideredFactsNatureHarmAndFault = .established) ∧
    ((art117OfficialLiabilityModel.expected f).proportionateAssessmentCompliant = .negated ↔
      (art23ViolationModel.expected f.art23Facts = .established ∨
       (f.isOtherStateOrganStaff = .established ∧ f.failedStatutoryDutyUnderThisLaw = .established)) ∧
      f.consideredFactsNatureHarmAndFault = .negated) := by
  rcases f with ⟨a23, cr, oth, fail, fac⟩
  cases h : art23ViolationModel.expected a23 <;> cases cr <;> cases oth <;> cases fail <;> cases fac <;>
    simp [art117OfficialLiabilityModel, LawSource.SourceText.literalModel, LegalModel.literal, h,
      FactStatus.and, FactStatus.or, FactStatus.not]

/-- 第118条明列的七项单位或个人违法行为。 -/
@[legal_model, legal_non_action] inductive Art118ThirdPartyAct where
  | disruptSupervisionOrder
  | gatherBlockOrStormPrison
  | obstructPrisonPoliceDuty
  | colludeDestroyOrForgeEvidence
  | stealSeizeEncroachOrDamagePrisonAssets
  | violateArt17Paragraph2
  | otherSeriouslyAffectPrisonOrder
  deriving DecidableEq, Repr

@[legal_model] def art118ThirdPartyActs : LegalModel (List Art118ThirdPartyAct) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 118) "1"
    "单位或者个人有下列行为之一，构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任：（一）扰乱监管秩序的；（二）聚众围堵、冲击监狱的；（三）阻碍监狱人民警察依法履行职责的；（四）与罪犯串通，毁灭、伪造证据，影响监狱依法执行刑罚的；（五）盗窃、抢夺、哄抢、侵占、故意损毁监狱财物、设施、土地和其他资源的；（六）违反本法第十七条第二款规定的；（七）其他严重影响监狱秩序的行为。").literalModel
    "单位或个人实施七项行为之一，构成违反治安管理行为的由公安机关依法给予治安管理处罚，构成犯罪的依法追究刑事责任；第（六）项直接衔接第17条第2款模型判定。"
    "治安管理处罚专属公安机关执行，非公安机关决定恒否定。"
    [.disruptSupervisionOrder, .gatherBlockOrStormPrison, .obstructPrisonPoliceDuty,
     .colludeDestroyOrForgeEvidence, .stealSeizeEncroachOrDamagePrisonAssets,
     .violateArt17Paragraph2, .otherSeriouslyAffectPrisonOrder]
    (methods := [.literal, .systematic])
    (supporting := [.related art17ProhibitionModel.reading.source "第118条第（六）项明文转致第17条第2款禁拍禁飞禁令。"])

@[legal_model] def art118ThirdPartyActsMap : EnumerationMapping art118ThirdPartyActs :=
  art118ThirdPartyActs.mapAtoms
    [("扰乱监管秩序的", .disruptSupervisionOrder),
     ("聚众围堵、冲击监狱的", .gatherBlockOrStormPrison),
     ("阻碍监狱人民警察依法履行职责的", .obstructPrisonPoliceDuty),
     ("与罪犯串通，毁灭、伪造证据，影响监狱依法执行刑罚的", .colludeDestroyOrForgeEvidence),
     ("盗窃、抢夺、哄抢、侵占、故意损毁监狱财物、设施、土地和其他资源的", .stealSeizeEncroachOrDamagePrisonAssets),
     ("违反本法第十七条第二款规定的", .violateArt17Paragraph2),
     ("其他严重影响监狱秩序的行为", .otherSeriouslyAffectPrisonOrder)]

/-- 第118条核查输入（第6项直接调用 `GeneralAndGovernance.art17ProhibitionModel`）。 -/
@[legal_model] structure Art118ThirdPartyLiabilityFacts where
  act : Art118ThirdPartyAct
  actCommitted : FactStatus
  art17Facts : Art17ProhibitionFacts
  constitutesPublicOrderViolation : FactStatus
  sanctionedByPublicSecurity : FactStatus
  constitutesCrime : FactStatus
  deriving DecidableEq, Repr

/-- 第118条双输出：`(由公安机关依法给予治安管理处罚, 依法追究刑事责任)`。 -/
@[legal_model] structure Art118ThirdPartyLiabilityResult where
  publicSecurityPenaltyApplicable : FactStatus
  criminalLiabilityApplicable : FactStatus
  deriving DecidableEq, Repr

/-- 第118条：七项行为（第6项实时计算第17条第2款）分轨触发公安机关治安管理处罚与刑事责任。 -/
@[legal_model] def art118ThirdPartyLiabilityModel :
    LegalModel (Art118ThirdPartyLiabilityFacts → Art118ThirdPartyLiabilityResult) :=
  art118ThirdPartyActs.withExpected
    (fun f =>
      let actViol : FactStatus :=
        match f.act with
        | .violateArt17Paragraph2 => (art17ProhibitionModel.expected f.art17Facts).violatesArt17p2
        | _ => f.actCommitted
      { publicSecurityPenaltyApplicable := FactStatus.all
          [actViol, f.constitutesPublicOrderViolation, f.sanctionedByPublicSecurity]
        criminalLiabilityApplicable := actViol.and f.constitutesCrime })

theorem art118_third_party_liability_iff (f : Art118ThirdPartyLiabilityFacts) :
    let actStatus :=
      match f.act with
      | .violateArt17Paragraph2 => (art17ProhibitionModel.expected f.art17Facts).violatesArt17p2
      | _ => f.actCommitted
    ((art118ThirdPartyLiabilityModel.expected f).publicSecurityPenaltyApplicable = .established ↔
      actStatus = .established ∧
      f.constitutesPublicOrderViolation = .established ∧
      f.sanctionedByPublicSecurity = .established) ∧
    ((art118ThirdPartyLiabilityModel.expected f).publicSecurityPenaltyApplicable = .negated ↔
      actStatus = .negated ∨
      f.constitutesPublicOrderViolation = .negated ∨
      f.sanctionedByPublicSecurity = .negated) ∧
    ((art118ThirdPartyLiabilityModel.expected f).criminalLiabilityApplicable = .established ↔
      actStatus = .established ∧ f.constitutesCrime = .established) ∧
    ((art118ThirdPartyLiabilityModel.expected f).criminalLiabilityApplicable = .negated ↔
      actStatus = .negated ∨ f.constitutesCrime = .negated) := by
  rcases f with ⟨act, com, a17, pub, ps, cr⟩
  cases act <;>
    simp [art118ThirdPartyLiabilityModel, LegalModel.withExpected, FactStatus.all,
      FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第119–121条：外国籍罪犯、以上以下以内含本数准则与2026年11月1日施行边界 -/

/-- 第119条核查输入。 -/
@[legal_model] structure Art119ForeignPrisonerFacts where
  isForeignNationalPrisoner : FactStatus
  rightsAndFairTreatmentGuaranteed : FactStatus
  visitFollowsStateRegulations : FactStatus
  transferRequested : FactStatus
  transferFollowsIntlJudicialAssistanceLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第119条三输出：`(第1款权益与公平公正对待保障, 第2款探视依国家规定, 第3款移管依国际刑事司法协助法等办理)`。 -/
@[legal_model] structure Art119ForeignPrisonerResult where
  rightsAndFairTreatmentCompliant : FactStatus
  visitCompliant : FactStatus
  transferCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第119条：外国籍罪犯权益与公平公正对待保障、探视依国家规定、移管依《国际刑事司法协助法》等法律办理。 -/
@[legal_model] def art119ForeignPrisonerModel :
    LegalModel (Art119ForeignPrisonerFacts → Art119ForeignPrisonerResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 119) "1" "监狱保障外国籍罪犯的合法权益，保障其在刑罚执行活动中得到公平公正对待。").literalModel
    "外国籍罪犯在刑罚执行中受权益保护与公平公正对待，探视依国家有关规定办理，移管依《国际刑事司法协助法》等法律办理。"
    "三款分别核查；未提出移管时不触发第3款合规检查。"
    (fun f =>
      { rightsAndFairTreatmentCompliant := f.isForeignNationalPrisoner.not.or f.rightsAndFairTreatmentGuaranteed
        visitCompliant := f.isForeignNationalPrisoner.not.or f.visitFollowsStateRegulations
        transferCompliant := f.transferRequested.not.or f.transferFollowsIntlJudicialAssistanceLaw })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 119) "2" "外国籍罪犯探视相关事宜依照国家有关规定办理。")
         "第119条第2款规定外国籍罪犯探视依国家有关规定办理。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 119) "3" "罪犯的移管依照《中华人民共和国国际刑事司法协助法》等法律的规定办理。")
         "第119条第3款规定罪犯移管适用国际刑事司法协助法等法律。"])

theorem art119_foreign_prisoner_iff (f : Art119ForeignPrisonerFacts) :
    ((art119ForeignPrisonerModel.expected f).rightsAndFairTreatmentCompliant = .established ↔
      f.isForeignNationalPrisoner = .negated ∨ f.rightsAndFairTreatmentGuaranteed = .established) ∧
    ((art119ForeignPrisonerModel.expected f).rightsAndFairTreatmentCompliant = .negated ↔
      f.isForeignNationalPrisoner = .established ∧ f.rightsAndFairTreatmentGuaranteed = .negated) ∧
    ((art119ForeignPrisonerModel.expected f).visitCompliant = .established ↔
      f.isForeignNationalPrisoner = .negated ∨ f.visitFollowsStateRegulations = .established) ∧
    ((art119ForeignPrisonerModel.expected f).visitCompliant = .negated ↔
      f.isForeignNationalPrisoner = .established ∧ f.visitFollowsStateRegulations = .negated) ∧
    ((art119ForeignPrisonerModel.expected f).transferCompliant = .established ↔
      f.transferRequested = .negated ∨ f.transferFollowsIntlJudicialAssistanceLaw = .established) ∧
    ((art119ForeignPrisonerModel.expected f).transferCompliant = .negated ↔
      f.transferRequested = .established ∧ f.transferFollowsIntlJudicialAssistanceLaw = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- 第120条明列的三类包含本数的法定数量界限用语。 -/
@[legal_model, legal_non_action] inductive InclusiveBoundWord where
  | atLeast
  | atMost
  | within
  deriving DecidableEq, Repr

@[legal_model] def art120InclusiveWords : LegalModel (List InclusiveBoundWord) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 120) "1" "本法所称以上、以下、以内，包括本数。").literalModel
    "本法全部条款中的“以上”“以下”“以内”均包含本数（分别对应 `bound ≤ value`、`value ≤ bound`、`value ≤ bound`）。"
    "全法统一边界解释条款，与第31、37、40–42、45–47、50–54、84、107条等期限规则一致。"
    [.atLeast, .atMost, .within]

@[legal_model] def art120InclusiveWordsMap : EnumerationMapping art120InclusiveWords :=
  art120InclusiveWords.mapAtoms
    [("以上", .atLeast), ("以下", .atMost), ("以内", .within)]

/-- 第120条全法包含本数边界判定。 -/
@[legal_model] def art120InclusiveBoundModel :
    LegalModel (InclusiveBoundWord → Option Nat → Nat → FactStatus) :=
  art120InclusiveWords.withExpected
    (fun word value bound =>
      match value with
      | none => .undetermined
      | some v =>
        match word with
        | .atLeast => FactStatus.ofBool (decide (bound ≤ v))
        | .atMost | .within => FactStatus.ofBool (decide (v ≤ bound)))

theorem art120_inclusive_bound_iff (w : InclusiveBoundWord) (v : Option Nat) (b : Nat) :
    (art120InclusiveBoundModel.expected w v b = .established ↔
      ∃ n, v = some n ∧ match w with | .atLeast => b ≤ n | .atMost | .within => n ≤ b) ∧
    (art120InclusiveBoundModel.expected w v b = .negated ↔
      ∃ n, v = some n ∧ match w with | .atLeast => n < b | .atMost | .within => b < n) ∧
    art120InclusiveBoundModel.expected w (some b) b = .established := by
  cases v with
  | none => cases w <;> simp [art120InclusiveBoundModel, LegalModel.withExpected, FactStatus.ofBool]
  | some n =>
    cases w <;>
      simp [art120InclusiveBoundModel, LegalModel.withExpected,
        ofBool_established_iff, ofBool_negated_iff]

/-- 第121条：《中华人民共和国监狱法》（2026年修订）施行日期 2026-11-01。 -/
@[legal_model] def prisonLawEffectiveDate : Ymd :=
  { year := 2026, month := 11, day := 1 }

/-- 第121条：判定给定公历日期本法（2026年修订）是否已施行（无效日期失败关闭为 `.undetermined`）。 -/
@[legal_model] def art121CommencementModel : LegalModel (Ymd → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 121) "1" "本法自2026年11月1日起施行。").literalModel
    "本法自2026年11月1日（含当日）起施行；2026年10月31日及之前尚未施行，无效公历日期返回 `.undetermined`。"
    "仅判断2026年修订版施行时间边界，溯及力与跨期案件衔接另依法核定。"
    (fun d =>
      if !d.valid then .undetermined
      else FactStatus.ofBool (prisonLawEffectiveDate.le d))

theorem art121_commencement_iff (d : Ymd) :
    (art121CommencementModel.expected d = .established ↔
      d.valid = true ∧ prisonLawEffectiveDate.le d = true) ∧
    (art121CommencementModel.expected d = .negated ↔
      d.valid = true ∧ prisonLawEffectiveDate.le d = false) ∧
    art121CommencementModel.expected { year := 2026, month := 10, day := 31 } = .negated ∧
    art121CommencementModel.expected { year := 2026, month := 11, day := 1 } = .established := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · unfold art121CommencementModel LawSource.SourceText.literalModel LegalModel.literal
    cases hv : d.valid <;> simp [hv, ofBool_established_iff]
  · unfold art121CommencementModel LawSource.SourceText.literalModel LegalModel.literal
    cases hv : d.valid <;> simp [hv, ofBool_negated_iff]

end CnLaw.Semantics.Administrative.PrisonLaw.EducationJuvenileAndLiability
