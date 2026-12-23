import CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common

/-!
# 《中华人民共和国澳门特别行政区基本法》第六章：文化和社会事务（第 121–134 条）

- **正式法名**：中华人民共和国澳门特别行政区基本法（全国目录 `cn_02_024`）
- **版本与施行日期**：1993-03-31 通过并公布，1999-12-20 施行
- **已建模条款**：第 121 条至第 134 条（共 14 条）
- **阅读导航**：
  1. 第 121–122 条：教育政策、依法推行义务教育与社会团体/私人办学，及原有学校继续开办、办学自主性、教学学术自由、区外招聘选用教材与学生择校留学自由；
  2. 第 123–127 条：医疗卫生与中西医药政策、科技政策与成果专利保护及科技标准、文化政策与作者权益及文物保护、新闻出版政策、体育政策与民间体育团体发展；
  3. 第 128 条：宗教组织三不干预原则（不干预内部事务、不干预对外宗教关系、不限制不抵触法律的宗教活动）、宗教办学医疗福利与宗教教育、宗教财产权与捐献权；
  4. 第 129 条：专业与执业资格公平合理评审、成立前既有资格保留、既有专业团体承认及新专业团体须经咨询承认；
  5. 第 130–132 条：社会福利发展改进政策、社会服务团体在不抵触法律下自主决定服务方式、九类民间组织资助政策逐步改善；
  6. 第 133–134 条：十六类民间团体和宗教组织与内地相应团体“互不隶属、互不干涉、互相尊重”三原则，及对外交往冠用“中国澳门”名义。
-/

namespace CnLaw.Semantics.Constitutional.MacaoBasicLaw.CultureAndSocialAffairs

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common

/-! ## 第 121、122 条：教育政策、义务教育与学校办学自主性 -/

/-- 第 121 条教育政策与办学主体的核定事实。 -/
@[legal_model] structure Art121EducationFacts where
  govFormulatesEducationPolicy : FactStatus
  govImplementsCompulsoryEducationByLaw : FactStatus
  socialGroupsAndIndividualsMayRunSchoolsByLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art121EducationRegime : LegalModel (Art121EducationFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 121) "1" "澳门特别行政区政府自行制定教育政策，包括教育体制和管理、教学语言、经费分配、考试制度、承认学历和学位等政策，推动教育的发展。")
    "特区政府自行制定涵盖体制、语言、经费、考试与学位承认的教育政策，依法推行义务教育，并允许社会团体和私人依法举办各种教育事业。"
    "三款合并校验教育制度框架。"
    (fun f => FactStatus.all [
      f.govFormulatesEducationPolicy,
      f.govImplementsCompulsoryEducationByLaw,
      f.socialGroupsAndIndividualsMayRunSchoolsByLaw
    ])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 121) "2" "澳门特别行政区政府依法推行义务教育。") "第121条第2款明定义务教育。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 121) "3" "社会团体和私人可依法举办各种教育事业。") "第121条第3款明定社会与私人办学权。"
    ])

theorem art121_education_conjunction (f : Art121EducationFacts) :
    (art121EducationRegime.expected f = .established ↔
      f.govFormulatesEducationPolicy = .established ∧
      f.govImplementsCompulsoryEducationByLaw = .established ∧
      f.socialGroupsAndIndividualsMayRunSchoolsByLaw = .established) ∧
    (art121EducationRegime.expected f = .negated ↔
      f.govFormulatesEducationPolicy = .negated ∨
      f.govImplementsCompulsoryEducationByLaw = .negated ∨
      f.socialGroupsAndIndividualsMayRunSchoolsByLaw = .negated) := by
  constructor
  · simp only [art121EducationRegime, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art121EducationRegime, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 122 条学校自主权与师生自由核定事实。 -/
@[legal_model] structure Art122SchoolAutonomyFacts where
  existingSchoolsMayContinue : FactStatus
  schoolAutonomyAndAcademicFreedom : FactStatus
  externalRecruitmentAndTextbooksAllowed : FactStatus
  studentChoiceAndStudyAbroadFreedom : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art122SchoolAutonomyCompliant : LegalModel (Art122SchoolAutonomyFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 122) "1" "澳门原有各类学校均可继续开办。澳门特别行政区各类学校均有办学的自主性，依法享有教学自由和学术自由。")
    "保障原有学校续办、办学自主性、教学与学术自由、区外招聘与选用教材，以及学生择校和境外求学自由。"
    "两款合并校验。"
    (fun f => FactStatus.all [
      f.existingSchoolsMayContinue,
      f.schoolAutonomyAndAcademicFreedom,
      f.externalRecruitmentAndTextbooksAllowed,
      f.studentChoiceAndStudyAbroadFreedom
    ])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 122) "2" "各类学校可以继续从澳门特别行政区以外招聘教职员和选用教材。学生享有选择院校和在澳门特别行政区以外求学的自由。")
        "第122条第2款保障区外招聘、教材选用与学生择校留学自由。"
    ])

theorem art122_school_autonomy_conjunction (f : Art122SchoolAutonomyFacts) :
    (art122SchoolAutonomyCompliant.expected f = .established ↔
      f.existingSchoolsMayContinue = .established ∧
      f.schoolAutonomyAndAcademicFreedom = .established ∧
      f.externalRecruitmentAndTextbooksAllowed = .established ∧
      f.studentChoiceAndStudyAbroadFreedom = .established) ∧
    (art122SchoolAutonomyCompliant.expected f = .negated ↔
      f.existingSchoolsMayContinue = .negated ∨
      f.schoolAutonomyAndAcademicFreedom = .negated ∨
      f.externalRecruitmentAndTextbooksAllowed = .negated ∨
      f.studentChoiceAndStudyAbroadFreedom = .negated) := by
  constructor
  · simp only [art122SchoolAutonomyCompliant, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art122SchoolAutonomyCompliant, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第 123–127 条：医疗卫生、科技、文化文物、新闻出版与体育 -/

/-- 第 123 条医疗卫生与中西医药核定事实。 -/
@[legal_model] structure Art123HealthcareFacts where
  govFormulatesHealthAndChineseWesternMedPolicy : FactStatus
  socialAndPrivateProvidersAllowedByLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art123HealthcareRegime : LegalModel (Art123HealthcareFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 123) "1" "澳门特别行政区政府自行制定促进医疗卫生服务和发展中西医药的政策。社会团体和私人可依法提供各种医疗卫生服务。")
    "特区政府自行制定促进医疗卫生与发展中西医药政策，同时允许社会团体和私人依法提供各类医疗卫生服务。"
    "兼顾中西医药发展与多元服务供给。"
    (fun f => FactStatus.and f.govFormulatesHealthAndChineseWesternMedPolicy f.socialAndPrivateProvidersAllowedByLaw)

theorem art123_healthcare_iff (p s : FactStatus) :
    (art123HealthcareRegime.expected ⟨p, s⟩ = .established ↔
      p = .established ∧ s = .established) ∧
    (art123HealthcareRegime.expected ⟨p, s⟩ = .negated ↔
      p = .negated ∨ s = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff p s, and_eq_negated_iff p s⟩

/-- 第 124 条科技政策、知识产权保护与技术标准核定事实。 -/
@[legal_model] structure Art124SciTechFacts where
  govFormulatesSciTechPolicy : FactStatus
  protectsResearchPatentsInventionsByLaw : FactStatus
  govDeterminesApplicableStandards : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art124SciTechRegime : LegalModel (Art124SciTechFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 124) "1" "澳门特别行政区政府自行制定科学技术政策，依法保护科学技术的研究成果、专利和发明创造。")
    "特区政府自行制定科技政策、依法保护科技成果专利和发明创造，并自行确定适用于澳门的各类科技标准和规格。"
    "两款合并校验。"
    (fun f => FactStatus.all [
      f.govFormulatesSciTechPolicy, f.protectsResearchPatentsInventionsByLaw, f.govDeterminesApplicableStandards
    ])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 124) "2" "澳门特别行政区政府自行确定适用于澳门的各类科学技术标准和规格。")
        "第124条第2款明定自主确定科技标准规格。"
    ])

theorem art124_scitech_conjunction (f : Art124SciTechFacts) :
    (art124SciTechRegime.expected f = .established ↔
      f.govFormulatesSciTechPolicy = .established ∧
      f.protectsResearchPatentsInventionsByLaw = .established ∧
      f.govDeterminesApplicableStandards = .established) ∧
    (art124SciTechRegime.expected f = .negated ↔
      f.govFormulatesSciTechPolicy = .negated ∨
      f.protectsResearchPatentsInventionsByLaw = .negated ∨
      f.govDeterminesApplicableStandards = .negated) := by
  constructor
  · simp only [art124SciTechRegime, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art124SciTechRegime, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 125 条文化政策、作者权益与历史文物保护核定事实。 -/
@[legal_model] structure Art125CultureFacts where
  govFormulatesCulturePolicy : FactStatus
  protectsAuthorsWorksAndRightsByLaw : FactStatus
  protectsHistoricSitesRelicsAndOwnersByLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art125CultureRegime : LegalModel (Art125CultureFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 125) "1" "澳门特别行政区政府自行制定文化政策，包括文学艺术、广播、电影、电视等政策。")
    "特区政府自行制定文化政策，依法保护作者创作成果与合法权益，并依法保护名胜古迹、历史文物及文物所有者合法权益。"
    "三款合取校验。"
    (fun f => FactStatus.all [
      f.govFormulatesCulturePolicy,
      f.protectsAuthorsWorksAndRightsByLaw,
      f.protectsHistoricSitesRelicsAndOwnersByLaw
    ])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 125) "2" "澳门特别行政区政府依法保护作者的文学艺术及其他的创作成果和合法权益。")
        "第125条第2款保护作者创作成果与权益。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 125) "3" "澳门特别行政区政府依法保护名胜、古迹和其他历史文物，并保护文物所有者的合法权益。")
        "第125条第3款保护历史文物及文物所有者权益。"
    ])

theorem art125_culture_conjunction (f : Art125CultureFacts) :
    (art125CultureRegime.expected f = .established ↔
      f.govFormulatesCulturePolicy = .established ∧
      f.protectsAuthorsWorksAndRightsByLaw = .established ∧
      f.protectsHistoricSitesRelicsAndOwnersByLaw = .established) ∧
    (art125CultureRegime.expected f = .negated ↔
      f.govFormulatesCulturePolicy = .negated ∨
      f.protectsAuthorsWorksAndRightsByLaw = .negated ∨
      f.protectsHistoricSitesRelicsAndOwnersByLaw = .negated) := by
  constructor
  · simp only [art125CultureRegime, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art125CultureRegime, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 126 条：特区政府自行制定新闻、出版政策。 -/
@[legal_model] structure Art126PressPolicyFacts where
  formulatedIndependentlyBySarGov : FactStatus
  respectsPressPublicationFreedom : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art126PressPolicyValid : LegalModel (Art126PressPolicyFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 126) "1" "澳门特别行政区政府自行制定新闻、出版政策。")
    "新闻、出版政策由特区政府自行制定，且不得抵触第27条与第40条新闻出版自由底线。"
    "与第27条、第40条联动适用。"
    (fun f => FactStatus.and f.formulatedIndependentlyBySarGov f.respectsPressPublicationFreedom)

theorem art126_press_policy_iff (i r : FactStatus) :
    (art126PressPolicyValid.expected ⟨i, r⟩ = .established ↔
      i = .established ∧ r = .established) ∧
    (art126PressPolicyValid.expected ⟨i, r⟩ = .negated ↔
      i = .negated ∨ r = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff i r, and_eq_negated_iff i r⟩

/-- 第 127 条：体育政策与民间体育团体发展。 -/
@[legal_model] structure Art127SportsFacts where
  govFormulatesSportsPolicy : FactStatus
  ngoSportsGroupsMayContinueAndDevelopByLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art127SportsRegime : LegalModel (Art127SportsFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 127) "1" "澳门特别行政区政府自行制定体育政策。民间体育团体可依法继续存在和发展。")
    "特区政府自行制定体育政策，并保障民间体育团体依法继续存在和发展。"
    "两项并列。"
    (fun f => FactStatus.and f.govFormulatesSportsPolicy f.ngoSportsGroupsMayContinueAndDevelopByLaw)

theorem art127_sports_iff (g n : FactStatus) :
    (art127SportsRegime.expected ⟨g, n⟩ = .established ↔
      g = .established ∧ n = .established) ∧
    (art127SportsRegime.expected ⟨g, n⟩ = .negated ↔
      g = .negated ∨ n = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff g n, and_eq_negated_iff g n⟩

/-! ## 第 128 条：宗教组织三不干预原则、宗教办学慈善与财产权 -/

/-- 第 128 条宗教自由与宗教组织保障核定事实。 -/
@[legal_model] structure Art128ReligionFacts where
  govInterferesInternalAffairs : FactStatus
  govInterferesExternalReligiousTies : FactStatus
  activityConflictsWithMacaoLaw : FactStatus
  govRestrictsActivity : FactStatus
  religiousSchoolsServicesAndPropertyProtected : FactStatus
  deriving DecidableEq, Repr

/-- 第 128 条：政府不干预宗教组织内部事务、不干预对外宗教关系、不限制与澳门法律没有抵触的宗教活动；
同时保障宗教组织依法办学办医办福利、提供宗教教育及享有财产与接受捐献权。 -/
@[legal_model] def art128ReligionCompliant : LegalModel (Art128ReligionFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 128) "1" "澳门特别行政区政府根据宗教信仰自由的原则，不干预宗教组织的内部事务，不干预宗教组织和教徒同澳门以外地区的宗教组织和教徒保持及发展关系，不限制与澳门特别行政区法律没有抵触的宗教活动。")
    "特区政府对宗教组织承担三项不干预/不限制义务（仅与澳门法律抵触的宗教活动可依法限制），并保障其办学、社会服务、宗教教育及财产捐献权益。"
    "三款合并刻画宗教组织宪制保障。"
    (fun f =>
      let restrictionOk := whenStatus f.govRestrictsActivity f.activityConflictsWithMacaoLaw .established
      FactStatus.all [
        FactStatus.not f.govInterferesInternalAffairs,
        FactStatus.not f.govInterferesExternalReligiousTies,
        restrictionOk,
        f.religiousSchoolsServicesAndPropertyProtected
      ])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 128) "2" "宗教组织可依法开办宗教院校和其他学校、医院和福利机构以及提供其他社会服务。宗教组织开办的学校可以继续提供宗教教育，包括开设宗教课程。")
        "第128条第2款明定宗教办学医疗福利与宗教教育权。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 128) "3" "宗教组织依法享有财产的取得、使用、处置、继承以及接受捐献的权利。宗教组织在财产方面的原有权益依法受到保护。")
        "第128条第3款保护宗教组织财产权、捐献权与原有权益。"
    ])

theorem art128_restricting_lawful_religious_activity_violates (f : Art128ReligionFacts) :
    let restrictionOk := whenStatus f.govRestrictsActivity f.activityConflictsWithMacaoLaw .established
    (art128ReligionCompliant.expected f = .established ↔
      f.govInterferesInternalAffairs = .negated ∧ f.govInterferesExternalReligiousTies = .negated ∧
      restrictionOk = .established ∧ f.religiousSchoolsServicesAndPropertyProtected = .established) ∧
    (art128ReligionCompliant.expected f = .negated ↔
      f.govInterferesInternalAffairs = .established ∨ f.govInterferesExternalReligiousTies = .established ∨
      restrictionOk = .negated ∨ f.religiousSchoolsServicesAndPropertyProtected = .negated) ∧
    art128ReligionCompliant.expected ⟨.negated, .negated, .negated, .established, .established⟩ = .negated ∧
    art128ReligionCompliant.expected ⟨.negated, .negated, .established, .established, .established⟩ = .established ∧
    art128ReligionCompliant.expected ⟨.established, .negated, .negated, .negated, .established⟩ = .negated := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · simp only [art128ReligionCompliant, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, not_eq_established_iff]
  · simp only [art128ReligionCompliant, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, not_eq_negated_iff]

/-! ## 第 129 条：专业与执业资格评审及既有与新专业团体承认 -/

/-- 第 129 条专业制度与资格承认核定事实。
严格区分三类法定对象：第 2 款个人既有专业/执业资格保留（`priorPersonalQualificationRetainedPerRules`）、
第 3 款前句成立前已获承认的既有专业与专业团体继续承认（`preHandoverOrgPreviouslyRecognized`、`preHandoverOrgRecognizedPerRules`），
以及第 3 款后句新专业与新专业团体承认的两项独立实质条件（`newOrgSocialDevelopmentNeed` 与 `consultedRelevantPartiesForNewRecognition`）。 -/
@[legal_model] structure Art129ProfessionFacts where
  fairAndReasonableAssessmentRules : FactStatus
  priorPersonalQualificationRetainedPerRules : FactStatus
  preHandoverOrgPreviouslyRecognized : FactStatus
  preHandoverOrgRecognizedPerRules : FactStatus
  newOrgSocialDevelopmentNeed : FactStatus
  consultedRelevantPartiesForNewRecognition : FactStatus
  deriving DecidableEq, Repr

/-- 第 129 条三对象独立评估结果：个人既有资格保留、成立前已获承认团体继续承认、新专业与新团体承认。 -/
@[legal_model] structure Art129ProfessionOutcome where
  personalPriorQualificationRetained : FactStatus
  existingOrgContinuedRecognition : FactStatus
  newOrgRecognitionPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第 129 条：特区政府按公平合理原则自行确定专业制度；成立前个人既有资格依有关规定可予保留；
成立前已被承认的专业和专业团体依有关规定继续承认；承认新专业和专业团体须同时具备社会发展需要并经咨询有关方面意见。 -/
@[legal_model] def art129ProfessionRegimeCompliant : LegalModel (Art129ProfessionFacts → Art129ProfessionOutcome) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 129) "3" "澳门特别行政区政府根据有关规定承认在澳门特别行政区成立以前已被承认的专业和专业团体，并可根据社会发展需要，经咨询有关方面的意见，承认新的专业和专业团体。")
    "第129条在公平合理评审原则下分别核验三类独立对象：个人既有资格保留（第2款）、成立前已获承认团体继续承认（第3款前句），以及新专业/新团体基于社会发展需要并经咨询有关方面意见的承认（第3款后句）。"
    "三类对象分别输出，不把个人资格保留与既有团体承认混同，亦不以“已咨询”替代“社会发展需要”。"
    (fun f =>
      { personalPriorQualificationRetained :=
          FactStatus.and f.fairAndReasonableAssessmentRules f.priorPersonalQualificationRetainedPerRules
        existingOrgContinuedRecognition :=
          FactStatus.all [
            f.fairAndReasonableAssessmentRules,
            f.preHandoverOrgPreviouslyRecognized,
            f.preHandoverOrgRecognizedPerRules
          ]
        newOrgRecognitionPermitted :=
          FactStatus.all [
            f.fairAndReasonableAssessmentRules,
            f.newOrgSocialDevelopmentNeed,
            f.consultedRelevantPartiesForNewRecognition
          ] })
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 129) "1" "澳门特别行政区政府自行确定专业制度，根据公平合理的原则，制定有关评审和颁授各种专业和执业资格的办法。")
        "第129条第1款确立公平合理评审原则。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 129) "2" "在澳门特别行政区成立以前已经取得专业资格和执业资格者，根据澳门特别行政区的有关规定可保留原有的资格。")
        "第129条第2款保护成立前既有执业资格。"
    ])

theorem art129_new_profession_recognition_requires_consultation (f : Art129ProfessionFacts) :
    let out := art129ProfessionRegimeCompliant.expected f
    out.personalPriorQualificationRetained =
      FactStatus.and f.fairAndReasonableAssessmentRules f.priorPersonalQualificationRetainedPerRules ∧
    out.existingOrgContinuedRecognition =
      FactStatus.all [f.fairAndReasonableAssessmentRules, f.preHandoverOrgPreviouslyRecognized,
        f.preHandoverOrgRecognizedPerRules] ∧
    out.newOrgRecognitionPermitted =
      FactStatus.all [f.fairAndReasonableAssessmentRules, f.newOrgSocialDevelopmentNeed,
        f.consultedRelevantPartiesForNewRecognition] ∧
    (art129ProfessionRegimeCompliant.expected
      ⟨.established, .undetermined, .negated, .negated, .established, .established⟩).newOrgRecognitionPermitted = .established ∧
    (art129ProfessionRegimeCompliant.expected
      ⟨.established, .undetermined, .negated, .negated, .negated, .established⟩).newOrgRecognitionPermitted = .negated ∧
    (art129ProfessionRegimeCompliant.expected
      ⟨.established, .undetermined, .negated, .negated, .established, .negated⟩).newOrgRecognitionPermitted = .negated ∧
    (art129ProfessionRegimeCompliant.expected
      ⟨.established, .established, .negated, .established, .established, .established⟩).existingOrgContinuedRecognition = .negated ∧
    (art129ProfessionRegimeCompliant.expected
      ⟨.established, .established, .negated, .established, .established, .established⟩).personalPriorQualificationRetained = .established := by
  exact ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 第 130、131、132 条：社会福利政策、社会服务团体自主决定服务方式与民间组织资助 -/

/-- 第 130 条社会福利政策核定事实。 -/
@[legal_model] structure Art130WelfarePolicyFacts where
  builtOnPreExistingWelfareSystem : FactStatus
  matchesEconomicConditionsAndSocialNeeds : FactStatus
  formulatedIndependentlyBySarGov : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art130WelfarePolicyValid : LegalModel (Art130WelfarePolicyFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 130) "1" "澳门特别行政区政府在原有社会福利制度的基础上，根据经济条件和社会需要自行制定有关社会福利的发展和改进的政策。")
    "特区政府在原有制度基础上，结合经济条件与社会需要自行制定社会福利发展改进政策。"
    "与第39条居民社会福利权相衔接。"
    (fun f => FactStatus.all [
      f.builtOnPreExistingWelfareSystem, f.matchesEconomicConditionsAndSocialNeeds, f.formulatedIndependentlyBySarGov
    ])

theorem art130_welfare_policy_iff (f : Art130WelfarePolicyFacts) :
    (art130WelfarePolicyValid.expected f = .established ↔
      f.builtOnPreExistingWelfareSystem = .established ∧
      f.matchesEconomicConditionsAndSocialNeeds = .established ∧
      f.formulatedIndependentlyBySarGov = .established) ∧
    (art130WelfarePolicyValid.expected f = .negated ↔
      f.builtOnPreExistingWelfareSystem = .negated ∨
      f.matchesEconomicConditionsAndSocialNeeds = .negated ∨
      f.formulatedIndependentlyBySarGov = .negated) := by
  constructor
  · simp only [art130WelfarePolicyValid, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art130WelfarePolicyValid, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 131 条：社会服务团体在不抵触法律下自主决定服务方式。 -/
@[legal_model] structure Art131SocialServiceFacts where
  isSocialServiceOrganization : FactStatus
  serviceMethodConflictsWithLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art131AutonomousServiceMethodPermitted :
    LegalModel (Art131SocialServiceFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 131) "1" "澳门特别行政区的社会服务团体，在不抵触法律的情况下，可以自行决定其服务方式。")
    "社会服务团体在不抵触法律的前提下有权自主决定服务方式；抵触法律的除外。"
    "非社会服务团体不适用本条（返回 `.undetermined`）。"
    (fun f => unlessException f.isSocialServiceOrganization f.serviceMethodConflictsWithLaw)

theorem art131_service_autonomy_iff (o c : FactStatus) :
    (art131AutonomousServiceMethodPermitted.expected ⟨o, c⟩ = .established ↔
      o = .established ∧ c = .negated) ∧
    (art131AutonomousServiceMethodPermitted.expected ⟨o, c⟩ = .negated ↔
      o = .negated ∨ c = .established) := by
  exact ⟨unlessException_eq_established_iff o c, unlessException_eq_negated_iff o c⟩

/-- 第 132 条明列的九类可获特区政府资助政策覆盖的民间组织领域。 -/
@[legal_model, legal_non_action] inductive Art132SubventionField where
  | education     -- 教育
  | science       -- 科学
  | technology    -- 技术
  | culture       -- 文化
  | sports        -- 体育
  | recreation    -- 康乐
  | healthcare    -- 医疗卫生
  | socialWelfare -- 社会福利
  | socialWork    -- 社会工作
  deriving DecidableEq, Repr

@[legal_model] def art132SubventionFields : LegalModel (List Art132SubventionField) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 132) "1" "澳门特别行政区政府根据需要和可能逐步改善原在澳门实行的对教育、科学、技术、文化、体育、康乐、医疗卫生、社会福利、社会工作等方面的民间组织的资助政策。")
    "第132条明列九类民间组织资助政策覆盖领域，并要求特区政府根据需要和可能逐步改善原有资助政策。"
    "具体资助额度与评审条件由澳门特区预算与行政规定实施。"
    [.education, .science, .technology, .culture, .sports,
     .recreation, .healthcare, .socialWelfare, .socialWork]

@[legal_model] def art132SubventionFieldsMap : LegalModel.EnumerationMapping art132SubventionFields :=
  art132SubventionFields.mapAtoms [
    ("教育", .education),
    ("科学", .science),
    ("技术", .technology),
    ("文化", .culture),
    ("体育", .sports),
    ("康乐", .recreation),
    ("医疗卫生", .healthcare),
    ("社会福利", .socialWelfare),
    ("社会工作", .socialWork)
  ]

@[legal_model] def art132SubventionScopeCovered :
    LegalModel (Art132SubventionField → FactStatus → FactStatus) :=
  art132SubventionFields.withExpected
    (fun field needAndPossibility =>
      if art132SubventionFields.expected.contains field then needAndPossibility else .negated)
    (conclusion := "九类领域的民间组织在满足需要和可能条件下纳入逐步改善资助政策范围。")

theorem art132_all_nine_subvention_fields_covered (field : Art132SubventionField) (np : FactStatus) :
    art132SubventionScopeCovered.expected field np = np := by
  cases field <;> rfl

/-! ## 第 133、134 条：民间团体与宗教组织同内地三原则关系及对外交往 -/

/-- 第 133 条明列的澳门民间团体/宗教组织同内地相应团体关系三原则。 -/
@[legal_model, legal_non_action] inductive Art133RelationPrinciple where
  | nonSubordination -- 互不隶属
  | nonInterference  -- 互不干涉
  | mutualRespect    -- 互相尊重
  deriving DecidableEq, Repr

@[legal_model] def art133RelationPrinciples : LegalModel (List Art133RelationPrinciple) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 133) "1" "澳门特别行政区的教育、科学、技术、文化、新闻、出版、体育、康乐、专业、医疗卫生、劳工、妇女、青年、归侨、社会福利、社会工作等方面的民间团体和宗教组织同全国其他地区相应的团体和组织的关系，以互不隶属、互不干涉、互相尊重的原则为基础。")
    "第133条将澳门16个领域的民间团体和宗教组织同内地相应团体和组织的关系明确限定在“互不隶属、互不干涉、互相尊重”三项原则基础上。"
    "违背三原则任一项即不合第133条。"
    [.nonSubordination, .nonInterference, .mutualRespect]

@[legal_model] def art133RelationPrinciplesMap :
    LegalModel.EnumerationMapping art133RelationPrinciples :=
  art133RelationPrinciples.mapAtoms [
    ("互不隶属", .nonSubordination),
    ("互不干涉", .nonInterference),
    ("互相尊重", .mutualRespect)
  ]

@[legal_model] def art133MainlandRelationCompliant :
    LegalModel ((Art133RelationPrinciple → FactStatus) → FactStatus) :=
  art133RelationPrinciples.withExpected
    (fun respects => FactStatus.all (art133RelationPrinciples.expected.map respects))
    (conclusion := "互不隶属、互不干涉、互相尊重三项原则须同时遵守。")

theorem art133_three_principles_conjunction (r : Art133RelationPrinciple → FactStatus) :
    (art133MainlandRelationCompliant.expected r = .established ↔
      r .nonSubordination = .established ∧ r .nonInterference = .established ∧ r .mutualRespect = .established) ∧
    (art133MainlandRelationCompliant.expected r = .negated ↔
      r .nonSubordination = .negated ∨ r .nonInterference = .negated ∨ r .mutualRespect = .negated) := by
  constructor
  · simp only [art133MainlandRelationCompliant, LegalModel.withExpected, art133RelationPrinciples,
      LegalModel.literal, List.map, FactStatus.all_eq_established_iff, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art133MainlandRelationCompliant, LegalModel.withExpected, art133RelationPrinciples,
      LegalModel.literal, List.map, all_eq_negated_iff, List.mem_cons,
      List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 134 条民间团体和宗教组织对外交往及冠用“中国澳门”名义核定事实。 -/
@[legal_model] structure Art134NgoExternalFacts where
  isCoveredNgoOrReligiousOrg : FactStatus
  engagesWithForeignOrIntlCounterparts : FactStatus
  usesMacaoChinaNameIfNeeded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art134NgoExternalPermitted : LegalModel (Art134NgoExternalFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 134) "1" "澳门特别行政区的教育、科学、技术、文化、新闻、出版、体育、康乐、专业、医疗卫生、劳工、妇女、青年、归侨、社会福利、社会工作等方面的民间团体和宗教组织可同世界各国、各地区及国际的有关团体和组织保持和发展关系，各该团体和组织可根据需要冠用“中国澳门”的名义，参与有关活动。")
    "十六类民间团体和宗教组织可同世界各国、各地区及国际有关团体组织保持和发展关系，并可根据需要冠用“中国澳门”名义参与活动。"
    "涉政治性组织与外国政治性组织建立联系的禁止见第23条。"
    (fun f => FactStatus.all [
      f.isCoveredNgoOrReligiousOrg, f.engagesWithForeignOrIntlCounterparts, f.usesMacaoChinaNameIfNeeded
    ])

theorem art134_ngo_external_iff (f : Art134NgoExternalFacts) :
    (art134NgoExternalPermitted.expected f = .established ↔
      f.isCoveredNgoOrReligiousOrg = .established ∧
      f.engagesWithForeignOrIntlCounterparts = .established ∧
      f.usesMacaoChinaNameIfNeeded = .established) ∧
    (art134NgoExternalPermitted.expected f = .negated ↔
      f.isCoveredNgoOrReligiousOrg = .negated ∨
      f.engagesWithForeignOrIntlCounterparts = .negated ∨
      f.usesMacaoChinaNameIfNeeded = .negated) := by
  constructor
  · simp only [art134NgoExternalPermitted, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art134NgoExternalPermitted, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

end CnLaw.Semantics.Constitutional.MacaoBasicLaw.CultureAndSocialAffairs
