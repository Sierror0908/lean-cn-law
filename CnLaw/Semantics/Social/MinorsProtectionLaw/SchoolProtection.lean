import CnLaw.Semantics.Social.MinorsProtectionLaw.Editions

/-!
# 《中华人民共和国未成年人保护法》第三章 学校保护（第 25–41 条）

本模块形式化《中华人民共和国未成年人保护法》（2024-04-26 第二次修正版）第三章学校保护全部
17 个条文（第 25–41 条），涵盖：
- 素质教育与校内保护制度（第 25 条）、幼儿园保教与启蒙教育（第 26 条）；
- 严禁体罚与变相体罚（第 27 条）、保障受教育权与义务教育辍学劝返及书面报告链条（第 28 条）；
- 反歧视与留守/困境学生建档帮扶（第 29 条）、心理/青春期/生命教育（第 30 条）、适龄劳动教育（第 31 条）、勤俭节约教育（第 32 条）；
- 合理安排学习休息、禁止占用节假日及寒暑假组织义务教育阶段集体补课、禁止幼儿园与培训机构小学化（第 33 条）；
- 卫生保健（第 34 条）、校园安全与危房禁教及集体活动安全（第 35 条）、校车安全管理（第 36 条）、突发事件预案与伤害事故立即救护报告（第 37 条）；
- 禁止校园商业化与合作有偿补课（第 38 条）；
- 学生欺凌防控、立即制止、通知双方家长与严重欺凌不得隐瞒报告（第 39 条）；
- 预防性侵害与性骚扰零隐瞒强制报告（第 40 条）及托育、早教、校外培训、校外托管参照适用范围（第 41 条）。
-/

namespace CnLaw.Semantics.Social.MinorsProtectionLaw.SchoolProtection

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Social.MinorsProtectionLaw

/-! ## 第 25–26 条：学校素质教育与幼儿园保教 -/

/-- 第 25 条学校育人与保护制度输入。 -/
@[legal_model] structure SchoolMissionInput where
  isSchool : FactStatus
  implementsQualityEducation : FactStatus
  cultivatesFourAbilities : FactStatus
  hasProtectionSystem : FactStatus
  hasStudentConductNorms : FactStatus

/-- 第 25 条：学校贯彻素质教育并建立未成年学生保护工作制度与行为规范。 -/
@[legal_model] def schoolEducationPolicyAndSystem :
    LegalModel (SchoolMissionInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 25) "1"
       "学校应当全面贯彻国家教育方针，坚持立德树人，实施素质教育，提高教育质量，注重培养未成年学生认知能力、合作能力、创新能力和实践能力，促进未成年学生全面发展。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 25) "2"
         "学校应当建立未成年学生保护工作制度，健全学生行为规范，培养未成年学生遵纪守法的良好行为习惯。",
        .relatedProvision, "第 2 款要求建立未成年学生保护工作制度并健全学生行为规范。"⟩]
     methods := [.literal]
     conclusion := "分别核验学校素质教育与四项能力培养职责，以及保护工作制度与行为规范建设职责。"
     scopeNote := "学校范围依第 130 条第 2 项确定。"
     externalFacts := ["学校主体身份、教学培养落实及校内制度建设情况。"] },
   fun x =>
     (checked x.isSchool (x.implementsQualityEducation.and x.cultivatesFourAbilities),
      checked x.isSchool (x.hasProtectionSystem.and x.hasStudentConductNorms))⟩

theorem art25_school_mission_iff (x : SchoolMissionInput) (hs : x.isSchool = .established) :
    schoolEducationPolicyAndSystem.expected x = (.established, .established) ↔
      x.implementsQualityEducation = .established ∧ x.cultivatesFourAbilities = .established ∧
      x.hasProtectionSystem = .established ∧ x.hasStudentConductNorms = .established := by
  simp [schoolEducationPolicyAndSystem, hs, checked, FactStatus.and_eq_established_iff, and_assoc]

/-- 第 26 条：幼儿园保育教育、遵循身心规律与体质智力品德和谐发展。 -/
@[legal_model] def kindergartenCareAndEnlightenment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 26) "1"
       "幼儿园应当做好保育、教育工作，遵循幼儿身心发展规律，实施启蒙教育，促进幼儿在体质、智力、品德等方面和谐发展。"
     methods := [.literal]
     conclusion := "幼儿园须同时满足保育教育、遵循身心发展规律与实施启蒙教育促进和谐发展三要件。"
     scopeNote := "幼儿园不得开展小学课程教育的禁令另见第 33 条第 3 款。"
     externalFacts := ["幼儿园主体身份及保教活动合规事实。"] },
   fun isKindergarten careAndEd followsLaws enlightenment =>
     checked isKindergarten (careAndEd.and (followsLaws.and enlightenment))⟩

theorem art26_kindergarten_duty_iff (k c f e : FactStatus) :
    (kindergartenCareAndEnlightenment.expected k c f e = .established ↔
      k = .established ∧ c = .established ∧ f = .established ∧ e = .established) ∧
    (kindergartenCareAndEnlightenment.expected k c f e = .negated ↔
      k = .established ∧ (c = .negated ∨ f = .negated ∨ e = .negated)) := by
  cases k <;> cases c <;> cases f <;> cases e <;> decide

/-! ## 第 27–28 条：禁止体罚与保障受教育权及辍学劝返报告 -/

/-- 第 27 条：学校、幼儿园教职员工禁止体罚、变相体罚或其他侮辱人格尊严行为。 -/
@[legal_model] def banCorporalPunishment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 27) "1"
       "学校、幼儿园的教职员工应当尊重未成年人人格尊严，不得对未成年人实施体罚、变相体罚或者其他侮辱人格尊严的行为。"
     methods := [.literal]
     conclusion := "教职员工实施体罚、变相体罚或其他侮辱人格尊严行为之任一，即违反本条禁令。"
     scopeNote := "违反本条纳入第 119 条行政责令改正与处分范围。"
     externalFacts := ["教职员工身份及体罚、变相体罚或侮辱行为事实。"] },
   fun isStaff corporal disguisedCorporal otherInsult =>
     checked isStaff (corporal.or (disguisedCorporal.or otherInsult))⟩

theorem art27_corporal_punishment_ban_iff (s c d o : FactStatus) (hs : s = .established) :
    (banCorporalPunishment.expected s c d o = .established ↔
      c = .established ∨ d = .established ∨ o = .established) ∧
    (banCorporalPunishment.expected s c d o = .negated ↔
      c = .negated ∧ d = .negated ∧ o = .negated) := by
  simp [banCorporalPunishment, hs, checked,
    factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

/-- 第 28 条开除禁令与义务教育辍学劝返报告输入。 -/
@[legal_model] structure EducationRightInput where
  isSchool : FactStatus
  expelledOrDisguisedExpelled : FactStatus
  authorizedByStateRules : FactStatus
  dropoutIncompleteCompulsoryEd : FactStatus
  persuasionFailed : FactStatus

/-- 第 28 条：依次输出（1）违反国家规定开除/变相开除构成违法、（2）义务教育辍学登记劝返义务、（3）劝返无效时的书面报告教育行政部门义务。 -/
@[legal_model] def educationRightAndDropoutReport :
    LegalModel (EducationRightInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 28) "1"
       "学校应当保障未成年学生受教育的权利，不得违反国家规定开除、变相开除未成年学生。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 28) "2"
         "学校应当对尚未完成义务教育的辍学未成年学生进行登记并劝返复学；劝返无效的，应当及时向教育行政部门书面报告。",
        .relatedProvision, "第 2 款确立尚未完成义务教育辍学学生的登记劝返及劝返无效书面报告义务。"⟩]
     methods := [.literal]
     conclusion := "开除或变相开除且缺乏国家规定依据即违背第 1 款；尚未完成义务教育辍学即触发登记劝返，劝返无效方触发向教育行政部门书面报告。"
     scopeNote := "违反本条亦纳入第 119 条法律责任范围。"
     externalFacts := ["学校身份、开除或变相开除行为、国家规定依据、是否尚未完成义务教育辍学及劝返结果。"] },
   fun x =>
     let unlawfulExpulsion := checked x.isSchool
       (x.expelledOrDisguisedExpelled.and x.authorizedByStateRules.not)
     let registerPersuade := checked x.isSchool x.dropoutIncompleteCompulsoryEd
     let writtenReport := checked x.isSchool
       (x.dropoutIncompleteCompulsoryEd.and x.persuasionFailed)
     (unlawfulExpulsion, registerPersuade, writtenReport)⟩

theorem art28_expulsion_and_dropout_chain_iff (x : EducationRightInput) (hs : x.isSchool = .established) :
    ((educationRightAndDropoutReport.expected x).1 = .established ↔
      x.expelledOrDisguisedExpelled = .established ∧ x.authorizedByStateRules = .negated) ∧
    ((educationRightAndDropoutReport.expected x).1 = .negated ↔
      x.expelledOrDisguisedExpelled = .negated ∨ x.authorizedByStateRules = .established) := by
  simp [educationRightAndDropoutReport, hs, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_not_established_iff, FactStatus.not_eq_negated_iff]

/-! ## 第 29–32 条：反歧视建档帮扶与德智体美劳专项教育 -/

/-- 第 29 条反歧视、特需关爱与留守困境建档输入。 -/
@[legal_model] structure SchoolCareInput where
  isSchool : FactStatus
  discriminatedStudent : FactStatus
  hasFinancialOrDisabilityNeed : FactStatus
  providedSpecialCare : FactStatus
  leftBehindOrDistressed : FactStatus
  archivedAndAssisted : FactStatus

/-- 第 29 条：依次输出歧视违禁、困难/障碍学生关爱缺口、留守/困境学生建档帮扶缺口。 -/
@[legal_model] def nonDiscriminationAndSpecialCare :
    LegalModel (SchoolCareInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 29) "1"
       "学校应当关心、爱护未成年学生，不得因家庭、身体、心理、学习能力等情况歧视学生。对家庭困难、身心有障碍的学生，应当提供关爱；对行为异常、学习有困难的学生，应当耐心帮助。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 29) "2"
         "学校应当配合政府有关部门建立留守未成年学生、困境未成年学生的信息档案，开展关爱帮扶工作。",
        .relatedProvision, "第 2 款明确学校配合建立留守、困境未成年学生信息档案并帮扶。"⟩]
     methods := [.literal]
     conclusion := "分别审查禁止歧视、对困难或障碍学生的关爱义务以及对留守、困境学生的建档帮扶义务。"
     scopeNote := "未发现歧视不自动免除第 2 款建档帮扶义务。"
     externalFacts := ["学校身份、学生家庭/身心/留守/困境情形及学校实际作为。"] },
   fun x =>
     (checked x.isSchool x.discriminatedStudent,
      checked x.isSchool (x.hasFinancialOrDisabilityNeed.and x.providedSpecialCare.not),
      checked x.isSchool (x.leftBehindOrDistressed.and x.archivedAndAssisted.not))⟩

theorem art29_school_care_iff (x : SchoolCareInput) (hs : x.isSchool = .established) :
    nonDiscriminationAndSpecialCare.expected x = (.negated, .negated, .negated) ↔
      x.discriminatedStudent = .negated ∧
      (x.hasFinancialOrDisabilityNeed.and x.providedSpecialCare.not = .negated) ∧
      (x.leftBehindOrDistressed.and x.archivedAndAssisted.not = .negated) := by
  simp [nonDiscriminationAndSpecialCare, hs, checked]

/-- 第 30 条：学校根据身心发展特点开展四项指导教育（社会生活、心理健康、青春期、生命教育）。 -/
@[legal_model] def schoolPsychologicalAndLifeEducation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 30) "1"
       "学校应当根据未成年学生身心发展特点，进行社会生活指导、心理健康辅导、青春期教育和生命教育。"
     methods := [.literal]
     conclusion := "社会生活指导、心理健康辅导、青春期教育和生命教育四项教育内容并列，须依身心发展特点落实。"
     scopeNote := "适合年龄的性教育另见第 40 条第 2 款。"
     externalFacts := ["学校身份及四项教育活动开展事实。"] },
   fun isSchool socialLife mentalHealth puberty lifeEd =>
     checked isSchool (socialLife.and (mentalHealth.and (puberty.and lifeEd)))⟩

theorem art30_guidance_duties_iff (s a b c d : FactStatus) :
    (schoolPsychologicalAndLifeEducation.expected s a b c d = .established ↔
      s = .established ∧ a = .established ∧ b = .established ∧ c = .established ∧ d = .established) ∧
    (schoolPsychologicalAndLifeEducation.expected s a b c d = .negated ↔
      s = .established ∧ (a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated)) := by
  cases s <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第 31 条：学校组织与年龄相适应的日常生活、生产和服务性三类劳动教育。 -/
@[legal_model] def ageAppropriateLaborEducation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 31) "1"
       "学校应当组织未成年学生参加与其年龄相适应的日常生活劳动、生产劳动和服务性劳动，帮助未成年学生掌握必要的劳动知识和技能，养成良好的劳动习惯。"
     methods := [.literal]
     conclusion := "学校组织劳动教育须与学生年龄相适应，并覆盖日常生活、生产和服务性三类劳动。"
     scopeNote := "劳动教育不得违反第 61 条关于不得安排过重、有毒、有害劳动及危险作业的底线。"
     externalFacts := ["学校身份、年龄适配性及三类劳动组织事实。"] },
   fun isSchool ageFit daily productive service =>
     checked isSchool (ageFit.and (daily.and (productive.and service)))⟩

theorem art31_labor_education_iff (s f a b c : FactStatus) :
    (ageAppropriateLaborEducation.expected s f a b c = .established ↔
      s = .established ∧ f = .established ∧ a = .established ∧ b = .established ∧ c = .established) ∧
    (ageAppropriateLaborEducation.expected s f a b c = .negated ↔
      s = .established ∧ (f = .negated ∨ a = .negated ∨ b = .negated ∨ c = .negated)) := by
  cases s <;> cases f <;> cases a <;> cases b <;> cases c <;> decide

/-- 第 32 条：学校、幼儿园开展勤俭节约、反对浪费、珍惜粮食、文明饮食等宣传教育活动。 -/
@[legal_model] def frugalityAndGreenHabitsEducation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 32) "1"
       "学校、幼儿园应当开展勤俭节约、反对浪费、珍惜粮食、文明饮食等宣传教育活动，帮助未成年人树立浪费可耻、节约为荣的意识，养成文明健康、绿色环保的生活习惯。"
     methods := [.literal]
     conclusion := "学校和幼儿园均须开展反浪费、珍惜粮食与文明饮食宣传教育并引导绿色生活习惯。"
     scopeNote := "义务主体同时包含学校与幼儿园。"
     externalFacts := ["学校或幼儿园主体身份、宣传教育与习惯培养事实。"] },
   fun isSchoolOrKindergarten antiWasteCampaign greenHabits =>
     checked isSchoolOrKindergarten (antiWasteCampaign.and greenHabits)⟩

theorem art32_anti_waste_education_iff (k a g : FactStatus) :
    (frugalityAndGreenHabitsEducation.expected k a g = .established ↔
      k = .established ∧ a = .established ∧ g = .established) ∧
    (frugalityAndGreenHabitsEducation.expected k a g = .negated ↔
      k = .established ∧ (a = .negated ∨ g = .negated)) := by
  cases k <;> cases a <;> cases g <;> decide

/-! ## 第 33 条：作息保障、义务教育节假日补课禁令与学前去小学化 -/

/-- 第 33 条三款核验输入。 -/
@[legal_model] structure StudyRestInput where
  isSchool : FactStatus
  cooperatesAndProtectsRest : FactStatus
  occupiedHolidayOrVacation : FactStatus
  compulsoryEducationStage : FactStatus
  organizedCollectiveRemedialClass : FactStatus
  isKindergartenOrTrainingOrg : FactStatus
  preschoolMinor : FactStatus
  taughtPrimarySchoolCurriculum : FactStatus

/-- 第 33 条：依次输出（1）学习与休息保障履职、（2）占用节假日/休息日/寒暑假组织义务教育集体补课违禁、（3）幼儿园或校外培训机构对学龄前未成年人开展小学课程教育违禁。 -/
@[legal_model] def studyRestAndRemedialBan :
    LegalModel (StudyRestInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 33) "2"
       "学校不得占用国家法定节假日、休息日及寒暑假期，组织义务教育阶段的未成年学生集体补课，加重其学习负担。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 33) "1"
         "学校应当与未成年学生的父母或者其他监护人互相配合，合理安排未成年学生的学习时间，保障其休息、娱乐和体育锻炼的时间。",
        .relatedProvision, "第 1 款要求学校与监护人配合保障休息、娱乐和体育锻炼时间。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 33) "3"
         "幼儿园、校外培训机构不得对学龄前未成年人进行小学课程教育。",
        .relatedProvision, "第 3 款严禁幼儿园与校外培训机构对学龄前未成年人进行小学课程教育。"⟩]
     methods := [.literal]
     conclusion := "第 2 款集体补课禁令按原文严格限定于“义务教育阶段”未成年学生（不含普通高中阶段）；第 3 款小学化禁令同时约束幼儿园与校外培训机构。"
     scopeNote := "普通高中阶段假期补课是否受其他教育行政规范约束，不在本款文义直接范围之内。"
     externalFacts := ["学校/幼儿园/培训机构身份、是否属义务教育阶段、假期占用及集体补课或小学课程事实。"] },
   fun x =>
     let restOk := checked x.isSchool x.cooperatesAndProtectsRest
     let remedialBan := checked x.isSchool
       (x.occupiedHolidayOrVacation.and
         (x.compulsoryEducationStage.and x.organizedCollectiveRemedialClass))
     let preschoolBan := checked x.isKindergartenOrTrainingOrg
       (x.preschoolMinor.and x.taughtPrimarySchoolCurriculum)
     (restOk, remedialBan, preschoolBan)⟩

theorem art33_holiday_tutoring_and_preschool_iff (x : StudyRestInput)
    (hs : x.isSchool = .established) (hk : x.isKindergartenOrTrainingOrg = .established) :
    ((studyRestAndRemedialBan.expected x).2.1 = .established ↔
      x.occupiedHolidayOrVacation = .established ∧
      x.compulsoryEducationStage = .established ∧
      x.organizedCollectiveRemedialClass = .established) ∧
    ((studyRestAndRemedialBan.expected x).2.1 = .negated ↔
      x.occupiedHolidayOrVacation = .negated ∨
      x.compulsoryEducationStage = .negated ∨
      x.organizedCollectiveRemedialClass = .negated) ∧
    ((studyRestAndRemedialBan.expected x).2.2 = .established ↔
      x.preschoolMinor = .established ∧ x.taughtPrimarySchoolCurriculum = .established) ∧
    ((studyRestAndRemedialBan.expected x).2.2 = .negated ↔
      x.preschoolMinor = .negated ∨ x.taughtPrimarySchoolCurriculum = .negated) := by
  simp [studyRestAndRemedialBan, hs, hk, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-! ## 第 34–38 条：卫生保健、校园安全、校车、事故救护与反商业化 -/

/-- 第 34 条：学校、幼儿园提供必要卫生保健条件并协助卫生健康部门工作。 -/
@[legal_model] def schoolHygieneAndHealthcare :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 34) "1"
       "学校、幼儿园应当提供必要的卫生保健条件，协助卫生健康部门做好在校、在园未成年人的卫生保健工作。"
     methods := [.literal]
     conclusion := "提供必要卫生保健条件与协助卫生健康部门两项义务并存。"
     scopeNote := "卫生健康部门的疫苗接种与传染病防治指导职责另见第 90 条第 2 款。"
     externalFacts := ["学校或幼儿园身份、卫生保健条件配备与协助卫健部门事实。"] },
   fun isSchoolOrKindergarten providesConditions assistsHealthDept =>
     checked isSchoolOrKindergarten (providesConditions.and assistsHealthDept)⟩

theorem art34_hygiene_duty_iff (k c a : FactStatus) :
    (schoolHygieneAndHealthcare.expected k c a = .established ↔
      k = .established ∧ c = .established ∧ a = .established) ∧
    (schoolHygieneAndHealthcare.expected k c a = .negated ↔
      k = .established ∧ (c = .negated ∨ a = .negated)) := by
  cases k <;> cases c <;> cases a <;> decide

/-- 第 35 条校园安全三款输入。 -/
@[legal_model] structure CampusSafetyInput where
  isSchoolOrKindergarten : FactStatus
  safetySystemEducationFacilitiesGuards : FactStatus
  teachingInHazardousFacility : FactStatus
  arrangesCollectiveActivity : FactStatus
  protectsHealthPreventsInjury : FactStatus

/-- 第 35 条：依次输出（1）安全管理制度与安保配备履职、（2）危及安全校舍设施中开展教教活动违禁、（3）集体活动保护义务缺口。 -/
@[legal_model] def campusSafetyAndFacilityBan :
    LegalModel (CampusSafetyInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 35) "2"
       "学校、幼儿园不得在危及未成年人人身安全、身心健康的校舍和其他设施、场所中进行教育教学活动。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 35) "1"
         "学校、幼儿园应当建立安全管理制度，对未成年人进行安全教育，完善安保设施、配备安保人员，保障未成年人在校、在园期间的人身和财产安全。",
        .relatedProvision, "第 1 款规定校内安全管理制度与安保配备职责。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 35) "3"
         "学校、幼儿园安排未成年人参加文化娱乐、社会实践等集体活动，应当保护未成年人的身心健康，防止发生人身伤害事故。",
        .relatedProvision, "第 3 款规定集体活动的身心健康保护与防伤害职责。"⟩]
     methods := [.literal]
     conclusion := "日常安保制度建设不能抵消在危险校舍设施中开展教学的绝对禁令，集体活动亦独立承担防伤害职责。"
     scopeNote := "仅判定三款各自成立状态，不替代民事侵权责任份额认定。"
     externalFacts := ["学校或幼儿园身份、安保建设、校舍设施危险性及集体活动防护事实。"] },
   fun x =>
     (checked x.isSchoolOrKindergarten x.safetySystemEducationFacilitiesGuards,
      checked x.isSchoolOrKindergarten x.teachingInHazardousFacility,
      checked x.isSchoolOrKindergarten
        (x.arrangesCollectiveActivity.and x.protectsHealthPreventsInjury.not))⟩

theorem art35_campus_safety_three_tiers_iff (x : CampusSafetyInput) (hk : x.isSchoolOrKindergarten = .established) :
    campusSafetyAndFacilityBan.expected x = (.established, .negated, .negated) ↔
      x.safetySystemEducationFacilitiesGuards = .established ∧
      x.teachingInHazardousFacility = .negated ∧
      x.arrangesCollectiveActivity.and x.protectsHealthPreventsInjury.not = .negated := by
  simp [campusSafetyAndFacilityBan, hk, checked]

/-- 第 36 条校车安全管理五项义务输入。 -/
@[legal_model] structure SchoolBusSafetyInput where
  usesSchoolBus : FactStatus
  hasManagementSystem : FactStatus
  hasSafetyManager : FactStatus
  periodicBusInspection : FactStatus
  driverSafetyEducation : FactStatus
  minorRidingAndEmergencyTraining : FactStatus

/-- 第 36 条：使用校车的学校、幼儿园须同时履行五项校车安全管理义务。 -/
@[legal_model] def schoolBusSafetySystem : LegalModel (SchoolBusSafetyInput → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 36) "1"
       "使用校车的学校、幼儿园应当建立健全校车安全管理制度，配备安全管理人员，定期对校车进行安全检查，对校车驾驶人进行安全教育，并向未成年人讲解校车安全乘坐知识，培养未成年人校车安全事故应急处理技能。"
     methods := [.literal]
     conclusion := "使用校车即触发制度、安全员、定期检查、驾驶人教育与学生应急演练讲解五项累计义务。"
     scopeNote := "未使用校车的学校或幼儿园不触发本条义务。"
     externalFacts := ["是否使用校车及五项校车安全管理措施落实情况。"] },
   fun x =>
     checked x.usesSchoolBus
       (x.hasManagementSystem.and
         (x.hasSafetyManager.and
           (x.periodicBusInspection.and
             (x.driverSafetyEducation.and x.minorRidingAndEmergencyTraining))))⟩

theorem art36_school_bus_duty_iff (x : SchoolBusSafetyInput) (hb : x.usesSchoolBus = .established) :
    (schoolBusSafetySystem.expected x = .established ↔
      x.hasManagementSystem = .established ∧ x.hasSafetyManager = .established ∧
      x.periodicBusInspection = .established ∧ x.driverSafetyEducation = .established ∧
      x.minorRidingAndEmergencyTraining = .established) ∧
    (schoolBusSafetySystem.expected x = .negated ↔
      x.hasManagementSystem = .negated ∨ x.hasSafetyManager = .negated ∨
      x.periodicBusInspection = .negated ∨ x.driverSafetyEducation = .negated ∨
      x.minorRidingAndEmergencyTraining = .negated) := by
  simp [schoolBusSafetySystem, hb, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 37 条突发事件预案与人身伤害事故响应输入。 -/
@[legal_model] structure EmergencyInjuryInput where
  isSchoolOrKindergarten : FactStatus
  planFacilitiesAndPeriodicDrills : FactStatus
  injuryInCampusOrOrganizedActivity : FactStatus
  immediateRescue : FactStatus
  properHandling : FactStatus
  timelyGuardianNotice : FactStatus
  reportedToAuthorities : FactStatus

/-- 第 37 条：前项核验预案、设施与定期演练；后项核验校内或本校组织校外活动中发生人身伤害事故时的四项累计处置义务。 -/
@[legal_model] def emergencyPlanAndInjuryResponse :
    LegalModel (EmergencyInjuryInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 37) "2"
       "未成年人在校内、园内或者本校、本园组织的校外、园外活动中发生人身伤害事故的，学校、幼儿园应当立即救护，妥善处理，及时通知未成年人的父母或者其他监护人，并向有关部门报告。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 37) "1"
         "学校、幼儿园应当根据需要，制定应对自然灾害、事故灾难、公共卫生事件等突发事件和意外伤害的预案，配备相应设施并定期进行必要的演练。",
        .relatedProvision, "第 1 款规定突发事件和意外伤害预案、设施及演练义务。"⟩]
     methods := [.literal]
     conclusion := "校内、园内或本校本园组织的校外、园外活动发生人身伤害事故，必须同时完成立即救护、妥善处理、及时通知监护人并向有关部门报告四项义务。"
     scopeNote := "非本校本园组织的校外意外事故不直接触发本款处置路径。"
     externalFacts := ["学校或幼儿园身份、事故发生场所与组织归属及四项处置落实情况。"] },
   fun x =>
     let planOk := checked x.isSchoolOrKindergarten x.planFacilitiesAndPeriodicDrills
     let responseOk := checked (x.isSchoolOrKindergarten.and x.injuryInCampusOrOrganizedActivity)
       (x.immediateRescue.and
         (x.properHandling.and (x.timelyGuardianNotice.and x.reportedToAuthorities)))
     (planOk, responseOk)⟩

theorem art37_accident_response_iff (x : EmergencyInjuryInput)
    (hk : x.isSchoolOrKindergarten = .established)
    (hi : x.injuryInCampusOrOrganizedActivity = .established) :
    ((emergencyPlanAndInjuryResponse.expected x).2 = .established ↔
      x.immediateRescue = .established ∧ x.properHandling = .established ∧
      x.timelyGuardianNotice = .established ∧ x.reportedToAuthorities = .established) ∧
    ((emergencyPlanAndInjuryResponse.expected x).2 = .negated ↔
      x.immediateRescue = .negated ∨ x.properHandling = .negated ∨
      x.timelyGuardianNotice = .negated ∨ x.reportedToAuthorities = .negated) := by
  simp [emergencyPlanAndInjuryResponse, hk, hi, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 38 条：学校、幼儿园三项反商业化禁令（安排商业活动、推销或指定购买、与校外培训机构合作有偿辅导）。 -/
@[legal_model] def banCommercializationAndPaidTutoring :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 38) "1"
       "学校、幼儿园不得安排未成年人参加商业性活动，不得向未成年人及其父母或者其他监护人推销或者要求其购买指定的商品和服务。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 38) "2"
         "学校、幼儿园不得与校外培训机构合作为未成年人提供有偿课程辅导。",
        .relatedProvision, "第 2 款严禁与校外培训机构合作为未成年人提供有偿课程辅导。"⟩]
     methods := [.literal]
     conclusion := "安排商业性活动、推销或强制指定购买商品服务、与校外培训机构合作提供有偿课程辅导三者满足其一即构成违反。"
     scopeNote := "仅判定学校或幼儿园违禁行为是否成立。"
     externalFacts := ["学校或幼儿园身份及三类商业化行为客观事实。"] },
   fun isSchoolOrKindergarten commercialActivity tiedSales paidTutoringCoop =>
     checked isSchoolOrKindergarten
       (commercialActivity.or (tiedSales.or paidTutoringCoop))⟩

theorem art38_commercial_ban_iff (k a b c : FactStatus) (hk : k = .established) :
    (banCommercializationAndPaidTutoring.expected k a b c = .established ↔
      a = .established ∨ b = .established ∨ c = .established) ∧
    (banCommercializationAndPaidTutoring.expected k a b c = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated) := by
  simp [banCommercializationAndPaidTutoring, hk, checked,
    factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第 39–41 条：学生欺凌防控、性侵害零隐瞒报告与参照适用 -/

/-- 第 39 条学生欺凌三款处置输入。 -/
@[legal_model] structure BullyingHandlingInput where
  isSchool : FactStatus
  hasPreventionSystemAndTraining : FactStatus
  bullyingOccurred : FactStatus
  stoppedAndNotifiedBothParentsAndGuided : FactStatus
  seriousBullying : FactStatus
  concealed : FactStatus
  reportedToPoliceAndEducation : FactStatus

/-- 第 39 条：依次输出（1）防控与培训制度履职、（2）一般欺凌立即制止通知辅导履职、（3）严重欺凌隐瞒或未报公安教育部门的违背。 -/
@[legal_model] def schoolBullyingPreventionAndReport :
    LegalModel (BullyingHandlingInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 39) "3"
       "对实施欺凌的未成年学生，学校应当根据欺凌行为的性质和程度，依法加强管教。对严重的欺凌行为，学校不得隐瞒，应当及时向公安机关、教育行政部门报告，并配合相关部门依法处理。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 39) "1"
         "学校应当建立学生欺凌防控工作制度，对教职员工、学生等开展防治学生欺凌的教育和培训。",
        .relatedProvision, "第 1 款要求建立学生欺凌防控工作制度并开展教育培训。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 39) "2"
         "学校对学生欺凌行为应当立即制止，通知实施欺凌和被欺凌未成年学生的父母或者其他监护人参与欺凌行为的认定和处理；对相关未成年学生及时给予心理辅导、教育和引导；对相关未成年学生的父母或者其他监护人给予必要的家庭教育指导。",
        .relatedProvision, "第 2 款要求立即制止、通知双方监护人参与认定处理并提供心理与家庭教育指导。"⟩]
     methods := [.literal]
     conclusion := "一般学生欺凌触发立即制止、通知双方家长及心理家庭指导；达到“严重”程度时触发不得隐瞒并及时向公安机关和教育行政部门报告的双部门报告义务。"
     scopeNote := "学生欺凌的定义依第 130 条第 3 项确定；违反本条明确纳入第 119 条处罚范围。"
     externalFacts := ["学校身份、欺凌发生及严重程度、是否隐瞒及报告对象。"] },
   fun x =>
     let sysOk := checked x.isSchool x.hasPreventionSystemAndTraining
     let handleOk := checked (x.isSchool.and x.bullyingOccurred)
       x.stoppedAndNotifiedBothParentsAndGuided
     let seriousReportBreach := checked (x.isSchool.and x.seriousBullying)
       (x.concealed.or x.reportedToPoliceAndEducation.not)
     (sysOk, handleOk, seriousReportBreach)⟩

theorem art39_bullying_escalation_iff (x : BullyingHandlingInput)
    (hs : x.isSchool = .established) (hser : x.seriousBullying = .established) :
    ((schoolBullyingPreventionAndReport.expected x).2.2 = .established ↔
      x.concealed = .established ∨ x.reportedToPoliceAndEducation = .negated) ∧
    ((schoolBullyingPreventionAndReport.expected x).2.2 = .negated ↔
      x.concealed = .negated ∧ x.reportedToPoliceAndEducation = .established) := by
  simp [schoolBullyingPreventionAndReport, hs, hser, checked,
    FactStatus.and, factStatus_or_established_iff, FactStatus.or_eq_negated_iff,
    factStatus_not_established_iff, FactStatus.not_eq_negated_iff]

/-- 第 40 条预防性侵害、性骚扰及零隐瞒报告输入。 -/
@[legal_model] structure SexualHarmPreventionInput where
  isSchoolOrKindergarten : FactStatus
  hasPreventionSystem : FactStatus
  conductsAgeAppropriateSexEd : FactStatus
  sexualAssaultOrHarassmentOccurred : FactStatus
  concealed : FactStatus
  reportedToPoliceAndEducation : FactStatus
  tookVictimProtectiveMeasures : FactStatus

/-- 第 40 条：性侵害、性骚扰案件无“严重”门槛，一经发生即绝对不得隐瞒且须及时向公安与教育部门报告并采取被害人保护措施。 -/
@[legal_model] def sexualAssaultPreventionAndReport :
    LegalModel (SexualHarmPreventionInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 40) "1"
       "学校、幼儿园应当建立预防性侵害、性骚扰未成年人工作制度。对性侵害、性骚扰未成年人等违法犯罪行为，学校、幼儿园不得隐瞒，应当及时向公安机关、教育行政部门报告，并配合相关部门依法处理。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 40) "2"
         "学校、幼儿园应当对未成年人开展适合其年龄的性教育，提高未成年人防范性侵害、性骚扰的自我保护意识和能力。对遭受性侵害、性骚扰的未成年人，学校、幼儿园应当及时采取相关的保护措施。",
        .relatedProvision, "第 2 款要求开展适龄性教育并对遭受侵害的未成年人及时采取保护措施。"⟩]
     methods := [.literal]
     conclusion := "与第 39 条第 3 款对学生欺凌设置“严重”报告门槛不同，本条对一切性侵害、性骚扰违法犯罪均实行零门槛不得隐瞒与双部门及时报告。"
     scopeNote := "第 119 条漏列第 40 条的罚则衔接不对称问题另见缺陷分析模块。"
     externalFacts := ["学校或幼儿园身份、制度及性教育落实、性侵害性骚扰事实及报告保护措施。"] },
   fun x =>
     let preventionOk := checked x.isSchoolOrKindergarten
       (x.hasPreventionSystem.and x.conductsAgeAppropriateSexEd)
     let incidentBreach := checked
       (x.isSchoolOrKindergarten.and x.sexualAssaultOrHarassmentOccurred)
       (x.concealed.or
         (x.reportedToPoliceAndEducation.not.or x.tookVictimProtectiveMeasures.not))
     (preventionOk, incidentBreach)⟩

theorem art40_sexual_harm_zero_concealment_iff (x : SexualHarmPreventionInput)
    (hk : x.isSchoolOrKindergarten = .established)
    (ho : x.sexualAssaultOrHarassmentOccurred = .established) :
    ((sexualAssaultPreventionAndReport.expected x).2 = .established ↔
      x.concealed = .established ∨
      x.reportedToPoliceAndEducation = .negated ∨
      x.tookVictimProtectiveMeasures = .negated) ∧
    ((sexualAssaultPreventionAndReport.expected x).2 = .negated ↔
      x.concealed = .negated ∧
      x.reportedToPoliceAndEducation = .established ∧
      x.tookVictimProtectiveMeasures = .established) := by
  simp [sexualAssaultPreventionAndReport, hk, ho, checked,
    FactStatus.and, factStatus_or_established_iff, FactStatus.or_eq_negated_iff,
    factStatus_not_established_iff, FactStatus.not_eq_negated_iff]

/-- 第 41 条明列参照适用第三章规定的机构类别。 -/
@[legal_model, legal_non_action] inductive ReferenceCareAgency where
  | infantCare | earlyEducation | offCampusTraining | offCampusDaycare | otherSimilarAgency
  deriving DecidableEq, Repr

@[legal_model] def referenceCareAgencies : LegalModel (List ReferenceCareAgency) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 41) "1"
       "婴幼儿照护服务机构、早期教育服务机构、校外培训机构、校外托管机构等应当参照本章有关规定，根据不同年龄阶段未成年人的成长特点和规律，做好未成年人保护工作。"
     methods := [.literal]
     conclusion := "四类明列校外及婴幼儿机构与其他同类机构均须按年龄阶段成长特点参照适用第三章保护规定。"
     scopeNote := "“等”所涉其他机构须结合其对未成年人承担的照护、教育或托管属性具体核定。" },
   [.infantCare, .earlyEducation, .offCampusTraining, .offCampusDaycare, .otherSimilarAgency]⟩

@[legal_model] def referenceCareAgenciesMapping :
    LegalModel.EnumerationMapping referenceCareAgencies where
  entries := [("婴幼儿照护服务机构", [.infantCare]),
              ("早期教育服务机构", [.earlyEducation]),
              ("校外培训机构", [.offCampusTraining]),
              ("校外托管机构", [.offCampusDaycare]),
              ("等", [.otherSimilarAgency])]

/-- 第 41 条：相关校外及婴幼儿服务机构按不同年龄阶段特点参照适用第三章规定。 -/
@[legal_model] def referenceApplicationToCareAgencies :
    LegalModel ((ReferenceCareAgency → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := referenceCareAgencies.reading.source
     methods := [.literal]
     conclusion := "属于第 41 条所列或同类机构者，即触发参照第三章做好未成年人保护工作的法定要求。"
     scopeNote := "参照适用须结合各年龄阶段成长特点与机构实际职能，不机械等同于普通中小学的全部学籍制度。"
     externalFacts := ["机构类别归属及参照保护履职事实。"] },
   fun agencyCat compliesWithChapter3 =>
     checked (anyOf referenceCareAgencies.expected agencyCat) compliesWithChapter3⟩

theorem art41_reference_scope_iff (a : ReferenceCareAgency → FactStatus) (c : FactStatus) :
    (referenceApplicationToCareAgencies.expected a c = .established ↔
      (anyOf referenceCareAgencies.expected a = .established) ∧ c = .established) ∧
    (referenceApplicationToCareAgencies.expected a c = .negated ↔
      (anyOf referenceCareAgencies.expected a = .established) ∧ c = .negated) := by
  cases h : anyOf referenceCareAgencies.expected a <;>
    simp [referenceApplicationToCareAgencies, checked, h]

end CnLaw.Semantics.Social.MinorsProtectionLaw.SchoolProtection
