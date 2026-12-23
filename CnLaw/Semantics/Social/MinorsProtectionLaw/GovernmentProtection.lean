import CnLaw.Semantics.Social.MinorsProtectionLaw.Editions

/-!
# 《中华人民共和国未成年人保护法》第六章 政府保护（第 81–91、95–99 条）

本模块形式化《中华人民共和国未成年人保护法》（2024-04-26 第二次修正版）第六章政府保护的
全部 16 个未覆盖条文（第 92、93、94 条民政临时监护与长期监护已由
`CnLaw.Semantics.Social.MinorsProtection.Safeguards` 建模，本模块严守零冲突隔离边界）：
- 县级以上内设机构/专人与乡镇街道未成年人保护工作站设置（第 81 条）；
- 家庭教育指导纳入公共服务体系（第 82 条）、受教育权保障与教育行政部门责令辍学复学（第 83 条）；
- 托育学前发展与保教培训（第 84 条）、职业教育与技能培训保障（第 85 条）；
- 残疾未成年人随班就读普通教育与特殊教育双轨安置标准（第 86 条）；
- 校园安全监管与应急协调（第 87 条）、校园周边治安交通秩序与监控设施（第 88 条）、活动场所建设、假期开放与反侵占（第 89 条）；
- 卫生保健、疫苗接种与教育/卫健两部门心理健康分工（第 90 条）、困境未成年人五项基本需要分类保障（第 91 条）；
- 长期监护未成年人收养评估与收养成立后民政监护终止（第 95 条）、多部门配合与救助福利机构设立（第 96 条）；
- 全国统一未成年人保护热线（第 97 条）、违法犯罪人员信息免费查询系统（第 98 条）及社会组织与社工培育（第 99 条）。
-/

namespace CnLaw.Semantics.Social.MinorsProtectionLaw.GovernmentProtection

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Social.MinorsProtectionLaw

/-! ## 第 81–85 条：政府机构工作站、家庭教育公共服务与教育发展 -/

/-- 第 81 条县级以上协调职能部门与乡镇街道工作站设置输入。 -/
@[legal_model] structure GovtWorkstationInput where
  isCountyCoordFunctionalDept : FactStatus
  designatedInternalUnitOrStaff : FactStatus
  isTownshipOrSubdistrict : FactStatus
  establishedWorkstationOrStaff : FactStatus
  guidesCommitteeDedicatedPost : FactStatus

/-- 第 81 条：前项核验县级以上协调机制具体工作职能部门明确内设机构或专人；后项核验乡镇政府/街道办设立工作站或专人并指导居村委会设专人专岗。 -/
@[legal_model] def governmentInstitutionsAndWorkstations :
    LegalModel (GovtWorkstationInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 81) "1"
       "县级以上人民政府承担未成年人保护协调机制具体工作的职能部门应当明确相关内设机构或者专门人员，负责承担未成年人保护工作。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 81) "2"
         "乡镇人民政府和街道办事处应当设立未成年人保护工作站或者指定专门人员，及时办理未成年人相关事务；支持、指导居民委员会、村民委员会设立专人专岗，做好未成年人保护工作。",
        .relatedProvision, "第 2 款明确乡镇政府与街道办设立工作站或指定专门人员并指导居村委会。"⟩]
     methods := [.literal, .historical]
     conclusion := "两款按政府层级分设机构人员保障要求：县级以上明确内设机构或专人，乡镇与街道设立工作站或专人并指导居村委会。"
     scopeNote := "第 1 款仍沿用“未成年人保护协调机制”措辞，与 2024-04-26 修改后第 9 条“负责妇女儿童工作的机构”之间的条文锚点漂移详见缺陷分析模块。"
     externalFacts := ["政府机关层级属性、内设机构/工作站/专人配置及对居村委会指导事实。"] },
   fun x =>
     (checked x.isCountyCoordFunctionalDept x.designatedInternalUnitOrStaff,
      checked x.isTownshipOrSubdistrict
        (x.establishedWorkstationOrStaff.and x.guidesCommitteeDedicatedPost))⟩

theorem art81_tier_staffing_iff (x : GovtWorkstationInput)
    (ht : x.isTownshipOrSubdistrict = .established) :
    ((governmentInstitutionsAndWorkstations.expected x).2 = .established ↔
      x.establishedWorkstationOrStaff = .established ∧
      x.guidesCommitteeDedicatedPost = .established) ∧
    ((governmentInstitutionsAndWorkstations.expected x).2 = .negated ↔
      x.establishedWorkstationOrStaff = .negated ∨
      x.guidesCommitteeDedicatedPost = .negated) := by
  simp [governmentInstitutionsAndWorkstations, ht, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 82 条：各级政府将家庭教育指导服务纳入城乡公共服务体系并宣传鼓励社会力量开展。 -/
@[legal_model] def familyEducationPublicService :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 82) "1"
       "各级人民政府应当将家庭教育指导服务纳入城乡公共服务体系，开展家庭教育知识宣传，鼓励和支持有关人民团体、企业事业单位、社会组织开展家庭教育指导服务。"
     methods := [.literal]
     conclusion := "纳入城乡公共服务体系、开展知识宣传与鼓励支持社会力量三项职责并列。"
     scopeNote := "适用主体为各级人民政府。"
     externalFacts := ["公共服务体系纳入、知识宣传与社会力量鼓励支持落实情况。"] },
   fun inPublicService conductsPublicity supportsSocialProviders =>
     inPublicService.and (conductsPublicity.and supportsSocialProviders)⟩

theorem art82_family_education_service_iff (a b c : FactStatus) :
    (familyEducationPublicService.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (familyEducationPublicService.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第 83 条：前项为各级政府保障一般及留守困境残疾未成年人受教育权；后项为教育行政部门对未完成义务教育辍学者责令监护人送校的强制履职。 -/
@[legal_model] def compulsoryEducationAndDropoutOrder :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 83) "2"
       "对尚未完成义务教育的辍学未成年学生，教育行政部门应当责令父母或者其他监护人将其送入学校接受义务教育。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 83) "1"
         "各级人民政府应当保障未成年人受教育的权利，并采取措施保障留守未成年人、困境未成年人、残疾未成年人接受义务教育。",
        .relatedProvision, "第 1 款要求各级政府特别保障留守、困境、残疾未成年人接受义务教育。"⟩]
     methods := [.literal]
     conclusion := "面对尚未完成义务教育的辍学未成年学生，教育行政部门负有责令父母或其他监护人送其复学的法定职责，与第 28 条第 2 款学校劝返报告衔接。"
     scopeNote := "仅判定政府及教育行政部门法定职责触发，不直接替代对监护人的治安或诉讼追责。"
     externalFacts := ["一般与特殊群体受教育权保障、教育行政部门主体、尚未完成义务教育辍学及责令送学事实。"] },
   fun generalAndSpecialEdGuaranteed isEducationDept incompleteCompulsoryDropout orderedGuardianReturn =>
     (generalAndSpecialEdGuaranteed,
      checked (isEducationDept.and incompleteCompulsoryDropout) orderedGuardianReturn)⟩

theorem art83_dropout_enforcement_iff (g e d o : FactStatus)
    (he : e = .established) (hd : d = .established) :
    ((compulsoryEducationAndDropoutOrder.expected g e d o).2 = .established ↔ o = .established) ∧
    ((compulsoryEducationAndDropoutOrder.expected g e d o).2 = .negated ↔ o = .negated) := by
  simp [compulsoryEducationAndDropoutOrder, he, hd, checked, FactStatus.and]

/-- 第 84 条：各级政府发展托育学前并支持社会力量兴办，县级以上地方政府培养培训保教人员。 -/
@[legal_model] def childcarePreschoolAndTraining :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 84) "1"
       "各级人民政府应当发展托育、学前教育事业，办好婴幼儿照护服务机构、幼儿园，支持社会力量依法兴办母婴室、婴幼儿照护服务机构、幼儿园。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 84) "2"
         "县级以上地方人民政府及其有关部门应当培养和培训婴幼儿照护服务机构、幼儿园的保教人员，提高其职业道德素质和业务能力。",
        .relatedProvision, "第 2 款将保教人员培养培训职责赋予县级以上地方人民政府及其有关部门。"⟩]
     methods := [.literal]
     conclusion := "第 1 款适用于各级政府，第 2 款保教人员培养培训职责限定为县级以上地方人民政府及其有关部门。"
     scopeNote := "乡镇人民政府不承担第 2 款法定培训职责。"
     externalFacts := ["托育学前事业支持落实、政府层级是否达县级以上及保教人员培训情况。"] },
   fun developsChildcareAndSupportsSocial isCountyOrAboveLocal trainsCareStaff =>
     (developsChildcareAndSupportsSocial, checked isCountyOrAboveLocal trainsCareStaff)⟩

theorem art84_childcare_development_iff (d c t : FactStatus) :
    childcarePreschoolAndTraining.expected d c t = (.established, .established) ↔
      d = .established ∧ c = .established ∧ t = .established := by
  cases d <;> cases c <;> cases t <;> decide

/-- 第 85 条：各级政府发展职业教育、保障未成年人接受职业教育或技能培训并鼓励社会力量提供培训。 -/
@[legal_model] def vocationalEducationSupport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 85) "1"
       "各级人民政府应当发展职业教育，保障未成年人接受职业教育或者职业技能培训，鼓励和支持人民团体、企业事业单位、社会组织为未成年人提供职业技能培训服务。"
     methods := [.literal]
     conclusion := "发展职业教育、保障接受职教或技能培训与鼓励社会力量参与三要素并列。"
     scopeNote := "具体职业技能培训不得违背第 61 条未成年工与童工保护底线。"
     externalFacts := ["职业教育发展、接受途径保障及社会力量培训支持事实。"] },
   fun developsVocEd guaranteesAccess supportsSocialTraining =>
     developsVocEd.and (guaranteesAccess.and supportsSocialTraining)⟩

theorem art85_vocational_education_iff (a b c : FactStatus) :
    (vocationalEducationSupport.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (vocationalEducationSupport.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

/-! ## 第 86–91 条：残疾教育双轨安置、校园与周边安全、卫生心理分工与分类保障 -/

/-- 第 86 条残疾未成年人双轨安置输入。 -/
@[legal_model] structure DisabilityEducationInput where
  isDisabledMinor : FactStatus
  capableOfOrdinaryEducation : FactStatus
  canAdaptToCampusLife : FactStatus
  specialSchoolConditionsGuaranteed : FactStatus

/-- 第 86 条：依次输出（1）应就近保障普通学校/幼儿园融合教育、（2）应保障在特殊教育学校/幼儿园接受学前、义务及职业教育、（3）特殊教育办学条件保障。 -/
@[legal_model] def disabledMinorInclusiveVsSpecialEducation :
    LegalModel (DisabilityEducationInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 86) "1"
       "各级人民政府应当保障具有接受普通教育能力、能适应校园生活的残疾未成年人就近在普通学校、幼儿园接受教育；保障不具有接受普通教育能力的残疾未成年人在特殊教育学校、幼儿园接受学前教育、义务教育和职业教育。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 86) "2"
         "各级人民政府应当保障特殊教育学校、幼儿园的办学、办园条件，鼓励和支持社会力量举办特殊教育学校、幼儿园。",
        .relatedProvision, "第 2 款要求保障特殊教育学校、幼儿园办学条件并鼓励社会力量举办。"⟩]
     methods := [.literal]
     conclusion := "同时具备接受普通教育能力且能适应校园生活者，就近入普通学校/幼儿园；不具有接受普通教育能力者，入特殊教育学校/幼儿园。注意：具备普通教育能力但暂不能适应校园生活的情形在两句字面之间形成待评估边界，模型忠实保留双方未触发状态而不强行推定。"
     scopeNote := "遵守反隐藏冲突铁律，不擅自将“不能适应校园生活”硬归为“不具有接受普通教育能力”。"
     externalFacts := ["残疾未成年人身份、普通教育能力评估、校园生活适应性评估及特教办学条件。"] },
   fun x =>
     let ordinaryTrack := checked x.isDisabledMinor
       (x.capableOfOrdinaryEducation.and x.canAdaptToCampusLife)
     let specialTrack := checked x.isDisabledMinor x.capableOfOrdinaryEducation.not
     (ordinaryTrack, specialTrack, x.specialSchoolConditionsGuaranteed)⟩

theorem art86_disability_placement_partition_iff (x : DisabilityEducationInput)
    (hd : x.isDisabledMinor = .established) :
    ((disabledMinorInclusiveVsSpecialEducation.expected x).1 = .established ↔
      x.capableOfOrdinaryEducation = .established ∧ x.canAdaptToCampusLife = .established) ∧
    ((disabledMinorInclusiveVsSpecialEducation.expected x).1 = .negated ↔
      x.capableOfOrdinaryEducation = .negated ∨ x.canAdaptToCampusLife = .negated) ∧
    ((disabledMinorInclusiveVsSpecialEducation.expected x).2.1 = .established ↔
      x.capableOfOrdinaryEducation = .negated) ∧
    ((disabledMinorInclusiveVsSpecialEducation.expected x).2.1 = .negated ↔
      x.capableOfOrdinaryEducation = .established) := by
  simp [disabledMinorInclusiveVsSpecialEducation, hd, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_not_established_iff, FactStatus.not_eq_negated_iff]

/-- 第 87 条：地方政府及有关部门保障校园安全、监督指导责任落实并建立突发事件报告处置协调机制。 -/
@[legal_model] def campusSafetyOversight :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 87) "1"
       "地方人民政府及其有关部门应当保障校园安全，监督、指导学校、幼儿园等单位落实校园安全责任，建立突发事件的报告、处置和协调机制。"
     methods := [.literal]
     conclusion := "保障校园安全、督导单位落实责任与建立突发事件报告处置协调机制三项义务并存。"
     scopeNote := "与第 35、37 条学校自身安全及应急义务相衔接。"
     externalFacts := ["校园安全保障、督导检查与突发事件协调机制建设事实。"] },
   fun safeguardsCampus supervisesUnits hasEmergencyMechanism =>
     safeguardsCampus.and (supervisesUnits.and hasEmergencyMechanism)⟩

theorem art87_campus_oversight_iff (a b c : FactStatus) :
    (campusSafetyOversight.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (campusSafetyOversight.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第 88 条：公安机关和其他有关部门维护校园周边治安和交通秩序、设置监控与交通安全设施。 -/
@[legal_model] def campusPerimeterSecurityAndTraffic :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 88) "1"
       "公安机关和其他有关部门应当依法维护校园周边的治安和交通秩序，设置监控设备和交通安全设施，预防和制止侵害未成年人的违法犯罪行为。"
     methods := [.literal]
     conclusion := "治安交通秩序维护、监控与交通安全设施设置及违法犯罪预防制止三要件并列。"
     scopeNote := "义务主体为公安机关及其他有关部门。"
     externalFacts := ["主体身份、治安交通秩序维护、监控及交通设施配备与防控履职事实。"] },
   fun isPoliceOrRelevantDept maintainsOrder installsSurveillanceAndTraffic preventsCrimes =>
     checked isPoliceOrRelevantDept
       (maintainsOrder.and (installsSurveillanceAndTraffic.and preventsCrimes))⟩

theorem art88_perimeter_security_iff (p o i c : FactStatus) :
    (campusPerimeterSecurityAndTraffic.expected p o i c = .established ↔
      p = .established ∧ o = .established ∧ i = .established ∧ c = .established) ∧
    (campusPerimeterSecurityAndTraffic.expected p o i c = .negated ↔
      p = .established ∧ (o = .negated ∨ i = .negated ∨ c = .negated)) := by
  cases p <;> cases o <;> cases i <;> cases c <;> decide

/-- 第 89 条：地方政府三款职责——建设改善活动场所、鼓励学校假期开放文体设施、防止侵占破坏未成年人活动场地房屋设施。 -/
@[legal_model] def activityVenuesHolidayOpeningAndAntiEncroachment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 89) "3"
       "地方人民政府应当采取措施，防止任何组织或者个人侵占、破坏学校、幼儿园、婴幼儿照护服务机构等未成年人活动场所的场地、房屋和设施。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 89) "1"
         "地方人民政府应当建立和改善适合未成年人的活动场所和设施，支持公益性未成年人活动场所和设施的建设和运行，鼓励社会力量兴办适合未成年人的活动场所和设施，并加强管理。",
        .relatedProvision, "第 1 款要求建设改善并支持公益性未成年人活动场所。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 89) "2"
         "地方人民政府应当采取措施，鼓励和支持学校在国家法定节假日、休息日及寒暑假期将文化体育设施对未成年人免费或者优惠开放。",
        .relatedProvision, "第 2 款鼓励支持学校在法定节假日、休息日与寒暑假免费或优惠开放文体设施。"⟩]
     methods := [.literal]
     conclusion := "活动场所建设支持、假期校园文体设施开放鼓励与防止侵占破坏三款并列构成地方政府场地保护体系。"
     scopeNote := "第 2 款校园设施开放须同时兼顾校园安全管理。"
     externalFacts := ["活动场所建设支持、假期开放支持措施及防侵占破坏措施落实情况。"] },
   fun buildsVenues encouragesHolidaySchoolAccess preventsEncroachment =>
     buildsVenues.and (encouragesHolidaySchoolAccess.and preventsEncroachment)⟩

theorem art89_venue_protection_iff (a b c : FactStatus) :
    (activityVenuesHolidayOpeningAndAntiEncroachment.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (activityVenuesHolidayOpeningAndAntiEncroachment.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第 90 条卫生保健、疫苗接种与教育/卫健心理健康分工输入。 -/
@[legal_model] structure HealthAndMentalSplitInput where
  govtNutritionAndHealthService : FactStatus
  healthDeptVaccinationDiseaseAndSchoolHygiene : FactStatus
  educationDeptMentalEdAndEarlyDetection : FactStatus
  healthDeptTherapyCrisisAndDisorderTreatment : FactStatus

/-- 第 90 条：分别核验（1）一般卫生营养服务与卫健部门疫苗传染病防治、（2）教育行政部门心理健康教育与早期发现、（3）卫健部门心理治疗、危机干预与精神障碍诊疗。 -/
@[legal_model] def healthVaccinationAndMentalHealthSplit :
    LegalModel (HealthAndMentalSplitInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 90) "3"
       "教育行政部门应当加强未成年人的心理健康教育，建立未成年人心理问题的早期发现和及时干预机制。卫生健康部门应当做好未成年人心理治疗、心理危机干预以及精神障碍早期识别和诊断治疗等工作。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 90) "1"
         "各级人民政府及其有关部门应当对未成年人进行卫生保健和营养指导，提供卫生保健服务。",
        .relatedProvision, "第 1 款明确各级政府卫生保健与营养指导职责。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 90) "2"
         "卫生健康部门应当依法对未成年人的疫苗预防接种进行规范，防治未成年人常见病、多发病，加强传染病防治和监督管理，做好伤害预防和干预，指导和监督学校、幼儿园、婴幼儿照护服务机构开展卫生保健工作。",
        .relatedProvision, "第 2 款明确卫健部门疫苗接种、传染病防治与校园卫生督导职责。"⟩]
     methods := [.literal]
     conclusion := "第 3 款在心理健康领域清晰划分教育行政部门（心理教育与早期发现及时干预）与卫生健康部门（临床心理治疗、危机干预与精神障碍诊断治疗）的法定职权边界。"
     scopeNote := "防止将医疗诊疗职责错归教育部门或将校内预防机制错推卫健部门。"
     externalFacts := ["各级政府、教育行政部门与卫生健康部门各自履职事实。"] },
   fun x =>
     (x.govtNutritionAndHealthService.and x.healthDeptVaccinationDiseaseAndSchoolHygiene,
      x.educationDeptMentalEdAndEarlyDetection,
      x.healthDeptTherapyCrisisAndDisorderTreatment)⟩

theorem art90_health_education_competence_iff (x : HealthAndMentalSplitInput) :
    healthVaccinationAndMentalHealthSplit.expected x = (.established, .established, .established) ↔
      x.govtNutritionAndHealthService = .established ∧
      x.healthDeptVaccinationDiseaseAndSchoolHygiene = .established ∧
      x.educationDeptMentalEdAndEarlyDetection = .established ∧
      x.healthDeptTherapyCrisisAndDisorderTreatment = .established := by
  simp [healthVaccinationAndMentalHealthSplit, FactStatus.and_eq_established_iff, and_assoc]

/-- 第 91 条困境未成年人五项基本需要分类保障输入。 -/
@[legal_model] structure DistressedMinorSupportInput where
  isDistressedMinor : FactStatus
  lifeNeedMet : FactStatus
  educationNeedMet : FactStatus
  safetyNeedMet : FactStatus
  medicalRehabNeedMet : FactStatus
  housingNeedMet : FactStatus

/-- 第 91 条：对困境未成年人实施分类保障，满足生活、教育、安全、医疗康复、住房五方面基本需要。 -/
@[legal_model] def classifiedSupportForDistressedMinors :
    LegalModel (DistressedMinorSupportInput → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 91) "1"
       "各级人民政府及其有关部门对困境未成年人实施分类保障，采取措施满足其生活、教育、安全、医疗康复、住房等方面的基本需要。"
     methods := [.literal]
     conclusion := "困境未成年人分类保障须覆盖生活、教育、安全、医疗康复、住房五项基本需要。"
     scopeNote := "仅核验五项基本需要满足完整性，具体补贴标准按地方及民政配套办法确定。"
     externalFacts := ["困境未成年人认定及五项基本保障落实情况。"] },
   fun x =>
     checked x.isDistressedMinor
       (x.lifeNeedMet.and
         (x.educationNeedMet.and
           (x.safetyNeedMet.and (x.medicalRehabNeedMet.and x.housingNeedMet))))⟩

theorem art91_classified_support_iff (x : DistressedMinorSupportInput)
    (hd : x.isDistressedMinor = .established) :
    (classifiedSupportForDistressedMinors.expected x = .established ↔
      x.lifeNeedMet = .established ∧ x.educationNeedMet = .established ∧
      x.safetyNeedMet = .established ∧ x.medicalRehabNeedMet = .established ∧
      x.housingNeedMet = .established) ∧
    (classifiedSupportForDistressedMinors.expected x = .negated ↔
      x.lifeNeedMet = .negated ∨ x.educationNeedMet = .negated ∨
      x.safetyNeedMet = .negated ∨ x.medicalRehabNeedMet = .negated ∨
      x.housingNeedMet = .negated) := by
  simp [classifiedSupportForDistressedMinors, hd, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-! ## 第 95–99 条：长期监护收养终止、部门配合、保护热线、免费查询系统与社工培育 -/

/-- 第 95 条：民政部门经收养评估后可将长期监护未成年人交符合条件申请人收养；收养关系成立后，民政监护关系终止。 -/
@[legal_model] def adoptionAssessmentAndGuardianshipTermination :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 95) "1"
       "民政部门进行收养评估后，可以依法将其长期监护的未成年人交由符合条件的申请人收养。收养关系成立后，民政部门与未成年人的监护关系终止。"
     methods := [.literal]
     conclusion := "前项核验送养前置三要件（民政长期监护状态、完成收养评估、申请人符合法定条件）；后项明确收养关系成立即终止民政部门监护关系。"
     scopeNote := "临时监护（第 92–93 条）未成年人不直接适用本条送养路径，须先满足长期监护法定事由。"
     externalFacts := ["是否处于民政长期监护、是否已完成收养评估、申请人资格及收养关系登记成立状态。"] },
   fun underLongTermGuardianship assessmentCompleted applicantQualified adoptionEstablished =>
     (underLongTermGuardianship.and (assessmentCompleted.and applicantQualified),
      checked underLongTermGuardianship adoptionEstablished)⟩

theorem art95_adoption_terminates_guardianship_iff (l a q e : FactStatus)
    (hl : l = .established) :
    adoptionAssessmentAndGuardianshipTermination.expected l a q e = (.established, .established) ↔
      a = .established ∧ q = .established ∧ e = .established := by
  simp [adoptionAssessmentAndGuardianshipTermination, hl, checked,
    FactStatus.and_eq_established_iff, and_assoc]

/-- 第 96 条：民政承担临时或长期监护时四部门协同配合，且县级以上政府及民政设立救助保护与儿童福利机构。 -/
@[legal_model] def interDepartmentCooperationAndInstitutions :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 96) "1"
       "民政部门承担临时监护或者长期监护职责的，财政、教育、卫生健康、公安等部门应当根据各自职责予以配合。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 96) "2"
         "县级以上人民政府及其民政部门应当根据需要设立未成年人救助保护机构、儿童福利机构，负责收留、抚养由民政部门监护的未成年人。",
        .relatedProvision, "第 2 款要求县级以上政府及其民政部门按需设立救助保护与儿童福利机构。"⟩]
     methods := [.literal]
     conclusion := "不论临时监护还是长期监护，财政、教育、卫健、公安等部门均负法定配合义务；县级以上政府及民政负设立收留抚养机构职责。"
     scopeNote := "两款职责相互独立。"
     externalFacts := ["民政监护状态、部门配合事实、县级以上层级与机构设立情况。"] },
   fun civilAffairsHasGuardianship fourDeptsCooperate isCountyOrAbove institutionsEstablished =>
     (checked civilAffairsHasGuardianship fourDeptsCooperate,
      checked isCountyOrAbove institutionsEstablished)⟩

theorem art96_guardianship_cooperation_iff (g c l i : FactStatus) :
    interDepartmentCooperationAndInstitutions.expected g c l i = (.established, .established) ↔
      g = .established ∧ c = .established ∧ l = .established ∧ i = .established := by
  cases g <;> cases c <;> cases l <;> cases i <;> decide

/-- 第 97 条：县级以上政府开通全国统一未成年人保护热线，及时受理转介投诉举报。 -/
@[legal_model] def nationalProtectionHotline :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 97) "1"
       "县级以上人民政府应当开通全国统一的未成年人保护热线，及时受理、转介侵犯未成年人合法权益的投诉、举报；鼓励和支持人民团体、企业事业单位、社会组织参与建设未成年人保护服务平台、服务热线、服务站点，提供未成年人保护方面的咨询、帮助。"
     methods := [.literal]
     conclusion := "县级以上人民政府须同时落实开通全国统一热线并及时受理转介投诉举报。"
     scopeNote := "后句鼓励社会力量建设辅助服务平台与站点。"
     externalFacts := ["县级以上政府身份、统一热线开通及及时受理转介落实情况。"] },
   fun isCountyOrAbove hotlineOpened timelyAcceptAndRefer =>
     checked isCountyOrAbove (hotlineOpened.and timelyAcceptAndRefer)⟩

theorem art97_hotline_duty_iff (c o t : FactStatus) :
    (nationalProtectionHotline.expected c o t = .established ↔
      c = .established ∧ o = .established ∧ t = .established) ∧
    (nationalProtectionHotline.expected c o t = .negated ↔
      c = .established ∧ (o = .negated ∨ t = .negated)) := by
  cases c <;> cases o <;> cases t <;> decide

/-- 第 98 条：国家建立违法犯罪人员信息查询系统，向密切接触未成年人的单位“免费”提供查询服务（收费金额必须为 0 分）。 -/
@[legal_model] def nationalOffenderQuerySystem :
    LegalModel (FactStatus → FactStatus → Nat → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 98) "1"
       "国家建立性侵害、虐待、拐卖、暴力伤害等违法犯罪人员信息查询系统，向密切接触未成年人的单位提供免费查询服务。"
     methods := [.literal]
     conclusion := "查询系统向符合第 130 条第 1 项的密切接触未成年人单位提供服务时，必须完全免费（`feeFen = 0`）。"
     scopeNote := "本条与第 62 条入职与年度查询义务及第 126 条罚则构成制度闭环。"
     externalFacts := ["申请单位是否属密切接触未成年人的单位、系统查询服务可用性及实际收费金额（分）。"] },
   fun isCloseContactUnit systemOperational feeFen =>
     checked isCloseContactUnit
       (systemOperational.and (FactStatus.ofBool (decide (feeFen = 0))))⟩

theorem art98_free_query_system_iff (feeFen : Nat) :
    (nationalOffenderQuerySystem.expected .established .established feeFen = .established ↔
      feeFen = 0) ∧
    (nationalOffenderQuerySystem.expected .established .established feeFen = .negated ↔
      feeFen ≠ 0) := by
  by_cases h : feeFen = 0 <;>
    simp [nationalOffenderQuerySystem, checked, h, FactStatus.and, FactStatus.ofBool]

/-- 第 99 条：地方政府培育、引导和规范社会组织及社会工作者参与未成年人保护专业服务。 -/
@[legal_model] def socialWorkCultivation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 99) "1"
       "地方人民政府应当培育、引导和规范有关社会组织、社会工作者参与未成年人保护工作，开展家庭教育指导服务，为未成年人的心理辅导、康复救助、监护及收养评估等提供专业服务。"
     methods := [.literal]
     conclusion := "培育、引导、规范三项职能并列，覆盖家庭教育、心理辅导、康复救助及监护收养评估等专业服务。"
     scopeNote := "司法环节社会组织参与另见第 109 条与第 116 条。"
     externalFacts := ["地方政府对社会组织与社工的培育、引导和规范措施落实情况。"] },
   fun cultivates guides regulates =>
     cultivates.and (guides.and regulates)⟩

theorem art99_social_work_support_iff (a b c : FactStatus) :
    (socialWorkCultivation.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (socialWorkCultivation.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

end CnLaw.Semantics.Social.MinorsProtectionLaw.GovernmentProtection
