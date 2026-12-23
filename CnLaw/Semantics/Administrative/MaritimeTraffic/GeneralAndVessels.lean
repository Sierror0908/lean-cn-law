import CnLaw.Semantics.Administrative.MaritimeTraffic.Common

/-!
# 《中华人民共和国海上交通安全法》第一章（总则）与第二章（船舶、海上设施和船员）

覆盖《中华人民共和国海上交通安全法》（`cn_04_005`，2021年4月29日第十三届全国人民代表大会常务委员会
第二十八次会议修订，自2021年9月1日起施行）第1至17条全部17条实质规则。
全部引文逐字核对全国人大常委会公报2021年第4号及固定镜像 `lexifina/china-law@8cfb75cfc5/法律/海上交通安全法`。
-/

namespace CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.GeneralAndVessels

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint

/-! ## 第1条：立法目的 -/

/-- 第1条明列的四项立法目的。 -/
@[legal_model, legal_non_action] inductive LegislativePurpose where
  | strengthenTrafficManagement
  | maintainTrafficOrder
  | protectLifeAndProperty
  | safeguardNationalRights
  deriving DecidableEq, Repr

@[legal_model] def art1Purposes : LegalModel (List LegislativePurpose) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 1) "1"
      "为了加强海上交通管理，维护海上交通秩序，保障生命财产安全，维护国家权益，制定本法。")
    "第1条确立加强海上交通管理、维护海上交通秩序、保障生命财产安全与维护国家权益四项立法目的。"
    "立法目的条款用于体系解释与目的解释指引，不单独创设行政处罚依据。"
    [.strengthenTrafficManagement, .maintainTrafficOrder, .protectLifeAndProperty, .safeguardNationalRights]

@[legal_model] def art1PurposeTerms : LegalModel.EnumerationMapping art1Purposes :=
  art1Purposes.mapAtoms [
    ("加强海上交通管理", .strengthenTrafficManagement),
    ("维护海上交通秩序", .maintainTrafficOrder),
    ("保障生命财产安全", .protectLifeAndProperty),
    ("维护国家权益", .safeguardNationalRights)
  ]

/-- 第1条：立法目的对齐核验要件。 -/
@[legal_model] structure Art1Facts where
  strengthensTrafficManagement : FactStatus
  maintainsTrafficOrder : FactStatus
  protectsLifeAndProperty : FactStatus
  safeguardsNationalRights : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1PurposeAlignment : LegalModel (Art1Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 1) "1"
      "为了加强海上交通管理，维护海上交通秩序，保障生命财产安全，维护国家权益，制定本法。")
    "当具体管理措施或制度同时契合第1条所列四项目标时，全面符合本法立法目的。"
    "目的契合度核验不替代具体授权条款的构成要件判断。"
    (fun f => fsAnd4 f.strengthensTrafficManagement f.maintainsTrafficOrder
      f.protectsLifeAndProperty f.safeguardsNationalRights)
    (externalFacts := ["相关海上交通制度或措施对四项立法目的之契合事实"])

theorem art1_purpose_full_spec (f : Art1Facts) :
    (art1PurposeAlignment.expected f = .established ↔
      f.strengthensTrafficManagement = .established ∧
      f.maintainsTrafficOrder = .established ∧
      f.protectsLifeAndProperty = .established ∧
      f.safeguardsNationalRights = .established) ∧
    (art1PurposeAlignment.expected f = .negated ↔
      f.strengthensTrafficManagement = .negated ∨
      f.maintainsTrafficOrder = .negated ∨
      f.protectsLifeAndProperty = .negated ∨
      f.safeguardsNationalRights = .negated) := by
  simp [art1PurposeAlignment, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-! ## 第2条：空间与活动适用范围 -/

/-- 第2条：管辖海域内四类受调整活动适用要件。 -/
@[legal_model] structure Art2Facts where
  inPrcJurisdictionalWaters : FactStatus
  isNavigation : FactStatus
  isBerthingOrAnchoring : FactStatus
  isOperations : FactStatus
  isOtherTrafficSafetyRelatedActivity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2Applicability : LegalModel (Art2Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 2) "1"
      "在中华人民共和国管辖海域内从事航行、停泊、作业以及其他与海上交通安全相关的活动，适用本法。")
    "空间要件（在中华人民共和国管辖海域内）与行为要件（航行、停泊、作业或其他与海上交通安全相关活动之一）同时成立时适用本法。"
    "域外中国籍船舶搜救协作与事故调查另见第79条第2款、第86条及第118至121条特别规定。"
    (fun f => f.inPrcJurisdictionalWaters.and
      (fsOr4 f.isNavigation f.isBerthingOrAnchoring f.isOperations f.isOtherTrafficSafetyRelatedActivity))
    (externalFacts := ["活动发生海域是否属中华人民共和国管辖海域及具体海上活动类型"])

theorem art2_applicability_full_spec (f : Art2Facts) :
    (art2Applicability.expected f = .established ↔
      f.inPrcJurisdictionalWaters = .established ∧
      (f.isNavigation = .established ∨ f.isBerthingOrAnchoring = .established ∨
       f.isOperations = .established ∨ f.isOtherTrafficSafetyRelatedActivity = .established)) ∧
    (art2Applicability.expected f = .negated ↔
      f.inPrcJurisdictionalWaters = .negated ∨
      (f.isNavigation = .negated ∧ f.isBerthingOrAnchoring = .negated ∧
       f.isOperations = .negated ∧ f.isOtherTrafficSafetyRelatedActivity = .negated)) := by
  simp [art2Applicability, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fsOr4_est, fsOr4_neg]

/-! ## 第3条：交通用海保障与工作原则 -/

/-- 第3条第2款明列的四项海上交通安全工作原则。 -/
@[legal_model, legal_non_action] inductive TrafficSafetyPrinciple where
  | safetyFirst
  | preventionForemost
  | convenientPassage
  | lawBasedManagement
  deriving DecidableEq, Repr

@[legal_model] def art3Principles : LegalModel (List TrafficSafetyPrinciple) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 3) "2"
      "海上交通安全工作坚持安全第一、预防为主、便利通行、依法管理的原则，保障海上交通安全、有序、畅通。")
    "第3条第2款确立安全第一、预防为主、便利通行、依法管理四项基本原则。"
    "原则清单结合第1款交通用海保障共同构成海上交通管理基准。"
    [.safetyFirst, .preventionForemost, .convenientPassage, .lawBasedManagement]

@[legal_model] def art3PrincipleTerms : LegalModel.EnumerationMapping art3Principles :=
  art3Principles.mapAtoms [
    ("安全第一", .safetyFirst),
    ("预防为主", .preventionForemost),
    ("便利通行", .convenientPassage),
    ("依法管理", .lawBasedManagement)
  ]

/-- 第3条：交通用海保障与三效目标并行核验要件。 -/
@[legal_model] structure Art3Facts where
  trafficSeaUseLawfullyGuaranteed : FactStatus
  safetyFirstUpheld : FactStatus
  preventionForemostUpheld : FactStatus
  convenientPassageUpheld : FactStatus
  lawBasedManagementUpheld : FactStatus
  trafficSafeOrderlySmooth : FactStatus
  deriving DecidableEq, Repr

/-- 第3条双输出：`(交通用海依法保障, 四原则与安全有序畅通目标齐备)`。 -/
@[legal_model] structure Art3Outcome where
  seaUseGuaranteed : FactStatus
  principlesAndGoalsMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3SeaUseAndPrinciples : LegalModel (Art3Facts → Art3Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 3) "1" "国家依法保障交通用海。")
    "第3条并行确立国家依法保障交通用海以及坚持四项原则保障海上交通安全、有序、畅通。"
    "交通用海具体规划衔接见第18条。"
    (supporting := [.related art3Principles.reading.source "第3条第2款四项基本原则与安全有序畅通目标。"])
    (fun f =>
      ⟨f.trafficSeaUseLawfullyGuaranteed,
       fsAnd5 f.safetyFirstUpheld f.preventionForemostUpheld f.convenientPassageUpheld
         f.lawBasedManagementUpheld f.trafficSafeOrderlySmooth⟩)
    (externalFacts := ["交通用海保障落实情况及四项原则与安全有序畅通目标达成事实"])

theorem art3_sea_use_principles_full_spec (f : Art3Facts) :
    ((art3SeaUseAndPrinciples.expected f).seaUseGuaranteed = .established ↔
      f.trafficSeaUseLawfullyGuaranteed = .established) ∧
    ((art3SeaUseAndPrinciples.expected f).seaUseGuaranteed = .negated ↔
      f.trafficSeaUseLawfullyGuaranteed = .negated) ∧
    ((art3SeaUseAndPrinciples.expected f).principlesAndGoalsMet = .established ↔
      f.safetyFirstUpheld = .established ∧ f.preventionForemostUpheld = .established ∧
      f.convenientPassageUpheld = .established ∧ f.lawBasedManagementUpheld = .established ∧
      f.trafficSafeOrderlySmooth = .established) ∧
    ((art3SeaUseAndPrinciples.expected f).principlesAndGoalsMet = .negated ↔
      f.safetyFirstUpheld = .negated ∨ f.preventionForemostUpheld = .negated ∨
      f.convenientPassageUpheld = .negated ∨ f.lawBasedManagementUpheld = .negated ∨
      f.trafficSafeOrderlySmooth = .negated) := by
  simp [art3SeaUseAndPrinciples, LegalModel.literal, fsAnd5_est, fsAnd5_neg]

/-! ## 第4条：管理体制与海事管理机构职责划分 -/

/-- 第4条：交通运输主管部门与海事管理机构分级主管要件。 -/
@[legal_model] structure Art4Facts where
  isStateCouncilTransportDept : FactStatus
  isNationalMaritimeAdmin : FactStatus
  isLocalMaritimeAdmin : FactStatus
  withinAssignedJurisdictionAndDuties : FactStatus
  deriving DecidableEq, Repr

/-- 第4条三输出：`(全国主管权, 全国海事统一监管权, 辖区具体海事监管权)`。 -/
@[legal_model] structure Art4Outcome where
  nationalCompetentAuthority : FactStatus
  unifiedMaritimeSupervision : FactStatus
  localJurisdictionalSupervision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4CompetentAuthorities : LegalModel (Art4Facts → Art4Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 4) "1"
      "国务院交通运输主管部门主管全国海上交通安全工作。")
    "第4条区分国务院交通运输主管部门全国主管、国家海事管理机构统一监管及其他各级海事管理机构按职责辖区具体监管三层权责。"
    "渔业、体育、军事等特殊领域管辖分界另见第118条与第119条。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 4) "2"
      "国家海事管理机构统一负责海上交通安全监督管理工作，其他各级海事管理机构按照职责具体负责辖区内的海上交通安全监督管理工作。")
      "第4条第2款国家与其他各级海事管理机构监管分工。"])
    (fun f =>
      ⟨f.isStateCouncilTransportDept,
       f.isNationalMaritimeAdmin,
       f.isLocalMaritimeAdmin.and f.withinAssignedJurisdictionAndDuties⟩)
    (externalFacts := ["执法主体身份及是否在其法定职责与辖区范围内"])

theorem art4_authorities_full_spec (f : Art4Facts) :
    ((art4CompetentAuthorities.expected f).nationalCompetentAuthority = .established ↔
      f.isStateCouncilTransportDept = .established) ∧
    ((art4CompetentAuthorities.expected f).nationalCompetentAuthority = .negated ↔
      f.isStateCouncilTransportDept = .negated) ∧
    ((art4CompetentAuthorities.expected f).unifiedMaritimeSupervision = .established ↔
      f.isNationalMaritimeAdmin = .established) ∧
    ((art4CompetentAuthorities.expected f).unifiedMaritimeSupervision = .negated ↔
      f.isNationalMaritimeAdmin = .negated) ∧
    ((art4CompetentAuthorities.expected f).localJurisdictionalSupervision = .established ↔
      f.isLocalMaritimeAdmin = .established ∧ f.withinAssignedJurisdictionAndDuties = .established) ∧
    ((art4CompetentAuthorities.expected f).localJurisdictionalSupervision = .negated ↔
      f.isLocalMaritimeAdmin = .negated ∨ f.withinAssignedJurisdictionAndDuties = .negated) := by
  simp [art4CompetentAuthorities, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第5条：各级政府及有关部门支持与宣传教育 -/

/-- 第5条：各级人民政府及有关部门支持与宣传教育履职要件。 -/
@[legal_model] structure Art5Facts where
  isPeopleGovOrRelevantDept : FactStatus
  supportsMaritimeTrafficSafety : FactStatus
  conductsSafetyPublicityAndEducation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5GovernmentSupportDuty : LegalModel (Art5Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 5) "1"
      "各级人民政府及有关部门应当支持海上交通安全工作，加强海上交通安全的宣传教育，提高全社会的海上交通安全意识。")
    "各级人民政府及有关部门履行第5条义务须同时落实支持海上交通安全工作与加强海上交通安全宣传教育两项要求。"
    "不替代海事管理机构依据第4条履行的专门监督管理职责。"
    (fun f => fsAnd3 f.isPeopleGovOrRelevantDept f.supportsMaritimeTrafficSafety f.conductsSafetyPublicityAndEducation)
    (externalFacts := ["主体是否属各级人民政府或有关部门及其支持与宣教履职事实"])

theorem art5_gov_support_full_spec (f : Art5Facts) :
    (art5GovernmentSupportDuty.expected f = .established ↔
      f.isPeopleGovOrRelevantDept = .established ∧
      f.supportsMaritimeTrafficSafety = .established ∧
      f.conductsSafetyPublicityAndEducation = .established) ∧
    (art5GovernmentSupportDuty.expected f = .negated ↔
      f.isPeopleGovOrRelevantDept = .negated ∨
      f.supportsMaritimeTrafficSafety = .negated ∨
      f.conductsSafetyPublicityAndEducation = .negated) := by
  simp [art5GovernmentSupportDuty, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-! ## 第6条：船员劳动安全、职业健康与合法权益保障 -/

/-- 第6条：船员三项法定保障核验要件。 -/
@[legal_model] structure Art6Facts where
  isCrewMember : FactStatus
  laborSafetyProtected : FactStatus
  occupationalHealthProtected : FactStatus
  lawfulRightsSafeguarded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6CrewProtection : LegalModel (Art6Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 6) "1"
      "国家依法保障船员的劳动安全和职业健康，维护船员的合法权益。")
    "对船员落实第6条保障须同时满足劳动安全保障、职业健康保障及维护合法权益三项要求。"
    "具体海事劳工证书审核条件与境外突发事件应急处置分别细化于第14条和第16条。"
    (fun f => fsAnd4 f.isCrewMember f.laborSafetyProtected f.occupationalHealthProtected f.lawfulRightsSafeguarded)
    (externalFacts := ["船员身份及劳动安全、职业健康与合法权益保障事实"])

theorem art6_crew_protection_full_spec (f : Art6Facts) :
    (art6CrewProtection.expected f = .established ↔
      f.isCrewMember = .established ∧ f.laborSafetyProtected = .established ∧
      f.occupationalHealthProtected = .established ∧ f.lawfulRightsSafeguarded = .established) ∧
    (art6CrewProtection.expected f = .negated ↔
      f.isCrewMember = .negated ∨ f.laborSafetyProtected = .negated ∨
      f.occupationalHealthProtected = .negated ∨ f.lawfulRightsSafeguarded = .negated) := by
  simp [art6CrewProtection, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-! ## 第7条：海上交通参与主体守法义务、权利与生态保护义务 -/

/-- 第7条：从事船舶、海上设施相关活动单位与个人的权利义务要件。 -/
@[legal_model] structure Art7Facts where
  engagesInMaritimeTrafficActivity : FactStatus
  compliesWithLawsRegsStandards : FactStatus
  maintainsMaritimeTrafficSafety : FactStatus
  protectsMarineEcologicalEnv : FactStatus
  deriving DecidableEq, Repr

/-- 第7条双输出：`(享有航海保障与海上救助权, 全面履行守法/安全/海洋生态三项义务)`。 -/
@[legal_model] structure Art7Outcome where
  entitledToSupportAndRescue : FactStatus
  allGeneralDutiesComplied : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7ParticipantRightsAndDuties : LegalModel (Art7Facts → Art7Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 7) "1"
      "从事船舶、海上设施航行、停泊、作业以及其他与海上交通相关活动的单位、个人，应当遵守有关海上交通安全的法律、行政法规、规章以及强制性标准和技术规范；依法享有获得航海保障和海上救助的权利，承担维护海上交通安全和保护海洋生态环境的义务。")
    "从事海上交通相关活动的单位或个人即依法享有获得航海保障和海上救助的权利，并须同时履行遵守法规标准、维护海上交通安全与保护海洋生态环境三项义务。"
    "享有航海保障与海上救助权利不以先满足全部管理规范合规为前提。"
    (fun f =>
      ⟨f.engagesInMaritimeTrafficActivity,
       fsAnd4 f.engagesInMaritimeTrafficActivity f.compliesWithLawsRegsStandards
         f.maintainsMaritimeTrafficSafety f.protectsMarineEcologicalEnv⟩)
    (externalFacts := ["是否从事海上交通相关活动及守法、安全维护与海洋生态保护履行事实"])

theorem art7_rights_duties_full_spec (f : Art7Facts) :
    ((art7ParticipantRightsAndDuties.expected f).entitledToSupportAndRescue = .established ↔
      f.engagesInMaritimeTrafficActivity = .established) ∧
    ((art7ParticipantRightsAndDuties.expected f).entitledToSupportAndRescue = .negated ↔
      f.engagesInMaritimeTrafficActivity = .negated) ∧
    ((art7ParticipantRightsAndDuties.expected f).allGeneralDutiesComplied = .established ↔
      f.engagesInMaritimeTrafficActivity = .established ∧
      f.compliesWithLawsRegsStandards = .established ∧
      f.maintainsMaritimeTrafficSafety = .established ∧
      f.protectsMarineEcologicalEnv = .established) ∧
    ((art7ParticipantRightsAndDuties.expected f).allGeneralDutiesComplied = .negated ↔
      f.engagesInMaritimeTrafficActivity = .negated ∨
      f.compliesWithLawsRegsStandards = .negated ∨
      f.maintainsMaritimeTrafficSafety = .negated ∨
      f.protectsMarineEcologicalEnv = .negated) := by
  simp [art7ParticipantRightsAndDuties, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-! ## 第8条：鼓励支持先进科学技术应用 -/

/-- 第8条：海上交通安全先进科技应用鼓励支持要件。 -/
@[legal_model] structure Art8Facts where
  isAdvancedScienceTechForMaritimeSafety : FactStatus
  promotesModernizationAndTechLevel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8SciTechSupport : LegalModel (Art8Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 8) "1"
      "国家鼓励和支持先进科学技术在海上交通安全工作中的应用，促进海上交通安全现代化建设，提高海上交通安全科学技术水平。")
    "面向海上交通安全工作的先进科学技术应用且有助于现代化建设与科技水平提升的，纳入国家鼓励支持范围。"
    "政策促进条款，不创设具体强制行政许可。"
    (fun f => f.isAdvancedScienceTechForMaritimeSafety.and f.promotesModernizationAndTechLevel)
    (externalFacts := ["技术方案是否属海上交通安全先进科技及现代化成效评估"])

theorem art8_scitech_support_full_spec (f : Art8Facts) :
    (art8SciTechSupport.expected f = .established ↔
      f.isAdvancedScienceTechForMaritimeSafety = .established ∧
      f.promotesModernizationAndTechLevel = .established) ∧
    (art8SciTechSupport.expected f = .negated ↔
      f.isAdvancedScienceTechForMaritimeSafety = .negated ∨
      f.promotesModernizationAndTechLevel = .negated) := by
  simp [art8SciTechSupport, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第9条：船舶检验、船检机构设立许可与定期检验 -/

/-- 第9条第1款明列的四类法定检验对象。 -/
@[legal_model, legal_non_action] inductive StatutoryInspectionObject where
  | chineseFlagVessel
  | offshoreFacilityInPrcWaters
  | shippingContainer
  | keyMarineEquipmentPartMaterial
  deriving DecidableEq, Repr

@[legal_model] def art9InspectionObjects : LegalModel (List StatutoryInspectionObject) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 9) "1"
      "中国籍船舶、在中华人民共和国管辖海域设置的海上设施、船运集装箱，以及国家海事管理机构确定的关系海上交通安全的重要船用设备、部件和材料，应当符合有关法律、行政法规、规章以及强制性标准和技术规范的要求，经船舶检验机构检验合格，取得相应证书、文书。证书、文书的清单由国家海事管理机构制定并公布。")
    "第9条第1款列举中国籍船舶、管辖海域海上设施、船运集装箱及国家海事管理机构确定的重要船用设备部件材料四类强制检验对象。"
    "适用船舶的具体范围衔接第17条；浮式储油装置等海上油气生产设施另见第118条第5款。"
    [.chineseFlagVessel, .offshoreFacilityInPrcWaters, .shippingContainer, .keyMarineEquipmentPartMaterial]

@[legal_model] def art9InspectionObjectTerms : LegalModel.EnumerationMapping art9InspectionObjects :=
  art9InspectionObjects.mapAtoms [
    ("中国籍船舶", .chineseFlagVessel),
    ("在中华人民共和国管辖海域设置的海上设施", .offshoreFacilityInPrcWaters),
    ("船运集装箱", .shippingContainer),
    ("国家海事管理机构确定的关系海上交通安全的重要船用设备、部件和材料", .keyMarineEquipmentPartMaterial)
  ]

/-- 第9条：法定检验合规、船检机构设立许可及持证后使用与定期检验要件。 -/
@[legal_model] structure Art9Facts where
  isCoveredInspectionObject : FactStatus
  meetsLawsRegsAndMandatoryStandards : FactStatus
  passedInspectionAndHoldsCert : FactStatus
  establishesSurveyOrg : FactStatus
  permittedByNationalMaritimeAdmin : FactStatus
  usesPerPrescribedPurpose : FactStatus
  undergoesPeriodicSafetyTechInspection : FactStatus
  deriving DecidableEq, Repr

/-- 第9条三输出：`(检验取证合规, 船检机构设立许可合规, 持证后按用途使用与定期检验合规)`。 -/
@[legal_model] structure Art9Outcome where
  inspectionAndCertCompliant : FactStatus
  surveyOrgEstablishmentCompliant : FactStatus
  postCertUseAndPeriodicCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9InspectionRegime : LegalModel (Art9Facts → Art9Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 9) "1"
      "中国籍船舶、在中华人民共和国管辖海域设置的海上设施、船运集装箱，以及国家海事管理机构确定的关系海上交通安全的重要船用设备、部件和材料，应当符合有关法律、行政法规、规章以及强制性标准和技术规范的要求，经船舶检验机构检验合格，取得相应证书、文书。证书、文书的清单由国家海事管理机构制定并公布。")
    "第9条三款分别规定法定对象检验取证合规、设立船舶检验机构须经国家海事管理机构许可，以及持证单位按规定用途使用并依法定期安全技术检验。"
    "未持有效证书文书之法律责任见第95条，实际状况与证书不符见第96条第1项。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 9) "2"
        "设立船舶检验机构应当经国家海事管理机构许可。船舶检验机构设立条件、程序及其管理等依照有关船舶检验的法律、行政法规的规定执行。")
        "第9条第2款船舶检验机构设立许可。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 9) "3"
        "持有相关证书、文书的单位应当按照规定的用途使用船舶、海上设施、船运集装箱以及重要船用设备、部件和材料，并应当依法定期进行安全技术检验。")
        "第9条第3款按规定用途使用与定期检验义务。"
    ])
    (fun f =>
      ⟨fsAnd3 f.isCoveredInspectionObject f.meetsLawsRegsAndMandatoryStandards f.passedInspectionAndHoldsCert,
       f.establishesSurveyOrg.and f.permittedByNationalMaritimeAdmin,
       fsAnd3 f.passedInspectionAndHoldsCert f.usesPerPrescribedPurpose f.undergoesPeriodicSafetyTechInspection⟩)
    (externalFacts := ["检验对象归属、合规检验取证、船检机构设立许可及后续用途与定期检验事实"])

theorem art9_inspection_regime_full_spec (f : Art9Facts) :
    ((art9InspectionRegime.expected f).inspectionAndCertCompliant = .established ↔
      f.isCoveredInspectionObject = .established ∧
      f.meetsLawsRegsAndMandatoryStandards = .established ∧
      f.passedInspectionAndHoldsCert = .established) ∧
    ((art9InspectionRegime.expected f).inspectionAndCertCompliant = .negated ↔
      f.isCoveredInspectionObject = .negated ∨
      f.meetsLawsRegsAndMandatoryStandards = .negated ∨
      f.passedInspectionAndHoldsCert = .negated) ∧
    ((art9InspectionRegime.expected f).surveyOrgEstablishmentCompliant = .established ↔
      f.establishesSurveyOrg = .established ∧ f.permittedByNationalMaritimeAdmin = .established) ∧
    ((art9InspectionRegime.expected f).surveyOrgEstablishmentCompliant = .negated ↔
      f.establishesSurveyOrg = .negated ∨ f.permittedByNationalMaritimeAdmin = .negated) ∧
    ((art9InspectionRegime.expected f).postCertUseAndPeriodicCompliant = .established ↔
      f.passedInspectionAndHoldsCert = .established ∧
      f.usesPerPrescribedPurpose = .established ∧
      f.undergoesPeriodicSafetyTechInspection = .established) ∧
    ((art9InspectionRegime.expected f).postCertUseAndPeriodicCompliant = .negated ↔
      f.passedInspectionAndHoldsCert = .negated ∨
      f.usesPerPrescribedPurpose = .negated ∨
      f.undergoesPeriodicSafetyTechInspection = .negated) := by
  simp [art9InspectionRegime, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第10条：船舶国籍登记、悬旗资格与六十日公告后强制注销 -/

/-- 第10条：船舶国籍证书悬旗资格及灭失报废后逾期强制注销要件（含精确公历60日异议期）。 -/
@[legal_model] structure Art10Facts where
  registeredWithMaritimeAdmin : FactStatus
  holdsNationalityCertificate : FactStatus
  isChineseFlagVessel : FactStatus
  vesselLost : FactStatus
  vesselScrapped : FactStatus
  ownerOverdueDeregistration : FactStatus
  forcedDeregNoticePublished : FactStatus
  noticePublishDate : Ymd
  actionDate : Ymd
  ownerObjectedWithin60Days : FactStatus
  deriving DecidableEq, Repr

/-- 第10条三输出：`(有权悬挂中国国旗航行停泊作业, 可发布拟强制注销公告, 满60日无异议可强制注销国籍登记)`。 -/
@[legal_model] structure Art10Outcome where
  entitledToFlyPrcFlag : FactStatus
  mayPublishForcedDeregNotice : FactStatus
  mayExecuteForcedDeregistration : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10NationalityAndForcedDereg : LegalModel (Art10Facts → Art10Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 10) "1"
      "船舶依照有关船舶登记的法律、行政法规的规定向海事管理机构申请船舶国籍登记、取得国籍证书后，方可悬挂中华人民共和国国旗航行、停泊、作业。")
    "第10条第1款要求经国籍登记并取得国籍证书方可悬挂中华人民共和国国旗；第2款规定中国籍船舶灭失或报废且所有人逾期未申请注销时海事管理机构可发布拟强制注销公告，自公告发布之日起60日内未提异议方可注销。"
    "60日异议期采用 `Ymd.toOrdinal` 精确公历日数校验，非法公历日期失败关闭保持 `.undetermined`。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 10) "2"
      "中国籍船舶灭失或者报废的，船舶所有人应当在国务院交通运输主管部门规定的期限内申请办理注销国籍登记；船舶所有人逾期不申请注销国籍登记的，海事管理机构可以发布关于拟强制注销船舶国籍登记的公告。船舶所有人自公告发布之日起六十日内未提出异议的，海事管理机构可以注销该船舶的国籍登记。")
      "第10条第2款灭失/报废船舶公告60日后强制注销国籍登记。"])
    (fun f =>
      let trigger := f.isChineseFlagVessel.and (f.vesselLost.or f.vesselScrapped)
      let mayNotice := trigger.and f.ownerOverdueDeregistration
      let past60 := ymdPastDaysStatus f.noticePublishDate f.actionDate 60
      let mayDereg := fsAnd4 mayNotice f.forcedDeregNoticePublished past60 f.ownerObjectedWithin60Days.not
      ⟨f.registeredWithMaritimeAdmin.and f.holdsNationalityCertificate, mayNotice, mayDereg⟩)
    (externalFacts := ["国籍登记与持证事实、船舶灭失或报废事实、逾期申请、公告发布日及60日内异议情况"])

theorem art10_nationality_dereg_full_spec (f : Art10Facts) :
    ((art10NationalityAndForcedDereg.expected f).entitledToFlyPrcFlag = .established ↔
      f.registeredWithMaritimeAdmin = .established ∧ f.holdsNationalityCertificate = .established) ∧
    ((art10NationalityAndForcedDereg.expected f).entitledToFlyPrcFlag = .negated ↔
      f.registeredWithMaritimeAdmin = .negated ∨ f.holdsNationalityCertificate = .negated) ∧
    ((art10NationalityAndForcedDereg.expected f).mayPublishForcedDeregNotice = .established ↔
      f.isChineseFlagVessel = .established ∧
      (f.vesselLost = .established ∨ f.vesselScrapped = .established) ∧
      f.ownerOverdueDeregistration = .established) ∧
    ((art10NationalityAndForcedDereg.expected f).mayPublishForcedDeregNotice = .negated ↔
      f.isChineseFlagVessel = .negated ∨
      (f.vesselLost = .negated ∧ f.vesselScrapped = .negated) ∨
      f.ownerOverdueDeregistration = .negated) ∧
    ((art10NationalityAndForcedDereg.expected f).mayExecuteForcedDeregistration = .established ↔
      f.isChineseFlagVessel = .established ∧
      (f.vesselLost = .established ∨ f.vesselScrapped = .established) ∧
      f.ownerOverdueDeregistration = .established ∧
      f.forcedDeregNoticePublished = .established ∧
      f.noticePublishDate.valid = true ∧ f.actionDate.valid = true ∧
      f.noticePublishDate.toOrdinal + 60 < f.actionDate.toOrdinal ∧
      f.ownerObjectedWithin60Days = .negated) ∧
    ((art10NationalityAndForcedDereg.expected f).mayExecuteForcedDeregistration = .negated ↔
      f.isChineseFlagVessel = .negated ∨
      (f.vesselLost = .negated ∧ f.vesselScrapped = .negated) ∨
      f.ownerOverdueDeregistration = .negated ∨
      f.forcedDeregNoticePublished = .negated ∨
      (f.noticePublishDate.valid = true ∧ f.actionDate.valid = true ∧
        f.actionDate.toOrdinal ≤ f.noticePublishDate.toOrdinal + 60) ∨
      f.ownerObjectedWithin60Days = .established) := by
  simp [art10NationalityAndForcedDereg, LegalModel.literal, fsAnd4_est, fsAnd4_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff,
    ymdPastDaysStatus_est, ymdPastDaysStatus_neg, and_assoc, or_assoc]

/-- 第10条第2款闰年跨月精确60日公历边界见证（2024-02-01公告：第60日2024-04-01不得注销、第61日2024-04-02可注销、非法日期保持未定）。 -/
theorem art10_sixty_day_leap_year_witnesses :
    let base (d : Ymd) : Art10Facts :=
      ⟨.established, .established, .established, .established, .negated,
       .established, .established, ⟨2024, 2, 1⟩, d, .negated⟩
    (art10NationalityAndForcedDereg.expected (base ⟨2024, 4, 1⟩)).mayExecuteForcedDeregistration = .negated ∧
    (art10NationalityAndForcedDereg.expected (base ⟨2024, 4, 2⟩)).mayExecuteForcedDeregistration = .established ∧
    (art10NationalityAndForcedDereg.expected (base ⟨2024, 2, 30⟩)).mayExecuteForcedDeregistration = .undetermined := by
  decide

/-! ## 第11条：安全营运与防治船舶污染管理体系及审核发证 -/

/-- 第11条：安全营运和防治船舶污染管理体系建立运行与审核发证要件。 -/
@[legal_model] structure Art11Facts where
  isChineseFlagVesselSubject : FactStatus
  establishedAndRunsSafetyPollutionSystem : FactStatus
  passedMaritimeAdminAudit : FactStatus
  deriving DecidableEq, Repr

/-- 第11条双输出：`(体系建立运行义务履行, 应当发给符合证明与船舶安全管理证书)`。 -/
@[legal_model] structure Art11Outcome where
  systemDutyComplied : FactStatus
  entitledToDocAndSmc : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11SafetyManagementSystem : LegalModel (Art11Facts → Art11Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 11) "1"
      "中国籍船舶所有人、经营人或者管理人应当建立并运行安全营运和防治船舶污染管理体系。")
    "第11条要求中国籍船舶所有人、经营人或管理人建立并运行安全营运与防污染管理体系，经海事管理机构审核合格的发给符合证明和船舶安全管理证书。"
    "适用船舶范围衔接第17条。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 11) "2"
      "海事管理机构经对前款规定的管理体系审核合格的，发给符合证明和相应的船舶安全管理证书。")
      "第11条第2款审核合格发给符合证明与船舶安全管理证书。"])
    (fun f =>
      let dutyOk := f.isChineseFlagVesselSubject.and f.establishedAndRunsSafetyPollutionSystem
      ⟨dutyOk, dutyOk.and f.passedMaritimeAdminAudit⟩)
    (externalFacts := ["是否属中国籍船舶适用主体、管理体系建立运行情况及海事审核结果"])

theorem art11_safety_system_full_spec (f : Art11Facts) :
    ((art11SafetyManagementSystem.expected f).systemDutyComplied = .established ↔
      f.isChineseFlagVesselSubject = .established ∧
      f.establishedAndRunsSafetyPollutionSystem = .established) ∧
    ((art11SafetyManagementSystem.expected f).systemDutyComplied = .negated ↔
      f.isChineseFlagVesselSubject = .negated ∨
      f.establishedAndRunsSafetyPollutionSystem = .negated) ∧
    ((art11SafetyManagementSystem.expected f).entitledToDocAndSmc = .established ↔
      f.isChineseFlagVesselSubject = .established ∧
      f.establishedAndRunsSafetyPollutionSystem = .established ∧
      f.passedMaritimeAdminAudit = .established) ∧
    ((art11SafetyManagementSystem.expected f).entitledToDocAndSmc = .negated ↔
      f.isChineseFlagVesselSubject = .negated ∨
      f.establishedAndRunsSafetyPollutionSystem = .negated ∨
      f.passedMaritimeAdminAudit = .negated) := by
  simp [art11SafetyManagementSystem, LegalModel.literal,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, and_assoc, or_assoc]

/-! ## 第12条：中国籍国际航行船舶保安制度 -/

/-- 第12条：中国籍国际航行船舶保安制度四项合规要件。 -/
@[legal_model] structure Art12Facts where
  isChineseFlagIntlVessel : FactStatus
  establishedSecuritySystem : FactStatus
  formulatedSecurityPlan : FactStatus
  equippedSecurityDevicesPerPlan : FactStatus
  conductsPeriodicDrills : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12VesselSecurity : LegalModel (Art12Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 12) "1"
      "中国籍国际航行船舶的所有人、经营人或者管理人应当依照国务院交通运输主管部门的规定建立船舶保安制度，制定船舶保安计划，并按照船舶保安计划配备船舶保安设备，定期开展演练。")
    "中国籍国际航行船舶须同时完成建立保安制度、制定保安计划、按计划配备保安设备及定期演练四项义务。"
    "保安等级发布与响应衔接第32条。"
    (fun f => fsAnd5 f.isChineseFlagIntlVessel f.establishedSecuritySystem
      f.formulatedSecurityPlan f.equippedSecurityDevicesPerPlan f.conductsPeriodicDrills)
    (externalFacts := ["船舶国籍与国际航行属性及保安制度、计划、设备与演练落实事实"])

theorem art12_vessel_security_full_spec (f : Art12Facts) :
    (art12VesselSecurity.expected f = .established ↔
      f.isChineseFlagIntlVessel = .established ∧ f.establishedSecuritySystem = .established ∧
      f.formulatedSecurityPlan = .established ∧ f.equippedSecurityDevicesPerPlan = .established ∧
      f.conductsPeriodicDrills = .established) ∧
    (art12VesselSecurity.expected f = .negated ↔
      f.isChineseFlagIntlVessel = .negated ∨ f.establishedSecuritySystem = .negated ∨
      f.formulatedSecurityPlan = .negated ∨ f.equippedSecurityDevicesPerPlan = .negated ∨
      f.conductsPeriodicDrills = .negated) := by
  simp [art12VesselSecurity, LegalModel.literal, fsAnd5_est, fsAnd5_neg]

/-! ## 第13条：船员与海上设施工作人员培训、适任证书、健康证明及执业范围 -/

/-- 第13条：船员培训、持证、健康证明、外籍船员合规及按证书范围执业要件。 -/
@[legal_model] structure Art13Facts where
  isChineseCrewOrFacilityStaff : FactStatus
  completedSafetyAndPostTraining : FactStatus
  isChineseCrew : FactStatus
  holdsCompetencyCertificate : FactStatus
  holdsHealthCertificate : FactStatus
  isForeignCrewOnChineseVessel : FactStatus
  compliesWithCrewManagementRegs : FactStatus
  withinCertVesselAreaRankScope : FactStatus
  deriving DecidableEq, Repr

/-- 第13条四输出：`(教育培训合规, 中国籍船员双证合规, 外籍船员在华籍船工作合规, 依适任证书范围在船工作合规)`。 -/
@[legal_model] structure Art13Outcome where
  trainingCompliant : FactStatus
  chineseCrewDualCertCompliant : FactStatus
  foreignCrewCompliant : FactStatus
  onboardScopeCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13CrewQualifications : LegalModel (Art13Facts → Art13Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 13) "1"
      "中国籍船员和海上设施上的工作人员应当接受海上交通安全以及相应岗位的专业教育、培训。")
    "第13条四款并行规定专业教育培训、中国籍船员同时持有船员适任证书与健康证明、外国籍船员在中国籍船舶上工作遵守船员管理法规，以及船员工作须符合适任证书载明的船舶、航区、职务范围。"
    "无证或证书不符在船工作之法律责任见第97条。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 13) "2"
        "中国籍船员应当依照有关船员管理的法律、行政法规的规定向海事管理机构申请取得船员适任证书，并取得健康证明。")
        "第13条第2款中国籍船员适任证书与健康证明。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 13) "3"
        "外国籍船员在中国籍船舶上工作的，按照有关船员管理的法律、行政法规的规定执行。")
        "第13条第3款外国籍船员在中国籍船舶工作规则。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 13) "4"
        "船员在船舶上工作，应当符合船员适任证书载明的船舶、航区、职务的范围。")
        "第13条第4款船舶、航区、职务范围限制。"
    ])
    (fun f =>
      ⟨f.isChineseCrewOrFacilityStaff.and f.completedSafetyAndPostTraining,
       fsAnd3 f.isChineseCrew f.holdsCompetencyCertificate f.holdsHealthCertificate,
       f.isForeignCrewOnChineseVessel.and f.compliesWithCrewManagementRegs,
       f.holdsCompetencyCertificate.and f.withinCertVesselAreaRankScope⟩)
    (externalFacts := ["人员国籍与岗位身份、教育培训记录、双证持证状态及实际船舶/航区/职务"])

theorem art13_crew_qualifications_full_spec (f : Art13Facts) :
    ((art13CrewQualifications.expected f).trainingCompliant = .established ↔
      f.isChineseCrewOrFacilityStaff = .established ∧ f.completedSafetyAndPostTraining = .established) ∧
    ((art13CrewQualifications.expected f).trainingCompliant = .negated ↔
      f.isChineseCrewOrFacilityStaff = .negated ∨ f.completedSafetyAndPostTraining = .negated) ∧
    ((art13CrewQualifications.expected f).chineseCrewDualCertCompliant = .established ↔
      f.isChineseCrew = .established ∧ f.holdsCompetencyCertificate = .established ∧
      f.holdsHealthCertificate = .established) ∧
    ((art13CrewQualifications.expected f).chineseCrewDualCertCompliant = .negated ↔
      f.isChineseCrew = .negated ∨ f.holdsCompetencyCertificate = .negated ∨
      f.holdsHealthCertificate = .negated) ∧
    ((art13CrewQualifications.expected f).foreignCrewCompliant = .established ↔
      f.isForeignCrewOnChineseVessel = .established ∧ f.compliesWithCrewManagementRegs = .established) ∧
    ((art13CrewQualifications.expected f).foreignCrewCompliant = .negated ↔
      f.isForeignCrewOnChineseVessel = .negated ∨ f.compliesWithCrewManagementRegs = .negated) ∧
    ((art13CrewQualifications.expected f).onboardScopeCompliant = .established ↔
      f.holdsCompetencyCertificate = .established ∧ f.withinCertVesselAreaRankScope = .established) ∧
    ((art13CrewQualifications.expected f).onboardScopeCompliant = .negated ↔
      f.holdsCompetencyCertificate = .negated ∨ f.withinCertVesselAreaRankScope = .negated) := by
  simp [art13CrewQualifications, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第14条：海事劳工证书四项实质条件与十个工作日发证时限 -/

/-- 第14条：中国籍国际航行船舶海事劳工证书四项条件与审核发证时限要件。 -/
@[legal_model] structure Art14Facts where
  isChineseFlagIntlVessel : FactStatus
  lawfulRecruitmentContractAndManning : FactStatus
  workHealthWagesLivingMedicalInsuranceMet : FactStatus
  complaintHandlingMechanismEstablished : FactStatus
  repatriationAndInjuryFinancialSecurityMet : FactStatus
  jointlyVerifiedWithHrssDept : FactStatus
  decisionWorkingDays : Option Nat
  deriving DecidableEq, Repr

/-- 第14条三输出：`(满足四项实质发证条件, 应当在10个工作日内颁发证书, 核定工作日满足≤10工作日时限)`。 -/
@[legal_model] structure Art14Outcome where
  substantiveConditionsMet : FactStatus
  entitledToIssuance : FactStatus
  withinTenWorkingDays : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14MaritimeLaborCertificate : LegalModel (Art14Facts → Art14Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 14) "1"
      "中国籍船舶的所有人、经营人或者管理人应当为其国际航行船舶向海事管理机构申请取得海事劳工证书。船舶取得海事劳工证书应当符合下列条件：")
    "第14条要求中国籍国际航行船舶同时符合依法招用签约配员、工作健康薪酬医疗社保保障、投诉处理机制、遣返及伤病亡财务担保或保险四项条件，由海事管理机构商人力资源社会保障行政部门审核后自受理之日起十个工作日内发证。"
    "工作日数缺值时保持 `.undetermined`；不符合条件时海事管理机构应当告知申请人并说明理由。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 14) "1.1"
        "（一）所有人、经营人或者管理人依法招用船员，与其签订劳动合同或者就业协议，并为船舶配备符合要求的船员；")
        "第14条第1款第1项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 14) "1.2"
        "（二）所有人、经营人或者管理人已保障船员在船舶上的工作环境、职业健康保障和安全防护、工作和休息时间、工资报酬、生活条件、医疗条件、社会保险等符合国家有关规定；")
        "第14条第1款第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 14) "1.3"
        "（三）所有人、经营人或者管理人已建立符合要求的船员投诉和处理机制；")
        "第14条第1款第3项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 14) "1.4"
        "（四）所有人、经营人或者管理人已就船员遣返费用以及在船就业期间发生伤害、疾病或者死亡依法应当支付的费用提供相应的财务担保或者投保相应的保险。")
        "第14条第1款第4项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 14) "2"
        "海事管理机构商人力资源社会保障行政部门，按照各自职责对申请人及其船舶是否符合前款规定条件进行审核。经审核符合规定条件的，海事管理机构应当自受理申请之日起十个工作日内颁发海事劳工证书；不符合规定条件的，海事管理机构应当告知申请人并说明理由。")
        "第14条第2款商人社部门审核与10个工作日发证时限。"
    ])
    (fun f =>
      let conds := fsAnd5 f.isChineseFlagIntlVessel f.lawfulRecruitmentContractAndManning
        f.workHealthWagesLivingMedicalInsuranceMet f.complaintHandlingMechanismEstablished
        f.repatriationAndInjuryFinancialSecurityMet
      ⟨conds, conds.and f.jointlyVerifiedWithHrssDept, optLeStatus f.decisionWorkingDays 10⟩)
    (externalFacts := ["船舶国际航行属性、四项劳工保障条件核查事实、人社协同审核及受理至发证工作日数"])

theorem art14_labor_cert_full_spec (f : Art14Facts) :
    ((art14MaritimeLaborCertificate.expected f).substantiveConditionsMet = .established ↔
      f.isChineseFlagIntlVessel = .established ∧
      f.lawfulRecruitmentContractAndManning = .established ∧
      f.workHealthWagesLivingMedicalInsuranceMet = .established ∧
      f.complaintHandlingMechanismEstablished = .established ∧
      f.repatriationAndInjuryFinancialSecurityMet = .established) ∧
    ((art14MaritimeLaborCertificate.expected f).substantiveConditionsMet = .negated ↔
      f.isChineseFlagIntlVessel = .negated ∨
      f.lawfulRecruitmentContractAndManning = .negated ∨
      f.workHealthWagesLivingMedicalInsuranceMet = .negated ∨
      f.complaintHandlingMechanismEstablished = .negated ∨
      f.repatriationAndInjuryFinancialSecurityMet = .negated) ∧
    ((art14MaritimeLaborCertificate.expected f).entitledToIssuance = .established ↔
      f.isChineseFlagIntlVessel = .established ∧
      f.lawfulRecruitmentContractAndManning = .established ∧
      f.workHealthWagesLivingMedicalInsuranceMet = .established ∧
      f.complaintHandlingMechanismEstablished = .established ∧
      f.repatriationAndInjuryFinancialSecurityMet = .established ∧
      f.jointlyVerifiedWithHrssDept = .established) ∧
    ((art14MaritimeLaborCertificate.expected f).entitledToIssuance = .negated ↔
      f.isChineseFlagIntlVessel = .negated ∨
      f.lawfulRecruitmentContractAndManning = .negated ∨
      f.workHealthWagesLivingMedicalInsuranceMet = .negated ∨
      f.complaintHandlingMechanismEstablished = .negated ∨
      f.repatriationAndInjuryFinancialSecurityMet = .negated ∨
      f.jointlyVerifiedWithHrssDept = .negated) ∧
    ((art14MaritimeLaborCertificate.expected f).withinTenWorkingDays = .established ↔
      ∃ d, f.decisionWorkingDays = some d ∧ d ≤ 10) ∧
    ((art14MaritimeLaborCertificate.expected f).withinTenWorkingDays = .negated ↔
      ∃ d, f.decisionWorkingDays = some d ∧ 10 < d) := by
  simp [art14MaritimeLaborCertificate, LegalModel.literal, fsAnd5_est, fsAnd5_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, optLeStatus_est, optLeStatus_neg,
    and_assoc, or_assoc]

/-- 第14条法源结构路径复验定理：
按 `CnLawNational.S.Administrative.S005.s_14`（三款、第1款下设第1至4项）核验 `art14MaritimeLaborCertificate`：
1. 主法源落于 `(.ordinary 14, "1")`；
2. 五段支撑依据按 `(article, paragraph)` 键依次回取 `"1.1"`、`"1.2"`、`"1.3"`、`"1.4"`（第1款第1至4项）与 `"2"`（第2款审核发证句）五段原文；
3. 明确拒绝旧版物理行序错误定位：键 `"2"` 对应第2款审核句而非第1款第1项招用签约句，且超出三款范围的 `"4"`、`"5"`、`"6"` 均不出现在支撑依据路径中。 -/
theorem art14_source_paths_aligned :
    let src := art14MaritimeLaborCertificate.reading.source
    let sup := art14MaritimeLaborCertificate.reading.supporting
    let lookup (p : String) : Option String :=
      (sup.find? fun s => s.source.provision.article == .ordinary 14 && s.source.provision.paragraph == p).map
        (fun s => s.source.quotation)
    src.provision.article = .ordinary 14 ∧
    src.provision.paragraph = "1" ∧
    (sup.map fun s => s.source.provision.paragraph) = ["1.1", "1.2", "1.3", "1.4", "2"] ∧
    lookup "1.1" = some "（一）所有人、经营人或者管理人依法招用船员，与其签订劳动合同或者就业协议，并为船舶配备符合要求的船员；" ∧
    lookup "1.2" = some "（二）所有人、经营人或者管理人已保障船员在船舶上的工作环境、职业健康保障和安全防护、工作和休息时间、工资报酬、生活条件、医疗条件、社会保险等符合国家有关规定；" ∧
    lookup "1.3" = some "（三）所有人、经营人或者管理人已建立符合要求的船员投诉和处理机制；" ∧
    lookup "1.4" = some "（四）所有人、经营人或者管理人已就船员遣返费用以及在船就业期间发生伤害、疾病或者死亡依法应当支付的费用提供相应的财务担保或者投保相应的保险。" ∧
    lookup "2" = some "海事管理机构商人力资源社会保障行政部门，按照各自职责对申请人及其船舶是否符合前款规定条件进行审核。经审核符合规定条件的，海事管理机构应当自受理申请之日起十个工作日内颁发海事劳工证书；不符合规定条件的，海事管理机构应当告知申请人并说明理由。" ∧
    lookup "2" ≠ lookup "1.1" ∧
    lookup "4" = none ∧
    lookup "5" = none ∧
    lookup "6" = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  intro h
  simp [art14MaritimeLaborCertificate, LegalModel.literal, LawSource.SourceText.inEdition,
    Interpretation.InterpretiveSupport.related] at h

/-! ## 第15条：海船船员培训业务管理 -/

/-- 第15条：海船船员培训业务海事管理要件。 -/
@[legal_model] structure Art15Facts where
  engagesInSeafarerTrainingBusiness : FactStatus
  compliesWithCrewManagementLawsAndRegs : FactStatus
  supervisedByMaritimeAdmin : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15SeafarerTrainingSupervision : LegalModel (Art15Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 15) "1"
      "海事管理机构依照有关船员管理的法律、行政法规的规定，对单位从事海船船员培训业务进行管理。")
    "从事海船船员培训业务的单位应当接受海事管理机构依据船员管理法律、行政法规实施的管理。"
    "渔业船员管理另按第118条第3款由渔业渔政主管部门负责。"
    (fun f => fsAnd3 f.engagesInSeafarerTrainingBusiness f.compliesWithCrewManagementLawsAndRegs
      f.supervisedByMaritimeAdmin)
    (externalFacts := ["单位是否从事海船船员培训业务、是否符合船员管理法规及接受海事管理"])

theorem art15_seafarer_training_full_spec (f : Art15Facts) :
    (art15SeafarerTrainingSupervision.expected f = .established ↔
      f.engagesInSeafarerTrainingBusiness = .established ∧
      f.compliesWithCrewManagementLawsAndRegs = .established ∧
      f.supervisedByMaritimeAdmin = .established) ∧
    (art15SeafarerTrainingSupervision.expected f = .negated ↔
      f.engagesInSeafarerTrainingBusiness = .negated ∨
      f.compliesWithCrewManagementLawsAndRegs = .negated ∨
      f.supervisedByMaritimeAdmin = .negated) := by
  simp [art15SeafarerTrainingSupervision, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-! ## 第16条：船员境外突发事件预警、处置主责与协助分工 -/

/-- 第16条：船员境外突发事件三级责任主体分工要件。 -/
@[legal_model] structure Art16Facts where
  overseasCrewEmergencyOccurred : FactStatus
  isDispatchUnitProvincialGov : FactStatus
  isCrewDomicileProvincialGov : FactStatus
  isEmbassyConsulateOrRelevantMsa : FactStatus
  deriving DecidableEq, Repr

/-- 第16条三输出：`(派出单位所在地省级政府主责处置, 户籍所在地省级政府配合, 驻外使领馆与海事机构协助)`。 -/
@[legal_model] structure Art16Outcome where
  leadProvincialDisposalDuty : FactStatus
  domicileProvincialCooperationDuty : FactStatus
  embassyAndMsaAssistanceDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16OverseasCrewEmergency : LegalModel (Art16Facts → Art16Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 16) "2"
      "船员境外突发事件应急处置由船员派出单位所在地的省、自治区、直辖市人民政府负责，船员户籍所在地的省、自治区、直辖市人民政府予以配合。")
    "第16条明确船员境外突发事件由派出单位所在地省级人民政府负主责、户籍所在地省级人民政府配合，驻外使领馆及相关海事管理机构协助处置。"
    "预防预警与应急预案机制依据第1款由国务院交通运输主管部门、其他有关部门及有关县级以上地方人民政府建立。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 16) "1"
        "国务院交通运输主管部门和其他有关部门、有关县级以上地方人民政府应当建立健全船员境外突发事件预警和应急处置机制，制定船员境外突发事件应急预案。")
        "第16条第1款预警和应急处置机制。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 16) "3"
        "中华人民共和国驻外国使馆、领馆和相关海事管理机构应当协助处置船员境外突发事件。")
        "第16条第3款驻外使领馆与相关海事管理机构协助义务。"
    ])
    (fun f =>
      ⟨f.overseasCrewEmergencyOccurred.and f.isDispatchUnitProvincialGov,
       f.overseasCrewEmergencyOccurred.and f.isCrewDomicileProvincialGov,
       f.overseasCrewEmergencyOccurred.and f.isEmbassyConsulateOrRelevantMsa⟩)
    (externalFacts := ["是否发生船员境外突发事件及各机关相对于派出单位与船员户籍的管辖身份"])

theorem art16_overseas_emergency_full_spec (f : Art16Facts) :
    ((art16OverseasCrewEmergency.expected f).leadProvincialDisposalDuty = .established ↔
      f.overseasCrewEmergencyOccurred = .established ∧ f.isDispatchUnitProvincialGov = .established) ∧
    ((art16OverseasCrewEmergency.expected f).leadProvincialDisposalDuty = .negated ↔
      f.overseasCrewEmergencyOccurred = .negated ∨ f.isDispatchUnitProvincialGov = .negated) ∧
    ((art16OverseasCrewEmergency.expected f).domicileProvincialCooperationDuty = .established ↔
      f.overseasCrewEmergencyOccurred = .established ∧ f.isCrewDomicileProvincialGov = .established) ∧
    ((art16OverseasCrewEmergency.expected f).domicileProvincialCooperationDuty = .negated ↔
      f.overseasCrewEmergencyOccurred = .negated ∨ f.isCrewDomicileProvincialGov = .negated) ∧
    ((art16OverseasCrewEmergency.expected f).embassyAndMsaAssistanceDuty = .established ↔
      f.overseasCrewEmergencyOccurred = .established ∧ f.isEmbassyConsulateOrRelevantMsa = .established) ∧
    ((art16OverseasCrewEmergency.expected f).embassyAndMsaAssistanceDuty = .negated ↔
      f.overseasCrewEmergencyOccurred = .negated ∨ f.isEmbassyConsulateOrRelevantMsa = .negated) := by
  simp [art16OverseasCrewEmergency, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第17条：第九至十二条、第十四条适用船舶范围授权确定 -/

/-- 第17条：第9至12条及第14条适用船舶范围双轨授权确定要件。 -/
@[legal_model] structure Art17Facts where
  isRuleInArts9To12Or14 : FactStatus
  specifiedByLawOrAdminReg : FactStatus
  draftedByTransportDept : FactStatus
  approvedByStateCouncil : FactStatus
  publishedOfficially : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17VesselScopeAuthorization : LegalModel (Art17Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 17) "1"
      "本章第九条至第十二条、第十四条规定适用的船舶范围由有关法律、行政法规具体规定，或者由国务院交通运输主管部门拟定并报国务院批准后公布。")
    "第9至12条与第14条的适用船舶范围可通过有关法律行政法规具体规定，或者由国务院交通运输主管部门拟定、报国务院批准并公布两种法定路径确定。"
    "注意第17条未包含第13条（船员培训持证）、第15条与第16条。"
    (fun f =>
      let pathB := fsAnd3 f.draftedByTransportDept f.approvedByStateCouncil f.publishedOfficially
      f.isRuleInArts9To12Or14.and (f.specifiedByLawOrAdminReg.or pathB))
    (externalFacts := ["涉及条款是否属第9至12条或第14条，以及船舶范围确定规范之制定批准公布路径"])

theorem art17_vessel_scope_full_spec (f : Art17Facts) :
    (art17VesselScopeAuthorization.expected f = .established ↔
      f.isRuleInArts9To12Or14 = .established ∧
      (f.specifiedByLawOrAdminReg = .established ∨
       (f.draftedByTransportDept = .established ∧ f.approvedByStateCouncil = .established ∧
        f.publishedOfficially = .established))) ∧
    (art17VesselScopeAuthorization.expected f = .negated ↔
      f.isRuleInArts9To12Or14 = .negated ∨
      (f.specifiedByLawOrAdminReg = .negated ∧
       (f.draftedByTransportDept = .negated ∨ f.approvedByStateCouncil = .negated ∨
        f.publishedOfficially = .negated))) := by
  simp [art17VesselScopeAuthorization, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff, fsAnd3_est, fsAnd3_neg]

end CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.GeneralAndVessels
