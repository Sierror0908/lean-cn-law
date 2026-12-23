import CnLaw.Semantics.Administrative.MaritimeTraffic.Common
import CnLaw.Semantics.Administrative.MaritimeTraffic.NavigationAndOperationsA

/-!
# 《中华人民共和国海上交通安全法》第六章未认领条款（第67–71、73、78–79条）与第七章（第80–87条）

覆盖《中华人民共和国海上交通安全法》（`cn_04_005`，2021年4月29日修订，2021年9月1日起施行）
第六章未认领全部8条（第67、68、69、70、71、73、78、79条；严格排除在途审校第66、72、74、75、76、77条）
以及第七章海上交通事故调查处理全部8条（第80至87条），共16条实质规则与1项第36条/第84条VDR拆封读取法定例外跨条对齐定理。
-/

namespace CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.SearchRescueAndAccident

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint
open CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.NavigationAndOperationsA

/-! ## 第67条：海上搜救五项工作原则 -/

/-- 第67条明列的五项海上搜救工作原则。 -/
@[legal_model, legal_non_action] inductive SarPrinciple where
  | governmentLeadership
  | unifiedCommand
  | territorialPrimacy
  | professionalAndPublicIntegration
  | proximityAndSpeed
  deriving DecidableEq, Repr

@[legal_model] def art67SarPrinciples : LegalModel (List SarPrinciple) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 67) "1"
      "海上搜救工作应当坚持政府领导、统一指挥、属地为主、专群结合、就近快速的原则。")
    "第67条确立政府领导、统一指挥、属地为主、专群结合、就近快速五项海上搜救基本原则。"
    "搜救协调机制与搜救中心职责细化见第68至71条。"
    [.governmentLeadership, .unifiedCommand, .territorialPrimacy, .professionalAndPublicIntegration, .proximityAndSpeed]

@[legal_model] def art67SarPrincipleTerms : LegalModel.EnumerationMapping art67SarPrinciples :=
  art67SarPrinciples.mapAtoms [
    ("政府领导", .governmentLeadership),
    ("统一指挥", .unifiedCommand),
    ("属地为主", .territorialPrimacy),
    ("专群结合", .professionalAndPublicIntegration),
    ("就近快速", .proximityAndSpeed)
  ]

/-- 第67条：海上搜救五项原则全面落实要件。 -/
@[legal_model] structure Art67Facts where
  govLed : FactStatus
  unifiedCommand : FactStatus
  territorialPrimacy : FactStatus
  profAndPublicCombined : FactStatus
  proximateAndRapid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art67SarPrincipleCompliance : LegalModel (Art67Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 67) "1"
      "海上搜救工作应当坚持政府领导、统一指挥、属地为主、专群结合、就近快速的原则。")
    "海上搜救工作全面契合第67条原则须同时满足政府领导、统一指挥、属地为主、专群结合、就近快速五项要求。"
    "原则条款指导具体应急指挥与体制运行。"
    (fun f => fsAnd5 f.govLed f.unifiedCommand f.territorialPrimacy f.profAndPublicCombined f.proximateAndRapid)
    (externalFacts := ["海上搜救行动对五项法定原则的落实评估"])

theorem art67_sar_principles_full_spec (f : Art67Facts) :
    (art67SarPrincipleCompliance.expected f = .established ↔
      f.govLed = .established ∧ f.unifiedCommand = .established ∧
      f.territorialPrimacy = .established ∧ f.profAndPublicCombined = .established ∧
      f.proximateAndRapid = .established) ∧
    (art67SarPrincipleCompliance.expected f = .negated ↔
      f.govLed = .negated ∨ f.unifiedCommand = .negated ∨
      f.territorialPrimacy = .negated ∨ f.profAndPublicCombined = .negated ∨
      f.proximateAndRapid = .negated) := by
  simp [art67SarPrincipleCompliance, LegalModel.literal, fsAnd5_est, fsAnd5_neg]

/-! ## 第68条：国家海上搜救协调机制与海上搜救中心组织协调指挥体制 -/

/-- 第68条：国家搜救协调机制组成与海上搜救中心指挥资格要件。 -/
@[legal_model] structure Art68Facts where
  includesStateCouncilDeptsUnitsAndMilitary : FactStatus
  isChinaMrcc : FactStatus
  isLocalGovMrccOrDesignatedOrgan : FactStatus
  deriving DecidableEq, Repr

/-- 第68条双输出：`(国家海上搜救协调机制构成合规, 具备海上搜救中心法定组织协调指挥主体资格)`。 -/
@[legal_model] structure Art68Outcome where
  nationalCoordMechanismValid : FactStatus
  mrccCommandAuthorityValid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art68SarCoordAndMrcc : LegalModel (Art68Facts → Art68Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 68) "1"
      "国家建立海上搜救协调机制，统筹全国海上搜救应急反应工作，研究解决海上搜救工作中的重大问题，组织协调重大海上搜救应急行动。协调机制由国务院有关部门、单位和有关军事机关组成。")
    "第68条确立由国务院有关部门单位和有关军事机关组成的国家海上搜救协调机制，以及由中国海上搜救中心和地方政府设立的海上搜救中心或指定机构统一承担组织协调指挥职责的双层体制。"
    "各成员单位执行职责见第70条。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 68) "2"
      "中国海上搜救中心和有关地方人民政府设立的海上搜救中心或者指定的机构（以下统称海上搜救中心）负责海上搜救的组织、协调、指挥工作。")
      "第68条第2款海上搜救中心法定主体界定。"])
    (fun f =>
      ⟨f.includesStateCouncilDeptsUnitsAndMilitary,
       f.isChinaMrcc.or f.isLocalGovMrccOrDesignatedOrgan⟩)
    (externalFacts := ["协调机制是否包含军地法定组成方及指挥主体是否属中国或地方搜救中心/指定机构"])

theorem art68_sar_coord_mrcc_full_spec (f : Art68Facts) :
    ((art68SarCoordAndMrcc.expected f).nationalCoordMechanismValid = .established ↔
      f.includesStateCouncilDeptsUnitsAndMilitary = .established) ∧
    ((art68SarCoordAndMrcc.expected f).nationalCoordMechanismValid = .negated ↔
      f.includesStateCouncilDeptsUnitsAndMilitary = .negated) ∧
    ((art68SarCoordAndMrcc.expected f).mrccCommandAuthorityValid = .established ↔
      f.isChinaMrcc = .established ∨ f.isLocalGovMrccOrDesignatedOrgan = .established) ∧
    ((art68SarCoordAndMrcc.expected f).mrccCommandAuthorityValid = .negated ↔
      f.isChinaMrcc = .negated ∧ f.isLocalGovMrccOrDesignatedOrgan = .negated) := by
  simp [art68SarCoordAndMrcc, LegalModel.literal, fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-! ## 第69条：沿海县级以上地方人民政府海上搜救资金保障 -/

/-- 第69条：沿海县级以上地方人民政府安排必要海上搜救资金要件。 -/
@[legal_model] structure Art69Facts where
  isCoastalCountyAboveGov : FactStatus
  allocatedNecessarySarFunds : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art69CoastalSarFundingDuty : LegalModel (Art69Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 69) "1"
      "沿海县级以上地方人民政府应当安排必要的海上搜救资金，保障搜救工作的正常开展。")
    "沿海县级以上地方人民政府须安排必要的海上搜救资金以履行法定经费保障义务。"
    "非沿海县级以上地方人民政府不承担本条专属经费安排义务。"
    (fun f => f.isCoastalCountyAboveGov.not.or f.allocatedNecessarySarFunds)
    (externalFacts := ["政府是否属沿海县级以上地方人民政府及必要海上搜救资金安排事实"])

theorem art69_sar_funding_full_spec (f : Art69Facts) :
    (art69CoastalSarFundingDuty.expected f = .established ↔
      f.isCoastalCountyAboveGov = .negated ∨ f.allocatedNecessarySarFunds = .established) ∧
    (art69CoastalSarFundingDuty.expected f = .negated ↔
      f.isCoastalCountyAboveGov = .established ∧ f.allocatedNecessarySarFunds = .negated) := by
  simp [art69CoastalSarFundingDuty, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第70条：海上搜救中心成员单位统一指挥下分责履职 -/

/-- 第70条：海上搜救中心各成员单位在统一组织协调指挥下按职责履职要件。 -/
@[legal_model] structure Art70Facts where
  isMrccMemberUnit : FactStatus
  actsUnderMrccUnifiedCommand : FactStatus
  performsAssignedSarReliefSupportAftermath : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art70MrccMemberUnitDuty : LegalModel (Art70Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 70) "1"
      "海上搜救中心各成员单位应当在海上搜救中心统一组织、协调、指挥下，根据各自职责，承担海上搜救应急、抢险救灾、支持保障、善后处理等工作。")
    "海上搜救中心成员单位应当在统一组织协调指挥下依据各自职责完成应急、抢险救灾、支持保障与善后处理工作。"
    "地方政府紧急医疗救助与生活保障见第78条。"
    (fun f => fsAnd3 f.isMrccMemberUnit f.actsUnderMrccUnifiedCommand f.performsAssignedSarReliefSupportAftermath)
    (externalFacts := ["是否属搜救中心成员单位、是否服从统一指挥及分责履职事实"])

theorem art70_mrcc_member_duty_full_spec (f : Art70Facts) :
    (art70MrccMemberUnitDuty.expected f = .established ↔
      f.isMrccMemberUnit = .established ∧
      f.actsUnderMrccUnifiedCommand = .established ∧
      f.performsAssignedSarReliefSupportAftermath = .established) ∧
    (art70MrccMemberUnitDuty.expected f = .negated ↔
      f.isMrccMemberUnit = .negated ∨
      f.actsUnderMrccUnifiedCommand = .negated ∨
      f.performsAssignedSarReliefSupportAftermath = .negated) := by
  simp [art70MrccMemberUnitDuty, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-! ## 第71条：专业海上搜救队伍建设与社会力量参与鼓励 -/

/-- 第71条：专业海上搜救队伍装备演练培训及社会力量参与鼓励要件。 -/
@[legal_model] structure Art71Facts where
  isProfessionalSarTeam : FactStatus
  equippedProfessionalSarGear : FactStatus
  establishedPeriodicDrillsAndDailyTraining : FactStatus
  isSocialSarTeamParticipating : FactStatus
  deriving DecidableEq, Repr

/-- 第71条双输出：`(专业搜救队伍装备与演练培训合规, 属国家鼓励参与海上搜救之社会力量)`。 -/
@[legal_model] structure Art71Outcome where
  professionalTeamReadinessCompliant : FactStatus
  socialForceEncouraged : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art71SarForcesBuilding : LegalModel (Art71Facts → Art71Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 71) "1"
      "国家设立专业海上搜救队伍，加强海上搜救力量建设。专业海上搜救队伍应当配备专业搜救装备，建立定期演练和日常培训制度，提升搜救水平。")
    "第71条要求专业海上搜救队伍配备专业装备并建立定期演练与日常培训制度，同时明确国家鼓励社会力量建立海上搜救队伍并参与海上搜救行动。"
    "专群结合呼应第67条原则。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 71) "2"
      "国家鼓励社会力量建立海上搜救队伍，参与海上搜救行动。") "第71条第2款鼓励社会搜救力量。"])
    (fun f =>
      ⟨f.isProfessionalSarTeam.not.or (f.equippedProfessionalSarGear.and f.establishedPeriodicDrillsAndDailyTraining),
       f.isSocialSarTeamParticipating⟩)
    (externalFacts := ["是否属专业搜救队伍、装备演练培训落实事实及社会力量参与事实"])

theorem art71_sar_forces_full_spec (f : Art71Facts) :
    ((art71SarForcesBuilding.expected f).professionalTeamReadinessCompliant = .established ↔
      f.isProfessionalSarTeam = .negated ∨
      (f.equippedProfessionalSarGear = .established ∧
       f.establishedPeriodicDrillsAndDailyTraining = .established)) ∧
    ((art71SarForcesBuilding.expected f).professionalTeamReadinessCompliant = .negated ↔
      f.isProfessionalSarTeam = .established ∧
      (f.equippedProfessionalSarGear = .negated ∨
       f.establishedPeriodicDrillsAndDailyTraining = .negated)) ∧
    ((art71SarForcesBuilding.expected f).socialForceEncouraged = .established ↔
      f.isSocialSarTeamParticipating = .established) ∧
    ((art71SarForcesBuilding.expected f).socialForceEncouraged = .negated ↔
      f.isSocialSarTeamParticipating = .negated) := by
  simp [art71SarForcesBuilding, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第73条：碰撞事故船舶与海上设施互通信息、尽力救助对方人员及禁止擅离或逃逸 -/

/-- 第73条：发生碰撞事故的船舶或海上设施三项法定碰撞后义务要件。 -/
@[legal_model] structure Art73Facts where
  isVessel : FactStatus
  isOffshoreFacility : FactStatus
  collisionOccurred : FactStatus
  exchangedNameNationalityPortOfRegistry : FactStatus
  severelyEndangersOwnSafety : FactStatus
  assistedOtherPartyPersonnel : FactStatus
  leftSceneOrFledWithoutAuth : FactStatus
  deriving DecidableEq, Repr

/-- 第73条四输出：`(触发碰撞事故法定现场义务, 互通名称国籍登记港合规, 在不严重危及自身安全前提下救助对方人员合规, 违反禁止擅离事故现场水域或逃逸禁令)`。 -/
@[legal_model] structure Art73Outcome where
  collisionDutyTriggered : FactStatus
  infoExchangeCompliant : FactStatus
  rescueOtherPartyCompliant : FactStatus
  unlawfulLeaveOrFleeBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art73CollisionDuties : LegalModel (Art73Facts → Art73Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 73) "1"
      "发生碰撞事故的船舶、海上设施，应当互通名称、国籍和登记港，在不严重危及自身安全的情况下尽力救助对方人员，不得擅自离开事故现场水域或者逃逸。")
    "发生碰撞事故的船舶与海上设施均须互通名称、国籍和登记港，在不严重危及自身安全时尽力救助对方人员，且均不得擅自离开事故现场水域或逃逸。"
    "注意：第73条同时约束“船舶、海上设施”，而第111条逃逸严罚（10万至50万元罚款及终身禁考）条文仅写“船舶”；跨条不对称证明见 `LegalLiabilityBAndSupplementary.art73_art111_offshore_facility_flee_asymmetry`。"
    (fun f =>
      let subject := f.isVessel.or f.isOffshoreFacility
      let trig := subject.and f.collisionOccurred
      let rescueOk := trig.not.or (f.severelyEndangersOwnSafety.or f.assistedOtherPartyPersonnel)
      ⟨trig,
       trig.not.or f.exchangedNameNationalityPortOfRegistry,
       rescueOk,
       trig.and f.leftSceneOrFledWithoutAuth⟩)
    (externalFacts := ["是否属船舶或海上设施、是否发生碰撞、信息互通、自身安全危险评估、救助行为及擅离/逃逸事实"])

theorem art73_collision_duties_full_spec (f : Art73Facts) :
    ((art73CollisionDuties.expected f).collisionDutyTriggered = .established ↔
      (f.isVessel = .established ∨ f.isOffshoreFacility = .established) ∧
      f.collisionOccurred = .established) ∧
    ((art73CollisionDuties.expected f).collisionDutyTriggered = .negated ↔
      (f.isVessel = .negated ∧ f.isOffshoreFacility = .negated) ∨
      f.collisionOccurred = .negated) ∧
    ((art73CollisionDuties.expected f).infoExchangeCompliant = .established ↔
      ((f.isVessel = .negated ∧ f.isOffshoreFacility = .negated) ∨ f.collisionOccurred = .negated) ∨
      f.exchangedNameNationalityPortOfRegistry = .established) ∧
    ((art73CollisionDuties.expected f).infoExchangeCompliant = .negated ↔
      ((f.isVessel = .established ∨ f.isOffshoreFacility = .established) ∧ f.collisionOccurred = .established) ∧
      f.exchangedNameNationalityPortOfRegistry = .negated) ∧
    ((art73CollisionDuties.expected f).rescueOtherPartyCompliant = .established ↔
      ((f.isVessel = .negated ∧ f.isOffshoreFacility = .negated) ∨ f.collisionOccurred = .negated) ∨
      f.severelyEndangersOwnSafety = .established ∨ f.assistedOtherPartyPersonnel = .established) ∧
    ((art73CollisionDuties.expected f).rescueOtherPartyCompliant = .negated ↔
      ((f.isVessel = .established ∨ f.isOffshoreFacility = .established) ∧ f.collisionOccurred = .established) ∧
      f.severelyEndangersOwnSafety = .negated ∧ f.assistedOtherPartyPersonnel = .negated) ∧
    ((art73CollisionDuties.expected f).unlawfulLeaveOrFleeBreach = .established ↔
      (f.isVessel = .established ∨ f.isOffshoreFacility = .established) ∧
      f.collisionOccurred = .established ∧ f.leftSceneOrFledWithoutAuth = .established) ∧
    ((art73CollisionDuties.expected f).unlawfulLeaveOrFleeBreach = .negated ↔
      (f.isVessel = .negated ∧ f.isOffshoreFacility = .negated) ∨
      f.collisionOccurred = .negated ∨ f.leftSceneOrFledWithoutAuth = .negated) := by
  simp [art73CollisionDuties, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, and_assoc, or_assoc]

/-! ## 第78条：地方人民政府紧急医疗救助、获救人员生活保障与善后措施 -/

/-- 第78条：海上事故或险情发生后地方政府三项保障义务要件。 -/
@[legal_model] structure Art78Facts where
  maritimeAccidentOrDistressOccurred : FactStatus
  organizedEmergencyMedicalAid : FactStatus
  providedLivingSupportForRescued : FactStatus
  organizedAftermathMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art78LocalGovMedicalAndAftermath : LegalModel (Art78Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 78) "1"
      "海上事故或者险情发生后，有关地方人民政府应当及时组织医疗机构为遇险人员提供紧急医疗救助，为获救人员提供必要的生活保障，并组织有关方面采取善后措施。")
    "海上事故或险情发生后，有关地方人民政府须同时履行组织紧急医疗救助、为获救人员提供必要生活保障及组织善后措施三项义务。"
    "缺任一项保障即未全面履行第78条义务。"
    (fun f => f.maritimeAccidentOrDistressOccurred.not.or
      (fsAnd3 f.organizedEmergencyMedicalAid f.providedLivingSupportForRescued f.organizedAftermathMeasures))
    (externalFacts := ["海上事故/险情发生事实以及紧急医疗、生活保障与善后落实情况"])

theorem art78_medical_aftermath_full_spec (f : Art78Facts) :
    (art78LocalGovMedicalAndAftermath.expected f = .established ↔
      f.maritimeAccidentOrDistressOccurred = .negated ∨
      (f.organizedEmergencyMedicalAid = .established ∧
       f.providedLivingSupportForRescued = .established ∧
       f.organizedAftermathMeasures = .established)) ∧
    (art78LocalGovMedicalAndAftermath.expected f = .negated ↔
      f.maritimeAccidentOrDistressOccurred = .established ∧
      (f.organizedEmergencyMedicalAid = .negated ∨
       f.providedLivingSupportForRescued = .negated ∨
       f.organizedAftermathMeasures = .negated)) := by
  simp [art78LocalGovMedicalAndAftermath, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_or_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第79条：国际条约搜救责任区适用本章及中国籍船域外险情国际协作 -/

/-- 第79条：条约搜救责任区本章适用及中国籍船舶在管辖海域与搜救责任区外遇险国际协作要件。 -/
@[legal_model] structure Art79Facts where
  inTreatyAssignedPrcSarRegion : FactStatus
  isChineseFlagVessel : FactStatus
  outsidePrcWatersAndSarRegion : FactStatus
  distressOccurredAndReportedToChinaMrcc : FactStatus
  deriving DecidableEq, Repr

/-- 第79条双输出：`(依照第六章规定开展搜救, 中国海上搜救中心须依国际条约开展国际协作)`。 -/
@[legal_model] structure Art79Outcome where
  chapter6AppliesInTreatySarRegion : FactStatus
  chinaMrccIntlCooperationRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art79ExtraterritorialSarAndIntlCoop : LegalModel (Art79Facts → Art79Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 79) "1"
      "在中华人民共和国缔结或者参加的国际条约规定由我国承担搜救义务的海域内开展搜救，依照本章规定执行。")
    "我国依国际条约承担搜救义务海域内开展搜救适用第六章；中国籍船舶在管辖海域及搜救责任区以外发生险情且中国海上搜救中心接报的，须依国际条约开展国际协作。"
    "对第2条一般属地管辖范围作出域外搜救扩展。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 79) "2"
      "中国籍船舶在中华人民共和国管辖海域以及海上搜救责任区域以外的其他海域发生险情的，中国海上搜救中心接到信息后，应当依据中华人民共和国缔结或者参加的国际条约的规定开展国际协作。")
      "第79条第2款中国籍船域外险情国际协作义务。"])
    (fun f =>
      ⟨f.inTreatyAssignedPrcSarRegion,
       fsAnd3 f.isChineseFlagVessel f.outsidePrcWatersAndSarRegion f.distressOccurredAndReportedToChinaMrcc⟩)
    (externalFacts := ["海域是否属我国条约搜救责任区、船舶国籍、域外位置及中国海上搜救中心接报事实"])

theorem art79_extraterritorial_sar_full_spec (f : Art79Facts) :
    ((art79ExtraterritorialSarAndIntlCoop.expected f).chapter6AppliesInTreatySarRegion = .established ↔
      f.inTreatyAssignedPrcSarRegion = .established) ∧
    ((art79ExtraterritorialSarAndIntlCoop.expected f).chapter6AppliesInTreatySarRegion = .negated ↔
      f.inTreatyAssignedPrcSarRegion = .negated) ∧
    ((art79ExtraterritorialSarAndIntlCoop.expected f).chinaMrccIntlCooperationRequired = .established ↔
      f.isChineseFlagVessel = .established ∧
      f.outsidePrcWatersAndSarRegion = .established ∧
      f.distressOccurredAndReportedToChinaMrcc = .established) ∧
    ((art79ExtraterritorialSarAndIntlCoop.expected f).chinaMrccIntlCooperationRequired = .negated ↔
      f.isChineseFlagVessel = .negated ∨
      f.outsidePrcWatersAndSarRegion = .negated ∨
      f.distressOccurredAndReportedToChinaMrcc = .negated) := by
  simp [art79ExtraterritorialSarAndIntlCoop, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-! ## 第80条：发生海上交通事故及时报告并接受调查 -/

/-- 第80条：船舶或海上设施发生海上交通事故及时报告与接受调查要件。 -/
@[legal_model] structure Art80Facts where
  maritimeTrafficAccidentOccurred : FactStatus
  timelyReportedToMsa : FactStatus
  acceptedInvestigation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art80AccidentReportAndInvestigation : LegalModel (Art80Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 80) "1"
      "船舶、海上设施发生海上交通事故，应当及时向海事管理机构报告，并接受调查。")
    "发生海上交通事故的船舶、海上设施须同时履行及时向海事管理机构报告与接受调查两项义务。"
    "未履行报告义务或瞒报谎报之行政处罚见第110条。"
    (fun f => f.maritimeTrafficAccidentOccurred.not.or (f.timelyReportedToMsa.and f.acceptedInvestigation))
    (externalFacts := ["是否发生海上交通事故、是否及时报告海事管理机构及是否接受调查"])

theorem art80_accident_report_full_spec (f : Art80Facts) :
    (art80AccidentReportAndInvestigation.expected f = .established ↔
      f.maritimeTrafficAccidentOccurred = .negated ∨
      (f.timelyReportedToMsa = .established ∧ f.acceptedInvestigation = .established)) ∧
    (art80AccidentReportAndInvestigation.expected f = .negated ↔
      f.maritimeTrafficAccidentOccurred = .established ∧
      (f.timelyReportedToMsa = .negated ∨ f.acceptedInvestigation = .negated)) := by
  simp [art80AccidentReportAndInvestigation, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第81条：海上交通事故四级分类与双轨标准确定机制 -/

/-- 第81条明列的四级海上交通事故等级。 -/
@[legal_model, legal_non_action] inductive MaritimeAccidentGrade where
  | extraordinarilySerious
  | serious
  | relativelySerious
  | ordinary
  deriving DecidableEq, Repr

@[legal_model] def art81AccidentGrades : LegalModel (List MaritimeAccidentGrade) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 81) "1"
      "海上交通事故根据造成的损害后果分为特别重大事故、重大事故、较大事故和一般事故。事故等级划分的人身伤亡标准依照有关安全生产的法律、行政法规的规定确定；事故等级划分的直接经济损失标准，由国务院交通运输主管部门会同国务院有关部门根据海上交通事故中的特殊情况确定，报国务院批准后公布施行。")
    "第81条按损害后果将海上交通事故分为特别重大、重大、较大、一般四级，并区分人身伤亡标准（依安全生产法律法规）与直接经济损失标准（交通运输部会同有关部门拟定并报国务院批准公布）。"
    "特别重大事故与其余三级事故的调查组织主体分流见第82条。"
    [.extraordinarilySerious, .serious, .relativelySerious, .ordinary]

@[legal_model] def art81AccidentGradeTerms : LegalModel.EnumerationMapping art81AccidentGrades :=
  art81AccidentGrades.mapAtoms [
    ("特别重大事故", .extraordinarilySerious),
    ("重大事故", .serious),
    ("较大事故", .relativelySerious),
    ("一般事故", .ordinary)
  ]

/-- 第81条：四级事故双轨标准合法性要件。 -/
@[legal_model] structure Art81Facts where
  casualtyStdFollowsWorkSafetyLaw : FactStatus
  directLossStdDraftedJointlyByTransportDept : FactStatus
  directLossStdApprovedAndPublishedByStateCouncil : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art81AccidentGradingStandards : LegalModel (Art81Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 81) "1"
      "海上交通事故根据造成的损害后果分为特别重大事故、重大事故、较大事故和一般事故。事故等级划分的人身伤亡标准依照有关安全生产的法律、行政法规的规定确定；事故等级划分的直接经济损失标准，由国务院交通运输主管部门会同国务院有关部门根据海上交通事故中的特殊情况确定，报国务院批准后公布施行。")
    "事故等级划分标准齐备须同时满足人身伤亡标准依安全生产法律法规、直接经济损失标准由国务院交通运输主管部门会同有关部门确定并报国务院批准后公布施行。"
    "两轨标准来源各异，不可混用一般陆上生产安全事故直接经济损失数额替代经国务院批准的海上专项标准。"
    (fun f => fsAnd3 f.casualtyStdFollowsWorkSafetyLaw f.directLossStdDraftedJointlyByTransportDept
      f.directLossStdApprovedAndPublishedByStateCouncil)
    (externalFacts := ["人身伤亡标准依据及海上直接经济损失专项标准之联合拟定与国务院批准公布事实"])

theorem art81_accident_grading_full_spec (f : Art81Facts) :
    (art81AccidentGradingStandards.expected f = .established ↔
      f.casualtyStdFollowsWorkSafetyLaw = .established ∧
      f.directLossStdDraftedJointlyByTransportDept = .established ∧
      f.directLossStdApprovedAndPublishedByStateCouncil = .established) ∧
    (art81AccidentGradingStandards.expected f = .negated ↔
      f.casualtyStdFollowsWorkSafetyLaw = .negated ∨
      f.directLossStdDraftedJointlyByTransportDept = .negated ∨
      f.directLossStdApprovedAndPublishedByStateCouncil = .negated) := by
  simp [art81AccidentGradingStandards, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-! ## 第82条：海上交通事故分级调查管辖与军事运输/渔业船舶联合调查 -/

/-- 第82条：特别重大事故、其他事故及国务院提级调查、涉军运与涉渔船联合参与要件。 -/
@[legal_model] structure Art82Facts where
  grade : MaritimeAccidentGrade
  stateCouncilDeemsNecessaryToTakeOver : FactStatus
  involvesMilitaryTransportTask : FactStatus
  involvesFishingVessel : FactStatus
  deriving DecidableEq, Repr

/-- 第82条四输出：`(国务院或授权部门组织调查, 海事管理机构组织调查, 须会同有关军事机关调查, 渔业渔政主管部门与海警机构应当参与调查)`。 -/
@[legal_model] structure Art82Outcome where
  stateCouncilLevelInvestigation : FactStatus
  msaOrganizedInvestigation : FactStatus
  jointMilitaryInvestigationRequired : FactStatus
  fisheryAndCoastGuardParticipationRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art82InvestigationJurisdiction : LegalModel (Art82Facts → Art82Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 82) "1"
      "特别重大海上交通事故由国务院或者国务院授权的部门组织事故调查组进行调查，海事管理机构应当参与或者配合开展调查工作。")
    "特别重大事故由国务院或授权部门组织调查；其他事故原则上由海事管理机构组织调查，但国务院认为必要的可提级直接组织或授权调查；涉军事运输任务的须会同军事机关调查，涉渔业船舶的渔业渔政部门与海警机构应当参与。"
    "渔业船舶之间交通事故的专属调查管辖另见第118条第3款。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 82) "2"
        "其他海上交通事故由海事管理机构组织事故调查组进行调查，有关部门予以配合。国务院认为有必要的，可以直接组织或者授权有关部门组织事故调查组进行调查。")
        "第82条第2款其他事故由海事管理机构组织调查及国务院提级权。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 82) "3"
        "海事管理机构进行事故调查，事故涉及执行军事运输任务的，应当会同有关军事机关进行调查；涉及渔业船舶的，渔业渔政主管部门、海警机构应当参与调查。")
        "第82条第3款涉军运会同军事机关及涉渔船渔政海警参与。"
    ])
    (fun f =>
      let isExtra : FactStatus :=
        match f.grade with
        | .extraordinarilySerious => .established
        | _ => .negated
      let scLead := isExtra.or f.stateCouncilDeemsNecessaryToTakeOver
      let msaLead := isExtra.not.and f.stateCouncilDeemsNecessaryToTakeOver.not
      ⟨scLead, msaLead, msaLead.and f.involvesMilitaryTransportTask, msaLead.and f.involvesFishingVessel⟩)
    (externalFacts := ["事故等级、国务院是否决定提级、是否涉及执行军事运输任务及是否涉及渔业船舶"])

theorem art82_investigation_jurisdiction_full_spec (f : Art82Facts) :
    ((art82InvestigationJurisdiction.expected f).stateCouncilLevelInvestigation = .established ↔
      f.grade = .extraordinarilySerious ∨ f.stateCouncilDeemsNecessaryToTakeOver = .established) ∧
    ((art82InvestigationJurisdiction.expected f).stateCouncilLevelInvestigation = .negated ↔
      f.grade ≠ .extraordinarilySerious ∧ f.stateCouncilDeemsNecessaryToTakeOver = .negated) ∧
    ((art82InvestigationJurisdiction.expected f).msaOrganizedInvestigation = .established ↔
      f.grade ≠ .extraordinarilySerious ∧ f.stateCouncilDeemsNecessaryToTakeOver = .negated) ∧
    ((art82InvestigationJurisdiction.expected f).msaOrganizedInvestigation = .negated ↔
      f.grade = .extraordinarilySerious ∨ f.stateCouncilDeemsNecessaryToTakeOver = .established) ∧
    ((art82InvestigationJurisdiction.expected f).jointMilitaryInvestigationRequired = .established ↔
      f.grade ≠ .extraordinarilySerious ∧ f.stateCouncilDeemsNecessaryToTakeOver = .negated ∧
      f.involvesMilitaryTransportTask = .established) ∧
    ((art82InvestigationJurisdiction.expected f).jointMilitaryInvestigationRequired = .negated ↔
      f.grade = .extraordinarilySerious ∨ f.stateCouncilDeemsNecessaryToTakeOver = .established ∨
      f.involvesMilitaryTransportTask = .negated) ∧
    ((art82InvestigationJurisdiction.expected f).fisheryAndCoastGuardParticipationRequired = .established ↔
      f.grade ≠ .extraordinarilySerious ∧ f.stateCouncilDeemsNecessaryToTakeOver = .negated ∧
      f.involvesFishingVessel = .established) ∧
    ((art82InvestigationJurisdiction.expected f).fisheryAndCoastGuardParticipationRequired = .negated ↔
      f.grade = .extraordinarilySerious ∨ f.stateCouncilDeemsNecessaryToTakeOver = .established ∨
      f.involvesFishingVessel = .negated) := by
  cases hg : f.grade <;>
    simp [art82InvestigationJurisdiction, LegalModel.literal, hg, fs_and_eq_established_iff,
      fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
      fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第83条：事故调查全面客观公正及时原则与事实原因责任查明 -/

/-- 第83条：事故调查四原则与查明事实原因认定责任要件。 -/
@[legal_model] structure Art83Facts where
  comprehensiveAndObjective : FactStatus
  fairAndTimely : FactStatus
  ascertainedFactsCausesAndLiability : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art83InvestigationStandards : LegalModel (Art83Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 83) "1"
      "调查海上交通事故，应当全面、客观、公正、及时，依法查明事故事实和原因，认定事故责任。")
    "事故调查质量合规须同时满足全面客观、公正及时及依法查明事实原因并认定事故责任。"
    "报告与责任认定书期限见第85条。"
    (fun f => fsAnd3 f.comprehensiveAndObjective f.fairAndTimely f.ascertainedFactsCausesAndLiability)
    (externalFacts := ["事故调查全面客观公正及时性以及事实原因责任查明情况"])

theorem art83_investigation_standards_full_spec (f : Art83Facts) :
    (art83InvestigationStandards.expected f = .established ↔
      f.comprehensiveAndObjective = .established ∧
      f.fairAndTimely = .established ∧
      f.ascertainedFactsCausesAndLiability = .established) ∧
    (art83InvestigationStandards.expected f = .negated ↔
      f.comprehensiveAndObjective = .negated ∨
      f.fairAndTimely = .negated ∨
      f.ascertainedFactsCausesAndLiability = .negated) := by
  simp [art83InvestigationStandards, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-! ## 第84条：事故调查拆封读取VDR、指定地点/禁离港、扣留证书资料及配合义务 -/

/-- 第84条：海事管理机构事故调查四项强制措施授权与有关人员配合义务要件。 -/
@[legal_model] structure Art84Facts where
  isMaritimeAdmin : FactStatus
  forAccidentInvestigationNeed : FactStatus
  safelyPreservesDetainedItems : FactStatus
  relevantPersonsCooperate : FactStatus
  deriving DecidableEq, Repr

/-- 第84条三输出：`(有权拆封拆解读取VDR及采取指定地点/禁离港/扣留证据措施, 扣留物品资料妥善保管合规, 有关人员配合调查合规)`。 -/
@[legal_model] structure Art84Outcome where
  vdrAndCoerciveMeasuresAuthorized : FactStatus
  detainedItemsPreservationCompliant : FactStatus
  cooperationCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art84InvestigationPowers : LegalModel (Art84Facts → Art84Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 84) "1"
      "海事管理机构可以根据事故调查处理需要拆封、拆解当事船舶的航行数据记录装置或者读取其记录的信息，要求船舶驶向指定地点或者禁止其离港，扣留船舶或者海上设施的证书、文书、物品、资料等并妥善保管。有关人员应当配合事故调查。")
    "海事管理机构因事故调查处理需要有权拆封拆解读取当事船舶VDR、令船驶向指定地点或禁离港、扣留证书资料并负妥善保管义务；有关人员应当配合调查。"
    "本条对VDR拆封读取之明文授权构成第36条第2款“法律、行政法规另有规定的除外”的法定例外。"
    (fun f =>
      let auth := f.isMaritimeAdmin.and f.forAccidentInvestigationNeed
      ⟨auth, auth.not.or f.safelyPreservesDetainedItems, auth.not.or f.relevantPersonsCooperate⟩)
    (externalFacts := ["执法主体是否属海事管理机构、是否因事故调查需要、扣留物保管与当事人配合事实"])

theorem art84_investigation_powers_full_spec (f : Art84Facts) :
    ((art84InvestigationPowers.expected f).vdrAndCoerciveMeasuresAuthorized = .established ↔
      f.isMaritimeAdmin = .established ∧ f.forAccidentInvestigationNeed = .established) ∧
    ((art84InvestigationPowers.expected f).vdrAndCoerciveMeasuresAuthorized = .negated ↔
      f.isMaritimeAdmin = .negated ∨ f.forAccidentInvestigationNeed = .negated) ∧
    ((art84InvestigationPowers.expected f).detainedItemsPreservationCompliant = .established ↔
      (f.isMaritimeAdmin = .negated ∨ f.forAccidentInvestigationNeed = .negated) ∨
      f.safelyPreservesDetainedItems = .established) ∧
    ((art84InvestigationPowers.expected f).detainedItemsPreservationCompliant = .negated ↔
      (f.isMaritimeAdmin = .established ∧ f.forAccidentInvestigationNeed = .established) ∧
      f.safelyPreservesDetainedItems = .negated) ∧
    ((art84InvestigationPowers.expected f).cooperationCompliant = .established ↔
      (f.isMaritimeAdmin = .negated ∨ f.forAccidentInvestigationNeed = .negated) ∨
      f.relevantPersonsCooperate = .established) ∧
    ((art84InvestigationPowers.expected f).cooperationCompliant = .negated ↔
      (f.isMaritimeAdmin = .established ∧ f.forAccidentInvestigationNeed = .established) ∧
      f.relevantPersonsCooperate = .negated) := by
  simp [art84InvestigationPowers, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 跨条对齐证明（第36条第2款 × 第84条）：海事管理机构依第84条因事故调查需要拆封读取VDR时，构成第36条第2款法定例外，不触犯擅自拆封读取禁令；未经法定授权擅自拆封读取时则必然构成第36条第2款违法。 -/
theorem art36_art84_vdr_authority_alignment (f84 : Art84Facts) (underway devOn rec : FactStatus) :
    let vdrAuth := (art84InvestigationPowers.expected f84).vdrAndCoerciveMeasuresAuthorized
    let f36 : Art36Facts := ⟨underway, devOn, rec, .established, vdrAuth⟩
    ((art36NavDevicesAndVdrProtection.expected f36).unauthorizedVdrTamperingOrRead = .negated ↔
      f84.isMaritimeAdmin = .established ∧ f84.forAccidentInvestigationNeed = .established) ∧
    ((art36NavDevicesAndVdrProtection.expected f36).unauthorizedVdrTamperingOrRead = .established ↔
      f84.isMaritimeAdmin = .negated ∨ f84.forAccidentInvestigationNeed = .negated) := by
  simp [art84InvestigationPowers, art36NavDevicesAndVdrProtection, LegalModel.literal,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第85条：90日事故调查报告（含≤90日批准延长与技术鉴定扣除）、15工作日责任认定、简易程序与社会公开 -/

/-- 第85条：事故调查报告精确公历期限（原文90日+延长≤90日+技术鉴定天数扣除）、15工作日责任认定、简易程序与公开要件。 -/
@[legal_model] structure Art85Facts where
  accidentDate : Ymd
  reportSubmitDate : Ymd
  extensionApprovedByDeptHead : FactStatus
  approvedExtensionDays : Nat
  techAppraisalDays : Nat
  liabilityDeterminationWorkingDays : Option Nat
  minorLossClearFactsAndLiability : FactStatus
  disclosedToPublicPerLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第85条四输出：`(调查报告在含扣除之法定期限内提交, 15个工作日内作出事故责任认定书, 符合简易调查程序适用条件, 依法向社会公开报告与认定书)`。 -/
@[legal_model] structure Art85Outcome where
  reportSubmittedTimely : FactStatus
  liabilityDeterminationTimely15wd : FactStatus
  simplifiedProcedureEligible : FactStatus
  publicDisclosureCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第85条第1款原文精确“九十日”及延长上限（不超过九十日）公历核验模型，非自然月折算。 -/
@[legal_model] def art85InvestigationDeadlinesAndDisclosure : LegalModel (Art85Facts → Art85Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 85) "1"
      "海上交通事故调查组应当自事故发生之日起九十日内提交海上交通事故调查报告；特殊情况下，经负责组织事故调查组的部门负责人批准，提交事故调查报告的期限可以适当延长，但延长期限最长不得超过九十日。事故技术鉴定所需时间不计入事故调查期限。")
    "第85条第1款明确事故调查报告基准期限为自事故发生之日起九十日，经部门负责人批准最长可再延长九十日且技术鉴定所需时间不计入期限；第2款要求收到报告起十五个工作日内作出责任认定书；第3、4款分别规定简易调查程序条件与依法向社会公开。"
    "法条原文直写“九十日”，模型使用 `Ymd.toOrdinal` 精确公历日数核验并扣除技术鉴定天数；非法公历日期或审批未决时保持 `.undetermined`。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 85) "2"
        "海事管理机构应当自收到海上交通事故调查报告之日起十五个工作日内作出事故责任认定书，作为处理海上交通事故的证据。")
        "第85条第2款15个工作日作出事故责任认定书。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 85) "3"
        "事故损失较小、事实清楚、责任明确的，可以依照国务院交通运输主管部门的规定适用简易调查程序。")
        "第85条第3款简易调查程序三要件。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 85) "4"
        "海上交通事故调查报告、事故责任认定书应当依照有关法律、行政法规的规定向社会公开。")
        "第85条第4款向社会公开义务。"
    ])
    (fun f =>
      -- 原文第85条第1款明确载明“九十日”与“最长不得超过九十日”
      let baseTimely := ymdWithinDaysDeductedStatus f.accidentDate f.reportSubmitDate 90 f.techAppraisalDays
      let extValid : FactStatus := FactStatus.ofBool (decide (f.approvedExtensionDays ≤ 90))
      let extTimely := fsAnd3 f.extensionApprovedByDeptHead extValid
        (ymdWithinDaysDeductedStatus f.accidentDate f.reportSubmitDate (90 + f.approvedExtensionDays) f.techAppraisalDays)
      ⟨baseTimely.or extTimely,
       optLeStatus f.liabilityDeterminationWorkingDays 15,
       f.minorLossClearFactsAndLiability,
       f.disclosedToPublicPerLaw⟩)
    (externalFacts := ["事故发生日与报告提交日、部门负责人批准延长及批准延长天数、技术鉴定耗时、责任认定工作日数、简易程序要件及公开事实"])

theorem art85_investigation_deadlines_full_spec (f : Art85Facts) :
    ((art85InvestigationDeadlinesAndDisclosure.expected f).reportSubmittedTimely = .established ↔
      (f.accidentDate.valid = true ∧ f.reportSubmitDate.valid = true ∧
       f.accidentDate.toOrdinal ≤ f.reportSubmitDate.toOrdinal ∧
       f.reportSubmitDate.toOrdinal ≤ f.accidentDate.toOrdinal + 90 + f.techAppraisalDays) ∨
      (f.extensionApprovedByDeptHead = .established ∧ f.approvedExtensionDays ≤ 90 ∧
       f.accidentDate.valid = true ∧ f.reportSubmitDate.valid = true ∧
       f.accidentDate.toOrdinal ≤ f.reportSubmitDate.toOrdinal ∧
       f.reportSubmitDate.toOrdinal ≤ f.accidentDate.toOrdinal + (90 + f.approvedExtensionDays) + f.techAppraisalDays)) ∧
    ((art85InvestigationDeadlinesAndDisclosure.expected f).reportSubmittedTimely = .negated ↔
      (f.accidentDate.valid = true ∧ f.reportSubmitDate.valid = true ∧
       (f.reportSubmitDate.toOrdinal < f.accidentDate.toOrdinal ∨
        f.accidentDate.toOrdinal + 90 + f.techAppraisalDays < f.reportSubmitDate.toOrdinal)) ∧
      (f.extensionApprovedByDeptHead = .negated ∨ 90 < f.approvedExtensionDays ∨
       (f.accidentDate.valid = true ∧ f.reportSubmitDate.valid = true ∧
        (f.reportSubmitDate.toOrdinal < f.accidentDate.toOrdinal ∨
         f.accidentDate.toOrdinal + (90 + f.approvedExtensionDays) + f.techAppraisalDays < f.reportSubmitDate.toOrdinal)))) ∧
    ((art85InvestigationDeadlinesAndDisclosure.expected f).liabilityDeterminationTimely15wd = .established ↔
      ∃ d, f.liabilityDeterminationWorkingDays = some d ∧ d ≤ 15) ∧
    ((art85InvestigationDeadlinesAndDisclosure.expected f).liabilityDeterminationTimely15wd = .negated ↔
      ∃ d, f.liabilityDeterminationWorkingDays = some d ∧ 15 < d) ∧
    ((art85InvestigationDeadlinesAndDisclosure.expected f).simplifiedProcedureEligible = .established ↔
      f.minorLossClearFactsAndLiability = .established) ∧
    ((art85InvestigationDeadlinesAndDisclosure.expected f).simplifiedProcedureEligible = .negated ↔
      f.minorLossClearFactsAndLiability = .negated) ∧
    ((art85InvestigationDeadlinesAndDisclosure.expected f).publicDisclosureCompliant = .established ↔
      f.disclosedToPublicPerLaw = .established) ∧
    ((art85InvestigationDeadlinesAndDisclosure.expected f).publicDisclosureCompliant = .negated ↔
      f.disclosedToPublicPerLaw = .negated) := by
  by_cases he : f.approvedExtensionDays ≤ 90
  · have hnot : ¬ 90 < f.approvedExtensionDays := by omega
    simp [art85InvestigationDeadlinesAndDisclosure, LegalModel.literal, he, hnot, FactStatus.ofBool,
      fsAnd3_est, fsAnd3_neg, fs_or_eq_established_iff, fs_or_eq_negated_iff,
      ymdWithinDaysDeductedStatus_est, ymdWithinDaysDeductedStatus_neg,
      optLeStatus_est, optLeStatus_neg, and_assoc]
  · have hgt : 90 < f.approvedExtensionDays := by omega
    simp [art85InvestigationDeadlinesAndDisclosure, LegalModel.literal, he, hgt, FactStatus.ofBool,
      fsAnd3_est, fsAnd3_neg, fs_or_eq_established_iff, fs_or_eq_negated_iff,
      ymdWithinDaysDeductedStatus_est, ymdWithinDaysDeductedStatus_neg,
      optLeStatus_est, optLeStatus_neg]

/-- 第85条第1款90日基准+技术鉴定扣除+延长上限精确公历边界见证。 -/
theorem art85_deadline_deduction_boundary_witnesses :
    -- 2025-01-01 + 90日 = 2025-04-01；含20日技术鉴定扣除 => 2025-04-21仍达标，2025-04-22无延长超期；
    -- 经批准延长90日（总180+20=200日）=> 2025-07-20达标；试图延长91日超过法定90日上限则无效。
    let withDeductOk : Art85Facts :=
      ⟨⟨2025, 1, 1⟩, ⟨2025, 4, 21⟩, .negated, 0, 20, some 15, .negated, .established⟩
    let withDeductOver : Art85Facts :=
      ⟨⟨2025, 1, 1⟩, ⟨2025, 4, 22⟩, .negated, 0, 20, some 16, .negated, .established⟩
    let ext90Ok : Art85Facts :=
      ⟨⟨2025, 1, 1⟩, ⟨2025, 7, 20⟩, .established, 90, 20, some 15, .negated, .established⟩
    let ext91Invalid : Art85Facts :=
      ⟨⟨2025, 1, 1⟩, ⟨2025, 7, 21⟩, .established, 91, 20, some 15, .negated, .established⟩
    (art85InvestigationDeadlinesAndDisclosure.expected withDeductOk).reportSubmittedTimely = .established ∧
    (art85InvestigationDeadlinesAndDisclosure.expected withDeductOk).liabilityDeterminationTimely15wd = .established ∧
    (art85InvestigationDeadlinesAndDisclosure.expected withDeductOver).reportSubmittedTimely = .negated ∧
    (art85InvestigationDeadlinesAndDisclosure.expected withDeductOver).liabilityDeterminationTimely15wd = .negated ∧
    (art85InvestigationDeadlinesAndDisclosure.expected ext90Ok).reportSubmittedTimely = .established ∧
    (art85InvestigationDeadlinesAndDisclosure.expected ext91Invalid).reportSubmittedTimely = .negated := by
  decide

/-! ## 第86条：管辖海域外中国籍船事故报告调查及外国籍船致中国公民重伤死亡条约参与调查 -/

/-- 第86条：管辖海域外双轨事故调查要件。 -/
@[legal_model] structure Art86Facts where
  outsidePrcJurisdictionalWaters : FactStatus
  accidentOccurred : FactStatus
  isChineseFlagVessel : FactStatus
  isForeignFlagVessel : FactStatus
  causedChineseCitizenSeriousInjuryOrDeath : FactStatus
  deriving DecidableEq, Repr

/-- 第86条双输出：`(中国籍船须及时报告并接受我国海事调查, 我国海事管理机构依国际条约参与外国籍船事故调查)`。 -/
@[legal_model] structure Art86Outcome where
  chineseVesselExtraterritorialReportAndInv : FactStatus
  msaTreatyParticipationForForeignVessel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art86ExtraterritorialAccidentInv : LegalModel (Art86Facts → Art86Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 86) "1"
      "中国籍船舶在中华人民共和国管辖海域外发生海上交通事故的，应当及时向海事管理机构报告事故情况并接受调查。")
    "管辖海域外发生事故时，中国籍船舶须及时向我国海事管理机构报告并接受调查；外国籍船舶造成中国公民重伤或者死亡的，海事管理机构依我国缔结或参加的国际条约参与调查。"
    "仅财产损失或轻伤之域外外国籍船事故不触发第2款参与调查情形。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 86) "2"
      "外国籍船舶在中华人民共和国管辖海域外发生事故，造成中国公民重伤或者死亡的，海事管理机构根据中华人民共和国缔结或者参加的国际条约的规定参与调查。")
      "第86条第2款外国籍船域外致中国公民重伤死亡之条约参与调查。"])
    (fun f =>
      ⟨fsAnd3 f.outsidePrcJurisdictionalWaters f.accidentOccurred f.isChineseFlagVessel,
       fsAnd4 f.outsidePrcJurisdictionalWaters f.accidentOccurred f.isForeignFlagVessel
         f.causedChineseCitizenSeriousInjuryOrDeath⟩)
    (externalFacts := ["事故是否发生于管辖海域外、船籍以及是否造成中国公民重伤或死亡"])

theorem art86_extraterritorial_accident_full_spec (f : Art86Facts) :
    ((art86ExtraterritorialAccidentInv.expected f).chineseVesselExtraterritorialReportAndInv = .established ↔
      f.outsidePrcJurisdictionalWaters = .established ∧ f.accidentOccurred = .established ∧
      f.isChineseFlagVessel = .established) ∧
    ((art86ExtraterritorialAccidentInv.expected f).chineseVesselExtraterritorialReportAndInv = .negated ↔
      f.outsidePrcJurisdictionalWaters = .negated ∨ f.accidentOccurred = .negated ∨
      f.isChineseFlagVessel = .negated) ∧
    ((art86ExtraterritorialAccidentInv.expected f).msaTreatyParticipationForForeignVessel = .established ↔
      f.outsidePrcJurisdictionalWaters = .established ∧ f.accidentOccurred = .established ∧
      f.isForeignFlagVessel = .established ∧ f.causedChineseCitizenSeriousInjuryOrDeath = .established) ∧
    ((art86ExtraterritorialAccidentInv.expected f).msaTreatyParticipationForForeignVessel = .negated ↔
      f.outsidePrcJurisdictionalWaters = .negated ∨ f.accidentOccurred = .negated ∨
      f.isForeignFlagVessel = .negated ∨ f.causedChineseCitizenSeriousInjuryOrDeath = .negated) := by
  simp [art86ExtraterritorialAccidentInv, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fsAnd4_est, fsAnd4_neg]

/-! ## 第87条：海事声明签注申请条件与海事管理机构服务义务 -/

/-- 第87条：遭遇恶劣天气海况或意外事故造成/可能造成损害时申请海事声明签注要件。 -/
@[legal_model] structure Art87Facts where
  encounteredSevereWeatherOrAccident : FactStatus
  causedOrMayCauseDamage : FactStatus
  needsToRecordTimeAreaAndMeasures : FactStatus
  appliedForMaritimeProtestEndorsement : FactStatus
  deriving DecidableEq, Repr

/-- 第87条双输出：`(符合海事声明签注申请条件, 海事管理机构应当依法提供签注服务)`。 -/
@[legal_model] structure Art87Outcome where
  eligibleToApplyForEndorsement : FactStatus
  msaEndorsementServiceDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art87MaritimeProtestEndorsement : LegalModel (Art87Facts → Art87Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 87) "1"
      "船舶、海上设施在海上遭遇恶劣天气、海况以及意外事故，造成或者可能造成损害，需要说明并记录时间、海域以及所采取的应对措施等具体情况的，可以向海事管理机构申请办理海事声明签注。海事管理机构应当依照规定提供签注服务。")
    "遭遇恶劣天气海况或意外事故、造成或可能造成损害且需要说明记录具体情况的，可申请海事声明签注，经申请海事管理机构应当依法提供签注服务。"
    "海事声明签注系依申请提供的公共证明服务，非强制前置审批。"
    (fun f =>
      let elig := fsAnd3 f.encounteredSevereWeatherOrAccident f.causedOrMayCauseDamage f.needsToRecordTimeAreaAndMeasures
      ⟨elig, elig.and f.appliedForMaritimeProtestEndorsement⟩)
    (externalFacts := ["遭遇恶劣天气海况或意外事故事实、损害或潜在损害、记录需求及申请提交事实"])

theorem art87_maritime_protest_full_spec (f : Art87Facts) :
    ((art87MaritimeProtestEndorsement.expected f).eligibleToApplyForEndorsement = .established ↔
      f.encounteredSevereWeatherOrAccident = .established ∧
      f.causedOrMayCauseDamage = .established ∧
      f.needsToRecordTimeAreaAndMeasures = .established) ∧
    ((art87MaritimeProtestEndorsement.expected f).eligibleToApplyForEndorsement = .negated ↔
      f.encounteredSevereWeatherOrAccident = .negated ∨
      f.causedOrMayCauseDamage = .negated ∨
      f.needsToRecordTimeAreaAndMeasures = .negated) ∧
    ((art87MaritimeProtestEndorsement.expected f).msaEndorsementServiceDuty = .established ↔
      f.encounteredSevereWeatherOrAccident = .established ∧
      f.causedOrMayCauseDamage = .established ∧
      f.needsToRecordTimeAreaAndMeasures = .established ∧
      f.appliedForMaritimeProtestEndorsement = .established) ∧
    ((art87MaritimeProtestEndorsement.expected f).msaEndorsementServiceDuty = .negated ↔
      f.encounteredSevereWeatherOrAccident = .negated ∨
      f.causedOrMayCauseDamage = .negated ∨
      f.needsToRecordTimeAreaAndMeasures = .negated ∨
      f.appliedForMaritimeProtestEndorsement = .negated) := by
  simp [art87MaritimeProtestEndorsement, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, and_assoc, or_assoc]

end CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.SearchRescueAndAccident
