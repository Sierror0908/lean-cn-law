import CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-!
# 《中华人民共和国民用航空法》第十三章发展促进与第十四章监督管理（第220–232条）

- 官方法源：《中华人民共和国民用航空法》（2025年12月27日修订，2026年7月1日起施行，`cn_05_024`）。
- 覆盖范围：第十三章发展促进（第220–226条）与第十四章监督管理（第227–232条）全部 **13 条**。
- 建模要点：
  1. 第220–226条：民用航空制造业创新体系、基于风险的分类分级适航审定体系、民用机场公共基础设施保障与运输/通用机场协同、航线网络优化、通用航空及县级以上地方政府产业支持、**低空经济空域配置/监管服务平台/标准与规划**、国际合作与高水平开放；
  2. 第227–232条：分类分级监督检查频次方式、**第228条六项法定监督检查措施**（完整枚举与第5项两级强化审批门禁：危及安全证据暂扣证照、扣押航空器/查封场所须经民航主管部门负责人或获授权地区民航管理机构主要负责人批准）及当事人配合义务、突发事件/特殊保障特别运营偏离措施审批、大数据监管与数据安全及统计资料报送、安全信息收集分析发布报告制度、全社会民航法治安全宣传教育。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.DevelopmentAndSupervision

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-! ## 第220–226条：民用航空发展促进与低空经济 -/

/-- 第220条：完善以企业为主体、市场为导向、产学研相结合的民航制造业创新体系，支持大型飞机与先进发动机关键核心技术研发与产业化。 -/
@[legal_model] def art220ManufacturingInnovationSystem :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 220, "1"⟩, "国家完善以企业为主体、市场为导向、产学研相结合的民用航空制造业创新体系，支持关键核心技术研发，提高大型飞机和先进发动机等研发设计能力，推进科技创新成果产业化，促进民用航空制造业发展，为民用航空活动提供安全、先进、绿色、经济、适用的民用航空产品。"⟩
    "民用航空制造业促进措施须统筹企业主体/市场导向/产学研体系、核心技术研发与成果产业化三项支柱。"
    "属发展促进规范，不创设具体行政处罚。"
    (externalFacts := ["企业主体市场导向产学研创新体系建设到位、支持大型飞机及先进发动机等关键核心技术研发、推进科技成果产业化。"])
    (fun innovationSystemBuilt coreTechSupported industrializationAdvanced =>
      innovationSystemBuilt.and (coreTechSupported.and industrializationAdvanced))

/-- 第220条全称充要刻画。 -/
theorem art220_manufacturing_innovation_iff (i c p : FactStatus) :
    (art220ManufacturingInnovationSystem.expected i c p = .established ↔
      i = .established ∧ c = .established ∧ p = .established) ∧
    (art220ManufacturingInnovationSystem.expected i c p = .negated ↔
      i = .negated ∨ c = .negated ∨ p = .negated) := by
  simp [art220ManufacturingInnovationSystem, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第221条：完善民航器适航审定组织体系和标准规范，加强人才培养，建立基于风险的分类分级适航管理方式。 -/
@[legal_model] def art221RiskBasedAirworthinessSystem :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 221, "1"⟩, "国家完善民用航空器适航审定组织体系和标准规范，加强适航审定人才培养，建立健全基于风险的分类分级适航管理方式，提升适航审定能力和水平。"⟩
    "适航审定发展体系包含组织体系与标准规范、适航人才培养及基于风险的分类分级管理方式三项要素。"
    "具体适航取证义务仍适用第二章第三节与第236条。"
    (externalFacts := ["组织体系与标准规范完善、适航审定人才培养加强、基于风险的分类分级适航管理建立健全。"])
    (fun orgAndStandards talentCultivation riskBasedGrading =>
      orgAndStandards.and (talentCultivation.and riskBasedGrading))

/-- 第221条全称充要刻画。 -/
theorem art221_risk_based_airworthiness_iff (o t r : FactStatus) :
    (art221RiskBasedAirworthinessSystem.expected o t r = .established ↔
      o = .established ∧ t = .established ∧ r = .established) ∧
    (art221RiskBasedAirworthinessSystem.expected o t r = .negated ↔
      o = .negated ∨ t = .negated ∨ r = .negated) := by
  simp [art221RiskBasedAirworthinessSystem, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第222条第1–2款：民用机场是公共基础设施；各级政府支持建运维；国务院有关部门统筹运输机场和通用机场协调发展。 -/
@[legal_model] def art222AirportPublicInfrastructureSupport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 222, "1"⟩, "民用机场是公共基础设施。各级人民政府应当采取必要措施，支持民用机场的建设、运营和维护。"⟩
    "民用机场定性为公共基础设施，各级人民政府负有支持其建设、运营和维护的职责；国务院有关部门统筹完善机场布局、枢纽建设及运输与通用机场协调发展。"
    "第一输出为地方各级政府支持职责履行，第二输出为国务院有关部门统筹布局职责履行。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 222, "2"⟩, "国务院有关部门按照建设现代化综合交通运输体系的要求，完善民用机场布局，加快民用航空枢纽建设，统筹运输机场和通用机场协调发展，完善通用机场网络。"⟩ "第2款机场布局与运输/通用机场统筹。"])
    (externalFacts := ["属于民用机场公共基础设施、各级人民政府采取必要支持措施、国务院有关部门落实布局枢纽与协调发展。"])
    (fun isCivilAirport govSupportTaken nationalLayoutCoordinated =>
      (isCivilAirport.and govSupportTaken, isCivilAirport.and nationalLayoutCoordinated))

/-- 第222条全称充要刻画。 -/
theorem art222_airport_infrastructure_iff (a g n : FactStatus) :
    ((art222AirportPublicInfrastructureSupport.expected a g n).1 = .established ↔
      a = .established ∧ g = .established) ∧
    ((art222AirportPublicInfrastructureSupport.expected a g n).1 = .negated ↔
      a = .negated ∨ g = .negated) ∧
    ((art222AirportPublicInfrastructureSupport.expected a g n).2 = .established ↔
      a = .established ∧ n = .established) ∧
    ((art222AirportPublicInfrastructureSupport.expected a g n).2 = .negated ↔
      a = .negated ∨ n = .negated) := by
  simp [art222AirportPublicInfrastructureSupport, FactStatus.and_eq_established_iff,
    and_eq_negated_iff]

/-- 第223条：国家采取措施优化航线网络，提高资源配置效率，构建覆盖广泛、优质高效的民航服务体系。 -/
@[legal_model] def art223RouteNetworkOptimization :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 223, "1"⟩, "国家采取措施优化航线网络，提高资源配置效率，构建覆盖广泛、优质高效的民用航空服务体系。"⟩
    "航线网络优化与资源配置效率提升双轨并进以构建民航服务体系。"
    "宏观促进规范。"
    (externalFacts := ["采取航线网络优化措施、提升资源配置效率与服务体系质效。"])
    (fun routeOptimized resourceEfficiencyImproved =>
      routeOptimized.and resourceEfficiencyImproved)

/-- 第223条全称充要刻画。 -/
theorem art223_route_network_iff (r e : FactStatus) :
    (art223RouteNetworkOptimization.expected r e = .established ↔
      r = .established ∧ e = .established) ∧
    (art223RouteNetworkOptimization.expected r e = .negated ↔
      r = .negated ∨ e = .negated) := by
  simp [art223RouteNetworkOptimization, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第224条第1–2款：国家鼓励发展通用航空、加快基础设施网络与市场培育；县级以上地方人民政府根据本地区实际支持通航产业。 -/
@[legal_model] def art224GeneralAviationPromotion :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 224, "1"⟩, "国家鼓励发展通用航空，加快构建通用航空基础设施网络，培育通用航空市场。"⟩
    "国家层面加快通用航空基础设施网络构建与市场培育；县级以上地方人民政府结合本地区发展实际支持通航产业发展。"
    "注意地方支持主体限定为县级以上地方人民政府（不含乡镇级）。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 224, "2"⟩, "县级以上地方人民政府应当根据本地区发展实际，采取措施支持通用航空产业发展。"⟩ "第2款县级以上地方政府支持通航产业。"])
    (externalFacts := ["国家推进通航基础设施与市场培育、属于县级以上地方人民政府、采取因地制宜通航支持措施。"])
    (fun nationalGaBuilt isCountyOrAboveGov localSupportTaken =>
      (nationalGaBuilt, isCountyOrAboveGov.and localSupportTaken))

/-- 第224条全称充要刻画。 -/
theorem art224_ga_promotion_iff (n c l : FactStatus) :
    ((art224GeneralAviationPromotion.expected n c l).1 = .established ↔ n = .established) ∧
    ((art224GeneralAviationPromotion.expected n c l).1 = .negated ↔ n = .negated) ∧
    ((art224GeneralAviationPromotion.expected n c l).2 = .established ↔
      c = .established ∧ l = .established) ∧
    ((art224GeneralAviationPromotion.expected n c l).2 = .negated ↔
      c = .negated ∨ l = .negated) := by
  simp [art224GeneralAviationPromotion, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第225条第1–2款：国家优化低空空域资源配置、建设低空监管服务平台、建立适应低空经济的适航和飞行管理制度标准；国务院有关部门和省级人民政府根据需要制定低空经济发展规划与支持政策。 -/
@[legal_model] def art225LowAltitudeEconomyPromotion :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 225, "1"⟩, "国家采取措施优化低空空域资源配置，推动建设民用低空飞行和应用相关监管服务平台，建立健全适应低空经济发展要求的适航审定、飞行管理等制度和标准。"⟩
    "国家层面须同步推进低空空域优化、低空监管服务平台及适应低空经济的适航/飞行制度标准；国务院有关部门及省级人民政府（非地市/县级）根据需要制定低空经济发展规划与支持政策。"
    "第一输出为国家低空基础设施与制度保障，第二输出为部委或省级政府低空规划与支持政策。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 225, "2"⟩, "国务院有关部门和省级人民政府根据需要制定低空经济相关发展规划，完善支持政策措施，鼓励低空经济领域技术创新和应用拓展，促进低空经济发展。"⟩ "第2款国务院部门与省级政府低空经济规划。"])
    (externalFacts := ["低空空域资源优化、低空监管服务平台建设、低空适航与飞行管理制度标准、属于国务院有关部门或省级人民政府、制定低空发展规划与支持政策。"])
    (fun airspaceOpt platformBuilt standardsBuilt isMinistryOrProvincialGov planAndPolicyIssued =>
      (airspaceOpt.and (platformBuilt.and standardsBuilt),
       isMinistryOrProvincialGov.and planAndPolicyIssued))

/-- 第225条全称充要刻画。 -/
theorem art225_low_altitude_economy_iff (a p s m pl : FactStatus) :
    ((art225LowAltitudeEconomyPromotion.expected a p s m pl).1 = .established ↔
      a = .established ∧ p = .established ∧ s = .established) ∧
    ((art225LowAltitudeEconomyPromotion.expected a p s m pl).1 = .negated ↔
      a = .negated ∨ p = .negated ∨ s = .negated) ∧
    ((art225LowAltitudeEconomyPromotion.expected a p s m pl).2 = .established ↔
      m = .established ∧ pl = .established) ∧
    ((art225LowAltitudeEconomyPromotion.expected a p s m pl).2 = .negated ↔
      m = .negated ∨ pl = .negated) := by
  simp [art225LowAltitudeEconomyPromotion, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第226条：坚持平等互利、合作共赢方针，促进民航国际合作、参与国际民航标准制定与高水平开放。 -/
@[legal_model] def art226InternationalCooperation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 226, "1"⟩, "国家坚持平等互利、合作共赢的方针，促进民用航空领域国际合作，积极参与国际民用航空标准制定，推进民用航空运输市场高水平开放，提升民用航空国际竞争力。"⟩
    "国际合作须遵循平等互利、合作共赢方针，统筹参与国际标准制定与运输市场高水平开放。"
    "对歧视性措施的反制措施衔接第261条。"
    (externalFacts := ["坚持平等互利合作共赢方针、积极参与国际民航标准制定、推进运输市场高水平开放。"])
    (fun equalityMutualBenefit standardParticipation highLevelOpening =>
      equalityMutualBenefit.and (standardParticipation.and highLevelOpening))

/-- 第226条全称充要刻画。 -/
theorem art226_international_cooperation_iff (e s o : FactStatus) :
    (art226InternationalCooperation.expected e s o = .established ↔
      e = .established ∧ s = .established ∧ o = .established) ∧
    (art226InternationalCooperation.expected e s o = .negated ↔
      e = .negated ∨ s = .negated ∨ o = .negated) := by
  simp [art226InternationalCooperation, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第227–232条：分类分级监督检查、强制措施审批、特别偏离批准、信息与宣教 -/

/-- 第227条：民航主管部门按分类分级监管要求，依据活动类别、单位信用记录和民航管理需要合理确定检查频次和方式。 -/
@[legal_model] def art227ClassifiedGradedSupervision :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 227, "1"⟩, "国务院民用航空主管部门应当加强对民用航空活动的监督检查，按照分类分级监督管理的要求，根据民用航空活动类别、单位信用记录和民用航空管理需要等因素，合理确定检查频次和检查方式。"⟩
    "民航主管部门制定监督检查频次和方式须综合考量活动类别、单位信用记录与民航管理需要三类法定因素。"
    "确保差异化监管有据可循。"
    (externalFacts := ["考量民航活动类别、考量单位信用记录、考量民航管理需要并合理确定频次方式。"])
    (fun consideredActivityCategory consideredCreditRecord consideredRegulatoryNeed =>
      consideredActivityCategory.and (consideredCreditRecord.and consideredRegulatoryNeed))

/-- 第227条全称充要刻画。 -/
theorem art227_classified_supervision_iff (a c r : FactStatus) :
    (art227ClassifiedGradedSupervision.expected a c r = .established ↔
      a = .established ∧ c = .established ∧ r = .established) ∧
    (art227ClassifiedGradedSupervision.expected a c r = .negated ↔
      a = .negated ∨ c = .negated ∨ r = .negated) := by
  simp [art227ClassifiedGradedSupervision, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第228条第1款明列的六项民航监督检查措施。 -/
@[legal_model, legal_non_action] inductive Art228InspectionMeasure where
  | inquireAndInvestigate
  | inspectCopyRetrieveRecords
  | onsiteInspectionForSuspectedViolation
  | inspectCertificatesEquipmentPremises
  | suspendLicenseOrSeizeAircraftSealPremises
  | otherStatutoryMeasures
  deriving DecidableEq, Repr

/-- 第228条六项监督检查措施清单。 -/
@[legal_model] def art228InspectionMeasures : LegalModel (List Art228InspectionMeasure) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 228, "1"⟩, "国务院民用航空主管部门履行监督检查职责，可以采取下列措施："⟩
    "民航主管部门可依法采取询问调查、查阅复制调取、现场检查、查验证件设备场所、安全危及强制措施（暂扣证照、经负责人批准扣押航空器设备或查封场所）及其他法定措施。"
    "第5项强制措施设有严格的证据前置与负责人审批门槛。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 228, "1.1"⟩, "（一）询问有关当事人，调查与民用航空活动有关的情况；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 228, "1.2"⟩, "（二）查阅、复制、调取当事人与民用航空活动有关的记录、文件和资料；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 228, "1.3"⟩, "（三）实施现场检查，对涉嫌违法的民用航空活动进行调查；"⟩ "第三项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 228, "1.4"⟩, "（四）检查与民用航空活动有关的证件、设备、场所；"⟩ "第四项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 228, "1.5"⟩, "（五）有证据证明存在危及民用航空安全的活动的，暂扣相关执照、许可证件，经国务院民用航空主管部门负责人或者国务院民用航空主管部门授权的地区民用航空管理机构主要负责人批准，扣押民用航空器等相关设备、查封相关场所；"⟩ "第五项（证据与负责人审批双门禁）。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 228, "1.6"⟩, "（六）法律、行政法规规定的其他措施。"⟩ "第六项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 228, "2"⟩, "国务院民用航空主管部门依法履行职责，当事人应当予以协助、配合，不得拒绝、阻碍。"⟩ "第2款当事人协助配合与禁止拒绝阻碍义务。"])
    [.inquireAndInvestigate, .inspectCopyRetrieveRecords, .onsiteInspectionForSuspectedViolation,
     .inspectCertificatesEquipmentPremises, .suspendLicenseOrSeizeAircraftSealPremises,
     .otherStatutoryMeasures]

/-- 第228条六项措施词项映射。 -/
@[legal_model] def art228InspectionMeasureTerms :
    LegalModel.EnumerationMapping art228InspectionMeasures :=
  art228InspectionMeasures.mapAtoms [
    ("询问有关当事人，调查与民用航空活动有关的情况", .inquireAndInvestigate),
    ("查阅、复制、调取当事人与民用航空活动有关的记录、文件和资料", .inspectCopyRetrieveRecords),
    ("实施现场检查，对涉嫌违法的民用航空活动进行调查", .onsiteInspectionForSuspectedViolation),
    ("检查与民用航空活动有关的证件、设备、场所", .inspectCertificatesEquipmentPremises),
    ("暂扣相关执照、许可证件", .suspendLicenseOrSeizeAircraftSealPremises),
    ("法律、行政法规规定的其他措施", .otherStatutoryMeasures)
  ]

/-- 第228条强制检查与配合核验输入。 -/
@[legal_model] structure Art228SupervisionFacts where
  performingLawfulDuty : FactStatus
  evidenceOfSafetyEndangeringActivity : FactStatus
  approvedByCaacPrincipalOrAuthRegionalChief : FactStatus
  partyAssistedWithoutObstruction : FactStatus

/-- 第228条三输出：可暂扣相关执照/许可证件、可扣押航空器设备或查封场所、当事人依法履行配合义务。 -/
@[legal_auxiliary "第228条监督检查强制措施与配合三输出"]
structure Art228SupervisionOutcome where
  maySuspendLicenses : FactStatus
  maySeizeAircraftOrSealPremises : FactStatus
  partyCooperationComplied : FactStatus
  deriving DecidableEq, Repr

/-- 第228条第1款第5项及第2款：危及安全证据触发暂扣证照权；扣押航空器/查封场所另须民航主管部门负责人或获授权地区局主要负责人批准；依法履职时当事人须协助配合且不得拒绝阻碍。 -/
@[legal_model] def art228SupervisionCoercivePowers :
    LegalModel (Art228SupervisionFacts → Art228SupervisionOutcome) :=
  LegalModel.literal
    art228InspectionMeasures.reading.source
    "依法履职且有证据证明存在危及民用航空安全活动的，可暂扣相关执照、许可证件；在此基础上另经民航主管部门负责人或获授权地区局主要负责人批准的，方可扣押民用航空器等设备或查封场所；依法履职时当事人负配合义务。"
    "未经负责人批准不得扣押航空器或查封场所，仅凭证据只足暂扣证照。"
    (externalFacts := ["依法履行监督检查职责、有证据证明存在危及民航安全活动、经民航主管部门负责人或获授权地区民航管理机构主要负责人批准、当事人协助配合且未拒绝阻碍。"])
    (fun f =>
      let suspendOk := f.performingLawfulDuty.and f.evidenceOfSafetyEndangeringActivity
      let seizeSealOk := suspendOk.and f.approvedByCaacPrincipalOrAuthRegionalChief
      let coopOk := f.performingLawfulDuty.and f.partyAssistedWithoutObstruction
      ⟨suspendOk, seizeSealOk, coopOk⟩)

/-- 第228条全称充要刻画。 -/
theorem art228_supervision_coercive_iff (f : Art228SupervisionFacts) :
    ((art228SupervisionCoercivePowers.expected f).maySuspendLicenses = .established ↔
      f.performingLawfulDuty = .established ∧ f.evidenceOfSafetyEndangeringActivity = .established) ∧
    ((art228SupervisionCoercivePowers.expected f).maySuspendLicenses = .negated ↔
      f.performingLawfulDuty = .negated ∨ f.evidenceOfSafetyEndangeringActivity = .negated) ∧
    ((art228SupervisionCoercivePowers.expected f).maySeizeAircraftOrSealPremises = .established ↔
      f.performingLawfulDuty = .established ∧ f.evidenceOfSafetyEndangeringActivity = .established ∧
      f.approvedByCaacPrincipalOrAuthRegionalChief = .established) ∧
    ((art228SupervisionCoercivePowers.expected f).maySeizeAircraftOrSealPremises = .negated ↔
      f.performingLawfulDuty = .negated ∨ f.evidenceOfSafetyEndangeringActivity = .negated ∨
      f.approvedByCaacPrincipalOrAuthRegionalChief = .negated) ∧
    ((art228SupervisionCoercivePowers.expected f).partyCooperationComplied = .established ↔
      f.performingLawfulDuty = .established ∧ f.partyAssistedWithoutObstruction = .established) ∧
    ((art228SupervisionCoercivePowers.expected f).partyCooperationComplied = .negated ↔
      f.performingLawfulDuty = .negated ∨ f.partyAssistedWithoutObstruction = .negated) := by
  simp [art228SupervisionCoercivePowers, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    and_assoc, or_assoc]

/-- 第229条：遇突发事件、特殊保障条件等情形必须采取不同于国家常规运营规定的特别措施的，须经国务院民航主管部门批准。 -/
@[legal_model] def art229SpecialOperationalDeviationApproval :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 229, "1"⟩, "遇有突发事件、特殊保障条件等情形，必须采取不同于国家有关民用航空器和民用机场运营相关规定的特别措施的，应当经国务院民用航空主管部门批准。"⟩
    "遇突发事件或特殊保障条件且确须偏离国家常规航空器/机场运营规定采取特别措施的，须获民航主管部门批准方为合法。"
    "无必要性或未经批准的偏离均不合法。"
    (externalFacts := ["遇突发事件或特殊保障条件、确须采取不同于常规运营规定的特别措施、经国务院民用航空主管部门批准。"])
    (fun emergencyOrSpecialCondition deviationNecessary approvedByCaac =>
      emergencyOrSpecialCondition.and (deviationNecessary.and approvedByCaac))

/-- 第229条全称充要刻画。 -/
theorem art229_special_deviation_iff (e n a : FactStatus) :
    (art229SpecialOperationalDeviationApproval.expected e n a = .established ↔
      e = .established ∧ n = .established ∧ a = .established) ∧
    (art229SpecialOperationalDeviationApproval.expected e n a = .negated ↔
      e = .negated ∨ n = .negated ∨ a = .negated) := by
  simp [art229SpecialOperationalDeviationApproval, FactStatus.and_eq_established_iff,
    and_eq_negated_iff]

/-- 第230条第1–2款：民航主管部门运用大数据监管并依法保护数据安全；民航生产经营单位按统计调查制度提供相关资料。 -/
@[legal_model] def art230BigDataAndStatisticalReporting :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 230, "1"⟩, "国务院民用航空主管部门应当运用大数据等现代信息技术手段，提高监督管理工作能力和水平，并依照有关法律、行政法规的规定做好数据安全保护工作。"⟩
    "监管部门运用大数据手段同时须依法落实数据安全保护；民航生产经营单位须按统计调查制度向民航主管部门提供相关资料。"
    "未按统计调查制度报送衔接第253条第1项法律责任。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 230, "2"⟩, "从事民用航空生产经营活动的单位应当按照民用航空统计调查制度等规定，向国务院民用航空主管部门提供相关资料。"⟩ "第2款统计调查资料报送义务。"])
    (externalFacts := ["监管部门运用大数据同时落实数据安全保护、属于民航生产经营单位、按统计调查制度向民航主管部门提供资料。"])
    (fun regulatorDataSecurityComplied isAviationBusinessUnit reportedStatsPerRule =>
      (regulatorDataSecurityComplied, isAviationBusinessUnit.and reportedStatsPerRule))

/-- 第230条全称充要刻画。 -/
theorem art230_big_data_stats_iff (d u r : FactStatus) :
    ((art230BigDataAndStatisticalReporting.expected d u r).1 = .established ↔ d = .established) ∧
    ((art230BigDataAndStatisticalReporting.expected d u r).1 = .negated ↔ d = .negated) ∧
    ((art230BigDataAndStatisticalReporting.expected d u r).2 = .established ↔
      u = .established ∧ r = .established) ∧
    ((art230BigDataAndStatisticalReporting.expected d u r).2 = .negated ↔
      u = .negated ∨ r = .negated) := by
  simp [art230BigDataAndStatisticalReporting, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第231条：民航生产经营单位应当建立安全信息收集、分析和发布制度，并按民航主管部门规定报告和发布安全信息。 -/
@[legal_model] def art231SafetyInformationSystem :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 231, "1"⟩, "从事民用航空生产经营活动的单位应当建立民用航空安全信息收集、分析和发布制度，并按照国务院民用航空主管部门的规定报告和发布安全信息。"⟩
    "民航生产经营单位须建立安全信息收集/分析/发布制度，且实际按规定报告和发布安全信息。"
    "未建制度或未按规定报告发布衔接第253条第2项法律责任。"
    (externalFacts := ["属于民航生产经营单位、已建立安全信息收集分析和发布制度、按民航主管部门规定报告和发布安全信息。"])
    (fun isAviationBusinessUnit establishedSystem reportedAndPublishedPerRule =>
      isAviationBusinessUnit.and (establishedSystem.and reportedAndPublishedPerRule))

/-- 第231条全称充要刻画。 -/
theorem art231_safety_info_system_iff (u s r : FactStatus) :
    (art231SafetyInformationSystem.expected u s r = .established ↔
      u = .established ∧ s = .established ∧ r = .established) ∧
    (art231SafetyInformationSystem.expected u s r = .negated ↔
      u = .negated ∨ s = .negated ∨ r = .negated) := by
  simp [art231SafetyInformationSystem, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第232条：民航主管部门、地方各级政府及有关部门和民航生产经营单位须加强民航法律法规和安全知识宣传教育。 -/
@[legal_model] def art232SafetyPublicityDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 232, "1"⟩, "国务院民用航空主管部门、地方各级人民政府及其有关部门，以及从事民用航空生产经营活动的单位应当加强对民用航空法律、法规和安全知识的宣传教育，提高全社会的民用航空安全意识。"⟩
    "三类法定主体均负有开展民航法律法规与安全知识宣传教育之职责。"
    "普及型职责条款。"
    (externalFacts := ["属于三类法定宣教主体之一、开展民航法律法规和安全知识宣传教育。"])
    (fun isPublicitySubject conductsEducation => isPublicitySubject.and conductsEducation)

/-- 第232条全称充要刻画。 -/
theorem art232_safety_publicity_iff (s e : FactStatus) :
    (art232SafetyPublicityDuty.expected s e = .established ↔ s = .established ∧ e = .established) ∧
    (art232SafetyPublicityDuty.expected s e = .negated ↔ s = .negated ∨ e = .negated) := by
  simp [art232SafetyPublicityDuty, FactStatus.and_eq_established_iff, and_eq_negated_iff]

end CnLaw.Semantics.Economic.CivilAviation.DevelopmentAndSupervision
