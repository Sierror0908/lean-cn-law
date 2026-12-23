import CnLaw.Semantics.Ecology.YellowRiver.Common

/-!
# 《中华人民共和国黄河保护法》第七章 促进高质量发展与第八章 黄河文化保护传承弘扬（全两章 18 条）

本模块形式化《中华人民共和国黄河保护法》（`cn_07_022`，2023 年 4 月 1 日施行）
第七章促进高质量发展（第 82 至 90 条，9 条）与第八章黄河文化保护传承弘扬（第 91 至 99 条，9 条），
共计 18 条未认领条文。

核心建模内容：
1. **高质量发展与绿色转型约束**（第 82–90 条）：以生态保护为前提优化区域经济与生产力布局；
   上中游地区严控新建各类开发区；严格限制高耗水、高污染或者高耗能项目（析取三类均受严限）；
   明列煤炭、火电、钢铁、焦化、化工、有色金属六大行业强制性清洁生产审核（`CleanerProductionIndustry`）；
   碳达峰碳中和、高标准农田与盐碱地农业、科技成果转化基金及居民绿色低碳生活引导；
2. **黄河文化保护传承弘扬体系**（第 91–99 条）：黄河文化规划、治河历史研究、文化遗产建档数据库与公共数据共享、
   分级分类文物/水文化/农耕/地名与非遗名录保护、红色文化基地、黄河国家文化公园、政府购买公共文化服务、
   文旅融合及第 98 条第 3 款旅游活动防洪河湖管理与不破坏生态/文化遗产刚性底线。
-/

namespace CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.QualityDevelopmentAndCulture

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint

/-! ## 第七章：促进高质量发展（第 82–90 条） -/

@[legal_model] structure Art82Facts where
  followsNewDevelopmentPhilosophy : FactStatus
  acceleratesGreenTransition : FactStatus
  ecoProtectionPremisedForLayout : FactStatus
  deriving DecidableEq

@[legal_model] structure Art82Result where
  highQualityDevAligned : FactStatus
  deriving DecidableEq

/-- 第 82 条：坚持新发展理念、加快绿色转型、以生态保护为前提优化调整区域经济和生产力布局。 -/
@[legal_model] def art82GreenTransitionPremise : LegalModel (Art82Facts → Art82Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 82 "1"
      "促进黄河流域高质量发展应当坚持新发展理念，加快发展方式绿色转型，以生态保护为前提优化调整区域经济和生产力布局。")
    "区域经济和生产力布局优化调整必须以生态保护为法定前提，并同步落实新发展理念与绿色转型。"
    "高质量发展章节总则性前提规范。"
    (fun f =>
      { highQualityDevAligned := FactStatus.all
          [f.followsNewDevelopmentPhilosophy, f.acceleratesGreenTransition,
           f.ecoProtectionPremisedForLayout] })
    (externalFacts := ["新发展理念、绿色转型与生态保护前提落实状态。"])

theorem art82_green_transition_premise_iff (f : Art82Facts) :
    ((art82GreenTransitionPremise.expected f).highQualityDevAligned = .established ↔
      f.followsNewDevelopmentPhilosophy = .established ∧ f.acceleratesGreenTransition = .established ∧
      f.ecoProtectionPremisedForLayout = .established) ∧
    ((art82GreenTransitionPremise.expected f).highQualityDevAligned = .negated ↔
      f.followsNewDevelopmentPhilosophy = .negated ∨ f.acceleratesGreenTransition = .negated ∨
      f.ecoProtectionPremisedForLayout = .negated) := by
  simp [art82GreenTransitionPremise, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art83Facts where
  regionalStrategiesSynergized : FactStatus
  urbanRuralInfraAndPublicServicesCoordinated : FactStatus
  deriving DecidableEq

@[legal_model] structure Art83Result where
  urbanRuralIntegrationCompliant : FactStatus
  deriving DecidableEq

/-- 第 83 条：协同推进乡村振兴、新型城镇化、中部崛起、西部大开发等战略，统筹城乡基础设施与基本公共服务。 -/
@[legal_model] def art83RegionalStrategySynergy : LegalModel (Art83Facts → Art83Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 83 "1"
      "国务院有关部门和黄河流域县级以上地方人民政府及其有关部门应当协同推进黄河流域生态保护和高质量发展战略与乡村振兴战略、新型城镇化战略和中部崛起、西部大开发等区域协调发展战略的实施，统筹城乡基础设施建设和产业发展，改善城乡人居环境，健全基本公共服务体系，促进城乡融合发展。")
    "流域战略须与乡村振兴、新型城镇化、中部崛起和西部大开发协同推进，并统筹城乡基础设施与基本公共服务。"
    "战略协同与城乡融合要求。"
    (fun f =>
      { urbanRuralIntegrationCompliant :=
          f.regionalStrategiesSynergized.and f.urbanRuralInfraAndPublicServicesCoordinated })
    (externalFacts := ["战略协同推进状态及城乡基础设施与公共服务统筹状态。"])

theorem art83_regional_strategy_synergy_iff (f : Art83Facts) :
    ((art83RegionalStrategySynergy.expected f).urbanRuralIntegrationCompliant = .established ↔
      f.regionalStrategiesSynergized = .established ∧
      f.urbanRuralInfraAndPublicServicesCoordinated = .established) ∧
    ((art83RegionalStrategySynergy.expected f).urbanRuralIntegrationCompliant = .negated ↔
      f.regionalStrategiesSynergized = .negated ∨
      f.urbanRuralInfraAndPublicServicesCoordinated = .negated) := by
  simp [art83RegionalStrategySynergy, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art84Facts where
  inUpperOrMiddleReaches : FactStatus
  proposesNewDevelopmentZone : FactStatus
  strictEcoWaterBoundaryControlEnforced : FactStatus
  waterSavingAndSpongeCityAdvanced : FactStatus
  deriving DecidableEq

@[legal_model] structure Art84Result where
  newDevZoneStrictControlTriggered : FactStatus
  urbanControlAndSpongeCityCompliant : FactStatus
  deriving DecidableEq

/-- 第 84 条：强化生态水资源约束和城镇开发边界管控，严格控制黄河流域上中游地区新建各类开发区，推进节水型城市与海绵城市建设。 -/
@[legal_model] def art84UrbanBoundariesAndDevZones : LegalModel (Art84Facts → Art84Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 84 "1"
      "国务院有关部门和黄河流域县级以上地方人民政府应当强化生态环境、水资源等约束和城镇开发边界管控，严格控制黄河流域上中游地区新建各类开发区，推进节水型城市、海绵城市建设，提升城市综合承载能力和公共服务能力。")
    "在黄河流域上中游地区新建各类开发区触发本条严格控制；同步须强化生态、水资源和城镇开发边界管控并推进节水型与海绵城市建设。"
    "本条对新建各类开发区的地域严控明文限定于黄河流域“上中游地区”。"
    (fun f =>
      { newDevZoneStrictControlTriggered :=
          f.inUpperOrMiddleReaches.and f.proposesNewDevelopmentZone
        urbanControlAndSpongeCityCompliant :=
          f.strictEcoWaterBoundaryControlEnforced.and f.waterSavingAndSpongeCityAdvanced })
    (externalFacts := ["是否属上中游地区、是否拟新建开发区、边界约束与海绵城市推进状态。"])

theorem art84_urban_boundaries_and_dev_zones_iff (f : Art84Facts) :
    ((art84UrbanBoundariesAndDevZones.expected f).newDevZoneStrictControlTriggered = .established ↔
      f.inUpperOrMiddleReaches = .established ∧ f.proposesNewDevelopmentZone = .established) ∧
    ((art84UrbanBoundariesAndDevZones.expected f).newDevZoneStrictControlTriggered = .negated ↔
      f.inUpperOrMiddleReaches = .negated ∨ f.proposesNewDevelopmentZone = .negated) ∧
    ((art84UrbanBoundariesAndDevZones.expected f).urbanControlAndSpongeCityCompliant = .established ↔
      f.strictEcoWaterBoundaryControlEnforced = .established ∧ f.waterSavingAndSpongeCityAdvanced = .established) ∧
    ((art84UrbanBoundariesAndDevZones.expected f).urbanControlAndSpongeCityCompliant = .negated ↔
      f.strictEcoWaterBoundaryControlEnforced = .negated ∨ f.waterSavingAndSpongeCityAdvanced = .negated) := by
  simp [art84UrbanBoundariesAndDevZones, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art85Facts where
  ruralLayoutScientificallyPlanned : FactStatus
  ruralInfraAndGreenEnergyEncouraged : FactStatus
  ecoLivableVillageAdvanced : FactStatus
  deriving DecidableEq

@[legal_model] structure Art85Result where
  ruralRevitalizationCompliant : FactStatus
  deriving DecidableEq

/-- 第 85 条：科学规划乡村布局、统筹生态保护与乡村发展、鼓励绿色低碳能源、建设生态宜居美丽乡村。 -/
@[legal_model] def art85EcoLivableRuralDevelopment : LegalModel (Art85Facts → Art85Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 85 "1"
      "国务院有关部门和黄河流域县级以上地方人民政府应当科学规划乡村布局，统筹生态保护与乡村发展，加强农村基础设施建设，推进农村产业融合发展，鼓励使用绿色低碳能源，加快推进农房和村庄建设现代化，塑造乡村风貌，建设生态宜居美丽乡村。")
    "乡村规划建设须同时统筹科学布局、基础设施与绿色低碳能源推广及生态宜居美丽乡村目标。"
    "农村绿色发展指导规范。"
    (fun f =>
      { ruralRevitalizationCompliant := FactStatus.all
          [f.ruralLayoutScientificallyPlanned, f.ruralInfraAndGreenEnergyEncouraged,
           f.ecoLivableVillageAdvanced] })
    (externalFacts := ["乡村科学规划、基础设施与绿色能源推广及生态宜居村庄建设状态。"])

theorem art85_eco_livable_rural_development_iff (f : Art85Facts) :
    ((art85EcoLivableRuralDevelopment.expected f).ruralRevitalizationCompliant = .established ↔
      f.ruralLayoutScientificallyPlanned = .established ∧
      f.ruralInfraAndGreenEnergyEncouraged = .established ∧
      f.ecoLivableVillageAdvanced = .established) ∧
    ((art85EcoLivableRuralDevelopment.expected f).ruralRevitalizationCompliant = .negated ↔
      f.ruralLayoutScientificallyPlanned = .negated ∨
      f.ruralInfraAndGreenEnergyEncouraged = .negated ∨
      f.ecoLivableVillageAdvanced = .negated) := by
  simp [art85EcoLivableRuralDevelopment, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第 86 条第 2 款明列须开展清洁生产并依法实施强制性清洁生产审核的六大行业。 -/
@[legal_model, legal_non_action] inductive CleanerProductionIndustry where
  | coal | thermalPower | steel | coking | chemical | nonferrousMetals
  deriving DecidableEq

@[legal_model] def art86CleanerProductionIndustries : LegalModel (List CleanerProductionIndustry) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 86 "2"
      "黄河流域煤炭、火电、钢铁、焦化、化工、有色金属等行业应当开展清洁生产，依法实施强制性清洁生产审核。")
    "明列煤炭、火电、钢铁、焦化、化工、有色金属六大行业强制清洁生产审核，保留“等”字开放扩展入口。"
    "其他依法纳入强制审核范围的行业由 `isOtherMandatoryAuditIndustry` 另核。"
    [.coal, .thermalPower, .steel, .coking, .chemical, .nonferrousMetals]

@[legal_model] def art86CleanerProductionIndustryTerms :
    LegalModel.EnumerationMapping art86CleanerProductionIndustries :=
  art86CleanerProductionIndustries.mapAtoms
    [("煤炭", .coal), ("火电", .thermalPower), ("钢铁", .steel),
     ("焦化", .coking), ("化工", .chemical), ("有色金属", .nonferrousMetals)]

@[legal_model] structure Art86Facts where
  isHighWaterUse : FactStatus
  isHighPollution : FactStatus
  isHighEnergyConsumption : FactStatus
  /-- 第 2 款六大明列行业身份（`.named _` 命中明列行业，`.excluded` 已查明排除全部六大行业，`.unknown` 明列身份尚待核查）。 -/
  namedIndustry : NamedMembership CleanerProductionIndustry
  isOtherMandatoryAuditIndustry : FactStatus
  cleanerProductionAndMandatoryAuditDone : FactStatus
  localGovPromotesCleanRetrofit : FactStatus
  deriving DecidableEq

@[legal_model] structure Art86Result where
  strictProjectRestrictionTriggered : FactStatus
  mandatoryCleanerProductionRequired : FactStatus
  cleanerProductionCompliant : FactStatus
  localGreenManufacturingCompliant : FactStatus
  deriving DecidableEq

/-- 第 86 条：严格限制高耗水、高污染或者高耗能项目；六大重点行业强制性清洁生产审核（显式区分命中、已排除与明列身份未知）；地方政府推动企业清洁化改造。 -/
@[legal_model] def art86IndustrialLayoutAndCleanerProduction : LegalModel (Art86Facts → Art86Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 86 "1"
      "黄河流域产业结构和布局应当与黄河流域生态系统和资源环境承载能力相适应。严格限制在黄河流域布局高耗水、高污染或者高耗能项目。")
    "高耗水、高污染、高耗能三者具备其一即触发严格限制布局；属煤炭、火电、钢铁、焦化、化工、有色金属等行业即触发清洁生产与强制性清洁生产审核义务，明列行业身份未查明且排除其他行业时保持 `.undetermined`。"
    "严格保留第 1 款“或者”析取逻辑及第 2 款六行业明列范围与三态未知保留。"
    (fun f =>
      let inNamed : FactStatus := namedMembershipStatus f.namedIndustry
      let reqAudit := inNamed.or f.isOtherMandatoryAuditIndustry
      { strictProjectRestrictionTriggered :=
          fsAny [f.isHighWaterUse, f.isHighPollution, f.isHighEnergyConsumption]
        mandatoryCleanerProductionRequired := reqAudit
        cleanerProductionCompliant :=
          fsImplies reqAudit f.cleanerProductionAndMandatoryAuditDone
        localGreenManufacturingCompliant := f.localGovPromotesCleanRetrofit })
    (supporting :=
      [.related art86CleanerProductionIndustries.reading.source "第 86 条第 2 款六大重点行业强制性清洁生产审核",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 86 "3"
          "黄河流域县级以上地方人民政府应当采取措施，推动企业实施清洁化改造，组织推广应用工业节能、资源综合利用等先进适用的技术装备，完善绿色制造体系。")
          "第 86 条第 3 款地方政府清洁化改造与绿色制造体系"])
    (externalFacts := ["项目三高属性、是否命中六大明列行业（区分命中/已排除/未知）、是否属其他强制审核行业、清洁生产与强制审核履行状态及地方清洁化改造推进状态。"])

theorem art86_industrial_layout_and_cleaner_production_iff (f : Art86Facts) :
    ((art86IndustrialLayoutAndCleanerProduction.expected f).strictProjectRestrictionTriggered = .established ↔
      f.isHighWaterUse = .established ∨ f.isHighPollution = .established ∨
      f.isHighEnergyConsumption = .established) ∧
    ((art86IndustrialLayoutAndCleanerProduction.expected f).strictProjectRestrictionTriggered = .negated ↔
      f.isHighWaterUse = .negated ∧ f.isHighPollution = .negated ∧
      f.isHighEnergyConsumption = .negated) ∧
    ((art86IndustrialLayoutAndCleanerProduction.expected f).mandatoryCleanerProductionRequired = .established ↔
      (∃ i, f.namedIndustry = .named i) ∨ f.isOtherMandatoryAuditIndustry = .established) ∧
    ((art86IndustrialLayoutAndCleanerProduction.expected f).mandatoryCleanerProductionRequired = .negated ↔
      f.namedIndustry = .excluded ∧ f.isOtherMandatoryAuditIndustry = .negated) ∧
    ((art86IndustrialLayoutAndCleanerProduction.expected f).cleanerProductionCompliant = .established ↔
      (f.namedIndustry = .excluded ∧ f.isOtherMandatoryAuditIndustry = .negated) ∨
      f.cleanerProductionAndMandatoryAuditDone = .established) ∧
    ((art86IndustrialLayoutAndCleanerProduction.expected f).cleanerProductionCompliant = .negated ↔
      ((∃ i, f.namedIndustry = .named i) ∨ f.isOtherMandatoryAuditIndustry = .established) ∧
      f.cleanerProductionAndMandatoryAuditDone = .negated) ∧
    ((art86IndustrialLayoutAndCleanerProduction.expected f).localGreenManufacturingCompliant = .established ↔
      f.localGovPromotesCleanRetrofit = .established) ∧
    ((art86IndustrialLayoutAndCleanerProduction.expected f).localGreenManufacturingCompliant = .negated ↔
      f.localGovPromotesCleanRetrofit = .negated) := by
  cases hi : f.namedIndustry with
  | named ind =>
    simp [art86IndustrialLayoutAndCleanerProduction, LegalModel.literal, hi, namedMembershipStatus,
      fsAny, fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
      fs_implies_eq_established_iff, fs_implies_eq_negated_iff]
  | excluded =>
    simp [art86IndustrialLayoutAndCleanerProduction, LegalModel.literal, hi, namedMembershipStatus,
      fsAny, fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
      fs_implies_eq_established_iff, fs_implies_eq_negated_iff]
  | unknown =>
    simp [art86IndustrialLayoutAndCleanerProduction, LegalModel.literal, hi, namedMembershipStatus,
      fsAny, fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
      fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

@[legal_model] structure Art87Facts where
  newInfraNetworkImproved : FactStatus
  manufacturingAndResourceTransitionDone : FactStatus
  cleanEnergyAndCarbonGoalsAdvanced : FactStatus
  deriving DecidableEq

@[legal_model] structure Art87Result where
  infraAndLowCarbonTransitionCompliant : FactStatus
  deriving DecidableEq

/-- 第 87 条：新型基础设施建设、制造业高质量发展与资源型产业转型、清洁低碳能源及碳达峰碳中和工作。 -/
@[legal_model] def art87InfraAndCarbonNeutrality : LegalModel (Art87Facts → Art87Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 87 "2"
      "黄河流域县级以上地方人民政府应当推动制造业高质量发展和资源型产业转型，因地制宜发展特色优势现代产业和清洁低碳能源，推动产业结构、能源结构、交通运输结构等优化调整，推进碳达峰碳中和工作。")
    "地方政府须协同推进制造业升级、资源型产业转型、结构优化调整与碳达峰碳中和工作，配合国家新型基础设施网络建设。"
    "涵括第 87 条两款要求。"
    (fun f =>
      { infraAndLowCarbonTransitionCompliant := FactStatus.all
          [f.newInfraNetworkImproved, f.manufacturingAndResourceTransitionDone,
           f.cleanEnergyAndCarbonGoalsAdvanced] })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 87 "1"
        "国家鼓励黄河流域开展新型基础设施建设，完善交通运输、水利、能源、防灾减灾等基础设施网络。")
      "第 87 条第 1 款新型基础设施网络建设"])
    (externalFacts := ["新型基础设施网络、制造业资源型转型及清洁低碳碳达峰碳中和推进状态。"])

theorem art87_infra_and_carbon_neutrality_iff (f : Art87Facts) :
    ((art87InfraAndCarbonNeutrality.expected f).infraAndLowCarbonTransitionCompliant = .established ↔
      f.newInfraNetworkImproved = .established ∧ f.manufacturingAndResourceTransitionDone = .established ∧
      f.cleanEnergyAndCarbonGoalsAdvanced = .established) ∧
    ((art87InfraAndCarbonNeutrality.expected f).infraAndLowCarbonTransitionCompliant = .negated ↔
      f.newInfraNetworkImproved = .negated ∨ f.manufacturingAndResourceTransitionDone = .negated ∨
      f.cleanEnergyAndCarbonGoalsAdvanced = .negated) := by
  simp [art87InfraAndCarbonNeutrality, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art88Facts where
  modernAgAndSalineTechSupported : FactStatus
  agStructureAdjustedForFoodSecurity : FactStatus
  deriving DecidableEq

@[legal_model] structure Art88Result where
  modernAgricultureCompliant : FactStatus
  deriving DecidableEq

/-- 第 88 条：高标准农田、种质与制种基地、盐碱地农业技术、地理标志产品保护及服务国家粮食安全战略。 -/
@[legal_model] def art88ModernAgricultureAndFoodSecurity : LegalModel (Art88Facts → Art88Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 88 "2"
      "国务院有关部门和黄河流域县级以上地方人民政府应当组织调整农业产业结构，优化农业产业布局，发展区域优势农业产业，服务国家粮食安全战略。")
    "农业产业结构调整与布局优化须服务国家粮食安全战略，并与高标准农田及盐碱地农业技术支持协同。"
    "涵括第 88 条两款农业发展规范。"
    (fun f =>
      { modernAgricultureCompliant :=
          f.modernAgAndSalineTechSupported.and f.agStructureAdjustedForFoodSecurity })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 88 "1"
        "国家鼓励、支持黄河流域建设高标准农田、现代畜牧业生产基地以及种质资源和制种基地，因地制宜开展盐碱地农业技术研究、开发和应用，支持地方品种申请地理标志产品保护，发展现代农业服务业。")
      "第 88 条第 1 款高标准农田、盐碱地农业技术与地理标志支持"])
    (externalFacts := ["高标准农田/盐碱地农业支持状态及服务粮食安全的农业布局调整状态。"])

theorem art88_modern_agriculture_and_food_security_iff (f : Art88Facts) :
    ((art88ModernAgricultureAndFoodSecurity.expected f).modernAgricultureCompliant = .established ↔
      f.modernAgAndSalineTechSupported = .established ∧ f.agStructureAdjustedForFoodSecurity = .established) ∧
    ((art88ModernAgricultureAndFoodSecurity.expected f).modernAgricultureCompliant = .negated ↔
      f.modernAgAndSalineTechSupported = .negated ∨ f.agStructureAdjustedForFoodSecurity = .negated) := by
  simp [art88ModernAgricultureAndFoodSecurity, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art89Facts where
  sciTechAndSocialCapitalGuided : FactStatus
  techTransferFundAndProcurementUsed : FactStatus
  deriving DecidableEq

@[legal_model] structure Art89Result where
  sciTechCommercializationCompliant : FactStatus
  deriving DecidableEq

/-- 第 89 条：鼓励支持科技创新、引导社会资金设立科技成果转化基金及综合运用政府采购、技术标准、激励机制。 -/
@[legal_model] def art89SciTechCommercialization : LegalModel (Art89Facts → Art89Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 89 "1"
      "国务院有关部门和黄河流域县级以上地方人民政府应当鼓励、支持黄河流域科技创新，引导社会资金参与科技成果开发和推广应用，提升黄河流域科技创新能力。")
    "政府部门须引导社会资金参与科技成果开发推广并支持设立科技成果转化基金、综合运用政府采购与技术标准激励。"
    "涵括第 89 条两款科技创新转化支持措施。"
    (fun f =>
      { sciTechCommercializationCompliant :=
          f.sciTechAndSocialCapitalGuided.and f.techTransferFundAndProcurementUsed })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 89 "2"
        "国家支持社会资金设立黄河流域科技成果转化基金，完善科技投融资体系，综合运用政府采购、技术标准、激励机制等促进科技成果转化。")
      "第 89 条第 2 款科技成果转化基金与激励机制"])
    (externalFacts := ["社会资金引导及成果转化基金与政策工具综合运用状态。"])

theorem art89_scitech_commercialization_iff (f : Art89Facts) :
    ((art89SciTechCommercialization.expected f).sciTechCommercializationCompliant = .established ↔
      f.sciTechAndSocialCapitalGuided = .established ∧ f.techTransferFundAndProcurementUsed = .established) ∧
    ((art89SciTechCommercialization.expected f).sciTechCommercializationCompliant = .negated ↔
      f.sciTechAndSocialCapitalGuided = .negated ∨ f.techTransferFundAndProcurementUsed = .negated) := by
  simp [art89SciTechCommercialization, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art90Facts where
  residentsEcoAwarenessEnhanced : FactStatus
  greenLowCarbonLifestyleGuided : FactStatus
  deriving DecidableEq

@[legal_model] structure Art90Result where
  greenLifestyleGuidanceCompliant : FactStatus
  deriving DecidableEq

/-- 第 90 条：地方政府提高城乡居民生态环境与资源禀赋认识，支持引导绿色低碳生活方式。 -/
@[legal_model] def art90GreenLowCarbonLifestyle : LegalModel (Art90Facts → Art90Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 90 "1"
      "黄河流域县级以上地方人民政府及其有关部门应当采取有效措施，提高城乡居民对本行政区域生态环境、资源禀赋的认识，支持、引导居民形成绿色低碳的生活方式。")
    "地方政府及其部门须同时落实提升居民生态资源认识与支持引导绿色低碳生活方式两项义务。"
    "居民生活端绿色转型引导规范。"
    (fun f =>
      { greenLifestyleGuidanceCompliant :=
          f.residentsEcoAwarenessEnhanced.and f.greenLowCarbonLifestyleGuided })
    (externalFacts := ["提升认识有效措施及绿色低碳生活引导状态。"])

theorem art90_green_low_carbon_lifestyle_iff (f : Art90Facts) :
    ((art90GreenLowCarbonLifestyle.expected f).greenLifestyleGuidanceCompliant = .established ↔
      f.residentsEcoAwarenessEnhanced = .established ∧ f.greenLowCarbonLifestyleGuided = .established) ∧
    ((art90GreenLowCarbonLifestyle.expected f).greenLifestyleGuidanceCompliant = .negated ↔
      f.residentsEcoAwarenessEnhanced = .negated ∨ f.greenLowCarbonLifestyleGuided = .negated) := by
  simp [art90GreenLowCarbonLifestyle, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第八章：黄河文化保护传承弘扬（第 91–99 条） -/

@[legal_model] structure Art91Facts where
  nationalCulturePlanImplemented : FactStatus
  localPublicCulturalServicesProvided : FactStatus
  deriving DecidableEq

@[legal_model] structure Art91Result where
  culturePlanAndServiceCompliant : FactStatus
  deriving DecidableEq

/-- 第 91 条：国务院文旅部门会同有关部门编制实施黄河文化保护传承弘扬规划，地方提供优质公共文化服务。 -/
@[legal_model] def art91YellowRiverCulturePlan : LegalModel (Art91Facts → Art91Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 91 "1"
      "国务院文化和旅游主管部门应当会同国务院有关部门编制并实施黄河文化保护传承弘扬规划，加强统筹协调，推动黄河文化体系建设。")
    "中央编规划推体系建设与地方提供优质公共文化服务协同构成第 91 条两款职责。"
    "文化保护规划与公共服务基础规范。"
    (fun f =>
      { culturePlanAndServiceCompliant :=
          f.nationalCulturePlanImplemented.and f.localPublicCulturalServicesProvided })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 91 "2"
        "黄河流域县级以上地方人民政府及其文化和旅游等主管部门应当加强黄河文化保护传承弘扬，提供优质公共文化服务，丰富城乡居民精神文化生活。")
      "第 91 条第 2 款地方公共文化服务义务"])
    (externalFacts := ["国家文化规划实施及地方优质公共文化服务提供状态。"])

theorem art91_yellow_river_culture_plan_iff (f : Art91Facts) :
    ((art91YellowRiverCulturePlan.expected f).culturePlanAndServiceCompliant = .established ↔
      f.nationalCulturePlanImplemented = .established ∧ f.localPublicCulturalServicesProvided = .established) ∧
    ((art91YellowRiverCulturePlan.expected f).culturePlanAndServiceCompliant = .negated ↔
      f.nationalCulturePlanImplemented = .negated ∨ f.localPublicCulturalServicesProvided = .negated) := by
  simp [art91YellowRiverCulturePlan, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art92Facts where
  cultureAndRiverGovernanceHistoryResearched : FactStatus
  creativeTransformationPromoted : FactStatus
  deriving DecidableEq

@[legal_model] structure Art92Result where
  cultureHistoryResearchCompliant : FactStatus
  deriving DecidableEq

/-- 第 92 条：组织开展黄河文化和治河历史研究，推动创造性转化和创新性发展。 -/
@[legal_model] def art92CultureAndRiverHistoryResearch : LegalModel (Art92Facts → Art92Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 92 "1"
      "国务院文化和旅游主管部门应当会同国务院有关部门和黄河流域省级人民政府，组织开展黄河文化和治河历史研究，推动黄河文化创造性转化和创新性发展。")
    "文旅主管部门须会同有关部门和省级政府开展黄河文化与治河历史研究并推动创造性转化、创新性发展。"
    "文化研究与创新发展职责。"
    (fun f =>
      { cultureHistoryResearchCompliant :=
          f.cultureAndRiverGovernanceHistoryResearched.and f.creativeTransformationPromoted })
    (externalFacts := ["黄河文化与治河历史研究及创造性转化创新性发展落实状态。"])

theorem art92_culture_history_research_iff (f : Art92Facts) :
    ((art92CultureAndRiverHistoryResearch.expected f).cultureHistoryResearchCompliant = .established ↔
      f.cultureAndRiverGovernanceHistoryResearched = .established ∧
      f.creativeTransformationPromoted = .established) ∧
    ((art92CultureAndRiverHistoryResearch.expected f).cultureHistoryResearchCompliant = .negated ↔
      f.cultureAndRiverGovernanceHistoryResearched = .negated ∨
      f.creativeTransformationPromoted = .negated) := by
  simp [art92CultureAndRiverHistoryResearch, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art93Facts where
  surveyIdentificationAndArchivingDone : FactStatus
  cultureDatabaseBuilt : FactStatus
  publicDataOpenSharingPromoted : FactStatus
  deriving DecidableEq

@[legal_model] structure Art93Result where
  cultureDatabaseAndSharingCompliant : FactStatus
  deriving DecidableEq

/-- 第 93 条：黄河文化资源调查认定、重要文化遗产记录建档、建立基础数据库及公共数据开放共享。 -/
@[legal_model] def art93CulturalResourceDatabase : LegalModel (Art93Facts → Art93Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 93 "1"
      "国务院文化和旅游主管部门应当会同国务院有关部门组织指导黄河文化资源调查和认定，对文物古迹、非物质文化遗产、古籍文献等重要文化遗产进行记录、建档，建立黄河文化资源基础数据库，推动黄河文化资源整合利用和公共数据开放共享。")
    "须同步落实调查认定建档、建立基础数据库及推动整合利用和公共数据开放共享三项任务。"
    "文化数字化与公共数据共享职责。"
    (fun f =>
      { cultureDatabaseAndSharingCompliant := FactStatus.all
          [f.surveyIdentificationAndArchivingDone, f.cultureDatabaseBuilt,
           f.publicDataOpenSharingPromoted] })
    (externalFacts := ["调查认定建档、基础数据库建设及公共数据开放共享状态。"])

theorem art93_cultural_resource_database_iff (f : Art93Facts) :
    ((art93CulturalResourceDatabase.expected f).cultureDatabaseAndSharingCompliant = .established ↔
      f.surveyIdentificationAndArchivingDone = .established ∧
      f.cultureDatabaseBuilt = .established ∧
      f.publicDataOpenSharingPromoted = .established) ∧
    ((art93CulturalResourceDatabase.expected f).cultureDatabaseAndSharingCompliant = .negated ↔
      f.surveyIdentificationAndArchivingDone = .negated ∨
      f.cultureDatabaseBuilt = .negated ∨
      f.publicDataOpenSharingPromoted = .negated) := by
  simp [art93CulturalResourceDatabase, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art94Facts where
  tangibleAndWaterHeritageGradedProtected : FactStatus
  ichRepresentativeDirectoryAndExperienceBuilt : FactStatus
  deriving DecidableEq

@[legal_model] structure Art94Result where
  heritageAndIchProtectionCompliant : FactStatus
  deriving DecidableEq

/-- 第 94 条：历史文化名城名镇名村、古河道/古堤防/古灌溉水文化遗产分级分类监管及非遗代表性项目名录与传承体验设施。 -/
@[legal_model] def art94TangibleAndIntangibleHeritage : LegalModel (Art94Facts → Art94Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 94 "1"
      "国家加强黄河流域历史文化名城名镇名村、历史文化街区、文物、历史建筑、传统村落、少数民族特色村寨和古河道、古堤防、古灌溉工程等水文化遗产以及农耕文化遗产、地名文化遗产等的保护。国务院住房和城乡建设、文化和旅游、文物等主管部门和黄河流域县级以上地方人民政府有关部门按照职责分工和分级保护、分类实施的原则，加强监督管理。")
    "物质与水文化遗产按分级保护、分类实施原则监管，并同步完善非物质文化遗产代表性项目名录体系与传承体验设施。"
    "涵括第 94 条第 1 款物质/水文化遗产与第 2 款非遗保护。"
    (fun f =>
      { heritageAndIchProtectionCompliant :=
          f.tangibleAndWaterHeritageGradedProtected.and f.ichRepresentativeDirectoryAndExperienceBuilt })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 94 "2"
        "国家加强黄河流域非物质文化遗产保护。国务院文化和旅游等主管部门和黄河流域县级以上地方人民政府有关部门应当完善黄河流域非物质文化遗产代表性项目名录体系，推进传承体验设施建设，加强代表性项目保护传承。")
      "第 94 条第 2 款非物质文化遗产名录与传承体验设施"])
    (externalFacts := ["物质与水文化遗产分级分类监管状态及非遗名录与传承设施状态。"])

theorem art94_tangible_and_intangible_heritage_iff (f : Art94Facts) :
    ((art94TangibleAndIntangibleHeritage.expected f).heritageAndIchProtectionCompliant = .established ↔
      f.tangibleAndWaterHeritageGradedProtected = .established ∧
      f.ichRepresentativeDirectoryAndExperienceBuilt = .established) ∧
    ((art94TangibleAndIntangibleHeritage.expected f).heritageAndIchProtectionCompliant = .negated ↔
      f.tangibleAndWaterHeritageGradedProtected = .negated ∨
      f.ichRepresentativeDirectoryAndExperienceBuilt = .negated) := by
  simp [art94TangibleAndIntangibleHeritage, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art95Facts where
  revolutionaryRelicsProtected : FactStatus
  patrioticEducationBasesBuilt : FactStatus
  deriving DecidableEq

@[legal_model] structure Art95Result where
  redCultureProtectionCompliant : FactStatus
  deriving DecidableEq

/-- 第 95 条：加强具有革命纪念意义的文物和遗迹保护，建设革命传统教育、爱国主义教育基地，传承弘扬黄河红色文化。 -/
@[legal_model] def art95RedCultureHeritage : LegalModel (Art95Facts → Art95Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 95 "1"
      "国家加强黄河流域具有革命纪念意义的文物和遗迹保护，建设革命传统教育、爱国主义教育基地，传承弘扬黄河红色文化。")
    "革命纪念文物遗迹保护与革命传统/爱国主义教育基地建设共同构成黄河红色文化传承弘扬要求。"
    "红色文化专项保护规范。"
    (fun f =>
      { redCultureProtectionCompliant :=
          f.revolutionaryRelicsProtected.and f.patrioticEducationBasesBuilt })
    (externalFacts := ["革命文物遗迹保护与教育基地建设状态。"])

theorem art95_red_culture_heritage_iff (f : Art95Facts) :
    ((art95RedCultureHeritage.expected f).redCultureProtectionCompliant = .established ↔
      f.revolutionaryRelicsProtected = .established ∧ f.patrioticEducationBasesBuilt = .established) ∧
    ((art95RedCultureHeritage.expected f).redCultureProtectionCompliant = .negated ↔
      f.revolutionaryRelicsProtected = .negated ∨ f.patrioticEducationBasesBuilt = .negated) := by
  simp [art95RedCultureHeritage, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art96Facts where
  resourcesAndInformatizationIntegrated : FactStatus
  organizedByNdrcAndCultureTourism : FactStatus
  deriving DecidableEq

@[legal_model] structure Art96Result where
  nationalCulturalParkCompliant : FactStatus
  deriving DecidableEq

/-- 第 96 条：建设黄河国家文化公园，统筹文化遗产与水工程等资源，由国务院发展改革部门和文旅主管部门组织开展。 -/
@[legal_model] def art96NationalCulturalPark : LegalModel (Art96Facts → Art96Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 96 "2"
      "国务院发展改革部门、文化和旅游主管部门组织开展黄河国家文化公园建设。")
    "黄河国家文化公园由发展改革部门与文化和旅游主管部门共同组织，统筹文化遗产、博物馆、水工程等资源并运用信息化手段系统展示。"
    "涵盖第 96 条两款建设主体与资源统筹要求。"
    (fun f =>
      { nationalCulturalParkCompliant :=
          f.resourcesAndInformatizationIntegrated.and f.organizedByNdrcAndCultureTourism })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 96 "1"
        "国家建设黄河国家文化公园，统筹利用文化遗产地以及博物馆、纪念馆、展览馆、教育基地、水工程等资源，综合运用信息化手段,系统展示黄河文化。")
      "第 96 条第 1 款黄河国家文化公园资源统筹与系统展示"])
    (externalFacts := ["资源统筹信息化展示及发改与文旅双部门组织状态。"])

theorem art96_national_cultural_park_iff (f : Art96Facts) :
    ((art96NationalCulturalPark.expected f).nationalCulturalParkCompliant = .established ↔
      f.resourcesAndInformatizationIntegrated = .established ∧
      f.organizedByNdrcAndCultureTourism = .established) ∧
    ((art96NationalCulturalPark.expected f).nationalCulturalParkCompliant = .negated ↔
      f.resourcesAndInformatizationIntegrated = .negated ∨
      f.organizedByNdrcAndCultureTourism = .negated) := by
  simp [art96NationalCulturalPark, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art97Facts where
  publicServiceProcurementSupported : FactStatus
  cultureIntegratedIntoUrbanRuralAndWaterInfra : FactStatus
  deriving DecidableEq

@[legal_model] structure Art97Result where
  publicCultureAndInfraIntegrationCompliant : FactStatus
  deriving DecidableEq

/-- 第 97 条：采取政府购买服务支持社会提供公共文化服务，地方将黄河文化融入城乡建设和水利工程等基础设施建设。 -/
@[legal_model] def art97PublicCultureServicesAndInfra : LegalModel (Art97Facts → Art97Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 97 "2"
      "黄河流域县级以上地方人民政府及其有关部门应当组织将黄河文化融入城乡建设和水利工程等基础设施建设。")
    "国家支持社会力量通过政府购买服务提供公共文化服务，地方政府须组织将黄河文化融入城乡建设和水利工程等基础设施建设。"
    "涵括第 97 条两款规范。"
    (fun f =>
      { publicCultureAndInfraIntegrationCompliant :=
          f.publicServiceProcurementSupported.and f.cultureIntegratedIntoUrbanRuralAndWaterInfra })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 97 "1"
        "国家采取政府购买服务等措施，支持单位和个人参与提供反映黄河流域特色、体现黄河文化精神、适宜普及推广的公共文化服务。")
      "第 97 条第 1 款政府购买公共文化服务支持"])
    (externalFacts := ["政府购买服务支持及城乡与水利基础设施文化融入状态。"])

theorem art97_public_culture_services_and_infra_iff (f : Art97Facts) :
    ((art97PublicCultureServicesAndInfra.expected f).publicCultureAndInfraIntegrationCompliant = .established ↔
      f.publicServiceProcurementSupported = .established ∧
      f.cultureIntegratedIntoUrbanRuralAndWaterInfra = .established) ∧
    ((art97PublicCultureServicesAndInfra.expected f).publicCultureAndInfraIntegrationCompliant = .negated ↔
      f.publicServiceProcurementSupported = .negated ∨
      f.cultureIntegratedIntoUrbanRuralAndWaterInfra = .negated) := by
  simp [art97PublicCultureServicesAndInfra, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

@[legal_model] structure Art98Facts where
  cultureIndustryAndTourismBeltPromoted : FactStatus
  isYellowRiverTourismActivity : FactStatus
  meetsFloodAndRiverLakeManagementReq : FactStatus
  avoidsDamagingEcologyAndCulturalHeritage : FactStatus
  deriving DecidableEq

@[legal_model] structure Art98Result where
  cultureTourismBeltCompliant : FactStatus
  tourismActivityLawful : FactStatus
  deriving DecidableEq

/-- 第 98 条：推动文化产业深度融合与建设黄河文化旅游带；黄河流域旅游活动必须符合防洪和河道湖泊管理要求且避免破坏生态环境和文化遗产。 -/
@[legal_model] def art98CultureTourismAndFloodEcoBounds : LegalModel (Art98Facts → Art98Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 98 "3"
      "黄河流域旅游活动应当符合黄河防洪和河道、湖泊管理要求，避免破坏生态环境和文化遗产。")
    "开展黄河流域旅游活动必须同时满足符合防洪与河湖管理要求、避免破坏生态环境和文化遗产两项法定底线。"
    "文旅融合与旅游开发不得突破防洪安全与生态/文化遗产保护红线。"
    (fun f =>
      { cultureTourismBeltCompliant := f.cultureIndustryAndTourismBeltPromoted
        tourismActivityLawful :=
          fsImplies f.isYellowRiverTourismActivity
            (f.meetsFloodAndRiverLakeManagementReq.and f.avoidsDamagingEcologyAndCulturalHeritage) })
    (supporting :=
      [.related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 98 "1"
          "黄河流域县级以上地方人民政府应当以保护传承弘扬黄河文化为重点，推动文化产业发展，促进文化产业与农业、水利、制造业、交通运输业、服务业等深度融合。")
          "第 98 条第 1 款文化产业深度融合",
       .related (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 98 "2"
          "国务院文化和旅游主管部门应当会同国务院有关部门统筹黄河文化、流域水景观和水工程等资源，建设黄河文化旅游带。黄河流域县级以上地方人民政府文化和旅游主管部门应当结合当地实际，推动本行政区域旅游业发展，展示和弘扬黄河文化。")
          "第 98 条第 2 款黄河文化旅游带建设"])
    (externalFacts := ["文旅融合与旅游带推进状态、旅游活动属性及防洪河湖/生态文化底线符合性。"])

theorem art98_culture_tourism_and_flood_eco_bounds_iff (f : Art98Facts) :
    ((art98CultureTourismAndFloodEcoBounds.expected f).cultureTourismBeltCompliant = .established ↔
      f.cultureIndustryAndTourismBeltPromoted = .established) ∧
    ((art98CultureTourismAndFloodEcoBounds.expected f).cultureTourismBeltCompliant = .negated ↔
      f.cultureIndustryAndTourismBeltPromoted = .negated) ∧
    ((art98CultureTourismAndFloodEcoBounds.expected f).tourismActivityLawful = .established ↔
      f.isYellowRiverTourismActivity = .negated ∨
      (f.meetsFloodAndRiverLakeManagementReq = .established ∧
       f.avoidsDamagingEcologyAndCulturalHeritage = .established)) ∧
    ((art98CultureTourismAndFloodEcoBounds.expected f).tourismActivityLawful = .negated ↔
      f.isYellowRiverTourismActivity = .established ∧
      (f.meetsFloodAndRiverLakeManagementReq = .negated ∨
       f.avoidsDamagingEcologyAndCulturalHeritage = .negated)) := by
  simp [art98CultureTourismAndFloodEcoBounds, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_implies_eq_established_iff, fs_implies_eq_negated_iff]

@[legal_model] structure Art99Facts where
  literaryArtCreationSupportedAndProtected : FactStatus
  intlDisseminationAndExchangePromoted : FactStatus
  deriving DecidableEq

@[legal_model] structure Art99Result where
  cultureCreationAndDisseminationCompliant : FactStatus
  deriving DecidableEq

/-- 第 99 条：鼓励支持保护黄河题材文艺创作，加强国际传播与文化交流合作。 -/
@[legal_model] def art99ArtCreationAndIntlExchange : LegalModel (Art99Facts → Art99Result) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 99 "1"
      "国家鼓励开展黄河题材文艺作品创作。黄河流域县级以上地方人民政府应当加强对黄河题材文艺作品创作的支持和保护。")
    "地方政府负有对黄河题材文艺创作的支持保护义务，并协同推进黄河文化国际传播与交流合作。"
    "涵括第 99 条两款文化创作与国际传播规范。"
    (fun f =>
      { cultureCreationAndDisseminationCompliant :=
          f.literaryArtCreationSupportedAndProtected.and f.intlDisseminationAndExchangePromoted })
    (supporting := [.related
      (.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 99 "2"
        "国家加强黄河文化宣传，促进黄河文化国际传播，鼓励、支持举办黄河文化交流、合作等活动，提高黄河文化影响力。")
      "第 99 条第 2 款黄河文化国际传播与交流合作"])
    (externalFacts := ["文艺创作支持保护状态及国际传播与交流合作状态。"])

theorem art99_art_creation_and_intl_exchange_iff (f : Art99Facts) :
    ((art99ArtCreationAndIntlExchange.expected f).cultureCreationAndDisseminationCompliant = .established ↔
      f.literaryArtCreationSupportedAndProtected = .established ∧
      f.intlDisseminationAndExchangePromoted = .established) ∧
    ((art99ArtCreationAndIntlExchange.expected f).cultureCreationAndDisseminationCompliant = .negated ↔
      f.literaryArtCreationSupportedAndProtected = .negated ∨
      f.intlDisseminationAndExchangePromoted = .negated) := by
  simp [art99ArtCreationAndIntlExchange, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

end CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.QualityDevelopmentAndCulture
