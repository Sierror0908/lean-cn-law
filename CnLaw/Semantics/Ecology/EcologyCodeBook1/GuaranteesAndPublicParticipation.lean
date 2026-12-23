import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Ecology.EcologyCodeBook1.Common

/-!
# 《中华人民共和国生态环境法典》第一编总则：保障措施与信息公开、公众参与（第127至145条）

- **正式法名**：《中华人民共和国生态环境法典》（全国目录 `cn_07_001`）
- **版本与施行**：2026年3月12日通过，2026年8月15日施行；逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/生态环境法典`（第127至145条）。
- **已建模条款**：
  1. 第八章 保障措施（第127至136条）：六类保障政策工具、国务院及县级以上政府预算投入与建设任务匹配、
     参与保护及生态捐赠依法税收优惠、高耗能高污染行业差别化价格政策、财政性资金公共机构绿色优先采购、
     四类绿色金融产品服务、生态环保产业支持、资源环境要素市场交易、先进适用技术推广与废弃物利用、
     为保护生态环境依法转产搬迁关闭之政府支持义务；
  2. 第九章 信息公开与公众参与（第137至145条）：公众知情参与监督权与部门公开便利义务、
     三级官方生态信息发布与公报公开权限、部门协调保证公开信息准确一致、
     生产经营者自愿公开鼓励与重点排污许可/法定主体强制四性披露双轨、四项公众参与原则、
     绿色消费与废弃物循环利用引导、规划/标准/环评公众参与听证征求意见保障、公共事务监督鼓励、
     以及第145条高效便捷举报渠道公布与双轨举报权（违法排污破坏向监管部门举报 vs 政府机关不履职向上级或监察机关举报）。
-/

namespace CnLaw.Semantics.Ecology.EcologyCodeBook1.GuaranteesAndPublicParticipation

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Ecology.EcologyCodeBook1

/-! ## 第八章 保障措施（第127至136条） -/

/-- 第127条明列的六类生态环境保护保障政策措施及兜底“等政策和措施”。 -/
@[legal_model, legal_non_action] inductive GuaranteePolicyInstrument where
  | fiscal
  | taxation
  | pricing
  | procurement
  | finance
  | industry
  | otherPolicyOrMeasure
  deriving DecidableEq, Repr

@[legal_model] def art127PolicyInstruments : LegalModel (List GuaranteePolicyInstrument) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 127) "1" "国家采取有利于保护生态环境的财政、税收、价格、采购、金融、产业等政策和措施。")
    "第127条统摄财政、税收、价格、采购、金融、产业六类生态保护保障政策及兜底“等政策和措施”，由第128至133条逐条展开。"
    "兜底项 `otherPolicyOrMeasure` 对应原文“等”，须另行核实属法定保障政策或措施。"
    [.fiscal, .taxation, .pricing, .procurement, .finance, .industry, .otherPolicyOrMeasure]

@[legal_model] def art127PolicyInstrumentTerms :
    LegalModel.EnumerationMapping art127PolicyInstruments :=
  art127PolicyInstruments.mapAtoms [
    ("财政", .fiscal),
    ("税收", .taxation),
    ("价格", .pricing),
    ("采购", .procurement),
    ("金融", .finance),
    ("产业", .industry),
    ("等", .otherPolicyOrMeasure)
  ]

/-- 第127条：国家采取有利于保护生态环境的保障政策措施实质要件（主体、实际采取行为、政策类别与有利生态保护属性）。 -/
@[legal_model] structure Art127Facts where
  isStateActor : FactStatus
  policyMeasureAdopted : FactStatus
  instrument : GuaranteePolicyInstrument
  isValidOtherPolicyMeasure : FactStatus
  favorableToEcoProtection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art127GuaranteePolicies : LegalModel (Art127Facts → FactStatus) :=
  LegalModel.literal
    art127PolicyInstruments.reading.source
    "须由国家主体实际采取明列六类之一或经核实的兜底保障政策措施，且该措施实质有利于保护生态环境；仅有有利政策建议尚未采取或非国家主体均不成立。"
    "各项具体实施条件见第128至136条。"
    (fun f =>
      let categoryValid := match f.instrument with
        | .otherPolicyOrMeasure => f.isValidOtherPolicyMeasure
        | _ => .established
      fsAnd4 f.isStateActor f.policyMeasureAdopted categoryValid f.favorableToEcoProtection)
    (externalFacts := ["实施主体是否为国家机关或国家层面政策主体", "是否已实际采取该项政策或措施（区分已采取与尚未采取的政策建议）", "若选兜底“等”类措施，其是否属生态保护保障政策或措施", "所采取政策措施是否实质有利于保护生态环境"])

theorem art127_guarantee_policies_full_spec (f : Art127Facts) :
    (art127GuaranteePolicies.expected f = .established ↔
      f.isStateActor = .established ∧
      f.policyMeasureAdopted = .established ∧
      (f.instrument ≠ .otherPolicyOrMeasure ∨ f.isValidOtherPolicyMeasure = .established) ∧
      f.favorableToEcoProtection = .established) ∧
    (art127GuaranteePolicies.expected f = .negated ↔
      f.isStateActor = .negated ∨
      f.policyMeasureAdopted = .negated ∨
      (f.instrument = .otherPolicyOrMeasure ∧ f.isValidOtherPolicyMeasure = .negated) ∨
      f.favorableToEcoProtection = .negated) := by
  cases hi : f.instrument <;>
    simp [art127GuaranteePolicies, LegalModel.literal, hi, fsAnd4_est, fsAnd4_neg]

/-- 第128条：国务院与县级以上地方政府生态环保经费纳入本级预算及投入匹配要件。 -/
@[legal_model] structure Art128Facts where
  isStateCouncilOrCountyAboveLocalGov : FactStatus
  followsFiscalPowerAndExpenditureDivision : FactStatus
  includedInSameLevelBudget : FactStatus
  scaleMatchesTasksAndImprovesEfficiency : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art128FiscalBudgetGuarantee : LegalModel (Art128Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 128) "1"
      "国务院和县级以上地方人民政府应当按照事权和支出责任划分原则，将生态环境保护工作所需经费纳入本级政府预算，加大生态环境保护的财政投入，优化生态文明建设领域财政资源配置，确保投入规模同建设任务相匹配，提高财政资金的使用效益。")
    "国务院和县级以上地方人民政府须依事权与支出责任划分将环保经费纳入本级预算并确保投入规模与建设任务匹配。"
    "具体预算审批程序依《预算法》执行。"
    (fun f => fsAnd4 f.isStateCouncilOrCountyAboveLocalGov f.followsFiscalPowerAndExpenditureDivision
      f.includedInSameLevelBudget f.scaleMatchesTasksAndImprovesEfficiency)
    (externalFacts := ["政府层级、事权支出责任划分、本级预算纳入及规模任务匹配事实"])

theorem art128_fiscal_budget_full_spec (f : Art128Facts) :
    (art128FiscalBudgetGuarantee.expected f = .established ↔
      f.isStateCouncilOrCountyAboveLocalGov = .established ∧
      f.followsFiscalPowerAndExpenditureDivision = .established ∧
      f.includedInSameLevelBudget = .established ∧
      f.scaleMatchesTasksAndImprovesEfficiency = .established) ∧
    (art128FiscalBudgetGuarantee.expected f = .negated ↔
      f.isStateCouncilOrCountyAboveLocalGov = .negated ∨
      f.followsFiscalPowerAndExpenditureDivision = .negated ∨
      f.includedInSameLevelBudget = .negated ∨
      f.scaleMatchesTasksAndImprovesEfficiency = .negated) := by
  simp [art128FiscalBudgetGuarantee, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-- 第129条：参与生态环境保护及为生态环境保护捐赠财产的依法税收优惠双轨要件。 -/
@[legal_model] structure Art129Facts where
  participatesInEcoProtection : FactStatus
  donatesPropertyForEcoProtection : FactStatus
  meetsStatutoryTaxIncentiveConditions : FactStatus
  deriving DecidableEq, Repr

/-- 第129条双输出：`(第1款参与生态保护依法享税收优惠, 第2款捐赠财产依法享税收优惠)`。 -/
@[legal_model] structure Art129Outcome where
  participantTaxIncentive : FactStatus
  donorTaxIncentive : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art129TaxIncentives : LegalModel (Art129Facts → Art129Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 129) "1" "国家对参与生态环境保护的单位和个人，依法给予税收优惠。")
    "参与生态环境保护的单位个人与为生态保护捐赠财产的社会各界，在符合税收法律条件时分别依法享受税收优惠。"
    "具体减免税种、税率及扣除比例以税法及《环境保护税法》等为准。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 129) "2" "国家鼓励并提倡社会各界为生态环境保护捐赠财产，并依法给予税收优惠。") "第129条第2款生态保护公益捐赠税收优惠。"
    ])
    (fun f => ⟨f.participatesInEcoProtection.and f.meetsStatutoryTaxIncentiveConditions,
      f.donatesPropertyForEcoProtection.and f.meetsStatutoryTaxIncentiveConditions⟩)
    (externalFacts := ["是否参与生态环境保护或捐赠财产", "是否符合税收法律法规优惠条件"])

theorem art129_tax_incentives_full_spec (f : Art129Facts) :
    ((art129TaxIncentives.expected f).participantTaxIncentive = .established ↔
      f.participatesInEcoProtection = .established ∧ f.meetsStatutoryTaxIncentiveConditions = .established) ∧
    ((art129TaxIncentives.expected f).participantTaxIncentive = .negated ↔
      f.participatesInEcoProtection = .negated ∨ f.meetsStatutoryTaxIncentiveConditions = .negated) ∧
    ((art129TaxIncentives.expected f).donorTaxIncentive = .established ↔
      f.donatesPropertyForEcoProtection = .established ∧ f.meetsStatutoryTaxIncentiveConditions = .established) ∧
    ((art129TaxIncentives.expected f).donorTaxIncentive = .negated ↔
      f.donatesPropertyForEcoProtection = .negated ∨ f.meetsStatutoryTaxIncentiveConditions = .negated) := by
  simp [art129TaxIncentives, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第130条：高耗能高污染行业依法实行差别化价格政策要件。 -/
@[legal_model] structure Art130Facts where
  isHighResourceConsumptionIndustry : FactStatus
  isHighPollutionIndustry : FactStatus
  statutoryPricingBasisExists : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art130DifferentiatedPricing : LegalModel (Art130Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 130) "1"
      "国家完善自然资源、污水垃圾处理、用水用能等领域价格形成机制，对资源高消耗、高污染行业依法实行差别化的价格政策。")
    "资源高消耗行业或高污染行业具备法定价格依据时，适用差别化价格政策。"
    "具体加价幅度与目录依价格主管部门规定。"
    (fun f => (f.isHighResourceConsumptionIndustry.or f.isHighPollutionIndustry).and
      f.statutoryPricingBasisExists)
    (externalFacts := ["是否属资源高消耗或高污染行业", "是否具备依法实行差别化价格政策的规范依据"])

theorem art130_differentiated_pricing_full_spec (f : Art130Facts) :
    (art130DifferentiatedPricing.expected f = .established ↔
      (f.isHighResourceConsumptionIndustry = .established ∨ f.isHighPollutionIndustry = .established) ∧
      f.statutoryPricingBasisExists = .established) ∧
    (art130DifferentiatedPricing.expected f = .negated ↔
      (f.isHighResourceConsumptionIndustry = .negated ∧ f.isHighPollutionIndustry = .negated) ∨
      f.statutoryPricingBasisExists = .negated) := by
  simp [art130DifferentiatedPricing, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第131条：国家机关与财政性资金公共机构绿色优先采购和使用要件。 -/
@[legal_model] structure Art131Facts where
  isStateOrganOrFiscalFundedPublicInst : FactStatus
  greenEcoFavorableProductAvailable : FactStatus
  givesPriorityProcurementAndUse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art131GreenPublicProcurement : LegalModel (Art131Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 131) "1"
      "国家机关和其他使用财政性资金的公共机构应当优先采购和使用节能、节水、节地、节材、节矿等有利于保护生态环境的产品、设备、设施和服务。")
    "国家机关及其他使用财政性资金的公共机构，在存在节能节水节地节材节矿等环保产品服务时，负有优先采购和使用的法定义务。"
    "非财政性资金主体不受本条强制政府采购优先义务约束。"
    (fun f => (f.isStateOrganOrFiscalFundedPublicInst.and f.greenEcoFavorableProductAvailable).not.or
      f.givesPriorityProcurementAndUse)
    (externalFacts := ["是否属国家机关或使用财政性资金的公共机构", "是否存在环保产品服务及是否优先采购使用"])

theorem art131_green_procurement_full_spec (f : Art131Facts) :
    (art131GreenPublicProcurement.expected f = .established ↔
      f.isStateOrganOrFiscalFundedPublicInst = .negated ∨
      f.greenEcoFavorableProductAvailable = .negated ∨
      f.givesPriorityProcurementAndUse = .established) ∧
    (art131GreenPublicProcurement.expected f = .negated ↔
      f.isStateOrganOrFiscalFundedPublicInst = .established ∧
      f.greenEcoFavorableProductAvailable = .established ∧
      f.givesPriorityProcurementAndUse = .negated) := by
  simp [art131GreenPublicProcurement, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, and_assoc, or_assoc]

/-- 第132条明列的四类绿色金融产品与服务。 -/
@[legal_model, legal_non_action] inductive GreenFinanceProduct where
  | greenCredit
  | greenBond
  | greenInsurance
  | greenTrust
  deriving DecidableEq, Repr

@[legal_model] def art132GreenFinanceProducts : LegalModel (List GreenFinanceProduct) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 132) "1"
      "国家强化对生态环境保护的金融支持，持续推动绿色信贷、绿色债券、绿色保险、绿色信托等绿色金融产品和服务规范健康发展。")
    "第132条明列绿色信贷、绿色债券、绿色保险、绿色信托四类绿色金融产品与服务并保留开放扩展。"
    "具体金融审慎监管要求依金融法律法规执行。"
    [.greenCredit, .greenBond, .greenInsurance, .greenTrust]

@[legal_model] def art132GreenFinanceProductTerms :
    LegalModel.EnumerationMapping art132GreenFinanceProducts :=
  art132GreenFinanceProducts.mapAtoms [
    ("绿色信贷", .greenCredit),
    ("绿色债券", .greenBond),
    ("绿色保险", .greenInsurance),
    ("绿色信托", .greenTrust)
  ]

/-- 第132条：绿色金融规范健康发展核对要件。 -/
@[legal_model] structure Art132Facts where
  product : GreenFinanceProduct
  supportsEcoProtection : FactStatus
  standardizedHealthyCompliance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art132GreenFinance : LegalModel (Art132Facts → FactStatus) :=
  art132GreenFinanceProducts.withExpected
    (fun f => f.supportsEcoProtection.and f.standardizedHealthyCompliance)
    "绿色金融产品和服务须服务于生态环境保护并符合规范健康发展要求。"
    "不替代绿色金融认定目录与监管规则。"

theorem art132_green_finance_full_spec (f : Art132Facts) :
    (art132GreenFinance.expected f = .established ↔
      f.supportsEcoProtection = .established ∧ f.standardizedHealthyCompliance = .established) ∧
    (art132GreenFinance.expected f = .negated ↔
      f.supportsEcoProtection = .negated ∨ f.standardizedHealthyCompliance = .negated) := by
  simp [art132GreenFinance, LegalModel.withExpected, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第133条：生态环境保护产业（技术装备、资源节约集约利用、生态服务）支持要件。 -/
@[legal_model] structure Art133Facts where
  isEcoTechEquipmentIndustry : FactStatus
  isResourceConservationIndustry : FactStatus
  isEcoServiceIndustry : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art133EcoIndustrySupport : LegalModel (Art133Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 133) "1"
      "国家鼓励、支持生态环境保护技术装备、资源节约集约利用和生态环境服务等生态环境保护产业的发展。")
    "属于生态环境保护技术装备、资源节约集约利用或生态环境服务三类产业之一的，属国家鼓励支持范围。"
    "属产业政策鼓励条款。"
    (fun f => fsOr3 f.isEcoTechEquipmentIndustry f.isResourceConservationIndustry f.isEcoServiceIndustry)
    (externalFacts := ["企业或项目所属生态环保细分产业类型"])

theorem art133_eco_industry_full_spec (f : Art133Facts) :
    (art133EcoIndustrySupport.expected f = .established ↔
      f.isEcoTechEquipmentIndustry = .established ∨
      f.isResourceConservationIndustry = .established ∨
      f.isEcoServiceIndustry = .established) ∧
    (art133EcoIndustrySupport.expected f = .negated ↔
      f.isEcoTechEquipmentIndustry = .negated ∧
      f.isResourceConservationIndustry = .negated ∧
      f.isEcoServiceIndustry = .negated) := by
  simp [art133EcoIndustrySupport, LegalModel.literal, fsOr3_est, fsOr3_neg]

/-- 第134条：资源环境要素市场交易与市场化配置要件。 -/
@[legal_model] structure Art134Facts where
  factorTradingSystemEstablished : FactStatus
  marketOrientedAllocationActive : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art134FactorMarketTrading : LegalModel (Art134Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 134) "1" "国家推动建立资源环境要素市场交易制度，推进资源环境要素市场化配置，充分发挥市场机制作用。")
    "资源环境要素市场交易制度须同时健全交易制度与推进市场化配置。"
    "具体碳排放权、排污权、水权、用能权交易细则见分编及专门管理办法。"
    (fun f => f.factorTradingSystemEstablished.and f.marketOrientedAllocationActive)
    (externalFacts := ["资源环境要素交易制度建立及市场化配置落实事实"])

theorem art134_factor_market_full_spec (f : Art134Facts) :
    (art134FactorMarketTrading.expected f = .established ↔
      f.factorTradingSystemEstablished = .established ∧ f.marketOrientedAllocationActive = .established) ∧
    (art134FactorMarketTrading.expected f = .negated ↔
      f.factorTradingSystemEstablished = .negated ∨ f.marketOrientedAllocationActive = .negated) := by
  simp [art134FactorMarketTrading, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第135条：先进适用技术推广、减排降耗与废弃物综合利用无害化处理要件。 -/
@[legal_model] structure Art135Facts where
  promotesAdvancedApplicableTech : FactStatus
  reducesResourceUseAndPollutantGhg : FactStatus
  promotesWasteUtilizationAndHarmlessTreatment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art135AdvancedTechPromotion : LegalModel (Art135Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 135) "1"
      "国家推广先进适用技术、工艺、设备，减少资源消耗和污染物、温室气体的产生、排放，促进废弃物综合利用和污染物无害化处理。")
    "先进适用技术、工艺、设备推广须同时导向减耗减排与废弃物综合利用及污染物无害化处理。"
    "与第49条落后淘汰制度形成正反激励互补。"
    (fun f => fsAnd3 f.promotesAdvancedApplicableTech f.reducesResourceUseAndPollutantGhg
      f.promotesWasteUtilizationAndHarmlessTreatment)
    (externalFacts := ["是否属先进适用技术工艺设备及其减耗减排与废弃物利用效果"])

theorem art135_advanced_tech_full_spec (f : Art135Facts) :
    (art135AdvancedTechPromotion.expected f = .established ↔
      f.promotesAdvancedApplicableTech = .established ∧
      f.reducesResourceUseAndPollutantGhg = .established ∧
      f.promotesWasteUtilizationAndHarmlessTreatment = .established) ∧
    (art135AdvancedTechPromotion.expected f = .negated ↔
      f.promotesAdvancedApplicableTech = .negated ∨
      f.reducesResourceUseAndPollutantGhg = .negated ∨
      f.promotesWasteUtilizationAndHarmlessTreatment = .negated) := by
  simp [art135AdvancedTechPromotion, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第136条：为保护生态环境依法转产、搬迁、关闭时人民政府应当予以支持要件。 -/
@[legal_model] structure Art136Facts where
  isOperator : FactStatus
  forEcoProtectionPurpose : FactStatus
  followsRelevantProvisions : FactStatus
  switchesProduction : FactStatus
  relocates : FactStatus
  closesDown : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art136TransitionSupportDuty : LegalModel (Art136Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 136) "1"
      "企业事业单位和其他生产经营者，为保护生态环境，依照有关规定转产、搬迁、关闭的，人民政府应当予以支持。")
    "生产经营者同时满足“为保护生态环境”“依照有关规定”以及实施转产、搬迁、关闭之一时，触发人民政府应当予以支持的法定义务。"
    "纯商业原因自行关停或未依有关规定实施的，不触发本条强制支持义务。"
    (fun f => fsAnd4 f.isOperator f.forEcoProtectionPurpose f.followsRelevantProvisions
      (fsOr3 f.switchesProduction f.relocates f.closesDown))
    (externalFacts := ["主体身份", "是否出于保护生态环境目的并依照有关规定", "是否实施转产、搬迁或关闭"])

theorem art136_transition_support_full_spec (f : Art136Facts) :
    (art136TransitionSupportDuty.expected f = .established ↔
      f.isOperator = .established ∧
      f.forEcoProtectionPurpose = .established ∧
      f.followsRelevantProvisions = .established ∧
      (f.switchesProduction = .established ∨ f.relocates = .established ∨ f.closesDown = .established)) ∧
    (art136TransitionSupportDuty.expected f = .negated ↔
      f.isOperator = .negated ∨
      f.forEcoProtectionPurpose = .negated ∨
      f.followsRelevantProvisions = .negated ∨
      (f.switchesProduction = .negated ∧ f.relocates = .negated ∧ f.closesDown = .negated)) := by
  simp [art136TransitionSupportDuty, LegalModel.literal, fsAnd4_est, fsAnd4_neg,
    fsOr3_est, fsOr3_neg]

/-! ## 第九章 信息公开与公众参与（第137至145条） -/

/-- 第137条：公众知情/参与/监督权与监管部门公开/完善程序/提供便利义务要件。 -/
@[legal_model] structure Art137Facts where
  isCitizenLegalPersonOrOtherOrg : FactStatus
  deptLawfullyDisclosesEcoInfo : FactStatus
  deptImprovesParticipationAndConvenience : FactStatus
  deriving DecidableEq, Repr

/-- 第137条双输出：`(主体依法享有知情参与监督权, 监管部门信息公开与参与便利义务履行)`。 -/
@[legal_model] structure Art137Outcome where
  publicRightsHold : FactStatus
  deptFacilitationDutyMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art137PublicRightsAndDeptDuty : LegalModel (Art137Facts → Art137Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 137) "1" "公民、法人和其他组织依法享有获取生态环境信息、参与和监督生态环境保护的权利。")
    "公民、法人和其他组织依法享有获取信息、参与和监督三项权利，对应监管部门依法公开信息、完善公众参与程序并提供便利的双重义务。"
    "具体政府信息公开例外仍受《政府信息公开条例》约束。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 137) "2" "负有生态环境保护监督管理职责的部门应当依法公开生态环境信息、完善公众参与程序，为公民、法人和其他组织参与和监督生态环境保护提供便利。") "第137条第2款监管部门公开与提供便利义务。"
    ])
    (fun f => ⟨f.isCitizenLegalPersonOrOtherOrg,
      f.deptLawfullyDisclosesEcoInfo.and f.deptImprovesParticipationAndConvenience⟩)
    (externalFacts := ["主体身份", "监管部门信息公开、程序完善与便利保障事实"])

theorem art137_public_rights_full_spec (f : Art137Facts) :
    ((art137PublicRightsAndDeptDuty.expected f).publicRightsHold = .established ↔
      f.isCitizenLegalPersonOrOtherOrg = .established) ∧
    ((art137PublicRightsAndDeptDuty.expected f).publicRightsHold = .negated ↔
      f.isCitizenLegalPersonOrOtherOrg = .negated) ∧
    ((art137PublicRightsAndDeptDuty.expected f).deptFacilitationDutyMet = .established ↔
      f.deptLawfullyDisclosesEcoInfo = .established ∧
      f.deptImprovesParticipationAndConvenience = .established) ∧
    ((art137PublicRightsAndDeptDuty.expected f).deptFacilitationDutyMet = .negated ↔
      f.deptLawfullyDisclosesEcoInfo = .negated ∨
      f.deptImprovesParticipationAndConvenience = .negated) := by
  simp [art137PublicRightsAndDeptDuty, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第138条：三级官方生态信息发布权与法定公开事项要件。 -/
@[legal_model] structure Art138Facts where
  isStateCouncilEcoDept : FactStatus
  isProvincialOrAboveEcoDept : FactStatus
  isEcoSupervisionDept : FactStatus
  disclosesQualityMonitoringEmergencyPermitPenalty : FactStatus
  deriving DecidableEq, Repr

/-- 第138条三轨输出：`(国务院生态环境主管部门统一发布国家重大生态信息权限, 省级以上生态部门定期发布公报义务, 监管部门依法公开五类生态信息合规)`。 -/
@[legal_model] structure Art138Outcome where
  nationalUnifiedReleaseAuthority : FactStatus
  bulletinPublicationDuty : FactStatus
  deptStatutoryDisclosureMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art138OfficialEcoDisclosure : LegalModel (Art138Facts → Art138Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 138) "1"
      "国务院生态环境主管部门统一发布国家生态环境质量、重点污染源监测信息及其他重大生态环境信息。省级以上人民政府生态环境主管部门定期发布生态环境状况公报。")
    "第138条明确国家重大生态信息由国务院生态环境主管部门统一发布，生态环境状况公报由省级以上生态部门定期发布，而质量/监测/突发事件/许可/处罚信息由各负有生态监管职责的部门依法公开。"
    "设区的市级及以下生态部门不具国家重大信息统一发布权。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 138) "2" "负有生态环境保护监督管理职责的部门应当依法公开生态环境质量、生态环境监测、突发生态环境事件以及生态环境行政许可、行政处罚等信息。") "第138条第2款监管部门法定公开信息清单。"
    ])
    (fun f =>
      ⟨f.isStateCouncilEcoDept,
       f.isProvincialOrAboveEcoDept,
       f.isEcoSupervisionDept.and f.disclosesQualityMonitoringEmergencyPermitPenalty⟩)
    (externalFacts := ["主体部门层级", "是否依法公开质量、监测、突发事件、行政许可与行政处罚信息"])

theorem art138_official_disclosure_full_spec (f : Art138Facts) :
    ((art138OfficialEcoDisclosure.expected f).nationalUnifiedReleaseAuthority = .established ↔
      f.isStateCouncilEcoDept = .established) ∧
    ((art138OfficialEcoDisclosure.expected f).nationalUnifiedReleaseAuthority = .negated ↔
      f.isStateCouncilEcoDept = .negated) ∧
    ((art138OfficialEcoDisclosure.expected f).bulletinPublicationDuty = .established ↔
      f.isProvincialOrAboveEcoDept = .established) ∧
    ((art138OfficialEcoDisclosure.expected f).bulletinPublicationDuty = .negated ↔
      f.isProvincialOrAboveEcoDept = .negated) ∧
    ((art138OfficialEcoDisclosure.expected f).deptStatutoryDisclosureMet = .established ↔
      f.isEcoSupervisionDept = .established ∧
      f.disclosesQualityMonitoringEmergencyPermitPenalty = .established) ∧
    ((art138OfficialEcoDisclosure.expected f).deptStatutoryDisclosureMet = .negated ↔
      f.isEcoSupervisionDept = .negated ∨
      f.disclosesQualityMonitoringEmergencyPermitPenalty = .negated) := by
  simp [art138OfficialEcoDisclosure, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第139条：部门间协调沟通保证公开生态环境信息准确一致要件。 -/
@[legal_model] structure Art139Facts where
  interDeptCoordinated : FactStatus
  disclosedInfoAccurate : FactStatus
  disclosedInfoConsistentAcrossDepts : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art139DisclosureConsistency : LegalModel (Art139Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 139) "1" "负有生态环境保护监督管理职责的部门应当加强协调沟通，保证公开的生态环境信息准确一致。")
    "监管部门须经协调沟通，同时保证公开的生态环境信息准确且跨部门口径一致。"
    "防止多头发布产生冲突数据。"
    (fun f => fsAnd3 f.interDeptCoordinated f.disclosedInfoAccurate f.disclosedInfoConsistentAcrossDepts)
    (externalFacts := ["部门协调沟通情况、公开信息准确性与跨部门一致性"])

theorem art139_disclosure_consistency_full_spec (f : Art139Facts) :
    (art139DisclosureConsistency.expected f = .established ↔
      f.interDeptCoordinated = .established ∧
      f.disclosedInfoAccurate = .established ∧
      f.disclosedInfoConsistentAcrossDepts = .established) ∧
    (art139DisclosureConsistency.expected f = .negated ↔
      f.interDeptCoordinated = .negated ∨
      f.disclosedInfoAccurate = .negated ∨
      f.disclosedInfoConsistentAcrossDepts = .negated) := by
  simp [art139DisclosureConsistency, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第140条：企业自愿公开鼓励与重点排污许可/法定主体强制四性披露双轨要件。 -/
@[legal_model] structure Art140Facts where
  isKeyDischargePermittee : FactStatus
  isOtherStatutoryDisclosureObligor : FactStatus
  disclosedTimely : FactStatus
  disclosedTrueAccurateComplete : FactStatus
  voluntarilyDisclosesInfo : FactStatus
  deriving DecidableEq, Repr

/-- 第140条三输出：`(触发强制披露义务, 强制披露四性合规, 自愿公开受国家鼓励)`。 -/
@[legal_model] structure Art140Outcome where
  mandatoryDisclosureRequired : FactStatus
  mandatoryDisclosureCompliant : FactStatus
  voluntaryDisclosureEncouraged : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art140EnterpriseDisclosure : LegalModel (Art140Facts → Art140Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 140) "2"
      "实行排污许可重点管理和其他法定的应当披露生态环境信息的企业事业单位和其他生产经营者，应当依法及时、真实、准确、完整披露污染物排放信息、温室气体排放信息等生态环境信息。")
    "第140条第1款鼓励一般生产经营者自愿公开；第2款对排污许可重点管理及法定应当披露主体课以“及时、真实、准确、完整”披露污染物及温室气体排放信息的强制义务。"
    "一般排污许可简化管理或登记管理主体若无其他法定披露事由，仅适用第1款自愿公开鼓励。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 140) "1" "国家鼓励企业事业单位和其他生产经营者自愿公开相关生态环境信息。") "第140条第1款企业自愿公开鼓励。"
    ])
    (fun f =>
      let req := f.isKeyDischargePermittee.or f.isOtherStatutoryDisclosureObligor
      ⟨req,
       req.not.or (f.disclosedTimely.and f.disclosedTrueAccurateComplete),
       f.voluntarilyDisclosesInfo⟩)
    (externalFacts := ["是否属排污许可重点管理或其他法定披露主体", "披露是否及时、真实、准确、完整", "是否自愿公开"])

theorem art140_enterprise_disclosure_full_spec (f : Art140Facts) :
    ((art140EnterpriseDisclosure.expected f).mandatoryDisclosureRequired = .established ↔
      f.isKeyDischargePermittee = .established ∨ f.isOtherStatutoryDisclosureObligor = .established) ∧
    ((art140EnterpriseDisclosure.expected f).mandatoryDisclosureRequired = .negated ↔
      f.isKeyDischargePermittee = .negated ∧ f.isOtherStatutoryDisclosureObligor = .negated) ∧
    ((art140EnterpriseDisclosure.expected f).mandatoryDisclosureCompliant = .established ↔
      (f.isKeyDischargePermittee = .negated ∧ f.isOtherStatutoryDisclosureObligor = .negated) ∨
      (f.disclosedTimely = .established ∧ f.disclosedTrueAccurateComplete = .established)) ∧
    ((art140EnterpriseDisclosure.expected f).mandatoryDisclosureCompliant = .negated ↔
      (f.isKeyDischargePermittee = .established ∨ f.isOtherStatutoryDisclosureObligor = .established) ∧
      (f.disclosedTimely = .negated ∨ f.disclosedTrueAccurateComplete = .negated)) ∧
    ((art140EnterpriseDisclosure.expected f).voluntaryDisclosureEncouraged = .established ↔
      f.voluntarilyDisclosesInfo = .established) ∧
    ((art140EnterpriseDisclosure.expected f).voluntaryDisclosureEncouraged = .negated ↔
      f.voluntarilyDisclosesInfo = .negated) := by
  simp [art140EnterpriseDisclosure, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第141条明列的公众参与生态环境保护四项原则。 -/
@[legal_model, legal_non_action] inductive PublicParticipationPrinciple where
  | lawful
  | orderly
  | voluntary
  | convenient
  deriving DecidableEq, Repr

@[legal_model] def art141ParticipationPrinciples : LegalModel (List PublicParticipationPrinciple) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 141) "1" "国家鼓励、引导公民、法人和其他组织按照依法、有序、自愿、便利的原则，参与生态环境保护。")
    "第141条明列依法、有序、自愿、便利四项公众参与生态环境保护基本原则。"
    "四项原则共同指导公众参与程序设计。"
    [.lawful, .orderly, .voluntary, .convenient]

@[legal_model] def art141ParticipationPrincipleTerms :
    LegalModel.EnumerationMapping art141ParticipationPrinciples :=
  art141ParticipationPrinciples.mapAtoms [
    ("依法", .lawful),
    ("有序", .orderly),
    ("自愿", .voluntary),
    ("便利", .convenient)
  ]

/-- 第141条：公众参与四原则符合性要件。 -/
@[legal_model] structure Art141Facts where
  lawful : FactStatus
  orderly : FactStatus
  voluntary : FactStatus
  convenient : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art141PublicParticipation : LegalModel (Art141Facts → FactStatus) :=
  art141ParticipationPrinciples.withExpected
    (fun f => fsAnd4 f.lawful f.orderly f.voluntary f.convenient)
    "公众参与安排同时符合依法、有序、自愿、便利四项原则时完全达标。"
    "不得强制摊派违背自愿原则。"

theorem art141_public_participation_full_spec (f : Art141Facts) :
    (art141PublicParticipation.expected f = .established ↔
      f.lawful = .established ∧ f.orderly = .established ∧
      f.voluntary = .established ∧ f.convenient = .established) ∧
    (art141PublicParticipation.expected f = .negated ↔
      f.lawful = .negated ∨ f.orderly = .negated ∨
      f.voluntary = .negated ∨ f.convenient = .negated) := by
  simp [art141PublicParticipation, LegalModel.withExpected, fsAnd4_est, fsAnd4_neg]

/-- 第142条：绿色产品技术使用、废弃物减量与循环利用引导要件。 -/
@[legal_model] structure Art142Facts where
  usesEcoFriendlyProductTechProcess : FactStatus
  reducesWasteGeneration : FactStatus
  promotesWasteRecycling : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art142GreenConsumptionAndRecycling : LegalModel (Art142Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 142) "1"
      "国家鼓励、引导公民、法人和其他组织使用有利于保护生态环境的产品、技术和工艺，减少废弃物的产生，促进废弃物循环利用。")
    "鼓励引导绿色产品技术工艺使用、废弃物源头减量与循环利用三项行为。"
    "属倡导性引导条款。"
    (fun f => fsAnd3 f.usesEcoFriendlyProductTechProcess f.reducesWasteGeneration f.promotesWasteRecycling)
    (externalFacts := ["绿色产品工艺使用、废弃物减量与循环利用事实"])

theorem art142_green_consumption_full_spec (f : Art142Facts) :
    (art142GreenConsumptionAndRecycling.expected f = .established ↔
      f.usesEcoFriendlyProductTechProcess = .established ∧
      f.reducesWasteGeneration = .established ∧
      f.promotesWasteRecycling = .established) ∧
    (art142GreenConsumptionAndRecycling.expected f = .negated ↔
      f.usesEcoFriendlyProductTechProcess = .negated ∨
      f.reducesWasteGeneration = .negated ∨
      f.promotesWasteRecycling = .negated) := by
  simp [art142GreenConsumptionAndRecycling, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第143条：编制规划、制定标准、开展环评三类工作公众参与程序保障要件。 -/
@[legal_model] structure Art143Facts where
  draftsEcoPlan : FactStatus
  formulatesEcoStandard : FactStatus
  conductsEia : FactStatus
  holdsHearingOrPublicCommentLawfully : FactStatus
  deriving DecidableEq, Repr

/-- 第143条双输出：`(触发公众参与程序保障义务, 依法采取听证或公开征求意见等方式合规)`。 -/
@[legal_model] structure Art143Outcome where
  participationObligationTriggered : FactStatus
  participationProcedureMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art143PublicParticipationInRulemaking : LegalModel (Art143Facts → Art143Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 143) "1"
      "编制生态环境领域的规划、制定生态环境领域的标准、开展生态环境影响评价等工作，应当依法采取举行听证会、公开征求意见等方式，保障公众参与生态环境保护的权利。")
    "编制生态环境领域规划、制定标准或开展环评工作三者之一即触发依法举行听证会或公开征求意见保障公众参与权利的义务。"
    "具体不予公开例外仍依第90、101、103条等专项规定适用。"
    (fun f =>
      let trig := fsOr3 f.draftsEcoPlan f.formulatesEcoStandard f.conductsEia
      ⟨trig, trig.not.or f.holdsHearingOrPublicCommentLawfully⟩)
    (externalFacts := ["是否开展规划编制、标准制定或环评工作", "是否依法举行听证会或公开征求意见"])

theorem art143_rulemaking_participation_full_spec (f : Art143Facts) :
    ((art143PublicParticipationInRulemaking.expected f).participationObligationTriggered = .established ↔
      f.draftsEcoPlan = .established ∨ f.formulatesEcoStandard = .established ∨ f.conductsEia = .established) ∧
    ((art143PublicParticipationInRulemaking.expected f).participationObligationTriggered = .negated ↔
      f.draftsEcoPlan = .negated ∧ f.formulatesEcoStandard = .negated ∧ f.conductsEia = .negated) ∧
    ((art143PublicParticipationInRulemaking.expected f).participationProcedureMet = .established ↔
      (f.draftsEcoPlan = .negated ∧ f.formulatesEcoStandard = .negated ∧ f.conductsEia = .negated) ∨
      f.holdsHearingOrPublicCommentLawfully = .established) ∧
    ((art143PublicParticipationInRulemaking.expected f).participationProcedureMet = .negated ↔
      (f.draftsEcoPlan = .established ∨ f.formulatesEcoStandard = .established ∨ f.conductsEia = .established) ∧
      f.holdsHearingOrPublicCommentLawfully = .negated) := by
  simp [art143PublicParticipationInRulemaking, LegalModel.literal, fsOr3_est, fsOr3_neg,
    fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第144条：鼓励公众监督生态环境保护公共事务要件。 -/
@[legal_model] structure Art144Facts where
  isCitizenLegalPersonOrOtherOrg : FactStatus
  supervisesEcoPublicAffairs : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art144PublicAffairsSupervision : LegalModel (Art144Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 144) "1" "国家鼓励公民、法人和其他组织对生态环境保护公共事务进行监督。")
    "公民、法人和其他组织对生态环境保护公共事务开展监督受国家鼓励与法律保护。"
    "具体举报受理渠道由第145条细化。"
    (fun f => f.isCitizenLegalPersonOrOtherOrg.and f.supervisesEcoPublicAffairs)
    (externalFacts := ["主体身份与对生态环保公共事务实施监督的事实"])

theorem art144_public_supervision_full_spec (f : Art144Facts) :
    (art144PublicAffairsSupervision.expected f = .established ↔
      f.isCitizenLegalPersonOrOtherOrg = .established ∧ f.supervisesEcoPublicAffairs = .established) ∧
    (art144PublicAffairsSupervision.expected f = .negated ↔
      f.isCitizenLegalPersonOrOtherOrg = .negated ∨ f.supervisesEcoPublicAffairs = .negated) := by
  simp [art144PublicAffairsSupervision, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第145条：举报渠道公布与双轨举报权（违法污染破坏 vs 政府及部门不依法履职）要件。 -/
@[legal_model] structure Art145Facts where
  deptPublishedEfficientReportingChannels : FactStatus
  isCitizenLegalPersonOrOtherOrg : FactStatus
  discoveredPollutionOrEcoDamageAct : FactStatus
  discoveredGovOrDeptNonfeasance : FactStatus
  deriving DecidableEq, Repr

/-- 第145条三轨输出：`(监管部门公开高效便捷举报渠道合规, 有权向生态监管部门举报违法污染破坏, 有权向上级机关或监察机关举报机关不依法履职)`。 -/
@[legal_model] structure Art145Outcome where
  channelPublicationMet : FactStatus
  canReportViolationToEcoDept : FactStatus
  canReportNonfeasanceToSuperiorOrSupervisoryOrgan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art145ReportingChannelsAndRights : LegalModel (Art145Facts → Art145Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 145) "1" "负有生态环境保护监督管理职责的部门应当公布举报电话、电子邮箱等高效便捷的举报渠道，方便公众举报。")
    "第145条三款并行确立：监管部门须公布电话、电子邮箱等高效便捷举报渠道；公众发现任何单位和个人污染环境、破坏生态的，有权向监管部门举报；发现地方政府或监管部门机构不依法履职的，有权向其上级机关或者监察机关举报。"
    "明确区分普通环境违法举报受案机关（生态监管部门）与行政不履职举报受案机关（上级机关或监察机关）。"
    (supporting := [
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 145) "2" "公民、法人和其他组织发现任何单位和个人有污染环境、破坏生态等行为的，有权向负有生态环境保护监督管理职责的部门举报。") "第145条第2款污染破坏行为举报权。",
      .related (.inEdition ⟨"cn_07_001", "2026-08-15"⟩ (.ordinary 145) "3" "公民、法人和其他组织发现地方各级人民政府或者负有生态环境保护监督管理职责的部门、机构不依法履行职责的，有权向其上级机关或者监察机关举报。") "第145条第3款政府与部门不依法履职向上级或监察机关举报权。"
    ])
    (fun f =>
      ⟨f.deptPublishedEfficientReportingChannels,
       f.isCitizenLegalPersonOrOtherOrg.and f.discoveredPollutionOrEcoDamageAct,
       f.isCitizenLegalPersonOrOtherOrg.and f.discoveredGovOrDeptNonfeasance⟩)
    (externalFacts := ["部门是否公布高效便捷举报渠道", "举报主体身份", "发现普通环境违法或政府部门不依法履职事实"])

theorem art145_reporting_rights_full_spec (f : Art145Facts) :
    ((art145ReportingChannelsAndRights.expected f).channelPublicationMet = .established ↔
      f.deptPublishedEfficientReportingChannels = .established) ∧
    ((art145ReportingChannelsAndRights.expected f).channelPublicationMet = .negated ↔
      f.deptPublishedEfficientReportingChannels = .negated) ∧
    ((art145ReportingChannelsAndRights.expected f).canReportViolationToEcoDept = .established ↔
      f.isCitizenLegalPersonOrOtherOrg = .established ∧
      f.discoveredPollutionOrEcoDamageAct = .established) ∧
    ((art145ReportingChannelsAndRights.expected f).canReportViolationToEcoDept = .negated ↔
      f.isCitizenLegalPersonOrOtherOrg = .negated ∨
      f.discoveredPollutionOrEcoDamageAct = .negated) ∧
    ((art145ReportingChannelsAndRights.expected f).canReportNonfeasanceToSuperiorOrSupervisoryOrgan = .established ↔
      f.isCitizenLegalPersonOrOtherOrg = .established ∧
      f.discoveredGovOrDeptNonfeasance = .established) ∧
    ((art145ReportingChannelsAndRights.expected f).canReportNonfeasanceToSuperiorOrSupervisoryOrgan = .negated ↔
      f.isCitizenLegalPersonOrOtherOrg = .negated ∨
      f.discoveredGovOrDeptNonfeasance = .negated) := by
  simp [art145ReportingChannelsAndRights, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

end CnLaw.Semantics.Ecology.EcologyCodeBook1.GuaranteesAndPublicParticipation
