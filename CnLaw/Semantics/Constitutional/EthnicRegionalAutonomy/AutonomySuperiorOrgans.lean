import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitutional.EthnicRegionalAutonomy.AutonomyFoundations

/-!
# 《中华人民共和国民族区域自治法》第六、七章：上级国家机关职责、企业隶属同意门禁与附则

版本：1984年5月31日通过，2001年2月28日修正施行（全国目录编号 `cn_02_009`）。

## 已建模条款与核心反例/消解证明导航
本模块完整覆盖第六章（第54—72条）和第七章（第73—74条）全部 21 条：
- **第54—58条**：上级决议命令适合当地实际（第54条，衔接第20条变通权）、发展战略与五要素帮扶及规划照顾（第55条）、优先安排资源与基建项目及**减少或免除地方配套资金照顾**（第56条）、金融与信贷重点扶持（第57条：区分固定资产投资项目与企业，限定开发资源、发展多种经济合理资金需求，并列逐项/跨项产业政策修饰读法交法学复核）、企业技术创新与发达地区人才双向交流（第58条）。
- **第59条（第1—2款）——专用资金四重禁令与精确算术“不得顶替”守恒定理**：禁止对国家设立的各项专用资金和临时性民族补助专款实施扣减、截留、挪用或顶替民族自治地方正常预算收入；以精确自然数算术证出任意正额顶替均严格压低总可用财力并违反本条。
- **第60—66条**：民族贸易三类企业扶持（第60条）、外贸与边境贸易优惠政策（第61条）、**四渠道逐步加大财政转移支付（第62条：严格区分法定宏观触发留白与并列附加分析指标，不以相邻单期或单渠道持平直接认定违法）**、农牧林业基建与特需商品扶持（第63条）、发达地区对口支援（第64条）、**输出自然资源利益补偿（第65条）**、**生态环保贡献利益补偿与一切开发建设主体普遍环保义务（第66条）**。
- **第67条与第68条——上级企业尊重自治权、企业隶属关系同意门禁及 11 组自动张力线索真函数联合相容证明**：
  - 第67条：上级隶属在本地企事业优先招收当地少数民族人员，并须遵守自治条例、单行条例和地方性法规规章、接受当地自治机关监督；
  - 第68条：上级国家机关非经民族自治地方自治机关同意，不得改变民族自治地方所属企业的隶属关系；
  - **跨条真函数联合相容定理**：直接调用第一章第8条与第六章第54、55、58、60、63、64、66、70条全部9个真实模型入口（覆盖全部11组自动化初筛张力线索），证出9项帮扶职责可同时成立且在不擅自变更企业隶属关系时与第68条联合满足，同时证明未经同意变更隶属即使帮扶齐备仍被否决。
- **第69—72条**：贫困地区五要素扶持（第69条）、干部人才培养与教师医生科技管理调派生活照顾（第70条）、民族高教/预科/录取放宽及**人口特少少数民族考生特殊照顾**与发达地区民族班（第71条）、民族政策教育与执行检查（第72条）。
- **第73—74条**：国务院及部门配套法规规章与**仅限自治区及“辖有自治州、自治县的省、直辖市”的省级实施办法权限过滤定理（第73条）**；第74条保留原制定施行日 `1984-10-01` 与2001年修正施行日 `2001-02-28` 的历史文本留存边界（使用 `CnLaw.Kernel.TimePeriod.Ymd`，不误标独立效力事件）。
-/

namespace CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.AutonomySuperiorOrgans

open CnLaw
open CnLaw.Organization
open CnLaw.TimePeriod
open CnLaw.Interpretation

/-! ## 第54—58条：上级指令适合性、发展战略帮扶、基建配套减免、金融与技术创新 -/

/-- 第54条：上级国家机关有关民族自治地方的决议、决定、命令和指示，应当适合民族自治地方的实际情况。 -/
@[legal_model] def art54SuperiorDirectiveSuitability :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 54) "1"
       "上级国家机关有关民族自治地方的决议、决定、命令和指示，应当适合民族自治地方的实际情况。"
     methods := [.literal]
     conclusion := "凡涉及民族自治地方的上级决议、决定、命令和指示，均负有适合当地实际情况的实质义务；不适合时自治机关可依第20条报请批准变通或停止执行。"
     scopeNote := "第20条60日答复与报批程序由既有 `StatutoryPeriods.Autonomy` 维护，本条刻画上级前端义务。"
     externalFacts := ["上级指令是否涉及民族自治地方、内容是否适合当地实际情况。"] },
   fun concernsAutonomousArea suitsLocalReality => concernsAutonomousArea.not.or suitsLocalReality⟩

theorem art54_directive_suitability_iff (s : FactStatus) :
    art54SuperiorDirectiveSuitability.expected .established s = s := by
  cases s <;> rfl

theorem art54_directive_suitability_complete_iff (c s : FactStatus) :
    art54SuperiorDirectiveSuitability.expected c s = .established ↔
      c = .negated ∨ s = .established := by
  cases c <;> cases s <;> decide

/-- 第55条：上级国家机关帮助指导发展战略、五要素支持、国家优惠引资政策及国民经济计划照顾。 -/
@[legal_model] structure Art55SupportFacts where
  guidesStrategyAndFiveFactorAid : FactStatus
  preferentialInvestmentPolicy : FactStatus
  planAccommodatesLocalNeeds : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art55ComprehensiveAid : LegalModel (Art55SupportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 55) "1"
       "上级国家机关应当帮助、指导民族自治地方经济发展战略的研究、制定和实施，从财政、金融、物资、技术和人才等方面，帮助各民族自治地方加速发展经济、教育、科学技术、文化、卫生、体育等事业。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 55) "2"
          "国家制定优惠政策，引导和鼓励国内外资金投向民族自治地方。",
        .relatedProvision, "第2款规定制定引导国内外资金的优惠政策。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 55) "3"
          "上级国家机关在制定国民经济和社会发展计划的时候，应当照顾民族自治地方的特点和需要。",
        .relatedProvision, "第3款规定国民经济和社会发展计划照顾本地特点需要。"⟩]
     conclusion := "第55条规定发展战略与五要素帮扶、引资优惠政策及国家计划照顾三项并列义务。"
     scopeNote := "三项全部确立时整体义务完成。"
     externalFacts := ["战略与五要素帮扶、优惠引资政策及计划照顾落实情况。"] },
   fun f => FactStatus.all [f.guidesStrategyAndFiveFactorAid, f.preferentialInvestmentPolicy,
     f.planAccommodatesLocalNeeds]⟩

theorem art55_aid_iff (f : Art55SupportFacts) :
    art55ComprehensiveAid.expected f = .established ↔
      f.guidesStrategyAndFiveFactorAid = .established ∧
      f.preferentialInvestmentPolicy = .established ∧
      f.planAccommodatesLocalNeeds = .established := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- 第56条：优先合理安排资源开发与基础设施建设项目、提高投资与政策性银行贷款比重、
需要地方配套资金时给予减少或免除照顾，以及转移建设项目提供先进适用设备工艺。 -/
@[legal_model] structure Art56InfraFacts where
  priorityProjectAndIncreasedShares : FactStatus
  requiresLocalMatchingFunds : FactStatus
  matchingFundsReducedOrExempted : FactStatus
  techTransferAndSuitableEquipment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art56InfrastructureAndMatchingRelief : LegalModel (Art56InfraFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 56) "2"
       "国家在民族自治地方安排基础设施建设，需要民族自治地方配套资金的，根据不同情况给予减少或者免除配套资金的照顾。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 56) "1"
          "国家根据统一规划和市场需求，优先在民族自治地方合理安排资源开发项目和基础设施建设项目。国家在重大基础设施投资项目中适当增加投资比重和政策性银行贷款比重。",
        .relatedProvision, "第1款规定优先项目安排与提高投资及政策性贷款比重。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 56) "3"
          "国家帮助民族自治地方加快实用科技开发和成果转化，大力推广实用技术和有条件发展的高新技术，积极引导科技人才向民族自治地方合理流动。国家向民族自治地方提供转移建设项目的时候，根据当地的条件，提供先进、适用的设备和工艺。",
        .relatedProvision, "第3款规定科技成果转化与先进适用设备工艺转移。"⟩]
     conclusion := "凡国家安排的基础设施项目需要地方配套资金的，须落实减少或者免除配套资金照顾，并与第1款优先项目、第3款科技与设备转移一并满足。"
     scopeNote := "不需要地方配套资金的项目不触发配套减免违约。"
     externalFacts := ["优先安排与投资比重、是否需要配套资金、是否减免配套资金、科技转移与设备提供事实。"] },
   fun f =>
     let matchingOk := f.requiresLocalMatchingFunds.not.or f.matchingFundsReducedOrExempted
     FactStatus.all [f.priorityProjectAndIncreasedShares, matchingOk, f.techTransferAndSuitableEquipment]⟩

theorem art56_matching_funds_relief_triggered (p t r : FactStatus) :
    art56InfrastructureAndMatchingRelief.expected ⟨p, .established, r, t⟩ =
      FactStatus.all [p, r, t] := by
  cases p <;> cases r <;> cases t <;> rfl

theorem art56_infrastructure_complete_iff (f : Art56InfraFacts) :
    art56InfrastructureAndMatchingRelief.expected f = .established ↔
      f.priorityProjectAndIncreasedShares = .established ∧
      (f.requiresLocalMatchingFunds = .negated ∨ f.matchingFundsReducedOrExempted = .established) ∧
      f.techTransferAndSuitableEquipment = .established := by
  rcases f with ⟨p, req, red, t⟩
  cases p <;> cases req <;> cases red <;> cases t <;> decide

/-- 第57条第1款第二句并列的两类金融机构重点扶持对象：固定资产投资项目与企业。 -/
@[legal_model, legal_non_action] inductive Art57TargetKind where
  | fixedAssetInvestmentProject
  | enterprise
  deriving DecidableEq, Repr

@[legal_model] def art57TargetList : LegalModel (List Art57TargetKind) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 57) "1"
       "国家根据民族自治地方的经济发展特点和需要，综合运用货币市场和资本市场，加大对民族自治地方的金融扶持力度。金融机构对民族自治地方的固定资产投资项目和符合国家产业政策的企业，在开发资源、发展多种经济方面的合理资金需求，应当给予重点扶持。"
     methods := [.literal]
     conclusion := "第57条第1款第二句并列规定“固定资产投资项目”和“符合国家产业政策的企业”两类对象。"
     scopeNote := "仅列举该句明文对象，关于“符合国家产业政策”是否跨项修饰固定资产投资项目见下方并列读法。" },
   [.fixedAssetInvestmentProject, .enterprise]⟩

@[legal_model] def art57TargetMapping : LegalModel.EnumerationMapping art57TargetList where
  entries := [
    ("民族自治地方的固定资产投资项目", [.fixedAssetInvestmentProject]),
    ("符合国家产业政策的企业", [.enterprise])]

/-- 第57条第1款金融重点扶持核验事实：区分固定资产投资项目与企业，并限定于开发资源、发展多种经济方面的合理资金需求。 -/
@[legal_model] structure Art57FinancialFacts where
  target : Art57TargetKind
  matchesIndustrialPolicy : FactStatus
  reasonableResourceOrDiverseEconomyNeed : FactStatus
  priorityFinanced : FactStatus
  deriving DecidableEq, Repr

/-- 第57条第1款读法一（逐项修饰读法）：严格按字面语序，“符合国家产业政策”仅修饰“企业”；
对民族自治地方的固定资产投资项目，只要其在开发资源、发展多种经济方面存在合理资金需求即触发金融机构重点扶持义务。 -/
@[legal_model] def art57FinancialSupport :
    LegalModel (Art57FinancialFacts → FactStatus) :=
  ⟨{ source := art57TargetList.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 57) "2"
          "国家鼓励商业银行加大对民族自治地方的信贷投入，积极支持当地企业的合理资金需求。",
        .relatedProvision, "第2款规定鼓励商业银行加大信贷投入。"⟩]
     conclusion := "按逐项修饰读法，企业须符合国家产业政策，固定资产投资项目不额外叠加该前置词；两类对象在开发资源、发展多种经济方面存在合理资金需求时，金融机构负有重点扶持义务。"
     scopeNote := "修饰语“符合国家产业政策”是否跨项修饰固定资产投资项目存在文义解释分歧，与跨项修饰读法并列留待法学复核。"
     externalFacts := ["对象类别（固定资产投资项目或企业）、是否符合国家产业政策、是否属开发资源或发展多种经济方面的合理资金需求、金融机构是否给予重点扶持。"] },
   fun f =>
     let eligible :=
       match f.target with
       | .fixedAssetInvestmentProject => f.reasonableResourceOrDiverseEconomyNeed
       | .enterprise => f.matchesIndustrialPolicy.and f.reasonableResourceOrDiverseEconomyNeed
     eligible.not.or f.priorityFinanced⟩

/-- 第57条第1款读法二（跨项修饰读法）：将“符合国家产业政策”理解为同时限定固定资产投资项目与企业。 -/
@[legal_model] def art57FinancialSupportCrossModifier :
    LegalModel (Art57FinancialFacts → FactStatus) :=
  ⟨{ source := art57TargetList.reading.source
     methods := [.systematic, .purposive]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 57) "2"
          "国家鼓励商业银行加大对民族自治地方的信贷投入，积极支持当地企业的合理资金需求。",
        .relatedProvision, "第2款与国家宏观产业调控要求并参。"⟩]
     conclusion := "按跨项修饰读法，固定资产投资项目与企业均须符合国家产业政策且在开发资源、发展多种经济方面有合理资金需求，方触发重点扶持义务。"
     scopeNote := "作为与逐项修饰读法并列的候选解释，须交法学复核界定修饰范围。"
     externalFacts := ["对象类别、是否符合国家产业政策、是否属开发资源或发展多种经济方面的合理资金需求、金融机构是否给予重点扶持。"] },
   fun f =>
     (f.matchesIndustrialPolicy.and f.reasonableResourceOrDiverseEconomyNeed).not.or f.priorityFinanced⟩

theorem art57_eligible_enterprise_supported (f : FactStatus) :
    art57FinancialSupport.expected ⟨.enterprise, .established, .established, f⟩ = f ∧
    art57FinancialSupportCrossModifier.expected ⟨.enterprise, .established, .established, f⟩ = f := by
  cases f <;> exact ⟨rfl, rfl⟩

/-- 第57条第1款双读法完整充要定理及固定资产投资项目修饰语分歧证明（交法学复核）：
1. 对企业，两读法严格一致（均须符合国家产业政策及开发资源、发展多种经济合理资金需求）；
2. 对未符合国家产业政策但有开发资源/多种经济合理资金需求且未获扶持的固定资产投资项目，两读法严格分歧（`DisagreeOn`）。 -/
theorem art57_financial_support_complete_iff (f : Art57FinancialFacts) :
    (art57FinancialSupport.expected f = .established ↔
      (match f.target with
       | .fixedAssetInvestmentProject =>
           f.reasonableResourceOrDiverseEconomyNeed = .negated ∨ f.priorityFinanced = .established
       | .enterprise =>
           f.matchesIndustrialPolicy = .negated ∨
           f.reasonableResourceOrDiverseEconomyNeed = .negated ∨
           f.priorityFinanced = .established)) ∧
    (art57FinancialSupportCrossModifier.expected f = .established ↔
      f.matchesIndustrialPolicy = .negated ∨
      f.reasonableResourceOrDiverseEconomyNeed = .negated ∨
      f.priorityFinanced = .established) ∧
    DisagreeOn (fun x => x.target = .fixedAssetInvestmentProject)
      (fun x => art57FinancialSupport.expected x = .established)
      (fun x => art57FinancialSupportCrossModifier.expected x = .established) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases f with ⟨t, p, n, fin⟩
    cases t <;> cases p <;> cases n <;> cases fin <;> decide
  · rcases f with ⟨t, p, n, fin⟩
    cases t <;> cases p <;> cases n <;> cases fin <;> decide
  · refine ⟨⟨.fixedAssetInvestmentProject, .negated, .established, .negated⟩, rfl, ?_⟩
    right
    constructor <;> decide

/-- 第58条：上级国家机关从财政、金融、人才等方面帮助企业技术创新与产业升级，并组织发达地区与自治地方企业人才双向交流。 -/
@[legal_model] def art58EnterpriseUpgradeAndExchange :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 58) "1"
       "上级国家机关从财政、金融、人才等方面帮助民族自治地方的企业进行技术创新，促进产业结构升级。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 58) "2"
          "上级国家机关应当组织和鼓励民族自治地方的企业管理人员和技术人员到经济发达地区学习，同时引导和鼓励经济发达地区的企业管理人员和技术人员到民族自治地方的企业工作。",
        .relatedProvision, "第2款规定企业管理与技术人员双向学习交流。"⟩]
     conclusion := "上级国家机关须从财政金融人才帮助本地企业技术升级并组织企业人才双向交流（且不得违反第68条单方改变企业隶属关系）。"
     scopeNote := "与第68条及全部11组自动张力候选的真函数联合相容性见 `art68_joint_compatibility_with_all_11_superior_aid_pairs`。"
     externalFacts := ["技术创新与产业升级帮扶情况及双向人才交流组织情况。"] },
   fun techUpgradeAid twoWayPersonnelExchange => techUpgradeAid.and twoWayPersonnelExchange⟩

theorem art58_upgrade_iff (t e : FactStatus) :
    art58EnterpriseUpgradeAndExchange.expected t e = .established ↔
      t = .established ∧ e = .established := by
  cases t <;> cases e <;> decide

/-! ## 第59条：专用资金四重禁令与“不得顶替正常预算收入”精确算术守恒定理 -/

/-- 第59条第2款明列的四类专用资金违规行为。 -/
@[legal_model, legal_non_action] inductive SpecialFundViolation where
  | deduct
  | withhold
  | misappropriate
  | offsetNormalBudgetRevenue
  deriving DecidableEq, Repr

@[legal_model] def art59ViolationList : LegalModel (List SpecialFundViolation) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 59) "2"
       "国家设立的各项专用资金和临时性的民族补助专款，任何部门不得扣减、截留、挪用，不得用以顶替民族自治地方的正常的预算收入。"
     methods := [.literal]
     conclusion := "第59条第2款对各项专用资金和临时性民族补助专款设四重绝对禁令：不得扣减、截留、挪用、顶替正常预算收入。"
     scopeNote := "适用主体涵盖“任何部门”。" },
   [.deduct, .withhold, .misappropriate, .offsetNormalBudgetRevenue]⟩

@[legal_model] def art59ViolationMapping : LegalModel.EnumerationMapping art59ViolationList where
  entries := [
    ("扣减", [.deduct]),
    ("截留", [.withhold]),
    ("挪用", [.misappropriate]),
    ("顶替民族自治地方的正常的预算收入", [.offsetNormalBudgetRevenue])]

/-- 第59条精确分值资金执行记录（单位：分，自然数精确算术）。 -/
@[legal_model] structure Art59FundExecution where
  normalBudgetFen : Nat
  specialFundAllocationFen : Nat
  deductedFen : Nat
  withheldFen : Nat
  misappropriatedFen : Nat
  offsetNormalBudgetFen : Nat
  deriving DecidableEq, Repr

/-- 第59条第1—2款核验：返回 `(合规性, 实际到达总可用财力分值)`。
当且仅当扣减、截留、挪用、顶替四项均为0时合规，此时实际总可用财力恒等于 `normalBudgetFen + specialFundAllocationFen`。 -/
@[legal_model] def art59SpecialFundRingFencing :
    LegalModel (Art59FundExecution → Bool × Nat) :=
  ⟨{ source := art59ViolationList.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 59) "1"
          "国家设立各项专用资金，扶助民族自治地方发展经济文化建设事业。",
        .relatedProvision, "第1款规定国家设立扶助民族自治地方经济文化建设的各项专用资金。"⟩]
     conclusion := "四项违规金额全部为零方为合规；任何正额扣减、截留、挪用或顶替正常预算收入均违法并导致自治地方实际可支配财力净额受损。"
     scopeNote := "所有金额以整数分精确核算，防止以专款冲抵地方正常预算收入的隐蔽减资行为。"
     externalFacts := ["正常预算收入、国家专款分配额及实际扣减/截留/挪用/顶替金额。"] },
   fun e =>
     let compliant := decide (e.deductedFen = 0 ∧ e.withheldFen = 0 ∧
       e.misappropriatedFen = 0 ∧ e.offsetNormalBudgetFen = 0)
     let loss := e.deductedFen + e.withheldFen + e.misappropriatedFen + e.offsetNormalBudgetFen
     let netAvailable := (e.normalBudgetFen + e.specialFundAllocationFen) - loss
     (compliant, netAvailable)⟩

/-- 第59条精确非顶替守恒定理：合规当且仅当四项减损全为零且净可用财力严格守恒等于正常预算加专款总额；
凡存在正额顶替正常预算收入（且不超总额），既判定违法且净可用财力严格低于应得总额。 -/
theorem art59_non_offset_conservation (e : Art59FundExecution) :
    (art59SpecialFundRingFencing.expected e).1 = true →
      (art59SpecialFundRingFencing.expected e).2 = e.normalBudgetFen + e.specialFundAllocationFen := by
  intro h
  simp only [art59SpecialFundRingFencing, decide_eq_true_eq] at h ⊢
  rcases h with ⟨h1, h2, h3, h4⟩
  omega

theorem art59_positive_offset_violates_and_reduces (nb sf off : Nat)
    (hoff : 0 < off) (hle : off ≤ nb + sf) :
    let r := art59SpecialFundRingFencing.expected ⟨nb, sf, 0, 0, 0, off⟩
    r.1 = false ∧ r.2 < nb + sf := by
  dsimp [art59SpecialFundRingFencing]
  constructor
  · simp [Nat.ne_of_gt hoff]
  · omega

theorem art59_special_fund_complete (e : Art59FundExecution) :
    ((art59SpecialFundRingFencing.expected e).1 = true ↔
      e.deductedFen = 0 ∧ e.withheldFen = 0 ∧
      e.misappropriatedFen = 0 ∧ e.offsetNormalBudgetFen = 0) ∧
    (art59SpecialFundRingFencing.expected e).2 =
      (e.normalBudgetFen + e.specialFundAllocationFen) -
      (e.deductedFen + e.withheldFen + e.misappropriatedFen + e.offsetNormalBudgetFen) := by
  refine ⟨by simp [art59SpecialFundRingFencing], rfl⟩

/-! ## 第60—66条：民贸扶持、外贸、四渠道转移支付、对口支援与资源生态利益补偿 -/

/-- 第60条：根据国家民族贸易政策和当地需要，对商业、供销、医药企业从投资、金融、税收方面扶持。 -/
@[legal_model] def art60EthnicTradeSupport : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 60) "1"
       "上级国家机关根据国家的民族贸易政策和民族自治地方的需要，对民族自治地方的商业、供销和医药企业，从投资、金融、税收等方面给予扶持。"
     methods := [.literal]
     conclusion := "民族自治地方商业、供销和医药企业在符合民族贸易政策与当地需要时享有上级国家机关投资、金融、税收扶持。"
     scopeNote := "不得以扶持为名改变本地所属企业隶属关系（第68条）。"
     externalFacts := ["是否属商业/供销/医药企业且符合政策需要、上级是否提供投资金融税收扶持。"] },
   fun eligibleEnterprise supportProvided => eligibleEnterprise.not.or supportProvided⟩

theorem art60_trade_support_iff (s : FactStatus) :
    art60EthnicTradeSupport.expected .established s = s := by
  cases s <;> rfl

theorem art60_trade_support_complete_iff (e s : FactStatus) :
    art60EthnicTradeSupport.expected e s = .established ↔
      e = .negated ∨ s = .established := by
  cases e <;> cases s <;> decide

/-- 第61条：国家扶持外贸、扩大生产企业外贸经营自主权、鼓励优势产品出口与优惠边境贸易政策。 -/
@[legal_model] def art61ForeignTradePreference : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 61) "1"
       "国家制定优惠政策，扶持民族自治地方发展对外经济贸易，扩大民族自治地方生产企业对外贸易经营自主权，鼓励发展地方优势产品出口，实行优惠的边境贸易政策。"
     methods := [.literal]
     conclusion := "国家对外贸优惠政策兼顾扩大本地生产企业外贸经营自主权与优惠边境贸易政策。"
     scopeNote := "口岸开辟与边境贸易审批仍受第31条国务院批准约束。"
     externalFacts := ["外贸经营自主权扩大与边境贸易优惠政策落实情况。"] },
   fun expandsExportAutonomy borderPreference => expandsExportAutonomy.and borderPreference⟩

theorem art61_foreign_trade_iff (e b : FactStatus) :
    art61ForeignTradePreference.expected e b = .established ↔ e = .established ∧ b = .established := by
  cases e <;> cases b <;> decide

/-- 第62条明列的四类财政转移支付渠道。 -/
@[legal_model, legal_non_action] inductive TransferPaymentChannel where
  | generalTransfer
  | specialTransfer
  | ethnicPreferentialTransfer
  | otherStateDeterminedMethod
  deriving DecidableEq, Repr

@[legal_model] def art62ChannelList : LegalModel (List TransferPaymentChannel) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 62) "1"
       "随着国民经济的发展和财政收入的增长，上级财政逐步加大对民族自治地方财政转移支付力度。通过一般性财政转移支付、专项财政转移支付、民族优惠政策财政转移支付以及国家确定的其他方式，增加对民族自治地方的资金投入，用于加快民族自治地方经济发展和社会进步，逐步缩小与发达地区的差距。"
     methods := [.literal]
     conclusion := "第62条明列一般性、专项、民族优惠政策三类财政转移支付渠道及国家确定的其他方式。"
     scopeNote := "财政收入增长时上级财政应逐步加大转移支付力度。" },
   [.generalTransfer, .specialTransfer, .ethnicPreferentialTransfer, .otherStateDeterminedMethod]⟩

@[legal_model] def art62ChannelMapping : LegalModel.EnumerationMapping art62ChannelList where
  entries := [
    ("一般性财政转移支付", [.generalTransfer]),
    ("专项财政转移支付", [.specialTransfer]),
    ("民族优惠政策财政转移支付", [.ethnicPreferentialTransfer]),
    ("国家确定的其他方式", [.otherStateDeterminedMethod])]

/-- 第62条财政转移支付核验事实：区分宏观增长前提、单渠道前后期金额及多渠道总额前后期金额。 -/
@[legal_model] structure Art62TransferFacts where
  channel : TransferPaymentChannel
  nationalEconomyDeveloping : FactStatus
  fiscalRevenueGrowing : FactStatus
  prevChannelFen : Nat
  currChannelFen : Nat
  prevTotalFen : Nat
  currTotalFen : Nat
  deriving DecidableEq, Repr

/-- 第62条评估输出：严格区分法定文本结论与附加分析口径。
原文“随着国民经济的发展和财政收入的增长，上级财政逐步加大对民族自治地方财政转移支付力度”既未规定每相邻两期严格递增，
也未要求每一单一渠道逐期严格递增，更未设定法定考核时间尺度。
因此：`statutoryProgressiveCompliance` 在宏观条件满足且转移支付总额上升时为 `.established`；
若总额持平或仅见单期波动，因缺乏法定时间尺度而保持 `.undetermined`（绝不直接认定违法）；
`strictAdjacentChannelMetric` 与 `totalNonDecreasingMetric` 显式标为附加分析假设口径，不作法定违法判定。 -/
@[legal_model] structure Art62TransferAssessment where
  channelRecognized : Bool
  macroDutyTriggered : FactStatus
  statutoryProgressiveCompliance : FactStatus
  /-- 附加分析假设一（非原文法定逐期标准）：宏观触发时，当前单一渠道是否严格大于上期。 -/
  strictAdjacentChannelMetric : Bool
  /-- 附加分析假设二（非原文法定逐期标准）：宏观触发时，跨渠道转移支付总额是否非降。 -/
  totalNonDecreasingMetric : Bool
  deriving DecidableEq, Repr

/-- 第62条：财政转移支付宏观触发、逐步加大力度的法定留白评估与并列附加指标。 -/
@[legal_model] def art62ProgressiveTransfer :
    LegalModel (Art62TransferFacts → Art62TransferAssessment) :=
  ⟨{ source := art62ChannelList.reading.source
     methods := [.literal]
     conclusion := "国民经济发展且财政收入增长时触发逐步加大转移支付力度的宏观义务；转移支付总额增长（例如一般性转移100→100、专项20→30、总额120→130）符合法定方向；单期总额持平（如100→100→120首段）因条文未定时间尺度与单渠道逐期递增标准，保留为未定（`undetermined`）而不直接认定违法。"
     scopeNote := "不得由“逐步加大力度”自行推出逐期、逐渠道严格递增的法定违法红线；单渠道严格递增与总额非降仅作为并列附加分析指标输出。"
     assumptions := [
       "附加分析假设（非原文法定标准）：`strictAdjacentChannelMetric` 仅度量单一渠道相邻两期是否严格递增，不代表法定违法判定。",
       "附加分析假设（非原文法定标准）：`totalNonDecreasingMetric` 仅度量相邻两期转移支付总额是否未下降，同样缺法定时间尺度。"]
     externalFacts := ["转移支付渠道、国民经济发展与财政收入增长状态、单渠道与跨渠道前后期转移支付金额（分）。"] },
   fun f =>
     let recognized := art62ChannelList.expected.contains f.channel
     let trigger := f.nationalEconomyDeveloping.and f.fiscalRevenueGrowing
     let statutory :=
       match trigger with
       | .negated => .established
       | .undetermined => .undetermined
       | .established =>
           if f.prevTotalFen < f.currTotalFen then .established else .undetermined
     let triggerTrue := decide (trigger = .established)
     { channelRecognized := recognized
       macroDutyTriggered := trigger
       statutoryProgressiveCompliance := statutory
       strictAdjacentChannelMetric := !triggerTrue || decide (f.prevChannelFen < f.currChannelFen)
       totalNonDecreasingMetric := !triggerTrue || decide (f.prevTotalFen ≤ f.currTotalFen) }⟩

/-- 第62条完整边界定理：
1. 宏观增长期下，跨渠道总额增长（如一般性100→100、专项20→30、总额120→130）在法定口径下为 `.established`，不被单渠道持平误判违法；
2. 宏观增长期下，相邻首段总额持平（如100→100）在法定口径下保留 `.undetermined`，永不输出 `.negated`；
3. 全称锁定全部五个输出分量。 -/
theorem art62_progressive_transfer_complete (f : Art62TransferFacts) :
    (art62ProgressiveTransfer.expected f).channelRecognized = true ∧
    (art62ProgressiveTransfer.expected f).macroDutyTriggered =
      f.nationalEconomyDeveloping.and f.fiscalRevenueGrowing ∧
    (art62ProgressiveTransfer.expected f).statutoryProgressiveCompliance ≠ .negated ∧
    ((art62ProgressiveTransfer.expected f).statutoryProgressiveCompliance = .established ↔
      f.nationalEconomyDeveloping.and f.fiscalRevenueGrowing = .negated ∨
      (f.nationalEconomyDeveloping.and f.fiscalRevenueGrowing = .established ∧ f.prevTotalFen < f.currTotalFen)) ∧
    ((art62ProgressiveTransfer.expected f).strictAdjacentChannelMetric = true ↔
      (f.nationalEconomyDeveloping.and f.fiscalRevenueGrowing = .established → f.prevChannelFen < f.currChannelFen)) ∧
    ((art62ProgressiveTransfer.expected f).totalNonDecreasingMetric = true ↔
      (f.nationalEconomyDeveloping.and f.fiscalRevenueGrowing = .established → f.prevTotalFen ≤ f.currTotalFen)) := by
  rcases f with ⟨c, e, r, pc, cc, pt, ct⟩
  refine ⟨by cases c <;> rfl, rfl, ?_, ?_, ?_, ?_⟩
  · cases e <;> cases r <;> simp [art62ProgressiveTransfer, FactStatus.and]
    split <;> decide
  · cases e <;> cases r <;> simp [art62ProgressiveTransfer, FactStatus.and]
  · cases e <;> cases r <;> simp [art62ProgressiveTransfer, FactStatus.and]
  · cases e <;> cases r <;> simp [art62ProgressiveTransfer, FactStatus.and]

theorem art62_flat_channel_not_unlawful_and_metric_divergence :
    let flatGeneralTotalUp : Art62TransferFacts :=
      ⟨.generalTransfer, .established, .established, 100, 100, 120, 130⟩
    let firstLegFlat : Art62TransferFacts :=
      ⟨.generalTransfer, .established, .established, 100, 100, 100, 100⟩
    (art62ProgressiveTransfer.expected flatGeneralTotalUp).statutoryProgressiveCompliance = .established ∧
    (art62ProgressiveTransfer.expected flatGeneralTotalUp).strictAdjacentChannelMetric = false ∧
    (art62ProgressiveTransfer.expected firstLegFlat).statutoryProgressiveCompliance = .undetermined ∧
    (art62ProgressiveTransfer.expected firstLegFlat).totalNonDecreasingMetric = true := by
  decide

/-- 第63条：投资金融税收扶持农牧林业生产条件、基础设施及地方工业与少数民族特需商品传统手工业品生产。 -/
@[legal_model] def art63ProductionAndSpecialtyGoods :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 63) "1"
       "上级国家机关在投资、金融、税收等方面扶持民族自治地方改善农业、牧业、林业等生产条件和水利、交通、能源、通信等基础设施；扶持民族自治地方合理利用本地资源发展地方工业、乡镇企业、中小企业以及少数民族特需商品和传统手工业品的生产。"
     methods := [.literal]
     conclusion := "上级国家机关兼负改善农牧林生产与基础设施条件、扶持地方中小企业及少数民族特需商品传统手工业品生产两重职责。"
     scopeNote := "履行扶持职责不赋予改变本地企业隶属关系的权限（第68条）。"
     externalFacts := ["基础设施改善扶持与地方工业特需商品生产扶持事实。"] },
   fun agroInfraSupport industryAndSpecialtySupport =>
     agroInfraSupport.and industryAndSpecialtySupport⟩

theorem art63_support_iff (a i : FactStatus) :
    art63ProductionAndSpecialtyGoods.expected a i = .established ↔
      a = .established ∧ i = .established := by
  cases a <;> cases i <;> decide

/-- 第64条：上级国家机关组织支持和鼓励经济发达地区与民族自治地方开展经济技术协作及多层次多方面对口支援。 -/
@[legal_model] def art64PairedAssistance : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 64) "1"
       "上级国家机关应当组织、支持和鼓励经济发达地区与民族自治地方开展经济、技术协作和多层次、多方面的对口支援，帮助和促进民族自治地方经济、教育、科学技术、文化、卫生、体育事业的发展。"
     methods := [.literal]
     conclusion := "上级国家机关应当组织支持经济技术协作与多层次对口支援，促进经济与社会事业协同发展。"
     scopeNote := "对口支援不改变当地所属企业隶属关系（第68条）。"
     externalFacts := ["经济技术协作与多层次对口支援组织实施事实。"] },
   fun techCooperation pairedAssistance => techCooperation.and pairedAssistance⟩

theorem art64_paired_iff (t p : FactStatus) :
    art64PairedAssistance.expected t p = .established ↔ t = .established ∧ p = .established := by
  cases t <;> cases p <;> decide

/-- 第65条：国家开发资源照顾当地利益与生产生活，并对输出自然资源的民族自治地方给予一定利益补偿。 -/
@[legal_model] structure Art65ResourceCompFacts where
  stateDevelopsResourcesInArea : FactStatus
  accommodatesLocalInterestAndLivelihood : FactStatus
  areaExportsNaturalResources : FactStatus
  benefitCompensationProvided : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art65ResourceExportCompensation : LegalModel (Art65ResourceCompFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 65) "1"
       "国家在民族自治地方开发资源、进行建设的时候，应当照顾民族自治地方的利益，作出有利于民族自治地方经济建设的安排，照顾当地少数民族的生产和生活。国家采取措施，对输出自然资源的民族自治地方给予一定的利益补偿。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 65) "2"
          "国家引导和鼓励经济发达地区的企业按照互惠互利的原则，到民族自治地方投资，开展多种形式的经济合作。",
        .relatedProvision, "第2款规定引导发达地区企业按互惠互利原则投资合作。"⟩]
     conclusion := "国家在民族自治地方开发资源须照顾当地利益与少数民族生产生活；对输出自然资源的民族自治地方须给予利益补偿。"
     scopeNote := "未设定固定补偿比例，仅核验补偿措施触发与到位状态。"
     externalFacts := ["是否开展资源开发、是否照顾当地利益生产生活、是否输出自然资源及是否给予利益补偿。"] },
   fun f =>
     (f.stateDevelopsResourcesInArea.not.or f.accommodatesLocalInterestAndLivelihood).and
       (f.areaExportsNaturalResources.not.or f.benefitCompensationProvided)⟩

theorem art65_export_triggers_compensation (d a c : FactStatus) :
    art65ResourceExportCompensation.expected ⟨d, a, .established, c⟩ =
      (d.not.or a).and c := by
  cases d <;> cases a <;> cases c <;> rfl

theorem art65_resource_export_complete_iff (f : Art65ResourceCompFacts) :
    art65ResourceExportCompensation.expected f = .established ↔
      (f.stateDevelopsResourcesInArea = .negated ∨ f.accommodatesLocalInterestAndLivelihood = .established) ∧
      (f.areaExportsNaturalResources = .negated ∨ f.benefitCompensationProvided = .established) := by
  rcases f with ⟨d, a, e, c⟩
  cases d <;> cases a <;> cases e <;> cases c <;> decide

/-- 第66条：重大生态治理工程纳入国家计划、生态环保贡献利益补偿，以及一切开发建设主体采取有效环保防污措施的普遍义务。 -/
@[legal_model] structure Art66EcologyFacts where
  majorEcoProjectIncludedInNationalPlan : FactStatus
  areaContributesToNationalEcology : FactStatus
  ecoCompensationProvided : FactStatus
  developingOrConstructingInArea : FactStatus
  effectiveEnvProtectionAndPollutionControl : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art66EcologicalCompensationAndDuty : LegalModel (Art66EcologyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 66) "3"
       "任何组织和个人在民族自治地方开发资源、进行建设的时候，要采取有效措施，保护和改善当地的生活环境和生态环境，防治污染和其他公害。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 66) "1"
          "上级国家机关应当把民族自治地方的重大生态平衡、环境保护的综合治理工程项目纳入国民经济和社会发展计划，统一部署。",
        .relatedProvision, "第1款规定重大生态综合治理项目纳入国家计划。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 66) "2"
          "民族自治地方为国家的生态平衡、环境保护作出贡献的，国家给予一定的利益补偿。",
        .relatedProvision, "第2款规定生态环保贡献利益补偿。"⟩]
     conclusion := "第66条联动三项义务：上级将重大生态治理纳入国家计划、国家对生态贡献给予利益补偿、任何在当地开发建设的组织和个人均须采取有效环保防污措施。"
     scopeNote := "第3款义务适用于包括上级隶属企业与私营主体在内的一切组织和个人。"
     externalFacts := ["生态项目入计划、生态贡献与补偿情况、是否开发建设及环保防污措施情况。"] },
   fun f =>
     FactStatus.all [
       f.majorEcoProjectIncludedInNationalPlan,
       f.areaContributesToNationalEcology.not.or f.ecoCompensationProvided,
       f.developingOrConstructingInArea.not.or f.effectiveEnvProtectionAndPollutionControl]⟩

theorem art66_developer_env_duty_universal (p c comp : FactStatus) :
    art66EcologicalCompensationAndDuty.expected ⟨p, c, comp, .established, .negated⟩ = .negated := by
  cases p <;> cases c <;> cases comp <;> decide

theorem art66_ecological_complete_iff (f : Art66EcologyFacts) :
    art66EcologicalCompensationAndDuty.expected f = .established ↔
      f.majorEcoProjectIncludedInNationalPlan = .established ∧
      (f.areaContributesToNationalEcology = .negated ∨ f.ecoCompensationProvided = .established) ∧
      (f.developingOrConstructingInArea = .negated ∨ f.effectiveEnvProtectionAndPollutionControl = .established) := by
  rcases f with ⟨p, c, comp, dev, env⟩
  cases p <;> cases c <;> cases comp <;> cases dev <;> cases env <;> decide

/-! ## 第67条与第68条：上级隶属企事业本地守法优先招工、企业隶属同意门禁与 11 条张力线索消解 -/

/-- 第67条：上级国家机关隶属在民族自治地方的企事业优先招收当地少数民族人员，并须尊重自治权、遵守自治/单行条例及地方性法规规章、接受当地自治机关监督。 -/
@[legal_model] structure Art67SuperiorEnterpriseFacts where
  recruiting : FactStatus
  prioritizesLocalMinorities : FactStatus
  respectsAutonomyAndObeysLocalOrdinances : FactStatus
  acceptsLocalAutonomousSupervision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art67SuperiorEnterpriseCompliance :
    LegalModel (Art67SuperiorEnterpriseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 67) "2"
       "在民族自治地方的企业、事业单位，应当尊重当地自治机关的自治权，遵守当地自治条例、单行条例和地方性法规、规章，接受当地自治机关的监督。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 67) "1"
          "上级国家机关隶属的在民族自治地方的企业、事业单位依照国家规定招收人员时，优先招收当地少数民族人员。",
        .relatedProvision, "第1款规定上级隶属企事业招工时优先招收当地少数民族人员。"⟩]
     conclusion := "上级国家机关隶属的在当地企事业须同时履行招工优先照顾当地少数民族、遵守当地自治条例/单行条例/地方性法规规章并接受当地自治机关监督的义务。"
     scopeNote := "不得以隶属上级国家机关为由规避当地自治条例和监督。"
     externalFacts := ["是否招工及是否优先招收当地少数民族、是否遵守本地条例法规、是否接受当地自治机关监督。"] },
   fun f =>
     FactStatus.all [
       f.recruiting.not.or f.prioritizesLocalMinorities,
       f.respectsAutonomyAndObeysLocalOrdinances,
       f.acceptsLocalAutonomousSupervision]⟩

theorem art67_must_obey_local_ordinances (r p s : FactStatus) :
    art67SuperiorEnterpriseCompliance.expected ⟨r, p, .negated, s⟩ = .negated := by
  cases r <;> cases p <;> cases s <;> decide

theorem art67_superior_enterprise_complete_iff (f : Art67SuperiorEnterpriseFacts) :
    art67SuperiorEnterpriseCompliance.expected f = .established ↔
      (f.recruiting = .negated ∨ f.prioritizesLocalMinorities = .established) ∧
      f.respectsAutonomyAndObeysLocalOrdinances = .established ∧
      f.acceptsLocalAutonomousSupervision = .established := by
  rcases f with ⟨r, p, o, s⟩
  cases r <;> cases p <;> cases o <;> cases s <;> decide

/-- 第68条企业隶属关系变更同意门禁与上级帮扶义务联合核验事实。 -/
@[legal_model] structure Art68AffiliationFacts where
  enterpriseSubordinateToAutonomousArea : FactStatus
  superiorFulfillsChapter6AidDuties : FactStatus
  superiorAttemptsToAlterAffiliation : FactStatus
  autonomousOrganConsented : FactStatus
  deriving DecidableEq, Repr

/-- 第68条：上级国家机关非经民族自治地方自治机关同意，不得改变民族自治地方所属企业的隶属关系。
单独调用本入口时，`superiorFulfillsChapter6AidDuties` 仅表示外部输入的帮扶履行汇总值；
将全部 9 个帮扶条款真实入口函数（覆盖第8、54、55第1及3款、58第1及2款、60、63、64、66第1款、70条共计11组自动张力候选）
实际接入同一见证并与第68条联合验证的证明见 `art68_joint_compatibility_with_all_11_superior_aid_pairs`。 -/
@[legal_model] def art68AffiliationConsentGate :
    LegalModel (Art68AffiliationFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 68) "1"
       "上级国家机关非经民族自治地方自治机关同意，不得改变民族自治地方所属企业的隶属关系。"
     methods := [.literal, .systematic]
     conclusion := "第一项核查第68条同意门禁合规性（不改变隶属关系，或确经自治机关同意）；第二项核查在给定帮扶履行汇总值条件下与第68条门禁的合取。未经同意擅自改变隶属关系一律禁止，即使同时履行帮扶亦然。"
     scopeNote := "单独调用本函数仅就外部汇总值检验门禁；针对自动初筛全部 11 组候选（第8、54、55第1及3款、58两款、60、63、64、66第1款、70条 vs. 第68条），已由 `art68_joint_compatibility_with_all_11_superior_aid_pairs` 逐一调用9个对应条款真实模型入口证出共同可行事实。"
     externalFacts := ["企业是否隶属民族自治地方、上级是否履行帮扶义务汇总值、上级是否拟改变企业隶属关系、当地自治机关是否同意。"] },
   fun f =>
     let art68Ok :=
       (f.enterpriseSubordinateToAutonomousArea.and f.superiorAttemptsToAlterAffiliation).not.or
         f.autonomousOrganConsented
     (art68Ok, f.superiorFulfillsChapter6AidDuties.and art68Ok)⟩

/-- 第68条同意门禁条件命题（给定外部帮扶汇总值）。 -/
theorem art68_compatible_with_superior_aid_duties (consent : FactStatus) :
    art68AffiliationConsentGate.expected ⟨.established, .established, .negated, consent⟩ =
      (.established, .established) ∧
    art68AffiliationConsentGate.expected ⟨.established, .established, .established, .negated⟩ =
      (.negated, .negated) ∧
    art68AffiliationConsentGate.expected ⟨.established, .established, .established, .established⟩ =
      (.established, .established) := by
  cases consent <;> decide

theorem art68_affiliation_consent_gate_complete_iff (f : Art68AffiliationFacts) :
    ((art68AffiliationConsentGate.expected f).1 = .established ↔
      f.enterpriseSubordinateToAutonomousArea = .negated ∨
      f.superiorAttemptsToAlterAffiliation = .negated ∨
      f.autonomousOrganConsented = .established) ∧
    ((art68AffiliationConsentGate.expected f).2 = .established ↔
      f.superiorFulfillsChapter6AidDuties = .established ∧
      (art68AffiliationConsentGate.expected f).1 = .established) := by
  rcases f with ⟨sub, aid, att, con⟩
  cases sub <;> cases aid <;> cases att <;> cases con <;> decide

/-! ## 第69—72条：扶贫、人才调派照顾、民族高等教育与政策检查 -/

/-- 第69条：国家和上级人民政府从财政、金融、物资、技术、人才五方面加大对贫困地区扶持力度。 -/
@[legal_model] def art69PovertyAlleviationAid :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 69) "1"
       "国家和上级人民政府应当从财政、金融、物资、技术、人才等方面加大对民族自治地方的贫困地区的扶持力度，帮助贫困人口尽快摆脱贫困状况，实现小康。"
     methods := [.literal]
     conclusion := "存在贫困地区时，国家和上级人民政府负有从财政、金融、物资、技术、人才五方面加大扶持力度的义务。"
     scopeNote := "仅核验存在贫困地区条件下的多维扶持义务。"
     externalFacts := ["是否属民族自治地方贫困地区、五方面扶持是否加大落实。"] },
   fun hasPovertyArea fiveFactorSupportIncreased => hasPovertyArea.not.or fiveFactorSupportIncreased⟩

theorem art69_poverty_aid_iff (s : FactStatus) :
    art69PovertyAlleviationAid.expected .established s = s := by
  cases s <;> rfl

theorem art69_poverty_aid_complete_iff (h s : FactStatus) :
    art69PovertyAlleviationAid.expected h s = .established ↔
      h = .negated ∨ s = .established := by
  cases h <;> cases s <;> decide

/-- 第70条：帮助培养当地干部专业人才及依需要调派教师、医生、科技和经营管理人员并照顾其生活待遇。 -/
@[legal_model] def art70TalentSecondmentCare :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 70) "1"
       "上级国家机关帮助民族自治地方从当地民族中大量培养各级干部、各种专业人才和技术工人；根据民族自治地方的需要，采取多种形式调派适当数量的教师、医生、科学技术和经营管理人员，参加民族自治地方的工作，对他们的生活待遇给予适当照顾。"
     methods := [.literal]
     conclusion := "上级国家机关须帮助培养当地民族人才；依本地需要调派教师、医生、科技与管理人员时须对其生活待遇给予适当照顾。"
     scopeNote := "未触发调派需求时不触发生活待遇照顾违约。"
     externalFacts := ["当地人才培养帮扶、是否依需要调派专业人员及是否给予生活待遇适当照顾。"] },
   fun helpsLocalTraining secondedPersonnel livingAllowanceCare =>
     helpsLocalTraining.and (secondedPersonnel.not.or livingAllowanceCare)⟩

theorem art70_secondment_requires_care (t c : FactStatus) :
    art70TalentSecondmentCare.expected t .established c = t.and c := by
  cases t <;> cases c <;> rfl

theorem art70_secondment_complete_iff (t s c : FactStatus) :
    art70TalentSecondmentCare.expected t s c = .established ↔
      t = .established ∧ (s = .negated ∨ c = .established) := by
  cases t <;> cases s <;> cases c <;> decide

/-- 第68条与全部 11 组自动规范张力候选的真实跨条联合相容定理：
逐一调用 `AutonomyFoundations.art8SuperiorGuaranteeAndHelp`（第8条，第一章）及本模块第54、55（第1、3款）、58（第1、2款）、60、63、64、66（第1款）、70条全部9个真实入口函数，
将9个真实输出合取导出 `derivedAllAid` 并代入第68条入口，严格证出：
1. 9个真实帮扶条款（对应全部11组候选）可同时成立且在不擅自改变企业隶属关系时与第68条联合满足；
2. 即使9个真实帮扶条款全部成立，未经自治机关同意而试图改变所属企业隶属关系仍被第68条严格否决；
3. 反事实对照：第58条仅升级而不交流时 `art58EnterpriseUpgradeAndExchange` 为 `.negated`，导出的合取亦转否（证明汇总值确由真实条款产出而非无条件常量）。 -/
theorem art68_joint_compatibility_with_all_11_superior_aid_pairs (consent : FactStatus) :
    let r8 := AutonomyFoundations.art8SuperiorGuaranteeAndHelp.expected .established .established
    let r54 := art54SuperiorDirectiveSuitability.expected .established .established
    let r55 := art55ComprehensiveAid.expected ⟨.established, .established, .established⟩
    let r58 := art58EnterpriseUpgradeAndExchange.expected .established .established
    let r60 := art60EthnicTradeSupport.expected .established .established
    let r63 := art63ProductionAndSpecialtyGoods.expected .established .established
    let r64 := art64PairedAssistance.expected .established .established
    let r66 := art66EcologicalCompensationAndDuty.expected
      ⟨.established, .established, .established, .established, .established⟩
    let r70 := art70TalentSecondmentCare.expected .established .established .established
    let derivedAllAid := FactStatus.all [r8, r54, r55, r58, r60, r63, r64, r66, r70]
    let r58Incomplete := art58EnterpriseUpgradeAndExchange.expected .established .negated
    let derivedWithIncomplete58 :=
      FactStatus.all [r8, r54, r55, r58Incomplete, r60, r63, r64, r66, r70]
    r8 = .established ∧ r54 = .established ∧ r55 = .established ∧
    r58 = .established ∧ r60 = .established ∧ r63 = .established ∧
    r64 = .established ∧ r66 = .established ∧ r70 = .established ∧
    derivedAllAid = .established ∧
    art68AffiliationConsentGate.expected ⟨.established, derivedAllAid, .negated, consent⟩ =
      (.established, .established) ∧
    art68AffiliationConsentGate.expected ⟨.established, derivedAllAid, .established, .negated⟩ =
      (.negated, .negated) ∧
    r58Incomplete = .negated ∧
    art68AffiliationConsentGate.expected ⟨.established, derivedWithIncomplete58, .negated, consent⟩ =
      (.established, .negated) := by
  cases consent <;> decide

/-- 第71条民族高等教育、招生放宽与人口特少少数民族考生特殊照顾核验事实。 -/
@[legal_model] structure Art71HigherEduFacts where
  increasedEducationInvestment : FactStatus
  admissionStandardsRelaxedForMinorities : FactStatus
  verySmallPopulationMinorityCandidate : FactStatus
  specialCareProvided : FactStatus
  teacherTrainingAndIncentives : FactStatus
  deriving DecidableEq, Repr

/-- 第71条第1—4款核验：加大教育投入、高校及中专招收少数民族考生适当放宽录取标准和条件、
对人口特少的少数民族考生给予特殊照顾、以及师资培养和优惠待遇。 -/
@[legal_model] def art71NationalEducationSupport : LegalModel (Art71HigherEduFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 71) "2"
       "国家举办民族高等学校，在高等学校举办民族班、民族预科，专门或者主要招收少数民族学生，并且可以采取定向招生、定向分配的办法。高等学校和中等专业学校招收新生的时候，对少数民族考生适当放宽录取标准和条件，对人口特少的少数民族考生给予特殊照顾。各级人民政府和学校应当采取多种措施帮助家庭经济困难的少数民族学生完成学业。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 71) "1"
          "国家加大对民族自治地方的教育投入，并采取特殊措施，帮助民族自治地方加速普及九年义务教育和发展其他教育事业，提高各民族人民的科学文化水平。",
        .relatedProvision, "第1款规定加大教育投入与九年义务教育帮扶。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 71) "3"
          "国家在发达地区举办民族中学或者在普通中学开设民族班，招收少数民族学生实施中等教育。",
        .relatedProvision, "第3款规定发达地区民族中学或民族班。"⟩,
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 71) "4"
          "国家帮助民族自治地方培养和培训各民族教师。国家组织和鼓励各民族教师和符合任职条件的各民族毕业生到民族自治地方从事教育教学工作，并给予他们相应的优惠待遇。",
        .relatedProvision, "第4款规定师资培养与赴当地任教优惠待遇。"⟩]
     conclusion := "国家教育帮扶实行双层招生照顾：对一般少数民族考生适当放宽录取标准和条件，对人口特少的少数民族考生另须给予特殊照顾，并与加大投入及师资优惠并行。"
     scopeNote := "仅核验双层招生照顾触发结构，不预设具体加分分值。"
     externalFacts := ["教育投入、一般录取放宽、是否属人口特少少数民族考生、特殊照顾与师资激励落实情况。"] },
   fun f =>
     let specialOk := f.verySmallPopulationMinorityCandidate.not.or f.specialCareProvided
     FactStatus.all [f.increasedEducationInvestment, f.admissionStandardsRelaxedForMinorities,
       specialOk, f.teacherTrainingAndIncentives]⟩

theorem art71_small_minority_special_care_triggered (inv rel t s : FactStatus) :
    art71NationalEducationSupport.expected ⟨inv, rel, .established, s, t⟩ =
      FactStatus.all [inv, rel, s, t] := by
  cases inv <;> cases rel <;> cases s <;> cases t <;> rfl

theorem art71_national_education_complete_iff (f : Art71HigherEduFacts) :
    art71NationalEducationSupport.expected f = .established ↔
      f.increasedEducationInvestment = .established ∧
      f.admissionStandardsRelaxedForMinorities = .established ∧
      (f.verySmallPopulationMinorityCandidate = .negated ∨ f.specialCareProvided = .established) ∧
      f.teacherTrainingAndIncentives = .established := by
  rcases f with ⟨i, r, v, s, t⟩
  cases i <;> cases r <;> cases v <;> cases s <;> cases t <;> decide

/-- 第72条：上级国家机关对各民族干部群众加强民族政策教育并经常检查民族政策和有关法律的遵守和执行。 -/
@[legal_model] def art72PolicyEducationAndInspection : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 72) "1"
       "上级国家机关应当对各民族的干部和群众加强民族政策的教育，经常检查民族政策和有关法律的遵守和执行。"
     methods := [.literal]
     conclusion := "上级国家机关负有加强民族政策教育与经常检查民族政策及有关法律执行两项常态监督义务。"
     scopeNote := "两项义务缺一不可。"
     externalFacts := ["民族政策教育开展情况与政策法律执行检查情况。"] },
   fun strengthensEducation regularlyInspects => strengthensEducation.and regularlyInspects⟩

theorem art72_inspection_iff (e i : FactStatus) :
    art72PolicyEducationAndInspection.expected e i = .established ↔
      e = .established ∧ i = .established := by
  cases e <;> cases i <;> decide

/-! ## 第73条与第74条：省级实施办法辖区过滤规则与1984年原施行日历史留存 -/

/-- 第73条第2款明列的省级地方行政区划类别。 -/
@[legal_model, legal_non_action] inductive ProvincialUnitKind where
  | autonomousRegion
  | province
  | municipality
  deriving DecidableEq, Repr

@[legal_model] def art73ProvincialUnitList : LegalModel (List ProvincialUnitKind) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 73) "2"
       "自治区和辖有自治州、自治县的省、直辖市的人民代表大会及其常务委员会结合当地实际情况，制定实施本法的具体办法。"
     methods := [.literal]
     conclusion := "第73条第2款列明自治区、省、直辖市三类省级行政区划，但对省与直辖市附加“辖有自治州、自治县”的法定限定条件。"
     scopeNote := "不辖有自治州或自治县的省、直辖市不属于本款制定实施办法的法定主体。" },
   [.autonomousRegion, .province, .municipality]⟩

@[legal_model] def art73ProvincialUnitMapping : LegalModel.EnumerationMapping art73ProvincialUnitList where
  entries := [
    ("自治区", [.autonomousRegion]),
    ("省", [.province]),
    ("直辖市", [.municipality])]

/-- 第73条第1—2款核验：第一项核查国务院及有关部门职权内配套立法；
第二项核查省级人大及其常委会制定具体实施办法的主体资格——自治区直接具备资格，省与直辖市必须**辖有自治州或者自治县**方具备资格。 -/
@[legal_model] def art73ImplementingAuthority :
    LegalModel (FactStatus → ProvincialUnitKind → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art73ProvincialUnitList.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 73) "1"
          "国务院及其有关部门应当在职权范围内，为实施本法分别制定行政法规、规章、具体措施和办法。",
        .relatedProvision, "第1款规定国务院及其有关部门的配套行政法规、规章及具体措施办法制定义务。"⟩]
     conclusion := "国务院及其有关部门在职权范围内制定配套行政法规、规章、措施和办法；省级实施办法制定主体严格限于自治区，以及辖有自治州或自治县的省、直辖市（例如重庆市辖有自治县符合条件，无自治州/自治县的省市不在本款范围）。"
     scopeNote := "此辖区过滤条件区分自治区（当然适用）与普通省/直辖市（条件适用）。"
     externalFacts := ["国务院部门配套立法情况、省级行政区划类别、是否辖有自治州或自治县、是否结合当地实际。"] },
   fun stateCouncilWithinPower unit governsPrefectureOrCounty fitsLocalReality =>
     let provincialEligible :=
       match unit with
       | .autonomousRegion => fitsLocalReality
       | .province | .municipality => governsPrefectureOrCounty.and fitsLocalReality
     (stateCouncilWithinPower, provincialEligible)⟩

/-- 第73条第2款辖区过滤定理：自治区无须额外辖区条件，而省与直辖市不辖有自治州/自治县时被排除。 -/
theorem art73_province_requires_autonomous_subdivision (sc : FactStatus) :
    (art73ImplementingAuthority.expected sc .autonomousRegion .negated .established).2 = .established ∧
    (art73ImplementingAuthority.expected sc .province .negated .established).2 = .negated ∧
    (art73ImplementingAuthority.expected sc .municipality .negated .established).2 = .negated ∧
    (art73ImplementingAuthority.expected sc .municipality .established .established).2 = .established := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem art73_implementing_authority_complete_iff
    (sc : FactStatus) (u : ProvincialUnitKind) (g f : FactStatus) :
    (art73ImplementingAuthority.expected sc u g f).1 = sc ∧
    ((art73ImplementingAuthority.expected sc u g f).2 = .established ↔
      f = .established ∧ (u ≠ .autonomousRegion → g = .established)) := by
  refine ⟨rfl, ?_⟩
  cases u <;> cases g <;> cases f <;> simp [art73ImplementingAuthority, FactStatus.and]

/-- 第74条：历史留存原制定施行日（`1984-10-01`）与2001年修正施行日（`2001-02-28`）的时间界分规则。
2001年修正后的现行文本第74条仍保留原制定日期“自1984年10月1日起施行”，实际修正内容依2001年修正决定自 `2001-02-28` 施行。 -/
@[legal_model] def art74HistoricalEnactmentVsAmendmentDate :
    LegalModel (Ymd → TimeOutcome (Bool × Bool)) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 74) "1"
       "本法由全国人民代表大会通过，自1984年10月1日起施行。"
     methods := [.literal, .historical]
     conclusion := "返回 `(是否已达1984年原制定施行日, 是否已达2001年修正施行日)`；在1984-10-01至2001-02-27区间内原法已施行但2001年修正内容尚未施行，提示切勿将正文留存的原施行日误作修正版施行日。"
     scopeNote := "仅忠实呈现原施行日留存现象与两日期的精确公历顺序，不替代经独立登记的语料版本效力事件。"
     externalFacts := ["待核查的公历日期。"] },
   fun queryDate =>
     if !queryDate.valid then .unknown .invalidDate
     else
       let enacted1984 : Ymd := ⟨1984, 10, 1⟩
       let amended2001 : Ymd := ⟨2001, 2, 28⟩
       .determined (enacted1984.le queryDate, amended2001.le queryDate)⟩

theorem art74_historical_date_retention_window :
    art74HistoricalEnactmentVsAmendmentDate.expected ⟨1984, 9, 30⟩ = .determined (false, false) ∧
    art74HistoricalEnactmentVsAmendmentDate.expected ⟨1984, 10, 1⟩ = .determined (true, false) ∧
    art74HistoricalEnactmentVsAmendmentDate.expected ⟨2001, 2, 27⟩ = .determined (true, false) ∧
    art74HistoricalEnactmentVsAmendmentDate.expected ⟨2001, 2, 28⟩ = .determined (true, true) := by
  decide

theorem art74_historical_date_complete (q : Ymd) :
    (q.valid = false → art74HistoricalEnactmentVsAmendmentDate.expected q = .unknown .invalidDate) ∧
    (q.valid = true →
      art74HistoricalEnactmentVsAmendmentDate.expected q =
        .determined ((Ymd.mk 1984 10 1).le q, (Ymd.mk 2001 2 28).le q)) := by
  refine ⟨fun h => by simp [art74HistoricalEnactmentVsAmendmentDate, h],
    fun h => by simp [art74HistoricalEnactmentVsAmendmentDate, h]⟩

end CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.AutonomySuperiorOrgans
