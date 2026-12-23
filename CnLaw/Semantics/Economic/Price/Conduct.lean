import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 价格法的禁止行为、政府定价、价格干预与处罚结构

《中华人民共和国价格法》（1998-05-01 施行，`cn_05_030`）第 14 条、第 18 条、
第 23 条、第 30 条、第 31 条、第 39 条、第 40 条、第 41 条。

本模块只覆盖上述八条。第 42 条（明码标价）已由 `FixedFines.Economic` 处理，
这里不重复建模。

分四组：

1. 第 14 条的八项不正当价格行为是封闭列举加一项开放转致（第（八）项援引法律、
   行政法规的其他禁止规定）。第（二）项的低价倾销带一项法定除外，只有依法降价
   处理鲜活、季节性、积压商品才落在除外里。
2. 第 18 条把政府指导价、政府定价限定在五类商品和服务，并且要"必要时"。
   "必要时"是独立的启动条件，不是对五类的修饰。
3. 第 30 条与第 31 条是两套不同层级的干预手段：前者针对重要商品和服务价格的
   显著上涨或可能显著上涨，国务院和省级都可以用，省级要报备案；后者针对价格
   总水平剧烈波动，只有国务院能用，手段是临时集中定价权限和冻结价格。备案不是
   批准，省级不能冻结价格。
4. 第 39 条与第 40 条的处罚工具箱不同：第 39 条没有吊销营业执照，第 40 条有且
   只能由工商行政管理机关作出；第 40 条对无违法所得的情形明文含警告，第 39 条
   不含。两处罚款都以违法所得五倍为上限，"五倍以下"含五倍。第 41 条的退还多付
   价款与赔偿损失独立于行政处罚，罚了也还要退。

条文没写到的后果，模型不补。
-/
namespace CnLaw.Semantics.PriceConduct

open CnLaw CnLaw.Organization

/-! ## 第14条：八项不正当价格行为 -/

@[legal_source] def art14p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 14, "1"⟩
  quotation := "经营者不得有下列不正当价格行为：（一）相互串通，操纵市场价格，损害其他经营者或者消费者的合法权益；（二）在依法降价处理鲜活商品、季节性商品、积压商品等商品外，为了排挤竞争对手或者独占市场，以低于成本的价格倾销，扰乱正常的生产经营秩序，损害国家利益或者其他经营者的合法权益；（三）捏造、散布涨价信息，哄抬价格，推动商品价格过高上涨的；（四）利用虚假的或者使人误解的价格手段，诱骗消费者或者其他经营者与其进行交易；（五）提供相同商品或者服务，对具有同等交易条件的其他经营者实行价格歧视；（六）采取抬高等级或者压低等级等手段收购、销售商品或者提供服务，变相提高或者压低价格；（七）违反法律、法规的规定牟取暴利；（八）法律、行政法规禁止的其他不正当价格行为。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive UnfairConduct where
  | collusion
  | belowCost
  | priceHikeRumor
  | deceptivePricing
  | priceDiscrimination
  | gradeManipulation
  | profiteering
  | otherStatutory
  deriving DecidableEq, Repr

@[legal_model] def unfairConductProhibited : LegalModel (UnfairConduct → FactStatus) :=
  ⟨{ source := art14p1
     methods := [.literal]
     conclusion := "经营者不得实施第14条第1款列举的八项不正当价格行为。"
     scopeNote := "只核验行为是否落入第14条列举的类型，不评价情节、损害大小或者行政处罚；第（八）项是转致条款，其具体行为另由法律、行政法规规定。"
     externalFacts := ["经营者行为是否属于第14条第1款各项列举的不正当价格行为。"] },
   fun _ => .established⟩

theorem all_eight_items_prohibited (c : UnfairConduct) :
    unfairConductProhibited.expected c = .established := by
  cases c <;> rfl

theorem collusion_is_prohibited :
    unfairConductProhibited.expected .collusion = .established := rfl

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive ItemEightBasis where
  | referencedRuleFound
  | noReferencedRuleFound
  deriving DecidableEq, Repr

@[legal_model] def itemEightReference : LegalModel (ItemEightBasis → FactStatus) :=
  ⟨{ source := art14p1
     methods := [.literal]
     conclusion := "第（八）项只援引法律、行政法规禁止的其他不正当价格行为，认定第（八）项须先找到被援引的禁止规定。"
     scopeNote := "只核验认定第（八）项的转致前提；没有找到被援引规定时不认定适用第（八）项，也不因此认定该行为当然合法。"
     externalFacts := ["是否存在法律、行政法规对该行为设有禁止规定。"] },
   fun b =>
     match b with
     | .referencedRuleFound => .established
     | .noReferencedRuleFound => .undetermined⟩

theorem item_eight_cannot_stand_alone :
    itemEightReference.expected .noReferencedRuleFound = .undetermined := rfl

theorem item_eight_is_open_reference :
    itemEightReference.expected .referencedRuleFound = .established ∧
      itemEightReference.expected .noReferencedRuleFound = .undetermined := by
  decide

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive ClearanceKind where
  | fresh
  | seasonal
  | backlog
  | promotional
  deriving DecidableEq, Repr

@[legal_model] def clearanceSaleScope : LegalModel (ClearanceKind → FactStatus) :=
  ⟨{ source := art14p1
     methods := [.literal]
     conclusion := "第（二）项的法定除外只覆盖依法降价处理鲜活商品、季节性商品、积压商品等商品。"
     scopeNote := "只核验降价是否落入法定除外；正常促销不在三类清仓处理之列，不当然享有除外。"
     externalFacts := ["降价处理的是否为鲜活、季节性或者积压商品，是否属于依法降价处理。"] },
   fun k =>
     match k with
     | .promotional => .negated
     | _ => .established⟩

theorem exception_is_clearance_only :
    clearanceSaleScope.expected .promotional = .negated := rfl

theorem three_clearance_kinds_covered :
    clearanceSaleScope.expected .fresh = .established ∧
      clearanceSaleScope.expected .seasonal = .established ∧
      clearanceSaleScope.expected .backlog = .established := by
  decide

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive BelowCostCase where
  | statutoryClearance
  | nonClearanceQualifying
  | nonClearanceOtherwise
  deriving DecidableEq, Repr

@[legal_model] def belowCostDumping : LegalModel (BelowCostCase → FactStatus) :=
  ⟨{ source := art14p1
     methods := [.literal]
     conclusion := "依法降价处理鲜活、季节性、积压商品等商品不落入第（二）项低价倾销；在法定除外之外，为排挤竞争对手或者独占市场以低于成本价格倾销、扰乱正常生产经营秩序并损害国家利益或者其他经营者合法权益的，落入第（二）项。"
     scopeNote := "只核验是否落入第（二）项的类型；非清仓降价是否具备排挤竞争对手或者独占市场、扰乱秩序和损害权益等要件，留作个案外部事实，不凭低价本身直接认定。"
     externalFacts := ["是否属于依法降价处理鲜活、季节性或者积压商品；是否为了排挤竞争对手或者独占市场低价倾销并造成法定损害。"] },
   fun c =>
     match c with
     | .statutoryClearance => .negated
     | .nonClearanceQualifying => .established
     | .nonClearanceOtherwise => .undetermined⟩

theorem clearance_sale_is_not_dumping :
    belowCostDumping.expected .statutoryClearance = .negated := rfl

theorem non_clearance_below_cost_is_dumping :
    belowCostDumping.expected .nonClearanceQualifying = .established := rfl

theorem below_cost_without_statutory_effects_left_open :
    belowCostDumping.expected .nonClearanceOtherwise = .undetermined := rfl

/-! ## 第18条：政府指导价与政府定价的范围和必要性 -/

@[legal_source] def art18p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 18, "1"⟩
  quotation := "下列商品和服务价格，政府在必要时可以实行政府指导价或者政府定价：（一）与国民经济发展和人民生活关系重大的极少数商品价格；（二）资源稀缺的少数商品价格；（三）自然垄断经营的商品价格；（四）重要的公用事业价格；（五）重要的公益性服务价格。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive PriceCategory where
  | keyGoods
  | scarceGoods
  | naturalMonopoly
  | publicUtility
  | publicWelfareService
  | other
  deriving DecidableEq, Repr

@[legal_model] def governmentPricingScope : LegalModel (PriceCategory → FactStatus) :=
  ⟨{ source := art18p1
     methods := [.literal]
     conclusion := "第18条列举五类可以实行政府指导价或者政府定价的商品和服务，五类之外不在本条范围。"
     scopeNote := "只核验是否属于第18条列举的五类范围；具体适用还要以定价目录和必要性为前提，不在本模型内补全。"
     externalFacts := ["商品或者服务是否属于第18条列举的五类。"] },
   fun c =>
     match c with
     | .other => .negated
     | _ => .established⟩

@[legal_model] def governmentPricingDecision : LegalModel (PriceCategory → Bool → FactStatus) :=
  ⟨{ source := art18p1
     methods := [.literal]
     conclusion := "只有属于第18条列举的五类商品和服务且确有必要时，才可以实行政府指导价或者政府定价；两个条件缺一不可。"
     scopeNote := "把五类范围和必要性作为两个独立条件；不判断个案是否达到必要性，也不替代定价目录。"
     externalFacts := ["是否属于第18条五类商品和服务，是否确有必要。"] },
   fun c necessary =>
     match c, necessary with
     | .other, _ => .negated
     | _, false => .negated
     | _, true => .established⟩

theorem listed_and_necessary_enables_government_price :
    governmentPricingDecision.expected .publicUtility true = .established := rfl

theorem necessity_is_separate_condition :
    governmentPricingDecision.expected .publicUtility false = .negated := rfl

theorem outside_five_categories_never_government_priced :
    governmentPricingDecision.expected .other true = .negated := rfl

theorem government_pricing_is_narrow :
    governmentPricingScope.expected .other = .negated := rfl

theorem government_pricing_requires_listed_and_necessary
    (c : PriceCategory) (necessary : Bool) :
    governmentPricingDecision.expected c necessary = .established ↔
      c ≠ .other ∧ necessary = true := by
  cases c <;> cases necessary <;> decide

/-! ## 第23条：政府定价的听证 -/

@[legal_source] def art23p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 23, "1"⟩
  quotation := "制定关系群众切身利益的公用事业价格、公益性服务价格、自然垄断经营的商品价格等政府指导价、政府定价，应当建立听证会制度，由政府价格主管部门主持，征求消费者、经营者和有关方面的意见，论证其必要性、可行性。"

@[legal_model] def hearingRequired : LegalModel (PriceCategory → FactStatus) :=
  ⟨{ source := art23p1
     methods := [.literal]
     conclusion := "制定公用事业价格、公益性服务价格、自然垄断经营的商品价格等政府指导价、政府定价，应当建立听证会制度。"
     scopeNote := "只把条文明文列举的三类记为确定需要听证；条文中「等」字是否覆盖五类中的其他项留作未定，不将开放列举解释为封闭清单。"
     externalFacts := ["拟制定的政府价格是否属于公用事业价格、公益性服务价格或者自然垄断经营的商品价格；其他类别是否落入「等」字由有权机关认定。"] },
   fun c =>
     match c with
     | .publicUtility => .established
     | .publicWelfareService => .established
     | .naturalMonopoly => .established
     | .keyGoods => .undetermined
     | .scarceGoods => .undetermined
     | .other => .negated⟩

theorem utility_price_needs_hearing :
    hearingRequired.expected .publicUtility = .established := rfl

theorem welfare_service_price_needs_hearing :
    hearingRequired.expected .publicWelfareService = .established := rfl

theorem natural_monopoly_price_needs_hearing :
    hearingRequired.expected .naturalMonopoly = .established := rfl

theorem hearing_scope_inside_government_scope (c : PriceCategory) :
    hearingRequired.expected c = .established →
      governmentPricingScope.expected c = .established := by
  cases c <;> decide

theorem scarce_goods_priced_hearing_question_open :
    governmentPricingDecision.expected .scarceGoods true = .established ∧
      hearingRequired.expected .scarceGoods = .undetermined := by
  decide

theorem market_price_needs_no_hearing :
    hearingRequired.expected .other = .negated := rfl

/-! ## 第30条与第31条：两级价格干预 -/

@[legal_source] def art30p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 30, "1"⟩
  quotation := "当重要商品和服务价格显著上涨或者有可能显著上涨，国务院和省、自治区、直辖市人民政府可以对部分价格采取限定差价率或者利润率、规定限价、实行提价申报制度和调价备案制度等干预措施。"

@[legal_source] def art30p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 30, "2"⟩
  quotation := "省、自治区、直辖市人民政府采取前款规定的干预措施，应当报国务院备案。"

@[legal_source] def art31p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 31, "1"⟩
  quotation := "当市场价格总水平出现剧烈波动等异常状态时，国务院可以在全国范围内或者部分区域内采取临时集中定价权限、部分或者全面冻结价格的紧急措施。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive Authority where
  | stateCouncil
  | province
  | other
  deriving DecidableEq, Repr

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive InterventionMeasure where
  | marginCap
  | priceCeiling
  | priceRiseFiling
  | priceAdjustmentRecord
  deriving DecidableEq, Repr

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive EmergencyMeasure where
  | centralizePricing
  | freezePrices
  deriving DecidableEq, Repr

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive ToolboxLayer where
  | interventionLayer
  | emergencyLayer
  deriving DecidableEq, Repr

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive FreezeExtent where
  | partFreeze
  | fullFreeze
  deriving DecidableEq, Repr

@[legal_model] def interventionTrigger : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art30p1
     methods := [.literal]
     conclusion := "重要商品和服务价格显著上涨或者有可能显著上涨，是采取第30条干预措施的触发条件。"
     scopeNote := "只核验显著上涨与可能显著上涨两者满足其一即可触发；不判断涨幅是否达到显著程度，也不判断具体措施是否必要。"
     externalFacts := ["重要商品和服务价格是否已经显著上涨，是否有可能显著上涨。"] },
   fun rising mayRise => if rising || mayRise then .established else .negated⟩

theorem already_rising_triggers_intervention :
    interventionTrigger.expected true false = .established := rfl

theorem expected_rise_triggers_intervention :
    interventionTrigger.expected false true = .established := rfl

theorem no_rise_no_intervention :
    interventionTrigger.expected false false = .negated := rfl

theorem intervention_trigger_iff (rising mayRise : Bool) :
    interventionTrigger.expected rising mayRise = .established ↔
      rising = true ∨ mayRise = true := by
  cases rising <;> cases mayRise <;> decide

@[legal_model] def mayIntervene : LegalModel (Authority → FactStatus) :=
  ⟨{ source := art30p1
     methods := [.literal]
     conclusion := "国务院和省、自治区、直辖市人民政府可以对部分价格采取第30条的干预措施，其他层级不在其列。"
     scopeNote := "只核验第30条的主体范围；省级采取干预措施须依第30条第2款报备案，备案是事后程序，不是行使干预权的事前批准。"
     externalFacts := ["采取干预措施的主体是国务院、省级人民政府还是其他层级。"] },
   fun a =>
     match a with
     | .stateCouncil => .established
     | .province => .established
     | .other => .negated⟩

@[legal_model] def mustReportToStateCouncil : LegalModel (Authority → FactStatus) :=
  ⟨{ source := art30p2
     methods := [.literal]
     conclusion := "省、自治区、直辖市人民政府采取第30条干预措施，应当报国务院备案。"
     scopeNote := "只核验省级政府的备案义务；备案在第30条中是事后程序，并非省级采取干预措施的前置批准条件。"
     externalFacts := ["采取第30条干预措施的主体是否为省级人民政府。"] },
   fun a =>
     match a with
     | .province => .established
     | _ => .negated⟩

@[legal_model] def mayFreezePrices : LegalModel (Authority → FactStatus) :=
  ⟨{ source := art31p1
     methods := [.literal]
     conclusion := "第31条紧急措施的主体只有国务院，省级人民政府无权采取冻结价格等紧急措施。"
     scopeNote := "只核验第31条紧急措施的主体层级；省级可以采取第30条干预措施，但不能混用第31条手段。"
     externalFacts := ["采取紧急措施的主体是否为国务院。"] },
   fun a =>
     match a with
     | .stateCouncil => .established
     | .province => .negated
     | .other => .negated⟩

theorem province_may_intervene :
    mayIntervene.expected .province = .established := rfl

theorem city_level_may_not_intervene :
    mayIntervene.expected .other = .negated := rfl

theorem filing_is_not_approval :
    mayIntervene.expected .province = .established ∧
      mustReportToStateCouncil.expected .province = .established := by
  decide

theorem only_province_must_file :
    mustReportToStateCouncil.expected .province = .established ∧
      mustReportToStateCouncil.expected .stateCouncil = .negated := by
  decide

theorem only_state_council_may_freeze :
    mayFreezePrices.expected .stateCouncil = .established := rfl

theorem province_may_not_freeze :
    mayFreezePrices.expected .province = .negated := rfl

theorem cap_and_freeze_have_different_authorities :
    mayIntervene.expected .province = .established ∧
      mayFreezePrices.expected .province = .negated := by
  decide

@[legal_model] def emergencyTrigger : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art31p1
     methods := [.literal]
     conclusion := "市场价格总水平出现剧烈波动等异常状态，是国务院采取第31条紧急措施的触发条件。"
     scopeNote := "只核验第31条针对价格总水平的异常波动；单个或者部分商品价格上涨本身不等于本条紧急状态。"
     externalFacts := ["市场价格总水平是否出现剧烈波动等异常状态。"] },
   fun volatile => if volatile then .established else .negated⟩

theorem general_level_volatility_triggers_emergency :
    emergencyTrigger.expected true = .established := rfl

theorem single_goods_surge_is_not_emergency :
    emergencyTrigger.expected false = .negated := rfl

@[legal_model] def interventionMeasureIncluded : LegalModel (InterventionMeasure → FactStatus) :=
  ⟨{ source := art30p1
     methods := [.literal]
     conclusion := "第30条列举限定差价率或者利润率、规定限价、提价申报制度和调价备案制度等干预措施。"
     scopeNote := "只核验四项明文列举的干预措施；条文使用「等干预措施」，不把四项当作封闭清单。"
     externalFacts := ["拟采取的干预措施是否属于第30条列举的四项之一。"] },
   fun _ => .established⟩

@[legal_model] def emergencyMeasureIncluded : LegalModel (EmergencyMeasure → FactStatus) :=
  ⟨{ source := art31p1
     methods := [.literal]
     conclusion := "第31条列举临时集中定价权限、部分或者全面冻结价格两项紧急措施。"
     scopeNote := "只核验两项明文列举的紧急措施；条文没有「等」字，按封闭列举处理，不补充其他紧急手段。"
     externalFacts := ["拟采取的紧急措施是否属于第31条列举的两项之一。"] },
   fun _ => .established⟩

@[legal_model] def toolboxHasCatchAll : LegalModel (ToolboxLayer → FactStatus) :=
  ⟨{ source := art30p1
     methods := [.literal]
     conclusion := "第30条干预措施列举末尾有「等干预措施」，留有开放端；第31条紧急措施列举没有「等」字，为封闭列举。"
     scopeNote := "只记录两处列举的文义开放程度不同；开放端具体涵盖哪些措施，以及个案能否类推适用，留作外部法律判断。"
     supporting := [⟨art31p1, .relatedProvision, "第31条紧急措施列举没有「等」字，与第30条对照"⟩]
     externalFacts := ["拟采取的干预或者紧急措施是否落在相应条文列举范围内。"] },
   fun layer =>
     match layer with
     | .interventionLayer => .established
     | .emergencyLayer => .negated⟩

theorem intervention_open_emergency_closed :
    toolboxHasCatchAll.expected .interventionLayer = .established ∧
      toolboxHasCatchAll.expected .emergencyLayer = .negated := by
  decide

@[legal_model] def freezeExtentCovered : LegalModel (FreezeExtent → FactStatus) :=
  ⟨{ source := art31p1
     methods := [.literal]
     conclusion := "第31条冻结价格包括部分冻结和全面冻结两种幅度，国务院可以在全国范围或者部分区域采取。"
     scopeNote := "只核验部分冻结与全面冻结都在第31条字面范围；地域范围与措施幅度的裁量留作外部事实。"
     externalFacts := ["拟冻结价格是部分冻结还是全面冻结。"] },
   fun _ => .established⟩

theorem freeze_covers_partial_and_full :
    freezeExtentCovered.expected .partFreeze = .established ∧
      freezeExtentCovered.expected .fullFreeze = .established := by
  decide

/-! ## 第39条与第40条：处罚工具箱 -/

@[legal_source] def art39p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 39, "1"⟩
  quotation := "经营者不执行政府指导价、政府定价以及法定的价格干预措施、紧急措施的，责令改正，没收违法所得，可以并处违法所得五倍以下的罚款；没有违法所得的，可以处以罚款；情节严重的，责令停业整顿。"

@[legal_source] def art40p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 40, "1"⟩
  quotation := "经营者有本法第十四条所列行为之一的，责令改正，没收违法所得，可以并处违法所得五倍以下的罚款；没有违法所得的，予以警告，可以并处罚款；情节严重的，责令停业整顿，或者由工商行政管理机关吊销营业执照。有关法律对本法第十四条所列行为的处罚及处罚机关另有规定的，可以依照有关法律的规定执行。"

@[legal_source] def art40p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 40, "2"⟩
  quotation := "有本法第十四条第（一）项、第（二）项所列行为，属于是全国性的，由国务院价格主管部门认定；属于是省及省以下区域性的，由省、自治区、直辖市人民政府价格主管部门认定。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive SanctionMeasure where
  | correct
  | confiscate
  | fine
  | warning
  | suspendBusiness
  | revokeLicense
  deriving DecidableEq, Repr

@[legal_model] def article39SanctionMeasures : LegalModel (SanctionMeasure → FactStatus) :=
  ⟨{ source := art39p1
     methods := [.literal]
     conclusion := "第39条对不执行政府指导价、政府定价以及法定干预措施、紧急措施的经营者，规定的处罚工具箱为责令改正、没收违法所得、罚款和责令停业整顿，不含警告，不含吊销营业执照。"
     scopeNote := "只核验第39条是否授权该项处罚，不判断个案是否并处、是否情节严重；罚款可并处，没有违法所得时可以处以罚款。"
     externalFacts := ["个案是否属于第39条情形以及情节是否严重。"] },
   fun m =>
     match m with
     | .correct => .established
     | .confiscate => .established
     | .fine => .established
     | .suspendBusiness => .established
     | .warning => .negated
     | .revokeLicense => .negated⟩

@[legal_model] def article40SanctionMeasures : LegalModel (SanctionMeasure → FactStatus) :=
  ⟨{ source := art40p1
     methods := [.literal]
     conclusion := "第40条对实施第14条所列行为的经营者，规定的处罚工具箱为责令改正、没收违法所得、罚款、警告、责令停业整顿，以及由工商行政管理机关吊销营业执照。"
     scopeNote := "只核验第40条是否授权该项处罚；吊销营业执照在条文中由工商行政管理机关作出，是否吊销由情节严重程度决定。"
     externalFacts := ["个案是否属于第40条情形、情节是否严重以及处罚机关是否为工商行政管理机关。"] },
   fun _ => .established⟩

theorem article39_cannot_revoke :
    article39SanctionMeasures.expected .revokeLicense = .negated := rfl

theorem article40_can_revoke :
    article40SanctionMeasures.expected .revokeLicense = .established := rfl

theorem article40_has_warning_article39_not :
    article40SanctionMeasures.expected .warning = .established ∧
      article39SanctionMeasures.expected .warning = .negated := by
  decide

theorem article39_toolbox_has_no_warning_or_revocation :
    article39SanctionMeasures.expected .warning = .negated ∧
      article39SanctionMeasures.expected .revokeLicense = .negated := by
  decide

@[legal_model] def fineCap : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := art40p1
     methods := [.literal]
     conclusion := "有违法所得的，罚款以违法所得五倍为上限，「五倍以下」包含五倍本数；没有违法所得时不存在五倍基数，改按定额罚款以及相关条文规定的警告规则处理。"
     scopeNote := "只核验有违法所得时罚款数额是否在五倍上限之内；没有违法所得时倍数规则不适用，模型留为未定，不把零基数代入乘法。"
     externalFacts := ["违法所得数额与拟处罚款数额；是否存在违法所得。"] },
   fun illegalGain fine =>
     match illegalGain with
     | 0 => .undetermined
     | n + 1 => if fine ≤ 5 * (n + 1) then .established else .negated⟩

/-- 任意正违法所得基数与任意拟罚额下，罚款合法当且仅当不超过违法所得五倍，否则确定否定。 -/
theorem fine_cap_positive_exact (n fine : Nat) (hn : 0 < n) :
    fineCap.expected n fine = if fine ≤ 5 * n then .established else .negated := by
  cases n with
  | zero => omega
  | succ k => rfl

/-- 任意拟罚额下，违法所得为零时倍数规则均保持未定，不把零基数代入乘法。 -/
theorem fine_cap_zero_undetermined (fine : Nat) :
    fineCap.expected 0 fine = .undetermined := rfl

theorem fine_at_five_times_allowed :
    fineCap.expected 1000 5000 = .established := by decide

theorem fine_above_five_times_rejected :
    fineCap.expected 1000 5001 = .negated := by decide

/-- 其他正数基数同样按五倍上限判断：违法所得二元时罚款十一元被拒。 -/
theorem fine_cap_other_base_rejected :
    fineCap.expected 2 11 = .negated := by decide

theorem no_gain_no_multiplier :
    fineCap.expected 0 1 = .undetermined := rfl

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive OtherLawCase where
  | otherLawRegulates
  | noOtherLawRegulation
  deriving DecidableEq, Repr

@[legal_model] def article40OtherLawDeferral : LegalModel (OtherLawCase → FactStatus) :=
  ⟨{ source := art40p1
     methods := [.literal]
     conclusion := "有关法律对第14条所列行为的处罚及处罚机关另有规定的，可以依照有关法律的规定执行；第39条没有对应让位条款。"
     scopeNote := "只核验第40条第1款后半段的处罚竞合让位条件是否具备；具体依照哪部法律执行以及处罚机关如何确定留作外部事实。"
     externalFacts := ["有关法律是否对第14条所列行为的处罚及处罚机关另有规定。"] },
   fun c =>
     match c with
     | .otherLawRegulates => .established
     | .noOtherLawRegulation => .negated⟩

theorem article40_may_defer :
    article40OtherLawDeferral.expected .otherLawRegulates = .established := rfl

@[legal_model] def article40ScopeFindingApplies : LegalModel (UnfairConduct → FactStatus) :=
  ⟨{ source := art40p2
     methods := [.literal]
     conclusion := "第40条第2款关于全国性或者省及省以下区域性由国务院价格主管部门或者省级价格主管部门认定的分工，只适用于第14条第（一）项和第（二）项所列行为。"
     scopeNote := "只核验哪些行为适用第40条第2款的认定分工；全国性与区域性如何判断以及具体认定结论留作外部事实。"
     externalFacts := ["行为是否属于第14条第（一）项或者第（二）项，是否属于全国性或者省及省以下区域性。"] },
   fun c =>
     match c with
     | .collusion => .established
     | .belowCost => .established
     | _ => .negated⟩

theorem collusion_needs_national_finding :
    article40ScopeFindingApplies.expected .collusion = .established := rfl

theorem below_cost_also_needs_scope_finding :
    article40ScopeFindingApplies.expected .belowCost = .established := rfl

theorem only_first_two_items_have_scope_finding :
    article40ScopeFindingApplies.expected .priceHikeRumor = .negated := rfl

/-! ## 第41条：退还多付价款与赔偿损失 -/

@[legal_source] def art41p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_030", "1998-05-01", 41, "1"⟩
  quotation := "经营者因价格违法行为致使消费者或者其他经营者多付价款的，应当退还多付部分；造成损害的，应当依法承担赔偿责任。"

@[legal_model] def refundOvercharge : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art41p1
     methods := [.literal]
     conclusion := "经营者因价格违法行为致使消费者或者其他经营者多付价款的，应当退还多付部分。"
     scopeNote := "只核验退还多付价款义务是否发生；退还义务独立于行政处罚，没收违法所得或者罚款不消灭该义务。"
     externalFacts := ["是否存在价格违法行为，是否因此致使消费者或者其他经营者多付价款。"] },
   fun causedOvercharge => if causedOvercharge then .established else .negated⟩

@[legal_model] def compensateDamage : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art41p1
     methods := [.literal]
     conclusion := "价格违法行为造成损害的，经营者应当依法承担赔偿责任。"
     scopeNote := "只核验损害赔偿责任是否发生；赔偿范围与数额依法另行确定，且与退还多付部分并行不相互吸收。"
     externalFacts := ["价格违法行为是否造成损害以及损害范围。"] },
   fun causedDamage => if causedDamage then .established else .negated⟩

/-- 任意事实输入下，退还多付价款义务随自身布尔事实变化。 -/
theorem refund_overcharge_exact (causedOvercharge : Bool) :
    refundOvercharge.expected causedOvercharge =
      if causedOvercharge then .established else .negated := rfl

/-- 任意事实输入下，赔偿损失义务随自身布尔事实变化。 -/
theorem compensate_damage_exact (causedDamage : Bool) :
    compensateDamage.expected causedDamage =
      if causedDamage then .established else .negated := rfl

theorem refund_overcharge_follows_fact :
    refundOvercharge.expected true = .established ∧
      refundOvercharge.expected false = .negated := by
  decide

theorem compensate_damage_follows_fact :
    compensateDamage.expected true = .established ∧
      compensateDamage.expected false = .negated := by
  decide

/-- 仅多付价款、仅损害、两者均无、两者并存四种组合分别核验退款与赔偿各自独立成立。 -/
theorem refund_and_compensation_four_cases :
    (refundOvercharge.expected true = .established ∧
      compensateDamage.expected false = .negated) ∧
    (refundOvercharge.expected false = .negated ∧
      compensateDamage.expected true = .established) ∧
    (refundOvercharge.expected false = .negated ∧
      compensateDamage.expected false = .negated) ∧
    (refundOvercharge.expected true = .established ∧
      compensateDamage.expected true = .established) := by
  decide

theorem refund_survives_confiscation :
    refundOvercharge.expected true = .established ∧
      article39SanctionMeasures.expected .confiscate = .established := by
  decide

theorem overcharge_and_damage_are_additive :
    refundOvercharge.expected true = .established ∧
      compensateDamage.expected true = .established := by
  decide

theorem penalty_does_not_replace_refund :
    refundOvercharge.expected true = .established ∧
      article39SanctionMeasures.expected .fine = .established ∧
      article40SanctionMeasures.expected .fine = .established := by
  decide

end CnLaw.Semantics.PriceConduct