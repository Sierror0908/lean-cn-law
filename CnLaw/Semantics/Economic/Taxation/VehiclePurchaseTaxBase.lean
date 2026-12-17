import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国车辆购置税法》第2、6、7条：计税价格确定与无同类售价/无凭证情形

2018年12月29日通过，2019年7月1日起施行（现行文本，施行日定位）。
官方来源：国家法律法规数据库 https://flk.npc.gov.cn/（核对日期 2026-12-15）。

依次核验：
- 第2条：购置包括购买、进口、自产、受赠、获奖或者其他方式取得并自用
  应税车辆的行为；
- 第6条：以“应税车辆的计税价格，按照下列规定确定”为引导句，按（一）至
  （四）项分别规定购买、进口、自产、受赠获奖其他方式取得自用应税车辆的
  计税价格，均排除增值税税款；
- 第7条：申报计税价格明显偏低又无正当理由时，由税务机关依照
  《中华人民共和国税收征收管理法》核定应纳税额，以及第17条征收管理转致。

建模边界：
- 价格均以人民币分为精确单位；增值税排除、汇率折算及“明显偏低”
  均保留为外部核定，不自行设置低价比例阈值。
- 第6条第3项自产自用无同类应税车辆销售价格、第4项受赠获奖或其他方式
  无相关凭证载明价格时，第6条不产生计税价格；第7条只以明显偏低且无
  正当理由为触发条件。两项候选解释（仅本法第6、7条文义承接 / 由税收
  征收管理法一般核定权兜底）均标 `unverified`，不进入现行规则集，不擅自
  认定立法瑕疵、解释空白或有意留白。
-/

namespace CnLaw.Semantics.VehiclePurchaseTaxBase
open CnLaw CnLaw.Organization

@[legal_source] def art2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_054", "2019-07-01", 2, "1"⟩
  quotation := "本法所称购置，是指以购买、进口、自产、受赠、获奖或者其他方式取得并自用应税车辆的行为。"

@[legal_source] def art6 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_054", "2019-07-01", 6, "1"⟩
  quotation := "应税车辆的计税价格，按照下列规定确定： （一）纳税人购买自用应税车辆的计税价格，为纳税人实际支付给销售者的全部价款，不包括增值税税款； （二）纳税人进口自用应税车辆的计税价格，为关税完税价格加上关税和消费税； （三）纳税人自产自用应税车辆的计税价格，按照纳税人生产的同类应税车辆的销售价格确定，不包括增值税税款； （四）纳税人以受赠、获奖或者其他方式取得自用应税车辆的计税价格，按照购置应税车辆时相关凭证载明的价格确定，不包括增值税税款。"

@[legal_source] def art7 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_054", "2019-07-01", 7, "1"⟩
  quotation := "纳税人申报的应税车辆计税价格明显偏低，又无正当理由的，由税务机关依照《中华人民共和国税收征收管理法》的规定核定其应纳税额。"

@[legal_source] def art17 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_054", "2019-07-01", 17, "1"⟩
  quotation := "车辆购置税的征收管理，依照本法和《中华人民共和国税收征收管理法》的规定执行。"

/-- 第2条列举的购置方式。类型仅表示取得方式，不表示个案是否已自用。 -/
@[legal_model, legal_non_action] inductive AcquisitionMode where
  | purchase
  | imported
  | selfProduced
  | gift
  | award
  | other
  deriving DecidableEq, Repr

@[legal_model] def acquisitionModes : LegalModel (List AcquisitionMode) :=
  LegalModel.mk
    { source := art2
      methods := [.literal]
      conclusion := "本法购置包括购买、进口、自产、受赠、获奖或者其他方式取得并自用应税车辆。"
      scopeNote := "仅列举取得方式；不判断车辆是否属于应税车辆、是否已自用或由谁取得。"
      externalFacts := ["取得方式及是否取得并自用应税车辆。"] }
    [.purchase, .imported, .selfProduced, .gift, .award, .other]

@[legal_model] def acquisitionModeMapping : LegalModel.EnumerationMapping acquisitionModes where
  entries := [("购买", [.purchase]), ("进口", [.imported]), ("自产", [.selfProduced]),
    ("受赠", [.gift]), ("获奖", [.award]), ("其他方式", [.other])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 防误报；不作为缺陷入库；待法学复核。
第2条列举的六种取得方式覆盖全部类型构造子。 -/
theorem acquisitionModes_cover (m : AcquisitionMode) :
    m ∈ acquisitionModes.expected := by
  cases m <;> decide

/-- 第6条四类计税价格所需事实。价格均为人民币分且按法条口径已排除或计入
相应税种；sameKindSalePriceFen none 表示没有同类应税车辆销售价格，
voucherPriceFen none 表示没有相关凭证载明价格。 -/
@[legal_model] structure BaseInputs where
  mode : AcquisitionMode
  actualPaidFen : Nat
  customsDutyPaidFen : Nat
  tariffFen : Nat
  consumptionTaxFen : Nat
  sameKindSalePriceFen : Option Nat
  voucherPriceFen : Option Nat
  obviouslyLow : FactStatus
  justifiedReason : FactStatus

/-- 第6条计税价格：none 表示本条规则不能确定价格，不编码为零元。 -/
@[legal_model] def taxBase6 (i : BaseInputs) : Option Nat :=
  match i.mode with
  | .purchase => some i.actualPaidFen
  | .imported => some (i.customsDutyPaidFen + i.tariffFen + i.consumptionTaxFen)
  | .selfProduced => i.sameKindSalePriceFen
  | .gift => i.voucherPriceFen
  | .award => i.voucherPriceFen
  | .other => i.voucherPriceFen

@[legal_model] def art6Model : LegalModel (BaseInputs → Option Nat) :=
  LegalModel.mk
    { source := art6
      methods := [.literal, .systematic]
      conclusion := "第6条以引导句列明（一）至（四）项：购买按实付全部价款，进口按完税价格加关税消费税，自产按同类售价，受赠获奖其他按凭证价格。"
      scopeNote := "仅按第6条明列规则确定价格；同类售价或凭证价格缺失时本条不产生价格，不自行补设评估公式。"
      assumptions := ["金额均以人民币分计；购买与自产口径不含增值税，进口公式按法条列项相加。"]
      externalFacts := ["实际支付价款、关税完税价格、关税、消费税、同类售价、凭证价格及购置方式。"] }
    taxBase6

/-- 防误报；不作为缺陷入库；待法学复核。
第6条（一）至（四）项分别对应四类取得方式；受赠、获奖与其他方式共享第（四）项凭证价格规则。 -/
theorem taxBase6_cases (i : BaseInputs) :
    (i.mode = .purchase → taxBase6 i = some i.actualPaidFen) ∧
    (i.mode = .imported →
      taxBase6 i = some (i.customsDutyPaidFen + i.tariffFen + i.consumptionTaxFen)) ∧
    (i.mode = .selfProduced → taxBase6 i = i.sameKindSalePriceFen) ∧
    ((i.mode = .gift ∨ i.mode = .award ∨ i.mode = .other) →
      taxBase6 i = i.voucherPriceFen) := by
  cases h : i.mode <;> simp [taxBase6, h]

/-- 防误报；不作为缺陷入库；待法学复核。
自产自用缺同类售价、受赠获奖或其他方式缺凭证价格时，第6条明确不产生
计税价格。 -/
theorem missing_base_cases (i : BaseInputs) :
    (i.mode = .selfProduced ∧ i.sameKindSalePriceFen = none → taxBase6 i = none) ∧
    ((i.mode = .gift ∨ i.mode = .award ∨ i.mode = .other) ∧
      i.voucherPriceFen = none → taxBase6 i = none) := by
  cases h : i.mode <;> simp [taxBase6, h]

/-- 第7条低价调整触发：申报价格明显偏低且无正当理由。 -/
@[legal_model] def art7Trigger (obviouslyLow justifiedReason : FactStatus) : FactStatus :=
  obviouslyLow.and justifiedReason.not

@[legal_model] def art7Model : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.mk
    { source := art7
      methods := [.literal]
      conclusion := "只有申报计税价格明显偏低且无正当理由时，才触发税务机关依税收征收管理法核定应纳税额。"
      scopeNote := "“明显偏低”与“正当理由”保留为外部核定；不自行设定比例阈值，也不将无价格等同于明显偏低。"
      externalFacts := ["申报价格是否明显偏低、是否存在正当理由及税务机关核定结果。"] }
    art7Trigger

/-- 防误报；不作为缺陷入库；待法学复核。
第7条触发须申报价格明显偏低且无正当理由；有正当理由即不触发。 -/
theorem art7_iff (low just : FactStatus) :
    art7Trigger low just = .established ↔
      low = .established ∧ just = .negated := by
  cases low <;> cases just <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。
第6条无计税价格与第7条不触发可同时成立，低价调整规则本身不补足该价格。 -/
theorem missing_base_no_trigger (i : BaseInputs)
    (hmode : i.mode = .selfProduced) (hnone : i.sameKindSalePriceFen = none)
    (hjust : i.justifiedReason = .established) :
    taxBase6 i = none ∧ art7Trigger i.obviouslyLow i.justifiedReason = .negated := by
  constructor
  · simp [taxBase6, hmode, hnone]
  · cases i.obviouslyLow <;>
      simp [art7Trigger, hjust, FactStatus.not, FactStatus.and]

/-- 候选解释比较用事实，不进入现行规则集。 -/
@[legal_auxiliary "仅用于并列解释候选的合成比较，不进入现行规则集"]
structure AssessmentCase where
  missingArticle6Base : Bool
  declaredPriceObviouslyLow : Bool
  noJustifiedReason : Bool
  generalAssessmentAuthority : Bool
  deriving DecidableEq, Repr

@[legal_auxiliary "候选比较谓词：仅依本法第6、7条文义能否确定计税价格"]
def statutoryResolution (c : AssessmentCase) : Bool :=
  !c.missingArticle6Base || (c.declaredPriceObviouslyLow && c.noJustifiedReason)

@[legal_auxiliary "候选比较谓词：假设税收征收管理法一般核定权填补缺失价格"]
def generalLawResolution (c : AssessmentCase) : Bool :=
  !c.missingArticle6Base || c.generalAssessmentAuthority

@[legal_auxiliary "合成比较用例：自产无同类售价且申报价格并非明显偏低，但外部有一般核定权"]
def missingSelfProduceCase : AssessmentCase :=
  ⟨true, false, true, true⟩

@[legal_auxiliary "候选解释合成作用域，不进入现行规则集"]
def missingPriceDomain (c : AssessmentCase) : Prop :=
  c.missingArticle6Base = true ∧ c.declaredPriceObviouslyLow = false

@[legal_model] def literalArticlesOnlyCandidate : Interpretation.Candidate AssessmentCase where
  id := "vehicle-tax-base-articles6-7-literal"
  provisionId := "cn_05_054:2019-07-01:6.3"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国车辆购置税法》第6、7条"
             scopeNote := "仅按第6条价格公式与第7条低价调整触发判断本法是否确定价格；待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => statutoryResolution c = true

@[legal_model] def generalAssessmentCandidate : Interpretation.Candidate AssessmentCase where
  id := "vehicle-tax-base-general-assessment-fills"
  provisionId := "cn_05_054:2019-07-01:7.1"
  methods := [.systematic, .purposive]
  basis := { kind := .counterfactualOrDraft
             sourceTitle := "第7条、第17条与税收征收管理法一般核定权衔接假设"
             scopeNote := "假设一般核定权可在无第6条价格时兜底，并非本任务文本已核验的现行结论；待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => generalLawResolution c = true

@[legal_model] def assessmentInterpretations (_ : AssessmentCase) :
    List (Interpretation.Candidate AssessmentCase) :=
  [literalArticlesOnlyCandidate, generalAssessmentCandidate]

@[legal_model] def assessmentInterpretationModel :
    LegalModel (AssessmentCase → List (Interpretation.Candidate AssessmentCase)) :=
  LegalModel.mk
    { source := art6
      methods := [.literal, .systematic]
      supporting := [⟨art7, .relatedProvision, "第7条以申报价格明显偏低且无正当理由为触发，不以无计税价格为触发。"⟩,
        ⟨art17, .relatedProvision, "第17条将征收管理转致税收征收管理法；一般核定权内容未在本任务文本提供。"⟩]
      conclusion := "无同类售价或无凭证价格时，本法第6、7条是否已有兜底或需由税收征收管理法一般核定权填补，存在两项并列候选解释，均待法学复核。"
      scopeNote := "两项候选均为未核验解释，均不进入现行规则集；本模型不选择任一作为现行结论，不认定规范空白或缺陷。"
      externalFacts := ["是否存在同类应税车辆销售价格、相关凭证价格以及税收征收管理法一般核定权的适用事实。"] }
    assessmentInterpretations

/-- 防误报；不作为缺陷入库；待法学复核。
在自产无同类售价且申报价格非明显偏低的合成情形上，仅依本法文义与一般核定
权兜底两项候选解释结论相反；全部候选未核验，不进入现行规则集。 -/
theorem missingBaseCandidates_disagree_and_pending :
    assessmentInterpretationModel.expected missingSelfProduceCase =
      [literalArticlesOnlyCandidate, generalAssessmentCandidate] ∧
    Interpretation.DisagreeOn missingPriceDomain
      literalArticlesOnlyCandidate.holds generalAssessmentCandidate.holds ∧
    literalArticlesOnlyCandidate.isCurrent = false ∧
    generalAssessmentCandidate.isCurrent = false := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  refine ⟨missingSelfProduceCase, by simp [missingPriceDomain, missingSelfProduceCase],
    Or.inr ⟨?_, ?_⟩⟩
  · change generalLawResolution missingSelfProduceCase = true
    decide
  · intro h
    change statutoryResolution missingSelfProduceCase = true at h
    exact absurd h (by decide)

end CnLaw.Semantics.VehiclePurchaseTaxBase
