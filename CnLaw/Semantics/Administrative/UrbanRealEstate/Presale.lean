import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国城市房地产管理法》商品房预售条件与违法预售责任

2019-08-26 第三次修正，修改决定自 2020-01-01 施行。先查第45条第1款四项，
再分开核对第2、3款的履行与第68条的行政处理。金额均为人民币分。
正文 https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/zfjcs/art/2023/art_4f2801aad61c4e44b2d65ac46811b29f.html
修改决定 https://fgs.moa.gov.cn/flfg/201908/t20190828_6323306.htm
-/

namespace CnLaw.Semantics.Administrative.UrbanRealEstate.Presale
open CnLaw CnLaw.Organization

@[legal_source] def conditionsText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2019-08-26", 45, "1"⟩
  quotation := "商品房预售，应当符合下列条件：\n（一）已交付全部土地使用权出让金，取得土地使用权证书；\n（二）持有建设工程规划许可证；\n（三）按提供预售的商品房计算，投入开发建设的资金达到工程建设总投资的百分之二十五以上，并已经确定施工进度和竣工交付日期；\n（四）向县级以上人民政府房产管理部门办理预售登记，取得商品房预售许可证明。"

/-- 第三项。两数须按同一预售范围核定。分母为零时比例无定义。 -/
@[legal_model] def investment : Option (Nat × Nat) → FactStatus
  | none | some (_, 0) => .undetermined
  | some (paid, n + 1) => if n + 1 ≤ 4 * paid then .established else .negated

@[legal_model] structure Facts where
  premiumPaidInFull : FactStatus
  landUseCertificate : FactStatus
  planningPermit : FactStatus
  investedAndTotalFen : Option (Nat × Nat)
  progressFixed : FactStatus
  completionDeliveryDateFixed : FactStatus
  registeredWithHousingAuthority : FactStatus
  presalePermit : FactStatus

/-- 四项条件展开为八项分别核实的事实。 -/
@[legal_model, legal_non_action] inductive Requirement where
  | premium | certificate | planning | funds | progress | delivery | registration | permit
  deriving DecidableEq

@[legal_model] def requirements : LegalModel (List Requirement) := LegalModel.mk
  { source := conditionsText
    methods := [.literal]
    conclusion := "四项累积。第三项含恰好四分之一，施工进度和竣工交付日期均须确定。第四项分别查向县级以上人民政府房产管理部门登记和取得许可证明。"
    scopeNote := "限本款商品房预售条件，不推定已实施预售、许可申请必获批准或合同效力。"
    assumptions := ["同口径非负整数分交叉相乘。金额缺证或总额为零时比例未定，其他已否定条件仍排除符合。"]
    externalFacts := ["出让金交付、各证照、登记机关及手续、施工进度与竣工交付日期的确定情况、按提供预售的商品房核定的投入和工程建设总投资。"] }
  [.premium, .certificate, .planning, .funds, .progress, .delivery, .registration, .permit]

@[legal_model] def requirementMapping : LegalModel.EnumerationMapping requirements where
  entries := [("已交付全部土地使用权出让金", [.premium]), ("取得土地使用权证书", [.certificate]),
    ("持有建设工程规划许可证", [.planning]),
    ("投入开发建设的资金达到工程建设总投资的百分之二十五以上", [.funds]),
    ("已经确定施工进度和竣工交付日期", [.progress, .delivery]),
    ("办理预售登记", [.registration]), ("取得商品房预售许可证明", [.permit])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def checkRequirement (f : Facts) : Requirement → FactStatus
  | .premium => f.premiumPaidInFull
  | .certificate => f.landUseCertificate
  | .planning => f.planningPermit
  | .funds => investment f.investedAndTotalFen
  | .progress => f.progressFixed
  | .delivery => f.completionDeliveryDateFixed
  | .registration => f.registeredWithHousingAuthority
  | .permit => f.presalePermit

@[legal_model] def eligible (f : Facts) : FactStatus :=
  FactStatus.all (requirements.expected.map (checkRequirement f))

@[legal_model] def conditionsBinding := LegalModel.mk requirements.reading
  (investment, checkRequirement, eligible)

theorem investment_iff (p t : Nat) :
    investment (some (p, t)) = .established ↔ 0 < t ∧ t ≤ 4 * p := by
  cases t with
  | zero => simp [investment]
  | succ n => simp [investment]

theorem investment_shortfall_iff (p t : Nat) :
    investment (some (p, t)) = .negated ↔ 4 * p < t := by
  cases t with
  | zero => simp [investment]
  | succ n => by_cases h : n + 1 ≤ 4 * p <;> simp [investment, h] <;> omega

theorem investment_unknown_iff (a : Option (Nat × Nat)) :
    investment a = .undetermined ↔ a = none ∨ ∃ p, a = some (p, 0) := by
  rcases a with _ | ⟨p, _ | n⟩
  · simp [investment]
  · simp [investment]
  · by_cases h : n + 1 ≤ 4 * p <;> simp [investment, h]

/-- 任意投入的最大可满足总额再加一分即不足，含零投入。 -/
theorem one_fen_over_budget (p : Nat) :
    investment (some (p, 4 * p + 1)) = .negated := by
  simp [investment]

theorem eligible_iff (f : Facts) :
    eligible f = .established ↔
      f.premiumPaidInFull = .established ∧ f.landUseCertificate = .established ∧
      f.planningPermit = .established ∧ investment f.investedAndTotalFen = .established ∧
      f.progressFixed = .established ∧ f.completionDeliveryDateFixed = .established ∧
      f.registeredWithHousingAuthority = .established ∧ f.presalePermit = .established := by
  simp [eligible, requirements, checkRequirement, FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 合同备案与款项用途，按各自义务已发生的场景核对。 -/

@[legal_source] def filingText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2019-08-26", 45, "2"⟩
  quotation := "商品房预售人应当按照国家有关规定将预售合同报县级以上人民政府房产管理部门和土地管理部门登记备案。"

@[legal_source] def proceedsText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2019-08-26", 45, "3"⟩
  quotation := "商品房预售所得款项，必须用于有关的工程建设。"

/-- 分别返回合同备案、所得款项用途的核对结果。 -/
@[legal_model] def performance (housing land relatedConstruction : FactStatus) :
    FactStatus × FactStatus :=
  (housing.and land, relatedConstruction)

@[legal_model] def performanceBinding := LegalModel.mk
  { source := filingText
    supporting := [⟨proceedsText, .relatedProvision, "同条第三款另限预售所得款项的用途。"⟩]
    methods := [.literal, .systematic]
    conclusion := "预售人须按国家有关规定向县级以上人民政府房产管理部门和土地管理部门报合同登记备案，所得款项须用于有关工程建设。"
    scopeNote := "逐项查履行，不要求跑两个窗口，不确定备案期限或合同效力。"
    externalFacts := ["两部门各自备案要求是否满足，所得款项是否用于有关工程建设。"] }
  performance

@[legal_model, legal_non_action] inductive FilingAuthority where
  | housing | land
  deriving DecidableEq

@[legal_model] def filingAuthorities : LegalModel (List FilingAuthority) :=
  ⟨performanceBinding.reading, [.housing, .land]⟩

@[legal_model] def filingMapping : LegalModel.EnumerationMapping filingAuthorities where
  entries := [("房产管理部门", [.housing]), ("土地管理部门", [.land])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

theorem filing_iff (h l u : FactStatus) :
    (performance h l u).1 = .established ↔ h = .established ∧ l = .established :=
  FactStatus.and_eq_established_iff h l

/-! ## 第68条仅转致第45条第1款。 -/

@[legal_source] def liabilityText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2019-08-26", 68, "1"⟩
  quotation := "违反本法第四十五条第一款的规定预售商品房的，由县级以上人民政府房产管理部门责令停止预售活动，没收违法所得，可以并处罚款。"

/-- 各字段表示相应义务或裁量权限的触发状态，均由县级以上人民政府房产管理部门行使。 -/
@[legal_model] structure Measures where
  mustOrderStop : FactStatus
  mustConfiscateUnlawfulGains : FactStatus
  mayAddFine : FactStatus

@[legal_model] def enforcement (sold : FactStatus) (f : Facts) : Measures :=
  let violation := sold.and (eligible f).not
  ⟨violation, violation, violation⟩

@[legal_model] def liabilityBinding := LegalModel.mk
  { source := liabilityText
    supporting := [⟨conditionsText, .relatedProvision, "第68条明确转致的全部预售条件。"⟩]
    methods := [.literal, .systematic]
    conclusion := "实际预售且第一款条件不符时，县级以上人民政府房产管理部门应责令停止预售活动、没收违法所得，可以并处罚款。"
    scopeNote := "仅判断本条法定处理的触发，不推定存在违法所得、罚款必处、具体金额或其他责任。"
    externalFacts := ["是否实际预售及当时各条件的证据。"] }
  enforcement

/-- 处理行为的类别。应为与可以的区别由 Measures 的三个字段保留。 -/
@[legal_model, legal_action] inductive Measure where
  | orderStop | confiscate | addFine
  deriving DecidableEq

@[legal_model] def listedMeasures : LegalModel (List Measure) :=
  ⟨liabilityBinding.reading, [.orderStop, .confiscate, .addFine]⟩

@[legal_model] def measureMapping : LegalModel.EnumerationMapping listedMeasures where
  entries := [("责令停止预售活动", [.orderStop]), ("没收违法所得", [.confiscate]),
    ("可以并处罚款", [.addFine])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def measureActions : LegalModel (Measure → List Shared.ActionVocabulary.Action) :=
  ⟨{ liabilityBinding.reading with
     conclusion := "三类处理均抽象为采取措施，具体行为及应为、可以的区别保留在本条模型中。"
     scopeNote := "仅对应第68条房产管理部门的处理行为，不据共享动作推定权限或裁量。" },
   fun _ => [.takeMeasure]⟩

@[legal_auxiliary "三值合取为否定当且仅当至少一项为否定，与具体预售条件无关"]
private theorem failed_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值取反结果为肯定的真值表性质，不判断个案证据"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

theorem enforcement_iff (s : FactStatus) (f : Facts) :
    enforcement s f = ⟨.established, .established, .established⟩ ↔
      s = .established ∧
      (f.premiumPaidInFull = .negated ∨ f.landUseCertificate = .negated ∨
       f.planningPermit = .negated ∨ investment f.investedAndTotalFen = .negated ∨
       f.progressFixed = .negated ∨ f.completionDeliveryDateFixed = .negated ∨
       f.registeredWithHousingAuthority = .negated ∨ f.presalePermit = .negated) := by
  simp [enforcement, FactStatus.and_eq_established_iff, not_established_iff,
    eligible, requirements, checkRequirement, FactStatus.all, failed_iff]

theorem no_presale (f : Facts) :
    enforcement .negated f = ⟨.negated, .negated, .negated⟩ := by
  simp [enforcement, FactStatus.and]

theorem separate_duties (f : Facts) (ok : eligible f = .established) (u : FactStatus) :
    performance .established .negated u = (.negated, u) ∧
    enforcement .established f = ⟨.negated, .negated, .negated⟩ := by
  simp [performance, enforcement, ok, FactStatus.and, FactStatus.not]

-- 合成对照，除投入、总额和许可证明外均已核实满足。
example :
    let sample (p t : Nat) (permit : FactStatus) : Facts :=
      ⟨.established, .established, .established, some (p, t),
       .established, .established, .established, permit⟩
    eligible (sample 24 100 .established) = .negated ∧
    eligible (sample 25 100 .established) = .established ∧
    eligible (sample 26 100 .established) = .established ∧
    eligible (sample 1 5 .established) = .negated ∧
    eligible (sample 1 4 .established) = .established ∧
    enforcement .established (sample 25 100 .negated) = ⟨.established, .established, .established⟩ ∧
    enforcement .established (sample 25 100 .undetermined) = ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    enforcement .established (sample 0 0 .established) = ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    enforcement .established (sample 24 100 .undetermined) = ⟨.established, .established, .established⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## NormVerify 法条对照投影（第45、68条） -/

@[legal_model, legal_non_action] inductive PresaleNormClause where
  | art45p1IntroPresaleConditions
  | art45p1Item1LandPremiumAndCertificate
  | art45p1Item2PlanningPermit
  | art45p1Item3InvestmentAndSchedule
  | art45p1Item4PresaleRegistrationAndPermit
  | art45p2ContractFilingDuty
  | art45p3ProceedsConstructionUseDuty
  | art68p1UnlawfulPresalePenalty
  deriving DecidableEq

@[legal_model] def art45p1IntroModel : LegalModel (List PresaleNormClause) :=
  (conditionsText.atPosition 45 "1"
    "商品房预售，应当符合下列条件：").literalModel
    "商品房预售应当符合第45条第1款所列条件。"
    "仅核对第45条第1款主干句。"
    [.art45p1IntroPresaleConditions]

@[legal_model] def art45p1IntroMapping : LegalModel.EnumerationMapping art45p1IntroModel :=
  art45p1IntroModel.mapSingleExplicit "商品房预售，应当符合下列条件：" [.art45p1IntroPresaleConditions]

@[norm_projection] def art45p1IntroProjection : LegalModel.EnumerationProjection art45p1IntroModel :=
  art45p1IntroMapping.statement .duty "商品房预售人"
    (decode := art45p1IntroMapping.decodeExact
      "应当符合法定条件"
      "商品房预售，应当符合下列条件：")
    (prerequisites := ["商品房预售"])
    (territorialScope := some "条件包括：已交付全部土地使用权出让金并取得土地使用权证书；持有建设工程规划许可证；按提供预售的商品房计算投入开发建设的资金达到工程建设总投资的百分之二十五以上并已经确定施工进度和竣工交付日期；向县级以上人民政府房产管理部门办理预售登记取得商")
    (proceduralTiming := some "预售时")
    (quantityConstraint := some "投入开发建设的资金达到工程建设总投资的百分之二十五以上")

@[legal_model] def art45p1Item1Model : LegalModel (List PresaleNormClause) :=
  (conditionsText.atPosition 45 "1.1"
    "（一）已交付全部土地使用权出让金，取得土地使用权证书；").literalModel
    "第45条第1款第1项要求已交付全部土地使用权出让金并取得土地使用权证书。"
    "逐项覆盖第45条第1款第1项原文。"
    [.art45p1Item1LandPremiumAndCertificate]

@[legal_model] def art45p1Item1Mapping : LegalModel.EnumerationMapping art45p1Item1Model :=
  art45p1Item1Model.mapSingleExplicit "（一）已交付全部土地使用权出让金，取得土地使用权证书；" [.art45p1Item1LandPremiumAndCertificate]

@[legal_model] def art45p1Item2Model : LegalModel (List PresaleNormClause) :=
  (conditionsText.atPosition 45 "1.2"
    "（二）持有建设工程规划许可证；").literalModel
    "第45条第1款第2项要求持有建设工程规划许可证。"
    "逐项覆盖第45条第1款第2项原文。"
    [.art45p1Item2PlanningPermit]

@[legal_model] def art45p1Item2Mapping : LegalModel.EnumerationMapping art45p1Item2Model :=
  art45p1Item2Model.mapSingleExplicit "（二）持有建设工程规划许可证；" [.art45p1Item2PlanningPermit]

@[legal_model] def art45p1Item3Model : LegalModel (List PresaleNormClause) :=
  (conditionsText.atPosition 45 "1.3"
    "（三）按提供预售的商品房计算，投入开发建设的资金达到工程建设总投资的百分之二十五以上，并已经确定施工进度和竣工交付日期；").literalModel
    "第45条第1款第3项要求投入开发建设资金达总投资百分之二十五以上并确定施工进度和竣工交付日期。"
    "逐项覆盖第45条第1款第3项原文。"
    [.art45p1Item3InvestmentAndSchedule]

@[legal_model] def art45p1Item3Mapping : LegalModel.EnumerationMapping art45p1Item3Model :=
  art45p1Item3Model.mapSingleExplicit "（三）按提供预售的商品房计算，投入开发建设的资金达到工程建设总投资的百分之二十五以上，并已经确定施工进度和竣工交付日期；"
  [.art45p1Item3InvestmentAndSchedule]

@[legal_model] def art45p1Item4Model : LegalModel (List PresaleNormClause) :=
  (conditionsText.atPosition 45 "1.4"
    "（四）向县级以上人民政府房产管理部门办理预售登记，取得商品房预售许可证明。").literalModel
    "第45条第1款第4项要求向县级以上人民政府房产管理部门办理预售登记并取得预售许可证明。"
    "逐项覆盖第45条第1款第4项原文。"
    [.art45p1Item4PresaleRegistrationAndPermit]

@[legal_model] def art45p1Item4Mapping : LegalModel.EnumerationMapping art45p1Item4Model :=
  art45p1Item4Model.mapSingleExplicit "（四）向县级以上人民政府房产管理部门办理预售登记，取得商品房预售许可证明。"
  [.art45p1Item4PresaleRegistrationAndPermit]

@[legal_model] def art45p2Model : LegalModel (List PresaleNormClause) :=
  filingText.literalModel
    "商品房预售人应当按规定将预售合同报县级以上人民政府房产管理部门和土地管理部门登记备案。"
    "仅核对第45条第2款。"
    [.art45p2ContractFilingDuty]

@[legal_model] def art45p2Mapping : LegalModel.EnumerationMapping art45p2Model :=
  art45p2Model.mapSingleExplicit "商品房预售人应当按照国家有关规定将预售合同报县级以上人民政府房产管理部门和土地管理部门登记备案" [.art45p2ContractFilingDuty]

@[norm_projection] def art45p2Projection : LegalModel.EnumerationProjection art45p2Model :=
  art45p2Mapping.statement .duty "商品房预售人"
    (decode := art45p2Mapping.decodeExact
      "应当按照国家有关规定将预售合同报县级以上人民政府房产管理部门和土地管理部门登记备案"
      "商品房预售人应当按照国家有关规定将预售合同报县级以上人民政府房产管理部门和土地管理部门登记备案")
    (prerequisites := ["商品房预售"])
    (proceduralTiming := some "预售合同签订后")

@[legal_model] def art45p3Model : LegalModel (List PresaleNormClause) :=
  proceedsText.literalModel
    "商品房预售所得款项必须用于有关的工程建设。"
    "仅核对第45条第3款。"
    [.art45p3ProceedsConstructionUseDuty]

@[legal_model] def art45p3Mapping : LegalModel.EnumerationMapping art45p3Model :=
  art45p3Model.mapSingleExplicit "商品房预售所得款项，必须用于有关的工程建设" [.art45p3ProceedsConstructionUseDuty]

@[norm_projection] def art45p3Projection : LegalModel.EnumerationProjection art45p3Model :=
  art45p3Mapping.statement .duty "商品房预售人"
    (decode := art45p3Mapping.decodeExact
      "预售所得款项必须用于有关的工程建设"
      "商品房预售所得款项，必须用于有关的工程建设")
    (prerequisites := ["商品房预售所得款项"])

@[legal_model] def art68p1Model : LegalModel (List PresaleNormClause) :=
  (liabilityText.atPosition 68 "1"
    "违反本法第四十五条第一款的规定预售商品房的，由县级以上人民政府房产管理部门责令停止预售活动，没收违法所得，可以并处罚款").literalModel
    "违反第45条第1款预售商品房的由房产管理部门责令停止预售、没收违法所得并可并处罚款。"
    "仅核对第68条第1款。"
    [.art68p1UnlawfulPresalePenalty]

@[legal_model] def art68p1Mapping : LegalModel.EnumerationMapping art68p1Model :=
  art68p1Model.mapSingleExplicit "违反本法第四十五条第一款的规定预售商品房的，由县级以上人民政府房产管理部门责令停止预售活动，没收违法所得，可以并处罚款"
  [.art68p1UnlawfulPresalePenalty]

@[norm_projection] def art68p1Projection : LegalModel.EnumerationProjection art68p1Model :=
  art68p1Mapping.statement .penalty "违反本法第四十五条第一款的规定预售商品房的单位或个人"
    (decode := art68p1Mapping.decodeExact
      "由县级以上人民政府房产管理部门责令停止预售活动，没收违法所得，可以并处罚款"
      "违反本法第四十五条第一款的规定预售商品房的，由县级以上人民政府房产管理部门责令停止预售活动，没收违法所得，可以并处罚款")
    (prerequisites := ["违反本法第四十五条第一款的规定预售商品房"])

end CnLaw.Semantics.Administrative.UrbanRealEstate.Presale
