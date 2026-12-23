import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions

/-!
# 《中华人民共和国商标法》第一章 总则（第 3 条至第 18 条）

法源：《中华人民共和国商标法》（2019 年第四次修正，2019-11-01 施行，编号 `cn_03_002`）第 3 条至第 18 条。

## 本模块覆盖内容与核心证明
- 第 3 条：四类注册商标枚举、集体商标与证明商标构成要件及特别规定授权；
- 第 4 条：申请主体资格、生产经营需要、不以使用为目的的恶意申请强制驳回及服务商标准用；
- 第 5 条：共同申请与共有专用权（`≥ 2` 临界边界）；
- 第 6 条：必须使用注册商标商品未经核准注册不得市场销售；
- 第 7 条：诚实信用原则、商标使用人质量责任与行政制止欺骗义务；
- 第 8 条：可申请注册标志的八类构成要素枚举及显著区分来源前提；
- 第 9 条：申请注册显著性/不冲突在先权利要件及注册标记使用权；
- 第 10、11、12 条：**绝对禁用（第 10 条）与绝对禁注（第 11、12 条）三轨分离矩阵**——
  证明第 10 条禁用且不可经使用获得显著性补救（保留外国政府同意、国际组织同意/不易误导、授权及地名三类例外），
  第 11 条第 1 款禁注但不禁用且可经第 11 条第 2 款使用取得显著特征补救，
  第 12 条三维功能性形状禁注且不受第 11 条第 2 款补救；
- 第 13、14 条：驰名商标个案被动认定五项因素、三类有权认定机构、未注册同类保护与已注册跨类反淡化保护，
  以及第 14 条第 5 款禁止将“驰名商标”字样用于商品包装与商业宣传；
- 第 15 条：代理人/代表人抢注（第 1 款：**不予注册并禁止使用**）与业务往来关系人抢注（第 2 款：**仅不予注册**）——
  **显性证出第 15 条第 1 款与第 2 款在“禁止使用”法律后果上的文本不对称定理**；
- 第 16 条：地理标志误导禁用禁注与善意取得注册的继续有效例外；
- 第 17、18 条：外国人/外国企业条约对等申请原则及境内自办可选与境外主体强制委托代理的区分。
-/

namespace CnLaw.Semantics.CivilCommercial.TrademarkLaw.GeneralProvisions

open CnLaw CnLaw.Organization CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions

/-! ## 第 3 条：注册商标种类、集体商标与证明商标 -/

/-- 第 3 条第 1 款明列的四类注册商标。 -/
@[legal_model, legal_non_action] inductive TrademarkCategory where
  | goodsMark
  | serviceMark
  | collectiveMark
  | certificationMark
  deriving DecidableEq, Repr

@[legal_model] def trademarkCategories : LegalModel (List TrademarkCategory) :=
  ⟨{ source := family.source .v2019 3 "1"
       "经商标局核准注册的商标为注册商标，包括商品商标、服务商标和集体商标、证明商标；商标注册人享有商标专用权，受法律保护。"
     methods := [.literal]
     conclusion := "经商标局核准注册的商标包括商品商标、服务商标、集体商标和证明商标四类，注册人享有受法律保护的专用权。"
     scopeNote := "仅界定注册商标的法定类别，集体与证明商标的特殊管理由国务院主管部门另定（第3条第4款）。"
     externalFacts := ["商标是否经商标局核准注册及其所属类别。"] },
   [.goodsMark, .serviceMark, .collectiveMark, .certificationMark]⟩

@[legal_model] def trademarkCategoriesMapping :
    LegalModel.EnumerationMapping trademarkCategories :=
  { entries := [
      ("商品商标", [.goodsMark]),
      ("服务商标", [.serviceMark]),
      ("集体商标", [.collectiveMark]),
      ("证明商标", [.certificationMark])] }

/-- 第 3 条第 2 款集体商标与第 3 款证明商标构成要件事实。 -/
@[legal_model] structure SpecialMarkFacts where
  /-- 第 3 条第 2 款：以团体、协会或者其他组织名义注册。 -/
  registeredByOrganization : FactStatus
  /-- 第 3 条第 2 款：供该组织成员在商事活动中使用。 -/
  usedByMembersInCommerce : FactStatus
  /-- 第 3 条第 2 款：表明使用者在该组织中的成员资格。 -/
  indicatesMembership : FactStatus
  /-- 第 3 条第 3 款：由对商品或服务具有监督能力的组织所控制。 -/
  controlledBySupervisingOrg : FactStatus
  /-- 第 3 条第 3 款：由该组织以外的单位或者个人使用于其商品或服务。 -/
  usedByExternalEntities : FactStatus
  /-- 第 3 条第 3 款：用以证明原产地、原料、制造方法、质量或其他特定品质。 -/
  certifiesSpecificQuality : FactStatus
  deriving DecidableEq, Repr

/-- 第 3 条第 1–4 款：核验商标专用权取得（须核准注册）以及集体商标、证明商标的法定构成要件。 -/
@[legal_model] def registeredMarkQualification :
    LegalModel (FactStatus → SpecialMarkFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := family.source .v2019 3 "1"
       "经商标局核准注册的商标为注册商标，包括商品商标、服务商标和集体商标、证明商标；商标注册人享有商标专用权，受法律保护。"
     supporting := [
       ⟨family.source .v2019 3 "2"
         "本法所称集体商标，是指以团体、协会或者其他组织名义注册，供该组织成员在商事活动中使用，以表明使用者在该组织中的成员资格的标志。",
        .relatedProvision, "第3条第2款定义集体商标。"⟩,
       ⟨family.source .v2019 3 "3"
         "本法所称证明商标，是指由对某种商品或者服务具有监督能力的组织所控制，而由该组织以外的单位或者个人使用于其商品或者服务，用以证明该商品或者服务的原产地、原料、制造方法、质量或者其他特定品质的标志。",
        .relatedProvision, "第3条第3款定义证明商标。"⟩,
       ⟨family.source .v2019 3 "4"
         "集体商标、证明商标注册和管理的特殊事项，由国务院工商行政管理部门规定。",
        .relatedProvision, "第3条第4款授权制定集体、证明商标特殊管理办法。"⟩]
     methods := [.literal, .systematic]
     conclusion := "返回三元组：(享有商标专用权, 符合集体商标构成要件, 符合证明商标构成要件)；证明商标强调控制组织具备监督能力且供组织以外主体使用。"
     scopeNote := "仅校验本条一般构成要件；集体商标与证明商标的具体章程与管理细则按第3条第4款授权的部门规章另核。"
     externalFacts := ["商标局是否核准注册，以及组织控制、使用主体与证明品质等事实。"] },
   fun approvedByOffice f =>
     let collective := f.registeredByOrganization.and
       (f.usedByMembersInCommerce.and f.indicatesMembership)
     let certification := f.controlledBySupervisingOrg.and
       (f.usedByExternalEntities.and f.certifiesSpecificQuality)
     (approvedByOffice, collective, certification)⟩

theorem art3_exclusive_right_requires_approval (a : FactStatus) (f : SpecialMarkFacts) :
    ((registeredMarkQualification.expected a f).1 = .established ↔ a = .established) ∧
    ((registeredMarkQualification.expected a f).1 = .negated ↔ a = .negated) :=
  ⟨Iff.rfl, Iff.rfl⟩

theorem art3_certification_requires_external_use (a : FactStatus) (f : SpecialMarkFacts)
    (h : f.usedByExternalEntities = .negated) :
    (registeredMarkQualification.expected a f).2.2 = .negated := by
  simp [registeredMarkQualification, h, fact_negated_and, fact_and_negated]

/-! ## 第 4 条：申请主体、不以使用为目的的恶意申请驳回与服务商标准用 -/

/-- 第 4 条第 1 款的申请主体与恶意注册审查事实。 -/
@[legal_model] structure ApplicationEligibilityFacts where
  /-- 系自然人、法人或者其他组织。 -/
  eligibleEntity : FactStatus
  /-- 在生产经营活动中对商品或服务需要取得专用权。 -/
  businessNeed : FactStatus
  /-- 系不以使用为目的的恶意商标注册申请。 -/
  badFaithWithoutUseIntent : FactStatus
  /-- 是否属于服务商标（第 4 条第 2 款准用商品商标规定）。 -/
  isServiceMark : FactStatus
  deriving DecidableEq, Repr

/-- 第 4 条审查结果：分别刻画主体与经营需要是否具备、是否触发第 4 条强制驳回以及是否适用本法商品商标规定。 -/
@[legal_model] structure Art4Decision where
  mayApply : FactStatus
  mandatoryRejection : FactStatus
  goodsMarkRulesApply : FactStatus
  deriving DecidableEq, Repr

/-- 第 4 条第 1、2 款：不以使用为目的的恶意商标注册申请必须驳回；服务商标全面准用商品商标规定。 -/
@[legal_model] def art4ApplicationRule : LegalModel (ApplicationEligibilityFacts → Art4Decision) :=
  ⟨{ source := family.source .v2019 4 "1"
       "自然人、法人或者其他组织在生产经营活动中，对其商品或者服务需要取得商标专用权的，应当向商标局申请商标注册。不以使用为目的的恶意商标注册申请，应当予以驳回。"
     supporting := [
       ⟨family.source .v2019 4 "2"
         "本法有关商品商标的规定，适用于服务商标。",
        .relatedProvision, "第4条第2款确立服务商标准用商品商标规则。"⟩]
     methods := [.literal, .systematic]
     conclusion := "符合主体与生产经营需要条件且不属于不以使用为目的的恶意申请方可申请注册；一旦构成不以使用为目的的恶意申请应当驳回；服务商标适用本法有关商品商标的规定。"
     scopeNote := "恶意与不以使用为目的的综合考量因素见配套规章《规范商标申请注册行为若干规定》第8条，需由外部事实核定。"
     externalFacts := ["申请人主体资格、生产经营需要、是否不以使用为目的的恶意申请、系商品商标或服务商标。"] },
   fun f =>
     let baseEligible := f.eligibleEntity.and f.businessNeed
     ⟨baseEligible.and f.badFaithWithoutUseIntent.not,
      f.badFaithWithoutUseIntent,
      f.isServiceMark.or f.isServiceMark.not⟩⟩

theorem art4_bad_faith_triggers_rejection (f : ApplicationEligibilityFacts)
    (h : f.badFaithWithoutUseIntent = .established) :
    (art4ApplicationRule.expected f).mandatoryRejection = .established ∧
    (art4ApplicationRule.expected f).mayApply = .negated := by
  simp [art4ApplicationRule, h, FactStatus.not, fact_and_negated]

theorem art4_service_mark_parity (e b bf : FactStatus) :
    (art4ApplicationRule.expected ⟨e, b, bf, .established⟩).goodsMarkRulesApply = .established := rfl

/-! ## 第 5 条：共同申请与共有专用权 -/

/-- 第 5 条：两个以上的合格主体可共同申请注册同一商标并共同享有和行使专用权。 -/
@[legal_model] def coApplicationAllowed : LegalModel (Nat → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 5 "1"
       "两个以上的自然人、法人或者其他组织可以共同向商标局申请注册同一商标，共同享有和行使该商标专用权。"
     methods := [.literal]
     conclusion := "主体数量不少于两个（`count ≥ 2`）且均为合格自然人、法人或者其他组织时，符合共同申请与共有同一商标的条件。"
     scopeNote := "仅判定共同申请的人数下限与主体资格，不裁断共有人内部份额约定或处分表决比例。"
     assumptions := ["法律用语“两个以上”包含本数，即 `applicantCount ≥ 2`。"]
     externalFacts := ["共同申请人的实际数量以及各申请人是否均属自然人、法人或其他组织。"] },
   fun applicantCount allQualified =>
     (FactStatus.ofBool (decide (2 ≤ applicantCount))).and allQualified⟩

theorem art5_co_application_iff (n : Nat) (q : FactStatus) :
    (coApplicationAllowed.expected n q = .established ↔ 2 ≤ n ∧ q = .established) ∧
    (coApplicationAllowed.expected n q = .negated ↔ n < 2 ∨ q = .negated) := by
  by_cases h : 2 ≤ n
  · have hlt : ¬ n < 2 := Nat.not_lt.mpr h
    cases q <;> simp [coApplicationAllowed, h, hlt, FactStatus.ofBool, FactStatus.and]
  · have hlt : n < 2 := Nat.lt_of_not_ge h
    cases q <;> simp [coApplicationAllowed, h, hlt, FactStatus.ofBool, FactStatus.and]

theorem art5_single_applicant_not_co_application (q : FactStatus) :
    coApplicationAllowed.expected 1 q = .negated := rfl

/-! ## 第 6 条：强制注册商品禁售规则 -/

/-- 第 6 条：法定必须使用注册商标的商品，未经核准注册的，不得在市场销售。 -/
@[legal_model] def mandatoryRegistrationSaleBar :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 6 "1"
       "法律、行政法规规定必须使用注册商标的商品，必须申请商标注册，未经核准注册的，不得在市场销售。"
     methods := [.literal]
     conclusion := "属于法律、行政法规规定必须使用注册商标的商品且未经核准注册时，禁止在市场销售。"
     scopeNote := "是否属于强制注册商品（如烟草制品）须查具体法律、行政法规；违反本条的行政处罚见第51条。"
     externalFacts := ["该商品是否由法律或行政法规规定必须使用注册商标，以及涉案商标是否已核准注册。"] },
   fun mandatoryGoods approvedRegistration =>
     mandatoryGoods.and approvedRegistration.not⟩

theorem art6_sale_barred_iff (m a : FactStatus) :
    mandatoryRegistrationSaleBar.expected m a = .established ↔
      m = .established ∧ a = .negated := by
  cases m <;> cases a <;> decide

theorem art6_approved_lifts_sale_bar (m : FactStatus) :
    mandatoryRegistrationSaleBar.expected m .established = .negated := by
  cases m <;> rfl

/-! ## 第 7 条：诚实信用原则、质量责任与反欺骗监管 -/

/-- 第 7 条：申请注册与使用商标的诚实信用合规、使用人商品质量责任及行政机关制止欺骗消费者的职责。 -/
@[legal_model] structure GoodFaithAndQualityFacts where
  actedInGoodFaith : FactStatus
  meetsProductQuality : FactStatus
  deceivesConsumers : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art7Assessment where
  goodFaithViolated : FactStatus
  qualityResponsibilityBreached : FactStatus
  adminMustStopDeception : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7Compliance : LegalModel (GoodFaithAndQualityFacts → Art7Assessment) :=
  ⟨{ source := family.source .v2019 7 "1"
       "申请注册和使用商标，应当遵循诚实信用原则。"
     supporting := [
       ⟨family.source .v2019 7 "2"
         "商标使用人应当对其使用商标的商品质量负责。各级工商行政管理部门应当通过商标管理，制止欺骗消费者的行为。",
        .relatedProvision, "第7条第2款规定商标使用人质量责任及行政管理制止欺骗职责。"⟩]
     methods := [.literal]
     conclusion := "违背诚实信用原则构成第1款违反；未保证商品质量构成使用人质量责任违反；存在欺骗消费者行为时触发行政管理制止职责。"
     scopeNote := "第7条为基本原则与职责条款，具体驳回、无效、撤销或处罚后果须结合第4、10、44、52、68条等具体条款适用。"
     externalFacts := ["申请或使用是否违背诚实信用、商品质量是否达标以及是否存在欺骗消费者行为。"] },
   fun f => ⟨f.actedInGoodFaith.not, f.meetsProductQuality.not, f.deceivesConsumers⟩⟩

theorem art7_deception_triggers_admin_stop (f : GoodFaithAndQualityFacts) :
    ((art7Compliance.expected f).adminMustStopDeception = .established ↔
      f.deceivesConsumers = .established) ∧
    ((art7Compliance.expected f).adminMustStopDeception = .negated ↔
      f.deceivesConsumers = .negated) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-! ## 第 8 条与第 9 条：可注册标志要素、显著性与注册标记权 -/

/-- 第 8 条明列的可作为商标申请注册的标志构成要素（含开放兜底项“其他可区分要素”）。 -/
@[legal_model, legal_non_action] inductive SignElement where
  | word
  | graphic
  | letter
  | numeral
  | threeDimensionalSign
  | colorCombination
  | sound
  | combinationOfElements
  deriving DecidableEq, Repr

@[legal_model] def registrableSignElements : LegalModel (List SignElement) :=
  ⟨{ source := family.source .v2019 8 "1"
       "任何能够将自然人、法人或者其他组织的商品与他人的商品区别开的标志，包括文字、图形、字母、数字、三维标志、颜色组合和声音等，以及上述要素的组合，均可以作为商标申请注册。"
     methods := [.literal]
     conclusion := "能够区分商品来源的文字、图形、字母、数字、三维标志、颜色组合、声音及其组合均可作为商标申请注册；原文“等”保留非穷尽开放性。"
     scopeNote := "具备法定标志形态仅满足第8条形式入口，能否核准注册仍须通过第9至16条及第30至32条审查。"
     externalFacts := ["涉案标志的具体组成要素及客观上是否能够区分商品来源。"] },
   [.word, .graphic, .letter, .numeral, .threeDimensionalSign,
    .colorCombination, .sound, .combinationOfElements]⟩

@[legal_model] def registrableSignElementsMapping :
    LegalModel.EnumerationMapping registrableSignElements :=
  { entries := [
      ("文字", [.word]),
      ("图形", [.graphic]),
      ("字母", [.letter]),
      ("数字", [.numeral]),
      ("三维标志", [.threeDimensionalSign]),
      ("颜色组合", [.colorCombination]),
      ("声音", [.sound]),
      ("上述要素的组合", [.combinationOfElements])] }

/-- 第 8 条：标志能够区分商品来源且非空要素构成时，具备申请注册的标志适格性。 -/
@[legal_model] def signRegistrabilityEligibility :
    LegalModel (FactStatus → List SignElement → FactStatus) :=
  ⟨{ source := family.source .v2019 8 "1"
       "任何能够将自然人、法人或者其他组织的商品与他人的商品区别开的标志，包括文字、图形、字母、数字、三维标志、颜色组合和声音等，以及上述要素的组合，均可以作为商标申请注册。"
     methods := [.literal]
     conclusion := "存在构成要素且能够区分自然人、法人或其他组织商品与他人商品的，可作为商标申请注册。"
     scopeNote := "仅审查第8条标志适格条件，不含绝对或相对禁止事由。"
     externalFacts := ["标志是否实际具备区分商品来源的客观能力。"] },
   fun distinguishesSource elements =>
     (FactStatus.ofBool (!elements.isEmpty)).and distinguishesSource⟩

theorem art8_nonempty_distinguishing_eligible (e : SignElement) (es : List SignElement) :
    signRegistrabilityEligibility.expected .established (e :: es) = .established := rfl

theorem art8_non_distinguishing_ineligible (es : List SignElement) :
    signRegistrabilityEligibility.expected .negated es = .negated := by
  cases es <;> rfl

/-- 第 9 条第 1、2 款：申请注册的显著特征、便于识别、不冲突在先权利要件及注册标记使用权。 -/
@[legal_model] structure Art9Facts where
  distinctiveFeature : FactStatus
  easyToIdentify : FactStatus
  conflictsWithPriorRight : FactStatus
  isRegisteredMark : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9RequirementsAndMarking :
    LegalModel (Art9Facts → FactStatus × FactStatus) :=
  ⟨{ source := family.source .v2019 9 "1"
       "申请注册的商标，应当有显著特征，便于识别，并不得与他人在先取得的合法权利相冲突。"
     supporting := [
       ⟨family.source .v2019 9 "2"
         "商标注册人有权标明“注册商标”或者注册标记。",
        .relatedProvision, "第9条第2款赋予商标注册人标明注册商标或注册标记的权利。"⟩]
     methods := [.literal]
     conclusion := "首项要求同时具备显著特征、便于识别且不与他人在先取得的合法权利相冲突；次项仅商标注册人享有标明“注册商标”或者注册标记的权利。"
     scopeNote := "未注册商标冒充注册标记的行政法律责任另见第52条。"
     externalFacts := ["商标是否具有显著特征、是否便于识别、是否冲突他人在先合法权利、是否已获核准注册。"] },
   fun f =>
     (f.distinctiveFeature.and (f.easyToIdentify.and f.conflictsWithPriorRight.not),
      f.isRegisteredMark)⟩

theorem art9_registration_requirements_iff (f : Art9Facts) :
    (art9RequirementsAndMarking.expected f).1 = .established ↔
      f.distinctiveFeature = .established ∧
      f.easyToIdentify = .established ∧
      f.conflictsWithPriorRight = .negated := by
  cases h1 : f.distinctiveFeature <;> cases h2 : f.easyToIdentify <;>
    cases h3 : f.conflictsWithPriorRight <;>
    simp [art9RequirementsAndMarking, h1, h2, h3, FactStatus.and, FactStatus.not]

/-! ## 第 10、11、12 条：绝对禁用、绝对禁注与三维功能性形状三轨分离矩阵 -/

/-- 第 10 条第 1 款明列的八项不得作为商标使用的标志类别。 -/
@[legal_model, legal_non_action] inductive Art10AbsoluteBanItem where
  | prcStateOrCentralOrganSymbol
  | foreignStateSymbol
  | intergovernmentalOrgSymbol
  | officialControlOrInspectionSign
  | redCrossOrRedCrescent
  | ethnicDiscrimination
  | deceptiveQualityOrOrigin
  | harmfulToMoralsOrAdverseImpact
  deriving DecidableEq, Repr

@[legal_model] def art10BanItems : LegalModel (List Art10AbsoluteBanItem) :=
  ⟨{ source := family.source .v2019 10 "1"
       "下列标志不得作为商标使用："
     supporting := [
       ⟨family.source .v2019 10 "1.1"
         "（一）同中华人民共和国的国家名称、国旗、国徽、国歌、军旗、军徽、军歌、勋章等相同或者近似的，以及同中央国家机关的名称、标志、所在地特定地点的名称或者标志性建筑物的名称、图形相同的；",
        .relatedProvision, "第10条第1款第1项"⟩,
       ⟨family.source .v2019 10 "1.2"
         "（二）同外国的国家名称、国旗、国徽、军旗等相同或者近似的，但经该国政府同意的除外；",
        .relatedProvision, "第10条第1款第2项"⟩,
       ⟨family.source .v2019 10 "1.3"
         "（三）同政府间国际组织的名称、旗帜、徽记等相同或者近似的，但经该组织同意或者不易误导公众的除外；",
        .relatedProvision, "第10条第1款第3项"⟩,
       ⟨family.source .v2019 10 "1.4"
         "（四）与表明实施控制、予以保证的官方标志、检验印记相同或者近似的，但经授权的除外；",
        .relatedProvision, "第10条第1款第4项"⟩,
       ⟨family.source .v2019 10 "1.5"
         "（五）同“红十字”、“红新月”的名称、标志相同或者近似的；",
        .relatedProvision, "第10条第1款第5项"⟩,
       ⟨family.source .v2019 10 "1.6"
         "（六）带有民族歧视性的；",
        .relatedProvision, "第10条第1款第6项"⟩,
       ⟨family.source .v2019 10 "1.7"
         "（七）带有欺骗性，容易使公众对商品的质量等特点或者产地产生误认的；",
        .relatedProvision, "第10条第1款第7项"⟩,
       ⟨family.source .v2019 10 "1.8"
         "（八）有害于社会主义道德风尚或者有其他不良影响的。",
        .relatedProvision, "第10条第1款第8项"⟩]
     methods := [.literal]
     conclusion := "第10条第1款列举八项绝对禁用标志，其中第2、3、4项附带法定但书例外。"
     scopeNote := "逐项列举法定绝对禁用类别，具体但书豁免条件由 art10Prohibited 独立计算。"
     externalFacts := ["涉案标志是否落入各分项所指范围。"] },
   [.prcStateOrCentralOrganSymbol, .foreignStateSymbol, .intergovernmentalOrgSymbol,
    .officialControlOrInspectionSign, .redCrossOrRedCrescent, .ethnicDiscrimination,
    .deceptiveQualityOrOrigin, .harmfulToMoralsOrAdverseImpact]⟩

@[legal_model] def art10BanItemsMapping : LegalModel.EnumerationMapping art10BanItems :=
  { entries := [
      ("同中华人民共和国的国家名称", [.prcStateOrCentralOrganSymbol]),
      ("同外国的国家名称", [.foreignStateSymbol]),
      ("同政府间国际组织的名称", [.intergovernmentalOrgSymbol]),
      ("官方标志、检验印记", [.officialControlOrInspectionSign]),
      ("红十字", [.redCrossOrRedCrescent]),
      ("带有民族歧视性的", [.ethnicDiscrimination]),
      ("带有欺骗性", [.deceptiveQualityOrOrigin]),
      ("有害于社会主义道德风尚", [.harmfulToMoralsOrAdverseImpact])] }

/-- 第 10 条第 1 款与第 2 款各项触发事实及法定但书例外。 -/
@[legal_model] structure Art10Facts where
  hitsUnconditionalItem : FactStatus
  hitsForeignState : FactStatus
  foreignGovConsent : FactStatus
  hitsIgo : FactStatus
  igoConsent : FactStatus
  igoUnlikelyToMislead : FactStatus
  hitsOfficialSign : FactStatus
  officialAuthorized : FactStatus
  hitsRestrictedGeoName : FactStatus
  geoHasOtherMeaning : FactStatus
  geoInCollectiveOrCertMark : FactStatus
  geoAlreadyRegistered : FactStatus
  deriving DecidableEq, Repr

/-- 第 10 条：判定标志是否被禁止作为商标使用（含第 1 款第 2、3、4 项但书及第 2 款地名三项例外）。 -/
@[legal_model] def art10UseProhibited : LegalModel (Art10Facts → FactStatus) :=
  ⟨{ source := family.source .v2019 10 "1"
       "下列标志不得作为商标使用："
     supporting := [
       ⟨family.source .v2019 10 "1.2"
         "（二）同外国的国家名称、国旗、国徽、军旗等相同或者近似的，但经该国政府同意的除外；",
        .relatedProvision, "外国国家标志经该国政府同意除外。"⟩,
       ⟨family.source .v2019 10 "1.3"
         "（三）同政府间国际组织的名称、旗帜、徽记等相同或者近似的，但经该组织同意或者不易误导公众的除外；",
        .relatedProvision, "政府间国际组织标志经同意或不易误导公众除外。"⟩,
       ⟨family.source .v2019 10 "1.4"
         "（四）与表明实施控制、予以保证的官方标志、检验印记相同或者近似的，但经授权的除外；",
        .relatedProvision, "官方标志或检验印记经授权除外。"⟩,
       ⟨family.source .v2019 10 "2"
         "县级以上行政区划的地名或者公众知晓的外国地名，不得作为商标。但是，地名具有其他含义或者作为集体商标、证明商标组成部分的除外；已经注册的使用地名的商标继续有效。",
        .relatedProvision, "第10条第2款地名禁注禁用规则及三类例外。"⟩]
     methods := [.literal, .systematic]
     conclusion := "触发无条件禁用项（第1、5、6、7、8项），或触发第2、3、4项或第2款地名规则且不满足对应但书例外时，不得作为商标使用。"
     scopeNote := "第10条所禁止的是“作为商标使用”（故亦不得注册），且不适用第11条第2款“经过使用取得显著特征”之补救。"
     externalFacts := ["是否触及各项禁用标志、是否存在政府同意/国际组织同意/不易误导/授权，以及地名其他含义、集体证明商标组成或已注册继续有效事实。"] },
   fun f =>
     let b2 := f.hitsForeignState.and f.foreignGovConsent.not
     let b3 := f.hitsIgo.and (f.igoConsent.or f.igoUnlikelyToMislead).not
     let b4 := f.hitsOfficialSign.and f.officialAuthorized.not
     let bGeo := f.hitsRestrictedGeoName.and
       (f.geoHasOtherMeaning.or (f.geoInCollectiveOrCertMark.or f.geoAlreadyRegistered)).not
     f.hitsUnconditionalItem.or (b2.or (b3.or (b4.or bGeo)))⟩

theorem art10_foreign_consent_exempts (f : Art10Facts)
    (h1 : f.hitsUnconditionalItem = .negated)
    (h2 : f.foreignGovConsent = .established)
    (h3 : f.hitsIgo = .negated)
    (h4 : f.hitsOfficialSign = .negated)
    (hg : f.hitsRestrictedGeoName = .negated) :
    art10UseProhibited.expected f = .negated := by
  cases hfs : f.hitsForeignState <;>
    simp [art10UseProhibited, h1, h2, h3, h4, hg, hfs, FactStatus.and, FactStatus.or, FactStatus.not]

theorem art10_geo_other_meaning_exempts (f : Art10Facts)
    (h1 : f.hitsUnconditionalItem = .negated)
    (h2 : f.hitsForeignState = .negated)
    (h3 : f.hitsIgo = .negated)
    (h4 : f.hitsOfficialSign = .negated)
    (hm : f.geoHasOtherMeaning = .established) :
    art10UseProhibited.expected f = .negated := by
  cases hg : f.hitsRestrictedGeoName <;>
    simp [art10UseProhibited, h1, h2, h3, h4, hm, hg, FactStatus.and, FactStatus.or, FactStatus.not]

/-- 第 11 条第 1 款明列的三项缺乏显著特征不得注册标志类别。 -/
@[legal_model, legal_non_action] inductive Art11NonDistinctiveKind where
  | genericNameDesignModel
  | solelyDescriptiveFeature
  | otherLackOfDistinctiveness
  deriving DecidableEq, Repr

@[legal_model] def art11Categories : LegalModel (List Art11NonDistinctiveKind) :=
  ⟨{ source := family.source .v2019 11 "1"
       "下列标志不得作为商标注册："
     supporting := [
       ⟨family.source .v2019 11 "1.1"
         "（一）仅有本商品的通用名称、图形、型号的；",
        .relatedProvision, "第11条第1款第1项"⟩,
       ⟨family.source .v2019 11 "1.2"
         "（二）仅直接表示商品的质量、主要原料、功能、用途、重量、数量及其他特点的；",
        .relatedProvision, "第11条第1款第2项"⟩,
       ⟨family.source .v2019 11 "1.3"
         "（三）其他缺乏显著特征的。",
        .relatedProvision, "第11条第1款第3项"⟩]
     methods := [.literal]
     conclusion := "第11条第1款列举通用名称图形型号、仅直接表示商品特点及其他缺乏显著特征三类不得直接注册的标志。"
     scopeNote := "该三类标志原则上不得注册，但可依第11条第2款经使用取得显著特征并便于识别后获准注册。"
     externalFacts := ["标志是否仅由通用名称、直接描述性内容或其他缺乏显著特征元素构成。"] },
   [.genericNameDesignModel, .solelyDescriptiveFeature, .otherLackOfDistinctiveness]⟩

@[legal_model] def art11CategoriesMapping : LegalModel.EnumerationMapping art11Categories :=
  { entries := [
      ("通用名称、图形、型号", [.genericNameDesignModel]),
      ("直接表示商品的质量", [.solelyDescriptiveFeature]),
      ("其他缺乏显著特征的", [.otherLackOfDistinctiveness])] }

/-- 第 11 条第 1、2 款：缺乏显著特征原则上禁注，但经使用取得显著特征并便于识别的可以注册。 -/
@[legal_model] def art11RegistrationBarred :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 11 "1"
       "下列标志不得作为商标注册："
     supporting := [
       ⟨family.source .v2019 11 "2"
         "前款所列标志经过使用取得显著特征，并便于识别的，可以作为商标注册。",
        .relatedProvision, "第11条第2款规定经使用取得显著特征的补救规则。"⟩]
     methods := [.literal, .systematic]
     conclusion := "落入第11条第1款且未同时满足“经过使用取得显著特征”与“便于识别”的，不得作为商标注册；满足该二项时解除第11条注册障碍。"
     scopeNote := "第11条仅禁止注册而非禁止作为未注册标志使用；且第2款补救仅限于“前款所列标志”（第11条第1款），不及于第10条或第12条。"
     externalFacts := ["是否落入第11条第1款情形、是否经过使用取得显著特征、是否便于识别。"] },
   fun fallsInArt11_1 acquiredDistinctiveness easyToIdentify =>
     fallsInArt11_1.and (acquiredDistinctiveness.and easyToIdentify).not⟩

theorem art11_acquired_distinctiveness_cures_bar (a : FactStatus) :
    art11RegistrationBarred.expected a .established .established = .negated := by
  cases a <;> decide

/-- 第 12 条明列的三类不得注册的三维功能性形状。 -/
@[legal_model, legal_non_action] inductive Art12FunctionalShape where
  | shapeFromNatureOfGoods
  | shapeForTechnicalEffect
  | shapeGivingSubstantialValue
  deriving DecidableEq, Repr

@[legal_model] def art12FunctionalShapes : LegalModel (List Art12FunctionalShape) :=
  ⟨{ source := family.source .v2019 12 "1"
       "以三维标志申请注册商标的，仅由商品自身的性质产生的形状、为获得技术效果而需有的商品形状或者使商品具有实质性价值的形状，不得注册。"
     methods := [.literal]
     conclusion := "三维标志仅由商品自身性质产生形状、为获得技术效果需有形状或使商品具有实质性价值形状构成的，不得注册。"
     scopeNote := "第12条功能性三维形状禁止注册，且第11条第2款经使用取得显著特征之规定不适用于第12条。"
     externalFacts := ["三维标志是否仅由上述三种功能性或实质价值形状构成。"] },
   [.shapeFromNatureOfGoods, .shapeForTechnicalEffect, .shapeGivingSubstantialValue]⟩

@[legal_model] def art12FunctionalShapesMapping :
    LegalModel.EnumerationMapping art12FunctionalShapes :=
  { entries := [
      ("仅由商品自身的性质产生的形状", [.shapeFromNatureOfGoods]),
      ("为获得技术效果而需有的商品形状", [.shapeForTechnicalEffect]),
      ("使商品具有实质性价值的形状", [.shapeGivingSubstantialValue])] }

/-- 第 12 条：三维功能性形状禁注判定（不受使用获得显著特征补救）。 -/
@[legal_model] def art12ShapeBarred :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 12 "1"
       "以三维标志申请注册商标的，仅由商品自身的性质产生的形状、为获得技术效果而需有的商品形状或者使商品具有实质性价值的形状，不得注册。"
     methods := [.literal]
     conclusion := "以三维标志申请注册且落入商品自身性质形状、技术效果形状或实质性价值形状任一情形的，绝对不得注册。"
     scopeNote := "三维功能性形状之正当使用抗辩另见第59条第2款。"
     externalFacts := ["是否以三维标志申请，以及是否仅由三类法定功能性形状之一构成。"] },
   fun is3D natureShape techShape valueShape =>
     is3D.and (natureShape.or (techShape.or valueShape))⟩

theorem art12_functional_shape_barred_iff (n t v : FactStatus) :
    (art12ShapeBarred.expected .established n t v = .established ↔
      n = .established ∨ t = .established ∨ v = .established) ∧
    (art12ShapeBarred.expected .established n t v = .negated ↔
      n = .negated ∧ t = .negated ∧ v = .negated) := by
  cases n <;> cases t <;> cases v <;> decide

/-- 第 10、11、12 条综合三轨结论：分别输出禁止使用、禁止注册。 -/
@[legal_model] structure AbsoluteGroundsOutcome where
  useProhibited : FactStatus
  registrationProhibited : FactStatus
  deriving DecidableEq, Repr

/-- 第 10、11、12 条综合绝对事由模型：明确区分禁用与禁注及第 11 条第 2 款补救范围。 -/
@[legal_model] def absoluteGroundsEvaluation :
    LegalModel (Art10Facts → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus → AbsoluteGroundsOutcome) :=
  ⟨{ source := family.source .v2019 11 "2"
       "前款所列标志经过使用取得显著特征，并便于识别的，可以作为商标注册。"
     supporting := [
       ⟨family.source .v2019 10 "1" "下列标志不得作为商标使用：", .relatedProvision, "第10条绝对禁用"⟩,
       ⟨family.source .v2019 12 "1"
         "以三维标志申请注册商标的，仅由商品自身的性质产生的形状、为获得技术效果而需有的商品形状或者使商品具有实质性价值的形状，不得注册。",
        .relatedProvision, "第12条三维功能性形状绝对禁注"⟩]
     methods := [.literal, .systematic]
     conclusion := "第10条既禁止使用亦禁止注册；第11条第1款仅禁止注册且可由第11条第2款经使用取得显著特征治愈；第12条三维功能性形状禁止注册且不可经第11条第2款治愈。"
     scopeNote := "综合第10至12条绝对事由，不替代第4、13、15、16、30至32条审查。"
     externalFacts := ["第10条各禁用项及例外事实、第11条显著性与使用获得显著性事实、第12条三维功能性形状事实。"] },
   fun f10 art11Hit acq ident is3D natS techS valS =>
     let b10 := art10UseProhibited.expected f10
     let b11 := art11RegistrationBarred.expected art11Hit acq ident
     let b12 := art12ShapeBarred.expected is3D natS techS valS
     ⟨b10, b10.or (b11.or b12)⟩⟩

/-- 关键分离定理：经过使用取得显著特征并便于识别可以解除第 11 条第 1 款禁注障碍，
但绝对不能解除第 12 条三维功能性形状的禁注障碍，且第 11/12 条均不触发第 10 条禁用。 -/
theorem art10_11_12_acquired_distinctiveness_cannot_cure_art12
    (f10 : Art10Facts) (h10 : art10UseProhibited.expected f10 = .negated)
    (natS valS : FactStatus) :
    let res11 := absoluteGroundsEvaluation.expected f10 .established .established .established
      .negated .negated .negated .negated
    let res12 := absoluteGroundsEvaluation.expected f10 .negated .established .established
      .established natS .established valS
    res11.useProhibited = .negated ∧ res11.registrationProhibited = .negated ∧
    res12.useProhibited = .negated ∧ res12.registrationProhibited = .established := by
  simp only [absoluteGroundsEvaluation, h10, art11RegistrationBarred, art12ShapeBarred,
    FactStatus.and, FactStatus.or, FactStatus.not]
  cases natS <;> cases valS <;> decide

/-! ## 第 13 条与第 14 条：驰名商标保护、个案被动认定与禁宣规则 -/

/-- 第 13 条第 1–3 款驰名商标保护审查事实。 -/
@[legal_model] structure WellKnownProtectionFacts where
  holderRequestedProtection : FactStatus
  isWellKnownToRelevantPublic : FactStatus
  registeredInChina : FactStatus
  copiesImitatesOrTranslates : FactStatus
  identicalOrSimilarGoods : FactStatus
  likelyConfusion : FactStatus
  misleadsPublic : FactStatus
  likelyHarmsRegistrantInterests : FactStatus
  deriving DecidableEq, Repr

/-- 第 13 条第 2、3 款：未注册驰名商标同类混淆保护与已注册驰名商标跨类反淡化保护，
均同时导致“不予注册并禁止使用”。 -/
@[legal_model] def wellKnownProtection :
    LegalModel (WellKnownProtectionFacts → FactStatus × FactStatus) :=
  ⟨{ source := family.source .v2019 13 "2"
       "就相同或者类似商品申请注册的商标是复制、摹仿或者翻译他人未在中国注册的驰名商标，容易导致混淆的，不予注册并禁止使用。"
     supporting := [
       ⟨family.source .v2019 13 "1"
         "为相关公众所熟知的商标，持有人认为其权利受到侵害时，可以依照本法规定请求驰名商标保护。",
        .relatedProvision, "第13条第1款确立持有人请求保护前提。"⟩,
       ⟨family.source .v2019 13 "3"
         "就不相同或者不相类似商品申请注册的商标是复制、摹仿或者翻译他人已经在中国注册的驰名商标，误导公众，致使该驰名商标注册人的利益可能受到损害的，不予注册并禁止使用。",
        .relatedProvision, "第13条第3款规定已注册驰名商标在不相同或不类似商品上的跨类保护。"⟩]
     methods := [.literal, .systematic]
     conclusion := "返回（不予注册, 禁止使用）：未注册驰名商标在相同或类似商品上复制摹仿翻译且易混淆的，以及已注册驰名商标在非同类商品上复制摹仿翻译、误导公众且可能致损的，均不予注册并禁止使用。"
     scopeNote := "已注册驰名商标在相同或类似商品上的保护可同时适用第30条与第57条，本模型严格按第13条第2、3款双轨建模。"
     externalFacts := ["持有人是否请求保护、商标是否驰名、是否已在中国注册、是否复制摹仿翻译、商品类别关系、混淆/误导及损害可能性。"] },
   fun f =>
     let base := f.holderRequestedProtection.and
       (f.isWellKnownToRelevantPublic.and f.copiesImitatesOrTranslates)
     let unregisteredTrack := base.and (f.registeredInChina.not.and
       (f.identicalOrSimilarGoods.and f.likelyConfusion))
     let registeredCrossClassTrack := base.and (f.registeredInChina.and
       (f.identicalOrSimilarGoods.not.and
         (f.misleadsPublic.and f.likelyHarmsRegistrantInterests)))
     let triggered := unregisteredTrack.or registeredCrossClassTrack
     (triggered, triggered)⟩

theorem art13_unregistered_no_cross_class_protection (f : WellKnownProtectionFacts)
    (hunreg : f.registeredInChina = .negated)
    (hdissim : f.identicalOrSimilarGoods = .negated) :
    wellKnownProtection.expected f = (.negated, .negated) := by
  simp [wellKnownProtection, hunreg, hdissim, FactStatus.not,
    fact_negated_and, fact_and_negated, fact_negated_or]

theorem art13_registered_cross_class_blocks_and_prohibits_use (f : WellKnownProtectionFacts)
    (hreq : f.holderRequestedProtection = .established)
    (hwk : f.isWellKnownToRelevantPublic = .established)
    (hreg : f.registeredInChina = .established)
    (hcopy : f.copiesImitatesOrTranslates = .established)
    (hdissim : f.identicalOrSimilarGoods = .negated)
    (hmis : f.misleadsPublic = .established)
    (hharm : f.likelyHarmsRegistrantInterests = .established) :
    wellKnownProtection.expected f = (.established, .established) := by
  simp [wellKnownProtection, hreq, hwk, hreg, hcopy, hdissim, hmis, hharm,
    FactStatus.and, FactStatus.or, FactStatus.not]

/-- 第 14 条第 1 款认定驰名商标应当考虑的五项法定因素。 -/
@[legal_model, legal_non_action] inductive WellKnownFactor where
  | publicAwareness
  | durationOfUse
  | publicityDurationExtentAndGeography
  | protectionRecordAsWellKnown
  | otherFactorsOfFame
  deriving DecidableEq, Repr

@[legal_model] def wellKnownFactors : LegalModel (List WellKnownFactor) :=
  ⟨{ source := family.source .v2019 14 "1"
       "驰名商标应当根据当事人的请求，作为处理涉及商标案件需要认定的事实进行认定。认定驰名商标应当考虑下列因素："
     supporting := [
       ⟨family.source .v2019 14 "1.1" "（一）相关公众对该商标的知晓程度；", .relatedProvision, "第1项"⟩,
       ⟨family.source .v2019 14 "1.2" "（二）该商标使用的持续时间；", .relatedProvision, "第2项"⟩,
       ⟨family.source .v2019 14 "1.3" "（三）该商标的任何宣传工作的持续时间、程度和地理范围；", .relatedProvision, "第3项"⟩,
       ⟨family.source .v2019 14 "1.4" "（四）该商标作为驰名商标受保护的记录；", .relatedProvision, "第4项"⟩,
       ⟨family.source .v2019 14 "1.5" "（五）该商标驰名的其他因素。", .relatedProvision, "第5项"⟩]
     methods := [.literal]
     conclusion := "驰名商标认定坚持个案认定、被动认定原则，应当综合考虑相关公众知晓程度、使用持续时间、宣传持续时间程度及地理范围、受保护记录及其他因素。"
     scopeNote := "仅列明法定考量因素，不设定固定量化年限或广告费门槛。"
     externalFacts := ["案件中就上述五项因素提交的证据材料。"] },
   [.publicAwareness, .durationOfUse, .publicityDurationExtentAndGeography,
    .protectionRecordAsWellKnown, .otherFactorsOfFame]⟩

@[legal_model] def wellKnownFactorsMapping :
    LegalModel.EnumerationMapping wellKnownFactors :=
  { entries := [
      ("相关公众对该商标的知晓程度", [.publicAwareness]),
      ("该商标使用的持续时间", [.durationOfUse]),
      ("该商标的任何宣传工作的持续时间、程度和地理范围", [.publicityDurationExtentAndGeography]),
      ("该商标作为驰名商标受保护的记录", [.protectionRecordAsWellKnown]),
      ("该商标驰名的其他因素", [.otherFactorsOfFame])] }

/-- 第 14 条第 1–5 款：被动个案认定前提（须当事人主张且为处理案件所必需）与“驰名商标”字样商业禁用规则。 -/
@[legal_model] structure Art14Facts where
  partyClaimedArt13 : FactStatus
  necessaryForCase : FactStatus
  inCompetentTrack : FactStatus
  usesWellKnownLabelInCommerce : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14RecognitionAndLabelBan :
    LegalModel (Art14Facts → FactStatus × FactStatus) :=
  ⟨{ source := family.source .v2019 14 "1"
       "驰名商标应当根据当事人的请求，作为处理涉及商标案件需要认定的事实进行认定。认定驰名商标应当考虑下列因素："
     supporting := [
       ⟨family.source .v2019 14 "2"
         "在商标注册审查、工商行政管理部门查处商标违法案件过程中，当事人依照本法第十三条规定主张权利的，商标局根据审查、处理案件的需要，可以对商标驰名情况作出认定。",
        .relatedProvision, "商标局认定轨道"⟩,
       ⟨family.source .v2019 14 "3"
         "在商标争议处理过程中，当事人依照本法第十三条规定主张权利的，商标评审委员会根据处理案件的需要，可以对商标驰名情况作出认定。",
        .relatedProvision, "商标评审委员会认定轨道"⟩,
       ⟨family.source .v2019 14 "4"
         "在商标民事、行政案件审理过程中，当事人依照本法第十三条规定主张权利的，最高人民法院指定的人民法院根据审理案件的需要，可以对商标驰名情况作出认定。",
        .relatedProvision, "最高人民法院指定的人民法院认定轨道"⟩,
       ⟨family.source .v2019 14 "5"
         "生产、经营者不得将“驰名商标”字样用于商品、商品包装或者容器上，或者用于广告宣传、展览以及其他商业活动中。",
        .relatedProvision, "第14条第5款禁止将驰名商标字样用于商业宣传。"⟩]
     methods := [.literal, .systematic]
     conclusion := "首项仅在当事人依第13条主张权利、案件处理确有必要且处于法定有权认定程序轨道时方可认定驰名商标；次项任何将“驰名商标”字样用于商品、包装、容器、广告、展览或其他商业活动均构成第14条第5款违法。"
     scopeNote := "违反第14条第5款的10万元固定罚款见第53条。"
     externalFacts := ["当事人是否主张第13条权利、是否系审理或处理案件所必需、受理机关是否属于三条法定轨道之一，以及是否存在将“驰名商标”字样用于商业活动之行为。"] },
   fun f =>
     (f.partyClaimedArt13.and (f.necessaryForCase.and f.inCompetentTrack),
      f.usesWellKnownLabelInCommerce)⟩

theorem art14_no_unnecessary_recognition (p c l : FactStatus) :
    (art14RecognitionAndLabelBan.expected ⟨p, .negated, c, l⟩).1 = .negated := by
  cases p <;> rfl

theorem art14_commercial_label_always_unlawful (p n c : FactStatus) :
    (art14RecognitionAndLabelBan.expected ⟨p, n, c, .established⟩).2 = .established := rfl

/-! ## 第 15 条：代理人/代表人抢注与业务关系人抢注（含“禁止使用”文本不对称证明） -/

/-- 第 15 条第 1 款与第 2 款的抢注审查事实。 -/
@[legal_model] structure Art15PreemptionFacts where
  /-- 第 1 款：代理人或者代表人未经授权以自己名义注册被代理人/被代表人商标。 -/
  agentUnauthorizedFiling : FactStatus
  /-- 第 1 款：被代理人或者被代表人提出异议。 -/
  principalObjects : FactStatus
  /-- 第 2 款：就同一种或类似商品申请与他人在先使用未注册商标相同或近似商标。 -/
  similarMarkAndGoodsToPriorUnregistered : FactStatus
  /-- 第 2 款：存在前款以外的合同、业务往来关系或其他关系而明知他人商标存在。 -/
  otherRelationshipWithActualKnowledge : FactStatus
  /-- 第 2 款：该他人提出异议。 -/
  priorUserObjects : FactStatus
  deriving DecidableEq, Repr

/-- 第 15 条法律后果：严格区分“不予注册”与“禁止使用”。 -/
@[legal_model] structure Art15Outcome where
  refuseRegistration : FactStatus
  prohibitUse : FactStatus
  deriving DecidableEq, Repr

/-- 第 15 条第 1、2 款：如实建模两款在“禁止使用”后果上的差异（反隐藏冲突铁律）。 -/
@[legal_model] def art15PreemptionRule : LegalModel (Art15PreemptionFacts → Art15Outcome) :=
  ⟨{ source := family.source .v2019 15 "1"
       "未经授权，代理人或者代表人以自己的名义将被代理人或者被代表人的商标进行注册，被代理人或者被代表人提出异议的，不予注册并禁止使用。"
     supporting := [
       ⟨family.source .v2019 15 "2"
         "就同一种商品或者类似商品申请注册的商标与他人在先使用的未注册商标相同或者近似，申请人与该他人具有前款规定以外的合同、业务往来关系或者其他关系而明知该他人商标存在，该他人提出异议的，不予注册。",
        .relatedProvision, "第15条第2款仅规定“不予注册”，未写明“并禁止使用”。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第1款代理人/代表人未经授权抢注且被代理人异议的，不予注册并禁止使用；第2款其他合同或业务往来关系人明知而抢注且他人异议的，原文仅规定不予注册，未并列规定禁止使用。"
     scopeNote := "本模型忠实反映2019年修正文本第15条第1款与第2款在法律后果上的文字不对称；第2款行为若另构成不正当竞争，须依《反不正当竞争法》另行判断。"
     externalFacts := ["是否存在代理/代表关系或合同业务往来关系、是否未经授权或明知、商品与商标关系以及权利人是否提出异议。"] },
   fun f =>
     let p1 := f.agentUnauthorizedFiling.and f.principalObjects
     let p2 := f.similarMarkAndGoodsToPriorUnregistered.and
       (f.otherRelationshipWithActualKnowledge.and f.priorUserObjects)
     ⟨p1.or p2, p1⟩⟩

/-- **非平凡文本不对称反例定理（第 15 条第 1 款 vs 第 2 款）**：
当仅满足第 15 条第 2 款（合同/业务往来关系人明知抢注并被异议）而不属于第 1 款代理人/代表人情形时，
法条原文触发“不予注册”却不触发本条项下的“禁止使用”；而在第 1 款情形下则同时触发二者。 -/
theorem art15_para1_vs_para2_use_prohibition_asymmetry :
    let casePara1 : Art15PreemptionFacts :=
      ⟨.established, .established, .negated, .negated, .negated⟩
    let casePara2 : Art15PreemptionFacts :=
      ⟨.negated, .negated, .established, .established, .established⟩
    art15PreemptionRule.expected casePara1 = ⟨.established, .established⟩ ∧
    art15PreemptionRule.expected casePara2 = ⟨.established, .negated⟩ := by
  decide

theorem art15_no_objection_no_bar (f : Art15PreemptionFacts)
    (h1 : f.principalObjects = .negated) (h2 : f.priorUserObjects = .negated) :
    art15PreemptionRule.expected f = ⟨.negated, .negated⟩ := by
  simp [art15PreemptionRule, h1, h2, fact_and_negated, fact_negated_or]

/-! ## 第 16 条：地理标志误导禁注禁用与善意注册延续 -/

/-- 第 16 条第 1、2 款：含地理标志但商品并非源于该地区且误导公众的，不予注册并禁止使用；善意已注册继续有效。 -/
@[legal_model] structure GeoIndicationFacts where
  containsGeoIndication : FactStatus
  goodsFromIndicatedRegion : FactStatus
  misleadsPublic : FactStatus
  goodFaithPriorRegistration : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16GeoIndicationRule :
    LegalModel (GeoIndicationFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := family.source .v2019 16 "1"
       "商标中有商品的地理标志，而该商品并非来源于该标志所标示的地区，误导公众的，不予注册并禁止使用；但是，已经善意取得注册的继续有效。"
     supporting := [
       ⟨family.source .v2019 16 "2"
         "前款所称地理标志，是指标示某商品来源于某地区，该商品的特定质量、信誉或者其他特征，主要由该地区的自然因素或者人文因素所决定的标志。",
        .relatedProvision, "第16条第2款定义地理标志。"⟩]
     methods := [.literal]
     conclusion := "返回（不予注册, 禁止使用, 善意已注册继续有效）：含地理标志、非来源于该地区、误导公众且非善意已取得注册的，不予注册并禁止使用。"
     scopeNote := "善意取得注册的时间节点及撤销/无效程序结合第45条适用。"
     externalFacts := ["商标是否含符合第2款定义的地理标志、商品真实产地、是否误导公众、是否已善意取得注册。"] },
   fun f =>
     let misleads := f.containsGeoIndication.and (f.goodsFromIndicatedRegion.not.and f.misleadsPublic)
     let barred := misleads.and f.goodFaithPriorRegistration.not
     let grandfathered := f.containsGeoIndication.and f.goodFaithPriorRegistration
     (barred, barred, grandfathered)⟩

theorem art16_good_faith_prior_registration_exempt (f : GeoIndicationFacts)
    (hgf : f.goodFaithPriorRegistration = .established) :
    (art16GeoIndicationRule.expected f).1 = .negated ∧
    (art16GeoIndicationRule.expected f).2.1 = .negated := by
  simp [art16GeoIndicationRule, hgf, FactStatus.not, fact_and_negated]

/-! ## 第 17 条与第 18 条：涉外申请原则与强制代理边界 -/

/-- 第 17 条：外国人或外国企业在中国申请商标注册的协议、共同国际条约或对等原则路径。 -/
@[legal_model] def art17ForeignFilingBasis :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 17 "1"
       "外国人或者外国企业在中国申请商标注册的，应当按其所属国和中华人民共和国签订的协议或者共同参加的国际条约办理，或者按对等原则办理。"
     methods := [.literal]
     conclusion := "外国人或外国企业须依据双边协议、共同参加的国际条约或对等原则之一在中国办理商标注册申请。"
     scopeNote := "非外国人或外国企业的境内申请人不受本条约束（本函数首参为是否属涉外主体）。"
     externalFacts := ["申请人是否属外国人或外国企业，以及其所属国与中国是否存在双边协议、共同条约或对等关系。"] },
   fun isForeign bilateral sharedTreaty reciprocity =>
     isForeign.not.or (bilateral.or (sharedTreaty.or reciprocity))⟩

theorem art17_foreign_without_any_basis_blocked :
    art17ForeignFilingBasis.expected .established .negated .negated .negated = .negated := rfl

theorem art17_domestic_unrestricted (b t r : FactStatus) :
    art17ForeignFilingBasis.expected .negated b t r = .established := rfl

/-- 第 18 条第 1、2 款：境内主体可自办或委托代理；外国人或外国企业在中国申请注册和办理其他商标事宜必须委托依法设立的商标代理机构。 -/
@[legal_model] def art18AgencyRequirement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 18 "1"
       "申请商标注册或者办理其他商标事宜，可以自行办理，也可以委托依法设立的商标代理机构办理。"
     supporting := [
       ⟨family.source .v2019 18 "2"
         "外国人或者外国企业在中国申请商标注册和办理其他商标事宜的，应当委托依法设立的商标代理机构办理。",
        .relatedProvision, "第18条第2款确立涉外主体强制代理义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "境内申请人自行办理或委托依法设立的代理机构均合法；外国人或外国企业仅在委托依法设立的商标代理机构办理时符合本条要求（在中国有经常居所或营业所的例外由实施条例另行规定）。"
     scopeNote := "仅建模商标法第18条正文规则；《商标法实施条例》第7条关于在中国有经常居所或营业所的细化认定须另行核验。"
     externalFacts := ["申请人是否为外国人或外国企业、是否自行办理、受托机构是否系依法设立的商标代理机构。"] },
   fun isForeign selfFiling lawfulAgencyEntrusted =>
     (isForeign.not.and (selfFiling.or lawfulAgencyEntrusted)).or
       (isForeign.and lawfulAgencyEntrusted)⟩

theorem art18_foreign_self_filing_barred :
    art18AgencyRequirement.expected .established .established .negated = .negated := rfl

theorem art18_domestic_self_filing_allowed (a : FactStatus) :
    art18AgencyRequirement.expected .negated .established a = .established := by
  cases a <;> decide

end CnLaw.Semantics.CivilCommercial.TrademarkLaw.GeneralProvisions
