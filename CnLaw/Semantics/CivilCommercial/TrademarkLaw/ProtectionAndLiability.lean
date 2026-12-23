import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions
import CnLaw.Semantics.CivilCommercial.TrademarkLaw.AgencyAndFiling

/-!
# 《中华人民共和国商标法》第七章 注册商标专用权的保护（第 56 条至第 71 条）

法源：《中华人民共和国商标法》（2019 年第四次修正，2019-11-01 施行，编号 `cn_03_002`）第 56 条至第 71 条；
配套核对：
- 《最高人民法院关于审理侵害知识产权民事纠纷案件适用惩罚性赔偿的解释》（`ip_punitive_interp`，法释〔2026〕7 号，2026-05-01 施行）第 8 条、第 12 条；
- 《规范商标申请注册行为若干规定》（国家市场监督管理总局令第 17 号，2019-12-01 施行）第 12 条；
- 《中华人民共和国商标法实施条例》（2014-05-01 施行）第 12 条第 1 款、第 80 条。

## 本模块覆盖内容与核心纯内核反例/分歧定理
- 第 56 条：注册商标专用权以核准注册的商标和核定使用的商品为限；
- 第 57 条：七类侵犯注册商标专用权行为完整枚举 + **第 (1) 项双相同不以混淆为要件 vs 第 (2) 项须以容易导致混淆为要件的精确分离定理**；
- 第 58 条：将他人注册商标或未注册驰名商标用作企业字号误导公众时转致《反不正当竞争法》；
- 第 59 条：三项正当使用/在先使用抗辩（描述性/通用名称/地名正当使用、三维功能性形状正当使用、先用权原范围继续使用与附加区别标识）；
- 第 60 条：行政查处与民事诉讼双轨救济、**5 万元临界点两档罚款上限（5 倍 / 25 万元）严格连续单调定理**、
  **公历五年内两次以上从重处罚**（`TimePeriod.PeriodSpec.years 5`）及合法来源无过错销售者仅责令停止销售；
- 第 61、62 条：行政查处与涉嫌犯罪移送司法机关义务、县级以上四项调查检查职权枚举、当事人协助配合义务及涉权属争议/并案诉讼中止查处；
- 第 63 条 + `ip_punitive_interp` 第 8、12 条：四级赔偿顺位、举证妨碍倒置、500 万元法定赔偿上限（不得作惩罚性赔偿基数）、
  假冒商品及主要工具无偿销毁与禁仅除标回流；并**以纯内核 `CnLaw.Interpretation.DisagreeOn` 严格证明两项实质多解释分歧与下限退化**：
  1. 合理开支计入基数（`m * (base + exp)`）vs. 合理开支不计入基数而在外另计（`m * base + exp`，法释〔2026〕7 号第 8、12 条）之严格分歧；
  2. 总倍口径（`1..5 × base`，法释〔2026〕7 号第 12 条，致 `m = 1` 下限与普通填平赔偿零差额）vs. 附加倍口径（`(m + 1) × base`，致 `m = 5` 达 6 倍）之严格分歧；
- 第 64 条：三年未使用免赔抗辩与合法来源免赔抗辩——**显性证出第 64 条第 1 款文本未写明注册未满三年宽限期与正当理由例外（与第 49 条第 2 款及实施条例第 66 条第 3 款形成制度对照），且免赔不免除停止侵权责任**；
- 第 65、66 条：诉前责令停止行为/财产保全与诉前证据保全要件；
- 第 67 条：三类假冒注册商标犯罪并处民事赔偿与刑事责任；
- 第 68 条 + 市场监管总局令第 17 号第 12 条：商标代理机构三类违规与两档区间罚款（机构 1 万–10 万、责任人员 5 千–5 万）、
  记入信用档案、情节严重停止受理并公告、对委托人民事责任与行业惩戒，以及恶意申请/恶意诉讼处罚——
  **重大纯内核反例定理（反隐藏冲突铁律）**：第 68 条第 4 款单法未规定恶意申请罚款上限与主管机关（`.undetermined`）；
  配套《规范商标申请注册行为若干规定》第 12 条规定“有违法所得的，可以处违法所得三倍最高不超过三万元的罚款；没有违法所得的，可以处一万元以下的罚款”，
  经纯内核全称证明：对任意 `0 < illegalGainsFen` 且 `3 * illegalGainsFen < 1,000,000`（即 `0.01 元` 至 `3,333.33 元`），
  有违法所得时的法定罚款上限严格**低于**无违法所得时的 `10,000 元` 上限（例如违法所得 `1 分` 时上限跌至 `3 分`，`1,000 元` 时上限跌至 `3,000 元`），
  构成可复验的**非单调罚则上限倒挂**，并附全称证明恢复单调性的候选修法补丁公式；
- 第 69、70、71 条：商标工作人员廉洁履职与禁止从事代理/商品生产经营活动、内部监督检查制度、玩忽职守滥用职权徇私舞弊的刑责与处分分界。
-/

namespace CnLaw.Semantics.CivilCommercial.TrademarkLaw.ProtectionAndLiability

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions
open CnLaw.Semantics.CivilCommercial.TrademarkLaw.AgencyAndFiling

/-! ## 第 56、57、58、59 条：权利边界、七类侵权、字号冲突与三类抗辩 -/

/-- 第 56 条：注册商标专用权以核准注册的商标和核定使用的商品为限。 -/
@[legal_model] def art56WithinExclusiveScope :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 56 "1"
       "注册商标的专用权，以核准注册的商标和核定使用的商品为限。"
     methods := [.literal]
     conclusion := "主张专用权须同时落入核准注册之商标标志与核定使用之商品范围；禁用权（第57条第2项类似商品/近似商标混淆控制及第13条驰名商标跨类保护）另依相应条款界定。"
     scopeNote := "刻画第56条核心专用权（专有使用权）边界，不否定第57条与第13条的排他禁用范围。"
     externalFacts := ["所用标志是否为核准注册之商标，以及所用商品是否属于核定使用商品。"] },
   fun withinApprovedMark withinApprovedGoods => withinApprovedMark.and withinApprovedGoods⟩

theorem art56_scope_iff (m g : FactStatus) :
    (art56WithinExclusiveScope.expected m g = .established ↔
      m = .established ∧ g = .established) ∧
    (art56WithinExclusiveScope.expected m g = .negated ↔
      m = .negated ∨ g = .negated) :=
  ⟨FactStatus.and_eq_established_iff m g, FactStatus.and_eq_negated_iff m g⟩

/-- 第 57 条明列的七类侵犯注册商标专用权行为。 -/
@[legal_model, legal_non_action] inductive Art57InfringementKind where
  | doubleIdentityUse
  | confusingSimilarUse
  | saleOfInfringingGoods
  | counterfeitMarkRepresentation
  | reversePassingOff
  | intentionalFacilitation
  | otherHarmToExclusiveRight
  deriving DecidableEq, Repr

@[legal_model] def art57InfringementKinds : LegalModel (List Art57InfringementKind) :=
  ⟨{ source := family.source .v2019 57 "1"
       "有下列行为之一的，均属侵犯注册商标专用权："
     supporting := [
       ⟨family.source .v2019 57 "1.1"
         "（一）未经商标注册人的许可，在同一种商品上使用与其注册商标相同的商标的；",
        .relatedProvision, "第1项：双相同侵权"⟩,
       ⟨family.source .v2019 57 "1.2"
         "（二）未经商标注册人的许可，在同一种商品上使用与其注册商标近似的商标，或者在类似商品上使用与其注册商标相同或者近似的商标，容易导致混淆的；",
        .relatedProvision, "第2项：混淆要件侵权"⟩,
       ⟨family.source .v2019 57 "1.3"
         "（三）销售侵犯注册商标专用权的商品的；",
        .relatedProvision, "第3项：销售侵权商品"⟩,
       ⟨family.source .v2019 57 "1.4"
         "（四）伪造、擅自制造他人注册商标标识或者销售伪造、擅自制造的注册商标标识的；",
        .relatedProvision, "第4项：商标标识侵权"⟩,
       ⟨family.source .v2019 57 "1.5"
         "（五）未经商标注册人同意，更换其注册商标并将该更换商标的商品又投入市场的；",
        .relatedProvision, "第5项：反向假冒"⟩,
       ⟨family.source .v2019 57 "1.6"
         "（六）故意为侵犯他人商标专用权行为提供便利条件，帮助他人实施侵犯商标专用权行为的；",
        .relatedProvision, "第6项：故意帮助侵权"⟩,
       ⟨family.source .v2019 57 "1.7"
         "（七）给他人的注册商标专用权造成其他损害的。",
        .relatedProvision, "第7项：兜底损害条款"⟩]
     methods := [.literal]
     conclusion := "第57条列举七项侵害注册商标专用权行为，构成开放性侵权类型体系。"
     scopeNote := "第1项与第2项在是否需要“容易导致混淆”上存在严格区分，由 art57InfringementEstablished 独立刻画。"
     externalFacts := ["被控行为具体形态及各项法定要件。"] },
   [.doubleIdentityUse, .confusingSimilarUse, .saleOfInfringingGoods,
    .counterfeitMarkRepresentation, .reversePassingOff, .intentionalFacilitation,
    .otherHarmToExclusiveRight]⟩

@[legal_model] def art57InfringementKindsMapping :
    LegalModel.EnumerationMapping art57InfringementKinds :=
  { entries := [
      ("同一种商品上使用与其注册商标相同的商标", [.doubleIdentityUse]),
      ("容易导致混淆的", [.confusingSimilarUse]),
      ("销售侵犯注册商标专用权的商品", [.saleOfInfringingGoods]),
      ("伪造、擅自制造他人注册商标标识", [.counterfeitMarkRepresentation]),
      ("更换其注册商标并将该更换商标的商品又投入市场", [.reversePassingOff]),
      ("故意为侵犯他人商标专用权行为提供便利条件", [.intentionalFacilitation]),
      ("造成其他损害的", [.otherHarmToExclusiveRight])] }

/-- 第 57 条核心侵权构成要件输入。 -/
@[legal_model] structure Art57Facts where
  licensed : FactStatus
  sameGoods : FactStatus
  similarGoods : FactStatus
  sameMark : FactStatus
  similarMark : FactStatus
  likelyConfusion : FactStatus
  sellsInfringingGoods : FactStatus
  forgesOrSellsMarkLabel : FactStatus
  reversePassingOffToMarket : FactStatus
  intentionalFacilitation : FactStatus
  otherHarm : FactStatus
  deriving DecidableEq, Repr

/-- 第 57 条：精确刻画第 (1) 项双相同直接侵权（不要求证明混淆）与第 (2) 项混淆要件侵权及第 (3)–(7) 项。 -/
@[legal_model] def art57InfringementEstablished : LegalModel (Art57Facts → FactStatus) :=
  ⟨{ source := family.source .v2019 57 "1.1"
       "（一）未经商标注册人的许可，在同一种商品上使用与其注册商标相同的商标的；"
     supporting := [
       ⟨family.source .v2019 57 "1.2"
         "（二）未经商标注册人的许可，在同一种商品上使用与其注册商标近似的商标，或者在类似商品上使用与其注册商标相同或者近似的商标，容易导致混淆的；",
        .relatedProvision, "第2项要求容易导致混淆。"⟩,
       ⟨family.source .v2019 57 "1.3" "（三）销售侵犯注册商标专用权的商品的；", .relatedProvision, "第3项"⟩,
       ⟨family.source .v2019 57 "1.4"
         "（四）伪造、擅自制造他人注册商标标识或者销售伪造、擅自制造的注册商标标识的；",
        .relatedProvision, "第4项"⟩,
       ⟨family.source .v2019 57 "1.5"
         "（五）未经商标注册人同意，更换其注册商标并将该更换商标的商品又投入市场的；",
        .relatedProvision, "第5项"⟩,
       ⟨family.source .v2019 57 "1.6"
         "（六）故意为侵犯他人商标专用权行为提供便利条件，帮助他人实施侵犯商标专用权行为的；",
        .relatedProvision, "第6项"⟩,
       ⟨family.source .v2019 57 "1.7" "（七）给他人的注册商标专用权造成其他损害的。", .relatedProvision, "第7项"⟩]
     methods := [.literal, .systematic]
     conclusion := "第(1)项在未经许可且同种商品+相同商标时直接成立侵权，无须另证混淆；第(2)项近似商标或类似商品情形必须满足容易导致混淆；第(3)至(7)项各自独立触发侵权。"
     scopeNote := "正当使用及在先使用抗辩见第59条，免赔抗辩见第64条。"
     externalFacts := ["许可状态、商品及标志同一或类似程度、混淆可能性，以及销售、制售标识、反向假冒、故意帮助或其他损害事实。"] },
   fun f =>
     let item1 := f.licensed.not.and (f.sameGoods.and f.sameMark)
     let item2 := f.licensed.not.and
       (((f.sameGoods.and f.similarMark).or (f.similarGoods.and (f.sameMark.or f.similarMark))).and
         f.likelyConfusion)
     let others := f.sellsInfringingGoods.or (f.forgesOrSellsMarkLabel.or
       (f.reversePassingOffToMarket.or (f.intentionalFacilitation.or f.otherHarm)))
     item1.or (item2.or others)⟩

/-- **核心分离定理（第 57 条第 1 项 vs 第 2 项）**：
即使已明确排除混淆可能性（`likelyConfusion = .negated`），未经许可的双相同使用（第 1 项）依然成立侵权，
而类似商品上的近似商标使用（第 2 项）在排除混淆后不成立侵权。 -/
theorem art57_item1_no_confusion_needed_vs_item2_requires_confusion :
    let doubleId : Art57Facts :=
      ⟨.negated, .established, .negated, .established, .negated, .negated,
       .negated, .negated, .negated, .negated, .negated⟩
    let similarNoConfusion : Art57Facts :=
      ⟨.negated, .negated, .established, .negated, .established, .negated,
       .negated, .negated, .negated, .negated, .negated⟩
    art57InfringementEstablished.expected doubleId = .established ∧
    art57InfringementEstablished.expected similarNoConfusion = .negated := by
  decide

/-- 第 58 条：将他人注册商标或未注册驰名商标用作企业名称中字号，误导公众构成不正当竞争的，转致《反不正当竞争法》处理。 -/
@[legal_model] def art58RouteToAntiUnfairCompetition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 58 "1"
       "将他人注册商标、未注册的驰名商标作为企业名称中的字号使用，误导公众，构成不正当竞争行为的，依照《中华人民共和国反不正当竞争法》处理。"
     methods := [.literal]
     conclusion := "将他人注册商标或未注册驰名商标用作企业名称字号、误导公众且构成不正当竞争行为时，适用《反不正当竞争法》处理。"
     scopeNote := "仅判定转致《反不正当竞争法》的触发条件；将企业名称突出使用构成商标性使用的，仍可适用第57条。"
     externalFacts := ["涉案标志是否系他人注册商标或未注册驰名商标、是否作为企业名称字号使用、是否误导公众及构成不正当竞争。"] },
   fun isRegOrUnregWellKnown usedAsTradeName misleadsPublic constitutesUnfairComp =>
     isRegOrUnregWellKnown.and (usedAsTradeName.and (misleadsPublic.and constitutesUnfairComp))⟩

theorem art58_no_misleading_no_unfair_comp_route (a b c : FactStatus) :
    art58RouteToAntiUnfairCompetition.expected a b .negated c = .negated := by
  cases a <;> cases b <;> cases c <;> rfl

/-- 第 59 条第 1–3 款：三项法定不可禁止使用抗辩（描述性/地名正当使用、三维功能形状正当使用、原范围在先使用）。 -/
@[legal_model] structure Art59DefenseFacts where
  fairDescriptiveGenericOrGeoUse : FactStatus
  fair3DFunctionalShapeUse : FactStatus
  priorUseBeforeFilingAndRegistrant : FactStatus
  priorUseHadCertainInfluence : FactStatus
  withinOriginalUseScope : FactStatus
  registrantRequestedDistinguishingLabel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art59DefenseOutcome where
  cannotProhibitUse : FactStatus
  mayRequireDistinguishingLabel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art59NonInfringementDefenses :
    LegalModel (Art59DefenseFacts → Art59DefenseOutcome) :=
  ⟨{ source := family.source .v2019 59 "1"
       "注册商标中含有的本商品的通用名称、图形、型号，或者直接表示商品的质量、主要原料、功能、用途、重量、数量及其他特点，或者含有的地名，注册商标专用权人无权禁止他人正当使用。"
     supporting := [
       ⟨family.source .v2019 59 "2"
         "三维标志注册商标中含有的商品自身的性质产生的形状、为获得技术效果而需有的商品形状或者使商品具有实质性价值的形状，注册商标专用权人无权禁止他人正当使用。",
        .relatedProvision, "第59条第2款三维功能性形状正当使用抗辩。"⟩,
       ⟨family.source .v2019 59 "3"
         "商标注册人申请商标注册前，他人已经在同一种商品或者类似商品上先于商标注册人使用与注册商标相同或者近似并有一定影响的商标的，注册商标专用权人无权禁止该使用人在原使用范围内继续使用该商标，但可以要求其附加适当区别标识。",
        .relatedProvision, "第59条第3款在先使用抗辩及附加适当区别标识权。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第1款描述/通用/地名正当使用、第2款三维功能性形状正当使用、或第3款先于申请与注册人使用且有一定影响并在原范围继续使用，均阻却专用权人禁止使用；仅第3款路径允许权利人要求附加适当区别标识。"
     scopeNote := "第59条第3款时间先后与多单元细化模型亦见既有 TrademarkPriorUse 模块。"
     externalFacts := ["是否属正当使用、是否先于申请日及注册人首用日并有一定影响、是否限于原使用范围及权利人是否请求附加区别标识。"] },
   fun f =>
     let priorDefense := f.priorUseBeforeFilingAndRegistrant.and
       (f.priorUseHadCertainInfluence.and f.withinOriginalUseScope)
     let cannotProhibit := f.fairDescriptiveGenericOrGeoUse.or
       (f.fair3DFunctionalShapeUse.or priorDefense)
     let mayLabel := priorDefense.and f.registrantRequestedDistinguishingLabel
     ⟨cannotProhibit, mayLabel⟩⟩

theorem art59_descriptive_fair_use_cannot_be_prohibited (f : Art59DefenseFacts)
    (h : f.fairDescriptiveGenericOrGeoUse = .established) :
    (art59NonInfringementDefenses.expected f).cannotProhibitUse = .established := by
  simp [art59NonInfringementDefenses, h, FactStatus.or]

/-! ## 第 60、61、62 条：行政查处两档连续罚款、五年两次从重、合法来源与四项调查职权 -/

/-- 第 60 条第 2 款行政罚款上限（整数“分”）：
- 违法经营额 `≥ 50,000 元`（`5,000,000 分`）：处违法经营额 5 倍以下罚款（`5 * turnoverFen`）；
- 无违法经营额或不足 `50,000 元`：处 `250,000 元`（`25,000,000 分`）以下罚款；
- 合法来源无过错销售者仅责令停止销售，不适用本款罚款与没收销毁。 -/
@[legal_model] structure Art60AdminFacts where
  infringementEstablished : FactStatus
  innocentLawfulSourceWithSupplier : FactStatus
  turnoverFen : Option Nat
  priorInfringementDay : Option Ymd
  currentInfringementDay : Ymd
  recidivismClock : Option (Nat × Nat)
  priorOffenseCountInFiveYears : Nat
  otherSeriousCircumstances : FactStatus
  deriving Repr

@[legal_model] structure Art60AdminOutcome where
  orderStopInfringement : FactStatus
  confiscateAndDestroy : FactStatus
  fineCeilingFen : Nat
  aggravatedPenaltyRequired : FactStatus
  civilDamagesSuitAvailable : FactStatus
  deriving DecidableEq, Repr

/-- 第 60 条第 1–3 款：整合双轨处理、连续两档罚款上限、公历五年内两次以上从重处罚与无过错合法来源销售者限缩处理。 -/
@[legal_model] def art60AdminEnforcement :
    LegalModel (DaySchedule → Art60AdminFacts → Art60AdminOutcome) :=
  ⟨{ source := family.source .v2019 60 "2"
       "工商行政管理部门处理时，认定侵权行为成立的，责令立即停止侵权行为，没收、销毁侵权商品和主要用于制造侵权商品、伪造注册商标标识的工具，违法经营额五万元以上的，可以处违法经营额五倍以下的罚款，没有违法经营额或者违法经营额不足五万元的，可以处二十五万元以下的罚款。对五年内实施两次以上商标侵权行为或者有其他严重情节的，应当从重处罚。销售不知道是侵犯注册商标专用权的商品，能证明该商品是自己合法取得并说明提供者的，由工商行政管理部门责令停止销售。"
     supporting := [
       ⟨family.source .v2019 60 "1"
         "有本法第五十七条所列侵犯注册商标专用权行为之一，引起纠纷的，由当事人协商解决；不愿协商或者协商不成的，商标注册人或者利害关系人可以向人民法院起诉，也可以请求工商行政管理部门处理。",
        .relatedProvision, "第60条第1款确立协商、民事起诉与行政处理三路径。"⟩,
       ⟨family.source .v2019 60 "3"
         "对侵犯商标专用权的赔偿数额的争议，当事人可以请求进行处理的工商行政管理部门调解，也可以依照《中华人民共和国民事诉讼法》向人民法院起诉。经工商行政管理部门调解，当事人未达成协议或者调解书生效后不履行的，当事人可以依照《中华人民共和国民事诉讼法》向人民法院起诉。",
        .relatedProvision, "第60条第3款规定赔偿数额调解及调解不成或未履行时起诉权。"⟩,
       ⟨{ provision := ⟨.pending "trademark-implementation-2014" "中华人民共和国商标法实施条例", "2014-05-01", 12, "1"⟩
          quotation := "除本条第二款规定的情形外，商标法和本条例规定的各种期限开始的当日不计算在期限内。期限以年或者月计算的，以期限最后一月的相应日为期限届满日；该月无相应日的，以该月最后一日为期限届满日；期限届满日是节假日的，以节假日后的第一个工作日为期限届满日。" }, .companionNorm, "五年内再次侵权按公历5年精确计算，不折算1825天。"⟩]
     methods := [.literal, .systematic]
     conclusion := "认定侵权成立时：无过错且证明合法来源并说明提供者的销售者仅责令停止销售（免罚款没收）；其他侵权人责令停止、没收销毁并适用5万元/5倍/25万元连续两档罚款上限；公历五年内实施两次以上（含本次累计≥2次）或有其他严重情节应当从重处罚。"
     scopeNote := "非法定罚款金额均以整数“分”表达；合法来源认定细则及跨区通报义务另见《商标法实施条例》第79、80条。"
     assumptions := ["“两次以上”包含本数，即本次连同五年内前次累计次数 `priorOffenseCountInFiveYears + 1 ≥ 2`（即至少有1次五年内前科）。", "金额单位为分：5万元 = 5000000分，25万元 = 25000000分。"]
     externalFacts := ["侵权成立事实、无过错合法来源与提供者说明、违法经营额（分）、五年内前科日期与次数及其他严重情节。"] },
   fun sched f =>
     let nonExempt := f.infringementEstablished.and f.innocentLawfulSourceWithSupplier.not
     let ceiling := match nonExempt with
       | .established =>
         match f.turnoverFen with
         | none => 25000000
         | some t => if 5000000 ≤ t then 5 * t else 25000000
       | _ => 0
     let recidivismInFiveYears : FactStatus := match f.priorInfringementDay with
       | none => FactStatus.negated
       | some prev =>
         let within5y := withinCalendarPeriod sched prev f.currentInfringementDay (.years 5) f.recidivismClock
         within5y.and (FactStatus.ofBool (decide (1 ≤ f.priorOffenseCountInFiveYears)))
     let aggravated := nonExempt.and (recidivismInFiveYears.or f.otherSeriousCircumstances)
     ⟨f.infringementEstablished, nonExempt, ceiling, aggravated, f.infringementEstablished⟩⟩

/-- **无断崖连续性与单调性全称定理（第 60 条第 2 款）**：
在 50,000 元（5,000,000 分）阈值处，左极限为 250,000 元，右值为 `5 × 50,000 = 250,000 元`（`25,000,000 分`），
精确连续且对一切 `t₁ ≤ t₂` 单调不减。 -/
theorem art60_fine_ceiling_continuous_and_monotone (sched : DaySchedule) (d : Ymd)
    (t₁ t₂ : Nat) (hle : t₁ ≤ t₂) :
    let mk (t : Nat) : Art60AdminFacts :=
      ⟨.established, .negated, some t, none, d, none, 0, .negated⟩
    (art60AdminEnforcement.expected sched (mk 4999999)).fineCeilingFen = 25000000 ∧
    (art60AdminEnforcement.expected sched (mk 5000000)).fineCeilingFen = 25000000 ∧
    (art60AdminEnforcement.expected sched (mk t₁)).fineCeilingFen ≤
      (art60AdminEnforcement.expected sched (mk t₂)).fineCeilingFen := by
  refine ⟨rfl, rfl, ?_⟩
  unfold art60AdminEnforcement
  dsimp only
  simp only [FactStatus.not, FactStatus.and]
  split <;> split <;> omega

theorem art60_innocent_lawful_source_seller_cease_only (sched : DaySchedule) (d : Ymd) (t : Option Nat) :
    let f : Art60AdminFacts := ⟨.established, .established, t, none, d, none, 0, .negated⟩
    let res := art60AdminEnforcement.expected sched f
    res.orderStopInfringement = .established ∧
    res.confiscateAndDestroy = .negated ∧
    res.fineCeilingFen = 0 ∧
    res.aggravatedPenaltyRequired = .negated := by
  simp [art60AdminEnforcement, FactStatus.not, FactStatus.and]

/-- **第 60 条第 2 款非豁免案件精确两档罚款上限全称定理**：
对任意日历 `sched` 与任意满足侵权成立且不适用合法来源例外的案件 `f`（其余前科、情节与日期字段均任意）：
1. 无违法经营额（`none`）或违法经营额低于 50,000 元（`t < 5_000_000` 分）时，罚款上限精确等于固定值 `25,000,000` 分（25 万元）；
2. 违法经营额 `t ≥ 5_000_000` 分时，罚款上限精确等于 `5 * t` 分（拒绝将高档恒定封顶于 25 万元的退化实现）；
3. 侵权未成立、合法来源豁免成立或相关事实未明（`nonExempt ≠ .established`）时，罚款上限精确为 `0`。 -/
theorem art60_non_exempt_fine_ceiling_exact (sched : DaySchedule) (f : Art60AdminFacts) :
    (f.infringementEstablished = .established → f.innocentLawfulSourceWithSupplier = .negated →
      f.turnoverFen = none → (art60AdminEnforcement.expected sched f).fineCeilingFen = 25000000) ∧
    (f.infringementEstablished = .established → f.innocentLawfulSourceWithSupplier = .negated →
      ∀ t : Nat, f.turnoverFen = some t → t < 5000000 →
        (art60AdminEnforcement.expected sched f).fineCeilingFen = 25000000) ∧
    (f.infringementEstablished = .established → f.innocentLawfulSourceWithSupplier = .negated →
      ∀ t : Nat, f.turnoverFen = some t → 5000000 ≤ t →
        (art60AdminEnforcement.expected sched f).fineCeilingFen = 5 * t) ∧
    (f.infringementEstablished.and f.innocentLawfulSourceWithSupplier.not ≠ .established →
      (art60AdminEnforcement.expected sched f).fineCeilingFen = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hInf hNonEx hNone
    simp [art60AdminEnforcement, hInf, hNonEx, hNone, FactStatus.not, FactStatus.and]
  · intro hInf hNonEx t hSome hlt
    have hnot : ¬ (5000000 ≤ t) := by omega
    simp [art60AdminEnforcement, hInf, hNonEx, hSome, hnot, FactStatus.not, FactStatus.and]
  · intro hInf hNonEx t hSome hge
    simp [art60AdminEnforcement, hInf, hNonEx, hSome, hge, FactStatus.not, FactStatus.and]
  · intro hNe
    unfold art60AdminEnforcement
    dsimp only
    cases h : f.infringementEstablished.and f.innocentLawfulSourceWithSupplier.not
    · exact False.elim (hNe h)
    · rfl
    · rfl

/-- **第 60 条第 2 款全分量与从重处罚全称锁定定理**：
对任意日历 `sched` 与任意案件 `f`，精确锁定责令停止、没收销毁、从重处罚及民事起诉分量；
其中从重处罚输出恒等于 `nonExempt ∧ (五年内前次侵权 ∨ 其他严重情节)`，
且从重处罚成立当且仅当侵权成立、不适用合法来源例外，并满足公历五年内至少一次前科或其他严重情节；
无过错合法来源销售者即使存在前科或其他严重情节亦不触发没收销毁、罚款与本款从重处罚。 -/
theorem art60_aggravated_penalty_exact (sched : DaySchedule) (f : Art60AdminFacts) :
    let nonExempt := f.infringementEstablished.and f.innocentLawfulSourceWithSupplier.not
    let recidivismInFiveYears : FactStatus := match f.priorInfringementDay with
      | none => .negated
      | some prev =>
        (withinCalendarPeriod sched prev f.currentInfringementDay (.years 5) f.recidivismClock).and
          (FactStatus.ofBool (decide (1 ≤ f.priorOffenseCountInFiveYears)))
    let res := art60AdminEnforcement.expected sched f
    res.orderStopInfringement = f.infringementEstablished ∧
    res.confiscateAndDestroy = nonExempt ∧
    res.aggravatedPenaltyRequired = nonExempt.and (recidivismInFiveYears.or f.otherSeriousCircumstances) ∧
    res.civilDamagesSuitAvailable = f.infringementEstablished ∧
    (res.aggravatedPenaltyRequired = .established ↔
      f.infringementEstablished = .established ∧
      f.innocentLawfulSourceWithSupplier = .negated ∧
      ((∃ prev : Ymd, f.priorInfringementDay = some prev ∧
          withinCalendarPeriod sched prev f.currentInfringementDay (.years 5) f.recidivismClock = .established ∧
          1 ≤ f.priorOffenseCountInFiveYears) ∨
        f.otherSeriousCircumstances = .established)) ∧
    (f.infringementEstablished = .established → f.innocentLawfulSourceWithSupplier = .established →
      res.orderStopInfringement = .established ∧
      res.confiscateAndDestroy = .negated ∧
      res.fineCeilingFen = 0 ∧
      res.aggravatedPenaltyRequired = .negated) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · have hOr : ∀ a b : FactStatus, a.or b = .established ↔ a = .established ∨ b = .established := by
      intro a b; cases a <;> cases b <;> decide
    have hNot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
      intro a; cases a <;> decide
    have hBool : ∀ b : Bool, FactStatus.ofBool b = .established ↔ b = true := by
      intro b; cases b <;> decide
    simp only [art60AdminEnforcement, FactStatus.and_eq_established_iff, hOr, hNot]
    constructor
    · intro ⟨⟨hInf, hNonEx⟩, hAgg⟩
      refine ⟨hInf, hNonEx, ?_⟩
      cases hAgg with
      | inl hRec =>
        cases hPrev : f.priorInfringementDay with
        | none =>
          rw [hPrev] at hRec
          cases hRec
        | some prev =>
          rw [hPrev] at hRec
          simp only [FactStatus.and_eq_established_iff, hBool, decide_eq_true_eq] at hRec
          exact Or.inl ⟨prev, rfl, hRec.1, hRec.2⟩
      | inr hSer => exact Or.inr hSer
    · intro ⟨hInf, hNonEx, hAgg⟩
      refine ⟨⟨hInf, hNonEx⟩, ?_⟩
      cases hAgg with
      | inl hRec =>
        rcases hRec with ⟨prev, hPrev, hWithin, hCnt⟩
        left
        rw [hPrev]
        simp only [FactStatus.and_eq_established_iff, hBool, decide_eq_true_eq]
        exact ⟨hWithin, hCnt⟩
      | inr hSer => exact Or.inr hSer
  · intro hInf hExempt
    simp [art60AdminEnforcement, hInf, hExempt, FactStatus.not, FactStatus.and]

/-- **第 60 条第 2 款典型场景复验定理（含 60,000 元五倍上限与从重/合法来源对照）**：
以全工作日历与 2025-01-01 为当次日期，核验：
① 49,999.99 元与 50,000 元上限均为 250,000 元且无加重情形时不从重；
② 60,000 元上限为 300,000 元（30,000,000 分，拒绝恒定 250,000 元封顶）；
③ 另有其他严重情节或五年内有前次侵权时均触发从重（拒绝恒关闭从重）；
④ 无过错合法来源销售者即使有其他严重情节仍仅停售，免没收、免罚款、免从重。 -/
theorem art60_review_scenarios_verified :
    let allWork : DaySchedule := fun _ => .workday
    let d : Ymd := ⟨2025, 1, 1⟩
    let c49999 : Art60AdminFacts := ⟨.established, .negated, some 4999999, none, d, none, 0, .negated⟩
    let c50000 : Art60AdminFacts := ⟨.established, .negated, some 5000000, none, d, none, 0, .negated⟩
    let c60000 : Art60AdminFacts := ⟨.established, .negated, some 6000000, none, d, none, 0, .negated⟩
    let cSerious : Art60AdminFacts := ⟨.established, .negated, some 6000000, none, d, none, 0, .established⟩
    let cRecid : Art60AdminFacts :=
      ⟨.established, .negated, some 6000000, some ⟨2021, 1, 1⟩, d, some (600, 1440), 1, .negated⟩
    let cLawfulSource : Art60AdminFacts :=
      ⟨.established, .established, some 6000000, some ⟨2021, 1, 1⟩, d, some (600, 1440), 1, .established⟩
    (art60AdminEnforcement.expected allWork c49999).fineCeilingFen = 25000000 ∧
    (art60AdminEnforcement.expected allWork c50000).fineCeilingFen = 25000000 ∧
    (art60AdminEnforcement.expected allWork c60000).fineCeilingFen = 30000000 ∧
    (art60AdminEnforcement.expected allWork c60000).aggravatedPenaltyRequired = .negated ∧
    (art60AdminEnforcement.expected allWork cSerious).aggravatedPenaltyRequired = .established ∧
    (art60AdminEnforcement.expected allWork cRecid).aggravatedPenaltyRequired = .established ∧
    (art60AdminEnforcement.expected allWork cLawfulSource).orderStopInfringement = .established ∧
    (art60AdminEnforcement.expected allWork cLawfulSource).confiscateAndDestroy = .negated ∧
    (art60AdminEnforcement.expected allWork cLawfulSource).fineCeilingFen = 0 ∧
    (art60AdminEnforcement.expected allWork cLawfulSource).aggravatedPenaltyRequired = .negated := by
  decide

/-- 第 61 条：行政查处职权及涉嫌犯罪及时移送司法机关义务。 -/
@[legal_model] def art61AdminInvestigateAndCriminalReferral :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := family.source .v2019 61 "1"
       "对侵犯注册商标专用权的行为，工商行政管理部门有权依法查处；涉嫌犯罪的，应当及时移送司法机关依法处理。"
     methods := [.literal]
     conclusion := "首项存在侵权行为即具依法查处权；次项涉嫌犯罪时必须及时移送司法机关，不得以罚代刑。"
     scopeNote := "仅刻画查处权与刑行移送义务，具体立案追诉标准依刑法及司法解释另核。"
     externalFacts := ["是否存在侵犯注册商标专用权行为，以及是否涉嫌犯罪。"] },
   fun infringementExists suspectedCrime =>
     (infringementExists, infringementExists.and suspectedCrime)⟩

theorem art61_suspected_crime_requires_referral :
    art61AdminInvestigateAndCriminalReferral.expected .established .established =
      (.established, .established) := rfl

/-- 第 61 条双分量全称等式：对任意侵权与涉罪状态精确锁定查处权与及时移送司法机关义务。 -/
theorem art61_investigate_and_referral_eq (infringementExists suspectedCrime : FactStatus) :
    art61AdminInvestigateAndCriminalReferral.expected infringementExists suspectedCrime =
      (infringementExists, infringementExists.and suspectedCrime) := rfl

/-- 第 62 条第 1 款县级以上市场监管部门的四项法定调查检查职权。 -/
@[legal_model, legal_non_action] inductive Art62Power where
  | questionPartiesAndInvestigate
  | inspectAndCopyContractsInvoicesBooks
  | onSiteInspectionOfSuspectedPremises
  | inspectItemsAndSealOrSeizeInfringingEvidence
  deriving DecidableEq, Repr

@[legal_model] def art62InvestigationPowers : LegalModel (List Art62Power) :=
  ⟨{ source := family.source .v2019 62 "1"
       "县级以上工商行政管理部门根据已经取得的违法嫌疑证据或者举报，对涉嫌侵犯他人注册商标专用权的行为进行查处时，可以行使下列职权："
     supporting := [
       ⟨family.source .v2019 62 "1.1"
         "（一）询问有关当事人，调查与侵犯他人注册商标专用权有关的情况；",
        .relatedProvision, "第1项"⟩,
       ⟨family.source .v2019 62 "1.2"
         "（二）查阅、复制当事人与侵权活动有关的合同、发票、账簿以及其他有关资料；",
        .relatedProvision, "第2项"⟩,
       ⟨family.source .v2019 62 "1.3"
         "（三）对当事人涉嫌从事侵犯他人注册商标专用权活动的场所实施现场检查；",
        .relatedProvision, "第3项"⟩,
       ⟨family.source .v2019 62 "1.4"
         "（四）检查与侵权活动有关的物品；对有证据证明是侵犯他人注册商标专用权的物品，可以查封或者扣押。",
        .relatedProvision, "第4项"⟩]
     methods := [.literal]
     conclusion := "县级以上执法部门依据既有嫌疑证据或举报可行使询问调查、查阅复制资料、现场检查、检查物品及对有证据证明属侵权的物品查封扣押四项职权。"
     scopeNote := "第4项查封扣押须以“有证据证明是侵犯他人注册商标专用权的物品”为前提，严格高于一般检查门槛。"
     externalFacts := ["执法部门层级、是否已取得违法嫌疑证据或举报、是否具备查封扣押证据。"] },
   [.questionPartiesAndInvestigate, .inspectAndCopyContractsInvoicesBooks,
    .onSiteInspectionOfSuspectedPremises, .inspectItemsAndSealOrSeizeInfringingEvidence]⟩

@[legal_model] def art62InvestigationPowersMapping :
    LegalModel.EnumerationMapping art62InvestigationPowers :=
  { entries := [
      ("询问有关当事人", [.questionPartiesAndInvestigate]),
      ("查阅、复制", [.inspectAndCopyContractsInvoicesBooks]),
      ("实施现场检查", [.onSiteInspectionOfSuspectedPremises]),
      ("查封或者扣押", [.inspectItemsAndSealOrSeizeInfringingEvidence])] }

/-- 第 62 条第 1–3 款：职权行使前置条件、查封扣押加重门槛、当事人配合义务与案件中止/恢复查处。 -/
@[legal_model] structure Art62Facts where
  countyLevelOrAbove : FactStatus
  hasSuspicionEvidenceOrReport : FactStatus
  hasEvidenceItemIsInfringing : FactStatus
  ownershipDisputeOrConcurrentSuit : FactStatus
  suspensionCauseCleared : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art62Outcome where
  generalPowersAuthorized : FactStatus
  sealOrSeizeAuthorized : FactStatus
  partyMustCooperate : FactStatus
  maySuspendInvestigation : FactStatus
  mustResumeOrTerminate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art62InvestigationRule : LegalModel (Art62Facts → Art62Outcome) :=
  ⟨{ source := family.source .v2019 62 "1"
       "县级以上工商行政管理部门根据已经取得的违法嫌疑证据或者举报，对涉嫌侵犯他人注册商标专用权的行为进行查处时，可以行使下列职权："
     supporting := [
       ⟨family.source .v2019 62 "1.4"
         "（四）检查与侵权活动有关的物品；对有证据证明是侵犯他人注册商标专用权的物品，可以查封或者扣押。",
        .relatedProvision, "查封扣押的证据门槛。"⟩,
       ⟨family.source .v2019 62 "2"
         "工商行政管理部门依法行使前款规定的职权时，当事人应当予以协助、配合，不得拒绝、阻挠。",
        .relatedProvision, "第62条第2款当事人配合义务。"⟩,
       ⟨family.source .v2019 62 "3"
         "在查处商标侵权案件过程中，对商标权属存在争议或者权利人同时向人民法院提起商标侵权诉讼的，工商行政管理部门可以中止案件的查处。中止原因消除后，应当恢复或者终结案件查处程序。",
        .relatedProvision, "第62条第3款中止查处与原因消除后恢复/终结规则。"⟩]
     methods := [.literal, .systematic]
     conclusion := "须属县级以上执法部门且已有违法嫌疑证据或举报方可行使一般调查权并触发当事人配合义务；查封扣押另需具备涉案物品系侵权物品之证据；存权属争议或并案诉讼可中止，原因消除后应当恢复或终结。"
     scopeNote := "不包含查封扣押期限及文书送达等行政强制法通用程序。"
     externalFacts := ["部门行政层级、违法嫌疑证据或举报、侵权物品证据、权属争议/并案诉讼及中止原因消除状态。"] },
   fun f =>
     let gen := f.countyLevelOrAbove.and f.hasSuspicionEvidenceOrReport
     let seize := gen.and f.hasEvidenceItemIsInfringing
     let susp := gen.and f.ownershipDisputeOrConcurrentSuit
     let resume := susp.and f.suspensionCauseCleared
     ⟨gen, seize, gen, susp, resume⟩⟩

theorem art62_seizure_requires_infringing_evidence (f : Art62Facts)
    (h : f.hasEvidenceItemIsInfringing = .negated) :
    (art62InvestigationRule.expected f).sealOrSeizeAuthorized = .negated := by
  simp [art62InvestigationRule, h, fact_and_negated]

/-! ## 第 63 条 + 法释〔2026〕7 号第 8、12 条：赔偿顺位、惩罚性赔偿双分歧与假冒销毁禁回流 -/

/-- 第 63 条第 1–3 款赔偿计算输入（金额统一用人民币整数“分”表示）。 -/
@[legal_model] structure Art63DamagesCase where
  actualLossFen : Option Nat
  infringerProfitFen : Option Nat
  licenseMultipleFen : Option Nat
  reasonableExpensesFen : Nat
  malicious : FactStatus
  seriousCircumstances : FactStatus
  /-- 惩罚性赔偿倍数（法定整数区间 `1..5`；非整数倍数可扩展至有理数）。 -/
  multiplier : Nat
  /-- 法定赔偿酌定额（仅在三项基数均难以确定时启用，上限 500 万元 = 500,000,000 分）。 -/
  statutoryAwardFen : Nat
  /-- 第 63 条第 2 款：权利人已尽力举证且账簿资料主要由侵权人掌握，侵权人拒不提供或提供虚假资料。 -/
  evidentiaryObstruction : FactStatus
  deriving DecidableEq, Repr

/-- 第 63 条第 1 款严格法定顺位选取赔偿计算基数：实际损失 → 侵权获利 → 许可使用费合理倍数；三者皆无则返回 `none`（转入第 3 款法定赔偿）。 -/
@[legal_model] def art63BaseWaterfallFen : LegalModel (Art63DamagesCase → Option Nat) :=
  ⟨{ source := family.source .v2019 63 "1"
       "侵犯商标专用权的赔偿数额，按照权利人因被侵权所受到的实际损失确定；实际损失难以确定的，可以按照侵权人因侵权所获得的利益确定；权利人的损失或者侵权人获得的利益难以确定的，参照该商标许可使用费的倍数合理确定。对恶意侵犯商标专用权，情节严重的，可以在按照上述方法确定数额的一倍以上五倍以下确定赔偿数额。赔偿数额应当包括权利人为制止侵权行为所支付的合理开支。"
     supporting := [
       ⟨family.source .v2019 63 "2"
         "人民法院为确定赔偿数额，在权利人已经尽力举证，而与侵权行为相关的账簿、资料主要由侵权人掌握的情况下，可以责令侵权人提供与侵权行为相关的账簿、资料；侵权人不提供或者提供虚假的账簿、资料的，人民法院可以参考权利人的主张和提供的证据判定赔偿数额。",
        .relatedProvision, "第63条第2款举证妨碍倒置规则。"⟩,
       ⟨family.source .v2019 63 "3"
         "权利人因被侵权所受到的实际损失、侵权人因侵权所获得的利益、注册商标许可使用费难以确定的，由人民法院根据侵权行为的情节判决给予五百万元以下的赔偿。",
        .relatedProvision, "第63条第3款三项基数均难以确定时适用500万元以下法定赔偿。"⟩,
       ⟨{ provision := ⟨.registered "ip_punitive_interp", "2026-04-07", 8, "3"⟩
          quotation := "法定赔偿数额不能作为惩罚性赔偿的计算基数。" },
        .authoritativeInterpretation, "司法解释明确法定赔偿不得作为惩罚性赔偿计算基数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "严格按“实际损失 → 侵权获利 → 许可费合理倍数”三阶顺位确定计算基数；三者均难以确定时无惩罚性赔偿基数，只能转入第63条第3款500万元以下法定赔偿。"
     scopeNote := "举证妨碍成立时，法院可参考权利人主张与证据确定实际损失或获利基数，仍按上述顺位输入。"
     assumptions := ["金额以整数“分”为单位；`none` 表示该项难以确定。"]
     externalFacts := ["实际损失、侵权获利、许可费倍数是否可确定及具体数额。"] },
   fun c =>
     match c.actualLossFen with
     | some loss => some loss
     | none =>
       match c.infringerProfitFen with
       | some profit => some profit
       | none => c.licenseMultipleFen⟩

/-- 读法 A 输出类型：现行最高法司法解释口径（合理开支不入基数，总额最高 5 倍基数另加开支）。 -/
@[legal_model] structure Art63ExclusiveAward where
  totalFen : Option Nat
  deriving DecidableEq, Repr

/-- 读法 A（现行最高法司法解释口径，`ip_punitive_interp` 第 8 条第 1 款 + 第 12 条）：
计算基数不包括合理开支，惩罚性赔偿总额最高为计算基数的 5 倍（即 `m * base`），合理开支在总额之外另行计算（`m * base + reasonableExpenses`）。 -/
@[legal_model] def art63TotalExclusiveExpenses : LegalModel (Art63DamagesCase → Art63ExclusiveAward) :=
  ⟨{ source := family.source .v2019 63 "1"
       "侵犯商标专用权的赔偿数额，按照权利人因被侵权所受到的实际损失确定；实际损失难以确定的，可以按照侵权人因侵权所获得的利益确定；权利人的损失或者侵权人获得的利益难以确定的，参照该商标许可使用费的倍数合理确定。对恶意侵犯商标专用权，情节严重的，可以在按照上述方法确定数额的一倍以上五倍以下确定赔偿数额。赔偿数额应当包括权利人为制止侵权行为所支付的合理开支。"
     supporting := [
       ⟨{ provision := ⟨.registered "ip_punitive_interp", "2026-04-07", 8, "1"⟩
          quotation := "人民法院确定惩罚性赔偿数额时，应当分别依照相关法律，以原告实际损失数额、被告违法所得数额或者因侵权所获得的利益作为计算基数。计算基数不包括原告为制止侵权所支付的合理开支。法律另有规定的，依照其规定。" },
        .authoritativeInterpretation, "法释〔2026〕7号第8条第1款明确计算基数不包括合理开支。"⟩,
       ⟨{ provision := ⟨.registered "ip_punitive_interp", "2026-04-07", 12, "1"⟩
          quotation := "人民法院适用惩罚性赔偿确定的赔偿数额总额，最高为计算基数的五倍。权利人为制止侵权行为所支付的合理开支在该总额之外另行计算。" },
        .authoritativeInterpretation, "法释〔2026〕7号第12条明确总额最高为基数五倍且合理开支另行计算。"⟩]
     methods := [.literal, .systematic]
     conclusion := "有可计算基数且构成恶意+情节严重（倍数 m∈[1,5]）时，总额为 m * base + reasonableExpenses；无惩罚性要件时为 base + reasonableExpenses；无基数时若法定赔偿≤500万元则返回法定赔偿额。"
     scopeNote := "反映2026-05-01起施行的法释〔2026〕7号（承继法释〔2021〕4号）权威司法解释口径。"
     externalFacts := ["计算基数、合理开支、恶意与情节严重认定、裁量倍数或法定赔偿数额。"] },
   fun c =>
     ⟨match art63BaseWaterfallFen.expected c with
     | some base =>
       match c.malicious.and c.seriousCircumstances with
       | .established =>
         if 1 ≤ c.multiplier && c.multiplier ≤ 5 then
           some (c.multiplier * base + c.reasonableExpensesFen)
         else none
       | .negated => some (base + c.reasonableExpensesFen)
       | .undetermined => none
     | none =>
       if c.statutoryAwardFen ≤ 500000000 then some c.statutoryAwardFen else none⟩⟩

/-- 读法 B 输出类型：竞争性文义含开支基数读法（`m * (base + reasonableExpenses)`）。 -/
@[legal_model] structure Art63InclusiveAward where
  totalFen : Option Nat
  deriving DecidableEq, Repr

/-- 读法 B（竞争性文义含开支基数读法，用于对照解释分歧）：
若按第 63 条第 1 款末句将“合理开支”并入前句赔偿数额后再乘以 `m ∈ [1, 5]`，则得出 `m * (base + reasonableExpenses)`。 -/
@[legal_model] def art63TotalInclusiveExpenses : LegalModel (Art63DamagesCase → Art63InclusiveAward) :=
  ⟨{ source := family.source .v2019 63 "1"
       "侵犯商标专用权的赔偿数额，按照权利人因被侵权所受到的实际损失确定；实际损失难以确定的，可以按照侵权人因侵权所获得的利益确定；权利人的损失或者侵权人获得的利益难以确定的，参照该商标许可使用费的倍数合理确定。对恶意侵犯商标专用权，情节严重的，可以在按照上述方法确定数额的一倍以上五倍以下确定赔偿数额。赔偿数额应当包括权利人为制止侵权行为所支付的合理开支。"
     methods := [.literal]
     conclusion := "对照性文义读法：将合理开支并入计算基数后一并适用 1 至 5 倍惩罚性倍数，即 m * (base + reasonableExpenses)。"
     scopeNote := "该读法在2021年及2026年最高法惩罚性赔偿司法解释施行后已被有权解释排除（supersededByAuthority），保留作纯内核多解释分歧对照。"
     externalFacts := ["计算基数、合理开支、恶意与情节严重认定及倍数。"] },
   fun c =>
     ⟨match art63BaseWaterfallFen.expected c with
     | some base =>
       match c.malicious.and c.seriousCircumstances with
       | .established =>
         if 1 ≤ c.multiplier && c.multiplier ≤ 5 then
           some (c.multiplier * (base + c.reasonableExpensesFen))
         else none
       | .negated => some (base + c.reasonableExpensesFen)
       | .undetermined => none
     | none =>
       if c.statutoryAwardFen ≤ 500000000 then some c.statutoryAwardFen else none⟩⟩

/-- 读法 C 输出类型：竞争性附加倍读法（`(m + 1) * base + reasonableExpenses`）。 -/
@[legal_model] structure Art63AdditiveAward where
  totalFen : Option Nat
  deriving DecidableEq, Repr

/-- 读法 C（竞争性附加倍读法：将 1 至 5 倍理解为在填平赔偿 `base` 之外另加 `m * base`，总额为 `(m + 1) * base + reasonableExpenses`）。 -/
@[legal_model] def art63TotalAdditiveReading : LegalModel (Art63DamagesCase → Art63AdditiveAward) :=
  ⟨{ source := family.source .v2019 63 "1"
       "侵犯商标专用权的赔偿数额，按照权利人因被侵权所受到的实际损失确定；实际损失难以确定的，可以按照侵权人因侵权所获得的利益确定；权利人的损失或者侵权人获得的利益难以确定的，参照该商标许可使用费的倍数合理确定。对恶意侵犯商标专用权，情节严重的，可以在按照上述方法确定数额的一倍以上五倍以下确定赔偿数额。赔偿数额应当包括权利人为制止侵权行为所支付的合理开支。"
     methods := [.purposive, .systematic]
     conclusion := "对照性附加倍读法：在1倍填平赔偿之外叠加1至5倍惩罚性赔偿（总额2至6倍基数加合理开支），避免 m=1 退化为无惩罚，但在 m=5 时达 6 倍基数，与法释〔2026〕7号第12条“总额最高为基数五倍”相抵触。"
     scopeNote := "保留作学理与司法实践演进中的竞争解释分歧见证，不冒充现行有权解释。"
     externalFacts := ["计算基数、合理开支、恶意与情节严重认定及倍数。"] },
   fun c =>
     ⟨match art63BaseWaterfallFen.expected c with
     | some base =>
       match c.malicious.and c.seriousCircumstances with
       | .established =>
         if 1 ≤ c.multiplier && c.multiplier ≤ 5 then
           some ((c.multiplier + 1) * base + c.reasonableExpensesFen)
         else none
       | .negated => some (base + c.reasonableExpensesFen)
       | .undetermined => none
     | none =>
       if c.statutoryAwardFen ≤ 500000000 then some c.statutoryAwardFen else none⟩⟩

/-- **纯内核多解释分歧定理 1（合理开支是否计入惩罚基数）**：
在共同适用域（存在正基数、合理开支 > 0、恶意且情节严重、`2 ≤ m ≤ 5`）上，
现行司法解释口径（`art63TotalExclusiveExpenses`）与文义含开支读法（`art63TotalInclusiveExpenses`）
在是否超过 `m * base + reasonableExpenses` 上严格构成 `CnLaw.Interpretation.DisagreeOn`，
精确差额为 `(m - 1) * reasonableExpenses`。 -/
theorem art63_expenses_base_disagree_on :
    DisagreeOn
      (fun c : Art63DamagesCase =>
        (art63BaseWaterfallFen.expected c).isSome = true ∧
        c.reasonableExpensesFen > 0 ∧
        c.malicious = .established ∧ c.seriousCircumstances = .established ∧
        2 ≤ c.multiplier ∧ c.multiplier ≤ 5)
      (fun c => (art63TotalExclusiveExpenses.expected c).totalFen.any
        (fun tot => decide (tot > c.multiplier * (art63BaseWaterfallFen.expected c).getD 0 + c.reasonableExpensesFen)))
      (fun c => (art63TotalInclusiveExpenses.expected c).totalFen.any
        (fun tot => decide (tot > c.multiplier * (art63BaseWaterfallFen.expected c).getD 0 + c.reasonableExpensesFen))) := by
  refine ⟨{ actualLossFen := some 10000000
            infringerProfitFen := none
            licenseMultipleFen := none
            reasonableExpensesFen := 2000000
            malicious := .established
            seriousCircumstances := .established
            multiplier := 3
            statutoryAwardFen := 0
            evidentiaryObstruction := .negated }, ?_, ?_⟩
  · decide
  · right
    decide

/-- **纯内核下限退化与上限分歧定理 2（第 63 条第 1 款 `1..5` 总倍 vs 附加倍）**：
1. 在现行法释〔2026〕7 号第 12 条“总额最高为基数五倍”口径下，当倍数取法定下限 `m = 1` 时，
   恶意且情节严重的惩罚性赔偿总额（`1 * base + exp`）与非恶意普通填平赔偿（`base + exp`）完全相等，零惩罚增量；
2. 当倍数取法定上限 `m = 5` 时，总倍口径（`5 * base + exp`）与附加倍口径（`6 * base + exp`）在是否超过 `5 * base + exp` 上严格构成 `DisagreeOn`！ -/
theorem art63_total_vs_additive_floor_degeneracy_and_disagree :
    (∀ base exp : Nat,
      let malCase : Art63DamagesCase :=
        ⟨some base, none, none, exp, .established, .established, 1, 0, .negated⟩
      let ordCase : Art63DamagesCase :=
        ⟨some base, none, none, exp, .negated, .negated, 1, 0, .negated⟩
      art63TotalExclusiveExpenses.expected malCase = art63TotalExclusiveExpenses.expected ordCase) ∧
    DisagreeOn
      (fun c : Art63DamagesCase =>
        (art63BaseWaterfallFen.expected c).isSome = true ∧
        c.malicious = .established ∧ c.seriousCircumstances = .established ∧
        c.multiplier = 5)
      (fun c => (art63TotalExclusiveExpenses.expected c).totalFen.any
        (fun tot => decide (tot > 5 * (art63BaseWaterfallFen.expected c).getD 0 + c.reasonableExpensesFen)))
      (fun c => (art63TotalAdditiveReading.expected c).totalFen.any
        (fun tot => decide (tot > 5 * (art63BaseWaterfallFen.expected c).getD 0 + c.reasonableExpensesFen))) := by
  constructor
  · intro base exp
    simp [art63TotalExclusiveExpenses, art63BaseWaterfallFen, FactStatus.and]
  · refine ⟨{ actualLossFen := some 10000000
              infringerProfitFen := none
              licenseMultipleFen := none
              reasonableExpensesFen := 1000000
              malicious := .established
              seriousCircumstances := .established
              multiplier := 5
              statutoryAwardFen := 0
              evidentiaryObstruction := .negated }, ?_, ?_⟩
    · decide
    · right
      decide

/-- 第 63 条第 4、5 款：假冒注册商标商品及主要制造材料工具无偿销毁规则，以及绝对禁止仅去除假冒商标后进入商业渠道。 -/
@[legal_model] structure Art63DestructionOutcome where
  destroyCounterfeitGoods : FactStatus
  destroyMaterialsToolsNoComp : FactStatus
  banMaterialsToolsFromCommerceNoComp : FactStatus
  reentryAfterStrippingMarkBarred : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art63CounterfeitDestructionRule :
    LegalModel (FactStatus → FactStatus → FactStatus → Art63DestructionOutcome) :=
  ⟨{ source := family.source .v2019 63 "4"
       "人民法院审理商标纠纷案件，应权利人请求，对属于假冒注册商标的商品，除特殊情况外，责令销毁；对主要用于制造假冒注册商标的商品的材料、工具，责令销毁，且不予补偿；或者在特殊情况下，责令禁止前述材料、工具进入商业渠道，且不予补偿。"
     supporting := [
       ⟨family.source .v2019 63 "5"
         "假冒注册商标的商品不得在仅去除假冒注册商标后进入商业渠道。",
        .relatedProvision, "第63条第5款绝对禁止假冒商品仅去标后回流商业渠道。"⟩]
     methods := [.literal]
     conclusion := "权利人请求且无特殊情况时责令销毁假冒商品及主要材料工具（不予补偿）；特殊情况下可对材料工具改为禁入商业渠道（仍不予补偿）；假冒商品绝对禁止仅去除假冒商标后进入商业渠道。"
     scopeNote := "仅针对假冒注册商标商品及其主要制造材料工具，普通近似混淆商品的处置另依个案裁量。"
     externalFacts := ["权利人是否提出请求、涉案商品是否属假冒注册商标商品、是否存在法定特殊情况。"] },
   fun holderRequested isCounterfeitGoods specialCircumstances =>
     let req := holderRequested.and isCounterfeitGoods
     ⟨req.and specialCircumstances.not,
      req.and specialCircumstances.not,
      req.and specialCircumstances,
      isCounterfeitGoods⟩⟩

theorem art63_stripped_counterfeit_reentry_always_barred (req spec : FactStatus) :
    (art63CounterfeitDestructionRule.expected req .established spec).reentryAfterStrippingMarkBarred =
      .established := rfl

/-! ## 第 64 条：三年未使用免赔抗辩（与第 49 条制度差异证明）与合法来源免赔抗辩 -/

/-- 第 64 条民事免赔抗辩输入。 -/
@[legal_model] structure Art64DefenseFacts where
  /-- 被控侵权人提出权利人未使用注册商标抗辩。 -/
  nonUseDefenseRaised : FactStatus
  /-- 权利人此前三年内存在实际使用证据（由 `TimePeriod` 精确核定日期是否在起诉前 3 个自然年内）。 -/
  actualUseDay : Option Ymd
  lawsuitFilingDay : Ymd
  useClock : Option (Nat × Nat)
  /-- 权利人能否证明因侵权行为受到其他损失。 -/
  provedOtherLoss : FactStatus
  /-- 注册是否已满 3 年、是否存在不使用的正当理由（用于显性证出第 64 条第 1 款与第 49 条第 2 款的文本差异）。 -/
  registeredUnderThreeYears : FactStatus
  hadJustCauseForNonUse : FactStatus
  /-- 第 64 条第 2 款：销售不知道是侵权商品、证明合法取得并说明提供者。 -/
  sellerUnawareOfInfringement : FactStatus
  provedLawfulAcquisition : FactStatus
  identifiedSupplier : FactStatus
  deriving Repr

/-- 第 64 条输出：免除民事赔偿责任 vs. 停止侵权责任仍存续。 -/
@[legal_model] structure Art64Outcome where
  exemptByArt64_1NonUse : FactStatus
  exemptByArt64_2LawfulSource : FactStatus
  exemptFromDamages : FactStatus
  injunctionRemainsUnaffected : FactStatus
  deriving DecidableEq, Repr

/-- 第 64 条第 1、2 款：忠实按法条原文建模三年未使用免赔与合法来源免赔（不擅自补加第 64 条原文未写的正当理由或新注册宽限期）。 -/
@[legal_model] def art64DamagesDefenses :
    LegalModel (DaySchedule → Art64DefenseFacts → Art64Outcome) :=
  ⟨{ source := family.source .v2019 64 "1"
       "注册商标专用权人请求赔偿，被控侵权人以注册商标专用权人未使用注册商标提出抗辩的，人民法院可以要求注册商标专用权人提供此前三年内实际使用该注册商标的证据。注册商标专用权人不能证明此前三年内实际使用过该注册商标，也不能证明因侵权行为受到其他损失的，被控侵权人不承担赔偿责任。"
     supporting := [
       ⟨family.source .v2019 64 "2"
         "销售不知道是侵犯注册商标专用权的商品，能证明该商品是自己合法取得并说明提供者的，不承担赔偿责任。",
        .relatedProvision, "第64条第2款规定无过错合法来源销售者免赔抗辩。"⟩,
       ⟨{ provision := ⟨.pending "trademark-implementation-2014" "中华人民共和国商标法实施条例", "2014-05-01", 12, "1"⟩
          quotation := "除本条第二款规定的情形外，商标法和本条例规定的各种期限开始的当日不计算在期限内。期限以年或者月计算的，以期限最后一月的相应日为期限届满日；该月无相应日的，以该月最后一日为期限届满日；期限届满日是节假日的，以节假日后的第一个工作日为期限届满日。" }, .companionNorm, "此前三年内按公历3年精确计算，不折算1095天。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第1款要求在抗辩提出后，权利人既不能证明此前3个自然年内实际使用，也不能证明因侵权受到其他损失时免赔；第2款无过错销售者证明合法取得并说明提供者时免赔；二者均仅免除赔偿责任，不免除停止侵权责任。"
     scopeNote := "遵守反隐藏冲突铁律：与第49条第2款及实施条例第66条第3款不同，第64条第1款原文未明文写入“注册满三年”前提与“正当理由”例外，模型如实呈现该规范空白（interpretiveGap）供法学复核；合理维权开支是否随赔偿责任一并免除在司法实践中亦存分歧，另核。"
     externalFacts := ["法定工作日历、起诉日、实际使用日、其他损失证明、销售者主观明知状态、合法取得证据与提供者信息。"] },
   fun sched f =>
     let provedUseIn3Y : FactStatus := match f.actualUseDay with
       | none => FactStatus.negated
       | some uDay => withinCalendarPeriod sched uDay f.lawsuitFilingDay (.years 3) f.useClock
     let ex1 := f.nonUseDefenseRaised.and (provedUseIn3Y.not.and f.provedOtherLoss.not)
     let ex2 := f.sellerUnawareOfInfringement.and
       (f.provedLawfulAcquisition.and f.identifiedSupplier)
     ⟨ex1, ex2, ex1.or ex2, .established⟩⟩

/-- **非平凡跨条规范空白定理（第 64 条第 1 款 vs 第 49 条第 2 款）**：
即使商标注册尚未满三年（受实施条例第 66 条第 3 款保护而不得被撤三）且存在不使用的正当理由（受第 49 条第 2 款豁免），
按第 64 条第 1 款字面规则，只要权利人未能证明此前三年内实际使用且未能证明其他损失，被控侵权人仍获免赔（但仍须停止侵权）。 -/
theorem art64_literal_text_lacks_new_registration_and_just_cause_carveout :
    let allWork : DaySchedule := fun _ => .workday
    let f : Art64DefenseFacts :=
      { nonUseDefenseRaised := .established
        actualUseDay := none
        lawsuitFilingDay := ⟨2025, 6, 1⟩
        useClock := some (600, 1440)
        provedOtherLoss := .negated
        registeredUnderThreeYears := .established
        hadJustCauseForNonUse := .established
        sellerUnawareOfInfringement := .negated
        provedLawfulAcquisition := .negated
        identifiedSupplier := .negated }
    let res := art64DamagesDefenses.expected allWork f
    res.exemptByArt64_1NonUse = .established ∧
    res.exemptFromDamages = .established ∧
    res.injunctionRemainsUnaffected = .established := by
  decide

/-! ## 第 65、66、67 条：诉前保全与三类刑事责任 -/

/-- 第 65 条：诉前责令停止有关行为与财产保全要件。 -/
@[legal_model] def art65PreSuitInjunctionAndPropertyPreservation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 65 "1"
       "商标注册人或者利害关系人有证据证明他人正在实施或者即将实施侵犯其注册商标专用权的行为，如不及时制止将会使其合法权益受到难以弥补的损害的，可以依法在起诉前向人民法院申请采取责令停止有关行为和财产保全的措施。"
     methods := [.literal]
     conclusion := "须同时满足：主体为商标注册人或利害关系人、有证据证明正在实施或即将实施侵权、且不及时制止将致难以弥补的损害。"
     scopeNote := "诉前保全担保、48小时裁定与30日内起诉等具体程序依民事诉讼法及行为保全司法解释另核。"
     externalFacts := ["申请人身份、正在或即将实施侵权之证据、难以弥补损害紧迫性。"] },
   fun registrantOrInterested ongoingOrImminentProof irreparableHarmIfDelayed =>
     registrantOrInterested.and (ongoingOrImminentProof.and irreparableHarmIfDelayed)⟩

theorem art65_presuit_injunction_iff (s p h : FactStatus) :
    (art65PreSuitInjunctionAndPropertyPreservation.expected s p h = .established ↔
      s = .established ∧ p = .established ∧ h = .established) ∧
    (art65PreSuitInjunctionAndPropertyPreservation.expected s p h = .negated ↔
      s = .negated ∨ p = .negated ∨ h = .negated) := by
  cases s <;> cases p <;> cases h <;> decide

/-- 第 66 条：诉前证据保全要件。 -/
@[legal_model] def art66PreSuitEvidencePreservation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 66 "1"
       "为制止侵权行为，在证据可能灭失或者以后难以取得的情况下，商标注册人或者利害关系人可以依法在起诉前向人民法院申请保全证据。"
     methods := [.literal]
     conclusion := "须同时满足：为制止侵权行为、主体为商标注册人或利害关系人、且证据可能灭失或者以后难以取得。"
     scopeNote := "具体裁定与担保程序依民事诉讼法及知识产权证据规定另核。"
     externalFacts := ["是否系为制止侵权、申请人身份、证据是否可能灭失或以后难以取得。"] },
   fun toStopInfringement registrantOrInterested evidenceAtRisk =>
     toStopInfringement.and (registrantOrInterested.and evidenceAtRisk)⟩

theorem art66_evidence_preservation_iff (a b c : FactStatus) :
    (art66PreSuitEvidencePreservation.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (art66PreSuitEvidencePreservation.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第 67 条第 1–3 款：三类假冒商标犯罪均在赔偿被侵权人损失外依法追究刑事责任（刑民并行不替代）。 -/
@[legal_model] structure Art67CriminalFacts where
  counterfeitSameMarkSameGoods : FactStatus
  forgeOrSellCounterfeitLabels : FactStatus
  knowinglySellCounterfeitGoods : FactStatus
  reachesCriminalThreshold : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art67CriminalAndCivilCumulative :
    LegalModel (Art67CriminalFacts → FactStatus × FactStatus) :=
  ⟨{ source := family.source .v2019 67 "1"
       "未经商标注册人许可，在同一种商品上使用与其注册商标相同的商标，构成犯罪的，除赔偿被侵权人的损失外，依法追究刑事责任。"
     supporting := [
       ⟨family.source .v2019 67 "2"
         "伪造、擅自制造他人注册商标标识或者销售伪造、擅自制造的注册商标标识，构成犯罪的，除赔偿被侵权人的损失外，依法追究刑事责任。",
        .relatedProvision, "第67条第2款非法制造、销售非法制造的注册商标标识罪。"⟩,
       ⟨family.source .v2019 67 "3"
         "销售明知是假冒注册商标的商品，构成犯罪的，除赔偿被侵权人的损失外，依法追究刑事责任。",
        .relatedProvision, "第67条第3款销售假冒注册商标的商品罪。"⟩]
     methods := [.literal, .systematic]
     conclusion := "三类假冒商标行为达到犯罪门槛时，同时触发民事赔偿责任与刑事追责，刑事责任不免除民事赔偿。"
     scopeNote := "对应《刑法》第213、214、215条及两高知识产权刑事司法解释立案追诉数额标准。"
     externalFacts := ["三类假冒行为之一是否成立及是否达到刑法入罪标准。"] },
   fun f =>
     let act := f.counterfeitSameMarkSameGoods.or
       (f.forgeOrSellCounterfeitLabels.or f.knowinglySellCounterfeitGoods)
     let criminal := act.and f.reachesCriminalThreshold
     (act, criminal)⟩

theorem art67_criminal_liability_does_not_extinguish_civil_damages (f : Art67CriminalFacts)
    (h : (art67CriminalAndCivilCumulative.expected f).2 = .established) :
    (art67CriminalAndCivilCumulative.expected f).1 = .established := by
  unfold art67CriminalAndCivilCumulative at h ⊢
  dsimp only at h ⊢
  exact (FactStatus.and_eq_established_iff _ _).mp h |>.1

/-! ## 第 68 条 + 市场监管总局令第 17 号第 12 条：代理机构罚则与恶意申请罚款上限倒挂反例证明 -/

/-- 第 68 条第 1 款明列的三项商标代理机构违规行为。 -/
@[legal_model, legal_non_action] inductive Art68AgencyViolation where
  | forgeOrUseForgedLegalDocuments
  | defamePeersOrDisruptAgencyMarket
  | violateArt4OrArt19Para3Or4
  deriving DecidableEq, Repr

@[legal_model] def art68AgencyViolations : LegalModel (List Art68AgencyViolation) :=
  ⟨{ source := family.source .v2019 68 "1"
       "商标代理机构有下列行为之一的，由工商行政管理部门责令限期改正，给予警告，处一万元以上十万元以下的罚款；对直接负责的主管人员和其他直接责任人员给予警告，处五千元以上五万元以下的罚款；构成犯罪的，依法追究刑事责任："
     supporting := [
       ⟨family.source .v2019 68 "1.1"
         "（一）办理商标事宜过程中，伪造、变造或者使用伪造、变造的法律文件、印章、签名的；",
        .relatedProvision, "第1项"⟩,
       ⟨family.source .v2019 68 "1.2"
         "（二）以诋毁其他商标代理机构等手段招徕商标代理业务或者以其他不正当手段扰乱商标代理市场秩序的；",
        .relatedProvision, "第2项"⟩,
       ⟨family.source .v2019 68 "1.3"
         "（三）违反本法第四条、第十九条第三款和第四款规定的。",
        .relatedProvision, "第3项"⟩]
     methods := [.literal]
     conclusion := "第68条第1款列举伪造变造文件印章签名、诋毁招徕或不正当扰乱市场秩序、违反第4/19(3)/19(4)条三类商标代理机构违规行为。"
     scopeNote := "每项均触发机构与责任人双罚制及记入信用档案（第68条第2款）。"
     externalFacts := ["代理机构是否实施上述三类行为之一。"] },
   [.forgeOrUseForgedLegalDocuments, .defamePeersOrDisruptAgencyMarket, .violateArt4OrArt19Para3Or4]⟩

@[legal_model] def art68AgencyViolationsMapping :
    LegalModel.EnumerationMapping art68AgencyViolations :=
  { entries := [
      ("伪造、变造或者使用伪造、变造的法律文件", [.forgeOrUseForgedLegalDocuments]),
      ("诋毁其他商标代理机构", [.defamePeersOrDisruptAgencyMarket]),
      ("违反本法第四条、第十九条第三款和第四款规定的", [.violateArt4OrArt19Para3Or4])] }

/-- 第 68 条第 1–3 款双罚制结果（单位：整数分；机构 `1,000,000..10,000,000`，个人 `500,000..5,000,000`）。 -/
@[legal_model] structure Art68AgencyPenaltyOutcome where
  agencyFineMinFen : Nat
  agencyFineMaxFen : Nat
  personFineMinFen : Nat
  personFineMaxFen : Nat
  recordedInCreditFile : FactStatus
  maySuspendAcceptingBusiness : FactStatus
  civilAndAssociationDiscipline : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art68AgencyPenalty :
    LegalModel (FactStatus → FactStatus → FactStatus → Art68AgencyPenaltyOutcome) :=
  ⟨{ source := family.source .v2019 68 "1"
       "商标代理机构有下列行为之一的，由工商行政管理部门责令限期改正，给予警告，处一万元以上十万元以下的罚款；对直接负责的主管人员和其他直接责任人员给予警告，处五千元以上五万元以下的罚款；构成犯罪的，依法追究刑事责任："
     supporting := [
       ⟨family.source .v2019 68 "2"
         "商标代理机构有前款规定行为的，由工商行政管理部门记入信用档案；情节严重的，商标局、商标评审委员会并可以决定停止受理其办理商标代理业务，予以公告。",
        .relatedProvision, "第68条第2款信用档案与情节严重停止受理并公告。"⟩,
       ⟨family.source .v2019 68 "3"
         "商标代理机构违反诚实信用原则，侵害委托人合法利益的，应当依法承担民事责任，并由商标代理行业组织按照章程规定予以惩戒。",
        .relatedProvision, "第68条第3款民事责任与行业组织惩戒。"⟩]
     methods := [.literal, .systematic]
     conclusion := "触及第1款三类违规时，对代理机构处1万至10万元罚款、对直接责任人员处5千至5万元罚款并记入信用档案，情节严重可停止受理其代理业务并公告；违反诚信侵害委托人利益的承担民事责任并受行业惩戒。"
     scopeNote := "构成犯罪的依法追究刑事责任另依刑法核验。"
     assumptions := ["金额单位为整数“分”：1万元 = 1000000分，10万元 = 10000000分，5千元 = 500000分，5万元 = 5000000分。"]
     externalFacts := ["是否实施第1款三类行为、是否情节严重、是否违反诚信侵害委托人合法利益。"] },
   fun hasPara1Violation seriousCircumstances harmsPrincipalBadFaith =>
     match hasPara1Violation with
     | .established =>
       ⟨1000000, 10000000, 500000, 5000000, .established,
        seriousCircumstances, harmsPrincipalBadFaith⟩
     | other =>
       ⟨0, 0, 0, 0, other, other.and seriousCircumstances, harmsPrincipalBadFaith⟩⟩

theorem art68_agency_double_fine_bounds_valid (s h : FactStatus) :
    let res := art68AgencyPenalty.expected .established s h
    res.agencyFineMinFen = 1000000 ∧ res.agencyFineMaxFen = 10000000 ∧
    res.personFineMinFen = 500000 ∧ res.personFineMaxFen = 5000000 ∧
    res.recordedInCreditFile = .established := by
  simp [art68AgencyPenalty]

/-- 第 68 条第 4 款（单法文本）：对恶意申请商标注册仅写明给予警告、罚款等行政处罚，
未写明罚款上限与处罚机关（`Option Nat = none`），对恶意提起商标诉讼由法院依法处罚。 -/
@[legal_model] def art68Para4StatuteOnlyFineCeiling :
    LegalModel (FactStatus → FactStatus → Option Nat × FactStatus) :=
  ⟨{ source := family.source .v2019 68 "4"
       "对恶意申请商标注册的，根据情节给予警告、罚款等行政处罚；对恶意提起商标诉讼的，由人民法院依法给予处罚。"
     methods := [.literal]
     conclusion := "商标法第68条第4款本身未规定恶意申请商标注册的罚款幅度或上限（返回 none），须依赖配套规章补足；恶意提起商标诉讼触发人民法院依法处罚。"
     scopeNote := "恶意申请罚款幅度由配套部门规章《规范商标申请注册行为若干规定》（市场监管总局令第17号）第12条补足，见 samrOrder17Art12FineCeilingFen。"
     externalFacts := ["是否存在恶意申请商标注册行为，以及是否存在恶意提起商标诉讼行为。"] },
   fun _maliciousFiling maliciousLitigation => (none, maliciousLitigation)⟩

/-- 配套规章《规范商标申请注册行为若干规定》（国家市场监督管理总局令第 17 号，2019-12-01 施行）第 12 条：
“有违法所得的，可以处违法所得三倍最高不超过三万元的罚款；没有违法所得的，可以处一万元以下的罚款。”
输入：`illegalGainsFen`（整数分，`0` 表示没有违法所得，`> 0` 表示查明的违法所得）；
输出：法定最高罚款限额（整数分；3 万元 = `3,000,000` 分，1 万元 = `1,000,000` 分）。 -/
@[legal_model] def samrOrder17Art12FineCeilingFen : LegalModel (Nat → Nat) :=
  ⟨{ source := family.source .v2019 68 "4"
       "对恶意申请商标注册的，根据情节给予警告、罚款等行政处罚；对恶意提起商标诉讼的，由人民法院依法给予处罚。"
     supporting := [
       ⟨{ provision := ⟨.pending "samr-order-17-trademark-filing-2019" "规范商标申请注册行为若干规定",
                        "2019-12-01", 12, "1"⟩
          quotation := "对违反本规定第三条恶意申请商标注册的申请人，依据商标法第六十八条第四款的规定，由申请人所在地或者违法行为发生地县级以上市场监督管理部门根据情节给予警告、罚款等行政处罚。有违法所得的，可以处违法所得三倍最高不超过三万元的罚款；没有违法所得的，可以处一万元以下的罚款。" },
        .companionNorm, "市场监管总局令第17号第12条具体落实第68条第4款恶意申请罚款标准。"⟩]
     methods := [.literal, .systematic]
     conclusion := "按规章第12条忠实建构：违法所得为0分时上限为10000元（1000000分）；违法所得>0分时上限为 min(3 * 违法所得, 30000元)。"
     scopeNote := "反隐藏冲突铁律：严禁擅自补加“最低不低于1万元”之未写明保底条件，须如实暴露小额违法所得区间的非单调上限倒挂供法学复核。"
     assumptions := ["金额以整数“分”为单位：1万元 = 1000000分，3万元 = 3000000分；`illegalGainsFen = 0` 对应“没有违法所得”，`illegalGainsFen > 0` 对应“有违法所得”。"]
     externalFacts := ["违法行为人恶意申请商标注册是否产生违法所得及查明数额（分）。"] },
   fun illegalGainsFen =>
     if illegalGainsFen == 0 then 1000000
     else Nat.min (3 * illegalGainsFen) 3000000⟩

/-- **重大纯内核反例定理（《规范商标申请注册行为若干规定》第 12 条罚则上限非单调倒挂）**：
1. **全称倒挂区间定理**：对**任意**正违法所得 `g` 满足 `0 < g` 且 `3 * g < 1,000,000`
   （即 `0.01 元` 至 `3,333.33 元`，横跨 `1 分` 至 `333,333 分` 全部 `333,333` 个整数分点），
   有违法所得时的法定罚款上限严格**低于**无违法所得时的 `10,000 元`（`1,000,000 分`）上限！
2. **具体实证反例**：
   - 无违法所得（`0 元`）：罚款上限 = `10,000 元`（`1,000,000 分`）；
   - 违法所得 `0.01 元`（`1 分`）：罚款上限骤降至 `0.03 元`（`3 分`），倒挂幅度逾 `33 万倍`；
   - 违法所得 `1,000 元`（`100,000 分`）：罚款上限仅为 `3,000 元`（`300,000 分`），反而比无违法所得轻 `7,000 元`！ -/
theorem samr_order17_art12_fine_ceiling_inversion_universal :
    (∀ g : Nat, 0 < g → 3 * g < 1000000 →
      samrOrder17Art12FineCeilingFen.expected g < samrOrder17Art12FineCeilingFen.expected 0) ∧
    samrOrder17Art12FineCeilingFen.expected 0 = 1000000 ∧
    samrOrder17Art12FineCeilingFen.expected 1 = 3 ∧
    samrOrder17Art12FineCeilingFen.expected 100000 = 300000 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro g hpos hlt
  unfold samrOrder17Art12FineCeilingFen
  dsimp only
  have hne : (g == 0) = false := by
    cases g with
    | zero => omega
    | succ _ => rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, BEq.rfl, Nat.min_def]
  split <;> omega

/-- 候选修法补丁输出类型（研究性对照，非现行规章规则）。 -/
@[legal_model] structure SamrOrder17PatchCeiling where
  ceilingFen : Nat
  deriving DecidableEq, Repr

/-- 候选修法补丁模型（研究性对照，非现行规章规则）：
以 `max(1,000,000, min(3 * g, 3,000,000))` 衔接两档，即可在不突破 3 万元顶额的前提下彻底消除倒挂。 -/
@[legal_model] def samrOrder17Art12MonotonicPatchCandidate : LegalModel (Nat → SamrOrder17PatchCeiling) :=
  ⟨{ source := family.source .v2019 68 "4"
       "对恶意申请商标注册的，根据情节给予警告、罚款等行政处罚；对恶意提起商标诉讼的，由人民法院依法给予处罚。"
     supporting := [
       ⟨{ provision := ⟨.pending "samr-order-17-trademark-filing-2019" "规范商标申请注册行为若干规定",
                        "2019-12-01", 12, "1"⟩
          quotation := "对违反本规定第三条恶意申请商标注册的申请人，依据商标法第六十八条第四款的规定，由申请人所在地或者违法行为发生地县级以上市场监督管理部门根据情节给予警告、罚款等行政处罚。有违法所得的，可以处违法所得三倍最高不超过三万元的罚款；没有违法所得的，可以处一万元以下的罚款。" },
        .companionNorm, "候选修法对照基准，参照《商标法》第51、52、60条连续阈值设计思路。"⟩]
     methods := [.systematic, .purposive]
     conclusion := "候选修法补丁：当违法所得不足3333.34元时保持1万元上限保底，满3333.34元至1万元按3倍递增，1万元以上封顶3万元。"
     scopeNote := "明确标注为研究性修法对照模型（counterfactual），不代表现行有效规章。"
     externalFacts := ["恶意申请人的查明违法所得额（分）。"] },
   fun illegalGainsFen =>
     ⟨Nat.max 1000000 (Nat.min (3 * illegalGainsFen) 3000000)⟩⟩

theorem samr_order17_art12_patch_restores_monotonicity_and_cap :
    (∀ g₁ g₂ : Nat, g₁ ≤ g₂ →
      (samrOrder17Art12MonotonicPatchCandidate.expected g₁).ceilingFen ≤
      (samrOrder17Art12MonotonicPatchCandidate.expected g₂).ceilingFen) ∧
    (∀ g : Nat, (samrOrder17Art12MonotonicPatchCandidate.expected g).ceilingFen ≤ 3000000) ∧
    (samrOrder17Art12MonotonicPatchCandidate.expected 0).ceilingFen = 1000000 := by
  refine ⟨?_, ?_, rfl⟩
  · intro g₁ g₂ hle
    unfold samrOrder17Art12MonotonicPatchCandidate
    dsimp only
    simp only [Nat.max_def, Nat.min_def]
    repeat (first | split | omega)
  · intro g
    unfold samrOrder17Art12MonotonicPatchCandidate
    dsimp only
    simp only [Nat.max_def, Nat.min_def]
    split <;> split <;> omega

/-! ## 第 69、70、71 条：商标工作人员从业禁止、内部监督与失职渎职责任 -/

/-- 第 69 条第 1、2 款：秉公执法廉洁自律义务，以及绝对禁止从事商标代理业务和商品生产经营活动。 -/
@[legal_model] def art69OfficialConflictOfInterestBar :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 69 "2"
       "商标局、商标评审委员会以及从事商标注册、管理和复审工作的国家机关工作人员不得从事商标代理业务和商品生产经营活动。"
     supporting := [
       ⟨family.source .v2019 69 "1"
         "从事商标注册、管理和复审工作的国家机关工作人员必须秉公执法，廉洁自律，忠于职守，文明服务。",
        .relatedProvision, "第69条第1款行为准则。"⟩]
     methods := [.literal]
     conclusion := "商标局、商评委及从事商标注册管理复审工作的国家机关工作人员，只要从事商标代理业务或商品生产经营活动任一项，即构成第69条第2款违法。"
     scopeNote := "仅判定第69条第2款禁止兼业违规是否触发。"
     externalFacts := ["行为人是否系上述国家机关工作人员，以及是否从事商标代理业务或商品生产经营活动。"] },
   fun isTrademarkOfficial engagesInAgency engagesInCommerce =>
     isTrademarkOfficial.and (engagesInAgency.or engagesInCommerce)⟩

theorem art69_official_agency_or_commerce_barred (c : FactStatus) :
    art69OfficialConflictOfInterestBar.expected .established .established c = .established := by
  cases c <;> rfl

/-- 第 70 条：建立健全内部监督制度并对商标工作人员依法履职守纪情况进行监督检查。 -/
@[legal_model] def art70InternalSupervisionCompliance :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .v2019 70 "1"
       "工商行政管理部门应当建立健全内部监督制度，对负责商标注册、管理和复审工作的国家机关工作人员执行法律、行政法规和遵守纪律的情况，进行监督检查。"
     methods := [.literal]
     conclusion := "主管部门须同时建立健全内部监督制度并实际开展执行法律法规与遵守纪律情况的监督检查。"
     scopeNote := "仅判定内部监督法定义务是否履行到位。"
     externalFacts := ["是否建立健全内部监督制度，以及是否对工作人员依法履职与守纪情况开展监督检查。"] },
   fun systemEstablished inspectionConducted => systemEstablished.and inspectionConducted⟩

theorem art70_supervision_iff (s i : FactStatus) :
    (art70InternalSupervisionCompliance.expected s i = .established ↔
      s = .established ∧ i = .established) ∧
    (art70InternalSupervisionCompliance.expected s i = .negated ↔
      s = .negated ∨ i = .negated) :=
  ⟨FactStatus.and_eq_established_iff s i, FactStatus.and_eq_negated_iff s i⟩

/-- 第 71 条：商标工作人员玩忽职守、滥用职权、徇私舞弊或受贿牟利，构成犯罪追刑责，尚不构成犯罪依法给予处分。 -/
@[legal_model] structure Art71OfficialLiabilityOutcome where
  criminalLiability : FactStatus
  disciplinarySanction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art71OfficialMisconductLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → Art71OfficialLiabilityOutcome) :=
  ⟨{ source := family.source .v2019 71 "1"
       "从事商标注册、管理和复审工作的国家机关工作人员玩忽职守、滥用职权、徇私舞弊，违法办理商标注册、管理和复审事项，收受当事人财物，牟取不正当利益，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予处分。"
     methods := [.literal]
     conclusion := "工作人员实施违法办理、渎职或受贿牟利行为时：构成犯罪追究刑事责任，尚不构成犯罪依法给予处分，二者无缝衔接不留空档。"
     scopeNote := "构罪后是否同时给予开除公职等政务处分另依《公职人员政务处分法》核验，本条仅刻画正文“构成犯罪/尚不构成犯罪”二分追责路径。"
     externalFacts := ["是否系从事商标注册管理和复审工作的国家机关工作人员、是否存在渎职违法或受贿行为、是否构成犯罪。"] },
   fun isTrademarkOfficial committedMisconduct constitutesCrime =>
     let base := isTrademarkOfficial.and committedMisconduct
     ⟨base.and constitutesCrime, base.and constitutesCrime.not⟩⟩

theorem art71_misconduct_partition_no_gap (c : Bool) :
    let res := art71OfficialMisconductLiability.expected .established .established (FactStatus.ofBool c)
    (c = true → res = ⟨.established, .negated⟩) ∧
    (c = false → res = ⟨.negated, .established⟩) := by
  cases c <;> simp [art71OfficialMisconductLiability, FactStatus.ofBool, FactStatus.and, FactStatus.not]

end CnLaw.Semantics.CivilCommercial.TrademarkLaw.ProtectionAndLiability
