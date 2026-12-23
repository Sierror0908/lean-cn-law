import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.NumericBounds

/-!
# 中华人民共和国民用航空法（2025年12月27日修订，2026年7月1日起施行）
民航局正文 https://www.caac.gov.cn/XXGK/XXGK/FLFG/202512/t20251227_229597.html
cn_05_024 按全国目录施行日标识本版。第142条第2款选取时钟和上限，第148条核对
受领对象，第142条第3、4款分别判断书面合规和索赔诉讼限制。限本章适用且已核定
为旅客或收货人的异议。事由逐项判断，不把损失与延误视为互斥，不计算诉讼时效。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.Objections
open CnLaw Organization ComparisonConditions

@[legal_source] def art142p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 142, "2"⟩
  quotation := "托运行李或者货物发生损失的，旅客或者收货人应当在发现损失后向承运人提出异议。托运行李发生损失的，至迟应当自收到托运行李之日起七日内提出；货物发生损失的，至迟应当自收到货物之日起十四日内提出。托运行李或者货物发生延误的，至迟应当自托运行李或者货物交付旅客或者收货人处置之日起二十一日内提出。"

/-- 逐项选择异议事由。延误一项同时涵盖托运行李和货物。 -/
@[legal_model, legal_non_action] inductive Ground where
  | baggageLoss
  | cargoLoss
  | delay
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := art142p2, methods := [.literal]
     conclusion := "两种损失分别起算，两种标的延误共用一个期间。"
     scopeNote := "仅区分本款规定最迟期限的三种情形。" },
   [.baggageLoss, .cargoLoss, .delay]⟩

@[legal_model] def groundMapping : LegalModel.EnumerationMapping grounds :=
  { entries := [("托运行李发生损失的", [.baggageLoss]), ("货物发生损失的", [.cargoLoss]),
                ("托运行李或者货物发生延误的", [.delay])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 两个日数均为提出时已核定的计期日数。缺失时只影响依赖该起点的判断。 -/
@[legal_model] def inTime (g : Ground) (sinceReceipt sinceDisposal : Option Nat)
    (afterDiscovery : FactStatus) : FactStatus :=
  let (days, limit, trigger) := match g with
    | .baggageLoss => (sinceReceipt, 7, "收到托运行李")
    | .cargoLoss => (sinceReceipt, 14, "收到货物")
    | .delay => (sinceDisposal, 21, "交付处置")
  let bound : Bound := ⟨.le, limit, .calendarDay, ⟨trigger, "已核定计期日数"⟩⟩
  let withinLimit := (days.map fun d => FactStatus.ofBool (bound.holds d)).getD .undetermined
  match g with
  | .delay => withinLimit
  | _ => afterDiscovery.and withinLimit

@[legal_model] def timing : LegalModel
    (Ground → Option Nat → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := art142p2, methods := [.literal]
     conclusion := "至迟包含末日。发现后提出只修饰损失，发现并不重启收到后的期间。"
     scopeNote := "仅判断一次提出的时间条件，不以尚未收到推定逾期。"
     assumptions := ["按日计，事件当日为0，不在此换算具体日期或裁定顺延。"]
     externalFacts := ["收到及交付处置各自的计期日数、是否在发现损失后提出。"] },
   inTime⟩

/-- 两种损失均须在发现后提出，未核定发现先后不能单凭日数认定及时。 -/
theorem loss_iff (d : Nat) (other : Option Nat) (f : FactStatus) :
    (timing.expected .baggageLoss (some d) other f = .established ↔
      f = .established ∧ d ≤ 7) ∧
    (timing.expected .cargoLoss (some d) other f = .established ↔
      f = .established ∧ d ≤ 14) := by
  by_cases a : d ≤ 7 <;> by_cases b : d ≤ 14 <;>
    simp [timing, inTime, Bound.holds, FactStatus.and_eq_established_iff, FactStatus.ofBool, a, b]

/-- 固定同一收受时钟，恰在第8至14日之间两种损失的时间结论分离。 -/
theorem loss_window (d : Nat) (other : Option Nat) :
    (timing.expected .baggageLoss (some d) other .established = .negated ∧
     timing.expected .cargoLoss (some d) other .established = .established) ↔
      7 < d ∧ d ≤ 14 := by
  by_cases a : d ≤ 7 <;> by_cases b : d ≤ 14 <;>
    simp [timing, inTime, Bound.holds, FactStatus.and, FactStatus.ofBool, a, b] <;> omega

/-- 任意收到日数与发现情况均不改变延误的交付处置时钟。 -/
theorem delay_iff (d : Nat) (received : Option Nat) (found : FactStatus) :
    timing.expected .delay received (some d) found = .established ↔ d ≤ 21 := by
  by_cases h : d ≤ 21 <;> simp [timing, inTime, Bound.holds, FactStatus.ofBool, h]

/-- 起点缺失时，只有已否定发现后提出的损失异议可单独排除。 -/
theorem missing_clock (g : Ground) (found : FactStatus) :
    timing.expected g none none found = .undetermined ↔
      g = .delay ∨ found ≠ .negated := by
  cases g <;> cases found <;> decide

@[legal_source] def art148p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 148, "1"⟩
  quotation := "依照本章规定提出的异议或者发出的指示，无论是向缔约承运人还是向实际承运人提出或者发出的，具有同等效力；但是，本法第一百二十三条规定的指示，仅在向缔约承运人发出时有效。"

/-- 本章两种承运人身份须事先核定。 -/
@[legal_model, legal_non_action] inductive Carrier where
  | contracting
  | actual
  deriving DecidableEq

@[legal_model] def carriers : LegalModel (List Carrier) :=
  ⟨{ source := art148p1, methods := [.literal]
     conclusion := "受领对象按运输合同与实际履行两种身份列出。"
     scopeNote := "仅本条所列身份，不从送达事实推定资格。" },
   [.contracting, .actual]⟩

@[legal_model] def carrierMapping : LegalModel.EnumerationMapping carriers :=
  { entries := [("缔约承运人", [.contracting]), ("实际承运人", [.actual])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 判断受领身份是否适格。普通异议的 special 为否，指示需另核是否属于第123条。 -/
@[legal_model] def recipient : LegalModel (Carrier → FactStatus → FactStatus) :=
  ⟨{ source := art148p1, methods := [.literal]
     conclusion := "但书仅限制第123条指示，不排除向实际承运人提出异议。"
     scopeNote := "只比较本章异议或指示的受领身份，不判断指示权是否存在。"
     externalFacts := ["承运人身份和是否为第123条指示。"] },
   fun c special => match c with
     | .contracting => .established
     | .actual => special.not⟩

/-- 两种身份的判断相同恰在排除特别指示时，未定不等于已排除。 -/
theorem recipient_difference (special : FactStatus) :
    recipient.expected .contracting special = recipient.expected .actual special ↔
      special = .negated := by
  cases special <;> decide

@[legal_source] def art142p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 142, "3"⟩
  quotation := "任何异议均应当在前款规定的期间内以书面形式提出。"

/-- 对向已核定承运人提出的一次异议，合并受领、时间、书面三项。 -/
@[legal_model] def compliant : LegalModel
    (Carrier → Ground → Option Nat → Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art142p3, methods := [.literal, .systematic]
     supporting := [⟨art142p2, .relatedProvision, "前款确定时限。"⟩,
                    ⟨art148p1, .relatedProvision, "异议可向任一承运人提出。"⟩]
     conclusion := "任何异议均须书面，按期与形式须同时具备。"
     scopeNote := "逐次判断，不由单次不合规推断从未提出。"
     externalFacts := ["是否书面，承运人身份及第2款时间事实。"] },
   fun c g r d f written =>
     (recipient.expected c .negated).and ((timing.expected g r d f).and written)⟩

/-- 更换承运人身份不改变异议合规的两个必要且充分条件。 -/
theorem compliant_iff (c : Carrier) (g : Ground) (r d : Option Nat) (f w : FactStatus) :
    compliant.expected c g r d f w = .established ↔
      timing.expected g r d f = .established ∧ w = .established := by
  cases c <;> simp [compliant, recipient, FactStatus.and_eq_established_iff, FactStatus.not]

@[legal_source] def art142p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 142, "4"⟩
  quotation := "除承运人有欺诈行为外，旅客或者收货人未在本条第二款规定的期间内提出异议的，不能向承运人提出索赔诉讼。"

/-- 期间届满后的整体判断。timely 为是否曾按期提出异议，fraud 为承运人有无欺诈。 -/
@[legal_model] def claimBar : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art142p4, methods := [.literal, .systematic]
     supporting := [⟨art142p2, .relatedProvision, "按第2款期间审查。"⟩,
                    ⟨art142p3, .relatedProvision, "书面形式另行核验。"⟩]
     conclusion := "须确认未按期提出且排除欺诈。欺诈排除本款限制，不补正形式。"
     scopeNote := "仅本款索赔诉讼限制，不能推出必然受理或胜诉。"
     externalFacts := ["综合全部记录核定是否按期提出。仅有口头异议且效力未核时保留未定。", "承运人欺诈事实。"] },
   fun timely fraud => timely.not.and fraud.not⟩

/-- 缺证不足以肯定本款限制。 -/
theorem bar_iff (t f : FactStatus) :
    claimBar.expected t f = .established ↔ t = .negated ∧ f = .negated := by
  cases t <;> cases f <;> decide

/-- 及时异议或承运人欺诈各自足以排除本款限制。 -/
theorem bar_excluded_iff (t f : FactStatus) :
    claimBar.expected t f = .negated ↔ t = .established ∨ f = .established := by
  cases t <;> cases f <;> decide

/-- 同一异议事项有一次合规记录，即使其他记录及欺诈未明，也可排除本款限制。 -/
theorem compliant_precludes_bar (c : Carrier) (g : Ground) (r d : Option Nat)
    (f w other fraud : FactStatus)
    (h : compliant.expected c g r d f w = .established) :
    claimBar.expected ((compliant.expected c g r d f w).or other) fraud = .negated := by
  rw [h, bar_excluded_iff]
  exact Or.inl rfl

example :
    compliant.expected .actual .baggageLoss (some 7) none .established .established = .established ∧
    compliant.expected .actual .baggageLoss (some 8) none .established .established = .negated ∧
    compliant.expected .contracting .cargoLoss (some 14) none .established .established = .established ∧
    compliant.expected .actual .cargoLoss (some 15) none .established .established = .negated := by decide

example :
    timing.expected .delay (some 22) (some 21) .negated = .established ∧
    timing.expected .delay (some 1) (some 22) .established = .negated ∧
    timing.expected .cargoLoss (some 0) none .negated = .negated ∧
    compliant.expected .actual .delay none (some 1) .undetermined .negated = .negated ∧
    recipient.expected .actual .established = .negated ∧
    claimBar.expected .negated .undetermined = .undetermined := by decide

/-! ## NormVerify 逐条逐款结构化对照投影（第 142、148 条） -/

/-- 第 142 条第 1 款：收受托运行李或货物未提异议的，为完好交付并与运输凭证相符的初步证据。 -/
@[legal_model] def primaFacieDelivery : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 142, "1"⟩,
     "旅客或者收货人收受托运行李或者货物而未提出异议，为托运行李或者货物已经完好交付并与运输凭证相符的初步证据。"⟩
    "已收受托运行李或货物且未提出异议时，构成完好交付并与运输凭证相符的初步证据。"
    "限第 142 条第 1 款初步证据推定，不排除相反证据推翻。"
    (fun received objected => received.and objected.not)
    (externalFacts := ["旅客或收货人是否已收受托运行李或货物、收受时是否提出异议。"])

/-- 《民用航空法》第 142、148 条逐款对照条款标记。 -/
@[legal_model, legal_non_action] inductive ObjectionNormClause where
  | art142p1PrimaFacie
  | art142p2DiscoveryDuty
  | art142p2Baggage7d
  | art142p2Cargo14d
  | art142p2Delay21d
  | art142p3Written
  | art142p4ClaimBar
  | art148Equivalent
  deriving DecidableEq

@[legal_model] def art142p1Clause : LegalModel (List ObjectionNormClause) :=
  primaFacieDelivery.withExpected [.art142p1PrimaFacie]
    (conclusion := "第 142 条第 1 款：收受而未提异议构成完好交付并与运输凭证相符的初步证据。")
    (scopeNote := "对照第 142 条第 1 款全文，实体判断见 primaFacieDelivery。")

@[legal_model] def art142p1Mapping : LegalModel.EnumerationMapping art142p1Clause :=
  art142p1Clause.mapSingleExplicit
    "旅客或者收货人收受托运行李或者货物而未提出异议，为托运行李或者货物已经完好交付并与运输凭证相符的初步证据"
    [.art142p1PrimaFacie]

@[norm_projection] def art142p1Projection : LegalModel.EnumerationProjection art142p1Clause :=
  art142p1Mapping.statement .composition "旅客或者收货人"
    (decode := art142p1Mapping.decodeWrapped "旅客或者收货人")
    (prerequisites := ["收受托运行李或者货物", "未提出异议"])

@[legal_model] def art142p2DiscoveryClause : LegalModel (List ObjectionNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 142, "2"⟩,
     "托运行李或者货物发生损失的，旅客或者收货人应当在发现损失后向承运人提出异议。"⟩
    "第 142 条第 2 款首句：托运行李或货物损失的，应当在发现损失后向承运人提出异议。"
    "对照第 142 条第 2 款首句，实体判断见 timing。"
    [.art142p2DiscoveryDuty]

@[legal_model] def art142p2DiscoveryMapping : LegalModel.EnumerationMapping art142p2DiscoveryClause :=
  art142p2DiscoveryClause.mapSingleExplicit
    "托运行李或者货物发生损失的，旅客或者收货人应当在发现损失后向承运人提出异议"
    [.art142p2DiscoveryDuty]

@[norm_projection] def art142p2DiscoveryProjection : LegalModel.EnumerationProjection art142p2DiscoveryClause :=
  art142p2DiscoveryMapping.statement .duty "旅客或者收货人"
    (decode := art142p2DiscoveryMapping.decodeWrapped
      "托运行李或者货物发生损失的，旅客或者收货人")
    (prerequisites := ["托运行李或者货物发生损失"])
    (proceduralTiming := some "发现损失后")
    (territorialScope := some "托运行李或者货物损失")

@[legal_model] def art142p2BaggageClause : LegalModel (List ObjectionNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 142, "2"⟩,
     "托运行李发生损失的，至迟应当自收到托运行李之日起七日内提出；"⟩
    "第 142 条第 2 款第 2 分句：托运行李损失至迟自收到之日起 7 日内提出。"
    "对照第 142 条第 2 款第 2 分句，实体判断见 timing。"
    [.art142p2Baggage7d]

@[legal_model] def art142p2BaggageMapping : LegalModel.EnumerationMapping art142p2BaggageClause :=
  art142p2BaggageClause.mapSingleExplicit
    "托运行李发生损失的，至迟应当自收到托运行李之日起七日内提出"
    [.art142p2Baggage7d]

@[norm_projection] def art142p2BaggageProjection : LegalModel.EnumerationProjection art142p2BaggageClause :=
  art142p2BaggageMapping.statement .procedure "旅客或者收货人"
    (decode := art142p2BaggageMapping.decodeExact
      "至迟应当自收到托运行李之日起七日内提出异议"
      "托运行李发生损失的，至迟应当自收到托运行李之日起七日内提出")
    (prerequisites := ["托运行李发生损失"])
    (proceduralTiming := some "自收到托运行李之日起七日内")
    (quantityConstraint := some "七日")
    (territorialScope := some "托运行李损失")

@[legal_model] def art142p2CargoClause : LegalModel (List ObjectionNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 142, "2"⟩,
     "货物发生损失的，至迟应当自收到货物之日起十四日内提出。"⟩
    "第 142 条第 2 款第 3 分句：货物损失至迟自收到之日起 14 日内提出。"
    "对照第 142 条第 2 款第 3 分句，实体判断见 timing。"
    [.art142p2Cargo14d]

@[legal_model] def art142p2CargoMapping : LegalModel.EnumerationMapping art142p2CargoClause :=
  art142p2CargoClause.mapSingleExplicit
    "货物发生损失的，至迟应当自收到货物之日起十四日内提出"
    [.art142p2Cargo14d]

@[norm_projection] def art142p2CargoProjection : LegalModel.EnumerationProjection art142p2CargoClause :=
  art142p2CargoMapping.statement .procedure "旅客或者收货人"
    (decode := art142p2CargoMapping.decodeExact
      "至迟应当自收到货物之日起十四日内提出异议"
      "货物发生损失的，至迟应当自收到货物之日起十四日内提出")
    (prerequisites := ["货物发生损失"])
    (proceduralTiming := some "自收到货物之日起十四日内")
    (quantityConstraint := some "十四日")
    (territorialScope := some "货物损失")

@[legal_model] def art142p2DelayClause : LegalModel (List ObjectionNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2025-12-27", 142, "2"⟩,
     "托运行李或者货物发生延误的，至迟应当自托运行李或者货物交付旅客或者收货人处置之日起二十一日内提出。"⟩
    "第 142 条第 2 款末句：托运行李或货物延误至迟自交付处置之日起 21 日内提出。"
    "对照第 142 条第 2 款末句，实体判断见 timing。"
    [.art142p2Delay21d]

@[legal_model] def art142p2DelayMapping : LegalModel.EnumerationMapping art142p2DelayClause :=
  art142p2DelayClause.mapSingleExplicit
    "托运行李或者货物发生延误的，至迟应当自托运行李或者货物交付旅客或者收货人处置之日起二十一日内提出"
    [.art142p2Delay21d]

@[norm_projection] def art142p2DelayProjection : LegalModel.EnumerationProjection art142p2DelayClause :=
  art142p2DelayMapping.statement .procedure "旅客或者收货人"
    (decode := art142p2DelayMapping.decodeExact
      "至迟应当自托运行李或者货物交付旅客或者收货人处置之日起二十一日内提出异议"
      "托运行李或者货物发生延误的，至迟应当自托运行李或者货物交付旅客或者收货人处置之日起二十一日内提出")
    (prerequisites := ["托运行李或者货物发生延误"])
    (proceduralTiming := some "自托运行李或者货物交付旅客或者收货人处置之日起二十一日内")
    (quantityConstraint := some "二十一日")
    (territorialScope := some "托运行李或者货物延误")

/-- 独立锚定第 142 条第 2 款托运行李 7 日、货物 14 日与延误 21 日的逐条解码结果，
确保仅互换 `art142p2Baggage7d` 与 `art142p2Cargo14d` 时在映射与解码处均被拒绝。 -/
theorem art142p2_objection_decode_pinned :
    art142p2BaggageProjection.decode "至迟应当自收到托运行李之日起七日内提出异议" =
      some [.art142p2Baggage7d] ∧
    art142p2CargoProjection.decode "至迟应当自收到货物之日起十四日内提出异议" =
      some [.art142p2Cargo14d] ∧
    art142p2DelayProjection.decode
      "至迟应当自托运行李或者货物交付旅客或者收货人处置之日起二十一日内提出异议" =
      some [.art142p2Delay21d] ∧
    art142p2BaggageProjection.decode "至迟应当自收到货物之日起十四日内提出异议" = none ∧
    art142p2CargoProjection.decode "至迟应当自收到托运行李之日起七日内提出异议" = none := by
  simp [art142p2BaggageProjection, art142p2CargoProjection, art142p2DelayProjection,
    art142p2BaggageMapping, art142p2CargoMapping, art142p2DelayMapping,
    LegalModel.EnumerationMapping.statement, LegalModel.EnumerationProjection.statement,
    LegalModel.EnumerationMapping.decodeExact, LegalModel.EnumerationMapping.decode,
    LegalModel.mapSingleExplicit, LegalModel.EnumerationMapping.singleExplicit, guard]

@[legal_model] def art142p3Clause : LegalModel (List ObjectionNormClause) :=
  compliant.withExpected [.art142p3Written]
    (conclusion := "第 142 条第 3 款：任何异议均应当在前款期间内以书面形式提出。")
    (scopeNote := "对照第 142 条第 3 款全文，实体判断见 compliant。")

@[legal_model] def art142p3Mapping : LegalModel.EnumerationMapping art142p3Clause :=
  art142p3Clause.mapSingleExplicit "任何异议均应当在前款规定的期间内以书面形式提出" [.art142p3Written]

@[norm_projection] def art142p3Projection : LegalModel.EnumerationProjection art142p3Clause :=
  art142p3Mapping.statement .procedure "旅客或者收货人"
    (proceduralTiming := some "前款规定的期间内")
    (territorialScope := some "异议提出")

@[legal_model] def art142p4Clause : LegalModel (List ObjectionNormClause) :=
  claimBar.withExpected [.art142p4ClaimBar]
    (conclusion := "第 142 条第 4 款：除承运人欺诈外未按期提异议的不能提起索赔诉讼。")
    (scopeNote := "对照第 142 条第 4 款全文，实体判断见 claimBar。")

@[legal_model] def art142p4Mapping : LegalModel.EnumerationMapping art142p4Clause :=
  art142p4Clause.mapSingleExplicit
    "除承运人有欺诈行为外，旅客或者收货人未在本条第二款规定的期间内提出异议的，不能向承运人提出索赔诉讼"
    [.art142p4ClaimBar]

@[norm_projection] def art142p4Projection : LegalModel.EnumerationProjection art142p4Clause :=
  art142p4Mapping.statement .effect "旅客或者收货人"
    (decode := art142p4Mapping.decodeWrapped
      "除承运人有欺诈行为外，旅客或者收货人未在本条第二款规定的期间内提出异议的，")
    (prerequisites := ["未在本条第二款规定的期间内提出异议"])
    (exceptions := ["承运人有欺诈行为"])
    (territorialScope := some "索赔诉讼")

@[legal_model] def art148Clause : LegalModel (List ObjectionNormClause) :=
  recipient.withExpected [.art148Equivalent]
    (conclusion := "第 148 条：本章异议或指示向缔约或实际承运人提出具同等效力，第 123 条指示除外。")
    (scopeNote := "对照第 148 条全文，实体判断见 recipient。")

@[legal_model] def art148Mapping : LegalModel.EnumerationMapping art148Clause :=
  art148Clause.mapSingleExplicit
    "依照本章规定提出的异议或者发出的指示，无论是向缔约承运人还是向实际承运人提出或者发出的，具有同等效力；但是，本法第一百二十三条规定的指示，仅在向缔约承运人发出时有效"
    [.art148Equivalent]

@[norm_projection] def art148Projection : LegalModel.EnumerationProjection art148Clause :=
  art148Mapping.statement .other "异议或指示"
    (decode := art148Mapping.decodeExact
      "向缔约承运人或者实际承运人提出或发出具有同等效力"
      "依照本章规定提出的异议或者发出的指示，无论是向缔约承运人还是向实际承运人提出或者发出的，具有同等效力；但是，本法第一百二十三条规定的指示，仅在向缔约承运人发出时有效")
    (prerequisites := ["依照本章规定提出的异议或者发出的指示"])
    (exceptions := ["本法第一百二十三条规定的指示，仅在向缔约承运人发出时有效"])

end CnLaw.Semantics.Economic.CivilAviation.Objections
