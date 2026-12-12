import Init

/-!
# CnLaw.Semantics.AcceptanceLateChangeRules — 《民法典》逾期承诺与承诺内容变更效力语义建模与守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）合同编通则
第四百八十六条至第四百八十九条（语料 `corpus/civil_code_contracts.md` 第 119–125 行），对逾期发出承诺、
正常传达迟到承诺、承诺对要约内容的实质性变更与非实质性变更的法律效力进行 Lean 4 正面核验。语料汉字条号
在本模块注释中以阿拉伯数字第 486–489 条简称指代。

计量口径：本模块不涉货币金额；日期以日序号自然数表示，承诺发出日与到达日均以 `Option Nat` 承载
（`none` 表示尚未发出、尚未到达或未核定，不静默归零）。期间口径与 `CivilTimeLimits.lean` 一致
（第 201 条次日起算、闭区间），本模块仅比较既定的承诺期限届满日、发出日与到达日，不重复计算期间。

1. **逾期发出或通常不能及时到达的承诺**（第 486 条）：“受要约人超过承诺期限发出承诺，或者在承诺期限内发出承诺，
   按照通常情形不能及时到达要约人的，为新要约；但是，要约人及时通知受要约人该承诺有效的除外。”经证明：
   发出日或到达日缺失（`none`）时返回 `none` 不作静默推定（`art486_missing_dispatch_returns_none`、
   `art486_missing_arrival_returns_none`）；超过承诺期限发出或者期限内发出但按通常情形不能及时到达时，
   要约人未及时通知有效的为新要约，要约人及时通知有效的该承诺有效（`art486_late_dispatch_default_new_offer`、
   `art486_late_dispatch_cured_by_notice`、`art486_normally_untimely_default_new_offer`）。

2. **期限内发出且通常能及时到达但因其他原因迟到的承诺**（第 487 条）：“受要约人在承诺期限内发出承诺，
   按照通常情形能够及时到达要约人，但是因其他原因致使承诺到达要约人时超过承诺期限的，除要约人及时通知受要约人
   因承诺超过期限不接受该承诺外，该承诺有效。”经证明：要约人未及时通知不接受的该承诺有效，要约人及时通知
   不接受的该承诺不生效（`art487_external_delay_default_effective`、`art487_external_delay_rejected_by_notice`）。

3. **实质性变更清单守恒与新要约规则**（第 488 条）：“承诺的内容应当与要约的内容一致。受要约人对要约的内容作出
   实质性变更的，为新要约。有关合同标的、数量、质量、价款或者报酬、履行期限、履行地点和方式、违约责任和解决争议
   方法等的变更，是对要约内容的实质性变更。”以 `SubstantialChangeItem` 枚举八项明文列举要素，证明编号覆盖 1 至 8
   且彼此互斥（`art488_eight_substantial_items_conserved`、`art488_item_number_injective`）；任意变更组合中
   已变更项数与未变更项数之和恒等于 8，存在明文实质性变更当且仅当已变更项数大于 0
   （`art488_change_partition_conserved`、`art488_has_substantial_iff_count_pos`）；八项要素中任一项发生变更均构成
   新要约且不成立合同（`art488_each_substantial_item_yields_new_offer`）。

4. **非实质性变更的效力与合同内容确定**（第 489 条）：“承诺对要约的内容作出非实质性变更的，除要约人及时表示反对
   或者要约表明承诺不得对要约的内容作出任何变更外，该承诺有效，合同的内容以承诺的内容为准。”经证明：无反对且要约
   未禁止变更时，该承诺有效且合同内容以承诺的内容为准（`art489_non_substantial_effective_as_accepted`）；
   要约人及时表示反对或者要约表明不得作出任何变更时，该承诺不生效（`art489_objection_or_prohibition_bars_effectiveness`）。

5. **具体算例**（第 486–489 条）：设承诺期限届满日为第 100 日，受要约人第 101 日发出并于第 102 日到达时，
   无通知则为新要约、要约人及时通知有效则承诺有效；第 99 日发出且通常能及时到达但因投递延误于第 101 日到达时，
   无异议则承诺有效、要约人及时通知不接受则不生效；发出日或到达日为 `none` 时返回 `none`
   （`art486_art487_timing_concrete`）。在内容变更方面，变更价款或者报酬为新要约，内容一致时承诺有效且以要约内容为准，
   非实质性变更在无反对且未禁止变更时有效且以承诺内容为准，要约人及时反对或要约禁止任何变更时不生效
   （`art488_art489_content_change_concrete`）。

建模边界：本模块不建模“及时通知”“及时表示反对”“按照通常情形能够及时到达”以及“等”字兜底的个案事实认定标准，
亦不建模同一日内时分秒先后次序，上述裁量事实由审理者认定。与既有 `FormationTiming.lean`（第 137 条意思表示生效时点）、
`OfferWithdrawalPriority.lean`（第 141、475 条要约撤回）、`Termination.lean`（第 563–566 条合同解除）及
`Payment.lean`（付款履行）条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.AcceptanceLateChangeRules

/-! ## 一、承诺效力与合同内容归属结果类型（第 486–489 条） -/

/-- 第 486–489 条：承诺在时效或内容变更规则下的法律效力分类。 -/
inductive AcceptanceLegalEffect where
  | effectiveAcceptance
  | newOffer
  | ineffective
  deriving Repr, DecidableEq

/-- 第 488–489 条：合同成立后其内容的确定依据。 -/
inductive ContractTermsSource where
  | asOffered
  | asAccepted
  | noContractFormed
  deriving Repr, DecidableEq

/-! ## 二、实质性变更八项明文要素与计数守恒（第 488 条） -/

/-- 第 488 条：“有关合同标的、数量、质量、价款或者报酬、履行期限、履行地点和方式、违约责任和解决争议方法等的变更，
是对要约内容的实质性变更。” -/
inductive SubstantialChangeItem where
  | subjectMatter
  | quantity
  | quality
  | priceOrRemuneration
  | performancePeriod
  | performancePlaceAndMethod
  | breachLiability
  | disputeResolution
  deriving Repr, DecidableEq

/-- 第 488 条：八项明文列举的实质性变更要素编号（1 至 8）。 -/
def substantialItemNumber (item : SubstantialChangeItem) : Nat :=
  match item with
  | .subjectMatter => 1
  | .quantity => 2
  | .quality => 3
  | .priceOrRemuneration => 4
  | .performancePeriod => 5
  | .performancePlaceAndMethod => 6
  | .breachLiability => 7
  | .disputeResolution => 8

/-- 第 488 条：八项明文实质性变更要素完整列表。 -/
def allSubstantialItems : List SubstantialChangeItem :=
  [ .subjectMatter
  , .quantity
  , .quality
  , .priceOrRemuneration
  , .performancePeriod
  , .performancePlaceAndMethod
  , .breachLiability
  , .disputeResolution
  ]

/-- 第 488 条：八项明文实质性变更要素总数为 8 且编号覆盖 1 至 8。 -/
theorem art488_eight_substantial_items_conserved :
    allSubstantialItems.length = 8 ∧
    allSubstantialItems.map substantialItemNumber = [1, 2, 3, 4, 5, 6, 7, 8] := by
  decide

/-- 第 488 条：八项明文实质性变更要素彼此互斥，不同要素对应不同编号。 -/
theorem art488_item_number_injective (x y : SubstantialChangeItem)
    (h : substantialItemNumber x = substantialItemNumber y) : x = y := by
  cases x <;> cases y <;> simp [substantialItemNumber] at h ⊢

/-- 第 488 条：受要约人在八项明文实质性要素上的变更状态。 -/
structure SubstantialChangeProfile where
  subjectMatter : Bool
  quantity : Bool
  quality : Bool
  priceOrRemuneration : Bool
  performancePeriod : Bool
  performancePlaceAndMethod : Bool
  breachLiability : Bool
  disputeResolution : Bool
  deriving Repr, DecidableEq

/-- 第 488 条：八项明文要素均未变更的空组合。 -/
def noSubstantialChangeProfile : SubstantialChangeProfile :=
  { subjectMatter := false
  , quantity := false
  , quality := false
  , priceOrRemuneration := false
  , performancePeriod := false
  , performancePlaceAndMethod := false
  , breachLiability := false
  , disputeResolution := false
  }

/-- 第 488 条：仅变更指定单一实质性要素的组合。 -/
def singleSubstantialChange (item : SubstantialChangeItem) : SubstantialChangeProfile :=
  match item with
  | .subjectMatter => { noSubstantialChangeProfile with subjectMatter := true }
  | .quantity => { noSubstantialChangeProfile with quantity := true }
  | .quality => { noSubstantialChangeProfile with quality := true }
  | .priceOrRemuneration => { noSubstantialChangeProfile with priceOrRemuneration := true }
  | .performancePeriod => { noSubstantialChangeProfile with performancePeriod := true }
  | .performancePlaceAndMethod => { noSubstantialChangeProfile with performancePlaceAndMethod := true }
  | .breachLiability => { noSubstantialChangeProfile with breachLiability := true }
  | .disputeResolution => { noSubstantialChangeProfile with disputeResolution := true }

/-- 第 488 条：判定是否存在八项明文列举的实质性变更之一。 -/
def hasSubstantialChange (p : SubstantialChangeProfile) : Bool :=
  p.subjectMatter || p.quantity || p.quality || p.priceOrRemuneration ||
    p.performancePeriod || p.performancePlaceAndMethod || p.breachLiability ||
    p.disputeResolution

/-- 辅助计数：将单项变更状态转为 1 或 0。 -/
def flagNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- 第 488 条：已发生变更的明文实质性要素项数（0 至 8）。 -/
def changedItemCount (p : SubstantialChangeProfile) : Nat :=
  flagNat p.subjectMatter + flagNat p.quantity + flagNat p.quality +
    flagNat p.priceOrRemuneration + flagNat p.performancePeriod +
    flagNat p.performancePlaceAndMethod + flagNat p.breachLiability +
    flagNat p.disputeResolution

/-- 第 488 条：未发生变更的明文实质性要素项数（0 至 8）。 -/
def unchangedItemCount (p : SubstantialChangeProfile) : Nat :=
  flagNat (!p.subjectMatter) + flagNat (!p.quantity) + flagNat (!p.quality) +
    flagNat (!p.priceOrRemuneration) + flagNat (!p.performancePeriod) +
    flagNat (!p.performancePlaceAndMethod) + flagNat (!p.breachLiability) +
    flagNat (!p.disputeResolution)

/-- 第 488 条守恒定理：任意变更组合下，已变更项数与未变更项数之和恒等于 8。 -/
theorem art488_change_partition_conserved (p : SubstantialChangeProfile) :
    changedItemCount p + unchangedItemCount p = 8 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := p
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> rfl

/-- 第 488 条：存在八项明文实质性变更之一，当且仅当已变更项数大于 0。 -/
theorem art488_has_substantial_iff_count_pos (p : SubstantialChangeProfile) :
    hasSubstantialChange p = true ↔ 0 < changedItemCount p := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := p
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> decide

/-! ## 三、逾期承诺与迟到承诺效力规则（第 486 条、第 487 条） -/

/-- 第 486–487 条：逾期承诺与迟到承诺案件输入——承诺期限届满日、发出日（`Option Nat`）、
到达日（`Option Nat`）、按通常情形能否及时到达、要约人是否及时通知有效（第 486 条）及
是否及时通知不接受（第 487 条）。 -/
structure LateAcceptanceInput where
  deadlineDay : Nat
  dispatchDay : Option Nat
  arrivalDay : Option Nat
  normallyTimely : Bool
  offerorTimelyValidNotice : Bool
  offerorTimelyRejectNotice : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 486 条、第 487 条：依发出日、到达日与承诺期限的先后及通常传达情形、
要约人及时通知，确定承诺效力；发出日或到达日为 `none` 时返回 `none`。 -/
def evalLateAcceptance (i : LateAcceptanceInput) : Option AcceptanceLegalEffect :=
  match i.dispatchDay, i.arrivalDay with
  | none, _ => none
  | _, none => none
  | some d, some a =>
    if d ≤ i.deadlineDay && a ≤ i.deadlineDay then
      some .effectiveAcceptance
    else if d > i.deadlineDay || !i.normallyTimely then
      if i.offerorTimelyValidNotice then some .effectiveAcceptance else some .newOffer
    else
      if i.offerorTimelyRejectNotice then some .ineffective else some .effectiveAcceptance

/-- 第 486–487 条：发出日缺失（`none`）时返回 `none`，不静默归零或推定有效。 -/
theorem art486_missing_dispatch_returns_none (i : LateAcceptanceInput)
    (h : i.dispatchDay = none) :
    evalLateAcceptance i = none := by
  simp [evalLateAcceptance, h]

/-- 第 486–487 条：到达日缺失（`none`）时返回 `none`，不静默归零或推定有效。 -/
theorem art486_missing_arrival_returns_none (i : LateAcceptanceInput)
    (h : i.arrivalDay = none) :
    evalLateAcceptance i = none := by
  cases hd : i.dispatchDay <;> simp [evalLateAcceptance, hd, h]

/-- 第 486 条：“受要约人超过承诺期限发出承诺”且要约人未及时通知该承诺有效的，为新要约。 -/
theorem art486_late_dispatch_default_new_offer
    (deadline d a : Nat) (normTimely rejectNotice : Bool)
    (hLate : d > deadline) :
    evalLateAcceptance
      { deadlineDay := deadline
      , dispatchDay := some d
      , arrivalDay := some a
      , normallyTimely := normTimely
      , offerorTimelyValidNotice := false
      , offerorTimelyRejectNotice := rejectNotice
      } = some .newOffer := by
  have hNotLe : ¬ (d ≤ deadline) := by omega
  simp [evalLateAcceptance, hNotLe, hLate]

/-- 第 486 条：“但是，要约人及时通知受要约人该承诺有效的除外”——逾期发出但要约人及时通知有效的，
该承诺有效。 -/
theorem art486_late_dispatch_cured_by_notice
    (deadline d a : Nat) (normTimely rejectNotice : Bool)
    (hLate : d > deadline) :
    evalLateAcceptance
      { deadlineDay := deadline
      , dispatchDay := some d
      , arrivalDay := some a
      , normallyTimely := normTimely
      , offerorTimelyValidNotice := true
      , offerorTimelyRejectNotice := rejectNotice
      } = some .effectiveAcceptance := by
  have hNotLe : ¬ (d ≤ deadline) := by omega
  simp [evalLateAcceptance, hNotLe, hLate]

/-- 第 486 条：“在承诺期限内发出承诺，按照通常情形不能及时到达要约人的，为新要约”
（到达逾期且要约人未及时通知有效）。 -/
theorem art486_normally_untimely_default_new_offer
    (deadline d a : Nat) (rejectNotice : Bool)
    (hDispatch : d ≤ deadline) (hArrLate : a > deadline) :
    evalLateAcceptance
      { deadlineDay := deadline
      , dispatchDay := some d
      , arrivalDay := some a
      , normallyTimely := false
      , offerorTimelyValidNotice := false
      , offerorTimelyRejectNotice := rejectNotice
      } = some .newOffer := by
  have hArrNotLe : ¬ (a ≤ deadline) := by omega
  simp [evalLateAcceptance, hDispatch, hArrNotLe]

/-- 第 487 条：“受要约人在承诺期限内发出承诺，按照通常情形能够及时到达要约人，
但是因其他原因致使承诺到达要约人时超过承诺期限的，除要约人及时通知受要约人因承诺超过期限不接受该承诺外，
该承诺有效。”——要约人未及时通知不接受的，该承诺有效。 -/
theorem art487_external_delay_default_effective
    (deadline d a : Nat) (validNotice : Bool)
    (hDispatch : d ≤ deadline) (hArrLate : a > deadline) :
    evalLateAcceptance
      { deadlineDay := deadline
      , dispatchDay := some d
      , arrivalDay := some a
      , normallyTimely := true
      , offerorTimelyValidNotice := validNotice
      , offerorTimelyRejectNotice := false
      } = some .effectiveAcceptance := by
  have hArrNotLe : ¬ (a ≤ deadline) := by omega
  have hNotGt : ¬ (d > deadline) := by omega
  simp [evalLateAcceptance, hDispatch, hArrNotLe, hNotGt]

/-- 第 487 条：期限内发出且通常能及时到达但因其他原因迟到，要约人及时通知因超过期限不接受的，
该承诺不生效。 -/
theorem art487_external_delay_rejected_by_notice
    (deadline d a : Nat) (validNotice : Bool)
    (hDispatch : d ≤ deadline) (hArrLate : a > deadline) :
    evalLateAcceptance
      { deadlineDay := deadline
      , dispatchDay := some d
      , arrivalDay := some a
      , normallyTimely := true
      , offerorTimelyValidNotice := validNotice
      , offerorTimelyRejectNotice := true
      } = some .ineffective := by
  have hArrNotLe : ¬ (a ≤ deadline) := by omega
  have hNotGt : ¬ (d > deadline) := by omega
  simp [evalLateAcceptance, hDispatch, hArrNotLe, hNotGt]

/-! ## 四、承诺内容实质性变更与非实质性变更规则（第 488 条、第 489 条） -/

/-- 第 488–489 条：承诺内容变更输入——八项明文实质性要素变更组合、其他实质性变更、
非实质性变更、要约人及时表示反对以及要约表明不得对要约内容作出任何变更。 -/
structure ContentModificationInput where
  substantialProfile : SubstantialChangeProfile
  otherSubstantialChange : Bool
  hasNonSubstantialChange : Bool
  offerorTimelyObjects : Bool
  offerForbidsAnyChange : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 488 条、第 489 条：判定承诺内容变更的法律效力及合同内容确定依据。 -/
def evalContentModification (m : ContentModificationInput) :
    AcceptanceLegalEffect × ContractTermsSource :=
  if hasSubstantialChange m.substantialProfile || m.otherSubstantialChange then
    (.newOffer, .noContractFormed)
  else if !m.hasNonSubstantialChange then
    (.effectiveAcceptance, .asOffered)
  else if m.offerorTimelyObjects || m.offerForbidsAnyChange then
    (.ineffective, .noContractFormed)
  else
    (.effectiveAcceptance, .asAccepted)

/-- 第 488 条：“受要约人对要约的内容作出实质性变更的，为新要约。”——八项明文列举要素中
任意一项发生变更，均为新要约且不成立合同。 -/
theorem art488_each_substantial_item_yields_new_offer
    (item : SubstantialChangeItem) (otherSub nonSub obj forbid : Bool) :
    evalContentModification
      { substantialProfile := singleSubstantialChange item
      , otherSubstantialChange := otherSub
      , hasNonSubstantialChange := nonSub
      , offerorTimelyObjects := obj
      , offerForbidsAnyChange := forbid
      } = (.newOffer, .noContractFormed) := by
  cases item <;> rfl

/-- 第 489 条：“承诺对要约的内容作出非实质性变更的，除要约人及时表示反对或者要约表明承诺不得对要约的内容
作出任何变更外，该承诺有效，合同的内容以承诺的内容为准。” -/
theorem art489_non_substantial_effective_as_accepted :
    evalContentModification
      { substantialProfile := noSubstantialChangeProfile
      , otherSubstantialChange := false
      , hasNonSubstantialChange := true
      , offerorTimelyObjects := false
      , offerForbidsAnyChange := false
      } = (.effectiveAcceptance, .asAccepted) := by
  rfl

/-- 第 489 条：非实质性变更在要约人及时表示反对或者要约表明不得对要约内容作出任何变更时，
该承诺不生效。 -/
theorem art489_objection_or_prohibition_bars_effectiveness
    (obj forbid : Bool) (h : obj = true ∨ forbid = true) :
    evalContentModification
      { substantialProfile := noSubstantialChangeProfile
      , otherSubstantialChange := false
      , hasNonSubstantialChange := true
      , offerorTimelyObjects := obj
      , offerForbidsAnyChange := forbid
      } = (.ineffective, .noContractFormed) := by
  cases h with
  | inl hObj => simp [evalContentModification, hasSubstantialChange, noSubstantialChangeProfile, hObj]
  | inr hForb => simp [evalContentModification, hasSubstantialChange, noSubstantialChangeProfile, hForb]

/-! ## 五、具体算例核验（第 486–489 条） -/

/-- 第 486–487 条具体算例：设承诺期限届满日为第 100 日，核验第 100 日发出且到达（有效）、
第 101 日逾期发出未通知（新要约）与及时通知有效（有效）、第 99 日发出且通常能及时到达但第 101 日迟到
在无反对（有效）与及时通知不接受（不生效）以及发出日或到达日为 `none`（返回 `none`）的全部情形。 -/
theorem art486_art487_timing_concrete :
    evalLateAcceptance
      { deadlineDay := 100, dispatchDay := some 100, arrivalDay := some 100
      , normallyTimely := true, offerorTimelyValidNotice := false, offerorTimelyRejectNotice := false
      } = some .effectiveAcceptance ∧
    evalLateAcceptance
      { deadlineDay := 100, dispatchDay := some 101, arrivalDay := some 102
      , normallyTimely := true, offerorTimelyValidNotice := false, offerorTimelyRejectNotice := false
      } = some .newOffer ∧
    evalLateAcceptance
      { deadlineDay := 100, dispatchDay := some 101, arrivalDay := some 102
      , normallyTimely := true, offerorTimelyValidNotice := true, offerorTimelyRejectNotice := false
      } = some .effectiveAcceptance ∧
    evalLateAcceptance
      { deadlineDay := 100, dispatchDay := some 99, arrivalDay := some 101
      , normallyTimely := true, offerorTimelyValidNotice := false, offerorTimelyRejectNotice := false
      } = some .effectiveAcceptance ∧
    evalLateAcceptance
      { deadlineDay := 100, dispatchDay := some 99, arrivalDay := some 101
      , normallyTimely := true, offerorTimelyValidNotice := false, offerorTimelyRejectNotice := true
      } = some .ineffective ∧
    evalLateAcceptance
      { deadlineDay := 100, dispatchDay := none, arrivalDay := some 101
      , normallyTimely := true, offerorTimelyValidNotice := true, offerorTimelyRejectNotice := false
      } = none ∧
    evalLateAcceptance
      { deadlineDay := 100, dispatchDay := some 99, arrivalDay := none
      , normallyTimely := true, offerorTimelyValidNotice := true, offerorTimelyRejectNotice := false
      } = none := by
  decide

/-- 第 488–489 条具体算例：核验变更价款或者报酬为新要约、内容一致按要约内容成立、
非实质性变更无反对且未禁止变更时以承诺内容为准、要约人及时反对或要约禁止任何变更时不生效。 -/
theorem art488_art489_content_change_concrete :
    evalContentModification
      { substantialProfile := singleSubstantialChange .priceOrRemuneration
      , otherSubstantialChange := false, hasNonSubstantialChange := false
      , offerorTimelyObjects := false, offerForbidsAnyChange := false
      } = (.newOffer, .noContractFormed) ∧
    evalContentModification
      { substantialProfile := noSubstantialChangeProfile
      , otherSubstantialChange := false, hasNonSubstantialChange := false
      , offerorTimelyObjects := false, offerForbidsAnyChange := false
      } = (.effectiveAcceptance, .asOffered) ∧
    evalContentModification
      { substantialProfile := noSubstantialChangeProfile
      , otherSubstantialChange := false, hasNonSubstantialChange := true
      , offerorTimelyObjects := false, offerForbidsAnyChange := false
      } = (.effectiveAcceptance, .asAccepted) ∧
    evalContentModification
      { substantialProfile := noSubstantialChangeProfile
      , otherSubstantialChange := false, hasNonSubstantialChange := true
      , offerorTimelyObjects := true, offerForbidsAnyChange := false
      } = (.ineffective, .noContractFormed) ∧
    evalContentModification
      { substantialProfile := noSubstantialChangeProfile
      , otherSubstantialChange := false, hasNonSubstantialChange := true
      , offerorTimelyObjects := false, offerForbidsAnyChange := true
      } = (.ineffective, .noContractFormed) := by
  decide

/-- Main.lean 演示输出入口：展示第 486–489 条逾期承诺与内容变更判定算例。 -/
def demoOutput : IO Unit := do
  let lateNewOffer : LateAcceptanceInput :=
    { deadlineDay := 100, dispatchDay := some 101, arrivalDay := some 102
    , normallyTimely := true, offerorTimelyValidNotice := false, offerorTimelyRejectNotice := false
    }
  let externalDelayValid : LateAcceptanceInput :=
    { deadlineDay := 100, dispatchDay := some 99, arrivalDay := some 101
    , normallyTimely := true, offerorTimelyValidNotice := false, offerorTimelyRejectNotice := false
    }
  let priceChange : ContentModificationInput :=
    { substantialProfile := singleSubstantialChange .priceOrRemuneration
    , otherSubstantialChange := false, hasNonSubstantialChange := false
    , offerorTimelyObjects := false, offerForbidsAnyChange := false
    }
  let minorChangeValid : ContentModificationInput :=
    { substantialProfile := noSubstantialChangeProfile
    , otherSubstantialChange := false, hasNonSubstantialChange := true
    , offerorTimelyObjects := false, offerForbidsAnyChange := false
    }
  IO.println ""
  IO.println "《民法典》第486-489条逾期承诺与承诺内容变更效力"
  IO.println s!"    - 明文实质性变更要素项数: {allSubstantialItems.length}"
  IO.println s!"    - 期限第100日、第101日逾期发出(无通知): {repr (evalLateAcceptance lateNewOffer)}"
  IO.println s!"    - 第99日发出通常能及时到达但第101日迟到(无异议): {repr (evalLateAcceptance externalDelayValid)}"
  IO.println s!"    - 变更价款(第488条) / 非实质性变更无反对(第489条): {repr (evalContentModification priceChange)} / {repr (evalContentModification minorChangeValid)}"

end CnLaw.Semantics.AcceptanceLateChangeRules
