import CnLaw.Kernel.Basic

/-!
# 劳动仲裁终局裁决的单项金额条件

《劳动争议调解仲裁法》第 47 条第（一）项、《劳动人事争议仲裁办案规则》第 50 条第 1 款。
输入是劳动者依法追索且已划分、归类的裁决事项、各项确定的金额和适用的当地月最低工资标准。
不包括用人单位向劳动者追索赔偿的事项。
这里只核验金额条件，不划分裁决事项，也不确定裁决书类型、救济程序或仲裁时效。
-/

namespace CnLaw.Semantics.LaborArbitrationFinality

/-- 金额门槛约束的四类劳动者追索事项。其他事项不属于此类型。 -/
inductive AwardKind where
  | laborRemuneration
  | workInjuryMedicalCosts
  | economicCompensation
  | damages
  deriving DecidableEq, Repr

/-- 一项已认定的裁决事项，金额是裁决确定数额，而不是申请人请求数额。 -/
structure AwardItem where
  kind : AwardKind
  awardedFen : Nat
  deriving DecidableEq, Repr

/-- 月最低工资及门槛均用整数分表示。 -/
def thresholdFen (monthlyMinimumFen : Nat) : Nat := 12 * monthlyMinimumFen

/-- 等于门槛也符合该项金额条件。零工资基准表示输入无效，不是非终局结论。 -/
def itemWithinCap (monthlyMinimumFen : Nat) (item : AwardItem) : Option Bool :=
  if monthlyMinimumFen = 0 then none
  else some (decide (item.awardedFen ≤ thresholdFen monthlyMinimumFen))

/-- 对非空的同组事项逐项比较，不求和。`some false` 仅表示至少一项超限，
并不把同案其他事项改判为非终局，也不决定裁决书如何制作或处理。 -/
def allItemsWithinCap (monthlyMinimumFen : Nat) (items : List AwardItem) : Option Bool :=
  if monthlyMinimumFen = 0 ∨ items = [] then none
  else some (items.all fun item => decide (item.awardedFen ≤ thresholdFen monthlyMinimumFen))

theorem item_none_iff (monthly : Nat) (item : AwardItem) :
    itemWithinCap monthly item = none ↔ monthly = 0 := by
  simp [itemWithinCap]

theorem item_within_iff (monthly : Nat) (item : AwardItem) :
    itemWithinCap monthly item = some true ↔
      0 < monthly ∧ item.awardedFen ≤ thresholdFen monthly := by
  by_cases h : monthly = 0
  · simp [itemWithinCap, h]
  · simp [itemWithinCap, h, Nat.pos_of_ne_zero h]

theorem item_above_iff (monthly : Nat) (item : AwardItem) :
    itemWithinCap monthly item = some false ↔
      0 < monthly ∧ thresholdFen monthly < item.awardedFen := by
  by_cases h : monthly = 0
  · simp [itemWithinCap, h]
  · simp [itemWithinCap, h, Nat.pos_of_ne_zero h, Nat.not_le]

theorem zero_award_within (monthly : Nat) (kind : AwardKind) (h : 0 < monthly) :
    itemWithinCap monthly ⟨kind, 0⟩ = some true :=
  (item_within_iff _ _).mpr ⟨h, Nat.zero_le _⟩

theorem at_cap_and_one_fen_above (monthly : Nat) (kind : AwardKind) (h : 0 < monthly) :
    itemWithinCap monthly ⟨kind, thresholdFen monthly⟩ = some true ∧
    itemWithinCap monthly ⟨kind, thresholdFen monthly + 1⟩ = some false :=
  ⟨(item_within_iff _ _).mpr ⟨h, Nat.le_refl _⟩,
   (item_above_iff _ _).mpr ⟨h, Nat.lt_succ_self _⟩⟩

theorem group_none_iff (monthly : Nat) (items : List AwardItem) :
    allItemsWithinCap monthly items = none ↔ monthly = 0 ∨ items = [] := by
  by_cases h : monthly = 0 <;> simp [allItemsWithinCap, h]

theorem group_within_iff (monthly : Nat) (items : List AwardItem) :
    allItemsWithinCap monthly items = some true ↔
      0 < monthly ∧ items ≠ [] ∧
        ∀ item ∈ items, item.awardedFen ≤ thresholdFen monthly := by
  by_cases h : monthly = 0
  · simp [allItemsWithinCap, h]
  by_cases e : items = []
  · simp [allItemsWithinCap, e]
  simp [allItemsWithinCap, h, e, Nat.pos_of_ne_zero h, List.all_eq_true]

theorem group_above_iff (monthly : Nat) (items : List AwardItem) :
    allItemsWithinCap monthly items = some false ↔
      0 < monthly ∧ ∃ item ∈ items, thresholdFen monthly < item.awardedFen := by
  by_cases h : monthly = 0
  · simp [allItemsWithinCap, h]
  cases items with
  | nil => simp [allItemsWithinCap]
  | cons first rest =>
    by_cases w : first.awardedFen ≤ thresholdFen monthly
    · simp [allItemsWithinCap, h, Nat.pos_of_ne_zero h, List.all_eq_false, w, Nat.not_le,
        Nat.not_lt.mpr w]
    · simp [allItemsWithinCap, h, Nat.pos_of_ne_zero h, w, Nat.lt_of_not_ge w]

/-- 任意正的月最低工资下，两项各恰达门槛，合计超限但两项仍符合金额条件。 -/
theorem sum_above_but_items_within (monthly : Nat) (a b : AwardKind) (h : 0 < monthly) :
    thresholdFen monthly < thresholdFen monthly + thresholdFen monthly ∧
    allItemsWithinCap monthly [⟨a, thresholdFen monthly⟩, ⟨b, thresholdFen monthly⟩] =
      some true := by
  constructor
  · unfold thresholdFen
    omega
  · apply (group_within_iff _ _).mpr
    simp [h]

theorem wages_and_compensation_example :
    thresholdFen 200_000 = 2_400_000 ∧
    2_400_000 + 1_800_000 = 4_200_000 ∧
    itemWithinCap 200_000 ⟨.laborRemuneration, 2_400_000⟩ = some true ∧
    itemWithinCap 200_000 ⟨.economicCompensation, 1_800_000⟩ = some true ∧
    allItemsWithinCap 200_000
      [⟨.laborRemuneration, 2_400_000⟩, ⟨.economicCompensation, 1_800_000⟩] = some true ∧
    itemWithinCap 200_000 ⟨.laborRemuneration, 2_400_001⟩ = some false ∧
    allItemsWithinCap 200_000
      [⟨.laborRemuneration, 2_400_001⟩, ⟨.economicCompensation, 1_800_000⟩] = some false ∧
    itemWithinCap 200_000 ⟨.laborRemuneration, 2_400_100⟩ = some false := by
  decide

end CnLaw.Semantics.LaborArbitrationFinality
