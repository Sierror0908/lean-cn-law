import Init

/-!
# CnLaw.Semantics.AbortionLeaveDays — 《女职工劳动保护特别规定》流产产假天数语义建模与核验

本模块基于仓库已收录的 `corpus/women_workers_protection.md`（《女职工劳动保护特别规定》，中华人民共和国国务院令第 619 号，2012 年 4 月 28 日公布施行，第 13 行、第 31 行），对第七条第二款女职工流产产假天数规则及第二条适用范围前提进行 Lean 4 正面核验。

计量口径：怀孕满月数与产假天数统一以非负整数（`Nat`）表示；适用范围、流产事实及怀孕满月数均以 `Option` 承载，事实未查明时返回 `none`，不作静默推定。

## 核验内容

1. **适用范围与流产事实前提**（第 2 条、第 7 条第 2 款）：依据“中华人民共和国境内的国家机关、企业、事业单位、社会团体、个体经济组织以及其他社会组织等用人单位及其女职工，适用本规定”，仅当用人单位与女职工属于本规定适用范围且流产事实已由外部确认时，方产生本款流产产假；任一前提缺失（`none`）返回 `none`，明确不适用或未发生流产（`some false`）返回不适用（`notApplicable`）。
2. **两档法定流产产假天数与分档单调性**（第 7 条第 2 款）：依据“女职工怀孕未满4个月流产的，享受15天产假；怀孕满4个月流产的，享受42天产假”，经证明：满月数小于 4 时产假恒为 15 天，满月数达到 4 及以上时产假恒为 42 天；产假天数随怀孕满月数单调不减，且恒落于 15 天至 42 天闭区间内。具体算例：怀孕满 3 个月流产享受 15 天产假，怀孕满 4 个月流产享受 42 天产假——相差 1 个月即增加 27 天法定产假。
3. **已休与剩余流产产假守恒**（第 7 条第 2 款）：在已休天数不超过法定流产产假天数的前提下，已休天数与剩余天数之和恒等于法定产假天数；已休天数超过法定天数时返回 `none`，不推断其他休假依据。

建模边界：本模块与既有 `CnLaw/Semantics/Social/LaborContract/MaternityLeave.lean`（仅建模第 7 条第 1 款生育产假 98 天及难产、多胞胎加假）条文不重叠、分工互补；本模块不建模第 8 条生育津贴及医疗费用支付、各省市地方延长产假规定，亦不建模流产事实与孕周的医学认定——上述裁量与医学事实由外部认定。
-/

namespace CnLaw.Semantics.AbortionLeaveDays

/-! ## 一、流产产假分档与核心计算（第 2 条、第 7 条第 2 款） -/

/-- 流产产假法定档次（第 7 条第 2 款）：区分怀孕未满 4 个月与怀孕满 4 个月两档。 -/
inductive AbortionLeaveTier where
  | underFourMonths
  | fourMonthsOrMore
  deriving DecidableEq, Repr

/-- 各档次对应的法定流产产假天数（第 7 条第 2 款）：“女职工怀孕未满4个月流产的，享受15天产假；怀孕满4个月流产的，享受42天产假。” -/
def tierDays : AbortionLeaveTier → Nat
  | .underFourMonths => 15
  | .fourMonthsOrMore => 42

/-- 依据怀孕满月数判定流产产假档次（第 7 条第 2 款）：未满 4 个月入第一档，满 4 个月及以上入第二档。 -/
def classifyAbortionTier (completedMonths : Nat) : AbortionLeaveTier :=
  if completedMonths < 4 then .underFourMonths else .fourMonthsOrMore

/-- 依据怀孕满月数直接计算法定流产产假天数（第 7 条第 2 款）。 -/
def entitledDays (completedMonths : Nat) : Nat :=
  tierDays (classifyAbortionTier completedMonths)

/-- 流产产假核定输入（第 2 条、第 7 条第 2 款）：各项前置事实均以 `Option` 承载，缺失时不静默推定。 -/
structure AbortionLeaveInput where
  /-- 是否属于第 2 条规定的用人单位及女职工范围。 -/
  withinScope : Option Bool
  /-- 是否已由外部确认发生流产事实。 -/
  abortionConfirmed : Option Bool
  /-- 流产时已怀孕的整月数（未满 4 表示未满 4 个月，大于等于 4 表示满 4 个月）。 -/
  gestationCompletedMonths : Option Nat
  deriving DecidableEq, Repr

/-- 流产产假核定结果：区分依法享有产假与不适用本款两种情形。 -/
inductive AbortionLeaveOutcome where
  | entitled (tier : AbortionLeaveTier) (days : Nat)
  | notApplicable
  deriving DecidableEq, Repr

/-- 流产产假资格与天数核定函数（第 2 条、第 7 条第 2 款）：前置事实任一缺失返回 `none`，明确不适用或未发生流产返回 `notApplicable`，均满足时按怀孕满月数核定 15 天或 42 天。 -/
def evalAbortionLeave (inp : AbortionLeaveInput) : Option AbortionLeaveOutcome :=
  match inp.withinScope with
  | none => none
  | some false => some .notApplicable
  | some true =>
    match inp.abortionConfirmed with
    | none => none
    | some false => some .notApplicable
    | some true =>
      match inp.gestationCompletedMonths with
      | none => none
      | some m => some (.entitled (classifyAbortionTier m) (entitledDays m))

/-- 已休天数与剩余天数拆算（第 7 条第 2 款）：仅在已休天数不超过法定天数时返回 `(已休天数, 剩余天数)`，超出时返回 `none` 不推断其他假别。 -/
def splitTakenRemaining (statutoryDays takenDays : Nat) : Option (Nat × Nat) :=
  if takenDays ≤ statutoryDays then some (takenDays, statutoryDays - takenDays) else none

/-! ## 二、法定档次、单调性与不变量证明（第 7 条第 2 款） -/

/-- 档次划分充要定理（第 7 条第 2 款）：落入未满 4 个月档次当且仅当怀孕满月数小于 4。 -/
theorem art7_2_tier_under_four_iff (m : Nat) :
    classifyAbortionTier m = .underFourMonths ↔ m < 4 := by
  unfold classifyAbortionTier
  split <;> simp_all

/-- 未满 4 个月流产产假定理（第 7 条第 2 款）：怀孕满月数小于 4 时，法定流产产假恒为 15 天。 -/
theorem art7_2_under_four_months_fifteen (m : Nat) (h : m < 4) :
    entitledDays m = 15 := by
  unfold entitledDays classifyAbortionTier
  simp [h, tierDays]

/-- 满 4 个月流产产假定理（第 7 条第 2 款）：怀孕满月数达到 4 及以上时，法定流产产假恒为 42 天。 -/
theorem art7_2_four_months_or_more_fortytwo (m : Nat) (h : 4 ≤ m) :
    entitledDays m = 42 := by
  unfold entitledDays classifyAbortionTier
  have hlt : ¬ m < 4 := by omega
  simp [hlt, tierDays]

/-- 两档精确分界与差额定理（第 7 条第 2 款）：怀孕满 3 个月为 15 天、满 4 个月为 42 天，两档相差 27 天。 -/
theorem art7_2_three_vs_four_months_exact :
    entitledDays 3 = 15 ∧ entitledDays 4 = 42 ∧ entitledDays 4 - entitledDays 3 = 27 := by
  decide

/-- 流产产假单调不减定理（第 7 条第 2 款）：怀孕满月数越多，法定流产产假天数不少于较短孕期。 -/
theorem art7_2_entitled_days_monotone (m1 m2 : Nat) (h : m1 ≤ m2) :
    entitledDays m1 ≤ entitledDays m2 := by
  unfold entitledDays classifyAbortionTier
  split <;> split <;> simp [tierDays] <;> omega

/-- 流产产假取值穷尽定理（第 7 条第 2 款）：法定流产产假天数非 15 即 42，无第三种取值。 -/
theorem art7_2_entitled_days_two_values (m : Nat) :
    entitledDays m = 15 ∨ entitledDays m = 42 := by
  unfold entitledDays classifyAbortionTier
  split <;> simp [tierDays]

/-- 流产产假上下界定理（第 7 条第 2 款）：任意孕周下的法定流产产假均不少于 15 天且不超过 42 天。 -/
theorem art7_2_entitled_days_bounds (m : Nat) :
    15 ≤ entitledDays m ∧ entitledDays m ≤ 42 := by
  rcases art7_2_entitled_days_two_values m with h | h <;> omega

/-! ## 三、前置事实缺失保留与资格核定定理（第 2 条、第 7 条第 2 款） -/

/-- 适用范围缺失保留定理（第 2 条）：用人单位及女职工适用范围未查明时返回 `none`，不静默推定。 -/
theorem art7_2_missing_scope_returns_none (inp : AbortionLeaveInput)
    (h : inp.withinScope = none) :
    evalAbortionLeave inp = none := by
  unfold evalAbortionLeave
  simp [h]

/-- 流产事实缺失保留定理（第 7 条第 2 款）：适用本规定但流产事实未查明时返回 `none`。 -/
theorem art7_2_missing_abortion_fact_returns_none (inp : AbortionLeaveInput)
    (hScope : inp.withinScope = some true)
    (hAbort : inp.abortionConfirmed = none) :
    evalAbortionLeave inp = none := by
  unfold evalAbortionLeave
  simp [hScope, hAbort]

/-- 孕月缺失保留定理（第 7 条第 2 款）：适用本规定且已确认流产但怀孕满月数未查明时返回 `none`。 -/
theorem art7_2_missing_months_returns_none (inp : AbortionLeaveInput)
    (hScope : inp.withinScope = some true)
    (hAbort : inp.abortionConfirmed = some true)
    (hMonths : inp.gestationCompletedMonths = none) :
    evalAbortionLeave inp = none := by
  unfold evalAbortionLeave
  simp [hScope, hAbort, hMonths]

/-- 范围外不适用定理（第 2 条）：明确不属于本规定适用范围时返回 `notApplicable`。 -/
theorem art7_2_out_of_scope_not_applicable (inp : AbortionLeaveInput)
    (hScope : inp.withinScope = some false) :
    evalAbortionLeave inp = some .notApplicable := by
  unfold evalAbortionLeave
  simp [hScope]

/-- 未发生流产不适用定理（第 7 条第 2 款）：适用本规定但明确未发生流产时返回 `notApplicable`。 -/
theorem art7_2_no_abortion_not_applicable (inp : AbortionLeaveInput)
    (hScope : inp.withinScope = some true)
    (hAbort : inp.abortionConfirmed = some false) :
    evalAbortionLeave inp = some .notApplicable := by
  unfold evalAbortionLeave
  simp [hScope, hAbort]

/-- 资格齐备精确核定定理（第 2 条、第 7 条第 2 款）：三项前提均已查明且成立时，精确返回对应档次与法定天数。 -/
theorem art7_2_confirmed_entitled_exact (inp : AbortionLeaveInput) (m : Nat)
    (hScope : inp.withinScope = some true)
    (hAbort : inp.abortionConfirmed = some true)
    (hMonths : inp.gestationCompletedMonths = some m) :
    evalAbortionLeave inp = some (.entitled (classifyAbortionTier m) (entitledDays m)) := by
  unfold evalAbortionLeave
  simp [hScope, hAbort, hMonths]

/-! ## 四、已休与剩余天数守恒及具体算例（第 7 条第 2 款） -/

/-- 已休与剩余天数守恒定理（第 7 条第 2 款）：已休天数不超过法定天数时，拆算成功且已休天数加剩余天数恒等于法定流产产假天数。 -/
theorem art7_2_taken_remaining_conserved (m taken : Nat) (h : taken ≤ entitledDays m) :
    splitTakenRemaining (entitledDays m) taken = some (taken, entitledDays m - taken) ∧
    taken + (entitledDays m - taken) = entitledDays m := by
  unfold splitTakenRemaining
  constructor
  · simp [h]
  · omega

/-- 超休不推断定理（第 7 条第 2 款）：已休天数超过法定流产产假天数时返回 `none`，不静默归零或推断其他假别。 -/
theorem art7_2_over_taken_returns_none (m taken : Nat) (h : entitledDays m < taken) :
    splitTakenRemaining (entitledDays m) taken = none := by
  unfold splitTakenRemaining
  have hle : ¬ taken ≤ entitledDays m := by omega
  simp [hle]

/-- 具体算例一（第 2 条、第 7 条第 2 款）：核验 0 个月、3 个月、4 个月、7 个月四组孕月、不适用情形及三类 `none` 缺失分支。 -/
theorem art7_2_concrete_tiers_and_none :
    evalAbortionLeave ⟨some true, some true, some 0⟩ = some (.entitled .underFourMonths 15) ∧
    evalAbortionLeave ⟨some true, some true, some 3⟩ = some (.entitled .underFourMonths 15) ∧
    evalAbortionLeave ⟨some true, some true, some 4⟩ = some (.entitled .fourMonthsOrMore 42) ∧
    evalAbortionLeave ⟨some true, some true, some 7⟩ = some (.entitled .fourMonthsOrMore 42) ∧
    evalAbortionLeave ⟨some false, some true, some 4⟩ = some .notApplicable ∧
    evalAbortionLeave ⟨some true, some false, some 4⟩ = some .notApplicable ∧
    evalAbortionLeave ⟨none, some true, some 4⟩ = none ∧
    evalAbortionLeave ⟨some true, none, some 4⟩ = none ∧
    evalAbortionLeave ⟨some true, some true, none⟩ = none := by
  decide

/-- 具体算例二（第 7 条第 2 款）：核验满 3 个月（15 天）与满 4 个月（42 天）已休与剩余天数拆算守恒及超休返回 `none`。 -/
theorem art7_2_concrete_split_conservation :
    splitTakenRemaining (entitledDays 3) 10 = some (10, 5) ∧
    splitTakenRemaining (entitledDays 3) 15 = some (15, 0) ∧
    splitTakenRemaining (entitledDays 3) 16 = none ∧
    splitTakenRemaining (entitledDays 4) 20 = some (20, 22) ∧
    splitTakenRemaining (entitledDays 4) 42 = some (42, 0) ∧
    splitTakenRemaining (entitledDays 4) 43 = none := by
  decide

/-- 演示输出。 -/
def demoOutput : String :=
  "AbortionLeaveDays verified: <4 months = 15 days, >=4 months = 42 days (17 public theorems)."

end CnLaw.Semantics.AbortionLeaveDays
