import Init

/-!
# 就业补助资金管理办法（财社〔2026〕1号）第5条第（三）项、第9、10条
https://sbs.mof.gov.cn/zxzyzf/jybzzj/202601/t20260119_3982161.htm

第26条规定自发布之日起施行，财社〔2023〕181号同时废止。
只核第5条单次初核。身份、就业参保与时际适用已核实，金额以分计。基数与上限只取补贴前实缴额，申请时点不建模。
期间为整月。第9条省级具体标准另核。第7条公益性岗位再次安置另案处理。
-/

namespace CnLaw.Semantics.EmploymentSubsidy

structure Contributions where
  pension : Nat
  medical : Nat
  unemployment : Nat
  personalDue : Nat
  other : Nat

def Contributions.base (c : Contributions) : Nat :=
  c.pension + c.medical + c.unemployment

/-- 距法定退休的月数固定在初次核定日，延长决定为外部事实。 -/
structure InitialReview where
  remaining : Nat
  extensionGranted : Bool

def term (r : InitialReview) : Nat :=
  if r.remaining < 60 ∧ r.extensionGranted then r.remaining
  else min 36 r.remaining

/-- 第5条第（三）项第1、2目。recent 指离校2年内未就业，paid 为灵活就业后实缴。 -/
inductive Route where
  | graduateHire (graduationYear recent smallOrMicro : Bool) (contractMonths : Nat)
      (paid : Contributions)
  | graduateFlexible (recent : Bool) (paid : Nat)
  | hardshipHire (review : InitialReview) (paid : Contributions)
  | hardshipFlexible (review : InitialReview) (paid : Nat)

structure Screening where
  duplicateUnemploymentSubsidy : Bool
  onPublicEstablishment : Bool
  prohibitedExpenditure : Bool
  deriving DecidableEq

/-- 第10条第1款核资金列支，第3款所涉领取后用途不参与判断。 -/
def clear : Screening := ⟨false, false, false⟩

inductive Amount where
  | employerBase (fen : Nat)
  | flexibleCeiling (fen : Nat)
  deriving DecidableEq, Repr

structure Limits where
  amount : Amount
  months : Nat
  deriving DecidableEq, Repr

def ceiling (paid : Nat) : Nat := 2 * paid / 3

def Route.paid : Route → Nat
  | .graduateHire _ _ _ _ c | .hardshipHire _ c => c.base
  | .graduateFlexible _ p | .hardshipFlexible _ p => p

def Route.qualified : Route → Bool
  | .graduateHire y recent small m _ => (y || recent) && small && decide (12 ≤ m)
  | .graduateFlexible recent _ => recent
  | .hardshipHire .. | .hardshipFlexible .. => true

def Route.limits : Route → Limits
  | .graduateHire _ _ _ _ c => ⟨.employerBase c.base, 12⟩
  | .graduateFlexible _ p => ⟨.flexibleCeiling (ceiling p), 24⟩
  | .hardshipHire r c => ⟨.employerBase c.base, term r⟩
  | .hardshipFlexible r p => ⟨.flexibleCeiling (ceiling p), term r⟩

/-- 只给出可用的计算依据。零实缴或没有剩余整月时不产生依据。 -/
def assess (s : Screening) (a : Route) : Option Limits :=
  if s = clear ∧ a.qualified ∧ 0 < a.paid ∧ 0 < a.limits.months then some a.limits
  else none

theorem rejected_iff (s : Screening) (a : Route) :
    assess s a = none ↔ s ≠ clear ∨ a.qualified = false ∨ a.paid = 0 ∨
      a.limits.months = 0 := by
  by_cases hs : s = clear <;> cases hq : a.qualified <;> simp [assess, hs, hq] <;> omega

theorem excluded (s : Screening) (a : Route)
    (h : s.duplicateUnemploymentSubsidy ∨ s.onPublicEstablishment ∨ s.prohibitedExpenditure) :
    assess s a = none := by
  apply (rejected_iff s a).mpr
  exact Or.inl (by intro e; subst s; simp [clear] at h)

theorem prior_payment (s : Screening) (a : Route) (l : Limits)
    (h : assess s a = some l) : 0 < a.paid ∧ l = a.limits := by
  unfold assess at h
  split at h
  · rename_i ok
    exact ⟨ok.2.2.1, (Option.some.inj h).symm⟩
  · contradiction

theorem graduate_hire_iff (y recent small : Bool) (m : Nat) (c : Contributions) :
    assess clear (.graduateHire y recent small m c) = some ⟨.employerBase c.base, 12⟩ ↔
      (y ∨ recent) ∧ small ∧ 12 ≤ m ∧ 0 < c.base := by
  simp [assess, Route.qualified, Route.paid, Route.limits, and_assoc, Nat.ne_zero_iff_zero_lt]

theorem graduate_flexible_iff (recent : Bool) (p : Nat) :
    assess clear (.graduateFlexible recent p) = some ⟨.flexibleCeiling (ceiling p), 24⟩ ↔
      recent ∧ 0 < p := by
  simp [assess, Route.qualified, Route.paid, Route.limits, Nat.ne_zero_iff_zero_lt]

theorem excluded_shares (s : Screening) (c : Contributions) (personal other m : Nat)
    (y recent small : Bool) (r : InitialReview) :
    let d := { c with personalDue := personal, other := other }
    assess s (.graduateHire y recent small m c) = assess s (.graduateHire y recent small m d) ∧
    assess s (.hardshipHire r c) = assess s (.hardshipHire r d) := by
  exact ⟨rfl, rfl⟩

theorem ceiling_iff (paid proposed : Nat) :
    proposed ≤ ceiling paid ↔ 3 * proposed ≤ 2 * paid := by
  unfold ceiling
  omega

theorem last_fen (paid : Nat) :
    3 * ceiling paid ≤ 2 * paid ∧ 2 * paid < 3 * (ceiling paid + 1) := by
  unfold ceiling
  omega

theorem ordinary (r : InitialReview) (h : 60 ≤ r.remaining) : term r = 36 := by
  simp [term, Nat.not_lt.mpr h, Nat.min_eq_left (show 36 ≤ r.remaining by omega)]

theorem near_retirement (r : InitialReview) (h : r.remaining < 60) :
    term r = if r.extensionGranted then r.remaining else min 36 r.remaining := by
  simp [term, h]

theorem over_three_years_iff (r : InitialReview) :
    36 < term r ↔ 36 < r.remaining ∧ r.remaining < 60 ∧ r.extensionGranted := by
  unfold term
  by_cases h : r.extensionGranted = true
  · simp [h]; split <;> omega
  · simp [h]; omega

theorem term_bounds (r : InitialReview) :
    term r ≤ r.remaining ∧ term r ≤ 60 ∧ (0 < term r ↔ 0 < r.remaining) := by
  unfold term
  split <;> omega

theorem hardship_hire_iff (r : InitialReview) (c : Contributions) :
    assess clear (.hardshipHire r c) = some ⟨.employerBase c.base, term r⟩ ↔
      0 < c.base ∧ 0 < r.remaining := by
  simp [assess, Route.qualified, Route.paid, Route.limits, (term_bounds r).2.2, Nat.ne_zero_iff_zero_lt]

theorem hardship_flexible_iff (r : InitialReview) (p : Nat) :
    assess clear (.hardshipFlexible r p) = some ⟨.flexibleCeiling (ceiling p), term r⟩ ↔
      0 < p ∧ 0 < r.remaining := by
  simp [assess, Route.qualified, Route.paid, Route.limits, (term_bounds r).2.2, Nat.ne_zero_iff_zero_lt]

theorem retirement_examples :
    assess clear (.hardshipFlexible ⟨60, true⟩ 90000) = some ⟨.flexibleCeiling 60000, 36⟩ ∧
    assess clear (.hardshipFlexible ⟨59, false⟩ 90000) = some ⟨.flexibleCeiling 60000, 36⟩ ∧
    assess clear (.hardshipFlexible ⟨59, true⟩ 90000) = some ⟨.flexibleCeiling 60000, 59⟩ := by
  decide

def demoOutput : IO Unit := do
  for r in [InitialReview.mk 60 true, ⟨59, false⟩, ⟨59, true⟩] do
    IO.println s!"就业困难人员灵活就业实缴900元，初核距退休{r.remaining}月，延长标记{r.extensionGranted}：{repr (assess clear (.hardshipFlexible r 90000))}"

end CnLaw.Semantics.EmploymentSubsidy
