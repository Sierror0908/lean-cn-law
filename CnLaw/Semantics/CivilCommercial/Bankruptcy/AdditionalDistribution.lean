import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic
import Std.Time.Date.PlainDate

/-! 《中华人民共和国企业破产法》第123条（2006年通过，2007年6月1日施行）。
同日发现的一批不重复财产。按公历日比较，限末日无需顺延、当日事件顺序已核定的情形。
追回依据和可供分配性由外部认定。请求限于债权人向人民法院提出的请求。 -/
namespace CnLaw.Semantics.AdditionalDistribution

open Std.Time Bankruptcy

inductive Closure where
  | art43Para4 | art120NoAssets | art120Final | other
  deriving DecidableEq, Repr

inductive Source where
  | art31 | art32 | art33 | art36 | otherDistributable | deposited | excluded
  deriving DecidableEq, Repr

structure Asset where
  source : Source
  fen : Nat
  deriving Repr

/-- Only newly identified assets count toward the distribution cost. -/
def pool (xs : List Asset) : Nat :=
  sumFen (xs.map fun a => match a.source with
    | .deposited | .excluded => 0
    | _ => a.fen)

theorem pool_cons (a : Asset) (xs : List Asset) :
    pool (a :: xs) = if a.source = .deposited ∨ a.source = .excluded then pool xs
      else a.fen + pool xs := by
  obtain ⟨source, n⟩ := a
  cases source <;> simp [pool, sumFen]

structure Discovery where
  basis : Closure
  closed : PlainDate
  found : PlainDate
  assets : List Asset

def deadline (d : Discovery) : Int := (d.closed.addYearsClip 2).toEpochDay.val

/-- A positive, eligible discovery under paragraph 1, independent of fees or filing. -/
def qualifies (d : Discovery) : Bool :=
  decide (d.basis ≠ .other ∧ d.closed.toEpochDay.val ≤ d.found.toEpochDay.val ∧
    d.found.toEpochDay.val ≤ deadline d ∧ 0 < pool d.assets)

inductive Outcome where
  | outside
  | noCreditorRequest
  | beforeDiscovery
  | lateNeedsReview
  | treasury (grossFen : Nat)
  | requestUnderPlan (netFen : Nat)
  deriving DecidableEq, Repr

/-- The modeled request route. A late filing after timely discovery is reserved.
The net figure is arithmetic only, without an award or a presumption that a plan exists. -/
def assess (d : Discovery) (creditorRequest : Option PlainDate) (fee : Nat) : Outcome :=
  if qualifies d then
    match creditorRequest with
    | none => .noCreditorRequest
    | some r =>
      if r.toEpochDay.val < d.found.toEpochDay.val then .beforeDiscovery
      else if deadline d < r.toEpochDay.val then .lateNeedsReview
      else if pool d.assets < fee then .treasury (pool d.assets)
      else .requestUnderPlan (pool d.assets - fee)
  else .outside

theorem deposit_invariant (d : Discovery) (xs ys : List Asset) (n fee : Nat)
    (r : Option PlainDate) :
    assess { d with assets := xs ++ ⟨.deposited, n⟩ :: ys } r fee =
      assess { d with assets := xs ++ ys } r fee := by
  have h : pool (xs ++ ⟨.deposited, n⟩ :: ys) = pool (xs ++ ys) := by
    induction xs with
    | nil => simp [pool, sumFen]
    | cons a xs ih =>
      simp only [pool, List.cons_append, List.map_cons, sumFen] at ih ⊢
      rw [ih]
  have same : qualifies { d with assets := xs ++ ⟨.deposited, n⟩ :: ys } =
      qualifies { d with assets := xs ++ ys } := by
    apply Bool.eq_iff_iff.mpr
    unfold qualifies
    rw [decide_eq_true_eq, decide_eq_true_eq]
    simp only [deadline, h]
  simp only [assess, same, deadline, h]

theorem outside_iff (d : Discovery) (r : Option PlainDate) (fee : Nat) :
    assess d r fee = .outside ↔ d.basis = .other ∨
      d.found.toEpochDay.val < d.closed.toEpochDay.val ∨
      deadline d < d.found.toEpochDay.val ∨ pool d.assets = 0 := by
  have h : assess d r fee = .outside ↔ qualifies d = false := by
    cases r <;> unfold assess <;> (repeat' split) <;> simp_all
  rw [h, qualifies]
  simp only [decide_eq_false_iff_not]
  by_cases hb : d.basis = .other <;> simp [hb] <;> omega

theorem no_request_iff (d : Discovery) (r : Option PlainDate) (fee : Nat) :
    assess d r fee = .noCreditorRequest ↔ qualifies d ∧ r = none := by
  cases r <;> unfold assess <;> (repeat' split) <;> simp_all

theorem premature_iff (d : Discovery) (r : PlainDate) (fee : Nat) :
    assess d (some r) fee = .beforeDiscovery ↔
      qualifies d ∧ r.toEpochDay.val < d.found.toEpochDay.val := by
  unfold assess
  simp only
  (repeat' split) <;> simp_all

theorem late_iff (d : Discovery) (r : PlainDate) (fee : Nat) :
    assess d (some r) fee = .lateNeedsReview ↔ qualifies d ∧ deadline d < r.toEpochDay.val := by
  simp only [assess, qualifies, decide_eq_true_eq]
  (repeat' split) <;> simp_all <;> omega

def timely (d : Discovery) (r : PlainDate) : Prop :=
  qualifies d ∧ d.found.toEpochDay.val ≤ r.toEpochDay.val ∧ r.toEpochDay.val ≤ deadline d

theorem treasury_iff (d : Discovery) (r : PlainDate) (fee n : Nat) :
    assess d (some r) fee = .treasury n ↔
      timely d r ∧ pool d.assets < fee ∧ pool d.assets = n := by
  simp only [assess, timely]
  (repeat' split) <;> simp_all <;> omega

theorem plan_iff (d : Discovery) (r : PlainDate) (fee n : Nat) :
    assess d (some r) fee = .requestUnderPlan n ↔
      timely d r ∧ fee + n = pool d.assets := by
  simp only [assess, timely]
  (repeat' split) <;> simp_all <;> omega

theorem exact_fee (d : Discovery) (r : PlainDate) (h : timely d r) :
    assess d (some r) (pool d.assets) = .requestUnderPlan 0 :=
  (plan_iff ..).2 ⟨h, rfl⟩

theorem one_fen_short (d : Discovery) (r : PlainDate) (h : timely d r) :
    assess d (some r) (pool d.assets + 1) = .treasury (pool d.assets) :=
  (treasury_iff ..).2 ⟨h, Nat.lt_succ_self _, rfl⟩

theorem zero_fee (d : Discovery) (r : PlainDate) (h : timely d r) :
    assess d (some r) 0 = .requestUnderPlan (pool d.assets) :=
  (plan_iff ..).2 ⟨h, Nat.zero_add _⟩

theorem last_day (d : Discovery) (h : qualifies d) :
    assess d (some (d.closed.addYearsClip 2)) 0 = .requestUnderPlan (pool d.assets) := by
  apply zero_fee
  refine ⟨h, ?_, Int.le_refl _⟩
  exact (of_decide_eq_true h).2.2.1

private def sample (found : PlainDate) (fen : Nat) : Outcome :=
  assess ⟨.art120Final, .ofYearMonthDayClip 2022 3 1, found,
    [⟨.otherDistributable, fen⟩]⟩ (some found) 100000

example : sample (.ofYearMonthDayClip 2023 9 1) 99900 = .treasury 99900 := by decide
example : sample (.ofYearMonthDayClip 2023 9 1) 100000 = .requestUnderPlan 0 := by decide
example : sample (.ofYearMonthDayClip 2023 9 1) 120000 = .requestUnderPlan 20000 := by decide
example : sample (.ofYearMonthDayClip 2024 3 2) 120000 = .outside := by decide

end CnLaw.Semantics.AdditionalDistribution
