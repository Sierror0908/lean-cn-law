import Std

/-! 《广东省工伤保险条例》2019 年修正，2019-07-01 起施行。
第 31 条、第 32 条第 2 款、第 33 条及第 64 条。限已确认的正常参保离职结算。
https://rsj.gz.gov.cn/zcfg/flfg/content/post_9333933.html -/

namespace CnLaw.Semantics.GuangdongInjuryExit

inductive Grade where
  | five | six | seven | eight | nine | ten
  deriving DecidableEq, Repr

/-- 已核实的离职事实。两种合同终止合为一项，依法解除单列。 -/
structure Exit where
  ordinaryCoverage : Bool
  workerRequested : Bool
  contractEnded : Bool
  lawfullyRescinded : Bool
  receivesBasicPension : Bool
  died : Bool

def eligible (g : Grade) (e : Exit) : Bool :=
  e.ordinaryCoverage && match g with
  | .five | .six => e.workerRequested
  | _ => (e.contractEnded || e.lawfullyRescinded) && !e.receivesBasicPension && !e.died

theorem article31 (g : Grade) (h : g = .five ∨ g = .six) (e : Exit) :
    eligible g e = true ↔ e.ordinaryCoverage = true ∧ e.workerRequested = true := by
  rcases h with rfl | rfl <;> simp [eligible]

theorem article32 (g : Grade) (h₅ : g ≠ .five) (h₆ : g ≠ .six) (e : Exit) :
    eligible g e = true ↔ e.ordinaryCoverage = true ∧
      (e.contractEnded = true ∨ e.lawfullyRescinded = true) ∧
      e.receivesBasicPension = false ∧ e.died = false := by
  cases g <;> simp_all [eligible, and_assoc]

/-- 对应时点前十二个月内已核实的缴费工资合计、实际缴费月数及适用年度均资（分）。 -/
structure Window where
  total : Nat
  months : Nat
  province : Nat
  city : Nat

def Window.valid (w : Window) : Prop :=
  0 < w.total ∧ 1 ≤ w.months ∧ w.months ≤ 12 ∧ 0 < w.province ∧ 0 < w.city

instance (w : Window) : Decidable w.valid := by unfold Window.valid; infer_instance

def bound (avg ref : Rat) : Rat :=
  max (ref * (3/5)) (min avg (ref * 3))

def Window.wage (w : Window) : Rat :=
  bound ((w.total : Rat) / w.months) (max w.province w.city : Nat)

theorem higher_city (w : Window) (h : w.province ≤ w.city) :
    w.wage = bound ((w.total : Rat) / w.months) w.city := by
  simp [Window.wage, Nat.max_eq_right h]

theorem province_applies (w : Window) (h : w.city ≤ w.province) :
    w.wage = bound ((w.total : Rat) / w.months) w.province := by
  simp [Window.wage, Nat.max_eq_left h]

theorem floor_inclusive (a r : Rat) (h : a ≤ r * (3/5)) :
    bound a r = r * (3/5) := by
  simp only [bound, Rat.max_def, Rat.min_def]
  split <;> split <;> grind

theorem inside_inclusive (a r : Rat) (lo : r * (3/5) ≤ a) (hi : a ≤ r * 3) :
    bound a r = a := by
  simp [bound, Rat.max_def, Rat.min_def, hi, lo]

theorem cap_inclusive (a r : Rat) (hr : 0 ≤ r) (h : r * 3 ≤ a) :
    bound a r = r * 3 := by
  have limits := Rat.mul_le_mul_of_nonneg_left (show (3/5 : Rat) ≤ 3 by decide +kernel) hr
  simp only [bound, Rat.max_def, Rat.min_def]
  grind

def basis (injury departure : Window) : Rat :=
  max injury.wage departure.wage

theorem keep_personal (i d : Window) (h : d.wage ≤ i.wage) :
    basis i d = i.wage := by
  unfold basis
  rw [Rat.max_def]
  split
  · exact Rat.le_antisymm h (by assumption)
  · rfl

theorem use_departure (i d : Window) (h : i.wage ≤ d.wage) :
    basis i d = d.wage := by
  simp [basis, Rat.max_def, h]

/-- 基金医疗、单位就业，依次为两项补助的月数。 -/
def months : Grade → Nat × Nat
  | .five => (10, 50)
  | .six => (8, 40)
  | .seven => (6, 25)
  | .eight => (4, 15)
  | .nine => (2, 8)
  | .ten => (1, 4)

structure Settlement where
  fundMedicalFen : Rat
  employerEmploymentFen : Rat
  insuranceEnds : Bool
  deriving DecidableEq, Repr

/-- none 只表示不能按本模型结算。成功时终结工伤保险关系。 -/
def settle (g : Grade) (e : Exit) (i d : Window) : Option Settlement :=
  if eligible g e = true ∧ i.valid ∧ d.valid then
    some ⟨basis i d * (months g).1, basis i d * (months g).2, true⟩
  else none

theorem settle_iff (g : Grade) (e : Exit) (i d : Window) (s : Settlement) :
    settle g e i d = some s ↔ eligible g e = true ∧ i.valid ∧ d.valid ∧
      s.fundMedicalFen = basis i d * (months g).1 ∧
      s.employerEmploymentFen = basis i d * (months g).2 ∧ s.insuranceEnds = true := by
  cases s
  unfold settle
  split <;> simp_all <;> grind

theorem no_settlement_iff (g : Grade) (e : Exit) (i d : Window) :
    settle g e i d = none ↔ eligible g e = false ∨ ¬ i.valid ∨ ¬ d.valid := by
  simp [settle]
  grind

theorem invalid_window_iff (w : Window) :
    ¬ w.valid ↔ w.total = 0 ∨ w.months = 0 ∨ 12 < w.months ∨
      w.province = 0 ∨ w.city = 0 := by
  unfold Window.valid
  omega

theorem exclusion (g : Grade) (h₅ : g ≠ .five) (h₆ : g ≠ .six) (e : Exit)
    (h : e.receivesBasicPension = true ∨ e.died = true) (i d : Window) :
    settle g e i d = none := by
  apply (no_settlement_iff ..).mpr
  left
  cases he : eligible g e with
  | false => rfl
  | true =>
    obtain ⟨_, _, hp, hd⟩ := (article32 g h₅ h₆ e).mp he
    simp [hp, hd] at h

def gradeEight (pension : Bool) :=
  settle .eight ⟨true, false, false, true, pension, false⟩
    ⟨8400000, 12, 1000000, 900000⟩ ⟨6400000, 8, 1000000, 900000⟩

theorem grade_eight_payments :
    gradeEight false = some ⟨3200000, 12000000, true⟩ ∧ gradeEight true = none := by
  decide +kernel

example : settle .five ⟨true, true, false, false, false, false⟩
    ⟨60000, 1, 100000, 100000⟩ ⟨300001, 3, 100000, 100000⟩ =
    some ⟨3000010/3, 15000050/3, true⟩ := by decide +kernel

end CnLaw.Semantics.GuangdongInjuryExit
