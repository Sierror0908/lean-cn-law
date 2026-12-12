import CnLaw.Kernel.Basic

/-!
《住房公积金管理条例》2026 年第三次修订，2026-09-20 起施行。
https://xzfg.moj.gov.cn/front/law/detail?LawID=1822
第 13 条第 2 款、第 14 条第 1 款、第 39 条。仅查新设单位当前未办事项。
设立为日零，输入为已核实的计期日序，不推算节假日或处理跨版本案件。
-/

namespace CnLaw.Semantics.HousingFundOpening

inductive Duty where
  | registration
  | opening
  deriving DecidableEq

/-- 同一单位（开户时还须为同一职工）的管理中心责令，末日含当日。 -/
structure Order where
  duty : Duty
  effective : Nat
  last : Nat

inductive Stage where
  | withinTime
  | requireOrder
  | underOrder
  | fineThreshold
  deriving DecidableEq

/-- 仅对仍未办的事项判定。无责令与事实不明须在输入前区分。
错项、过早、未来或倒置的责令记录返回 none。 -/
def pending (duty : Duty) (due today : Nat) (order : Option Order) : Option Stage :=
  match order with
  | none => some (if today ≤ due then .withinTime else .requireOrder)
  | some o =>
    if o.duty = duty ∧ due < o.effective ∧ o.effective ≤ today ∧ o.effective ≤ o.last then
      some (if today ≤ o.last then .underOrder else .fineThreshold)
    else none

/-- 职工已有账户时不重复开户。completed 包括补办。 -/
inductive Account where
  | missing
  | existing
  | completed

inductive Progress where
  | unregistered
  | registered (day : Nat) (account : Account)

/-- 第 14 条第 1 款。none 表示无当前待办或记录不适用，不表示既往免责。 -/
def assess (today : Nat) (p : Progress) (order : Option Order) : Option Stage :=
  match p with
  | .unregistered => pending .registration 30 today order
  | .registered day .missing =>
    if day ≤ today then pending .opening (day + 20) today order else none
  | .registered _ _ => none

/-- 第 39 条通常法定幅度，单位为分。仅核对条款门槛及幅度。 -/
def inFineRange (result : Option Stage) (fen : Nat) : Prop :=
  result = some .fineThreshold ∧ 5000000 ≤ fen ∧ fen ≤ 30000000

theorem registration_window (t : Nat) :
    assess t .unregistered none =
      some (if t ≤ 30 then .withinTime else .requireOrder) := rfl

theorem opening_window (r elapsed : Nat) :
    assess (r + elapsed) (.registered r .missing) none =
      some (if elapsed ≤ 20 then .withinTime else .requireOrder) := by
  simp [assess, pending]

theorem inactive (r t : Nat) (o : Option Order) :
    assess t (.registered r .existing) o = none ∧
    assess t (.registered r .completed) o = none ∧
    (t < r → assess t (.registered r .missing) o = none) := by
  simp [assess]
  intro h
  simp [Nat.not_le.mpr h]

theorem invalid_order_iff (d : Duty) (due t : Nat) (o : Order) :
    pending d due t (some o) = none ↔
      o.duty ≠ d ∨ o.effective ≤ due ∨ t < o.effective ∨ o.last < o.effective := by
  simp only [pending]
  split <;> simp_all <;> grind

theorem under_order_iff (d : Duty) (due t : Nat) (o : Order) :
    pending d due t (some o) = some .underOrder ↔
      o.duty = d ∧ due < o.effective ∧ o.effective ≤ t ∧ t ≤ o.last := by
  simp only [pending]
  grind

theorem fine_iff (d : Duty) (due t : Nat) (order : Option Order) :
    pending d due t order = some .fineThreshold ↔
      ∃ o, order = some o ∧ o.duty = d ∧ due < o.effective ∧
        o.effective ≤ o.last ∧ o.last < t := by
  cases order with
  | none => simp [pending]; split <;> simp
  | some o =>
    simp only [pending, Option.some.injEq, exists_eq_left']
    grind

theorem opening_fine_iff (r t : Nat) (order : Option Order) (fen : Nat) :
    inFineRange (assess t (.registered r .missing) order) fen ↔
      (∃ o, order = some o ∧ o.duty = .opening ∧ r + 20 < o.effective ∧
        o.effective ≤ o.last ∧ o.last < t) ∧ 5000000 ≤ fen ∧ fen ≤ 30000000 := by
  simp only [inFineRange, assess]
  split
  · rw [fine_iff]
  · simp
    grind

theorem registration_fine_iff (t : Nat) (order : Option Order) (fen : Nat) :
    inFineRange (assess t .unregistered order) fen ↔
      (∃ o, order = some o ∧ o.duty = .registration ∧ 30 < o.effective ∧
        o.effective ≤ o.last ∧ o.last < t) ∧ 5000000 ≤ fen ∧ fen ≤ 30000000 := by
  simp only [inFineRange, assess, fine_iff]

theorem order_boundary (d : Duty) (due start last : Nat)
    (late : due < start) (valid : start ≤ last) :
    pending d due last (some ⟨d, start, last⟩) = some .underOrder ∧
    pending d due (last + 1) (some ⟨d, start, last⟩) = some .fineThreshold := by
  simp [pending, late, valid, Nat.le_succ_of_le valid]

theorem day30_example :
    assess 30 .unregistered none = some .withinTime ∧
    assess 50 (.registered 30 .missing) none = some .withinTime ∧
    assess 51 (.registered 30 .missing) none = some .requireOrder := by decide

end CnLaw.Semantics.HousingFundOpening
