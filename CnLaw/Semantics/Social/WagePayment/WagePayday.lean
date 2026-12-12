import Lean

/-!
《工资支付暂行规定》（劳部发〔1994〕489号，1995-01-01 起施行）第七条前两句。
约定日为正的连续自然日序号，可跨月。日历按实际安排核定，调休上班记为工作日。
仅确定应付日，不判断支付频率或实际履行。
-/

namespace CnLaw.Semantics.WagePayday

/-- 核定状态须为真。逐日查询返回工作日、节假日或休息日、未知三种结果。
外部负责核实日历来源、适用范围及一致性。 -/
structure Calendar where
  verified : Option Bool
  isWorkday : Nat → Option Bool

private def search (day : Nat → Option Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    match day (n + 1) with
    | some true => some (n + 1)
    | some false => search day n
    | none => none

/-- 日历无效、未核定、约定日缺失或回溯中断均待核。 -/
def dueDate (agreed : Option Nat) (c : Calendar) : Option Nat :=
  if c.verified = some true then agreed.bind (search c.isWorkday) else none

/-- 支付日为工作日，且从次日至约定日逐日确认为节假日或休息日。 -/
def Nearest (day : Nat → Option Bool) (agreed paid : Nat) : Prop :=
  0 < paid ∧ paid ≤ agreed ∧ day paid = some true ∧
  ∀ d, paid < d → d ≤ agreed → day d = some false

private theorem search_spec (day : Nat → Option Bool) (n p : Nat) :
    search day n = some p ↔ Nearest day n p := by
  induction n with
  | zero => simp [search, Nearest]; omega
  | succ n ih =>
    rw [search]
    constructor
    · cases h : day (n + 1) with
      | none => simp
      | some b =>
        cases b with
        | true =>
          intro hp
          have : n + 1 = p := Option.some.inj hp
          subst p
          exact ⟨by omega, Nat.le_refl _, h, by intros; omega⟩
        | false =>
          intro hp
          obtain ⟨pos, le, work, rest⟩ := ih.mp hp
          refine ⟨pos, by omega, work, fun d gt up => ?_⟩
          by_cases e : d = n + 1
          · exact e.symm ▸ h
          · exact rest d gt (by omega)
    · rintro ⟨pos, le, work, rest⟩
      by_cases e : p = n + 1
      · subst p
        simp [work]
      · simp only [rest (n + 1) (by omega) (Nat.le_refl _)]
        exact ih.mpr ⟨pos, by omega, work, fun d gt up => rest d gt (by omega)⟩

theorem due_iff (a : Option Nat) (c : Calendar) (p : Nat) :
    dueDate a c = some p ↔
      c.verified = some true ∧ ∃ n, a = some n ∧ Nearest c.isWorkday n p := by
  cases a <;> by_cases h : c.verified = some true <;> simp [dueDate, h, search_spec]

theorem pending_iff (a : Option Nat) (c : Calendar) :
    dueDate a c = none ↔
      c.verified ≠ some true ∨ ∀ n, a = some n → ¬ ∃ p, Nearest c.isWorkday n p := by
  rw [← Option.not_isSome_iff_eq_none, Option.isSome_iff_exists]
  simp only [due_iff]
  grind

theorem agreed_workday (c : Calendar) (n : Nat) (ok : c.verified = some true)
    (pos : 0 < n) (work : c.isWorkday n = some true) :
    dueDate (some n) c = some n :=
  (due_iff ..).mpr ⟨ok, n, rfl, pos, Nat.le_refl _, work, by intros; omega⟩

theorem advance (c : Calendar) (n p : Nat) (off : c.isWorkday n = some false)
    (result : dueDate (some n) c = some p) : p < n := by
  obtain ⟨_, m, eq, _, up, work, _⟩ := (due_iff ..).mp result
  cases eq
  exact Nat.lt_of_le_of_ne up (by intro h; simp [h, off] at work)

theorem zero_date (c : Calendar) : dueDate (some 0) c = none := by
  simp [dueDate, search]

theorem missing_day (c : Calendar) (n d : Nat) (le : d ≤ n)
    (gap : c.isWorkday d = none)
    (rest : ∀ i, d < i → i ≤ n → c.isWorkday i = some false) :
    dueDate (some n) c = none := by
  apply (pending_iff ..).mpr
  right
  rintro m eq
  cases eq
  rintro ⟨p, _, up, work, off⟩
  rcases Nat.lt_trichotomy p d with h | h | h
  · have := off d h le
    simp [gap] at this
  · simp [h, gap] at work
  · simp [rest p h up] at work

private def weekend (saturdayWorks : Bool) : Calendar :=
  ⟨some true, fun
    | 15 => some false
    | 14 => some saturdayWorks
    | 13 => some true
    | _ => none⟩

theorem sunday_payday :
    dueDate (some 15) (weekend false) = some 13 ∧
    dueDate (some 15) (weekend true) = some 14 := by decide

end CnLaw.Semantics.WagePayday
