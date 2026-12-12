import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic

/-!
《企业破产法规定（三）》第2条第1款（2020年修正，2021年1月1日起施行）
与《企业破产法》第42条第4项。详见 docs/continuation-loan.md。
-/
namespace CnLaw.Semantics.Bankruptcy.ContinuationLoan

inductive Borrower where
  | administrator
  | selfManagingDebtor
  | other
  deriving DecidableEq, Repr

/-- 事件序号可区分同日先后。首次会议尚未召开可用观察期后的界标。
两个授权字段仅记录针对本笔借款、仍可援用的许可或通过的决议。 -/
structure Facts where
  borrower : Borrower
  continuing : Bool
  accepted : Nat
  firstMeeting : Nat
  borrowed : Nat
  permission : Option Nat
  resolution : Option Nat
  deriving Repr

def eligible (f : Facts) : Bool :=
  f.borrower != .other && f.continuing &&
    (f.permission.any (fun p =>
      decide (f.accepted < p ∧ p < f.firstMeeting ∧ p < f.borrowed)) ||
     f.resolution.any (fun r =>
      decide (f.accepted < f.firstMeeting ∧ f.firstMeeting ≤ r ∧ r < f.borrowed)))

theorem eligible_iff (f : Facts) :
    eligible f = true ↔
      (f.borrower = .administrator ∨ f.borrower = .selfManagingDebtor) ∧
      f.continuing = true ∧ f.accepted < f.borrowed ∧
      ((∃ p, f.permission = some p ∧ f.accepted < p ∧ p < f.firstMeeting ∧ p < f.borrowed) ∨
       (∃ r, f.resolution = some r ∧ f.accepted < f.firstMeeting ∧
         f.firstMeeting ≤ r ∧ r < f.borrowed)) := by
  cases f with
  | mk b c a m t p r =>
    cases b <;> cases p <;> cases r <;> simp [eligible] <;> grind

/-- 缺少有效决议时，首次会议召开之时或之后的许可不能替代决议。 -/
theorem late_permission (f : Facts) (p : Nat) (hp : f.permission = some p)
    (late : f.firstMeeting ≤ p) (hr : f.resolution = none) : eligible f = false := by
  simp [eligible, hp, hr, Nat.not_lt.mpr late]

/-- 对仍可援用的许可，比较的是许可时点与首次会议时点。 -/
theorem permission_window (a m t p : Nat) :
    eligible ⟨.administrator, true, a, m, t, some p, none⟩ = true ↔
      a < p ∧ p < m ∧ p < t := by
  simp [eligible]

inductive Comparator where
  | ordinary
  | previouslySecured
  deriving DecidableEq, Repr

/-- 出借人提出优先清偿主张。none 只表示不能据此款判断。 -/
def supportsPriority (f : Facts) (against : Comparator) : Option Bool :=
  if eligible f then some (against == .ordinary) else none

theorem relative_priority (f : Facts) (h : eligible f = true) :
    supportsPriority f .ordinary = some true ∧
    supportsPriority f .previouslySecured = some false := by
  simp [supportsPriority, h]

theorem outside_scope (f : Facts) (c : Comparator) :
    supportsPriority f c = none ↔ eligible f = false := by
  simp [supportsPriority]

/-- 单一担保物清算，既存担保权已行使，无其他优先或同顺位请求。
只按本款主张的借款先于普通债权池（含第110条差额）。单位为分。 -/
def payments (f : Facts) (sale secured loan ordinary : Nat) : Option (List Nat) :=
  if eligible f then
    some (waterfall (collateralSurplusFen sale secured)
      [loan, ordinary + securedDeficiencyFen sale secured])
  else none

theorem payments_none_iff (f : Facts) (s d l o : Nat) :
    payments f s d l o = none ↔ eligible f = false := by
  simp [payments]

theorem payments_exact (f : Facts) (s d l o : Nat) (h : eligible f = true) :
    payments f s d l o = some [min (s - d) l, min (s - d - l) o] := by
  simp [payments, h, waterfall, collateralSurplusFen, securedDeficiencyFen, securedRecoveryFen]
  <;> omega

/-- 即使只要求不超发且既存担保受偿额不变，任何分配中的借款受偿也不能更高。 -/
theorem maximal_recovery (f : Facts) (s d l o x y : Nat)
    (paid : payments f s d l o = some [x, y]) :
    x + y + securedRecoveryFen s d = min s (d + l + o) ∧
    (∀ z, z ≤ l → securedRecoveryFen s d + z ≤ s → z ≤ x) ∧
    (0 < x ↔ d < s ∧ 0 < l) ∧
    (0 < y ↔ d + l < s ∧ 0 < o) ∧
    (0 < y → x = l) := by
  have h : eligible f = true := by
    cases he : eligible f <;> simp [payments, he] at paid ⊢
  rw [payments_exact f s d l o h] at paid
  simp at paid
  unfold securedRecoveryFen
  refine ⟨by omega, fun z hz hs => by omega, by omega, by omega, by omega⟩

/-- 事件依次为受理、许可、借款、首次会议。 -/
theorem before_meeting_example (o : Nat) :
    payments ⟨.administrator, true, 1, 4, 3, some 2, none⟩ 100 80 30 o = some [20, 0] := by
  rw [payments_exact _ _ _ _ _ (by decide)]
  simp

theorem resolution_example :
    payments ⟨.selfManagingDebtor, true, 1, 2, 4, none, some 3⟩ 111 80 30 5 =
      some [30, 1] := by decide

end CnLaw.Semantics.Bankruptcy.ContinuationLoan
