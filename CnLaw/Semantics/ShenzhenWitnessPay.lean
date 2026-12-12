import Init

/-!
《深圳市员工工资支付条例》第27条第（三）项，第四次修正，2025-12-05起施行。
https://www.sz.gov.cn/zfgb/2026/gb1402/content/post_12621646.html
第二十七条　员工在正常工作时间内，有下列情形之一的，用人单位应当视为提供正常劳动并支付工资：
（三）作为人民陪审员参加审判活动或者作为证人参加诉讼、仲裁活动；

inScope 由外部依第2条认定（含劳动关系与公务员、参公人员等排除）。
normal 为第58条第（一）项规定的正常工作时间。每次仅处理一个连续时段和一种实际参与情形。
-/

namespace CnLaw.Semantics.ShenzhenWitnessPay

/-- 同一时间轴的左闭右开区间，以起点和非负时长排除倒置。 -/
structure Span where
  start : Nat
  minutes : Nat

def Span.stop (s : Span) : Nat := s.start + s.minutes

/-- 按实际参加的活动归类，不能只凭证人或陪审员身份认定。 -/
inductive Participation where
  | assessorAtTrial
  | litigationWitness
  | arbitrationWitness
  | observerOnly
  | other
  deriving DecidableEq

open Participation

def qualifies : Participation → Bool
  | assessorAtTrial | litigationWitness | arbitrationWitness => true
  | observerOnly | other => false

/-- 仅计本项要求用人单位视为提供正常劳动并支付工资的分钟数。 -/
def deemedPaidMinutes (inScope : Bool) (p : Participation) (normal event : Span) : Nat :=
  if inScope && qualifies p then
    min normal.stop event.stop - max normal.start event.start
  else 0

variable (b : Bool) (p : Participation) (n e : Span)

/-- 正数当且仅当适用本条例、属于法列活动且两个时段至少共享一分钟。 -/
theorem positive_iff :
    0 < deemedPaidMinutes b p n e ↔
      b = true ∧ (p = assessorAtTrial ∨ p = litigationWitness ∨ p = arbitrationWitness) ∧
      ∃ t : Nat, n.start ≤ t ∧ t < n.stop ∧ e.start ≤ t ∧ t < e.stop := by
  have roles : qualifies p = true ↔
      p = assessorAtTrial ∨ p = litigationWitness ∨ p = arbitrationWitness := by
    cases p <;> simp [qualifies]
  simp only [deemedPaidMinutes, Bool.and_eq_true, roles]
  split
  · next h =>
      refine ⟨fun _ => ⟨h.1, h.2, max n.start e.start, by omega⟩, ?_⟩
      rintro ⟨_, _, t, ht⟩
      omega
  · next h => exact ⟨by omega, fun a => False.elim (h ⟨a.1, a.2.1⟩)⟩

theorem excluded : deemedPaidMinutes false p n e = 0 := rfl

theorem observer_only : deemedPaidMinutes b observerOnly n e = 0 := by
  cases b <;> rfl

theorem empty_or_disjoint (h : n.minutes = 0 ∨ e.minutes = 0 ∨
    n.stop ≤ e.start ∨ e.stop ≤ n.start) : deemedPaidMinutes b p n e = 0 := by
  unfold deemedPaidMinutes
  simp only [Span.stop] at *
  split <;> omega

theorem bounded :
    deemedPaidMinutes b p n e ≤ n.minutes ∧ deemedPaidMinutes b p n e ≤ e.minutes := by
  unfold deemedPaidMinutes
  simp only [Span.stop]
  split <;> omega

theorem fully_inside (hp : qualifies p = true) (hs : n.start ≤ e.start)
    (hf : e.stop ≤ n.stop) : deemedPaidMinutes true p n e = e.minutes := by
  simp [deemedPaidMinutes, hp]
  unfold Span.stop at *
  omega

/-- 分段计算不多算交界分钟，适用于扣除休息时段前的切分。 -/
theorem split_normal (s a c : Nat) :
    deemedPaidMinutes b p ⟨s, a + c⟩ e =
    deemedPaidMinutes b p ⟨s, a⟩ e + deemedPaidMinutes b p ⟨s + a, c⟩ e := by
  simp only [deemedPaidMinutes, Span.stop]
  split <;> omega

def demoOutput : IO Unit := do
  let count (p : Participation) := deemedPaidMinutes true p ⟨540, 180⟩ ⟨600, 120⟩
  IO.println s!"深圳工资条例第27条第（三）项（分钟） 仲裁证人 {count arbitrationWitness}，仅旁听 {count observerOnly}"

example : deemedPaidMinutes true arbitrationWitness ⟨540, 180⟩ ⟨600, 120⟩ = 120 := by decide
example : deemedPaidMinutes true observerOnly ⟨540, 180⟩ ⟨600, 120⟩ = 0 := by decide
example : deemedPaidMinutes true litigationWitness ⟨540, 180⟩ ⟨660, 120⟩ = 60 := by decide

end CnLaw.Semantics.ShenzhenWitnessPay
