import Init

/-!
《中华人民共和国旅游法》2018-10-26 第二次修正，第67条（cn_05_045#art67）。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_55b4bbc9a30547a9912e7ed61ffa7e20.html

限第111条所指包价旅游。事件性质、因果关系、合理性、收款人身份均由外部查明。
金额为分。各项费用按成因分账，同笔支出不得重复输入。
-/
namespace CnLaw.Semantics.TourismRefund

structure Event where
  forceMajeure : Bool
  /-- 旅行社、履行辅助人已尽合理注意义务仍不能避免。 -/
  unavoidableDespiteCare : Bool
  affectsItinerary : Bool

def Event.applies (e : Event) : Bool :=
  (e.forceMajeure || e.unavoidableDespiteCare) && e.affectsItinerary

theorem applies_iff (e : Event) : e.applies = true ↔
    (e.forceMajeure = true ∨ e.unavoidableDespiteCare = true) ∧ e.affectsItinerary = true := by
  simp [Event.applies]

inductive Performance where
  | impossible
  /-- 不能完全履行但可继续。拒绝指旅游者明确不同意所提变更。 -/
  | incomplete (explained reasonable refused : Bool)
  | unaffected

inductive Action where
  | agencyEnds | touristEnds | change
  deriving DecidableEq

/-- 第（一）项。未拒绝并不产生自动变更。 -/
def permitted (e : Event) (p : Performance) (a : Action) : Bool :=
  e.applies && match p, a with
    | .impossible, .agencyEnds | .impossible, .touristEnds => true
    | .incomplete _ _ refused, .touristEnds => refused
    | .incomplete explained reasonable refused, .change => explained && reasonable && !refused
    | _, _ => false

theorem agency_iff (e p) : permitted e p .agencyEnds = true ↔
    e.applies = true ∧ p = .impossible := by
  cases p <;> simp [permitted]

theorem tourist_iff (e p) : permitted e p .touristEnds = true ↔
    e.applies = true ∧ (p = .impossible ∨ ∃ x y, p = .incomplete x y true) := by
  cases p <;> simp [permitted]

theorem change_iff (e p) : permitted e p .change = true ↔
    e.applies = true ∧ p = .incomplete true true false := by
  cases p <;> simp [permitted, and_assoc]

inductive Payee where
  | localAgency | assistant | other
  deriving DecidableEq

structure Entry where
  payee : Payee
  paid : Nat
  recoverable : Nat

/-- 第（二）项。未支付的报价不计入 paid。仅在账目通过校验后结算。 -/
def deduction (x : Entry) : Nat :=
  if x.payee = .other then 0 else x.paid - x.recoverable

theorem deductible_iff (x : Entry) : 0 < deduction x ↔
    (x.payee = .localAgency ∨ x.payee = .assistant) ∧ x.recoverable < x.paid := by
  rcases x with ⟨k, a, b⟩
  cases k <;> simp [deduction] <;> omega

def total (xs : List Entry) := (xs.map deduction).sum

theorem no_deductions_iff (xs) : total xs = 0 ↔
    ∀ x ∈ xs, x.payee = .other ∨ x.paid ≤ x.recoverable := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [show total (x :: xs) = deduction x + total xs by simp [total], Nat.add_eq_zero_iff, ih]
    by_cases h : x.payee = .other <;> simp [deduction, h, Nat.sub_eq_zero_iff_le]

/-- 输入实际行使的权利。扣项超收款时不推断补交义务。 -/
def refund (e : Event) (p : Performance) (a : Action) (fee : Nat) (xs : List Entry) :
    Option Nat :=
  if permitted e p a && a != .change && xs.all (fun x => decide (x.recoverable ≤ x.paid))
      && decide (total xs ≤ fee) then some (fee - total xs) else none

theorem refund_iff (e p a fee xs r) : refund e p a fee xs = some r ↔
    permitted e p a = true ∧ a ≠ .change ∧ (∀ x ∈ xs, x.recoverable ≤ x.paid) ∧
    r + total xs = fee := by
  simp only [refund, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, decide_eq_true_eq]
  split <;> simp_all <;> grind

theorem rejected_iff (e p a fee xs) : refund e p a fee xs = none ↔
    permitted e p a = false ∨ a = .change ∨ (∃ x ∈ xs, x.paid < x.recoverable) ∨ fee < total xs := by
  simp [refund]
  grind

theorem empty_ledger (e p a fee) (h : permitted e p a = true) (ha : a ≠ .change) :
    refund e p a fee [] = some fee := by
  simp [refund_iff, h, ha, total]

theorem exhausted_iff (e p a fee xs r) (h : refund e p a fee xs = some r) :
    r = 0 ↔ total xs = fee := by
  have := ((refund_iff _ _ _ _ _ _).mp h).2.2.2
  omega

/-- 在其余账目相同且两次均可结算时，合格款项可退额的变化逐分传递。 -/
theorem recovery_delta (e p a fee xs k paid b c r s) (hk : k ≠ Payee.other)
    (h : refund e p a fee (⟨k, paid, b⟩ :: xs) = some r)
    (h' : refund e p a fee (⟨k, paid, c⟩ :: xs) = some s) :
    r + c = s + b := by
  simp [refund_iff, total, deduction, hk] at h h'
  omega

theorem sample : refund ⟨true, false, true⟩ .impossible .touristEnds 600000
    [⟨.localAgency, 200000, 50000⟩] = some 450000 := by decide

/-- 第（二）项已变更时的价差，以增加负担、应退减少额为序。 -/
def adjustment (e : Event) (p : Performance) (before after : Nat) : Option (Nat × Nat) :=
  if permitted e p .change then some (after - before, before - after) else none

theorem adjustment_none (e p before after) : adjustment e p before after = none ↔
    permitted e p .change = false := by simp [adjustment]

theorem adjustment_balance (e p before after extra returned)
    (h : adjustment e p before after = some (extra, returned)) :
    before + extra = after + returned ∧ (extra = 0 ∨ returned = 0) := by
  unfold adjustment at h
  split at h <;> simp_all <;> omega

/-- 第（三）（四）项。none 表示本条该项未触发，some 0 仍须采取措施。
分担只标记总额，不选定双方比例。 -/
structure StayCosts where
  touristExtraBoardAndLodging : Nat
  sharedExtraReturn : Nat
  deriving DecidableEq

structure Duties where
  sharedSafety : Option Nat
  stranded : Option StayCosts
  deriving DecidableEq

def measures (e : Event) (danger stranded : Bool) (safety stay back : Nat) : Duties :=
  ⟨if e.applies && danger then some safety else none,
   if e.applies && stranded then some ⟨stay, back⟩ else none⟩

theorem safety_iff (e d t s b r n) : (measures e d t s b r).sharedSafety = some n ↔
    e.applies = true ∧ d = true ∧ n = s := by
  simp [measures, and_assoc, eq_comm (a := s)]

theorem stranded_iff (e d t s b r x) : (measures e d t s b r).stranded = some x ↔
    e.applies = true ∧ t = true ∧ x = ⟨b, r⟩ := by
  simp [measures, and_assoc, eq_comm (a := StayCosts.mk b r)]

theorem no_measures_iff (e d t s b r) : measures e d t s b r = ⟨none, none⟩ ↔
    e.applies = false ∨ (d = false ∧ t = false) := by
  cases h : e.applies <;> simp [measures, h]

theorem safety_none (e d t s b r) : (measures e d t s b r).sharedSafety = none ↔
    e.applies = false ∨ d = false := by
  cases h : e.applies <;> simp [measures, h]

theorem stranded_none (e d t s b r) : (measures e d t s b r).stranded = none ↔
    e.applies = false ∨ t = false := by
  cases h : e.applies <;> simp [measures, h]

theorem full_refund_iff (e p a fee xs r) (h : refund e p a fee xs = some r) :
    r = fee ↔ ∀ x ∈ xs, x.payee = .other ∨ x.paid = x.recoverable := by
  obtain ⟨_, _, hv, he⟩ := (refund_iff _ _ _ _ _ _).mp h
  rw [show r = fee ↔ total xs = 0 by omega, no_deductions_iff]
  grind

end CnLaw.Semantics.TourismRefund
