import CnLaw.Kernel.Organization

/-!
境内民事诉讼文书电子送达。法释〔2021〕12号第29–31条，民事诉讼法
（2023年修正）第90条。输入为同一材料、同一收件人在审查时点的证据评价。
-/
namespace CnLaw.Semantics.ElectronicService

open CnLaw.Organization

structure Consent where
  express : Bool := false
  priorAgreementOrPromise : Bool := false
  serviceAddressInPleading : Bool := false
  acceptedCompletedService : Bool := false
  expressRefusal : FactStatus := .undetermined
  finding : FactStatus := .undetermined
  capableOfConfirmingReceipt : Bool := false

/-- 第29条第二款各项是可认定的依据，第四项的接受事实不能由本次输出循环生成。 -/
def Consent.ground (c : Consent) : Bool :=
  c.express || c.priorAgreementOrPromise || c.serviceAddressInPleading ||
    (c.acceptedCompletedService && decide (c.expressRefusal = .negated))

def Consent.permits (c : Consent) : Bool :=
  c.ground && decide (c.finding = .established) && c.capableOfConfirmingReceipt

inductive Address where
  | supplied | confirmed | identifiedOnly | unverified
  deriving DecidableEq, Repr

inductive Circumstance where
  | systemError | notUsedByRecipient | readByAnother | other
  deriving DecidableEq, Repr

structure Evidence where
  acknowledged : Bool := false
  actedOnContent : Bool := false
  readFeedback : Bool := false
  otherReceiptProof : Bool := false
  /-- 只填足以证明未收悉的情形，单有疑点为 none，未列举的原因用 other。 -/
  provedNonreceipt : Option Circumstance := none

inductive Basis where
  | arrival | direct | presumed
  deriving DecidableEq, Repr

/-- 到达日另行查明。缺失日期不排除第31条第二款的收悉证据。 -/
def basis (c : Consent) (a : Address) (arrival : Option Nat) (e : Evidence) : Option Basis :=
  if !c.permits then none else
    match a with
    | .supplied | .confirmed => arrival.map fun _ => .arrival
    | .unverified => none
    | .identifiedOnly =>
      if e.acknowledged || e.actedOnContent then some .direct
      else if (e.readFeedback || e.otherReceiptProof) && e.provedNonreceipt.isNone then some .presumed
      else none

/-- 第90条第二款。无可认定的日期与未建立有效路径均不输出日期。 -/
def serviceDay (c : Consent) (a : Address) (arrival : Option Nat) (e : Evidence) : Option Nat :=
  (basis c a arrival e).bind fun _ => arrival

/-- 同一内容的各渠道，仅汇总已确定的有效送达日。 -/
def earliest (days : List (Option Nat)) : Option Nat := (days.filterMap id).min?

theorem permits_iff (c : Consent) :
    c.permits = true ↔
      (c.express = true ∨ c.priorAgreementOrPromise = true ∨ c.serviceAddressInPleading = true ∨
        (c.acceptedCompletedService = true ∧ c.expressRefusal = .negated)) ∧
      c.finding = .established ∧ c.capableOfConfirmingReceipt = true := by
  simp [Consent.permits, Consent.ground, or_assoc, and_assoc]

theorem blocked (c : Consent) (a : Address) (d : Option Nat) (e : Evidence)
    (h : c.permits = false) : basis c a d e = none := by simp [basis, h]

theorem unverified (c : Consent) (d : Option Nat) (e : Evidence) :
    basis c .unverified d e = none := by simp [basis]

theorem supplied_or_confirmed (c : Consent) (a : Address) (d : Option Nat) (e : Evidence)
    (h : c.permits = true) (ha : a = .supplied ∨ a = .confirmed) :
    serviceDay c a d e = d ∧ (basis c a d e = none ↔ d = none) := by
  rcases ha with rfl | rfl <;> cases d <;> simp [serviceDay, basis, h]

theorem direct_iff (c : Consent) (d : Option Nat) (e : Evidence) :
    basis c .identifiedOnly d e = some .direct ↔
      c.permits = true ∧ (e.acknowledged = true ∨ e.actedOnContent = true) := by
  cases h : c.permits <;> cases r : e.acknowledged <;> cases t : e.actedOnContent <;>
    simp [basis, h, r, t] <;> split <;> simp

theorem presumed_iff (c : Consent) (d : Option Nat) (e : Evidence) :
    basis c .identifiedOnly d e = some .presumed ↔
      c.permits = true ∧ e.acknowledged = false ∧ e.actedOnContent = false ∧
      (e.readFeedback = true ∨ e.otherReceiptProof = true) ∧ e.provedNonreceipt = none := by
  simp [basis]
  grind

theorem insufficient_iff (c : Consent) (d : Option Nat) (e : Evidence)
    (h : c.permits = true) :
    basis c .identifiedOnly d e = none ↔
      e.acknowledged = false ∧ e.actedOnContent = false ∧
      ((e.readFeedback = false ∧ e.otherReceiptProof = false) ∨ e.provedNonreceipt ≠ none) := by
  simp [basis, h]
  grind

/-- 固定其余事实，补足未收悉证明恰在原来仅靠推定时改变结果。 -/
theorem rebuttal_changes_iff (c : Consent) (a : Address) (d : Option Nat)
    (e : Evidence) (reason : Circumstance) :
    let before := { e with provedNonreceipt := none }
    let after := { before with provedNonreceipt := some reason }
    basis c a d before ≠ basis c a d after ↔
      a = .identifiedOnly ∧ c.permits = true ∧
      e.acknowledged = false ∧ e.actedOnContent = false ∧
      (e.readFeedback = true ∨ e.otherReceiptProof = true) := by
  cases a <;> simp [basis]
  grind

theorem day_iff (c : Consent) (a : Address) (d : Option Nat) (e : Evidence) (n : Nat) :
    serviceDay c a d e = some n ↔ basis c a d e ≠ none ∧ d = some n := by
  unfold serviceDay
  cases basis c a d e <;> simp

theorem earliest_iff (days : List (Option Nat)) (n : Nat) :
    earliest days = some n ↔ some n ∈ days ∧ ∀ m, some m ∈ days → n ≤ m := by
  simp [earliest, List.min?_eq_some_iff]

theorem earliest_none_iff (days : List (Option Nat)) :
    earliest days = none ↔ ∀ m, some m ∉ days := by
  simp [earliest, List.min?_eq_none_iff, List.eq_nil_iff_forall_not_mem]

/-- 仅有一条已阅反馈的时间截面，反证按该时点的评价传入。 -/
def readOnly (asOf feedbackDay : Nat) (proof : Option Circumstance) : Evidence :=
  { readFeedback := decide (feedbackDay ≤ asOf), provedNonreceipt := proof }

theorem read_only_iff (c : Consent) (arrival : Option Nat) (asOf feedbackDay : Nat)
    (proof : Option Circumstance) (h : c.permits = true) :
    basis c .identifiedOnly arrival (readOnly asOf feedbackDay proof) = none ↔
      asOf < feedbackDay ∨ proof ≠ none := by
  rw [insufficient_iff _ _ _ h]
  simp [readOnly, Nat.not_le]

theorem day_one_false_read :
    let c : Consent := { express := true, finding := .established, capableOfConfirmingReceipt := true }
    let dayTwo := readOnly 2 2 none
    let corrected := { dayTwo with provedNonreceipt := some .systemError }
    basis c .identifiedOnly (some 1) (readOnly 1 2 none) = none ∧
    basis c .identifiedOnly (some 1) dayTwo = some .presumed ∧
    basis c .identifiedOnly (some 1) corrected = none ∧
    serviceDay c .supplied (some 1) corrected = some 1 := by decide

end CnLaw.Semantics.ElectronicService
