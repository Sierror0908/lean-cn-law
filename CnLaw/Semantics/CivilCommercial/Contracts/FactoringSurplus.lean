import CnLaw.Generated.CivilCommercial.CivilCodeContracts
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition
import Init.Omega

/-!
《民法典》（2021-01-01 施行）第766、767条。仅处理保理人向应收账款债务人
主张债权后的实际回款分配。费用范围、本息数额及适用版本由外部确认。
-/
namespace CnLaw.Semantics.FactoringSurplus

inductive Terms where
  | recourse
  | nonrecourse
  deriving Repr, DecidableEq

def source (t : Terms) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest?
    (match t with
     | .recourse => Generated.CivilCodeContracts.sec_766
     | .nonrecourse => Generated.CivilCodeContracts.sec_767) [1]

theorem source_exists (t : Terms) : (source t).isSome = true := by
  cases t <;> decide

/-- 各金额均为已核定的整数分，零回款表示截至结算时尚未收得款项。 -/
structure Account where
  financingWithInterestFen : Nat
  relatedFeesFen : Nat
  collectedFen : Nat
  deriving Repr

def Account.baseFen (a : Account) : Nat :=
  a.financingWithInterestFen + a.relatedFeesFen

/-- 仅计两条规定下的应返还额，保留额不裁断其他请求权。 -/
structure Split where
  retainedFen : Nat
  dueToCreditorFen : Nat
  deriving Repr, DecidableEq

/-- 已满足适用前提时，先确定可保留数，再由实收款结算余额。 -/
def allocate (t : Terms) (a : Account) : Split :=
  let retained := match t with
    | .recourse => min a.collectedFen a.baseFen
    | .nonrecourse => a.collectedFen
  ⟨retained, a.collectedFen - retained⟩

/-- 每项均须正面确认。一并起诉本身不排除适用，需区分主张对象和实收来源。 -/
structure Scope where
  singleGenuineReceivable : Bool
  claimedAgainstDebtor : Bool
  collectionsOnlyFromDebtor : Bool
  noRepurchase : Bool
  noDoubleRecovery : Bool
  noCompetingTransfer : Bool

def Scope.confirmed (s : Scope) : Bool :=
  s.singleGenuineReceivable && s.claimedAgainstDebtor &&
  s.collectionsOnlyFromDebtor &&
  s.noRepurchase && s.noDoubleRecovery && s.noCompetingTransfer

/-- 约定不明或超出模型范围时不输出分配结果。 -/
def settle (s : Scope) (terms : Option Terms) (a : Account) : Option Split :=
  if s.confirmed then terms.map (allocate · a) else none

theorem rejected_iff (s : Scope) (t : Option Terms) (a : Account) :
    settle s t a = none ↔ t = none ∨ s.singleGenuineReceivable = false ∨
      s.claimedAgainstDebtor = false ∨ s.collectionsOnlyFromDebtor = false ∨
      s.noRepurchase = false ∨
      s.noDoubleRecovery = false ∨ s.noCompetingTransfer = false := by
  have h : settle s t a = none ↔ t = none ∨ s.confirmed = false := by
    cases e : s.confirmed <;> simp [settle, e]
  rw [h]
  simp only [Scope.confirmed, Bool.and_eq_false_iff, or_assoc]

theorem accepted_iff (s : Scope) (t : Terms) (a : Account) (r : Split) :
    settle s (some t) a = some r ↔ s.confirmed = true ∧ allocate t a = r := by
  cases h : s.confirmed <;> simp [settle, h]

theorem recourse_split (a : Account) :
    allocate .recourse a = ⟨min a.collectedFen a.baseFen, a.collectedFen - a.baseFen⟩ := by
  simp [allocate]
  omega

theorem nonrecourse_split (a : Account) :
    allocate .nonrecourse a = ⟨a.collectedFen, 0⟩ := by
  simp [allocate]

theorem conservation (t : Terms) (a : Account) :
    (allocate t a).retainedFen + (allocate t a).dueToCreditorFen = a.collectedFen := by
  cases t <;> simp [recourse_split, nonrecourse_split] <;> omega

theorem refund_positive_iff (t : Terms) (a : Account) :
    0 < (allocate t a).dueToCreditorFen ↔ t = .recourse ∧ a.baseFen < a.collectedFen := by
  cases t <;> simp [recourse_split, nonrecourse_split] <;> omega

theorem refunds_differ_iff (a : Account) :
    (allocate .recourse a).dueToCreditorFen ≠ (allocate .nonrecourse a).dueToCreditorFen ↔
      a.baseFen < a.collectedFen := by
  simp [recourse_split, nonrecourse_split]
  omega

theorem at_or_below (t : Terms) (a : Account) (h : a.collectedFen ≤ a.baseFen) :
    allocate t a = ⟨a.collectedFen, 0⟩ := by
  cases t <;> simp [recourse_split, nonrecourse_split, Nat.min_eq_left h, Nat.sub_eq_zero_of_le h]

theorem zero_collection (t : Terms) (x f : Nat) :
    allocate t ⟨x, f, 0⟩ = ⟨0, 0⟩ :=
  at_or_below t _ (Nat.zero_le _)

theorem one_fen_over (x f : Nat) :
    allocate .recourse ⟨x, f, x + f + 1⟩ = ⟨x + f, 1⟩ ∧
    allocate .nonrecourse ⟨x, f, x + f + 1⟩ = ⟨x + f + 1, 0⟩ := by
  simp [recourse_split, nonrecourse_split, Account.baseFen]

private def confirmedScope : Scope := ⟨true, true, true, true, true, true⟩

example :
    settle confirmedScope (some .recourse) ⟨78000000, 2000000, 80000000⟩ = some ⟨80000000, 0⟩ ∧
    settle confirmedScope (some .nonrecourse) ⟨78000000, 2000000, 80000000⟩ = some ⟨80000000, 0⟩ ∧
    settle confirmedScope (some .recourse) ⟨78000000, 2000000, 90000000⟩ = some ⟨80000000, 10000000⟩ ∧
    settle confirmedScope (some .nonrecourse) ⟨78000000, 2000000, 90000000⟩ = some ⟨90000000, 0⟩ := by
  decide

end CnLaw.Semantics.FactoringSurplus
