import Init.Omega

/-! Civil Code arts. 535–537 and SPC Contract Interpretation arts. 33, 34 and 37.
Balances and receipts are amounts in fen. Findings about inaction, essential living
expenses and the counterparty's defences are supplied by the court. -/
namespace CnLaw.Semantics.CreditorSubrogation

inductive Proceedings where
  | noSuitOrArbitration | suedOrArbitrated | unknown
  deriving DecidableEq, Repr

inductive Assessment where
  | mayFindInaction | otherBasisNeeded | awaitEvidence
  deriving DecidableEq, Repr

/-- Article 33 supplies a permissible finding. Nonpayment concerns the debtor’s due debt to this creditor;
proceedings and impairment concern this specific underlying claim or ancillary right. -/
def assessInaction (proceedings : Proceedings) (unpaid impaired : Option Bool) : Assessment :=
  match unpaid, impaired, proceedings with
  | some false, _, _ | _, some false, _ | _, _, .suedOrArbitrated => .otherBasisNeeded
  | some true, some true, .noSuitOrArbitration => .mayFindInaction
  | _, _, _ => .awaitEvidence

inductive Right where
  | ordinary | personal | earnings (essentialFen : Option Nat) | unclassified
  deriving DecidableEq, Repr

def wageAvailable (wage essential : Nat) : Nat := wage - essential

/-- The wage reserve includes the debtor and dependants. "Personal" is a legal classification, e.g. an established maintenance claim. -/
def eligibleBalance (right : Right) (balance : Nat) : Option Nat :=
  match right with
  | .ordinary => some balance
  | .personal => some 0
  | .earnings (some essential) => some (wageAvailable balance essential)
  | .earnings none | .unclassified => none

/-- Art. 535 ordinary action. Inputs include adjudicated inaction, impairment and
the settled counterparty balance after any defences raised against the debtor. -/
def ordinaryLimit (due inactionImpairment : Option Bool) (right : Right)
    (credit underlying : Nat) : Option Nat :=
  match due, inactionImpairment with
  | some false, _ | _, some false => some 0
  | some true, some true => (eligibleBalance right underlying).map (min credit)
  | _, _ => none

inductive PreservationGround where
  | limitationExpiring | bankruptcyClaimAtRisk | otherNecessary | absent | unknown
  deriving DecidableEq, Repr

inductive Protection where
  | performanceToDebtor | fileWithAdministrator | necessaryAct | outside | awaitEvidence
  deriving DecidableEq, Repr

/-- Art. 536. Only an act necessary to preserve the creditor's realization is covered. -/
def beforeDue (notYetDue impaired : Option Bool) (ground : PreservationGround) : Protection :=
  match notYetDue, impaired, ground with
  | some false, _, _ | _, some false, _ | _, _, .absent => .outside
  | some true, some true, .limitationExpiring => .performanceToDebtor
  | some true, some true, .bankruptcyClaimAtRisk => .fileWithAdministrator
  | some true, some true, .otherNecessary => .necessaryAct
  | _, _, _ => .awaitEvidence

inductive Collection where
  | ordinary | preservation | enforcement | insolvency | unknown
  deriving DecidableEq, Repr

/-- Art. 537. Once the court upholds ordinary subrogation, the debtor’s counterparty
performs to the creditor. The creditor’s actual receipt discharges both balances to that extent. External procedures have
their own allocation rules. The balances are those established at judgment and
received is the cumulative receipt under that award, always measured against
the same opening balances. A later instalment increases that cumulative input. -/
def settle (route : Collection) (award : Option Nat) (right : Right) (credit underlying received : Nat) :
    Option (Nat × Nat) :=
  match award, eligibleBalance right underlying with
  | some adjudicated, some eligible =>
    if route = .ordinary ∧ adjudicated ≤ min credit eligible ∧ received ≤ adjudicated then
      some (credit - received, underlying - received)
    else none
  | _, _ => none

structure Shares where
  firstNum : Nat
  secondNum : Nat
  denominator : Nat
  deriving DecidableEq, Repr

/-- Art. 37(2), two creditors of the same debtor suing the same counterparty. Available is the debtor’s
subrogable claim against that defendant. Joinder is permitted by the court.
The ordinary pro-rata rule presupposes no overriding statutory rule. -/
def distribute (ordinaryGroup : Bool) (a b available : Nat) : Option Shares :=
  if ordinaryGroup ∧ 0 < a ∧ 0 < b ∧ available < a + b then
    some ⟨available * a, available * b, a + b⟩
  else none

theorem known_inaction_is_permissive :
    assessInaction .noSuitOrArbitration (some true) (some true) = .mayFindInaction ∧
    assessInaction .suedOrArbitrated (some true) (some true) = .otherBasisNeeded ∧
    assessInaction .noSuitOrArbitration (some true) none = .awaitEvidence := by decide

theorem wage_protected_iff (w e : Nat) : wageAvailable w e = 0 ↔ w ≤ e := by
  unfold wageAvailable
  omega

theorem wage_one_fen (e : Nat) : wageAvailable (e + 1) e = 1 := by simp [wageAvailable]

theorem personal_right_excluded (a b : Nat) :
    ordinaryLimit (some true) (some true) .personal a b = some 0 := by simp [ordinaryLimit, eligibleBalance]

theorem ordinary_limit (a b : Nat) :
    ordinaryLimit (some true) (some true) .ordinary a b = some (min a b) := rfl

theorem unknown_wage_reserve (a b : Nat) :
    ordinaryLimit (some true) (some true) (.earnings none) a b = none := rfl

theorem preservation_destinations :
    beforeDue (some true) (some true) .limitationExpiring = .performanceToDebtor ∧
    beforeDue (some true) (some true) .bankruptcyClaimAtRisk = .fileWithAdministrator ∧
    beforeDue (some true) none .otherNecessary = .awaitEvidence := by decide

theorem eligible_le_balance (right : Right) (underlying eligible : Nat)
    (h : eligibleBalance right underlying = some eligible) : eligible ≤ underlying := by
  cases right with
  | earnings essential =>
    cases essential <;> simp [eligibleBalance, wageAvailable] at h
    omega
  | ordinary | personal | unclassified => simp [eligibleBalance] at h <;> omega

theorem receipts_conserve_both (route : Collection) (award : Option Nat) (right : Right)
    (a b r x y : Nat) (h : settle route award right a b r = some (x, y)) :
    x + r = a ∧ y + r = b := by
  cases award with
  | none => simp [settle] at h
  | some award =>
    cases he : eligibleBalance right b with
    | none => simp [settle, he] at h
    | some available =>
      by_cases accepted : route = .ordinary ∧ award ≤ min a available ∧ r ≤ award
      · simp [settle, he, accepted] at h
        obtain ⟨_, limit, paid⟩ := accepted
        have left := Nat.le_trans limit (Nat.min_le_left a available)
        have rightLimit := Nat.le_trans limit (Nat.min_le_right a available)
        have bounded := eligible_le_balance right b available he
        omega
      · simp [settle, he, accepted] at h

theorem cumulative_receipt_limit :
    settle .ordinary (some 10) .ordinary 100 100 6 = some (94, 94) ∧
    settle .ordinary (some 10) .ordinary 100 100 (6 + 6) = none := by decide

theorem collection_requires_ordinary (route : Collection) (h : route ≠ .ordinary)
    (award : Option Nat) (right : Right) (a b r : Nat) : settle route award right a b r = none := by
  cases award <;> cases eligible : eligibleBalance right b <;> simp [settle, h, eligible]

theorem protected_wage_receipt :
    settle .ordinary (some 1) (.earnings (some 600000)) 8000000 600001 2 = none ∧
    settle .ordinary (some 1) (.earnings (some 600000)) 8000000 600001 1 =
      some (7999999, 600000) ∧ settle .ordinary (some 1) .personal 50000 50000 1 = none := by decide

theorem shares_conserve (group : Bool) (a b v : Nat) (s : Shares)
    (h : distribute group a b v = some s) :
    0 < s.denominator ∧ s.firstNum + s.secondNum = v * s.denominator := by
  unfold distribute at h
  split at h
  · rename_i cond
    cases h
    exact ⟨by dsimp; omega, (Nat.mul_add _ _ _).symm⟩
  · contradiction

theorem two_debts_example :
    settle .ordinary (some 5000000) .ordinary 8000000 5000000 0 = some (8000000, 5000000) ∧
    settle .ordinary (some 5000000) .ordinary 8000000 5000000 3000000 = some (5000000, 2000000) ∧
    (distribute true 6000000 4000000 5000000).map (fun s =>
      (s.firstNum / s.denominator, s.secondNum / s.denominator)) = some (3000000, 2000000) := by decide

end CnLaw.Semantics.CreditorSubrogation
