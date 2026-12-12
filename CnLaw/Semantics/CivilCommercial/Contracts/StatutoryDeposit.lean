import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilTimeLimits

/-! Civil Code Arts. 570–574. For a single homogeneous obligation, measure the
original performance in indivisible units. Monetary proceeds of a lawful sale
have a different unit and never stand in for the quantity of goods. -/
namespace CnLaw.Semantics.StatutoryDeposit

inductive Ground where
  | refuses (justified : Bool)
  | missingCreditor
  | creditorDied (successorOrAdministratorIdentified : Bool)
  | lacksCapacity (guardianIdentified : Bool)
  | otherLegalGround | none
  deriving DecidableEq, Repr

def mayDeposit (difficult : Bool) (g : Ground) : Bool :=
  difficult && match g with
    | .refuses justified => !justified
    | .missingCreditor | .otherLegalGround => true
    | .creditorDied found | .lacksCapacity found => !found
    | .none => false

inductive Delivery where
  | onlyOffered
  | original (receivedUnits : Nat)
  | sale (originalUnits : Nat) (unsuitable excessiveCost lawfulSale priceReceived : Bool)
  deriving DecidableEq, Repr

/-- Art. 571. 'received' always refers to receipt by the deposit authority.
For a sale, the whole price for the specified part must have been delivered.
Zero or excess quantities are outside this bounded single-obligation inquiry. -/
def establish (permitted : Bool) (delivery : Delivery) (owed : Nat) : Option Nat := do
  if !permitted then none else
    let units ← match delivery with
      | .onlyOffered => none
      | .original n => some n
      | .sale n unsuitable costly lawful received =>
          if (unsuitable || costly) && lawful && received then some n else none
    if 0 < units ∧ units ≤ owed then some units else none

inductive Recipient where
  | creditor | heir | estateAdministrator | guardian | propertyCustodian
  deriving DecidableEq, Repr

inductive Party where | creditor | debtor
  deriving DecidableEq, Repr

structure Consequences where
  delivered : Nat
  outstanding : Nat
  notifyPromptly : Option Recipient
  risk : Party
  fruits : Party
  depositFees : Party
  deriving DecidableEq, Repr

/-- A valid deposit always carries the duty of timely notice. Its present
addressee may be unknown; a deceased creditor cannot personally receive it. -/
def addressee (g : Ground) (verified : Option Recipient) : Option Recipient :=
  match g, verified with
  | .creditorDied _, some .creditor => none
  | _, recipient => recipient

/-- Conformity includes entitlement to tender this part under Art. 531.
Risk, fruits and ordinary fees under Art. 573 concern the deposited part only. -/
def effects (difficult conforms : Bool) (g : Ground) (d : Delivery) (owed : Nat)
    (notify : Option Recipient) :
    Option Consequences := do
  let delivered ← establish (mayDeposit difficult g && conforms) d owed
  return ⟨delivered, owed - delivered, addressee g notify, .creditor, .creditor, .creditor⟩

/-- Art. 574(1). An existing right to collect; a mature reciprocal debt held
by the debtor; the debtor's actual request. Performance or security lifts the bar. -/
def mayCollect (liveRight matureDebt debtorRequests performed secured : Bool) : Bool :=
  liveRight && !(matureDebt && debtorRequests && !performed && !secured)

inductive Destination where
  | noExpiryDisposition | stateNetOfFees | debtorMayRecoverAfterFees
  deriving DecidableEq, Repr

/-- Art. 574(2), destination at the five-year unexercised-right endpoint.
Before this point the function makes no determination about a separate right to recover. -/
def unclaimedDestination (expiredUnexercised unpaidMatureDebt : Bool)
    (validWrittenWaiver : Option Bool) : Option Destination :=
  if !expiredUnexercised then some .noExpiryDisposition
  else if unpaidMatureDebt then some .debtorMayRecoverAfterFees
  else validWrittenWaiver.map fun waived =>
    if waived then .debtorMayRecoverAfterFees else .stateNetOfFees

/-- A waiver must be directed in writing to the authority by the holder of a live
right. The action date is the date of the waiver, not the later request to
recover the deposit. Timeliness alone does not establish the other facts. -/
def validWaiver (cal : CivilTimeLimits.Calendar) (depositDay waiverDay : Nat)
    (liveRightOtherwiseVerified writtenToAuthority : Bool)
    (pastCutoffAtWaiver : Option Bool) : Option Bool := do
  if !(liveRightOtherwiseVerified && writtenToAuthority) then return false
  let last ← CivilTimeLimits.lastDay cal depositDay .fiveYears
  return !(← CivilTimeLimits.afterCutoff depositDay last waiverDay pastCutoffAtWaiver)

/-- Art. 574(2) and the written form in Notarial Deposit Rules Art. 26.
The deposit must still be legally available for recovery and the fees borne. -/
def canRecoverOnWaiver (legallyAvailable feesBorne : Bool)
    (validWrittenWaiver : Option Bool) : Option Bool :=
  if legallyAvailable && feesBorne then validWrittenWaiver else some false

/-- Compare Gregorian day ordinals to the certified last eligible calendar day.
On that day the caller establishes whether the Art. 203 closing instant has
already passed (24:00 or the end of business). The cutoff itself is in time. -/
def expiredUnexercised (cal : CivilTimeLimits.Calendar) (depositDay today : Nat)
    (exercisedInTime : Bool) (pastCutoffToday : Option Bool) : Option Bool := do
  let last ← CivilTimeLimits.lastDay cal depositDay .fiveYears
  if today < depositDay ∨ last ≤ depositDay then none
  else if exercisedInTime then some false
  else CivilTimeLimits.afterCutoff depositDay last today pastCutoffToday

theorem difficulty_required (g : Ground) : mayDeposit false g = false := rfl

theorem listed_grounds (d found : Bool) :
    mayDeposit d (.refuses found) = (d && !found) ∧
    mayDeposit d (.creditorDied found) = (d && !found) ∧
    mayDeposit d (.lacksCapacity found) = (d && !found) ∧
    mayDeposit d .missingCreditor = d ∧ mayDeposit d .otherLegalGround = d ∧
    mayDeposit d .none = false := by
  cases d <;> cases found <;> decide

theorem original_iff (p : Bool) (n owed qty : Nat) :
    establish p (.original n) owed = some qty ↔ p = true ∧ 0 < n ∧ n ≤ owed ∧ n = qty := by
  cases p <;> simp [establish, and_assoc]

theorem sale_iff (p u c legal received : Bool) (n owed qty : Nat) :
    establish p (.sale n u c legal received) owed = some qty ↔
    p = true ∧ (u = true ∨ c = true) ∧ legal = true ∧ received = true ∧
      0 < n ∧ n ≤ owed ∧ n = qty := by
  cases p <;> cases u <;> cases c <;> cases legal <;> cases received <;> simp [establish, and_assoc]

theorem original_effects (n owed : Nat) (recipient : Option Recipient)
    (pos : 0 < n) (bounded : n ≤ owed) :
    effects true true .missingCreditor (.original n) owed recipient =
      some ⟨n, owed - n, recipient, .creditor, .creditor, .creditor⟩ ∧
    n + (owed - n) = owed := by
  simp [effects, establish, mayDeposit, addressee, pos, bounded]

theorem offer_is_insufficient (p : Bool) (owed : Nat) :
    establish p .onlyOffered owed = none := by cases p <;> rfl

theorem nonconforming_rejected (difficult : Bool) (g : Ground) (d : Delivery) (owed : Nat)
    (who : Option Recipient) : effects difficult false g d owed who = none := by
  simp [effects, establish]

theorem death_does_not_cancel_notice (n owed : Nat) (pos : 0 < n) (bounded : n ≤ owed) :
    effects true true (.creditorDied false) (.original n) owed (some .creditor) =
      some ⟨n, owed - n, none, .creditor, .creditor, .creditor⟩ := by
  simp [effects, establish, mayDeposit, addressee, pos, bounded]

theorem collection_iff (live mature requests done security : Bool) :
    mayCollect live mature requests done security = true ↔
      live = true ∧ (mature = false ∨ requests = false ∨ done = true ∨ security = true) := by
  cases live <;> cases mature <;> cases requests <;> cases done <;> cases security <;> decide

theorem state_destination_iff (expired unpaid : Bool) (waiver : Option Bool) :
    unclaimedDestination expired unpaid waiver = some .stateNetOfFees ↔
      expired = true ∧ unpaid = false ∧ waiver = some false := by
  cases expired <;> cases unpaid <;> cases waiver <;> simp [unclaimedDestination]

theorem expiry_recovery_iff (expired unpaid : Bool) (waiver : Option Bool) :
    unclaimedDestination expired unpaid waiver = some .debtorMayRecoverAfterFees ↔
      expired = true ∧ (unpaid = true ∨ waiver = some true) := by
  cases expired <;> cases unpaid <;> cases waiver <;> simp [unclaimedDestination]

theorem waiver_recovery_iff (available fees : Bool) (waiver : Option Bool) :
    canRecoverOnWaiver available fees waiver = some true ↔
      available = true ∧ fees = true ∧ waiver = some true := by
  cases available <;> cases fees <;> simp [canRecoverOnWaiver]

theorem late_waiver_has_no_effect (cal : CivilTimeLimits.Calendar) (start last day : Nat)
    (clock : Option Bool) (available fees : Bool)
    (known : CivilTimeLimits.lastDay cal start .fiveYears = some last)
    (period : start < last) (late : last < day) :
    let waiver := validWaiver cal start day true true clock
    canRecoverOnWaiver available fees waiver = some false ∧
    unclaimedDestination true false waiver = some .stateNetOfFees := by
  have lateWaiver : validWaiver cal start day true true clock = some false := by
    simp [validWaiver, known, CivilTimeLimits.after_cutoff_later start last day clock period late]
  simp [lateWaiver, canRecoverOnWaiver, unclaimedDestination]

theorem waiver_on_cutoff_day (cal : CivilTimeLimits.Calendar) (start last : Nat)
    (known : CivilTimeLimits.lastDay cal start .fiveYears = some last) (period : start < last) :
    canRecoverOnWaiver true true
      (validWaiver cal start last true true (CivilTimeLimits.afterClosing 1020 1020)) = some true ∧
    canRecoverOnWaiver true true
      (validWaiver cal start last true true (CivilTimeLimits.afterClosing 1021 1020)) = some false ∧
    canRecoverOnWaiver true true (validWaiver cal start last true true none) = none := by
  simp [validWaiver, canRecoverOnWaiver, known, CivilTimeLimits.afterCutoff,
    CivilTimeLimits.afterClosing, Nat.not_le.mpr period, Nat.not_lt.mpr (Nat.le_of_lt period)]

theorem expiry_boundary (cal : CivilTimeLimits.Calendar) (start last : Nat)
    (known : CivilTimeLimits.lastDay cal start .fiveYears = some last) (h : start < last) :
    expiredUnexercised cal start last false (CivilTimeLimits.afterClosing 1020 1020) = some false ∧
    expiredUnexercised cal start last false (CivilTimeLimits.afterClosing 1021 1020) = some true ∧
    expiredUnexercised cal start last false none = none ∧
    expiredUnexercised cal start (last + 1) false none = some true ∧
    expiredUnexercised cal start (last + 1) true none = some false := by
  simp [expiredUnexercised, known, Nat.not_le.mpr h, Nat.not_lt.mpr (Nat.le_of_lt h),
    CivilTimeLimits.afterClosing, CivilTimeLimits.afterCutoff, show ¬last + 1 < start by omega]

theorem timely_exercise_prevents_disposition (unpaid : Bool) (waived : Option Bool) :
    unclaimedDestination false unpaid waived = some .noExpiryDisposition := rfl

theorem missing_calendar (cal : CivilTimeLimits.Calendar) (start today : Nat) (used : Bool)
    (cutoff : Option Bool) (h : CivilTimeLimits.lastDay cal start .fiveYears = none) :
    expiredUnexercised cal start today used cutoff = none := by simp [expiredUnexercised, h]

theorem invalid_date_order (cal : CivilTimeLimits.Calendar) (start today last : Nat)
    (used : Bool) (cutoff : Option Bool) (h : CivilTimeLimits.lastDay cal start .fiveYears = some last)
    (bad : today < start ∨ last ≤ start) :
    expiredUnexercised cal start today used cutoff = none := by simp [expiredUnexercised, h, bad]

theorem hundred_units :
    effects true true (.refuses false) (.original 40) 100 (some .creditor) =
      some ⟨40, 60, some .creditor, .creditor, .creditor, .creditor⟩ ∧
    establish true (.sale 40 true false true false) 100 = none ∧
    establish true (.sale 40 true false true true) 100 = some 40 ∧
    establish true (.original 101) 100 = none := by decide

end CnLaw.Semantics.StatutoryDeposit
