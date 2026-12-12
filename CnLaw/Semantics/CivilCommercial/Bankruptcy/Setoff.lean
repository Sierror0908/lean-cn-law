import Std.Time.Date.PlainDate

/-! Enterprise Bankruptcy Law art. 40 and SPC Bankruptcy Interpretation II arts. 41–43, 46.
Dates use Gregorian calendar days. Proceedings assume mutual obligations and the filed
case's jurisdiction; an unproved fact or outstanding objection can remain unresolved. -/
namespace CnLaw.Semantics.InsolvencySetoff
open Std.Time

abbrev Day := Int

inductive Eligibility where | admissible | barred | needsEvidence
  deriving DecidableEq, Repr

inductive Acquisition where | burdensDebt | acquiresClaim
  deriving DecidableEq, Repr

/-- Both Art. 40(2) and (3) use the petition date for the older cause.
`aware` means knowing of inability to pay due debts or of a petition at the time the debt was
incurred / the claim acquired. The legal characterisation of a cause exactly on the anniversary is supplied if established. -/
def knowledgeBar (_side : Acquisition) (petition : PlainDate) (aware statutory : Option Bool)
    (cause : Option Day) (atAnniversary : Option Bool) : Eligibility := Id.run do
  if aware == some false || statutory == some true then return .admissible
  let cut := (petition.subYearsClip 1).toEpochDay.val
  if let some d := cause then
    if d < cut || (d == cut && atAnniversary == some true) then return .admissible
    if d == cut && atAnniversary.isNone then return .needsEvidence
    if aware == some true && statutory == some false then return .barred
  return .needsEvidence

/-- Whether a fact preceded acceptance may require the order within the same day. -/
inductive Sequence where | before | after | unknown
  deriving DecidableEq, Repr

def eligible (owesAtAcceptance : Sequence) (acquiredThirdPartyClaimAfterAcceptance : Option Bool)
    (knowledge : Eligibility) : Eligibility :=
  match owesAtAcceptance, acquiredThirdPartyClaimAfterAcceptance, knowledge with
  | .after, _, _ | _, some true, _ | _, _, .barred => .barred
  | .before, some false, .admissible => .admissible
  | _, _, _ => .needsEvidence

inductive Actor where | creditor | administrator
  deriving DecidableEq, Repr

def initiation (actor : Actor) (benefit : Option Bool) : Eligibility :=
  match actor, benefit with
  | .creditor, _ | .administrator, some true => .admissible
  | .administrator, some false => .barred
  | .administrator, none => .needsEvidence

inductive Ground where
  | debtorDebtNotDue | creditorDebtNotDue | unlikePerformance
  | unpaidCapital | withdrawnCapital | abusiveShareholderDebt | other
  deriving DecidableEq, Repr

/-- Effect of this particular objection; independent prohibitions are still checked. -/
def objectionSupported : Ground → Option Bool
  | .debtorDebtNotDue | .creditorDebtNotDue | .unlikePerformance => some false
  | .unpaidCapital | .withdrawnCapital | .abusiveShareholderDebt => some true
  | .other => none

inductive Term where | agreed (last : Day) | statutory | unknown
  deriving DecidableEq, Repr

/-- A known holiday adjustment is in days beyond the corresponding calendar date.
The agreed date is the established last day after applicable adjustments. -/
def filingLimit (notice : PlainDate) (term : Term) (holidayExtension : Option Nat) : Option Day :=
  match term with
  | .agreed last => if notice.toEpochDay.val ≤ last then some last else none
  | .statutory => holidayExtension.map (fun n => (notice.addMonthsClip 3).toEpochDay.val + n)
  | .unknown => none

inductive Objection where
  | noneAfterReview | filed (filing : Day) (excuse : Option Bool)
  | dismissed (judgment : Day) | upheld (judgment : Day) | unreviewed
  deriving DecidableEq, Repr

inductive Effect where
  | effective (day : Day) | timeBarredObjection | judicialReview | invalid | unresolved
  deriving DecidableEq, Repr

/-- Art. 42. A pending suit does not determine its own merits. A late suit without
just cause is unsupported; a final dismissal dates effect back to receipt. -/
def effectiveness (notice : Day) (limit : Option Day) (objection : Objection) : Effect :=
  match objection with
  | .noneAfterReview => .effective notice
  | .dismissed j => if notice ≤ j then .effective notice else .unresolved
  | .upheld j => if notice ≤ j then .invalid else .unresolved
  | .filed day excuse => match limit with
    | some last => if day < notice || last < notice then .unresolved
      else if day ≤ last || excuse == some true then .judicialReview
      else if excuse == some false then .timeBarredObjection else .unresolved
    | none => .unresolved
  | .unreviewed => .unresolved

/-- Feed the result of the eligibility and initiator checks into the notification route. -/
def examine (claim : Eligibility) (actor : Actor) (benefit : Option Bool)
    (notice : Option Day) (limit : Option Day)
    (objection : Objection) : Effect :=
  match claim, initiation actor benefit, actor, notice with
  | .barred, _, _, _ | _, .barred, _, _ => .invalid
  | .admissible, .admissible, .creditor, some d => effectiveness d limit objection
  | _, _, _, _ => .unresolved

theorem after_acceptance_bars (s : Sequence) (k : Eligibility) :
    eligible s (some true) k = .barred := by cases s <;> rfl

theorem statutory_cause_exception (side : Acquisition) (petition : PlainDate)
    (aware anniversary : Option Bool) (cause : Option Day) :
    knowledgeBar side petition aware (some true) cause anniversary = .admissible := by
  simp [knowledgeBar]

theorem older_cause_exception (side : Acquisition) (petition : PlainDate) (d : Day)
    (h : d < (petition.subYearsClip 1).toEpochDay.val) :
    knowledgeBar side petition (some true) (some false) (some d) none = .admissible := by
  simp [knowledgeBar, h]

/-- The two knowledge prohibitions are separately checked if both transactions occurred. -/
def combineKnowledge (onIncurring onAcquisition : Eligibility) : Eligibility :=
  match onIncurring, onAcquisition with
  | .barred, _ | _, .barred => .barred
  | .admissible, .admissible => .admissible
  | _, _ => .needsEvidence

theorem timing_changes_eligibility :
    eligible .before (some false) .admissible = .admissible ∧
    eligible .before (some true) .admissible = .barred ∧
    eligible .unknown (some false) .admissible = .needsEvidence := by decide

theorem known_recent_cause_example :
    let petition := PlainDate.ofYearMonthDayClip 2025 6 1
    let recent := (PlainDate.ofYearMonthDayClip 2024 6 2).toEpochDay.val
    let older := (PlainDate.ofYearMonthDayClip 2024 5 31).toEpochDay.val
    combineKnowledge (knowledgeBar .burdensDebt petition (some true) (some false) (some recent) none)
      (knowledgeBar .acquiresClaim petition (some true) (some false) (some older) none) = .barred ∧
    knowledgeBar .acquiresClaim petition (some true) (some false) (some recent) none = .barred := by decide

theorem initiator_benefit (b : Option Bool) :
    initiation .creditor b = .admissible ∧ initiation .administrator none = .needsEvidence := by
  constructor <;> rfl

theorem no_ordinary_ground :
    objectionSupported .unlikePerformance = some false ∧
    objectionSupported .creditorDebtNotDue = some false ∧
    objectionSupported .debtorDebtNotDue = some false ∧
    objectionSupported .unpaidCapital = some true ∧
    objectionSupported .withdrawnCapital = some true ∧
    objectionSupported .abusiveShareholderDebt = some true := by decide

theorem dismissal_dates_back (d j : Day) (last : Option Day) (h : d ≤ j) :
    effectiveness d last (.dismissed j) = .effective d := by simp [effectiveness, h]

theorem barred_claim_cannot_take_effect (actor : Actor) (benefit : Option Bool)
    (d last : Option Day) (o : Objection) : examine .barred actor benefit d last o = .invalid := rfl

theorem administrator_has_separate_procedure (d last : Option Day) (o : Objection) :
    examine .admissible .administrator (some true) d last o = .unresolved := rfl

theorem filing_boundary (d last : Day) (h : d ≤ last) :
    effectiveness d (some last) (.filed last (some false)) = .judicialReview ∧
    effectiveness d (some last) (.filed (last+1) (some false)) = .timeBarredObjection := by
  have h₁ := Int.not_lt_of_ge h
  have h₂ := Int.not_lt_of_ge (Int.le_add_one h)
  have hn := Int.not_le.mpr (Int.lt_add_one_of_le (Int.le_refl last))
  simp [effectiveness, h₁, h₂, hn]

/-- 31 January to 30 April in 2025, with the agreed and statutory clocks distinguished. -/
theorem month_end_example :
    let receipt := PlainDate.ofYearMonthDayClip 2025 1 31
    let april := (PlainDate.ofYearMonthDayClip 2025 4 30).toEpochDay.val
    filingLimit receipt .statutory (some 0) = some april ∧
    filingLimit receipt (.agreed (april - 5)) none = some (april - 5) ∧
    filingLimit receipt .statutory none = none := by decide

end CnLaw.Semantics.InsolvencySetoff
