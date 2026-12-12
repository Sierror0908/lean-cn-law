import Init

/-! Civil Code Arts. 148, 152, 188, 192, 195(1) and 199. Days are Gregorian
ordinals. A supplied span is the number of days from a start to the last
eligible day under Arts. 200–204, including applicable holiday adjustments. -/
namespace CnLaw.Semantics.CivilTimeLimits

inductive Duration where | ninetyDays | oneYear | threeYears | fiveYears | twentyYears
  deriving Repr, DecidableEq

abbrev Calendar := Nat → Duration → Option Nat

def lastDay (calendar : Calendar) (start : Nat) (duration : Duration) : Option Nat :=
  (calendar start duration).map (start + ·)

/-- Compare an event's Gregorian day to the legally adjusted last eligible day.
On the last day, supply the verified comparison with closing time. The
deadline itself counts as in time. Dates outside the known chronology or
missing last-day evidence leave the answer open. -/
def afterCutoff (start last event : Nat) (afterClosingOnLastDay : Option Bool) : Option Bool :=
  if event < start ∨ last ≤ start then none
  else if event = last then afterClosingOnLastDay
  else some (decide (last < event))

/-- Clock comparison in minutes on the last day, including 24:00.
The caller supplies the applicable end of business or midnight. -/
def afterClosing (minute cutoff : Nat) : Option Bool :=
  if minute ≤ 1440 ∧ cutoff ≤ 1440 then some (decide (cutoff < minute)) else none

theorem after_cutoff_later (start last event : Nat) (clock : Option Bool)
    (period : start < last) (later : last < event) :
    afterCutoff start last event clock = some true := by
  simp [afterCutoff, Nat.not_le.mpr period, Nat.ne_of_gt later,
    show ¬ event < start by omega, later]

theorem cutoff_day_needs_clock (start last : Nat) (period : start < last) :
    afterCutoff start last last none = none := by
  simp [afterCutoff, Nat.not_le.mpr period, Nat.not_lt.mpr (Nat.le_of_lt period)]

inductive RevocationGround where
  | fraudOrOther (knownOrOughtToKnow : Nat)
  | materialMistake (knownOrOughtToKnow : Nat)
  | duress (coercionEnded : Nat)
  deriving Repr, DecidableEq

/-- Art. 152, for an established ground governed by this article. -/
def revocationDeadline (cal : Calendar) (act : Nat) (ground : RevocationGround) : Option Nat := do
  let (anchor, duration) := match ground with
    | .fraudOrOther day => (day, Duration.oneYear)
    | .materialMistake day => (day, Duration.ninetyDays)
    | .duress day => (day, Duration.oneYear)
  if anchor < act then none else
    return min (← lastDay cal anchor duration) (← lastDay cal act .fiveYears)

inductive Channel where | court | arbitralTribunal | demandForPayment
  deriving Repr, DecidableEq

/-- The holder has a ground under Arts. 147–151. Waiver is an established
waiver under Art. 152(1)(3) after actual knowledge and before the request.
This checks exercise by request, leaving the merits to the competent forum. -/
def exercisesRevocation (act deadline request : Nat) (channel : Channel) (waived : Bool) : Bool :=
  (channel != .demandForPayment) && !waived && decide (act ≤ request ∧ request ≤ deadline)

/-- One ordinary claim for which the general three-year period applies.
The injury and the obligor are known or should be known on 'known'. A demand
is one legally made by the holder to the obligor, in the sense of Art. 195(1).
This scenario has no suspension or court-granted extension of the twenty-year
ceiling. A demand made after expiry has no restarting effect under Art. 195(1). -/
def ordinaryClaimDeadline (cal : Calendar) (injury known : Nat) (demand : Option Nat) :
    Option Nat := do
  if known < injury then none else
    let ceiling ← lastDay cal injury .twentyYears
    let original := min (← lastDay cal known .threeYears) ceiling
    match demand with
    | some day => if known ≤ day ∧ day ≤ original then
                    return min (← lastDay cal day .threeYears) ceiling
                  else return original
    | none => return original

/-- Art. 192: after expiry, in the absence of a subsequent agreement to
perform, the obligor may invoke the defence. The court cannot raise it of
its own motion (Art. 193). Voluntary performance is not recoverable on this
limitation ground. -/
inductive ClaimAfterExpiry where | defenseAvailable | agreementBarsDefense | noRecoveryOfPerformance
  deriving DecidableEq, Repr

def afterExpiry (agreedToPerform voluntarilyPerformed : Bool) : ClaimAfterExpiry :=
  if voluntarilyPerformed then .noRecoveryOfPerformance
  else if agreedToPerform then .agreementBarsDefense else .defenseAvailable

theorem deadline_limited_by_both {cal : Calendar} {act known relative absolute : Nat}
    (valid : act ≤ known) (hy : lastDay cal known .oneYear = some relative)
    (hf : lastDay cal act .fiveYears = some absolute) :
    revocationDeadline cal act (.fraudOrOther known) = some (min relative absolute) := by
  simp [revocationDeadline, Nat.not_lt.mpr valid, hy, hf]

theorem five_year_cap_even_if_ground_learned_late {cal : Calendar} {act known relative absolute : Nat}
    (valid : act ≤ known) (hy : lastDay cal known .oneYear = some relative)
    (hf : lastDay cal act .fiveYears = some absolute) (cap : absolute ≤ relative) :
    revocationDeadline cal act (.fraudOrOther known) = some absolute := by
  rw [deadline_limited_by_both valid hy hf, Nat.min_eq_right cap]

theorem missing_relative_calendar {cal : Calendar} {a k : Nat} (h : a ≤ k)
    (missing : lastDay cal k .ninetyDays = none) :
    revocationDeadline cal a (.materialMistake k) = none := by
  simp [revocationDeadline,Nat.not_lt.mpr h,missing]

theorem request_window (act deadline request : Nat) (channel : Channel) (waived : Bool) :
    exercisesRevocation act deadline request channel waived = true ↔
    channel ≠ .demandForPayment ∧ waived = false ∧ act ≤ request ∧ request ≤ deadline := by
  cases channel <;> cases waived <;> simp [exercisesRevocation]

theorem demand_does_not_exercise (act deadline request : Nat) (w : Bool) :
    exercisesRevocation act deadline request .demandForPayment w = false := rfl

theorem timely_demand_restarts {cal : Calendar} {injury known demand ceiling original restarted : Nat}
    (chronology : injury ≤ known) (long : lastDay cal injury .twentyYears = some ceiling)
    (prior : lastDay cal known .threeYears = some original)
    (next : lastDay cal demand .threeYears = some restarted)
    (timely : known ≤ demand ∧ demand ≤ min original ceiling) :
    ordinaryClaimDeadline cal injury known (some demand) = some (min restarted ceiling) := by
  simp [ordinaryClaimDeadline,Nat.not_lt.mpr chronology,long,prior,next,timely]

theorem late_demand_preserves_deadline {cal : Calendar} {injury known demand ceiling original : Nat}
    (chronology : injury ≤ known) (long : lastDay cal injury .twentyYears = some ceiling)
    (prior : lastDay cal known .threeYears = some original) (late : min original ceiling < demand) :
    ordinaryClaimDeadline cal injury known (some demand) = some (min original ceiling) := by
  simp [ordinaryClaimDeadline,Nat.not_lt.mpr chronology,long,prior,Nat.not_le.mpr late]

theorem waiver_defeats_timely_request (act last day : Nat) (c : Channel) :
    exercisesRevocation act last day c true = false := by simp [exercisesRevocation]

theorem expiry_consequences (agreed : Bool) :
    afterExpiry false false = .defenseAvailable ∧ afterExpiry true false = .agreementBarsDefense ∧
    afterExpiry agreed true = .noRecoveryOfPerformance := ⟨rfl,rfl,rfl⟩

/-- Certified dates for the example below. Inputs not used in the example
have no calendar entry. -/
private def marchCalendar : Calendar
  | 737860, .oneYear => some (738225 - 737860)
  | 737860, .threeYears => some (738956 - 737860)
  | 737860, .fiveYears => some (739686 - 737860)
  | 737860, .twentyYears => some (745165 - 737860)
  | 738224, .threeYears => some (739320 - 738224)
  | _, _ => none

/-- A separate receivable and a fraud-based power to revoke, both known on
11 March 2021. A payment demand on 10 March 2022 preserves the receivable's
limitation position on 12 March 2024. At that date a first application to
revoke is too late. The parties had taken no other relevant action. -/
theorem march_claim_and_revocation :
    revocationDeadline marchCalendar 737860 (.fraudOrOther 737860) = some 738225 ∧
    exercisesRevocation 737860 738225 738225 .court false = true ∧
    exercisesRevocation 737860 738225 738957 .court false = false ∧
    ordinaryClaimDeadline marchCalendar 737860 737860 none = some 738956 ∧
    ordinaryClaimDeadline marchCalendar 737860 737860 (some 738224) = some 739320 ∧
    738956 < 738957 ∧ 738957 ≤ 739320 := by decide

end CnLaw.Semantics.CivilTimeLimits
