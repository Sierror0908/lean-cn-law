import CnLaw.Semantics.Criminal.Sentencing.FixedTermCombination

/-! Criminal Law in the 2023 consolidated edition (effective 1 March 2024).
The age bands use the applicable Art. 17 text introduced on 1 March 2021.
Offence classifications and approvals are findings supplied by the competent
authorities. No discretionary sentencing amount is inferred. -/
namespace CnLaw.Semantics.CriminalApplicability
open CriminalLaw

inductive Conduct where
  | intentionalHomicide | intentionalInjury | rape | robbery | drugTrafficking
  | arson | explosion | dangerousSubstances | other
  deriving DecidableEq, Repr

inductive Harm where
  | death | seriousInjury (severeDisability exceptionallyCruelMeans : Bool) | other
  deriving DecidableEq, Repr

structure AgeFacts where
  conduct : Conduct
  harm : Harm
  circumstancesEgregious : Bool
  sppApproved : Bool
  deriving Repr

def listedAtFourteen (f : AgeFacts) : Bool :=
  match f.conduct with
  | .intentionalInjury => match f.harm with | .other => false | _ => true
  | .other => false
  | _ => true

def exceptionalAtTwelve (f : AgeFacts) : Bool :=
  (f.conduct == .intentionalHomicide || f.conduct == .intentionalInjury) &&
    (match f.harm with | .death => true | .seriousInjury disability cruel => disability && cruel
                       | .other => false) &&
    f.circumstancesEgregious && f.sppApproved

/-- Age at commission (completed years). All other elements of the offence
are independently established. -/
def ageCondition (years : Nat) (f : AgeFacts) : Bool :=
  if 16 ≤ years then true
  else if 14 ≤ years then listedAtFourteen f
  else if 12 ≤ years then exceptionalAtTwelve f
  else false

theorem age_bands (y : Nat) (f : AgeFacts) :
    ageCondition y f = true ↔ 16 ≤ y ∨
    (14 ≤ y ∧ y < 16 ∧ listedAtFourteen f = true) ∨
    (12 ≤ y ∧ y < 14 ∧ exceptionalAtTwelve f = true) := by
  cases h4 : listedAtFourteen f <;> cases h2 : exceptionalAtTwelve f <;>
    by_cases h16 : 16 ≤ y <;> by_cases h14 : 14 ≤ y <;> by_cases h12 : 12 ≤ y <;>
    simp_all [ageCondition] <;> omega

theorem lower_band_requires_approval (f : AgeFacts) (y : Nat) (under : y < 14) :
    ageCondition y { f with sppApproved := false } = false := by
  simp [ageCondition, exceptionalAtTwelve, show ¬16 ≤ y by omega, show ¬14 ≤ y by omega]

theorem lower_band_injury (disability cruel egregious approved : Bool) :
    exceptionalAtTwelve ⟨.intentionalInjury,.seriousInjury disability cruel,egregious,approved⟩ =
      (disability && cruel && egregious && approved) := by rfl

theorem listed_injury_needs_harm (e a : Bool) :
    listedAtFourteen ⟨.intentionalInjury,.other,e,a⟩ = false ∧
    listedAtFourteen ⟨.intentionalInjury,.seriousInjury false false,e,a⟩ = true := ⟨rfl,rfl⟩

/-- A minor prosecuted under Arts. 17(1–3) must receive a lighter or mitigated
punishment. An under-sixteen person unpunished due to age is subject to guardian
discipline, with specialized corrective education when necessary under law. -/
inductive Consequence where
  | lighterOrMitigated | ordinaryAgeRule | guardianDiscipline (correctiveEducation : Bool)
  deriving DecidableEq, Repr

def ageConsequence (years : Nat) (f : AgeFacts) (lawfulEducationNecessary : Bool) : Consequence :=
  if ageCondition years f then
    if years < 18 then .lighterOrMitigated else .ordinaryAgeRule
  else .guardianDiscipline lawfulEducationNecessary

theorem guardian_only_under_sixteen (y : Nat) (f : AgeFacts) (n : Bool)
    (h : ageConsequence y f n = .guardianDiscipline n) : y < 16 := by
  by_cases hy : 16 ≤ y
  · simp [ageConsequence, ageCondition, hy] at h
    split at h <;> contradiction
  · omega

theorem birthday_boundaries :
    let listed : AgeFacts := ⟨.intentionalInjury,.death,true,true⟩
    let other : AgeFacts := ⟨.other,.other,false,false⟩
    ageCondition 11 listed = false ∧ ageCondition 12 listed = true ∧
    ageCondition 13 {listed with sppApproved := false} = false ∧
    ageCondition 14 {listed with sppApproved := false} = true ∧
    ageCondition 15 other = false ∧ ageCondition 16 other = true ∧
    ageConsequence 17 other false = .lighterOrMitigated ∧
    ageConsequence 18 other false = .ordinaryAgeRule := by decide

inductive Fault where | intentional | negligent deriving DecidableEq, Repr
inductive Leniency where | noAgeGround | may | must deriving DecidableEq, Repr

def seniorLeniency (age : Nat) (fault : Fault) : Leniency :=
  if 75 ≤ age then match fault with | .intentional => .may | .negligent => .must
  else .noAgeGround

theorem senior_boundary (age : Nat) (h : 75 ≤ age) :
    seniorLeniency age .negligent = .must ∧ seniorLeniency age .intentional = .may := by
  simp [seniorLeniency,h]

inductive Institution where | procuratorate | police | stateSecurity | court | other
  deriving Repr, DecidableEq

structure EventTime where
  day : Nat
  withinDay : Nat
  deriving Repr, DecidableEq

def before (a b : EventTime) : Bool :=
  decide (a.day < b.day ∨ (a.day = b.day ∧ a.withinDay < b.withinDay))

theorem different_days_govern (a b i j : Nat) (h : a < b) :
    before ⟨a,i⟩ ⟨b,j⟩ = true ∧ before ⟨b,j⟩ ⟨a,i⟩ = false := by
  simp [before,h, Nat.ne_of_lt h, Nat.ne_of_gt h, Nat.not_lt.mpr (Nat.le_of_lt h)]

/-- Paragraph 1: the first three bodies institute investigation, the court
accepts the case. The evasion event must follow that official step. -/
inductive Opening where
  | investigation (byBody : Institution) | courtAcceptance
  deriving Repr, DecidableEq

def evasionException (opening : Opening) (openingAt evasionAt : EventTime) : Bool :=
  (match opening with
   | .investigation .procuratorate | .investigation .police | .investigation .stateSecurity
   | .courtAcceptance => true
   | _ => false) && before openingAt evasionAt

/-- Paragraph 2: the complainant is the victim; the authority had a duty to
register and failed. Start and last eligible day are established for the date
of the complaint under the applicable Arts. 87/89 chronology. -/
def complaintException (body : Institution) (victim owedRegistration didNotRegister : Bool)
    (start last complaintDay : Nat) : Bool :=
  (body == .court || body == .procuratorate || body == .police) &&
    victim && owedRegistration && didNotRegister &&
    decide (start ≤ complaintDay ∧ complaintDay ≤ last)

theorem same_day_requires_order (o : Opening) (d i j : Nat) (h : j ≤ i) :
    evasionException o ⟨d,i⟩ ⟨d,j⟩ = false := by
  simp [evasionException,before,Nat.not_lt.mpr h]

theorem complaint_last_day (start last : Nat) (h : start ≤ last) :
    complaintException .court true true true start last last = true ∧
    complaintException .court true true true start last (last+1) = false := by
  simp [complaintException,h]

theorem bodies_differ (t : Nat) :
    evasionException (.investigation .stateSecurity) ⟨t,0⟩ ⟨t,1⟩ = true ∧
    complaintException .stateSecurity true true true t t t = false := by
  simp [evasionException, complaintException, before]

inductive LimitStatus where | ordinary (within : Bool) | noLimitArt88
  deriving Repr, DecidableEq

/-- Pass the Art. 89 anchor applicable at the assessment date and the verified
Art. 88 predicates. Malformed Art. 87 timing/class input remains unassessed. -/
def limitation (span : CalendarSpan) (m : StatutoryMax) (anchor nowDay : Nat)
    (art87Approval evasion complaint : Bool) : Option LimitStatus :=
  (art87AllowsProsecution span m anchor nowDay art87Approval).map fun within =>
    if evasion || complaint then .noLimitArt88 else .ordinary within

theorem exception_overrides_expiry (span : CalendarSpan) (m : StatutoryMax) (s d : Nat)
    (approval e c : Bool) (expired : art87AllowsProsecution span m s d approval = some false) :
    limitation span m s d approval e c = some .noLimitArt88 ↔ e = true ∨ c = true := by
  cases e <;> cases c <;> simp [limitation,expired]

theorem limitation_invalid (span : CalendarSpan) (m : StatutoryMax) (s d : Nat) (a e c : Bool) :
    limitation span m s d a e c = none ↔ art87AllowsProsecution span m s d a = none := by
  cases h : art87AllowsProsecution span m s d a <;> simp [limitation,h]

structure Complaint where
  body : Institution
  victim : Bool
  owedRegistration : Bool
  didNotRegister : Bool
  day : Nat
  deriving Repr

/-- Events of evasion established as of the assessment, with their filing and
later evasion sequence numbers. The complaint record likewise describes the
authority's action as of that assessment. -/
structure Evasion where
  opening : Opening
  openingAt : EventTime
  evasionAt : EventTime
  /-- Lawful institution or acceptance at that time, including the applicable
  limitation rules. A later unlawful reopening cannot revive an expired case. -/
  lawfulAtOpening : Bool
  deriving Repr

/-- Evaluate a complaint against the time limit as it stood when it was made.
A later offence after the assessment cannot affect the current anchor. -/
def assessLimitation (span : CalendarSpan) (m : StatutoryMax) (start nowDay : Nat)
    (laterCrimes : List Nat) (art87Approval : Bool)
    (evasion : Option Evasion) (complaints : List Complaint) : Option LimitStatus := do
  let years ← art87LimitYears m
  let asOf := fun d => laterCrimes.filter (fun c => decide (c ≤ d))
  let anchor := art89InterruptionAnchor span start years (asOf nowDay)
  let exemptByComplaint := complaints.any fun c =>
    decide (c.day ≤ nowDay) &&
    complaintException c.body c.victim c.owedRegistration c.didNotRegister
      start (art89Deadline span start years (asOf c.day)) c.day
  limitation span m anchor nowDay art87Approval
    (evasion.any fun e => e.lawfulAtOpening && decide
      (start ≤ e.openingAt.day ∧ e.evasionAt.day ≤ nowDay) &&
      evasionException e.opening e.openingAt e.evasionAt) exemptByComplaint

/-- In a synthetic day-index example with the calendar span set to five, a
timely qualifying complaint survives the ordinary deadline. One day late does
not. A later offence in the file cannot alter either assessment. -/
theorem evidence_at_deadline :
    let calendar : CalendarSpan := fun _ _ => 5
    let assess := fun day => assessLimitation calendar (.fixedTerm 24) 10 20 [25] false none
      [⟨.procuratorate,true,true,true,day⟩]
    assess 15 = some .noLimitArt88 ∧ assess 16 = some (.ordinary false) := by
  simp [assessLimitation, art87LimitYears, art89InterruptionAnchor, art89Deadline,
    limitation, art87AllowsProsecution, complaintException, evasionException, before]

theorem investigation_and_complaint_are_independent :
    let calendar : CalendarSpan := fun _ _ => 5
    assessLimitation calendar (.fixedTerm 24) 10 20 [] false
      (some ⟨.investigation .police,⟨11,2⟩,⟨12,1⟩,true⟩) [] = some .noLimitArt88 ∧
    assessLimitation calendar (.fixedTerm 24) 10 20 [] false
      (some ⟨.investigation .police,⟨11,2⟩,⟨11,1⟩,true⟩) [] = some (.ordinary false) := by
  simp [assessLimitation, art87LimitYears, art89InterruptionAnchor, art89Deadline,
    limitation, art87AllowsProsecution, complaintException, evasionException, before]

inductive LimitationEdition where | criminal1979 | criminal1997
  deriving Repr, DecidableEq

/-- For an already expired case within Art. 1 of the SPC's 1997 temporal
interpretation: Art. 77 of the 1979 law requires evasion after a coercive
measure taken by the court, procuratorate or police. -/
def extraordinaryGround (edition : LimitationEdition) (measure : Option (Institution × EventTime))
    (oldEvasion : Option EventTime) (currentEvasion currentComplaint : Bool) : Bool :=
  match edition with
  | .criminal1979 =>
    match measure, oldEvasion with
    | some (body, atTime), some evadedAt =>
      (body == .court || body == .procuratorate || body == .police) && before atTime evadedAt
    | _, _ => false
  | .criminal1997 => currentEvasion || currentComplaint

theorem measure_without_evasion (body : Institution) (whenTaken : EventTime) (e c : Bool) :
    extraordinaryGround .criminal1979 (some (body,whenTaken)) none e c = false := rfl

theorem complaint_only_changes_across_editions :
    extraordinaryGround .criminal1979 none none false true = false ∧
    extraordinaryGround .criminal1997 none none false true = true := ⟨rfl,rfl⟩

theorem old_measure_and_evasion (body : Institution) (m e : EventTime) :
    extraordinaryGround .criminal1979 (some (body,m)) (some e) false false = true ↔
    (body = .court ∨ body = .procuratorate ∨ body = .police) ∧ before m e = true := by
  cases body <;> simp [extraordinaryGround]

/-- SPC interpretation on Art. 12, Arts. 1–2: compare the applicable statutory
band's maximum first, minimum second. Severity ranks are inputs in a common
legally determined ordering; the applicable band has already been selected. -/
structure PenaltyBand where
  minRank : Nat
  maxRank : Nat
  ordered : minRank ≤ maxRank
  deriving Repr

def lighter (later earlier : PenaltyBand) : Bool :=
  decide (later.maxRank < earlier.maxRank ∨
    (later.maxRank = earlier.maxRank ∧ later.minRank < earlier.minRank))

inductive Applicable where
  | outsideTransition | finalJudgmentStands | formerNoCrime | timeBarred
  | revisedNoCrime | revisedLighter | formerLaw
  deriving DecidableEq, Repr

/-- For conduct after the founding and before commencement. A final judgment
is one already effective before commencement under then-applicable law (§2).
Prosecutability is determined under the applicable transitional limitations
rules, including the SPC 1997 temporal interpretation where relevant. -/
def temporalRule (inConductWindow priorFinalJudgment : Bool) (former revised : Option PenaltyBand)
    (prosecutable : Bool) : Applicable :=
  if priorFinalJudgment then .finalJudgmentStands
  else if !inConductWindow then .outsideTransition
  else match former, revised with
    | none, _ => .formerNoCrime
    | some _, none => if prosecutable then .revisedNoCrime else .timeBarred
    | some old, some newBand =>
      if !prosecutable then .timeBarred else if lighter newBand old then .revisedLighter else .formerLaw

theorem final_judgment_preserved (w : Bool) (old newBand : Option PenaltyBand) (p : Bool) :
    temporalRule w true old newBand p = .finalJudgmentStands := rfl

theorem no_retroactive_incrimination (newBand : Option PenaltyBand) (p : Bool) :
    temporalRule true false none newBand p = .formerNoCrime := rfl

theorem favorable_iff (old newBand : PenaltyBand) :
    temporalRule true false (some old) (some newBand) true = .revisedLighter ↔
      newBand.maxRank < old.maxRank ∨
      (newBand.maxRank = old.maxRank ∧ newBand.minRank < old.minRank) := by
  unfold temporalRule lighter
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
  split <;> simp_all

theorem equal_band_uses_former (b : PenaltyBand) :
    temporalRule true false (some b) (some b) true = .formerLaw := by simp [temporalRule,lighter]

end CnLaw.Semantics.CriminalApplicability
