import CnLaw.Semantics.CivilCommercial.Bankruptcy.Setoff

/-! SPC Bankruptcy Interpretation III, arts. 8–9 (2020 revision).
One listed claim, one initiating objector. IDs are local to the bankruptcy case. -/
namespace CnLaw.Semantics.ClaimObjection
open InsolvencySetoff (Day Sequence)

inductive Party where
  | debtor
  | creditor (id : Nat)
  deriving DecidableEq, Repr

structure Claim where
  holder : Nat
  entry : Nat
  deriving DecidableEq, Repr

inductive Response where
  | pending
  | resolved
  | stillDisputed -- after explanation or adjustment
  | declined -- administrator refuses explanation or adjustment
  deriving DecidableEq, Repr

/-- Validity and scope between these parties are assessed outside this model. -/
inductive Agreement where
  | unknown
  | noneApplicable
  | applicable (formation : Sequence) (institution : Nat)
  deriving DecidableEq, Repr

structure Facts where
  claim : Claim
  initiator : Party
  reasons : Bool
  legalBasis : Bool
  response : Response
  agreement : Agreement
  deriving Repr

def ready (f : Facts) : Bool :=
  f.reasons && f.legalBasis && (f.response == .stillDisputed || f.response == .declined)

/-- Unadjusted day count after the creditors' meeting completed verification. -/
inductive Timing where
  | notAfter | within | beyond
  deriving DecidableEq, Repr

def timing (finish filing : Day) : Timing :=
  if filing ≤ finish then .notAfter else if filing ≤ finish + 15 then .within else .beyond

def defendant (f : Facts) : Party :=
  if f.initiator = .creditor f.claim.holder then .debtor else .creditor f.claim.holder

/-- Entries are objections, each with a separate application flag. -/
abbrev Record := Claim × Party × Bool

def plaintiffs (f : Facts) (records : List Record) : List Party :=
  (f.initiator :: ((records.filter fun r => decide (r.1 = f.claim) && r.2.2).map
    fun r => r.2.1)).eraseDups

inductive Route where
  | undetermined
  | arbitration (institution : Nat)
  | court (window : Timing) (filers : List Party) (respondent : Party)
  | reviewRoles (window : Timing)
  deriving DecidableEq, Repr

/-- A defendant also applying to join as plaintiff requires individual review. -/
def litigation (f : Facts) (rs : List Record) (finish filing : Day) : Route :=
  if defendant f ∈ plaintiffs f rs then .reviewRoles (timing finish filing)
  else .court (timing finish filing) (plaintiffs f rs) (defendant f)

def route (f : Facts) (rs : List Record) (finish filing : Day) : Route :=
  if ready f then
    match f.agreement with
    | .applicable .before i => .arbitration i
    | .noneApplicable | .applicable .after _ => litigation f rs finish filing
    | _ => .undetermined
  else .undetermined

theorem ready_iff (f : Facts) :
    ready f = true ↔ f.reasons = true ∧ f.legalBasis = true ∧
      (f.response = .stillDisputed ∨ f.response = .declined) := by
  simp [ready, and_assoc]

theorem within_iff (d t : Day) :
    timing d t = .within ↔ d < t ∧ t ≤ d + 15 := by
  unfold timing
  by_cases h : t ≤ d
  · simp [h, Int.not_lt.mpr h]
  · simp [h, Int.lt_of_not_ge h]

theorem boundaries (d : Day) :
    timing d d = .notAfter ∧ timing d (d + 15) = .within ∧
    timing d (d + 16) = .beyond := by
  simp [timing] <;> omega

theorem debtor_iff_own (f : Facts) :
    defendant f = .debtor ↔ f.initiator = .creditor f.claim.holder := by
  simp [defendant]

theorem other_defendant (f : Facts) (h : f.initiator ≠ .creditor f.claim.holder) :
    defendant f = .creditor f.claim.holder := by
  simp [defendant, h]

theorem plaintiff_iff (f : Facts) (rs : List Record) (p : Party) :
    p ∈ plaintiffs f rs ↔ p = f.initiator ∨ (f.claim, p, true) ∈ rs := by
  simp [plaintiffs, List.mem_eraseDups, List.mem_map, List.mem_filter, and_assoc]

theorem arbitration_iff (f : Facts) (rs : List Record) (d t : Day) (i : Nat) :
    route f rs d t = .arbitration i ↔ ready f = true ∧ f.agreement = .applicable .before i := by
  unfold route litigation
  split <;> simp_all
  split <;> simp_all <;> split <;> simp

theorem undetermined_iff (f : Facts) (rs : List Record) (d t : Day) :
    route f rs d t = .undetermined ↔ ready f = false ∨ f.agreement = .unknown ∨
      ∃ i, f.agreement = .applicable .unknown i := by
  unfold route litigation
  split <;> simp_all
  cases ha : f.agreement with
  | applicable s i => cases s <;> simp <;> split <;> simp
  | _ => simp <;> split <;> simp

theorem court_iff (f : Facts) (rs : List Record) (d t : Day) (w : Timing)
    (ps : List Party) (b : Party) :
    route f rs d t = .court w ps b ↔ ready f = true ∧
      (f.agreement = .noneApplicable ∨ ∃ i, f.agreement = .applicable .after i) ∧
      defendant f ∉ plaintiffs f rs ∧ timing d t = w ∧ plaintiffs f rs = ps ∧
      defendant f = b := by
  unfold route litigation
  split <;> simp_all
  split <;> simp_all <;> split <;> simp_all

theorem court_parties (f : Facts) (rs : List Record) (d t : Day) (w : Timing)
    (ps : List Party) (b : Party) (h : route f rs d t = .court w ps b) :
    b ∉ ps ∧ (b = .debtor ↔ f.initiator = .creditor f.claim.holder) ∧
    ∀ p, p ≠ f.initiator → (p ∈ ps ↔ (f.claim, p, true) ∈ rs) := by
  obtain ⟨_, _, hd, _, rfl, rfl⟩ := (court_iff ..).mp h
  refine ⟨hd, debtor_iff_own f, ?_⟩
  intro p hp
  simp [plaintiff_iff, hp]

theorem review_iff (f : Facts) (rs : List Record) (d t : Day) (w : Timing) :
    route f rs d t = .reviewRoles w ↔ ready f = true ∧
      (f.agreement = .noneApplicable ∨ ∃ i, f.agreement = .applicable .after i) ∧
      (f.claim, defendant f, true) ∈ rs ∧ timing d t = w := by
  have h : defendant f ≠ f.initiator := by
    unfold defendant
    split <;> grind
  unfold route litigation
  split <;> simp_all
  split <;> simp_all [plaintiff_iff] <;> split <;> simp_all

/-- Two creditors contest a third's entry. A duplicate application and an
application concerning a different entry of the same holder do not add parties. -/
theorem joint_example :
    let c : Claim := ⟨3, 1⟩
    let f : Facts := ⟨c, .creditor 1, true, true, .stillDisputed, .noneApplicable⟩
    let rs : List Record := [(c, .creditor 2, true), (c, .creditor 2, true),
      (⟨3, 2⟩, .creditor 4, true), (c, .creditor 5, false)]
    route f rs 100 115 = .court .within [.creditor 1, .creditor 2] (.creditor 3) ∧
    route f rs 100 116 = .court .beyond [.creditor 1, .creditor 2] (.creditor 3) ∧
    route { f with agreement := .applicable .before 7 } rs 100 116 = .arbitration 7 := by
  decide

end CnLaw.Semantics.ClaimObjection
