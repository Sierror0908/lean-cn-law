import Init.Omega

/-!
民事诉讼法（2023 年修正）第 205、206 条及民诉法解释（2022 年修正）第 351–358 条。
See docs/legal-mapping.md for sources and the scope of the ordinary filing period.
-/
namespace CnLaw.Semantics.MediationConfirmation

inductive Court where
  | basic (id : Nat)
  | intermediate (id : Nat)
  | other (id : Nat)
  deriving DecidableEq, Repr

/-- Courts corresponding to a verified geographic connection. -/
structure District where
  basicId : Nat
  intermediateId : Nat

structure Connections where
  leftHome : District
  rightHome : District
  property : List District
  organizer : District
  coOrganizers : List District

def Connections.districts (s : Connections) : List District :=
  s.leftHome :: s.rightHome :: s.organizer :: (s.property ++ s.coOrganizers)

def District.court (d : District) (higher : Bool) : Court :=
  if higher then .intermediate d.intermediateId else .basic d.basicId

inductive Route where
  | invited (inviter : Court)
  /-- firstFiled records the established winner among multiple competent courts. -/
  | independent (links : Connections) (requiresIntermediate : Bool) (firstFiled : Option Court)

def competent : Route → Court → Bool
  | .invited inviter, c => decide (c = inviter)
  | .independent s higher first, c =>
    decide (c ∈ s.districts.map (fun d => d.court higher) ∧ (first = none ∨ first = some c))

theorem invited_iff (i c : Court) :
    competent (.invited i) c = true ↔ c = i := by simp [competent]

theorem independent_iff (s : Connections) (higher : Bool) (first : Option Court) (c : Court) :
    competent (.independent s higher first) c = true ↔
      (∃ d ∈ s.districts, d.court higher = c) ∧ (first = none ∨ first = some c) := by
  simp [competent, List.mem_map]

theorem local_courts (s : Connections) (higher : Bool) (c : Court) :
    competent (.independent s higher none) c = true ↔
      c = s.leftHome.court higher ∨ c = s.rightHome.court higher ∨
      c = s.organizer.court higher ∨ (∃ d ∈ s.property, d.court higher = c) ∨
        (∃ d ∈ s.coOrganizers, d.court higher = c) := by
  simp [competent, Connections.districts, List.mem_map]

theorem level_exclusive (s : Connections) (first : Option Court) (id : Nat) :
    competent (.independent s true first) (.basic id) = false ∧
    competent (.independent s false first) (.intermediate id) = false := by
  simp [competent, List.mem_map, District.court]

theorem first_filing_controls (s : Connections) (higher : Bool) (d : District)
    (hd : d ∈ s.districts) (c : Court) :
    competent (.independent s higher (some (d.court higher))) c = true ↔
      c = d.court higher := by
  rw [independent_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · contradiction
    · exact (Option.some.inj h).symm
  · rintro rfl
    exact ⟨⟨d, hd, rfl⟩, Or.inr rfl⟩

inductive StatusRequest where
  | validity | invalidity | dissolution
  deriving Repr

/-- Article 355(1), items 1 and 3–5. Item 2 is computed from the actual court. -/
inductive Bar where
  | outsideCourtScope
  | personalStatus (request : StatusRequest)
  | otherSpecialProcedure | publicNotice | bankruptcy
  | propertyTitle | intellectualPropertyTitle
  deriving Repr

structure Filing where
  lawfulOrganization : Bool
  joint : Bool
  effectiveDay : Nat
  filingDay : Nat
  route : Route
  recipient : Court
  bars : List Bar

/-- Ordinal days, after effectiveness. Ordinary period only, without special adjustments. -/
def meets205 (f : Filing) : Bool :=
  f.lawfulOrganization && f.joint &&
    decide (f.effectiveDay ≤ f.filingDay ∧ f.filingDay ≤ f.effectiveDay + 30)

inductive Screen where
  | refuse | prerequisitesUnmet | review
  deriving DecidableEq, Repr

def excluded (f : Filing) : Bool := !competent f.route f.recipient || !f.bars.isEmpty

def screen (f : Filing) : Screen :=
  if excluded f then .refuse
  else if meets205 f then .review else .prerequisitesUnmet

theorem refusal_iff (f : Filing) :
    screen f = .refuse ↔ competent f.route f.recipient = false ∨ f.bars ≠ [] := by
  simp [screen, excluded]
  cases hc : competent f.route f.recipient <;> cases meets205 f <;> simp

theorem review_iff (f : Filing) :
    screen f = .review ↔ competent f.route f.recipient = true ∧ f.bars = [] ∧
      f.lawfulOrganization = true ∧ f.joint = true ∧
      f.effectiveDay ≤ f.filingDay ∧ f.filingDay ≤ f.effectiveDay + 30 := by
  simp [screen, excluded, meets205, and_assoc]
  split <;> simp_all <;> grind

theorem unmet_blocks (f : Filing)
    (h : f.lawfulOrganization = false ∨ f.joint = false ∨ f.filingDay < f.effectiveDay ∨
      f.effectiveDay + 30 < f.filingDay) : screen f ≠ .review := by
  intro hr
  obtain ⟨_, _, org, joint, lo, hi⟩ := (review_iff f).mp hr
  simp [org, joint, Nat.not_lt.mpr lo, Nat.not_lt.mpr hi] at h

inductive Performance where
  | complete | refused | incomplete
  deriving DecidableEq, Repr

inductive Ruling where
  | dismiss
  | confirm (mayApplyForEnforcement : Bool)
  deriving DecidableEq, Repr

/-- Separate entry for an already accepted case. The court supplies the merits
    assessment (including Art. 358), and performance is assessed after confirmation. -/
def afterAcceptance (f : Filing) (compliant : Bool) (p : Performance) : Ruling :=
  if excluded f || !meets205 f || !compliant then .dismiss else .confirm (decide (p ≠ .complete))

theorem exclusion_both_stages (f : Filing) (ok : Bool) (p : Performance)
    (h : competent f.route f.recipient = false ∨ f.bars ≠ []) :
    screen f = .refuse ∧ afterAcceptance f ok p = .dismiss := by
  refine ⟨(refusal_iff f).mpr h, ?_⟩
  simp [afterAcceptance, excluded, h]

theorem dismissal_iff (f : Filing) (ok : Bool) (p : Performance) :
    afterAcceptance f ok p = .dismiss ↔ screen f ≠ .review ∨ ok = false := by
  cases he : excluded f <;> cases hm : meets205 f <;> cases ok <;>
    simp [afterAcceptance, screen, he, hm]

theorem enforcement_iff (f : Filing) (ok : Bool) (p : Performance) :
    afterAcceptance f ok p = .confirm true ↔
      screen f = .review ∧ ok = true ∧
        (p = .refused ∨ p = .incomplete) := by
  cases he : excluded f <;> cases hm : meets205 f <;> cases ok <;> cases p <;>
    simp [afterAcceptance, screen, he, hm]

theorem review_outcomes (f : Filing) (h : screen f = .review) (p : Performance) :
    afterAcceptance f false p = .dismiss ∧
    afterAcceptance f true p = .confirm (decide (p ≠ .complete)) := by
  unfold screen at h
  split at h <;> simp_all [afterAcceptance]

def invitedDebt (i : Court) (day elapsed : Nat) : Filing :=
  ⟨true, true, day, day + elapsed, .invited i, i, []⟩

theorem day30_contrast (i : Court) (day : Nat) (b : Bar) :
    screen (invitedDebt i day 30) = .review ∧
    screen (invitedDebt i day 31) = .prerequisitesUnmet ∧
    screen { invitedDebt i day 30 with bars := [b] } = .refuse := by
  simp [screen, invitedDebt, excluded, competent, meets205]

end CnLaw.Semantics.MediationConfirmation
