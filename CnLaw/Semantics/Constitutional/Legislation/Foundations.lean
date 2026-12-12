import CnLaw.Semantics.Constitutional.Legislation.Authority

/-! Articles 2 and 11–15 of the 2023 Legislation Law.
The inputs describe identified acts, institutions and reports. Whether a bill
meets a substantive drafting principle in Arts. 1, 3–9 requires a legal assessment. -/
namespace CnLaw.Semantics.Legislation

inductive Instrument where
  | law | administrativeRegulation | localRegulation | autonomousRegulation
  | separateRegulation | departmentalRule | localGovernmentRule | other
  deriving Repr, DecidableEq

inductive LegislativeAction where
  | enact | amend | repeal | other
  deriving Repr, DecidableEq

inductive Scope where
  | directlyApplicable | relevantProvisions | notSpecifiedHere
  deriving Repr, DecidableEq

/-- Article 2 distinguishes direct application from the instruction to proceed
under the relevant provisions. Its two paragraphs name the same three actions. -/
def art2Scope (instrument : Instrument) (action : LegislativeAction) : Scope :=
  match action, instrument with
  | .other, _ | _, .other => .notSpecifiedHere
  | _, .departmentalRule | _, .localGovernmentRule => .relevantProvisions
  | _, _ => .directlyApplicable

theorem art2_rule_route_iff (i : Instrument) (a : LegislativeAction) :
    art2Scope i a = .relevantProvisions ↔
      a ≠ .other ∧ (i = .departmentalRule ∨ i = .localGovernmentRule) := by
  cases a <;> cases i <;> decide

theorem art2_repeal_same_scope (i : Instrument) :
    art2Scope i .repeal = art2Scope i .enact ∧
    art2Scope i .amend = art2Scope i .enact := by cases i <;> decide

/-- Arts. 11–12, for a subject already classified under one of Art. 11's
eleven heads. The Bool tests the instrument and delegation route only. -/
def reservedInstrument (i : Instrument) (g : Grant) (e : Exercise) : Bool :=
  match i with
  | .law => true
  | .administrativeRegulation => art12Authorized g e
  | _ => false

theorem reserved_route_iff (i : Instrument) (g : Grant) (e : Exercise) :
    reservedInstrument i g e = true ↔
      i = .law ∨ (i = .administrativeRegulation ∧ art12Authorized g e = true) := by
  cases i <;> simp [reservedInstrument]

/-- An Art. 13(3) report goes from the grantee to the granting body.
The caller supplies the calendar-derived deadline for that grant. -/
def art13Report (g : Grant) (sender addressee : Body) (day deadline : Nat)
    (coversImplementation givesOpinionOnLegislation : Bool) : Bool :=
  sender == g.recipient && addressee == g.issuer &&
    art13ReportTimely day deadline coversImplementation givesOpinionOnLegislation

theorem art13_report_iff (g : Grant) (sender addressee : Body) (day deadline : Nat)
    (covers opinion : Bool) :
    art13Report g sender addressee day deadline covers opinion = true ↔
      sender = g.recipient ∧ addressee = g.issuer ∧ day ≤ deadline ∧
      covers = true ∧ opinion = true := by
  simp [art13Report, art13ReportTimely, and_assoc]

inductive ContinuationDecision where
  | pending | approved | declined
  deriving Repr, DecidableEq

/-- Art. 13(3), last sentence. For a grantee seeking continuation, a proposal
can be made when continuation is needed. Only an affirmative decision of the
statutory decision maker establishes approval on this route. -/
def art13ContinuationApproved (decisionMaker : Body) (decision : ContinuationDecision) : Bool :=
  (decisionMaker == .npc || decisionMaker == .standingCommittee) && decision == .approved

theorem art13_continuation_iff (b : Body) (d : ContinuationDecision) :
    art13ContinuationApproved b d = true ↔
      (b = .npc ∨ b = .standingCommittee) ∧ d = .approved := by
  cases b <;> cases d <;> decide

/-- Arts. 14–15. Enactment terminates the corresponding subject delegation
even with days left in its term; changing the actor does not revive that grant. -/
theorem enacted_subject_ends_for_every_actor (g : Grant) (e : Exercise) (actor : Body) :
    art12Authorized g { e with actor := actor, governedByLaw := true } = false := by
  apply law_ends_authorization
  rfl

end CnLaw.Semantics.Legislation
