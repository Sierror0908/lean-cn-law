import CnLaw.Kernel.Organization

/-!
Civil Procedure Law (2023 amendment), arts. 41–43, cn_09_003#art41–43.
Only civil appeals already properly before the second instance. Remands and
retrials require fresh panels under art. 41(3)–(4) and are outside this type.
See docs/en/civil-appeal-panel.md for sources and scope.
-/
namespace CnLaw.Semantics.CivilAppealPanel

open CnLaw.Organization

/-- Classify a judgment by the procedure at disposition. A ruling appeal
qualifies independently of the first-instance procedure. -/
inductive Source where
  | ordinaryJudgment | summaryJudgment | appealableRuling
  deriving DecidableEq, Repr

structure Conditions where
  intermediateCourt : FactStatus
  clearFacts : FactStatus
  clearRightsAndDuties : FactStatus
  appellantConsents : FactStatus
  respondentConsents : FactStatus

structure Exclusions where
  stateInterest : FactStatus
  publicInterest : FactStatus
  groupDispute : FactStatus
  possibleStabilityImpact : FactStatus
  widespreadAttention : FactStatus
  otherMajorSocialImpact : FactStatus
  newType : FactStatus
  difficultOrComplex : FactStatus
  panelRequiredByLaw : FactStatus
  otherwiseUnsuitable : FactStatus

/-- Art. 42, items (1) through (6), in order. -/
def bars (e : Exclusions) : List FactStatus :=
  [e.stateInterest.or e.publicInterest,
   e.groupDispute.and e.possibleStabilityImpact,
   e.widespreadAttention.or e.otherMajorSocialImpact,
   e.newType.or e.difficultOrComplex,
   e.panelRequiredByLaw, e.otherwiseUnsuitable]

def requirements (c : Conditions) (e : Exclusions) : List FactStatus :=
  [c.intermediateCourt, c.clearFacts, c.clearRightsAndDuties,
   c.appellantConsents, c.respondentConsents] ++ (bars e).map FactStatus.not

/-- Only permission under art. 41(2). The default panel remains available. -/
def permission (s : Source) (c : Conditions) (e : Exclusions) : FactStatus :=
  match s with
  | .ordinaryJudgment => .negated
  | .summaryJudgment | .appealableRuling => FactStatus.all (requirements c e)

private theorem and_neg (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

private theorem not_pos (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

private theorem all_neg (xs : List FactStatus) :
    FactStatus.all xs = .negated ↔ .negated ∈ xs := by
  induction xs with
  | nil => simp [FactStatus.all]
  | cons x xs ih => simp [FactStatus.all, and_neg, ih, eq_comm (a := FactStatus.negated) (b := x)]

theorem permission_iff (s : Source) (c : Conditions) (e : Exclusions) :
    permission s c e = .established ↔
      (s = .summaryJudgment ∨ s = .appealableRuling) ∧
      c.intermediateCourt = .established ∧ c.clearFacts = .established ∧
      c.clearRightsAndDuties = .established ∧ c.appellantConsents = .established ∧
      c.respondentConsents = .established ∧
      e.stateInterest = .negated ∧ e.publicInterest = .negated ∧
      (e.groupDispute = .negated ∨ e.possibleStabilityImpact = .negated) ∧
      e.widespreadAttention = .negated ∧ e.otherMajorSocialImpact = .negated ∧
      e.newType = .negated ∧ e.difficultOrComplex = .negated ∧
      e.panelRequiredByLaw = .negated ∧ e.otherwiseUnsuitable = .negated := by
  cases s <;> simp [permission, requirements, bars, FactStatus.all,
    FactStatus.and_eq_established_iff, not_pos, FactStatus.or_eq_negated_iff, and_neg, and_assoc]

theorem denial_iff (s : Source) (c : Conditions) (e : Exclusions) :
    permission s c e = .negated ↔ s = .ordinaryJudgment ∨ .negated ∈ requirements c e := by
  cases s <;> simp [permission, all_neg]

theorem pending_iff (s : Source) (c : Conditions) (e : Exclusions) :
    permission s c e = .undetermined ↔ s ≠ .ordinaryJudgment ∧
      .negated ∉ requirements c e ∧ .undetermined ∈ requirements c e := by
  have aux (xs : List FactStatus) : FactStatus.all xs = .undetermined ↔
      .negated ∉ xs ∧ .undetermined ∈ xs := by
    induction xs with
    | nil => simp [FactStatus.all]
    | cons x xs ih =>
      have hn := all_neg xs
      cases x <;> cases h : FactStatus.all xs <;>
        simp_all [FactStatus.all, FactStatus.and]
  cases s <;> simp [permission, aux]

theorem any_bar_denies (s : Source) (c : Conditions) (e : Exclusions)
    (h : .established ∈ bars e) : permission s c e = .negated :=
  (denial_iff s c e).2 (.inr (List.mem_append_right _
    (List.mem_map.mpr ⟨.established, h, rfl⟩)))

theorem source_switch (c : Conditions) (e : Exclusions)
    (h : ∀ x ∈ requirements c e, x = .established) :
    permission .ordinaryJudgment c e = .negated ∧
    permission .appealableRuling c e = .established ∧
    permission .summaryJudgment c e = .established :=
  ⟨rfl, (FactStatus.all_eq_established_iff _).2 h, (FactStatus.all_eq_established_iff _).2 h⟩

/-- A witness for the source switch, even with a group dispute if the risk
of affecting social stability is ruled out and no other bar applies. -/
theorem group_boundary (risk : FactStatus) :
    let c : Conditions := ⟨.established, .established, .established, .established, .established⟩
    let e : Exclusions := ⟨.negated, .negated, .established, risk, .negated,
      .negated, .negated, .negated, .negated, .negated⟩
    permission .ordinaryJudgment c e = .negated ∧
    permission .appealableRuling c e = risk.not ∧
    permission .summaryJudgment c e = risk.not := by
  cases risk <;> decide

/-- Art. 43(2). A filed objection alleging illegality awaits mandatory review
until the court supplies a determination. -/
inductive Objection where
  | absent | pending | upheld | unfounded
  deriving DecidableEq, Repr

inductive Response where
  | none | mustReview | ruleToTransfer | dismissByRuling
  deriving DecidableEq, Repr

def response : Objection → Response
  | .absent => .none
  | .pending => .mustReview
  | .upheld => .ruleToTransfer
  | .unfounded => .dismissByRuling

/-- During actual single-judge proceedings. Independent discovery under
art. 43(1) cannot be neutralized by the outcome of an objection. -/
def transferByRulingRequired (discoveredUnsuitable : Bool) (o : Objection) : Bool :=
  discoveredUnsuitable || decide (response o = .ruleToTransfer)

theorem objection_duties (o : Objection) :
    (response o = .mustReview ↔ o = .pending) ∧
    (response o = .ruleToTransfer ↔ o = .upheld) ∧
    (response o = .dismissByRuling ↔ o = .unfounded) ∧
    (response o = .none ↔ o = .absent) := by
  cases o <;> decide

theorem transfer_iff (d : Bool) (o : Objection) :
    transferByRulingRequired d o = true ↔ d = true ∨ o = .upheld := by
  simp [transferByRulingRequired, (objection_duties o).2.1]

theorem discovery_requires_transfer (o : Objection) :
    transferByRulingRequired true o = true := rfl

end CnLaw.Semantics.CivilAppealPanel
