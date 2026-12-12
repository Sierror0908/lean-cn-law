import CnLaw.Generated.Social.WorkInjuryRegulationArticle44

/-! 《工伤保险条例》第四十四条（2010 年修订，2011-01-01 起施行）。
Assess the domestic relationship during a posting, without deciding foreign law,
treaty coverage, dates of suspension or entitlement to benefits. -/

namespace CnLaw.Semantics.WorkInjuryOverseas

/-- Findings for the same worker and period. Inability means legal inability,
not a failure to enrol. The alternatives exclude simultaneous enrolment and inability. -/
inductive LocalParticipation where
  | unable
  | enrolled
  | ableButNotEnrolled
  | unknown
  deriving DecidableEq, Repr

structure Facts where
  /-- Confirmed posting abroad for work with an existing domestic relationship.
  A negative finding excludes the case. Missing evidence is represented by none. -/
  inScope : Option Bool
  /-- Duty under the law of the destination country or region, after applicable exemptions. -/
  required : Option Bool
  participation : LocalParticipation
  /-- Completed months, possibly zero in the first month. -/
  months : Nat
  deriving Repr

inductive Outcome where
  | suspended
  | notSuspended
  | outsideScope
  | review
  deriving DecidableEq, Repr

/-- Only confirmed mandatory participation establishes suspension in this model.
Review leaves the domestic status open, including where a duty remains unfulfilled. -/
def assess (f : Facts) : Outcome :=
  match f.inScope, f.participation, f.required with
  | some false, _, _ => .outsideScope
  | some true, .unable, _ => .notSuspended
  | some true, .enrolled, some true => .suspended
  | _, _, _ => .review

theorem article_path :
    Generated.WorkInjuryRegulationArticle44.sec_44.hasPath [1] = true ∧
    Generated.WorkInjuryRegulationArticle44.sec_44.hasPath [2] = false := by decide

theorem suspended_iff (f : Facts) :
    assess f = .suspended ↔
      f.inScope = some true ∧ f.required = some true ∧ f.participation = .enrolled := by
  rcases f with ⟨_ | (_ | _), _ | (_ | _), _ | _ | _ | _, _⟩ <;> simp [assess]

theorem not_suspended_iff (f : Facts) :
    assess f = .notSuspended ↔ f.inScope = some true ∧ f.participation = .unable := by
  rcases f with ⟨_ | (_ | _), _, _ | _ | _ | _, _⟩ <;> simp [assess] <;> split <;> simp_all

theorem outside_iff (f : Facts) :
    assess f = .outsideScope ↔ f.inScope = some false := by
  rcases f with ⟨_ | (_ | _), _, _, _⟩ <;> simp [assess] <;> split <;> simp_all

theorem review_iff (f : Facts) :
    assess f = .review ↔ f.inScope = none ∨
      (f.inScope = some true ∧ f.participation ≠ .unable ∧
        (f.required ≠ some true ∨ f.participation ≠ .enrolled)) := by
  rcases f with ⟨_ | (_ | _), _ | (_ | _), _ | _ | _ | _, _⟩ <;> simp [assess]

theorem duration_irrelevant (f : Facts) (n : Nat) :
    assess { f with months := n } = assess f := rfl

theorem unable_eighteen_months (duty : Option Bool) :
    assess ⟨some true, duty, .unable, 18⟩ = .notSuspended := rfl

end CnLaw.Semantics.WorkInjuryOverseas
