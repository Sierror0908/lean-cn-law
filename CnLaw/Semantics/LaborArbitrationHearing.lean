import Init

/-!
Labor Dispute Mediation and Arbitration Law, Art. 35 (effective 2008-05-01).
Ordinary proceedings under the 2017 arbitration case rules, Arts. 38 and 80.
All dates are signed ranks on one verified working-day calendar.
-/
namespace CnLaw.Semantics.LaborArbitrationHearing

/-- Established service on one party by the tribunal. The content flags
refer to the scheduled hearing's actual date and venue. -/
structure Notice where
  served : Int
  written : Bool
  statesDate : Bool
  statesVenue : Bool

def noticeDeadline (hearing : Int) : Int := hearing - 5

def requestDeadline (hearing : Int) : Int := hearing - 3

/-- None denotes established absence of notice. -/
def notified (hearing : Int) : Option Notice → Bool
  | none => false
  | some n => n.written && n.statesDate && n.statesVenue && decide (n.served ≤ noticeDeadline hearing)

def bothNotified (hearing : Int) (applicant respondent : Option Notice) : Bool :=
  notified hearing applicant && notified hearing respondent

/-- Assess one party's request. The commission's decision is an independent
fact, with none for pending, some false for refusal and some true for approval. -/
structure Assessment where
  timely : Bool
  meetsConditions : Bool
  decision : Option Bool
  deriving DecidableEq

def assess (hearing filed : Int) (goodCause : Bool) (decision : Option Bool) : Assessment :=
  let timely := decide (filed ≤ requestDeadline hearing)
  ⟨timely, timely && goodCause, decision⟩

theorem deadline_spacing (h : Int) :
    noticeDeadline h + 2 = requestDeadline h := by
  unfold noticeDeadline requestDeadline
  omega

theorem notified_iff (h : Int) (n : Notice) :
    notified h (some n) = true ↔
      n.written = true ∧ n.statesDate = true ∧ n.statesVenue = true ∧ n.served + 5 ≤ h := by
  have bound : n.served ≤ h - 5 ↔ n.served + 5 ≤ h := by omega
  simp [notified, noticeDeadline, and_assoc, bound]

theorem both_iff (h : Int) (a b : Option Notice) :
    bothNotified h a b = true ↔ notified h a = true ∧ notified h b = true := by
  simp [bothNotified]

theorem either_missing (h : Int) (other : Option Notice) :
    bothNotified h none other = false ∧ bothNotified h other none = false := by
  simp [bothNotified, notified]

theorem either_late (h : Int) (n : Notice) (other : Option Notice)
    (late : noticeDeadline h < n.served) :
    bothNotified h (some n) other = false ∧ bothNotified h other (some n) = false := by
  simp [bothNotified, notified, Int.not_le.mpr late]

theorem request_iff (h f : Int) (cause : Bool) (d : Option Bool) :
    ((assess h f cause d).timely = true ↔ f + 3 ≤ h) ∧
    ((assess h f cause d).meetsConditions = true ↔ f + 3 ≤ h ∧ cause = true) := by
  have bound : f ≤ h - 3 ↔ f + 3 ≤ h := by omega
  simp [assess, requestDeadline, bound]

theorem decision_preserved (h f : Int) (cause : Bool) (d : Option Bool) :
    (assess h f cause d).decision = d := rfl

theorem boundary_cases (h : Int) (d : Option Bool) :
    let n : Notice := ⟨h - 5, true, true, true⟩
    bothNotified h (some n) (some n) = true ∧
    assess h (h - 3) true none = ⟨true, true, none⟩ ∧
    assess h (h - 3) true d = ⟨true, true, d⟩ ∧
    assess h (h - 3) false d = ⟨true, false, d⟩ ∧
    assess h (h - 2) true d = ⟨false, false, d⟩ := by
  have late : ¬ h - 2 ≤ h - 3 := by omega
  simp [bothNotified, notified, noticeDeadline, assess, requestDeadline, late]

end CnLaw.Semantics.LaborArbitrationHearing
