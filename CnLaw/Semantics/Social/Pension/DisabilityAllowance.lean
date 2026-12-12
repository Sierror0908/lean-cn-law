import CnLaw.Semantics.Shared.LookupProvisionGenerated

/-! Sickness and disability allowance under 人社部发〔2024〕72号, Articles 3–5.
This selects calculation methods, not monetary amounts or payment eligibility. -/

namespace CnLaw.Semantics.DisabilityAllowance

inductive Basis where
  | foundationPension -- 基础养老金
  | basicPension      -- 基本养老金
  deriving DecidableEq, Repr

inductive Route where
  | article3
  | article4
  | article5
  deriving DecidableEq, Repr

def Route.basis : Route → Basis
  | .article3 => .basicPension
  | .article4 | .article5 => .foundationPension

/-- Facts at a qualifying application. The minimum is the one applicable at
application, not a threshold recomputed when an award is recalculated. All
periods are assessed in exact months, not by rounding a partial month. -/
structure Application where
  covered : Bool
  qualifyingFinding : Bool -- valid finding of total incapacity from illness or non-work injury
  creditedMonths : Nat    -- includes deemed contributions
  minimumMonths : Nat
  monthsToRetirement : Nat

def Application.valid (a : Application) : Bool :=
  a.covered && a.qualifyingFinding && decide (0 < a.minimumMonths) &&
    decide (0 < a.monthsToRetirement)

/-- `none` is outside the initial selection model, not an administrative denial. -/
def initialRoute (a : Application) : Option Route :=
  if !a.valid then none
  else if a.creditedMonths < a.minimumMonths then some .article5
  else if a.monthsToRetirement ≤ 60 then some .article3
  else some .article4

theorem initialRoute_none_iff (a : Application) :
    initialRoute a = none ↔ a.covered = false ∨ a.qualifyingFinding = false ∨
      a.minimumMonths = 0 ∨ a.monthsToRetirement = 0 := by
  have hr : initialRoute a = none ↔ a.valid = false := by
    by_cases hc : a.creditedMonths < a.minimumMonths <;>
      by_cases hm : a.monthsToRetirement ≤ 60 <;>
      cases hv : a.valid <;> simp [initialRoute, hv, hc, hm]
  rw [hr]
  cases hc : a.covered <;> cases hf : a.qualifyingFinding <;>
    simp [Application.valid, hc, hf] <;> omega

theorem initialRoute_article3_iff (a : Application) :
    initialRoute a = some .article3 ↔ a.valid = true ∧
      a.minimumMonths ≤ a.creditedMonths ∧ a.monthsToRetirement ≤ 60 := by
  by_cases hc : a.creditedMonths < a.minimumMonths <;>
    by_cases hm : a.monthsToRetirement ≤ 60 <;>
    cases hv : a.valid <;> simp [initialRoute, hc, hm, hv, ← Nat.not_lt]

theorem initialRoute_article4_iff (a : Application) :
    initialRoute a = some .article4 ↔ a.valid = true ∧
      a.minimumMonths ≤ a.creditedMonths ∧ 60 < a.monthsToRetirement := by
  by_cases hc : a.creditedMonths < a.minimumMonths <;>
    by_cases hm : a.monthsToRetirement ≤ 60 <;>
    cases hv : a.valid <;> simp [initialRoute, hc, hm, hv, ← Nat.not_lt, ← Nat.not_le]

theorem initialRoute_article5_iff (a : Application) :
    initialRoute a = some .article5 ↔ a.valid = true ∧ a.creditedMonths < a.minimumMonths := by
  by_cases hc : a.creditedMonths < a.minimumMonths <;>
    by_cases hm : a.monthsToRetirement ≤ 60 <;>
    cases hv : a.valid <;> simp [initialRoute, hc, hm, hv]

inductive ContinuedDecision where
  | retain (route : Route)
  | recalculateAtFiveYears
  deriving DecidableEq, Repr

def ContinuedDecision.calculationBasis : ContinuedDecision → Basis
  | .retain route => route.basis
  | .recalculateAtFiveYears => .basicPension

/-- Under 人社厅函〔2024〕177号 item 14, the recalculated rate starts the next month. -/
def ContinuedDecision.paymentBasisThisMonth : ContinuedDecision → Basis
  | .retain route => route.basis
  | .recalculateAtFiveYears => .foundationPension

/-- A later, pre-retirement month of the same award, while still receiving it.
`stillReceiving` is established elsewhere (including any Article 5 duration).
Does not infer an entitlement to continue receiving the allowance. -/
def continued (a : Application) (stillReceiving : Bool) (remaining : Nat) :
    Option ContinuedDecision := do
  if !stillReceiving || !(decide (0 < remaining ∧ remaining < a.monthsToRetirement)) then
    none
  else
    match ← initialRoute a with
    | .article4 =>
      if remaining = 60 then some .recalculateAtFiveYears
      else if remaining < 60 then some (.retain .article3)
      else some (.retain .article4)
    | route => some (.retain route)

theorem continued_none_iff (a : Application) (receiving : Bool) (remaining : Nat) :
    continued a receiving remaining = none ↔ receiving = false ∨ remaining = 0 ∨
      a.monthsToRetirement ≤ remaining ∨ initialRoute a = none := by
  cases receiving with
  | false => simp [continued]
  | true =>
    by_cases h : 0 < remaining ∧ remaining < a.monthsToRetirement
    · have hn : remaining ≠ 0 := by omega
      have hl : ¬ a.monthsToRetirement ≤ remaining := by omega
      cases hr : initialRoute a with
      | none => simp [continued, h, hr]
      | some route =>
        cases route <;> simp [continued, h, hn, hl, hr] <;>
          (repeat' split) <;> simp_all
    · have hor : remaining = 0 ∨ a.monthsToRetirement ≤ remaining := by omega
      simp [continued, h]
      exact hor.elim Or.inl (Or.inr ∘ Or.inl)

theorem continued_recalculate_iff (a : Application) (receiving : Bool) (remaining : Nat) :
    continued a receiving remaining = some .recalculateAtFiveYears ↔
      receiving = true ∧ initialRoute a = some .article4 ∧ remaining = 60 := by
  cases receiving with
  | false => simp [continued]
  | true =>
    rcases hr : initialRoute a with _ | route
    · simp [continued, hr]
    cases route with
    | article3 => simp [continued, hr]
    | article5 => simp [continued, hr]
    | article4 =>
      have ha := ((initialRoute_article4_iff a).mp hr).2.2
      by_cases h : remaining = 60
      · simp [continued, hr, h, ha]
      · simp [continued, hr, h]; split <;> simp_all

theorem continued_article4_before_boundary (a : Application) (remaining : Nat)
    (hr : initialRoute a = some .article4) (h : 60 < remaining)
    (hl : remaining < a.monthsToRetirement) :
    continued a true remaining = some (.retain .article4) := by
  have hn : remaining ≠ 60 := by omega
  have hp : 0 < remaining := by omega
  simp [continued, hp, hl, hr, hn, show ¬ remaining < 60 by omega]

theorem continued_article4_after_boundary (a : Application) (remaining : Nat)
    (hr : initialRoute a = some .article4) (hp : 0 < remaining) (h : remaining < 60) :
    continued a true remaining = some (.retain .article3) := by
  have ha := ((initialRoute_article4_iff a).mp hr).2.2
  simp [continued, hp, show remaining < a.monthsToRetirement by omega, hr,
    show remaining ≠ 60 by omega, h]

theorem continued_article5_no_switch (a : Application) (remaining : Nat)
    (hr : initialRoute a = some .article5) (hp : 0 < remaining)
    (hl : remaining < a.monthsToRetirement) :
    continued a true remaining = some (.retain .article5) := by
  simp [continued, hp, hl, hr]

theorem target_provisions_pinned :
    (CorpusPosition.pinPath "disability_allowance_measures" ⟨2, 0⟩ []).isSome ∧
    (CorpusPosition.pinPath "disability_allowance_measures" ⟨3, 0⟩ [1]).isSome ∧
    (CorpusPosition.pinPath "disability_allowance_measures" ⟨4, 0⟩ [1]).isSome ∧
    (CorpusPosition.pinPath "disability_allowance_measures" ⟨4, 0⟩ [2]).isSome ∧
    (CorpusPosition.pinPath "disability_allowance_measures" ⟨5, 0⟩ []).isSome := by
  decide

def boundaryExample : Application := ⟨true, true, 180, 180, 62⟩

theorem acceptance_examples :
    initialRoute { boundaryExample with monthsToRetirement := 61 } = some .article4 ∧
    initialRoute { boundaryExample with monthsToRetirement := 60 } = some .article3 ∧
    (continued boundaryExample true 61).map ContinuedDecision.calculationBasis =
      some .foundationPension ∧
    continued boundaryExample true 60 = some .recalculateAtFiveYears ∧
    (continued boundaryExample true 60).map ContinuedDecision.calculationBasis = some .basicPension ∧
    (continued boundaryExample true 60).map ContinuedDecision.paymentBasisThisMonth =
      some .foundationPension ∧
    (continued boundaryExample true 59).map ContinuedDecision.paymentBasisThisMonth =
      some .basicPension ∧
    continued { boundaryExample with creditedMonths := 179 } true 60 = some (.retain .article5) := by
  decide

end CnLaw.Semantics.DisabilityAllowance
