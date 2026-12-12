import Init.Omega

/-!
Bounded models of selected civil judicial interpretations (issue #3).
Dates are order-preserving YYYYMMDD keys supplied by a caller that has already
validated calendar dates; these models do not decide disputed facts or exceptions.
-/
namespace CnLaw.Semantics.CivilProcedureAndCompensation

def codeEffective : Nat := 20210101
def june2026Effective : Nat := 20260630
def personalInjuryRevisionEffective : Nat := 20220501

inductive TimeBasis where
  | civilCode | priorLaw | needsReview
  deriving DecidableEq, Repr

/-- Civil Code temporal effect, art. 1 and art. 5 only. Set otherRule when a
    separate provision/exception may control (including arts. 2–4 and specific
    retroactivity). A date of final judgment here indicates a retrial case, and
    consistent timeline ordering requires `factStart ≤ factEnd` and (when
    supplied) `factEnd ≤ retrialFinal`. -/
def ordinaryTimeBasis (factStart factEnd : Nat) (retrialFinal : Option Nat)
    (otherRule : Bool) : TimeBasis :=
  if factEnd < factStart then .needsReview
  else if (retrialFinal.map (fun d => decide (d < factEnd))).getD false then .needsReview
  else if (retrialFinal.map (fun d => decide (d < codeEffective))).getD false then .priorLaw
  else if otherRule then .needsReview
  else if factEnd < codeEffective then .priorLaw
  else .civilCode

theorem ordinaryTimeBasis_invalid_order (factStart factEnd : Nat)
    (retrialFinal : Option Nat) (otherRule : Bool) (h : factEnd < factStart) :
    ordinaryTimeBasis factStart factEnd retrialFinal otherRule = .needsReview := by
  simp [ordinaryTimeBasis, h]

theorem ordinaryTimeBasis_retrial_before_fact_end (factStart factEnd d : Nat)
    (otherRule : Bool) (h : d < factEnd) :
    ordinaryTimeBasis factStart factEnd (some d) otherRule = .needsReview := by
  unfold ordinaryTimeBasis
  by_cases horder : factEnd < factStart
  · simp [horder]
  · simp [horder, h]

theorem ordinaryTimeBasis_pre_code_retrial_uses_prior_law (factStart factEnd d : Nat)
    (otherRule : Bool) (h1 : factStart ≤ factEnd) (h2 : factEnd ≤ d) (h3 : d < codeEffective) :
    ordinaryTimeBasis factStart factEnd (some d) otherRule = .priorLaw := by
  unfold ordinaryTimeBasis
  have hn1 : ¬ factEnd < factStart := by omega
  have hn2 : ¬ d < factEnd := by omega
  simp [hn1, hn2, h3]

/-- Construction II art. 23(2): only qualifying newly accepted first-instance
    construction contract cases from the effective date; a pre-effective first
    instance does not qualify just because an appeal remained pending. -/
def constructionIIArt23 (acceptedFirstInstance : Nat) : Bool :=
  decide (june2026Effective ≤ acceptedFirstInstance)

theorem constructionIIArt23_iff (acceptedFirstInstance : Nat) :
    constructionIIArt23 acceptedFirstInstance = true ↔ june2026Effective ≤ acceptedFirstInstance := by
  simp [constructionIIArt23]

/-- Traffic II art. 12: no pre-effective final judgment. `none` means the case
    is not yet finally decided. For historical use the caller must verify the
    interpretation has taken effect, case type and the relevant finality facts. -/
def trafficIIArt12 (finalJudgmentDate : Option Nat) : Bool :=
  (finalJudgmentDate.map (fun d => decide (june2026Effective ≤ d))).getD true

theorem trafficIIArt12_some_iff (finalDate : Nat) :
    trafficIIArt12 (some finalDate) = true ↔ june2026Effective ≤ finalDate := by
  simp [trafficIIArt12]

/-- Personal injury 2022 revision, art. 24(1): the relevant date is the tort,
    not its case filing date. -/
def personalInjury2022Art24 (tortDate : Nat) : Bool :=
  decide (personalInjuryRevisionEffective ≤ tortDate)

theorem personalInjury2022Art24_iff (tortDate : Nat) :
    personalInjury2022Art24 tortDate = true ↔ personalInjuryRevisionEffective ≤ tortDate := by
  simp [personalInjury2022Art24]

theorem earlyAcceptPendingTrafficDiffers :
    constructionIIArt23 20260629 = false ∧ trafficIIArt12 none = true := by decide

theorem cutoffFirstInstanceAndFinality :
    constructionIIArt23 20260630 = true ∧
    trafficIIArt12 (some 20260629) = false ∧ trafficIIArt12 (some 20260630) = true := by
  decide

theorem temporalFactsAndRetrialBoundaries :
    ordinaryTimeBasis 20201230 20201231 none false = .priorLaw ∧
    ordinaryTimeBasis 20201230 20210101 none false = .civilCode ∧
    ordinaryTimeBasis 20210101 20210101 none false = .civilCode ∧
    ordinaryTimeBasis 20201230 20201230 (some 20201231) true = .priorLaw ∧
    ordinaryTimeBasis 20210102 20210105 (some 20201231) false = .needsReview ∧
    ordinaryTimeBasis 20201230 20201231 none true = .needsReview ∧
    ordinaryTimeBasis 20210102 20210101 none false = .needsReview := by decide

theorem injuryRevisionUsesTortDate :
    personalInjury2022Art24 20220430 = false ∧
    personalInjury2022Art24 20220501 = true := by decide

end CnLaw.Semantics.CivilProcedureAndCompensation
