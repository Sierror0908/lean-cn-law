import Std

/-! # Cross-province basic pension benefit location

State Council General Office document No. 66 of 2009, Articles 5 and 6.
Article 5 models the placement of an existing relationship on an in-scope move,
not the processing of a transfer or the classification of an existing account.
Article 6 takes a verified, normalized history of ordinary relationships.
-/

namespace CnLaw.Semantics.PensionBenefitLocation

/-- Abstract identifiers for provinces, autonomous regions and municipalities. -/
abbrev Province := Nat

inductive AgeBand where
  | male
  | female
  deriving DecidableEq

def temporaryAgeMonths : AgeBand → Nat
  | .male => 50 * 12
  | .female => 40 * 12

structure Move where
  /-- Verified household registration at this cross-province enrollment. -/
  householdAtEnrollment : Province
  original : Province
  destination : Province
  crossProvince : original ≠ destination
  ageBand : AgeBand
  /-- Verified completed age in whole months at that same enrollment. -/
  completedAgeMonthsAtEnrollment : Nat
  /-- All Article 5(3) conditions verified: approval by the competent authority at the
  required level, employment with the receiving employer, and basic pension contributions. -/
  approvedTransferException : Bool

inductive Placement where
  | transfer
  | retainWithTemporary
  deriving DecidableEq, Repr

/-- Article 5 classification for a verified move to insured employment. At a non-household
destination this covers new enrollment without a pre-existing ordinary relationship there. -/
def placement (m : Move) : Placement :=
  if m.destination = m.householdAtEnrollment ∨ m.approvedTransferException = true ∨
      m.completedAgeMonthsAtEnrollment < temporaryAgeMonths m.ageBand then
    .transfer
  else .retainWithTemporary

def relationshipAfterMove (m : Move) : Province :=
  match placement m with
  | .transfer => m.destination
  | .retainWithTemporary => m.original

theorem placement_at_household (m : Move) (h : m.destination = m.householdAtEnrollment) :
    placement m = .transfer := by
  simp [placement, h]

theorem placement_for_approved_transfer (m : Move) (h : m.approvedTransferException = true) :
    placement m = .transfer := by
  simp [placement, h]

theorem placement_retains_iff (m : Move) :
    placement m = .retainWithTemporary ↔
      m.destination ≠ m.householdAtEnrollment ∧ m.approvedTransferException = false ∧
        temporaryAgeMonths m.ageBand ≤ m.completedAgeMonthsAtEnrollment := by
  simp [placement, ite_eq_right_iff, not_or, Nat.not_lt]

theorem placement_age_boundary (m : Move) (h : m.destination ≠ m.householdAtEnrollment)
    (exception : m.approvedTransferException = false) :
    placement { m with completedAgeMonthsAtEnrollment := temporaryAgeMonths m.ageBand - 1 } = .transfer ∧
    placement { m with completedAgeMonthsAtEnrollment := temporaryAgeMonths m.ageBand } =
      .retainWithTemporary := by
  cases m.ageBand <;> simp_all [placement, temporaryAgeMonths]

theorem temporary_keeps_original (m : Move) (h : placement m = .retainWithTemporary) :
    relationshipAfterMove m = m.original ∧ relationshipAfterMove m ≠ m.destination := by
  simp [relationshipAfterMove, h, m.crossProvince]

theorem transfer_moves_relationship (m : Move) (h : placement m = .transfer) :
    relationshipAfterMove m = m.destination := by
  simp [relationshipAfterMove, h]

def tenYearMonths : Nat := 10 * 12

structure ProvinceMonths where
  province : Province
  /-- Credited contribution months, including deemed periods where legally credited. -/
  months : Nat
  deriving DecidableEq, Repr

/-- The current ordinary relationship need not be at the latest place of work.
Former ordinary relationship provinces are in most-recent-first order, by their
last ordinary participation. Each province has one cumulative total. Provinces
with only a temporary account are not candidates and do not enter this list. -/
structure Claim where
  qualifies : Bool
  /-- Verified household registration at the age when benefit eligibility was reached. -/
  householdAtEligibilityAge : Province
  current : ProvinceMonths
  formerNewestFirst : List ProvinceMonths

/-- Province identity, not equality of rows, determines what counts as a duplicate. -/
def Claim.uniqueProvinces (c : Claim) : Prop :=
  (c.current.province :: c.formerNewestFirst.map ProvinceMonths.province).Nodup

instance (c : Claim) : Decidable c.uniqueProvinces :=
  inferInstanceAs (Decidable ((c.current.province :: c.formerNewestFirst.map
    ProvinceMonths.province).Nodup))

inductive Decision where
  | householdRelationship (province : Province)
  | currentTenYears (province : Province)
  | formerTenYears (record : ProvinceMonths)
  | householdFallback (province : Province)
  | temporaryOnlyConsolidation (province : Province)
  deriving DecidableEq, Repr

def Decision.province : Decision → Province
  | .householdRelationship p | .currentTenYears p | .householdFallback p => p
  | .temporaryOnlyConsolidation p => p
  | .formerTenYears r => r.province

private def recentQualified (rs : List ProvinceMonths) : Option ProvinceMonths :=
  rs.find? (fun r => decide (tenYearMonths ≤ r.months))

/-- Article 6, after verifying pension eligibility. Inputs containing duplicate
ordinary provinces are rejected rather than searched as if they were normalized. -/
def resolve (c : Claim) : Option Decision :=
  if c.qualifies = true ∧ c.uniqueProvinces then
    if c.current.province = c.householdAtEligibilityAge then
      some (.householdRelationship c.householdAtEligibilityAge)
    else if tenYearMonths ≤ c.current.months then
      some (.currentTenYears c.current.province)
    else
      match recentQualified c.formerNewestFirst with
      | some r => some (.formerTenYears r)
      | none => some (.householdFallback c.householdAtEligibilityAge)
  else none

theorem resolve_none_iff (c : Claim) :
    resolve c = none ↔ c.qualifies = false ∨ ¬ c.uniqueProvinces := by
  cases hq : c.qualifies
  · simp [resolve, hq]
  · by_cases hu : c.uniqueProvinces
    · by_cases hh : c.current.province = c.householdAtEligibilityAge
      · simp [resolve, hq, hu, hh]
      · by_cases hm : tenYearMonths ≤ c.current.months
        · simp [resolve, hq, hu, hh, hm]
        · cases h : recentQualified c.formerNewestFirst <;> simp [resolve, hq, hu, hh, hm, h]
    · simp [resolve, hq, hu]

theorem resolve_household (c : Claim) (hq : c.qualifies = true) (hu : c.uniqueProvinces)
    (hh : c.current.province = c.householdAtEligibilityAge) :
    resolve c = some (.householdRelationship c.householdAtEligibilityAge) := by
  simp [resolve, hq, hu, hh]

theorem resolve_current (c : Claim) (hq : c.qualifies = true) (hu : c.uniqueProvinces)
    (hh : c.current.province ≠ c.householdAtEligibilityAge) (hm : tenYearMonths ≤ c.current.months) :
    resolve c = some (.currentTenYears c.current.province) := by
  simp [resolve, hq, hu, hh, hm]

/-- Every skipped record is newer than the selected record and below the threshold.
No constraint is placed on older records, even if they have more credited months. -/
theorem resolve_former_iff (c : Claim) (hq : c.qualifies = true) (hu : c.uniqueProvinces)
    (hh : c.current.province ≠ c.householdAtEligibilityAge) (hm : c.current.months < tenYearMonths)
    (r : ProvinceMonths) :
    resolve c = some (.formerTenYears r) ↔
      tenYearMonths ≤ r.months ∧ ∃ newer older,
        c.formerNewestFirst = newer ++ r :: older ∧
          ∀ s ∈ newer, s.months < tenYearMonths := by
  simp only [resolve, hq, hu, hh, Nat.not_le.mpr hm, and_self, ↓reduceIte]
  have selected :
      (match recentQualified c.formerNewestFirst with
        | some s => some (.formerTenYears s : Decision)
        | none => some (.householdFallback c.householdAtEligibilityAge)) = some (.formerTenYears r) ↔
      recentQualified c.formerNewestFirst = some r := by
    cases recentQualified c.formerNewestFirst <;> simp
  rw [selected, recentQualified, List.find?_eq_some_iff_append]
  simp [Nat.not_le]

theorem resolve_fallback_iff (c : Claim) (hq : c.qualifies = true) (hu : c.uniqueProvinces)
    (hh : c.current.province ≠ c.householdAtEligibilityAge) :
    resolve c = some (.householdFallback c.householdAtEligibilityAge) ↔
      c.current.months < tenYearMonths ∧ ∀ r ∈ c.formerNewestFirst, r.months < tenYearMonths := by
  by_cases hm : tenYearMonths ≤ c.current.months
  · simp [resolve, hq, hu, hh, hm, Nat.not_lt.mpr hm]
  · have noFormer : recentQualified c.formerNewestFirst = none ↔
        ∀ r ∈ c.formerNewestFirst, r.months < tenYearMonths := by
      simp [recentQualified, Nat.not_le]
    simp only [resolve, hq, hu, hh, hm, and_self, ↓reduceIte, Nat.lt_of_not_ge hm, true_and,
      ← noFormer]
    cases recentQualified c.formerNewestFirst <;> simp

/-- With the same valid history, 119 months sends the claim back to the first
qualified former province, and 120 months gives priority to the current province. -/
theorem current_119_120 (c : Claim) (hq : c.qualifies = true) (hu : c.uniqueProvinces)
    (hh : c.current.province ≠ c.householdAtEligibilityAge) (r : ProvinceMonths)
    (qualified : tenYearMonths ≤ r.months)
    (nearest : ∃ newer older, c.formerNewestFirst = newer ++ r :: older ∧
      ∀ s ∈ newer, s.months < tenYearMonths) :
    resolve { c with current := { c.current with months := 119 } } = some (.formerTenYears r) ∧
    resolve { c with current := { c.current with months := 120 } } =
      some (.currentTenYears c.current.province) := by
  constructor
  · exact (resolve_former_iff { c with current := { c.current with months := 119 } }
      hq hu hh (show 119 < tenYearMonths by decide) r).2 ⟨qualified, nearest⟩
  · exact resolve_current { c with current := { c.current with months := 120 } }
      hq hu hh (show tenYearMonths ≤ 120 by decide)

/-- A sub-threshold current relationship with no former relationship falls back to
the household province, which need not have an existing contribution record. -/
theorem resolve_empty_history (c : Claim) (hq : c.qualifies = true)
    (hh : c.current.province ≠ c.householdAtEligibilityAge) (hm : c.current.months < tenYearMonths)
    (he : c.formerNewestFirst = []) :
    resolve c = some (.householdFallback c.householdAtEligibilityAge) := by
  simp [resolve, hq, hh, he, Claim.uniqueProvinces, Nat.not_le.mpr hm, recentQualified]

/-- Verified status at eligibility. Check whether a temporary account has
already converted to an ordinary relationship before supplying this evidence. -/
inductive RelationshipEvidence where
  | ordinary (current : ProvinceMonths) (formerNewestFirst : List ProvinceMonths)
  /-- Verified absence of an ordinary relationship, with at least one temporary account. -/
  | temporaryOnly (firstAccountProvince : Province) (otherAccountProvinces : List Province)
  | unverified

structure BenefitClaim where
  qualifies : Bool
  /-- The verified household province at the age when eligibility was reached. -/
  householdAtEligibilityAge : Option Province
  /-- Filing snapshot for comparison only. It never substitutes for the eligibility snapshot. -/
  householdAtFiling : Option Province
  relationship : RelationshipEvidence

/-- Apply the 2010 Opinions IV and V alongside Article 6 of the Interim Measures.
This does not cover the pre-2010 transfer exception in the Opinions VII. -/
def resolveBenefit (c : BenefitClaim) : Option Decision :=
  match c.qualifies, c.householdAtEligibilityAge, c.relationship with
  | true, some h, .ordinary current former => resolve ⟨true, h, current, former⟩
  | true, some h, .temporaryOnly _ _ => some (.temporaryOnlyConsolidation h)
  | _, _, _ => none

theorem resolveBenefit_ordinary (h : Province) (filing : Option Province)
    (current : ProvinceMonths) (former : List ProvinceMonths) :
    resolveBenefit ⟨true, some h, filing, .ordinary current former⟩ =
      resolve ⟨true, h, current, former⟩ := rfl

theorem resolveBenefit_temporaryOnly (h first : Province) (filing : Option Province)
    (others : List Province) :
    resolveBenefit ⟨true, some h, filing, .temporaryOnly first others⟩ =
      some (.temporaryOnlyConsolidation h) := rfl

theorem resolveBenefit_unverified_relationship (qualifies : Bool) (atAge filing : Option Province) :
    resolveBenefit ⟨qualifies, atAge, filing, .unverified⟩ = none := by
  cases qualifies <;> cases atAge <;> rfl

theorem resolveBenefit_missing_eligibility_household (qualifies : Bool) (filing : Option Province)
    (evidence : RelationshipEvidence) :
    resolveBenefit ⟨qualifies, none, filing, evidence⟩ = none := by
  cases qualifies <;> rfl

theorem resolveBenefit_unconfirmed_eligibility (atAge filing : Option Province)
    (evidence : RelationshipEvidence) :
    resolveBenefit ⟨false, atAge, filing, evidence⟩ = none := rfl

theorem resolveBenefit_ignores_filing_household (c : BenefitClaim) (later : Option Province) :
    resolveBenefit { c with householdAtFiling := later } = resolveBenefit c := rfl

def temporaryOnlyExample : BenefitClaim :=
  ⟨true, some 0, some 0, .temporaryOnly 2 [3]⟩

def movedHouseholdExample : BenefitClaim :=
  ⟨true, some 0, some 3, .ordinary ⟨3, 119⟩ [⟨2, 120⟩]⟩

theorem temporaryOnlyExample_chooses_h :
    resolveBenefit temporaryOnlyExample = some (.temporaryOnlyConsolidation 0) := by decide

theorem movedHouseholdExample_chooses_b :
    resolveBenefit movedHouseholdExample = some (.formerTenYears ⟨2, 120⟩) := by decide

/-- Issue #301: A=1, B=2, C=3, household=0. -/
def abcClaim (cMonths : Nat) : Claim :=
  ⟨true, 0, ⟨3, cMonths⟩, [⟨2, 120⟩, ⟨1, 180⟩]⟩

theorem abc_chooses_b_then_c :
    resolve (abcClaim 119) = some (.formerTenYears ⟨2, 120⟩) ∧
    resolve (abcClaim 120) = some (.currentTenYears 3) := by decide

example :
    resolve ⟨true, 0, ⟨0, 0⟩, [⟨1, 180⟩]⟩ = some (.householdRelationship 0) := by decide

example :
    resolve ⟨true, 0, ⟨3, 119⟩, [⟨2, 119⟩, ⟨1, 119⟩]⟩ = some (.householdFallback 0) := by decide

example :
    resolve ⟨true, 0, ⟨3, 119⟩, [⟨3, 120⟩]⟩ = none := by decide

-- The new job is in C, but a temporary account there leaves the current relationship in B.
example :
    let m : Move := ⟨0, 2, 3, by decide, .male, 600, false⟩
    resolve ⟨true, 0, ⟨relationshipAfterMove m, 120⟩, [⟨1, 180⟩]⟩ =
      some (.currentTenYears 2) := by decide

end CnLaw.Semantics.PensionBenefitLocation
