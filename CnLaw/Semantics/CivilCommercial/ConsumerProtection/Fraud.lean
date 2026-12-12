/-!
# Consumer Rights Protection Law Art. 55(1), Implementing Regulations Art. 49

Amounts are integer fen. `additionalFen` calculates additional compensation only,
not a refund or total recovery. The arithmetic at zero is not an entitlement.
The decision interface covers a single paid transaction with a positive,
independently established statutory price/fee base. It does not aggregate claims,
allocate discounts, identify fraud, or apply special-law remedies (e.g. food safety).
`Facts` contains external legal/factual determinations; `none` means unresolved.
Regulations Art. 49 applies from 2024-07-01; earlier facts require separate analysis.
Farmers' production-input claims under Art. 62, free goods, Art. 55(2), refund,
interest and litigation costs are outside this bounded calculation.
-/
namespace CnLaw.Semantics.ConsumerFraud

/-- Art. 55(1): additional compensation, in fen; all eligibility checked separately. -/
def additionalFen (priceFen : Nat) : Nat := max (3 * priceFen) 50000

theorem additional_floor (p : Nat) : 50000 ≤ additionalFen p := by
  unfold additionalFen
  omega

theorem additional_triple_lower_bound (p : Nat) : 3 * p ≤ additionalFen p := by
  unfold additionalFen
  omega

/-- Exact integer-fen threshold: there is no integer price whose triple is 50000. -/
theorem additional_floor_iff (p : Nat) : additionalFen p = 50000 ↔ p ≤ 16666 := by
  unfold additionalFen
  omega

theorem additional_triple_iff (p : Nat) : additionalFen p = 3 * p ↔ 16667 ≤ p := by
  unfold additionalFen
  omega

theorem additional_monotone (a b : Nat) (h : a ≤ b) :
    additionalFen a ≤ additionalFen b := by
  unfold additionalFen
  omega

/-- One fen of additional price increases this amount by at most three fen. -/
theorem additional_one_fen_bound (p : Nat) :
    additionalFen p ≤ additionalFen (p + 1) ∧
    additionalFen (p + 1) ≤ additionalFen p + 3 := by
  unfold additionalFen
  omega

theorem additional_threshold_examples :
    additionalFen 16666 = 50000 ∧ additionalFen 16667 = 50001 := by decide

/-- Complete externally established facts for this limited rule. No inference from price. -/
structure Facts where
  consumerTransaction : Bool
  operatorFraud : Bool
  requested : Bool
  specialLaw : Bool
  /-- Art. 49(2): abusive compensation extraction / extortion has been established. -/
  abusiveClaim : Bool
  /-- Art. 49(1): the asserted basis for THIS claim is solely a defect in labels, instructions,
      promotional materials, etc.; false if independent fraud is asserted. -/
  soleMaterialDefectBasis : Bool
  qualityUnaffected : Bool
  nonMisleading : Bool
  deriving Repr, DecidableEq

/-- The material defect exception requires BOTH substantive safeguards. -/
def benignDefect (f : Facts) : Bool :=
  f.soleMaterialDefectBasis && f.qualityUnaffected && f.nonMisleading

theorem benign_defect_iff (f : Facts) :
    benignDefect f = true ↔
      f.soleMaterialDefectBasis = true ∧ f.qualityUnaffected = true ∧ f.nonMisleading = true := by
  simp [benignDefect, Bool.and_eq_true, and_assoc]

/-- An unrelated harmless label defect cannot exclude an independently based fraud claim. -/
theorem independent_basis_not_benign (f : Facts) (h : f.soleMaterialDefectBasis = false) :
    benignDefect f = false := by simp [benignDefect, h]

inductive Outcome where
  | outsideScope
  | notRequested
  | specialLaw
  | excluded
  | award (additionalFen : Nat)
  deriving Repr, DecidableEq

/-- Rule dispatch. `none` facts, or a missing/zero base in an otherwise eligible
    paid-transaction claim, stay unresolved. Non-award outcomes concern this rule only. -/
def evaluate (facts : Option Facts) (priceFen : Option Nat) : Option Outcome := do
  let f ← facts
  if !f.consumerTransaction then return .outsideScope
  if f.specialLaw then return .specialLaw
  if f.abusiveClaim || benignDefect f then return .excluded
  if !f.operatorFraud then return .outsideScope
  if !f.requested then return .notRequested
  let p ← priceFen
  if p = 0 then none else some (.award (additionalFen p))

/-- Explicit sufficient and necessary eligibility for the bounded default rule. -/
def Eligible (f : Facts) : Prop :=
  f.consumerTransaction = true ∧ f.specialLaw = false ∧
  f.abusiveClaim = false ∧ benignDefect f = false ∧
  f.operatorFraud = true ∧ f.requested = true

theorem evaluate_unknown_facts (p : Option Nat) : evaluate none p = none := by rfl

theorem evaluate_eligible (f : Facts) (h : Eligible f) (p : Nat) (hp : 0 < p) :
    evaluate (some f) (some p) = some (.award (additionalFen p)) := by
  rcases h with ⟨hc, hs, ha, hb, hf, hr⟩
  simp [evaluate, hc, hs, ha, hb, hf, hr, Nat.ne_of_gt hp]

theorem evaluate_eligible_missing_base (f : Facts) (h : Eligible f) :
    evaluate (some f) none = none ∧ evaluate (some f) (some 0) = none := by
  rcases h with ⟨hc, hs, ha, hb, hf, hr⟩
  simp [evaluate, hc, hs, ha, hb, hf, hr]

/-- Awards cannot bypass any eligibility check or the positive-base guard. -/
theorem evaluate_award_iff (f : Facts) (p amount : Nat) :
    evaluate (some f) (some p) = some (.award amount) ↔
      Eligible f ∧ 0 < p ∧ amount = additionalFen p := by
  cases hc : f.consumerTransaction <;> cases hs : f.specialLaw <;>
    cases ha : f.abusiveClaim <;> cases hb : benignDefect f <;>
    cases hf : f.operatorFraud <;> cases hr : f.requested <;>
    simp [evaluate, Eligible, hc, hs, ha, hb, hf, hr] <;> omega

/-- Complete classification of unresolved results for known facts. -/
theorem evaluate_none_iff (f : Facts) (p : Option Nat) :
    evaluate (some f) p = none ↔ Eligible f ∧ (p = none ∨ p = some 0) := by
  cases hc : f.consumerTransaction <;> cases hs : f.specialLaw <;>
    cases ha : f.abusiveClaim <;> cases hb : benignDefect f <;>
    cases hf : f.operatorFraud <;> cases hr : f.requested <;>
    cases p <;> simp [evaluate, Eligible, hc, hs, ha, hb, hf, hr]

theorem evaluate_nonconsumer (f : Facts) (h : f.consumerTransaction = false) (p : Option Nat) :
    evaluate (some f) p = some .outsideScope := by simp [evaluate, h]

theorem evaluate_special_law (f : Facts) (hc : f.consumerTransaction = true)
    (hs : f.specialLaw = true) (p : Option Nat) :
    evaluate (some f) p = some .specialLaw := by simp [evaluate, hc, hs]

theorem evaluate_excluded (f : Facts) (hc : f.consumerTransaction = true)
    (hs : f.specialLaw = false) (he : f.abusiveClaim = true ∨ benignDefect f = true)
    (p : Option Nat) : evaluate (some f) p = some .excluded := by
  rcases he with h | h <;> simp [evaluate, hc, hs, h]

theorem evaluate_no_fraud (f : Facts) (hc : f.consumerTransaction = true)
    (hs : f.specialLaw = false) (ha : f.abusiveClaim = false)
    (hb : benignDefect f = false) (hf : f.operatorFraud = false) (p : Option Nat) :
    evaluate (some f) p = some .outsideScope := by simp [evaluate, hc, hs, ha, hb, hf]

theorem evaluate_not_requested (f : Facts) (hc : f.consumerTransaction = true)
    (hs : f.specialLaw = false) (ha : f.abusiveClaim = false)
    (hb : benignDefect f = false) (hf : f.operatorFraud = true)
    (hr : f.requested = false) (p : Option Nat) :
    evaluate (some f) p = some .notRequested := by simp [evaluate, hc, hs, ha, hb, hf, hr]

/-- An inhabited eligible case, not merely a conditional claim over impossible premises. -/
def ordinaryClaim : Facts := ⟨true, true, true, false, false, false, true, true⟩

theorem acceptance_examples :
    evaluate (some ordinaryClaim) (some 16666) = some (.award 50000) ∧
    evaluate (some ordinaryClaim) (some 16667) = some (.award 50001) ∧
    evaluate (some ordinaryClaim) (some 1) = some (.award 50000) ∧
    evaluate (some ordinaryClaim) (some 0) = none ∧
    evaluate (some { ordinaryClaim with soleMaterialDefectBasis := true }) (some 16667) = some .excluded ∧
    evaluate (some { ordinaryClaim with soleMaterialDefectBasis := true, nonMisleading := false })
      (some 16667) = some (.award 50001) ∧
    evaluate (some { ordinaryClaim with abusiveClaim := true }) (some 16667) = some .excluded := by decide

/-- The same transaction may contain an unrelated harmless label typo. When the
    asserted fraud has an independent basis (e.g. false quantity), the exception
    does not suppress that claim. Its consumer/fraud/base facts remain external. -/
theorem independent_fraud_with_unrelated_typo :
    evaluate (some { ordinaryClaim with soleMaterialDefectBasis := false, qualityUnaffected := true, nonMisleading := true }) (some 16667) =
        some (.award 50001) := by decide

end CnLaw.Semantics.ConsumerFraud
