import CnLaw.Semantics.CivilCommercial.JudicialInterpretations.TemporalEffect

/-!
法释〔2026〕12号第10条及第23条。条文见 `corpus/construction_contract_interp2.md`。
一审受理日为已经核实的 YYYYMMDD 键。固定总价、质量、约定、协商结果、计价口径及
法院是否选用比例法均由案件事实给出。金额输入单位为分，结果保留精确分值。
-/

namespace CnLaw.Semantics.ConstructionTerminationPrice

open CnLaw.Semantics.CivilProcedureAndCompensation (constructionIIArt23)

/-- 已施工部分价款的两种合意须分别识别。约定包括适用于该部分的补充协议。
只有确认无约定且不能协商一致，才进入法院选择比例法的分支。 -/
inductive Settlement where
  | priorTerms
  | negotiated
  | noTermsAndNegotiationFailed
  | unresolved
  deriving DecidableEq, Repr

structure CaseFacts where
  acceptedFirstInstance : Option Nat := none
  fixedPriceContract : Option Bool := none
  terminated : Option Bool := none
  conformingWork : Option Bool := none
  settlement : Settlement := .unresolved
  courtChoseRatio : Option Bool := none
  deriving Repr

structure ReferencePrices where
  completedFen : Nat
  wholeFen : Nat
  deriving Repr

structure PricingFacts where
  fixedTotalFen : Option Nat := none
  /-- 已按合同订立时适用的工程所在地计价标准、方法或工程建设领域相关规范
  核实两项参考价口径可比，由案件事实录入。 -/
  comparableBasis : Option Bool := none
  referencePrices : Option ReferencePrices := none
  deriving Repr

/-- `numerator / denominator` 为精确金额，单位为分。 -/
structure ExactFen where
  numerator : Nat
  denominator : Nat
  positive : 0 < denominator
  deriving DecidableEq, Repr

/-- 将已核实的比例乘合同固定总价。一般从参考价计算比例，案例回放也可
直接录入已经公开采纳的比例。0% 与 100% 是算术边界。 -/
def priceByRatio (fixedTotal part whole : Nat) : Option ExactFen :=
  if h : 0 < whole ∧ part ≤ whole then
    some ⟨fixedTotal * part, whole, h.1⟩
  else none

inductive Decision where
  | outsideTemporalScope
  | outsideSubstantiveScope
  | priorTerms
  | negotiated
  | courtDidNotChooseRatio
  | needsCaseFacts
  | needsPricingFacts
  | incomparableBasis
  | invalidRatio
  | priced (amount : ExactFen)
  deriving DecidableEq, Repr

private def assessPricing (p : PricingFacts) : Decision :=
  match p.comparableBasis, p.fixedTotalFen, p.referencePrices with
  | some false, _, _ => .incomparableBasis
  | some true, some fixedTotal, some refs =>
    match priceByRatio fixedTotal refs.completedFen refs.wholeFen with
    | some amount => .priced amount
    | none => .invalidRatio
  | _, _, _ => .needsPricingFacts

/-- 调用方须先核实案件属于建设工程施工合同纠纷，并区分一审受理日与合同订立日。 -/
def art10 (f : CaseFacts) (p : PricingFacts) : Decision :=
  match f.acceptedFirstInstance with
  | none => .needsCaseFacts
  | some day =>
    if !constructionIIArt23 day then .outsideTemporalScope
    else
      if f.fixedPriceContract = some false ∨ f.terminated = some false ∨
          f.conformingWork = some false then .outsideSubstantiveScope
      else if f.fixedPriceContract = some true ∧ f.terminated = some true ∧
          f.conformingWork = some true then
        match f.settlement with
        | .priorTerms => .priorTerms
        | .negotiated => .negotiated
        | .unresolved => .needsCaseFacts
        | .noTermsAndNegotiationFailed =>
          match f.courtChoseRatio with
          | none => .needsCaseFacts
          | some false => .courtDidNotChooseRatio
          | some true => assessPricing p
      else .needsCaseFacts

theorem priceByRatio_invalid_iff (fixedTotal part whole : Nat) :
    priceByRatio fixedTotal part whole = none ↔ whole = 0 ∨ whole < part := by
  by_cases h : 0 < whole ∧ part ≤ whole <;> simp [priceByRatio, h] <;> omega

theorem priceByRatio_exact {fixedTotal part whole : Nat} {amount : ExactFen}
    (h : priceByRatio fixedTotal part whole = some amount) :
    amount.numerator = fixedTotal * part ∧ amount.denominator = whole ∧ part ≤ whole := by
  by_cases valid : 0 < whole ∧ part ≤ whole
  · simp [priceByRatio, valid] at h
    subst amount
    exact ⟨rfl, rfl, valid.2⟩
  · simp [priceByRatio, valid] at h

/-- 将 0 ≤ 金额 ≤ 合同固定总价 两侧乘以正分母。 -/
theorem priceByRatio_bounds {fixedTotal part whole : Nat} {amount : ExactFen}
    (h : priceByRatio fixedTotal part whole = some amount) :
    0 ≤ amount.numerator ∧ amount.numerator ≤ fixedTotal * amount.denominator := by
  obtain ⟨num, den, partLe⟩ := priceByRatio_exact h
  exact ⟨Nat.zero_le _, by rw [num, den]; exact Nat.mul_le_mul_left _ partLe⟩

theorem priceByRatio_boundary (fixedTotal whole : Nat) (positive : 0 < whole) :
    priceByRatio fixedTotal 0 whole = some ⟨0, whole, positive⟩ ∧
    priceByRatio fixedTotal whole whole = some ⟨fixedTotal * whole, whole, positive⟩ := by
  simp [priceByRatio, positive]

theorem priceByRatio_part_mono {fixedTotal low high whole : Nat} {a b : ExactFen}
    (ordered : low ≤ high) (ha : priceByRatio fixedTotal low whole = some a)
    (hb : priceByRatio fixedTotal high whole = some b) :
    a.denominator = b.denominator ∧ a.numerator ≤ b.numerator := by
  obtain ⟨an, ad, _⟩ := priceByRatio_exact ha
  obtain ⟨bn, bd, _⟩ := priceByRatio_exact hb
  exact ⟨ad.trans bd.symm, by rw [an, bn]; exact Nat.mul_le_mul_left _ ordered⟩

theorem priceByRatio_fixedTotal_mono {low high part whole : Nat} {a b : ExactFen}
    (ordered : low ≤ high) (ha : priceByRatio low part whole = some a)
    (hb : priceByRatio high part whole = some b) :
    a.denominator = b.denominator ∧ a.numerator ≤ b.numerator := by
  obtain ⟨an, ad, _⟩ := priceByRatio_exact ha
  obtain ⟨bn, bd, _⟩ := priceByRatio_exact hb
  exact ⟨ad.trans bd.symm, by rw [an, bn]; exact Nat.mul_le_mul_right _ ordered⟩

/-- 固定合同总价和已施工部分参考价，参考总价增大时比例法金额不增。 -/
theorem priceByRatio_whole_antitone {fixedTotal part low high : Nat} {a b : ExactFen}
    (ordered : low ≤ high) (ha : priceByRatio fixedTotal part low = some a)
    (hb : priceByRatio fixedTotal part high = some b) :
    b.numerator * a.denominator ≤ a.numerator * b.denominator := by
  obtain ⟨an, ad, _⟩ := priceByRatio_exact ha
  obtain ⟨bn, bd, _⟩ := priceByRatio_exact hb
  rw [an, ad, bn, bd]
  exact Nat.mul_le_mul_left _ ordered

theorem art10_before_effective (f : CaseFacts) (p : PricingFacts) (day : Nat)
    (accepted : f.acceptedFirstInstance = some day) (early : constructionIIArt23 day = false) :
    art10 f p = .outsideTemporalScope := by
  simp [art10, accepted, early]

theorem art10_missing_first_instance (f : CaseFacts) (p : PricingFacts)
    (missing : f.acceptedFirstInstance = none) : art10 f p = .needsCaseFacts := by
  simp [art10, missing]

theorem art10_substantive_barriers (f : CaseFacts) (p : PricingFacts) (day : Nat)
    (accepted : f.acceptedFirstInstance = some day) (effective : constructionIIArt23 day = true)
    (excluded : f.fixedPriceContract = some false ∨ f.terminated = some false ∨
      f.conformingWork = some false) :
    art10 f p = .outsideSubstantiveScope := by
  simp [art10, accepted, effective, excluded]

theorem art10_substantive_facts_needed (f : CaseFacts) (p : PricingFacts) (day : Nat)
    (accepted : f.acceptedFirstInstance = some day) (effective : constructionIIArt23 day = true)
    (notExcluded : ¬ (f.fixedPriceContract = some false ∨ f.terminated = some false ∨
      f.conformingWork = some false))
    (notConfirmed : ¬ (f.fixedPriceContract = some true ∧ f.terminated = some true ∧
      f.conformingWork = some true)) :
    art10 f p = .needsCaseFacts := by
  simp [art10, accepted, effective, notExcluded, notConfirmed]

theorem art10_settlement_facts_needed (day : Nat) (h : constructionIIArt23 day = true)
    (courtChoice : Option Bool) (p : PricingFacts) :
    art10 ⟨some day, some true, some true, some true, .unresolved, courtChoice⟩ p =
      .needsCaseFacts := by
  simp [art10, h]

theorem art10_pricing_path (day : Nat) (h : constructionIIArt23 day = true)
    (fixedTotal : Nat) (refs : ReferencePrices) (amount : ExactFen) :
    art10 ⟨some day, some true, some true, some true, .noTermsAndNegotiationFailed, some true⟩
        ⟨some fixedTotal, some true, some refs⟩ = .priced amount ↔
      priceByRatio fixedTotal refs.completedFen refs.wholeFen = some amount := by
  simp [art10, h, assessPricing]
  cases priceByRatio fixedTotal refs.completedFen refs.wholeFen <;> simp

theorem art10_invalid_ratio_iff (day : Nat) (h : constructionIIArt23 day = true)
    (fixedTotal : Nat) (refs : ReferencePrices) :
    art10 ⟨some day, some true, some true, some true, .noTermsAndNegotiationFailed, some true⟩
        ⟨some fixedTotal, some true, some refs⟩ = .invalidRatio ↔
      refs.wholeFen = 0 ∨ refs.wholeFen < refs.completedFen := by
  rw [← priceByRatio_invalid_iff fixedTotal refs.completedFen refs.wholeFen]
  simp [art10, h, assessPricing]
  cases priceByRatio fixedTotal refs.completedFen refs.wholeFen <;> simp

theorem art10_agreement_controls (day : Nat) (h : constructionIIArt23 day = true)
    (courtChoice : Option Bool) (p : PricingFacts) :
    art10 ⟨some day, some true, some true, some true, .priorTerms, courtChoice⟩ p = .priorTerms ∧
    art10 ⟨some day, some true, some true, some true, .negotiated, courtChoice⟩ p = .negotiated := by
  simp [art10, h]

theorem art10_court_choice_required (day : Nat) (h : constructionIIArt23 day = true)
    (p : PricingFacts) :
    art10 ⟨some day, some true, some true, some true, .noTermsAndNegotiationFailed, none⟩ p =
      .needsCaseFacts ∧
    art10 ⟨some day, some true, some true, some true, .noTermsAndNegotiationFailed, some false⟩ p =
      .courtDidNotChooseRatio := by
  simp [art10, h]

theorem art10_pricing_evidence (day : Nat) (h : constructionIIArt23 day = true)
    (p : PricingFacts) :
    let f : CaseFacts :=
      ⟨some day, some true, some true, some true, .noTermsAndNegotiationFailed, some true⟩
    (p.comparableBasis = some false → art10 f p = .incomparableBasis) ∧
    (p.comparableBasis ≠ some false →
      (p.comparableBasis = none ∨ p.fixedTotalFen = none ∨ p.referencePrices = none) →
        art10 f p = .needsPricingFacts) := by
  dsimp only
  constructor
  · intro incomparable
    simp [art10, h, assessPricing, incomparable]
  · intro notIncomparable missing
    rcases p with ⟨fixedTotal, comparable, refs⟩
    cases comparable with
    | none => simp [art10, h, assessPricing]
    | some basis =>
      cases basis
      · exact False.elim (notIncomparable rfl)
      · cases fixedTotal <;> cases refs <;>
          simp [art10, h, assessPricing] at missing ⊢

end CnLaw.Semantics.ConstructionTerminationPrice
