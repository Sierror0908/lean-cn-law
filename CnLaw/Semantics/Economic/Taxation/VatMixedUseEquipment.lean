/-!
增值税法实施条例第二十五条；财政部 税务总局公告2026年第15号附件
第一至四、六、九（一）、十、十一条。仅作购进环节可抵扣额及后续规则分流。
-/
namespace CnLaw.Semantics.VatMixedUseEquipment

/-- A caller-verified use coexisting with general-method use at acquisition. -/
inductive DisallowedUse where
  | simplified | exempt | nondeductibleNontaxable | collectiveWelfare | personalConsumption
  deriving Repr, DecidableEq

structure Input where
  ordinaryGeneralTaxpayer : Bool
  /-- Single directly purchased qualifying fixed asset, not an integral component,
      lease, conversion, capital improvement, or subsequent-use event. -/
  directStandaloneEquipmentAtPurchase : Bool
  /-- Both transaction year and statutory accounting recognition start year, not invoice year. -/
  purchaseYear : Nat
  requiredAccountingStartYear : Nat
  generalMethodUse : Bool
  /-- Witness of at least one of the five uses, not an exhaustive inventory. -/
  disallowedUse : Option DisallowedUse
  /-- Original accounting entry value of this one asset; not invoice gross or input tax. -/
  originalBookFen : Option Nat
  /-- Article 4 corresponding input VAT, on already verified evidence available at purchase;
      exclude delayed-voucher retrospective cases and any other deduction bar. -/
  verifiedInputFen : Option Nat

inductive Regime where
  | noArticle9AnnualAdjustment | article9AdjustmentDuringMixedUseWithinTerm
  deriving Repr, DecidableEq

structure Result where
  initiallyCreditableFen : Nat
  regime : Regime
  deriving Repr, DecidableEq

def thresholdFen : Nat := 500000000

def inScope (i : Input) : Bool :=
  i.ordinaryGeneralTaxpayer && i.directStandaloneEquipmentAtPurchase &&
    decide (2026 ≤ i.purchaseYear) && decide (2026 ≤ i.requiredAccountingStartYear) &&
    i.generalMethodUse && i.disallowedUse.isSome

/-- none = unsupported / missing facts, never zero tax. Positive book value is a scope restriction. -/
def classify (i : Input) : Option Result := do
  if !inScope i then none else
    let v ← i.originalBookFen
    let t ← i.verifiedInputFen
    if v = 0 then none else
      return ⟨t, if v ≤ thresholdFen then .noArticle9AnnualAdjustment
                 else .article9AdjustmentDuringMixedUseWithinTerm⟩

theorem reject_scope (i : Input) (h : inScope i = false) : classify i = none := by
  simp [classify, h]

theorem reject_unknown_value (i : Input) (h : i.originalBookFen = none) :
    classify i = none := by cases g : inScope i <;> simp [classify, g, h]

theorem reject_missing_credit (i : Input) (h : i.verifiedInputFen = none) :
    classify i = none := by
  cases g : inScope i <;> cases b : i.originalBookFen <;> simp [classify, g, b, h]

theorem reject_zero_book (i : Input) (h : i.originalBookFen = some 0) :
    classify i = none := by
  cases g : inScope i <;> cases t : i.verifiedInputFen <;> simp [classify, g, h, t]

theorem small (i : Input) (v t : Nat) (hg : inScope i = true)
    (hb : i.originalBookFen = some v) (hc : i.verifiedInputFen = some t)
    (hp : v ≠ 0) (hv : v ≤ thresholdFen) :
    classify i = some ⟨t, .noArticle9AnnualAdjustment⟩ := by
  simp [classify, hg, hb, hc, hp, hv]

theorem large (i : Input) (v t : Nat) (hg : inScope i = true)
    (hb : i.originalBookFen = some v) (hc : i.verifiedInputFen = some t)
    (hv : thresholdFen < v) :
    classify i = some ⟨t, .article9AdjustmentDuringMixedUseWithinTerm⟩ := by
  have hp : v ≠ 0 := by omega
  simp [classify, hg, hb, hc, hp, Nat.not_le_of_lt hv]

private def ordinary (v : Nat) : Input :=
  ⟨true, true, 2026, 2026, true, some .collectiveWelfare, some v, some 65000000⟩

example : classify (ordinary 499999999) = some ⟨65000000, .noArticle9AnnualAdjustment⟩ := rfl
example : classify { ordinary 500000001 with directStandaloneEquipmentAtPurchase := false } = none := rfl
example : classify { ordinary 500000001 with generalMethodUse := false } = none := rfl
example : classify { ordinary 500000001 with originalBookFen := none } = none := rfl
example : classify (ordinary 500000000) = some ⟨65000000, .noArticle9AnnualAdjustment⟩ := rfl
example : classify (ordinary 500000001) = some ⟨65000000, .article9AdjustmentDuringMixedUseWithinTerm⟩ := rfl
example : classify { ordinary 500000001 with requiredAccountingStartYear := 2025 } = none := rfl
example : classify { ordinary 500000001 with verifiedInputFen := none } = none := rfl
example : classify { ordinary 500000001 with disallowedUse := none } = none := rfl
example : classify { ordinary 500000001 with verifiedInputFen := some 0 } =
    some ⟨0, .article9AdjustmentDuringMixedUseWithinTerm⟩ := rfl

end CnLaw.Semantics.VatMixedUseEquipment
