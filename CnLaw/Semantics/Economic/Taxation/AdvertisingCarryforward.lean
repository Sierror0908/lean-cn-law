import CnLaw.Semantics.Economic.Taxation.PublicBenefitDonation

/-!
# A105060 第1列：普通广告费和业务宣传费

限适用15%一般扣除率、无关联方分摊的普通企业。账载费用和不允许扣除部分
事先核实；不判断票据或项目资格，不处理行业特别规则。
-/
namespace CnLaw.Semantics.AdvertisingCarryforward

open CnLaw.Semantics

structure Inputs where
  bookedFen : Nat
  disallowedFen : Nat
  openingFen : Nat
  deriving Repr, DecidableEq

structure Rows where
  eligible3Fen : Nat
  cap6TwentiethFen : Nat
  excess7Fen : Nat
  oldUsed9Fen : Nat
  signed12Fen : Int
  closing13Fen : Nat
  deriving Repr, DecidableEq

def compute (x : Inputs) (cap : Nat) : Rows :=
  let eligible := x.bookedFen - x.disallowedFen
  let excess := eligible - cap
  let drawn := min x.openingFen (cap - eligible)
  ⟨eligible, 20 * cap, excess, drawn, (x.disallowedFen : Int) + (excess : Int) - (drawn : Int),
    x.openingFen + excess - drawn⟩

theorem current_before_older (x : Inputs) (cap : Nat) :
    let r := compute x cap
    (r.cap6TwentiethFen ≤ 20 * r.eligible3Fen → r.oldUsed9Fen = 0) ∧
    (0 < r.oldUsed9Fen → 20 * r.eligible3Fen < r.cap6TwentiethFen ∧ r.excess7Fen = 0) := by
  simp only [compute]
  omega

theorem deduction_and_ledger (x : Inputs) (cap : Nat) :
    let r := compute x cap
    min r.eligible3Fen (r.cap6TwentiethFen / 20) + r.oldUsed9Fen =
      min (r.cap6TwentiethFen / 20) (r.eligible3Fen + x.openingFen) ∧
    r.closing13Fen + r.oldUsed9Fen = x.openingFen + r.excess7Fen := by
  simp only [compute]
  omega

theorem no_expiry_when_no_headroom (x : Inputs) (cap : Nat)
    (h : cap ≤ x.bookedFen - x.disallowedFen) :
    (compute x cap).closing13Fen = x.openingFen + (compute x cap).excess7Fen := by
  simp only [compute]
  omega

theorem ineligible_not_carried (x : Inputs) (cap : Nat) (h : x.disallowedFen ≤ x.bookedFen) :
    let r := compute x cap
    r.signed12Fen = (x.bookedFen : Int) -
      ((min r.eligible3Fen (r.cap6TwentiethFen / 20) + r.oldUsed9Fen : Nat) : Int) := by
  simp only [compute]
  omega

def transfer (r : Rows) : BusinessEntertainmentAdjustment.OtherRows :=
  ⟨r.signed12Fen.toNat, (-r.signed12Fen).toNat⟩

theorem split_after_netting (r : Rows) :
    ((transfer r).increaseFen : Int) - ((transfer r).decreaseFen : Int) = r.signed12Fen ∧
    ((transfer r).increaseFen = 0 ∨ (transfer r).decreaseFen = 0) := by
  simp only [transfer]
  omega

def Supported (x : Inputs) (salesBasisFen : Nat) : Prop :=
  x.disallowedFen ≤ x.bookedFen ∧
    ((3 * salesBasisFen) % 20 = 0 ∨
      20 * (x.bookedFen - x.disallowedFen + x.openingFen) ≤ 3 * salesBasisFen)

instance (x : Inputs) (salesBasisFen : Nat) : Decidable (Supported x salesBasisFen) := by
  unfold Supported
  infer_instance

/-- 15% = 3/20。第6行保留精确上限；只有约束扣除时才要求上限整分。 -/
def model (x : Inputs) (salesBasisFen : Nat) : Option Rows :=
  if Supported x salesBasisFen then
    some { (compute x (3 * salesBasisFen / 20)) with cap6TwentiethFen := 3 * salesBasisFen }
  else none

theorem rejects_iff (x : Inputs) (salesBasisFen : Nat) :
    model x salesBasisFen = none ↔ ¬ Supported x salesBasisFen := by
  unfold model
  split <;> simp_all

theorem nonbinding_exact (x : Inputs) (sales : Nat) (hv : x.disallowedFen ≤ x.bookedFen)
    (h : 20 * (x.bookedFen - x.disallowedFen + x.openingFen) ≤ 3 * sales) :
    ∃ r, model x sales = some r ∧ r.cap6TwentiethFen = 3 * sales ∧
      r.excess7Fen = 0 ∧ r.oldUsed9Fen = x.openingFen ∧ r.closing13Fen = 0 := by
  refine ⟨{ (compute x (3 * sales / 20)) with cap6TwentiethFen := 3 * sales }, ?_, ?_⟩
  · simp [model, Supported, hv, h]
  · refine ⟨rfl, ?_⟩
    simp only [compute]
    omega

theorem fractional_examples :
    (model ⟨1,0,0⟩ 7).map (fun r => (r.excess7Fen, r.cap6TwentiethFen)) = some (0,21) ∧
    model ⟨2,0,0⟩ 7 = none ∧
    (model ⟨0,0,0⟩ 1).map Rows.signed12Fen = some 0 := by decide

/-- 本分支按核实过的统一营业收入及视同销售口径，并传回广告与捐赠两套台账。 -/
def throughFinalTax (ad : Inputs) (d : PublicBenefitDonation.Ledger) (currentDonation : Nat)
    (pay : WageAndWelfareAdjustment.Inputs) (assets : List ProductionMachineDepreciation.Asset)
    (e : BusinessEntertainmentAdjustment.Inputs) (other : BusinessEntertainmentAdjustment.OtherRows)
    (m : DomesticAnnualTaxBase.Inputs) (b : FiveYearLossCarryforward.Ledger)
    (p : SmallLowProfitCIT.AnnualInputs) (s : DomesticAnnualSettlement.Inputs)
    (a : DomesticAnnualFinalTax.Adjustments) :
    Option (Rows × PublicBenefitDonation.Rows × DomesticAnnualFinalTax.Worksheet) := do
  let r ← model ad (BusinessEntertainmentAdjustment.salesBasis e)
  let t := transfer r
  let rest ← PublicBenefitDonation.throughFinalTax d currentDonation pay assets e
    ⟨other.increaseFen + t.increaseFen, other.decreaseFen + t.decreaseFen⟩ m b p s a
  return (r, rest)

theorem two_year_example :
    let first := compute ⟨1_800_000, 100_000, 0⟩ 1_500_000
    let next := compute ⟨1_200_000, 0, first.closing13Fen⟩ 1_500_000
    first.excess7Fen = 200_000 ∧ first.signed12Fen = 300_000 ∧
      next.oldUsed9Fen = 200_000 ∧ next.signed12Fen = -200_000 ∧ next.closing13Fen = 0 := by
  decide

theorem worked_example :
    let ad : Inputs := ⟨18_000_000, 1_000_000, 500_000⟩
    let d : PublicBenefitDonation.Ledger := ⟨800_000, 600_000, 0⟩
    let x : WageAndWelfareAdjustment.Inputs := ⟨5_000_000, 4_500_000, 300_000, 800_000, 700_000⟩
    let a : ProductionMachineDepreciation.Asset := ⟨1_200_000, 0, 12 * 2025 + 11, none, 150_000⟩
    let c : ProductionMachineDepreciation.Asset := {a with bookedAnnualFen := 80_000}
    let m : DomesticAnnualTaxBase.Inputs :=
      ⟨10_000_000, 0, 0, 0, 500_000, 0, 500_000, 0, 1_000_000⟩
    let b : FiveYearLossCarryforward.Ledger := ⟨1_200_000, 800_000, 0, 0, 0⟩
    let p : SmallLowProfitCIT.AnnualInputs := ⟨2026, true, 0, 30, 1, 20_000_000, 1⟩
    (throughFinalTax ad d 1_500_000 x [a,c] ⟨1_000_000, 100_000_000, 0⟩
       ⟨1_500_000, 1_000_000⟩ m b p ⟨true, 0, 0, 300_000⟩ ⟨0, 0, 0⟩).map
      (fun (r, _, w) => (r.signed12Fen, r.closing13Fen, w.balance45)) =
        some (3_000_000, 2_500_000, 4_618_000) := by decide

end CnLaw.Semantics.AdvertisingCarryforward
