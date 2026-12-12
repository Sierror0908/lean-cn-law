import CnLaw.Semantics.Economic.Taxation.DomesticAnnualFinalTax

/-!
# A105000 第15行：业务招待费

限一般企业日常经营；账载额须全部为当期损益中的、已核实与经营有关的支出，
收入须按扣除限额口径核实，包括适用的视同销售。不判断凭证、筹建期或特殊收入规则。
计算使用1/200分；接入整数分主表前只接受可精确转换的结果，不擅自舍入。
-/
namespace CnLaw.Semantics.BusinessEntertainmentAdjustment

open CnLaw.Semantics

structure Inputs where
  bookedEligibleFen : Nat
  salesFen : Nat
  deemedSalesFen : Nat
  deriving Repr, DecidableEq

def salesBasis (x : Inputs) : Nat := x.salesFen + x.deemedSalesFen

def allowed (x : Inputs) : Nat := min (120 * x.bookedEligibleFen) (salesBasis x)

def increase (x : Inputs) : Nat := 200 * x.bookedEligibleFen - allowed x

theorem caps (x : Inputs) :
    allowed x ≤ 120 * x.bookedEligibleFen ∧ allowed x ≤ salesBasis x :=
  ⟨Nat.min_le_left .., Nat.min_le_right ..⟩

theorem switch_at (x : Inputs) :
    (allowed x = 120 * x.bookedEligibleFen ↔ 120 * x.bookedEligibleFen ≤ salesBasis x) ∧
    (allowed x = salesBasis x ↔ salesBasis x ≤ 120 * x.bookedEligibleFen) := by
  unfold allowed
  omega

theorem booking_reconciles (x : Inputs) :
    allowed x + increase x = 200 * x.bookedEligibleFen ∧
    80 * x.bookedEligibleFen ≤ increase x := by
  have h := (caps x).1
  unfold increase
  omega

/-- 其他各行独立核实的调增、调减汇总：明确排除第15行，防止重复计入。 -/
structure OtherRows where
  increaseFen : Nat
  decreaseFen : Nat
  deriving Repr, DecidableEq

/-- 第15行只调增；第21行来自其他行，不将整个主表调减默认为零。 -/
def mainInputs (x : Inputs) (o : OtherRows) (m : DomesticAnnualTaxBase.Inputs) :
    Option DomesticAnnualTaxBase.Inputs :=
  if increase x % 200 = 0 then
    some { m with increase20Fen := o.increaseFen + increase x / 200,
                  decrease21Fen := o.decreaseFen }
  else none

theorem rejects_fractional_fen (x : Inputs) (o : OtherRows) (m : DomesticAnnualTaxBase.Inputs) :
    mainInputs x o m = none ↔ increase x % 200 ≠ 0 := by
  unfold mainInputs
  split <;> simp_all

theorem transfers_exact_totals (x : Inputs) (o : OtherRows)
    (m r : DomesticAnnualTaxBase.Inputs) (hr : mainInputs x o m = some r) :
    200 * r.increase20Fen = 200 * o.increaseFen + increase x ∧
    r.decrease21Fen = o.decreaseFen := by
  by_cases h : increase x % 200 = 0
  · have e := Option.some.inj (by simpa [mainInputs, h] using hr)
    subst r
    change 200 * (o.increaseFen + increase x / 200) = 200 * o.increaseFen + increase x ∧
      o.decreaseFen = o.decreaseFen
    omega
  · simp [mainInputs, h] at hr

def throughFinalTax (x : Inputs) (o : OtherRows) (m : DomesticAnnualTaxBase.Inputs)
    (b : FiveYearLossCarryforward.Ledger) (p : SmallLowProfitCIT.AnnualInputs)
    (s : DomesticAnnualSettlement.Inputs) (a : DomesticAnnualFinalTax.Adjustments) :
    Option DomesticAnnualFinalTax.Worksheet := do
  let m' ← mainInputs x o m
  DomesticAnnualFinalTax.fromLedger b m' p s a

theorem threshold_and_fraction_examples :
    allowed ⟨1_000_000, 119_999_999, 0⟩ = 119_999_999 ∧
    allowed ⟨1_000_000, 120_000_000, 0⟩ = 120_000_000 ∧
    allowed ⟨1_000_000, 120_000_001, 0⟩ = 120_000_000 ∧
    increase ⟨1, 120, 0⟩ % 200 ≠ 0 := by decide

theorem worked_example :
    let x : Inputs := ⟨1_000_000, 100_000_000, 0⟩
    let o : OtherRows := ⟨1_500_000, 1_000_000⟩
    let m : DomesticAnnualTaxBase.Inputs :=
      ⟨10_000_000, 0, 0, 0, 500_000, 0, 500_000, 0, 1_000_000⟩
    let b : FiveYearLossCarryforward.Ledger := ⟨1_200_000, 800_000, 0, 0, 0⟩
    let p : SmallLowProfitCIT.AnnualInputs := ⟨2026, true, 0, 30, 1, 20_000_000, 1⟩
    allowed x = 100_000_000 ∧
    (mainInputs x o m).map (fun r => (r.increase20Fen, r.decrease21Fen)) =
      some (2_000_000, 1_000_000) ∧
    (throughFinalTax x o m b p ⟨true, 0, 0, 300_000⟩ ⟨0, 0, 0⟩).map
      (fun r => (r.calculation.row28Fen, r.balance45)) = some (7_000_000, 1_000_000) := by
  decide

end CnLaw.Semantics.BusinessEntertainmentAdjustment
