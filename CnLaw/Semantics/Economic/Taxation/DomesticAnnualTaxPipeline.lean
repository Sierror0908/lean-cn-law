import CnLaw.Semantics.Economic.Taxation.AdvertisingCarryforward

/-!
# 普通境内企业所得税年度主线

表式采用国家税务总局公告2025年第1号；税款优惠年度和表式是两个独立边界。
只处理本文件列明的普通境内子域。每年都须有核实的会计及税务输入，
不把未建模事项默认成零，也不把任何非整数分自动换算为申报金额。
-/
namespace CnLaw.Semantics.DomesticAnnualTaxPipeline

open CnLaw.Semantics

inductive FormRevision where
  | sta2025No1
  | other
  deriving Repr, DecidableEq

/-- A100000 第25行须带上已核实的项目类型，不能用金额推断税收待遇。
全免金额是已从 A107020 核实并转入主表的非负值，不是未封顶的附表合计。 -/
inductive ProjectRelief where
  | none
  | verifiedFullExemption (amountFen : Nat)
  | halfOrMixed (amountFen : Nat)
  | unclassified (amountFen : Nat)
  deriving Repr, DecidableEq

def projectRelief25Fen : ProjectRelief → Option Int
  | .none => some 0
  | .verifiedFullExemption a => some a
  | .halfOrMixed _ | .unclassified _ => none

theorem rejects_unsupported_relief (a : Nat) :
    projectRelief25Fen (.halfOrMixed a) = none ∧ projectRelief25Fen (.unclassified a) = none :=
  ⟨rfl, rfl⟩

inductive Error where
  | formOrYear | yearDoesNotFollowLedger | scope
  | projectReliefInput | projectReliefLimit | hospitalityInput | wageInput | machineInput | donationInput | advertisingInput
  | investmentDeductionLimit | worksheetInput
  deriving Repr, DecidableEq

structure State where
  year : Nat
  losses : FiveYearLossCarryforward.Ledger
  donations : PublicBenefitDonation.Ledger
  advertisingFen : Nat
  deriving Repr, DecidableEq

/-- 不接收已经填好的第20、21、26、28行。未建模的其他常规调整须独立核实，
且不重复包含本入口计算的任何项目。 -/
structure Facts where
  revision : FormRevision
  year : Nat
  domesticNonCrossRegion : Bool
  unsupportedSpecialItemsExcluded : Bool
  bookProfitFen : Int
  verifiedReduction22Fen : Nat
  projectRelief : ProjectRelief
  /-- A107030 转入的当年已核实抵扣额，不能超过第24行减第25、26行后的非负余额。 -/
  verifiedInvestment27Fen : Nat
  industryQualified : Bool
  workerAvgNum : Nat
  workerAvgDen : Nat
  assetAvgFenNum : Nat
  assetAvgDen : Nat
  prepaymentFen : Nat
  /-- 普通营业收入及 A105010 已核实、会计未确认的视同销售收入。 -/
  hospitality : BusinessEntertainmentAdjustment.Inputs
  /-- A105010 核实的视同销售调减成本，不能用来冲减调增列。 -/
  verifiedDeemedSalesCostFen : Nat
  payroll : WageAndWelfareAdjustment.Inputs
  machines : List ProductionMachineDepreciation.Asset
  bookedDonationFen : Nat
  bookedAdvertisingFen : Nat
  disallowedAdvertisingFen : Nat
  /-- 不含已单列的 A105010 收入、成本或其他独立建模项目。 -/
  other : BusinessEntertainmentAdjustment.OtherRows
  deriving Repr, DecidableEq

structure Prepared where
  payroll : WageAndWelfareAdjustment.Rows
  machines : ProductionMachineDepreciation.Totals
  donations : PublicBenefitDonation.Rows
  advertising : AdvertisingCarryforward.Rows
  deemedSales : BusinessEntertainmentAdjustment.OtherRows
  base : DomesticAnnualTaxBase.Inputs

structure Assessment where
  inputs : Prepared
  income24Fen : Int
  beforeFloor28Fen : Int
  losses : FiveYearLossCarryforward.Settlement
  worksheet : DomesticAnnualFinalTax.Worksheet
  next : State

/-- 核对非负的全免主表金额。第24行非正时，第25行须为零；
无项目的普通亏损不受此限制。 -/
def checkReliefLimit (p : ProjectRelief) (adjusted24Fen : Int) : Except Error Unit :=
  match p with
  | .verifiedFullExemption a =>
      if (a : Int) ≤ max 0 adjusted24Fen then .ok () else .error .projectReliefLimit
  | .none => .ok ()
  | .halfOrMixed _ | .unclassified _ => .error .projectReliefInput

theorem full_exemption_limit_iff (a : Nat) (income24 : Int) :
    checkReliefLimit (.verifiedFullExemption a) income24 = .ok () ↔
      (a : Int) ≤ max 0 income24 := by
  by_cases h : (a : Int) ≤ max 0 income24 <;> simp [checkReliefLimit, h]

theorem ordinary_losses_not_rejected (income24 : Int) :
    checkReliefLimit .none income24 = .ok () := rfl

def optionOr (err : Error) : Option α → Except Error α
  | none => .error err
  | some v => .ok v

def deemedSalesAdjustment (f : Facts) : BusinessEntertainmentAdjustment.OtherRows :=
  ⟨f.hospitality.deemedSalesFen, f.verifiedDeemedSalesCostFen⟩

theorem deemed_sales_rows_separate (f : Facts) :
    (deemedSalesAdjustment f).increaseFen = f.hospitality.deemedSalesFen ∧
    (deemedSalesAdjustment f).decreaseFen = f.verifiedDeemedSalesCostFen :=
  ⟨rfl, rfl⟩

/-- 第 27 行前的可抵扣余额：第 24 行减第 25 行及当年实际弥补的第 26 行。
仅检查当年主表抵扣上限，不计算 A107030 资格或结转。 -/
def investmentCapacity27Fen (losses : FiveYearLossCarryforward.Ledger)
    (x : DomesticAnnualTaxBase.Inputs) : Nat :=
  let income24 := DomesticAnnualTaxBase.adjusted24Fen x
  let used26 := FiveYearLossCarryforward.row26Fen losses income24 x.relief25Fen
  (income24 - x.relief25Fen - (used26 : Int)).toNat

def checkInvestment27 (losses : FiveYearLossCarryforward.Ledger)
    (x : DomesticAnnualTaxBase.Inputs) : Except Error Unit :=
  if x.investmentDeduction27Fen ≤ investmentCapacity27Fen losses x then .ok ()
  else .error .investmentDeductionLimit

theorem investment_limit_iff (losses : FiveYearLossCarryforward.Ledger)
    (x : DomesticAnnualTaxBase.Inputs) :
    checkInvestment27 losses x = .ok () ↔
      x.investmentDeduction27Fen ≤ investmentCapacity27Fen losses x := by
  by_cases h : x.investmentDeduction27Fen ≤ investmentCapacity27Fen losses x <;>
    simp [checkInvestment27, h]

def prepare (s : State) (f : Facts) : Except Error Prepared := do
  let relief ← optionOr .projectReliefInput (projectRelief25Fen f.projectRelief)
  let pay ← optionOr .wageInput (WageAndWelfareAdjustment.rows f.payroll)
  let machines ← optionOr .machineInput (ProductionMachineDepreciation.total f.year f.machines)
  let d ← optionOr .donationInput (PublicBenefitDonation.model s.donations f.bookedDonationFen f.bookProfitFen)
  let ad ← optionOr .advertisingInput (AdvertisingCarryforward.model
    ⟨f.bookedAdvertisingFen, f.disallowedAdvertisingFen, s.advertisingFen⟩
    (BusinessEntertainmentAdjustment.salesBasis f.hospitality))
  let ma := ProductionMachineDepreciation.transfer machines
  let aa := AdvertisingCarryforward.transfer ad
  let ds := deemedSalesAdjustment f
  let o : BusinessEntertainmentAdjustment.OtherRows :=
    ⟨f.other.increaseFen + pay.increase13Fen + ma.increaseFen + d.increaseFen + aa.increaseFen + ds.increaseFen,
     f.other.decreaseFen + ma.decreaseFen + d.decreaseFen + aa.decreaseFen + ds.decreaseFen⟩
  let raw : DomesticAnnualTaxBase.Inputs :=
    ⟨f.bookProfitFen, 0, 0, 0, f.verifiedReduction22Fen, 0, relief, 0,
      f.verifiedInvestment27Fen⟩
  let m ← optionOr .hospitalityInput (BusinessEntertainmentAdjustment.mainInputs f.hospitality o raw)
  checkReliefLimit f.projectRelief (DomesticAnnualTaxBase.adjusted24Fen m)
  checkInvestment27 s.losses m
  return ⟨pay, machines, d, ad, ds, m⟩

def profile (f : Facts) : SmallLowProfitCIT.AnnualInputs :=
  ⟨f.year, f.industryQualified, 0, f.workerAvgNum, f.workerAvgDen, f.assetAvgFenNum, f.assetAvgDen⟩

def settlement (f : Facts) : DomesticAnnualSettlement.Inputs :=
  ⟨f.domesticNonCrossRegion, 0, 0, f.prepaymentFen⟩

def worksheet (s : State) (f : Facts) (p : Prepared) : Option DomesticAnnualFinalTax.Worksheet :=
  DomesticAnnualFinalTax.fromLedger s.losses p.base (profile f) (settlement f) ⟨0, 0, 0⟩

def assemble (s : State) (f : Facts) (p : Prepared) (w : DomesticAnnualFinalTax.Worksheet) :
    Assessment :=
  let income := DomesticAnnualTaxBase.adjusted24Fen p.base
  let loss := FiveYearLossCarryforward.settle s.losses
    (FiveYearLossCarryforward.annualDomesticFen income p.base.relief25Fen)
  let residual := DomesticAnnualTaxBase.residualFen {p.base with priorLoss26Fen := loss.used.total}
  ⟨p, income, residual, loss, w, ⟨f.year + 1, loss.next, p.donations.next, p.advertising.closing13Fen⟩⟩

def versionOK (f : Facts) : Prop :=
  f.revision = .sta2025No1 ∧ 2024 ≤ f.year ∧ f.year ≤ 2027

instance (f : Facts) : Decidable (versionOK f) := by unfold versionOK; infer_instance

def verifiedScope (f : Facts) : Prop :=
  f.domesticNonCrossRegion = true ∧ f.unsupportedSpecialItemsExcluded = true

instance (f : Facts) : Decidable (verifiedScope f) := by unfold verifiedScope; infer_instance

def run (s : State) (f : Facts) : Except Error Assessment :=
  if ¬ versionOK f then .error .formOrYear
  else if s.year ≠ f.year then .error .yearDoesNotFollowLedger
  else if ¬ verifiedScope f then .error .scope
  else
    match prepare s f with
    | .error e => .error e
    | .ok p =>
      match worksheet s f p with
      | none => .error .worksheetInput
      | some w => .ok (assemble s f p w)

theorem rejects_form (s : State) (f : Facts) (h : ¬ versionOK f) :
    run s f = .error .formOrYear := by
  simp [run, h]

theorem rejects_nonconsecutive (s : State) (f : Facts) (hv : versionOK f) (h : s.year ≠ f.year) :
    run s f = .error .yearDoesNotFollowLedger := by
  simp [run, hv, h]

theorem rejects_scope (s : State) (f : Facts) (hv : versionOK f)
    (hy : s.year = f.year) (h : ¬ verifiedScope f) :
    run s f = .error .scope := by
  simp [run, hv, hy, h]

theorem successful_stages (s : State) (f : Facts) (r : Assessment) (h : run s f = .ok r) :
    ∃ p w, prepare s f = .ok p ∧ worksheet s f p = some w ∧ r = assemble s f p w := by
  by_cases hv : versionOK f
  · by_cases hy : s.year = f.year
    · by_cases hs : verifiedScope f
      · cases hp : prepare s f with
        | error e => simp [run, hv, hy, hs, hp] at h
        | ok p =>
          cases hw : worksheet s f p with
          | none => simp [run, hv, hy, hs, hp, hw] at h
          | some w =>
            have he : assemble s f p w = r := by
              simpa [run, hv, hy, hs, hp, hw] using h
            exact ⟨p, w, rfl, hw, he.symm⟩
      · rw [rejects_scope s f hv hy hs] at h
        cases h
    · rw [rejects_nonconsecutive s f hv hy] at h
      cases h
  · rw [rejects_form s f hv] at h
    cases h

theorem balances_and_next_year (s : State) (f : Facts) (r : Assessment) (h : run s f = .ok r) :
    r.worksheet.balance45 + (r.worksheet.settlement.prepay37 : Int) =
      (r.worksheet.calculation.rows.net33 : Int) ∧
    r.next.year = f.year + 1 ∧ r.next.losses = r.losses.next ∧
    r.next.donations = r.inputs.donations.next ∧
    r.next.advertisingFen = r.inputs.advertising.closing13Fen := by
  obtain ⟨p, w, _, hw, rfl⟩ := successful_stages s f r h
  exact ⟨DomesticAnnualFinalTax.signed_balance_identity _ _ _ _ _ _ hw, rfl, rfl, rfl, rfl⟩

private theorem carried_tax_base (b : FiveYearLossCarryforward.Ledger)
    (x : DomesticAnnualTaxBase.Inputs) (p : SmallLowProfitCIT.AnnualInputs)
    (y : DomesticAnnualTaxRows.Worksheet) (h : DomesticAnnualTaxRows.fromLedger b x p = some y) :
    let used := FiveYearLossCarryforward.row26Fen b (DomesticAnnualTaxBase.adjusted24Fen x) x.relief25Fen
    y.row26Fen = used ∧
      y.row28Fen = (DomesticAnnualTaxBase.residualFen {x with priorLoss26Fen := used}).toNat := by
  let used := FiveYearLossCarryforward.row26Fen b (DomesticAnnualTaxBase.adjusted24Fen x) x.relief25Fen
  change y.row26Fen = used ∧
    y.row28Fen = (DomesticAnnualTaxBase.residualFen {x with priorLoss26Fen := used}).toNat
  cases hm : DomesticAnnualTaxBase.model {x with priorLoss26Fen := used} with
  | none => simp [DomesticAnnualTaxRows.fromLedger, show
      FiveYearLossCarryforward.row26Fen b (DomesticAnnualTaxBase.adjusted24Fen x) x.relief25Fen = used
        from rfl, hm] at h
  | some taxBase =>
    cases ht : DomesticAnnualTaxRows.formModel {p with taxableIncomeFen := taxBase.taxable28Fen} with
    | none =>
      simp [DomesticAnnualTaxRows.fromLedger, show
        FiveYearLossCarryforward.row26Fen b (DomesticAnnualTaxBase.adjusted24Fen x) x.relief25Fen = used
          from rfl, hm, ht] at h
    | some t =>
      have he : (⟨used, taxBase.taxable28Fen, t⟩ : DomesticAnnualTaxRows.Worksheet) = y := by
        simpa [DomesticAnnualTaxRows.fromLedger, show
          FiveYearLossCarryforward.row26Fen b (DomesticAnnualTaxBase.adjusted24Fen x) x.relief25Fen = used
            from rfl, hm, ht] using h
      subst y
      have hm' := (DomesticAnnualTaxBase.row_identities _ _ hm)
      have hr : taxBase.residualBeforeFloorFen =
          DomesticAnnualTaxBase.residualFen {x with priorLoss26Fen := used} := by
        rw [hm'.2.1, hm'.1]
        rfl
      exact ⟨rfl, hm'.2.2.trans (congrArg Int.toNat hr)⟩

theorem tax_base_reconciles (s : State) (f : Facts) (r : Assessment) (h : run s f = .ok r) :
    r.worksheet.calculation.row26Fen = r.losses.used.total ∧
    r.worksheet.calculation.row28Fen = r.beforeFloor28Fen.toNat := by
  obtain ⟨p, w, _, hw, rfl⟩ := successful_stages s f r h
  have hs := ((DomesticAnnualFinalTax.exact_result s.losses p.base (profile f) (settlement f)
    ⟨0,0,0⟩ w).mp hw).2.1
  have hb := (DomesticAnnualSettlement.linked _ _ _ _ _ _ hs).1
  exact carried_tax_base s.losses p.base (profile f) w.calculation hb

/-- 仅用于精确整数分展示。在不能精确换算时仍保留原始有符号1/20分结果。 -/
def exactFen (twentieths : Int) : Option Int :=
  if twentieths % 20 = 0 then some (twentieths / 20) else none

theorem exact_conversion (a z : Int) : exactFen a = some z ↔ a = 20 * z := by
  unfold exactFen
  split <;> rename_i h
  · simp only [Option.some.injEq]
    omega
  · simp only [reduceCtorEq, false_iff]
    omega

def exampleState : State :=
  ⟨2026, ⟨1_200_000, 800_000, 0, 0, 0⟩, ⟨800_000, 600_000, 0⟩, 500_000⟩

def exampleFacts : Facts :=
  let a : ProductionMachineDepreciation.Asset := ⟨1_200_000, 0, 12 * 2025 + 11, none, 150_000⟩
  { revision := .sta2025No1, year := 2026, domesticNonCrossRegion := true
    unsupportedSpecialItemsExcluded := true, bookProfitFen := 10_000_000
    verifiedReduction22Fen := 500_000, projectRelief := .verifiedFullExemption 500_000, verifiedInvestment27Fen := 1_000_000
    industryQualified := true, workerAvgNum := 30, workerAvgDen := 1
    assetAvgFenNum := 20_000_000, assetAvgDen := 1, prepaymentFen := 300_000
    hospitality := ⟨1_000_000, 100_000_000, 0⟩, verifiedDeemedSalesCostFen := 0
    payroll := ⟨5_000_000, 4_500_000, 300_000, 800_000, 700_000⟩
    machines := [a, {a with bookedAnnualFen := 80_000}], bookedDonationFen := 1_500_000
    bookedAdvertisingFen := 18_000_000, disallowedAdvertisingFen := 1_000_000
    other := ⟨1_500_000, 1_000_000⟩ }

def finalFen (s : State) (f : Facts) : Option Int := do
  let r ← (run s f).toOption
  exactFen r.worksheet.balance45

theorem acceptance_main_lines :
    ((run exampleState exampleFacts).toOption.map fun r =>
      ((r.inputs.base.increase20Fen, r.inputs.base.decrease21Fen, r.income24Fen),
       (r.worksheet.calculation.row26Fen, r.worksheet.calculation.row28Fen,
        r.worksheet.calculation.rows.net33, r.worksheet.balance45))) =
      some ((6_828_000, 2_210_000, 14_118_000), (2_000_000, 10_618_000, 10_618_000, 4_618_000)) := by decide

theorem acceptance_pay_zero_refund :
    finalFen exampleState exampleFacts = some 230_900 ∧
    finalFen exampleState {exampleFacts with prepaymentFen := 530_900} = some 0 ∧
    finalFen exampleState {exampleFacts with prepaymentFen := 600_000} = some (-69_100) := by decide

theorem acceptance_second_year :
    (do
      let r ← (run exampleState exampleFacts).toOption
      let f := {exampleFacts with year := 2027, bookedAdvertisingFen := 13_000_000, disallowedAdvertisingFen := 0, bookedDonationFen := 0}
      let n ← (run r.next f).toOption
      return ((r.next.losses, r.next.donations, r.next.advertisingFen),
        (n.inputs.advertising.oldUsed9Fen, n.inputs.donations.decreaseFen),
        (n.worksheet.calculation.row28Fen, n.worksheet.balance45, n.next.advertisingFen))) =
      some ((⟨0,0,0,0,0⟩, ⟨200_000,0,1_500_000⟩, 2_500_000),
        (2_000_000, 1_200_000), (6_118_000, 118_000, 500_000)) := by decide

theorem acceptance_exclusions :
    (run exampleState {exampleFacts with revision := .other}).toOption.isNone = true ∧
    (run exampleState {exampleFacts with year := 2027}).toOption.isNone = true ∧
    (run exampleState {exampleFacts with unsupportedSpecialItemsExcluded := false}).toOption.isNone = true ∧
    (run exampleState {exampleFacts with disallowedAdvertisingFen := 18_000_001}).toOption.isNone = true ∧
    exactFen (-1) = none := by decide

private def baseCase : Facts :=
  { exampleFacts with
    verifiedReduction22Fen := 0
    projectRelief := .none
    verifiedInvestment27Fen := 0
    prepaymentFen := 0
    hospitality := ⟨0,0,0⟩
    payroll := ⟨0,0,0,0,0⟩
    machines := []
    bookedDonationFen := 0
    bookedAdvertisingFen := 0
    disallowedAdvertisingFen := 0
    other := ⟨0,0⟩ }

private def zeroState : State := ⟨2026, ⟨0,0,0,0,0⟩, ⟨0,0,0⟩, 0⟩

theorem acceptance_sme_cap :
    finalFen zeroState {baseCase with bookProfitFen := 300_000_000} = some 15_000_000 ∧
    finalFen zeroState {baseCase with bookProfitFen := 300_000_100} = some 75_000_025 := by decide

theorem acceptance_loss_from_one_year_to_next :
    (do
      let r ← (run zeroState {baseCase with bookProfitFen := -100_000}).toOption
      let n ← (run r.next {baseCase with year := 2027, bookProfitFen := 250_000}).toOption
      return (r.beforeFloor28Fen, r.worksheet.calculation.row28Fen, r.next.losses.age1,
        n.worksheet.calculation.row26Fen, n.worksheet.calculation.row28Fen, n.worksheet.balance45)) =
      some (-100_000, 0, 100_000, 100_000, 150_000, 150_000) := by decide

private def errorCode (r : Except Error α) : Option Error :=
  match r with
  | .error e => some e
  | .ok _ => none

theorem acceptance_project_relief_guard :
    let f := {baseCase with bookProfitFen := 100_000_000, projectRelief := .verifiedFullExemption 20_000_000}
    finalFen zeroState f = some 4_000_000 ∧
    errorCode (run zeroState {f with projectRelief := .halfOrMixed 20_000_000}) =
      some .projectReliefInput ∧
    errorCode (run zeroState {f with projectRelief := .unclassified 20_000_000}) =
      some .projectReliefInput := by decide

theorem acceptance_deemed_sales_not_netted :
    let f := {exampleFacts with hospitality := ⟨1_000_000, 90_000_000, 10_000_000⟩, verifiedDeemedSalesCostFen := 8_000_000}
    ((run exampleState f).toOption.map fun r =>
      ((r.inputs.deemedSales.increaseFen, r.inputs.deemedSales.decreaseFen),
       (r.inputs.base.increase20Fen,r.inputs.base.decrease21Fen),r.worksheet.balance45)) =
      some ((10_000_000,8_000_000),(16_828_000,10_210_000),6_618_000) := by decide

theorem acceptance_fractional_caps :
    let f := {baseCase with bookProfitFen := 100_020, hospitality := ⟨0, 100_001, 0⟩}
    finalFen zeroState f = some 5_001 ∧
    finalFen zeroState {f with bookedDonationFen := 1000, bookedAdvertisingFen := 1000} =
      some 5_001 ∧
    errorCode (run zeroState {f with bookedDonationFen := 12_003}) = some .donationInput ∧
    errorCode (run zeroState {f with bookedAdvertisingFen := 15_001}) = some .advertisingInput := by decide

theorem acceptance_project_relief_cannot_create_loss :
    let f := {baseCase with bookProfitFen := 10_000, projectRelief := .verifiedFullExemption 20_000}
    errorCode (run zeroState f) = some .projectReliefLimit ∧
    (do
      let first ← (run zeroState {f with projectRelief := .verifiedFullExemption 10_000}).toOption
      let nextTax ← finalFen first.next {baseCase with bookProfitFen := 10_000, year := 2027}
      return (first.income24Fen, first.inputs.base.relief25Fen, first.next.losses.age1, nextTax)) =
      some (10_000, 10_000, 0, 500) ∧
    errorCode (run zeroState {f with bookProfitFen := -10_000, projectRelief := .verifiedFullExemption 1}) =
      some .projectReliefLimit ∧
    (run zeroState {f with bookProfitFen := -10_000, projectRelief := .verifiedFullExemption 0}).toOption.map
      (fun r => r.next.losses.age1) = some 10_000 := by decide

/-- 使用完成调增调减后的第24行，而不是直接拿利润总额当作上限。 -/
theorem acceptance_relief_uses_adjusted_income :
    let a := {baseCase with bookProfitFen := 10_000, other := ⟨0, 1_000⟩, projectRelief := .verifiedFullExemption 9_001}
    let b := {baseCase with bookProfitFen := 10_000, other := ⟨1_000, 0⟩, projectRelief := .verifiedFullExemption 11_000}
    errorCode (run zeroState a) = some .projectReliefLimit ∧ finalFen zeroState b = some 0 := by decide

theorem acceptance_investment27_exact_and_over :
    let f := {baseCase with bookProfitFen := 10_000}
    finalFen zeroState {f with verifiedInvestment27Fen := 10_000} = some 0 ∧
    errorCode (run zeroState {f with verifiedInvestment27Fen := 10_001}) =
      some .investmentDeductionLimit := by decide

theorem acceptance_investment27_after_relief_and_losses :
    let s := {zeroState with losses := ⟨1_000,0,0,0,0⟩}
    let f := {baseCase with bookProfitFen := 10_000, projectRelief := .verifiedFullExemption 2_000, verifiedInvestment27Fen := 7_000}
    ((run s f).toOption.map fun r =>
      (r.worksheet.calculation.row26Fen, r.worksheet.calculation.row28Fen)) = some (1_000, 0) ∧
    errorCode (run s {f with verifiedInvestment27Fen := 7_001}) =
      some .investmentDeductionLimit := by decide

theorem acceptance_investment27_negative_income :
    let f := {baseCase with bookProfitFen := -10_000}
    ((run zeroState f).toOption.map fun r => r.next.losses.age1) = some 10_000 ∧
    errorCode (run zeroState {f with verifiedInvestment27Fen := 1}) =
      some .investmentDeductionLimit := by decide

end CnLaw.Semantics.DomesticAnnualTaxPipeline
