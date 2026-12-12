import CnLaw.Semantics.Economic.Taxation.DomesticAnnualTaxRows

/-!
# A100000 第36–38行：境内非跨地区企业的年度补退税

第34、35行必须为零，第37行来自依法核实的全年累计预缴额。本模型不处理
分支机构分摊、月季预缴计算、申报舍入、第39–45行或实际办理退税。
金额统一为1/20分；第38行保留正负号。
-/
namespace CnLaw.Semantics.DomesticAnnualSettlement

open CnLaw.Semantics

structure Inputs where
  nonCrossRegion : Bool
  foreignTax34 : Nat
  foreignCredit35 : Nat
  verifiedPrepay37Fen : Nat
  deriving Repr, DecidableEq

structure Rows where
  tax36 : Nat
  prepay37 : Nat
  balance38 : Int
  deriving Repr, DecidableEq

def InScope (x : Inputs) : Prop :=
  x.nonCrossRegion = true ∧ x.foreignTax34 = 0 ∧ x.foreignCredit35 = 0

instance (x : Inputs) : Decidable (InScope x) := by unfold InScope; infer_instance

def model (tax33 : Nat) (x : Inputs) : Option Rows :=
  if InScope x then
    let prepay := 20 * x.verifiedPrepay37Fen
    some ⟨tax33, prepay, (tax33 : Int) - (prepay : Int)⟩
  else none

theorem unsupported_iff (tax33 : Nat) (x : Inputs) :
    model tax33 x = none ↔ ¬ InScope x := by
  unfold model
  split <;> simp_all

theorem row_identities (tax33 : Nat) (x : Inputs) (r : Rows)
    (h : model tax33 x = some r) :
    r.tax36 = tax33 ∧
      r.prepay37 = 20 * x.verifiedPrepay37Fen ∧
      r.balance38 + (r.prepay37 : Int) = (r.tax36 : Int) := by
  by_cases hs : InScope x
  · have hr := Option.some.inj (by simpa [model, hs] using h)
    subst r
    simp
  · simp [model, hs] at h

theorem balance_sign (tax33 : Nat) (x : Inputs) (r : Rows)
    (h : model tax33 x = some r) :
    (0 < r.balance38 ↔ r.prepay37 < r.tax36) ∧
    (r.balance38 = 0 ↔ r.prepay37 = r.tax36) ∧
    (r.balance38 < 0 ↔ r.tax36 < r.prepay37) := by
  have hb := (row_identities tax33 x r h).2.2
  omega

theorem prepay_increase (tax33 : Nat) (x : Inputs) (k : Nat)
    (r r' : Rows) (h : model tax33 x = some r)
    (h' : model tax33 {x with verifiedPrepay37Fen := x.verifiedPrepay37Fen + k} = some r') :
    r'.balance38 = r.balance38 - 20 * (k : Int) := by
  obtain ⟨ht, hp, hb⟩ := row_identities tax33 x r h
  obtain ⟨ht', hp', hb'⟩ := row_identities tax33 _ r' h'
  change r'.prepay37 = 20 * (x.verifiedPrepay37Fen + k) at hp'
  omega

/-- 从已核实亏损台账、年度申报输入和纳税人档案接到第38行。 -/
def fromLedger (b : FiveYearLossCarryforward.Ledger) (x : DomesticAnnualTaxBase.Inputs)
    (p : SmallLowProfitCIT.AnnualInputs) (s : Inputs) :
    Option (DomesticAnnualTaxRows.Worksheet × Rows) := do
  let w ← DomesticAnnualTaxRows.fromLedger b x p
  let r ← model w.rows.net33 s
  return (w, r)

theorem linked (b : FiveYearLossCarryforward.Ledger) (x : DomesticAnnualTaxBase.Inputs)
    (p : SmallLowProfitCIT.AnnualInputs) (s : Inputs)
    (w : DomesticAnnualTaxRows.Worksheet) (r : Rows)
    (h : fromLedger b x p s = some (w, r)) :
    DomesticAnnualTaxRows.fromLedger b x p = some w ∧
    r.tax36 = w.rows.net33 ∧ r.balance38 + (r.prepay37 : Int) = (r.tax36 : Int) := by
  cases hw : DomesticAnnualTaxRows.fromLedger b x p with
  | none => simp [fromLedger, hw] at h
  | some out =>
    cases hr : model out.rows.net33 s with
    | none => simp [fromLedger, hw, hr] at h
    | some rows =>
      have heq : (out, rows) = (w, r) := by simpa [fromLedger, hw, hr] using h
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      change out = w at h1
      change rows = r at h2
      subst w
      subst r
      exact ⟨rfl, (row_identities _ _ _ hr).1, (row_identities _ _ _ hr).2.2⟩

theorem worked_example :
    let b : FiveYearLossCarryforward.Ledger := ⟨1_200_000, 800_000, 0, 0, 0⟩
    let x : DomesticAnnualTaxBase.Inputs :=
      ⟨10_000_000, 0, 2_000_000, 1_000_000, 500_000, 0, 500_000, 0, 1_000_000⟩
    let p : SmallLowProfitCIT.AnnualInputs := ⟨2026, true, 0, 30, 1, 20_000_000, 1⟩
    let settle := fun fen => (fromLedger b x p ⟨true, 0, 0, fen⟩).map Prod.snd
    settle 300_000 = some ⟨7_000_000, 6_000_000, 1_000_000⟩ ∧
    settle 350_000 = some ⟨7_000_000, 7_000_000, 0⟩ ∧
    settle 400_000 = some ⟨7_000_000, 8_000_000, -1_000_000⟩ := by decide

end CnLaw.Semantics.DomesticAnnualSettlement
