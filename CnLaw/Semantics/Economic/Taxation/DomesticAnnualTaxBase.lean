import Init.Omega

/-!
# A100000 年度企业所得税境内税基衔接

核验国家税务总局公告2025年第1号调整后的年度主表第18–28行的境内子域。
金额用整数分，调整后所得和扣除后的差额用有符号整数，不在中间步骤截断。
输入为已核定的报表金额，本模块不判断金额能否在附表申报或跨年度结转。
-/
namespace CnLaw.Semantics.DomesticAnnualTaxBase

structure Inputs where
  profit18Fen : Int
  foreign19Fen : Int
  increase20Fen : Nat
  decrease21Fen : Nat
  reductions22Fen : Nat
  foreignOffset23Fen : Nat
  relief25Fen : Int
  priorLoss26Fen : Nat
  investmentDeduction27Fen : Nat
  deriving Repr

structure Result where
  adjusted24Fen : Int
  residualBeforeFloorFen : Int
  taxable28Fen : Nat
  deriving Repr, DecidableEq

def adjusted24Fen (x : Inputs) : Int :=
  x.profit18Fen + x.increase20Fen - x.decrease21Fen - x.reductions22Fen

def residualFen (x : Inputs) : Int :=
  adjusted24Fen x - x.relief25Fen - x.priorLoss26Fen - x.investmentDeduction27Fen

/-- 第19或23行有跨境数额时不适用境内子模型。第28行才取非负部分。 -/
def model (x : Inputs) : Option Result :=
  if x.foreign19Fen = 0 ∧ x.foreignOffset23Fen = 0 then
    some ⟨adjusted24Fen x, residualFen x, (residualFen x).toNat⟩
  else none

theorem out_of_scope_iff (x : Inputs) :
    model x = none ↔ x.foreign19Fen ≠ 0 ∨ x.foreignOffset23Fen ≠ 0 := by
  unfold model
  split <;> simp_all <;> omega

theorem row_identities (x : Inputs) (y : Result) (h : model x = some y) :
    y.adjusted24Fen = x.profit18Fen + x.increase20Fen - x.decrease21Fen - x.reductions22Fen ∧
    y.residualBeforeFloorFen = y.adjusted24Fen - x.relief25Fen - x.priorLoss26Fen - x.investmentDeduction27Fen ∧
    y.taxable28Fen = y.residualBeforeFloorFen.toNat := by
  unfold model at h
  split at h
  · simp only [Option.some.injEq] at h
    subst y
    exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem row28_zero_iff (x : Inputs) (y : Result) (h : model x = some y) :
    y.taxable28Fen = 0 ↔ y.residualBeforeFloorFen ≤ 0 := by
  have e := (row_identities x y h).2.2
  omega

theorem nonnegative_residual_exact (x : Inputs) (y : Result)
    (h : model x = some y) (hn : 0 ≤ y.residualBeforeFloorFen) :
    (y.taxable28Fen : Int) = y.residualBeforeFloorFen := by
  have e := (row_identities x y h).2.2
  omega

theorem deductions_cannot_raise_taxable (x : Inputs) (y z : Result) (more : Nat)
    (hy : model x = some y)
    (hz : model {x with priorLoss26Fen := x.priorLoss26Fen + more} = some z) :
    z.taxable28Fen ≤ y.taxable28Fen := by
  obtain ⟨o24, ores, otax⟩ := row_identities x y hy
  obtain ⟨n24, nres, ntax⟩ := row_identities _ z hz
  dsimp at n24 nres
  omega

theorem profit_to_tax_base_example :
    model ⟨10_000_000, 0, 2_000_000, 1_000_000, 500_000, 0, 500_000, 2_000_000, 1_000_000⟩ =
        some ⟨10_500_000, 7_000_000, 7_000_000⟩ := by decide

theorem loss_is_preserved_before_floor :
    model ⟨-1, 0, 0, 0, 0, 0, 0, 0, 0⟩ = some ⟨-1, -1, 0⟩ ∧
    model ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ = some ⟨0, 0, 0⟩ ∧
    model ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩ = some ⟨1, 1, 1⟩ := by decide

end CnLaw.Semantics.DomesticAnnualTaxBase
