import CnLaw.Generated.Social.PensionFundInvestment

/-!
国发〔2015〕48号，自 2015-08-17 印发日起施行。只核验第 29 条与第 44 条第 1 款。
输入为分，限定正资产净值、非负年度净收益。余额取判断时已知的受托机构准备金。
输出单位为百分之一分，不预设入账舍入方式。
-/
namespace CnLaw.Semantics.PensionFundReserves

def sources : List Loc :=
  [⟨Generated.PensionFundInvestment.sec_29, "", none⟩,
   ⟨Generated.PensionFundInvestment.sec_44, "1", some 0⟩]

theorem sources_valid : sources.all Loc.valid = true := by decide

/-- 第 29 条。只取投资管理机构当期实际收取的管理费。 -/
def manager (feeFen : Nat) : Nat := feeFen * 20

structure Trustee where
  navFen : Nat
  positive : 0 < navFen
  balanceFen : Nat
  annualNetIncomeFen : Nat

def mayStop (t : Trustee) : Bool := decide (t.balanceFen * 100 ≥ t.navFen * 5)

inductive Choice where
  | accrue
  | stop

/-- 第 44 条第 1 款。none 表示本条不允许该选择，区别于合法的零计提。 -/
def trustee (t : Trustee) : Choice → Option Nat
  | .accrue => some t.annualNetIncomeFen
  | .stop => if mayStop t then some 0 else none

theorem manager_rate (fee : Nat) : manager fee * 5 = fee * 100 := by
  unfold manager
  omega

theorem manager_zero_iff (fee : Nat) : manager fee = 0 ↔ fee = 0 := by
  unfold manager
  omega

theorem accrue_always (t : Trustee) :
    trustee t .accrue = some (t.annualNetIncomeFen * 1) := by simp [trustee]

theorem accrue_zero_iff (t : Trustee) :
    trustee t .accrue = some 0 ↔ t.annualNetIncomeFen = 0 := by simp [trustee]

theorem stop_iff (t : Trustee) :
    trustee t .stop = some 0 ↔ t.navFen ≤ 20 * t.balanceFen := by
  simp [trustee, mayStop]
  omega

theorem denied_iff (t : Trustee) (c : Choice) :
    trustee t c = none ↔ c = .stop ∧ 20 * t.balanceFen < t.navFen := by
  cases c <;> simp [trustee, mayStop] <;> omega

theorem empty_balance (t : Trustee) (h : t.balanceFen = 0) : trustee t .stop = none := by
  exact (denied_iff t _).mpr ⟨rfl, by simpa [h] using t.positive⟩

/-- 即使净值不能被 20 整除，首个可停提的整分余额仍精确可判。 -/
theorem first_eligible_fen (nav income : Nat) (h : 0 < nav) :
    let first := (nav + 19) / 20
    trustee ⟨nav, h, first - 1, income⟩ .stop = none ∧
    trustee ⟨nav, h, first, income⟩ .stop = some 0 ∧
    trustee ⟨nav, h, first + 1, income⟩ .stop = some 0 := by
  simp [denied_iff, stop_iff]
  omega

theorem independent_at_threshold (t : Trustee) (fee : Nat) (h : 20 * t.balanceFen = t.navFen) :
    (manager fee, trustee t .stop) = (fee * 20, some 0) ∧
    (manager fee, trustee t .accrue) = (fee * 20, some t.annualNetIncomeFen) := by
  rw [(stop_iff t).mpr (Nat.le_of_eq h.symm)]
  exact ⟨rfl, rfl⟩

theorem one_fen (nav balance : Nat) (h : 0 < nav) :
    manager 1 = 20 ∧ trustee ⟨nav, h, balance, 1⟩ .accrue = some 1 := ⟨rfl, rfl⟩

def sample : Trustee := ⟨10000000000, by decide, 500000000, 200000000⟩

theorem acceptance :
    trustee sample .stop = some 0 ∧ trustee sample .accrue = some 200000000 ∧
    manager 10000000 = 200000000 := by decide

def demoOutput : IO Unit := do
  IO.println s!"基本养老保险基金（百分之一分）：受托机构可停提 {mayStop sample}，继续计提 {repr (trustee sample .accrue)}，投资管理机构须提 {manager 10000000}"

end CnLaw.Semantics.PensionFundReserves
