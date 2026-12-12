import CnLaw.Generated.Social.PensionFundInvestment
import CnLaw.Kernel.Organization

/-!
国发〔2015〕48号《基本养老保险基金投资管理办法》第38条（2015-08-17 起）。
限第2条养老基金资产参与的境内交易。调用方核实版本、品种、对冲关系和估值，
逐交易日提供同一对应范围的日终数，不跨日或跨标的轧差。
-/
namespace CnLaw.Semantics.PensionFutures

open CnLaw.Organization

def source : Loc := ⟨Generated.PensionFundInvestment.sec_38, "1", some 0⟩

theorem source_valid : source.valid = true := by decide

inductive Product where
  | stockIndex
  | treasuryBond
  deriving Repr, DecidableEq

/-- 同一交易日日终仍持有的卖出合约价值及其对冲标的账面价值，单位为分。 -/
structure Close where
  shortFen : Nat
  bookFen : Nat

/-- 任一金额或对应关系未核实时，整组数值待核。 -/
def cap : Option Close → FactStatus
  | none => .undetermined
  | some c => .ofBool (decide (c.shortFen ≤ c.bookFen))

/-- 交易目的与中金所套保规定执行情况独立查明，包括日终卖出持仓为零的交易。 -/
structure Review where
  product : Product
  hedgingOnly : FactStatus
  exchangeRules : FactStatus
  close : Option Close

def assess (r : Review) : FactStatus :=
  r.hedgingOnly.and (r.exchangeRules.and (cap r.close))

theorem cap_pending_iff (c : Option Close) : cap c = .undetermined ↔ c = none := by
  cases c with
  | none => simp [cap]
  | some c => simp [cap]; cases decide (c.shortFen ≤ c.bookFen) <;> decide

theorem cap_pass_iff (s b : Nat) :
    cap (some ⟨s, b⟩) = .established ↔ s ≤ b := by
  by_cases h : s ≤ b <;> simp [cap, h, FactStatus.ofBool]

theorem cap_fail_iff (s b : Nat) :
    cap (some ⟨s, b⟩) = .negated ↔ b < s := by
  by_cases h : s ≤ b <;> simp [cap, h, FactStatus.ofBool] <;> omega

theorem zero_boundaries (n : Nat) :
    cap (some ⟨0, n⟩) = .established ∧
    (cap (some ⟨n, 0⟩) = .established ↔ n = 0) := by
  simp [cap_pass_iff]

theorem assess_pass_iff (r : Review) :
    assess r = .established ↔ r.hedgingOnly = .established ∧
      r.exchangeRules = .established ∧ cap r.close = .established := by
  unfold assess
  cases r.hedgingOnly <;> cases r.exchangeRules <;> cases cap r.close <;> decide

theorem assess_fail_iff (r : Review) :
    assess r = .negated ↔ r.hedgingOnly = .negated ∨
      r.exchangeRules = .negated ∨ cap r.close = .negated := by
  unfold assess
  cases r.hedgingOnly <;> cases r.exchangeRules <;> cases cap r.close <;> decide

theorem assess_pending_iff (r : Review) :
    assess r = .undetermined ↔
      r.hedgingOnly ≠ .negated ∧ r.exchangeRules ≠ .negated ∧ cap r.close ≠ .negated ∧
      (r.hedgingOnly = .undetermined ∨ r.exchangeRules = .undetermined ∨ r.close = none) := by
  rw [← cap_pending_iff]
  unfold assess
  cases r.hedgingOnly <;> cases r.exchangeRules <;> cases cap r.close <;> decide

theorem equality_and_one_fen (p : Product) (b : Nat) :
    assess ⟨p, .established, .established, some ⟨b, b⟩⟩ = .established ∧
    assess ⟨p, .established, .established, some ⟨b + 1, b⟩⟩ = .negated := by
  simp [assess_pass_iff, assess_fail_iff, cap_pass_iff, cap_fail_iff]

theorem nonhedging_fails (p : Product) (e : FactStatus) (c : Option Close) :
    assess ⟨p, .negated, e, c⟩ = .negated := by
  exact (assess_fail_iff _).2 (.inl rfl)

theorem stock_index_examples :
    assess ⟨.stockIndex, .established, .established, some ⟨100000000, 100000000⟩⟩ = .established ∧
    assess ⟨.stockIndex, .established, .established, some ⟨100000100, 100000000⟩⟩ = .negated ∧
    cap (some ⟨90000000, 100000000⟩) = .established ∧
    assess ⟨.stockIndex, .negated, .undetermined, some ⟨90000000, 100000000⟩⟩ = .negated := by
  decide

end CnLaw.Semantics.PensionFutures
