/-!
# 《企业年金办法》第24条第（一）项、第25条（人力资源社会保障部、财政部令第36号，2018-02-01施行）

仅核验在世计划参加职工本人从企业年金个人账户直接领取的条件。
出国（境）定居是独立事由，不能据此开放分次领取。死亡后余额继承、
购买商业养老保险及其合同待遇均不属于本人的直接领取方式。
-/

namespace CnLaw.Semantics.EnterpriseAnnuityWithdrawal

/-- Established loss of capacity for work. An unresolved assessment is outside the domain. -/
inductive Loss where
  | noLoss | partialLoss | complete
  deriving DecidableEq

/-- Article 24(ii) permits a separate lump sum at the person's request. -/
inductive Settlement where
  | notSettledAbroad | settledWithoutRequest | settledWithRequest
  deriving DecidableEq

inductive Payment where
  | monthly | installments | lumpSum
  deriving DecidableEq

/-- Signed distance from the applicable retirement age, negative before it.
    Only the sign matters. Use exact units without rounding a remaining period to zero. -/
def mayReceive (offset : Int) (loss : Loss) (settlement : Settlement) (payment : Payment) : Bool :=
  decide (0 ≤ offset) || loss == .complete ||
    (settlement == .settledWithRequest && payment == .lumpSum)

/-- Article 25 concerns absence of any qualifying ground. A request concerns payment
    under item (ii), so its absence alone does not establish this prohibition. -/
def earlyWithdrawalBarred (offset : Int) (loss : Loss) (settlement : Settlement) : Bool :=
  decide (offset < 0) && loss != .complete && settlement == .notSettledAbroad

theorem mayReceive_iff (d : Int) (l : Loss) (s : Settlement) (p : Payment) :
    mayReceive d l s p = true ↔
      0 ≤ d ∨ l = .complete ∨ (s = .settledWithRequest ∧ p = .lumpSum) := by
  simp [mayReceive, or_assoc]

theorem reached_age (d : Int) (h : 0 ≤ d) (l : Loss) (s : Settlement) (p : Payment) :
    mayReceive d l s p = true :=
  (mayReceive_iff ..).2 (.inl h)

theorem at_threshold (l : Loss) (s : Settlement) (p : Payment) :
    mayReceive 0 l s p = true :=
  reached_age 0 (by decide) l s p

theorem complete_loss (d : Int) (s : Settlement) (p : Payment) :
    mayReceive d .complete s p = true :=
  (mayReceive_iff ..).2 (.inr (.inl rfl))

theorem installments_before_age_iff (d : Int) (h : d < 0) (l : Loss) (s : Settlement) :
    mayReceive d l s .installments = true ↔ l = .complete := by
  simp [mayReceive_iff, Int.not_le.mpr h]

theorem settlement_only (d : Int) (h : d < 0) (l : Loss) (hl : l ≠ .complete)
    (s : Settlement) (p : Payment) :
    mayReceive d l s p = true ↔ s = .settledWithRequest ∧ p = .lumpSum := by
  simp [mayReceive_iff, Int.not_le.mpr h, hl]

theorem barred_iff (d : Int) (l : Loss) (s : Settlement) :
    earlyWithdrawalBarred d l s = true ↔
      d < 0 ∧ l ≠ .complete ∧ s = .notSettledAbroad := by
  simp [earlyWithdrawalBarred, and_assoc]

theorem barred_excludes_payment (d : Int) (l : Loss) (s : Settlement)
    (h : earlyWithdrawalBarred d l s = true) (p : Payment) :
    mayReceive d l s p = false := by
  obtain ⟨hd, hl, rfl⟩ := (barred_iff ..).1 h
  simp [mayReceive, Int.not_le.mpr hd, hl]

theorem partial_before_age (d : Int) (h : d < 0) :
    earlyWithdrawalBarred d .partialLoss .notSettledAbroad = true :=
  (barred_iff ..).2 ⟨h, by decide, rfl⟩

theorem two_years_before :
    earlyWithdrawalBarred (-24) .partialLoss .notSettledAbroad = true ∧
    mayReceive (-24) .partialLoss .notSettledAbroad .installments = false ∧
    mayReceive (-24) .complete .notSettledAbroad .installments = true := by decide

end CnLaw.Semantics.EnterpriseAnnuityWithdrawal
