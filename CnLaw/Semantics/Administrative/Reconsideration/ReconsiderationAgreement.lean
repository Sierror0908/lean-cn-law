import CnLaw.Kernel.Organization

/-!
《中华人民共和国行政复议法》（2023 年修订，2024-01-01 施行）第七十一条。
只审查被申请人对行政协议的一次变更或解除。协议性质、行为合法性与补偿评价均由外部查明。
第一款其他独立事由、具体责任的选择和金额不在本模型内。法源及配套条例见 docs/legal-mapping.md。
-/

namespace CnLaw.Semantics.ReconsiderationAgreement

open CnLaw.Organization

/-- 未给付时只问是否依法应给付。已给付时分别评价是否违反法定给付要求、是否不合理。 -/
inductive Payment where
  | unpaid (due : FactStatus)
  | paid (statutoryFailure unreasonable : FactStatus)
  | unknown
  deriving DecidableEq, Repr

/-- 第二款两项补偿事由的析取，尚不含变更或解除合法的前提。 -/
def Payment.defect : Payment → FactStatus
  | .unpaid due => due
  | .paid failure unreasonable => failure.or unreasonable
  | .unknown => .undetermined

inductive Decision where
  /-- 第一款决定承担责任，具体为继续履行、采取补救措施、赔偿损失等，待依法选择。 -/
  | selectLiability
  /-- 第二款决定被申请人依法给予合理补偿。 -/
  | orderReasonableCompensation
  /-- 仅排除本次变更、解除触发上述两款，不判断其他请求。 -/
  | noTrigger
  | pending
  deriving DecidableEq, Repr

def review (lawful : FactStatus) (payment : Payment) : Decision :=
  match lawful with
  | .negated => .selectLiability
  | .undetermined => .pending
  | .established =>
    match payment.defect with
    | .established => .orderReasonableCompensation
    | .negated => .noTrigger
    | .undetermined => .pending

theorem liability_iff (l : FactStatus) (p : Payment) :
    review l p = .selectLiability ↔ l = .negated := by
  cases l <;> cases h : p.defect <;> simp [review, h]

theorem compensation_iff (l : FactStatus) (p : Payment) :
    review l p = .orderReasonableCompensation ↔
      l = .established ∧ p.defect = .established := by
  cases l <;> cases h : p.defect <;> simp [review, h]

theorem unpaid_iff (l due : FactStatus) :
    review l (.unpaid due) = .orderReasonableCompensation ↔
      l = .established ∧ due = .established :=
  compensation_iff l _

theorem paid_iff (l failure unreasonable : FactStatus) :
    review l (.paid failure unreasonable) = .orderReasonableCompensation ↔
      l = .established ∧ (failure = .established ∨ unreasonable = .established) := by
  rw [compensation_iff]
  cases failure <;> cases unreasonable <;> simp [Payment.defect, FactStatus.or]

theorem noTrigger_iff (l : FactStatus) (p : Payment) :
    review l p = .noTrigger ↔ l = .established ∧ p.defect = .negated := by
  cases l <;> cases h : p.defect <;> simp [review, h]

theorem paid_noTrigger_iff (l failure unreasonable : FactStatus) :
    review l (.paid failure unreasonable) = .noTrigger ↔
      l = .established ∧ failure = .negated ∧ unreasonable = .negated := by
  rw [noTrigger_iff, Payment.defect, FactStatus.or_eq_negated_iff]

theorem pending_iff (l : FactStatus) (p : Payment) :
    review l p = .pending ↔
      l = .undetermined ∨ (l = .established ∧ p.defect = .undetermined) := by
  cases l <;> cases h : p.defect <;> simp [review, h]

/-- 固定合法性后，改变补偿事实能改变分流结果，当且仅当行为已认定合法。 -/
theorem payment_matters_iff (l : FactStatus) :
    (∃ p q, review l p ≠ review l q) ↔ l = .established := by
  constructor
  · rintro ⟨p, q, h⟩
    cases l <;> simp_all [review]
  · rintro rfl
    exact ⟨.unpaid .established, .paid .negated .negated, by decide⟩

end CnLaw.Semantics.ReconsiderationAgreement
