import CnLaw.Kernel.Basic

/-!
# 竞业限制条款的两种确认请求

《最高人民法院关于审理劳动争议案件适用法律问题的解释（二）》第十三条
（法释〔2025〕12号，2025-09-01 施行，corpus/labor_dispute_interp2.md 第 71、73 行）。
前提为双方已约定竞业限制且本解释适用。事实须已查明，未知不能填作 false。
-/

namespace CnLaw.Semantics.LaborNoncompete

/-- 分别记录对用人单位两类保密事项的知悉或接触。 -/
structure Exposure where
  knew : Bool
  accessed : Bool

def Exposure.any (e : Exposure) : Bool := e.knew || e.accessed

structure Clause where
  months : Nat
  tradeSecrets : Exposure
  ipConfidentialMatters : Exposure

def Clause.exposed (c : Clause) : Bool :=
  c.tradeSecrets.any || c.ipConfidentialMatters.any

/-- 两项请求可分别提出。第二款逐部分核验，由外部认定所审部分是否超出合理比例。 -/
structure Requests where
  nonEffect : Bool
  excessInvalidity : Bool

inductive Support where
  | nonEffect
  | invalidityOfExcess
  | noConclusion
  deriving DecidableEq, Repr

/-- 仅输出本条明确支持的请求。无结论不表示驳回请求或确认条款有效。
比例判断须结合实际知悉、接触的内容与范围、地域、期限等，不能仅凭月数推定。 -/
def support (c : Clause) (r : Requests) (partExcessive : Bool) : Support :=
  if c.exposed then
    if r.excessInvalidity && partExcessive then .invalidityOfExcess else .noConclusion
  else if r.nonEffect then .nonEffect else .noConclusion

theorem nonEffect_iff (c : Clause) (r : Requests) (excess : Bool) :
    support c r excess = .nonEffect ↔
      c.tradeSecrets.knew = false ∧ c.tradeSecrets.accessed = false ∧
      c.ipConfidentialMatters.knew = false ∧ c.ipConfidentialMatters.accessed = false ∧
      r.nonEffect = true := by
  simp [support, Clause.exposed, Exposure.any]
  <;> grind

theorem invalidityOfExcess_iff (c : Clause) (r : Requests) (excess : Bool) :
    support c r excess = .invalidityOfExcess ↔
      (c.tradeSecrets.any = true ∨ c.ipConfidentialMatters.any = true) ∧
      r.excessInvalidity = true ∧ excess = true := by
  simp [support, Clause.exposed]
  grind

theorem noConclusion_iff (c : Clause) (r : Requests) (excess : Bool) :
    support c r excess = .noConclusion ↔
      (c.exposed = false ∧ r.nonEffect = false) ∨
      (c.exposed = true ∧ (r.excessInvalidity = false ∨ excess = false)) := by
  unfold support
  grind

theorem no_requests (c : Clause) (excess : Bool) :
    support c ⟨false, false⟩ excess = .noConclusion := by
  simp [support]

theorem ip_alone_excludes_nonEffect (months : Nat) (ip : Exposure)
    (h : ip.any = true) (r : Requests) (excess : Bool) :
    support ⟨months, ⟨false, false⟩, ip⟩ r excess ≠ .nonEffect := by
  simp [support, Clause.exposed, h]
  split <;> decide

/-- 同一协议、同一请求，逐部分区分超出合理比例的范围与未超出的范围。 -/
theorem only_excess (c : Clause) (h : c.exposed = true) (whole : Bool) :
    support c ⟨whole, true⟩ true = .invalidityOfExcess ∧
    support c ⟨whole, true⟩ false = .noConclusion := by
  simp [support, h]

theorem unexposed_any_term (months : Nat) (partialRequest excess : Bool) :
    support ⟨months, ⟨false, false⟩, ⟨false, false⟩⟩ ⟨true, partialRequest⟩ excess =
      .nonEffect := by rfl

theorem twelve_months_unexposed :
    support ⟨12, ⟨false, false⟩, ⟨false, false⟩⟩ ⟨true, false⟩ false = .nonEffect := by
  exact unexposed_any_term 12 false false

theorem twelve_months_excessive_scope :
    support ⟨12, ⟨false, true⟩, ⟨false, false⟩⟩ ⟨false, true⟩ true =
      .invalidityOfExcess := by rfl

end CnLaw.Semantics.LaborNoncompete
