import Init.Omega

/-!
《中华人民共和国保险法》（2015 年修正）第 60–62 条，金额为分。
限非海上财险，第三者损害保险标的致险且负全责，无事先放弃或其他抗辩。
仅在保险赔付时计算同一确定损失的请求范围，不处理赔后清偿或返还。
-/
namespace CnLaw.Semantics.InsuranceSubrogation

structure Payment where
  loss : Nat
  prior : Nat  -- 保险赔付前第三者已就该损失赔偿的金额
  paid : Nat   -- 保险人实际赔付，零表示尚未赔付
  prior_le_loss : prior ≤ loss

inductive Party where
  | ordinary
  | family (intentional : Bool)
  | member (intentional : Bool)
  deriving Repr, DecidableEq

/-- 第 62 条。故意指故意造成该保险事故。 -/
def barred : Party → Bool
  | .ordinary => false
  | .family intentional | .member intentional => !intentional

structure Claims where
  insurer : Nat
  insured : Nat
  deriving Repr, DecidableEq

/-- 第 60 条。以实赔为输入，不把可扣减额再从实赔中扣除。 -/
def claims (p : Payment) (t : Party) : Claims :=
  let balance := p.loss - p.prior
  ⟨if barred t then 0 else min p.paid balance, balance - p.paid⟩

/-- 第 61 条第 2 款。仅判断本款是否宣告被保险人的放弃无效。
同意或未赔付时不推断放弃有效。 -/
def waiverVoidUnder61_2 (p : Payment) (consent : Bool) : Bool :=
  decide (0 < p.paid) && !consent

theorem waiver_iff (p : Payment) (consent : Bool) :
    waiverVoidUnder61_2 p consent = true ↔ 0 < p.paid ∧ consent = false := by
  simp [waiverVoidUnder61_2]

theorem limits (p : Payment) (t : Party) :
    (claims p t).insurer ≤ p.paid ∧
    p.prior + (claims p t).insurer + (claims p t).insured ≤ p.loss := by
  have := p.prior_le_loss
  simp only [claims]
  split <;> omega

/-- 第三者先赔、可代位额和本人未获赔额恰好覆盖同一损失。 -/
theorem ordinary_partition (p : Payment) :
    p.prior + (claims p .ordinary).insurer + (claims p .ordinary).insured = p.loss := by
  have := p.prior_le_loss
  simp [claims, barred]
  omega

theorem positive_iff (p : Payment) (t : Party) :
    0 < (claims p t).insurer ↔
      0 < p.paid ∧ p.prior < p.loss ∧ barred t = false := by
  cases h : barred t <;> simp [claims, h] <;> omega

theorem insured_exhausted_iff (p : Payment) (t : Party) :
    (claims p t).insured = 0 ↔ p.loss ≤ p.prior + p.paid := by
  simp only [claims]
  omega

/-- 保险人不得代位的部分不计入本人未获赔额。 -/
theorem protected_claims (p : Payment) :
    claims p (.family false) = ⟨0, (claims p .ordinary).insured⟩ ∧
    claims p (.member false) = ⟨0, (claims p .ordinary).insured⟩ :=
  ⟨rfl, rfl⟩

theorem intentional_claims (p : Payment) :
    claims p (.family true) = claims p .ordinary ∧
    claims p (.member true) = claims p .ordinary :=
  ⟨rfl, rfl⟩

/-- 仅增加实赔时，代位增量恰等于本人请求的减量，且至多为新增实赔。 -/
theorem payment_shift (p : Payment) (extra : Nat) :
    let a := claims p .ordinary
    let b := claims { p with paid := p.paid + extra } .ordinary
    b.insurer = a.insurer + min extra a.insured ∧
      b.insured + min extra a.insured = a.insured := by
  simp [claims, barred]
  omega

def sample : Payment := ⟨10000000, 0, 6000000, by decide⟩

theorem examples :
    claims sample .ordinary = ⟨6000000, 4000000⟩ ∧
    claims sample (.family false) = ⟨0, 4000000⟩ ∧
    waiverVoidUnder61_2 sample false = true ∧
    claims ⟨10000000, 5000000, 6000000, by decide⟩ .ordinary = ⟨5000000, 0⟩ := by
  decide

def demoOutput : IO Unit := do
  for t in [Party.ordinary, .family false, .member true] do
    let c := claims sample t
    IO.println s!"保险法第60–62条 {repr t}：可代位 {c.insurer} 分，未获赔 {c.insured} 分"

end CnLaw.Semantics.InsuranceSubrogation
