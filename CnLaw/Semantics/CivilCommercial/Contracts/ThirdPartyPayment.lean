import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part001
import CnLaw.Generated.CivilCommercial.CivilCodeContractGeneralInterp
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! 单笔金钱债务。民法典第 524 条与合同编通则解释第 30 条。
时际适用已核定。担保人对其他担保人的权利另依第 30 条第 3 款处理。 -/
namespace CnLaw.Semantics.ThirdPartyPayment

open Generated

theorem sources_exist :
    (TextPosition.ofPath? corpusDigest? CivilCodeContracts.sec_524 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? CivilCodeContracts.sec_524 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? CivilCodeContractGeneralInterp.sec_30 [1, 2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? CivilCodeContractGeneralInterp.sec_30 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? CivilCodeContractGeneralInterp.sec_30 [3]).isSome = true := by
  decide

/-- 事实均已查明。担保财产受让人等身份本身不替代合法利益认定。 -/
structure Facts where
  dueAndUnperformed : Bool
  interestEstablished : Bool
  personalByNature : Bool
  personalByAgreement : Bool
  personalByLaw : Bool
  accepted : Bool
  differentDebtorPayerAgreement : Bool

def mayPerform (f : Facts) : Bool :=
  f.dueAndUnperformed && f.interestEstablished && !f.personalByNature &&
  !f.personalByAgreement && !f.personalByLaw

def defaultTransfer (f : Facts) : Bool :=
  mayPerform f && f.accepted && !f.differentDebtorPayerAgreement

structure Claims where
  original : Nat
  payer : Nat
  deriving DecidableEq, Repr

/-- 分为单位。仅计算实际受领且计入该笔债务的金额。none 表示不作默认分配。 -/
def allocate (f : Facts) (debt paid : Nat) : Option Claims :=
  if defaultTransfer f ∧ 0 < paid ∧ paid ≤ debt then
    some ⟨debt - paid, paid⟩
  else none

theorem none_iff (f : Facts) (d p : Nat) :
    allocate f d p = none ↔
      f.dueAndUnperformed = false ∨ f.interestEstablished = false ∨
      f.personalByNature ∨ f.personalByAgreement ∨ f.personalByLaw ∨
      f.accepted = false ∨ f.differentDebtorPayerAgreement ∨ p = 0 ∨ d < p := by
  have impOr (a b : Prop) [Decidable a] : (a → b) ↔ ¬a ∨ b := by
    by_cases h : a <;> simp [h]
  simp [allocate, defaultTransfer, mayPerform, impOr, or_assoc]

theorem allocation_iff (f : Facts) (d p : Nat) (c : Claims) :
    allocate f d p = some c ↔ defaultTransfer f ∧ 0 < p ∧ p ≤ d ∧
      c.payer = p ∧ c.original + c.payer = d := by
  cases c
  simp [allocate]
  by_cases h : defaultTransfer f <;> simp [h] <;> omega

theorem partial_payment (f : Facts) (d p : Nat) (h : defaultTransfer f)
    (hp : 0 < p) (hd : p < d) :
    ∃ c, allocate f d p = some c ∧ 0 < c.original ∧ 0 < c.payer ∧
      c.payer ≤ p ∧ c.original + c.payer = d := by
  exact ⟨⟨d - p, p⟩, by simp [allocate, h, hp, (Nat.le_of_lt hd)], Nat.sub_pos_of_lt hd,
    hp, Nat.le_refl _, Nat.sub_add_cancel (Nat.le_of_lt hd)⟩

theorem endpoints (f : Facts) (n : Nat) (h : defaultTransfer f) :
    allocate f (n + 1) 1 = some ⟨n, 1⟩ ∧
    allocate f (n + 1) (n + 1) = some ⟨0, n + 1⟩ ∧
    allocate f n (n + 1) = none := by
  simp [allocate, h]

/-- 对拟行使金额做两项必要检查。是否损害债权人利益由外部判断。 -/
def withinLimits (c : Claims) (amount : Nat) (prejudicesCreditor : Bool) : Bool :=
  decide (0 < amount ∧ amount ≤ c.payer) && !prejudicesCreditor

theorem exercise_iff (f : Facts) (d p : Nat) (c : Claims)
    (h : allocate f d p = some c) (amount : Nat) (harm : Bool) :
    withinLimits c amount harm ↔ 0 < amount ∧ amount ≤ p ∧ harm = false := by
  have he := ((allocation_iff f d p c).mp h).2.2.2.1
  simp [withinLimits, he, and_assoc]

example :
    allocate ⟨true, true, false, false, false, true, false⟩ 10000 3500 = some ⟨6500, 3500⟩ ∧
    withinLimits ⟨6500, 3500⟩ 3500 true = false := by decide

end CnLaw.Semantics.ThirdPartyPayment
