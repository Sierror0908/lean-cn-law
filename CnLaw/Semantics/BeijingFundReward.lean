import CnLaw.Kernel.Interpretation

/-!
北京市社会保险基金监督举报奖励暂行办法（京人社督发〔2022〕50号）
第十二条，第二十条规定自 2023-01-01 施行。
https://rsj.beijing.gov.cn/xxgk/2024zcwj/202406/t20240617_3717271.html
限已符合条件的同一举报事项。损失输入为分，已奖金额与输出均为百分之一分。
-/
namespace CnLaw.Semantics.BeijingFundReward

open CnLaw.Interpretation

inductive Cause where
  | organization | individual | joint
  deriving DecidableEq, Repr

inductive Assessment where
  | amount (limit : Nat)
  | overlap (lower upper : Nat)
  | discretionary (onePercent usualLimit remaining : Nat)
  deriving DecidableEq, Repr

def cap : Nat := 1000000000

/-- 同一事项此前已奖 prior。本次至多可用的金额，外层先拒绝超额台账。 -/
def available (prior nominal : Nat) : Nat := min nominal (cap - prior)

def low (fen : Nat) := max 5000000 (2 * fen)
def personal (fen : Nat) := max 2000000 (10 * fen)

/-- 第（一）、（三）项的两种文义读法，仅比较正损失的计率条件。 -/
def reading (lower : Bool) : Candidate Nat where
  id := if lower then "explicit-inclusive-low" else "inclusive-high"
  provisionId := "京人社督发〔2022〕50号第十二条第一项"
  methods := [.literal]
  basis := {
    kind := .adminNormative
    sourceTitle := "北京市社会保险基金监督举报奖励暂行办法"
    documentNumber := "京人社督发〔2022〕50号"
    effectiveDate := some 20230101
    scopeNote := if lower then "查实金额50万以下（含50万元）" else "查实金额50万元以上的" }
  status := .admissibleOpen
  applies := fun f => 0 < f
  holds := fun f => if lower then f ≤ 50000000 else 50000000 ≤ f

/-- potential 仅在查实违法违规但实际损失为零时使用。 -/
def assess (cause : Cause) (fen potential prior : Nat) : Option Assessment :=
  if cap < prior then none
  else if fen = 0 then some (.discretionary potential 5000000 (cap - prior))
  else if cause = .individual then some (.amount (available prior (personal fen)))
  else if fen < 50000000 then some (.amount (available prior (low fen)))
  else if fen = 50000000 then
    some (.overlap (available prior (low fen)) (available prior (4 * fen)))
  else some (.amount (available prior (4 * fen)))

theorem invalid_iff (c : Cause) (f p a : Nat) :
    assess c f p a = none ↔ cap < a := by
  unfold assess
  repeat' split
  all_goals simp_all

theorem no_loss_iff (c : Cause) (f p a r u b : Nat) :
    assess c f p a = some (.discretionary r u b) ↔
      a ≤ cap ∧ f = 0 ∧ r = p ∧ u = 5000000 ∧ b = cap - a := by
  unfold assess
  repeat' split
  all_goals simp_all <;> omega

theorem joint_uses_organization (f p a : Nat) :
    assess .joint f p a = assess .organization f p a := by
  simp [assess]

theorem individual_rate (f p a : Nat) (hf : 0 < f) (ha : a ≤ cap) :
    assess .individual f p a = some (.amount (available a (personal f))) := by
  simp [assess, Nat.not_lt_of_ge ha, Nat.ne_of_gt hf]

theorem organization_low (f p a : Nat) (hf : 0 < f) (hl : f < 50000000) (ha : a ≤ cap) :
    assess .organization f p a = some (.amount (available a (low f))) := by
  simp [assess, Nat.not_lt_of_ge ha, Nat.ne_of_gt hf, hl]

theorem organization_high (f p a : Nat) (hf : 50000000 < f) (ha : a ≤ cap) :
    assess .organization f p a = some (.amount (available a (4 * f))) := by
  simp [assess, Nat.not_lt_of_ge ha, show f ≠ 0 by omega, Nat.not_lt_of_ge (Nat.le_of_lt hf), Nat.ne_of_gt hf]

theorem overlap_iff (c : Cause) (f p a x y : Nat) :
    assess c f p a = some (.overlap x y) ↔
      a ≤ cap ∧ c ≠ .individual ∧ (reading true).holds f ∧ (reading false).holds f ∧
      x = available a 100000000 ∧ y = available a 200000000 := by
  simp only [reading, ↓reduceIte, Bool.false_eq_true]
  unfold assess
  repeat' split
  all_goals simp_all [low] <;> omega

theorem floors (f : Nat) :
    (low f = 5000000 ↔ f ≤ 2500000) ∧ (personal f = 2000000 ↔ f ≤ 200000) := by
  unfold low personal
  omega

/-- 单笔与累计限制下的最大可用额，包括余额不足最低额的情形。 -/
theorem available_iff (a n x : Nat) (ha : a ≤ cap) :
    x ≤ available a n ↔ x ≤ n ∧ x ≤ cap ∧ a + x ≤ cap := by
  unfold available
  omega

theorem overlap_distinct_iff (a : Nat) :
    available a 100000000 < available a 200000000 ↔ a < 900000000 := by
  unfold available cap
  omega

/-- 任意多次分别查处，按各次候选额依次取可用额。 -/
def accumulate (a : Nat) (ns : List Nat) :=
  ns.foldl (fun paid n => paid + available paid n) a

theorem cumulative (a : Nat) (ns : List Nat) (ha : a ≤ cap) :
    accumulate a ns = min cap (a + ns.sum) := by
  induction ns generalizing a with
  | nil => simp [accumulate, Nat.min_eq_right ha]
  | cons n ns ih =>
    change accumulate (a + available a n) ns = _
    rw [ih (a + available a n) (by unfold available; omega), List.sum_cons]
    unfold available
    omega

/-- 跨过分界的任意两笔单位损失，在相同台账下何时仍有严格差额。 -/
theorem crossing (f g a : Nat) (_hf : 0 < f) (hl : f < 50000000) (hg : 50000000 < g) :
    available a (low f) < available a (4 * g) ↔ a + low f < cap := by
  unfold available low
  omega

example : assess .organization 49000000 0 0 = some (.amount 98000000) := by decide
example : assess .organization 51000000 0 0 = some (.amount 204000000) := by decide
example : assess .organization 51000000 0 900000000 = some (.amount 100000000) := by decide

end CnLaw.Semantics.BeijingFundReward
