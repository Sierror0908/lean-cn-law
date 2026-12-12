import CnLaw.Kernel.Basic

/-!
《中华人民共和国工会法》（2021 年修正，2022-01-01 起施行）第十一条第一款第一句。
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=94673
仅核本单位会员人数条件。第十条的选举、第十一条的女职工组织和第十二条的报批另核。
-/

namespace CnLaw.Semantics.TradeUnionCommittee

inductive Regime where
  | options
  | committeeRequired
  deriving DecidableEq, Repr

/-- 限于会员均计入本单位职工的非空会员名册。none 表示超出模型范围。 -/
def regime (workers members : Nat) : Option Regime :=
  if members = 0 ∨ workers < members then none
  else if members < 25 then some .options else some .committeeRequired

/-- 联合单位数按有会员参加的不同单位计，含本单位。 -/
inductive Route where
  | separate
  | joint (units : Nat)
  | elect (organizers : Nat)
  deriving Repr

/-- 仅查询不足二十五人时列举的选择。false 不表示法律禁止。 -/
def listedOption (workers members : Nat) (route : Route) : Bool :=
  regime workers members == some .options &&
    match route with
    | .separate => true
    | .joint units => decide (2 ≤ units)
    | .elect organizers => decide (organizers = 1)

variable (w m : Nat)

theorem none_iff : regime w m = none ↔ m = 0 ∨ w < m := by
  unfold regime
  repeat' first | split | simp | omega

theorem zero_members : regime w 0 = none := by simp [regime]

theorem zero_workers : regime 0 m = none := by rw [none_iff]; omega

theorem options_iff : regime w m = some .options ↔ 0 < m ∧ m ≤ w ∧ m < 25 := by
  unfold regime
  repeat' first | split | simp | omega

theorem required_iff : regime w m = some .committeeRequired ↔ 25 ≤ m ∧ m ≤ w := by
  unfold regime
  repeat' first | split | simp | omega

theorem separate_iff : listedOption w m .separate ↔ 0 < m ∧ m ≤ w ∧ m < 25 := by
  simp [listedOption, options_iff]

theorem joint_iff (units : Nat) :
    listedOption w m (.joint units) ↔ (0 < m ∧ m ≤ w ∧ m < 25) ∧ 2 ≤ units := by
  simp [listedOption, options_iff]

theorem elect_iff (n : Nat) :
    listedOption w m (.elect n) ↔ (0 < m ∧ m ≤ w ∧ m < 25) ∧ n = 1 := by
  simp [listedOption, options_iff]

theorem threshold (h : 25 ≤ w) :
    listedOption w 24 (.elect 1) ∧ regime w 25 = some .committeeRequired := by
  rw [elect_iff, required_iff]
  omega

example : listedOption 100 24 (.elect 1) ∧ regime 100 25 = some .committeeRequired :=
  threshold 100 (by decide)

end CnLaw.Semantics.TradeUnionCommittee
