import Init

/-!
# 《中华人民共和国行政处罚法》第 30、31 条（2021 年修订，2021-07-15 施行）

对照 corpus/administrative_penalty_law/第030条.md、第031条.md。
输入为违法行为发生时已经认定的周岁和法律状态。假定无特别规定，其他处罚
要件具备，排除第 32、33 条等独立事由。只输出这两条对处罚的约束，不处理
监护人管教、看管和治疗命令，也不选择从轻或减轻的具体幅度。

交叉适用口径：先排除不罚，再判断处罚的轻重。间歇性精神病人在精神正常时
应罚的规定仍受年龄限制。两条没有明文列出交叉顺序，以下证明以此口径为前提。
-/

namespace CnLaw.Semantics.AdministrativePenaltyCapacity

inductive Ability where
  | absent
  | impaired
  | intact
  deriving DecidableEq, Repr

/-- 第 31 条的主体与行为时状态。covered 仅限精神病人、智力残疾人，精神正常的间歇性精神病人单列为 lucidInterval。 -/
inductive State where
  | outsideArt31
  | lucidInterval
  | covered (recognition control : Ability)
  deriving Repr

inductive Effect where
  | noPenalty
  | mustLessen
  | mayLessen
  | mustPenalize
  | noRule
  deriving DecidableEq, Repr

/-- 从轻或者减轻合称 lessen。noRule 表示两条未作决定。 -/
def assess (age : Nat) (s : State) : Effect :=
  if age < 14 then .noPenalty
  else match s with
    | .covered .absent _ | .covered _ .absent => .noPenalty
    | _ =>
      if age < 18 then .mustLessen
      else match s with
        | .covered .impaired _ | .covered _ .impaired => .mayLessen
        | .lucidInterval => .mustPenalize
        | _ => .noRule

/-- 独立于求值次序描述第 31 条第一句的两个择一条件。 -/
def incapable : State → Prop
  | .covered r c => r = .absent ∨ c = .absent
  | _ => False

theorem noPenalty_iff (age : Nat) (s : State) :
    assess age s = .noPenalty ↔ age < 14 ∨ incapable s := by
  cases s with
  | covered r c => cases r <;> cases c <;> simp [assess, incapable] <;> (repeat' split) <;> simp_all <;> omega
  | _ => simp [assess, incapable] <;> (repeat' split) <;> simp_all <;> omega

theorem mustLessen_iff (age : Nat) (s : State) :
    assess age s = .mustLessen ↔ 14 ≤ age ∧ age < 18 ∧ ¬incapable s := by
  cases s with
  | covered r c => cases r <;> cases c <;> simp [assess, incapable] <;> (repeat' split) <;> simp_all <;> omega
  | _ => simp [assess, incapable] <;> (repeat' split) <;> simp_all <;> omega

/-- 一项部分受损而另一项完全丧失时，仍不进入可选分支。 -/
theorem mayLessen_iff (age : Nat) (s : State) :
    assess age s = .mayLessen ↔ 18 ≤ age ∧ ¬incapable s ∧
      (match s with
       | .covered r c => r = .impaired ∨ c = .impaired
       | _ => False) := by
  cases s with
  | covered r c =>
    cases r <;> cases c <;> simp [assess, incapable] <;> (repeat' split) <;> simp_all <;> omega
  | _ => simp [assess, incapable] <;> (repeat' split) <;> simp_all <;> omega

theorem mustPenalize_iff (age : Nat) (s : State) :
    assess age s = .mustPenalize ↔ 18 ≤ age ∧ s = .lucidInterval := by
  cases s with
  | covered r c => cases r <;> cases c <;> simp [assess] <;> (repeat' split) <;> simp_all <;> omega
  | _ => simp [assess] <;> (repeat' split) <;> simp_all <;> omega

theorem noRule_iff (age : Nat) (s : State) :
    assess age s = .noRule ↔ 18 ≤ age ∧
      (s = .outsideArt31 ∨ s = .covered .intact .intact) := by
  cases s with
  | covered r c => cases r <;> cases c <;> simp [assess] <;> (repeat' split) <;> simp_all <;> omega
  | _ => simp [assess] <;> (repeat' split) <;> simp_all <;> omega

theorem age_capacity_boundaries :
    assess 13 .lucidInterval = .noPenalty ∧
    assess 14 .lucidInterval = .mustLessen ∧
    assess 17 (.covered .impaired .intact) = .mustLessen ∧
    assess 18 (.covered .impaired .intact) = .mayLessen ∧
    assess 17 (.covered .impaired .absent) = .noPenalty ∧
    assess 18 (.covered .absent .intact) = .noPenalty ∧
    assess 18 .lucidInterval = .mustPenalize ∧
    assess 18 .outsideArt31 = .noRule := by decide

end CnLaw.Semantics.AdministrativePenaltyCapacity
