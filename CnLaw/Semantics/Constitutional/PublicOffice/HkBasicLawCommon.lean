import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.VotingThreshold

/-!
# 《中华人民共和国香港特别行政区基本法》专题共用辅助工具（纯数学与日历辅助）

本文件仅存放香港特别行政区基本法八个实质章节模块共用的纯技术辅助定义与三值逻辑/公历运算引理，
全部显式标记 `@[legal_auxiliary]`，不包含任何无绑定的独立法律判断。
-/

namespace CnLaw.Semantics.Constitutional.HongKongBasicLaw

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.VotingThreshold

/-- 香港特别行政区成立及基本法施行基准日（1997 年 7 月 1 日）。 -/
@[legal_auxiliary "1997-07-01 施行基准公历日期，供第 5 条、第 120 至 123 条及第 160 条精确日期比较使用"]
def hksarEstablishmentDate : Ymd := ⟨1997, 7, 1⟩

/-- 将可选自然数与下界阈值转为三态 `FactStatus`，`none` 保持 `.undetermined`。 -/
@[legal_auxiliary "将可选自然数与下界阈值转为三态 FactStatus，避免把未查明数值静默塌缩为否定"]
def geNatStatus (v : Option Nat) (bound : Nat) : FactStatus :=
  match v with
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (bound ≤ n))

/-- 将可选自然数与严格上界阈值转为三态 `FactStatus`，`none` 保持 `.undetermined`。 -/
@[legal_auxiliary "将可选自然数与严格上界阈值转为三态 FactStatus，避免把未查明数值静默塌缩为否定"]
def ltNatStatus (v : Option Nat) (bound : Nat) : FactStatus :=
  match v with
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (n < bound))

/-- 精确公历加月后检验行为日是否在截止日（含）以内，日期无效或倒序保持 `.undetermined`。 -/
@[legal_auxiliary "公历加月截止日以内判定辅助函数，底层调用 CnLaw.Kernel.TimePeriod.Ymd.addMonthsClamped?"]
def withinCalendarMonths (startDate actionDate : Ymd) (months : Nat) : FactStatus :=
  if !startDate.valid || !actionDate.valid || actionDate.lt startDate then
    .undetermined
  else
    match startDate.addMonthsClamped? months with
    | none => .undetermined
    | some cutoff => FactStatus.ofBool (actionDate.le cutoff)

/-- 精确公历加月后检验核查日是否已满指定公历月（达满月当日或之后），日期无效或倒序保持 `.undetermined`。 -/
@[legal_auxiliary "公历加月满期判定辅助函数，底层调用 CnLaw.Kernel.TimePeriod.Ymd.addMonthsClamped?"]
def reachedCalendarMonths (startDate checkDate : Ymd) (months : Nat) : FactStatus :=
  if !startDate.valid || !checkDate.valid || checkDate.lt startDate then
    .undetermined
  else
    match startDate.addMonthsClamped? months with
    | none => .undetermined
    | some cutoff => FactStatus.ofBool (cutoff.le checkDate)

/-- 将 `VotingThreshold.evaluateVote` 评估结果映射为三态 `FactStatus`。 -/
@[legal_auxiliary "将 VoteRule 表决评估结果映射为三态 FactStatus，无效票盘保持 undetermined"]
def voteOutcomeToStatus (r : VoteRule) (t : Tally) : FactStatus :=
  match evaluateVote r t with
  | some .approved => .established
  | some .rejected | some .quorumNotMet => .negated
  | none => .undetermined

@[legal_auxiliary "三值强克林逻辑恒等引理：negated 与任意值析取等于该值"]
theorem fs_negated_or (a : FactStatus) : FactStatus.or .negated a = a := by
  cases a <;> rfl

@[legal_auxiliary "三值强克林逻辑恒等引理：任意值与 negated 析取等于该值"]
theorem fs_or_negated (a : FactStatus) : FactStatus.or a .negated = a := by
  cases a <;> rfl

@[legal_auxiliary "三值强克林逻辑恒等引理：established 与任意值析取等于 established"]
theorem fs_established_or (a : FactStatus) : FactStatus.or .established a = .established := by
  cases a <;> rfl

@[legal_auxiliary "三值强克林逻辑恒等引理：任意值与 established 析取等于 established"]
theorem fs_or_established (a : FactStatus) : FactStatus.or a .established = .established := by
  cases a <;> rfl

@[legal_auxiliary "三值强克林逻辑恒等引理：negated 与任意值合取等于 negated"]
theorem fs_negated_and (a : FactStatus) : FactStatus.and .negated a = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值强克林逻辑恒等引理：任意值与 negated 合取等于 negated"]
theorem fs_and_negated (a : FactStatus) : FactStatus.and a .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值强克林逻辑恒等引理：否定成立当且仅当原值为 negated"]
theorem fs_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：established 的否定为 negated"]
theorem fs_not_established : FactStatus.not .established = .negated := rfl

@[legal_auxiliary "三值强克林逻辑恒等引理：negated 的否定为 established"]
theorem fs_not_negated : FactStatus.not .negated = .established := rfl

@[legal_auxiliary "三值强克林逻辑恒等引理：析取成立当且仅当至少一侧成立"]
theorem fs_or_eq_established_iff (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：合取否定当且仅当至少一侧否定"]
theorem fs_and_eq_negated_iff (a b : FactStatus) :
    FactStatus.and a b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：空列表合取不为 negated"]
theorem fs_all_nil_eq_negated_iff : FactStatus.all [] = .negated ↔ False := by decide

@[legal_auxiliary "三值强克林逻辑恒等引理：非空列表合取为 negated 当且仅当表头或表尾为 negated"]
theorem fs_all_cons_eq_negated_iff (x : FactStatus) (xs : List FactStatus) :
    FactStatus.all (x :: xs) = .negated ↔ x = .negated ∨ FactStatus.all xs = .negated := by
  simp [FactStatus.all, fs_and_eq_negated_iff]

@[legal_auxiliary "三值强克林逻辑恒等引理：列表合取否定当且仅当存在元素否定"]
theorem fs_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, fs_and_eq_negated_iff, List.mem_cons, exists_eq_or_imp]
    rw [fs_all_eq_negated_iff xs]

@[legal_auxiliary "三值强克林逻辑恒等引理：否定为 negated 当且仅当原值为 established"]
theorem fs_not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：ofBool 成立当且仅当布尔值为 true"]
theorem fs_ofBool_eq_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：ofBool 否定当且仅当布尔值为 false"]
theorem fs_ofBool_eq_negated_iff (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide

@[legal_auxiliary "三值阈值辅助引理：geNatStatus 完整三态刻画"]
theorem geNatStatus_spec (v : Option Nat) (bound : Nat) :
    (geNatStatus v bound = .established ↔ ∃ n, v = some n ∧ bound ≤ n) ∧
    (geNatStatus v bound = .negated ↔ ∃ n, v = some n ∧ n < bound) ∧
    (geNatStatus v bound = .undetermined ↔ v = none) := by
  cases v with
  | none => simp [geNatStatus]
  | some n =>
    simp only [geNatStatus, fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, by omega, by cases h : decide (bound ≤ n) <;> simp [FactStatus.ofBool]⟩

@[legal_auxiliary "三值阈值辅助引理：ltNatStatus 完整三态刻画"]
theorem ltNatStatus_spec (v : Option Nat) (bound : Nat) :
    (ltNatStatus v bound = .established ↔ ∃ n, v = some n ∧ n < bound) ∧
    (ltNatStatus v bound = .negated ↔ ∃ n, v = some n ∧ bound ≤ n) ∧
    (ltNatStatus v bound = .undetermined ↔ v = none) := by
  cases v with
  | none => simp [ltNatStatus]
  | some n =>
    simp only [ltNatStatus, fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, by omega, by cases h : decide (n < bound) <;> simp [FactStatus.ofBool]⟩

@[legal_auxiliary "三值表决辅助引理：voteOutcomeToStatus 完整三态刻画"]
theorem voteOutcomeToStatus_spec (r : VoteRule) (t : Tally) :
    (voteOutcomeToStatus r t = .established ↔ evaluateVote r t = some .approved) ∧
    (voteOutcomeToStatus r t = .negated ↔
      evaluateVote r t = some .rejected ∨ evaluateVote r t = some .quorumNotMet) ∧
    (voteOutcomeToStatus r t = .undetermined ↔ evaluateVote r t = none) := by
  unfold voteOutcomeToStatus
  cases h : evaluateVote r t with
  | none => simp
  | some o => cases o <;> simp

@[legal_auxiliary "三值公历月内辅助引理：withinCalendarMonths 完整三态刻画"]
theorem withinCalendarMonths_spec (s a : Ymd) (m : Nat) :
    (withinCalendarMonths s a m = .established ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addMonthsClamped? m = some c ∧ a.le c = true) ∧
    (withinCalendarMonths s a m = .negated ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addMonthsClamped? m = some c ∧ a.le c = false) := by
  unfold withinCalendarMonths
  by_cases hs : s.valid = true
  · by_cases ha : a.valid = true
    · by_cases hlt : a.lt s = false
      · simp only [hs, ha, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hadd : s.addMonthsClamped? m with
        | none => simp
        | some c =>
          simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
            Option.some.injEq, exists_eq_left']
          exact ⟨trivial, trivial⟩
      · have hlt' : a.lt s = true := by cases h : a.lt s <;> simp_all
        simp [hs, ha, hlt']
    · have ha' : a.valid = false := by cases h : a.valid <;> simp_all
      simp [hs, ha']
  · have hs' : s.valid = false := by cases h : s.valid <;> simp_all
    simp [hs']

@[legal_auxiliary "三值公历满月辅助引理：reachedCalendarMonths 完整三态刻画"]
theorem reachedCalendarMonths_spec (s a : Ymd) (m : Nat) :
    (reachedCalendarMonths s a m = .established ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addMonthsClamped? m = some c ∧ c.le a = true) ∧
    (reachedCalendarMonths s a m = .negated ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addMonthsClamped? m = some c ∧ c.le a = false) := by
  unfold reachedCalendarMonths
  by_cases hs : s.valid = true
  · by_cases ha : a.valid = true
    · by_cases hlt : a.lt s = false
      · simp only [hs, ha, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hadd : s.addMonthsClamped? m with
        | none => simp
        | some c =>
          simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
            Option.some.injEq, exists_eq_left']
          exact ⟨trivial, trivial⟩
      · have hlt' : a.lt s = true := by cases h : a.lt s <;> simp_all
        simp [hs, ha, hlt']
    · have ha' : a.valid = false := by cases h : a.valid <;> simp_all
      simp [hs, ha']
  · have hs' : s.valid = false := by cases h : s.valid <;> simp_all
    simp [hs']

end CnLaw.Semantics.Constitutional.HongKongBasicLaw
