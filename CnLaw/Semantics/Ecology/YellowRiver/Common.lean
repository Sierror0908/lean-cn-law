import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国黄河保护法》未认领条款专题共用辅助工具（纯数学与日历辅助）

本文件仅存放《中华人民共和国黄河保护法》（`cn_07_022`，2022-10-30 通过，2023-04-01 施行）
未认领 104 条专题八个实质章节模块共用的纯技术辅助定义与三值强克林逻辑、整数阈值及公历日期比较引理，
全部显式标记 `@[legal_auxiliary]`，不包含任何无绑定的独立法律判断。
-/

namespace CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint

open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 本法施行基准公历日期（2023 年 4 月 1 日），供第 122 条施行日精确边界比较使用。 -/
@[legal_auxiliary "2023-04-01 施行基准公历日期常量，供第 122 条精确日期比较使用"]
def effectiveDate20230401 : Ymd := ⟨2023, 4, 1⟩

/-- 三值强克林逻辑析取列表折叠（空列表为 negated）。 -/
@[legal_auxiliary "三值强克林逻辑多条件析取辅助函数"]
def fsAny : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => FactStatus.or x (fsAny xs)

/-- 三值强克林蕴涵（前提不成立或结论成立即为合规/不触发违约，未核定前提且结论未成立时保持 undetermined）。 -/
@[legal_auxiliary "三值强克林条件义务蕴涵辅助函数"]
def fsImplies (prem concl : FactStatus) : FactStatus :=
  prem.not.or concl

/-- 将可选自然数与下界阈值转为三态 `FactStatus`（`bound ≤ n` 为成立），`none` 保持 `.undetermined`。 -/
@[legal_auxiliary "将可选自然数与下界阈值转为三态 FactStatus，防止未查明数值静默塌缩为否定"]
def geNatStatus (v : Option Nat) (bound : Nat) : FactStatus :=
  match v with
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (bound ≤ n))

/-- 将可选自然数与严格上界阈值转为三态 `FactStatus`（`n < bound` 为成立），`none` 保持 `.undetermined`。 -/
@[legal_auxiliary "将可选自然数与严格上界阈值转为三态 FactStatus，防止未查明数值静默塌缩为否定"]
def ltNatStatus (v : Option Nat) (bound : Nat) : FactStatus :=
  match v with
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (n < bound))

/-- 将可选自然数对 `(实际值, 阈值)` 转为三态 `FactStatus`（`阈值 ≤ 实际值` 为成立，对应“达到……以上”含本数）。 -/
@[legal_auxiliary "将可选同口径整数对 (实际值, 阈值) 转为达到以上（含本数）三态判定"]
def gePairNatStatus (v : Option (Nat × Nat)) : FactStatus :=
  match v with
  | none => .undetermined
  | some (actual, threshold) => FactStatus.ofBool (decide (threshold ≤ actual))

/-- 将可选自然数对 `(实际值, 上限)` 转为三态 `FactStatus`（`上限 < 实际值` 为成立，对应严格“超过”）。 -/
@[legal_auxiliary "将可选同口径整数对 (实际值, 上限) 转为严格超过三态判定"]
def gtPairNatStatus (v : Option (Nat × Nat)) : FactStatus :=
  match v with
  | none => .undetermined
  | some (actual, cap) => FactStatus.ofBool (decide (cap < actual))

/-- 将可选自然数对 `(实际值, 上限)` 转为三态 `FactStatus`（`实际值 ≤ 上限` 为成立，对应“不超过/符合定额”）。 -/
@[legal_auxiliary "将可选同口径整数对 (实际值, 上限) 转为不超过上限三态判定"]
def lePairNatStatus (v : Option (Nat × Nat)) : FactStatus :=
  match v with
  | none => .undetermined
  | some (actual, cap) => FactStatus.ofBool (decide (actual ≤ cap))

/-- 精确公历日期不早于基准日判定（任一日期非法时保持 `.undetermined`）。 -/
@[legal_auxiliary "公历日期不早于基准日三态判定，底层调用 CnLaw.Kernel.TimePeriod.Ymd.valid 与 Ymd.le"]
def ymdOnOrAfterStatus (d threshold : Ymd) : FactStatus :=
  if !d.valid || !threshold.valid then
    .undetermined
  else
    FactStatus.ofBool (threshold.le d)

/-- 三态明列成员身份：已查明命中明列项（`named val`）、已查明排除全部明列项（`excluded`）或明列成员身份待核查（`unknown`）。 -/
@[legal_auxiliary "三态明列成员身份包装类型，严格区分命中明列项、已排除全部明列项与成员身份未知"]
inductive NamedMembership (α : Type) where
  | named (val : α)
  | excluded
  | unknown
  deriving DecidableEq

/-- 将 `NamedMembership` 转为三态 `FactStatus`（`named _` 为 `.established`，`excluded` 为 `.negated`，`unknown` 为 `.undetermined`）。 -/
@[legal_auxiliary "三态明列成员身份转 FactStatus 辅助函数"]
def namedMembershipStatus {α : Type} : NamedMembership α → FactStatus
  | .named _ => .established
  | .excluded => .negated
  | .unknown => .undetermined

@[legal_auxiliary "三态明列成员身份转 FactStatus 完整三态刻画引理"]
theorem namedMembershipStatus_spec {α : Type} (m : NamedMembership α) :
    (namedMembershipStatus m = .established ↔ ∃ x, m = .named x) ∧
    (namedMembershipStatus m = .negated ↔ m = .excluded) ∧
    (namedMembershipStatus m = .undetermined ↔ m = .unknown) := by
  cases m <;> simp [namedMembershipStatus]

@[legal_auxiliary "三值强克林逻辑恒等引理：and 否定当且仅当任一分量为 negated"]
theorem fs_and_eq_negated_iff (a b : FactStatus) :
    FactStatus.and a b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：or 成立当且仅当任一分量为 established"]
theorem fs_or_eq_established_iff (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：not 成立当且仅当原值为 negated"]
theorem fs_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：not 否定当且仅当原值为 established"]
theorem fs_not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：all 空表为 established"]
theorem fs_all_nil_eq_established_iff : FactStatus.all [] = .established ↔ True := by
  decide

@[legal_auxiliary "三值强克林逻辑恒等引理：all 空表不为 negated"]
theorem fs_all_nil_eq_negated_iff : FactStatus.all [] = .negated ↔ False := by
  decide

@[legal_auxiliary "三值强克林逻辑恒等引理：all 非空表成立展开"]
theorem fs_all_cons_eq_established_iff (x : FactStatus) (xs : List FactStatus) :
    FactStatus.all (x :: xs) = .established ↔
      x = .established ∧ FactStatus.all xs = .established := by
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_auxiliary "三值强克林逻辑恒等引理：all 非空表否定展开"]
theorem fs_all_cons_eq_negated_iff (x : FactStatus) (xs : List FactStatus) :
    FactStatus.all (x :: xs) = .negated ↔
      x = .negated ∨ FactStatus.all xs = .negated := by
  simp [FactStatus.all, fs_and_eq_negated_iff]

@[legal_auxiliary "三值强克林逻辑恒等引理：fsAny 空表不为 established"]
theorem fs_any_nil_eq_established_iff : fsAny [] = .established ↔ False := by
  decide

@[legal_auxiliary "三值强克林逻辑恒等引理：fsAny 空表为 negated"]
theorem fs_any_nil_eq_negated_iff : fsAny [] = .negated ↔ True := by
  decide

@[legal_auxiliary "三值强克林逻辑恒等引理：fsAny 非空表成立展开"]
theorem fs_any_cons_eq_established_iff (x : FactStatus) (xs : List FactStatus) :
    fsAny (x :: xs) = .established ↔
      x = .established ∨ fsAny xs = .established := by
  simp [fsAny, fs_or_eq_established_iff]

@[legal_auxiliary "三值强克林逻辑恒等引理：fsAny 非空表否定展开"]
theorem fs_any_cons_eq_negated_iff (x : FactStatus) (xs : List FactStatus) :
    fsAny (x :: xs) = .negated ↔
      x = .negated ∧ fsAny xs = .negated := by
  simp [fsAny, FactStatus.or_eq_negated_iff]

@[legal_auxiliary "三值强克林逻辑恒等引理：fsImplies 成立当且仅当前提为 negated 或结论为 established"]
theorem fs_implies_eq_established_iff (p q : FactStatus) :
    fsImplies p q = .established ↔ p = .negated ∨ q = .established := by
  cases p <;> cases q <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：fsImplies 否定当且仅当前提为 established 且结论为 negated"]
theorem fs_implies_eq_negated_iff (p q : FactStatus) :
    fsImplies p q = .negated ↔ p = .established ∧ q = .negated := by
  cases p <;> cases q <;> decide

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

@[legal_auxiliary "三值阈值辅助引理：gePairNatStatus 完整三态刻画"]
theorem gePairNatStatus_spec (v : Option (Nat × Nat)) :
    (gePairNatStatus v = .established ↔ ∃ a t, v = some (a, t) ∧ t ≤ a) ∧
    (gePairNatStatus v = .negated ↔ ∃ a t, v = some (a, t) ∧ a < t) ∧
    (gePairNatStatus v = .undetermined ↔ v = none) := by
  cases v with
  | none => simp [gePairNatStatus]
  | some p =>
    rcases p with ⟨a, t⟩
    simp only [gePairNatStatus, fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, Option.some.injEq, Prod.mk.injEq]
    refine ⟨⟨fun h => ⟨a, t, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨h1, h2⟩, h⟩ => h1 ▸ h2 ▸ h⟩,
      ⟨fun h => ⟨a, t, ⟨rfl, rfl⟩, by omega⟩, fun ⟨_, _, ⟨h1, h2⟩, h⟩ => by subst h1; subst h2; omega⟩,
      by cases h : decide (t ≤ a) <;> simp [FactStatus.ofBool]⟩

@[legal_auxiliary "三值阈值辅助引理：gtPairNatStatus 完整三态刻画"]
theorem gtPairNatStatus_spec (v : Option (Nat × Nat)) :
    (gtPairNatStatus v = .established ↔ ∃ a c, v = some (a, c) ∧ c < a) ∧
    (gtPairNatStatus v = .negated ↔ ∃ a c, v = some (a, c) ∧ a ≤ c) ∧
    (gtPairNatStatus v = .undetermined ↔ v = none) := by
  cases v with
  | none => simp [gtPairNatStatus]
  | some p =>
    rcases p with ⟨a, c⟩
    simp only [gtPairNatStatus, fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, Option.some.injEq, Prod.mk.injEq]
    refine ⟨⟨fun h => ⟨a, c, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨h1, h2⟩, h⟩ => h1 ▸ h2 ▸ h⟩,
      ⟨fun h => ⟨a, c, ⟨rfl, rfl⟩, by omega⟩, fun ⟨_, _, ⟨h1, h2⟩, h⟩ => by subst h1; subst h2; omega⟩,
      by cases h : decide (c < a) <;> simp [FactStatus.ofBool]⟩

@[legal_auxiliary "三值阈值辅助引理：lePairNatStatus 完整三态刻画"]
theorem lePairNatStatus_spec (v : Option (Nat × Nat)) :
    (lePairNatStatus v = .established ↔ ∃ a c, v = some (a, c) ∧ a ≤ c) ∧
    (lePairNatStatus v = .negated ↔ ∃ a c, v = some (a, c) ∧ c < a) ∧
    (lePairNatStatus v = .undetermined ↔ v = none) := by
  cases v with
  | none => simp [lePairNatStatus]
  | some p =>
    rcases p with ⟨a, c⟩
    simp only [lePairNatStatus, fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, Option.some.injEq, Prod.mk.injEq]
    refine ⟨⟨fun h => ⟨a, c, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨h1, h2⟩, h⟩ => h1 ▸ h2 ▸ h⟩,
      ⟨fun h => ⟨a, c, ⟨rfl, rfl⟩, by omega⟩, fun ⟨_, _, ⟨h1, h2⟩, h⟩ => by subst h1; subst h2; omega⟩,
      by cases h : decide (a ≤ c) <;> simp [FactStatus.ofBool]⟩

@[legal_auxiliary "三值公历日期不早于基准日辅助引理：ymdOnOrAfterStatus 完整三态刻画"]
theorem ymdOnOrAfterStatus_spec (d t : Ymd) :
    (ymdOnOrAfterStatus d t = .established ↔
      d.valid = true ∧ t.valid = true ∧ t.le d = true) ∧
    (ymdOnOrAfterStatus d t = .negated ↔
      d.valid = true ∧ t.valid = true ∧ t.le d = false) ∧
    (ymdOnOrAfterStatus d t = .undetermined ↔
      d.valid = false ∨ t.valid = false) := by
  unfold ymdOnOrAfterStatus
  cases hd : d.valid <;> cases ht : t.valid <;> simp [fs_ofBool_eq_established_iff,
    fs_ofBool_eq_negated_iff]
  cases hle : t.le d <;> simp [FactStatus.ofBool]

end CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint
