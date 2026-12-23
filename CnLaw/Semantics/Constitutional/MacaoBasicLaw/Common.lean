import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国澳门特别行政区基本法》共用基础定义与统一版别家族

- **正式法名**：中华人民共和国澳门特别行政区基本法（全国目录 `cn_02_024`）
- **版本与施行日期**：1993 年 3 月 31 日第八届全国人民代表大会第一次会议通过，同日公布，自 `1999-12-20` 起施行
- **本文件职责**：
  1. 声明唯一版别家族 `macaoBasicLawFamily`（`@[legal_edition_family]`），供本专题各章通过 `macaoBasicLawFamily.source` 统一内联主法源；
  2. 提供澳门特别行政区成立日（`1999-12-20`）与成立前一日（`1999-12-19`）的精确公历 `Ymd` 常量，供第 5、120、145 条等时间边界模型共用；
  3. 提供少量与具体法条无关的三态 `FactStatus` 逻辑组合辅助与引理（全部标记 `@[legal_auxiliary]`），保证任何待证事实的 `.undetermined` 状态不被静默塌缩为 `.negated`。
-/

namespace CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common

open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 《中华人民共和国澳门特别行政区基本法》已登记制定版别（1993-03-31 通过，1999-12-20 施行）。 -/
inductive Edition where
  | enacted1993
  deriving DecidableEq, Repr

/-- 《中华人民共和国澳门特别行政区基本法》统一版别家族（`cn_02_024`）。 -/
@[legal_edition_family]
def macaoBasicLawFamily : CnLaw.Edition.Family Edition :=
  { instrument := "cn_02_024"
    registered := [(.enacted1993, ⟨⟨"cn_02_024", "1999-12-20"⟩, "中华人民共和国澳门特别行政区基本法"⟩)]
    nonempty := by decide
    sameInstrument := by decide
    uniqueKeys := by decide
    uniqueValues := by decide
    pinnedVersions := [] }

/-- 澳门特别行政区成立日期：1999 年 12 月 20 日。 -/
@[legal_auxiliary "澳门特别行政区成立及基本法施行基准公历日期（1999-12-20），供第5条、第120条、第145条共享。"]
def macaoEstablishmentDate : Ymd := ⟨1999, 12, 20⟩

/-- 澳门特别行政区成立前一日：1999 年 12 月 19 日（第 120 条第 1 款与第 145 条第 3 款法定年期分界日）。 -/
@[legal_auxiliary "第120条第1款与第145条第3款规定的1999年12月19日年期分界公历日期常量。"]
def macaoPreHandoverCutoff : Ymd := ⟨1999, 12, 19⟩

/-- 三态列表析取：任一元素为 `.established` 即成立，全部为 `.negated` 才否定，否则保留 `.undetermined`。 -/
@[legal_auxiliary "纯强克林三态析取列表规约，保留未决状态不塌缩为否定。"]
def anyStatus : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => FactStatus.or x (anyStatus xs)

/-- 带例外条件的强克林规则：原则条件 `base` 成立且例外 `exception` 已否定方为成立；任一反面确定则否定；其余保留未决。 -/
@[legal_auxiliary "原则加例外（除……外）结构的强克林三态求值函数。"]
def unlessException (base exception : FactStatus) : FactStatus :=
  FactStatus.and base (FactStatus.not exception)

/-- 条件性义务/后果求值：触发前提 `trigger` 成立时返回结论 `consequence`；前提否定时返回 `whenFalse`；前提未决时保留 `.undetermined`。 -/
@[legal_auxiliary "条件触发规则的三态求值函数，确保前提未决时不静默塌缩为否定。"]
def whenStatus (trigger consequence whenFalse : FactStatus) : FactStatus :=
  match trigger with
  | .established => consequence
  | .negated => whenFalse
  | .undetermined => .undetermined

@[legal_auxiliary "纯三态析取成立充要引理。"]
theorem anyStatus_eq_established_iff : ∀ (xs : List FactStatus),
    anyStatus xs = .established ↔ ∃ x ∈ xs, x = .established
  | [] => by simp [anyStatus]
  | x :: xs => by
    unfold anyStatus
    cases x with
    | established =>
      simp [FactStatus.or]
    | negated =>
      have h : FactStatus.or .negated (anyStatus xs) = anyStatus xs := by
        cases anyStatus xs <;> rfl
      rw [h, anyStatus_eq_established_iff xs]
      simp
    | undetermined =>
      have h : FactStatus.or .undetermined (anyStatus xs) = .established ↔
          anyStatus xs = .established := by
        cases anyStatus xs <;> decide
      rw [h, anyStatus_eq_established_iff xs]
      simp

@[legal_auxiliary "纯三态析取否定充要引理。"]
theorem anyStatus_eq_negated_iff : ∀ (xs : List FactStatus),
    anyStatus xs = .negated ↔ ∀ x ∈ xs, x = .negated
  | [] => by simp [anyStatus]
  | x :: xs => by
    simp only [anyStatus, FactStatus.or_eq_negated_iff, List.mem_cons, forall_eq_or_imp]
    rw [anyStatus_eq_negated_iff xs]

@[legal_auxiliary "原则加例外规则成立充要引理。"]
theorem unlessException_eq_established_iff (base exc : FactStatus) :
    unlessException base exc = .established ↔ base = .established ∧ exc = .negated := by
  cases base <;> cases exc <;> decide

@[legal_auxiliary "原则加例外规则未决传播引理：前提成立且例外未决时整体保持未决。"]
theorem unlessException_undetermined_of_exc (exc : FactStatus) (h : exc = .undetermined) :
    unlessException .established exc = .undetermined := by
  subst h
  rfl

@[legal_auxiliary "纯强克林合取否定充要引理。"]
theorem and_eq_negated_iff (a b : FactStatus) :
    FactStatus.and a b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯强克林析取成立充要引理。"]
theorem or_eq_established_iff (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯强克林否定成立充要引理。"]
theorem not_eq_established_iff (a : FactStatus) :
    FactStatus.not a = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "纯强克林否定之否定充要引理。"]
theorem not_eq_negated_iff (a : FactStatus) :
    FactStatus.not a = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "纯强克林合取列表否定充要引理。"]
theorem all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, and_eq_negated_iff, List.mem_cons, exists_eq_or_imp]
    rw [all_eq_negated_iff xs]

@[legal_auxiliary "原则加例外规则否定充要引理。"]
theorem unlessException_eq_negated_iff (base exc : FactStatus) :
    unlessException base exc = .negated ↔ base = .negated ∨ exc = .established := by
  cases base <;> cases exc <;> decide

@[legal_auxiliary "条件触发规则成立充要引理。"]
theorem whenStatus_eq_established_iff (t c w : FactStatus) :
    whenStatus t c w = .established ↔
      (t = .established ∧ c = .established) ∨ (t = .negated ∧ w = .established) := by
  cases t <;> cases c <;> cases w <;> decide

@[legal_auxiliary "条件触发规则否定充要引理。"]
theorem whenStatus_eq_negated_iff (t c w : FactStatus) :
    whenStatus t c w = .negated ↔
      (t = .established ∧ c = .negated) ∨ (t = .negated ∧ w = .negated) := by
  cases t <;> cases c <;> cases w <;> decide

end CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common
