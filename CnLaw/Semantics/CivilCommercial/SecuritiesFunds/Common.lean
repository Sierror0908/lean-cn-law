import CnLaw.Kernel.Edition
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LawSource
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 证券投资基金法（未认领条款全量增补）共用辅助原语

本模块仅提供《中华人民共和国证券投资基金法》（2012 年 12 月 28 日第十一届全国人民代表大会常务委员会
第三十次会议修订，2015 年 4 月 24 日第十二届全国人民代表大会常务委员会第十四次会议修正并施行，
法律编号 `cn_03_018`，版别键 `2015-04-24`）各专题模块共用的纯技术辅助定义、三值逻辑引理、
公历期间算子与精确整数“分”算术辅助函数。

本模块不承载独立实体法律规则，亦不声明全仓 `Edition.Family`（统一通过 `LawSource.SourceText.inEdition`
精确绑定版别），以确保与仓库既有模块及其他在途专题完全零冲突。
-/

namespace CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-! ## 三值逻辑（强 Kleene）组合子与双向充要引理 -/

/-- 强 Kleene 蕴涵：`a → b` 等价于 `(¬ a) ∨ b`，严格保持 `.undetermined` 不塌缩。 -/
@[legal_auxiliary "纯强 Kleene 三值蕴涵逻辑算子"]
def fsImplies (a b : FactStatus) : FactStatus :=
  a.not.or b

/-- 三值列表析取：任一项为 `.established` 则为 `.established`，全部为 `.negated` 则为 `.negated`。 -/
@[legal_auxiliary "纯强 Kleene 列表析取算子"]
def fsAny : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => x.or (fsAny xs)

/-- 若条件 `cond` 成立则取 `thenVal`，否定则取 `elseVal`，未定则按两支一致结果或 `.undetermined` 保留。 -/
@[legal_auxiliary "纯强 Kleene 三值条件分支算子"]
def fsIf (cond thenVal elseVal : FactStatus) : FactStatus :=
  (cond.and thenVal).or (cond.not.and elseVal)

@[legal_auxiliary "纯强 Kleene 合取成立充要引理"]
theorem fs_and_est (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯强 Kleene 合取否定充要引理"]
theorem fs_and_neg (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯强 Kleene 析取成立充要引理"]
theorem fs_or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯强 Kleene 析取否定充要引理"]
theorem fs_or_neg (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯强 Kleene 否定成立充要引理"]
theorem fs_not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "纯强 Kleene 否定否定充要引理"]
theorem fs_not_neg (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "纯强 Kleene 蕴涵成立充要引理"]
theorem fs_implies_est (a b : FactStatus) :
    fsImplies a b = .established ↔ a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯强 Kleene 蕴涵否定充要引理"]
theorem fs_implies_neg (a b : FactStatus) :
    fsImplies a b = .negated ↔ a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯强 Kleene 条件分支成立充要引理"]
theorem fs_if_est (c t e : FactStatus) :
    fsIf c t e = .established ↔
      (c = .established ∧ t = .established) ∨ (c = .negated ∧ e = .established) := by
  cases c <;> cases t <;> cases e <;> decide

@[legal_auxiliary "纯强 Kleene 条件分支否定充要引理"]
theorem fs_if_neg (c t e : FactStatus) :
    fsIf c t e = .negated ↔
      (c = .negated ∨ t = .negated) ∧ (c = .established ∨ e = .negated) := by
  cases c <;> cases t <;> cases e <;> decide

@[legal_auxiliary "布尔转三值成立充要引理"]
theorem fs_ofBool_est (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "布尔转三值否定充要引理"]
theorem fs_ofBool_neg (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide

@[legal_auxiliary "可选布尔转三值，缺失保持待定"]
def fsOfOptionBool : Option Bool → FactStatus
  | some true => .established
  | some false => .negated
  | none => .undetermined

@[legal_auxiliary "可选布尔转三值成立充要引理"]
theorem fsOfOptionBool_est (ob : Option Bool) :
    fsOfOptionBool ob = .established ↔ ob = some true := by
  cases ob with
  | none => decide
  | some b => cases b <;> decide

@[legal_auxiliary "可选布尔转三值否定充要引理"]
theorem fsOfOptionBool_neg (ob : Option Bool) :
    fsOfOptionBool ob = .negated ↔ ob = some false := by
  cases ob with
  | none => decide
  | some b => cases b <;> decide

@[legal_auxiliary "纯强 Kleene 列表合取成立充要引理"]
theorem fs_all_est : ∀ (xs : List FactStatus),
    FactStatus.all xs = .established ↔ ∀ x ∈ xs, x = .established :=
  FactStatus.all_eq_established_iff

@[legal_auxiliary "纯强 Kleene 列表合取否定充要引理"]
theorem fs_all_neg : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, fs_and_neg, List.mem_cons, exists_eq_or_imp]
    rw [fs_all_neg xs]

@[legal_auxiliary "纯强 Kleene 列表析取成立充要引理"]
theorem fs_any_est : ∀ (xs : List FactStatus),
    fsAny xs = .established ↔ ∃ x ∈ xs, x = .established
  | [] => by simp [fsAny]
  | x :: xs => by
    simp only [fsAny, fs_or_est, List.mem_cons, exists_eq_or_imp]
    rw [fs_any_est xs]

@[legal_auxiliary "纯强 Kleene 列表析取否定充要引理"]
theorem fs_any_neg : ∀ (xs : List FactStatus),
    fsAny xs = .negated ↔ ∀ x ∈ xs, x = .negated
  | [] => by simp [fsAny]
  | x :: xs => by
    simp only [fsAny, fs_or_neg, List.mem_cons, forall_eq_or_imp]
    rw [fs_any_neg xs]

/-! ## 精确公历日期与期间算子（基于 `CnLaw.TimePeriod.Ymd`） -/

/-- 计算两个合法有序公历日期的精确日距；任一日期非法或倒序返回 `none`（失败关闭）。 -/
@[legal_auxiliary "纯公历序数差计算，失败关闭"]
def calendarDaysBetween? (startDate endDate : Ymd) : Option Nat :=
  if startDate.valid && endDate.valid && decide (startDate.toOrdinal ≤ endDate.toOrdinal) then
    some (endDate.toOrdinal - startDate.toOrdinal)
  else
    none

/-- 判断行为日期是否落在起算日起 `limitDays` 个自然日内（`strict = false` 含端点 `≤`）。 -/
@[legal_auxiliary "纯公历日数期限判断，失败关闭"]
def withinCalendarDays (startDate actionDate : Ymd) (limitDays : Nat) (strict : Bool := false) :
    Option Bool :=
  (calendarDaysBetween? startDate actionDate).map fun d =>
    if strict then decide (d < limitDays) else decide (d ≤ limitDays)

/-- 判断提前公布/通知日期与目标事件日期之间是否满足提前 `minDays` 个自然日（`strict = false` 为 `≥`，`strict = true` 为 `>`）。 -/
@[legal_auxiliary "纯公历提前通知日距判断，失败关闭"]
def meetsAdvanceNoticeDays (noticeDate eventDate : Ymd) (minDays : Nat) (strict : Bool := false) :
    Option Bool :=
  (calendarDaysBetween? noticeDate eventDate).map fun d =>
    if strict then decide (minDays < d) else decide (minDays ≤ d)

/-- 按起算对应日（月末截断）判断行为日期是否未超过 `months` 个自然月（含截止日当天）。 -/
@[legal_auxiliary "纯公历自然月期限判断（Ymd.addMonthsClamped?），失败关闭"]
def withinCalendarMonths (startDate actionDate : Ymd) (months : Nat) : Option Bool :=
  if startDate.valid && actionDate.valid && startDate.le actionDate then
    (startDate.addMonthsClamped? months).map fun deadline => actionDate.le deadline
  else
    none

/-- 按起算对应日（闰日截断）判断行为日期是否未超过 `years` 个自然年（含截止日当天）。 -/
@[legal_auxiliary "纯公历自然年期限判断（Ymd.addYearsClamped?），失败关闭"]
def withinCalendarYears (startDate actionDate : Ymd) (years : Nat) : Option Bool :=
  if startDate.valid && actionDate.valid && startDate.le actionDate then
    (startDate.addYearsClamped? years).map fun deadline => actionDate.le deadline
  else
    none

/-- 判断从起算日到核验日是否已满 `years` 个自然年（`deadline ≤ checkDate`，即经历/保存/停业已达 `years` 年以上）。 -/
@[legal_auxiliary "纯公历满自然年门槛判断（Ymd.addYearsClamped?），失败关闭"]
def hasReachedCalendarYears (startDate checkDate : Ymd) (years : Nat) : Option Bool :=
  if startDate.valid && checkDate.valid && startDate.le checkDate then
    (startDate.addYearsClamped? years).map fun milestone => milestone.le checkDate
  else
    none

/-- 判断给定有效公历日期是否不早于法定施行日期 `effDate`；非法日期返回 `none`（失败关闭）。 -/
@[legal_auxiliary "纯公历生效日期比较，失败关闭"]
def onOrAfterEffectiveDate (effDate queryDate : Ymd) : Option Bool :=
  if effDate.valid && queryDate.valid then
    some (effDate.le queryDate)
  else
    none

@[legal_auxiliary "提前公布含端点与严格早于两口径精确分歧当且仅当日距恰好等于阈值"]
theorem meetsAdvanceNoticeDays_exact_disagreement_iff
    (noticeDate eventDate : Ymd) (minDays : Nat)
    (hv1 : noticeDate.valid = true) (hv2 : eventDate.valid = true)
    (hord : noticeDate.toOrdinal ≤ eventDate.toOrdinal) :
    meetsAdvanceNoticeDays noticeDate eventDate minDays false ≠
      meetsAdvanceNoticeDays noticeDate eventDate minDays true ↔
      eventDate.toOrdinal - noticeDate.toOrdinal = minDays := by
  simp only [meetsAdvanceNoticeDays, calendarDaysBetween?, hv1, hv2, hord, decide_true,
    Bool.and_self, ↓reduceIte, Option.map_some, ne_eq, Option.some.injEq, Bool.false_eq_true]
  constructor
  · intro h
    by_cases hle : minDays ≤ eventDate.toOrdinal - noticeDate.toOrdinal
    · by_cases hlt : minDays < eventDate.toOrdinal - noticeDate.toOrdinal
      · exfalso; exact h (by simp [hle, hlt])
      · omega
    · have hlt : ¬ (minDays < eventDate.toOrdinal - noticeDate.toOrdinal) := by omega
      exfalso; exact h (by simp [hle, hlt])
  · intro heq
    rw [heq]
    simp [Nat.lt_irrefl]

/-! ## 精确整数“分”算术与双档罚款区间辅助函数 -/

/-- 固定闭区间罚款合法性判断（单位：人民币分）：`minFen ≤ fineFen ∧ fineFen ≤ maxFen`。 -/
@[legal_auxiliary "纯整数分闭区间罚款校验"]
def inFineRange (minFen maxFen fineFen : Nat) : FactStatus :=
  FactStatus.ofBool (decide (minFen ≤ fineFen ∧ fineFen ≤ maxFen))

@[legal_auxiliary "固定闭区间罚款成立与否定充要引理"]
theorem inFineRange_iff (lo hi x : Nat) :
    (inFineRange lo hi x = .established ↔ lo ≤ x ∧ x ≤ hi) ∧
    (inFineRange lo hi x = .negated ↔ x < lo ∨ hi < x) := by
  unfold inFineRange
  by_cases h : lo ≤ x ∧ x ≤ hi
  · constructor
    · simp [h, FactStatus.ofBool]
    · simp only [decide_eq_true h, FactStatus.ofBool, reduceCtorEq, false_iff]
      omega
  · constructor
    · simp [h, FactStatus.ofBool]
    · simp only [decide_eq_false h, FactStatus.ofBool, true_iff]
      omega

/-- 常见双档罚款合法性判断（单位：人民币分）：
违法所得达到 `thresholdFen` 时处 `multLo` 倍至 `multHi` 倍罚款；
没有违法所得或违法所得不足 `thresholdFen` 时处 `fallbackLo` 至 `fallbackHi` 固定区间罚款。 -/
@[legal_auxiliary "纯整数分双档倍率/固定兜底罚款校验"]
def dualTierFineValid (thresholdFen multLo multHi fallbackLo fallbackHi gainFen fineFen : Nat) :
    FactStatus :=
  if thresholdFen ≤ gainFen then
    inFineRange (multLo * gainFen) (multHi * gainFen) fineFen
  else
    inFineRange fallbackLo fallbackHi fineFen

@[legal_auxiliary "双档倍率/固定兜底罚款成立与否定充要引理"]
theorem dualTierFineValid_iff (th mLo mHi fLo fHi gain fine : Nat) :
    (dualTierFineValid th mLo mHi fLo fHi gain fine = .established ↔
      (th ≤ gain ∧ mLo * gain ≤ fine ∧ fine ≤ mHi * gain) ∨
      (gain < th ∧ fLo ≤ fine ∧ fine ≤ fHi)) ∧
    (dualTierFineValid th mLo mHi fLo fHi gain fine = .negated ↔
      (th ≤ gain ∧ (fine < mLo * gain ∨ mHi * gain < fine)) ∨
      (gain < th ∧ (fine < fLo ∨ fHi < fine))) := by
  unfold dualTierFineValid
  by_cases h : th ≤ gain
  · have hnot : ¬ (gain < th) := by omega
    simp only [h, ↓reduceIte, (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2,
      true_and, hnot, false_and, or_false]
  · have hlt : gain < th := by omega
    simp only [h, ↓reduceIte, (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2,
      hlt, true_and, false_and, false_or]

end CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint
