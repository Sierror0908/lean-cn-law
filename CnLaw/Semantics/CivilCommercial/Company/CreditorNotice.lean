import CnLaw.Generated.CivilCommercial.CompanyLaw.Part002
import CnLaw.Generated.CivilCommercial.CivilCodeGeneral
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilTimeLimits

/-!
# 普通减资、补亏减资与清算的债权人通知、公告和行权期限

《公司法》（2023 年修订，2024 年 7 月 1 日施行）第 224 条第 2 款、第 225 条第 2 款及第 235 条第 1 款。
按《民法典》（2021 年 1 月 1 日施行）第 201、203、204 条通常规则计日。
各自以股东会作出减资决议之日或清算组成立之日为第 0 日。程序类别、行为方式均经核实，
无特别计时规定或约定，同日发生时先后顺序已经核实。只核验期限，不推断逾期即失权。
区别于 ForfeitureLifecycle 的群体排期，本模块只判断单一债权人的实际行权时限。
-/
namespace CnLaw.Semantics.CompanyLaw.CreditorNotice

open Generated

theorem sources :
    (TextPosition.ofPath? corpusDigest? Generated.CompanyLaw.sec_224 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? Generated.CompanyLaw.sec_225 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? Generated.CompanyLaw.sec_235 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? CivilCodeGeneral.sec_201 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? CivilCodeGeneral.sec_203 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? CivilCodeGeneral.sec_203 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? CivilCodeGeneral.sec_204 [1]).isSome = true := by
  decide

inductive Procedure where
  | reduction
  | lossCoverage -- 已符合第 225 条第 1 款
  | liquidation
  deriving Repr, DecidableEq

/-- 一次行为的日期证据。顺延日数针对本次期限单独核定，无顺延填 some 0。
末日是否超过截止时刻，按业务停止时间或二十四时核定，恰在截止时刻填 some false。 -/
structure Event where
  day : Nat
  extensionDays : Option Nat
  pastClosing : Option Bool
  deriving Repr, DecidableEq

inductive Timing where
  | timely
  | late
  | unresolved
  deriving Repr, DecidableEq

/-- 起算事件当天不计入日数。先于起算事件的行为不按此期间判断。 -/
private def compareDay (start span : Nat) (e : Event) : Timing :=
  match e.extensionDays with
  | none => .unresolved
  | some extra =>
    match CivilTimeLimits.afterCutoff start (start + span + extra) e.day e.pastClosing with
    | none => .unresolved
    | some false => .timely
    | some true => .late

/-- 是否在十日内完成通知。补亏减资排除第 224 条第 2 款的独立通知义务。 -/
def individualNotice (p : Procedure) (e : Event) : Option Timing :=
  if p = .lossCoverage then none else some (compareDay 0 10 e)

/-- 已核实采用报纸或国家企业信用信息公示系统的公告。 -/
def publication (p : Procedure) (e : Event) : Timing :=
  compareDay 0 (if p = .liquidation then 60 else 30) e

inductive Receipt where
  | received (day : Nat)
  | notReceived
  | unverified
  deriving Repr, DecidableEq

inductive CreditorResult where
  | demandPaymentOrSecurity (timing : Timing)
  | fileClaim (timing : Timing)
  | excludedByArt225
  deriving Repr, DecidableEq

/-- 接到通知优先按实收日算。只有已核实未接到时，才查实际公告日，不能拿公告期限代替。 -/
private def responseTime (r : Receipt) (publicationDay : Option Nat) (act : Event) : Timing :=
  match r, publicationDay with
  | .received day, _ => compareDay day 30 act
  | .notReceived, some day => compareDay day 45 act
  | _, _ => .unresolved

/-- 三条路径只比较所列条款中的请求或申报期限，不评价其他救济或实体效力。 -/
def creditor (p : Procedure) (r : Receipt) (publicationDay : Option Nat) (act : Event) :
    CreditorResult :=
  match p with
  | .reduction => .demandPaymentOrSecurity (responseTime r publicationDay act)
  | .liquidation => .fileClaim (responseTime r publicationDay act)
  | .lossCoverage => .excludedByArt225

theorem notice_excluded_iff (p : Procedure) (e : Event) :
    individualNotice p e = none ↔ p = .lossCoverage := by
  simp [individualNotice]

theorem notice_ten_days (p : Procedure) (h : p ≠ .lossCoverage) (x : Nat) :
    individualNotice p ⟨10 + x, some x, some false⟩ = some .timely ∧
    individualNotice p ⟨10 + x + 1, some x, none⟩ = some .late := by
  simp [individualNotice, h, compareDay, CivilTimeLimits.afterCutoff]

theorem publication_timely_iff (p : Procedure) (day extra : Nat) (clock : Option Bool) :
    publication p ⟨day, some extra, clock⟩ = .timely ↔
      let last := (if p = .liquidation then 60 else 30) + extra
      day < last ∨ (day = last ∧ clock = some false) := by
  unfold publication compareDay CivilTimeLimits.afterCutoff
  split <;> simp_all <;> grind

/-- 无顺延且在截止时刻前公告时，只有第 31–60 日这一区间呈现三路分歧。 -/
theorem publication_gap (day : Nat) :
    let e : Event := ⟨day, some 0, some false⟩
    (publication .reduction e = .late ∧ publication .lossCoverage e = .late ∧
     publication .liquidation e = .timely) ↔ 30 < day ∧ day ≤ 60 := by
  simp [publication, compareDay, CivilTimeLimits.afterCutoff]
  grind

theorem reduction_exception (r : Receipt) (ad : Option Nat) (e : Event) :
    creditor .lossCoverage r ad e = .excludedByArt225 ∧
    publication .lossCoverage e = publication .reduction e := by
  exact ⟨rfl, rfl⟩

/-- 一次已确认收件使两种程序的行权计时都与公告日期无关。 -/
theorem receipt_controls (p : Procedure) (day : Nat) (a b : Option Nat) (e : Event) :
    creditor p (.received day) a e = creditor p (.received day) b e := by
  cases p <;> rfl

theorem receipt_boundary (day extra : Nat) (ad : Option Nat) :
    let last := day + 30 + extra
    let onTime : Event := ⟨last, some extra, some false⟩
    let late : Event := ⟨last + 1, some extra, none⟩
    creditor .reduction (.received day) ad onTime = .demandPaymentOrSecurity .timely ∧
    creditor .reduction (.received day) ad late = .demandPaymentOrSecurity .late ∧
    creditor .liquidation (.received day) ad onTime = .fileClaim .timely ∧
    creditor .liquidation (.received day) ad late = .fileClaim .late := by
  simp [creditor, responseTime, compareDay, CivilTimeLimits.afterCutoff] <;> grind

theorem publication_boundary (day extra : Nat) :
    let last := day + 45 + extra
    let onTime : Event := ⟨last, some extra, some false⟩
    let late : Event := ⟨last + 1, some extra, none⟩
    creditor .reduction .notReceived (some day) onTime = .demandPaymentOrSecurity .timely ∧
    creditor .reduction .notReceived (some day) late = .demandPaymentOrSecurity .late ∧
    creditor .liquidation .notReceived (some day) onTime = .fileClaim .timely ∧
    creditor .liquidation .notReceived (some day) late = .fileClaim .late := by
  simp [creditor, responseTime, compareDay, CivilTimeLimits.afterCutoff] <;> grind

theorem missing_evidence (ad : Option Nat) (e : Event) :
    creditor .reduction .unverified ad e = .demandPaymentOrSecurity .unresolved ∧
    creditor .liquidation .unverified ad e = .fileClaim .unresolved ∧
    creditor .reduction .notReceived none e = .demandPaymentOrSecurity .unresolved ∧
    creditor .liquidation .notReceived none e = .fileClaim .unresolved := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 已选定起算日后，若日期逆序、顺延未核清，或恰在末日但时刻证据缺失，则保留待核。 -/
theorem receipt_unresolved_iff (day : Nat) (ad : Option Nat) (e : Event) :
    creditor .reduction (.received day) ad e = .demandPaymentOrSecurity .unresolved ↔
      e.day < day ∨ e.extensionDays = none ∨
        (∃ x, e.extensionDays = some x ∧ e.day = day + 30 + x ∧ e.pastClosing = none) := by
  cases e with
  | mk t ext clock =>
    cases ext <;> simp [creditor, responseTime, compareDay, CivilTimeLimits.afterCutoff] <;> grind

theorem two_clocks :
    let ad : Event := ⟨31, some 0, none⟩
    let act : Event := ⟨41, some 0, none⟩
    publication .reduction ad = .late ∧ publication .lossCoverage ad = .late ∧
    publication .liquidation ad = .timely ∧
    creditor .liquidation (.received 10) (some 31) act = .fileClaim .late ∧
    creditor .liquidation .notReceived (some 31) act = .fileClaim .timely ∧
    creditor .liquidation .unverified (some 31) act = .fileClaim .unresolved ∧
    creditor .reduction (.received 10) (some 20) ⟨40, some 0, none⟩ =
      .demandPaymentOrSecurity .unresolved ∧
    creditor .reduction (.received 10) (some 20) ⟨40, some 0, some true⟩ =
      .demandPaymentOrSecurity .late := by
  decide

end CnLaw.Semantics.CompanyLaw.CreditorNotice
