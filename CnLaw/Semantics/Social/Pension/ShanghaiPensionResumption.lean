import Std.Time.Date.PlainDate
import CnLaw.Semantics.Shared.LookupProvisionGenerated

/-!
沪人社规〔2024〕4号第五部分第（五）项。第十三部分规定的版本
（2024-05-01 至 2029-04-30）对个案适用、上海城乡居保身份和事实均由外部核定。
只追踪同一次服刑，起发月不表示实际到账日或补发处理。
-/

namespace CnLaw.Semantics.ShanghaiPensionResumption

open Std.Time (PlainDate)

/-- 服刑发生在领取养老金期间，社区矫正身份按此次服刑核定。 -/
structure Episode where
  servingDuringReceipt : Bool
  communityCorrection : Bool

def triggersStop (e : Episode) : Bool :=
  e.servingDuringReceipt && !e.communityCorrection

/-- 申请指本人携相关材料到经办机构办妥手续。审核指经办机构已审核可恢复。
同日先后由外部确认。未申请、未审核时不虚构日期。 -/
inductive Progress where
  | serving
  | completed (completion : PlainDate)
  | applied (completion application : PlainDate)
  | reviewed (completion application review : PlainDate)

inductive Outcome where
  | outsideRule
  | suspended
  | awaitingApplication
  | awaitingReview
  | inconsistentDates
  | resumeFrom (year month : Int)
  deriving DecidableEq, Repr

def dateKey (d : PlainDate) : Int :=
  d.year.toInt * 10000 + d.month.toInt * 100 + d.day.toInt

def nextMonth (d : PlainDate) : Outcome :=
  if d.month.toInt = 12 then .resumeFrom (d.year.toInt + 1) 1
  else .resumeFrom d.year.toInt (d.month.toInt + 1)

/-- 将年月换算为连续月序，十二月跨年也恰好前进一个月。 -/
theorem next_month_exact (a : PlainDate) :
    match nextMonth a with
    | .resumeFrom y m => 12 * y + m = 12 * a.year.toInt + a.month.toInt + 1
    | _ => False := by
  by_cases h : a.month.toInt = 12 <;> simp [nextMonth, h] <;> omega

def assess (e : Episode) (p : Progress) : Outcome :=
  if triggersStop e then
    match p with
    | .serving => .suspended
    | .completed _ => .awaitingApplication
    | .applied c a =>
      if dateKey c ≤ dateKey a then .awaitingReview else .inconsistentDates
    | .reviewed c a r =>
      if dateKey c ≤ dateKey a ∧ dateKey a ≤ dateKey r then nextMonth a
      else .inconsistentDates
  else .outsideRule

theorem suspended_iff (e : Episode) :
    assess e .serving = .suspended ↔
      e.servingDuringReceipt = true ∧ e.communityCorrection = false := by
  simp [assess, triggersStop]

theorem community_excluded (b : Bool) (p : Progress) :
    assess ⟨b, true⟩ p = .outsideRule := by
  simp [assess, triggersStop]

theorem outside_receipt (b : Bool) (p : Progress) :
    assess ⟨false, b⟩ p = .outsideRule := by
  rfl

theorem completion_alone (e : Episode) (h : triggersStop e = true) (c : PlainDate) :
    assess e (.completed c) = .awaitingApplication := by
  simp [assess, h]

theorem before_review (e : Episode) (h : triggersStop e = true) (c a : PlainDate) :
    assess e (.applied c a) =
      if dateKey c ≤ dateKey a then .awaitingReview else .inconsistentDates := by
  simp [assess, h]

theorem inconsistent_review_iff (e : Episode) (c a r : PlainDate) :
    assess e (.reviewed c a r) = .inconsistentDates ↔
      triggersStop e = true ∧ (dateKey a < dateKey c ∨ dateKey r < dateKey a) := by
  by_cases h : triggersStop e = true <;> by_cases m : a.month.toInt = 12 <;>
    simp [assess, nextMonth, h, m] <;> omega

/-- 对所有合法时序，审核日期只参与时序校验，起发月始终以申请日所在月为基准。 -/
theorem reviewed_iff (e : Episode) (c a r : PlainDate) :
    assess e (.reviewed c a r) = nextMonth a ↔
      triggersStop e = true ∧ dateKey c ≤ dateKey a ∧ dateKey a ≤ dateKey r := by
  by_cases h : triggersStop e = true <;> by_cases m : a.month.toInt = 12 <;>
    simp [assess, nextMonth, h, m]

def aprilCase : Outcome :=
  assess ⟨true, false⟩ (.reviewed ⟨2026, 3, 31, by decide⟩
    ⟨2026, 4, 2, by decide⟩ ⟨2026, 4, 20, by decide⟩)

theorem march_april_may : aprilCase = .resumeFrom 2026 5 := by decide

theorem december_application_january_review :
    assess ⟨true, false⟩ (.reviewed ⟨2026, 12, 1, by decide⟩
      ⟨2026, 12, 31, by decide⟩ ⟨2027, 1, 5, by decide⟩) = .resumeFrom 2027 1 := by decide

theorem corpus_window :
    [20240430, 20240501, 20290430, 20290501].map (fun d =>
      (CorpusPosition.pinAt "shanghai_resident_pension_implementation" d ⟨0, 0⟩ [5, 5]).isSome)
      = [false, true, true, false] := by decide

end CnLaw.Semantics.ShanghaiPensionResumption
