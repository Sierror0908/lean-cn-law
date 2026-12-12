import CnLaw.Semantics.Social.LaborDisputes.LaborDispute
import Std.Time.Date.PlainDate

/-!
# 外国人请求确认劳动关系（法释〔2025〕12号第4、21条）

法源见 corpus/labor_dispute_interp2.md 第23–29、111行。
日期是规范查询日。个案时际适用、资格与手续的认定均由外部提供。
-/

namespace CnLaw.Semantics.ForeignWorkerRecognition

open Std.Time LaborDispute

def commencement : PlainDate := PlainDate.ofYearMonthDayClip 2025 9 1

structure CaseFacts where
  interpretationApplies : Bool
  foreignNational : Bool
  domesticEmployer : Bool
  engagementEstablished : Bool
  /-- 该外国人请求确认与上述用人单位存在劳动关系。 -/
  recognitionRequested : Bool

structure Qualifications where
  permanentResidence : Bool
  workPermit : Bool
  lawfulStayOrResidenceInChina : Bool
  /-- 已按照国家有关规定办理相关手续，不从前两项推断。 -/
  prescribedFormalities : Bool

def inScope (day : PlainDate) (c : CaseFacts) : Bool :=
  decide (commencement.toEpochDay.val ≤ day.toEpochDay.val) &&
    c.interpretationApplies && c.foreignNational && c.domesticEmployer &&
    c.engagementEstablished && c.recognitionRequested

/-- 三项可以重合。未触发第4条的支持规则时，不推定驳回。 -/
def outcome (day : PlainDate) (c : CaseFacts) (q : Qualifications) : TextOutcome :=
  if inScope day c && (q.permanentResidence ||
      (q.workPermit && q.lawfulStayOrResidenceInChina) || q.prescribedFormalities)
  then .supportsSpecifiedRequest
  else .outsideModeledRule

theorem support_iff (d : PlainDate) (c : CaseFacts) (q : Qualifications) :
    outcome d c q = .supportsSpecifiedRequest ↔
      commencement.toEpochDay.val ≤ d.toEpochDay.val ∧ c.interpretationApplies ∧
      c.foreignNational ∧ c.domesticEmployer ∧ c.engagementEstablished ∧
      c.recognitionRequested ∧ (q.permanentResidence ∨
        (q.workPermit ∧ q.lawfulStayOrResidenceInChina) ∨ q.prescribedFormalities) := by
  simp [outcome, inScope, and_assoc, or_assoc]
  grind

theorem outside_iff (d : PlainDate) (c : CaseFacts) (q : Qualifications) :
    outcome d c q = .outsideModeledRule ↔
      d.toEpochDay.val < commencement.toEpochDay.val ∨ c.interpretationApplies = false ∨
      c.foreignNational = false ∨ c.domesticEmployer = false ∨
      c.engagementEstablished = false ∨ c.recognitionRequested = false ∨
      (q.permanentResidence = false ∧
        (q.workPermit = false ∨ q.lawfulStayOrResidenceInChina = false) ∧
        q.prescribedFormalities = false) := by
  simp [outcome, inScope, and_assoc, or_assoc]
  grind

theorem permanent_suffices (d : PlainDate) (c : CaseFacts) (q : Qualifications)
    (scope : inScope d c) (h : q.permanentResidence) :
    outcome d c q = .supportsSpecifiedRequest := by
  simp [outcome, scope, h]

theorem formalities_suffice (d : PlainDate) (c : CaseFacts) (q : Qualifications)
    (scope : inScope d c) (h : q.prescribedFormalities) :
    outcome d c q = .supportsSpecifiedRequest := by
  simp [outcome, scope, h]

theorem permit_route_iff (d : PlainDate) (c : CaseFacts) (q : Qualifications)
    (scope : inScope d c) (hp : q.permanentResidence = false)
    (hf : q.prescribedFormalities = false) :
    outcome d c q = .supportsSpecifiedRequest ↔
      q.workPermit ∧ q.lawfulStayOrResidenceInChina := by
  simp [outcome, scope, hp, hf]

theorem permit_alone_insufficient (d : PlainDate) (c : CaseFacts) (scope : inScope d c) :
    outcome d c ⟨false, true, false, false⟩ = .outsideModeledRule ∧
    outcome d c ⟨false, true, true, false⟩ = .supportsSpecifiedRequest := by
  simp [outcome, scope]

theorem commencement_boundary :
    let c : CaseFacts := ⟨true, true, true, true, true⟩
    let q : Qualifications := ⟨false, true, true, false⟩
    outcome (PlainDate.ofYearMonthDayClip 2025 8 31) c q = .outsideModeledRule ∧
    outcome commencement c q = .supportsSpecifiedRequest ∧
    outcome commencement c ⟨true, false, false, false⟩ = .supportsSpecifiedRequest ∧
    outcome commencement c ⟨false, false, false, true⟩ = .supportsSpecifiedRequest := by
  decide

end CnLaw.Semantics.ForeignWorkerRecognition
