import CnLaw.Generated.Social.WorkInjuryRegulationArticle43
import CnLaw.Kernel.Organization

/-!
《工伤保险条例》第四十三条第三款（2010 年修订，2011-01-01 起施行）。
借调关系及事故是否发生在借调期间、是否属于工伤事故伤害，均由外部查明。
只核验本款的单位责任，不判定工伤、协议效力或各项待遇的支付来源。
-/
namespace CnLaw.Semantics.WorkInjurySecondment

open CnLaw.Organization

inductive UnitRole where
  | originalEmployer
  | borrowingUnit
  deriving DecidableEq, Repr

/-- 内部安排的已知情况。无约定、存在其他办法和未查明分别记录。 -/
inductive Arrangement where
  | noAgreement
  | borrowerCoversCosts
  | otherTerms
  | unknown
  deriving DecidableEq, Repr

/-- 适用时，两单位可以约定补偿办法。记录约定不代表确认其效力。 -/
inductive Assessment where
  | outsideScope
  | pending
  | mayAgreeOnCompensation (liable : UnitRole) (reported : Arrangement)
  deriving DecidableEq, Repr

def assess (duringSecondment workAccident : FactStatus) (terms : Arrangement) : Assessment :=
  match duringSecondment.and workAccident with
  | .negated => .outsideScope
  | .undetermined => .pending
  | .established => .mayAgreeOnCompensation .originalEmployer terms

/-- 只提取本款确定的责任主体。 -/
def Assessment.liableUnit : Assessment → Option UnitRole
  | .mayAgreeOnCompensation unit _ => some unit
  | _ => none

theorem article_path :
    Generated.WorkInjuryRegulationArticle43.sec_43.hasPath [3] = true := by decide

theorem applies_iff (d w : FactStatus) (a b : Arrangement) (u : UnitRole) :
    assess d w a = .mayAgreeOnCompensation u b ↔
      d = .established ∧ w = .established ∧ u = .originalEmployer ∧ b = a := by
  cases d <;> cases w <;> simp [assess, FactStatus.and, eq_comm]

theorem outside_iff (d w : FactStatus) (a : Arrangement) :
    assess d w a = .outsideScope ↔ d = .negated ∨ w = .negated := by
  cases d <;> cases w <;> simp [assess, FactStatus.and]

theorem pending_iff (d w : FactStatus) (a : Arrangement) :
    assess d w a = .pending ↔
      d ≠ .negated ∧ w ≠ .negated ∧ (d = .undetermined ∨ w = .undetermined) := by
  cases d <;> cases w <;> simp [assess, FactStatus.and]

theorem no_unit_iff (d w : FactStatus) (a : Arrangement) :
    (assess d w a).liableUnit = none ↔ d ≠ .established ∨ w ≠ .established := by
  cases d <;> cases w <;> simp [assess, FactStatus.and, Assessment.liableUnit]

theorem agreement_independent (d w : FactStatus) (a b : Arrangement) :
    (assess d w a).liableUnit = (assess d w b).liableUnit := by
  cases d <;> cases w <;> rfl

theorem borrower_never_selected (d w : FactStatus) (a : Arrangement) :
    (assess d w a).liableUnit ≠ some .borrowingUnit := by
  cases d <;> cases w <;> simp [assess, FactStatus.and, Assessment.liableUnit]

theorem original_for_all_terms (a : Arrangement) :
    (assess .established .established a).liableUnit = some .originalEmployer := rfl

end CnLaw.Semantics.WorkInjurySecondment
