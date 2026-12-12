import CnLaw.Kernel.RulePair

/-!
《中华人民共和国行政许可法》（2019 年 4 月 23 日修正施行）第六十九条。
https://qhca.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_954fae3da24640c396747eb94c697709.html
Scope: a licence already granted. All inputs are established facts, including the
causal link between improper means and acquisition, and the prospective public risk.
-/
namespace CnLaw.Semantics.LicenseRevocation

open CnLaw.RulePair

/-- 第一款第一至五项。第四项涵盖不具备申请资格或不符合法定条件。 -/
inductive Ground where
  | abuseOrNeglect | excessOfPower | proceduralViolation | ineligibleOrUnqualified | otherLawfulGround
  deriving Repr

inductive Means where
  | deception | bribery | otherImproper
  deriving Repr

structure Facts where
  grounds : List Ground
  grantingOrSuperiorAgency : Bool
  interestedPartyRequest : Bool
  exOfficio : Bool
  obtainedBy : List Means
  seriousPublicHarmPossible : Bool
  deriving Repr

/-- The agency and initiation requirements here are specific to paragraph 1. -/
def firstApplies (f : Facts) : Bool :=
  !f.grounds.isEmpty && f.grantingOrSuperiorAgency &&
    (f.interestedPartyRequest || f.exOfficio)

inductive Decision where
  | outside | mayRevoke | mustRevoke | doNotRevoke
  deriving DecidableEq, Repr

def first : Rule Facts Decision :=
  ⟨firstApplies, Facts.seriousPublicHarmPossible, .mayRevoke⟩

def second : Rule Facts Decision :=
  ⟨fun f => !f.obtainedBy.isEmpty, Facts.seriousPublicHarmPossible, .mustRevoke⟩

/-- A duty rules out discretion to retain. This does not select the historical basis. -/
def decision (f : Facts) : Decision :=
  if second.active f then second.effect
  else if first.active f then first.effect
  else if first.applies f || second.applies f then .doNotRevoke
  else .outside

theorem first_iff (f : Facts) :
    firstApplies f = true ↔ f.grounds ≠ [] ∧ f.grantingOrSuperiorAgency = true ∧
      (f.interestedPartyRequest = true ∨ f.exOfficio = true) := by
  simp [firstApplies, and_assoc]

theorem must_iff (f : Facts) :
    decision f = .mustRevoke ↔ f.obtainedBy ≠ [] ∧ f.seriousPublicHarmPossible = false := by
  cases h : f.seriousPublicHarmPossible <;> cases a : firstApplies f <;>
    cases b : f.obtainedBy <;> simp [decision, first, second, Rule.active, h, a, b]

theorem may_iff (f : Facts) :
    decision f = .mayRevoke ↔ firstApplies f = true ∧ f.obtainedBy = [] ∧
      f.seriousPublicHarmPossible = false := by
  cases h : f.seriousPublicHarmPossible <;> cases a : firstApplies f <;>
    cases b : f.obtainedBy <;> simp [decision, first, second, Rule.active, h, a, b]

theorem public_interest_iff (f : Facts) :
    decision f = .doNotRevoke ↔ (firstApplies f = true ∨ f.obtainedBy ≠ []) ∧
      f.seriousPublicHarmPossible = true := by
  cases h : f.seriousPublicHarmPossible <;> cases a : firstApplies f <;>
    cases b : f.obtainedBy <;> simp [decision, first, second, Rule.active, h, a, b]

theorem outside_iff (f : Facts) :
    decision f = .outside ↔ firstApplies f = false ∧ f.obtainedBy = [] := by
  cases h : f.seriousPublicHarmPossible <;> cases a : firstApplies f <;>
    cases b : f.obtainedBy <;> simp [decision, first, second, Rule.active, h, a, b]

/-- Actual revocation under a specified paragraph, independent of the forecast. -/
inductive Record where
  | noRevocation
  | underFirst (lawfulRightsDamaged : Bool)
  | underSecond
  deriving DecidableEq, Repr

inductive Consequence where
  | unsupportedBasis | noTrigger | compensationDue | licenceBenefitsUnprotected
  deriving DecidableEq, Repr

/-- Check the stated basis against the active rule. No conclusion on other remedies. -/
def consequence (f : Facts) : Record → Consequence
  | .noRevocation => .noTrigger
  | .underFirst loss =>
    if first.active f then (if loss then .compensationDue else .noTrigger)
    else .unsupportedBasis
  | .underSecond =>
    if second.active f then .licenceBenefitsUnprotected else .unsupportedBasis

theorem compensation_iff (f : Facts) (r : Record) :
    consequence f r = .compensationDue ↔ r = .underFirst true ∧
      firstApplies f = true ∧ f.seriousPublicHarmPossible = false := by
  cases r with
  | underFirst loss => cases loss <;> simp [consequence, first, Rule.active] <;> split <;> simp_all
  | _ => simp [consequence] <;> split <;> simp

theorem benefits_iff (f : Facts) (r : Record) :
    consequence f r = .licenceBenefitsUnprotected ↔ r = .underSecond ∧
      decision f = .mustRevoke := by
  rw [must_iff]
  cases r with
  | underFirst loss => cases loss <;> simp [consequence] <;> split <;> simp
  | _ => simp [consequence, second, Rule.active]

theorem unsupported_iff (f : Facts) (r : Record) :
    consequence f r = .unsupportedBasis ↔
      ((∃ loss, r = .underFirst loss) ∧ (firstApplies f = false ∨ f.seriousPublicHarmPossible = true)) ∨
      (r = .underSecond ∧ (f.obtainedBy = [] ∨ f.seriousPublicHarmPossible = true)) := by
  cases r <;> cases h : f.seriousPublicHarmPossible <;> cases a : firstApplies f <;>
    cases b : f.obtainedBy <;> simp [consequence, first, second, Rule.active, h, a, b] <;> split <;> simp

theorem no_trigger_iff (f : Facts) (r : Record) :
    consequence f r = .noTrigger ↔ r = .noRevocation ∨
      (r = .underFirst false ∧ firstApplies f = true ∧ f.seriousPublicHarmPossible = false) := by
  cases r with
  | underFirst loss => cases loss <;> simp [consequence, first, Rule.active] <;> split <;> simp_all
  | _ => simp [consequence] <;> split <;> simp

theorem boundary :
    let excess : Facts := ⟨[.excessOfPower], true, false, true, [], false⟩
    let fraud := { excess with grounds := [], obtainedBy := [.deception] }
    decision excess = .mayRevoke ∧ decision fraud = .mustRevoke ∧
      decision { fraud with seriousPublicHarmPossible := true } = .doNotRevoke ∧
      consequence excess (.underFirst true) = .compensationDue ∧
      consequence fraud .underSecond = .licenceBenefitsUnprotected := by
  decide

end CnLaw.Semantics.LicenseRevocation
