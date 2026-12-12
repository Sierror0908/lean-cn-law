import CnLaw.Generated.CivilCommercial.CivilCodeContracts

/-! 《中华人民共和国民法典》（2020 年通过，2021-01-01 施行）第 823、824 条。
限无特别法优先的普通客运。旅客资格与事实认定已完成，分别判断一项人身损害和一件物品。
-/
namespace CnLaw.Semantics.PassengerLiability

open Generated.CivilCodeContracts

theorem sources_live :
    sec_823.live "1" ∧ sec_823.live "2" ∧ sec_824.live "1" ∧ sec_824.live "2" := by
  decide

/-- 只收录本专题确认受保护的身份，不对其他搭乘者作反面推论。 -/
inductive Fare where
  | full | exemptByRule | concession | permittedTicketless
  deriving DecidableEq, Repr

inductive Conduct where
  | other | ordinaryNegligence | grossNegligence | intent
  deriving DecidableEq, Repr

structure Event where
  inTransit : Bool
  casualty : Bool
  healthCaused : Bool
  conduct : Conduct
  /-- 承运人已证明该行为造成伤亡。 -/
  carrierProvedCause : Bool
  carrierAtFaultForItem : Bool

/-- 第 823 条第 2 款将第 1 款的责任和例外一并适用。 -/
def personal (fare : Fare) (e : Event) : Bool :=
  match fare with
  | .full | .exemptByRule | .concession | .permittedTicketless =>
    e.inTransit && e.casualty && !e.healthCaused &&
      !(e.carrierProvedCause && (e.conduct == .intent || e.conduct == .grossNegligence))

theorem same_as_full (fare : Fare) (e : Event) :
    personal fare e = personal .full e := by
  cases fare <;> rfl

theorem personal_iff (fare : Fare) (e : Event) :
    personal fare e = true ↔
      e.inTransit = true ∧ e.casualty = true ∧ e.healthCaused = false ∧
      (e.carrierProvedCause = false ∨ (e.conduct ≠ .intent ∧ e.conduct ≠ .grossNegligence)) := by
  rw [same_as_full]
  cases h : e.carrierProvedCause <;> simp [personal, h, and_assoc]

theorem exception_iff (fare : Fare) (e : Event) (ht : e.inTransit) (hc : e.casualty) :
    personal fare e = false ↔ e.healthCaused = true ∨
      (e.carrierProvedCause = true ∧ (e.conduct = .intent ∨ e.conduct = .grossNegligence)) := by
  rw [same_as_full]
  cases h : e.healthCaused <;> simp [personal, ht, hc, h] <;> grind

inductive Item where
  | carryOn | checked
  deriving DecidableEq, Repr

inductive Condition where
  | intact | damaged | lost
  deriving DecidableEq, Repr

inductive Route where
  | noAwardUnder824 | compensate | applyFreightRules
  deriving DecidableEq, Repr

/-- 托运行李仅转介，货运责任及其期间另核。 -/
def propertyRoute (e : Event) (item : Item) (state : Condition) : Route :=
  match state, item with
  | .intact, _ => .noAwardUnder824
  | _, .checked => .applyFreightRules
  | _, .carryOn =>
    if e.inTransit && e.carrierAtFaultForItem then .compensate else .noAwardUnder824

theorem compensate_iff (e : Event) (i : Item) (s : Condition) :
    propertyRoute e i s = .compensate ↔ i = .carryOn ∧ s ≠ .intact ∧
      e.inTransit = true ∧ e.carrierAtFaultForItem = true := by
  cases i <;> cases s <;> simp [propertyRoute]

theorem freight_iff (e : Event) (i : Item) (s : Condition) :
    propertyRoute e i s = .applyFreightRules ↔ i = .checked ∧ s ≠ .intact := by
  cases i <;> cases s <;> simp [propertyRoute] <;> split <;> simp

theorem no_award_iff (e : Event) (i : Item) (s : Condition) :
    propertyRoute e i s = .noAwardUnder824 ↔ s = .intact ∨
      (i = .carryOn ∧ (e.inTransit = false ∨ e.carrierAtFaultForItem = false)) := by
  cases i <;> cases s <;> cases h : e.inTransit <;> simp [propertyRoute, h]

/-- 对同一事故，已毁损或灭失的随身物品与人身损害何时只有后者获赔。 -/
theorem personal_only_iff (fare : Fare) (e : Event) (s : Condition) (hs : s ≠ .intact) :
    (personal fare e = true ∧ propertyRoute e .carryOn s = .noAwardUnder824) ↔
      e.inTransit = true ∧ e.casualty = true ∧ e.healthCaused = false ∧
      (e.carrierProvedCause = false ∨ (e.conduct ≠ .intent ∧ e.conduct ≠ .grossNegligence)) ∧
      e.carrierAtFaultForItem = false := by
  rw [personal_iff, no_award_iff]
  cases ht : e.inTransit <;> simp [hs, and_assoc]

def laptopExample : Bool × Route :=
  let e : Event := ⟨true, true, false, .other, false, false⟩
  (personal .exemptByRule e, propertyRoute e .carryOn .damaged)

theorem laptop_result : laptopExample = (true, .noAwardUnder824) := by decide

end CnLaw.Semantics.PassengerLiability
