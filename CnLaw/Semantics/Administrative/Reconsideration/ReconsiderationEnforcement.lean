import CnLaw.Kernel.Organization

/-!
《行政复议法》（2023 年修订，2024-01-01 施行）第 78 条第（一）至（三）项。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_70518816df484be18f6b38fa295750bb.html
《行政强制法》第 13 条（2012-01-01 施行）要求另核强制执行权。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_c5b6bfc45a5e45ca91b4a1ad2a1d2d93.html
-/
namespace CnLaw.Semantics.ReconsiderationEnforcement

open CnLaw.Organization

inductive Party where
  | applicant | thirdParty | respondent | other
  deriving DecidableEq, Repr

/-- 仅决定可标记为最终裁决。其他文书不类推适用这三项。 -/
inductive Instrument where
  | upheld (finalRuling : Bool)
  | varied (finalRuling : Bool)
  | mediation
  | other
  deriving DecidableEq, Repr

inductive Organ where
  | original | reviewing
  deriving DecidableEq, Repr

/-- 仅识别路径。有权时不裁断申请法院是否也可行。 -/
inductive Path where
  | directPowerConfirmed | applyToCourt | verifyPower
  deriving DecidableEq, Repr

structure Facts where
  party : Party
  effective : Bool
  dueAndUnperformed : Bool
  suitPeriodExpired : Bool
  suitFiled : Bool

def responsible : Instrument → Option Organ
  | .upheld _ => some .original
  | .varied _ | .mediation => some .reviewing
  | .other => none

def isFinal : Instrument → Bool
  | .upheld f | .varied f => f
  | _ => false

def path : FactStatus → Path
  | .established => .directPowerConfirmed
  | .negated => .applyToCourt
  | .undetermined => .verifyPower

/-- 权限按本案具体义务和机关分别核定。none 仅表示本条三项不给出路径。 -/
def route (x : Facts) (d : Instrument) (power : Organ → FactStatus) :
    Option (Organ × Path) :=
  if (x.party == .applicant || x.party == .thirdParty) && x.effective &&
      x.dueAndUnperformed && (isFinal d || (x.suitPeriodExpired && !x.suitFiled)) then
    (responsible d).map fun a => (a, path (power a))
  else none

def triggered (x : Facts) (d : Instrument) : Prop :=
  (x.party = .applicant ∨ x.party = .thirdParty) ∧ x.effective = true ∧
  x.dueAndUnperformed = true ∧
  (isFinal d = true ∨ (x.suitPeriodExpired = true ∧ x.suitFiled = false))

theorem route_iff (x : Facts) (d : Instrument) (p : Organ → FactStatus)
    (a : Organ) (r : Path) :
    route x d p = some (a, r) ↔
      triggered x d ∧ responsible d = some a ∧ path (p a) = r := by
  simp [route, triggered, Option.map_eq_some_iff, and_assoc]
  grind

theorem none_iff (x : Facts) (d : Instrument) (p : Organ → FactStatus) :
    route x d p = none ↔ ¬ triggered x d ∨ d = .other := by
  have h : responsible d = none ↔ d = .other := by cases d <;> simp [responsible]
  simp [route, triggered, h, and_assoc]
  grind

theorem original_iff (x : Facts) (d : Instrument) (p : Organ → FactStatus) :
    (∃ r, route x d p = some (.original, r)) ↔
      triggered x d ∧ ∃ f, d = .upheld f := by
  cases d <;> simp [route_iff, responsible]

theorem reviewing_iff (x : Facts) (d : Instrument) (p : Organ → FactStatus) :
    (∃ r, route x d p = some (.reviewing, r)) ↔
      triggered x d ∧ ((∃ f, d = .varied f) ∨ d = .mediation) := by
  cases d <;> simp [route_iff, responsible]

theorem power_iff (x : Facts) (d : Instrument) (p : Organ → FactStatus)
    (a : Organ) (s : FactStatus) :
    route x d p = some (a, path s) ↔
      triggered x d ∧ responsible d = some a ∧ p a = s := by
  rw [route_iff]
  cases p a <;> cases s <;> simp [path]

theorem final_independent (x : Facts) (d : Instrument) (p : Organ → FactStatus)
    (h : isFinal d = true) (expired filed : Bool) :
    route { x with suitPeriodExpired := expired, suitFiled := filed } d p =
      route x d p := by
  simp [route, h]

theorem same_power (x : Facts) (d : Instrument) (p q : Organ → FactStatus)
    (a : Organ) (ha : responsible d = some a) (hp : p a = q a) :
    route x d p = route x d q := by
  simp [route, ha, hp]

/-- 同一到期未履行事实，甲乙均无法定直接执行权。 -/
theorem court_switch (x : Facts) (h : triggered x (.upheld false)) :
    route x (.upheld false) (fun _ => .negated) = some (.original, .applyToCourt) ∧
    route x (.varied false) (fun _ => .negated) = some (.reviewing, .applyToCourt) ∧
    route x .mediation (fun _ => .negated) = some (.reviewing, .applyToCourt) := by
  simpa [route_iff, responsible, path, triggered, isFinal] using h

example : triggered ⟨.applicant, true, true, true, false⟩ (.upheld false) :=
  ⟨.inl rfl, rfl, rfl, .inr ⟨rfl, rfl⟩⟩

example : route ⟨.thirdParty, true, true, false, false⟩ (.varied true)
    (fun _ => .undetermined) = some (.reviewing, .verifyPower) := rfl

end CnLaw.Semantics.ReconsiderationEnforcement
