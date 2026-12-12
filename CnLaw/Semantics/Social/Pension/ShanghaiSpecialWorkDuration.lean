import CnLaw.Generated.Social.ShanghaiEnterprisePensionNotice
import CnLaw.Generated.EditionHistory
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Constitutional.Organization.Authority

/-!
# 上海特殊工种提前申领养老金的工作年限条件 · 沪人社规〔2026〕16号一（二）

The national delayed-retirement measures, Art. 8, preserve conditional early
retirement. The aggregation rule here comes from Shanghai's notice, path [1, 2].
Only the service test is assessed for enterprise employee pension claims.
-/

namespace CnLaw.Semantics.ShanghaiSpecialWorkDuration

open CnLaw.Interpretation
open CnLaw.Semantics.OrganizationAuthority (isValidYmd)

def basis : AuthorityBasis :=
  ⟨.adminNormative, Generated.ShanghaiEnterprisePensionNotice.statute.titleZh,
    "沪人社规〔2026〕16号", some 20260816, some 20310816,
    "上海市为待遇领取地；企业职工特殊工种提前申领；第一部分第（二）项"⟩

/-- Confirmed, non-overlapping actual months, pooled within each statutory tier.
Use zero for an absent tier and none for any unresolved classification or duration.
The inputs exclude converted service credits and assume the aggregation option. -/
structure Claim where
  applicationDay : Option Nat := none
  shanghaiBenefitLocation : Option Bool := none
  heightOrHeavy : Option Nat := none
  undergroundOrHeat : Option Nat := none
  otherHarmful : Option Nat := none

inductive Result where
  | needsReview
  | outsideScope
  | assessed (durationMet : Bool)
  deriving DecidableEq, Repr

/-- The longest applicable requirement in months. Even the shortest tier needs
eight years, so a confirmed empty history cannot qualify. -/
def requiredMonths (high middle : Nat) : Nat :=
  if high > 0 then 120 else if middle > 0 then 108 else 96

def meets (high middle low : Nat) : Bool :=
  decide (requiredMonths high middle ≤ high + middle + low)

def assess (c : Claim) : Result :=
  match c.applicationDay, c.shanghaiBenefitLocation with
  | some day, some localClaim =>
    if !isValidYmd day then .needsReview
    else if !basis.activeOn day || !localClaim then .outsideScope
    else
      match c.heightOrHeavy, c.undergroundOrHeat, c.otherHarmful with
      | some a, some b, some d => .assessed (meets a b d)
      | _, _, _ => .needsReview
  | _, _ => .needsReview

theorem edition_and_path :
    [1, 2] ∈ Generated.ShanghaiEnterprisePensionNotice.sec_0.childPaths ∧
    Generated.EditionHistory.versions.any (fun v =>
      v.corpusId == Generated.ShanghaiEnterprisePensionNotice.statute.id &&
      some v.firstDay == basis.effectiveDate &&
      v.ending.map Prod.fst == basis.endDate &&
      v.ending.map Prod.snd == some .expired) = true := by decide

/-- Equivalently, the same combined total must cover every represented tier. -/
theorem longest_standard (a b d : Nat) :
    meets a b d = true ↔
      0 < a + b + d ∧
      (0 < a → 120 ≤ a + b + d) ∧
      (0 < b → 108 ≤ a + b + d) ∧
      (0 < d → 96 ≤ a + b + d) := by
  simp [meets, requiredMonths]
  split
  · omega
  · split <;> omega

theorem last_month (a b d : Nat) (h : a + b + d + 1 = requiredMonths a b) :
    meets a b d = false ∧ meets a b (d + 1) = true := by
  simp [meets] <;> omega

theorem missing_scope (c : Claim)
    (h : c.applicationDay = none ∨ c.shanghaiBenefitLocation = none) :
    assess c = .needsReview := by
  rcases h with h | h <;> simp [assess, h] <;> split <;> rfl

theorem invalid_day (day : Nat) (loc : Bool) (a b d : Option Nat)
    (h : isValidYmd day = false) :
    assess ⟨some day, some loc, a, b, d⟩ = .needsReview := by
  simp [assess, h]

theorem excluded (day : Nat) (loc : Bool) (a b d : Option Nat)
    (valid : isValidYmd day = true) (h : basis.activeOn day = false ∨ loc = false) :
    assess ⟨some day, some loc, a, b, d⟩ = .outsideScope := by
  rcases h with h | h <;> simp [assess, valid, h]

theorem missing_service (day : Nat) (a b d : Option Nat)
    (valid : isValidYmd day = true) (active : basis.activeOn day = true)
    (h : a = none ∨ b = none ∨ d = none) :
    assess ⟨some day, some true, a, b, d⟩ = .needsReview := by
  rcases h with h | h | h <;> simp [assess, valid, active, h] <;> split <;> rfl

theorem confirmed (day a b d : Nat)
    (valid : isValidYmd day = true) (active : basis.activeOn day = true) :
    assess ⟨some day, some true, some a, some b, some d⟩ = .assessed (meets a b d) := by
  simp [assess, valid, active]

theorem no_service (day : Nat)
    (valid : isValidYmd day = true) (active : basis.activeOn day = true) :
    assess ⟨some day, some true, some 0, some 0, some 0⟩ = .assessed false :=
  confirmed day 0 0 0 valid active

theorem height_and_underground :
    assess ⟨some 20260816, some true, some 60, some 59, some 0⟩ = .assessed false ∧
    assess ⟨some 20260816, some true, some 60, some 60, some 0⟩ = .assessed true := by
  decide

theorem date_boundaries :
    basis.activeOn 20260815 = false ∧ basis.activeOn 20260816 = true ∧
    basis.activeOn 20310815 = true ∧ basis.activeOn 20310816 = false := by decide

end CnLaw.Semantics.ShanghaiSpecialWorkDuration
