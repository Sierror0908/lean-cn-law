import CnLaw.Generated.CivilCommercial.CivilCodeFamily
import CnLaw.Generated.CivilCommercial.CivilCodeFamilyInterp1
import CnLaw.Generated.CivilCommercial.CivilCodeFamilyInterp2
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-!
民法典第1047、1051条与婚姻家庭编解释（一）第10条（2021-01-01施行），
解释（二）第1、23条（2025-02-01施行）。限当事人请求确认登记婚姻无效。
日期沿用 DatedReference.Day，调用方须预先校验 YYYYMMDD。前婚效力、重婚事实、达龄日及同日事件
先后由外部核实。若被告据前婚终止主张后婚自该时转为有效，rejectConversionDefense 仅表示该抗辩不获支持。
-/
namespace CnLaw.Semantics.MarriageInvalidity

open DatedReference

theorem code_paths :
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeFamily.sec_1047 [1]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeFamily.sec_1051 [1, 1]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeFamily.sec_1051 [1, 3]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeFamilyInterp1.sec_10 [1]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeFamilyInterp2.sec_1 [1]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeFamilyInterp2.sec_23 [1]).isSome := by
  decide

inductive Cause where
  | divorce
  | spouseDeath
  deriving Repr, DecidableEq

/-- 登记时无合法前婚，或登记时构成重婚且前婚持续至起诉或已在起诉前终止。
同日终止须已核实发生于登记之后、起诉之前。 -/
inductive Prior where
  | absent
  | subsisting
  | ended (cause : Cause) (day : Day)
  deriving Repr, DecidableEq

structure Facts where
  registered : Day
  filed : Day
  manEligible : Day
  womanEligible : Day
  prohibitedKin : Bool
  prior : Prior
  deriving Repr

inductive Result where
  | rejectConversionDefense
  | bigamyContinues
  | rejectInvalidityClaim
  | ageGroundRemains
  deriving Repr, DecidableEq

/-- 仅核验民法典施行后登记、解释（二）施行后起诉的单一事由。
无目标事由、竞合、日期缺位（零）或顺序矛盾均不推断。 -/
def assess (f : Facts) : Option Result :=
  if f.registered < 20210101 ∨ f.filed < 20250201 ∨ f.filed < f.registered ∨
      f.manEligible = 0 ∨ f.womanEligible = 0 ∨ f.prohibitedKin then none
  else
    let eligible := max f.manEligible f.womanEligible
    match f.prior with
    | .absent =>
      if eligible ≤ f.registered then none
      else if eligible ≤ f.filed then some .rejectInvalidityClaim
      else some .ageGroundRemains
    | .subsisting => if eligible ≤ f.registered then some .bigamyContinues else none
    | .ended _ day =>
      if eligible ≤ f.registered ∧ f.registered ≤ day ∧ day ≤ f.filed then
        some .rejectConversionDefense
      else none

def InScope (f : Facts) : Prop :=
  20210101 ≤ f.registered ∧ 20250201 ≤ f.filed ∧ f.registered ≤ f.filed ∧
  0 < f.manEligible ∧ 0 < f.womanEligible ∧ f.prohibitedKin = false

/-- 全部拒绝推断边界，包括前婚终止时序和登记时两种事由竞合。 -/
theorem none_iff (f : Facts) :
    assess f = none ↔ ¬ InScope f ∨
      match f.prior with
      | .absent => f.manEligible ≤ f.registered ∧ f.womanEligible ≤ f.registered
      | .subsisting => f.registered < f.manEligible ∨ f.registered < f.womanEligible
      | .ended _ d => f.registered < f.manEligible ∨ f.registered < f.womanEligible ∨
          d < f.registered ∨ f.filed < d := by
  rcases f with ⟨r, t, m, w, k, p⟩
  cases p <;> cases k <;> simp [assess, InScope] <;> grind

theorem defense_iff (f : Facts) :
    assess f = some .rejectConversionDefense ↔
      InScope f ∧ f.manEligible ≤ f.registered ∧ f.womanEligible ≤ f.registered ∧
      ∃ c d, f.prior = .ended c d ∧ f.registered ≤ d ∧ d ≤ f.filed := by
  rcases f with ⟨r, t, m, w, k, p⟩
  cases p <;> cases k <;> simp [assess, InScope] <;> grind

theorem continuing_iff (f : Facts) :
    assess f = some .bigamyContinues ↔ InScope f ∧ f.prior = .subsisting ∧
      f.manEligible ≤ f.registered ∧ f.womanEligible ≤ f.registered := by
  rcases f with ⟨r, t, m, w, k, p⟩
  cases p <;> cases k <;> simp [assess, InScope] <;> grind

theorem claim_iff (f : Facts) :
    assess f = some .rejectInvalidityClaim ↔ InScope f ∧ f.prior = .absent ∧
      (f.registered < f.manEligible ∨ f.registered < f.womanEligible) ∧
      f.manEligible ≤ f.filed ∧ f.womanEligible ≤ f.filed := by
  rcases f with ⟨r, t, m, w, k, p⟩
  cases p <;> cases k <;> simp [assess, InScope] <;> grind

theorem age_remains_iff (f : Facts) :
    assess f = some .ageGroundRemains ↔ InScope f ∧ f.prior = .absent ∧
      (f.filed < f.manEligible ∨ f.filed < f.womanEligible) := by
  rcases f with ⟨r, t, m, w, k, p⟩
  cases p <;> cases k <;> simp [assess, InScope] <;> grind

theorem either_cause (f : Facts) (c : Cause) (d : Day)
    (hs : InScope f) (hm : f.manEligible ≤ f.registered) (hw : f.womanEligible ≤ f.registered)
    (hr : f.registered ≤ d) (ht : d ≤ f.filed) :
    assess { f with prior := .ended c d } = some .rejectConversionDefense :=
  (defense_iff _).mpr ⟨hs, hm, hw, c, d, rfl, hr, ht⟩

theorem examples :
    assess ⟨20250301, 20250901, 20200101, 20240101, false, .ended .divorce 20250302⟩ =
      some .rejectConversionDefense ∧
    assess ⟨20250301, 20250901, 20200101, 20240101, false, .ended .spouseDeath 20250302⟩ =
      some .rejectConversionDefense ∧
    assess ⟨20250301, 20250831, 20250401, 20250901, false, .absent⟩ = some .ageGroundRemains ∧
    assess ⟨20250301, 20250901, 20250401, 20250901, false, .absent⟩ = some .rejectInvalidityClaim := by
  decide

end CnLaw.Semantics.MarriageInvalidity
