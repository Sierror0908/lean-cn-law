import Init

/-!
《广东省工伤保险条例》（2019 年修正，修改决定自 2019-07-01 施行）
https://rsj.gz.gov.cn/zcfg/flfg/content/post_9333933.html

第十条第一款第（三）项原文：
（三）因工作环境存在有毒有害物质或者在用人单位食堂就餐造成急性中毒而住院抢救治疗，并经县级以上卫生防疫部门验证的；

仅处理本版适用的职工。输入为同一事件已经核定的事实，待查事实不得填作否定。
-/

namespace CnLaw.Semantics.GuangdongAcutePoisoning

/-- 只按卫生防疫部门对本次事件的验证分级，机构资格由外部核定。 -/
inductive Verification where
  | absent | belowCounty | county | aboveCounty
  deriving DecidableEq, Repr

inductive Care where
  | outpatientObservationOnly | inpatientRescue | other
  deriving DecidableEq, Repr

structure Facts where
  /-- 在用人单位食堂就餐造成急性中毒。 -/
  canteenCause : Bool
  /-- 工作环境存在有毒有害物质造成急性中毒。 -/
  environmentCause : Bool
  /-- 因该次急性中毒所受救治。 -/
  care : Care
  verification : Verification

/-- 第十一条各事由可以并存。末项仅限法律、行政法规规定的其他情形。 -/
structure Exclusions where
  intentionalCrime : Bool
  drunkenness : Bool
  drugUse : Bool
  selfHarm : Bool
  suicide : Bool
  otherStatutory : Bool

def barred (x : Exclusions) : Bool :=
  x.intentionalCrime || x.drunkenness || x.drugUse || x.selfHarm || x.suicide || x.otherStatutory

def meetsItem (f : Facts) : Bool :=
  (f.canteenCause || f.environmentCause) && f.care == .inpatientRescue &&
    (f.verification == .county || f.verification == .aboveCounty)

inductive Outcome where
  /-- 第十条第二款前段，具体待遇仍依有关规定。 -/
  | deemedWithOrdinaryBenefits
  /-- 本项要件不足，其他路径另查。 -/
  | checkOtherRoutes
  /-- 第十一条事由已核定，任何本可成立的第九、十条路径均受阻。 -/
  | statutoryBar
  deriving DecidableEq, Repr

def assess (f : Facts) (x : Exclusions) : Outcome :=
  if barred x then .statutoryBar
  else if meetsItem f then .deemedWithOrdinaryBenefits
  else .checkOtherRoutes

theorem statutoryBar_iff (f : Facts) (x : Exclusions) :
    assess f x = .statutoryBar ↔
      x.intentionalCrime ∨ x.drunkenness ∨ x.drugUse ∨ x.selfHarm ∨ x.suicide ∨ x.otherStatutory := by
  have h : assess f x = .statutoryBar ↔ barred x = true := by
    cases hb : barred x <;> cases hm : meetsItem f <;> simp [assess, hb, hm]
  rw [h]
  simp [barred, or_assoc]

theorem deemed_iff (f : Facts) (x : Exclusions) :
    assess f x = .deemedWithOrdinaryBenefits ↔
      barred x = false ∧ (f.canteenCause ∨ f.environmentCause) ∧
      f.care = .inpatientRescue ∧ (f.verification = .county ∨ f.verification = .aboveCounty) := by
  cases hb : barred x <;> cases h : f.verification <;> simp [assess, hb, meetsItem, h]

theorem checkOtherRoutes_iff (f : Facts) (x : Exclusions) :
    assess f x = .checkOtherRoutes ↔ barred x = false ∧
      ((f.canteenCause = false ∧ f.environmentCause = false) ∨ f.care ≠ .inpatientRescue ∨
       (f.verification = .absent ∨ f.verification = .belowCounty)) := by
  cases hb : barred x <;> cases h : f.verification <;>
    cases hc : f.care <;> simp [assess, hb, meetsItem, h, hc]

theorem countyCanteen (env : Bool) (x : Exclusions) (hx : barred x = false) :
    assess ⟨true, env, .inpatientRescue, .county⟩ x = .deemedWithOrdinaryBenefits := by
  simp [assess, hx, meetsItem]

theorem outpatientOnly (f : Facts) (x : Exclusions) (hx : barred x = false)
    (h : f.care = .outpatientObservationOnly) : assess f x = .checkOtherRoutes := by
  simp [assess, hx, meetsItem, h]

end CnLaw.Semantics.GuangdongAcutePoisoning
