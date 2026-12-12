import Init

/-!
# 《禁止使用童工规定》（国务院令第364号，2002-12-01 施行）第2条第1款、第13条第1款

限已确认属于用人单位招用的情形。单位、岗位及父母或者其他监护人同意均由外部核定。
《劳动法》（2018年修正）第15条第2款另列特种工艺单位。未满16周岁时，
凡未排除该情形均转待核，由外部按国家有关规定另核。
不处理介绍就业、个体经营、第13条第2款的教育实践与培训、具体招用办法或处罚。
-/

namespace CnLaw.Semantics.ChildLaborHiring

structure Hiring where
  age : Option Nat  -- 招用时已满周岁
  specialCraftUnit : Option Bool  -- 是否属于特种工艺单位
  artsOrSportsUnit : Option Bool
  professionalArtistOrAthlete : Option Bool
  parentalOrGuardianConsent : Option Bool
  healthProtected : Option Bool  -- 身心健康
  educationProtected : Option Bool  -- 接受义务教育的权利

inductive Result where
  | outsideAgeScope
  | prohibited
  | safeguardsBreached
  | compliant
  | pending
  deriving DecidableEq, Repr

open Result

/-- 排除特种工艺单位后，先判断文体招用例外，再核验两项独立义务。各阶段已有否定事实即可判定该阶段不通过。 -/
def assess (h : Hiring) : Result :=
  match h.age with
  | none => pending
  | some age =>
    if 16 ≤ age then outsideAgeScope
    else if h.specialCraftUnit ≠ some false then pending
    else
      match h.artsOrSportsUnit, h.professionalArtistOrAthlete, h.parentalOrGuardianConsent with
      | some false, _, _ | _, some false, _ | _, _, some false => prohibited
      | some true, some true, some true =>
        match h.healthProtected, h.educationProtected with
        | some false, _ | _, some false => safeguardsBreached
        | some true, some true => compliant
        | _, _ => pending
      | _, _, _ => pending

theorem age_unknown (h : Hiring) (ha : h.age = none) : assess h = pending := by
  simp [assess, ha]

theorem age_at_least_sixteen (h : Hiring) (n : Nat) (ha : h.age = some n) (hn : 16 ≤ n) :
    assess h = outsideAgeScope := by
  simp [assess, ha, hn]

/-- 未排除特种工艺单位时，即使不符文体条件，也须另核。 -/
theorem special_craft_review (h : Hiring) (n : Nat) (ha : h.age = some n) (hn : n < 16)
    (hs : h.specialCraftUnit ≠ some false) : assess h = pending := by
  simp [assess, ha, Nat.not_le.mpr hn, hs]

theorem underage_prohibited_iff (h : Hiring) (n : Nat) (ha : h.age = some n) (hn : n < 16) :
    assess h = prohibited ↔ h.specialCraftUnit = some false ∧
      (h.artsOrSportsUnit = some false ∨
      h.professionalArtistOrAthlete = some false ∨ h.parentalOrGuardianConsent = some false) := by
  by_cases hs : h.specialCraftUnit = some false
  case neg => simp [assess, ha, Nat.not_le.mpr hn, hs]
  simp [assess, ha, Nat.not_le.mpr hn, hs]
  split <;> grind

theorem compliant_iff (h : Hiring) :
    assess h = compliant ↔ (∃ n < 16, h.age = some n) ∧ h.specialCraftUnit = some false ∧
      h.artsOrSportsUnit = some true ∧
      h.professionalArtistOrAthlete = some true ∧ h.parentalOrGuardianConsent = some true ∧
      h.healthProtected = some true ∧ h.educationProtected = some true := by
  unfold assess
  split <;> grind

theorem safeguards_breached_iff (h : Hiring) :
    assess h = safeguardsBreached ↔ (∃ n < 16, h.age = some n) ∧ h.specialCraftUnit = some false ∧
      h.artsOrSportsUnit = some true ∧
      h.professionalArtistOrAthlete = some true ∧ h.parentalOrGuardianConsent = some true ∧
      (h.healthProtected = some false ∨ h.educationProtected = some false) := by
  unfold assess
  split <;> grind

/-- 未排除特种工艺单位时先待核。其余未知事实仅在仍能改变当前阶段结论时导致待核。 -/
theorem underage_pending_iff (h : Hiring) (n : Nat) (ha : h.age = some n) (hn : n < 16) :
    assess h = pending ↔ h.specialCraftUnit ≠ some false ∨
      (h.artsOrSportsUnit ≠ some false ∧ h.professionalArtistOrAthlete ≠ some false ∧
       h.parentalOrGuardianConsent ≠ some false ∧ (h.artsOrSportsUnit = none ∨
       h.professionalArtistOrAthlete = none ∨ h.parentalOrGuardianConsent = none)) ∨
      (h.artsOrSportsUnit = some true ∧ h.professionalArtistOrAthlete = some true ∧
       h.parentalOrGuardianConsent = some true ∧ h.healthProtected ≠ some false ∧
       h.educationProtected ≠ some false ∧ (h.healthProtected = none ∨ h.educationProtected = none)) := by
  by_cases hs : h.specialCraftUnit = some false
  case neg => simp [assess, ha, Nat.not_le.mpr hn, hs]
  simp [assess, ha, Nat.not_le.mpr hn, hs]
  have possibilities (b : Option Bool) : b = none ∨ b = some true ∨ b = some false := by
    cases b with
    | none => simp
    | some v => cases v <;> simp
  have := possibilities h.healthProtected
  have := possibilities h.educationProtected
  have := possibilities h.artsOrSportsUnit
  have := possibilities h.professionalArtistOrAthlete
  have := possibilities h.parentalOrGuardianConsent
  split <;> grind

/-- 两个单位均非特种工艺单位，同为15周岁且监护人已书面同意。书面形式仅为算例事实。 -/
theorem restaurant_and_athlete :
    assess ⟨some 15, some false, some false, some false, some true, some true, some true⟩ = prohibited ∧
    assess ⟨some 15, some false, some true, some true, some true, some true, some true⟩ = compliant ∧
    assess ⟨some 15, some false, some true, some true, some true, some false, some true⟩ = safeguardsBreached ∧
    assess ⟨some 15, some false, some true, some true, some true, some true, some false⟩ = safeguardsBreached ∧
    assess ⟨some 15, some false, some true, some true, some true, some true, none⟩ = pending := by
  decide

end CnLaw.Semantics.ChildLaborHiring
