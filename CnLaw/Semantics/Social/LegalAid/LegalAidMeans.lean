import CnLaw.Generated.Social.LegalAidLaw

/-!
《中华人民共和国法律援助法》（2022-01-01 施行）第 32、42 条。
每次计算只处理同一申请。材料按所证明的类别记录，不跨类别借用。
结果仅表示两条各自的触发情况。详见 docs/legal-mapping.md。
-/
namespace CnLaw.Semantics.LegalAidMeans

open CnLaw.Generated.LegalAidLaw

theorem source_items :
    sec_32.live "1" = true ∧ sec_42.live "1" = true ∧
    [1,2,3,4,5].all (fun i => sec_32.hasPath [1,i]) = true ∧
    [1,2,3,4].all (fun i => sec_42.hasPath [1,i]) = true := by decide

/-- 第 32 条。配对事实须针对同一人、行为或案件。 -/
structure Grounds where
  heroOrMartyrCloseRelative : Bool := false
  protectsTheirPersonalityRights : Bool := false
  civilRightsFromBraveAct : Bool := false
  acquittedOnRetrial : Bool := false
  seeksStateCompensationForCase : Bool := false
  abused : Bool := false
  abandoned : Bool := false
  sufferedDomesticViolence : Bool := false
  assertsRelatedRights : Bool := false
  otherStatutoryCircumstance : Bool := false
  deriving Repr

def unrestricted (g : Grounds) : Bool :=
  (g.heroOrMartyrCloseRelative && g.protectsTheirPersonalityRights) ||
  g.civilRightsFromBraveAct ||
  (g.acquittedOnRetrial && g.seeksStateCompensationForCase) ||
  ((g.abused || g.abandoned || g.sufferedDomesticViolence) && g.assertsRelatedRights) ||
  g.otherStatutoryCircumstance

/-- 第 42 条第（一）项的“等”与第（四）项分开。 -/
inductive Group where
  | minor | elderly | disabled | otherSpecified
  deriving Repr

inductive Category where
  | specified (group : Group) (noFixedLivelihood : Bool)
  | socialAssistance | judicialAssistance | preferentialTreatment
  | migrantWorkerInCity
  | otherStatutoryPerson
  deriving Repr

structure Claims where
  paymentOfRemuneration : Bool := false
  workAccidentPersonalInjuryDamages : Bool := false
  deriving Repr

/-- supported 表示有材料足以证明本项人员事实，含第（一）项的生活来源条件。 -/
structure Evidence where
  category : Category
  supported : Bool
  deriving Repr

def matchesClaim (c : Claims) : Category → Bool
  | .specified _ noFixedLivelihood => noFixedLivelihood
  | .migrantWorkerInCity => c.paymentOfRemuneration || c.workAccidentPersonalInjuryDamages
  | .socialAssistance | .judicialAssistance | .preferentialTreatment | .otherStatutoryPerson => true

def waived (c : Claims) (es : List Evidence) : Bool :=
  es.any fun e => e.supported && matchesClaim c e.category

structure Flags where
  noMeansLimit : Bool
  noMeansCheck : Bool
  deriving Repr, DecidableEq

def evaluate (g : Grounds) (c : Claims) (es : List Evidence) : Flags :=
  ⟨unrestricted g, waived c es⟩

theorem unrestricted_iff (g : Grounds) (c : Claims) (es : List Evidence) :
    (evaluate g c es).noMeansLimit = true ↔
      (g.heroOrMartyrCloseRelative = true ∧ g.protectsTheirPersonalityRights = true) ∨
      g.civilRightsFromBraveAct = true ∨
      (g.acquittedOnRetrial = true ∧ g.seeksStateCompensationForCase = true) ∨
      ((g.abused = true ∨ g.abandoned = true ∨ g.sufferedDomesticViolence = true) ∧
        g.assertsRelatedRights = true) ∨ g.otherStatutoryCircumstance = true := by
  simp [evaluate, unrestricted, or_assoc]

theorem waived_iff (g : Grounds) (c : Claims) (es : List Evidence) :
    (evaluate g c es).noMeansCheck = true ↔
      ∃ cat, Evidence.mk cat true ∈ es ∧ matchesClaim c cat = true := by
  simp only [evaluate, waived, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨cat, b⟩, h, hb, hm⟩
    change b = true at hb
    subst b
    exact ⟨cat, h, hm⟩
  · rintro ⟨cat, h, hm⟩
    exact ⟨⟨cat, true⟩, h, rfl, hm⟩

/-- 增补材料改变结果的充要条件。原有命中不会被新增的不匹配材料抵消。 -/
theorem append_changes_iff (g : Grounds) (c : Claims) (es extra : List Evidence) :
    evaluate g c (es ++ extra) ≠ evaluate g c es ↔
      waived c es = false ∧ waived c extra = true := by
  unfold evaluate
  have h : waived c (es ++ extra) = (waived c es || waived c extra) := by
    simp [waived]
  rw [h]
  cases waived c es <;> cases waived c extra <;> simp

theorem unsupported_irrelevant (g : Grounds) (c : Claims) (cat : Category) (es : List Evidence) :
    evaluate g c (⟨cat, false⟩ :: es) = evaluate g c es := by
  simp [evaluate, waived]

theorem specified_only (g : Grounds) (c : Claims) (k : Group) (noFixed proof : Bool) :
    evaluate g c [⟨.specified k noFixed, proof⟩] =
      ⟨unrestricted g, proof && noFixed⟩ := by
  simp [evaluate, waived, matchesClaim]

theorem worker_only (g : Grounds) (c : Claims) (proof : Bool) :
    evaluate g c [⟨.migrantWorkerInCity, proof⟩] =
      ⟨unrestricted g, proof && (c.paymentOfRemuneration || c.workAccidentPersonalInjuryDamages)⟩ := by
  simp [evaluate, waived, matchesClaim]

theorem residual_only (c : Claims) (circumstance proof : Bool) :
    evaluate { otherStatutoryCircumstance := circumstance } c [⟨.otherStatutoryPerson, proof⟩] =
      ⟨circumstance, proof⟩ := by
  simp [evaluate, unrestricted, waived, matchesClaim]

theorem violence_only (victim related : Bool) :
    evaluate { sufferedDomesticViolence := victim, assertsRelatedRights := related } {} [] =
      ⟨victim && related, false⟩ := by simp [evaluate, unrestricted, waived]

theorem wage_only :
    evaluate {} { paymentOfRemuneration := true } [⟨.migrantWorkerInCity, true⟩] =
      ⟨false, true⟩ := by decide

/-- 不借助兜底项，家暴相关维权与社会救助证明即可实现任意两位结果。 -/
theorem all_combinations (a b : Bool) :
    evaluate { sufferedDomesticViolence := true, assertsRelatedRights := a } {}
      [⟨.socialAssistance, b⟩] = ⟨a, b⟩ := by
  simp [evaluate, unrestricted, waived, matchesClaim]

end CnLaw.Semantics.LegalAidMeans
