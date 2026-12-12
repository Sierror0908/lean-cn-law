import Init

/-!
# 住房公积金管理条例第 24 条第 1、2 款（第三次修订，2026-09-20 起）
https://xzfg.moj.gov.cn/front/law/detail?LawID=1822

仅判断职工本人在本条下的事由。每次按一个提取依据核验，不推断实际审批、
第 41 条禁提期间或死亡后的继承、受遗赠提取。
-/

namespace CnLaw.Semantics.HousingFundWithdrawal

/-- 第 1 款各项，依原文顺序。 -/
inductive Ground where
  | rent | housingWorks | purchaseLoan | decoration | propertyFees
  | retirement | incapacity | settlementAbroad | otherApproved
  deriving DecidableEq, Repr

/-- 各事实独立输入。第二、四、五项均限于自住住房。 -/
structure Facts where
  paysRent : Bool := false
  buysOwnHome : Bool := false
  buildsOwnHome : Bool := false
  rebuildsOwnHome : Bool := false
  overhaulsOwnHome : Bool := false
  repaysPurchaseLoanPrincipalAndInterest : Bool := false
  decoratesOwnHome : Bool := false
  paysOwnHomePropertyFees : Bool := false
  veteranRetirement : Bool := false -- 离休
  retired : Bool := false
  totallyIncapacitated : Bool := false
  employmentTerminated : Bool := false
  settlesAbroad : Bool := false
  otherStateCouncilApprovedHousingConsumption : Bool := false

def qualifies (f : Facts) : Ground → Bool
  | .rent => f.paysRent
  | .housingWorks => f.buysOwnHome || f.buildsOwnHome || f.rebuildsOwnHome || f.overhaulsOwnHome
  | .purchaseLoan => f.repaysPurchaseLoanPrincipalAndInterest
  | .decoration => f.decoratesOwnHome
  | .propertyFees => f.paysOwnHomePropertyFees
  | .retirement => f.veteranRetirement || f.retired
  | .incapacity => f.totallyIncapacitated && f.employmentTerminated
  | .settlementAbroad => f.settlesAbroad
  | .otherApproved => f.otherStateCouncilApprovedHousingConsumption

/-- 有任一提取事由，不要求预选本次依据。 -/
def eligible (f : Facts) : Bool :=
  [.rent, .housingWorks, .purchaseLoan, .decoration, .propertyFees,
   .retirement, .incapacity, .settlementAbroad, .otherApproved].any (qualifies f)

/-- 按所选项提取时的权限。可同时销户不表示必须销户。 -/
def mayClose (f : Facts) (basis : Ground) : Bool :=
  qualifies f basis && match basis with
    | .retirement | .incapacity | .settlementAbroad => true
    | _ => false

theorem eligible_iff (f : Facts) :
    eligible f = true ↔ ∃ g, qualifies f g = true := by
  unfold eligible
  rw [List.any_eq_true]
  constructor
  · exact fun ⟨g, _, h⟩ => ⟨g, h⟩
  · rintro ⟨g, h⟩
    exact ⟨g, by cases g <;> simp, h⟩

theorem no_ground_iff (f : Facts) :
    eligible f = false ↔ ∀ g, qualifies f g = false := by
  simp only [← Bool.not_eq_true, eligible_iff, not_exists]

theorem housing_works_iff (f : Facts) :
    qualifies f .housingWorks = true ↔ f.buysOwnHome = true ∨ f.buildsOwnHome = true ∨
      f.rebuildsOwnHome = true ∨ f.overhaulsOwnHome = true := by
  simp [qualifies, or_assoc]

theorem mayClose_iff (f : Facts) (g : Ground) :
    mayClose f g = true ↔
      (g = .retirement ∧ (f.veteranRetirement = true ∨ f.retired = true)) ∨
      (g = .incapacity ∧ f.totallyIncapacitated = true ∧ f.employmentTerminated = true) ∨
      (g = .settlementAbroad ∧ f.settlesAbroad = true) := by
  cases g <;> simp [mayClose, qualifies]

theorem closure_requires_eligibility (f : Facts) (g : Ground) (h : mayClose f g = true) :
    eligible f = true :=
  (eligible_iff f).mpr ⟨g, (Bool.and_eq_true _ _).mp h |>.1⟩

theorem incapacity_boundary (f : Facts) :
    qualifies f .incapacity = (f.totallyIncapacitated && f.employmentTerminated) ∧
    mayClose f .incapacity = qualifies f .incapacity := by
  simp [qualifies, mayClose]

theorem sole_incapacity (f : Facts) (loss : f.totallyIncapacitated = true)
    (onlyGround : ∀ g, g ≠ .incapacity → qualifies f g = false) :
    eligible f = f.employmentTerminated ∧ mayClose f .incapacity = f.employmentTerminated := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [eligible_iff]
    constructor
    · rintro ⟨g, h⟩
      by_cases hg : g = .incapacity
      · simpa [hg, qualifies, loss] using h
      · simp [onlyGround g hg] at h
    · exact fun h => ⟨.incapacity, by simp [qualifies, loss, h]⟩
  · simp [mayClose, qualifies, loss]

theorem decoration_only_basis (f : Facts) (h : f.decoratesOwnHome = true) :
    eligible f = true ∧ mayClose f .decoration = false :=
  ⟨(eligible_iff f).mpr ⟨.decoration, h⟩, by simp [mayClose]⟩

theorem other_approved_boundary (f : Facts) :
    qualifies f .otherApproved = f.otherStateCouncilApprovedHousingConsumption ∧
    mayClose f .otherApproved = false := by
  simp [mayClose, qualifies]

/-- 第七项两端均可实现，且其余八项均不成立。 -/
theorem incapacity_witness (ended : Bool) :
    let f : Facts := { totallyIncapacitated := true, employmentTerminated := ended }
    eligible f = ended ∧ mayClose f .incapacity = ended := by
  apply sole_incapacity _ rfl
  intro g h
  cases g <;> simp_all [qualifies]

theorem concurrent_grounds (f : Facts) (d : f.decoratesOwnHome = true) (r : f.retired = true) :
    qualifies f .decoration = true ∧ mayClose f .decoration = false ∧
    mayClose f .retirement = true := by
  simp [mayClose, qualifies, d, r]

def demoOutput : IO Unit := do
  let f : Facts := { retired := true, decoratesOwnHome := true }
  IO.println s!"住房公积金第24条：可提取={eligible f}，按装修可同时销户={mayClose f .decoration}，按退休可同时销户={mayClose f .retirement}"

end CnLaw.Semantics.HousingFundWithdrawal
