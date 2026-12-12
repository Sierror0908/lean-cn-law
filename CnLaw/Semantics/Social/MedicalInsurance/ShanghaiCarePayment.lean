import Std

/-! 《上海市长期护理保险试点办法》（沪府办规〔2025〕19号）
第14至19、26条。一次只核算一笔同一归属、同一照护方式的服务费。
https://www.shanghai.gov.cn/202602bgtwj/20260122/83a46aaeed2448e4a54666ceb3d663df.html
-/
namespace CnLaw.Semantics.ShanghaiCarePayment

inductive Care where
  | home | day | residential
  deriving DecidableEq, Repr

structure Claim where
  serviceYear : Nat
  originalTerms : Bool
  entitled : Bool
  assessmentValid : Bool
  grade : Nat
  care : Care
  shanghaiDesignated : Bool
  compliant : Bool
  workInjuryFund : Bool
  thirdParty : Bool
  publicHealth : Bool
  overseas : Bool
  feeFen : Nat
  deriving Repr

/-- 只判断照护方式的等级条件，不代替入住审查。 -/
def admitted (care : Care) (grade : Nat) : Bool :=
  decide (2 ≤ grade ∧ grade ≤ if care = .day then 4 else 6)

def percent : Care → Nat
  | .home => 90
  | .day | .residential => 85

/-- 第17、26条。按服务发生的公历年核对整年窗口，另查当日是否仍适用原标准。 -/
def inScope (c : Claim) : Bool :=
  decide (2026 ≤ c.serviceYear ∧ c.serviceYear ≤ 2027) && c.originalTerms

def excluded (c : Claim) : Bool :=
  c.workInjuryFund || c.thirdParty || c.publicHealth || c.overseas

/-- 第18条排除独立于本市记账路径。其余非本市定点情形留待另查。
结果单位为百分之一分，不预设取整规则。 -/
def fund (c : Claim) : Option Nat :=
  if !inScope c then none
  else if excluded c then some 0
  else if !c.shanghaiDesignated then none
  else if c.entitled && c.assessmentValid && admitted c.care c.grade && c.compliant then
    some (c.feeFen * percent c.care)
  else some 0

theorem grade_ranges (g : Nat) :
    (admitted .home g ↔ 2 ≤ g ∧ g ≤ 6) ∧
    (admitted .day g ↔ 2 ≤ g ∧ g ≤ 4) ∧
    (admitted .residential g ↔ 2 ≤ g ∧ g ≤ 6) := by
  simp [admitted]

theorem version_iff (c : Claim) :
    inScope c ↔ (c.serviceYear = 2026 ∨ c.serviceYear = 2027) ∧ c.originalTerms := by
  simp [inScope]
  omega

theorem none_iff (c : Claim) :
    fund c = none ↔ inScope c = false ∨
      (excluded c = false ∧ c.shanghaiDesignated = false) := by
  unfold fund
  grind

theorem exclusions_zero (c : Claim) (h : inScope c)
    (e : c.workInjuryFund ∨ c.thirdParty ∨ c.publicHealth ∨ c.overseas) :
    fund c = some 0 := by
  have he : excluded c := by simpa [excluded, or_assoc] using e
  simp [fund, h, he]

def covered (c : Claim) : Prop :=
  inScope c ∧ excluded c = false ∧ c.shanghaiDesignated ∧
  c.entitled ∧ c.assessmentValid ∧ admitted c.care c.grade ∧ c.compliant

theorem covered_amount (c : Claim) (h : covered c) :
    fund c = some (c.feeFen * percent c.care) := by
  obtain ⟨a,b,d,e,f,g,i⟩ := h
  simp [fund, a,b,d,e,f,g,i]

theorem zero_iff (c : Claim) :
    fund c = some 0 ↔ inScope c ∧ (excluded c ∨
      (c.shanghaiDesignated ∧ (c.entitled = false ∨ c.assessmentValid = false ∨
        admitted c.care c.grade = false ∨ c.compliant = false ∨ c.feeFen = 0))) := by
  have hp : percent c.care ≠ 0 := by cases c.care <;> decide
  unfold fund
  grind [Nat.mul_eq_zero]

theorem positive_iff (c : Claim) :
    (∃ n, fund c = some n ∧ 0 < n) ↔ covered c ∧ 0 < c.feeFen := by
  constructor
  · rintro ⟨n, hn, hnpos⟩
    have hz := zero_iff c
    have ho := none_iff c
    unfold covered
    grind
  · rintro ⟨h, hf⟩
    exact ⟨_, covered_amount c h, Nat.mul_pos hf (by cases c.care <;> decide)⟩

theorem one_fen (c : Claim) (h : covered c) (hf : c.feeFen = 1) :
    fund c = some (if c.care = .home then 90 else 85) := by
  rw [covered_amount c h, hf, Nat.one_mul]
  cases c.care <;> rfl

/-- 第19条范围内的基金与个人份额守恒。 -/
theorem split_exact (c : Claim) (h : covered c) :
    ∃ n, fund c = some n ∧ n + c.feeFen * (100 - percent c.care) = c.feeFen * 100 := by
  refine ⟨_, covered_amount c h, ?_⟩
  rw [← Nat.mul_add, Nat.add_sub_of_le (by cases c.care <;> decide)]

def standard (care : Care) (grade feeFen : Nat) : Claim :=
  { serviceYear := 2026, originalTerms := true, entitled := true, assessmentValid := true,
    grade, care, shanghaiDesignated := true, compliant := true, workInjuryFund := false,
    thirdParty := false, publicHealth := false, overseas := false, feeFen }

theorem four_to_five (n : Nat) :
    fund (standard .home 4 n) = some (n * 90) ∧
    fund (standard .day 4 n) = some (n * 85) ∧
    fund (standard .residential 4 n) = some (n * 85) ∧
    fund (standard .day 5 n) = some 0 ∧
    fund (standard .home 5 n) = some (n * 90) ∧
    fund (standard .residential 5 n) = some (n * 85) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example : fund (standard .home 4 100000) = some 9000000 ∧
    fund (standard .day 4 100000) = some 8500000 ∧
    fund { standard .home 4 100000 with workInjuryFund := true } = some 0 := by decide

end CnLaw.Semantics.ShanghaiCarePayment
