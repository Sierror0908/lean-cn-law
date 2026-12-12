import CnLaw.Generated.Social.ShanghaiEnterprisePensionNotice
import CnLaw.Generated.EditionHistory
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Constitutional.Organization.Authority

/-!
# 上海企业职工过渡性养老金 · 沪人社规〔2026〕16号第三至第五部分

Apply to claims filed in the notice's effective window, with Shanghai confirmed
as the place of benefit receipt. Eligibility, the applicable wage, credited
service and the corresponding bookkeeping total are established inputs.
-/

namespace CnLaw.Semantics.ShanghaiTransitionalPension

open CnLaw.Interpretation
open CnLaw.Semantics.OrganizationAuthority (isValidYmd)

def basis : AuthorityBasis :=
  ⟨.adminNormative, Generated.ShanghaiEnterprisePensionNotice.statute.titleZh,
    "沪人社规〔2026〕16号", some 20260816, some 20310816,
    "上海市为待遇领取地；企业职工过渡性养老金；第三至第五部分"⟩

inductive BenefitLocation where
  | shanghai
  | elsewhere
  deriving DecidableEq, BEq, Repr

structure Claim where
  /-- Confirmed calendar date of the application procedures, not the first payment date. -/
  applicationDay : Option Nat := none
  benefitLocation : Option BenefitLocation := none
  /-- Enterprise employee basic pension participation and other Part I entitlement
  conditions, independently checked. Location is supplied separately. -/
  basicConditionsMet : Option Bool := none
  workedByEndOf1992 : Option Bool := none
  /-- The confirmed pre-1993 deemed contribution period in units of 1/10000 year. -/
  deemedYears10000 : Option Nat := none
  /-- Shanghai's applicable preceding-year full-coverage urban-unit average monthly wage. -/
  averageWageFen : Option Nat := none
  /-- The confirmed corresponding 1993–1997 bookkeeping total at application,
  as determined after any applicable make-up contributions. Not the account balance. -/
  bookedTotalFen : Option Nat := none

/-- All intermediate amounts are integer numerators in this common unit per fen.
It is a common multiple of 250 × 10000 (1.2% and the year scale) and 120. -/
def unitsPerFen : Nat := 7_500_000

structure MonthlyAmounts where
  deemedNum : Nat
  bookedNum : Nat
  deriving DecidableEq, Repr

def MonthlyAmounts.totalNum (a : MonthlyAmounts) : Nat := a.deemedNum + a.bookedNum

/-- One ceiling on the exact combined amount. An exact jiao is unchanged. -/
def roundToJiaoFen (num : Nat) : Nat :=
  ((num + (10 * unitsPerFen - 1)) / (10 * unitsPerFen)) * 10

def MonthlyAmounts.payableFen (a : MonthlyAmounts) : Nat := roundToJiaoFen a.totalNum

def calculate (years10000 wageFen bookedFen : Nat) : MonthlyAmounts :=
  ⟨9 * (wageFen * years10000), 62_500 * bookedFen⟩

inductive Result where
  | needsReview
  | outsideScope
  | assessed (amounts : MonthlyAmounts)
  deriving DecidableEq, Repr

/-- Distinguish an established scope exclusion from incomplete facts.
Zero is a valid confirmed service or bookkeeping amount, but not a positive
citywide average wage. No other pension component is returned. -/
def assess (c : Claim) : Result :=
  match c.applicationDay, c.benefitLocation, c.basicConditionsMet, c.workedByEndOf1992 with
  | some day, some place, some eligible, some worked =>
    if !isValidYmd day then .needsReview
    else if !basis.activeOn day || !decide (place = .shanghai) || !eligible || !worked then .outsideScope
    else
      match c.deemedYears10000, c.averageWageFen, c.bookedTotalFen with
      | some years, some (wage + 1), some booked => .assessed (calculate years (wage + 1) booked)
      | _, _, _ => .needsReview
  | _, _, _, _ => .needsReview

theorem edition_window_matches :
    Generated.EditionHistory.versions.any (fun v =>
      v.corpusId == Generated.ShanghaiEnterprisePensionNotice.statute.id &&
      some v.firstDay == basis.effectiveDate &&
      v.ending.map Prod.fst == basis.endDate &&
      v.ending.map Prod.snd == some .expired) = true := by decide

/-- Cross-multiplication establishes each exact statutory component in fen. -/
theorem components_exact (years wage booked : Nat) :
    (calculate years wage booked).deemedNum * (250 * 10000) =
      3 * (wage * years) * unitsPerFen ∧
    (calculate years wage booked).bookedNum * 120 = booked * unitsPerFen := by
  constructor
  · simp only [calculate, unitsPerFen, Nat.mul_comm _ (250 * 10000),
      Nat.mul_comm _ 7500000, ← Nat.mul_assoc]
  · simp only [calculate, unitsPerFen, Nat.mul_comm _ 120, Nat.mul_comm booked 7500000,
      ← Nat.mul_assoc]

/-- Payable fen are the least whole-jiao amount covering the exact pre-rounding amount. -/
theorem rounding_least (num : Nat) :
    roundToJiaoFen num % 10 = 0 ∧
    num ≤ roundToJiaoFen num * unitsPerFen ∧
    ∀ jiao : Nat, num ≤ jiao * 10 * unitsPerFen → roundToJiaoFen num ≤ jiao * 10 := by
  simp only [roundToJiaoFen, unitsPerFen]
  constructor
  · omega
  constructor
  · omega
  · intro jiao h
    omega

theorem exact_jiao_unchanged (jiao : Nat) :
    roundToJiaoFen (jiao * 10 * unitsPerFen) = jiao * 10 := by
  simp only [roundToJiaoFen, unitsPerFen]
  omega

theorem one_fen_advances_next_jiao (jiao : Nat) :
    roundToJiaoFen ((10 * jiao + 1) * unitsPerFen) = 10 * (jiao + 1) := by
  simp only [roundToJiaoFen, unitsPerFen]
  omega

/-- Preserve a positive sub-fen remainder when the exact amount is just over a jiao. -/
theorem subfen_remainder_advances_next_jiao (jiao remainder : Nat)
    (hpos : 0 < remainder) (hsmall : remainder < unitsPerFen) :
    roundToJiaoFen (jiao * 10 * unitsPerFen + remainder) = 10 * (jiao + 1) := by
  simp only [roundToJiaoFen, unitsPerFen] at *
  omega

theorem missing_scope_requires_review (c : Claim)
    (h : c.applicationDay = none ∨ c.benefitLocation = none ∨
      c.basicConditionsMet = none ∨ c.workedByEndOf1992 = none) :
    assess c = .needsReview := by
  rcases h with h | h | h | h
  all_goals simp [assess, h] <;> split <;> rfl

theorem invalid_application_day_requires_review (c : Claim) (day : Nat)
    (hd : c.applicationDay = some day) (h : isValidYmd day = false) :
    assess c = .needsReview := by
  cases hl : c.benefitLocation <;> cases he : c.basicConditionsMet <;>
    cases hw : c.workedByEndOf1992 <;> simp [assess, hd, hl, he, hw, h]

theorem scope_excluded (c : Claim) (day : Nat) (place : BenefitLocation) (eligible worked : Bool)
    (hd : c.applicationDay = some day) (hl : c.benefitLocation = some place)
    (he : c.basicConditionsMet = some eligible) (hw : c.workedByEndOf1992 = some worked)
    (hv : isValidYmd day = true)
    (h : day < 20260816 ∨ 20310816 ≤ day ∨ place = .elsewhere ∨
      eligible = false ∨ worked = false) :
    assess c = .outsideScope := by
  rcases h with h | h | h | h | h
  · simp [assess, hd, hl, he, hw, hv, basis, AuthorityBasis.activeOn, Nat.not_le.mpr h]
  · simp [assess, hd, hl, he, hw, hv, basis, AuthorityBasis.activeOn, Nat.not_lt.mpr h]
  all_goals simp [assess, hd, hl, he, hw, hv, h]

theorem missing_amount_requires_review (c : Claim) (day : Nat)
    (hd : c.applicationDay = some day) (hv : isValidYmd day = true)
    (ha : basis.activeOn day = true) (hl : c.benefitLocation = some .shanghai)
    (he : c.basicConditionsMet = some true) (hw : c.workedByEndOf1992 = some true)
    (h : c.deemedYears10000 = none ∨ c.averageWageFen = none ∨
      c.averageWageFen = some 0 ∨ c.bookedTotalFen = none) :
    assess c = .needsReview := by
  rcases h with h | h | h | h
  all_goals
    cases hy : c.deemedYears10000 <;> cases hb : c.bookedTotalFen <;>
      simp_all [assess]

theorem confirmed_amount (day years wage booked : Nat)
    (hv : isValidYmd day = true) (ha : basis.activeOn day = true) :
    assess ⟨some day, some .shanghai, some true, some true, some years, some (wage + 1),
      some booked⟩ = .assessed (calculate years (wage + 1) booked) := by
  simp [assess, hv, ha]

theorem confirmed_zero_components (day wage : Nat)
    (hv : isValidYmd day = true) (ha : basis.activeOn day = true) :
    assess ⟨some day, some .shanghai, some true, some true, some 0, some (wage + 1),
      some 0⟩ = .assessed ⟨0, 0⟩ ∧ (MonthlyAmounts.mk 0 0).payableFen = 0 := by
  simp [confirmed_amount, hv, ha, calculate, MonthlyAmounts.payableFen,
    MonthlyAmounts.totalNum, roundToJiaoFen, unitsPerFen]

def exampleClaim : Claim where
  applicationDay := some 20260816
  benefitLocation := some .shanghai
  basicConditionsMet := some true
  workedByEndOf1992 := some true
  deemedYears10000 := some 50_000
  averageWageFen := some 1_200_000
  bookedTotalFen := some 2_400_600

theorem date_boundaries :
    assess { exampleClaim with applicationDay := some 20260815 } = .outsideScope ∧
    assess exampleClaim = .assessed (calculate 50_000 1_200_000 2_400_600) ∧
    assess { exampleClaim with applicationDay := some 20310815 } =
      .assessed (calculate 50_000 1_200_000 2_400_600) ∧
    assess { exampleClaim with applicationDay := some 20310816 } = .outsideScope := by decide

theorem example_amount :
    ∃ amounts, assess exampleClaim = .assessed amounts ∧
      amounts.deemedNum = 72_000 * unitsPerFen ∧ amounts.bookedNum = 20_005 * unitsPerFen ∧
      amounts.totalNum = 92_005 * unitsPerFen ∧ amounts.payableFen = 92_010 := by
  exact ⟨calculate 50_000 1_200_000 2_400_600, by decide⟩

end CnLaw.Semantics.ShanghaiTransitionalPension
