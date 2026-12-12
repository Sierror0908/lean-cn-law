import CnLaw.Semantics.Shared.LookupProvisionGenerated

/-!
# 在职参保人员因病或非因工死亡的一次性遗属待遇

人社部发〔2021〕18 号第 4 条、第 5 条第（一）项及按月计算规定、第 6 条。
只复算已核实落入适用范围的个案，不推断资格、领取地、属地取整或封顶后的两项分摊。
-/
namespace CnLaw.Semantics.NonWorkDeathSurvivorBenefits

/-- Art. 5(i), in twelfths of a base-month, before any local rounding.
Above 15 years, an extra credited month adds 1/12 of a base-month until year 30. -/
def pensionTwelfths (months : Nat) : Nat :=
  if months < 60 then 36
  else if months < 120 then 72
  else 108 + (min months 360 - 180)

theorem pension_tiers (m : Nat) :
    (m < 60 → pensionTwelfths m = 36) ∧
    (60 ≤ m → m < 120 → pensionTwelfths m = 72) ∧
    (120 ≤ m → m ≤ 180 → pensionTwelfths m = 108) ∧
    (180 < m → m < 360 → pensionTwelfths m = 108 + (m - 180)) ∧
    (360 ≤ m → pensionTwelfths m = 288) := by
  unfold pensionTwelfths
  (repeat' split) <;> omega

theorem pension_monotone {m n : Nat} (h : m ≤ n) : pensionTwelfths m ≤ pensionTwelfths n := by
  unfold pensionTwelfths
  (repeat' split) <;> omega

theorem pension_max_iff (m : Nat) : pensionTwelfths m = 288 ↔ 360 ≤ m := by
  unfold pensionTwelfths
  (repeat' split) <;> omega

theorem pension_extra_month {m : Nat} (h : 180 ≤ m) (hcap : m < 360) :
    pensionTwelfths (m + 1) = pensionTwelfths m + 1 := by
  unfold pensionTwelfths
  (repeat' split) <;> omega

/-- The Art. 6 cap uses the applicable personal component, not employer contributions
or an account balance with interest. For individual participants use credited contributions. -/
inductive ContributionCap where
  | employeePersonalPayments (fen : Nat)
  | individualAccountCredits (fen : Nat)
  deriving Repr

def ContributionCap.fen : ContributionCap → Nat
  | .employeePersonalPayments fen | .individualAccountCredits fen => fen

structure Claim where
  /-- Confirmed coverage under this edition, including the in-service status (also
  individual participation), covered cause of death, claim eligibility and applicable date. -/
  scopeVerified : Bool := false
  /-- Cumulative credited months, including actual and deemed contributions as verified. -/
  creditedMonths : Option Nat := none
  /-- The verified previous-year provincial monthly urban per-capita disposable income. -/
  baseFen : Option Nat := none
  /-- The verified amount for the applicable category. Needed only below 60 months. -/
  cap : Option ContributionCap := none
  deriving Repr

/-- The two components are nominal. The only post-cap amount is the combined total.
The exact amounts in twelfths of a fen must not be read as rounded disbursements. -/
structure Assessment where
  nominalFuneralFen : Nat
  nominalPensionNumerator : Nat
  payableTotalNumerator : Nat
  deriving DecidableEq, Repr

def Assessment.nominalTotalNumerator (a : Assessment) : Nat :=
  12 * a.nominalFuneralFen + a.nominalPensionNumerator

private def uncapped (m base : Nat) : Assessment :=
  let pension := base * pensionTwelfths m
  ⟨2 * base, pension, 12 * (2 * base) + pension⟩

private def capped (m base capFen : Nat) : Assessment :=
  let nominal := uncapped m base
  { nominal with payableTotalNumerator := min nominal.nominalTotalNumerator (12 * capFen) }

/-- `none` means unverified, out of scope, or invalid data, not a denial or a zero award. -/
def assess (claim : Claim) : Option Assessment := do
  if !claim.scopeVerified then none else
    let m ← claim.creditedMonths
    let base ← claim.baseFen
    if base = 0 then none
    else if m < 60 then
      let cap ← claim.cap
      some (capped m base cap.fen)
    else some (uncapped m base)

def Ready (claim : Claim) : Prop :=
  claim.scopeVerified = true ∧
    ∃ m base, claim.creditedMonths = some m ∧ claim.baseFen = some base ∧ 0 < base ∧
      (m < 60 → claim.cap.isSome = true)

theorem assess_none_iff (claim : Claim) : assess claim = none ↔ ¬ Ready claim := by
  rcases claim with ⟨⟨⟩, _ | m, _ | base, cap⟩ <;> simp [assess, Ready]
  by_cases h : m < 60 <;> cases cap <;> simp [h] <;> omega

theorem assessment_nominal (claim : Claim) {m base : Nat} {a : Assessment}
    (hm : claim.creditedMonths = some m) (hb : claim.baseFen = some base)
    (h : assess claim = some a) :
    a.nominalFuneralFen = 2 * base ∧ a.nominalPensionNumerator = base * pensionTwelfths m := by
  by_cases hs : claim.scopeVerified
  · by_cases hl : m < 60 <;> cases hc : claim.cap <;>
      simp_all [assess, capped, uncapped]
    all_goals rw [← h.2]; exact ⟨rfl, rfl⟩
  · simp [assess, hs] at h

theorem assess_under_five (m base : Nat) (cap : ContributionCap) (hm : m < 60) (hb : 0 < base) :
    (assess ⟨true, some m, some base, some cap⟩).map Assessment.payableTotalNumerator =
      some (12 * min (5 * base) cap.fen) := by
  have hp := (pension_tiers m).1 hm
  simp [assess, capped, uncapped, Assessment.nominalTotalNumerator, hm, Nat.ne_of_gt hb, hp]
  rw [← Nat.mul_min_mul_left]
  congr 1 <;> omega

theorem assess_at_least_five (m base : Nat) (cap : Option ContributionCap)
    (hm : 60 ≤ m) (hb : 0 < base) :
    (assess ⟨true, some m, some base, cap⟩).map Assessment.payableTotalNumerator =
      some (12 * (2 * base) + base * pensionTwelfths m) := by
  simp [assess, uncapped, Nat.not_lt.mpr hm, Nat.ne_of_gt hb]

theorem cap_boundary (m base : Nat) (cap : ContributionCap) (hm : m < 60) (hb : 0 < base) :
    (cap.fen ≤ 5 * base →
      (assess ⟨true, some m, some base, some cap⟩).map Assessment.payableTotalNumerator =
        some (12 * cap.fen)) ∧
    (5 * base ≤ cap.fen →
      (assess ⟨true, some m, some base, some cap⟩).map Assessment.payableTotalNumerator =
        some (12 * (5 * base))) := by
  rw [assess_under_five m base cap hm hb]
  exact ⟨fun h => by rw [Nat.min_eq_right h], fun h => by rw [Nat.min_eq_left h]⟩

theorem zero_and_one_fen (m capFen : Nat) (hm : m < 60) :
    assess ⟨true, some m, some 0, some (.employeePersonalPayments capFen)⟩ = none ∧
    (assess ⟨true, some m, some 1, some (.employeePersonalPayments capFen)⟩).map
      Assessment.payableTotalNumerator = some (12 * min 5 capFen) := by
  refine ⟨by simp [assess], ?_⟩
  exact assess_under_five m 1 (.employeePersonalPayments capFen) hm (by decide)

theorem zero_cap (m base : Nat) (hm : m < 60) (hb : 0 < base) :
    (assess ⟨true, some m, some base, some (.individualAccountCredits 0)⟩).map
      Assessment.payableTotalNumerator = some 0 := by
  rw [assess_under_five m base (.individualAccountCredits 0) hm hb]
  simp [ContributionCap.fen]

theorem five_year_boundary (base : Nat) (cap : ContributionCap) (hb : 0 < base) :
    (assess ⟨true, some 59, some base, some cap⟩).map Assessment.payableTotalNumerator =
      some (12 * min (5 * base) cap.fen) ∧
    (assess ⟨true, some 60, some base, none⟩).map Assessment.payableTotalNumerator =
      some (12 * (8 * base)) ∧
    12 * min (5 * base) cap.fen < 12 * (8 * base) := by
  refine ⟨assess_under_five 59 base cap (by decide) hb, ?_, ?_⟩
  · rw [assess_at_least_five 60 base none (by decide) hb]
    have hp := (pension_tiers 60).2.1 (by decide) (by decide)
    exact congrArg some (by rw [hp]; omega)
  · have h := Nat.min_le_left (5 * base) cap.fen
    omega

theorem target_provisions_pinned :
    (CorpusPosition.pinPath "enterprise_pension_survivor_measures" ⟨4, 0⟩ []).isSome ∧
    (CorpusPosition.pinPath "enterprise_pension_survivor_measures" ⟨5, 0⟩ [1, 1]).isSome ∧
    (CorpusPosition.pinPath "enterprise_pension_survivor_measures" ⟨5, 0⟩ [2]).isSome ∧
    (CorpusPosition.pinPath "enterprise_pension_survivor_measures" ⟨6, 0⟩ []).isSome := by
  decide

def thresholdExample (months : Nat) : Claim :=
  ⟨true, some months, some 400_000, some (.employeePersonalPayments 1_200_000)⟩

theorem acceptance_examples :
    assess (thresholdExample 59) = some ⟨800_000, 12 * 1_200_000, 12 * 1_200_000⟩ ∧
    (assess (thresholdExample 59)).map Assessment.nominalTotalNumerator = some (12 * 2_000_000) ∧
    assess (thresholdExample 60) = some ⟨800_000, 12 * 2_400_000, 12 * 3_200_000⟩ := by
  decide

end CnLaw.Semantics.NonWorkDeathSurvivorBenefits
