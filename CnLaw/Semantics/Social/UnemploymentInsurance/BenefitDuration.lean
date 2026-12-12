import CnLaw.Semantics.Shared.LookupProvisionGenerated

/-!
# 重新就业后再次失业的失业保险金期限

《社会保险法》第 45、46、51 条第 1 项，《失业保险条例》第 17 条，
《失业保险金申领发放办法》第 15 条第 2 项。只计算期限，不认定参保记录、
失业原因、地方核定规则、支付起日或其他停领/延长事由。
-/
namespace CnLaw.Semantics.UnemploymentBenefitDuration

/-- 重新计算的本轮缴费月数对应的国家上限，不是实际核定月数。 -/
def nationalCeiling (contributions : Nat) : Nat :=
  if contributions < 12 then 0
  else if contributions < 60 then 12
  else if contributions < 120 then 18
  else 24

theorem nationalCeiling_tiers (c : Nat) :
    (c < 12 → nationalCeiling c = 0) ∧
    (12 ≤ c → c < 60 → nationalCeiling c = 12) ∧
    (60 ≤ c → c < 120 → nationalCeiling c = 18) ∧
    (120 ≤ c → nationalCeiling c = 24) := by
  unfold nationalCeiling
  (repeat' split) <;> omega

theorem nationalCeiling_monotone {c d : Nat} (h : c ≤ d) :
    nationalCeiling c ≤ nationalCeiling d := by
  unfold nationalCeiling
  (repeat' split) <;> omega

/-- 重新就业时停止当期支付。停发不等于注销已核定的未领余额。
防止自然数减法把超领或超上限的前次记录悄悄变成有效余额。 -/
def balanceOnReemployment (awarded paid : Nat) : Option Nat :=
  if paid ≤ awarded ∧ awarded ≤ 24 then some (awarded - paid) else none

theorem balanceOnReemployment_some_iff (awarded paid balance : Nat) :
    balanceOnReemployment awarded paid = some balance ↔
      paid ≤ awarded ∧ awarded ≤ 24 ∧ paid + balance = awarded := by
  unfold balanceOnReemployment
  split <;> simp_all <;> omega

theorem balanceOnReemployment_invalid_iff (awarded paid : Nat) :
    balanceOnReemployment awarded paid = none ↔ awarded < paid ∨ 24 < awarded := by
  unfold balanceOnReemployment
  split <;> simp_all <;> omega

def combinedMonths (old added : Nat) : Nat := min 24 (old + added)

theorem combinedMonths_bounds (old added : Nat) :
    combinedMonths old added ≤ 24 ∧ combinedMonths old added ≤ old + added := by
  exact ⟨Nat.min_le_left .., Nat.min_le_right ..⟩

theorem combinedMonths_boundary (old added : Nat) :
    (old + added ≤ 24 → combinedMonths old added = old + added) ∧
    (24 ≤ old + added → combinedMonths old added = 24) :=
  ⟨Nat.min_eq_right, Nat.min_eq_left⟩

/-- 仅适用于已知发生过重新就业、现再次失业的普通待遇期限核验。
`none` 表示该事实待核，已查明为零或否须分别录为 `some 0` 或 `some false`。 -/
structure Claim where
  /-- 经办核实后计入本轮的缴费月数。不从原始记录推算转移接续、留存缴费或视同缴费。 -/
  currentContributionMonths : Option Nat := none
  oldBalanceMonths : Option Nat := none
  locallyAwardedNewMonths : Option Nat := none
  involuntary : Option Bool := none
  registered : Option Bool := none
  seekingWork : Option Bool := none
  /-- 从重新就业到再次失业的已满月数，不以缴费月数代替。 -/
  reemploymentMonths : Option Nat := none
  reemployedWhileReceiving : Option Bool := none
  deriving Repr

inductive Outcome where
  | needsReview
  /-- 本次不支付，不是对旧余额的注销决定。 -/
  | noCurrentPayment
  /-- 无本轮新增，仅可续领已核实的前次余额。 -/
  | resumePrior (months : Nat)
  /-- 地方核定新增月数（封顶前）与合并后可领总月数，不分配被截去的月数。 -/
  | combined (newlyAwarded payable : Nat)
  deriving DecidableEq, Repr

/-- 只在相应分支读取所需事实。短期续领条件未得到证明时，不推断旧余额灭失。 -/
def assess (claim : Claim) : Outcome :=
  match claim.involuntary, claim.registered, claim.seekingWork with
  | some true, some true, some true =>
    match claim.currentContributionMonths, claim.oldBalanceMonths with
    | some c, some old =>
      if 24 < old then .needsReview
      else if 12 ≤ c then
        match claim.locallyAwardedNewMonths with
        | some added =>
          if 0 < added ∧ added ≤ nationalCeiling c then
            .combined added (combinedMonths old added)
          else .needsReview
        | none => .needsReview
      else if 0 < claim.locallyAwardedNewMonths.getD 0 then .needsReview
      else
        match claim.reemploymentMonths, claim.reemployedWhileReceiving with
        | some worked, some true =>
          if worked < 12 then
            if old = 0 then .noCurrentPayment else .resumePrior old
          else .needsReview
        | _, _ => .needsReview
    | _, _ => .needsReview
  | some false, _, _ | _, some false, _ | _, _, some false => .noCurrentPayment
  | _, _, _ => .needsReview

section Verified
variable (c old : Nat) (added : Option Nat) (worked : Option Nat) (receiving : Option Bool)

/-- Build a case with all three common eligibility facts already verified. -/
def verifiedCase : Claim :=
  ⟨some c, some old, added, some true, some true, some true, worked, receiving⟩

theorem new_award_exact (h : 12 ≤ c) (hb : old ≤ 24) (n : Nat) :
    assess (verifiedCase c old (some n) worked receiving) =
      if 0 < n ∧ n ≤ nationalCeiling c then .combined n (combinedMonths old n)
      else .needsReview := by
  simp [assess, verifiedCase, h, Nat.not_lt.mpr hb]

theorem new_award_missing (h : 12 ≤ c) (hb : old ≤ 24) :
    assess (verifiedCase c old none worked receiving) = .needsReview := by
  simp [assess, verifiedCase, h, Nat.not_lt.mpr hb]

theorem old_balance_invalid (h : 24 < old) :
    assess (verifiedCase c old added worked receiving) = .needsReview := by
  simp [assess, verifiedCase, h]

theorem short_reemployment_exact (hc : c < 12) (hb : old ≤ 24)
    (ha : added.getD 0 = 0) (w : Nat) (hw : w < 12) :
    assess (verifiedCase c old added (some w) (some true)) =
      if old = 0 then .noCurrentPayment else .resumePrior old := by
  simp [assess, verifiedCase, Nat.not_lt.mpr hb, Nat.not_le.mpr hc, ha, hw]

theorem short_conflicting_award (hc : c < 12) (hb : old ≤ 24)
    (ha : 0 < added.getD 0) :
    assess (verifiedCase c old added worked receiving) = .needsReview := by
  simp [assess, verifiedCase, Nat.not_lt.mpr hb, Nat.not_le.mpr hc, ha]

theorem short_route_needs_review (hc : c < 12) (hb : old ≤ 24)
    (h : ¬ ∃ w, worked = some w ∧ receiving = some true ∧ w < 12) :
    assess (verifiedCase c old added worked receiving) = .needsReview := by
  by_cases ha : 0 < added.getD 0
  · exact short_conflicting_award c old added worked receiving hc hb ha
  cases worked <;> cases receiving <;>
    simp_all [assess, verifiedCase, Nat.not_lt.mpr hb, Nat.not_le.mpr hc]
  rename_i w r
  cases r <;> simp_all <;> omega

end Verified

theorem eligibility_missing (claim : Claim)
    (hi : claim.involuntary ≠ some false) (hr : claim.registered ≠ some false)
    (hs : claim.seekingWork ≠ some false)
    (hm : claim.involuntary = none ∨ claim.registered = none ∨ claim.seekingWork = none) :
    assess claim = .needsReview := by
  unfold assess
  split <;> simp_all

theorem eligibility_failed (claim : Claim)
    (h : claim.involuntary = some false ∨ claim.registered = some false ∨ claim.seekingWork = some false) :
    assess claim = .noCurrentPayment := by
  unfold assess
  split <;> simp_all

theorem month_evidence_missing (claim : Claim)
    (hi : claim.involuntary = some true) (hr : claim.registered = some true)
    (hs : claim.seekingWork = some true)
    (hm : claim.currentContributionMonths = none ∨ claim.oldBalanceMonths = none) :
    assess claim = .needsReview := by
  rcases hm with hm | hm <;> simp [assess, hi, hr, hs, hm]

theorem payable_months_bounded (claim : Claim) :
    (∀ n total, assess claim = .combined n total → total ≤ 24) ∧
    (∀ total, assess claim = .resumePrior total → total ≤ 24) := by
  constructor
  · intro n total h
    unfold assess at h
    (repeat' split at h) <;> simp_all [combinedMonths] <;> omega
  · intro total h
    unfold assess at h
    (repeat' split at h) <;> simp_all <;> omega

theorem target_provisions_pinned :
    (CorpusPosition.pinPath "social_insurance_law" ⟨45, 0⟩ [1, 1]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law" ⟨45, 0⟩ [1, 2]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law" ⟨45, 0⟩ [1, 3]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law" ⟨46, 0⟩ []).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law" ⟨51, 0⟩ [1, 1]).isSome ∧
    (CorpusPosition.pinPath "unemployment_insurance_regulation" ⟨17, 0⟩ []).isSome ∧
    (CorpusPosition.pinPath "unemployment_benefit_measures" ⟨15, 0⟩ [1, 2]).isSome := by
  decide

def shortExample : Claim :=
  { verifiedCase 11 0 none (some 11) (some true) with
    oldBalanceMonths := balanceOnReemployment 12 5 }

def capExample (old : Nat) : Claim :=
  verifiedCase 60 old (some 18) none none

theorem acceptance_examples :
    assess shortExample = .resumePrior 7 ∧
    assess (capExample 6) = .combined 18 24 ∧
    assess (capExample 7) = .combined 18 24 := by
  decide

end CnLaw.Semantics.UnemploymentBenefitDuration
