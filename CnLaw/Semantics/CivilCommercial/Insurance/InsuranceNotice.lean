import Std

/-!
《中华人民共和国保险法》（2015 年第三次修正）第二十一条。
限其他给付条件已满足、相关事实已查明的单次事故。金额单位为分。
-/
namespace CnLaw.Semantics.InsuranceNotice

inductive Fault where
  | none | ordinary | gross | intentional
  deriving DecidableEq, Repr

/-- 针对投保人、被保险人或受益人的通知义务。多人情形先在外部确定归责。 -/
inductive Notice where
  | unaware
  | timely
  | late (fault : Fault)  -- 已知道事故发生而未及时通知，包括未通知
  deriving DecidableEq, Repr

/-- 保险人通过其他途径对事故发生的及时知情情况。两项可同时成立。 -/
structure Knowledge where
  knew : Bool
  shouldKnow : Bool
  deriving Repr

/-- 迟延对事故性质、原因、损失程度等的查明造成的影响。
即使查明困难，最终因此无法确定的金额仍可为零。 -/
inductive Impact where
  | noDifficultyCaused
  | difficulty (unascertainableFen : Nat)
  deriving Repr

def Impact.causedFen : Impact → Nat
  | .noDifficultyCaused => 0
  | .difficulty n => n

/-- 索赔额按互不重叠的部分构造，其他原因所致的无法确定部分单列。 -/
structure Claim where
  determinedFen : Nat
  unrelatedUnknownFen : Nat
  impact : Impact
  deriving Repr

def Claim.totalFen (c : Claim) : Nat :=
  c.determinedFen + c.unrelatedUnknownFen + c.impact.causedFen

def cap (n : Notice) (k : Knowledge) (c : Claim) : Nat :=
  match n with
  | .late .gross | .late .intentional =>
    if k.knew || k.shouldKnow then 0 else c.impact.causedFen
  | _ => 0

variable (n : Notice) (k : Knowledge) (c : Claim)

theorem positive_iff :
    0 < cap n k c ↔
      (n = .late .intentional ∨ n = .late .gross) ∧
      k.knew = false ∧ k.shouldKnow = false ∧
      ∃ amount, c.impact = .difficulty amount ∧ 0 < amount := by
  have h : 0 < c.impact.causedFen ↔
      ∃ amount, c.impact = .difficulty amount ∧ 0 < amount := by
    cases c.impact <;> simp [Impact.causedFen]
  rw [← h]
  cases n with
  | late f => cases f <;> cases hk : k.knew <;> cases hs : k.shouldKnow <;> simp [cap, hk, hs]
  | _ => simp [cap]

theorem qualifying_exact (hn : n = .late .intentional ∨ n = .late .gross)
    (hk : k.knew = false) (hs : k.shouldKnow = false) :
    cap n k c = c.impact.causedFen := by
  rcases hn with rfl | rfl <;> simp [cap, hk, hs]

theorem ordinary_zero : cap (.late .ordinary) k c = 0 := rfl

theorem other_knowledge_zero (h : k.knew = true ∨ k.shouldKnow = true) :
    cap n k c = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  have h' := (positive_iff n k c).mp hpos
  simp [h'.2.1, h'.2.2.1] at h

theorem cap_le_caused : cap n k c ≤ c.impact.causedFen := by
  unfold cap
  split <;> simp
  all_goals split <;> simp

theorem no_causal_amount_zero (h : c.impact.causedFen = 0) : cap n k c = 0 :=
  Nat.eq_zero_of_le_zero (h ▸ cap_le_caused n k c)

theorem cap_le_total : cap n k c ≤ c.totalFen :=
  Nat.le_trans (cap_le_caused n k c) (Nat.le_add_left _ _)

/-- 即使对其他原因导致的未明金额，本条也不提供免责依据。 -/
theorem protected_remainder :
    c.determinedFen + c.unrelatedUnknownFen ≤ c.totalFen - cap n k c := by
  have := cap_le_caused n k c
  unfold Claim.totalFen
  omega

theorem full_iff (h : 0 < c.totalFen) :
    cap n k c = c.totalFen ↔
      (n = .late .intentional ∨ n = .late .gross) ∧
      k.knew = false ∧ k.shouldKnow = false ∧
      c.determinedFen = 0 ∧ c.unrelatedUnknownFen = 0 := by
  constructor
  · intro he
    obtain ⟨hn, hk, hs, _⟩ := (positive_iff n k c).mp (he.symm ▸ h)
    have := protected_remainder n k c
    exact ⟨hn, hk, hs, by omega, by omega⟩
  · rintro ⟨hn, hk, hs, hd, hu⟩
    rw [qualifying_exact n k c hn hk hs]
    simp [Claim.totalFen, hd, hu]

theorem examples :
    let claim : Claim := ⟨8000000, 0, .difficulty 2000000⟩
    claim.totalFen = 10000000 ∧
    cap (.late .gross) ⟨false, false⟩ claim = 2000000 ∧
    cap (.late .gross) ⟨true, false⟩ claim = 0 ∧
    cap (.late .gross) ⟨false, true⟩ claim = 0 := by decide

end CnLaw.Semantics.InsuranceNotice
