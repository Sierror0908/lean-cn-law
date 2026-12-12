import CnLaw.Kernel.Organization

/-!
《民法典》（2020 年通过）第 447–450 条与法释〔2020〕28 号第 62 条，均自
2021-01-01 施行。每次核对一笔债权和拟留置的一份动产。除价值相当性外，
输入均须已经查明。不同合同不当然意味着不同法律关系。
-/
namespace CnLaw.Semantics.LienReturn

open CnLaw.Organization

structure Preconditions where
  due : Bool
  unpaid : Bool
  lawfulPossession : Bool
  statutoryBan : Bool
  agreedBan : Bool
  deriving Repr

def Preconditions.met (p : Preconditions) : Bool :=
  p.due && p.unpaid && p.lawfulPossession && !p.statutoryBan && !p.agreedBan

/-- 第 450 条的相当性由外部认定，不预设容差或严格等价。 -/
inductive Portion where
  | indivisible
  | divisible (commensurate : FactStatus)
  deriving Repr

def Portion.complies : Portion → FactStatus
  | .indivisible => .established
  | .divisible status => status

structure Facts where
  sameRelation : Bool
  bothEnterprises : Bool
  thirdPartyOwned : Bool -- false 表示债务人所有
  inOngoingBusiness : Bool
  deriving Repr

inductive OwnerReturn where
  | outsideRule
  | denyOnOwnershipAlone
  | support
  deriving DecidableEq, Repr

structure Assessment where
  priorityForPortion : FactStatus
  debtorReturnSupported : Bool
  ownerReturn : OwnerReturn
  deriving Repr

/-- 分别核验所选范围内留置并优先受偿、债务人依第 62 条第 2 款请求返还、
第三人依第 1、3 款请求返还。后两项仅就该款事由，假定已提出相应请求。 -/
def assess (p : Preconditions) (f : Facts) (s : Portion) : Assessment :=
  if p.met then
    let commercial := !f.sameRelation && f.bothEnterprises
    let eligible := f.sameRelation ||
      (commercial && !f.thirdPartyOwned && f.inOngoingBusiness)
    { priorityForPortion := if eligible then s.complies else .negated
      debtorReturnSupported := commercial && !f.inOngoingBusiness
      ownerReturn := if !f.thirdPartyOwned then .outsideRule
        else if f.sameRelation then .denyOnOwnershipAlone
        else if commercial then .support else .outsideRule }
  else ⟨.negated, false, .outsideRule⟩

theorem excluded (p : Preconditions) (f : Facts) (s : Portion)
    (h : p.due = false ∨ p.unpaid = false ∨ p.lawfulPossession = false ∨
      p.statutoryBan = true ∨ p.agreedBan = true) :
    assess p f s = ⟨.negated, false, .outsideRule⟩ := by
  rcases h with h | h | h | h | h <;> simp [assess, Preconditions.met, h]

theorem priority_iff (p : Preconditions) (f : Facts) (s : Portion) :
    (assess p f s).priorityForPortion = .established ↔
      p.met = true ∧ s.complies = .established ∧
        (f.sameRelation = true ∨ (f.bothEnterprises = true ∧
          f.thirdPartyOwned = false ∧ f.inOngoingBusiness = true)) := by
  cases hm : p.met <;> cases hr : f.sameRelation <;>
    simp [assess, hm, hr, and_assoc, and_comm]
  split <;> simp_all <;> grind

theorem divisible_scope (p : Preconditions) (f : Facts) (status : FactStatus) :
    (assess p f (.divisible status)).priorityForPortion =
      if (assess p f .indivisible).priorityForPortion = .established
      then status else .negated := by
  unfold assess
  dsimp only
  split
  · dsimp only [Portion.complies]
    split <;> rfl
  · rfl

theorem debtor_return_iff (p : Preconditions) (f : Facts) (s : Portion) :
    (assess p f s).debtorReturnSupported = true ↔
      p.met = true ∧ f.sameRelation = false ∧ f.bothEnterprises = true ∧
        f.inOngoingBusiness = false := by
  cases hm : p.met <;> simp [assess, hm, and_assoc]

theorem owner_return_iff (p : Preconditions) (f : Facts) (s : Portion) :
    (assess p f s).ownerReturn = .support ↔
      p.met = true ∧ f.sameRelation = false ∧ f.bothEnterprises = true ∧
        f.thirdPartyOwned = true := by
  cases hm : p.met <;> cases hr : f.sameRelation <;> cases ht : f.thirdPartyOwned <;>
    simp [assess, hm, hr, ht]

/-- 同一第三人动产，仅切换法律关系。持续经营与否只改变债务人的返还路径。 -/
theorem third_party_switch (p : Preconditions) (h : p.met = true)
    (ongoing : Bool) (s : Portion) :
    assess p ⟨true, true, true, ongoing⟩ s =
      ⟨s.complies, false, .denyOnOwnershipAlone⟩ ∧
    assess p ⟨false, true, true, ongoing⟩ s =
      ⟨.negated, !ongoing, .support⟩ := by
  simp [assess, h]

theorem same_relation_third_party (p : Preconditions) (h : p.met = true)
    (enterprises ongoing : Bool) (s : Portion) :
    assess p ⟨true, enterprises, true, ongoing⟩ s =
      ⟨s.complies, false, .denyOnOwnershipAlone⟩ := by
  simp [assess, h]

theorem noncommercial_cross_relation (p : Preconditions) (third ongoing : Bool) (s : Portion) :
    assess p ⟨false, false, third, ongoing⟩ s = ⟨.negated, false, .outsideRule⟩ := by
  cases hm : p.met <;> cases third <;> simp [assess, hm]

/-- 任一明示返还路径成立，均排除就所选范围肯定优先受偿，含相当性待查情形。 -/
theorem return_blocks_priority (p : Preconditions) (f : Facts) (s : Portion)
    (h : (assess p f s).debtorReturnSupported = true ∨ (assess p f s).ownerReturn = .support) :
    (assess p f s).priorityForPortion = .negated := by
  rw [debtor_return_iff, owner_return_iff] at h
  rcases h with ⟨hm, hr, he, ho⟩ | ⟨hm, hr, he, ht⟩ <;> simp_all [assess]

theorem debtor_owned_cross_relation (p : Preconditions) (h : p.met = true)
    (ongoing : Bool) (s : Portion) :
    assess p ⟨false, true, false, ongoing⟩ s =
      ⟨if ongoing then s.complies else .negated, !ongoing, .outsideRule⟩ := by
  simp [assess, h]

/-- 甲乙均为企业，丙车不可分。即便旧债产生于持续经营，转换关系仍翻转结果。 -/
theorem repair_example :
    let p : Preconditions := ⟨true, true, true, false, false⟩
    assess p ⟨true, true, true, true⟩ .indivisible =
      ⟨.established, false, .denyOnOwnershipAlone⟩ ∧
    assess p ⟨false, true, true, true⟩ .indivisible =
      ⟨.negated, false, .support⟩ :=
  third_party_switch _ rfl true .indivisible

end CnLaw.Semantics.LienReturn
