import CnLaw.Semantics.CivilCommercial.Company.Basic

/-! 《中华人民共和国公司法》（2023 年修订，2024-07-01 施行）第 222、223 条。
事件序号按实际先后排序。限适用本版的已完成分立，事实和协议效力由外部核定。 -/
namespace CnLaw.Semantics.CompanyLaw.Division

/-- 经核定的分立后公司名册，至少两家。 -/
abbrev Successor (n : Nat) := Fin (n + 2)

structure Debt where
  creditor : Nat
  debtId : Nat
  arose : Nat
  balanceFen : Nat

/-- 财产分割与内部划债独立。通知、公告为履行事实，不在此判断期限。 -/
structure Background (n : Nat) where
  propertyDivided : Bool
  internalSole : Option (Successor n)
  notified : Bool
  objected : Bool
  announced : Bool

inductive Terms (n : Nat) where
  | unchanged
  | sole (company : Successor n)
  | otherArrangement
  deriving DecidableEq

/-- 原公司已达成的协议，记录相对人、所涉债务和清偿条款。
none 表示已查明无协议。仅通知而沉默不构成协议。 -/
structure Agreement (n : Nat) where
  creditor : Nat
  debtId : Nat
  concluded : Nat
  written : Bool
  terms : Terms n

variable {n : Nat}

def applicable (d : Debt) (splitAt : Nat) (a : Agreement n) : Bool :=
  a.written && decide (a.concluded < splitAt) &&
    a.creditor == d.creditor && a.debtId == d.debtId && a.terms != .unchanged

inductive Exposure where
  | outside
  | joint (balanceFen : Nat)
  | sole (balanceFen : Nat)
  | excludedByTerms
  | consultTerms
  deriving DecidableEq, Repr

/-- 逐公司查询同一笔余额，不能累加各公司的连带金额。 -/
def exposure (d : Debt) (splitAt : Nat) (_facts : Background n)
    (agreement : Option (Agreement n)) (company : Successor n) : Exposure :=
  if d.arose < splitAt then
    match agreement with
    | none => .joint d.balanceFen
    | some a =>
      if applicable d splitAt a then
        match a.terms with
        | .sole who => if company = who then .sole d.balanceFen else .excludedByTerms
        | _ => .consultTerms
      else .joint d.balanceFen
  else .outside

variable (d : Debt) (s : Nat) (b : Background n) (c : Successor n)

theorem outside_iff (a : Option (Agreement n)) :
    exposure d s b a c = .outside ↔ s ≤ d.arose := by
  unfold exposure
  grind

theorem background_independent (b' : Background n) (a : Option (Agreement n)) :
    exposure d s b a c = exposure d s b' a c := rfl

theorem no_agreement (h : d.arose < s) :
    exposure d s b none c = .joint d.balanceFen := by
  simp [exposure, h]

theorem internal_and_silence (h : d.arose < s) (who : Successor n) :
    exposure d s { b with internalSole := some who, notified := true, objected := false }
      none c = .joint d.balanceFen := no_agreement d s _ c h

/-- 即使达成协议，任一要件欠缺仍走默认分支。 -/
theorem joint_iff (a : Agreement n) (h : d.arose < s) :
    exposure d s b (some a) c = .joint d.balanceFen ↔
      a.written = false ∨ s ≤ a.concluded ∨ a.creditor ≠ d.creditor ∨
      a.debtId ≠ d.debtId ∨ a.terms = .unchanged := by
  simp [exposure, h, applicable]
  grind

theorem excluded_iff (a : Agreement n) :
    exposure d s b (some a) c = .excludedByTerms ↔
      d.arose < s ∧ a.written = true ∧ a.concluded < s ∧
      a.creditor = d.creditor ∧ a.debtId = d.debtId ∧
      ∃ who, a.terms = .sole who ∧ c ≠ who := by
  cases ht : a.terms <;> simp [exposure, applicable, ht] <;> grind

theorem sole_allocation (h : d.arose < s) (t : Nat) (ht : t < s) (who : Successor n) :
    exposure d s b (some ⟨d.creditor, d.debtId, t, true, .sole who⟩) c =
      if c = who then .sole d.balanceFen else .excludedByTerms := by
  simp [exposure, applicable, h, ht]

theorem other_terms (h : d.arose < s) (t : Nat) (ht : t < s) :
    exposure d s b (some ⟨d.creditor, d.debtId, t, true, .otherArrangement⟩) c =
      .consultTerms := by
  simp [exposure, applicable, h, ht]

theorem million_yuan :
    let d : Debt := ⟨7, 42, 1, 100000000⟩
    let b : Background 0 := ⟨true, some 0, true, false, true⟩
    let a : Agreement 0 := ⟨7, 42, 2, true, .sole 0⟩
    exposure d 3 b none 1 = .joint 100000000 ∧
    exposure d 3 b (some a) 0 = .sole 100000000 ∧
    exposure d 3 b (some a) 1 = .excludedByTerms := by decide

end CnLaw.Semantics.CompanyLaw.Division
