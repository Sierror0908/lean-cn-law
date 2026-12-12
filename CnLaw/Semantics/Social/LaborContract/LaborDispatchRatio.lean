import Lean

/-!
# 劳务派遣用工比例

《劳动合同法》第 66 条第 3 款授权规定比例。《劳务派遣暂行规定》（人社部令
第 22 号，2014 年 3 月 1 日起施行）第 4 条给出分子、分母与上限，第 25 条
给出比例豁免，第 27 条将已经认定为派遣的名义外包等纳入本规定。
-/

namespace CnLaw.Semantics.LaborDispatchRatio

/-- 同一核定用工单位、同一时点的去重人数。各类互斥。外包性质必须先查明。 -/
structure Counts where
  direct : Nat
  declaredDispatch : Nat
  confirmedAsDispatch : Nat
  genuineOutsourcing : Nat
  deriving Repr, DecidableEq

/-- 第 27 条按实际用工形式计入，不按合同名称计入。 -/
def Counts.dispatched (c : Counts) : Nat := c.declaredDispatch + c.confirmedAsDispatch

/-- 第 4 条第 2 款的用工总量。真正外包人员不计入。 -/
def Counts.workforce (c : Counts) : Nat := c.direct + c.dispatched

/-- 正分母的精确分数，保留法定分子和分母，不约分或舍入。 -/
structure ExactRatio where
  numerator : Nat
  denominator : Nat
  positive : 0 < denominator
  deriving Repr, DecidableEq

/-- 第 25 条比例豁免的已查明依据，只针对所评估的派遣使用范围。 -/
inductive Article25Basis where
  | foreignEnterpriseResidentRepresentativeOffice
  | foreignFinancialRepresentativeOfficeInChina
  | seafarerEmployerUsingInternationalOceanGoingSeafarers
  | otherLegallyEstablishedArticle25Case
  deriving Repr, DecidableEq

/-- 先在模型外核定适用口径。第 25 条不豁免船员用人单位使用的所有人员。
同一用工单位混用豁免与普通派遣且口径未核定时，走待复核分支。 -/
inductive Scope where
  | ordinary
  | exempt (basis : Article25Basis)
  | requiresReview
  | outsideModel
  deriving Repr, DecidableEq

inductive Result where
  | withinCap (ratio : ExactRatio)
  | aboveCap (ratio : ExactRatio)
  | noWorkforce
  | exempt (basis : Article25Basis)
  | requiresReview
  | outsideModel
  deriving Repr, DecidableEq

private def assessOrdinary (c : Counts) : Result :=
  if h : 0 < c.workforce then
    let ratio : ExactRatio := ⟨c.dispatched, c.workforce, h⟩
    if 10 * ratio.numerator ≤ ratio.denominator then .withinCap ratio else .aboveCap ratio
  else .noWorkforce

/-- 只有人数完整、外包性质已查明的普通情形才进入比例计算。
`none` 表示人数或分类未确认，不表示零。豁免不是比例达标。 -/
def assess (scope : Scope) (counts : Option Counts) : Result :=
  match scope, counts with
  | .ordinary, some c => assessOrdinary c
  | .ordinary, none | .requiresReview, _ => .requiresReview
  | .exempt basis, _ => .exempt basis
  | .outsideModel, _ => .outsideModel

theorem ordinary_needs_counts :
    assess .ordinary none = .requiresReview := rfl

theorem unconfirmed_scope_requires_review (counts : Option Counts) :
    assess .requiresReview counts = .requiresReview := rfl

theorem outside_scope_not_assessed (counts : Option Counts) :
    assess .outsideModel counts = .outsideModel := rfl

theorem art25_exemption (basis : Article25Basis) (counts : Option Counts) :
    assess (.exempt basis) counts = .exempt basis := rfl

private theorem cross_multiply_cap (c : Counts) :
    10 * c.dispatched ≤ c.workforce ↔ 9 * c.dispatched ≤ c.direct := by
  unfold Counts.workforce
  omega

private theorem ratio_eq (c : Counts) (r : ExactRatio) (h : 0 < c.workforce) :
    (⟨c.dispatched, c.workforce, h⟩ : ExactRatio) = r ↔
      r.numerator = c.dispatched ∧ r.denominator = c.workforce := by
  cases r
  simp [eq_comm]

theorem ordinary_no_workforce_iff (c : Counts) :
    assess .ordinary (some c) = .noWorkforce ↔
      c.direct = 0 ∧ c.declaredDispatch = 0 ∧ c.confirmedAsDispatch = 0 := by
  change assessOrdinary c = .noWorkforce ↔ _
  unfold assessOrdinary
  split
  · rename_i h
    have hne : ¬ (c.direct = 0 ∧ c.declaredDispatch = 0 ∧ c.confirmedAsDispatch = 0) := by
      unfold Counts.workforce Counts.dispatched at h
      omega
    by_cases cap : 10 * c.dispatched ≤ c.workforce <;> simp [cap, hne]
  · rename_i h
    unfold Counts.workforce Counts.dispatched at h
    simp only [true_iff]
    omega

theorem ordinary_within_cap_iff (c : Counts) (r : ExactRatio) :
    assess .ordinary (some c) = .withinCap r ↔
      r.numerator = c.dispatched ∧ r.denominator = c.workforce ∧
      9 * c.dispatched ≤ c.direct := by
  have equivalent := cross_multiply_cap c
  change assessOrdinary c = .withinCap r ↔ _
  unfold assessOrdinary
  split
  · rename_i h
    by_cases cap : 10 * c.dispatched ≤ c.workforce
    · simp [cap, equivalent.mp cap, ratio_eq c r h]
    · simp [cap, mt equivalent.mpr cap]
  · rename_i h
    have different : r.denominator ≠ c.workforce := by
      have := r.positive
      omega
    simp [different]

theorem ordinary_above_cap_iff (c : Counts) (r : ExactRatio) :
    assess .ordinary (some c) = .aboveCap r ↔
      r.numerator = c.dispatched ∧ r.denominator = c.workforce ∧
      c.direct < 9 * c.dispatched := by
  have equivalent := cross_multiply_cap c
  change assessOrdinary c = .aboveCap r ↔ _
  unfold assessOrdinary
  split
  · rename_i h
    by_cases cap : 10 * c.dispatched ≤ c.workforce
    · simp [cap, Nat.not_lt_of_ge (equivalent.mp cap)]
    · have above : c.direct < 9 * c.dispatched :=
        Nat.lt_of_not_ge (mt equivalent.mpr cap)
      simp [cap, above, ratio_eq c r h]
  · rename_i h
    have different : r.denominator ≠ c.workforce := by
      have := r.positive
      omega
    simp [different]

theorem genuine_outsourcing_irrelevant (scope : Scope) (c : Counts) (n : Nat) :
    assess scope (some { c with genuineOutsourcing := n }) = assess scope (some c) := by
  cases scope <;> rfl

theorem art27_counts_both (c : Counts) (n : Nat) :
    let more := { c with confirmedAsDispatch := c.confirmedAsDispatch + n }
    more.dispatched = c.dispatched + n ∧ more.workforce = c.workforce + n := by
  simp [Counts.dispatched, Counts.workforce, Nat.add_assoc]

theorem no_dispatch_with_positive_direct (c : Counts) (hd : 0 < c.direct)
    (hn : c.dispatched = 0) :
    assess .ordinary (some c) = .withinCap ⟨0, c.direct, hd⟩ := by
  apply (ordinary_within_cap_iff c _).2
  simp [Counts.workforce, hn]

theorem dispatch_only_above_cap (c : Counts) (hd : c.direct = 0)
    (hn : 0 < c.dispatched) :
    assess .ordinary (some c) = .aboveCap ⟨c.dispatched, c.dispatched, hn⟩ := by
  apply (ordinary_above_cap_iff c _).2
  simp [Counts.workforce, hd, hn]

/-- 在正用工总量上恰为 10% 时，再增加任意一名已经按第 27 条认定的派遣人员即超限。 -/
theorem at_cap_then_one_more (c : Counts) (h : 0 < c.workforce)
    (atCap : 10 * c.dispatched = c.workforce) :
    assess .ordinary (some c) = .withinCap ⟨c.dispatched, c.workforce, h⟩ ∧
    assess .ordinary (some { c with confirmedAsDispatch := c.confirmedAsDispatch + 1 }) =
      .aboveCap ⟨c.dispatched + 1, c.workforce + 1, Nat.zero_lt_succ _⟩ := by
  constructor
  · apply (ordinary_within_cap_iff c _).2
    unfold Counts.workforce at atCap
    exact ⟨rfl, rfl, by omega⟩
  · let more := { c with confirmedAsDispatch := c.confirmedAsDispatch + 1 }
    apply (ordinary_above_cap_iff more _).2
    have ⟨hn, hw⟩ := art27_counts_both c 1
    change more.dispatched = c.dispatched + 1 at hn
    change more.workforce = c.workforce + 1 at hw
    refine ⟨hn.symm, hw.symm, ?_⟩
    change c.direct < 9 * more.dispatched
    unfold Counts.workforce at atCap
    omega

theorem acceptance :
    assess .ordinary (some ⟨90, 10, 0, 0⟩) = .withinCap ⟨10, 100, by decide⟩ ∧
    assess .ordinary (some ⟨90, 11, 0, 0⟩) = .aboveCap ⟨11, 101, by decide⟩ ∧
    assess .ordinary (some ⟨90, 10, 1, 0⟩) = .aboveCap ⟨11, 101, by decide⟩ ∧
    assess .ordinary (some ⟨90, 10, 0, 1⟩) = .withinCap ⟨10, 100, by decide⟩ ∧
    assess (.exempt .foreignEnterpriseResidentRepresentativeOffice) (some ⟨90, 11, 0, 0⟩) =
      .exempt .foreignEnterpriseResidentRepresentativeOffice := by decide

end CnLaw.Semantics.LaborDispatchRatio
