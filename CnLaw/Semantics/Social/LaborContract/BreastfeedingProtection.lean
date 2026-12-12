/-!
# 女职工劳动保护特别规定第九条

国务院令第 619 号，自 2012 年 4 月 28 日起施行。第一款禁止延长劳动时间和安排夜班，
第二款要求在每天劳动时间内安排哺乳时间。本模块输出义务，不评价一份排班是否合规。
-/

namespace CnLaw.Semantics.BreastfeedingProtection

structure Duties where
  prohibitsExtendedWorkingTime : Bool
  prohibitsNightWork : Bool
  breastfeedingHoursWithinWorkday : Nat
  deriving DecidableEq, Repr

inductive Assessment where
  /-- 待核。若已确认至少哺乳一名未满周岁的婴儿，两项排班禁令仍已确立。 -/
  | requiresReview (schedulingProhibitionsEstablished : Bool)
  | notApplicable
  | applies (duties : Duties)
  deriving DecidableEq, Repr

/--
`coveredWorker` 是经确认的用人单位及女职工身份。年龄清单必须完整，只列实际哺乳的不同婴儿，
用核定的已满月龄表示（12 表示已经到达第一个周岁生日）。空清单表示确认没有哺乳，
而非记录缺失。`multipleBirth = some true` 表示确认清单属于同次多胞胎生育，
`some false` 表示已确认没有多胞胎加时事实，`none` 表示尚未核实。
未确认没有多胞胎加时事实且年龄横跨周岁边界时，小时数留待核对，不影响两项排班禁令。
-/
def assess (coveredWorker : Option Bool) (nursedAgesMonths : Option (List Nat))
    (multipleBirth : Option Bool) : Assessment :=
  match coveredWorker, nursedAgesMonths with
  | some false, _ => .notApplicable
  | some true, some [] => .notApplicable
  | some true, some (age :: others) =>
    if (age :: others).all (fun n => decide (12 ≤ n)) then .notApplicable
    else if others = [] ∨ multipleBirth = some false then .applies ⟨true, true, 1⟩
    else if (age :: others).all (fun n => decide (n < 12)) ∧ multipleBirth = some true then
      .applies ⟨true, true, 1 + others.length⟩
    else .requiresReview true
  | _, _ => .requiresReview false

theorem unknown_worker_needs_review (ages : Option (List Nat)) (multiple : Option Bool) :
    assess none ages multiple = .requiresReview false := by
  cases ages <;> rfl

theorem unknown_nursing_facts_need_review (multiple : Option Bool) :
    assess (some true) none multiple = .requiresReview false := rfl

theorem outside_scope (ages : Option (List Nat)) (multiple : Option Bool) :
    assess (some false) ages multiple = .notApplicable := by
  cases ages <;> rfl

theorem known_no_nursing (multiple : Option Bool) :
    assess (some true) (some []) multiple = .notApplicable := rfl

theorem one_infant_under_one (age : Nat) (multiple : Option Bool) (h : age < 12) :
    assess (some true) (some [age]) multiple = .applies ⟨true, true, 1⟩ := by
  simp [assess, Nat.not_le.mpr h]

theorem one_infant_at_or_above_one (age : Nat) (multiple : Option Bool) (h : 12 ≤ age) :
    assess (some true) (some [age]) multiple = .notApplicable := by
  simp [assess, h]

theorem multiple_birth_hours (age : Nat) (others : List Nat) (h : age < 12)
    (hall : ∀ n ∈ others, n < 12) :
    assess (some true) (some (age :: others)) (some true) =
      .applies ⟨true, true, 1 + others.length⟩ := by
  have ha : others.all (fun n => decide (n < 12)) = true :=
    List.all_eq_true.mpr (fun n hn => decide_eq_true (hall n hn))
  by_cases hn : others = [] <;> simp [assess, h, Nat.not_le.mpr h, ha, hn]

theorem all_at_or_above_one (age : Nat) (others : List Nat) (multiple : Option Bool)
    (h : 12 ≤ age) (hall : ∀ n ∈ others, 12 ≤ n) :
    assess (some true) (some (age :: others)) multiple = .notApplicable := by
  have ha : others.all (fun n => decide (12 ≤ n)) = true :=
    List.all_eq_true.mpr (fun n hn => decide_eq_true (hall n hn))
  simp [assess, h, ha]

private theorem all_at_or_above_one_false (ages : List Nat) (age : Nat)
    (hm : age ∈ ages) (h : age < 12) :
    ages.all (fun n => decide (12 ≤ n)) = false := by
  apply Bool.eq_false_iff.mpr
  intro hall
  exact Nat.not_le.mpr h (of_decide_eq_true ((List.all_eq_true.mp hall) age hm))

theorem no_multiple_birth_base_hour (ages : List Nat) (age : Nat)
    (hm : age ∈ ages) (h : age < 12) :
    assess (some true) (some ages) (some false) = .applies ⟨true, true, 1⟩ := by
  cases ages with
  | nil => simp at hm
  | cons first others =>
    simp only [assess, all_at_or_above_one_false _ age hm h, Bool.false_eq_true, ite_false,
      or_true, ite_true]

theorem unconfirmed_multiple_birth_needs_review (age : Nat) (others : List Nat)
    (h : age < 12) (hne : others ≠ []) :
    assess (some true) (some (age :: others)) none = .requiresReview true := by
  simp [assess, hne, Nat.not_le.mpr h]

theorem mixed_age_bands_need_review (ages : List Nat) (under older : Nat)
    (hu : under ∈ ages) (ho : older ∈ ages) (hu12 : under < 12) (ho12 : 12 ≤ older)
    (multiple : Option Bool) (hm : multiple ≠ some false) :
    assess (some true) (some ages) multiple = .requiresReview true := by
  cases ages with
  | nil => simp at hu
  | cons age others =>
    have hBelow : (age :: others).all (fun n => decide (n < 12)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hall
      exact Nat.not_lt.mpr ho12 (of_decide_eq_true ((List.all_eq_true.mp hall) older ho))
    have hne : others ≠ [] := by
      rintro rfl
      simp only [List.mem_singleton] at hu ho
      omega
    simp only [assess, all_at_or_above_one_false _ under hu hu12, hBelow, hne, hm,
      Bool.false_eq_true, false_or, false_and, ite_false]

theorem applied_duties (worker : Option Bool) (ages : Option (List Nat))
    (multiple : Option Bool) (duties : Duties) (h : assess worker ages multiple = .applies duties) :
    duties.prohibitsExtendedWorkingTime = true ∧ duties.prohibitsNightWork = true ∧
      0 < duties.breastfeedingHoursWithinWorkday := by
  cases worker with
  | none => simp [unknown_worker_needs_review] at h
  | some worker =>
    cases worker with
    | false => simp [outside_scope] at h
    | true =>
      cases ages with
      | none => simp [assess] at h
      | some ages =>
        cases ages with
        | nil => simp [assess] at h
        | cons age others =>
          simp only [assess] at h
          split at h
          · contradiction
          split at h
          · cases h
            exact ⟨rfl, rfl, by decide⟩
          · split at h
            · cases h
              exact ⟨rfl, rfl, by change 0 < 1 + others.length; omega⟩
            · contradiction

theorem acceptance :
    assess (some true) (some [10, 10]) (some true) = .applies ⟨true, true, 2⟩ ∧
    assess (some true) (some [10]) (some false) = .applies ⟨true, true, 1⟩ ∧
    assess (some true) (some [12]) (some false) = .notApplicable ∧
    assess (some true) (some [0, 11]) (some false) = .applies ⟨true, true, 1⟩ ∧
    assess (some true) (some [10, 10]) none = .requiresReview true := by decide

end CnLaw.Semantics.BreastfeedingProtection
