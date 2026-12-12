import CnLaw.Semantics.CivilCommercial.Company.Basic

/-!
《中华人民共和国公司法》（2023 年修订，2024-07-01 施行）第二十三条，见 corpus/company_law.md。
按已核实的股东身份、控制关系及同一行为的事实认定核验各款。编号按主体唯一，
股东名册须完整。仅查询新增的连带责任，不计算债务人本身的清偿义务。
-/

namespace CnLaw.Semantics.CompanyLaw.Veil

/-- 同一股东实施的一组行为。used 列出实际用于该行为的公司，控制本身不推定利用。 -/
structure Episode where
  shareholder : Nat
  controlled : List Nat
  used : List Nat
  abusesPersonality : Bool
  abusesLimitedLiability : Bool
  evadesDebt : Bool
  /-- 因该行为致债权人利益严重受损的公司编号。 -/
  harmedCompanies : List Nat

def misconduct (e : Episode) (c : Nat) : Bool :=
  e.abusesPersonality && e.abusesLimitedLiability && e.evadesDebt && decide (c ∈ e.harmedCompanies)

theorem misconduct_iff (e : Episode) (c : Nat) :
    misconduct e c = true ↔ e.abusesPersonality = true ∧ e.abusesLimitedLiability = true ∧
      e.evadesDebt = true ∧ c ∈ e.harmedCompanies := by
  simp [misconduct, and_assoc]

/-- 对该债务人及其唯一股东的财产独立举证结果。 -/
inductive ProofStatus where
  | pending | established | failed
  deriving DecidableEq

structure Debtor where
  company : Nat
  owners : List Nat
  independence : ProofStatus

/-- 第一款不要求股东具有控制权。 -/
def vertical (d : Debtor) (e : Episode) : Bool :=
  decide (e.shareholder ∈ d.owners) && decide (d.company ∈ e.used) && misconduct e d.company

theorem vertical_iff (d : Debtor) (e : Episode) :
    vertical d e = true ↔ e.shareholder ∈ d.owners ∧ d.company ∈ e.used ∧
      misconduct e d.company = true := by
  simp [vertical, and_assoc]

/-- 第三款按不同股东身份计数，空名册不触发。 -/
def sole (d : Debtor) (s : Nat) : Bool :=
  decide (s ∈ d.owners) && d.owners.all (· == s) && decide (d.independence = .failed)

theorem sole_iff (d : Debtor) (s : Nat) :
    sole d s = true ↔ (∀ t, t ∈ d.owners ↔ t = s) ∧ d.independence = .failed := by
  simp only [sole, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hs, hall⟩, hf⟩
    exact ⟨fun t => ⟨hall t, fun h => h.symm ▸ hs⟩, hf⟩
  · rintro ⟨h, hf⟩
    exact ⟨⟨(h s).mpr rfl, fun t => (h t).mp⟩, hf⟩

theorem sole_excludes_others (d : Debtor) (s t : Nat) (ht : t ∈ d.owners) (hne : t ≠ s) :
    sole d s = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact hne (((sole_iff d s).mp h).1 t |>.mp ht)

def shareholderLiable (d : Debtor) (s : Nat) (events : List Episode) : Bool :=
  events.any (fun e => e.shareholder == s && vertical d e) || sole d s

theorem shareholder_iff (d : Debtor) (s : Nat) (events : List Episode) :
    shareholderLiable d s events = true ↔
      (∃ e ∈ events, e.shareholder = s ∧ e.shareholder ∈ d.owners ∧ d.company ∈ e.used ∧
        misconduct e d.company = true) ∨
      ((∀ t, t ∈ d.owners ↔ t = s) ∧ d.independence = .failed) := by
  simp [shareholderLiable, vertical, sole_iff, and_assoc]

theorem without_misconduct (d : Debtor) (s : Nat) (events : List Episode)
    (h : ∀ e ∈ events, e.shareholder = s → misconduct e d.company = false) :
    shareholderLiable d s events = sole d s := by
  suffices (events.any fun e => e.shareholder == s && vertical d e) = false by
    simp [shareholderLiable, this]
  simp only [List.any_eq_false]
  intro e he
  by_cases hs : e.shareholder = s
  · simp [vertical, h e he hs]
  · simp [hs]

/-- 第二款仅查询另一公司对债务人之债的责任，两端不同本身即见证至少两家公司。 -/
def involved (e : Episode) (c : Nat) : Bool :=
  decide (c ∈ e.controlled) && decide (c ∈ e.used)

/-- 本模型限于组内至少一家公司的债权人因该行为受严重损害的场景。 -/
def groupMisconduct (e : Episode) : Bool :=
  e.used.any (fun c => decide (c ∈ e.controlled) && misconduct e c)

theorem group_iff (e : Episode) :
    groupMisconduct e = true ↔ ∃ c ∈ e.used, c ∈ e.controlled ∧ misconduct e c = true := by
  simp [groupMisconduct]

def horizontal (events : List Episode) (debtor other : Nat) : Bool :=
  debtor != other && events.any (fun e => groupMisconduct e && involved e debtor && involved e other)

theorem horizontal_iff (events : List Episode) (a b : Nat) :
    horizontal events a b = true ↔ a ≠ b ∧ ∃ e ∈ events, groupMisconduct e = true ∧
      a ∈ e.controlled ∧ a ∈ e.used ∧ b ∈ e.controlled ∧ b ∈ e.used := by
  simp [horizontal, involved, and_assoc]

theorem single_company (events : List Episode) (a b : Nat)
    (h : ∀ e ∈ events, ∀ x ∈ e.used, ∀ y ∈ e.used, x = y) :
    horizontal events a b = false := by
  apply Bool.eq_false_iff.mpr
  intro hab
  obtain ⟨hne, e, he, _, _, ua, _, ub⟩ := (horizontal_iff ..).mp hab
  exact hne (h e he a ua b ub)

theorem reciprocal (events : List Episode) (a b : Nat) :
    horizontal events a b = horizontal events b a := by
  apply Bool.eq_iff_iff.mpr
  rw [horizontal_iff, horizontal_iff]
  constructor <;> rintro ⟨hne, e, he, hm, ha, ua, hb, ub⟩ <;>
    exact ⟨hne.symm, e, he, hm, hb, ub, ha, ua⟩

/-- 合并多组记录只能合并已有责任对，不能跨股东或跨行为拼接。 -/
theorem no_stitching (xs ys : List Episode) (a b : Nat) :
    horizontal (xs ++ ys) a b = (horizontal xs a b || horizontal ys a b) := by
  simp [horizontal, List.any_append, Bool.and_or_distrib_left]

theorem control_alone (events : List Episode) (a b : Nat)
    (h : ∀ e ∈ events, groupMisconduct e = true → a ∈ e.used → b ∉ e.used) :
    horizontal events a b = false := by
  apply Bool.eq_false_iff.mpr
  simp only [ne_eq, horizontal_iff]
  rintro ⟨_, e, he, hm, _, ua, _, ub⟩
  exact h e he hm ua ub

/-- 删除所有相关滥用事实后，唯一股东举证失败仍独立触发第三款。 -/
theorem sole_without_abuse (d : Debtor) (s b : Nat) (events : List Episode)
    (owners : ∀ t, t ∈ d.owners ↔ t = s) (failed : d.independence = .failed)
    (h : ∀ e ∈ events, e.abusesPersonality = false) :
    shareholderLiable d s events = true ∧ horizontal events d.company b = false := by
  refine ⟨(shareholder_iff ..).mpr (.inr ⟨owners, failed⟩), control_alone _ _ _ ?_⟩
  intro e he hm
  obtain ⟨c, _, _, hc⟩ := (group_iff e).mp hm
  simp [misconduct, h e he] at hc

/-- 组内相互连带不把别家债权人的损害移作本公司第一款的依据。 -/
theorem harm_is_local (d : Debtor) (e : Episode) (b : Nat)
    (pair : horizontal [e] b d.company = true) (h : d.company ∉ e.harmedCompanies) :
    horizontal [e] d.company b = true ∧ vertical d e = false := by
  rw [reciprocal]
  exact ⟨pair, by simp [vertical, misconduct, h]⟩

private def sample : Episode := ⟨1, [2,3,4], [2,3], true, true, true, [2]⟩

example : vertical ⟨2, [1], .established⟩ sample = true ∧
    vertical ⟨3, [1], .established⟩ sample = false ∧ horizontal [sample] 3 2 = true ∧
    horizontal [sample] 2 3 = true ∧ horizontal [sample] 2 4 = false := by decide

example : let e := { sample with abusesPersonality := false }
    let d : Debtor := ⟨2, [1], .failed⟩
    vertical d e = false ∧ horizontal [e] 2 3 = false ∧ shareholderLiable d 1 [e] = true := by
  decide

end CnLaw.Semantics.CompanyLaw.Veil
