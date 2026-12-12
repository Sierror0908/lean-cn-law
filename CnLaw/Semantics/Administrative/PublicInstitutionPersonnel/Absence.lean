import CnLaw.Generated.Administrative.PublicInstitutionAbsence

/-!
《事业单位人事管理条例》第十五条（国务院令第652号，自2014年7月1日起施行）。
仅核验已适用本条的工作人员旷工日数。工作日、旷工、连续性和1年期间由外部认定。
-/
namespace CnLaw.Semantics.PublicInstitutionAbsence

structure Grounds where
  consecutive : Bool
  cumulative : Bool
  deriving DecidableEq, Repr

/-- 连续段可跨越累计期间的起点，不能按1年窗口截短。两数均按工作日计。 -/
def assess (longestRun yearTotal : Nat) : Grounds :=
  ⟨decide (15 < longestRun), decide (30 < yearTotal)⟩

/-- 仅表示满足本条的日数条件，解除仍由事业单位依法决定。 -/
def Grounds.met (g : Grounds) : Bool := g.consecutive || g.cumulative

theorem consecutive_iff (r t : Nat) :
    (assess r t).consecutive = true ↔ 16 ≤ r := by
  simp [assess] <;> omega

theorem cumulative_iff (r t : Nat) :
    (assess r t).cumulative = true ↔ 31 ≤ t := by
  simp [assess] <;> omega

theorem met_iff (r t : Nat) :
    (assess r t).met = true ↔ 16 ≤ r ∨ 31 ≤ t := by
  simp only [Grounds.met, Bool.or_eq_true, consecutive_iff, cumulative_iff]

theorem unmet_iff (r t : Nat) :
    (assess r t).met = false ↔ r ≤ 15 ∧ t ≤ 30 := by
  simp [Grounds.met, assess]

/-- 同一1年期间内的完整、互不相连且不重叠的旷工段。无旷工用空表。 -/
abbrev Run := { days : Nat // 0 < days }

/-- 仅在所有相关连续段均完整落入该期间时使用。 -/
def fromRuns (runs : List Run) : Grounds :=
  assess ((runs.map Subtype.val).foldr max 0) (runs.map Subtype.val).sum

theorem fromRuns_consecutive_iff (runs : List Run) :
    (fromRuns runs).consecutive = true ↔ ∃ r ∈ runs, 16 ≤ r.val := by
  simp only [fromRuns, consecutive_iff]
  induction runs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.foldr_cons, List.mem_cons, or_and_right,
      exists_or, exists_eq_left, ← ih]
    omega

theorem fromRuns_cumulative_iff (runs : List Run) :
    (fromRuns runs).cumulative = true ↔ 31 ≤ (runs.map Subtype.val).sum :=
  cumulative_iff _ _

theorem two_short_runs (a b : Run) (ha : a.val ≤ 15) (hb : b.val ≤ 15) :
    (fromRuns [a, b]).met = false := by
  unfold fromRuns
  rw [unmet_iff]
  simp
  omega

theorem separate_extra_day (runs : List Run)
    (short : ∀ r ∈ runs, r.val ≤ 15) (total : (runs.map Subtype.val).sum = 30) :
    (fromRuns (⟨1, by decide⟩ :: runs)).consecutive = false ∧
    (fromRuns (⟨1, by decide⟩ :: runs)).cumulative = true := by
  rw [← Bool.not_eq_true, fromRuns_consecutive_iff, fromRuns_cumulative_iff]
  simp only [List.map_cons, List.sum_cons, total, List.mem_cons]
  constructor
  · rintro ⟨r, hr, h⟩
    rcases hr with rfl | hr
    · contradiction
    · have := short r hr
      omega
  · decide

example : fromRuns [] = ⟨false, false⟩ := rfl
example : fromRuns [⟨15, by decide⟩, ⟨15, by decide⟩] = ⟨false, false⟩ := rfl
example : fromRuns [⟨15, by decide⟩, ⟨15, by decide⟩, ⟨1, by decide⟩] =
    ⟨false, true⟩ := rfl
example : fromRuns [⟨16, by decide⟩] = ⟨true, false⟩ := rfl
example : fromRuns [⟨15, by decide⟩, ⟨16, by decide⟩] = ⟨true, true⟩ := rfl

end CnLaw.Semantics.PublicInstitutionAbsence
