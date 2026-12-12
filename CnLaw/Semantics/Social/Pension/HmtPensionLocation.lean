import CnLaw.Semantics.Social.Pension.PensionBenefitLocation

/-! Order No. 41 (2019), effective 2020-01-01, Arts. 8(1)–(2) and 12.
Cross-province employment of covered Hong Kong, Macao and Taiwan residents
in employees' basic pension insurance. Eligibility is established externally.
https://www.nhsa.gov.cn/art/2019/11/30/art_104_6466.html
-/
namespace CnLaw.Semantics.HmtPensionLocation
open PensionBenefitLocation

/-- Complete provincial totals ordered by last participation, newest first.
The current relationship is identified separately from that ordering. -/
structure History where
  current : ProvinceMonths
  rows : List ProvinceMonths

def History.Valid (h : History) : Prop :=
  h.current ∈ h.rows ∧ (h.rows.map ProvinceMonths.province).Nodup ∧
  2 ≤ h.rows.length ∧ (∀ r ∈ h.rows, 0 < r.months)

instance (h : History) : Decidable h.Valid := by
  unfold History.Valid
  infer_instance

inductive Stage where
  | pending
  | eligible
  | alreadyReceiving
  deriving DecidableEq

inductive Outcome where
  | applyArrangement
  | noFurtherTransfer
  | processHere (p : Province)
  | returnTo (p : Province)
  | consolidateProcessAndPay (p : Province)
  deriving DecidableEq, Repr

private def longest (xs : List ProvinceMonths) :=
  let maximum := (xs.map ProvinceMonths.months).max?
  xs.find? fun r => some r.months == maximum

private def locate (h : History) : Option Outcome :=
  if tenYearMonths ≤ h.current.months then some (.processHere h.current.province)
  else match h.rows.find? (fun r => decide (tenYearMonths ≤ r.months)) with
    | some r => some (.returnTo r.province)
    | none => (longest h.rows).map fun r => .consolidateProcessAndPay r.province

/-- Article 12 applicability must be checked first. Missing information or a
pending claim gives no benefit location. No temporary account is constructed. -/
def resolveClaim (arrangement : Option Bool) (stage : Stage) (history : Option History) :
    Option Outcome :=
  match arrangement, stage, history with
  | some true, _, _ => some .applyArrangement
  | some false, .alreadyReceiving, _ => some .noFurtherTransfer
  | some false, .eligible, some h => if h.Valid then locate h else none
  | _, _, _ => none

theorem arrangement_priority (s : Stage) (h : Option History) :
    resolveClaim (some true) s h = some .applyArrangement ∧ resolveClaim none s h = none := by
  constructor <;> rfl

theorem after_receipt (h : Option History) :
    resolveClaim (some false) .alreadyReceiving h = some .noFurtherTransfer := rfl

theorem pending_or_missing (h : Option History) :
    resolveClaim (some false) .pending h = none ∧
    resolveClaim (some false) .eligible none = none := by constructor <;> rfl

theorem invalid_history (h : History) (bad : ¬ h.Valid) :
    resolveClaim (some false) .eligible (some h) = none := by
  simp [resolveClaim, bad]

theorem current_priority (h : History) (ok : h.Valid) (full : 120 ≤ h.current.months) :
    resolveClaim (some false) .eligible (some h) = some (.processHere h.current.province) := by
  simp [resolveClaim, ok, locate, tenYearMonths, full]

theorem latest_previous (h : History) (ok : h.Valid) (short : h.current.months < 120)
    (newer older : List ProvinceMonths) (r : ProvinceMonths)
    (order : h.rows = newer ++ r :: older) (full : 120 ≤ r.months)
    (skip : ∀ a ∈ newer, a.months < 120) :
    resolveClaim (some false) .eligible (some h) = some (.returnTo r.province) := by
  have found : h.rows.find? (fun a => decide (tenYearMonths ≤ a.months)) = some r := by
    refine List.find?_eq_some_iff_append.mpr ⟨decide_eq_true full, newer, older, order, ?_⟩
    intro a ha
    have lt : ¬ tenYearMonths ≤ a.months := Nat.not_le.mpr (skip a ha)
    simp only [decide_eq_false lt, Bool.not_false]
  simp [resolveClaim, ok, locate, found]
  exact short

/-- Every more recent record must be strictly shorter. Older ties are allowed. -/
def LastLongest (xs : List ProvinceMonths) (r : ProvinceMonths) : Prop :=
  (∀ a ∈ xs, a.months ≤ r.months) ∧
  ∃ newer older, xs = newer ++ r :: older ∧ ∀ a ∈ newer, a.months < r.months

private theorem longest_spec (xs : List ProvinceMonths) (r : ProvinceMonths) :
    longest xs = some r ↔ LastLongest xs r := by
  simp only [longest, List.find?_eq_some_iff_append, beq_iff_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne]
  constructor
  · rintro ⟨eq, newer, older, order, skip⟩
    have bound := (List.max?_eq_some_iff.mp eq.symm).2
    have le : ∀ a ∈ xs, a.months ≤ r.months :=
      fun a ha => bound _ (List.mem_map_of_mem ha)
    refine ⟨le, newer, older, order, fun a ha => ?_⟩
    exact Nat.lt_of_le_of_ne (le a (by simp [order, ha]))
      (fun e => skip a ha (by rw [e, eq]))
  · rintro ⟨le, newer, older, order, skip⟩
    have eq : (xs.map ProvinceMonths.months).max? = some r.months := by
      apply List.max?_eq_some_iff.mpr
      refine ⟨List.mem_map_of_mem (by simp [order] : r ∈ xs), ?_⟩
      intro b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact le a ha
    refine ⟨eq.symm, newer, older, order, fun a ha => ?_⟩
    simpa [eq] using (Nat.ne_of_lt (skip a ha))

theorem all_short (h : History) (ok : h.Valid) (short : ∀ a ∈ h.rows, a.months < 120)
    (r : ProvinceMonths) (winner : LastLongest h.rows r) :
    resolveClaim (some false) .eligible (some h) =
      some (.consolidateProcessAndPay r.province) := by
  have miss : h.rows.find? (fun a => decide (tenYearMonths ≤ a.months)) = none := by
    exact List.find?_eq_none.mpr fun a ha e => (Nat.not_le.mpr (short a ha)) (of_decide_eq_true e)
  simp [resolveClaim, ok, locate, miss, (longest_spec _ _).mpr winner]
  exact short _ ok.1

theorem unique_last_longest (h : History) (ok : h.Valid) :
    ∃ r, LastLongest h.rows r ∧ ∀ a, LastLongest h.rows a → a = r := by
  cases e : longest h.rows with
  | none =>
    have miss := List.find?_eq_none.mp (show h.rows.find? (fun a =>
      some a.months == (h.rows.map ProvinceMonths.months).max?) = none from e)
    cases m : (h.rows.map ProvinceMonths.months).max? with
    | none =>
      have empty := List.max?_eq_none_iff.mp m
      simp at empty
      exact False.elim (by simpa [empty] using ok.1)
    | some n =>
      obtain ⟨a, ha, eq⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp m).1
      exact False.elim (miss a ha (by simp [eq, m]))
  | some r =>
    refine ⟨r, (longest_spec _ _).mp e, fun a ha => ?_⟩
    exact Option.some.inj (((longest_spec _ _).mpr ha).symm.trans e)

theorem ten_year_boundary (p q : Province) (ne : p ≠ q) :
    let claim := fun n => resolveClaim (some false) .eligible
      (some ⟨⟨p, n⟩, [⟨p, n⟩, ⟨q, 120⟩]⟩)
    claim 119 = some (.returnTo q) ∧ claim 120 = some (.processHere p) := by
  simp [resolveClaim, History.Valid, ne, locate, tenYearMonths]

theorem tied_eight_years :
    resolveClaim (some false) .eligible
      (some ⟨⟨3, 36⟩, [⟨3, 36⟩, ⟨2, 96⟩, ⟨1, 96⟩]⟩) =
      some (.consolidateProcessAndPay 2) := by decide

end CnLaw.Semantics.HmtPensionLocation
