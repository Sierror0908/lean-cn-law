import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilTimeLimits
import Std.Time.Date.PlainDate

/-! Civil Procedure Law Art. 250 and SPC Interpretation Art. 481.
First application for matured affirmative performance under one effective
instrument. Other acceptance conditions hold. No suspension or interruption.
Dates are Gregorian day numbers from 1970-01-01. -/
namespace CnLaw.Semantics.EnforcementLimitation

/-- A nonempty collection of due dates, in any input order. A singleton
covers a single performance period. Absence of a term is a distinct fact. -/
inductive Terms where
  | unspecified (effective : Nat)
  | scheduled (due : Nat) (others : List Nat)
  deriving Repr, DecidableEq

def anchor : Terms → Nat
  | .unspecified effective => effective
  | .scheduled due others => others.foldl max due

/-- Calendar convention of Civil Code Art. 202, including February clipping.
The anchor itself is excluded from counting (CPL Art. 85, Interpretation Art. 125). -/
def anniversary (day : Nat) : Nat :=
  ((Std.Time.PlainDate.ofEpochDay ⟨day⟩).addYearsClip 2).toEpochDay.val.toNat

/-- Supply the verified effective last day for the nominal anniversary,
including any applicable holiday adjustment. Missing evidence stays open. -/
abbrev Calendar := Nat → Option Nat

private def adjusted (cal : Calendar) (start nominal : Nat) : Option Nat := do
  let last ← cal nominal
  if start < nominal ∧ nominal ≤ last then some last else none

def deadline (cal : Calendar) (t : Terms) : Option Nat :=
  adjusted cal (anchor t) (anniversary (anchor t))

/-- Filing uses the legally relevant date (including applicable posting
rules). A pre-anchor filing lies outside this all-due comparison. -/
def late (cal : Calendar) (t : Terms) (filed : Nat) (afterClose : Option Bool) : Option Bool :=
  (deadline cal t).bind fun last => CivilTimeLimits.afterCutoff (anchor t) last filed afterClose

theorem anchor_unspecified (effective : Nat) : anchor (.unspecified effective) = effective := rfl

theorem anchor_single (due : Nat) : anchor (.scheduled due []) = due := rfl

theorem anchor_le_iff (due bound : Nat) (others : List Nat) :
    anchor (.scheduled due others) ≤ bound ↔
      due ≤ bound ∧ ∀ d ∈ others, d ≤ bound := by
  induction others generalizing due with
  | nil => simp [anchor]
  | cons d ds ih =>
    unfold anchor at *
    simp [ih, Nat.max_le, and_assoc]

/-- Insert or remove any block of earlier dates anywhere, even when
the maximum is in the suffix. -/
theorem earlier_dates (cal : Calendar) (due : Nat) (xs ys extra : List Nat)
    (h : ∀ d ∈ extra, d ≤ anchor (.scheduled due (xs ++ ys))) :
    deadline cal (.scheduled due (xs ++ extra ++ ys)) =
      deadline cal (.scheduled due (xs ++ ys)) := by
  have eq : anchor (.scheduled due (xs ++ extra ++ ys)) =
      anchor (.scheduled due (xs ++ ys)) := by
    apply Nat.le_antisymm
    · obtain ⟨hd, hs⟩ := (anchor_le_iff due _ (xs ++ ys)).mp (Nat.le_refl _)
      rw [anchor_le_iff]
      simp only [List.forall_mem_append] at hs ⊢
      exact ⟨hd, ⟨hs.1, h⟩, hs.2⟩
    · obtain ⟨hd, hs⟩ := (anchor_le_iff due _ (xs ++ extra ++ ys)).mp (Nat.le_refl _)
      rw [anchor_le_iff]
      simp only [List.forall_mem_append] at hs ⊢
      exact ⟨hd, hs.1.1, hs.2⟩
  simp only [deadline, eq]

/-- The first input can itself be an earlier instalment. -/
theorem earlier_head (cal : Calendar) (early due : Nat) (others : List Nat)
    (h : early ≤ anchor (.scheduled due others)) :
    deadline cal (.scheduled early (due :: others)) = deadline cal (.scheduled due others) := by
  have eq : anchor (.scheduled early (due :: others)) = anchor (.scheduled due others) := by
    apply Nat.le_antisymm
    · rw [anchor_le_iff, List.forall_mem_cons]
      exact ⟨h, (anchor_le_iff due _ others).mp (Nat.le_refl _)⟩
    · have bounds := (anchor_le_iff early _ (due :: others)).mp (Nat.le_refl _)
      rw [List.forall_mem_cons] at bounds
      exact (anchor_le_iff due _ others).mpr bounds.2
  simp only [deadline, eq]

private theorem adjusted_iff (cal : Calendar) (start nominal last : Nat) :
    adjusted cal start nominal = some last ↔
      cal nominal = some last ∧ start < nominal ∧ nominal ≤ last := by
  cases hc : cal nominal with
  | none => simp [adjusted, hc]
  | some d => by_cases h : d = last <;> simp [adjusted, hc, h]

theorem deadline_iff (cal : Calendar) (t : Terms) (last : Nat) :
    deadline cal t = some last ↔ cal (anniversary (anchor t)) = some last ∧
      anchor t < anniversary (anchor t) ∧ anniversary (anchor t) ≤ last := by
  exact adjusted_iff cal _ _ _

theorem deadline_missing_iff (cal : Calendar) (t : Terms) :
    deadline cal t = none ↔
      ¬ ∃ last, cal (anniversary (anchor t)) = some last ∧
        anchor t < anniversary (anchor t) ∧ anniversary (anchor t) ≤ last := by
  simp only [← deadline_iff]
  cases deadline cal t <;> simp

theorem unresolved_deadline (cal : Calendar) (t : Terms) (filed : Nat) (clock : Option Bool)
    (h : deadline cal t = none) : late cal t filed clock = none := by simp [late, h]

theorem filing_comparison (cal : Calendar) (t : Terms) (last filed : Nat) (clock : Option Bool)
    (h : deadline cal t = some last) :
    late cal t filed clock =
      if filed < anchor t then none else if filed = last then clock
      else some (decide (last < filed)) := by
  obtain ⟨_, ha, hb⟩ := (deadline_iff ..).mp h
  simp [late, h, CivilTimeLimits.afterCutoff, Nat.not_le.mpr (Nat.lt_of_lt_of_le ha hb)]

theorem on_last_day (cal : Calendar) (t : Terms) (last : Nat) (clock : Option Bool)
    (h : deadline cal t = some last) : late cal t last clock = clock := by
  obtain ⟨_, ha, hb⟩ := (deadline_iff ..).mp h
  rw [filing_comparison cal t last _ _ h]
  simp [show ¬ last < anchor t by omega]

/-- The debtor's objection and the court's review are external facts. -/
inductive Objection where
  | absent | pending | rejected | upheld
  deriving Repr, DecidableEq

/-- Acceptance is common to both outcomes. The second stage only answers
whether to refuse enforcement on this ground. An upheld objection contradicting
a verified timely filing is flagged by leaving the second stage unresolved. -/
structure Decision where
  accept : Bool
  refuseForLimitation : Option Bool
  deriving Repr, DecidableEq

def decideApplication (expired : Option Bool) (objection : Objection) : Decision :=
  ⟨true, match objection with
    | .absent | .rejected => some false
    | .pending => none
    | .upheld => if expired = some true then some true else none⟩

theorem must_accept (expired : Option Bool) (o : Objection) :
    (decideApplication expired o).accept = true := rfl

theorem refusal_iff (expired : Option Bool) (o : Objection) :
    (decideApplication expired o).refuseForLimitation = some true ↔
      expired = some true ∧ o = .upheld := by
  cases o <;> simp [decideApplication]

theorem unresolved_review_iff (expired : Option Bool) (o : Objection) :
    (decideApplication expired o).refuseForLimitation = none ↔
      o = .pending ∨ (o = .upheld ∧ expired ≠ some true) := by
  cases o <;> simp [decideApplication]

theorem after_deadline (cal : Calendar) (t : Terms) (last filed : Nat) (clock : Option Bool)
    (h : deadline cal t = some last) (later : last < filed) (o : Objection) :
    decideApplication (late cal t filed clock) o =
      ⟨true, match o with
        | .absent | .rejected => some false
        | .pending => none
        | .upheld => some true⟩ := by
  obtain ⟨_, ha, hb⟩ := (deadline_iff ..).mp h
  rw [filing_comparison cal t last _ _ h]
  simp [show ¬ filed < anchor t by omega, Nat.ne_of_gt later, later]
  cases o <;> rfl

/-- Art. 481 para. 2 only addresses reversal sought on the stated ground
after performance. Other requests are left open. -/
inductive Performance where | noneYet | partialPayment | full
  deriving Repr, DecidableEq

def reversalSupported (p : Performance) (pleadsIgnoranceOfExpiry : Bool) : Option Bool :=
  if p ≠ .noneYet ∧ pleadsIgnoranceOfExpiry then some false else none

theorem reversal_scope (p : Performance) (ground : Bool) :
    reversalSupported p ground = some false ↔ p ≠ .noneYet ∧ ground = true := by
  simp [reversalSupported]

theorem reversal_open (p : Performance) (ground : Bool) :
    reversalSupported p ground = none ↔ p = .noneYet ∨ ground = false := by
  cases p <;> cases ground <;> simp [reversalSupported]

-- 2024-01-12, 2026-01-12, 2027-01-12, 2028-01-12/13. No adjustment.
example : late some (.scheduled 19734 [20465]) 20830 none = some false := by decide
example : deadline some (.scheduled 19734 [20465]) = some 21195 := by decide
example : decideApplication (late some (.scheduled 19734 [20465]) 21196 none) .upheld =
    ⟨true, some true⟩ := by decide
-- 2024-02-29 to 2026-02-28 before holiday adjustment.
example : anniversary 19782 = 20512 := by decide

end CnLaw.Semantics.EnforcementLimitation
