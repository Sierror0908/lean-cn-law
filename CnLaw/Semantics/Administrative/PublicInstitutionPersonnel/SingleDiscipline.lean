import Std.Time.Date.PlainDate

/-!
人社部发〔2023〕58号《事业单位工作人员处分规定》第2、4–7、43条。
https://zsgx.mohrss.gov.cn/zsgx/htmlDocument/2024-01-10/detail_49961.html
One applicable decision by an appointing authority or public institution.
Article 8 combinations and Article 32 release are outside this calculation.
-/
namespace CnLaw.Semantics.InstitutionDiscipline
open Std.Time

inductive Sanction where
  | warning | demerit | demotion | dismissal
  deriving DecidableEq, Repr

/-- Only the effect attributable to this decision. -/
inductive Annual where
  | noExcellent | commentsOnly | noRestriction
  deriving DecidableEq, Repr

/-- Article 7 covers both professional title review and worker skill grading. -/
inductive Review where
  | barred | noBar | pending
  deriving DecidableEq, Repr

inductive Result where
  | managementLaw
  | relationshipEnds (effective : PlainDate)
  | assessed (annual : Annual) (review : Review)
  deriving DecidableEq, Repr

/-- Article 5. Dismissal has no fixed term. -/
def months : Sanction → Option Nat
  | .warning => some 6
  | .demerit => some 12
  | .demotion => some 24
  | .dismissal => none

/-- Calendar reference only. Confirm the first day outside the term separately. -/
def anniversary (s : Sanction) (decision : PlainDate) : Option PlainDate :=
  (months s).map fun n => decision.addMonthsClip (.ofNat n)

/-- A missing or inconsistent end cannot establish expiry. -/
private def duringTerm (start query : PlainDate) (firstOutside : Option PlainDate) : Review :=
  if query.toEpochDay.val < start.toEpochDay.val then .noBar
  else if query.toEpochDay.val = start.toEpochDay.val then .barred
  else match firstOutside with
    | none => .pending
    | some stop =>
      if stop.toEpochDay.val ≤ start.toEpochDay.val then .pending
      else if query.toEpochDay.val < stop.toEpochDay.val then .barred else .noBar

/-- Management means actually performing management duties (Article 2).
The assessment year and the participation date are independent queries. -/
def assess (management : Bool) (s : Sanction) (decision : PlainDate)
    (year : Int) (query : PlainDate) (firstOutside : Option PlainDate) : Result :=
  if management then .managementLaw
  else
    let same := year = decision.year.toInt
    match s with
    | .dismissal => .relationshipEnds decision
    | .warning => .assessed (if same then .noExcellent else .noRestriction) .noBar
    | .demerit => .assessed (if same then .commentsOnly else .noRestriction)
        (duringTerm decision query firstOutside)
    | .demotion => .assessed
        (if same ∨ year = decision.year.toInt + 1 then .commentsOnly else .noRestriction)
        (duringTerm decision query firstOutside)

variable (s : Sanction) (d : PlainDate) (y : Int) (q : PlainDate) (e : Option PlainDate)

theorem term_lengths : months .warning = some 6 ∧ months .demerit = some 12 ∧
    months .demotion = some 24 ∧ months .dismissal = none := by decide

theorem management_route : assess true s d y q e = .managementLaw := rfl

theorem dismissal_ends : assess false .dismissal d y q e = .relationshipEnds d := rfl

theorem warning_effect : assess false .warning d y q e =
    .assessed (if y = d.year.toInt then .noExcellent else .noRestriction) .noBar := rfl

theorem comments_only_iff :
    (∃ r, assess false s d y q e = .assessed .commentsOnly r) ↔
      (s = .demerit ∧ y = d.year.toInt) ∨
      (s = .demotion ∧ (y = d.year.toInt ∨ y = d.year.toInt + 1)) := by
  cases s <;> simp [assess] <;> first | omega | split <;> simp

theorem barred_iff (stop : PlainDate) (valid : d.toEpochDay.val < stop.toEpochDay.val) :
    (∃ a, assess false s d y q (some stop) = .assessed a .barred) ↔
      (s = .demerit ∨ s = .demotion) ∧
      d.toEpochDay.val ≤ q.toEpochDay.val ∧ q.toEpochDay.val < stop.toEpochDay.val := by
  cases s <;> simp [assess, duringTerm, Int.not_le.mpr valid] <;>
    (repeat' split) <;> simp <;> omega

theorem pending_iff :
    (∃ a, assess false s d y q e = .assessed a .pending) ↔
      (s = .demerit ∨ s = .demotion) ∧ d.toEpochDay.val < q.toEpochDay.val ∧
      (∀ stop, e = some stop → stop.toEpochDay.val ≤ d.toEpochDay.val) := by
  cases s <;> cases e <;> simp [assess, duringTerm] <;>
    (repeat' split) <;> simp <;> omega

theorem decision_day (h : s = .demerit ∨ s = .demotion) :
    ∃ a, assess false s d y d e = .assessed a .barred := by
  rcases h with rfl | rfl <;> simp [assess, duringTerm]

theorem next_year_demerit (stop : PlainDate)
    (started : d.toEpochDay.val ≤ q.toEpochDay.val)
    (active : q.toEpochDay.val < stop.toEpochDay.val) :
    assess false .demerit d (d.year.toInt + 1) q (some stop) =
      .assessed .noRestriction .barred := by
  simp [assess, duringTerm, Int.not_lt.mpr started, active,
    Int.not_le.mpr (Int.lt_of_le_of_lt started active)]
  omega

theorem december_example :
    let decision := PlainDate.ofYearMonthDayClip 2026 12 15
    let query := PlainDate.ofYearMonthDayClip 2027 6 15
    let stop := anniversary .demerit decision
    stop = some (PlainDate.ofYearMonthDayClip 2027 12 15) ∧
    assess false .demerit decision 2026 query stop = .assessed .commentsOnly .barred ∧
    assess false .demerit decision 2027 query stop = .assessed .noRestriction .barred := by
  decide

/-- Article 6 and Article 7 applied to the same decision. -/
def demoOutput : IO Unit := do
  let d := PlainDate.ofYearMonthDayClip 2026 12 15
  let q := PlainDate.ofYearMonthDayClip 2027 6 15
  let stop := anniversary .demerit d
  IO.println "《事业单位工作人员处分规定》第6、7条：2026年12月记过，2027年6月参评"
  for y in [2026, 2027] do
    IO.println s!"  {y} 年度考核与参评限制：{repr (assess false .demerit d y q stop)}"

end CnLaw.Semantics.InstitutionDiscipline
