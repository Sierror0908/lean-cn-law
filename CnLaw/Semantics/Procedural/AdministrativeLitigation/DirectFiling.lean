import Std.Time.Date.PlainDate

/-! Direct challenges to effective administrative acts under Administrative Litigation Law
Arts. 46, 48, SPC Interpretation (2018) Arts. 64–65 and 法释〔2026〕3号 Arts. 2–5, 11.
One claimant, verified knowledge (actual or constructive), no holiday or closing-time issue.
See docs/legal-mapping.md for the scope of the calendar and notice assumptions. -/
namespace CnLaw.Semantics.DirectAdminFiling
open Std.Time

def day (d : PlainDate) : Int := d.toEpochDay.val

structure Facts where
  made : PlainDate
  content : PlainDate
  actor : PlainDate
  /-- Direct challenge to the change in rights specified in Art. 3(2). -/
  realRight : Bool

/-- Both facts must be known or imputable. -/
def anchor (f : Facts) : PlainDate :=
  if day f.content ≤ day f.actor then f.actor else f.content

theorem anchor_eq_max (f : Facts) :
    day (anchor f) = max (day f.content) (day f.actor) := by
  unfold anchor
  split <;> omega

def outer (f : Facts) : Int :=
  day (f.made.addYearsClip (if f.realRight then 20 else 5))

def six (d : PlainDate) : Int := day (d.addMonthsClip 6)
def annual (f : Facts) : Int := day ((anchor f).addYearsClip 1)

inductive Notice where
  | correct
  | omitted (periodKnown : PlainDate)
  /-- Established absence of actual or constructive knowledge through filing. -/
  | stillUnaware

def relative (f : Facts) : Notice → Int
  | .correct => six (anchor f)
  | .omitted k => min (six k) (annual f)
  | .stillUnaware => annual f

def deadline (f : Facts) (n : Notice) : Int := min (relative f n) (outer f)

/-- For an omitted notice with dated knowledge, restrict to knowledge acquired
between the joint anchor and filing. Earlier knowledge is outside this model. -/
def chronological (f : Facts) (n : Notice) (filed : Int) : Prop :=
  day f.made ≤ day f.content ∧ day f.made ≤ day f.actor ∧ day (anchor f) ≤ filed ∧
    match n with
    | .omitted k => day (anchor f) ≤ day k ∧ day k ≤ filed
    | _ => True

instance (f : Facts) (n : Notice) (t : Int) : Decidable (chronological f n t) := by
  unfold chronological
  cases n <;> simp only <;> infer_instance

/-- eligible certifies direct proceedings under the current regime with no special
period, erroneous notice, Art. 48 adjustment or other calendar adjustment. -/
def timely (eligible : Bool) (f : Facts) (n : Notice) (t : Int) : Option Bool :=
  if eligible = true ∧ chronological f n t then some (decide (t ≤ deadline f n))
  else none

theorem unresolved_iff (e : Bool) (f : Facts) (n : Notice) (t : Int) :
    timely e f n t = none ↔ e = false ∨ ¬ chronological f n t := by
  cases e <;> simp [timely]

theorem timely_iff (e : Bool) (f : Facts) (n : Notice) (t : Int) :
    timely e f n t = some true ↔ e = true ∧ chronological f n t ∧
      t ≤ relative f n ∧ t ≤ outer f := by
  unfold timely deadline
  split <;> simp_all [Int.le_min] <;> grind

theorem correct_iff (f : Facts) (t : Int) (h : chronological f .correct t) :
    timely true f .correct t = some true ↔ t ≤ six (anchor f) ∧ t ≤ outer f := by
  simp [timely_iff, h, relative]

theorem omitted_iff (f : Facts) (k : PlainDate) (t : Int)
    (h : chronological f (.omitted k) t) :
    timely true f (.omitted k) t = some true ↔
      t ≤ six k ∧ t ≤ annual f ∧ t ≤ outer f := by
  simp [timely_iff, h, relative, Int.le_min, and_assoc]

theorem unaware_iff (f : Facts) (t : Int) (h : chronological f .stillUnaware t) :
    timely true f .stillUnaware t = some true ↔ t ≤ annual f ∧ t ≤ outer f := by
  simp [timely_iff, h, relative]

theorem annual_binds (f : Facts) (k : PlainDate) (h : annual f ≤ six k) :
    deadline f (.omitted k) = deadline f .stillUnaware := by
  simp only [deadline, relative]
  omega

theorem last_day (f : Facts) (n : Notice) (h : chronological f n (deadline f n)) :
    timely true f n (deadline f n) = some true := by
  simp [timely, h]

theorem past_deadline (f : Facts) (n : Notice) (t : Int)
    (h : chronological f n t) (late : deadline f n < t) :
    timely true f n t = some false := by
  simp [timely, h, Int.not_le.mpr late]

theorem outer_bar (f : Facts) (n : Notice) (t : Int)
    (h : chronological f n t) (late : outer f < t) :
    timely true f n t = some false := by
  apply past_deadline f n t h
  unfold deadline
  omega

theorem knowledge_too_late (f : Facts) (n : Notice) (t : Int)
    (h : chronological f n t) (late : outer f < day f.content ∨ outer f < day f.actor) :
    timely true f n t = some false := by
  apply outer_bar f n t h
  have bound := h.2.2.1
  rw [anchor_eq_max] at bound
  omega

theorem outer_binds (f : Facts) (n : Notice) (h : outer f ≤ relative f n) :
    deadline f n = outer f := by
  unfold deadline
  omega

private def may := PlainDate.ofYearMonthDayClip 2026 5 12
private def ordinary : Facts := ⟨may, may, may, false⟩

example :
    let n := Notice.omitted (may.addMonthsClip 10)
    timely true ordinary n (day (may.addMonthsClip 11)) = some true ∧
    timely true ordinary n (day (may.addMonthsClip 13)) = some false := by decide

example :
    let delayed := { ordinary with actor := may.addMonthsClip 3 }
    let filed := day (may.addMonthsClip 8)
    timely true ordinary .correct filed = some false ∧
    timely true delayed .correct filed = some true := by decide

example :
    let known := may.addMonthsClip 59
    let late : Facts := ⟨may, known, known, false⟩
    let edge := day (may.addYearsClip 5)
    timely true late .correct edge = some true ∧
    timely true late .correct (edge + 1) = some false ∧
    timely true {late with realRight := true} .correct (edge + 1) = some true := by decide

example :
    let made := PlainDate.ofYearMonthDayClip 2026 5 14
    let known := made.addMonthsClip 239
    let late : Facts := ⟨made, known, known, true⟩
    let edge := day (made.addYearsClip 20)
    timely true late .stillUnaware edge = some true ∧
    timely true late .stillUnaware (edge + 1) = some false := by decide

def demoOutput : IO Unit := do
  let n := Notice.omitted (may.addMonthsClip 10)
  IO.println "直接行政起诉（未告知，满 10 个月知悉期限）"
  IO.println s!"    满 11 个月是否及时？{repr (timely true ordinary n (day (may.addMonthsClip 11)))}"
  IO.println s!"    满 13 个月是否及时？{repr (timely true ordinary n (day (may.addMonthsClip 13)))}"

end CnLaw.Semantics.DirectAdminFiling
