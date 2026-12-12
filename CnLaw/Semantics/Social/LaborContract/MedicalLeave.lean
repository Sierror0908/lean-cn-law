import Lean

/-!
《企业职工患病或非因工负伤医疗期规定》（劳部发〔1994〕479 号）第 3、4 条。
只核验一般规则下的单个已核定窗口。起止日期、计入病休的时段与精确月数由事实层核定；
本模块不把自然月换成固定天数，不推定跨窗口续算、特殊医疗期延长或解除劳动合同的条件。
-/

namespace CnLaw.Semantics.MedicalLeave

inductive Band where
  | three | six | nine | twelve | eighteen | twentyFour
  deriving DecidableEq, Repr

def Band.quotaMonths : Band → Nat
  | .three => 3
  | .six => 6
  | .nine => 9
  | .twelve => 12
  | .eighteen => 18
  | .twentyFour => 24

def Band.windowMonths : Band → Nat
  | .three => 6
  | .six => 12
  | .nine => 15
  | .twelve => 18
  | .eighteen => 24
  | .twentyFour => 30

/-- 经核定的两类工龄，以精确年数输入，不以整数年向下取整。 -/
structure Service where
  actualYears : Rat
  employerYears : Rat
  deriving Repr

/-- 相邻档次共用的“以上/以下”相等点没有内置取舍，适用档次未核定时不猜测。 -/
def art3Band (s : Service) : Option Band :=
  if s.employerYears < 0 ∨ s.actualYears < s.employerYears then none
  else if s.actualYears < 10 then
    if s.employerYears < 5 then some .three
    else if 5 < s.employerYears then some .six else none
  else if 10 < s.actualYears then
    if s.employerYears < 5 then some .six
    else if 5 < s.employerYears ∧ s.employerYears < 10 then some .nine
    else if 10 < s.employerYears ∧ s.employerYears < 15 then some .twelve
    else if 15 < s.employerYears ∧ s.employerYears < 20 then some .eighteen
    else if 20 < s.employerYears then some .twentyFour else none
  else none

/-- 已核定的窗口。日序号用左闭右开区间编码，法律上的截止日计入与否由事实层先核定。 -/
structure Window where
  months : Nat
  firstDay : Nat
  endExclusive : Nat
  /-- 每月的记账单位数，仅对已核定病休月数作精确缩放，不用来换算日期。 -/
  unitsPerMonth : Nat
  deriving Repr

inductive Activity where
  | sickRest (creditedUnits : Nat)
  | atWork
  deriving Repr

def Activity.credit : Activity → Nat
  | .sickRest units => units
  | .atWork => 0

def Activity.valid : Activity → Prop
  | .sickRest units => 0 < units
  | .atWork => True

instance (a : Activity) : Decidable a.valid := by
  cases a <;> unfold Activity.valid <;> infer_instance

/-- 病休资格与可计时长已核定，或实际返岗时段已确认的一段记录。跨界病休先按窗口裁切。 -/
structure Span where
  firstDay : Nat
  endExclusive : Nat
  activity : Activity
  deriving Repr

/-- 只接受有序、不重叠、非空且在窗口内的记录。允许有无计入病休的间隔。 -/
def validLedger (cursor limit : Nat) : List Span → Bool
  | [] => true
  | s :: rest =>
    decide (cursor ≤ s.firstDay ∧ s.firstDay < s.endExclusive ∧ s.endExclusive ≤ limit ∧
      s.activity.valid) && validLedger s.endExclusive limit rest

def usedUnits : List Span → Nat
  | [] => 0
  | s :: rest => s.activity.credit + usedUnits rest

def thresholdReached (quota units : Nat) : Bool := decide (quota ≤ units)

structure Assessment where
  band : Band
  unitsPerMonth : Nat
  creditedUnits : Nat
  exhausted : Bool
  deriving DecidableEq, Repr

/-- 仅限已确认适用国家一般档次。窗口和记录为 none 时表示未核定，some [] 表示已核定零病休。 -/
def assess (generalRuleApplies : Option Bool) (service : Option Service)
    (window : Option Window) (ledger : Option (List Span)) : Option Assessment := do
  if generalRuleApplies != some true then none else
    let band ← service >>= art3Band
    let w ← window
    let spans ← ledger
    if w.months = band.windowMonths ∧ w.firstDay < w.endExclusive ∧ 0 < w.unitsPerMonth then
      if validLedger w.firstDay w.endExclusive spans then
        let used := usedUnits spans
        some ⟨band, w.unitsPerMonth, used, thresholdReached (band.quotaMonths * w.unitsPerMonth) used⟩
      else none
    else none

theorem quota_lt_window (band : Band) : band.quotaMonths < band.windowMonths := by
  cases band <;> decide

theorem all_quota_window_pairs :
    ([.three, .six, .nine, .twelve, .eighteen, .twentyFour] : List Band).map
      (fun b => (b.quotaMonths, b.windowMonths)) = [(3, 6), (6, 12), (9, 15), (12, 18), (18, 24), (24, 30)] :=
  rfl

theorem art3_rejects_bad_service (s : Service)
    (h : s.employerYears < 0 ∨ s.actualYears < s.employerYears) : art3Band s = none := by
  simp [art3Band, h]

theorem art3_under_ten (s : Service)
    (hvalid : ¬ (s.employerYears < 0 ∨ s.actualYears < s.employerYears))
    (hactual : s.actualYears < 10) :
    art3Band s =
      (if s.employerYears < 5 then some .three
       else if 5 < s.employerYears then some .six else none) := by
  simp [art3Band, hvalid, hactual]

theorem art3_over_ten (s : Service)
    (hvalid : ¬ (s.employerYears < 0 ∨ s.actualYears < s.employerYears))
    (hactual : 10 < s.actualYears) :
    art3Band s =
      (if s.employerYears < 5 then some .six
       else if 5 < s.employerYears ∧ s.employerYears < 10 then some .nine
       else if 10 < s.employerYears ∧ s.employerYears < 15 then some .twelve
       else if 15 < s.employerYears ∧ s.employerYears < 20 then some .eighteen
       else if 20 < s.employerYears then some .twentyFour else none) := by
  have hn := (Rat.not_lt).2 (Rat.le_of_lt hactual)
  simp [art3Band, hvalid, hactual, hn]

theorem art3_exact_total_ten (employer : Rat) : art3Band ⟨10, employer⟩ = none := by
  have hn : ¬ (10 : Rat) < 10 := Rat.lt_irrefl
  by_cases h : employer < 0 ∨ (10 : Rat) < employer <;>
    simp [art3Band, h, hn]

theorem art3_exact_employer_five (actual : Rat) : art3Band ⟨actual, 5⟩ = none := by
  have hn : ¬ (5 : Rat) < 5 := Rat.lt_irrefl
  have h10 : ¬ (10 : Rat) < 5 := by decide
  have h15 : ¬ (15 : Rat) < 5 := by decide
  have h20 : ¬ (20 : Rat) < 5 := by decide
  simp [art3Band, hn, h10, h15, h20]

theorem art3_other_employer_endpoints (actual : Rat) :
    art3Band ⟨actual, 10⟩ = none ∧ art3Band ⟨actual, 15⟩ = none ∧
      art3Band ⟨actual, 20⟩ = none := by
  have h510 : ¬ (10 : Rat) < 5 := by decide
  have h1510 : ¬ (15 : Rat) < 10 := by decide
  have h2010 : ¬ (20 : Rat) < 10 := by decide
  have h515 : ¬ (15 : Rat) < 5 := by decide
  have h2015 : ¬ (20 : Rat) < 15 := by decide
  have h520 : ¬ (20 : Rat) < 5 := by decide
  have self10 : ¬ (10 : Rat) < 10 := Rat.lt_irrefl
  have self15 : ¬ (15 : Rat) < 15 := Rat.lt_irrefl
  have self20 : ¬ (20 : Rat) < 20 := Rat.lt_irrefl
  simp [art3Band, h510, h1510, h2010, h515, h2015, h520,
    self10, self15, self20, Rat.not_lt]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro _ hs ha
    exact False.elim ((Rat.not_lt.2 (Rat.le_trans (by decide) hs)) ha)

theorem used_append (left right : List Span) :
    usedUnits (left ++ right) = usedUnits left + usedUnits right := by
  induction left with
  | nil => simp [usedUnits]
  | cons s rest ih => simp [usedUnits, ih, Nat.add_assoc]

theorem return_to_work_keeps_credit (before after : List Span) (first stop : Nat) :
    usedUnits (before ++ ⟨first, stop, .atWork⟩ :: after) =
      usedUnits before + usedUnits after := by
  simp [used_append, usedUnits, Activity.credit]

theorem ledger_rejects_outside_or_overlap (cursor limit : Nat) (s : Span) (rest : List Span)
    (h : s.firstDay < cursor ∨ limit < s.endExclusive) :
    validLedger cursor limit (s :: rest) = false := by
  have hn : ¬ (cursor ≤ s.firstDay ∧ s.firstDay < s.endExclusive ∧ s.endExclusive ≤ limit ∧
      s.activity.valid) := by
    intro hv
    rcases h with h | h <;> omega
  simp [validLedger, hn]

theorem ledger_rejects_empty_span (cursor limit : Nat) (s : Span) (rest : List Span)
    (h : s.endExclusive ≤ s.firstDay) :
    validLedger cursor limit (s :: rest) = false := by
  have hn : ¬ s.firstDay < s.endExclusive := by omega
  simp [validLedger, hn]

theorem ledger_rejects_zero_sick_credit (cursor limit first stop : Nat) (rest : List Span) :
    validLedger cursor limit (⟨first, stop, .sickRest 0⟩ :: rest) = false := by
  simp [validLedger, Activity.valid]

theorem ledger_accepts_last_span_at_end (first stop units : Nat) (h : first < stop)
    (positive : 0 < units) :
    validLedger first stop [⟨first, stop, .sickRest units⟩] = true := by
  simp [validLedger, Activity.valid, h, positive]

theorem threshold_reached_iff (quota units : Nat) :
    thresholdReached quota units = true ↔ quota ≤ units := by simp [thresholdReached]

theorem threshold_exact_and_one_unit_short (quota : Nat) (pos : 0 < quota) :
    thresholdReached quota quota = true ∧ thresholdReached quota (quota - 1) = false := by
  simp only [thresholdReached, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem assess_unconfirmed_scope (scope : Option Bool) (s : Option Service)
    (w : Option Window) (spans : Option (List Span)) (h : scope ≠ some true) :
    assess scope s w spans = none := by simp [assess, h]

theorem assess_missing_service (w : Option Window) (spans : Option (List Span)) :
    assess (some true) none w spans = none := rfl

theorem assess_missing_window (s : Option Service) (spans : Option (List Span)) :
    assess (some true) s none spans = none := by
  cases s with
  | none => rfl
  | some service => cases h : art3Band service <;> simp [assess, h]

theorem assess_missing_ledger (s : Option Service) (w : Option Window) :
    assess (some true) s w none = none := by
  cases s with
  | none => rfl
  | some service => cases w <;> cases h : art3Band service <;> simp [assess, h]

theorem assess_result (s : Service) (w : Window) (spans : List Span) (band : Band)
    (hb : art3Band s = some band)
    (hw : w.months = band.windowMonths ∧ w.firstDay < w.endExclusive ∧ 0 < w.unitsPerMonth)
    (hl : validLedger w.firstDay w.endExclusive spans = true) :
    assess (some true) (some s) (some w) (some spans) =
      some ⟨band, w.unitsPerMonth, usedUnits spans,
        thresholdReached (band.quotaMonths * w.unitsPerMonth) (usedUnits spans)⟩ := by
  simp [assess, hb, hw, hl]

theorem assess_return_to_work_keeps_balance (s : Service) (w : Window) (band : Band)
    (before after : List Span) (first stop : Nat)
    (hb : art3Band s = some band)
    (hw : w.months = band.windowMonths ∧ w.firstDay < w.endExclusive ∧ 0 < w.unitsPerMonth)
    (hl : validLedger w.firstDay w.endExclusive (before ++ after) = true)
    (hwork : validLedger w.firstDay w.endExclusive
      (before ++ ⟨first, stop, .atWork⟩ :: after) = true) :
    assess (some true) (some s) (some w) (some (before ++ ⟨first, stop, .atWork⟩ :: after)) =
      assess (some true) (some s) (some w) (some (before ++ after)) := by
  rw [assess_result _ _ _ _ hb hw hwork, assess_result _ _ _ _ hb hw hl]
  rw [return_to_work_keeps_credit, used_append]

theorem assess_invalid_window_or_ledger (s : Service) (w : Window) (spans : List Span) (band : Band)
    (hb : art3Band s = some band)
    (h : ¬ (w.months = band.windowMonths ∧ w.firstDay < w.endExclusive ∧ 0 < w.unitsPerMonth ∧
      validLedger w.firstDay w.endExclusive spans = true)) :
    assess (some true) (some s) (some w) (some spans) = none := by
  by_cases hw : w.months = band.windowMonths ∧ w.firstDay < w.endExclusive ∧ 0 < w.unitsPerMonth
  · have hl : validLedger w.firstDay w.endExclusive spans = false := by
      cases he : validLedger w.firstDay w.endExclusive spans
      · rfl
      · exact False.elim (h ⟨hw.1, hw.2.1, hw.2.2, he⟩)
    simp [assess, hb, hw, hl]
  · simp [assess, hb, hw]

theorem assess_confirmed_no_credit (s : Service) (w : Window) (band : Band)
    (hb : art3Band s = some band)
    (hw : w.months = band.windowMonths ∧ w.firstDay < w.endExclusive ∧ 0 < w.unitsPerMonth) :
    assess (some true) (some s) (some w) (some []) = some ⟨band, w.unitsPerMonth, 0, false⟩ := by
  have hp : 0 < band.quotaMonths := by cases band <;> decide
  have hm := Nat.mul_pos hp hw.2.2
  rw [assess_result s w [] band hb hw rfl]
  simp [usedUnits, thresholdReached, Nat.ne_of_gt hm]

/-- 日序仅展示先后和窗口内位置。病休 1、2 个月均为外部核定值。 -/
def exampleService : Service := ⟨8, 2⟩
def exampleWindow : Window := ⟨6, 0, 184, 1⟩
def exampleSpans : List Span :=
  [⟨0, 31, .sickRest 1⟩, ⟨31, 61, .atWork⟩, ⟨61, 122, .sickRest 2⟩]

theorem example_eight_and_two : Band.three.quotaMonths = 3 ∧ Band.three.windowMonths = 6 ∧
    assess (some true) (some exampleService) (some exampleWindow) (some (exampleSpans.take 1)) =
      some ⟨.three, 1, 1, false⟩ ∧
    assess (some true) (some exampleService) (some exampleWindow) (some exampleSpans) =
      some ⟨.three, 1, 3, true⟩ := by decide

end CnLaw.Semantics.MedicalLeave
