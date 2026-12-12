import Init

/-!
民事诉讼法（2023 年修正）第 47–50 条、第 85 条第 2、3 款。
当事人申请回避的程序核验。事由是否成立由法院判断。
全国库索引和民诉法解释（2022 年修正）适用范围见双语 legal-mapping。
-/

namespace CnLaw.Semantics.CivilRecusal

/-- 限有法庭辩论环节的审理，提出时已知事由。 -/
inductive Moment where
  | opening
  | beforeClose (learnedAfterOpening : Bool)
  | closed
  deriving DecidableEq, Repr

/-- 只检查第 48 条第 1 款的说明理由和提出时间。 -/
def meetsFilingRule (reasonsGiven : Bool) (m : Moment) : Bool :=
  reasonsGiven && match m with
    | .opening => true
    | .beforeClose learnedAfterOpening => learnedAfterOpening
    | .closed => false

theorem filing_iff (r : Bool) (m : Moment) :
    meetsFilingRule r m = true ↔ r ∧ (m = .opening ∨ m = .beforeClose true) := by
  cases m <;> simp [meetsFilingRule]

theorem late_discovery (r : Bool) :
    meetsFilingRule r (.beforeClose true) = r ∧
    meetsFilingRule r (.beforeClose false) = false ∧
    meetsFilingRule r .closed = false := by
  simp [meetsFilingRule]

inductive Bench where
  | panel | single
  deriving DecidableEq, Repr

/-- 院长仅处理担任审判长或独任审判员的情形。另两类分别为非院长的审判人员和其他人员。 -/
inductive Target where
  | presidentLeading (bench : Bench)
  | otherAdjudicator
  | support (bench : Bench)
  deriving DecidableEq, Repr

inductive Decider where
  | judicialCommittee | president | presidingJudge | soleJudge
  deriving DecidableEq, Repr

def authority : Target → Decider
  | .presidentLeading _ => .judicialCommittee
  | .otherAdjudicator => .president
  | .support .panel => .presidingJudge
  | .support .single => .soleJudge

theorem authority_split (b : Bench) :
    authority (.presidentLeading b) = .judicialCommittee ∧
    authority .otherAdjudicator = .president ∧
    authority (.support b) = (if b = .panel then .presidingJudge else .soleJudge) := by
  cases b <;> decide

/-- 第 50 条。接到决定时是事件条件，不能用同日代替。次数限同一决定。 -/
structure Challenge where
  dissatisfied : Bool
  atReceipt : Bool
  priorRequests : Nat

def mayReconsider (c : Challenge) : Bool :=
  c.dissatisfied && c.atReceipt && c.priorRequests == 0

theorem reconsider_iff (c : Challenge) :
    mayReconsider c = true ↔ c.dissatisfied ∧ c.atReceipt ∧ c.priorRequests = 0 := by
  simp [mayReconsider, and_assoc]

inductive Stage where
  | beforeDecision (urgentMeasuresNeeded : Bool)
  | afterRejection (challenge : Challenge)

inductive Participation where
  | suspend | urgentException | continueDuringReview | noReviewHere
  deriving DecidableEq, Repr

/-- 第 48 条第 2 款的紧急例外不单独授权。驳回后仅讨论本次申请能否启动复议。 -/
def participation : Stage → Participation
  | .beforeDecision false => .suspend
  | .beforeDecision true => .urgentException
  | .afterRejection c =>
    if mayReconsider c then .continueDuringReview else .noReviewHere

theorem suspend_iff (s : Stage) :
    participation s = .suspend ↔ s = .beforeDecision false := by
  cases s with
  | beforeDecision u => cases u <;> simp [participation]
  | afterRejection c =>
    simp [participation]
    split <;> simp

theorem urgent_only (urgent : Bool) :
    participation (.beforeDecision urgent) = .urgentException ↔ urgent := by
  cases urgent <;> decide

theorem review_continues_iff (c : Challenge) :
    participation (.afterRejection c) = .continueDuringReview ↔
      c.dissatisfied ∧ c.atReceipt ∧ c.priorRequests = 0 := by
  simp [participation, reconsider_iff]

theorem no_repeat (c : Challenge) (h : 0 < c.priorRequests) :
    participation (.afterRejection c) = .noReviewHere := by
  simp [participation, reconsider_iff, Nat.ne_of_gt h]

/-- 各次申请日、作出决定日为同一日历上的序号。末日起连续法定休假日数由外部核定。 -/
inductive Timing where
  | reversed | timely | late
  deriving DecidableEq, Repr

def timing (filed decided holidayRun : Nat) : Timing :=
  if decided < filed then .reversed
  else if decided ≤ filed + 3 + holidayRun then .timely
  else .late

theorem reversed_iff (f d h : Nat) :
    timing f d h = .reversed ↔ d < f := by
  unfold timing
  grind

theorem timely_iff (f d h : Nat) :
    timing f d h = .timely ↔ f ≤ d ∧ d ≤ f + 3 + h := by
  unfold timing
  grind

theorem late_iff (f d h : Nat) :
    timing f d h = .late ↔ f + 3 + h < d := by
  unfold timing
  grind

theorem due_date (f h : Nat) :
    timing f f h = .timely ∧ timing f (f + 3 + h) h = .timely ∧
    timing f (f + 4 + h) h = .late := by
  simp only [timely_iff, late_iff]
  omega

/-- 限初次申请被驳回、接到决定时已依法启动复议。第二段从申请复议日重新计时。
先检查跨段的顺序，两次作出决定的时间分别核验。 -/
def decisions (filed first reviewFiled second h₁ h₂ : Nat) : Option (Timing × Timing) :=
  if first ≤ reviewFiled then some (timing filed first h₁, timing reviewFiled second h₂)
  else none

theorem review_before_rejection (f d r s a b : Nat) :
    decisions f d r s a b = none ↔ r < d := by
  simp [decisions]

theorem both_timely (f d r s a b : Nat) :
    decisions f d r s a b = some (.timely, .timely) ↔
      f ≤ d ∧ d ≤ f + 3 + a ∧ d ≤ r ∧ r ≤ s ∧ s ≤ r + 3 + b := by
  unfold decisions
  split <;> simp [timely_iff] <;> omega

theorem independent_clocks (f r : Nat) (h : f + 4 ≤ r) :
    decisions f (f + 4) r (r + 3) 0 0 = some (.late, .timely) ∧
    decisions f (f + 3) r (r + 4) 0 0 = some (.timely, .late) := by
  simp [decisions, show f + 3 ≤ r by omega, h, late_iff, timely_iff]

def demoOutput : IO Unit := do
  let check := fun n => participation (.afterRejection ⟨true, true, n⟩)
  IO.println s!"民事回避，无紧急措施、驳回后接到决定时首次复议、重复申请：{repr (participation (.beforeDecision false))} / {repr (check 0)} / {repr (check 1)}"
  IO.println s!"初次第 3 日决定，复议第 4 日决定，均无顺延：{repr (decisions 0 3 5 9 0 0)}"

end CnLaw.Semantics.CivilRecusal
