import Std

/-! 人社部令第49号《社会保险基金监督举报工作管理办法》（2023-05-01施行）
第21条第1款第（三）项、第23条第2款、第27、28条。详见 docs/legal-mapping.md。
输入为已核定的工作日数。仅跟踪原已受理事项，不判定另案受理或行政处罚期限。 -/

namespace CnLaw.Semantics.FundReportClock

/-- 第27条第一款。各构造表示已查明该项的完整法律事实。 -/
inductive ClosureGround where
  | decision | recommendationOrTransfer | noViolationFound | otherLawful
  deriving DecidableEq

inductive File where
  | pending (counted : Nat)
  | closed
  deriving DecidableEq

def close (used : Nat) (ground : Option ClosureGround) (departmentApproved : Bool) : File :=
  if ground.isSome && departmentApproved then .closed else .pending used

theorem close_iff (n : Nat) (g : Option ClosureGround) (a : Bool) :
    close n g a = .closed ↔ g ≠ none ∧ a = true := by
  cases g <;> cases a <;> simp [close]

theorem remains_pending_iff (n : Nat) (g : Option ClosureGround) (a : Bool) :
    close n g a = .pending n ↔ g = none ∨ a = false := by
  cases g <;> cases a <;> simp [close]

inductive RepeatResult where
  | original (counted : Nat)
  | restartAtMerger
  | refuse
  | separateReview
  deriving DecidableEq

/-- 仅限同一事项再次举报。对已办结事项，合并标志无效。 -/
def repeatReport (file : File) (newEffectiveLead mergerDecided : Bool) : RepeatResult :=
  match file with
  | .pending n => if newEffectiveLead && mergerDecided then .restartAtMerger else .original n
  | .closed => if newEffectiveLead then .separateReview else .refuse

theorem restart_iff (file : File) (lead merge : Bool) :
    repeatReport file lead merge = .restartAtMerger ↔
      (∃ n, file = .pending n) ∧ lead = true ∧ merge = true := by
  cases file <;> cases lead <;> cases merge <;> simp [repeatReport]

theorem original_iff (n : Nat) (lead merge : Bool) :
    repeatReport (.pending n) lead merge = .original n ↔ lead = false ∨ merge = false := by
  cases lead <;> cases merge <;> simp [repeatReport]

theorem refuse_iff (file : File) (lead merge : Bool) :
    repeatReport file lead merge = .refuse ↔ file = .closed ∧ lead = false := by
  cases file <;> cases lead <;> cases merge <;> simp [repeatReport]

theorem closed_new_lead (merge : Bool) :
    repeatReport .closed true merge = .separateReview := rfl

/-- 第28条第一款各项，含各自的必要性或无法继续办理要件。 -/
inductive Ground where
  | interpretationRequired | missingPersonBlocks | unknownSuccessorBlocks
  | forceMajeureBlocks | superiorDecisionRequired | otherLawful

/-- 已结束的区间。仅有事由、仅获批准或未实际中止都不能扣除该段。 -/
structure Interval where
  days : Nat
  ground : Option Ground := none
  departmentApproved : Bool := false
  suspended : Bool := false

def charge (i : Interval) : Nat :=
  if i.ground.isSome && i.departmentApproved && i.suspended then 0 else i.days

theorem charge_lt_iff (i : Interval) :
    charge i < i.days ↔ 0 < i.days ∧ i.ground ≠ none ∧
      i.departmentApproved = true ∧ i.suspended = true := by
  obtain ⟨d,g,a,s⟩ := i
  cases g <;> cases a <;> cases s <;> simp [charge]

theorem full_charge (i : Interval)
    (h : i.ground = none ∨ i.departmentApproved = false ∨ i.suspended = false) :
    charge i = i.days := by
  rcases h with h | h | h <;> simp [charge, h]

/-- 从受理或最后一次有效重算起，顺次累计至查询时点。 -/
def elapsed (used : Nat) (xs : List Interval) : Nat :=
  xs.foldl (fun n i => n + charge i) used

theorem resume (used days : Nat) (g : Ground) (before after : List Interval) :
    elapsed used (before ++ ⟨days, some g, true, true⟩ :: after) =
      elapsed used before + elapsed 0 after := by
  have add (xs : List Interval) (a b : Nat) :
      elapsed (a + b) xs = a + elapsed b xs := by
    induction xs generalizing b with
    | nil => rfl
    | cons i xs ih =>
      exact (congrArg (fun n => elapsed n xs) (Nat.add_assoc a b (charge i))).trans
        (ih (b + charge i))
  simpa [elapsed, List.foldl_append, charge] using add after (elapsed used before) 0

/-- 本轮实际延长的总工作日数。0 表示未延期。 -/
structure Extension where
  days : Nat := 0
  complex : Bool := false
  headApproved : Bool := false

def limit (e : Extension) : Option Nat :=
  if e.days = 0 ∨ (e.complex ∧ e.headApproved ∧ e.days ≤ 30) then some (60 + e.days)
  else none

theorem invalid_extension_iff (e : Extension) :
    limit e = none ↔ 0 < e.days ∧ (e.complex = false ∨ e.headApproved = false ∨ 30 < e.days) := by
  simp [limit]
  grind

theorem limit_bounds (e : Extension) (d : Nat) (h : limit e = some d) :
    d = 60 + e.days ∧ 60 ≤ d ∧ d ≤ 90 := by
  unfold limit at h
  split at h <;> grind

theorem extension_edges (c a : Bool) :
    limit ⟨0,c,a⟩ = some 60 ∧ (limit ⟨30,c,a⟩ = some 90 ↔ c = true ∧ a = true) ∧
    limit ⟨31,c,a⟩ = none := by
  cases c <;> cases a <;> decide

/-- 有符号余额，负数表示超期。仅对仍在办理的原事项调用。 -/
def balance (used : Nat) (lead merge : Bool) (xs : List Interval) (e : Extension) : Option Int :=
  let start := match repeatReport (.pending used) lead merge with
    | .restartAtMerger => 0
    | _ => used
  (limit e).map fun d => (d : Int) - elapsed start xs

theorem balance_invalid_iff (n : Nat) (l m : Bool) (xs : List Interval) (e : Extension) :
    balance n l m xs e = none ↔ limit e = none := by
  cases h : limit e <;> simp [balance, h]

theorem balance_after_repeat (n d : Nat) (l m : Bool) (xs : List Interval) (e : Extension)
    (h : limit e = some d) :
    balance n l m xs e = some ((d : Int) - elapsed (if l && m then 0 else n) xs) := by
  cases l <;> cases m <;> simp [balance, repeatReport, h]

theorem merged_resume (n days d : Nat) (g : Ground) (before after : List Interval)
    (e : Extension) (h : limit e = some d) :
    balance n true true (before ++ ⟨days, some g, true, true⟩ :: after) e =
      some ((d : Int) - elapsed 0 before - elapsed 0 after) := by
  rw [balance_after_repeat _ _ _ _ _ _ h]
  simp [resume, Int.sub_sub]

theorem due_and_late (n d : Nat) (xs : List Interval) (e : Extension)
    (h : limit e = some d) (r : Int) (hr : balance n true true xs e = some r) :
    (r = 0 ↔ elapsed 0 xs = d) ∧ (r < 0 ↔ d < elapsed 0 xs) := by
  rw [balance_after_repeat _ _ _ _ _ _ h] at hr
  simp at hr
  omega

def exampleBalance (prior : Nat) : Option Int :=
  balance prior true true [{days := 45}, ⟨10, some .forceMajeureBlocks, true, true⟩] {}

theorem fifteen_left (prior : Nat) : exampleBalance prior = some 15 := by
  rfl

end CnLaw.Semantics.FundReportClock
