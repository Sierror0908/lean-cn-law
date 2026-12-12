import CnLaw.Kernel.DatedReference

/-!
《公司法》（2023年修订）第241条，市场监管总局令第105号第2–7、9、20条。
公司本身、同一程序、已核实的事实。日期键、按指定起点截至评估日的完整日历月数、
公告日序和工作日数由外部核定。各阶段可独立复核，后段以合法进入该阶段为前提。
-/
namespace CnLaw.Semantics.CompanyDeregistration
open CnLaw.DatedReference

inductive Ground where
  | licenseRevoked | orderedClosed | revoked
  deriving DecidableEq, Repr

structure Case where
  today : Day
  needsApproval : Bool
  applied : Bool
  monthsSince : Day → Nat

/-- 仅评估本办法下的权限。缺少法定起点时不放行。 -/
private def eligible (c : Case) (origin : Option Day) : Bool :=
  match origin with
  | none => false
  | some d => decide (20251010 ≤ c.today ∧ c.needsApproval = false ∧
      c.applied = false ∧ d ≤ c.today ∧ 36 ≤ c.monthsSince d)

def noticeDays : Nat := 90

theorem notice_meets_floor : 60 ≤ noticeDays := by decide

/-- 已核实主体及渠道的单件异议。补正指材料欠缺或形式不符且机关认为需要补正。 -/
inductive Review where
  | pending | correctionNeeded | upheld (termination : Day) | rejected
  deriving DecidableEq, Repr

inductive Record where
  | noObjection
  | filed (noticeDay : Nat) (review : Review)
  deriving DecidableEq, Repr

inductive Stage where
  | checkFacts | announcing | reviewing | notifyOnce | terminated (day : Day) | prepareDecision
  deriving DecidableEq, Repr

/-- completed 为已经完整经过的公告日数。越界记录留待核查，不能按无异议放行。 -/
def stage (completed : Nat) (r : Record) : Stage :=
  let unopposed := if completed < noticeDays then Stage.announcing else .prepareDecision
  match r with
  | .noObjection => unopposed
  | .filed n result =>
    if n = 0 ∨ noticeDays < n ∨ completed + 1 < n then .checkFacts
    else match result with
      | .pending => .reviewing
      | .correctionNeeded => .notifyOnce
      | .upheld d => .terminated d
      | .rejected => unopposed

/-- 不成立时另须说明理由并书面告知，和决定书义务可并存。 -/
def writtenReasons (k : Nat) (r : Record) : Bool :=
  match r with
  | .filed _ .rejected => stage k r != .checkFacts
  | _ => false

theorem invalid_filing (k n : Nat) (v : Review)
    (h : n = 0 ∨ 90 < n ∨ k + 1 < n) :
    stage k (.filed n v) = .checkFacts ∧ writtenReasons k (.filed n v) = false := by
  cases v <;> simp [writtenReasons, stage, noticeDays, h]

theorem rejection_notice (k n : Nat) (h : 1 ≤ n ∧ n ≤ 90 ∧ n ≤ k + 1) :
    writtenReasons k (.filed n .rejected) = true ∧
    (stage k (.filed n .rejected) = .prepareDecision ↔ 90 ≤ k) := by
  simp [writtenReasons, stage, noticeDays]
  grind

theorem decision_iff (k : Nat) (r : Record) :
    stage k r = .prepareDecision ↔ 90 ≤ k ∧
      (r = .noObjection ∨ ∃ n, r = .filed n .rejected ∧ 1 ≤ n ∧ n ≤ 90) := by
  cases r with
  | noObjection => simp [stage, noticeDays]; grind
  | filed n result =>
    cases result <;> simp [stage, noticeDays] <;> grind

theorem unresolved_blocks (k n : Nat) (h : 1 ≤ n ∧ n ≤ 90 ∧ n ≤ k + 1) :
    stage k (.filed n .pending) = .reviewing ∧
    stage k (.filed n .correctionNeeded) = .notifyOnce := by
  simp [stage, noticeDays, show n ≠ 0 by omega, show ¬90 < n by omega,
    show ¬k + 1 < n by omega]

theorem termination_iff (k d : Nat) (r : Record) :
    stage k r = .terminated d ↔
      ∃ n, r = .filed n (.upheld d) ∧ 1 ≤ n ∧ n ≤ 90 ∧ n ≤ k + 1 := by
  cases r with
  | noObjection => simp [stage]; split <;> simp
  | filed n result =>
    cases result <;> simp [stage, noticeDays, and_assoc] <;> grind

/-- 第5条自收件起算。逾期单独标记，不改变认定结果。 -/
def reviewOnTime (workdaysFromReceipt : Nat) : Bool := decide (workdaysFromReceipt ≤ 7)

/-- 第7条以已核定的制作义务触发点起算，未触发时不评价是否按期。 -/
def decisionOnTime (s : Stage) (workdaysFromTrigger : Nat) : Option Bool :=
  if s = .prepareDecision then some (decide (workdaysFromTrigger ≤ 10)) else none

theorem deadlines (k w : Nat) (r : Record) :
    (reviewOnTime w = false ↔ 8 ≤ w) ∧
    (decisionOnTime (stage k r) w = some true ↔
      90 ≤ k ∧ (r = .noObjection ∨ ∃ n, r = .filed n .rejected ∧ 1 ≤ n ∧ n ≤ 90) ∧
      w ≤ 10) := by
  simp [reviewOnTime, decisionOnTime, decision_iff, and_assoc]
  omega

theorem decision_status (s : Stage) (w : Nat) :
    (decisionOnTime s w = none ↔ s ≠ .prepareDecision) ∧
    (decisionOnTime s w = some false ↔ s = .prepareDecision ∧ 11 ≤ w) := by
  simp [decisionOnTime]
  grind

/-- 第7条特殊送达。列异原因限通过登记住所或经营场所无法联系。
some 表示已选择并实际发出公示系统送达公告，此处不判断其他送达方式。 -/
def deemedServed (listedForUnreachability : Bool) (daysSinceDispatch : Option Nat) : Bool :=
  listedForUnreachability && daysSinceDispatch.any (fun n => decide (30 ≤ n))

theorem service_iff (listed : Bool) (elapsed : Option Nat) :
    deemedServed listed elapsed = true ↔
      listed = true ∧ ∃ n, elapsed = some n ∧ 30 ≤ n := by
  cases elapsed <;> simp [deemedServed]

/-- 外部核定本公司的最新程序历史。initial 仅指确认从未启动。 -/
inductive History where
  | unknown | initial | latest (s : Stage)
  deriving DecidableEq, Repr

def mayStart (c : Case) (event : Option (Ground × Day)) : History → Bool
  | .unknown => false
  | .initial => eligible c (event.map Prod.snd)
  | .latest (.terminated d) => decide (20251010 ≤ d) && eligible c (some d)
  | .latest _ => false

theorem unknown_blocks (c : Case) (event : Option (Ground × Day)) :
    mayStart c event .unknown = false := by rfl

theorem start_iff (c : Case) (event : Option (Ground × Day)) :
    mayStart c event .initial = true ↔ ∃ g d, event = some (g, d) ∧
      20251010 ≤ c.today ∧ c.needsApproval = false ∧ c.applied = false ∧
      d ≤ c.today ∧ 36 ≤ c.monthsSince d := by
  cases event with
  | none => simp [mayStart, eligible]
  | some p => obtain ⟨g, d⟩ := p; simp [mayStart, eligible, and_assoc]

theorem restart_iff (c : Case) (event : Option (Ground × Day)) (s : Stage) :
    mayStart c event (.latest s) = true ↔ ∃ d, s = .terminated d ∧
      20251010 ≤ d ∧ d ≤ c.today ∧ c.needsApproval = false ∧
      c.applied = false ∧ 36 ≤ c.monthsSince d := by
  cases s <;> simp [mayStart, eligible] <;> grind

/-- 即使初次启动条件仍然成立，末日异议成立后只认终止日起的新时钟。 -/
theorem last_day_reset (c : Case) (event : Option (Ground × Day)) (k d : Nat) (expiry : 90 ≤ k)
    (valid : 20251010 ≤ d ∧ d ≤ c.today) (scope : c.needsApproval = false) :
    let s := stage k (.filed 90 (.upheld d))
    s = .terminated d ∧ (∀ w, decisionOnTime s w = none) ∧
      (c.monthsSince d = 35 → mayStart c event (.latest s) = false) ∧
      (36 ≤ c.monthsSince d → (mayStart c event (.latest s) = true ↔ c.applied = false)) := by
  have stop := (termination_iff k d (.filed 90 (.upheld d))).mpr
    ⟨90, rfl, by omega⟩
  simp [stop, decisionOnTime, mayStart, eligible, scope, valid.1, valid.2,
    show 20251010 ≤ c.today from Nat.le_trans valid.1 valid.2]
  grind

/-- 实际强制注销当日的直接效果，责任取任意已核定内容，不推定有责。 -/
structure Company (α β : Type) where
  active : Bool
  formerShareholders : α
  liquidators : β

def deregister (company : Company α β) : Company α β :=
  { company with active := false }

theorem termination_preserves_liability (company : Company α β) :
    (deregister company).active = false ∧
    (deregister company).formerShareholders = company.formerShareholders ∧
    (deregister company).liquidators = company.liquidators := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.CompanyDeregistration
