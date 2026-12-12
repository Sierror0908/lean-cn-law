import CnLaw.Kernel.DatedReference
import Init.Omega

/-!
《刑法》第53条、刑诉法解释（法释〔2021〕1号）第523、524条。
限无故欠缴，排除行政罚款折抵及其他竞合。金额为分，日期为已核实的日期键。
见 docs/criminal-fine.md。
-/
namespace CnLaw.Semantics.CriminalFine

open CnLaw.DatedReference (Day)

inductive Request where
  | extension | reduction | exemption
  deriving DecidableEq, Repr

/-- 仅记录收到的申请。法定条件由法院核实，不能由附件有无推断。 -/
structure Application where
  request : Request
  evidenceSubmitted : Bool
  received : Day

structure Duties where
  evidenceOutstanding : Bool
  ruleWithinMonths : Nat
  disposition : Option Request  -- none 表示应驳回
  deriving DecidableEq, Repr

def rulingMonths : Nat := 1

def review (a : Application) (conditionsMet : Bool) : Duties :=
  ⟨!a.evidenceSubmitted, rulingMonths, if conditionsMet then some a.request else none⟩

/-- 外部日历按收件日、期间月数返回合法末日（含依法顺延）。 -/
def timely (lastDay : Day → Nat → Day) (a : Application) (ruled : Day) : Bool :=
  decide (a.received ≤ ruled ∧ ruled ≤ lastDay a.received rulingMonths)

theorem review_duties (a : Application) (met : Bool) :
    ((review a met).evidenceOutstanding = true ↔ a.evidenceSubmitted = false) ∧
    (review a met).ruleWithinMonths = 1 ∧
    ((review a met).disposition = some a.request ↔ met = true) ∧
    ((review a met).disposition = none ↔ met = false) := by
  cases met <;> simp [review, rulingMonths]

theorem timely_iff (calendar : Day → Nat → Day) (a : Application) (d : Day) :
    timely calendar a d = true ↔ a.received ≤ d ∧ d ≤ calendar a.received 1 := by
  exact decide_eq_true_iff

/-- 已生效裁定按期分配后的结果。申请未决与既有减免可并存。 -/
structure Instalment where
  lastDay : Day
  amount : Nat
  paid : Nat
  remitted : Nat
  allocated : paid + remitted ≤ amount

def unpaid (i : Instalment) := i.amount - (i.paid + i.remitted)

def due (today : Day) (i : Instalment) : Nat :=
  if i.lastDay < today then unpaid i else 0

theorem due_positive_iff (today : Day) (i : Instalment) :
    0 < due today i ↔ i.lastDay < today ∧ i.paid + i.remitted < i.amount := by
  unfold due unpaid
  split <;> rename_i h <;> simp [h] <;> omega

theorem expired_accounting (today : Day) (i : Instalment) (h : i.lastDay < today) :
    i.paid + i.remitted + due today i = i.amount := by
  have := i.allocated
  simp only [due, ite_eq_left h, unpaid]
  omega

theorem extension_preserves_debt (today later : Day) (i : Instalment)
    (h : today ≤ later) :
    unpaid { i with lastDay := later } = unpaid i ∧
    due today { i with lastDay := later } = 0 := by
  simp [due, Nat.not_lt.mpr h, unpaid]

/-- 只把已经生效、归属本期的新增减免额入账。 -/
def credit (i : Instalment) (n : Nat) (h : n ≤ unpaid i) : Instalment :=
  { i with
    remitted := i.remitted + n
    allocated := by
      have := i.allocated
      unfold unpaid at h
      omega }

theorem credit_exact (i : Instalment) (n : Nat) (h : n ≤ unpaid i) :
    unpaid (credit i n h) + n = unpaid i ∧
    (unpaid (credit i n h) = 0 ↔ n = unpaid i) := by
  have hn := h
  unfold unpaid at hn
  simp only [unpaid, credit]
  omega

structure Account where
  schedule : List Instalment
  pending : Option Application
  principalCompleted : Bool

def arrears (today : Day) (a : Account) := (a.schedule.map (due today)).sum

theorem no_acceleration (today : Day) (a : Account) (i : Instalment)
    (h : today ≤ i.lastDay) :
    arrears today { a with schedule := i :: a.schedule } = arrears today a := by
  simp [arrears, due, Nat.not_lt.mpr h]

/-- 每次仅输入新发现、扣除必需生活费等后可供本罚金执行的净额。 -/
structure Collection where
  recovered : Nat
  left : Nat
  deriving DecidableEq, Repr

def collect (balance : Nat) : List Nat → Collection
  | [] => ⟨0, balance⟩
  | x :: xs =>
    let taken := min balance x
    let rest := collect (balance - taken) xs
    ⟨taken + rest.recovered, rest.left⟩

theorem collect_exact (balance : Nat) (assets : List Nat) :
    (collect balance assets).recovered = min balance assets.sum ∧
    (collect balance assets).left = balance - assets.sum := by
  induction assets generalizing balance with
  | nil => simp [collect]
  | cons x xs ih =>
    obtain ⟨h, k⟩ := ih (balance - min balance x)
    simp only [collect, List.sum_cons, h, k]
    omega

theorem collect_conservation (balance : Nat) (assets : List Nat) :
    (collect balance assets).recovered ≤ balance ∧
    (collect balance assets).recovered + (collect balance assets).left = balance := by
  obtain ⟨h, k⟩ := collect_exact balance assets
  omega

inductive Action where
  | noArrears
  | compel (amount : Nat)
  | followUp (result : Collection)
  deriving DecidableEq, Repr

/-- 每次只处理同一执行阶段的欠款。强制后按最新已缴额更新账本。
刚逾期尚未强制的期次须另算，同一财产不得重复分配。 -/
def execute (today : Day) (a : Account) (afterCompulsion : Bool) (assets : List Nat) : Action :=
  let b := arrears today a
  if b = 0 then .noArrears
  else if afterCompulsion then .followUp (collect b assets) else .compel b

theorem compel_iff (today : Day) (a : Account) (assets : List Nat) (n : Nat) :
    execute today a false assets = .compel n ↔ arrears today a = n ∧ 0 < n := by
  simp only [execute]
  split <;> simp_all <;> omega

theorem follow_up (today : Day) (a : Account) (assets : List Nat)
    (h : 0 < arrears today a) :
    execute today a true assets =
      .followUp ⟨min (arrears today a) assets.sum, arrears today a - assets.sum⟩ := by
  obtain ⟨h₁, h₂⟩ := collect_exact (arrears today a) assets
  simp [execute, Nat.ne_of_gt h, ← h₁, ← h₂]

theorem no_arrears_iff (today : Day) (a : Account) (stage : Bool) (assets : List Nat) :
    execute today a stage assets = .noArrears ↔ arrears today a = 0 := by
  cases stage <;> simp [execute]

theorem completion_and_application (today : Day) (a : Account) (p : Option Application)
    (stage : Bool) (assets : List Nat) :
    let updated := { a with principalCompleted := true, pending := p }
    arrears today updated = arrears today a ∧
    execute today updated stage assets = execute today a stage assets := by
  exact ⟨rfl, rfl⟩

example :
    let first : Instalment := ⟨20250531, 1500000, 1000000, 100000, by decide⟩
    let second : Instalment := ⟨20250630, 1500000, 0, 0, by decide⟩
    execute 20250630 ⟨[first, second], none, false⟩ true [100000, 500000] =
      .followUp ⟨400000, 0⟩ := by decide

example :
    let i : Instalment := ⟨20250531, 3000000, 1000000, 0, by decide⟩
    let a : Account := ⟨[i], some ⟨.reduction, true, 20250605⟩, true⟩
    execute 20250610 a true [800000] = .followUp ⟨800000, 1200000⟩ := by decide

end CnLaw.Semantics.CriminalFine
