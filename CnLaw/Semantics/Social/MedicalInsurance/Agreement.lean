import Init

/-!
《医疗机构医疗保障定点管理暂行办法》（国家医疗保障局令第2号，2021-02-01施行）
第42至45条的处理记录核验。https://www.nhsa.gov.cn/art/2021/1/8/art_37_4243.html
按已核实、去重的实际处理记录计算。申请、应作出的决定均非实际处理。
-/

namespace CnLaw.Semantics.MedicalAgreement

/-- 唯一标识一份协议的一个有效期。 -/
structure Term where
  agreement : Nat
  period : Nat
  deriving DecidableEq

/-- 只记录该次中止期间已认定的整改情形。 -/
inductive Correction
  | noFailure
  | notAsRequired
  | insufficient
  deriving DecidableEq

inductive Target
  | staff
  | department

inductive Settlement
  | suspend
  | endPayment

inductive Action
  | suspended (countsAsImposed : Bool) (correction : Correction)
  | rescinded
  | expired
  | partialPayment (target : Target) (measure : Settlement)

structure Record where
  term : Term
  action : Action

/-- 第43条第（一）项的两条独立路径。 -/
structure History where
  count : Nat
  failed : Bool

def history (t : Term) : List Record → History
  | [] => ⟨0, false⟩
  | r :: rs =>
    let h := history t rs
    match r.action with
    | .suspended counts c =>
      if r.term = t then
        ⟨if counts then h.count + 1 else h.count, h.failed || decide (c ≠ .noFailure)⟩
      else h
    | _ => h

/-- 限第（一）项，成立时应解除并公布名单。 -/
def rescindAndPublish (t : Term) (rs : List Record) : Bool :=
  let h := history t rs
  decide (2 ≤ h.count) || h.failed

theorem empty_history (t : Term) :
    history t [] = ⟨0, false⟩ ∧ rescindAndPublish t [] = false := by
  simp [history, rescindAndPublish]

theorem other_term (t u : Term) (a : Action) (rs : List Record) (hne : u ≠ t) :
    history t (⟨u, a⟩ :: rs) = history t rs := by
  cases a <;> simp [history, hne]

theorem partial_unchanged (t u : Term) (x : Target) (m : Settlement) (rs : List Record) :
    history t (⟨u, .partialPayment x m⟩ :: rs) = history t rs := rfl

theorem duty_iff (t : Term) (rs : List Record) :
    rescindAndPublish t rs = true ↔
      2 ≤ (history t rs).count ∨ (history t rs).failed = true := by
  simp [rescindAndPublish]

theorem next_suspension (t : Term) (rs : List Record) (c : Correction) :
    rescindAndPublish t (⟨t, .suspended true c⟩ :: rs) = true ↔
      1 ≤ (history t rs).count ∨ (history t rs).failed = true ∨ c ≠ .noFailure := by
  rw [duty_iff]
  simp [history]

/-- 不计次的中止仍保留期间的整改认定。 -/
theorem uncounted_suspension (t : Term) (rs : List Record) (c : Correction) :
    (history t (⟨t, .suspended false c⟩ :: rs)).count = (history t rs).count ∧
    (rescindAndPublish t (⟨t, .suspended false c⟩ :: rs) = true ↔
      rescindAndPublish t rs = true ∨ c ≠ .noFailure) := by
  simp [duty_iff, history, or_assoc]

theorem first_suspension (t : Term) (rs : List Record) (c : Correction)
    (fresh : (history t rs).count = 0) (clean : (history t rs).failed = false) :
    rescindAndPublish t (⟨t, .suspended true c⟩ :: rs) = true ↔
      c = .notAsRequired ∨ c = .insufficient := by
  cases c <;> simp [next_suspension, fresh, clean]

theorem second_even_if_corrected (t : Term) (rs : List Record)
    (prior : 1 ≤ (history t rs).count) :
    rescindAndPublish t (⟨t, .suspended true .noFailure⟩ :: rs) = true :=
  (next_suspension t rs _).mpr (.inl prior)

inductive Effect
  | suspend
  | rescind

/-- 第44条第2款。对同一机构在任一其他统筹区的协议，取实际处理当时的效果。 -/
def simultaneous (atLocation cityOrAbove : Bool) (a : Action) : Option Effect :=
  if atLocation && cityOrAbove then
    match a with
    | .suspended _ _ => some .suspend
    | .rescinded => some .rescind
    | _ => none
  else none

theorem sync_suspend_iff (l g : Bool) (a : Action) :
    simultaneous l g a = some .suspend ↔
      l = true ∧ g = true ∧ ∃ b c, a = .suspended b c := by
  cases a <;> cases l <;> cases g <;> simp [simultaneous]

theorem sync_rescind_iff (l g : Bool) (a : Action) :
    simultaneous l g a = some .rescind ↔
      l = true ∧ g = true ∧ a = .rescinded := by
  cases a <;> cases l <;> cases g <;> simp [simultaneous]

theorem no_sync_iff (l g : Bool) (a : Action) :
    simultaneous l g a = none ↔
      l = false ∨ g = false ∨ a = .expired ∨ ∃ x m, a = .partialPayment x m := by
  cases a <;> cases l <;> cases g <;> simp [simultaneous]

/-- 第44条第1款的申请限制。提前量按已核实的完整日历月计。 -/
inductive Request
  | suspend
  | rescind
  | nonrenewal
  deriving DecidableEq

def requestAllowed (publicFacility : Bool) (months : Nat) (r : Request) : Bool :=
  decide (3 ≤ months) && (!publicFacility || decide (r = .nonrenewal))

theorem request_iff (p : Bool) (n : Nat) (r : Request) :
    requestAllowed p n r = true ↔ 3 ≤ n ∧ (p = false ∨ r = .nonrenewal) := by
  simp [requestAllowed]

/-- 第42条第2款申请中止路径的原则性自动终止条件，不据此推导解除。 -/
def presumptiveExpiry (days : Nat) (requestedContinuation : Bool) : Bool :=
  decide (180 < days) && !requestedContinuation

theorem expiry_iff (d : Nat) (r : Bool) :
    presumptiveExpiry d r = true ↔ 181 ≤ d ∧ r = false := by
  simp [presumptiveExpiry, Nat.succ_le_iff]

def demoOutput : IO Unit := do
  let t : Term := ⟨1, 1⟩
  let s : Record := ⟨t, .suspended true .noFailure⟩
  let p : Record := ⟨t, .partialPayment .department .suspend⟩
  IO.println s!"医保定点办法第43条第（一）项，整改到位时应解除并公布名单？一次中止加科室停结算 {rescindAndPublish t [p, s]}，两次中止 {rescindAndPublish t [s, p, s]}"

end CnLaw.Semantics.MedicalAgreement
