import CnLaw.Generated.Social.LaborDispatchInterimRules

/-!
《劳务派遣暂行规定》（人社部令第 22 号，2014 年 3 月 1 日起施行）
第十条第二款。只核验被派遣劳动者申请职业病诊断、鉴定时的分工。
适用范围（含时际、第 2、26、27 条）、所需材料归属及履行事实须先查明。
第 25 条的岗位、比例豁免不免除本款义务。
-/

namespace CnLaw.Semantics.DispatchDiagnosis

theorem paragraph_in_force :
    ("2", Status.inForce) ∈ Generated.LaborDispatchInterimRules.sec_10.subs := by decide

inductive Application where
  | none | diagnosis | appraisal | both
  deriving DecidableEq

/-- 前三类为明列资料，additional 保留“等资料”的开放范围。 -/
inductive HostItem where
  | occupationalHistory | exposureHistory | workplaceTest | additional (id : Nat)
  deriving DecidableEq, Repr

inductive Provision where
  | missing | inaccurate | truthful
  deriving DecidableEq

/-- 两份清单分别列出本次所需的资料、其他材料。按各自义务人的履行事实查表。 -/
structure Facts where
  handled : Bool
  hostRequired : List HostItem
  hostProvided : HostItem → Provision
  agencyRequired : List Nat
  agencyProvided : Nat → Bool

structure Report where
  hostHandlingPending : Bool
  hostMissing : List HostItem
  hostInaccurate : List HostItem
  agencyMissing : List Nat
  deriving DecidableEq, Repr

/-- 未触发本款时不出具报告。即使无需材料，仍单独核验用工单位办理义务。 -/
def assess (covered : Bool) (app : Application) (f : Facts) : Option Report :=
  if covered && app != .none then
    some {
      hostHandlingPending := !f.handled
      hostMissing := f.hostRequired.filter fun i => f.hostProvided i == .missing
      hostInaccurate := f.hostRequired.filter fun i => f.hostProvided i == .inaccurate
      agencyMissing := f.agencyRequired.filter fun i => !f.agencyProvided i }
  else none

variable {c : Bool} {a : Application} {f : Facts} {r : Report}

theorem inactive_iff (c a f) :
    assess c a f = none ↔ c = false ∨ a = .none := by
  cases c <;> cases a <;> simp [assess]

theorem active_iff (c a f) :
    (assess c a f).isSome = true ↔ c = true ∧ a ≠ .none := by
  cases c <;> cases a <;> simp [assess]

theorem handling_iff (h : assess c a f = some r) :
    r.hostHandlingPending = true ↔ f.handled = false := by
  unfold assess at h
  split at h <;> cases h <;> simp

theorem host_missing_iff (h : assess c a f = some r) (i : HostItem) :
    i ∈ r.hostMissing ↔ i ∈ f.hostRequired ∧ f.hostProvided i = .missing := by
  unfold assess at h
  split at h <;> cases h <;> simp

theorem host_inaccurate_iff (h : assess c a f = some r) (i : HostItem) :
    i ∈ r.hostInaccurate ↔ i ∈ f.hostRequired ∧ f.hostProvided i = .inaccurate := by
  unfold assess at h
  split at h <;> cases h <;> simp

theorem agency_missing_iff (h : assess c a f = some r) (i : Nat) :
    i ∈ r.agencyMissing ↔ i ∈ f.agencyRequired ∧ f.agencyProvided i = false := by
  unfold assess at h
  split at h <;> cases h <;> simp

theorem no_materials (a : Application) (ha : a ≠ .none) (f : Facts) :
    assess true a { f with hostRequired := [], agencyRequired := [] } =
      some ⟨!f.handled, [], [], []⟩ := by
  simp [assess, ha]

/-- 已办理，派遣单位交齐其他材料，用工单位只如实提交两份历史资料。 -/
def fourItems : Facts where
  handled := true
  hostRequired := [.occupationalHistory, .exposureHistory, .workplaceTest]
  hostProvided
    | .occupationalHistory | .exposureHistory => .truthful
    | _ => .missing
  agencyRequired := [1]
  agencyProvided := fun i => i == 1

theorem workplace_test_only (a : Application) (ha : a ≠ .none) :
    assess true a fourItems = some ⟨false, [.workplaceTest], [], []⟩ := by
  cases a <;> first | contradiction | rfl

end CnLaw.Semantics.DispatchDiagnosis
