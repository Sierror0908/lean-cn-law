import CnLaw.Kernel.Norm

/-!
最高人民法院关于适用《中华人民共和国涉外民事关系法律适用法》若干问题的解释（二）
法释〔2023〕12号，2024-01-01 施行，第 1、2、9、10 条。
https://www.court.gov.cn/zixun/xiangqing/419042.html
限人民法院审理涉外民商事案件、已确定应适用外国法的查明阶段。
-/
namespace CnLaw.Semantics.ForeignLawAscertainment

/-- 第 1 条。法院始终负责查明。未选法时法院可请求协助。 -/
def responsibilities (chosen : Bool) : NKind × NKind :=
  (.duty, if chosen then .duty else .permission)

inductive Route where
  | parties | judicialAssistance | consularViaSPC | cooperation | committeeExpert
  | serviceOrExpert | otherAppropriate
  deriving DecidableEq, Repr

inductive Result where
  | unavailable | unclear | insufficient | clearAndSufficient
  deriving DecidableEq, Repr

/-- 第 2 条第 2 款，针对一次法院查明。按七项分类比较，不细分项内渠道。 -/
def mustSupplement (result : Result) : Bool :=
  result != .clearAndSufficient

def meetsFollowUp (used : Route) (result : Result) (next : Option Route) : Bool :=
  !mustSupplement result || next.any (· != used)

theorem followUp_iff (used : Route) (r : Result) (next : Option Route) :
    meetsFollowUp used r next = true ↔
      r = .clearAndSufficient ∨ ∃ other, next = some other ∧ other ≠ used := by
  cases next <;> simp [meetsFollowUp, mustSupplement]

theorem retry_same_fails (used : Route) (r : Result) (h : r ≠ .clearAndSufficient) :
    meetsFollowUp used r none = false ∧ meetsFollowUp used r (some used) = false := by
  simp [meetsFollowUp, mustSupplement, h]

/-- 第 9 条第 1 款。申请适当延长并具体说明无法按期提供的原因。 -/
def mayExtend (requested specificReasons : Bool) : Bool := requested && specificReasons

theorem mayExtend_iff (requested specificReasons : Bool) :
    mayExtend requested specificReasons = true ↔ requested = true ∧ specificReasons = true := by
  simp [mayExtend]

/-- 法院按手续所需时间等确定的最后有效时点。只计已准许的延长量。 -/
structure Term where
  last : Nat
  grantedExtra : Nat

inductive Provision where
  | suppliedInTime | missingExcused | missingUnexcused | unresolved
  deriving DecidableEq, Repr

/-- 第 9 条第 2 款的裁量依据。false 仅表示本款依据未成立。 -/
def mayFind (chosen : Bool) (term : Option Term) (now : Nat) (p : Provision) : Bool :=
  chosen && term.any (fun t => decide (t.last + t.grantedExtra < now)) &&
    p == .missingUnexcused

theorem mayFind_iff (chosen : Bool) (term : Option Term) (now : Nat) (p : Provision) :
    mayFind chosen term now p = true ↔
      chosen = true ∧ (∃ t, term = some t ∧ t.last + t.grantedExtra < now) ∧
        p = .missingUnexcused := by
  cases term <;> simp [mayFind, and_assoc]

theorem extension_window (last extra now : Nat) (past : last < now) (within : now ≤ last + extra) :
    mayFind true (some ⟨last, 0⟩) now .missingUnexcused = true ∧
    ∀ p, mayFind true (some ⟨last, extra⟩) now p = false := by
  simp [mayFind, past, Nat.not_lt.mpr within]

/-- 区分仅凭未协助与援引选法后的提供义务。 -/
inductive Ground where
  | nonAssistanceAlone
  | provisionDefault (term : Option Term) (now : Nat) (p : Provision)

/-- none 表示所引条款未给出许可，不对其他理由作否定判断。 -/
def assess (chosen : Bool) : Ground → Option NKind
  | .nonAssistanceAlone => some .prohibition
  | .provisionDefault term now p =>
    if mayFind chosen term now p then some .permission else none

theorem no_choice_no_permission (g : Ground) : assess false g ≠ some .permission := by
  cases g <;> simp [assess, mayFind]

theorem permission_iff (chosen : Bool) (g : Ground) :
    assess chosen g = some .permission ↔
      chosen = true ∧ ∃ t now, g = .provisionDefault (some t) now .missingUnexcused ∧
        t.last + t.grantedExtra < now := by
  cases g with
  | nonAssistanceAlone => simp [assess]
  | provisionDefault term now p =>
    cases term <;> simp [assess, mayFind, and_assoc, and_left_comm, and_comm]

/-- 即使按最不利的无正当理由逾期计，也不能将协助转为选法提供义务。 -/
theorem party_request_only (term : Option Term) (now : Nat) (p : Provision) :
    responsibilities false = (.duty, .permission) ∧
    assess false .nonAssistanceAlone = some .prohibition ∧
    meetsFollowUp .parties .unavailable none = false ∧
    meetsFollowUp .parties .unavailable (some .parties) = false ∧
    assess false (.provisionDefault term now p) = none := by
  simp [responsibilities, assess, meetsFollowUp, mustSupplement, mayFind]

theorem choice_contrast (t : Term) (now : Nat) (past : t.last + t.grantedExtra < now) :
    responsibilities true = (.duty, .duty) ∧
    mayFind true (some t) now .missingUnexcused = true ∧
    mayFind false (some t) now .missingUnexcused = false ∧
    mayFind true (some t) now .missingExcused = false := by
  simp [responsibilities, mayFind, past]

/-- 第 10 条，根据法院实际结论检查裁判文书记载，不能由裁量许可推出结论。 -/
inductive Decision where
  | applied | unascertainable

structure Record where
  process : Bool
  content : Bool
  reasons : Bool

def recorded (d : Decision) (r : Record) : Bool :=
  match d with
  | .applied => r.process && r.content
  | .unascertainable => r.reasons

theorem record_requirements (r : Record) :
    (recorded .applied r = true ↔ r.process = true ∧ r.content = true) ∧
    (recorded .unascertainable r = true ↔ r.reasons = true) := by
  simp [recorded]

def demoOutput : IO Unit := do
  let defaultGround := Ground.provisionDefault (some ⟨10, 0⟩) 11 .missingUnexcused
  unless assess false .nonAssistanceAlone == some .prohibition &&
      !meetsFollowUp .parties .unavailable none &&
      meetsFollowUp .parties .unavailable (some .judicialAssistance) &&
      assess true defaultGround == some .permission do
    throw (IO.userError "外国法查明责任算例未通过")
  IO.println "    - 未选法且双方均未协助提供，法院须另循途径补查。双方选法且无正当理由逾期未提供，法院可认定不能查明。"

end CnLaw.Semantics.ForeignLawAscertainment
