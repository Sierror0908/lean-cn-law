/-!
# 《中华人民共和国信托法》第十七条（2001-10-01 施行）

对应全国法 CivilCommercial.S016 的 i_28、i_29。一次仅核对一个执行依据与一项标的。
有效存续、财产归属和权利事实由外部查明。时点以同一时间轴的顺序号表示。
-/
namespace CnLaw.Semantics.TrustEnforcement

/-- 该债权人对本标的的优先受偿权。行使须针对这一权利。 -/
structure Priority where
  acquired : Nat
  lawfullyExercised : Bool

/-- 对本笔债权的定性。第三十七条第二款的固有财产负担不归入正常事务债务。 -/
inductive Claim where
  | personal
  | administration (repaymentDemanded : Bool)
  | maladministration
  | tax (borneByThisProperty : Bool)
  | other
  deriving DecidableEq

structure Request where
  trustInForce : Bool
  isTrustProperty : Bool
  established : Nat
  amountFen : Nat
  claim : Claim
  priority : Option Priority := none
  /-- 已核实另有法律规定适用于本次执行。 -/
  otherStatutoryGround : Bool := false

inductive Result where
  | barred
  | excepted
  deriving DecidableEq, Repr

private def exceptionApplies (r : Request) : Bool :=
  r.priority.any (fun p => decide (p.acquired < r.established) && p.lawfullyExercised) ||
  r.claim == .administration true || r.claim == .tax true || r.otherStatutoryGround

/-- 限正金额金钱请求。none 不作判断，excepted 仅排除本条禁止。 -/
def assess (r : Request) : Option Result :=
  if r.trustInForce && r.isTrustProperty && r.amountFen > 0 then
    some (if exceptionApplies r then .excepted else .barred)
  else none

inductive Role where
  | settlor | trustee | beneficiary | outsider
  deriving DecidableEq

/-- 第二款向人民法院提出异议的依据。executed 指本次已实施强制执行。 -/
def objection (r : Request) (executed : Bool) (role : Role) : Option Bool :=
  (assess r).map fun result => executed && result == .barred && role != .outsider

theorem none_iff (r : Request) :
    assess r = none ↔ r.trustInForce = false ∨ r.isTrustProperty = false ∨ r.amountFen = 0 := by
  simp [assess, not_and]
  grind

/-- 任一例外须与同一笔请求关联，第一项的两条件须由同一权利满足。 -/
theorem excepted_iff (r : Request) :
    assess r = some .excepted ↔
      r.trustInForce = true ∧ r.isTrustProperty = true ∧ 0 < r.amountFen ∧
      ((∃ p, r.priority = some p ∧ p.acquired < r.established ∧ p.lawfullyExercised = true) ∨
       r.claim = .administration true ∨ r.claim = .tax true ∨ r.otherStatutoryGround = true) := by
  cases h : r.priority <;> simp [assess, exceptionApplies, h, Option.any, or_assoc] <;> grind

theorem barred_iff (r : Request) :
    assess r = some .barred ↔
      r.trustInForce = true ∧ r.isTrustProperty = true ∧ 0 < r.amountFen ∧
      (∀ p, r.priority = some p → r.established ≤ p.acquired ∨ p.lawfullyExercised = false) ∧
      r.claim ≠ .administration true ∧ r.claim ≠ .tax true ∧ r.otherStatutoryGround = false := by
  cases h : r.priority <;> simp [assess, exceptionApplies, h, Option.any] <;> grind

theorem amount_invariant (r : Request) (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    assess { r with amountFen := m } = assess { r with amountFen := n } := by
  simp [assess, hm, hn, exceptionApplies]

/-- 无其他依据时，权利与设立同时取得也不能满足第一项。 -/
theorem priority_only (t n : Nat) (hn : 0 < n) (p : Priority) :
    assess ⟨true, true, t, n, .personal, some p, false⟩ = some .excepted ↔
      p.acquired < t ∧ p.lawfullyExercised = true := by
  simp [excepted_iff, hn]

theorem ordinary_vs_tax (t n : Nat) (hn : 0 < n) :
    assess ⟨true, true, t, n, .personal, none, false⟩ = some .barred ∧
    assess ⟨true, true, t, n, .tax true, none, false⟩ = some .excepted := by
  simp [barred_iff, excepted_iff, hn]

theorem administration_only (t n : Nat) (hn : 0 < n) (demand : Bool) :
    assess ⟨true, true, t, n, .administration demand, none, false⟩ = some .excepted ↔
      demand = true := by
  simp [excepted_iff, hn]

theorem objection_none_iff (r : Request) (executed : Bool) (role : Role) :
    objection r executed role = none ↔ assess r = none := by
  simp [objection]

theorem objection_iff (r : Request) (executed : Bool) (role : Role) :
    objection r executed role = some true ↔
      assess r = some .barred ∧ executed = true ∧
      (role = .settlor ∨ role = .trustee ∨ role = .beneficiary) := by
  unfold objection
  cases assess r with
  | none => simp
  | some result => cases result <;> cases role <;> simp

theorem personal_objections (t n : Nat) (hn : 0 < n) :
    let r : Request := ⟨true, true, t, n, .personal, none, false⟩
    objection r true .settlor = some true ∧ objection r true .trustee = some true ∧
    objection r true .beneficiary = some true := by
  simp [objection_iff, (ordinary_vs_tax t n hn).1]

example : assess ⟨true, true, 1, 100000000, .personal, none, false⟩ = some .barred ∧
    assess ⟨true, true, 1, 100000000, .tax true, none, false⟩ = some .excepted :=
  ordinary_vs_tax 1 100000000 (by decide)

end CnLaw.Semantics.TrustEnforcement
