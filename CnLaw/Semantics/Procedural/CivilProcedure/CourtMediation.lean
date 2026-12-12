import CnLawNational.S.Procedural.S003

/-!
民事诉讼法（2023 年修正）第 99–102 条，民诉法解释（2022 年修正）第 149、151 条。
限法院调解、双方当事人。已达成的协议均已核定自愿、合法。日期共用同一基准，
签章日指相应主体全部签名或盖章之日，none 表示尚未完成。输入只含已发生的事件。
-/
namespace CnLaw.Semantics.CourtMediation
open CnLawNational.S.Procedural.S003

theorem sources_live :
    ([⟨s_99, "1", some 0⟩, ⟨s_100, "3", some 2⟩, ⟨s_101, "1", some 0⟩,
      ⟨s_101, "2", some 1⟩, ⟨s_102, "1", some 0⟩] : List Loc).all Loc.inForce = true := by
  decide

/-- 必须两项都完成，才取较晚日期。 -/
def both : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | _, _ => none

theorem both_missing_iff (a b) :
    both a b = none ↔ a = none ∨ b = none := by
  cases a <;> cases b <;> simp [both]

theorem parties_symmetric (a b) : both a b = both b a := by
  cases a <;> cases b <;> simp [both, Nat.max_comm]

/-- 截至日期 d 已完成，未完成不能以第 0 日代替。 -/
def byDay (d : Nat) (date : Option Nat) : Prop := ∃ n, date = some n ∧ n ≤ d

theorem both_by (d a b) : byDay d (both a b) ↔ byDay d a ∧ byDay d b := by
  cases a <;> cases b <;> simp [byDay, both, Nat.max_le]

structure Marks where
  partyA : Option Nat
  partyB : Option Nat
  adjudicators : Option Nat
  clerk : Option Nat

def Marks.completed (m : Marks) : Option Nat :=
  both (both m.partyA m.partyB) (both m.adjudicators m.clerk)

theorem all_four (d m) : byDay d (Marks.completed m) ↔
    byDay d m.partyA ∧ byDay d m.partyB ∧ byDay d m.adjudicators ∧ byDay d m.clerk := by
  simp only [Marks.completed, both_by, and_assoc]

theorem missing_mark (m) : Marks.completed m = none ↔
    m.partyA = none ∨ m.partyB = none ∨ m.adjudicators = none ∨ m.clerk = none := by
  simp only [Marks.completed, both_missing_iff, or_assoc]

/-- 第 101 条第 1 款的四类，可免制并不强制免制。 -/
inductive OmissionGround where
  | divorceReconciled | adoptionMaintained | immediatePerformance | otherEstablished

inductive Record where
  | minutes | annexOnly | neither
  deriving DecidableEq

/-- 解释第 151 条第 2 款，仅指签章生效后依请求另制调解书的后续事件。 -/
inductive LaterService where
  | noRequest | received | refused

inductive Case where
  | noAgreement
  /-- 仅限普通签收路径，在向任何一方送达之前反悔。 -/
  | withdrawnBeforeService
  /-- 调解书已依法制作，输入双方签收日。 -/
  | statement (first second : Option Nat)
  | omitted (ground : OmissionGround) (record : Record) (marks : Marks)
  /-- 法院审查确认、入笔录或附卷发生在所列签章之前。 -/
  | agreed (unanimous confirmed : Bool) (record : Record) (marks : Marks) (later : LaterService)

inductive Result where
  | promptJudgment | checkRoute | pending | effective (day : Nat)
  deriving Repr, DecidableEq

def finish : Option Nat → Result
  | none => .pending
  | some d => .effective d

def assess : Case → Result
  | .noAgreement | .withdrawnBeforeService => .promptJudgment
  | .statement a b => finish (both a b)
  | .omitted _ recd m => if recd = .minutes then finish m.completed else .checkRoute
  | .agreed u c recd m _ =>
    if u && c && recd != .neither then finish m.completed else .checkRoute

theorem must_judge (x) : assess x = .promptJudgment ↔
    x = .noAgreement ∨ x = .withdrawnBeforeService := by
  have h (t) : finish t ≠ .promptJudgment := by cases t <;> simp [finish]
  cases x <;> simp [assess, h] <;> split <;> simp [h]

theorem last_receipt (a b : Nat) (h : a ≤ b) :
    assess (.statement (some a) (some b)) = .effective b := by
  simp [assess, both, finish, Nat.max_eq_right h]

theorem pending_receipt (a b) :
    assess (.statement a b) = .pending ↔ a = none ∨ b = none := by
  cases a <;> cases b <;> simp [assess, both, finish]

theorem omitted_iff (g r m d) :
    assess (.omitted g r m) = .effective d ↔ r = .minutes ∧ m.completed = some d := by
  cases r <;> cases h : m.completed <;> simp [assess, h, finish]

theorem agreed_iff (u c r m later d) :
    assess (.agreed u c r m later) = .effective d ↔
    u = true ∧ c = true ∧ (r = .minutes ∨ r = .annexOnly) ∧ m.completed = some d := by
  cases u <;> cases c <;> cases r <;> cases h : m.completed <;> simp [assess, h, finish]

theorem later_refusal (m r d) (h : assess (.agreed true true r m .noRequest) = .effective d) :
    assess (.agreed true true r m .refused) = .effective d := h

theorem annex_difference (g m d) (h : Marks.completed m = some d) :
    assess (.omitted g .annexOnly m) = .checkRoute ∧
    assess (.agreed true true .annexOnly m .refused) = .effective d := by
  simp [assess, h, finish]

private def signed : Marks := ⟨some 2, some 2, some 2, some 3⟩

theorem example_dates :
    assess (.statement (some 2) (some 5)) = .effective 5 ∧
    assess (.agreed true true .annexOnly signed .refused) = .effective 3 ∧
    assess (.agreed true true .annexOnly { signed with clerk := none } .noRequest) = .pending := by
  decide

private def describe : Result → String
  | .effective d => s!"第 {d} 日生效"
  | .pending => "尚待签收或签章"
  | .checkRoute => "须另核适用路径"
  | .promptJudgment => "应及时判决"

def demoOutput : IO Unit := do
  IO.println "法院调解：普通调解书双方签收日为 2、5，另案约定签章生效并经法院确认附卷"
  IO.println s!"    - 普通签收：{describe (assess (.statement (some 2) (some 5)))}"
  IO.println s!"    - 签章齐备后拒收另制调解书：{describe (assess (.agreed true true .annexOnly signed .refused))}"

end CnLaw.Semantics.CourtMediation
