import CnLaw.Semantics.CivilCommercial.Contracts.StatutoryOffset
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilTimeLimits

/-!
# 法定抵销的方向与抗辩

《民法典》第 192、193、568 条（2021 年 1 月 1 日施行）及合同编通则解释
第 57、58 条（法释〔2023〕13 号，2023 年 12 月 5 日施行）。
对应语料为 `corpus/civil_code_general.md`、`corpus/civil_code_contracts.md`、
`corpus/civil_code_contract_general_interp.md`。

假定已按解释第 69 条确定适用，双方各有一笔未清偿债权，至多一笔时效届满。
在各自假设的通知到达时点核验。侵权类型、时效状态、届满后同意履行及抗辩是否
依法提出由外部核定。沿用 StatutoryOffset 双方均届期的研究范围，不处理提前履行、
破产抵销、约定抵销、双方时效均届满或已自愿履行后的返还。
-/

namespace CnLaw.Semantics.SetoffDefences

open StatutoryOffset CivilTimeLimits

inductive Party where
  | a | b
  deriving DecidableEq, Repr

/-- 以债权人视角记录其债权的性质。后三类财产侵权按已认定的过错区分。 -/
inductive Claim where
  | ordinary
  | naturalPersonPersonalRights
  | ordinaryNegligenceProperty
  | grosslyNegligentProperty
  | intentionalProperty
  deriving DecidableEq, Repr

/-- 第 57 条限定的赔偿债权。人身权益一项不附加故意或重大过失门槛。 -/
def protectedClaim : Claim → Bool
  | .naturalPersonPersonalRights | .grosslyNegligentProperty | .intentionalProperty => true
  | .ordinary | .ordinaryNegligenceProperty => false

/-- holder 为时效届满债权的权利人，agreed 为其债务人在届满后同意履行。 -/
inductive Expiry where
  | neither
  | one (holder : Party) (agreed : Bool)
  deriving DecidableEq, Repr

structure Pair where
  claimOfA : Claim
  claimOfB : Claim
  expiry : Expiry
  deriving DecidableEq, Repr

/-- 通知人自己所负的赔偿债务，正是相对方享有的赔偿债权。 -/
def tortBar (p : Pair) (sender : Party) : Bool :=
  protectedClaim (match sender with | .a => p.claimOfB | .b => p.claimOfA)

/-- 第 58 条结合第 192、193 条。仅检验相对方就通知人用来抵销的债权提出的抗辩。 -/
def limitationBar (e : Expiry) (sender : Party) (pleaded : Bool) : Bool :=
  match e with
  | .neither => false
  | .one holder agreed =>
      decide (sender = holder) && pleaded && decide (afterExpiry agreed false = .defenseAvailable)

/-- 其余禁抵事由由原接口提供。通过表示未被本模型所列条件阻断，不直接计算消灭金额。 -/
def passes (base : OffsetElements) (conditionalOrTerm : Bool) (p : Pair)
    (sender : Party) (pleaded : Bool) : Bool :=
  statutoryOffsetAvailable base && !conditionalOrTerm &&
    !tortBar p sender && !limitationBar p.expiry sender pleaded

theorem protected_iff (c : Claim) :
    protectedClaim c = true ↔ c = .naturalPersonPersonalRights ∨
      c = .grosslyNegligentProperty ∨ c = .intentionalProperty := by
  cases c <;> decide

theorem limitation_iff (e : Expiry) (s : Party) (pled : Bool) :
    limitationBar e s pled = true ↔ e = .one s false ∧ pled = true := by
  cases e with
  | neither => simp [limitationBar]
  | one holder agreed =>
    cases agreed <;> simp [limitationBar, afterExpiry, show (s = holder) ↔ (holder = s) from eq_comm]

theorem passes_iff (base : OffsetElements) (cond : Bool) (p : Pair) (s : Party) (pled : Bool) :
    passes base cond p s pled = true ↔
      statutoryOffsetAvailable base = true ∧ cond = false ∧ tortBar p s = false ∧
      (p.expiry = .one s false → pled = false) := by
  simp only [passes, Bool.and_eq_true, Bool.not_eq_true', and_assoc]
  rw [Bool.eq_false_iff (b := limitationBar p.expiry s pled)]
  simp [Ne, limitation_iff]

/-- 换作另一方发出通知，届满的债权变为被抵销债权，故时效本身不阻断。 -/
theorem other_party (holder s : Party) (hne : s ≠ holder) (agreed pled : Bool) :
    limitationBar (.one holder agreed) s pled = false := by
  simp [limitationBar, hne]

theorem no_plea (e : Expiry) (s : Party) : limitationBar e s false = false := by
  cases e <;> simp [limitationBar]

theorem post_expiry_agreement (s : Party) (pled : Bool) :
    limitationBar (.one s true) s pled = false := by
  simp [limitationBar, afterExpiry]

/-- 只有甲的债权时效届满且乙未在届满后同意履行。乙提出抗辩时甲不能通过；
乙反向通知能否通过还取决于其所负债务是否落入第 57 条。 -/
theorem reverse_notice (base : OffsetElements) (ok : statutoryOffsetAvailable base = true)
    (a b : Claim) (pled : Bool) :
    let p : Pair := ⟨a, b, .one .a false⟩
    passes base false p .a true = false ∧
    passes base false p .b pled = !protectedClaim a := by
  simp [passes, ok, limitationBar, tortBar, afterExpiry]

theorem protected_debt_blocks (base : OffsetElements) (cond : Bool) (p : Pair)
    (s : Party) (pled : Bool) (h : tortBar p s = true) :
    passes base cond p s pled = false := by
  simp [passes, h]

/-- 没有本专题两类限制时，不改变既有第 568 条要件和通知限制。 -/
theorem preserves_base (base : OffsetElements) (cond : Bool) (p : Pair) (s : Party)
    (pled : Bool) (h : tortBar p s = false) (current : p.expiry = .neither) :
    passes base cond p s pled = (statutoryOffsetAvailable base && !cond) := by
  simp [passes, h, current, limitationBar]

private def exampleBase : OffsetElements := ⟨true, true, 10, 10, 12, false⟩
private def examplePair : Pair := ⟨.ordinary, .ordinary, .one .a false⟩

theorem direction_examples :
    passes exampleBase false examplePair .a true = false ∧
    passes exampleBase false examplePair .a false = true ∧
    passes exampleBase false examplePair .b false = true ∧
    passes exampleBase false { examplePair with claimOfA := .naturalPersonPersonalRights } .b false = false ∧
    passes exampleBase false { examplePair with claimOfA := .ordinaryNegligenceProperty } .b false = true ∧
    passes exampleBase false { examplePair with claimOfA := .grosslyNegligentProperty } .b false = false := by
  decide

def demoOutput : IO Unit := do
  let injury := { examplePair with claimOfA := .naturalPersonPersonalRights }
  let test := passes exampleBase false
  IO.println s!"    - 抵销核验（仅甲债权时效届满）甲通知且乙抗辩 {test examplePair .a true}，乙通知 {test examplePair .b false}，改为乙欠甲侵害自然人人身权益赔偿款后乙通知 {test injury .b false}"

end CnLaw.Semantics.SetoffDefences
