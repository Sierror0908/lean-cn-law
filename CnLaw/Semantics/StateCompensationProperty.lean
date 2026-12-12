import CnLaw.Kernel.Organization

/-!
# 国家赔偿法第三十六条第二至第五项（2012 年修正，#1071）

https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_c51fa794e71343f2b1ff9f42502df99a.html
每次处理一件财产的一条救济路径。侵权致损、措施与损害的因果关系及
应返还前提由外部认定。赔偿金数额与其他项目（如第七项利息）另行处理。
-/

namespace CnLaw.Semantics.StateCompensationProperty

open CnLaw.Organization

inductive Measure where
  | sealing | seizure | freezing
  deriving DecidableEq, Repr

inductive Harm where
  | damaged (restorable : FactStatus)
  | lost
  deriving DecidableEq, Repr

inductive Situation where
  /-- 第二项。none 表示未造成损坏或灭失。 -/
  | restricted (measure : Measure) (caused : Option Harm)
  | dueBack (harm : Harm)
  | auction (fen : Nat)
  | sale (fen : Nat) (manifestlyLow : FactStatus)
  deriving DecidableEq, Repr

inductive Relief where
  | releaseOnly
  | restore
  | assessByDamage
  | assessLoss
  | payProceeds (fen : Nat)
  | assessLowSale
  | checkRestorability
  | checkPriceFinding
  | checkProceeds
  deriving DecidableEq, Repr

def forHarm : Harm → Relief
  | .damaged .established => .restore
  | .damaged .negated => .assessByDamage
  | .damaged .undetermined => .checkRestorability
  | .lost => .assessLoss

/-- 价款按分。零值退回复核是输入保护，不是法定门槛。 -/
def proceeds (fen : Nat) : Relief :=
  if fen = 0 then .checkProceeds else .payProceeds fen

/-- 左侧记录应解除的措施。右侧记录同一财产的救济或待查事项。 -/
def route : Situation → Option Measure × Relief
  | .restricted m none => (some m, .releaseOnly)
  | .restricted m (some h) => (some m, forHarm h)
  | .dueBack h => (none, forHarm h)
  | .auction n | .sale n .negated => (none, proceeds n)
  | .sale _ .established => (none, .assessLowSale)
  | .sale _ .undetermined => (none, .checkPriceFinding)

/-- 仅适用于已经认定侵犯财产权造成损害的情形。 -/
def decideRelief (infringementCausedDamage : FactStatus) (s : Situation) :=
  if infringementCausedDamage = .established then some (route s) else none

theorem excluded_iff (f : FactStatus) (s : Situation) :
    decideRelief f s = none ↔ f ≠ .established := by
  simp [decideRelief]

theorem result_iff (f : FactStatus) (s : Situation) (r : Option Measure × Relief) :
    decideRelief f s = some r ↔ f = .established ∧ route s = r := by
  cases f <;> simp [decideRelief]

theorem release_iff (s : Situation) (m : Measure) :
    (route s).1 = some m ↔ ∃ h, s = .restricted m h := by
  cases s with
  | restricted _ h => cases h <;> simp [route]
  | sale _ low => cases low <;> simp [route]
  | _ => simp [route]

theorem release_only (m : Measure) :
    route (.restricted m none) = (some m, .releaseOnly) := rfl

/-- 第二项转引第三、四项，不因解除措施而消除损害救济。 -/
theorem release_and_remedy (m : Measure) (h : Harm) :
    route (.restricted m (some h)) = (some m, (route (.dueBack h)).2) := rfl

theorem restore_iff (h : Harm) :
    forHarm h = .restore ↔ h = .damaged .established := by
  cases h with
  | damaged f => cases f <;> simp [forHarm]
  | lost => simp [forHarm]

theorem damage_outcomes (f : FactStatus) :
    (forHarm (.damaged f) = .assessByDamage ↔ f = .negated) ∧
    (forHarm (.damaged f) = .checkRestorability ↔ f = .undetermined) := by
  cases f <;> simp [forHarm]

theorem loss_iff (h : Harm) :
    forHarm h = .assessLoss ↔ h = .lost := by
  cases h with
  | damaged f => cases f <;> simp [forHarm]
  | lost => simp [forHarm]

theorem proceeds_iff (s : Situation) (n : Nat) :
    (route s).2 = .payProceeds n ↔
      0 < n ∧ (s = .auction n ∨ s = .sale n .negated) := by
  cases s with
  | restricted _ h =>
    cases h with
    | none => simp [route]
    | some h => cases h with
      | damaged f => cases f <;> simp [route, forHarm]
      | lost => simp [route, forHarm]
  | dueBack h => cases h with
    | damaged f => cases f <;> simp [route, forHarm]
    | lost => simp [route, forHarm]
  | auction k => by_cases hk : k = 0 <;> simp [route, proceeds, hk] <;> omega
  | sale k f => cases f <;> by_cases hk : k = 0 <;> simp [route, proceeds, hk] <;> omega

theorem sale_findings (n : Nat) (f : FactStatus) :
    ((route (.sale n f)).2 = .assessLowSale ↔ f = .established) ∧
    ((route (.sale n f)).2 = .checkPriceFinding ↔ f = .undetermined) := by
  cases f <;> by_cases hn : n = 0 <;> simp [route, proceeds, hn]

theorem ordinary_prices (n : Nat) :
    route (.auction n) = route (.sale n .negated) ∧
    ((route (.auction n)).2 = .checkProceeds ↔ n = 0) ∧
    route (.auction (n + 1)) = (none, .payProceeds (n + 1)) := by
  by_cases hn : n = 0 <;> simp [route, proceeds, hn]

example : decideRelief .established (.dueBack (.damaged .established)) =
    some (none, .restore) := rfl

example : decideRelief .established (.sale 6000000 .negated) =
    some (none, .payProceeds 6000000) := by decide

example : decideRelief .established (.sale 6000000 .established) =
    some (none, .assessLowSale) := rfl

end CnLaw.Semantics.StateCompensationProperty
