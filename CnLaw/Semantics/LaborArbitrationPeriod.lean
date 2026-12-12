import CnLaw.Kernel.Basic

/-!
# 劳动仲裁审理期限
《劳动争议调解仲裁法》第43条第1款、办案规则第45、46条。
以受理后的一个已核实事件为界，两段均输入已计入的日数，已剔除中止审理和公告送达期间。
延期事实只针对当前期间。仅核验手续齐备的期限，不推定手续瑕疵的法律后果。
-/

namespace CnLaw.Semantics.LaborArbitrationPeriod

/-- 第46条第（一）（三）（四）（五）项。合并处理时以受理反申请之日为界。 -/
inductive Restart where
  | partyJoinderDecided
  | thirdPartyJoinderDecided
  | addedClaimAccepted
  | amendedClaimAccepted
  | jointCounterclaimAccepted
  | transferAccepted
  deriving Repr

/-- 仅提出请求或反申请、反申请另案处理等均沿用本案计时。 -/
inductive Event where
  | continuing
  | restart (reason : Restart)
  deriving Repr

/-- 仅重新起算时可忽略旧期间日数。未核实是否重算时不作推断。 -/
def counted (event : Option Event) (prior subsequent : Option Nat) : Option Nat :=
  match event with
  | some (.restart _) => subsequent
  | some .continuing => do return (← prior) + (← subsequent)
  | none => none

theorem restart_counted (reason : Restart) (prior subsequent : Option Nat) :
    counted (some (.restart reason)) prior subsequent = subsequent := rfl

theorem continuing_counted (a b : Nat) :
    counted (some .continuing) (some a) (some b) = some (a + b) := rfl

theorem counted_none_iff (e : Option Event) (a b : Option Nat) :
    counted e a b = none ↔
      e = none ∨ b = none ∨ (e = some .continuing ∧ a = none) := by
  cases e with
  | none => simp [counted]
  | some event => cases event <;> cases a <;> cases b <;> simp [counted]

/-- 主任或其委托的仲裁院负责人书面批准。 -/
inductive Approval where
  | chair
  | delegatedInstituteHead
  | noncompliant
  deriving DecidableEq, Repr

inductive Term where
  | ordinary
  | extended (complexityRequiresDelay : Option Bool) (writtenApproval : Option Approval)
      (writtenNotice : Option Bool) (extraDays : Option Nat)
  deriving Repr

/-- 未查清是否延期、手续不全或申报的延长日数越界均待核。 -/
def limit : Option Term → Option Nat
  | some .ordinary => some 45
  | some (.extended (some true) (some authority) (some true) (some days)) =>
      if authority ≠ .noncompliant ∧ 0 < days ∧ days ≤ 15 then some (45 + days) else none
  | _ => none

theorem extended_none_iff (c n : Option Bool) (p : Option Approval) (d : Option Nat) :
    limit (some (.extended c p n d)) = none ↔
      c ≠ some true ∨ (p ≠ some .chair ∧ p ≠ some .delegatedInstituteHead) ∨
      n ≠ some true ∨ d = none ∨ d = some 0 ∨ ∃ k, d = some k ∧ 15 < k := by
  cases c <;> cases p <;> cases n <;> cases d <;>
    simp [limit]
  rename_i complex authority notice days
  cases complex <;> cases authority <;> cases notice <;> simp <;> omega

theorem extended_limit (p : Approval) (hp : p ≠ .noncompliant) (d : Nat)
    (lo : 0 < d) (hi : d ≤ 15) :
    limit (some (.extended (some true) (some p) (some true) (some d))) = some (45 + d) := by
  simp [limit, hp, lo, hi]

theorem limit_bounds (t : Option Term) (cap : Nat) (h : limit t = some cap) :
    45 ≤ cap ∧ cap ≤ 60 := by
  unfold limit at h
  split at h
  · simp at h
    omega
  · split at h <;> simp at h
    omega
  · contradiction

theorem maximum_extension (p : Approval) (hp : p ≠ .noncompliant) :
    limit (some (.extended (some true) (some p) (some true) (some 15))) = some 60 :=
  extended_limit p hp 15 (by decide) (by decide)

structure Status where
  remaining : Nat
  overdue : Bool
  deriving DecidableEq, Repr

def assess (e : Option Event) (prior subsequent : Option Nat) (term : Option Term) :
    Option Status := do
  let used ← counted e prior subsequent
  let cap ← limit term
  return ⟨cap - used, decide (cap < used)⟩

theorem assess_none_iff (e : Option Event) (a b : Option Nat) (t : Option Term) :
    assess e a b t = none ↔ counted e a b = none ∨ limit t = none := by
  unfold assess
  cases counted e a b <;> cases limit t <;> simp

theorem unknown_term (e : Option Event) (a b : Option Nat) :
    assess e a b none = none := by simp [assess_none_iff, limit]

theorem fresh_ordinary (r : Restart) (a : Option Nat) :
    assess (some (.restart r)) a (some 0) (some .ordinary) = some ⟨45, false⟩ := rfl

theorem deadline_boundary (e : Option Event) (a b : Option Nat) (t : Option Term)
    (cap : Nat) (h : limit t = some cap) :
    (counted e a b = some cap → assess e a b t = some ⟨0, false⟩) ∧
    (counted e a b = some (cap + 1) → assess e a b t = some ⟨0, true⟩) := by
  constructor <;> intro hc <;> simp [assess, hc, h]

theorem third_party_after_thirty :
    assess (some .continuing) (some 30) (some 0) (some .ordinary) = some ⟨15, false⟩ ∧
    assess (some (.restart .thirdPartyJoinderDecided)) (some 30) (some 0)
      (some .ordinary) = some ⟨45, false⟩ := by decide

end CnLaw.Semantics.LaborArbitrationPeriod
