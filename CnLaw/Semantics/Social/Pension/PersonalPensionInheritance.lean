import Std

/-!
《个人养老金实施办法》（人社部发〔2022〕70号）第15、16条。
https://jdjc.mof.gov.cn/fgzd/202211/t20221109_3850485.htm
适用版本及配套规则见 docs/legal-mapping.md。只核验已查明事实下的条文路径。
-/

namespace CnLaw.PersonalPensionInheritance

/-- 同一结算口径下的资金与产品权益（分）。产品赎回所得不再重复计入现金。 -/
structure Assets where
  cash : Nat
  products : Nat
  deriving DecidableEq, Repr

/-- 第15条第一款。仅表示可继承的范围，不分配份额。 -/
def inheritable (deceased : Bool) (assets : Assets) : Option Assets :=
  if deceased then some assets else none

theorem inheritable_iff (d : Bool) (a b : Assets) :
    inheritable d a = some b ↔ d = true ∧ a = b := by
  cases d <;> simp [inheritable]

theorem outside_inheritance_iff (d : Bool) (a : Assets) :
    inheritable d a = none ↔ d = false := by
  cases d <;> simp [inheritable]

/-- 第二款仅取两种已核定的注销情形。其他原因另核。 -/
inductive CardCase where
  | cancelledOnDeath
  | cancelledOnSettlementAbroad
  | other
  deriving DecidableEq

inductive Designator where
  | heir
  | participant
  deriving DecidableEq

/-- 只定位资金的收款账户指定人。核验涵盖主体资格、有效指定及银行合规审查。 -/
def destination (c : CardCase) (verified : Bool) (cash : Nat) : Option Designator :=
  if verified && cash > 0 then
    match c with
    | .cancelledOnDeath => some .heir
    | .cancelledOnSettlementAbroad => some .participant
    | .other => none
  else none

theorem heir_iff (c : CardCase) (v : Bool) (n : Nat) :
    destination c v n = some .heir ↔
      c = .cancelledOnDeath ∧ v = true ∧ 0 < n := by
  cases c <;> simp [destination, Nat.pos_iff_ne_zero]

theorem participant_iff (c : CardCase) (v : Bool) (n : Nat) :
    destination c v n = some .participant ↔
      c = .cancelledOnSettlementAbroad ∧ v = true ∧ 0 < n := by
  cases c <;> simp [destination, Nat.pos_iff_ne_zero]

theorem no_destination_iff (c : CardCase) (v : Bool) (n : Nat) :
    destination c v n = none ↔ c = .other ∨ v = false ∨ n = 0 := by
  cases c <;> cases v <;> simp [destination]

/-- 已核实的同一业务路径，不能由余额反推。 -/
inductive Route where
  | transfer
  | withdrawal
  deriving DecidableEq

inductive Decision where
  | review
  | pending
  | closeAccount (basis : Route)
  deriving DecidableEq

/-- 第16条。settled 仅含该路径已依法办结的资产，按原类别归集。
clear 表示其余手续已核实且无账面金额以外的待处置权利（包括零估值产品）。 -/
def closure (basis : Option Route) (total settled : Assets) (clear : Bool) : Decision :=
  match basis with
  | none => .review
  | some r =>
    if settled.cash > total.cash ∨ settled.products > total.products ∨
        total.cash + total.products = 0 then .review
    else if settled = total ∧ clear then .closeAccount r
    else .pending

theorem review_iff (b : Option Route) (a s : Assets) (ok : Bool) :
    closure b a s ok = .review ↔ b = none ∨ a.cash < s.cash ∨
      a.products < s.products ∨ a.cash + a.products = 0 := by
  cases b <;> unfold closure <;> grind

theorem closure_iff (b : Option Route) (a s : Assets) (ok : Bool) (r : Route) :
    closure b a s ok = .closeAccount r ↔
      b = some r ∧ 0 < a.cash + a.products ∧ s = a ∧ ok = true := by
  cases b <;> unfold closure <;> grind

theorem pending_iff (r : Route) (a s : Assets) (ok : Bool) :
    closure (some r) a s ok = .pending ↔
      s.cash ≤ a.cash ∧ s.products ≤ a.products ∧ 0 < a.cash + a.products ∧
        (s ≠ a ∨ ok = false) := by
  unfold closure
  grind

theorem cash_only_pending (r : Route) (cash product : Nat) (hp : 0 < product) (ok : Bool) :
    closure (some r) ⟨cash, product⟩ ⟨cash, 0⟩ ok = .pending := by
  rw [pending_iff]
  simp
  omega

theorem last_fen (r : Route) (cash paid : Nat) :
    closure (some r) ⟨cash, paid + 1⟩ ⟨cash, paid⟩ true = .pending ∧
    closure (some r) ⟨cash, paid + 1⟩ ⟨cash, paid + 1⟩ true = .closeAccount r := by
  rw [pending_iff, closure_iff]
  simp
  omega

example :
    inheritable true ⟨2000000, 3000000⟩ = some ⟨2000000, 3000000⟩ ∧
    destination .cancelledOnDeath true 2000000 = some .heir ∧
    closure (some .transfer) ⟨2000000, 3000000⟩ ⟨2000000, 0⟩ true = .pending ∧
    closure (some .transfer) ⟨2000000, 3000000⟩ ⟨2000000, 3000000⟩ true =
      .closeAccount .transfer := by decide

end CnLaw.PersonalPensionInheritance
