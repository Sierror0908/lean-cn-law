import Std

/-!
《个人养老金实施办法》（人社部发〔2022〕70号）第25、36、37条。
https://jdjc.mof.gov.cn/fgzd/202211/t20221109_3850485.htm
限定同一参加人的一次购买与赎回。是否另有适用规定需外部核定。
-/
namespace CnLaw.Semantics.PersonalPensionRedemption

inductive Channel where
  | bankSettlement | nonBankPayment | cash | other
  deriving DecidableEq

/-- 资金账户应支持的明列缴费渠道。“等”所涵盖的其他渠道留待核实。 -/
def listedChannel : Channel → Option Bool
  | .other => none
  | _ => some true

inductive Account where
  | pensionFunds | ordinaryCard | other
  deriving DecidableEq

inductive Result where
  | matches | mismatch | consultSpecialRule | review
  deriving DecidableEq

/-- 发起指购买扣款，返回指赎回入账。金额为实际赎回所得（分），不与本金比较。 -/
def route (special : Option Bool) (debit credit : Option Account)
    (fen : Option Nat) : Result :=
  match special with
  | none => .review
  | some true => .consultSpecialRule
  | some false =>
    match debit, credit, fen with
    | some a, some b, some (_ + 1) =>
      if a = .pensionFunds ∧ b = .pensionFunds then .matches else .mismatch
    | _, _, _ => .review

/-- 仅核发行、销售机构支持转换的两项前提。任一已知不满足即可排除。 -/
def conversionConditions (regulatory contractual : Option Bool) : Option Bool :=
  match regulatory, contractual with
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

theorem listed_iff (c : Channel) :
    listedChannel c = some true ↔
      c = .bankSettlement ∨ c = .nonBankPayment ∨ c = .cash := by
  cases c <;> decide

theorem unlisted_open : listedChannel .other = none := rfl

theorem special_iff (s a b n) :
    route s a b n = .consultSpecialRule ↔ s = some true := by
  cases s with
  | none => simp [route]
  | some s =>
    cases s <;> simp [route]
    split
    · split <;> simp
    · simp

theorem review_iff (s a b n) :
    route s a b n = .review ↔ s = none ∨
      (s = some false ∧ (a = none ∨ b = none ∨ n = none ∨ n = some 0)) := by
  cases s with
  | none => simp [route]
  | some s =>
    cases s <;> simp [route]
    cases a <;> cases b <;> cases n <;> simp
    rename_i k
    cases k <;> simp
    split <;> simp

theorem positive_route (a b : Account) (n : Nat) (h : 0 < n) :
    route (some false) (some a) (some b) (some n) =
      if a = .pensionFunds ∧ b = .pensionFunds then .matches else .mismatch := by
  cases n with
  | zero => contradiction
  | succ => rfl

theorem ordinary_return (a : Account) (n : Nat) (h : 0 < n) :
    route (some false) (some a) (some .ordinaryCard) (some n) = .mismatch := by
  simp [positive_route a _ n h]

theorem ordinary_debit (b : Account) (n : Nat) (h : 0 < n) :
    route (some false) (some .ordinaryCard) (some b) (some n) = .mismatch := by
  simp [positive_route _ b n h]

theorem conversion_iff (r c) :
    (conversionConditions r c = some true ↔ r = some true ∧ c = some true) ∧
    (conversionConditions r c = some false ↔ r = some false ∨ c = some false) ∧
    (conversionConditions r c = none ↔
      r ≠ some false ∧ c ≠ some false ∧ (r = none ∨ c = none)) := by
  cases r <;> cases c <;> repeat' first | decide | cases ‹Bool›

theorem redemption_5200 :
    listedChannel .bankSettlement = some true ∧
    route (some false) (some .pensionFunds) (some .pensionFunds) (some 520000) = .matches ∧
    route (some false) (some .pensionFunds) (some .ordinaryCard) (some 520000) = .mismatch := by
  decide

end CnLaw.Semantics.PersonalPensionRedemption
