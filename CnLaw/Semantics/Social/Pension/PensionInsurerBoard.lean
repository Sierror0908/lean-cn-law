import Std

/-!
《养老保险公司监督管理暂行办法》（金规〔2023〕13号，2023-11-25 印发施行）
第十五条第一、二款。仅计算比例下限，控股身份、独立资格和例外适用由外部查明。
https://app.www.gov.cn/govdata/gov/202312/16/510314/article.html
-/
namespace CnLaw.Semantics.PensionInsurerBoard

/-- 出资或持股份额，分子与分母须使用相同单位。 -/
structure Share where
  amount : Nat
  total : Nat
  positive : 0 < total
  bounded : amount ≤ total

/-- 仅当控股股东属于以下两类保险主体时，才记录养老保险公司是否适用第二款例外。 -/
inductive ControllerKind where
  | ordinary
  | insuranceGroup (useException : Bool)
  | insurer (useException : Bool)

def exempt : ControllerKind → Bool
  | .ordinary => false
  | .insuranceGroup use | .insurer use => use

structure Controller where
  kind : ControllerKind
  capital : Share
  stock : Share

def triggers (c : Controller) : Bool :=
  !exempt c.kind && decide (c.capital.total < 2 * c.capital.amount ∨
    c.stock.total < 2 * c.stock.amount)

/-- 全部已认定的控股股东，空表表示确认无控股股东。 -/
def minimumSeats (n : Nat) (cs : List Controller) : Option Nat :=
  if n = 0 then none
  else if cs.any triggers then some ((n + 1) / 2) else some ((n + 2) / 3)

theorem invalid_iff (n : Nat) (cs : List Controller) :
    minimumSeats n cs = none ↔ n = 0 := by
  unfold minimumSeats
  split <;> simp_all
  split <;> simp

theorem heightened_iff (cs : List Controller) :
    cs.any triggers = true ↔ ∃ c ∈ cs, exempt c.kind = false ∧
      (2 * c.capital.amount > c.capital.total ∨ 2 * c.stock.amount > c.stock.total) := by
  simp [List.any_eq_true, triggers, gt_iff_lt]

theorem ordinary_iff (a b : Share) :
    triggers ⟨.ordinary, a, b⟩ = true ↔ 2 * a.amount > a.total ∨ 2 * b.amount > b.total := by
  simp [triggers, exempt, gt_iff_lt]

theorem half_boundary (c : Controller)
    (hc : 2 * c.capital.amount ≤ c.capital.total)
    (hs : 2 * c.stock.amount ≤ c.stock.total) : triggers c = false := by
  simp [triggers, Nat.not_lt.mpr hc, Nat.not_lt.mpr hs]

theorem exception_preserves_rest (n : Nat) (cs : List Controller) (a b : Share) :
    minimumSeats n (⟨.insuranceGroup true, a, b⟩ :: cs) = minimumSeats n cs ∧
    minimumSeats n (⟨.insurer true, a, b⟩ :: cs) = minimumSeats n cs := by
  simp [minimumSeats, List.any_cons, triggers, exempt]

theorem no_controller (n : Nat) (hn : 0 < n) :
    minimumSeats n [] = some ((n + 2) / 3) := by
  simp [minimumSeats, Nat.ne_of_gt hn]

/-- 对任意候选席位数，达到下限等价于满足第一款和一切适用的第二款要求。 -/
theorem threshold_iff (n k : Nat) (cs : List Controller) (hn : 0 < n) :
    (∃ m, minimumSeats n cs = some m ∧ m ≤ k) ↔
      n ≤ 3 * k ∧ (cs.any triggers = true → n ≤ 2 * k) := by
  by_cases h : cs.any triggers = true <;>
    simp [minimumSeats, Nat.ne_of_gt hn, h] <;> omega

theorem feasible (n : Nat) (cs : List Controller) (hn : 0 < n) :
    ∃ m, minimumSeats n cs = some m ∧ 0 < m ∧ m ≤ n := by
  simp only [minimumSeats, ite_eq_right (Nat.ne_of_gt hn)]
  split <;> simp <;> omega

/-- 从一般档切换到加严档，恰在三人或至少五人时严格增加。 -/
theorem increase_iff (n : Nat) (before after : List Controller)
    (lo : before.any triggers = false) (hi : after.any triggers = true) :
    (∃ a b, minimumSeats n before = some a ∧ minimumSeats n after = some b ∧ a < b) ↔
      n = 3 ∨ 5 ≤ n := by
  by_cases h : n = 0 <;> simp [minimumSeats, h, lo, hi] <;> omega

private def half : Share := ⟨50, 100, by decide, by decide⟩
private def over : Share := ⟨51, 100, by decide, by decide⟩

theorem nine_directors :
    minimumSeats 9 [⟨.ordinary, half, half⟩] = some 3 ∧
    minimumSeats 9 [⟨.ordinary, over, over⟩] = some 5 ∧
    minimumSeats 9 [⟨.ordinary, over, half⟩] = some 5 ∧
    minimumSeats 9 [⟨.ordinary, half, over⟩] = some 5 ∧
    minimumSeats 9 [⟨.insuranceGroup true, over, over⟩] = some 3 ∧
    minimumSeats 9 [⟨.insurer true, over, over⟩] = some 3 ∧
    minimumSeats 9 [⟨.insurer false, over, over⟩] = some 5 := by decide

end CnLaw.Semantics.PensionInsurerBoard
