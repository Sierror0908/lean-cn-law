import Init

/-!
《基本养老保险基金投资管理办法》（国发〔2015〕48号，第72条，自2015年8月17日印发之日起施行）
https://www.mof.gov.cn/zhengwuxinxi/zhengcefabu/201508/t20150824_1431696.htm

第四十一条　托管机构提取的托管费年费率不高于托管养老基金资产净值的0.05％。
第四十二条　投资管理机构提取的投资管理费年费率不高于投资管理养老基金资产净值的0.5％。
第四十三条　根据养老基金管理情况，国务院有关主管部门适时对托管费、投资管理费率进行调整。

仅检验全年各自净值与适用上限恒定的情形。金额以分计，适用费率须在模型外核实。
-/
namespace CnLaw.Semantics.BasicPensionFees

structure Rate where
  num : Nat
  den : Nat
  positive : 0 < den

structure Rates where
  custody : Rate
  management : Rate

def asIssued : Rates := ⟨⟨1, 2000, by decide⟩, ⟨1, 200, by decide⟩⟩

/-- 满足精确不等式的最大整分金额，不另设计提舍入规则。 -/
def cap (r : Rate) (nav : Nat) : Nat := nav * r.num / r.den

def withinCaps (r : Rates) (custodyNav managedNav custodyFee managementFee : Nat) : Bool :=
  decide (custodyFee ≤ cap r.custody custodyNav) &&
  decide (managementFee ≤ cap r.management managedNav)

theorem cap_iff (r : Rate) (nav fee : Nat) :
    fee ≤ cap r nav ↔ fee * r.den ≤ nav * r.num :=
  Nat.le_div_iff_mul_le r.positive

theorem withinCaps_iff (r : Rates) (c m x y : Nat) :
    withinCaps r c m x y = true ↔
      x * r.custody.den ≤ c * r.custody.num ∧
      y * r.management.den ≤ m * r.management.num := by
  simp [withinCaps, cap_iff]

theorem zero_nav (r : Rate) : cap r 0 = 0 := by simp [cap]

theorem zero_rate (r : Rate) (nav : Nat) (h : r.num = 0) : cap r nav = 0 := by
  simp [cap, h]

theorem at_caps (r : Rates) (c m : Nat) :
    withinCaps r c m (cap r.custody c) (cap r.management m) = true := by
  simp [withinCaps]

/-- 任一项多收至少一分，另一项即使为零也无法抵销。 -/
theorem rejected_iff (r : Rates) (c m x y : Nat) :
    withinCaps r c m x y = false ↔
      cap r.custody c + 1 ≤ x ∨ cap r.management m + 1 ≤ y := by
  simp only [withinCaps, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- 即使合计恰好等于两项整分上限之和，也只有逐项到顶才能通过。 -/
theorem total_at_limit (r : Rates) (c m x y : Nat)
    (h : x + y = cap r.custody c + cap r.management m) :
    withinCaps r c m x y = true ↔ x = cap r.custody c ∧ y = cap r.management m := by
  simp only [withinCaps, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem issued_caps (c m : Nat) :
    cap asIssued.custody c = c / 2000 ∧ cap asIssued.management m = m / 200 := by
  simp [cap, asIssued]

theorem one_yuan_over :
    let nav := 10000000000
    let x := 5000100
    let y := 49999900
    x + y = 55000000 ∧ x = cap asIssued.custody nav + 100 ∧
    y + 100 = cap asIssued.management nav ∧ withinCaps asIssued nav nav x y = false := by
  decide

def demoOutput : IO Unit := do
  let nav := 10000000000
  IO.println s!"基本养老保险基金投资管理办法第41至43条（印发版，全年各1亿元）：托管费50001元、投资管理费499999元，分项均通过？{withinCaps asIssued nav nav 5000100 49999900}"

end CnLaw.Semantics.BasicPensionFees
