import Lean

/-!
# 退回后无工作期间的按月报酬

《劳务派遣暂行规定》（人社部令第 22 号，2014 年 3 月 1 日起施行）
第 12 条第 2 款，参照《劳动合同法》第 58 条第 2 款。
只核对整月金额。退回合法性、合同解除、地域标准与补发归属须另行查明。
-/

namespace CnLaw.Semantics.DispatchMonthlyPay

/-- 同一劳动者按月排列，每月一行。各条件须经确认才填 true。
金额为当月适用标准与派遣单位归属该月的实付额（分），任一未核定则缺省。 -/
structure Month where
  rulesApply : Bool
  afterReturn : Bool
  contractThroughout : Bool
  noWorkThroughout : Bool
  amounts : Option (Nat × Nat)

/-- 仅限已核实的整月，退回本身不决定劳动合同是否存续。 -/
def eligible (m : Month) : Bool :=
  m.rulesApply && m.afterReturn && m.contractThroughout && m.noWorkThroughout

/-- 无法核算用 none，足额用 some 0。零实付与未知实付不同。 -/
def gap (m : Month) : Option Nat :=
  match m.amounts with
  | none => none
  | some (minimum, paid) =>
    if eligible m && minimum > 0 then some (minimum - paid) else none

/-- 空表不作结论。保留每个月的位置，包括无法核算的月份。 -/
def checkMonths (ms : List Month) : Option (List (Option Nat)) :=
  if ms.isEmpty then none else some (ms.map gap)

theorem gap_none_iff (m : Month) :
    gap m = none ↔ m.rulesApply = false ∨ m.afterReturn = false ∨
      m.contractThroughout = false ∨ m.noWorkThroughout = false ∨
      m.amounts = none ∨ ∃ p, m.amounts = some (0, p) := by
  cases h : m.amounts with
  | none => simp [gap, h]
  | some pair =>
    rcases pair with ⟨n, p⟩
    cases n <;> simp [gap, h, eligible] <;> grind

/-- 输入条件均已核实的整月。 -/
def confirmed (minimum paid : Nat) : Month :=
  ⟨true, true, true, true, some (minimum, paid)⟩

theorem gap_exact (n p : Nat) (h : 0 < n) :
    gap (confirmed n p) = some (n - p) := by
  simp [gap, confirmed, eligible, h]

theorem meets_floor_iff (n p : Nat) (h : 0 < n) :
    gap (confirmed n p) = some 0 ↔ n ≤ p := by
  rw [gap_exact n p h, Option.some.injEq, Nat.sub_eq_zero_iff_le]

theorem unpaid (n : Nat) (h : 0 < n) :
    gap (confirmed n 0) = some n := gap_exact n 0 h

theorem one_fen_boundary (p : Nat) :
    gap (confirmed (p + 1) p) = some 1 ∧
    gap (confirmed (p + 1) (p + 1)) = some 0 ∧
    gap (confirmed (p + 1) (p + 2)) = some 0 := by
  simp [gap_exact]

theorem empty_iff (ms : List Month) : checkMonths ms = none ↔ ms = [] := by
  cases ms <;> simp [checkMonths]

theorem month_in_context (before after : List Month) (m : Month) :
    checkMonths (before ++ m :: after) =
      some (before.map gap ++ gap m :: after.map gap) := by
  simp [checkMonths]

/-- 即使次月多付恰好等于首月短付，且两月标准不同，首月差额也原样保留。 -/
theorem equal_totals_still_short (p deficit next : Nat) (hd : 0 < deficit) (hn : 0 < next) :
    p + (next + deficit) = (p + deficit) + next ∧
    checkMonths [confirmed (p + deficit) p, confirmed next (next + deficit)] =
      some [some deficit, some 0] := by
  constructor
  · omega
  · simp [checkMonths, gap_exact, hn, show 0 < p + deficit by omega]

theorem acceptance :
    checkMonths [confirmed 250000 240000, confirmed 250000 260000] =
      some [some 10000, some 0] := by decide

end CnLaw.Semantics.DispatchMonthlyPay
