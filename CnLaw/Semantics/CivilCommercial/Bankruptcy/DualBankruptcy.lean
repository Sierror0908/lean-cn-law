import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic

/-!
# 破产法规定（三）第五条：同一债权在债务人、保证人两案全额申报
法释〔2019〕3号，自 2019-03-28 施行，法释〔2020〕18号第十三项未改第五条。
https://www.court.gov.cn/zixun/xiangqing/148662.html

每次仅处理一项已核实的债权（分）。输入是已具备支付条件的拟分配额，
不含第四条待提存款。按时间逐笔取允许的最大值，不决定两案间的优先权。
-/

namespace CnLaw.Semantics.DualBankruptcy

open Bankruptcy

structure Filing where
  claim : Nat
  debtorInProceedings : Bool
  suretyInProceedings : Bool
  debtorFiled : Option Nat
  suretyFiled : Option Nat

inductive Estate where
  | debtor | surety
  deriving DecidableEq

structure Entry where
  payer : Estate
  fen : Nat
  deriving DecidableEq

/-- 只扣减尚可受偿的额度。履行顺序和付款来源均保留，包括实际为零的项。 -/
def receipts : Nat → List Entry → List Entry
  | _, [] => []
  | room, e :: es =>
    let paid := min room e.fen
    { e with fen := paid } :: receipts (room - paid) es

def total (es : List Entry) : Nat := sumFen (es.map Entry.fen)

/-- 仅复用瀑布算法的算术性质，此处额度是债权余额。 -/
theorem amounts (room : Nat) (es : List Entry) :
    (receipts room es).map Entry.fen = waterfall room (es.map Entry.fen) := by
  induction es generalizing room with
  | nil => rfl
  | cons e es ih => simp [receipts, waterfall, ih]

theorem sources (room : Nat) (es : List Entry) :
    (receipts room es).map Entry.payer = es.map Entry.payer := by
  induction es generalizing room with
  | nil => rfl
  | cons e es ih => simp [receipts, ih]

theorem exact_total (claim : Nat) (es : List Entry) :
    total (receipts claim es) = min claim (total es) := by
  unfold total
  rw [amounts, waterfall_conserved]

theorem capped (claim : Nat) (es : List Entry) :
    total (receipts claim es) ≤ claim := by
  rw [exact_total]
  exact Nat.min_le_left _ _

/-- 任意历史之后的下一笔，含额度耗尽、恰好用尽和超额拟分配。 -/
theorem next_receipt (claim : Nat) (es : List Entry) (e : Entry) :
    receipts claim (es ++ [e]) = receipts claim es ++
      [{ e with fen := min (claim - total (receipts claim es)) e.fen }] := by
  induction es generalizing claim with
  | nil => simp [receipts, total, sumFen]
  | cons a es ih =>
    simp only [List.cons_append, receipts, ih, total, List.map_cons, sumFen, Nat.sub_sub]

theorem permutation_total (claim : Nat) {xs ys : List Entry} (h : xs.Perm ys) :
    total (receipts claim xs) = total (receipts claim ys) := by
  rw [exact_total, exact_total]
  suffices total xs = total ys by rw [this]
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [total, List.map_cons, sumFen] at *; omega
  | swap => simp only [total, List.map_cons, sumFen]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

structure Ledger where
  filed : Estate → Nat
  actual : List Entry

/-- 只对保证人实际履责后的求偿权作答。 -/
def Ledger.recourse (l : Ledger) : Option Bool :=
  if l.actual.any (fun e => e.payer == .surety && e.fen > 0) then some false else none

def inScope (f : Filing) : Bool :=
  f.claim > 0 && f.debtorInProceedings && f.suretyInProceedings &&
  f.debtorFiled == some f.claim && f.suretyFiled == some f.claim

def settle (f : Filing) (es : List Entry) : Option Ledger :=
  if inScope f then some ⟨fun _ => f.claim, receipts f.claim es⟩ else none

theorem excluded_iff (f : Filing) (es : List Entry) :
    settle f es = none ↔ f.claim = 0 ∨ f.debtorInProceedings = false ∨
      f.suretyInProceedings = false ∨ f.debtorFiled ≠ some f.claim ∨
      f.suretyFiled ≠ some f.claim := by
  simp [settle, inScope]
  grind

theorem full_filings (f : Filing) (es : List Entry) (l : Ledger)
    (h : settle f es = some l) :
    (∀ side, l.filed side = f.claim) ∧ l.actual = receipts f.claim es := by
  unfold settle at h
  split at h
  · cases h
    exact ⟨fun _ => rfl, rfl⟩
  · contradiction

theorem no_recourse_iff (l : Ledger) :
    l.recourse = some false ↔ ∃ e ∈ l.actual, e.payer = .surety ∧ 0 < e.fen := by
  simp [Ledger.recourse, List.any_eq_true, Nat.pos_iff_ne_zero]

theorem pending_iff (l : Ledger) :
    l.recourse = none ↔ ∀ e ∈ l.actual, e.payer = .surety → e.fen = 0 := by
  simp [Ledger.recourse, List.any_eq_true]

theorem example_both_orders :
    let f : Filing := ⟨100, true, true, some 100, some 100⟩
    let d : Entry := ⟨.debtor, 60⟩
    let s : Entry := ⟨.surety, 50⟩
    (settle f [d]).map (fun l => l.filed .surety) = some 100 ∧
    (settle f [d, s]).map Ledger.actual = some [d, ⟨.surety, 40⟩] ∧
    (settle f [s, d]).map Ledger.actual = some [s, ⟨.debtor, 50⟩] ∧
    (settle f [d, s]).bind Ledger.recourse = some false := by decide

end CnLaw.Semantics.DualBankruptcy
