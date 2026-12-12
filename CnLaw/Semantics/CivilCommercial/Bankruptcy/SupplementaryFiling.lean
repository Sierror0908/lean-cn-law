import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic
import Std.Time.Date.PlainDate

/-! 《中华人民共和国企业破产法》（2007-06-01 施行）第45、48、56条。
仅模拟清算中一笔此前未报的普通债权及补报后的下一次直接分配。
确认结果来自第57、58条程序；提存、追加分配及过渡案件另行处理。 -/
namespace CnLaw.Semantics.SupplementaryFiling
open Std.Time Bankruptcy

inductive Kind where
  | ordinary
  | exemptEmployee
  | other
  deriving DecidableEq, Repr

structure Filing where
  kind : Kind
  filedAlready : Bool
  amountFen : Nat
  notice : PlainDate
  /-- 无节假日顺延的法院期限末日和向管理人申报日，均为公历日序。 -/
  deadline : Int
  filed : Int
  /-- 由分配记录认定先后，同日也须查明。 -/
  beforeFinal : Bool

/-- 第45条从受理公告起算，三个月取对应日，月末缺日时截至月末。 -/
def eligible (f : Filing) : Bool :=
  decide (f.kind = .ordinary ∧ f.filedAlready = false ∧ 0 < f.amountFen ∧
    f.notice.toEpochDay.val + 30 ≤ f.deadline ∧
    f.deadline ≤ (f.notice.addMonthsClip 3).toEpochDay.val ∧
    f.deadline < f.filed ∧ f.beforeFinal = true)

inductive Review where
  | pending
  | rejected
  | confirmed (amountFen : Nat)
  deriving Repr

/-- 未确认时直接给付基数为零。正额确认可小于申报额，异常确认数据拒算。 -/
def basis (claimed : Nat) : Review → Option Nat
  | .pending | .rejected => some 0
  | .confirmed n => if 0 < n ∧ n ≤ claimed then some n else none

/-- 一轮中单列本笔补报债权与其他债权的给付（分）。 -/
structure Round where
  late : Nat
  others : List Nat
  deriving Repr, DecidableEq

/-- 其他普通债权取已确认的分配基数。池额已扣除前顺位及另行提存款。 -/
def nextRound (pool base : Nat) (others : List Nat) : Round :=
  let total := base + sumFen others
  if total = 0 then ⟨0, []⟩ else
    let share := proRataFen (min pool total) total
    ⟨share base, others.map share⟩

/-- 历史仅扩展记账列。末行才使用本次的确认基数。 -/
def ledger (past : List (List Nat)) (next : Round) : List Round :=
  past.map (fun xs => ⟨0, xs⟩) ++ [next]

structure Account where
  filerCostFen : Nat
  estateCostFen : Nat
  rounds : List Round
  deriving Repr, DecidableEq

/-- 费用为实际审查确认费用。没有补报资格时不生成补报账户。
确认数据异常时仍保留已发生的费用，暂停结算。 -/
def file (f : Filing) (cost : Nat) : Option (Nat × Nat) :=
  if eligible f then some (cost, 0) else none

def settle (f : Filing) (cost : Nat) (review : Review) (past : List (List Nat))
    (pool : Nat) (others : List Nat) : Option Account :=
  if 0 ∈ others then none else do
    let fees ← file f cost
    let base ← basis f.amountFen review
    return ⟨fees.1, fees.2, ledger past (nextRound pool base others)⟩

theorem filing_iff (f : Filing) (cost : Nat) (fees : Nat × Nat) :
    file f cost = some fees ↔
      f.kind = .ordinary ∧ f.filedAlready = false ∧ 0 < f.amountFen ∧
      f.notice.toEpochDay.val + 30 ≤ f.deadline ∧
      f.deadline ≤ (f.notice.addMonthsClip 3).toEpochDay.val ∧
      f.deadline < f.filed ∧ f.beforeFinal = true ∧ fees = (cost, 0) := by
  simp [file, eligible, and_assoc, eq_comm (a := fees)]

theorem excluded_iff (f : Filing) (cost : Nat) :
    file f cost = none ↔
      f.kind ≠ .ordinary ∨ f.filedAlready = true ∨ f.amountFen = 0 ∨
      f.deadline < f.notice.toEpochDay.val + 30 ∨
      (f.notice.addMonthsClip 3).toEpochDay.val < f.deadline ∨
      f.filed ≤ f.deadline ∨ f.beforeFinal = false := by
  simp [file, eligible] <;> grind

theorem invalid_confirmation_iff (claimed n : Nat) :
    basis claimed (.confirmed n) = none ↔ n = 0 ∨ claimed < n := by
  simp [basis] <;> grind

theorem settlement_blocked_iff (f : Filing) (cost : Nat) (r : Review)
    (past : List (List Nat)) (pool : Nat) (others : List Nat) :
    settle f cost r past pool others = none ↔
      file f cost = none ∨ basis f.amountFen r = none ∨ 0 ∈ others := by
  by_cases hz : 0 ∈ others
  · simp [settle, hz]
  cases h : file f cost <;> cases b : basis f.amountFen r <;> simp [settle, hz, h, b]

theorem history_isolated (past : List (List Nat)) (next : Round) :
    ((ledger past next).take past.length).map Round.others = past ∧
    sumFen ((ledger past next).map Round.late) = next.late := by
  induction past with
  | nil => simp [ledger, sumFen]
  | cons xs rest ih =>
    simp [ledger, sumFen] at ih ⊢
    exact ih

theorem empty_basis (pool : Nat) : nextRound pool 0 [] = ⟨0, []⟩ := by
  simp [nextRound, sumFen]

theorem one_fen_iff (pool base : Nat) (others : List Nat) :
    1 ≤ (nextRound pool base others).late ↔
      0 < base + sumFen others ∧
      base + sumFen others ≤ min pool (base + sumFen others) * base := by
  unfold nextRound
  dsimp
  split
  · simp; omega
  · have pos : 0 < base + sumFen others := by omega
    simp [proRataFen, Nat.le_div_iff_mul_le pos, pos]

theorem next_bounded (pool base : Nat) (others : List Nat) :
    (nextRound pool base others).late ≤ base ∧
    (nextRound pool base others).late + sumFen (nextRound pool base others).others ≤ pool := by
  unfold nextRound
  dsimp
  split
  · simp [sumFen]
  refine ⟨proRata_le_claim _ _ _ (Nat.min_le_right _ _), ?_⟩
  exact Nat.le_trans (proRata_total_le_pool (min pool (base + sumFen others))
    (base :: others)) (Nat.min_le_left _ _)

theorem settlement_effect (f : Filing) (cost : Nat) (r : Review) (past : List (List Nat))
    (pool : Nat) (others : List Nat) (a : Account)
    (h : settle f cost r past pool others = some a) :
    a.filerCostFen = cost ∧ a.estateCostFen = 0 ∧
    (a.rounds.take past.length).map Round.others = past ∧
    ∃ base, basis f.amountFen r = some base ∧
      sumFen (a.rounds.map Round.late) = (nextRound pool base others).late := by
  by_cases hz : 0 ∈ others
  · simp [settle, hz] at h
  cases hf : file f cost with
  | none => simp [settle, hz, hf] at h
  | some fees =>
    have eq := (filing_iff f cost fees).mp hf
    cases hb : basis f.amountFen r with
    | none => simp [settle, hz, hf, hb] at h
    | some base =>
      simp [settle, hz, hf, hb] at h
      subst a
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := eq
      have hist := history_isolated past (nextRound pool base others)
      exact ⟨rfl, rfl, hist.1, base, rfl, hist.2⟩

theorem confirmed_only (f : Filing) (cost : Nat) (r : Review) (past : List (List Nat))
    (pool : Nat) (others : List Nat) (a : Account)
    (h : settle f cost r past pool others = some a)
    (paid : 0 < sumFen (a.rounds.map Round.late)) :
    ∃ n, r = .confirmed n ∧ sumFen (a.rounds.map Round.late) ≤ n ∧ n ≤ f.amountFen := by
  obtain ⟨_, _, _, base, hb, total⟩ := settlement_effect f cost r past pool others a h
  rw [total] at paid ⊢
  have bound := (next_bounded pool base others).1
  have pos := Nat.lt_of_lt_of_le paid bound
  cases r with
  | pending | rejected => simp [basis] at hb; omega
  | confirmed n =>
    simp [basis] at hb
    exact ⟨n, rfl, hb.2.symm ▸ bound, hb.1.2⟩

/-- 2025-01-31 受理公告，三个月届满为 04-30，05-06 补报。 -/
def exampleFiling (beforeFinal : Bool) : Filing :=
  ⟨.ordinary, false, 10_000_000, PlainDate.ofYearMonthDayClip 2025 1 31,
    (PlainDate.ofYearMonthDayClip 2025 4 30).toEpochDay.val,
    (PlainDate.ofYearMonthDayClip 2025 5 6).toEpochDay.val, beforeFinal⟩

def exampleAccount (beforeFinal : Bool) : Option Account :=
  settle (exampleFiling beforeFinal) 30_000 (.confirmed 10_000_000)
    [proRataAll 10_000_000 [50_000_000]] 6_000_000 [50_000_000]

theorem two_rounds :
    proRataFen 10_000_000 50_000_000 10_000_000 = 2_000_000 ∧
    exampleAccount true = some ⟨30_000, 0, [⟨0, [10_000_000]⟩, ⟨1_000_000, [5_000_000]⟩]⟩ ∧
    exampleAccount false = none := by decide

end CnLaw.Semantics.SupplementaryFiling
