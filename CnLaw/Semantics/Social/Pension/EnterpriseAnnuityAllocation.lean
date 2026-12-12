import CnLaw.Generated.Social.EnterpriseAnnuityMeasures
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! 《企业年金办法》（第36号令，2018年2月1日起施行）第18条第二句。
只核验五倍上限。第一句的合理性判断及第17条的方案执行另行核实。 -/

namespace CnLaw.Semantics.EnterpriseAnnuityAllocation

def source : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? Generated.EnterpriseAnnuityMeasures.sec_18 [1]

theorem source_exists : source.isSome = true := by decide

/-- 同一企业、同一期、同一参加群体的已核定数据。金额为实际计入个人账户的
企业缴费（分），不含个人缴费、收益或第21条暂未分配款。 -/
structure Allocation where
  participants : Nat
  total : Nat
  highest : Nat

/-- 最高额至少出现一次，且全部个人入账额均不超过该数。 -/
def Allocation.Valid (a : Allocation) : Prop :=
  0 < a.participants ∧ a.highest ≤ a.total ∧ a.total ≤ a.highest * a.participants

instance (a : Allocation) : Decidable a.Valid := by
  unfold Allocation.Valid
  infer_instance

/-- 任一关键事实缺失时传入 none。资料矛盾或无人参加时同样待核。 -/
def check : Option Allocation → Option Bool
  | none => none
  | some a =>
    if a.Valid then some (decide (a.highest * a.participants ≤ 5 * a.total))
    else none

theorem pending_iff (facts : Option Allocation) :
    check facts = none ↔ ∀ a, facts = some a → ¬a.Valid := by
  cases facts <;> simp [check]

theorem zero_participants (total highest : Nat) :
    check (some ⟨0, total, highest⟩) = none := by
  simp [check, Allocation.Valid]

theorem compliant_iff (a : Allocation) :
    check (some a) = some true ↔ a.Valid ∧ a.highest * a.participants ≤ 5 * a.total := by
  by_cases h : a.Valid <;> simp [check, h]

theorem exceeds_iff (a : Allocation) :
    check (some a) = some false ↔ a.Valid ∧ 5 * a.total < a.highest * a.participants := by
  by_cases h : a.Valid <;> simp [check, h]

theorem zero_total (n : Nat) (hn : 0 < n) :
    check (some ⟨n, 0, 0⟩) = some true := by
  simp [compliant_iff, Allocation.Valid, hn]

/-- 固定总额与人数，降低最高额仍须足以容纳全部入账款。 -/
theorem lower_highest (n total low high : Nat)
    (ok : check (some ⟨n, total, high⟩) = some true)
    (le : low ≤ high) (capacity : total ≤ low * n) :
    check (some ⟨n, total, low⟩) = some true := by
  obtain ⟨⟨hn, ht, _⟩, cap⟩ := (compliant_iff _).mp ok
  exact (compliant_iff _).mpr ⟨⟨hn, Nat.le_trans le ht, capacity⟩,
    Nat.le_trans (Nat.mul_le_mul_right n le) cap⟩

/-- 包括平均额不足整分的情形。加一分后仍须能够从固定总额中分配。 -/
theorem one_fen_crossing (n total m : Nat) (valid : Allocation.Valid ⟨n, total, m⟩)
    (room : m + 1 ≤ total) :
    (check (some ⟨n, total, m⟩) = some true ∧
     check (some ⟨n, total, m + 1⟩) = some false) ↔
    m * n ≤ 5 * total ∧ 5 * total < m * n + n := by
  have next : Allocation.Valid ⟨n, total, m + 1⟩ :=
    ⟨valid.1, room, Nat.le_trans valid.2.2 (Nat.mul_le_mul_right n (Nat.le_succ m))⟩
  simp only [compliant_iff, exceeds_iff, valid, next, true_and, Nat.succ_mul]

theorem exact_boundary (n total m : Nat) (valid : Allocation.Valid ⟨n, total, m⟩)
    (room : m + 1 ≤ total) (eq : m * n = 5 * total) :
    check (some ⟨n, total, m⟩) = some true ∧
    check (some ⟨n, total, m + 1⟩) = some false := by
  apply (one_fen_crossing n total m valid room).mpr
  rw [eq]
  exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right valid.1⟩

theorem ten_participants :
    check (some ⟨10, 1000000, 500000⟩) = some true ∧
    check (some ⟨10, 1000000, 500001⟩) = some false ∧
    check (some ⟨10, 1000000, 500100⟩) = some false := by decide

end CnLaw.Semantics.EnterpriseAnnuityAllocation
