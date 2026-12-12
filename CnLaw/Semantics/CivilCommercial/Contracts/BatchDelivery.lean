import Init.Omega

/-!
# 分批交付的解除范围（《民法典》第 633 条，corpus/civil_code_contracts.md）

限定分批交付买卖，按约定批序从 1 编号。只考察指定一批不交付或交付不符合约定的情形。
目的不能实现及与该违约的因果关系由外部逐批认定。第 3 款单独接受已解除的事实，
不从前两款的许可推定行权，也不裁判其他解除依据。一般解除程序和后果见 ContractTermination。
-/

namespace CnLaw.Semantics.BatchDelivery

inductive Delivery where
  | conforming
  | missing
  | nonconforming
  deriving DecidableEq, Repr

structure Facts where
  count : Nat
  batch : Nat
  delivery : Delivery
  /-- 该批违约是否致使指定批次的合同目的不能实现。 -/
  frustrated : Nat → Bool
  /-- 买受人已就该批解除。 -/
  terminated : Bool
  /-- 该批与其他各批相互依存。 -/
  interdependent : Bool

/-- 少于两批或指定批号无效时，本专题不提供解除范围。 -/
def eligible (f : Facts) : Bool :=
  decide (2 ≤ f.count ∧ 1 ≤ f.batch ∧ f.batch ≤ f.count ∧ f.delivery ≠ .conforming)

/-- 第二款要求确有后续批次，且覆盖全部后续批次。 -/
def laterLost (f : Facts) : Bool :=
  decide (f.batch < f.count) &&
    (List.range' (f.batch + 1) (f.count - f.batch)).all f.frustrated

/-- 各款所能覆盖的批号并集，按合同顺序列出。不能由成员资格推得可任意拆分行权。 -/
def covered (f : Facts) : List Nat :=
  if eligible f then
    let suffix := laterLost f
    (List.range' 1 f.count).filter fun i =>
      (i == f.batch && f.frustrated f.batch) ||
      (decide (f.batch ≤ i) && suffix) ||
      (f.terminated && f.interdependent)
  else []

theorem laterLost_iff (f : Facts) :
    laterLost f = true ↔ f.batch < f.count ∧
      ∀ j, f.batch < j → j ≤ f.count → f.frustrated j = true := by
  simp only [laterLost, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1]
  exact and_congr_right fun _ => ⟨fun h j a b => h j (by omega),
    fun h j m => h j (by omega) (by omega)⟩

theorem excluded (f : Facts)
    (h : f.count < 2 ∨ f.batch = 0 ∨ f.count < f.batch ∨ f.delivery = .conforming) :
    covered f = [] := by
  have hn : ¬ (2 ≤ f.count ∧ 1 ≤ f.batch ∧ f.batch ≤ f.count ∧ f.delivery ≠ .conforming) := by
    intro hv
    rcases h with h | h | h | h
    · omega
    · omega
    · omega
    · exact hv.2.2.2 h
  simp [covered, eligible, hn]

theorem mem_covered (f : Facts) (i : Nat) :
    i ∈ covered f ↔ eligible f = true ∧ 1 ≤ i ∧ i ≤ f.count ∧
      ((i = f.batch ∧ f.frustrated f.batch = true) ∨
       (f.batch ≤ i ∧ laterLost f = true) ∨
       (f.terminated = true ∧ f.interdependent = true)) := by
  by_cases h : eligible f = true
  · simp [covered, h, List.mem_range'_1, or_assoc, and_assoc, Nat.add_comm 1, Nat.lt_succ_iff]
  · simp [covered, h]

/-- 任一更早批次被覆盖恰要求第三款的两个事实。 -/
theorem earlier_iff (f : Facts) (h : eligible f = true) (i : Nat)
    (pos : 1 ≤ i) (early : i < f.batch) :
    i ∈ covered f ↔ f.terminated = true ∧ f.interdependent = true := by
  have hv := h
  simp [eligible] at hv
  simp [mem_covered, h, pos, show i ≤ f.count by omega, Nat.ne_of_lt early, Nat.not_le_of_lt early]

theorem independent_suffix (f : Facts) (h : eligible f = true)
    (ind : f.interdependent = false) (loss : laterLost f = true) (i : Nat) :
    i ∈ covered f ↔ f.batch ≤ i ∧ i ≤ f.count := by
  have hv := h
  simp [eligible] at hv
  rw [mem_covered]
  simp only [h, ind, loss, Bool.false_eq_true, and_true, and_false, or_false, true_and]
  constructor
  · rintro ⟨_, hi, (⟨rfl, _⟩ | he)⟩ <;> omega
  · exact fun hi => ⟨by omega, hi.2, Or.inr hi.1⟩

theorem single_iff (f : Facts) (h : eligible f = true)
    (localLoss : f.frustrated f.batch = true) (noSuffix : laterLost f = false)
    (noExtension : f.terminated = false ∨ f.interdependent = false) (i : Nat) :
    i ∈ covered f ↔ i = f.batch := by
  have hv := h
  simp [eligible] at hv
  rcases noExtension with he | he <;> simp [mem_covered, h, localLoss, noSuffix, he] <;> omega

theorem all_batches (f : Facts) (h : eligible f = true)
    (doneBatch : f.terminated = true) (dep : f.interdependent = true) :
    covered f = List.range' 1 f.count := by
  simp [covered, h, doneBatch, dep]

theorem last_no_suffix (f : Facts) (last : f.batch = f.count) : laterLost f = false := by
  simp [laterLost, last]

theorem surviving_later_blocks (f : Facts) (j : Nat) (hj : f.batch < j)
    (bound : j ≤ f.count) (survives : f.frustrated j = false) : laterLost f = false := by
  apply Bool.eq_false_iff.mpr
  intro hl
  have := (laterLost_iff f).mp hl |>.2 j hj bound
  simp [survives] at this

private def four : Facts := ⟨4, 2, .missing, (· == 2), false, false⟩

theorem four_batches :
    covered four = [2] ∧
    covered { four with frustrated := fun i => decide (2 ≤ i) } = [2, 3, 4] ∧
    covered { four with delivery := .nonconforming, frustrated := fun i => decide (2 < i) } =
      [2, 3, 4] ∧
    covered { four with interdependent := true } = [2] ∧
    covered { four with terminated := true, interdependent := true } = [1, 2, 3, 4] := by
  decide

end CnLaw.Semantics.BatchDelivery
