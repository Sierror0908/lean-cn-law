import Std

/-! 民法典第519条、第520条第1款（2021-01-01施行）。每个位置代表一名不同的
连带债务人。只处理清偿人独自全额履行，指定的一名被追偿人能全付或完全不能付，
其余人均能分担。事实由外部核实。按原份额解释比例，金额以有理数元计算。 -/
namespace CnLaw.Semantics.JointDebtRecourse

structure Weights where
  payer : Rat
  target : Rat
  others : List Rat
  deriving Repr

inductive Shares where
  | known (weights : Weights)
  | indeterminate (otherCount : Nat)

def Shares.resolve : Shares → Weights
  | .known w => w
  | .indeterminate n => ⟨1, 1, List.replicate n 1⟩

structure Facts where
  debt : Rat
  paid : Rat
  noDefense : Bool
  creditorProtected : Bool
  targetUnable : Bool

def supported (f : Facts) (w : Weights) : Prop :=
  0 < f.debt ∧ f.paid = f.debt ∧ f.noDefense = true ∧ f.creditorProtected = true ∧
  0 < w.payer ∧ 0 < w.target ∧ w.others ≠ [] ∧ ∀ x ∈ w.others, 0 < x

instance (f : Facts) (w : Weights) : Decidable (supported f w) := by
  unfold supported
  infer_instance

def remaining (w : Weights) := w.payer + w.others.sum
def baseRate (f : Facts) (w : Weights) := f.debt / (remaining w + w.target)
def gap (f : Facts) (w : Weights) :=
  if f.targetUnable then baseRate f w * w.target else 0
def increment (f : Facts) (w : Weights) := gap f w / remaining w

structure Settlement where
  externalBalance : Rat
  initialClaims : List Rat
  payerNet : Rat
  targetPayment : Rat
  otherPayments : List Rat
  deriving Repr, DecidableEq

/-- 先按未履行份额列出追偿额，再算本轮实际分担。首位为指定被追偿人。 -/
def allocate (f : Facts) (w : Weights) : Settlement :=
  let b := baseRate f w
  let r := b + increment f w
  ⟨f.debt - f.paid, (w.target :: w.others).map (b * ·),
    r * w.payer, b * w.target - gap f w, w.others.map (r * ·)⟩

def settle (f : Facts) (s : Shares) : Option Settlement :=
  if supported f s.resolve then some (allocate f s.resolve) else none

theorem rejected_iff (f : Facts) (s : Shares) :
    settle f s = none ↔ ¬ supported f s.resolve := by simp [settle]

theorem accepted_iff (f : Facts) (s : Shares) (a : Settlement) :
    settle f s = some a ↔ supported f s.resolve ∧ a = allocate f s.resolve := by
  simp [settle, eq_comm]

private theorem sum_scale (r : Rat) (xs : List Rat) :
    (xs.map (r * ·)).sum = r * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Rat.mul_add]

private theorem positive_sum (xs : List Rat) (hn : xs ≠ []) (hp : ∀ x ∈ xs, 0 < x) :
    0 < xs.sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp at hp
    rw [List.sum_cons]
    by_cases h : xs = []
    · simp [h, Rat.add_zero, hp.1]
    · have := ih h hp.2
      grind

variable {f : Facts} {w : Weights}

theorem positive_rates (h : supported f w) :
    0 < remaining w ∧ 0 < remaining w + w.target ∧ 0 < baseRate f w := by
  obtain ⟨hd, _, _, _, hp, ht, hn, ho⟩ := h
  have := positive_sum _ hn ho
  have hr : 0 < remaining w := by unfold remaining; grind
  have hb : 0 < remaining w + w.target := by grind
  exact ⟨hr, hb, Rat.mul_pos hd (Rat.inv_pos.mpr hb)⟩

private theorem base_total (h : supported f w) :
    baseRate f w * (remaining w + w.target) = f.debt :=
  Rat.div_mul_cancel (Rat.ne_of_gt (positive_rates h).2.1)

theorem initial_recourse (h : supported f w) :
    (allocate f w).externalBalance = 0 ∧
    (allocate f w).initialClaims.sum = f.paid - baseRate f w * w.payer ∧
    0 < f.paid - baseRate f w * w.payer := by
  have he := base_total h
  have hb := (positive_rates h).2.2
  obtain ⟨_, heq, _, _, _, ht, hn, ho⟩ := h
  have hs := positive_sum _ hn ho
  have ht' := Rat.mul_pos hb ht
  have hs' := Rat.mul_pos hb hs
  unfold remaining at he
  simp only [allocate, sum_scale, List.sum_cons]
  grind

theorem gap_distributed (h : supported f w) :
    increment f w * w.payer + (w.others.map (increment f w * ·)).sum = gap f w := by
  rw [sum_scale, ← Rat.mul_add]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (positive_rates h).1)

theorem conserved (h : supported f w) :
    (allocate f w).payerNet + (allocate f w).targetPayment +
      (allocate f w).otherPayments.sum = f.debt := by
  have he := base_total h
  have hg := gap_distributed h
  unfold remaining at he
  rw [sum_scale] at hg
  simp only [allocate, sum_scale]
  grind

/-- Cross-multiplication compares each other payer's increase with the clearing debtor's. -/
theorem proportional_increases (f : Facts) (w : Weights) :
    (allocate f w).otherPayments.map (· * w.payer) =
      w.others.map (fun x => baseRate f w * x * w.payer +
        ((allocate f w).payerNet - baseRate f w * w.payer) * x) := by
  simp only [allocate, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply]
  grind

theorem unable_burdens (h : supported f w) (hu : f.targetUnable = true) :
    (allocate f w).targetPayment = 0 ∧
    baseRate f w * w.payer < (allocate f w).payerNet ∧
    ∀ x ∈ w.others, baseRate f w * x < (baseRate f w + increment f w) * x := by
  obtain ⟨hr, _, hb⟩ := positive_rates h
  obtain ⟨_, _, _, _, hp, ht, _, ho⟩ := h
  have hi : 0 < increment f w := by
    unfold increment
    rw [gap, ite_eq_left hu]
    exact Rat.mul_pos (Rat.mul_pos hb ht) (Rat.inv_pos.mpr hr)
  refine ⟨by simp [allocate, gap, hu, Rat.sub_self], ?_, ?_⟩
  · have := Rat.mul_pos hi hp
    simp only [allocate]
    grind
  · intro x hx
    have := Rat.mul_pos hi (ho x hx)
    grind

theorem able_burdens (f : Facts) (w : Weights) (ha : f.targetUnable = false) :
    (allocate f w).payerNet = baseRate f w * w.payer ∧
    (allocate f w).targetPayment :: (allocate f w).otherPayments =
      (allocate f w).initialClaims := by
  simp [allocate, increment, gap, ha, Rat.div_def] <;> grind

theorem equal_supported (f : Facts) (n : Nat) :
    supported f (Shares.indeterminate n).resolve ↔
      0 < f.debt ∧ f.paid = f.debt ∧ f.noDefense = true ∧
        f.creditorProtected = true ∧ n ≠ 0 := by
  simp [supported, Shares.resolve, List.mem_replicate, show (0 : Rat) < 1 by decide]

theorem equal_shares (f : Facts) (n : Nat) :
    let w := (Shares.indeterminate n).resolve
    (allocate f w).initialClaims = List.replicate (n+1) (baseRate f w) ∧
    (allocate f w).otherPayments = List.replicate n (allocate f w).payerNet := by
  simp [allocate, Shares.resolve, List.map_replicate, List.replicate_succ]

theorem million_example :
    settle ⟨1000000, 1000000, true, true, true⟩ (.known ⟨2, 5, [3]⟩) =
      some ⟨0, [500000, 300000], 400000, 0, [600000]⟩ ∧
    settle ⟨1000000, 1000000, true, true, false⟩ (.known ⟨2, 5, [3]⟩) =
      some ⟨0, [500000, 300000], 200000, 500000, [300000]⟩ := by decide +kernel

end CnLaw.Semantics.JointDebtRecourse
