import CnLaw.Generated.Administrative.AdministrativePenaltyLaw

/-!
《行政处罚法》（2021 年修订，2021-07-15 施行）第二十八条。
限行政机关实施行政处罚时。款项来源、依法应退赔部分及特别计算规则的适用均由外部认定。
逐笔分配是核算假设，不决定民事赔偿总额或退赔是否已履行。
-/
namespace CnLaw.Semantics.AdministrativePenaltyProceeds
open Generated.AdministrativePenaltyLaw

theorem article28_source : sec_28.articleNo = 28 ∧ sec_28.status = .inForce ∧
    sec_28.subs = [("1", .inForce), ("2", .inForce)] := by decide

structure Receipt where
  receivedFen : Nat
  dueFen : Nat
  deriving Repr

/-- 无所得用空表表示，零额占位行作输入错误处理。 -/
def Valid (xs : List Receipt) : Prop :=
  ∀ x ∈ xs, 0 < x.receivedFen ∧ x.dueFen ≤ x.receivedFen

instance (xs : List Receipt) : Decidable (Valid xs) := by unfold Valid; infer_instance

def gross (xs : List Receipt) := (xs.map Receipt.receivedFen).sum
def due (xs : List Receipt) := (xs.map Receipt.dueFen).sum

inductive Basis where
  | general
  | special -- 法律、行政法规或部门规章另有计算规定
  deriving DecidableEq, Repr

inductive Allocation where
  | referToSpecialRule
  | invalid
  | allocated (confiscateFen restitutionFen : Nat)
  deriving DecidableEq, Repr

def allocate (basis : Basis) (xs : List Receipt) : Allocation :=
  match basis with
  | .special => .referToSpecialRule
  | .general =>
    if Valid xs then .allocated (gross xs - due xs) (due xs) else .invalid

/-- 第一款的责令改正或者限期改正义务独立于第二款的核算。 -/
structure Decision where
  mustOrderCorrection : Bool
  allocation : Allocation
  deriving DecidableEq, Repr

def onPenalty (basis : Basis) (xs : List Receipt) : Decision :=
  ⟨true, allocate basis xs⟩

theorem correction_required (b : Basis) (xs : List Receipt) :
    (onPenalty b xs).mustOrderCorrection = true := rfl

theorem special_priority (xs : List Receipt) :
    onPenalty .special xs = ⟨true, .referToSpecialRule⟩ := rfl

theorem invalid_iff (xs : List Receipt) :
    allocate .general xs = .invalid ↔
      ∃ x ∈ xs, x.receivedFen = 0 ∨ x.receivedFen < x.dueFen := by
  simp [allocate, Valid, Nat.not_le]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  omega

theorem due_le_gross {xs : List Receipt} (h : Valid xs) : due xs ≤ gross xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [Valid, List.forall_mem_cons] at h
    simp only [gross, due, List.map_cons, List.sum_cons]
    exact Nat.add_le_add h.1.2 (ih h.2)

/-- 成功当且仅当逐笔有效、退赔额准确且两项守恒。 -/
theorem allocated_iff (xs : List Receipt) (c r : Nat) :
    allocate .general xs = .allocated c r ↔
      Valid xs ∧ r = due xs ∧ c + r = gross xs := by
  simp only [allocate]
  split
  next h =>
    have := due_le_gross h
    simp [h]
    omega
  next h => simp [h]

theorem valid_conserves {xs : List Receipt} (h : Valid xs) :
    ∃ c, allocate .general xs = .allocated c (due xs) ∧ c + due xs = gross xs := by
  exact ⟨gross xs - due xs, by simp [allocate, h], Nat.sub_add_cancel (due_le_gross h)⟩

theorem no_restitution {xs : List Receipt} (h : Valid xs) (hz : due xs = 0) :
    allocate .general xs = .allocated (gross xs) 0 := by
  simp [allocate, h, hz]

theorem regroup {xs ys : List Receipt} (hx : Valid xs) (hy : Valid ys)
    (hg : gross xs = gross ys) (hd : due xs = due ys) :
    onPenalty .general xs = onPenalty .general ys := by
  simp [onPenalty, allocate, hx, hy, hg, hd]

theorem zero_iff_all_due {xs : List Receipt} (h : Valid xs) :
    onPenalty .general xs = ⟨true, .allocated 0 (due xs)⟩ ↔
      ∀ x ∈ xs, x.dueFen = x.receivedFen := by
  simp only [onPenalty, Decision.mk.injEq, true_and, allocated_iff, h, Nat.zero_add]
  induction xs with
  | nil => simp [gross, due]
  | cons x xs ih =>
    simp only [Valid, List.forall_mem_cons] at h
    have := due_le_gross h.2
    specialize ih h.2
    have hx := h.1.2
    simp only [List.forall_mem_cons, gross, due, List.map_cons, List.sum_cons] at *
    rw [← ih]
    omega

theorem one_fen_left (r : Nat) :
    onPenalty .general [⟨r + 1, r⟩] = ⟨true, .allocated 1 r⟩ := by
  simp [onPenalty, allocate, Valid, due, gross]

example : onPenalty .general [] = ⟨true, .allocated 0 0⟩ := by decide
example : onPenalty .general [⟨1000000, 650000⟩] = ⟨true, .allocated 350000 650000⟩ := by decide
example : onPenalty .general [⟨1000000, 1000000⟩] = ⟨true, .allocated 0 1000000⟩ := by decide
example : allocate .general [⟨1, 2⟩, ⟨1, 0⟩] = .invalid := by decide

end CnLaw.Semantics.AdministrativePenaltyProceeds
