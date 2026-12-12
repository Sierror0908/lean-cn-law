import CnLaw.Generated.Criminal.CriminalLawGeneral

/-! 刑法第59、60条。仅处理没收全部财产，现金以分计，权属及费用已核定。
无竞合债权、罚金或追缴退赔。时间为同一尺度上的有序时点。 -/
namespace CnLaw.Semantics.CriminalConfiscation

open Generated.CriminalLawGeneral

theorem provisions_live :
    sec_59.live "1" ∧ sec_59.live "2" ∧ sec_60.live "1" := by decide

/-- 单笔债务。金额为本次待核验部分，是否需要从该财产偿还由外部认定。 -/
structure Debt where
  amount : Nat
  incurred : Nat
  lawful : Bool
  necessary : Bool
  requested : Bool

/-- 生效时合法现金按权属分列，家属所有或应有份额与本人份额互不重叠。 -/
structure Case where
  personal : Nat
  family : Nat
  living : Nat
  effective : Nat
  debt : Debt

structure Allocation where
  excluded : Nat
  reserved : Nat
  paid : Nat
  confiscated : Nat
  deriving DecidableEq, Repr

/-- 法释〔2000〕45号第7条及刑法第60条。 -/
def eligibleAmount (c : Case) : Nat :=
  if c.debt.incurred < c.effective ∧ c.debt.lawful ∧ c.debt.necessary ∧ c.debt.requested
  then c.debt.amount else 0

def allocate (c : Case) : Allocation :=
  let available := c.personal - c.living
  let paid := min available (eligibleAmount c)
  ⟨c.family, min c.personal c.living, paid, available - paid⟩

theorem family_isolated (c : Case) (extra : Nat) :
    allocate { c with family := c.family + extra } =
      { allocate c with excluded := c.family + extra } := rfl

theorem conserved (c : Case) :
    (allocate c).excluded = c.family ∧
    (allocate c).reserved + (allocate c).paid + (allocate c).confiscated = c.personal := by
  refine ⟨rfl, ?_⟩
  simp only [allocate]
  omega

theorem living_exhausts_cash (c : Case) (h : c.personal ≤ c.living) :
    allocate c = ⟨c.family, c.personal, 0, 0⟩ := by
  simp [allocate, Nat.sub_eq_zero_of_le h, Nat.min_eq_left h]

theorem paid_positive_iff (c : Case) :
    0 < (allocate c).paid ↔
      c.living < c.personal ∧ 0 < c.debt.amount ∧ c.debt.incurred < c.effective ∧
      c.debt.lawful ∧ c.debt.necessary ∧ c.debt.requested := by
  simp only [allocate, eligibleAmount]
  split <;> simp_all <;> omega

theorem at_or_after_effective (c : Case) (h : c.effective ≤ c.debt.incurred) :
    (allocate c).paid = 0 ∧ (allocate c).confiscated = c.personal - c.living := by
  simp [allocate, eligibleAmount, Nat.not_lt.mpr h]

theorem missing_condition (c : Case)
    (h : c.debt.lawful = false ∨ c.debt.necessary = false ∨ c.debt.requested = false) :
    (allocate c).paid = 0 ∧ (allocate c).confiscated = c.personal - c.living := by
  rcases h with h | h | h <;> simp [allocate, eligibleAmount, h]

theorem before_effective (c : Case) (h : c.debt.incurred < c.effective)
    (hl : c.debt.lawful) (hn : c.debt.necessary) (hr : c.debt.requested) :
    (allocate c).paid = min (c.personal - c.living) c.debt.amount ∧
    (allocate c).confiscated = c.personal - (c.living + c.debt.amount) := by
  simp [allocate, eligibleAmount, h, hl, hn, hr]
  omega

theorem confiscated_positive_iff (c : Case) :
    0 < (allocate c).confiscated ↔ c.living + eligibleAmount c < c.personal := by
  simp only [allocate]
  omega

/-- 同一家庭总额下，若重新核定其中一部分归家属，没收额也不会增加。 -/
theorem reclassification (c : Case) (shift : Nat) (h : shift ≤ c.personal) :
    let revised := { c with personal := c.personal - shift, family := c.family + shift }
    revised.personal + revised.family = c.personal + c.family ∧
    (allocate revised).confiscated ≤ (allocate c).confiscated := by
  simp only [allocate, eligibleAmount]
  omega

def sample : Case :=
  ⟨20_000_000, 10_000_000, 3_000_000, 2, ⟨5_000_000, 1, true, true, true⟩⟩

theorem sample_allocation :
    allocate sample = ⟨10_000_000, 3_000_000, 5_000_000, 12_000_000⟩ := by decide

end CnLaw.Semantics.CriminalConfiscation
