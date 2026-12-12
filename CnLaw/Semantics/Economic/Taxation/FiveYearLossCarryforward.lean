import Init.Omega

/-!
# A106000：一般企业的境内五年亏损结转

企业所得税法第18条与税务总局A106000填报说明。只考虑同一企业连续普通纳税年度、
五年期限及境内所得弥补。金额为整数分；每个槽存放当年开始时已核实的余额。
不适用重组、境外弥补、政策性搬迁、清算或特别延长期限。
-/
namespace CnLaw.Semantics.FiveYearLossCarryforward

/-- 槽按到期顺序排列，第五年的余额本年最后一次可用。 -/
structure Ledger where
  age5 : Nat
  age4 : Nat
  age3 : Nat
  age2 : Nat
  age1 : Nat
  deriving Repr, DecidableEq

def Ledger.total (b : Ledger) : Nat :=
  b.age5 + b.age4 + b.age3 + b.age2 + b.age1

structure Settlement where
  used : Ledger
  availableIncomeAfterFen : Nat
  expiredFen : Nat
  next : Ledger
  deriving Repr, DecidableEq

/-- A106000 第11行第2列，来自 A100000 第24行减第25行。 -/
def annualDomesticFen (adjusted24Fen relief25Fen : Int) : Int := adjusted24Fen - relief25Fen

/-- 先弥补即将到期的余额；将未使用且未到期的余额移入下一年。 -/
def settle (b : Ledger) (incomeFen : Int) : Settlement :=
  let i := incomeFen.toNat
  let q5 := min i b.age5
  let r5 := i - q5
  let q4 := min r5 b.age4
  let r4 := r5 - q4
  let q3 := min r4 b.age3
  let r3 := r4 - q3
  let q2 := min r3 b.age2
  let r2 := r3 - q2
  let q1 := min r2 b.age1
  ⟨⟨q5, q4, q3, q2, q1⟩, r2 - q1, b.age5 - q5,
    ⟨b.age4 - q4, b.age3 - q3, b.age2 - q2, b.age1 - q1, (-incomeFen).toNat⟩⟩

/-- A106000 第11行第10列合计，回填 A100000 第26行。 -/
def row26Fen (b : Ledger) (adjusted24Fen relief25Fen : Int) : Nat :=
  (settle b (annualDomesticFen adjusted24Fen relief25Fen)).used.total

theorem oldest_is_used_first (b : Ledger) (incomeFen : Int) :
    (settle b incomeFen).used.age5 = min incomeFen.toNat b.age5 := rfl

theorem younger_cannot_skip_oldest (b : Ledger) (incomeFen : Int)
    (h : incomeFen.toNat ≤ b.age5) :
    (settle b incomeFen).used.age4 = 0 ∧ (settle b incomeFen).used.age3 = 0 ∧
    (settle b incomeFen).used.age2 = 0 ∧ (settle b incomeFen).used.age1 = 0 := by
  simp [settle, Nat.min_eq_left h]

theorem income_conservation (b : Ledger) (incomeFen : Int) :
    (settle b incomeFen).used.total + (settle b incomeFen).availableIncomeAfterFen =
      incomeFen.toNat := by
  simp only [settle, Ledger.total]
  omega

theorem loss_conservation (b : Ledger) (incomeFen : Int) :
    (settle b incomeFen).used.total + (settle b incomeFen).expiredFen +
      (settle b incomeFen).next.total = b.total + (-incomeFen).toNat := by
  simp only [settle, Ledger.total]
  omega

theorem full_available_offset (b : Ledger) (incomeFen : Int) :
    (settle b incomeFen).used.total = min incomeFen.toNat b.total := by
  simp only [settle, Ledger.total]
  omega

theorem no_setoff_when_income_nonpositive (b : Ledger) (incomeFen : Int)
    (h : incomeFen ≤ 0) : (settle b incomeFen).used.total = 0 := by
  have hi : incomeFen.toNat = 0 := by omega
  simp [settle, Ledger.total, hi]

theorem oldest_balance_expires (b : Ledger) (incomeFen : Int) :
    (settle b incomeFen).expiredFen + (settle b incomeFen).used.age5 = b.age5 ∧
    (settle b incomeFen).next.age5 + (settle b incomeFen).used.age4 = b.age4 := by
  simp only [settle]
  omega

theorem cross_year_example :
    let b : Ledger := ⟨50_000, 40_000, 0, 0, 0⟩
    let current := settle b 30_000
    row26Fen b 31_000 1_000 = 30_000 ∧ current.expiredFen = 20_000 ∧
      current.next = ⟨40_000, 0, 0, 0, 0⟩ ∧ row26Fen current.next 90_000 0 = 40_000 := by
  decide

end CnLaw.Semantics.FiveYearLossCarryforward
