import CnLaw.Generated.Social.OccupationalAnnuityMeasures

/-!
# 机关事业单位职业年金办法第 4、6、7 条

使用已依法核定的基数与供款类别。区分单位总缴费与计入某个个人账户的单位
份额，只核验初始入账和第 6 条的退休前记实路径。不计算利息、收益、
缴费基数、转移、待遇或分币舍入。
-/

namespace CnLaw.Semantics.OccupationalAnnuity

inductive UnitFunding where
  | fullyFiscal
  | notFullyFiscal
  deriving DecidableEq, Repr

/-- Amount numerators count twenty-fifths of a fen, so both rates are exact. -/
abbrev Fen25 := Nat

def fenDenominator : Nat := 25

/-- Article 4(1): 8% of the unit's aggregate payroll. -/
def unitContribution (totalPayrollFen : Nat) : Fen25 := 2 * totalPayrollFen

/-- Article 4(1): 4% of the person's own contribution wage, withheld by the unit. -/
def personalContribution (personalBaseFen : Nat) : Fen25 := personalBaseFen

/-- Article 7(1): 8% of the individual's base, distinct from total unit payroll. -/
def unitCredit (personalBaseFen : Nat) : Fen25 := 2 * personalBaseFen

/-- Separate components of the same personal account, not three accounts. -/
structure Account where
  personalCash : Fen25
  unitCash : Fen25
  unitBooked : Fen25
  deriving DecidableEq, Repr

def Account.total (account : Account) : Fen25 :=
  account.personalCash + account.unitCash + account.unitBooked

/-- Articles 6(1) and 7(1): initial personal-account posting of contributions. -/
def post (funding : UnitFunding) (personalBaseFen : Nat) : Account :=
  match funding with
  | .fullyFiscal => ⟨personalContribution personalBaseFen, 0, unitCredit personalBaseFen⟩
  | .notFullyFiscal => ⟨personalContribution personalBaseFen, unitCredit personalBaseFen, 0⟩

/-- Actual receipt of funds, externally verified and matched to this account.
    Days are on a common ordinal-day scale. -/
structure TreasuryReceipt where
  day : Nat
  fromSameLevelTreasury : Bool
  amount : Fen25

/-- Check completion of the retirement funding path for the outstanding booked
    balance supplied by the accounting process (including any booked interest).
    This is not a forecast of payment, a test of pension eligibility, or a
    decision on other funding paths. A partial receipt does not establish full
    completion. A same-day receipt alone does not establish that funding was
    before retirement. Existing cash credits are not counted a second time. -/
def fundBeforeRetirement (funding : UnitFunding) (account : Account)
    (retirementDay : Nat) (receipt : TreasuryReceipt) : Option Account :=
  if funding = .fullyFiscal ∧ receipt.day < retirementDay ∧
      receipt.fromSameLevelTreasury = true ∧ 0 < account.unitBooked ∧
      receipt.amount = account.unitBooked then
    some ⟨account.personalCash, account.unitCash + account.unitBooked, 0⟩
  else none

theorem contribution_rates_exact (totalPayrollFen personalBaseFen : Nat) :
    100 * unitContribution totalPayrollFen = 8 * totalPayrollFen * fenDenominator ∧
    100 * personalContribution personalBaseFen = 4 * personalBaseFen * fenDenominator ∧
    100 * unitCredit personalBaseFen = 8 * personalBaseFen * fenDenominator := by
  simp only [unitContribution, personalContribution, unitCredit, fenDenominator]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_comm (8 * totalPayrollFen) 25, ← Nat.mul_assoc, ← Nat.mul_assoc]
  · rw [Nat.mul_comm (4 * personalBaseFen) 25, ← Nat.mul_assoc]
  · rw [Nat.mul_comm (8 * personalBaseFen) 25, ← Nat.mul_assoc, ← Nat.mul_assoc]

theorem post_fully_fiscal (base : Nat) :
    post .fullyFiscal base = ⟨personalContribution base, 0, unitCredit base⟩ := rfl

theorem post_not_fully_fiscal (base : Nat) :
    post .notFullyFiscal base = ⟨personalContribution base, unitCredit base, 0⟩ := rfl

theorem post_personal_always_cash (funding : UnitFunding) (base : Nat) :
    (post funding base).personalCash = personalContribution base := by
  cases funding <;> rfl

theorem post_total (funding : UnitFunding) (base : Nat) :
    (post funding base).total = personalContribution base + unitCredit base := by
  cases funding <;> simp [post, Account.total]

theorem post_zero (funding : UnitFunding) :
    post funding 0 = ⟨0, 0, 0⟩ := by
  cases funding <;> rfl

theorem post_one_fen (funding : UnitFunding) :
    (post funding 1).personalCash = 1 ∧ (post funding 1).total = 3 := by
  cases funding <;> decide

theorem fund_none_iff (funding : UnitFunding) (account : Account)
    (retirementDay : Nat) (receipt : TreasuryReceipt) :
    fundBeforeRetirement funding account retirementDay receipt = none ↔
      funding ≠ .fullyFiscal ∨ retirementDay ≤ receipt.day ∨
      receipt.fromSameLevelTreasury = false ∨ account.unitBooked = 0 ∨
      receipt.amount ≠ account.unitBooked := by
  simp only [fundBeforeRetirement, ite_eq_right_iff, reduceCtorEq, imp_false,
    Decidable.not_and_iff_not_or_not, Bool.not_eq_true, Nat.not_lt, Nat.le_zero]

theorem fund_some_iff (funding : UnitFunding) (account result : Account)
    (retirementDay : Nat) (receipt : TreasuryReceipt) :
    fundBeforeRetirement funding account retirementDay receipt = some result ↔
      funding = .fullyFiscal ∧ receipt.day < retirementDay ∧
      receipt.fromSameLevelTreasury = true ∧ 0 < account.unitBooked ∧
      receipt.amount = account.unitBooked ∧
      result = ⟨account.personalCash, account.unitCash + account.unitBooked, 0⟩ := by
  unfold fundBeforeRetirement
  split <;> rename_i h
  · simp [eq_comm (a := result), h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
  · constructor
    · intro impossible
      cases impossible
    · intro r
      exact (h ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1⟩).elim

theorem fund_last_day (account : Account) (day : Nat) (positive : 0 < account.unitBooked) :
    fundBeforeRetirement .fullyFiscal account (day + 1) ⟨day, true, account.unitBooked⟩ =
      some ⟨account.personalCash, account.unitCash + account.unitBooked, 0⟩ :=
  (fund_some_iff ..).2 ⟨rfl, Nat.lt_succ_self day, rfl, positive, rfl, rfl⟩

theorem fund_retirement_day (funding : UnitFunding) (account : Account)
    (day : Nat) (sameLevelTreasury : Bool) (amount : Fen25) :
    fundBeforeRetirement funding account day ⟨day, sameLevelTreasury, amount⟩ = none :=
  (fund_none_iff ..).2 (Or.inr (Or.inl (Nat.le_refl day)))

theorem fund_conserves (funding : UnitFunding) (account result : Account)
    (retirementDay : Nat) (receipt : TreasuryReceipt)
    (funded : fundBeforeRetirement funding account retirementDay receipt = some result) :
    result.total = account.total ∧ result.personalCash = account.personalCash ∧
      result.unitCash = account.unitCash + account.unitBooked ∧ result.unitBooked = 0 := by
  obtain ⟨_, _, _, _, _, rfl⟩ := (fund_some_iff ..).1 funded
  simp [Account.total, Nat.add_assoc]

theorem fund_cannot_repeat (funding : UnitFunding) (account result : Account)
    (retirementDay : Nat) (receipt nextReceipt : TreasuryReceipt)
    (funded : fundBeforeRetirement funding account retirementDay receipt = some result) :
    fundBeforeRetirement funding result retirementDay nextReceipt = none := by
  have cleared := (fund_conserves _ _ _ _ _ funded).2.2.2
  exact (fund_none_iff ..).2 (Or.inr (Or.inr (Or.inr (Or.inl cleared))))

def exampleBaseFen : Nat := 1_000_000

theorem ten_thousand_yuan_postings :
    post .fullyFiscal exampleBaseFen =
      ⟨40_000 * fenDenominator, 0, 80_000 * fenDenominator⟩ ∧
    post .notFullyFiscal exampleBaseFen =
      ⟨40_000 * fenDenominator, 80_000 * fenDenominator, 0⟩ := by decide

end CnLaw.Semantics.OccupationalAnnuity
