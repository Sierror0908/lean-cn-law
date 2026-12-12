import CnLaw.Kernel.Organization

/-!
《全国社会保障基金境内投资管理办法》（财政部、人力资源社会保障部令第117号）
第23–25、31–33、59条。限第2条境内投资的候选机构核验。
https://tfs.mof.gov.cn/caizhengbuling/202612/t20261207_4006050.htm
-/
namespace CnLaw.Semantics.NssfAdmission

open CnLaw.DatedReference CnLaw.Organization

inductive Role where
  | manager | custodian
  deriving DecidableEq, Repr

/-- 同一候选机构的已核金额（分）、已满年数及可待核的定性事实。
重大行政处罚条件由外部按适用口径核实，不自行推算其回溯期。 -/
structure Candidate where
  paidFen : Nat
  netFen : Int
  domesticSecuritiesManagementYears : Nat
  -- 第25条第4、5项及第33条第3、4项
  goodReputation : FactStatus
  noMajorBreachLastFiveYears : FactStatus
  noMajorFinancialRegulatorPenalty : FactStatus
  soundGovernance : FactStatus
  riskManagement : FactStatus
  internalControls : FactStatus
  -- 第23、25条
  professionalInvestmentManager : FactStatus
  registeredInChina : FactStatus
  regulatorApprovedEstablishment : FactStatus
  managementQualification : FactStatus
  independentLegalPerson : FactStatus
  prudentManagement : FactStatus
  compliantOperations : FactStatus
  goodManagementPerformance : FactStatus
  goodFinancialCondition : FactStatus
  -- 第31、33条
  commercialBankOrOtherFinancialInstitution : FactStatus
  professionalCustody : FactStatus
  sufficientDedicatedSkilledStaff : FactStatus
  extensiveCustodyExperience : FactStatus
  safeEfficientClearingAndDelivery : FactStatus
  goodITServiceAndSupport : FactStatus

def facts (c : Candidate) (r : Role) : List FactStatus :=
  [c.goodReputation, c.noMajorBreachLastFiveYears, c.noMajorFinancialRegulatorPenalty,
   c.soundGovernance, c.riskManagement, c.internalControls] ++
    match r with
    | .manager =>
      [c.professionalInvestmentManager, c.registeredInChina, c.regulatorApprovedEstablishment,
       c.managementQualification, c.independentLegalPerson, c.prudentManagement,
       c.compliantOperations, c.goodManagementPerformance, c.goodFinancialCondition]
    | .custodian =>
      [c.commercialBankOrOtherFinancialInstitution, c.professionalCustody,
       c.sufficientDedicatedSkilledStaff, c.extensiveCustodyExperience,
       c.safeEfficientClearingAndDelivery, c.goodITServiceAndSupport]

def thresholds (c : Candidate) : Role → Bool
  | .manager => decide (10_000_000_000 ≤ c.paidFen ∧ 100_000_000_000 ≤ c.netFen ∧
                         5 ≤ c.domesticSecuritiesManagementYears)
  | .custodian => decide (800_000_000_000 ≤ c.paidFen)

/-- 已校验的 YYYYMMDD。施行前不套用本令；施行后仅核条件，第24、32条选聘另行决定。 -/
def screen (d : Day) (c : Candidate) (r : Role) : Option FactStatus :=
  if d < 20270101 then none
  else if thresholds c r then some (FactStatus.all (facts c r)) else some .negated

theorem outside_iff (d : Day) (c : Candidate) (r : Role) :
    screen d c r = none ↔ d < 20270101 := by
  unfold screen
  split <;> simp_all <;> split <;> simp_all

theorem pass_iff (d : Day) (c : Candidate) (r : Role) :
    screen d c r = some .established ↔ 20270101 ≤ d ∧ thresholds c r = true ∧
      ∀ f ∈ facts c r, f = .established := by
  by_cases h : d < 20270101
  · simp [screen, h, Nat.not_le.mpr h]
  · cases ht : thresholds c r <;>
      simp [screen, h, Nat.le_of_not_lt h, ht, FactStatus.all_eq_established_iff]

private theorem all_negated (xs : List FactStatus) :
    FactStatus.all xs = .negated ↔ .negated ∈ xs := by
  induction xs with
  | nil => simp [FactStatus.all]
  | cons x xs ih =>
    simp only [FactStatus.all, List.mem_cons, ← ih]
    cases x <;> cases FactStatus.all xs <;> decide

theorem fail_iff (d : Day) (c : Candidate) (r : Role) :
    screen d c r = some .negated ↔ 20270101 ≤ d ∧
      (thresholds c r = false ∨ .negated ∈ facts c r) := by
  by_cases h : d < 20270101
  · simp [screen, h, Nat.not_le.mpr h]
  · cases ht : thresholds c r <;> simp [screen, h, Nat.le_of_not_lt h, ht, all_negated]

theorem pending_iff (d : Day) (c : Candidate) (r : Role) :
    screen d c r = some .undetermined ↔ 20270101 ≤ d ∧ thresholds c r = true ∧
      .negated ∉ facts c r ∧ .undetermined ∈ facts c r := by
  have aux (xs : List FactStatus) : FactStatus.all xs = .undetermined ↔
      .negated ∉ xs ∧ .undetermined ∈ xs := by
    induction xs with
    | nil => simp [FactStatus.all]
    | cons x xs ih =>
      simp only [FactStatus.all, List.mem_cons, ← all_negated xs]
      rw [← all_negated xs] at ih
      cases x <;> cases e : FactStatus.all xs <;> simp [FactStatus.and, e] at ih ⊢ <;> grind
  by_cases h : d < 20270101
  · simp [screen, h, Nat.not_le.mpr h]
  · cases ht : thresholds c r <;> simp [screen, h, Nat.le_of_not_lt h, ht, aux]

theorem compliance_veto (d : Day) (c : Candidate) (r : Role) (hd : 20270101 ≤ d)
    (h : c.noMajorBreachLastFiveYears = .negated ∨
         c.noMajorFinancialRegulatorPenalty = .negated) :
    screen d c r = some .negated := by
  apply (fail_iff ..).mpr
  refine ⟨hd, Or.inr ?_⟩
  rcases h with h | h <;> simp [facts, h]

theorem manager_shortfall (d : Day) (c : Candidate) (hd : 20270101 ≤ d)
    (h : c.paidFen ≤ 9_999_999_999 ∨ c.netFen ≤ 99_999_999_999 ∨
         c.domesticSecuritiesManagementYears ≤ 4) :
    screen d c .manager = some .negated := by
  apply (fail_iff ..).mpr
  refine ⟨hd, Or.inl ?_⟩
  simp only [thresholds, decide_eq_false_iff_not]
  omega

theorem custodian_boundary (d : Day) (c : Candidate) (hd : 20270101 ≤ d)
    (ok : ∀ f ∈ facts c .custodian, f = .established) :
    screen d c .custodian =
      some (if c.paidFen ≤ 799_999_999_999 then .negated else .established) := by
  simp [screen, Nat.not_lt.mpr hd, thresholds, (FactStatus.all_eq_established_iff _).mpr ok]
  split <;> split <;> first | rfl | omega

theorem custodian_shortfall (d : Day) (c : Candidate) (hd : 20270101 ≤ d)
    (h : c.paidFen < 800_000_000_000) :
    screen d c .custodian = some .negated := by
  exact (fail_iff ..).mpr ⟨hd, Or.inl (by simp [thresholds, h])⟩

/-- 其余定性条件均满足时，管理人通过且托管人不通过的充要条件。 -/
theorem manager_only_band (d : Day) (c : Candidate)
    (ok : ∀ r, FactStatus.all (facts c r) = .established) :
    (screen d c .manager = some .established ∧ screen d c .custodian = some .negated) ↔
    20270101 ≤ d ∧ 10_000_000_000 ≤ c.paidFen ∧ c.paidFen < 800_000_000_000 ∧
      100_000_000_000 ≤ c.netFen ∧ 5 ≤ c.domesticSecuritiesManagementYears := by
  simp only [pass_iff, fail_iff, ← FactStatus.all_eq_established_iff, ← all_negated, ok]
  simp [thresholds]
  grind

/-- 固定托管资本与定性证据后，管理人专属的两个指标不影响托管筛选。 -/
theorem custodian_independent (d : Day) (c : Candidate) (net : Int) (years : Nat) :
    screen d { c with netFen := net, domesticSecuritiesManagementYears := years } .custodian =
      screen d c .custodian := rfl

private def sample : Candidate where
  paidFen := 10_000_000_000
  netFen := 100_000_000_000
  domesticSecuritiesManagementYears := 5
  goodReputation := .established
  noMajorBreachLastFiveYears := .established
  noMajorFinancialRegulatorPenalty := .established
  soundGovernance := .established
  riskManagement := .established
  internalControls := .established
  professionalInvestmentManager := .established
  registeredInChina := .established
  regulatorApprovedEstablishment := .established
  managementQualification := .established
  independentLegalPerson := .established
  prudentManagement := .established
  compliantOperations := .established
  goodManagementPerformance := .established
  goodFinancialCondition := .established
  commercialBankOrOtherFinancialInstitution := .established
  professionalCustody := .established
  sufficientDedicatedSkilledStaff := .established
  extensiveCustodyExperience := .established
  safeEfficientClearingAndDelivery := .established
  goodITServiceAndSupport := .established

example : screen 20261231 sample .manager = none ∧
    screen 20270101 sample .manager = some .established ∧
    screen 20270101 sample .custodian = some .negated ∧
    screen 20270101 { sample with paidFen := 800_000_000_000 } .custodian = some .established ∧
    screen 20270101 { sample with noMajorFinancialRegulatorPenalty := .undetermined }
      .manager = some .undetermined := by decide

def demoOutput : IO Unit := do
  IO.println s!"全国社保基金候选条件（2027-01-01，实缴1亿元、净资产10亿元、境内证券投资管理满5年，其余条件满足）"
  IO.println s!"  管理人 {repr (screen 20270101 sample .manager)}，托管人 {repr (screen 20270101 sample .custodian)}"

end CnLaw.Semantics.NssfAdmission
