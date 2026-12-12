import CnLaw.Kernel.Basic

/-!
《城乡养老保险制度衔接暂行办法》（人社部发〔2014〕17号）第5–7条。
转入方向及两种制度已核定的缴费月由外部给定。不判定退休资格、领取地或待遇额。
按人社厅发〔2014〕25号附件2《经办规程（试行）》第8条，清退以年度本金的
1/12乘实际重叠月数。不假定任何入账舍入规则。
-/

namespace CnLaw.Semantics.PensionSystemTransition

inductive Direction where
  | toEmployee
  | toResident
  deriving DecidableEq, Repr

/-- 公历年及当年月序（0 = 一月，11 = 十二月）。 -/
abbrev Month := Nat × Fin 12

structure ResidentYear where
  year : Nat
  paid : List (Fin 12)
  personalPrincipalFen : Nat
  collectivePrincipalFen : Nat
  deriving Repr

def ResidentYear.months (r : ResidentYear) : List Month :=
  r.paid.map (r.year, ·)

def ResidentYear.overlap (r : ResidentYear) (employee : List Month) : List Month :=
  r.months.filter employee.contains

structure Ledger where
  employee : List Month
  resident : List ResidentYear
  employeeBalanceFen : Nat
  residentBalanceFen : Nat
  deriving Repr

def Ledger.residentMonths (l : Ledger) : List Month :=
  l.resident.flatMap ResidentYear.months

/-- 第7条留在居保来源下的缴费月。两边是否重叠取决于完整公历年月。 -/
def Ledger.residentOnly (l : Ledger) : List Month :=
  l.residentMonths.filter (fun m => !l.employee.contains m)

/-- 第5–6条的缴费月归属。居转职不合并或折算居保缴费月。 -/
def credited (d : Direction) (l : Ledger) : List Month :=
  match d with
  | .toEmployee => l.employee
  | .toResident => l.employee ++ l.residentOnly

/-- 第5–6条的转出方个人账户全额划转（清退前，单位为分）。 -/
def transferredFen (d : Direction) (l : Ledger) : Nat :=
  match d with
  | .toEmployee => l.residentBalanceFen
  | .toResident => l.employeeBalanceFen

def destinationBeforeFen (d : Direction) (l : Ledger) : Nat :=
  match d with
  | .toEmployee => l.employeeBalanceFen
  | .toResident => l.residentBalanceFen

/-- 金额的共同单位是十二分之一分。年度本金（分）乘重叠月数即精确分子。 -/
def ResidentYear.personalRefundTwelfths (r : ResidentYear) (employee : List Month) : Nat :=
  r.personalPrincipalFen * (r.overlap employee).length

def ResidentYear.collectiveRefundTwelfths (r : ResidentYear) (employee : List Month) : Nat :=
  r.collectivePrincipalFen * (r.overlap employee).length

def Ledger.personalRefundTwelfths (l : Ledger) : Nat :=
  (l.resident.map (·.personalRefundTwelfths l.employee)).sum

def Ledger.collectiveRefundTwelfths (l : Ledger) : Nat :=
  (l.resident.map (·.collectiveRefundTwelfths l.employee)).sum

def Ledger.refundTwelfths (l : Ledger) : Nat :=
  l.personalRefundTwelfths + l.collectiveRefundTwelfths

/-- 去重月册，每个有缴费月的居保年度只计一组本金。 -/
def Ledger.MonthsValid (l : Ledger) : Prop :=
  l.employee.Nodup ∧ l.residentMonths.Nodup ∧ (l.resident.map (·.year)).Nodup ∧
  [] ∉ (l.resident.map (·.paid))

instance (l : Ledger) : Decidable l.MonthsValid :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- 清退有足额居保资金，不能以职保储存额填补。 -/
def Ledger.Valid (l : Ledger) : Prop :=
  l.MonthsValid ∧ l.refundTwelfths ≤ 12 * l.residentBalanceFen

instance (l : Ledger) : Decidable l.Valid :=
  inferInstanceAs (Decidable (_ ∧ _))

structure Settlement where
  transferredFen : Nat
  credited : List Month
  personalRefundTwelfths : Nat
  collectiveRefundTwelfths : Nat
  destinationAfterTwelfths : Nat
  deriving DecidableEq, Repr

/-- 划转、月数与清退分列；最终账户数值仅为未舍入的算术对账结果。 -/
def settle (d : Direction) (l : Ledger) : Option Settlement :=
  if l.Valid then
    some ⟨transferredFen d l, credited d l, l.personalRefundTwelfths, l.collectiveRefundTwelfths,
      12 * (transferredFen d l + destinationBeforeFen d l) - l.refundTwelfths⟩
  else none

theorem settle_none_iff (d : Direction) (l : Ledger) : settle d l = none ↔ ¬l.Valid := by
  by_cases h : l.Valid <;> simp [settle, h]

theorem settle_some_iff (d : Direction) (l : Ledger) (s : Settlement) :
    settle d l = some s ↔ l.Valid ∧
    ⟨transferredFen d l, credited d l, l.personalRefundTwelfths, l.collectiveRefundTwelfths,
      12 * (transferredFen d l + destinationBeforeFen d l) - l.refundTwelfths⟩ = s := by
  by_cases h : l.Valid <;> simp [settle, h]

theorem to_employee_keeps_months_and_transfers_balance (l : Ledger) :
    credited .toEmployee l = l.employee ∧ transferredFen .toEmployee l = l.residentBalanceFen :=
  ⟨rfl, rfl⟩

theorem to_resident_combines_months_and_transfers_balance (l : Ledger) :
    (credited .toResident l).length = l.employee.length + l.residentOnly.length ∧
      transferredFen .toResident l = l.employeeBalanceFen :=
  ⟨List.length_append, rfl⟩

theorem resident_only_iff (l : Ledger) (m : Month) :
    m ∈ l.residentOnly ↔ m ∈ l.residentMonths ∧ m ∉ l.employee := by
  simp [Ledger.residentOnly, List.mem_filter]

theorem to_resident_month_iff (l : Ledger) (m : Month) :
    m ∈ credited .toResident l ↔ m ∈ l.employee ∨ m ∈ l.residentMonths := by
  simp only [credited, List.mem_append, resident_only_iff]
  by_cases h : m ∈ l.employee <;> simp [h]

theorem credited_nodup (d : Direction) (l : Ledger) (h : l.Valid) :
    (credited d l).Nodup := by
  cases d with
  | toEmployee => exact h.1.1
  | toResident =>
    apply List.nodup_append.mpr
    refine ⟨h.1.1, ?_, ?_⟩
    · exact List.Pairwise.filter _ h.1.2.1
    · intro a ha b hb hab
      exact (resident_only_iff l b).mp hb |>.2 (hab ▸ ha)

theorem overlap_iff (r : ResidentYear) (employee : List Month) (m : Month) :
    m ∈ r.overlap employee ↔ m ∈ r.months ∧ m ∈ employee := by
  simp [ResidentYear.overlap, List.mem_filter]

theorem refund_eq_annual_formula (l : Ledger) :
    l.refundTwelfths = (l.resident.map (fun r =>
      (r.personalPrincipalFen + r.collectivePrincipalFen) * (r.overlap l.employee).length)).sum := by
  unfold Ledger.refundTwelfths Ledger.personalRefundTwelfths Ledger.collectiveRefundTwelfths
  induction l.resident with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, ResidentYear.personalRefundTwelfths,
      ResidentYear.collectiveRefundTwelfths, Nat.add_mul] at *
    omega

private theorem sum_map_zero {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem no_overlap_no_refund (l : Ledger)
    (h : ∀ m ∈ l.residentMonths, m ∉ l.employee) :
    l.personalRefundTwelfths = 0 ∧ l.collectiveRefundTwelfths = 0 := by
  have empty (r : ResidentYear) (hr : r ∈ l.resident) : r.overlap l.employee = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m hm he
    exact h m (List.mem_flatMap.mpr ⟨r, hr, hm⟩) (List.contains_iff_mem.mp he)
  constructor
  · unfold Ledger.personalRefundTwelfths
    have hz : ∀ r ∈ l.resident, r.personalRefundTwelfths l.employee = 0 := by
      intro r hr
      simp [ResidentYear.personalRefundTwelfths, empty r hr]
    exact sum_map_zero _ _ hz
  · unfold Ledger.collectiveRefundTwelfths
    have hz : ∀ r ∈ l.resident, r.collectiveRefundTwelfths l.employee = 0 := by
      intro r hr
      simp [ResidentYear.collectiveRefundTwelfths, empty r hr]
    exact sum_map_zero _ _ hz

theorem insufficient_resident_balance_rejected (d : Direction) (l : Ledger)
    (h : 12 * l.residentBalanceFen < l.refundTwelfths) : settle d l = none :=
  (settle_none_iff d l).mpr fun hv => (Nat.not_le_of_lt h) hv.2

theorem exact_resident_balance_accepted (d : Direction) (l : Ledger)
    (hm : l.MonthsValid) (h : l.refundTwelfths = 12 * l.residentBalanceFen) :
    settle d l = some ⟨transferredFen d l, credited d l, l.personalRefundTwelfths,
      l.collectiveRefundTwelfths, 12 * l.employeeBalanceFen⟩ := by
  apply (settle_some_iff d l _).mpr
  refine ⟨⟨hm, Nat.le_of_eq h⟩, ?_⟩
  have hb : 12 * (transferredFen d l + destinationBeforeFen d l) - l.refundTwelfths =
      12 * l.employeeBalanceFen := by
    rw [h]
    cases d <;> simp only [transferredFen, destinationBeforeFen] <;> omega
  rw [hb]

theorem empty_ledgers (d : Direction) (e r : Nat) :
    settle d ⟨[], [], e, r⟩ =
      some ⟨transferredFen d ⟨[], [], e, r⟩, [], 0, 0, 12 * (e + r)⟩ := by
  cases d <;> simp [settle, Ledger.Valid, Ledger.MonthsValid, Ledger.residentMonths, Ledger.residentOnly,
    Ledger.refundTwelfths, Ledger.personalRefundTwelfths, Ledger.collectiveRefundTwelfths,
    credited, transferredFen, destinationBeforeFen, Nat.add_comm]

theorem one_overlap_exact_twelfths (r : ResidentYear) (employee : List Month)
    (h : (r.overlap employee).length = 1) :
    r.personalRefundTwelfths employee = r.personalPrincipalFen ∧
    r.collectiveRefundTwelfths employee = r.collectivePrincipalFen := by
  simp [ResidentYear.personalRefundTwelfths, ResidentYear.collectiveRefundTwelfths, h]

theorem twelve_overlaps_refund_full_principal (r : ResidentYear) (employee : List Month)
    (h : (r.overlap employee).length = 12) :
    r.personalRefundTwelfths employee = 12 * r.personalPrincipalFen ∧
    r.collectiveRefundTwelfths employee = 12 * r.collectivePrincipalFen := by
  simp [ResidentYear.personalRefundTwelfths, ResidentYear.collectiveRefundTwelfths, h, Nat.mul_comm]

theorem settlement_conserves (d : Direction) (l : Ledger) (s : Settlement)
    (h : settle d l = some s) :
    s.destinationAfterTwelfths + s.personalRefundTwelfths + s.collectiveRefundTwelfths =
      12 * (l.employeeBalanceFen + l.residentBalanceFen) := by
  obtain ⟨hv, rfl⟩ := (settle_some_iff d l s).mp h
  have hb := hv.2
  unfold Ledger.refundTwelfths at hb
  cases d <;> simp only [transferredFen, destinationBeforeFen, Ledger.refundTwelfths] <;> omega

/-- 六个居保月中三、四月与职保重叠；九月只有职保缴费。 -/
def sixMonthLedger : Ledger :=
  ⟨[(2024, 2), (2024, 3), (2024, 8)], [⟨2024, [0, 1, 2, 3, 4, 5], 12000, 3600⟩], 50000, 20000⟩

theorem six_months_to_resident :
    settle .toResident sixMonthLedger =
      some ⟨50000, [(2024, 2), (2024, 3), (2024, 8), (2024, 0), (2024, 1), (2024, 4), (2024, 5)],
        12 * 2000, 12 * 600, 12 * 67400⟩ := by decide

theorem six_months_to_employee :
    settle .toEmployee sixMonthLedger =
      some ⟨20000, [(2024, 2), (2024, 3), (2024, 8)], 12 * 2000, 12 * 600, 12 * 67400⟩ := by decide

-- 同月不同年不交叉匹配；两年度分别用本年度本金计算后相加。
example : settle .toResident
    ⟨[(2024, 0), (2025, 1)], [⟨2024, [0, 1], 120, 0⟩, ⟨2025, [1], 1, 120⟩], 0, 241⟩ =
    some ⟨0, [(2024, 0), (2025, 1), (2024, 1)], 121, 120, 12 * 241 - 241⟩ := by decide

-- 重复录入同一居民年度不能用来清退两次，即使两条的月份不重叠。
example : settle .toEmployee
    ⟨[(2024, 0)], [⟨2024, [0], 120, 0⟩, ⟨2024, [1], 120, 0⟩], 0, 240⟩ = none := by decide

-- 同一个一分钱清退，居保余额恰好够时成功，少一分钱时不能从职保余额补。
example : let l : Ledger := ⟨[(2024, 0)], [⟨2024, [0], 12, 0⟩], 2, 1⟩
    settle .toEmployee l = some ⟨1, [(2024, 0)], 12, 0, 24⟩ ∧
    settle .toEmployee { l with residentBalanceFen := 0 } = none := by decide

end CnLaw.Semantics.PensionSystemTransition
