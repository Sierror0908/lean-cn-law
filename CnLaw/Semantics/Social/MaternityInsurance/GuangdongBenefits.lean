import CnLaw.Kernel.DatedReference

/-!
《广东省职工生育保险经办规程》第六、九、二十一、三十三条。
限广东生育事件，外部已核实身份、适用规则、连续缴费段及应付天数。
法源及范围见 docs/legal-mapping.md。
-/
namespace CnLaw.Semantics.GuangdongMaternity

open CnLaw.DatedReference

/-- 月份从 0（一月）起算，规程的两端均为月初。 -/
structure Month where
  year : Nat
  offset : Fin 12
  deriving DecidableEq, Repr

def Month.first (m : Month) : Day := m.year * 10000 + (m.offset.val + 1) * 100 + 1
def Month.serial (m : Month) : Nat := m.year * 12 + m.offset.val

def edition : Window :=
  ⟨{ instrument := "广东省职工生育保险经办规程", article := 33, paragraph := 1 },
    20240701, some 20270701⟩

/-- 首次按规定缴费月和停缴月。未停缴时 stop 为 none。 -/
structure Contributions where
  start : Month
  stop : Option Month

def active (c : Contributions) (m : Month) : Bool :=
  decide (c.start.serial < m.serial) &&
    c.stop.all (fun s => decide (m.serial ≤ s.serial))

theorem active_iff (c : Contributions) (m : Month) :
    active c m = true ↔ c.start.serial + 1 ≤ m.serial ∧
      ∀ s, c.stop = some s → m.serial < s.serial + 1 := by
  cases c with
  | mk start stop => cases stop <;> simp [active, Nat.lt_succ_iff, Nat.succ_le_iff]

theorem start_excluded (c : Contributions) : active c c.start = false := by
  simp [active]

theorem stop_included (start stop : Month) (h : start.serial < stop.serial) :
    active ⟨start, some stop⟩ stop = true := by simp [active, h]

theorem after_stop (start stop m : Month) (h : stop.serial < m.serial) :
    active ⟨start, some stop⟩ m = false := by simp [active, Nat.not_le.mpr h]

/-- 生育时的身份。领金者以当时职工医保参保地为键。 -/
inductive Role where
  | recipient (healthArea : Nat)
  | employee (employer : Nat) (newThisYear : Bool)
  | medicalOnly
  deriving DecidableEq, Repr

/-- 各查询按地区或单位编号、自然年索引。缺数据不回退到其他来源。 -/
structure Records where
  urbanFullScopeFen : Nat → Nat → Option Nat
  /-- 上一自然年度各月缴费工资之和（分）、各月参保职工数之和。 -/
  payroll : Nat → Nat → Option (Nat × Nat)
  /-- 本年度新参保单位已核定的本年度月平均工资（分）。 -/
  newEmployerFen : Nat → Nat → Option Nat

def average (total count : Nat) : Option Rat :=
  if total = 0 ∨ count = 0 then none else some ((total : Rat) / count)

def base (r : Records) (y : Nat) : Role → Option Rat
  | .recipient area => (r.urbanFullScopeFen area (y - 2)).bind (average · 1)
  | .employee id false => (r.payroll id (y - 1)).bind (fun p => average p.1 p.2)
  | .employee id true => (r.newEmployerFen id y).bind (average · 1)
  | .medicalOnly => none

/-- 以分为单位，保留分以下的有理数。none 表示本模型不出金额。 -/
def allowance (r : Records) (m : Month) (c : Contributions) (role : Role)
    (days : Nat) : Option Rat :=
  if edition.covers edition.target m.first && active c m && days > 0 then
    (base r m.year role).map (fun wage => wage / 30 * days)
  else none

theorem allowance_some_iff (r : Records) (m : Month) (c : Contributions) (role : Role)
    (days : Nat) (amount : Rat) :
    allowance r m c role days = some amount ↔
      (20240701 ≤ m.first ∧ m.first < 20270701) ∧ active c m = true ∧ 0 < days ∧
      ∃ wage, base r m.year role = some wage ∧ wage / 30 * days = amount := by
  simp [allowance, edition, Window.covers, Option.map_eq_some_iff, and_assoc]

theorem allowance_none_iff (r : Records) (m : Month) (c : Contributions) (role : Role)
    (days : Nat) :
    allowance r m c role days = none ↔
      m.first < 20240701 ∨ 20270701 ≤ m.first ∨ active c m = false ∨ days = 0 ∨
      base r m.year role = none := by
  cases h : active c m <;> simp [allowance, edition, Window.covers, h] <;> grind

theorem average_none_iff (total count : Nat) :
    average total count = none ↔ total = 0 ∨ count = 0 := by simp [average] <;> omega

theorem recipient_missing (r : Records) (m : Month) (c : Contributions) (area days : Nat)
    (h : r.urbanFullScopeFen area (m.year - 2) = none) :
    allowance r m c (.recipient area) days = none := by
  simp [allowance_none_iff, base, h]

/-- 只需该参保地上上年度一项相同，其他年度和任意单位记录均可改变。 -/
theorem recipient_independent (r s : Records) (m : Month) (c : Contributions) (area days : Nat)
    (h : r.urbanFullScopeFen area (m.year - 2) = s.urbanFullScopeFen area (m.year - 2)) :
    allowance r m c (.recipient area) days = allowance s m c (.recipient area) days := by
  simp [allowance, base, h]

theorem recipient_amount (r : Records) (m : Month) (c : Contributions) (area days fen : Nat)
    (hv : edition.covers edition.target m.first = true) (ha : active c m = true)
    (hd : 0 < days) (hw : 0 < fen)
    (h : r.urbanFullScopeFen area (m.year - 2) = some fen) :
    allowance r m c (.recipient area) days = some ((fen : Rat) / 30 * days) := by
  have unit : (fen : Rat) / 1 = fen := by
    simpa using (Rat.div_mul_cancel (a := (fen : Rat)) (b := 1) (by decide))
  simp [unit, allowance, hv, ha, hd, base, h, average, Nat.ne_of_gt hw]

theorem thirty_days (r : Records) (m : Month) (c : Contributions) (role : Role)
    (hv : edition.covers edition.target m.first = true) (ha : active c m = true) :
    allowance r m c role 30 = base r m.year role := by
  have cancel (w : Rat) : w / 30 * 30 = w := Rat.div_mul_cancel (by decide)
  cases h : base r m.year role <;> simp [allowance, hv, ha, h, cancel]

theorem employee_base (r : Records) (y id total count : Nat)
    (h : r.payroll id (y - 1) = some (total, count)) :
    base r y (.employee id false) = average total count := by simp [base, h]

theorem new_employer_base (r : Records) (y id fen : Nat)
    (h : r.newEmployerFen id y = some fen) :
    base r y (.employee id true) = average fen 1 := by simp [base, h]

theorem medical_only (r : Records) (m : Month) (c : Contributions) (days : Nat) :
    allowance r m c .medicalOnly days = none := by simp [allowance_none_iff, base]

private def sample : Records where
  urbanFullScopeFen
    | 1, 2024 => some 900000
    | 1, 2025 => some 960000
    | _, _ => none
  payroll
    | 2, 2025 => some (3000001, 3)
    | _, _ => none
  newEmployerFen
    | 3, 2026 => some 800000
    | _, _ => none

theorem examples_2026 :
    let pay := allowance sample ⟨2026, 0⟩ ⟨⟨2025, 11⟩, none⟩
    pay (.recipient 1) 30 = some 900000 ∧
    pay (.employee 2 false) 30 = some (3000001 / 3) ∧
    allowance sample ⟨2026, 1⟩ ⟨⟨2026, 0⟩, none⟩ (.employee 3 true) 30 = some 800000 := by decide +kernel

end CnLaw.Semantics.GuangdongMaternity
