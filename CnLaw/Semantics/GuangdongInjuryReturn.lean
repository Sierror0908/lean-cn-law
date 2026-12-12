import Std.Tactic

/-!
《广东省工伤保险条例》2019 年修正本（修正决定自 2019-07-01 施行）
https://rsj.gz.gov.cn/zcfg/flfg/content/post_9333933.html

第二十九条　一级至四级伤残职工户籍从单位所在地迁回原籍的，其伤残津贴可以由社会保险经办机构按照标准每半年发放一次。用人单位应当按照全省上年度职工月平均工资为基数发给六个月的安家补助费。所需交通费、住宿费、行李搬运费和伙食补助费等，由用人单位按照因公出差标准报销。

第六十四条第二款　用人单位所在地地级以上市职工月平均工资高于全省职工月平均工资的，计算相关工伤保险待遇使用的全省职工月平均工资按照该地级以上市职工月平均工资执行。

Conditional on an applicable, continuing disability allowance administered by the agency.
-/

namespace CnLaw.Semantics.GuangdongInjuryReturn

/-- Two findings about the same registration transfer. A move alone changes neither. -/
structure Transfer where
  fromEmployerLocality : Bool
  toPlaceOfOrigin : Bool

/-- Previous year's employee monthly averages in fen. Missing or zero data
leave the amount open, independently of the employer's duties. -/
def grantFen (province city : Option Nat) : Option Nat :=
  match province, city with
  | some (p + 1), some (c + 1) => some (6 * max (p + 1) (c + 1))
  | _, _ => none

inductive Schedule where
  | ordinary
  | agencySemiannual
  deriving DecidableEq, Repr

structure Effects where
  employerGrantDue : Bool
  employerReimbursesAtBusinessTravelRates : Bool
  agencyMayPaySemiannually : Bool
  deriving DecidableEq, Repr

/-- Grades outside 1–10 are invalid. False fields concern Article 29 alone. -/
def assess (grade : Nat) (t : Transfer) : Option Effects :=
  if grade = 0 ∨ 10 < grade then none
  else
    let applies := decide (grade ≤ 4) && t.fromEmployerLocality && t.toPlaceOfOrigin
    some ⟨applies, applies, applies⟩

def Effects.permits (e : Effects) (s : Schedule) : Bool :=
  match s with
  | .ordinary => true
  | .agencySemiannual => e.agencyMayPaySemiannually

theorem invalid_grade_iff (g : Nat) (t : Transfer) :
    assess g t = none ↔ g = 0 ∨ 10 < g := by
  simp [assess] <;> omega

theorem applies_iff (g : Nat) (t : Transfer) :
    assess g t = some ⟨true, true, true⟩ ↔
      1 ≤ g ∧ g ≤ 4 ∧ t.fromEmployerLocality ∧ t.toPlaceOfOrigin := by
  unfold assess
  rcases t with ⟨a, b⟩
  cases a <;> cases b <;> split <;> simp <;> omega

theorem outside_iff (g : Nat) (t : Transfer) :
    assess g t = some ⟨false, false, false⟩ ↔
      1 ≤ g ∧ g ≤ 10 ∧ (4 < g ∨ ¬t.fromEmployerLocality ∨ ¬t.toPlaceOfOrigin) := by
  unfold assess
  rcases t with ⟨a, b⟩
  cases a <;> cases b <;> split <;> simp <;> omega

theorem address_only (g : Nat) (lo : 1 ≤ g) (hi : g ≤ 10) :
    assess g ⟨false, false⟩ = some ⟨false, false, false⟩ :=
  (outside_iff ..).2 ⟨lo, hi, by simp⟩

theorem schedule_choice (g : Nat) (t : Transfer) (e : Effects)
    (h : assess g t = some e) :
    e.permits .ordinary = true ∧
    (e.permits .agencySemiannual = true ↔
      1 ≤ g ∧ g ≤ 4 ∧ t.fromEmployerLocality ∧ t.toPlaceOfOrigin) := by
  rw [← applies_iff, h]
  unfold assess at h
  split at h
  · contradiction
  · cases h
    simp [Effects.permits]

theorem pending_iff (p c : Option Nat) :
    grantFen p c = none ↔ p = none ∨ c = none ∨ p = some 0 ∨ c = some 0 := by
  cases p with
  | none => simp [grantFen]
  | some p =>
    cases c with
    | none => cases p <;> simp [grantFen]
    | some c => cases p <;> cases c <;> simp [grantFen]

theorem provincial_rate (p c : Nat) (hc : 0 < c) (h : c ≤ p) :
    grantFen (some p) (some c) = some (6 * p) := by
  cases p <;> cases c <;> try omega
  simp [grantFen, Nat.max_eq_left h]

theorem higher_city_rate (p c : Nat) (hp : 0 < p) (h : p < c) :
    grantFen (some p) (some c) = some (6 * c) := by
  cases p <;> cases c <;> try omega
  simp [grantFen, Nat.max_eq_right (Nat.le_of_lt h)]

theorem city_one_fen_above (p : Nat) (hp : 0 < p) :
    grantFen (some p) (some p) = some (6 * p) ∧
    grantFen (some p) (some (p + 1)) = some (6 * p + 6) := by
  exact ⟨provincial_rate p p hp (by omega), by
    rw [higher_city_rate p (p + 1) hp (by omega), Nat.mul_add, Nat.mul_one]⟩

/-- Read alongside assess to distinguish a pending amount from inapplicability. -/
def payableFen (g : Nat) (t : Transfer) (p c : Option Nat) : Option Nat :=
  if assess g t = some ⟨true, true, true⟩ then grantFen p c else none

theorem no_amount_iff (g : Nat) (t : Transfer) (p c : Option Nat) :
    payableFen g t p c = none ↔
      ¬(1 ≤ g ∧ g ≤ 4 ∧ t.fromEmployerLocality ∧ t.toPlaceOfOrigin) ∨
      p = none ∨ c = none ∨ p = some 0 ∨ c = some 0 := by
  rw [← applies_iff, ← pending_iff]
  unfold payableFen
  split <;> simp_all

theorem grade_four_return :
    assess 4 ⟨true, true⟩ = some ⟨true, true, true⟩ ∧
    payableFen 4 ⟨true, true⟩ (some 900000) (some 900000) = some 5400000 := by decide

end CnLaw.Semantics.GuangdongInjuryReturn
