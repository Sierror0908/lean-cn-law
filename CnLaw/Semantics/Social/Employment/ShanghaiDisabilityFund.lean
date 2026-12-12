import CnLaw.Kernel.Interpretation

/-!
# 上海残疾人就业保障金：2025 年度征缴（#223）

区分适用主体与年度、参保人数取整、残联核定就业人月、免征线和分档公式。
金额以分为单位并保留精确分数。核定减免、集中就业单位和系统取舍精度另行处理。
-/

namespace CnLaw.Semantics.ShanghaiDisabilityFund

open CnLaw.Interpretation

/-- 非负人数四舍五入。申报入口要求参保月数介于 1 和 12 之间。 -/
def roundedHeadcount (insuredMonths employeePersonMonths : Nat) : Nat :=
  (2 * employeePersonMonths + insuredMonths) / (2 * insuredMonths)

/-- 非空年度跨出 30 人免征线，等价于未取整均值达到 30.5。 -/
theorem smallEnterpriseThreshold (months total : Nat) (h : 0 < months) :
    roundedHeadcount months total ≤ 30 ↔ 2 * total < 61 * months := by
  have bound := Nat.div_lt_iff_lt_mul (x := 2 * total + months) (y := 31)
    (by omega : 0 < 2 * months)
  unfold roundedHeadcount
  omega

structure ExactFee where
  numeratorFen : Nat
  denominator : Nat
  deriving DecidableEq, Repr

def ExactFee.isExactly (fee : ExactFee) (fen : Nat) : Prop :=
  fee.numeratorFen = fen * fee.denominator

instance (fee : ExactFee) (fen : Nat) : Decidable (fee.isExactly fen) :=
  inferInstanceAs (Decidable (fee.numeratorFen = fen * fee.denominator))

def zeroFee : ExactFee := ⟨0, 1⟩

/-- 加权就业人月采用残联核定值，基数采用已核定的社保缴费基数和。 -/
structure Case where
  assessmentYear : Nat
  confirmedOrdinaryShanghaiEnterprise : Bool
  insuredMonths : Nat
  employeePersonMonths : Nat
  recognizedDisabilityPersonMonths : Option Nat
  collectionBaseFen : Nat
  deriving DecidableEq, Repr

private def preferentialBasis : AuthorityBasis :=
  ⟨.adminNormative, "财政部关于延续实施残疾人就业保障金优惠政策的公告",
    "财政部公告2023年第8号", some 20230101, some 20280101,
    "三十人免征及两档减缴；上海 2025 年度于 2026 年申报"⟩

/-- 试点覆盖 2026 年内自该年度征收开始之日起的普通申报。 -/
def inScope (filingDay : Nat) (c : Case) : Bool :=
  preferentialBasis.activeOn filingDay &&
    decide (20260819 ≤ filingDay ∧ filingDay < 20270101) &&
    c.confirmedOrdinaryShanghaiEnterprise && decide (c.assessmentYear = 2025) &&
    decide (0 < c.insuredMonths ∧ c.insuredMonths ≤ 12)

/-- 给定就业比例分母所用的总人月，按第八条及分档优惠计算。 -/
private def feeForPersonMonths (denominator creditedMonths baseFen : Nat) : ExactFee :=
  if denominator = 0 ∨ 3 * denominator ≤ 200 * creditedMonths then zeroFee
  else
    let rate := if 100 * creditedMonths < denominator then 9 else 5
    ⟨(3 * denominator - 200 * creditedMonths) * baseFen * rate, 200 * denominator * 10⟩

/-- 主模型用申报表的取整人数。总人月等于参保月数与取整人数之积。 -/
def nonExemptFee (insuredMonths headcount creditedMonths baseFen : Nat) : ExactFee :=
  feeForPersonMonths (insuredMonths * headcount) creditedMonths baseFen

/-- 第十项免征独立于就业认证。越域或非免征支路中就业数据未核定时返回待核。 -/
def assess (filingDay : Nat) (c : Case) : Option ExactFee := do
  if !(inScope filingDay c) then none
  else
    let headcount := roundedHeadcount c.insuredMonths c.employeePersonMonths
    if headcount ≤ 30 then some zeroFee
    else
      let credited ← c.recognizedDisabilityPersonMonths
      some (nonExemptFee c.insuredMonths headcount credited c.collectionBaseFen)

theorem exemption_independent_of_disability_certification (day : Nat) (c : Case)
    (hs : inScope day c = true)
    (hsize : roundedHeadcount c.insuredMonths c.employeePersonMonths ≤ 30)
    (credits : Option Nat) :
    assess day { c with recognizedDisabilityPersonMonths := credits } = some zeroFee := by
  have hscope : inScope day { c with recognizedDisabilityPersonMonths := credits } = true := hs
  simp [assess, hscope, hsize]

theorem nonExempt_unconfirmed_stays_open (day : Nat) (c : Case)
    (hsize : 30 < roundedHeadcount c.insuredMonths c.employeePersonMonths)
    (hc : c.recognizedDisabilityPersonMonths = none) :
    assess day c = none := by
  simp [assess, Nat.not_le.mpr hsize, hc]

theorem positive_fee_below_required_ratio (months headcount credits baseFen : Nat)
    (hmonths : 0 < months) (hsize : 0 < headcount) (hbase : 0 < baseFen)
    (hbelow : 200 * credits < 3 * (months * headcount)) :
    0 < (nonExemptFee months headcount credits baseFen).numeratorFen := by
  have hmul : 0 < months * headcount := Nat.mul_pos hmonths hsize
  unfold nonExemptFee feeForPersonMonths
  simp only [Nat.ne_of_gt hmul, Nat.not_le.mpr hbelow, or_self, ite_false]
  split <;> apply Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt hbelow) hbase) <;> decide

private def caseAt (total : Nat) (credited : Option Nat) : Case :=
  ⟨2025, true, 12, total, credited, total * 930000⟩

/-- 同一位职工就业从两个月延至三个月，参保人月总数从 365 增至 366。 -/
theorem earlier_hire_crosses_exemption :
    (assess 20260819 (caseAt 365 (some 2))).any (fun fee => decide (fee.isExactly 0)) = true ∧
    (assess 20260819 (caseAt 366 (some 3))).any (fun fee => decide (fee.isExactly 2124630)) = true := by
  decide

/-- 固定 31 人和相同基数，残联核定三个人月后费用下降。 -/
theorem same_headcount_employment_credit :
    (assess 20260819 (caseAt 366 (some 0))).any (fun fee => decide (fee.isExactly 4595130)) = true ∧
    (assess 20260819 (caseAt 366 (some 3))).any (fun fee => decide (fee.isExactly 2124630)) = true := by
  decide

/-- 免征判断照用申报表人数。对照以未取整总人月为比例分母，仍由零升为正。 -/
theorem unrounded_ratio_comparison :
    (assess 20260819 (caseAt 365 (some 2))).any (fun fee => decide (fee.isExactly 0)) = true ∧
    (feeForPersonMonths 366 3 (366 * 930000)).isExactly 2084130 := by
  decide

theorem other_assessment_year_open (day : Nat) (c : Case)
    (hy : c.assessmentYear ≠ 2025) :
    assess day c = none := by
  simp [assess, inScope, hy]

end CnLaw.Semantics.ShanghaiDisabilityFund
