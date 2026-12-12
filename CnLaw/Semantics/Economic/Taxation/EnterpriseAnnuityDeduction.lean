import Init.Omega

/-!
# 企业年金个人缴费的当期税前扣除

财税〔2013〕103号第一条第2、3项（个人部分）及第4项第一段，2014-01-01 起执行。
https://fgk.chinatax.gov.cn/zcfgk/c102416/c5204162/content.html

仅处理已确认符合国家政策的企业年金个人缴费。本人上一年度月平均工资按国家统计局
规定列入工资总额统计的项目计算。城市均资取职工工作地所在设区城市上一年度职工
月平均工资，要求提供正数，不以零代替缺失统计。所有输入均以分计。
-/

namespace CnLaw.Semantics.EnterpriseAnnuityDeduction

structure Wages where
  city : Nat
  personal : Nat
  cityPositive : 0 < city

/-- 第4项第一段，超过城市均资三倍的部分不进入计税基数。 -/
def base (w : Wages) : Nat := min w.personal (3 * w.city)

/-- 4% = 1/25，两个金额均以 1/25 分计，不预设申报舍入规则。 -/
structure Split where
  deductible25 : Nat
  wages25 : Nat
  deriving Repr, DecidableEq

/-- 第2、3项。仅拆分当期个人缴费，超额并入当期工资、薪金所得。 -/
def split (w : Wages) (paid : Nat) : Split :=
  let allowed := min (25 * paid) (base w)
  ⟨allowed, 25 * paid - allowed⟩

theorem base_uncapped (w : Wages) (h : w.personal ≤ 3 * w.city) :
    base w = w.personal := Nat.min_eq_left h

theorem base_capped (w : Wages) (h : 3 * w.city ≤ w.personal) :
    base w = 3 * w.city := Nat.min_eq_right h

theorem base_one_fen (city : Nat) (h : 0 < city) :
    base ⟨city, 3 * city - 1, h⟩ = 3 * city - 1 ∧
    base ⟨city, 3 * city, h⟩ = 3 * city ∧
    base ⟨city, 3 * city + 1, h⟩ = 3 * city := by
  simp only [base]
  omega

theorem full_iff (w : Wages) (paid : Nat) :
    split w paid = ⟨25 * paid, 0⟩ ↔ 25 * paid ≤ base w := by
  simp only [split, Split.mk.injEq]
  omega

theorem excess (w : Wages) (paid : Nat) (h : base w < 25 * paid) :
    split w paid = ⟨base w, 25 * paid - base w⟩ := by
  simp [split, Nat.min_eq_right (Nat.le_of_lt h)]

theorem wages_positive_iff (w : Wages) (paid : Nat) :
    0 < (split w paid).wages25 ↔
      w.personal < 25 * paid ∨ 3 * w.city < 25 * paid := by
  simp only [split, base]
  omega

theorem conserved (w : Wages) (paid : Nat) :
    (split w paid).deductible25 + (split w paid).wages25 = 25 * paid := by
  simp only [split]
  omega

theorem zero_payment (w : Wages) : split w 0 = ⟨0, 0⟩ := by
  simp [split]

theorem zero_personal (w : Wages) (h : w.personal = 0) (paid : Nat) :
    split w paid = ⟨0, 25 * paid⟩ := by
  simp [split, base, h]

/-- 对任意基数，最后可全扣的整分和再多一分。余数为零时恰达限额。 -/
theorem first_excess_fen (w : Wages) :
    split w (base w / 25) = ⟨25 * (base w / 25), 0⟩ ∧
    split w (base w / 25 + 1) = ⟨base w, 25 - base w % 25⟩ := by
  simp only [split, Split.mk.injEq]
  omega

theorem example_amounts :
    let w : Wages := ⟨1000000, 4000000, by decide⟩
    base w = 3000000 ∧ split w 160000 = ⟨25 * 120000, 25 * 40000⟩ := by
  decide

end CnLaw.Semantics.EnterpriseAnnuityDeduction
