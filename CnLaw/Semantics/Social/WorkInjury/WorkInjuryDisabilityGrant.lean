import CnLaw.Generated.Social.WorkInjuryRegulationArticle37
import CnLaw.Generated.Social.WorkInjuryRegulationArticle64
import Std.Tactic

/-! 《工伤保险条例》2010 年修订文本，自 2011-01-01 施行。
仅计算第 37 条第（一）项的基金一次性伤残补助金。工伤及等级鉴定由外部核定。
两项输入均为月额（分），输出以 1/5 分为单位，不预设经办舍入规则。 -/

namespace CnLaw.Semantics.WorkInjuryDisabilityGrant

theorem source_paths :
    Generated.WorkInjuryRegulationArticle37.sec_37.hasPath [1, 1] = true ∧
    Generated.WorkInjuryRegulationArticle64.sec_64.hasPath [2] = true := by decide

inductive Grade where
  | seven | eight | nine | ten
  deriving DecidableEq, Repr

def Grade.number : Grade → Nat
  | .seven => 7
  | .eight => 8
  | .nine => 9
  | .ten => 10

def Grade.months : Grade → Nat
  | .seven => 13
  | .eight => 11
  | .nine => 9
  | .ten => 7

/-- 第 64 条第 2 款。w 为事故伤害或患职业病前 12 个月平均月缴费工资，
a 为统筹地区职工平均工资的月额。 -/
def baseFifths (w a : Nat) : Nat := min (15 * a) (max (3 * a) (5 * w))

def grantFifths (g : Grade) (w a : Nat) : Nat := g.months * baseFifths w a

/-- 输入限于七至十级。任一事实缺失或工资数据为零时待核。 -/
def assess (grade : Option Grade) (wageFen areaFen : Option Nat) : Option Nat :=
  match grade, wageFen, areaFen with
  | some g, some w, some a =>
    if w = 0 ∨ a = 0 then none else some (grantFifths g w a)
  | _, _, _ => none

theorem pending_iff (g : Option Grade) (w a : Option Nat) :
    assess g w a = none ↔ g = none ∨ w = none ∨ a = none ∨ w = some 0 ∨ a = some 0 := by
  cases g <;> cases w <;> cases a <;> simp [assess]
  omega

theorem assessed (g : Grade) {w a : Nat} (hw : 0 < w) (ha : 0 < a) :
    assess (some g) (some w) (some a) = some (grantFifths g w a) := by
  simp [assess, Nat.ne_of_gt hw, Nat.ne_of_gt ha]

theorem floor_grant (g : Grade) {w a : Nat} (h : 5 * w ≤ 3 * a) :
    grantFifths g w a = g.months * (3 * a) := by
  unfold grantFifths baseFifths
  congr 1
  omega

theorem middle_grant (g : Grade) {w a : Nat} (lo : 3 * a ≤ 5 * w) (hi : w ≤ 3 * a) :
    grantFifths g w a = g.months * (5 * w) := by
  unfold grantFifths baseFifths
  congr 1
  omega

theorem capped_grant (g : Grade) {w a : Nat} (h : 3 * a ≤ w) :
    grantFifths g w a = g.months * (15 * a) := by
  unfold grantFifths baseFifths
  congr 1
  omega

theorem wage_monotone (g : Grade) (a : Nat) {w v : Nat} (h : w ≤ v) :
    grantFifths g w a ≤ grantFifths g v a := by
  apply Nat.mul_le_mul_left
  unfold baseFifths
  omega

theorem month_schedule :
    Grade.seven.months = 13 ∧ Grade.eight.months = 11 ∧
    Grade.nine.months = 9 ∧ Grade.ten.months = 7 := by decide

theorem grade_strict {g k : Grade} (h : g.number < k.number) (w : Nat) {a : Nat}
    (ha : 0 < a) : grantFifths k w a < grantFifths g w a := by
  have hm : k.months < g.months := by
    cases g <;> cases k <;> simp [Grade.number, Grade.months] at *
  apply Nat.mul_lt_mul_of_pos_right hm
  unfold baseFifths
  omega

theorem one_fen (g : Grade) {a : Nat} (ha : 2 ≤ a) :
    assess (some g) (some 1) (some a) = some (g.months * (3 * a)) := by
  rw [assessed g (by decide) (by omega), floor_grant g (by omega)]

theorem acceptance :
    assess (some .ten) (some 400000) (some 1000000) = some (5 * 4200000) ∧
    assess (some .ten) (some 600000) (some 1000000) = some (5 * 4200000) ∧
    assess (some .ten) (some 1000000) (some 1000000) = some (5 * 7000000) ∧
    assess (some .ten) (some 3000000) (some 1000000) = some (5 * 21000000) ∧
    assess (some .ten) (some 3500000) (some 1000000) = some (5 * 21000000) ∧
    assess (some .ten) (some 1) (some 2) = some 42 := by decide

end CnLaw.Semantics.WorkInjuryDisabilityGrant
