import CnLaw.Kernel.Basic

/-!
《深圳市员工工资支付条例》第28条，2025年12月5日第四次修正公布施行。
https://www.sz.gov.cn/zfgb/2026/gb1402/content/post_12621646.html
第二十八条　非因员工原因造成用人单位停工、停产，自用人单位停工、停产之日起计算，未超过一个工资支付周期（最长三十日）的，用人单位应当按照正常工作时间支付工资。超过一个工资支付周期（最长三十日）的，可以根据员工提供的劳动，按照双方新约定的标准支付工资；用人单位没有安排员工工作的，应当按照不低于本市最低工资标准的百分之八十支付劳动者生活费，生活费发放至企业复工、复产或者解除劳动关系为止。
-/

namespace CnLaw.Semantics.ShenzhenStoppage

/-- 查询时已核实的事实。未安排工作分支限于没有另行提供劳动的情形。 -/
inductive Work where
  | unassigned
  | assigned (labourProvided newMutualTerms : Bool)
  deriving DecidableEq, Repr

inductive Rule where
  | normalHours
  | mayUseNewTerms
  | furtherAssessment
  | livingAllowance
  deriving DecidableEq, Repr

/-- 第2条范围、非因员工原因、尚未复工复产及劳动关系未解除均须确认。
停工首日为1。none 不裁断其他请求权（尤其第29条的过错与工伤例外）。 -/
def rule (covered nonEmployeeCause resumed released : Bool)
    (cycle day : Nat) (work : Work) : Option Rule :=
  if covered && nonEmployeeCause && !resumed && !released && cycle > 0 && day > 0 then
    if day ≤ min cycle 30 then some .normalHours
    else match work with
      | .unassigned => some .livingAllowance
      | .assigned true true => some .mayUseNewTerms
      | .assigned _ _ => some .furtherAssessment
  else none

theorem none_iff (c n r e : Bool) (p d : Nat) (w : Work) :
    rule c n r e p d w = none ↔
      c = false ∨ n = false ∨ r = true ∨ e = true ∨ p = 0 ∨ d = 0 := by
  unfold rule
  split
  · rename_i h
    simp at h
    split <;> try split
    all_goals simp_all <;> omega
  · simp_all <;> grind

theorem normal_iff (p d : Nat) (w : Work) :
    rule true true false false p d w = some .normalHours ↔
      0 < d ∧ d ≤ p ∧ d ≤ 30 := by
  simp [rule, Nat.le_min]
  split <;> simp <;> omega

theorem after_limit (p d : Nat) (hp : 0 < p) (hd : p < d ∨ 30 < d) (w : Work) :
    rule true true false false p d w = some (match w with
      | .unassigned => Rule.livingAllowance
      | .assigned true true => .mayUseNewTerms
      | .assigned _ _ => .furtherAssessment) := by
  have h : 0 < d := by omega
  have late : ¬ d ≤ min p 30 := by omega
  cases w with
  | unassigned => simp [rule, hp, h, late]
  | assigned a b => cases a <;> cases b <;> simp [rule, hp, h, late]

theorem allowance_iff (p d : Nat) (w : Work) :
    rule true true false false p d w = some .livingAllowance ↔
      0 < p ∧ (p < d ∨ 30 < d) ∧ w = .unassigned := by
  by_cases late : 0 < p ∧ (p < d ∨ 30 < d)
  · rw [after_limit p d late.1 late.2]
    cases w with
    | unassigned => simp [late.1, late.2]
    | assigned a b => cases a <;> cases b <;> simp
  · simp [rule, Nat.le_min]
    split <;> simp_all <;> omega

/-- 第37条全日制月标准，限完整适用生活费的月份。以分为单位求满足比例的最小整数。 -/
def monthlyFloor (minimumFen : Nat) : Option Nat :=
  if minimumFen = 0 then none else some ((4 * minimumFen + 4) / 5)

theorem floor_none_iff (m : Nat) : monthlyFloor m = none ↔ m = 0 := by
  simp [monthlyFloor]

theorem floor_exact (m f : Nat) :
    monthlyFloor m = some f ↔ 0 < m ∧ 4 * m ≤ 5 * f ∧ 5 * (f - 1) < 4 * m := by
  unfold monthlyFloor
  split <;> simp <;> omega

theorem payment_iff (m f paid : Nat) (h : monthlyFloor m = some f) :
    f ≤ paid ↔ 4 * m ≤ 5 * paid := by
  rw [floor_exact] at h
  omega

example : rule true true false false 31 30 .unassigned = some .normalHours ∧
    rule true true false false 31 31 .unassigned = some .livingAllowance ∧
    monthlyFloor 250000 = some 200000 ∧ monthlyFloor 250001 = some 200001 := by decide

end CnLaw.Semantics.ShenzhenStoppage
