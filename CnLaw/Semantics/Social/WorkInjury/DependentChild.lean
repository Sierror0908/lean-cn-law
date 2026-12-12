import Std

/-!
# 工亡职工子女的申请条件与停享事由（#702）

《因工死亡职工供养亲属范围规定》（劳动和社会保障部令第18号，2004-01-01施行）
https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211229596537826347.pdf
仅接收已查明事实。申请按工亡时条件核验，已领取者另按复核时事实检查第4条。
-/

namespace CnLaw.Semantics.DependentChild

/-- 第2条。婚生和非婚生两类各含遗腹子女。 -/
inductive Relation where
  | marital
  | nonmarital
  | adopted
  | stepchild (supportRelationship : Bool)
  | other

def isChild : Relation → Bool
  | .marital | .nonmarital | .adopted => true
  | .stepchild supported => supported
  | .other => false

/-- 第3条第（一）（四）项。年龄为已满周岁，完全丧失劳动能力以鉴定为准。 -/
def mayApply (relation : Relation) (mainSupport : Bool) (age : Nat) (totalLoss : Bool) : Bool :=
  isChild relation && mainSupport && (decide (age < 18) || totalLoss)

/-- 第4条第（二）（四）（五）项。被他人或组织收养有别于原为工亡职工的养子女。 -/
structure Events where
  employed : Bool := false
  enlisted : Bool := false
  adoptedByOthers : Bool := false
  died : Bool := false

def independent (e : Events) : Bool :=
  e.employed || e.enlisted || e.adoptedByOthers || e.died

/-- 限子女分支，第4条第（三）项配偶再婚不适用。false 仅表示未触发第4条。 -/
def stopsArt4 (receiving : Bool) (age : Nat) (totalLoss : Bool) (e : Events) : Bool :=
  receiving && ((decide (18 ≤ age) && !totalLoss) || independent e)

theorem relation_scope (supported : Bool) :
    isChild .marital = true ∧ isChild .nonmarital = true ∧ isChild .adopted = true ∧
    isChild (.stepchild supported) = supported ∧ isChild .other = false := by
  simp [isChild]

theorem application_excluded (r : Relation) (s loss : Bool) (age : Nat)
    (h : isChild r = false ∨ s = false) : mayApply r s age loss = false := by
  rcases h with h | h <;> simp [mayApply, h]

theorem minor_application (r : Relation) (s loss : Bool) (age : Nat) (h : age < 18) :
    mayApply r s age loss = (isChild r && s) := by
  simp [mayApply, h]

theorem adult_application (r : Relation) (s loss : Bool) (age : Nat) (h : 18 ≤ age) :
    mayApply r s age loss = (isChild r && s && loss) := by
  simp [mayApply, Nat.not_lt.mpr h]

theorem nonrecipient (age : Nat) (loss : Bool) (e : Events) :
    stopsArt4 false age loss e = false := rfl

theorem independent_stop (age : Nat) (loss : Bool) (e : Events)
    (h : e.employed ∨ e.enlisted ∨ e.adoptedByOthers ∨ e.died) :
    stopsArt4 true age loss e = true := by
  rcases h with h | h | h | h <;> simp [stopsArt4, independent, h]

theorem minor_review (age : Nat) (h : age < 18) (loss : Bool) (e : Events) :
    stopsArt4 true age loss e = independent e := by
  simp [stopsArt4, Nat.not_le.mpr h]

theorem adult_review (age : Nat) (h : 18 ≤ age) (loss : Bool) (e : Events) :
    stopsArt4 true age loss e = (!loss || independent e) := by
  simp [stopsArt4, h]

/-- 第3条的年龄或能力条件与第4条第（一）项在相同事实下互补。 -/
theorem complementary_tests (r : Relation) (hr : isChild r = true) (age : Nat) (loss : Bool) :
    stopsArt4 true age loss {} = !mayApply r true age loss := by
  by_cases h : age < 18
  · simp [minor_review age h, minor_application r true loss age h, hr, independent]
  · have ha := Nat.le_of_not_lt h
    simp [adult_review age ha, adult_application r true loss age ha, hr, independent]

theorem eighteenth_birthday (r : Relation) (hr : isChild r = true) (before after : Bool) :
    mayApply r true 17 before = true ∧ stopsArt4 true 17 before {} = false ∧
    stopsArt4 true 18 after {} = !after := by
  simp [mayApply, hr, stopsArt4, independent]

end CnLaw.Semantics.DependentChild
