import CnLaw.Kernel.Basic

/-!
财税〔2015〕72号第4、7条（2015-10-01施行）。
只考察直接招用的非在编、全年在岗且在就业年龄内的劳动合同职工。
逐月检验同一份合同，不推算部分年度折算值或第12条最终核定结果。
-/
namespace CnLaw.Semantics.DisabilityEmployment

/-- 限第4条所列七类之一的有效《中华人民共和国残疾人证》，全年等级不变。
军人证、其他证件和证件待核者不进入此类型。 -/
inductive Grade where
  | one | two | three | four
  deriving DecidableEq, Repr

inductive Recruitment where
  | localHire | crossRegion
  deriving Repr

structure Month where
  /-- 按当地适用口径核定的实际支付工资（分）。罗定示例含社保个人缴费。 -/
  paidFen : Nat
  localMinimumFen : Nat
  positive : 0 < localMinimumFen
  insurancePaidInFull : Bool

structure Contract where
  recruitment : Recruitment
  grade : Grade
  lawful : Bool
  /-- 签约期限，以完整月表示，非实际出勤月数。 -/
  termMonths : Nat
  payroll : Fin 12 → Month

/-- 第7条第1款的合同路径。 -/
def qualifies (c : Contract) (i : Fin 12) : Prop :=
  c.lawful = true ∧ 12 ≤ c.termMonths ∧
  (c.payroll i).localMinimumFen ≤ (c.payroll i).paidFen ∧
  (c.payroll i).insurancePaidInFull = true

instance (c : Contract) (i : Fin 12) : Decidable (qualifies c i) := by
  unfold qualifies
  infer_instance

/-- 第7条第2、3款。零仅表示当月未通过本路径。 -/
def count (c : Contract) (i : Fin 12) : Nat :=
  if qualifies c i then
    if c.grade = .one ∨ c.grade = .two then 2 else 1
  else 0

/-- 单独核实的场景事实。证件类别、有效性和等级稳定性由审核材料确定。 -/
structure Scope where
  directHire : Bool
  onEstablishment : Bool
  workingAllYear : Bool
  withinEmploymentAge : Bool
  validListedCertificateAllYear : Bool

/-- 范围外须另行判断，不能据此认定人数为零。 -/
def assess (s : Scope) (c : Contract) (i : Fin 12) : Option Nat :=
  if s.directHire && !s.onEstablishment && s.workingAllYear &&
      s.withinEmploymentAge && s.validListedCertificateAllYear then some (count c i)
  else none

theorem inScope (c : Contract) (i : Fin 12) :
    assess ⟨true, false, true, true, true⟩ c i = some (count c i) := rfl

theorem outsideIff (s : Scope) (c : Contract) (i : Fin 12) :
    assess s c i = none ↔ s.directHire = false ∨ s.onEstablishment = true ∨
      s.workingAllYear = false ∨ s.withinEmploymentAge = false ∨
      s.validListedCertificateAllYear = false := by
  unfold assess
  split <;> simp_all <;> grind

theorem regionInvariant (c : Contract) (i : Fin 12) :
    count { c with recruitment := .crossRegion } i =
    count { c with recruitment := .localHire } i := rfl

theorem zeroIff (c : Contract) (i : Fin 12) :
    count c i = 0 ↔ c.lawful = false ∨ c.termMonths < 12 ∨
      (c.payroll i).paidFen < (c.payroll i).localMinimumFen ∨
      (c.payroll i).insurancePaidInFull = false := by
  by_cases h : qualifies c i
  · obtain ⟨hl, ht, hw, hs⟩ := h
    simp [count, qualifies, hl, ht, hw, hs, Nat.not_lt.mpr ht, Nat.not_lt.mpr hw]
    split <;> decide
  · simp [count, h]
    unfold qualifies at h
    grind

theorem doubleIff (c : Contract) (i : Fin 12) :
    count c i = 2 ↔ qualifies c i ∧ (c.grade = .one ∨ c.grade = .two) := by
  by_cases h : qualifies c i <;> cases g : c.grade <;> simp [count, h, g]

theorem singleIff (c : Contract) (i : Fin 12) :
    count c i = 1 ↔ qualifies c i ∧ (c.grade = .three ∨ c.grade = .four) := by
  by_cases h : qualifies c i <;> cases g : c.grade <;> simp [count, h, g]

theorem shortTerm (c : Contract) (h : c.termMonths < 12) (i : Fin 12) :
    count c i = 0 :=
  (zeroIff c i).2 (.inr (.inl h))

theorem oneFenShort (c : Contract) (i : Fin 12)
    (h : (c.payroll i).paidFen + 1 = (c.payroll i).localMinimumFen) :
    count c i = 0 :=
  (zeroIff c i).2 (.inr (.inr (.inl (by omega))))

/-- 同一跨地区招用场景，只改变等级或期限。11个月指单份合同期限测试。 -/
theorem crossRegionBoundary (p : Fin 12 → Month)
    (hw : ∀ i, (p i).paidFen = (p i).localMinimumFen)
    (hs : ∀ i, (p i).insurancePaidInFull = true) (i : Fin 12) :
    assess ⟨true, false, true, true, true⟩ ⟨.crossRegion, .two, true, 12, p⟩ i = some 2 ∧
    assess ⟨true, false, true, true, true⟩ ⟨.crossRegion, .three, true, 12, p⟩ i = some 1 ∧
    assess ⟨true, false, true, true, true⟩ ⟨.crossRegion, .two, true, 11, p⟩ i = some 0 := by
  simp [assess, count, qualifies, hw, hs]

end CnLaw.Semantics.DisabilityEmployment
