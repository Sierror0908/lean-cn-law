import Init

/-!
《医疗机构医疗保障定点管理暂行办法》（国家医疗保障局令第 2 号，
2020 年 12 月 30 日公布，2021 年 2 月 1 日起施行）第 14 条第 1 款末句、第 32、33 条。
https://www.nhsa.gov.cn/art/2021/1/8/art_37_4243.html

限于该版本适用期间参保人员的一笔就医费用。急诊、抢救均为外部认定，可并存。
另考察一家定点医疗机构为实际就医机构提供医保结算时的禁令，以及定点机构
申报该笔费用的审核结果。三者分别判断，不从拟议结算推定已经违规申报。
-/

namespace CnLaw.Semantics.DesignatedMedicalSettlement

structure Visit where
  designated : Bool
  emergency : Bool
  rescue : Bool
  feeFen : Nat

/-- 第 33 条只按就医机构和例外分流，保留原费用，不计算报销额。 -/
inductive Expense where
  | excluded (fen : Nat)
  | checkOtherConditions (fen : Nat)
  deriving DecidableEq

def classify (v : Visit) : Expense :=
  if v.designated || v.emergency || v.rescue then .checkOtherConditions v.feeFen
  else .excluded v.feeFen

/-- 第 14 条第 1 款末句。提供医保结算的一方固定为定点医疗机构。 -/
def settlementBarred (v : Visit) : Bool := !v.designated

/-- 第 32 条。申报主体固定为定点医疗机构，核实对象是该笔申报违规。 -/
inductive Review where
  | pending
  | noViolationFound
  | violationVerified
  deriving DecidableEq

def agencyMustRefuse (r : Review) : Bool :=
  match r with
  | .violationVerified => true
  | _ => false

theorem excluded_iff (v : Visit) (n : Nat) :
    classify v = .excluded n ↔
      v.designated = false ∧ v.emergency = false ∧ v.rescue = false ∧ v.feeFen = n := by
  cases v with
  | mk d e r fee => cases d <;> cases e <;> cases r <;> simp [classify]

theorem checkOtherConditions_iff (v : Visit) (n : Nat) :
    classify v = .checkOtherConditions n ↔
      (v.designated = true ∨ v.emergency = true ∨ v.rescue = true) ∧ v.feeFen = n := by
  cases v with
  | mk d e r fee => cases d <;> cases e <;> cases r <;> simp [classify]

theorem settlementBarred_iff (v : Visit) :
    settlementBarred v = true ↔ v.designated = false := by
  simp [settlementBarred]

theorem agencyMustRefuse_iff (r : Review) :
    agencyMustRefuse r = true ↔ r = .violationVerified := by
  cases r <;> decide

/-- 两种例外都只改变费用分流。即使经办机构须拒付违规申报，仍分别保留两项判断。 -/
theorem exception_with_bar_iff (v : Visit) :
    (classify v = .checkOtherConditions v.feeFen ∧ settlementBarred v = true) ↔
      v.designated = false ∧ (v.emergency = true ∨ v.rescue = true) := by
  rw [checkOtherConditions_iff, settlementBarred_iff]
  cases v with
  | mk d e r n => cases d <;> simp [and_comm]

theorem exception_and_refusal_iff (v : Visit) (r : Review) :
    ((classify v = .checkOtherConditions v.feeFen ∧ settlementBarred v = true) ∧
      agencyMustRefuse r = true) ↔
    (v.designated = false ∧ (v.emergency = true ∨ v.rescue = true)) ∧
      r = .violationVerified := by
  rw [exception_with_bar_iff, agencyMustRefuse_iff]

theorem outpatient800 :
    classify ⟨false, false, false, 80000⟩ = .excluded 80000 ∧
    classify ⟨false, true, false, 80000⟩ = .checkOtherConditions 80000 ∧
    settlementBarred ⟨false, true, false, 80000⟩ = true := by
  decide

end CnLaw.Semantics.DesignatedMedicalSettlement
