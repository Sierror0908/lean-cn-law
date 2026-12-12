import Std

/-!
《深圳市员工工资支付条例》第十六条（第四次修正，2025-12-05 公布施行）
https://www.sz.gov.cn/zfgb/2026/gb1402/content/post_12621646.html

用人单位应当将工资支付给员工本人。
用人单位支付工资委托银行发放的，应当将工资存入员工本人账户。
用人单位以现金形式支付员工工资的，应当由员工本人领取，并在工资支付表上签收。员工因故不能亲自领取工资的，可以委托他人代领，但是应当提供书面的授权委托。员工死亡的，工资由其继承人或者受遗赠人领取。

第二、三条适用性及身份事实由外部核实。仅核验收款对象与本人现金签收，
代领分支只查授权。死亡后单查领取资格，不推断银行手续。
-/

namespace CnLaw.Semantics.ShenzhenWageRecipient

/-- 同一次发薪使用同一组人员标识。名单只收录本次已提供书面授权委托的受托人。 -/
structure LivingEmployee where
  employee : Nat
  unableInPerson : Bool
  writtenAgents : List Nat

inductive Payment where
  | bank (accountHolder : Nat)
  | cash (collector : Nat) (employeeSignedPayroll : Bool)

/-- 签收字段仅表示员工本人在工资支付表上的签收。 -/
def meetsRequirement (e : LivingEmployee) : Payment → Bool
  | .bank holder => holder == e.employee
  | .cash who signed =>
    if who = e.employee then signed
    else e.unableInPerson && e.writtenAgents.contains who

theorem bank_iff (e : LivingEmployee) (holder : Nat) :
    meetsRequirement e (.bank holder) = true ↔ holder = e.employee := by
  simp [meetsRequirement]

theorem personal_cash (e : LivingEmployee) (signed : Bool) :
    meetsRequirement e (.cash e.employee signed) = signed := by
  simp [meetsRequirement]

theorem proxy_iff (e : LivingEmployee) (who : Nat) (other : who ≠ e.employee) (signed : Bool) :
    meetsRequirement e (.cash who signed) = true ↔
      e.unableInPerson = true ∧ who ∈ e.writtenAgents := by
  simp [meetsRequirement, other]

theorem no_written_authority (employee who : Nat) (other : who ≠ employee)
    (unable signed : Bool) :
    meetsRequirement ⟨employee, unable, []⟩ (.cash who signed) = false := by
  simp [meetsRequirement, other]

/-- 对任意收款人，现金分支通过而本人账户条件不通过，恰为获准代领的情形。 -/
theorem cash_only_iff (e : LivingEmployee) (who : Nat) (signed : Bool) :
    (meetsRequirement e (.cash who signed) = true ∧
      meetsRequirement e (.bank who) = false) ↔
    who ≠ e.employee ∧ e.unableInPerson = true ∧ who ∈ e.writtenAgents := by
  by_cases h : who = e.employee
  · simp [meetsRequirement, h]
  · simp [meetsRequirement, h]

/-- 第三款末句。继承人及受遗赠人资格另行核定。 -/
def mayCollectAfterDeath (heirs legatees : List Nat) (who : Nat) : Bool :=
  heirs.contains who || legatees.contains who

theorem after_death_iff (heirs legatees : List Nat) (who : Nat) :
    mayCollectAfterDeath heirs legatees who = true ↔ who ∈ heirs ∨ who ∈ legatees := by
  simp [mayCollectAfterDeath]

-- 员工 1，配偶 2，第三人 3。
def spouseCase : LivingEmployee := ⟨1, true, [2]⟩

example : meetsRequirement spouseCase (.cash 2 false) = true ∧
    meetsRequirement spouseCase (.bank 2) = false ∧
    meetsRequirement spouseCase (.bank 1) = true ∧
    meetsRequirement spouseCase (.cash 3 false) = false ∧
    meetsRequirement { spouseCase with unableInPerson := false } (.cash 2 false) = false := by
  decide

end CnLaw.Semantics.ShenzhenWageRecipient
