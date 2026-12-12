import Std

/-!
《超龄劳动者基本权益保障暂行规定》（五部门令第56号，2026-05-10公布）
第2、15至17、23、24条。https://www.cncaprc.gov.cn/xwllxw/771633.jhtml
限已查明事实的继续工作场景。待遇延续仅指继续享受，不冻结数额。
-/

namespace CnLaw.Semantics.OverageInsurance

/-- 外部核实的用工类别。弹性延迟退休期间优先归入 delayed。 -/
inductive Engagement where
  | overAgeManagedPaid  -- 境内单位招用超过法定退休年龄者，受管理并从事单位安排的有报酬劳动
  | hiredAfterEarlyRetirement  -- 符合规定提前退休后被用人单位招用
  | delayed
  | other
  deriving DecidableEq, Repr

/-- 每个险种独立输入。养老看基本养老保险待遇，医保看职工医保退休人员待遇。 -/
structure Facts where
  receiving : Bool
  electsContinuation : Bool
  employerAgreement : Bool
  deriving Repr

inductive Route where
  | unchanged
  | noElection  -- 本条不推出续缴路径
  | individual
  | individualOrEmployer  -- 单位也可按规定缴纳，采用此路径时须代扣代缴个人应缴部分
  deriving DecidableEq, Repr

def route (f : Facts) : Route :=
  if f.receiving then .unchanged
  else if !f.electsContinuation then .noElection
  else if f.employerAgreement then .individualOrEmployer
  else .individual

theorem unchanged_iff (f : Facts) :
    route f = .unchanged ↔ f.receiving = true := by
  rcases f with ⟨r, c, a⟩
  cases r <;> cases c <;> cases a <;> decide

theorem noElection_iff (f : Facts) :
    route f = .noElection ↔ f.receiving = false ∧ f.electsContinuation = false := by
  rcases f with ⟨r, c, a⟩
  cases r <;> cases c <;> cases a <;> decide

theorem individual_iff (f : Facts) :
    route f = .individual ↔ f.receiving = false ∧ f.electsContinuation = true ∧
      f.employerAgreement = false := by
  rcases f with ⟨r, c, a⟩
  cases r <;> cases c <;> cases a <;> decide

theorem bothRoutes_iff (f : Facts) :
    route f = .individualOrEmployer ↔ f.receiving = false ∧ f.electsContinuation = true ∧
      f.employerAgreement = true := by
  rcases f with ⟨r, c, a⟩
  cases r <;> cases c <;> cases a <;> decide

structure Duties where
  pension : Route
  medical : Route
  employerMustEnrollAndPayInjury : Bool
  workerInjuryFen : Nat
  deriving DecidableEq, Repr

/-- 按继续工作当日相对2026-07-01的日差判断。none 表示本模型不作判断。 -/
def assess (days : Int) (e : Engagement) (p m : Facts) : Option Duties :=
  if 0 ≤ days ∧ (e = .overAgeManagedPaid ∨ e = .hiredAfterEarlyRetirement) then
    some ⟨route p, route m, true, 0⟩
  else none

theorem outside_iff (days : Int) (e : Engagement) (p m : Facts) :
    assess days e p m = none ↔ days < 0 ∨ e = .delayed ∨ e = .other := by
  cases e <;> simp [assess]

theorem duties_iff (days : Int) (e : Engagement) (p m : Facts) (d : Duties) :
    assess days e p m = some d ↔
      0 ≤ days ∧ (e = .overAgeManagedPaid ∨ e = .hiredAfterEarlyRetirement) ∧
      d = ⟨route p, route m, true, 0⟩ := by
  simp [assess, and_assoc, eq_comm]

theorem effectiveBoundary (p m : Facts) :
    assess (-1) .overAgeManagedPaid p m = none ∧
    assess 0 .overAgeManagedPaid p m = some ⟨route p, route m, true, 0⟩ ∧
    assess 0 .hiredAfterEarlyRetirement p m = some ⟨route p, route m, true, 0⟩ := by
  simp [assess]

theorem mixedBenefits (days : Int) (e : Engagement) (h : 0 ≤ days)
    (he : e = .overAgeManagedPaid ∨ e = .hiredAfterEarlyRetirement)
    (elected agreed : Bool) :
    assess days e ⟨true, elected, agreed⟩ ⟨false, true, false⟩ =
      some ⟨.unchanged, .individual, true, 0⟩ := by
  simp [assess, h, he, route]

end CnLaw.Semantics.OverageInsurance
