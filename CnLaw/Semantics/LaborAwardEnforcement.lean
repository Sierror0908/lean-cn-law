import CnLaw.Kernel.Basic

/-!
# 劳动仲裁终局裁决的执行与撤销

《最高人民法院关于审理劳动争议案件适用法律问题的解释（一）》
（法释〔2020〕26号，2021-01-01 施行）第 25 条，见 corpus/labor_dispute_interp1.md。
每次只考察同一裁决和同一次撤销申请。终局性、法院、申请结果和理由同一性由外部查明。
-/

namespace CnLaw.Semantics.LaborAwardEnforcement

/-- 第 1 款的并行时点。第三项只在单位向劳动争议仲裁机构所在地中院申请撤销时成立。 -/
structure Applications where
  finalAward : Bool
  workerAppliedForEnforcement : Bool
  employerAppliedAtProperIntermediateCourt : Bool

def concurrent (a : Applications) : Bool :=
  a.finalAward && a.workerAppliedForEnforcement && a.employerAppliedAtProperIntermediateCourt

/-- 撤销申请仍待处理、单位撤回申请、法院驳回申请或法院撤销裁决。 -/
inductive Review where
  | pending | withdrawn | rejected | awardSetAside
  deriving DecidableEq, Repr

inductive Order where
  | suspend | resume | terminate
  deriving DecidableEq, Repr

/-- 第 1、2 款按时间顺序要求的执行裁定。空表只表示未触发本并行程序。 -/
def orders (a : Applications) (later : Review) : List Order :=
  if concurrent a then
    match later with
    | .pending => [.suspend]
    | .withdrawn | .rejected => [.suspend, .resume]
    | .awardSetAside => [.suspend, .terminate]
  else []

theorem no_orders_iff (a : Applications) (r : Review) :
    orders a r = [] ↔ a.finalAward = false ∨ a.workerAppliedForEnforcement = false ∨
      a.employerAppliedAtProperIntermediateCourt = false := by
  cases r <;> simp [orders, concurrent] <;> grind

theorem suspension_iff (a : Applications) (r : Review) :
    (orders a r).head? = some .suspend ↔ a.finalAward = true ∧
      a.workerAppliedForEnforcement = true ∧ a.employerAppliedAtProperIntermediateCourt = true := by
  cases r <;> simp [orders, concurrent, apply_ite List.head?, and_assoc]

theorem pending_iff (a : Applications) (r : Review) :
    orders a r = [.suspend] ↔ concurrent a = true ∧ r = .pending := by
  cases h : concurrent a <;> cases r <;> simp [orders, h]

theorem resumption_iff (a : Applications) (r : Review) :
    orders a r = [.suspend, .resume] ↔ concurrent a = true ∧
      (r = .withdrawn ∨ r = .rejected) := by
  cases h : concurrent a <;> cases r <;> simp [orders, h]

theorem termination_iff (a : Applications) (r : Review) :
    orders a r = [.suspend, .terminate] ↔ concurrent a = true ∧ r = .awardSetAside := by
  cases h : concurrent a <;> cases r <;> simp [orders, h]

/-- 第 3 款。以单位提出不予执行抗辩时为准，none 表示此前没有撤销申请。
不要求先有中止裁定。false 不表示抗辩应获支持。 -/
def defenseBarred (prior : Option Review) (inEnforcement sameGrounds : Bool) : Bool :=
  prior == some .rejected && inEnforcement && sameGrounds

theorem defenseBarred_iff (prior : Option Review) (e g : Bool) :
    defenseBarred prior e g = true ↔ prior = some .rejected ∧ e = true ∧ g = true := by
  simp [defenseBarred, and_assoc]

/-- 执行裁定相同，重复抗辩的处理仍有区别。 -/
theorem withdrawal_vs_rejection (a : Applications) (h : concurrent a = true) :
    orders a .withdrawn = [.suspend, .resume] ∧
    orders a .rejected = [.suspend, .resume] ∧
    defenseBarred (some .withdrawn) true true = false ∧
    defenseBarred (some .rejected) true true = true := by
  simp [orders, h, defenseBarred]

example : orders ⟨true, true, true⟩ .awardSetAside = [.suspend, .terminate] := rfl
example : defenseBarred (some .rejected) true false = false := rfl

end CnLaw.Semantics.LaborAwardEnforcement
