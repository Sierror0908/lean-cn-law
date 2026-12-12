import CnLaw.Generated.Social.BeijingSocialInsuranceBases2026

/-!
京人社发〔2026〕7号第二项。核验个人选定的月基数，不处理既往缴费补差。
国发〔2005〕38号第三项及北京市人社局 2026-08-21 解读给出养老费率。
-/
namespace CnLaw.Semantics.BeijingFlexiblePension

inductive Route where
  | individualFile -- 在市、区人力资源公共服务中心等社保代理机构以个人身份存档
  | communityCenter -- 在街道（乡镇）便民服务中心参保
  | other
  deriving DecidableEq

structure Facts where
  beijing : Option Bool
  month : Option Nat -- 缴费所属年月 YYYYMM
  editionApplies : Option Bool -- 外部核实所属期仍适用本通告，避免推定终止日
  route : Option Route
  employeePension : Option Bool
  unemployment : Option Bool

inductive Result where
  | pending
  | outsideScope
  | invalidBase
  | valid (monthlyFifthsOfFen : Nat) -- 精确月费，单位为 1/5 分
  deriving DecidableEq, Repr

/-- 资料齐全才判断适用性。年月格式错误也须待核。 -/
def scope (f : Facts) : Option Bool := do
  let bj ← f.beijing
  let ym ← f.month
  let current ← f.editionApplies
  let route ← f.route
  let pension ← f.employeePension
  let unemployment ← f.unemployment
  guard (100001 ≤ ym ∧ ym ≤ 999912 ∧ 1 ≤ ym % 100 ∧ ym % 100 ≤ 12)
  return bj && decide (202607 ≤ ym) && current && decide (route ≠ .other) &&
    pension && unemployment

/-- 基数以分输入。20% = 1/5，无须对不足一分的月费取整。 -/
def assess (f : Facts) (baseFen : Option Nat) : Result :=
  match scope f, baseFen with
  | none, _ | _, none => .pending
  | some false, some _ => .outsideScope
  | some true, some b =>
    if 727000 ≤ b ∧ b ≤ 3634800 then .valid b else .invalidBase

theorem scope_missing (f : Facts)
    (h : f.beijing = none ∨ f.month = none ∨ f.editionApplies = none ∨
      f.route = none ∨ f.employeePension = none ∨ f.unemployment = none) :
    scope f = none := by
  rcases h with h | h | h | h | h | h <;> simp [scope, h, bind, Option.bind] <;> repeat' split <;> try rfl

theorem scope_complete (bj current pension unemployment : Bool) (ym : Nat) (r : Route) :
    scope ⟨some bj, some ym, some current, some r, some pension, some unemployment⟩ =
      if 100001 ≤ ym ∧ ym ≤ 999912 ∧ 1 ≤ ym % 100 ∧ ym % 100 ≤ 12 then
        some (decide (bj = true ∧ 202607 ≤ ym ∧ current = true ∧ r ≠ .other ∧
          pension = true ∧ unemployment = true))
      else none := by
  by_cases h : 100001 ≤ ym ∧ ym ≤ 999912 ∧ 1 ≤ ym % 100 ∧ ym % 100 ≤ 12 <;>
    simp [scope, guard, h, Bool.and_assoc]

theorem pending_iff (f : Facts) (b : Option Nat) :
    assess f b = .pending ↔ scope f = none ∨ b = none := by
  unfold assess
  split <;> simp_all <;> split <;> simp

theorem outside_iff (f : Facts) (b : Nat) :
    assess f (some b) = .outsideScope ↔ scope f = some false := by
  unfold assess
  split <;> simp_all <;> split <;> simp

theorem invalid_iff (f : Facts) (b : Nat) :
    assess f (some b) = .invalidBase ↔
      scope f = some true ∧ (b < 727000 ∨ 3634800 < b) := by
  unfold assess
  split <;> simp_all <;> omega

theorem valid_iff (f : Facts) (b fee : Nat) :
    assess f (some b) = .valid fee ↔ scope f = some true ∧
      727000 ≤ b ∧ b ≤ 3634800 ∧ fee * 100 = b * 20 * 5 := by
  unfold assess
  split <;> simp_all <;> split <;> simp_all <;> omega

theorem boundaries (f : Facts) (h : scope f = some true) :
    assess f (some 0) = .invalidBase ∧
    assess f (some 726999) = .invalidBase ∧
    assess f (some 727000) = .valid (145400 * 5) ∧
    assess f (some 727001) = .valid 727001 ∧
    assess f (some 3634799) = .valid 3634799 ∧
    assess f (some 3634800) = .valid (726960 * 5) ∧
    assess f (some 3634801) = .invalidBase := by
  simp [assess, h]

def july (r : Route) : Facts :=
  ⟨some true, some 202607, some true, some r, some true, some true⟩

theorem july_examples :
    assess (july .individualFile) (some 726900) = .invalidBase ∧
    assess (july .individualFile) (some 727000) = .valid (145400 * 5) ∧
    assess (july .communityCenter) (some 3634800) = .valid (726960 * 5) ∧
    assess { july .communityCenter with month := some 202606 } (some 727000) = .outsideScope ∧
    assess { july .individualFile with unemployment := none } (some 727000) = .pending := by
  decide

end CnLaw.Semantics.BeijingFlexiblePension
