import CnLaw.Generated.Social.OccupationalAnnuityMeasures
import CnLaw.Semantics.Social.Pension.EnterpriseAnnuity

/-!
机关事业单位职业年金办法第 8 条（国办发〔2015〕18 号）。
仅复用就业情形与接收制度的事实类型。原账户为职业年金，保留时由原管理机构
继续管理运营。金额为已核定的整数分，不从初始入账推算，也不表示实际划款。
-/

namespace CnLaw.Semantics.OccupationalAnnuityTransfer

open EnterpriseAnnuity (EmploymentSituation ReceivingPlan)

/-- Article 8 disposition of the entire balance, even when it is zero. -/
inductive Disposition where
  | transfer (plan : ReceivingPlan) (fen : Nat)
  | retainWithOriginal (fen : Nat)
  deriving DecidableEq, Repr

def Disposition.balance : Disposition → Nat
  | .transfer _ fen | .retainWithOriginal fen => fen

/-- An unresolved situation cannot establish the absence of both schemes. -/
def route (situation : Option EmploymentSituation) (fen : Nat) : Option Disposition :=
  situation.map fun
    | .newEmployerWithPlan plan => .transfer plan fen
    | .newEmployerWithoutPlan | .studying | .inMilitaryService | .unemployed =>
      .retainWithOriginal fen

theorem unresolved_iff (s : Option EmploymentSituation) (fen : Nat) :
    route s fen = none ↔ s = none := by
  simp [route]

theorem transfer_iff (s : Option EmploymentSituation) (p : ReceivingPlan) (fen amount : Nat) :
    route s fen = some (.transfer p amount) ↔
      s = some (.newEmployerWithPlan p) ∧ fen = amount := by
  cases s with
  | none => simp [route]
  | some situation => cases situation <;> simp [route]

theorem retention_iff (s : Option EmploymentSituation) (fen amount : Nat) :
    route s fen = some (.retainWithOriginal amount) ↔
      (s = some .newEmployerWithoutPlan ∨ s = some .studying ∨
       s = some .inMilitaryService ∨ s = some .unemployed) ∧ fen = amount := by
  cases s with
  | none => simp [route]
  | some situation => cases situation <;> simp [route]

theorem balance_preserved (s : EmploymentSituation) (fen : Nat) :
    (route (some s) fen).map Disposition.balance = some fen := by
  cases s <;> rfl

theorem zero_and_one_fen (s : EmploymentSituation) :
    (route (some s) 0).map Disposition.balance = some 0 ∧
    (route (some s) 1).map Disposition.balance = some 1 :=
  ⟨balance_preserved s 0, balance_preserved s 1⟩

theorem enterprise_example :
    route (some (.newEmployerWithPlan .enterprise)) 8_000_000 =
      some (.transfer .enterprise 8_000_000) ∧
    route (some .newEmployerWithoutPlan) 8_000_000 =
      some (.retainWithOriginal 8_000_000) := by
  constructor <;> rfl

end CnLaw.Semantics.OccupationalAnnuityTransfer
