import CnLaw.Kernel.Basic

/-!
# 劳动支付令督促程序终结后的直接起诉

劳动争议解释（一）（法释〔2020〕26号，2021-01-01 起施行）第 13 条第 2、3 款。
仅处理劳动者申请支付令后的分流。法院裁定终结是独立事实，不从支付令失效推定。
-/

namespace CnLaw.Semantics.LaborPaymentOrder

/-- 调解仲裁法第 16 条列举的支付事项。其他事项不得编码为这四类。 -/
inductive Matter where
  | wageArrears
  | injuryMedicalExpenses
  | economicCompensation
  | damages
  deriving DecidableEq, Repr

/-- 按实际申请依据记录相关事实。调解路径指持该调解协议书申请支付令。 -/
inductive Application where
  /-- 劳动合同法第 30 条第 2 款，拖欠或未足额支付劳动报酬。 -/
  | unpaidWages (suesOnLaborDispute : Option Bool)
  /-- 调解仲裁法第 16 条，核对事项、用人单位在约定期限内未履行和起诉依据。 -/
  | mediated (matter : Option Matter) (defaultByDeadline suesOnSameAgreement : Option Bool)
  deriving DecidableEq, Repr

structure Facts where
  amountFen : Nat
  application : Option Application
  courtRuledTermination : Option Bool
  workerSuedDirectlyAfterward : Option Bool
  deriving Repr

inductive Direction where
  | notifyArbitrationFirst
  | acceptSuit
  deriving DecidableEq, Repr

/-- 零额、事实不足或超出两款范围均待核，不据此作不予受理结论。 -/
def route (f : Facts) : Option Direction :=
  if f.amountFen = 0 then none else
  match f.courtRuledTermination, f.workerSuedDirectlyAfterward, f.application with
  | some true, some true, some (.unpaidWages (some true)) =>
    some .notifyArbitrationFirst
  | some true, some true, some (.mediated (some _) (some true) (some true)) =>
    some .acceptSuit
  | _, _, _ => none

theorem arbitration_iff (f : Facts) :
    route f = some .notifyArbitrationFirst ↔
      0 < f.amountFen ∧ f.courtRuledTermination = some true ∧
      f.workerSuedDirectlyAfterward = some true ∧
      f.application = some (.unpaidWages (some true)) := by
  unfold route
  split <;> try split
  all_goals grind

theorem acceptance_iff (f : Facts) :
    route f = some .acceptSuit ↔
      0 < f.amountFen ∧ f.courtRuledTermination = some true ∧
      f.workerSuedDirectlyAfterward = some true ∧
      ∃ m, f.application = some (.mediated (some m) (some true) (some true)) := by
  unfold route
  split <;> try split
  all_goals grind

theorem pending_iff (f : Facts) :
    route f = none ↔
      f.amountFen = 0 ∨ f.courtRuledTermination ≠ some true ∨
      f.workerSuedDirectlyAfterward ≠ some true ∨
      (f.application ≠ some (.unpaidWages (some true)) ∧
       ∀ m, f.application ≠ some (.mediated (some m) (some true) (some true))) := by
  have ha := arbitration_iff f
  have hb := acceptance_iff f
  cases h : route f with
  | none => grind
  | some d => cases d <;> grind

theorem zero_pending (f : Facts) : route { f with amountFen := 0 } = none := rfl

theorem positive_amount_irrelevant (f : Facts) (n : Nat) :
    route { f with amountFen := n + 1 } = route { f with amountFen := 1 } := rfl

theorem same_wage_arrears_20000 :
    route ⟨2000000, some (.unpaidWages (some true)), some true, some true⟩ =
      some .notifyArbitrationFirst ∧
    route ⟨2000000, some (.mediated (some .wageArrears) (some true) (some true)),
      some true, some true⟩ = some .acceptSuit := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.LaborPaymentOrder
