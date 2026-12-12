import CnLaw.Kernel.RulePair

/-!
《中华人民共和国行政许可法》（2019-04-23 修正施行）第八条，全国库 S043。
仅就查明事实判断本条授权与补偿。第六十九条撤销及违法行为的救济另论。
-/
namespace CnLaw.Semantics.LicenseWithdrawal
open CnLaw.RulePair

/-- 只登记该许可依据的法律、法规、规章。允许多个依据同时变动。 -/
inductive Instrument where
  | law | regulation | rule
  deriving DecidableEq, Repr

inductive Change where
  | amended | repealed
  deriving DecidableEq, Repr

inductive Circumstances where
  | unchanged | minor | major
  deriving DecidableEq, Repr

structure Facts where
  lawfulGrant : Bool
  inForce : Bool
  changes : List (Instrument × Change)
  circumstances : Circumstances  -- 限准予许可所依据的客观情况
  publicNeed : Bool
  deriving Repr

/-- 权限仅指可依法行使。是否依其他法定要求实际行使另行核定。 -/
inductive Power where
  | mayModifyOrWithdraw

def authority : Rule Facts Power where
  applies f := f.lawfulGrant && f.inForce &&
    (!f.changes.isEmpty || f.circumstances == .major)
  blocked f := !f.publicNeed
  effect := .mayModifyOrWithdraw

inductive Action where
  | modification | withdrawal
  deriving DecidableEq, Repr

/-- 仅计公民、法人或其他组织的财产损失。 -/
inductive Loss where
  | absent | unrelated | caused
  deriving DecidableEq, Repr

inductive Exercise where
  | unused
  | taken (action : Action) (otherwiseLawful : Bool) (loss : Loss)
  deriving Repr

/-- false 仅表示本模型未触发第八条第二款补偿，不能据此否定其他救济。 -/
def compensationDue (f : Facts) : Exercise → Bool
  | .unused => false
  | .taken _ lawful loss => authority.active f && lawful && loss == .caused

theorem authority_iff (f : Facts) :
    authority.active f = true ↔ f.lawfulGrant = true ∧ f.inForce = true ∧
      (f.changes ≠ [] ∨ f.circumstances = .major) ∧ f.publicNeed = true := by
  simp [Rule.active, authority, and_assoc]

theorem no_public_need (f : Facts) (h : f.publicNeed = false) :
    authority.active f = false := by
  exact blocked_has_no_effect authority f (by simp [authority, h])

theorem outside_scope (f : Facts) (e : Exercise)
    (h : f.lawfulGrant = false ∨ f.inForce = false) :
    authority.active f = false ∧ compensationDue f e = false := by
  have hn : authority.active f = false := by
    rcases h with h | h <;> simp [Rule.active, authority, h]
  cases e <;> simp [compensationDue, hn]

theorem unchanged_basis (f : Facts) (h : f.changes = []) :
    authority.active f = true ↔ f.lawfulGrant = true ∧ f.inForce = true ∧
      f.circumstances = .major ∧ f.publicNeed = true := by
  simp [authority_iff, h]

theorem changed_basis (f : Facts) (h : f.changes ≠ []) :
    authority.active f = true ↔ f.lawfulGrant = true ∧ f.inForce = true ∧
      f.publicNeed = true := by
  simp [authority_iff, h]

theorem compensation_iff (f : Facts) (e : Exercise) :
    compensationDue f e = true ↔ authority.active f = true ∧
      ∃ a, e = .taken a true .caused := by
  cases e with
  | unused => simp [compensationDue]
  | taken a lawful loss => simp [compensationDue, and_assoc]

theorem unused_no_duty (f : Facts) : compensationDue f .unused = false := rfl

theorem lawful_exercise (f : Facts) (a : Action) (loss : Loss)
    (h : authority.active f = true) :
    compensationDue f (.taken a true loss) = true ↔ loss = .caused := by
  simp [compensation_iff, h]

/-- 同一许可仅改变公共利益需要，比较规章废止后的权限和实际撤回后果。 -/
theorem rule_repeal (need : Bool) :
    let f : Facts := ⟨true, true, [(.rule, .repealed)], .unchanged, need⟩
    authority.active f = need ∧ compensationDue f (.taken .withdrawal true .caused) = need := by
  cases need <;> decide

end CnLaw.Semantics.LicenseWithdrawal
