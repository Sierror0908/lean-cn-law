import CnLaw.Kernel.Basic

/-!
《劳动争议调解仲裁法》第 42 条（2008-05-01 施行），参照《劳动人事争议仲裁办案规则》
第 71–73 条（2017-07-01 施行）。限仲裁庭就全部请求调解。反悔分支取反悔当时的快照。
-/
namespace CnLaw.Semantics.LaborArbitrationMediation

inductive Party where
  | worker | employer

/-- 送达已独立认定。未签收不能反推尚未送达。 -/
inductive Receipt where
  | unserved | servedUnsigned | signed
  deriving DecidableEq

structure Form where
  claims : Bool
  agreedResult : Bool
  arbitratorSignature : Bool
  commissionSeal : Bool

def Form.complete (f : Form) : Bool :=
  f.claims && f.agreedResult && f.arbitratorSignature && f.commissionSeal

/-- 已达成协议。未制作时不可能有调解书送达或签收。 -/
inductive Document where
  | unmade
  | issued (form : Form) (worker employer : Receipt)

inductive Stage where
  | beforeMediation
  | mediating
  | failed
  | agreed (doc : Document) (repudiation : Option Party)

inductive Result where
  | mediateFirst | inProgress | prepare | awaitReceipts | effective | promptAward | review
  deriving DecidableEq

/-- 只给出当前节点的结论。review 保留形式瑕疵、送达后反悔的判断。 -/
def assess : Stage → Result
  | .beforeMediation => .mediateFirst
  | .mediating => .inProgress
  | .failed => .promptAward
  | .agreed .unmade none => .prepare
  | .agreed .unmade (some _) => .promptAward
  | .agreed (.issued _ w e) (some _) =>
    if w = .unserved ∧ e = .unserved then .promptAward else .review
  | .agreed (.issued f w e) none =>
    if f.complete then
      if w = .signed ∧ e = .signed then .effective else .awaitReceipts
    else .review

theorem procedure :
    assess .beforeMediation = .mediateFirst ∧ assess .mediating = .inProgress ∧
    assess (.agreed .unmade none) = .prepare ∧ assess .failed = .promptAward :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem effective_iff (f : Form) (w e : Receipt) :
    assess (.agreed (.issued f w e) none) = .effective ↔
    f.claims = true ∧ f.agreedResult = true ∧ f.arbitratorSignature = true ∧
    f.commissionSeal = true ∧ w = .signed ∧ e = .signed := by
  simp [assess, Form.complete]
  grind

theorem incomplete_review (f : Form) (h : f.complete = false) (w e : Receipt) :
    assess (.agreed (.issued f w e) none) = .review := by
  simp [assess, h]

theorem pending_iff (f : Form) (h : f.complete = true) (w e : Receipt) :
    assess (.agreed (.issued f w e) none) = .awaitReceipts ↔
    w ≠ .signed ∨ e ≠ .signed := by
  cases w <;> cases e <;> simp [assess, h]

/-- 任一方先签，另一方从未送达或已送达未签转为签收。 -/
theorem second_signature (f : Form) (h : f.complete = true) (r : Receipt) (hr : r ≠ .signed) :
    assess (.agreed (.issued f .signed r) none) = .awaitReceipts ∧
    assess (.agreed (.issued f r .signed) none) = .awaitReceipts ∧
    assess (.agreed (.issued f .signed .signed) none) = .effective := by
  simp [assess, h, hr]

theorem repudiation_before_issue (p : Party) :
    assess (.agreed .unmade (some p)) = .promptAward := rfl

theorem repudiation_before_service (p : Party) (f : Form) :
    assess (.agreed (.issued f .unserved .unserved) (some p)) = .promptAward := rfl

theorem repudiation_after_service_review (p : Party) (f : Form) (w e : Receipt)
    (h : w ≠ .unserved ∨ e ≠ .unserved) :
    assess (.agreed (.issued f w e) (some p)) = .review := by
  rcases h with hw | he
  · simp [assess, hw]
  · simp [assess, he]

end CnLaw.Semantics.LaborArbitrationMediation
