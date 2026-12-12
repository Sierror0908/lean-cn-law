/-!
《中华人民共和国工会法》（2021 年修正，2022-01-01 起施行）第 44 条。
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=94673
同一笔应拨工会经费。两次申请分别在各自时点评估，不从拒缴推定已发令。
-/
namespace CnLaw.Semantics.UnionPaymentOrder

inductive Payer where
  | enterprise | publicInstitution | socialOrganization | other
  deriving DecidableEq

inductive Applicant where
  | grassroots | higher | otherUnion | nonUnion
  deriving DecidableEq

inductive Conduct where
  | delay | refusal | neither
  deriving DecidableEq

/-- 申请时已查明的事实。正当理由和拨缴义务均须外部认定。 -/
structure Claim where
  payer : Payer
  conduct : Conduct
  justified : Bool

/-- 只核验前句的实体及主体条件，向当地人民法院申请的其他程序条件另核。 -/
def orderBasis (c : Claim) (a : Applicant) : Bool :=
  c.payer != .other && c.conduct != .neither && !c.justified &&
    (a == .grassroots || a == .higher)

/-- 就本笔经费中支付令覆盖的部分评估。有效令的期间、异议和拒不执行分别认定。
期间以收到支付令后的法定十五日期间为准，异议待审时不得确认无障碍。 -/
inductive OrderState where
  | absent | ineffective | performed
  | outstanding (periodExpired objectionClear refused : Bool)
  deriving DecidableEq

/-- 后句称“工会”。是否为该令适格债权人及其余法定执行条件由外部核实。 -/
def maySeekExecution (a : Applicant) (s : OrderState)
    (creditor otherRequirements : Bool) : Bool :=
  a != .nonUnion && creditor && otherRequirements && (match s with
    | .outstanding expired clear refused => expired && clear && refused
    | _ => false)

theorem orderBasis_iff (c : Claim) (a : Applicant) :
    orderBasis c a = true ↔
      (c.payer = .enterprise ∨ c.payer = .publicInstitution ∨ c.payer = .socialOrganization) ∧
      (c.conduct = .delay ∨ c.conduct = .refusal) ∧ c.justified = false ∧
      (a = .grassroots ∨ a = .higher) := by
  rcases c with ⟨p, d, j⟩
  cases p <;> cases d <;> simp [orderBasis]

theorem justified_excluded (p : Payer) (d : Conduct) (a : Applicant) :
    orderBasis ⟨p, d, true⟩ a = false := by
  simp [orderBasis]

theorem execution_iff (a : Applicant) (s : OrderState) (creditor rest : Bool) :
    maySeekExecution a s creditor rest = true ↔
      (a = .grassroots ∨ a = .higher ∨ a = .otherUnion) ∧
      creditor = true ∧ rest = true ∧ s = .outstanding true true true := by
  cases s with
  | outstanding expired clear refused =>
    cases a <;> cases expired <;> cases clear <;> cases refused <;>
      simp [maySeekExecution]
  | _ => simp [maySeekExecution]

theorem execution_blocked (a : Applicant) (s : OrderState) (creditor rest : Bool)
    (h : s = .absent ∨ s = .ineffective ∨ s = .performed) :
    maySeekExecution a s creditor rest = false := by
  rcases h with rfl | rfl | rfl <;> simp [maySeekExecution]

theorem premature_or_contested (a : Applicant) (expired clear refused creditor rest : Bool)
    (h : expired = false ∨ clear = false ∨ refused = false) :
    maySeekExecution a (.outstanding expired clear refused) creditor rest = false := by
  rcases h with rfl | rfl | rfl <;> simp [maySeekExecution]

theorem both_applicants (c : Claim) :
    orderBasis c .grassroots = orderBasis c .higher := by
  simp [orderBasis]

/-- 企业无正当理由拒缴两个月。第44条未设月数门槛。 -/
private def enterpriseClaim : Claim := ⟨.enterprise, .refusal, false⟩

example : orderBasis enterpriseClaim .higher = true ∧
    maySeekExecution .higher .absent true true = false ∧
    maySeekExecution .higher (.outstanding true true true) true true = true := by decide

def demoOutput : IO Unit := do
  IO.println s!"工会法第44条：企业无正当理由拒缴两个月，上级工会申请支付令依据 {orderBasis enterpriseClaim .higher}"
  IO.println s!"  其他条件具备时申请执行：无令 {maySeekExecution .higher .absent true true}，期满拒不执行有效令 {maySeekExecution .higher (.outstanding true true true) true true}"

end CnLaw.Semantics.UnionPaymentOrder
