import CnLaw.Generated.Social.MedicalSecurityFundRegulation

/-!
《医疗保障基金使用监督管理条例》第十七条第一、二款，限购药身份核验。
本人凭证的持有、主动出示和妥善保管分别由外部核实，代购材料不能替代这些事实。
-/
namespace CnLaw.Semantics.MedicalProxyPurchase

structure Credential where
  holdsOwn : Bool
  presentsForInspection : Bool
  keptSafely : Bool

def credentialDuties (c : Credential) : Bool :=
  c.holdsOwn && c.presentsForInspection && c.keptSafely

theorem credentialDuties_iff (c : Credential) :
    credentialDuties c = true ↔
      c.holdsOwn = true ∧ c.presentsForInspection = true ∧ c.keptSafely = true := by
  simp [credentialDuties, and_assoc]

/-- 已核实的购药情形。冒名由外部认定，无法确定购药身份时用 unresolved。 -/
inductive Purchase where
  | personal
  | entrusted (specialNeedConfirmed : Bool)
  | impersonation
  | unresolved
  deriving DecidableEq, Repr

structure Proofs where
  principal : Bool
  agent : Bool
  deriving Repr

inductive Result where
  | personal | review | impersonation
  | missingBoth | missingPrincipal | missingAgent | complete
  deriving DecidableEq, Repr

/-- 只判断是否进入特殊原因代购分支及双方身份证明的提供情况。 -/
def check (p : Purchase) (ids : Proofs) : Result :=
  match p with
  | .personal => .personal
  | .impersonation => .impersonation
  | .unresolved | .entrusted false => .review
  | .entrusted true =>
    match ids.principal, ids.agent with
    | true, true => .complete
    | true, false => .missingAgent
    | false, true => .missingPrincipal
    | false, false => .missingBoth

theorem complete_iff (p : Purchase) (ids : Proofs) :
    check p ids = .complete ↔
      p = .entrusted true ∧ ids.principal = true ∧ ids.agent = true := by
  obtain ⟨a, b⟩ := ids
  cases p <;> cases a <;> cases b <;> simp [check] <;> split <;> simp_all

theorem missing_iff (p : Purchase) (ids : Proofs) :
    (check p ids = .missingAgent ↔
      p = .entrusted true ∧ ids.principal = true ∧ ids.agent = false) ∧
    (check p ids = .missingPrincipal ↔
      p = .entrusted true ∧ ids.principal = false ∧ ids.agent = true) ∧
    (check p ids = .missingBoth ↔
      p = .entrusted true ∧ ids.principal = false ∧ ids.agent = false) := by
  obtain ⟨a, b⟩ := ids
  cases p <;> cases a <;> cases b <;> simp [check] <;> split <;> simp_all

theorem scope_iff (p : Purchase) (ids : Proofs) :
    (check p ids = .personal ↔ p = .personal) ∧
    (check p ids = .impersonation ↔ p = .impersonation) ∧
    (check p ids = .review ↔ p = .unresolved ∨ p = .entrusted false) := by
  cases p with
  | entrusted need =>
    obtain ⟨a, b⟩ := ids
    cases need <;> cases a <;> cases b <;> decide
  | _ => simp [check]

theorem supply_agent (p : Purchase) (ids : Proofs)
    (h : check p ids = .missingAgent) :
    check p { ids with agent := true } = .complete := by
  obtain ⟨hp, ha, _⟩ := (missing_iff p ids).1.mp h
  exact (complete_iff _ _).mpr ⟨hp, ha, rfl⟩

end CnLaw.Semantics.MedicalProxyPurchase
