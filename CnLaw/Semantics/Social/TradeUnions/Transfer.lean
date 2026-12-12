/-!
《中华人民共和国工会法》（2021 修正，2022-01-01 起施行）第十八条第一款、第五十二条第一款。
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=94673
仅讨论工会工作人员的工作调动。任期状态由外部核定，余下不足整月仍属任内。
-/
namespace CnLaw.Semantics.UnionTransfer

inductive Position where
  | chair | viceChair | otherStaff
  deriving DecidableEq

inductive Term where
  | unexpired (wholeMonthsLeft : Nat)
  | expired
  deriving DecidableEq

inductive Consent where
  | both | needCommittee | needHigherUnion | needBoth
  deriving DecidableEq

inductive Protection where
  | outside
  | noArbitraryTransfer
  /-- 仍不得随意调动。仅报告因工作需要调动时的同意情况。 -/
  | workNeed (consent : Consent)
  deriving DecidableEq

def approvals (committee higher : Bool) : Consent :=
  match committee, higher with
  | true, true => .both
  | false, true => .needCommittee
  | true, false => .needHigherUnion
  | false, false => .needBoth

def checkTransfer (p : Position) (t : Term) (work committee higher : Bool) : Protection :=
  match p, t with
  | .otherStaff, _ | _, .expired => .outside
  | _, .unexpired _ =>
    if work then .workNeed (approvals committee higher) else .noArbitraryTransfer

theorem outside_iff (p : Position) (t : Term) (w c h : Bool) :
    checkTransfer p t w c h = .outside ↔ p = .otherStaff ∨ t = .expired := by
  cases p <;> cases t <;> cases w <;> simp [checkTransfer]

theorem protected_term (p : Position) (hp : p ≠ .otherStaff) (m : Nat) (w c h : Bool) :
    checkTransfer p (.unexpired m) w c h =
      if w then .workNeed (approvals c h) else .noArbitraryTransfer := by
  cases p <;> simp_all [checkTransfer]

theorem consent_boundaries (c h : Bool) :
    (approvals c h = .both ↔ c = true ∧ h = true) ∧
    (approvals c h = .needCommittee ↔ c = false ∧ h = true) ∧
    (approvals c h = .needHigherUnion ↔ c = true ∧ h = false) ∧
    (approvals c h = .needBoth ↔ c = false ∧ h = false) := by
  cases c <;> cases h <;> decide

/-- 同一次调岗的独立认定。none 表示待核，some false 表示明确不成立。 -/
structure Findings where
  violatesLaw : Option Bool
  lawfulPerformance : Option Bool
  postChanged : Option Bool
  noJustCause : Option Bool
  retaliation : Option Bool
  lossCaused : Option Bool

def elements (f : Findings) : List (Option Bool) :=
  [f.violatesLaw, f.lawfulPerformance, f.postChanged, f.noJustCause, f.retaliation]

inductive Remedy where
  | notTriggered | pending
  /-- 劳动行政部门责令改正、恢复原工作。赔偿另依所造成的损失判断。 -/
  | correctAndRestore (compensation : Option Bool)
  deriving DecidableEq

def remedy (f : Findings) : Remedy :=
  if some false ∈ elements f then .notTriggered
  else if none ∈ elements f then .pending
  else .correctAndRestore f.lossCaused

theorem not_triggered_iff (f : Findings) :
    remedy f = .notTriggered ↔ some false ∈ elements f := by
  unfold remedy
  repeat' split <;> simp_all

theorem pending_iff (f : Findings) :
    remedy f = .pending ↔ some false ∉ elements f ∧ none ∈ elements f := by
  unfold remedy
  repeat' split <;> simp_all

theorem restore_iff (f : Findings) (pay : Option Bool) :
    remedy f = .correctAndRestore pay ↔
      f.violatesLaw = some true ∧ f.lawfulPerformance = some true ∧
      f.postChanged = some true ∧ f.noJustCause = some true ∧
      f.retaliation = some true ∧ f.lossCaused = pay := by
  have confirmed (x : Option Bool) : x = some true ↔ x ≠ some false ∧ x ≠ none := by
    cases x with
    | none => decide
    | some b => cases b <;> decide
  simp only [remedy, elements, List.mem_cons, List.not_mem_nil, or_false, confirmed]
  repeat' split <;> simp <;> grind

/-- 即使另已确认违法、依法履职、已调岗且无正当理由，报复事实仍须单独核实。 -/
theorem missing_consent_not_enough (p : Position) (hp : p ≠ .otherStaff)
    (m : Nat) (c h : Bool) (missing : c = false ∨ h = false) (loss : Option Bool) :
    checkTransfer p (.unexpired m) true c h ≠ .workNeed .both ∧
    remedy ⟨some true, some true, some true, some true, none, loss⟩ = .pending ∧
    remedy ⟨some true, some true, some true, some true, some false, loss⟩ = .notTriggered := by
  rw [protected_term p hp]
  cases c <;> cases h <;> simp_all [approvals, remedy, elements]

theorem six_month_case :
    checkTransfer .viceChair (.unexpired 6) true true false = .workNeed .needHigherUnion ∧
    remedy ⟨none, none, none, none, none, none⟩ = .pending := by decide

def demoOutput : IO Unit := do
  let consent := checkTransfer .viceChair (.unexpired 6) true true false
  let relief := remedy ⟨none, none, none, none, none, none⟩
  if consent = .workNeed .needHigherUnion ∧ relief = .pending then
    IO.println "《工会法》第18、52条：副主席任期余6个月，因工作需要调岗，仅本级工会委员会同意，尚缺上一级工会同意。打击报复待核。"
  else
    throw <| IO.userError "工会调岗算例与核验结果不符"

end CnLaw.Semantics.UnionTransfer
