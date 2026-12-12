import CnLaw.Kernel.Basic

/-!
行政复议法（2024-01-01 施行）第 13、39、56、58、59、88 条，
实施条例（国务院令第 836 号，2026-07-01 施行）第 53 条。
仅讨论向复议机关提出的申请。主申请、文件分类和权限由外部核实。
法源、版本与计时边界见 docs/legal-mapping.md。
-/
namespace CnLaw.Semantics.IncidentalReview

inductive Issuer where
  | stateCouncilDepartment
  | localGovernmentAtOrAboveCounty
  | departmentAtOrAboveCounty
  | townshipOrTown
  | organizationAuthorizedByLawRegulationOrRule
  | other
  deriving DecidableEq, Repr

/-- 内核的层级表未单列地方政府规章。 -/
inductive Instrument where
  | classified (level : NormLevel)
  | localGovernmentRule
  deriving DecidableEq, Repr

/-- 补提时点相对于决定作出时点，按事件先后而非日期比较。 -/
inductive Filing where
  | joint
  | supplement (knownAtApplication : Bool) (relativeToDecision : Ordering)
  deriving DecidableEq, Repr

structure Request where
  issuer : Issuer
  instrument : Instrument
  reliedOn : Bool
  allegesIllegality : Bool
  filing : Filing
  deriving Repr

def eligible (r : Request) : Bool :=
  r.reliedOn && r.allegesIllegality &&
    decide (r.issuer ≠ .other) &&
    decide (r.instrument = .classified .normativeDocument) &&
    match r.filing with
    | .joint => true
    | .supplement known order => !known && decide (order = .lt)

inductive Route where
  | outside
  | handle
  | referToCompetentAdministration
  deriving DecidableEq, Repr

def route (r : Request) (hasPower : Bool) : Route :=
  if eligible r then
    if hasPower then .handle else .referToCompetentAdministration
  else .outside

theorem eligible_iff (r : Request) :
    eligible r = true ↔ r.reliedOn = true ∧ r.allegesIllegality = true ∧
      r.issuer ≠ .other ∧ r.instrument = .classified .normativeDocument ∧
      (r.filing = .joint ∨ r.filing = .supplement false .lt) := by
  cases h : r.filing with
  | joint => simp [eligible, h, and_assoc]
  | supplement known order => simp [eligible, h, and_assoc]

theorem supplement_iff (r : Request) (known : Bool) (order : Ordering) :
    eligible { r with filing := .supplement known order } = true ↔
      eligible { r with filing := .joint } = true ∧ known = false ∧ order = .lt := by
  simp [eligible_iff, and_assoc]

theorem rules_excluded (r : Request) (p : Bool)
    (h : r.instrument = .classified .departmentalRule ∨ r.instrument = .localGovernmentRule) :
    route r p = .outside := by
  rcases h with h | h <;> simp [route, eligible, h]

theorem routing_iff (r : Request) (p : Bool) :
    (route r p = .outside ↔ eligible r = false) ∧
    (route r p = .handle ↔ eligible r = true ∧ p = true) ∧
    (route r p = .referToCompetentAdministration ↔ eligible r = true ∧ p = false) := by
  cases h : eligible r <;> cases p <;> simp [route, h]

/-- 输入为依法折算的期间计数，休假日、末日顺延等在外部处理。 -/
structure Elapsed where
  daysFromSuspension : Nat
  workdaysFromSuspension : Nat
  workdaysFromNoticeReceipt : Nat
  deriving Repr

inductive Step where
  | handling
  | referralToCompetentAdministration
  | writtenNotice
  | writtenReplyWithMaterials
  deriving DecidableEq, Repr

/-- 单项义务是否适用且在期内，不判定整个程序是否合法。 -/
def timely (path : Route) (step : Step) (t : Elapsed) : Bool :=
  match path, step with
  | .handle, .handling => decide (t.daysFromSuspension ≤ 30)
  | .referToCompetentAdministration, .referralToCompetentAdministration =>
      decide (t.workdaysFromSuspension ≤ 7)
  | .handle, .writtenNotice => decide (t.workdaysFromSuspension ≤ 3)
  | .handle, .writtenReplyWithMaterials => decide (t.workdaysFromNoticeReceipt ≤ 10)
  | _, _ => false

theorem handling_iff (r : Request) (p : Bool) (t : Elapsed) :
    timely (route r p) .handling t = true ↔
      eligible r = true ∧ p = true ∧ t.daysFromSuspension ≤ 30 := by
  cases h : eligible r <;> cases p <;> simp [route, h, timely]

theorem referral_iff (r : Request) (p : Bool) (t : Elapsed) :
    timely (route r p) .referralToCompetentAdministration t = true ↔
      eligible r = true ∧ p = false ∧ t.workdaysFromSuspension ≤ 7 := by
  cases h : eligible r <;> cases p <;> simp [route, h, timely]

theorem referral_cannot_replace_handling (r : Request) (t : Elapsed) :
    timely (route r true) .referralToCompetentAdministration t = false := by
  simp [← Bool.not_eq_true, referral_iff]

theorem notice_and_reply_iff (r : Request) (p : Bool) (t : Elapsed) :
    (timely (route r p) .writtenNotice t = true ↔
      eligible r = true ∧ p = true ∧ t.workdaysFromSuspension ≤ 3) ∧
    (timely (route r p) .writtenReplyWithMaterials t = true ↔
      eligible r = true ∧ p = true ∧ t.workdaysFromNoticeReceipt ≤ 10) := by
  cases h : eligible r <;> cases p <;> simp [route, h, timely]

inductive Finding where
  | lawful
  | beyondPowerOrContraryToHigherLaw
  deriving DecidableEq, Repr

inductive Outcome where
  | informInDecision
  | stopEnforcementAndOrderCorrection
  deriving DecidableEq, Repr

def outcome (path : Route) (finding : Finding) : Option Outcome :=
  match path, finding with
  | .handle, .lawful => some .informInDecision
  | .handle, .beyondPowerOrContraryToHigherLaw => some .stopEnforcementAndOrderCorrection
  | _, _ => none

theorem outcome_iff (r : Request) (p : Bool) (f : Finding) :
    (outcome (route r p) f = none ↔ eligible r = false ∨ p = false) ∧
    (outcome (route r p) f = some .informInDecision ↔
      eligible r = true ∧ p = true ∧ f = .lawful) ∧
    (outcome (route r p) f = some .stopEnforcementAndOrderCorrection ↔
      eligible r = true ∧ p = true ∧ f = .beyondPowerOrContraryToHigherLaw) := by
  cases h : eligible r <;> cases p <;> cases f <;> simp [route, h, outcome]

theorem county_example :
    let county : Request := ⟨.localGovernmentAtOrAboveCounty, .classified .normativeDocument,
      true, true, .supplement false .lt⟩
    route county false = .referToCompetentAdministration ∧
    route county true = .handle ∧
    route { county with issuer := .stateCouncilDepartment, instrument := .classified .departmentalRule } false = .outside := by decide

theorem deadline_examples :
    timely .handle .handling ⟨30, 21, 0⟩ = true ∧
    timely .handle .handling ⟨31, 22, 0⟩ = false ∧
    timely .referToCompetentAdministration .referralToCompetentAdministration ⟨9, 7, 0⟩ = true ∧
    timely .referToCompetentAdministration .referralToCompetentAdministration ⟨10, 8, 0⟩ = false ∧
    timely .handle .writtenNotice ⟨5, 3, 0⟩ = true ∧
    timely .handle .writtenNotice ⟨6, 4, 0⟩ = false ∧
    timely .handle .writtenReplyWithMaterials ⟨18, 13, 10⟩ = true ∧
    timely .handle .writtenReplyWithMaterials ⟨19, 14, 11⟩ = false := by decide

end CnLaw.Semantics.IncidentalReview
