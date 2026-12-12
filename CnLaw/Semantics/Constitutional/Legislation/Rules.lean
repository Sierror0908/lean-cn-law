import CnLaw.Semantics.Constitutional.Legislation.LocalLegislation

/-! Departmental and local government rules (Arts. 91–97, 2023 Legislation Law). -/
namespace CnLaw.Semantics.Legislation.Rules

open LocalLegislation

inductive Department where
  | ministry | commission | centralBank | auditOffice | directlyManaged
  | institutionSpecifiedByLaw | other
  deriving DecidableEq

def competentDepartment (d : Department) (administrativeFunctions : Bool) : Bool :=
  match d with
  | .directlyManaged => administrativeFunctions
  | .other => false
  | _ => true

structure Effects where
  rightsReduced : Bool
  obligationsAdded : Bool
  departmentalPowersAdded : Bool
  statutoryDutiesReduced : Bool

/-- Arts. 91(2) and 93(6). A basis for the proposed specific effect is
separate from the general enabling source for the instrument. -/
def individualRestriction (e : Effects) := e.rightsReduced || e.obligationsAdded

def departmentalEffectAllowed (effectHasBasis : Bool) (e : Effects) : Bool :=
  effectHasBasis || !(individualRestriction e || e.departmentalPowersAdded || e.statutoryDutiesReduced)

def localEffectAllowed (effectHasBasis : Bool) (e : Effects) : Bool :=
  effectHasBasis || !individualRestriction e

theorem departmental_implies_personal_safeguard (e : Effects) (basis : Bool) :
    departmentalEffectAllowed basis e = true → localEffectAllowed basis e = true := by
  intro h
  cases basis <;> simp_all [departmentalEffectAllowed, localEffectAllowed]

/-- Art. 91. Within the department's own competence and implementing a law
or State Council administrative regulation, decision or order. -/
def departmentalRule (dept : Department) (adminFunctions inRemit implementsSource effectBasis : Bool)
    (effects : Effects) : Bool :=
  competentDepartment dept adminFunctions && inRemit && implementsSource &&
    departmentalEffectAllowed effectBasis effects

/-- Art. 92. Count distinct affected competent departments. The joint route
requires joint adoption by the relevant departments (verified as input).
Below two departments this article imposes no joint-action requirement. -/
inductive CrossDepartmentRoute where | submitToStateCouncil | jointRule | unilateral
  deriving DecidableEq

def coordinationSatisfied (affected : Nat) (route : CrossDepartmentRoute) (allConcerned : Bool) : Bool :=
  decide (affected < 2) || route == .submitToStateCouncil || (route == .jointRule && allConcerned)

theorem unilateral_boundary (affected : Nat) (allConcerned : Bool) :
    coordinationSatisfied affected .unilateral allConcerned = true ↔ affected < 2 := by
  simp [coordinationSatisfied]

structure GovernmentFacts where
  basedOnLawAdminOrProvincialLocalRegulation : Bool
  implementsLawAdminOrLocalRegulation : Bool
  concreteLocalAdministration : Bool
  cityMatter : Bool
  provincialStartReached : Bool
  needsLocalRegulation : Bool
  conditionsMature : Bool
  administrativeUrgency : Bool

/-- Art. 93(1)–(5). The provisional route still observes territorial and
source constraints. An ordinary route cannot substitute for the specific
gate where a local regulation is needed but conditions are immature. -/
def localRule (level : Level) (c : CityClass) (f : GovernmentFacts) : Bool :=
  f.basedOnLawAdminOrProvincialLocalRegulation &&
  (f.implementsLawAdminOrLocalRegulation || f.concreteLocalAdministration) &&
  (level == .province || f.cityMatter) && mayStart level c f.provincialStartReached &&
  (!f.needsLocalRegulation || (!f.conditionsMature && f.administrativeUrgency))

theorem mature_matter_requires_local_regulation (level : Level) (c : CityClass) (f : GovernmentFacts) :
    localRule level c {f with needsLocalRegulation := true, conditionsMature := true} = false := by
  simp [localRule]

def priorOutsideScopeContinues (level : Level) (existing outsideCitySubjects : Bool) : Bool :=
  level != .province && existing && outsideCitySubjects

/-- Art. 93(5). Anniversary is the legally computed two-year anniversary of
implementation. The duty is to request legislation from the people's congress
at the same level or its standing committee for continuing measures. -/
def mustRequestLocalLegislation (provisional continuingMeasuresNeeded : Bool)
    (anniversary asOf : Nat) : Bool :=
  provisional && continuingMeasuresNeeded && decide (anniversary ≤ asOf)

theorem local_request_iff (provisional need : Bool) (anniversary day : Nat) :
    mustRequestLocalLegislation provisional need anniversary day = true ↔
      provisional = true ∧ need = true ∧ anniversary ≤ day := by
  simp [mustRequestLocalLegislation, and_assoc]

theorem two_year_boundary (previousDay : Nat) :
    mustRequestLocalLegislation true true (previousDay+1) previousDay = false ∧
    mustRequestLocalLegislation true true (previousDay+1) (previousDay+1) = true := by
  simp [mustRequestLocalLegislation]

inductive RuleKind where | departmental | localGovernment deriving DecidableEq
inductive Meeting where
  | ministry | commission | governmentExecutive | governmentPlenary | other
  deriving DecidableEq

/-- Art. 95, meeting type for the relevant institution. -/
def meetingAuthorized : RuleKind → Meeting → Bool
  | .departmental, .ministry | .departmental, .commission
  | .localGovernment, .governmentExecutive | .localGovernment, .governmentPlenary => true
  | _, _ => false

inductive GovernmentIssuer where
  | department | province | autonomousRegion | municipality | districtCity | autonomousPrefecture
  deriving DecidableEq

inductive Head where | departmentHead | governor | regionChair | mayor | prefect deriving DecidableEq

/-- Art. 96. The order is signed by the head of the actual issuing institution. -/
def signingHead : GovernmentIssuer → Head
  | .department => .departmentHead
  | .province => .governor
  | .autonomousRegion => .regionChair
  | .municipality | .districtCity => .mayor
  | .autonomousPrefecture => .prefect

theorem mayor_signs_iff (issuer : GovernmentIssuer) :
    signingHead issuer = .mayor ↔ issuer = .municipality ∨ issuer = .districtCity := by
  cases issuer <;> decide

end CnLaw.Semantics.Legislation.Rules
