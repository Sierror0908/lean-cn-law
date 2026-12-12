import CnLaw.Semantics.CivilCommercial.Contracts.SuretyshipContract

/-!
《担保制度解释》（法释〔2020〕28号）第36条与《民法典》第552、686条，均自2021年1月1日起施行。
仅处理第三人向债权人提供的增信承诺文件。单一承诺解释完毕后，记录仍可能成立的两种解释。
二者皆留仅指难辨保证与加入，皆排除须有肯定结论。证据待核或多项独立承诺不作此输入。
-/
namespace CnLaw.Semantics.CreditSupport
open SuretyshipContract

structure Document where
  title : String
  suretyPossible : Bool
  accessionPossible : Bool
  deriving Repr

inductive Route where
  | applySuretyRules
  | debtAccession
  | deemSurety
  | otherUndertaking
  deriving Repr, DecidableEq

def classify (d : Document) : Route :=
  match d.suretyPossible, d.accessionPossible with
  | true, false => .applySuretyRules
  | false, true => .debtAccession
  | true, true => .deemSurety
  | false, false => .otherUndertaking

/-- 逐款独立列出各路径所要求的解释结果。 -/
def fits (d : Document) : Route → Prop
  | .applySuretyRules => d.suretyPossible = true ∧ d.accessionPossible = false
  | .debtAccession => d.accessionPossible = true ∧ d.suretyPossible = false
  | .deemSurety => d.suretyPossible = true ∧ d.accessionPossible = true
  | .otherUndertaking => d.suretyPossible = false ∧ d.accessionPossible = false

theorem unique_route (d : Document) :
    fits d (classify d) ∧ ∀ r, fits d r → r = classify d := by
  rcases d with ⟨_, s, a⟩
  cases s <;> cases a <;> constructor
  all_goals first | exact ⟨rfl, rfl⟩ | (intro r; cases r <;> simp [fits, classify])

theorem title_independent (d : Document) (name : String) :
    classify { d with title := name } = classify d := rfl

/-- 第一款以债权人请求承担保证责任为条件。第三款的定性不以提出请求为条件。 -/
def reviewSuretyClaim (d : Document) (requested : Bool) (clause : GuaranteeModeClause) :
    Option GuaranteeMode :=
  if requested then
    match classify d with
    | .applySuretyRules | .deemSurety => some (resolveGuaranteeMode clause)
    | _ => none
  else none

/-- 第552条直接向债权人表示路径。合理期限状态和所审债务部分是否在自愿范围内由外部核定。 -/
inductive Response where
  | pending
  | timelyExpressRefusal
  | noTimelyExpressRefusal
  deriving Repr, DecidableEq

def jointDebtClaim (d : Document) (response : Response) (withinScope : Bool) : Bool :=
  classify d == .debtAccession && response == .noTimelyExpressRefusal && withinScope

theorem jointDebtClaim_iff (d : Document) (response : Response) (withinScope : Bool) :
    jointDebtClaim d response withinScope = true ↔
      d.accessionPossible = true ∧ d.suretyPossible = false ∧
      response = .noTimelyExpressRefusal ∧ withinScope = true := by
  rcases d with ⟨_, s, a⟩
  cases s <;> cases a <;> simp [jointDebtClaim, classify]

theorem suretyClaim_iff (d : Document) (requested : Bool) (clause : GuaranteeModeClause)
    (mode : GuaranteeMode) :
    reviewSuretyClaim d requested clause = some mode ↔
      requested = true ∧ d.suretyPossible = true ∧ resolveGuaranteeMode clause = mode := by
  rcases d with ⟨_, s, a⟩
  cases requested <;> cases s <;> cases a <;> simp [reviewSuretyClaim, classify]

theorem ambiguity (d : Document) (hs : d.suretyPossible = true)
    (ha : d.accessionPossible = true) (response : Response) (withinScope : Bool) :
    classify d = .deemSurety ∧ classify d ≠ .debtAccession ∧
    jointDebtClaim d response withinScope = false ∧
    reviewSuretyClaim d true .noneOrUnclear = some .general := by
  simp [classify, hs, ha, jointDebtClaim, reviewSuretyClaim, art686_default_mode_is_general]

inductive Claim where
  | surety | jointLiability | performance | correspondingCivilLiability
  deriving Repr, DecidableEq

inductive Treatment where
  | unsupported | reserved
  deriving Repr, DecidableEq

/-- 第四款专用。保留请求不预判胜诉。其余三款不适用本处理。 -/
def paragraphFour (d : Document) (claim : Claim) : Option Treatment :=
  match classify d with
  | .otherUndertaking =>
    match claim with
    | .surety | .jointLiability => some .unsupported
    | .performance | .correspondingCivilLiability => some .reserved
  | _ => none

theorem residual_iff (d : Document) (claim : Claim) :
    (paragraphFour d claim).isSome = true ↔
      d.suretyPossible = false ∧ d.accessionPossible = false := by
  rcases d with ⟨_, s, a⟩
  cases s <;> cases a <;> cases claim <;> simp [paragraphFour, classify]

theorem residual_claims (d : Document) (hs : d.suretyPossible = false)
    (ha : d.accessionPossible = false) :
    paragraphFour d .surety = some .unsupported ∧
    paragraphFour d .jointLiability = some .unsupported ∧
    paragraphFour d .performance = some .reserved ∧
    paragraphFour d .correspondingCivilLiability = some .reserved := by
  simp [paragraphFour, classify, hs, ha]

theorem liquidity_support :
    classify ⟨"流动性支持", false, true⟩ = .debtAccession ∧
    classify ⟨"流动性支持", true, true⟩ = .deemSurety ∧
    reviewSuretyClaim ⟨"流动性支持", true, true⟩ true .noneOrUnclear = some .general := by
  decide

end CnLaw.Semantics.CreditSupport
