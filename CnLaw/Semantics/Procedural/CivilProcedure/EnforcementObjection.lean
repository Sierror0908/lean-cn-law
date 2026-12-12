import Init

/-!
民事诉讼法（2023 年修正）第 236、238 条，法释〔2025〕10 号第一条。
限执行中主体适格、已受理的单一书面异议。审查认定由外部提供。
天数为自相应事件起已经过的日数，事件当日为 0，限通常期间。
-/
namespace CnLaw.Semantics.EnforcementObjection

inductive Extent where
  | full | partialOnly
  deriving DecidableEq, Repr

/-- 行为异议由当事人或利害关系人提出。none 表示经审查不成立。
标的异议由案外人提出，分别核实权属、合法真实、排除效力。 -/
inductive Objection where
  | conduct (upheld : Option Extent) (canChange : Bool)
  | asset (holder validAndGenuine excludes : Bool)
  deriving DecidableEq, Repr

inductive Ruling where
  | reject | revoke | modify | declareUpheld (extent : Extent) | suspendAsset
  deriving DecidableEq, Repr

/-- 执行异议和复议规定第 17、24 条。中止仅及本项标的。 -/
def rule : Objection → Ruling
  | .conduct none _ => .reject
  | .conduct (some e) false => .declareUpheld e
  | .conduct (some .full) true => .revoke
  | .conduct (some .partialOnly) true => .modify
  | .asset h v x => if h && v && x then .suspendAsset else .reject

/-- 从收到书面异议起算。逾期审查不改变应作裁定的内容。 -/
def review (o : Objection) (sinceReceipt : Nat) : Bool × Ruling :=
  (decide (sinceReceipt ≤ 15), rule o)

inductive Challenge where
  | accepts
  | contestsConduct
  | originalError
  | outsiderExclude
  | applicantContinue
  | unresolved
  deriving DecidableEq, Repr

inductive Route where
  | reconsiderOneLevelUp | sueAtRulingCourt | trialSupervision | expired
  deriving DecidableEq, Repr

/-- outsiderExclude 与 applicantContinue均已明确、与原判决裁定无关且满足一般起诉条件。
none 表示未启动或本模型不能确定路径。审判监督只标示程序方向。 -/
def route (o : Objection) (c : Challenge) (sinceService : Nat) : Option Route :=
  match o, c with
  | .conduct .., .contestsConduct =>
      some (if sinceService ≤ 10 then .reconsiderOneLevelUp else .expired)
  | .asset .., .originalError => some .trialSupervision
  | .asset .., .outsiderExclude | .asset .., .applicantContinue =>
      if (rule o == .reject && c == .outsiderExclude) ||
          (rule o == .suspendAsset && c == .applicantContinue) then
        some (if sinceService ≤ 15 then .sueAtRulingCourt else .expired)
      else none
  | _, _ => none

/-- 解释第一条第二款。限案外人因超过规定第六条期限而被裁定不予受理。
此处只列另行主张的可能性，不判断对不予受理裁定本身的救济。 -/
inductive Filing where
  | heard (o : Objection)
  | lateOutsiderRefused
  deriving Repr

inductive NextStep where
  | afterReview (result : Option Route)
  | mayClaimSeparately
  deriving Repr, DecidableEq

def nextStep (f : Filing) (c : Challenge) (d : Nat) : NextStep :=
  match f with
  | .heard o => .afterReview (route o c d)
  | .lateOutsiderRefused => .mayClaimSeparately

theorem review_window (o : Objection) (r : Nat) :
    (review o r).1 = true ↔ r ≤ 15 := by simp [review]

theorem review_late (o : Objection) (r : Nat) (late : 15 < r) :
    review o r = (false, rule o) := by simp [review, Nat.not_le.mpr late]

theorem conduct_rulings (e : Extent) (b : Bool) :
    rule (.conduct none b) = .reject ∧
    rule (.conduct (some e) false) = .declareUpheld e ∧
    rule (.conduct (some e) true) = (if e = .full then .revoke else .modify) := by
  cases e <;> simp [rule]

theorem suspension_iff (h v x : Bool) :
    rule (.asset h v x) = .suspendAsset ↔ h ∧ v ∧ x := by
  simp [rule, and_assoc]

theorem asset_rejected_iff (h v x : Bool) :
    rule (.asset h v x) = .reject ↔ h = false ∨ v = false ∨ x = false := by
  cases h <;> cases v <;> cases x <;> decide

theorem reconsideration_iff (e : Option Extent) (b : Bool) (c : Challenge) (d : Nat) :
    route (.conduct e b) c d = some .reconsiderOneLevelUp ↔
      c = .contestsConduct ∧ d ≤ 10 := by
  cases c <;> simp [route]

theorem suit_iff (h v x : Bool) (c : Challenge) (d : Nat) :
    route (.asset h v x) c d = some .sueAtRulingCourt ↔
      d ≤ 15 ∧ ((c = .outsiderExclude ∧ rule (.asset h v x) = .reject) ∨
        (c = .applicantContinue ∧ rule (.asset h v x) = .suspendAsset)) := by
  cases c <;> simp [route, and_comm]

theorem no_exchange (e : Option Extent) (b h v x : Bool) (c : Challenge) (d : Nat) :
    route (.conduct e b) c d ≠ some .sueAtRulingCourt ∧
    route (.asset h v x) c d ≠ some .reconsiderOneLevelUp := by
  cases c <;> simp [route] <;> split <;> simp <;> split <;> simp

theorem supervision_iff (h v x : Bool) (c : Challenge) (d : Nat) :
    route (.asset h v x) c d = some .trialSupervision ↔ c = .originalError := by
  cases c <;> simp [route] <;> split <;> simp <;> split <;> simp

theorem undecided_or_accepted (o : Objection) (d : Nat) :
    route o .unresolved d = none ∧ route o .accepts d = none := by
  cases o <;> simp [route]

theorem late_refusal (c : Challenge) (d : Nat) :
    nextStep .lateOutsiderRefused c d = .mayClaimSeparately ∧
    ∀ o, nextStep (.heard o) c d ≠ .mayClaimSeparately := by simp [nextStep]

/-- 对任意标的审查结果，选择与裁定相应的适格诉请。 -/
def adverseClaim (o : Objection) : Challenge :=
  if rule o = .suspendAsset then .applicantContinue else .outsiderExclude

theorem gap_iff (e : Option Extent) (b h v x : Bool) (d : Nat) :
    (route (.conduct e b) .contestsConduct d = some .expired ∧
     route (.asset h v x) (adverseClaim (.asset h v x)) d = some .sueAtRulingCourt) ↔
    11 ≤ d ∧ d ≤ 15 := by
  rw [suit_iff]
  simp [route, adverseClaim, rule]
  cases h <;> cases v <;> cases x <;> simp <;> omega

theorem day_twelve (e : Option Extent) (b h v x : Bool) :
    route (.conduct e b) .contestsConduct 12 = some .expired ∧
    route (.asset h v x) (adverseClaim (.asset h v x)) 12 = some .sueAtRulingCourt :=
  (gap_iff e b h v x 12).mpr (by decide)

/-- 法院标识由外部核实。分别传入负责执行的法院、提出异议时负责该标的的法院。 -/
def reviewer (o : Objection) (executing assetAtFiling : Nat) : Nat :=
  match o with
  | .conduct .. => executing
  | .asset .. => assetAtFiling

/-- 由作出裁定的法院定位救济机关。上一级法院关系由调用方提供。 -/
def forum (issuing : Nat) (parent : Nat → Nat) : Option Route → Option Nat
  | some .reconsiderOneLevelUp => some (parent issuing)
  | some .sueAtRulingCourt => some issuing
  | _ => none

theorem asset_forum (h v x : Bool) (executing atFiling d : Nat) (parent : Nat → Nat)
    (timely : d ≤ 15) :
    let o := Objection.asset h v x
    forum (reviewer o executing atFiling) parent (route o (adverseClaim o) d) =
      some atFiling := by
  cases h <;> cases v <;> cases x <;> simp [reviewer, route, adverseClaim, rule, timely, forum]

theorem conduct_forum (e : Option Extent) (b : Bool) (executing atFiling d : Nat)
    (parent : Nat → Nat) (timely : d ≤ 10) :
    let o := Objection.conduct e b
    forum (reviewer o executing atFiling) parent (route o .contestsConduct d) =
      some (parent executing) := by
  simp [reviewer, route, timely, forum]

def demoOutput : IO Unit := do
  IO.println s!"执行异议（送达后第12日）行为复议 {repr (route (.conduct none true) .contestsConduct 12)}，案外人排除执行之诉 {repr (route (.asset true true false) .outsiderExclude 12)}"

end CnLaw.Semantics.EnforcementObjection
