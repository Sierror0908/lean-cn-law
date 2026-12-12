import CnLaw.Kernel.Basic

/-!
失票公示催告。民事诉讼法（2023 年修正）第 229–233 条，
民诉法解释（2022 年修正）第 447–450 条。范围及法源见 docs/legal-mapping.md。
-/
namespace CnLaw.Semantics.LostBillNotice

/-- 同一日历原点的连续日序，公告日不计入六十日。付款日可早于公告日。 -/
def earliest (publication payment : Nat) : Nat :=
  max (publication + 60) (payment + 15)

theorem meets_both_iff (p d e : Nat) :
    earliest p d ≤ e ↔ p + 60 ≤ e ∧ d + 15 ≤ e := by
  unfold earliest
  omega

theorem least_expiry (p d : Nat) :
    p + 60 ≤ earliest p d ∧ d + 15 ≤ earliest p d ∧
    ∀ e < earliest p d, e < p + 60 ∨ e < d + 15 := by
  unfold earliest
  refine ⟨by omega, by omega, ?_⟩
  intro e h
  omega

theorem sixty_days_exact_iff (p d : Nat) :
    earliest p d = p + 60 ↔ d ≤ p + 45 := by
  unfold earliest
  omega

theorem payment_controls_iff (p d : Nat) :
    earliest p d = d + 15 ↔ p + 45 ≤ d := by
  unfold earliest
  omega

/-- 仅核验本专题的范围与日期顺序。申请主体、失票和可背书性为外部核实事实。 -/
structure Notice where
  endorsable : Bool
  lastLawfulHolder : Bool
  stolenLostOrDestroyed : Bool
  publication : Nat
  payment : Nat
  expiry : Nat
  requestDeadline : Nat
  deriving Repr

def inScope (n : Notice) : Bool :=
  n.endorsable && n.lastLawfulHolder && n.stolenLostOrDestroyed &&
  decide (earliest n.publication n.payment ≤ n.expiry ∧ n.expiry < n.requestDeadline)

/-- 尚在进行的程序中，申报时的核对情况。same 指同票且申报其他要件已具备。 -/
inductive Claim where
  | pending | different | same
  deriving Repr, DecidableEq

inductive Action where
  | outsideModel | beforePublication | alreadyEnded | afterJudgment
  | requireInspection | rejectClaim | terminateOnClaim
  | awaitExpiry | awaitRequest | terminateForLapse | issueJudgment
  deriving Repr, DecidableEq

/-- 事件顺序为外部事实。openCase 的布尔值指截至观察时有无及时有效的判决申请。 -/
inductive Stage where
  | ended | judged | openCase (requested : Bool)
  deriving Repr, DecidableEq

/-- 仅在无申报或申报已被驳回且无其他待处理申报时使用。 -/
private def unopposed (n : Notice) (day : Nat) (requested : Bool) : Action :=
  if day ≤ n.expiry then .awaitExpiry
  else if requested then .issueJudgment
  else if day ≤ n.requestDeadline then .awaitRequest
  else .terminateForLapse

/-- 对一个事件给出下一步。none 为无未决申报，some 为正在审查的申报。
    卷宗是否已终结须另行核实，不能由公告届满推定。 -/
def assess (n : Notice) (day : Nat) (stage : Stage) (claim : Option Claim) : Action :=
  if !inScope n then .outsideModel
  else if day < n.publication then .beforePublication
  else match stage with
    | .ended => .alreadyEnded
    | .judged => .afterJudgment
    | .openCase requested =>
      match claim with
      | some .pending => .requireInspection
      | some .different => .rejectClaim
      | some .same => .terminateOnClaim
      | none => unopposed n day requested

theorem outside_iff (n : Notice) (t : Nat) (s : Stage) (c : Option Claim) :
    assess n t s c = .outsideModel ↔
      n.endorsable = false ∨ n.lastLawfulHolder = false ∨ n.stolenLostOrDestroyed = false ∨
      n.expiry < n.publication + 60 ∨ n.expiry < n.payment + 15 ∨
      n.requestDeadline ≤ n.expiry := by
  have h : assess n t s c = .outsideModel ↔ inScope n = false := by
    unfold assess
    split
    · simp_all
    · simp only [Bool.not_eq_true] at *
      split
      · simp_all
      · cases s <;> try simp_all
        cases c with
        | some a => cases a <;> simp
        | none => simp [unopposed]; repeat' first | split | decide
  rw [h]
  cases h₁ : n.endorsable <;> cases h₂ : n.lastLawfulHolder <;>
    cases h₃ : n.stolenLostOrDestroyed <;> simp [inScope, meets_both_iff, h₁, h₂, h₃] <;> omega

theorem before_notice (n : Notice) (t : Nat) (s : Stage) (c : Option Claim)
    (ok : inScope n) (early : t < n.publication) :
    assess n t s c = .beforePublication := by simp [assess, ok, early]

theorem closed_cases (n : Notice) (t : Nat) (c : Option Claim)
    (ok : inScope n) (started : n.publication ≤ t) :
    assess n t .judged c = .afterJudgment ∧ assess n t .ended c = .alreadyEnded := by
  simp [assess, ok, Nat.not_lt.mpr started]

theorem inspection_and_mismatch (n : Notice) (t : Nat) (r : Bool)
    (ok : inScope n) (started : n.publication ≤ t) :
    assess n t (.openCase r) (some .pending) = .requireInspection ∧
    assess n t (.openCase r) (some .different) = .rejectClaim := by
  simp [assess, ok, Nat.not_lt.mpr started]

theorem valid_claim (n : Notice) (t : Nat) (r : Bool)
    (ok : inScope n) (started : n.publication ≤ t) :
    assess n t (.openCase r) (some .same) = .terminateOnClaim := by
  simp [assess, ok, Nat.not_lt.mpr started]

/-- 第 448 条。即使已及时申请判决，判决前仍须处理有效申报。 -/
theorem late_claim_preempts_judgment (n : Notice) (t : Nat)
    (ok : inScope n) (late : n.expiry < t) :
    assess n t (.openCase true) none = .issueJudgment ∧
    assess n t (.openCase true) (some .same) = .terminateOnClaim := by
  have bounds := ok
  simp [inScope, meets_both_iff] at bounds
  have started : n.publication ≤ t := by omega
  exact ⟨by simp [assess, ok, Nat.not_lt.mpr started, unopposed, Nat.not_le.mpr late],
    valid_claim n t true ok started⟩

theorem no_automatic_judgment (n : Notice) (t : Nat) (r : Bool)
    (ok : inScope n) (started : n.publication ≤ t) (within : t ≤ n.expiry) :
    assess n t (.openCase r) none = .awaitExpiry := by
  simp [assess, ok, Nat.not_lt.mpr started, unopposed, within]

theorem request_window (n : Notice) (t : Nat) (ok : inScope n) (late : n.expiry < t) :
    (assess n t (.openCase false) none = .awaitRequest ↔ t ≤ n.requestDeadline) ∧
    (assess n t (.openCase false) none = .terminateForLapse ↔ n.requestDeadline < t) := by
  have bounds := ok
  simp [inScope, meets_both_iff] at bounds
  have started : n.publication ≤ t := by omega
  simp [assess, ok, Nat.not_lt.mpr started, unopposed, Nat.not_le.mpr late]

theorem day71 (deadline : Nat) (h : 70 < deadline) :
    earliest 0 55 = 70 ∧
    assess ⟨true, true, true, 0, 55, 70, deadline⟩ 71 (.openCase false) (some .same) =
      .terminateOnClaim := by
  exact ⟨rfl, valid_claim _ _ _ (by simp [inScope, earliest, h]) (by simp)⟩

def demoOutput : IO Unit := do
  let notice : Notice := ⟨true, true, true, 0, 55, 70, 101⟩
  IO.println s!"Lost bill: earliest={earliest notice.publication notice.payment}, day 71={repr (assess notice 71 (.openCase false) (some .same))}"

end CnLaw.Semantics.LostBillNotice
