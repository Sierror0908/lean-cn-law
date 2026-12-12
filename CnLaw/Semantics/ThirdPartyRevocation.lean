import CnLaw.Kernel.RulePair

/-!
民事诉讼法（2023 年修正）第 59 条、民诉法解释（2022 年修正）第 290、293–295 条。
一次检查一份文书的一项请求。事实及材料的对应关系由外部核定，详见 docs/legal-mapping.md。
-/
namespace CnLaw.Semantics.ThirdPartyRevocation

inductive Standing where
  | independentClaim | legalInterestWithoutClaim | neither
  deriving DecidableEq

inductive Fault where
  | none | noObviousFault | obvious
  deriving DecidableEq

/-- `otherExcused` 须已核定为其他不可归责事由。 -/
inductive Participation where
  | unaware | applicationDenied | objectiveObstacle | otherExcused
  | participated | unexcused
  deriving DecidableEq

def excused : Participation → Bool
  | .unaware | .applicationDenied | .objectiveObstacle | .otherExcused => true
  | _ => false

inductive Decision where
  | judgment | ruling
  deriving DecidableEq

inductive Subject where
  | status | property | otherNonStatus
  deriving DecidableEq

inductive Target where
  | operative (kind : Decision) (subject : Subject)
  | reasons (kind : Decision)
  | mediationResult (subject : Subject)
  | otherMediationText
  deriving DecidableEq

def withinArt294 : Target → Bool
  | .operative .. | .mediationResult .. => true
  | _ => false

def concernsStatus : Target → Bool
  | .operative _ .status | .mediationResult .status => true
  | _ => false

/-- 第 295 条第 3、4 项的生效裁判限判决、裁定，另查生效条件。 -/
def adjudication : Target → Bool
  | .operative .. | .reasons .. => true
  | _ => false

inductive Procedure where
  | ordinary
  | nonContentious
  | representative57 (unregisteredRightHolder : Bool)
  | publicInterest58 (victimOfConduct : Bool)
  deriving DecidableEq

def procedureBar (t : Target) : Procedure → Bool
  | .ordinary => false
  | .nonContentious => true
  | .representative57 holder => holder && adjudication t
  | .publicInterest58 victim => victim && adjudication t

/-- 从知道或应当知道受损的在先时点到起诉，按法定日历核定的整月和余日。 -/
structure Elapsed where
  months : Nat
  days : Nat

def timely (e : Elapsed) : Bool :=
  decide (e.days < 31 ∧ (e.months < 6 ∨ (e.months = 6 ∧ e.days = 0)))

structure Filing where
  standing : Standing
  listed : Bool
  participation : Participation
  fault : Fault
  effective : Bool
  issuingCourt : Bool
  elapsed : Elapsed
  evidenceOfExcuse : Bool
  evidenceOfError : Bool
  evidenceOfHarmFromError : Bool
  procedure : Procedure

def prerequisites (f : Filing) : Bool :=
  f.standing != .neither && !f.listed && excused f.participation &&
  f.fault != .obvious && f.effective && f.issuingCourt && timely f.elapsed &&
  f.evidenceOfExcuse && f.evidenceOfError && f.evidenceOfHarmFromError

def rule (t : Target) : RulePair.Rule Filing Unit where
  applies f := prerequisites f && withinArt294 t
  blocked f := concernsStatus t || procedureBar t f.procedure
  effect := ()

def passes (f : Filing) (t : Target) : Bool := (rule t).active f

theorem prerequisites_iff (f : Filing) :
    prerequisites f = true ↔
      (f.standing = .independentClaim ∨ f.standing = .legalInterestWithoutClaim) ∧
      f.listed = false ∧ f.participation ≠ .participated ∧ f.participation ≠ .unexcused ∧
      (f.fault = .none ∨ f.fault = .noObviousFault) ∧ f.effective = true ∧
      f.issuingCourt = true ∧ timely f.elapsed = true ∧ f.evidenceOfExcuse = true ∧
      f.evidenceOfError = true ∧ f.evidenceOfHarmFromError = true := by
  have hs : (f.standing != .neither) = true ↔
      f.standing = .independentClaim ∨ f.standing = .legalInterestWithoutClaim := by
    cases f.standing <;> decide
  have hf : (f.fault != .obvious) = true ↔
      f.fault = .none ∨ f.fault = .noObviousFault := by
    cases f.fault <;> decide
  have hp : excused f.participation = true ↔
      f.participation ≠ .participated ∧ f.participation ≠ .unexcused := by
    cases f.participation <;> decide
  simp only [prerequisites, Bool.and_eq_true, Bool.not_eq_true', hs, hf, hp, and_assoc]

theorem reasons_never_pass (f : Filing) (k : Decision) :
    withinArt294 (.reasons k) = false ∧ passes f (.reasons k) = false := by
  simp [passes, RulePair.Rule.active, rule, withinArt294]

theorem status_excluded (f : Filing) (t : Target) (h : concernsStatus t = true) :
    passes f t = false :=
  RulePair.blocked_has_no_effect (rule t) f (by simp [rule, h])

theorem noncontentious_excluded (f : Filing) (t : Target) :
    passes { f with procedure := .nonContentious } t = false :=
  RulePair.blocked_has_no_effect (rule t) _ (by simp [rule, procedureBar])

/-- 对任意主文，分离被排除的主体与同一程序中的其他人。 -/
theorem operative_iff (f : Filing) (k : Decision) (s : Subject) :
    passes f (.operative k s) = true ↔ prerequisites f = true ∧ s ≠ .status ∧
      f.procedure ≠ .nonContentious ∧ f.procedure ≠ .representative57 true ∧
      f.procedure ≠ .publicInterest58 true := by
  cases s <;> cases h : f.procedure <;>
    simp [passes, RulePair.Rule.active, rule, withinArt294, concernsStatus,
      procedureBar, adjudication, h]

theorem mediation_iff (f : Filing) (t : Target) (h : adjudication t = false) :
    passes f t = true ↔ prerequisites f = true ∧ f.procedure ≠ .nonContentious ∧
      (t = .mediationResult .property ∨ t = .mediationResult .otherNonStatus) := by
  cases t with
  | mediationResult s =>
    cases s <;> cases he : f.procedure <;>
      simp [passes, RulePair.Rule.active, rule, withinArt294, concernsStatus,
        procedureBar, adjudication, he]
  | otherMediationText => simp [passes, RulePair.Rule.active, rule, withinArt294]
  | _ => contradiction

theorem deadline_iff (m d : Nat) :
    timely ⟨m, d⟩ = true ↔ d < 31 ∧ m ≤ 6 ∧ (m = 6 → d = 0) := by
  simp [timely]
  omega

theorem invalid_remainder (f : Filing) (t : Target) (h : 31 ≤ f.elapsed.days) :
    passes f t = false := by
  have invalid : timely f.elapsed = false := by simp [timely, Nat.not_lt.mpr h]
  simp [passes, RulePair.Rule.active, rule, prerequisites, invalid]

theorem after_deadline (f : Filing) (t : Target)
    (h : 6 < f.elapsed.months ∨ (6 = f.elapsed.months ∧ 0 < f.elapsed.days)) :
    passes f t = false := by
  have late : timely f.elapsed = false := by simp [timely]; omega
  simp [passes, RulePair.Rule.active, rule, prerequisites, late]

/-- 对同一离婚判决逐项检查。其余条件固定，只改变起诉时间。 -/
theorem divorce_split (f : Filing) (ok : prerequisites f = true)
    (ordinary : f.procedure = .ordinary) (e : Elapsed) :
    passes { f with elapsed := e } (.operative .judgment .property) = timely e ∧
    passes { f with elapsed := e } (.operative .judgment .status) = false := by
  obtain ⟨hs, hl, hp, hu, hf, he, hc, _, ha, hb, hd⟩ := (prerequisites_iff f).mp ok
  refine ⟨?_, status_excluded _ _ rfl⟩
  apply Bool.eq_iff_iff.mpr
  simp [operative_iff, prerequisites_iff, ordinary, hs, hl, hp, hu, hf, he, hc, ha, hb, hd]

theorem filing_witness :
    ∃ f : Filing, f.elapsed.months = 4 ∧ f.elapsed.days = 1 ∧ f.procedure = .ordinary ∧
      prerequisites f = true ∧ passes f (.operative .judgment .property) = true ∧
      passes f (.operative .judgment .status) = false ∧
      passes { f with elapsed := ⟨6, 0⟩ } (.operative .judgment .property) = true ∧
      passes { f with elapsed := ⟨6, 1⟩ } (.operative .judgment .property) = false := by
  exact ⟨⟨.independentClaim, false, .unaware, .noObviousFault, true, true, ⟨4, 1⟩,
    true, true, true, .ordinary⟩, by decide⟩

end CnLaw.Semantics.ThirdPartyRevocation
