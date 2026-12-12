import CnLaw.Semantics.Social.UnemploymentInsurance.BenefitDuration

/-!
# 失业原因与重新就业后的缴费累计

《社会保险法》（2018 年修正）第45条，实施《中华人民共和国社会保险法》
若干规定（人社部令第13号，2011-07-01 施行）第13、14条。
只判断新一轮资格。各解除、终止事由的法律定性和可计入的缴费月数由外部核定。
-/

namespace CnLaw.Semantics.UnemploymentContributions

theorem provisions_pinned :
    (CorpusPosition.pinPath "social_insurance_law_implementation" ⟨13, 0⟩ [1, 1]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law_implementation" ⟨13, 0⟩ [1, 2]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law_implementation" ⟨13, 0⟩ [1, 3]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law_implementation" ⟨13, 0⟩ [1, 4]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law_implementation" ⟨13, 0⟩ [1, 5]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law_implementation" ⟨13, 0⟩ [1, 6]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law_implementation" ⟨14, 0⟩ []).isSome := by
  decide

inductive Proposer where
  | employer
  | worker
  deriving DecidableEq, Repr

/-- 第13条第（一）至（五）项中的事实分类。其他事由单独核对第（六）项。 -/
inductive Separation where
  /-- 仅含劳动合同法第44条第（一）、（四）、（五）项。 -/
  | expiry44_1
  | declaredBankrupt44_4
  | termination44_5
  /-- 单位依法按第39、40或41条解除。 -/
  | employer39
  | employer40
  | employer41
  /-- 第36条协商一致，单独记录谁提出。 -/
  | agreement (proposer : Option Proposer)
  /-- 单位提出解除聘用合同或辞退、除名、开除。 -/
  | appointmentOrDismissal
  | worker38
  /-- 已排除上述五项。 -/
  | other
  deriving DecidableEq, Repr

/-- otherGround 是另有法律、法规或规章依据的核实结果。来源不明时不推定为否。 -/
def involuntary (reason : Separation) (otherGround : Option Bool) : Option Bool :=
  match reason with
  | .agreement (some .worker) | .other => otherGround
  | .agreement none => if otherGround = some true then some true else none
  | _ => some true

theorem mutual_proposal (other : Option Bool) :
    involuntary (.agreement (some .employer)) other = some true ∧
    involuntary (.agreement (some .worker)) other = other ∧
    (involuntary (.agreement none) other = none ↔ other ≠ some true) := by
  cases other with
  | none => decide
  | some b => cases b <;> decide

theorem unresolved_reason_iff (s : Separation) (other : Option Bool) :
    involuntary s other = none ↔
      (s = .agreement none ∧ other ≠ some true) ∨
      ((s = .agreement (some .worker) ∨ s = .other) ∧ other = none) := by
  cases s with
  | agreement p =>
    cases p with
    | none => simp [involuntary]
    | some party => cases party <;> simp [involuntary]
  | _ => simp [involuntary]

theorem worker_termination (other : Option Bool) :
    involuntary .worker38 other = some true := rfl

theorem excluded_iff (s : Separation) (other : Option Bool) :
    involuntary s other = some false ↔
      (s = .agreement (some .worker) ∨ s = .other) ∧ other = some false := by
  cases s with
  | agreement p =>
    cases p with
    | none => simp [involuntary]
    | some party => cases party <;> simp [involuntary]
  | _ => simp [involuntary]

/-- 已核实重新就业并参保。未申领、未到账等事实不能单独推出上次不符合条件。 -/
inductive Previous where
  | ineligible (retained : Nat)
  | received
  | unresolved
  deriving Repr

/-- 这里计算的是缴费月数，不是可领月数。 -/
def months (prior : Previous) (newMonths : Nat) : Option Nat :=
  match prior with
  | .ineligible old => some (old + newMonths)
  | .received => some newMonths
  | .unresolved => none

theorem prior_paths (old n : Nat) :
    months (.ineligible old) n = some (old + n) ∧
    months .received n = some n ∧ months .unresolved n = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- 仅核验第45条的本轮新增资格，登记、求职已调查。欠缺已查明要件时无须猜测其他事实。 -/
def fresh (credit : Option Nat) (reason : Separation) (other : Option Bool)
    (registered seeking : Bool) : Option Bool :=
  if !registered || !seeking || involuntary reason other == some false then some false
  else match credit with
    | none => none
    | some c => if c < 12 then some false else involuntary reason other

theorem eligible_iff (credit : Option Nat) (s : Separation) (other : Option Bool) (r q : Bool) :
    fresh credit s other r q = some true ↔
      (∃ n, credit = some n ∧ 12 ≤ n) ∧ involuntary s other = some true ∧ r ∧ q := by
  cases credit <;> simp [fresh] <;> grind

theorem ineligible_iff (credit : Option Nat) (s : Separation) (other : Option Bool) (r q : Bool) :
    fresh credit s other r q = some false ↔
      (∃ n, credit = some n ∧ n < 12) ∨ involuntary s other = some false ∨
        r = false ∨ q = false := by
  cases credit <;> simp [fresh] <;> grind

theorem unresolved_credit (s : Separation) (other : Option Bool)
    (h : involuntary s other ≠ some false) :
    fresh none s other true true = none := by
  simp [fresh, h]

theorem retained_threshold (old n : Nat) (s : Separation) (other : Option Bool)
    (hi : involuntary s other = some true) :
    fresh (months (.ineligible old) n) s other true true = some true ↔ 12 ≤ old + n := by
  simp [eligible_iff, months, hi]

theorem threshold_crossing (old n : Nat) (h : old + n = 11) :
    fresh (months (.ineligible old) n) .worker38 none true true = some false ∧
    fresh (months (.ineligible old) (n + 1)) .worker38 none true true = some true := by
  simp [ineligible_iff, eligible_iff, months, involuntary, ← Nat.add_assoc, h]

/-- 仅在上次不符合条件且没有任何旧待遇余额时对接既有期限模块。
新核定月数单独输入，保留的缴费不能再填作旧余额。 -/
def retainedClaim (old n : Nat) (reason : Separation) (other : Option Bool)
    (r q : Bool) (award : Option Nat) : UnemploymentBenefitDuration.Claim :=
  { currentContributionMonths := months (.ineligible old) n
    involuntary := involuntary reason other
    registered := some r
    seekingWork := some q
    oldBalanceMonths := some 0
    locallyAwardedNewMonths := award
    reemployedWhileReceiving := some false }

open UnemploymentBenefitDuration in
theorem no_double_count (old n amount : Nat) (s : Separation) (other : Option Bool) (r q : Bool)
    (ok : fresh (months (.ineligible old) n) s other r q = some true)
    (valid : 0 < amount ∧ amount ≤ nationalCeiling (old + n)) :
    assess (retainedClaim old n s other r q (some amount)) = .combined amount amount := by
  rw [eligible_iff] at ok
  simp only [months, Option.some.injEq, exists_eq_left'] at ok
  obtain ⟨hc, hi, hr, hq⟩ := ok
  have cap : amount ≤ 24 := Nat.le_trans valid.2 (by
    unfold nationalCeiling
    (repeat' split) <;> omega)
  simp [assess, retainedClaim, months, hi, hr, hq, hc, valid.1, valid.2, combinedMonths,
    Nat.min_eq_right cap]

example :
    fresh (months (.ineligible 11) 1) (.agreement (some .employer)) (some false) true true =
      some true ∧
    fresh (months (.ineligible 11) 1) (.agreement (some .worker)) (some false) true true =
      some false ∧
    fresh (months .received 1) .worker38 none true true = some false := by
  decide

def demoOutput : IO Unit := do
  let check := fun p => fresh (months (.ineligible 11) 1) (.agreement (some p)) (some false) true true
  IO.println s!"失业保险，保留缴费11个月后重新参保再缴1个月，已登记求职且无其他事由，协商解除由单位或本人提出的新增资格 {repr (check .employer)} / {repr (check .worker)}"

end CnLaw.Semantics.UnemploymentContributions
