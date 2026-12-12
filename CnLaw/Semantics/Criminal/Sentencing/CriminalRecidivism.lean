import CnLaw.Semantics.Criminal.Sentencing.CriminalCommutationParole

/-!
《刑法》（2023 年修正）第 65、66、99 条。见 corpus/criminal_law_general.md
与 docs/criminal-recidivism.md。仅判断同一人已查明的一对前后罪。
-/
namespace CnLaw.Semantics.CriminalRecidivism
open CriminalCommutationParole

inductive ListedCrime where
  | nationalSecurity | terrorism | mafiaTypeOrganization
  deriving DecidableEq, Repr

/-- 只区分第 65 条所需的主刑档次。 -/
inductive Penalty where
  | belowFixed | fixed | life | death
  deriving DecidableEq, Repr

structure Crime where
  ageAtOffense : Nat
  intentional : Bool
  listed : Option ListedCrime -- none 表示已确认不属于三类
  deriving Repr

structure Pair where
  prior : Crime
  subsequent : Crime
  imposed : Penalty
  warranted : Penalty
  deriving Repr

/-- 再犯时的状态。时间为同一尺度上的法定期间，单位为 1/(scale+1) 年。
假释顺利期满时分别输入考验期长度（正数）和期满后经过的期间。 -/
inductive Execution where
  | unfinished
  | completed (elapsed : Nat)
  | pardoned (elapsed : Nat)
  | paroleExpired (probationPred elapsed : Nat)
  deriving Repr

def elapsedSinceStart : Execution → Option Nat
  | .unfinished => none
  | .completed t | .pardoned t | .paroleExpired _ t => some t

/-- 无其他撤销事由时，由假释后经过的期间与正考验期推导执行状态。 -/
def fromParole (probationPred sinceRelease : Nat) : Execution :=
  if probationPred + 1 ≤ sinceRelease then
    .paroleExpired probationPred (sinceRelease - (probationPred + 1))
  else .unfinished

def adultIntent (p : Pair) : Bool :=
  18 ≤ p.prior.ageAtOffense && p.prior.intentional &&
  18 ≤ p.subsequent.ageAtOffense && p.subsequent.intentional

def general (p : Pair) (e : Execution) (scale : Nat) : Bool :=
  adultIntent p && p.imposed != .belowFixed && p.warranted != .belowFixed &&
    (elapsedSinceStart e).any (· ≤ 5 * (scale + 1))

/-- 第 66 条未明列第 65 条的例外。双列举且已执行完毕或赦免时，
超出成年故意范围的组合保留待核。 -/
def special (p : Pair) (e : Execution) : Option Bool :=
  if (elapsedSinceStart e).isSome && p.prior.listed.isSome && p.subsequent.listed.isSome then
    if adultIntent p then some true else none
  else some false

def recidivist (p : Pair) (e : Execution) (scale : Nat) : Option Bool :=
  (special p e).map (fun s => general p e scale || s)

/-- 仅替换第 81 条输入中的累犯标志。 -/
def parole (p : Pair) (e : Execution) (scale : Nat) (i : ParoleInput) : Option Bool :=
  (recidivist p e scale).bind fun r => paroleStatutoryEligible { i with isRecidivist := r }

theorem general_iff (p : Pair) (e : Execution) (k : Nat) :
    general p e k = true ↔
      18 ≤ p.prior.ageAtOffense ∧ p.prior.intentional = true ∧
      18 ≤ p.subsequent.ageAtOffense ∧ p.subsequent.intentional = true ∧
      p.imposed ≠ .belowFixed ∧ p.warranted ≠ .belowFixed ∧
      ∃ t, elapsedSinceStart e = some t ∧ t ≤ 5 * (k + 1) := by
  cases e <;> simp [general, adultIntent, elapsedSinceStart, and_assoc]

theorem unfinished_excludes_both (p : Pair) (k : Nat) :
    general p .unfinished k = false ∧ special p .unfinished = some false ∧
    recidivist p .unfinished k = some false := by
  simp [recidivist, general, special, elapsedSinceStart]

theorem before_expiry (p : Pair) (d t k : Nat) (h : t < d + 1) :
    recidivist p (fromParole d t) k = some false := by
  simpa [fromParole, Nat.not_le.mpr h] using (unfinished_excludes_both p k).2.2

theorem parole_window (p : Pair) (k d t : Nat) (ha : adultIntent p = true)
    (hi : p.imposed ≠ .belowFixed) (hw : p.warranted ≠ .belowFixed) :
    general p (fromParole d t) k = true ↔ d + 1 ≤ t ∧ t ≤ d + 1 + 5 * (k + 1) := by
  unfold fromParole
  split <;> simp [general, elapsedSinceStart, ha, hi, hw] <;> omega

theorem five_year_boundary (p : Pair) (k d : Nat) (ha : adultIntent p = true)
    (hi : p.imposed ≠ .belowFixed) (hw : p.warranted ≠ .belowFixed) :
    general p (.paroleExpired d (5 * (k + 1))) k = true ∧
    general p (.paroleExpired d (5 * (k + 1) + 1)) k = false := by
  simp [general, elapsedSinceStart, ha, hi, hw]

/-- 任意两种列举犯罪（含跨类），无刑种、间隔上限。 -/
theorem listed_pair (p : Pair) (a b : ListedCrime) (e : Execution) (t k : Nat)
    (ha : adultIntent p = true) (hp : p.prior.listed = some a)
    (hs : p.subsequent.listed = some b) (he : elapsedSinceStart e = some t) :
    special p e = some true ∧ recidivist p e k = some true := by
  simp [special, recidivist, ha, hp, hs, he]

theorem unresolved_iff (p : Pair) (e : Execution) (k : Nat) :
    recidivist p e k = none ↔
      (elapsedSinceStart e).isSome = true ∧ p.prior.listed.isSome = true ∧
      p.subsequent.listed.isSome = true ∧ adultIntent p = false := by
  simp [recidivist, special, and_assoc]
  split <;> simp_all

theorem recidivist_iff (p : Pair) (e : Execution) (k : Nat) :
    recidivist p e k = some true ↔ general p e k = true ∨ special p e = some true := by
  unfold recidivist special
  split
  · split <;> simp_all [general]
  · simp

theorem ordinary_after_five (p : Pair) (e : Execution) (t k : Nat)
    (h : p.subsequent.listed = none) (he : elapsedSinceStart e = some t)
    (ht : 5 * (k + 1) < t) : recidivist p e k = some false := by
  simp [recidivist, special, general, h, he, Nat.not_le.mpr ht]

theorem parole_bar (p : Pair) (e : Execution) (k : Nat) (i : ParoleInput) (s : Nat)
    (hr : recidivist p e k = some true) (hs : i.servedMonths = some s)
    (hk : (∃ m, i.sentence = .fixedTerm m ∧ activeFixedTerm m s) ∨ i.sentence = .life) :
    parole p e k i = some false := by
  simp only [parole, hr, Option.bind_some]
  apply art81_hard_bar_overrides_spc_approval { i with isRecidivist := true } s hs hk
  rcases hk with ⟨m, hm, _⟩ | hl <;> simp [isParoleAbsolutelyBarred, *]

theorem parole_none_iff (p : Pair) (e : Execution) (k : Nat) (i : ParoleInput) :
    parole p e k i = none ↔ recidivist p e k = none ∨ paroleStatutoryEligible i = none := by
  cases i with
  | mk sentence served old violent approval =>
    cases h : recidivist p e k <;> cases sentence <;> cases served <;>
      simp [parole, h, paroleStatutoryEligible] <;> repeat
        first | split | simp_all | contradiction

def ordinaryExample : Pair := ⟨⟨20, true, none⟩, ⟨30, true, none⟩, .fixed, .fixed⟩

theorem parole_examples :
    general ordinaryExample (fromParole 1 6) 0 = true ∧
    recidivist ordinaryExample (fromParole 1 6) 0 = some true ∧
    recidivist ordinaryExample (fromParole 1 8) 0 = some false := by decide

end CnLaw.Semantics.CriminalRecidivism
