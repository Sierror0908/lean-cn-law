import CnLaw.Generated.CivilCommercial.CivilCodeSecurityInterp
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! 法释〔2020〕28号第七十条（2021-01-01 施行）。限债权人已主张就账户内款项优先受偿。
设户主体、债务人或第三人入款、担保目的及债权人实际控制均由外部查明。 -/
namespace CnLaw.Semantics.SecurityDeposit

def source (paragraph : Nat) := TextPosition.ofPath? Generated.corpusDigest?
  Generated.CivilCodeSecurityInterp.sec_70 [paragraph]

theorem sources_exist :
    (source 1).isSome ∧ (source 2).isSome ∧ (source 3).isSome := by decide

/-- 前两项均指保证金，分户须设在银行账户下。 -/
inductive Form where
  | account
  | bankSubaccount
  | other
  deriving DecidableEq, Repr

inductive Setup where
  /-- 债务人或第三人设立专户。 -/
  | dedicated
  /-- 债务人或第三人已将其资金存入债权人设立的保证金账户。 -/
  | depositedWithCreditor
  | neither
  deriving DecidableEq, Repr

structure Facts where
  form : Form
  setup : Setup
  securesPerformance : Bool
  creditorControls : Bool
  deriving Repr

/-- supported 仅表示本条条件匹配，不判断清偿后权利存续。
第三款的否定仅限本条优先请求，其他法定或约定权利另行判断。 -/
inductive Result where
  | supported (capFen : Nat)
  | deniedOtherRightsReserved
  | pending
  deriving DecidableEq, Repr

def eligible (f : Facts) : Bool :=
  f.securesPerformance && f.form != .other &&
    ((f.setup == .dedicated && f.creditorControls) || f.setup == .depositedWithCreditor)

/-- 单期上限假定担保范围内未偿额已核定，不计算其他债权竞合或实付额。 -/
def assess (facts : Option Facts) (balance debt : Nat) : Result :=
  match facts with
  | none => .pending
  | some f =>
    if eligible f
    then .supported (min balance debt)
    else .deniedOtherRightsReserved

/-- 专指仅以款项浮动否认优先权的异议。未命中第一款第二句不推断异议成立。 -/
def rejectsFluctuationAlone (f : Facts) : Bool :=
  f.creditorControls && eligible f

theorem pending_iff (facts : Option Facts) (b d : Nat) :
    assess facts b d = .pending ↔ facts = none := by
  cases facts <;> simp [assess]
  split <;> simp_all

theorem supported_iff (f : Facts) (b d cap : Nat) :
    assess (some f) b d = .supported cap ↔
      f.securesPerformance = true ∧ f.form ≠ .other ∧
      ((f.setup = .dedicated ∧ f.creditorControls = true) ∨
        f.setup = .depositedWithCreditor) ∧ cap = min b d := by
  simp [assess, eligible, and_assoc, eq_comm (a := cap)]
  split <;> grind

theorem denied_iff (f : Facts) (b d : Nat) :
    assess (some f) b d = .deniedOtherRightsReserved ↔
      f.securesPerformance = false ∨ f.form = .other ∨ f.setup = .neither ∨
        (f.setup = .dedicated ∧ f.creditorControls = false) := by
  rcases f with ⟨form, setup, purpose, control⟩
  cases form <;> cases setup <;> cases purpose <;> cases control <;> simp [assess, eligible]

theorem subaccount_same (f : Facts) (b d : Nat) :
    assess (some { f with form := .bankSubaccount }) b d =
      assess (some { f with form := .account }) b d ∧
    rejectsFluctuationAlone { f with form := .bankSubaccount } =
      rejectsFluctuationAlone { f with form := .account } := by
  exact ⟨rfl, rfl⟩

theorem fluctuation_iff (f : Facts) (b d : Nat) :
    rejectsFluctuationAlone f = true ↔
      f.creditorControls = true ∧ assess (some f) b d = .supported (min b d) := by
  simp only [rejectsFluctuationAlone, assess]
  split <;> simp_all

/-- 起初符合条件，设户路径和用途等事实保持不变。任意期均按当期余额与未偿额重算。 -/
theorem every_period (f : Facts) (balances debts : Nat → Nat) (cap : Nat)
    (h : assess (some f) (balances 0) (debts 0) = .supported cap) (t : Nat) :
    assess (some f) (balances t) (debts t) = .supported (min (balances t) (debts t)) := by
  obtain ⟨hp, hf, hr, _⟩ := (supported_iff ..).mp h
  exact (supported_iff ..).mpr ⟨hp, hf, hr, rfl⟩

/-- 双重上限的充要条件也覆盖零余额和已清偿。 -/
theorem within_cap_iff (facts : Option Facts) (b d cap amount : Nat)
    (h : assess facts b d = .supported cap) :
    amount ≤ cap ↔ amount ≤ b ∧ amount ≤ d := by
  cases facts with
  | none => contradiction
  | some f => rw [((supported_iff ..).mp h).2.2.2, Nat.le_min]

theorem cap_drop_iff (f : Facts) (b₁ b₂ d c₁ c₂ : Nat)
    (h₁ : assess (some f) b₁ d = .supported c₁)
    (h₂ : assess (some f) b₂ d = .supported c₂) :
    c₂ < c₁ ↔ b₂ < b₁ ∧ b₂ < d := by
  rw [((supported_iff ..).mp h₁).2.2.2, ((supported_iff ..).mp h₂).2.2.2]
  omega

-- 未偿 80 元，余额由 100 元降至 50 元。输入与上限均换算为分。
example :
    let f : Facts := ⟨.account, .dedicated, true, true⟩
    assess (some f) 10000 8000 = .supported 8000 ∧
    assess (some f) 5000 8000 = .supported 5000 ∧ rejectsFluctuationAlone f = true := by decide

end CnLaw.Semantics.SecurityDeposit
