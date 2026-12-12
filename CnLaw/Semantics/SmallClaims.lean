import Init

/-!
《民事诉讼法》（2023 年修正）第 165、166、169 条，民诉法解释（2022 年修正）
第 271、272、278、279 条。法源和范围见 docs/legal-mapping.md 小额诉讼节。
金额均为分。限已核实的案件事实，程序适用不判定起诉条件或实体请求。
-/

namespace CnLaw.Semantics.SmallClaims

/-- 仅覆盖第 165 条两类审理机构。海事法院另见解释第 273 条。 -/
inductive Forum where
  | basicCourt | dispatchedTribunal

/-- 第 166 条各项，可同时存在多个事由。 -/
inductive Bar where
  | personalRelations | propertyTitle
  | foreignElement
  | needsValuation | needsAppraisal | disputesPriorValuation | disputesPriorAppraisal
  | missingParty | counterclaim | otherwiseUnsuitable

structure Facts where
  forum : Forum
  moneyPayment : Bool
  factsClear : Bool
  rightsAndDutiesClear : Bool
  minorDispute : Bool
  summaryPermitted : Bool
  bars : List Bar

def eligible (f : Facts) : Bool :=
  f.moneyPayment && f.factsClear && f.rightsAndDutiesClear && f.minorDispute &&
    f.summaryPermitted && f.bars.isEmpty

/-- 同一省级区域的已公布就业人员年平均工资。上年未公布时才查最近公布年度。 -/
structure Wages where
  previous : Option Nat
  latestEarlier : Option Nat

def selected (s : Wages) : Option Nat := s.previous <|> s.latestEarlier

theorem published_first (w : Nat) (older : Option Nat) :
    selected ⟨some w, older⟩ = some w := rfl

theorem fallback (older : Option Nat) : selected ⟨none, older⟩ = older := rfl

inductive Tier where
  | statutory | byAgreement | overLimit
  deriving DecidableEq, Repr

def tier (a : Nat) (w : {n : Nat // 0 < n}) : Tier :=
  if 2 * a ≤ w.val then .statutory
  else if a ≤ 2 * w.val then .byAgreement
  else .overLimit

/-- 每个区间与可执行结果双向等价，故恰有一项成立。 -/
theorem partition (a : Nat) (w : {n : Nat // 0 < n}) :
    (tier a w = .statutory ↔ 2 * a ≤ w.val) ∧
    (tier a w = .byAgreement ↔ w.val < 2 * a ∧ a ≤ 2 * w.val) ∧
    (tier a w = .overLimit ↔ 2 * w.val < a) := by
  unfold tier
  split
  · simp only [reduceCtorEq, true_iff, false_iff]
    omega
  · split <;> simp only [reduceCtorEq, true_iff, false_iff] <;> omega

theorem cent_boundaries (w : {n : Nat // 0 < n}) :
    tier (w.val / 2) w = .statutory ∧
    tier (w.val / 2 + 1) w = .byAgreement ∧
    tier (2 * w.val) w = .byAgreement ∧
    tier (2 * w.val + 1) w = .overLimit := by
  have := w.property
  rw [(partition _ w).1, (partition _ w).2.1, (partition _ w).2.1, (partition _ w).2.2]
  omega

inductive Decision where
  | excluded | invalidWage | aboveLimit | needsAgreement
  | statutoryFinal | agreedFinal
  deriving DecidableEq, Repr

def decideCase (f : Facts) (s : Wages) (a : Nat) (agreed : Bool) : Decision :=
  if !eligible f then .excluded else
  match selected s with
  | none | some 0 => .invalidWage
  | some (w + 1) =>
    match tier a ⟨w + 1, Nat.succ_pos w⟩ with
    | .statutory => .statutoryFinal
    | .byAgreement => if agreed then .agreedFinal else .needsAgreement
    | .overLimit => .aboveLimit

theorem exclusion_priority (f : Facts) (s : Wages) (a : Nat) (b : Bool) :
    decideCase f s a b = .excluded ↔
      f.moneyPayment = false ∨ f.factsClear = false ∨ f.rightsAndDutiesClear = false ∨
      f.minorDispute = false ∨ f.summaryPermitted = false ∨ f.bars ≠ [] := by
  have h : decideCase f s a b = .excluded ↔ eligible f = false := by
    unfold decideCase
    split <;> simp_all
    split
    · simp
    · simp
    · split <;> cases b <;> simp
  rw [h]
  simp [eligible]
  grind

theorem invalid_iff (f : Facts) (s : Wages) (a : Nat) (b : Bool) :
    decideCase f s a b = .invalidWage ↔
      eligible f = true ∧ (selected s = none ∨ selected s = some 0) := by
  unfold decideCase
  cases eligible f <;> simp
  split
  · simp_all
  · simp_all
  · split <;> cases b <;> simp_all

/-- 有效工资下完整刻画法院适用结果，包括双方未约定的中间区间。 -/
theorem outcome (f : Facts) (s : Wages) (a w : Nat) (b : Bool)
    (hf : eligible f = true) (hs : selected s = some w) (hw : 0 < w) :
    (decideCase f s a b = .statutoryFinal ↔ 2 * a ≤ w) ∧
    (decideCase f s a b = .agreedFinal ↔
      w < 2 * a ∧ a ≤ 2 * w ∧ b = true) ∧
    (decideCase f s a b = .needsAgreement ↔ w < 2 * a ∧ a ≤ 2 * w ∧ b = false) ∧
    (decideCase f s a b = .aboveLimit ↔ 2 * w < a) := by
  cases w with
  | zero => omega
  | succ w =>
    simp [decideCase, hf, hs, tier]
    by_cases h : 2 * a ≤ w + 1
    · simp [h]; omega
    · by_cases k : a ≤ 2 * (w + 1) <;> cases b <;> simp [h, k] <;> omega

/-- 对已经进入小额程序的案件，输入法院的独立发现和开庭前程序异议的审查状态。 -/
inductive Objection where
  | absent | pending | sustained | rejected
  deriving DecidableEq

inductive Next where
  | continueSmall | reviewObjection | dismissByRuling | otherSummary | ordinaryByRuling
  deriving DecidableEq, Repr

def during (f : Facts) (foundUnsuitable : Bool) (o : Objection) : Next :=
  if !f.summaryPermitted then .ordinaryByRuling
  else if !eligible f || foundUnsuitable || o == .sustained then .otherSummary
  else match o with
    | .pending => .reviewObjection
    | .rejected => .dismissByRuling
    | _ => .continueSmall

theorem exit_iff (f : Facts) (found : Bool) (o : Objection) :
    (during f found o = .ordinaryByRuling ∨ during f found o = .otherSummary) ↔
      eligible f = false ∨ found = true ∨ o = .sustained := by
  cases h : f.summaryPermitted <;> cases o <;> cases found <;>
    simp [during, eligible, h] <;> split <;> simp_all

theorem counterclaim_exit (f : Facts) (found : Bool) (o : Objection) :
    during { f with bars := .counterclaim :: f.bars } found o =
      if f.summaryPermitted then .otherSummary else .ordinaryByRuling := by
  cases f.summaryPermitted <;> simp [during, eligible]

theorem objection_review (f : Facts) (h : eligible f = true) :
    during f false .pending = .reviewObjection ∧
    during f false .rejected = .dismissByRuling ∧
    during f false .absent = .continueSmall := by
  have hs : f.summaryPermitted = true := by simp [eligible] at h; exact h.1.2
  simp [during, h, hs]

private def sample : Facts := ⟨.basicCourt, true, true, true, true, true, []⟩

private def runSample (a : Nat) (b : Bool) :=
  decideCase sample ⟨some 10000000, none⟩ a b

theorem tenWan :
    runSample 5000000 false = .statutoryFinal ∧
    runSample 20000000 false = .needsAgreement ∧
    runSample 20000000 true = .agreedFinal ∧
    runSample 20000001 true = .aboveLimit := by decide

def demoOutput : IO Unit := do
  IO.println s!"小额诉讼（年平均工资10万元）5万元、20万元未约定、20万元已约定、20万元零1分已约定：{repr [runSample 5000000 false, runSample 20000000 false, runSample 20000000 true, runSample 20000001 true]}"

end CnLaw.Semantics.SmallClaims
