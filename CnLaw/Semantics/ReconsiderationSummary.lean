import CnLaw.Kernel.DatedReference

/-!
行政复议法（2023 年修订，2024-01-01 施行）第 36、53–55、62、88 条，
实施条例（国务院令第 836 号，2026-07-01 施行）第 39 条。
核验已受理案件的程序选择、审理人数及简易程序期间。日期为经核实的适用版本日期。
-/
namespace CnLaw.Semantics.ReconsiderationSummary
open CnLaw.DatedReference

def staffingWindow : Window :=
  ⟨⟨"中华人民共和国行政复议法实施条例", 39, 0, 1⟩, 20260701, none⟩

structure CaseFacts where
  clearFacts : Bool
  clearRightsAndDuties : Bool
  minorDispute : Bool
  onSpot : Bool
  warning : Bool
  publicCriticism : Bool
  informationDisclosure : Bool
  amountFen : Option Nat
  allConsent : Bool

/-- 无涉款额用 none，不能从缺失金额推定符合门槛。 -/
def smallAmount : Option Nat → Bool
  | none => false
  | some n => decide (n ≤ 300000)

def listed (c : CaseFacts) : Bool :=
  c.onSpot || c.warning || c.publicCriticism || smallAmount c.amountFen || c.informationDisclosure

def direct (c : CaseFacts) : Bool :=
  c.clearFacts && c.clearRightsAndDuties && c.minorDispute && listed c

/-- 第 53 条第 2 款按第 1 款完整条件的补集处理。 -/
def eligible (c : CaseFacts) : Bool :=
  if direct c then true else c.allConsent

theorem eligible_iff (c : CaseFacts) :
    eligible c = true ↔
      (c.clearFacts = true ∧ c.clearRightsAndDuties = true ∧ c.minorDispute = true ∧
        (c.onSpot = true ∨ c.warning = true ∨ c.publicCriticism = true ∨
          (∃ n, c.amountFen = some n ∧ n ≤ 300000) ∨ c.informationDisclosure = true)) ∨
      c.allConsent = true := by
  have h : eligible c = true ↔ direct c = true ∨ c.allConsent = true := by
    unfold eligible
    cases direct c <;> simp
  rw [h]
  cases ha : c.amountFen <;> simp [direct, listed, ha, smallAmount, and_assoc, or_assoc]

theorem consent_route (c : CaseFacts) (h : direct c = false) :
    eligible c = c.allConsent := by simp [eligible, h]

inductive Plan where
  | ordinary
  | summary
  | converted (unsuitable approvedByHead : Bool)
  deriving DecidableEq, Repr

/-- 转换指实际转为普通程序。批准本身不改变审理方式。 -/
def permitted (c : CaseFacts) : Plan → Bool
  | .ordinary => true
  | .summary => eligible c
  | .converted unsuitable approved => eligible c && unsuitable && approved

def minimumStaff : Plan → Nat
  | .summary => 1
  | _ => 2

/-- none 只表示超出本次联合核验的版本范围。 -/
def check (day : Day) (c : CaseFacts) (p : Plan) (staff : Nat) : Option Bool :=
  if staffingWindow.covers staffingWindow.target day then
    some (permitted c p && decide (minimumStaff p ≤ staff))
  else none

theorem outside_iff (d : Day) (c : CaseFacts) (p : Plan) (n : Nat) :
    check d c p n = none ↔ d < 20260701 := by
  simp [check, Window.covers, staffingWindow]

theorem check_iff (d : Day) (c : CaseFacts) (p : Plan) (n : Nat) :
    check d c p n = some true ↔
      20260701 ≤ d ∧ permitted c p = true ∧ minimumStaff p ≤ n := by
  simp [check, Window.covers, staffingWindow]

theorem zero_rejected (d : Day) (hd : 20260701 ≤ d) (c : CaseFacts) (p : Plan) :
    check d c p 0 = some false := by
  cases p <;> simp [check, Window.covers, staffingWindow, hd, minimumStaff]

theorem ordinary_iff (d : Day) (c : CaseFacts) (n : Nat) :
    check d c .ordinary n = some true ↔ 20260701 ≤ d ∧ 2 ≤ n := by
  simp [check_iff, permitted, minimumStaff]

theorem single_iff (d : Day) (c : CaseFacts) (p : Plan) :
    check d c p 1 = some true ↔ 20260701 ≤ d ∧ p = .summary ∧ eligible c = true := by
  cases p <;> simp [check_iff, permitted, minimumStaff]

theorem conversion_iff (d : Day) (c : CaseFacts) (u a : Bool) (n : Nat) :
    check d c (.converted u a) n = some true ↔
      check d c .summary 1 = some true ∧ u = true ∧ a = true ∧ 2 ≤ n := by
  simp [check_iff, permitted, minimumStaff, and_assoc]

theorem restaff (d : Day) (c : CaseFacts) (h : check d c .summary 1 = some true)
    (extra : Nat) :
    check d c (.converted true true) (1 + extra) = some true ↔ 1 ≤ extra := by
  rw [conversion_iff]
  simp [h]
  omega

def amountOnly (amount : Option Nat) (consent : Bool) : CaseFacts :=
  ⟨true, true, true, false, false, false, false, amount, consent⟩

theorem amount_only_iff (d : Day) (hd : 20260701 ≤ d) (amount : Option Nat) (a : Bool) :
    check d (amountOnly amount a) .summary 1 = some true ↔
      (∃ n, amount = some n ∧ n ≤ 300000) ∨ a = true := by
  simp [single_iff, hd, eligible_iff, amountOnly]

theorem amount_boundaries (d : Day) (hd : 20260701 ≤ d) :
    check d (amountOnly none false) .summary 1 = some false ∧
    check d (amountOnly (some 0) false) .summary 1 = some true ∧
    check d (amountOnly (some 300000) false) .summary 1 = some true ∧
    check d (amountOnly (some 300001) false) .summary 1 = some false ∧
    check d (amountOnly (some 300100) false) .summary 1 = some false ∧
    check d (amountOnly (some 300100) true) .summary 1 = some true := by
  simp [check, Window.covers, staffingWindow, hd]
  decide

theorem conversion_witness :
    let c := amountOnly (some 300000) false
    check 20260701 c .summary 1 = some true ∧
    check 20260701 c (.converted true true) 1 = some false ∧
    check 20260701 c (.converted true true) 2 = some true := by decide

/-- 只判断第 54 条第 2 款的书面审理许可，不判断普通程序的其他依据。 -/
def writtenUnder54 (c : CaseFacts) (p : Plan) : Bool :=
  permitted c p && decide (p = .summary)

theorem written_iff (c : CaseFacts) (p : Plan) :
    writtenUnder54 c p = true ↔ p = .summary ∧ eligible c = true := by
  cases p <;> simp [writtenUnder54, permitted]

/-- 仅适用于持续简办。三个输入均为依法已计入的期间，不作公历日期减法。 -/
structure SummaryTimes where
  sendWorkdaysFromAcceptance : Nat
  replyAndEvidenceWorkdaysFromReceipt : Nat
  decisionDaysFromAcceptance : Nat

def timely (t : SummaryTimes) : Bool :=
  decide (t.sendWorkdaysFromAcceptance ≤ 3 ∧ t.replyAndEvidenceWorkdaysFromReceipt ≤ 5 ∧
    t.decisionDaysFromAcceptance ≤ 30)

theorem late_iff (s r d : Nat) :
    timely ⟨s, r, d⟩ = false ↔ 3 < s ∨ 5 < r ∨ 30 < d := by
  simp [timely]
  omega

theorem decision_cutoff (s r : Nat) (hs : s ≤ 3) (hr : r ≤ 5) (k : Nat) :
    timely ⟨s, r, 30 + k⟩ = true ↔ k = 0 := by
  simp [timely, hs, hr]
  omega

end CnLaw.Semantics.ReconsiderationSummary
