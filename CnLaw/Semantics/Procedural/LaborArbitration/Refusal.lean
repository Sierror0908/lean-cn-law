import CnLaw.Kernel.Basic

/-!
# 仲裁拒收后起诉与纠错重裁后的受理程序

《最高人民法院关于审理劳动争议案件适用法律问题的解释（一）》
（法释〔2020〕26 号，2021 年 1 月 1 日施行）第 5 至 9 条，
见 corpus/labor_dispute_interp1.md。限当事人依法提起相应诉讼，逐次核验程序处理。
管辖、案件性质、同一事项和主体适格性均按法院审查结果输入。none 表示待查。
-/

namespace CnLaw.Semantics.LaborRefusal

inductive Action where
  | applyElsewhere         -- 告知向有管辖权的仲裁机构申请仲裁
  | applyAndNotify         -- 告知申请仲裁，并将审查意见书面通知原仲裁机构
  | acceptLabor
  | acceptOther
  | decline                -- 不予受理
  | dismissByRuling        -- 已经受理，裁定驳回起诉
  | review                 -- 事实不足、超出所列情形或须另审
  deriving DecidableEq, Repr

/-- 第 5 条第 2 项的后段只在告知和书面通知均已完成后使用。 -/
inductive Step where
  | initial
  | afterNotice (stillRefused sameMatter : Option Bool)

/-- 仲裁机构以无管辖权为由拒收。第 5 条不附加第 6、7 条的书面拒收要件。 -/
def jurisdiction (competent : Option Bool) (step : Step) : Action :=
  match competent, step with
  | some false, .initial => .applyElsewhere
  | some true, .initial => .applyAndNotify
  | some true, .afterNotice (some true) (some true) => .acceptLabor
  | _, _ => .review

theorem initial_instructions (c : Option Bool) :
    (jurisdiction c .initial = .applyElsewhere ↔ c = some false) ∧
    (jurisdiction c .initial = .applyAndNotify ↔ c = some true) ∧
    jurisdiction c .initial ≠ .acceptLabor := by
  cases c with
  | none => decide
  | some b => cases b <;> decide

theorem acceptance_iff (c : Option Bool) (s : Step) :
    jurisdiction c s = .acceptLabor ↔
      c = some true ∧ s = .afterNotice (some true) (some true) := by
  cases s <;> unfold jurisdiction <;> split <;> grind

theorem later_review_iff (c r m : Option Bool) :
    jurisdiction c (.afterNotice r m) = .review ↔
      c ≠ some true ∨ r ≠ some true ∨ m ≠ some true := by
  unfold jurisdiction
  split <;> grind

theorem unknown_competence (s : Step) : jurisdiction none s = .review := by
  cases s <;> rfl

inductive Kind where
  | labor | otherUnderCourt | outsideCourt
  deriving DecidableEq

/-- 第 6 条。written 指有以不属于劳动争议为由拒收的书面裁决、决定或者通知。
未仲裁的申请事项不能直接按第 9 条处理。 -/
def classification (written : Bool) (kind : Option Kind) : Action :=
  match written, kind with
  | true, some .labor => .acceptLabor
  | true, some .otherUnderCourt => .acceptOther
  | _, _ => .review

theorem classification_iff (w : Bool) (k : Option Kind) :
    (classification w k = .acceptLabor ↔ w = true ∧ k = some .labor) ∧
    (classification w k = .acceptOther ↔ w = true ∧ k = some .otherUnderCourt) ∧
    (classification w k = .review ↔ w = false ∨ k = none ∨ k = some .outsideCourt) := by
  cases k with
  | none => cases w <;> decide
  | some k => cases w <;> cases k <;> decide

inductive Stage where
  | beforeAcceptance | alreadyAccepted
  deriving DecidableEq

def exclusion : Stage → Action
  | .beforeAcceptance => .decline
  | .alreadyAccepted => .dismissByRuling

/-- 第 7 条。书面拒收理由和法院确认主体不适格是两个条件。 -/
def party (written : Bool) (confirmedUnqualified : Option Bool) (s : Stage) : Action :=
  if written && confirmedUnqualified == some true then exclusion s else .review

theorem party_iff (w : Bool) (u : Option Bool) (s : Stage) :
    (party w u s = .decline ↔ w = true ∧ u = some true ∧ s = .beforeAcceptance) ∧
    (party w u s = .dismissByRuling ↔ w = true ∧ u = some true ∧ s = .alreadyAccepted) ∧
    (party w u s = .review ↔ w = false ∨ u ≠ some true) := by
  cases s <;> simp [party, exclusion] <;> grind

/-- 第 8、9 条。仅处理受案范围内的纠错重裁或范围外的普通仲裁事项。
纠错与范围外两项同时出现时保留复核，不在此设定优先顺序。 -/
def award (corrective : Bool) (withinScope : Option Bool) (s : Stage) : Action :=
  match corrective, withinScope with
  | true, some true => .acceptLabor
  | false, some false => exclusion s
  | _, _ => .review

theorem award_iff (c : Bool) (w : Option Bool) (s : Stage) :
    (award c w s = .acceptLabor ↔ c = true ∧ w = some true) ∧
    (award c w s = .decline ↔ c = false ∧ w = some false ∧ s = .beforeAcceptance) ∧
    (award c w s = .dismissByRuling ↔ c = false ∧ w = some false ∧ s = .alreadyAccepted) := by
  cases s <;> unfold award <;> split <;> simp [exclusion] <;> grind

theorem award_review_iff (c : Bool) (w : Option Bool) (s : Stage) :
    award c w s = .review ↔ w = none ∨ w = some (!c) := by
  cases w with
  | none => cases s <;> cases c <;> decide
  | some b => cases s <;> cases c <;> cases b <;> decide

/-- 同属法院范围外，仲裁机构先前拒收和已经仲裁的程序前提不同。 -/
theorem refused_vs_arbitrated (s : Stage) :
    classification true (some .outsideCourt) = .review ∧
    award false (some false) s = exclusion s ∧ exclusion s ≠ .review := by
  cases s <;> decide

example : jurisdiction (some true) (.afterNotice (some true) (some false)) = .review := rfl
example : party true none .alreadyAccepted = .review := rfl

def demoOutput : IO Unit := do
  let first := jurisdiction (some true) .initial
  let again := jurisdiction (some true) (.afterNotice (some true) (some true))
  let confirmed := party true (some true) .alreadyAccepted
  IO.println s!"劳动争议解释（一）第5、7条，原机构有管辖权，初诉须告知并书面通知 {first == .applyAndNotify}，仍拒收后同事项再诉应受理 {again == .acceptLabor}，书面拒收且确属主体不适格时已受理须裁定驳回起诉 {confirmed == .dismissByRuling}"

end CnLaw.Semantics.LaborRefusal
