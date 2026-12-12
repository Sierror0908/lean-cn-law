import CnLaw.Generated.Administrative.AdministrativePenaltyLaw

/-!
《行政处罚法》（2021 年修订，2021-07-15 施行）第 51、53、67–70 条。
限单项警告或罚款。第 57 条仅作为已依法作出罚款决定的输入。
事实认定、其他程序要件及特别法内容由外部核实。金额单位为分。
-/
namespace CnLaw.Semantics.AdministrativeOnSiteFine

open CnLaw.Generated.AdministrativePenaltyLaw

theorem sources_live :
    [sec_51, sec_53, sec_57, sec_67, sec_68, sec_69, sec_70].all
      (fun s => s.live "") = true ∧ sec_68.hasPath [1, 1] = true ∧
      sec_68.hasPath [1, 2] = true := by decide

inductive Party where
  | citizen | legalPersonOrOther
  deriving DecidableEq, Repr

def ceilingFen : Party → Nat
  | .citizen => 20000
  | .legalPersonOrOther => 300000

inductive Sanction where
  | warning
  | fine (fen : Nat)
  deriving Repr

structure Grounds where
  factsCertain : Bool
  statutoryBasis : Bool
  otherLaw : Bool

/-- 第 51 条。特别规定转交外部判断，零金额不作为罚款。 -/
def mayDecide (g : Grounds) (p : Party) (s : Sanction) : Option Bool :=
  if g.otherLaw then none else
    some (g.factsCertain && g.statutoryBasis && match s with
      | .warning => true
      | .fine n => decide (0 < n ∧ n ≤ ceilingFen p))

inductive Procedure where
  | noDecision | art51 | art57
  deriving DecidableEq, Repr

inductive Collector where
  | agency | officer
  deriving DecidableEq, Repr

structure Circumstances where
  hardToEnforceLater : Bool
  designatedArea : Bool
  paymentDifficulty : Bool
  partyRequested : Bool

/-- 第 69 条。地区指边远、水上、交通不便地区，困难指法定缴款渠道确有困难。 -/
def regional (c : Circumstances) : Bool :=
  c.designatedArea && c.paymentDifficulty && c.partyRequested

/-- 第 53、67–69 条。仅对实际依第 51 条作出的决定开放第 68 条路径。 -/
def mayCollect (g : Grounds) (p : Party) (s : Sanction) (proc : Procedure)
    (who : Collector) (c : Circumstances) : Option Bool :=
  match s, proc with
  | .warning, _ | _, .noDecision => some false
  | .fine n, .art57 => some (decide (0 < n) && regional c)
  | .fine n, .art51 => (mayDecide g p s).map fun eligible =>
      eligible && ((who == .officer && (decide (n ≤ 10000) || c.hardToEnforceLater))
        || regional c)

/-- 第 70 条的拒缴事由独立于权限。第二参数表示已出具法定统一专用票据。 -/
def mayRefuseForReceipt (collectingOnSite properReceipt : Bool) : Bool :=
  collectingOnSite && !properReceipt

theorem deferred_iff (g : Grounds) (p : Party) (s : Sanction) :
    mayDecide g p s = none ↔ g.otherLaw = true := by
  simp [mayDecide]

theorem fine_iff (g : Grounds) (p : Party) (n : Nat) :
    mayDecide g p (.fine n) = some true ↔
      g.otherLaw = false ∧ g.factsCertain ∧ g.statutoryBasis ∧ 0 < n ∧ n ≤ ceilingFen p := by
  simp [mayDecide, and_assoc]

theorem warning_iff (g : Grounds) (p : Party) :
    mayDecide g p .warning = some true ↔
      g.otherLaw = false ∧ g.factsCertain ∧ g.statutoryBasis := by
  simp [mayDecide]

theorem no_collection (g : Grounds) (p : Party) (s : Sanction) (proc : Procedure)
    (w : Collector) (c : Circumstances) :
    mayCollect g p .warning proc w c = some false ∧
    mayCollect g p s .noDecision w c = some false ∧
    (mayCollect g p (.fine 0) proc w c ≠ some true) := by
  cases s <;> cases proc <;> simp [mayCollect, mayDecide]

theorem collection_deferred_iff (g : Grounds) (p : Party) (n : Nat) (proc : Procedure)
    (w : Collector) (c : Circumstances) :
    mayCollect g p (.fine n) proc w c = none ↔ proc = .art51 ∧ g.otherLaw := by
  cases proc <;> simp [mayCollect, deferred_iff]

theorem art57_iff (g : Grounds) (p : Party) (n : Nat) (w : Collector) (c : Circumstances) :
    mayCollect g p (.fine n) .art57 w c = some true ↔
      0 < n ∧ c.designatedArea ∧ c.paymentDifficulty ∧ c.partyRequested := by
  simp [mayCollect, regional, and_assoc]

theorem art51_collection_iff (g : Grounds) (p : Party) (n : Nat) (w : Collector)
    (c : Circumstances) :
    mayCollect g p (.fine n) .art51 w c = some true ↔
      mayDecide g p (.fine n) = some true ∧
      ((w = .officer ∧ (n ≤ 10000 ∨ c.hardToEnforceLater)) ∨
       (c.designatedArea ∧ c.paymentDifficulty ∧ c.partyRequested)) := by
  cases h : mayDecide g p (.fine n) with
  | none => simp [mayCollect, h]
  | some b => cases b <;> simp [mayCollect, h, regional, and_assoc]

/-- 对执法人员证明整个差集的充要条件。行政机关在排除第 69 条后更无收缴权限。 -/
theorem separation_iff (g : Grounds) (p : Party) (n : Nat) (c : Circumstances)
    (later : c.hardToEnforceLater = false) (area : regional c = false) :
    (mayDecide g p (.fine n) = some true ∧
     ∀ w, mayCollect g p (.fine n) .art51 w c = some false) ↔
    g.otherLaw = false ∧ g.factsCertain ∧ g.statutoryBasis ∧ 10000 < n ∧
      n ≤ (match p with | .citizen => 20000 | .legalPersonOrOther => 300000) := by
  constructor
  · rintro ⟨hd, hc⟩
    have ho := hc .officer
    simp [mayCollect, hd, later, area] at ho
    obtain ⟨h₁, h₂, h₃, _, h₄⟩ := (fine_iff ..).mp hd
    exact ⟨h₁, h₂, h₃, ho, by cases p <;> exact h₄⟩
  · rintro ⟨h₁, h₂, h₃, lo, hi⟩
    have hd := (fine_iff g p n).mpr ⟨h₁, h₂, h₃, by omega, by cases p <;> exact hi⟩
    exact ⟨hd, fun w => by simp [mayCollect, hd, later, area, Nat.not_le.mpr lo]⟩

theorem small_fine (g : Grounds) (p : Party) (n : Nat) (c : Circumstances)
    (hd : mayDecide g p (.fine n) = some true) (low : n ≤ 10000) :
    mayCollect g p (.fine n) .art51 .officer c = some true := by
  simp [mayCollect, hd, low]

theorem enforcement_exception (g : Grounds) (p : Party) (n : Nat) (c : Circumstances)
    (hd : mayDecide g p (.fine n) = some true) (high : 10000 < n)
    (area : regional c = false) :
    mayCollect g p (.fine n) .art51 .officer c = some c.hardToEnforceLater ∧
    mayCollect g p (.fine n) .art51 .agency c = some false := by
  simp [mayCollect, hd, area, Nat.not_le.mpr high]

theorem refusal_iff (collecting receipt : Bool) :
    mayRefuseForReceipt collecting receipt = true ↔ collecting = true ∧ receipt = false := by
  simp [mayRefuseForReceipt]

theorem citizen_101 (hard : Bool) :
    mayDecide ⟨true, true, false⟩ .citizen (.fine 10100) = some true ∧
    mayCollect ⟨true, true, false⟩ .citizen (.fine 10100) .art51 .officer
      ⟨hard, false, false, false⟩ = some hard := by
  cases hard <;> decide

end CnLaw.Semantics.AdministrativeOnSiteFine
