import CnLaw.Generated.CorpusDigests
import CnLaw.Generated.Procedural.LaborArbitrationLaw
import CnLaw.Generated.Social.LaborDisputeInterp1
import CnLaw.Kernel.TextPosition
import CnLaw.Semantics.Procedural.LaborArbitration.AwardEnforcement
import CnLaw.Semantics.Procedural.LaborArbitration.AwardRemedies

/-!
# 用人单位申请撤销劳动仲裁终局裁决的审理方式与裁定效力

《劳动争议调解仲裁法》第 49 条（2008-05-01 施行）和劳动争议解释（一）
第 22 条、第 23 条第 1 款（法释〔2020〕26号，2021-01-01 施行）。
限已进入有管辖权中院审理的一份终局裁决。劳动者另行起诉的竞合先按解释
第 21 条处理。合议庭对新材料、开庭必要性和法定撤销事由的判断由外部给定。
-/

namespace CnLaw.Semantics.LaborSetAsideReview

open LaborAwardRemedies LaborAwardEnforcement

theorem sources_exist :
    [(Generated.LaborArbitrationLaw.sec_49, [1]), (Generated.LaborArbitrationLaw.sec_49, [2]),
     (Generated.LaborArbitrationLaw.sec_49, [3]), (Generated.LaborDisputeInterp1.sec_22, [1]),
     (Generated.LaborDisputeInterp1.sec_23, [1])].all (fun (s, path) =>
       (TextPosition.ofPath? Generated.corpusDigest? s path).isSome) = true := by decide

structure Preparation where
  fileReviewed : Bool
  investigated : Bool
  partiesQuestioned : Bool
  newFacts : Bool
  newEvidence : Bool
  newReasons : Bool
  panelDeemsHearingUnnecessary : Bool

/-- 仅检查合议制和开庭要求。例外允许合议庭不开庭，仍可选择开庭。 -/
def procedureOK (p : Preparation) (collegiate heldHearing : Bool) : Bool :=
  collegiate && (heldHearing ||
    (p.fileReviewed && p.investigated && p.partiesQuestioned &&
     !p.newFacts && !p.newEvidence && !p.newReasons && p.panelDeemsHearingUnnecessary))

theorem no_hearing_iff (p : Preparation) (panel : Bool) :
    procedureOK p panel false = true ↔
      panel = true ∧ p.fileReviewed = true ∧ p.investigated = true ∧
      p.partiesQuestioned = true ∧ p.newFacts = false ∧ p.newEvidence = false ∧
      p.newReasons = false ∧ p.panelDeemsHearingUnnecessary = true := by
  simp [procedureOK, and_assoc]

theorem panel_always_required (p : Preparation) (held : Bool) :
    procedureOK p false held = false ∧ procedureOK p true true = true := by
  simp [procedureOK]

theorem new_material_requires_hearing (p : Preparation)
    (h : p.newFacts = true ∨ p.newEvidence = true ∨ p.newReasons = true) :
    procedureOK p true false = false := by
  rcases h with h | h | h <;> simp [procedureOK, h]

/-- 第 49 条第 2 款。仅列入合议庭已审查核实的事由。空表不推断法院应驳回。 -/
def mustSetAside (verified : List Ground) : Bool := !verified.isEmpty

theorem verified_ground_iff (gs : List Ground) :
    mustSetAside gs = true ↔ ∃ g, g ∈ gs := by
  cases gs <;> simp [mustSetAside]

/-- 允许不开庭与应当撤销可以同时成立。 -/
def examplePrep : Preparation := ⟨true, true, true, false, false, false, true⟩

theorem hearing_and_merits (g : Ground) (gs : List Ground) :
    procedureOK examplePrep true false = true ∧
    procedureOK { examplePrep with newEvidence := true } true false = false ∧
    mustSetAside (g :: gs) = true := by
  simp [examplePrep, procedureOK, mustSetAside]

/-- 第 22 条的两种终审裁定。待审、撤回不据本条判断终审效力。 -/
inductive Effect where
  | outsideArticle22
  | finalDismissal
  | finalAnnulment (disputeRemedy : Result)
  deriving DecidableEq, Repr

/-- 仅撤销后对原争议衔接第 49 条第 3 款，以该方收到撤销裁定书当日为第 0 日。
其他分支忽略日数，不处理期间耽误、节假日顺延或执行。 -/
def effect (r : Review) (party : Party) (days : Nat) : Effect :=
  match r with
  | .pending | .withdrawn => .outsideArticle22
  | .rejected => .finalDismissal
  | .awardSetAside => .finalAnnulment (remedy (.afterAnnulment party days))

theorem final_rulings_iff (r : Review) (party : Party) (days : Nat) :
    effect r party days ≠ .outsideArticle22 ↔ r = .rejected ∨ r = .awardSetAside := by
  cases r <;> simp [effect]

theorem new_suit_iff (r : Review) (party : Party) (days : Nat) :
    effect r party days = .finalAnnulment .sue ↔ r = .awardSetAside ∧ days ≤ 15 := by
  cases r <;> simp [effect, remedy]

theorem expired_iff (r : Review) (party : Party) (days : Nat) :
    effect r party days = .finalAnnulment .expired ↔ r = .awardSetAside ∧ 15 < days := by
  cases r <;> simp [effect, remedy]

theorem ruling_boundary (party : Party) :
    effect .rejected party 15 = .finalDismissal ∧
    effect .awardSetAside party 15 = .finalAnnulment .sue ∧
    effect .awardSetAside party 16 = .finalAnnulment .expired := by
  simp [effect, remedy]

def demoOutput : IO Unit := do
  IO.println s!"劳动仲裁撤销审查，合议庭可不开庭 {procedureOK examplePrep true false}，出现新证据后 {procedureOK { examplePrep with newEvidence := true } true false}"
  for day in [15, 16] do
    IO.println s!"    - 劳动者收到撤销裁定后第{day}日，就原争议起诉 {repr (effect .awardSetAside .worker day)}"

end CnLaw.Semantics.LaborSetAsideReview
