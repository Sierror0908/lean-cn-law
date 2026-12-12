import CnLawNational.S.Procedural.S001.Part001

/-!
《中华人民共和国刑事诉讼法》第三十九条（2018 年修正）。
限辩护律师会见犯罪嫌疑人、被告人。第三款的事先通知是侦查机关的独立义务。
-/
namespace CnLaw.Semantics.DefenseMeeting

theorem article39_live :
    [("1", 0), ("2", 1), ("3", 2), ("4", 3), ("5", 4)].all (fun p =>
      Loc.inForce ⟨CnLawNational.S.Procedural.S001.s_39, p.1, some p.2⟩) = true := by decide

structure Papers where
  license : Bool
  firmProof : Bool
  mandate : Bool
  aidLetter : Bool

def Papers.complete (p : Papers) : Bool :=
  p.license && p.firmProof && (p.mandate || p.aidLetter)

theorem complete_iff (p : Papers) :
    p.complete = true ↔ p.license = true ∧ p.firmProof = true ∧
      (p.mandate = true ∨ p.aidLetter = true) := by
  simp [Papers.complete, and_assoc]

inductive Offense where
  | ordinary | nationalSecurity | terrorism
  deriving DecidableEq

/-- 侦查期间的嫌疑人、其他移送前情形、移送当日起。限通常单向流程。 -/
inductive Stage where
  | investigating | otherBeforeTransfer | fromTransfer
  deriving DecidableEq

def needsPermission (o : Offense) (s : Stage) : Bool :=
  decide (s = .investigating ∧ o ≠ .ordinary)

theorem permission_iff (o : Offense) (s : Stage) :
    needsPermission o s = true ↔ s = .investigating ∧
      (o = .nationalSecurity ∨ o = .terrorism) := by
  cases o <;> simp [needsPermission]

/-- 第四、五款：在会见中单独判断核实有关证据的时间条件。 -/
def mayVerifyEvidence (s : Stage) : Bool :=
  decide (s = .fromTransfer)

theorem evidence_boundary (s : Stage) :
    (mayVerifyEvidence s = true ↔ s = .fromTransfer) ∧
    (mayVerifyEvidence s = false ↔ s = .investigating ∨ s = .otherBeforeTransfer) := by
  cases s <;> decide

/-- 第五款未援引第二款。 -/
inductive Measure where
  | custody | residentialSurveillance

inductive Assessment where
  | outsideParagraphTwo | incompletePapers | permissionMissing | withinCap | overCap
  deriving DecidableEq, Repr

/-- 仅核对在押且手续齐备的请求。输入外部核定计入上限的整数秒数。
不处理第一百零五条的适用、起算及节假日换算。 -/
def assess (m : Measure) (p : Papers) (o : Offense) (s : Stage)
    (permitted : Bool) (countedSeconds : Nat) : Assessment :=
  match m with
  | .residentialSurveillance => .outsideParagraphTwo
  | .custody =>
    if !p.complete then .incompletePapers
    else if needsPermission o s && !permitted then .permissionMissing
    else if countedSeconds ≤ 48 * 3600 then .withinCap else .overCap

variable (p : Papers) (o : Offense) (s : Stage) (a : Bool) (t : Nat)

theorem surveillance_excluded :
    assess .residentialSurveillance p o s a t = .outsideParagraphTwo := rfl

theorem aid_substitution (license firm : Bool) :
    assess .custody ⟨license, firm, false, true⟩ o s a t =
    assess .custody ⟨license, firm, true, false⟩ o s a t := rfl

theorem aid_still_needs_permission (h : o = .nationalSecurity ∨ o = .terrorism) :
    assess .custody ⟨true, true, false, true⟩ o .investigating false t =
      .permissionMissing := by
  rcases h with rfl | rfl <;> rfl

theorem missing_papers_iff :
    assess .custody p o s a t = .incompletePapers ↔
      p.license = false ∨ p.firmProof = false ∨
        (p.mandate = false ∧ p.aidLetter = false) := by
  simp [assess, Papers.complete]
  grind

theorem missing_permission_iff :
    assess .custody p o s a t = .permissionMissing ↔
      p.complete = true ∧ needsPermission o s = true ∧ a = false := by
  simp [assess]
  grind

theorem within_iff :
    assess .custody p o s a t = .withinCap ↔
      p.complete = true ∧ (needsPermission o s = true → a = true) ∧ t ≤ 172800 := by
  simp [assess]
  grind

theorem over_iff :
    assess .custody p o s a t = .overCap ↔
      p.complete = true ∧ (needsPermission o s = true → a = true) ∧ 172800 < t := by
  simp [assess]
  grind

theorem ordinary_boundaries (h : p.complete = true) :
    assess .custody p .ordinary s a (48 * 3600) = .withinCap ∧
    assess .custody p .ordinary s a (48 * 3600 + 1) = .overCap ∧
    assess .custody p .ordinary s a (49 * 3600) = .overCap := by
  simp [within_iff, over_iff, h, needsPermission]

end CnLaw.Semantics.DefenseMeeting
