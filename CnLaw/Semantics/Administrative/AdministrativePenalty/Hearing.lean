import CnLaw.Generated.Administrative.AdministrativePenaltyLaw
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-!
# 行政处罚听证的申请与会前通知

《行政处罚法》（2021 年修订，2021-07-15 施行）第 63 条第 1 款、
第 64 条第（一）（二）项、第 85 条。见 corpus/administrative_penalty_law/。
均输入已按法定口径核定的工作日数，不含法定节假日。日期换算、送达及期间调整
由外部确定。本模型限尚未申请或在有效告知后提出申请的情形。
-/

namespace CnLaw.Semantics.PenaltyHearing

open Generated.AdministrativePenaltyLaw

theorem sources_exist :
    [(sec_63, [1, 1]), (sec_63, [1, 2]), (sec_63, [1, 3]), (sec_63, [1, 4]),
     (sec_63, [1, 5]), (sec_63, [1, 6]), (sec_64, [1, 1]), (sec_64, [1, 2]),
     (sec_85, [1])].all (fun (s, path) =>
       (TextPosition.ofPath? Generated.corpusDigest? s path).isSome) = true := by decide

/-- 第 63 条第 1 款第（一）至（四）项。金额或价值是否较大由外部核定。 -/
inductive Penalty where
  | fine (large : Bool)
  | confiscate (largeProceeds highValueProperty : Bool)
  | lowerQualification | revokePermit
  | suspendProductionOrBusiness | close | restrictOccupation
  | other
  deriving Repr, DecidableEq

def listed : Penalty → Bool
  | .fine large => large
  | .confiscate proceeds property => proceeds || property
  | .lowerQualification | .revokePermit | .suspendProductionOrBusiness
  | .close | .restrictOccupation => true
  | .other => false

/-- 同一拟处罚决定，至少一项。另核第（五）项其他较重处罚和第（六）项
法律、法规、规章规定的其他情形。 -/
structure Proposal where
  first : Penalty
  others : List Penalty
  otherSerious : Bool
  separatelyPrescribed : Bool

def informRequired (p : Proposal) : Bool :=
  (p.first :: p.others).any listed || p.otherSerious || p.separatelyPrescribed

theorem inform_iff (p : Proposal) :
    informRequired p = true ↔
      (∃ x ∈ p.first :: p.others, listed x = true) ∨
        p.otherSerious = true ∨ p.separatelyPrescribed = true := by
  simp only [informRequired, Bool.or_eq_true, List.any_eq_true, or_assoc]

/-- 普通小额罚款不掩盖并处的其他处罚。两种没收门槛任一成立即可。 -/
theorem combined_penalties (proceeds property : Bool) :
    informRequired ⟨.fine false, [.confiscate proceeds property], false, false⟩ = true ↔
      proceeds = true ∨ property = true := by
  simp [informRequired, listed]

theorem other_grounds (serious prescribed : Bool) :
    informRequired ⟨.other, [], serious, prescribed⟩ = true ↔
      serious = true ∨ prescribed = true := by
  simp [informRequired, listed]

/-- 尚未提出申请时，分开记录是否已告知听证权。已申请时仅限有效告知后，
0 包括告知当日随即提出。 -/
inductive Request where
  | notInformed
  | informedNoRequest
  | requested (elapsedWorkdays : Nat)
  deriving Repr, DecidableEq

inductive Stage where
  | outsideArticle63
  | informParty
  | noRequest
  | mustOrganize
  | beyondFiveDays
  deriving Repr, DecidableEq

/-- 超过五个工作日仅标记超期，不推导禁止组织听证。 -/
def stage (p : Proposal) (r : Request) : Stage :=
  if informRequired p then
    match r with
    | .notInformed => .informParty
    | .informedNoRequest => .noRequest
    | .requested days => if days ≤ 5 then .mustOrganize else .beyondFiveDays
  else .outsideArticle63

theorem before_request (p : Proposal) (h : informRequired p = true) :
    stage p .notInformed = .informParty ∧
    stage p .informedNoRequest = .noRequest ∧
    stage p (.requested 0) = .mustOrganize := by
  simp [stage, h]

theorem outside_iff (p : Proposal) (r : Request) :
    stage p r = .outsideArticle63 ↔ informRequired p = false := by
  cases r <;> cases h : informRequired p <;> simp [stage, h] <;> split <;> simp

theorem organize_iff (p : Proposal) (r : Request) :
    stage p r = .mustOrganize ↔
      informRequired p = true ∧ ∃ d, r = .requested d ∧ d ≤ 5 := by
  cases r <;> cases h : informRequired p <;> simp [stage, h]

theorem late_iff (p : Proposal) (d : Nat) :
    stage p (.requested d) = .beyondFiveDays ↔ informRequired p = true ∧ 5 < d := by
  cases h : informRequired p <;> simp [stage, h]

/-- 每名收件人各有两项信息。some n 是相对举行听证提前的工作日数，
none 表示已查明未通知该项，不代指证据不明。 -/
structure Notice where
  timeLead : Option Nat
  placeLead : Option Nat

def onTime : Option Nat → Bool
  | none => false
  | some d => decide (7 ≤ d)

def Notice.complete (n : Notice) : Bool := onTime n.timeLead && onTime n.placeLead

/-- 当事人单列。其余有关人员每人一项，须已核清完整名单。 -/
def noticesOK (party : Notice) (others : List Notice) : Bool :=
  party.complete && others.all Notice.complete

theorem timely_iff (lead : Option Nat) :
    onTime lead = true ↔ ∃ d, lead = some d ∧ 7 ≤ d := by
  cases lead <;> simp [onTime]

theorem notices_iff (party : Notice) (others : List Notice) :
    noticesOK party others = true ↔
      ∀ n ∈ party :: others, (∃ d, n.timeLead = some d ∧ 7 ≤ d) ∧
        (∃ d, n.placeLead = some d ∧ 7 ≤ d) := by
  simp [noticesOK, Notice.complete, List.all_eq_true, timely_iff, and_assoc]

theorem missing_blocks (party : Notice) (others : List Notice) (n : Notice)
    (required : n ∈ party :: others) (missing : n.timeLead = none ∨ n.placeLead = none) :
    noticesOK party others = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨⟨_, ht, _⟩, ⟨_, hp, _⟩⟩ := (notices_iff party others).mp h n required
  rcases missing with h | h <;> simp_all

/-- 一人一项信息晚到，其他人再早获知也不能补足。 -/
theorem shortfall (party : Notice) (others : List Notice) (n : Notice) (d : Nat)
    (required : n ∈ party :: others) (late : d < 7)
    (item : n.timeLead = some d ∨ n.placeLead = some d) :
    noticesOK party others = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨ht, hp⟩ := (notices_iff party others).mp h n required
  rcases item with h | h
  · simp [h, Nat.not_le.mpr late] at ht
  · simp [h, Nat.not_le.mpr late] at hp

def revocation : Proposal := ⟨.revokePermit, [], false, false⟩

def bothAt (lead : Nat) : Notice := ⟨some lead, some lead⟩

/-- 两项期限方向不同。提出申请的时点不改变会前通知所需的提前量。 -/
theorem two_deadlines (elapsed lead : Nat) :
    (stage revocation (.requested elapsed) = .mustOrganize ∧
      noticesOK (bothAt 7) [⟨some 7, some lead⟩] = true) ↔ elapsed ≤ 5 ∧ 7 ≤ lead := by
  simp [organize_iff, revocation, informRequired, listed, noticesOK, Notice.complete, onTime, bothAt]

theorem notice_boundary :
    stage revocation (.requested 5) = .mustOrganize ∧
    stage revocation (.requested 6) = .beyondFiveDays ∧
    noticesOK (bothAt 7) [⟨some 7, some 6⟩] = false ∧
    noticesOK (bothAt 7) [bothAt 7] = true ∧
    noticesOK ⟨none, some 7⟩ [] = false := by decide

def demoOutput : IO Unit := do
  IO.println s!"行政处罚听证，拟吊销许可证件，告知后第 5、6 个工作日申请 {repr (stage revocation (.requested 5))}、{repr (stage revocation (.requested 6))}"
  for d in [6, 7] do
    IO.println s!"    - 其余通知均提前 7 个工作日，一人提前 {d} 个工作日获知地点，通知达标 {noticesOK (bothAt 7) [⟨some 7, some d⟩]}"

end CnLaw.Semantics.PenaltyHearing
