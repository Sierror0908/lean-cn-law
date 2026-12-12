import CnLaw.Kernel.Norm

/-!
# 行政机关负责人出庭应诉

最高人民法院《关于行政机关负责人出庭应诉若干问题的规定》
（法释〔2020〕3号，自 2020-07-01 施行）第 2–4、7–9 条。
https://www.court.gov.cn/fabu/xiangqing/238121.html

限定已确定应出庭机关及人选的场景。实际参加庭审、身份审查及开放性事实由外部查明。
-/

namespace CnLaw.Semantics.AdminHeadAppearance

/-- 第 2 条。职务相对于所代表的被诉机关，分管指参与分管被诉行为实施工作。 -/
inductive Role where
  | chief | deputy
  | deputyRank (sharesResponsibility : Bool)
  | otherHead (sharesResponsibility : Bool)
  | entrusted | subordinate | staff
  deriving DecidableEq, Repr

def eligible : Role → Bool
  | .chief | .deputy => true
  | .deputyRank b | .otherHead b => b
  | .entrusted | .subordinate | .staff => false

theorem eligible_iff (r : Role) :
    eligible r = true ↔ r = .chief ∨ r = .deputy ∨
      r = .deputyRank true ∨ r = .otherHead true := by
  cases r <;> simp [eligible]

/-- 第 3 条。共同被告案件记录实际采用的确定途径，两途径无先后要求。 -/
inductive Selection where
  | sole | agreement | court
  deriving Repr

def selectionRoutes (joint : Bool) : List Selection :=
  if joint then [.agreement, .court] else [.sole]

theorem joint_selection_iff (s : Selection) :
    s ∈ selectionRoutes true ↔ s = .agreement ∨ s = .court := by
  simp [selectionRoutes]

/-- 出席者以何种途径确定、以何种身份实际参加。 -/
structure Participant where
  selection : Selection
  role : Role
  deriving Repr

def attended (people : List Participant) : Bool :=
  people.any fun p => eligible p.role

theorem joint_routes (r : Role) (ps : List Participant) :
    attended (⟨.agreement, r⟩ :: ps) = attended (⟨.court, r⟩ :: ps) ∧
    attended (⟨.court, r⟩ :: ps) = (eligible r || attended ps) := by
  simp [attended]

theorem outsiders_irrelevant (s : Selection) (ps : List Participant) :
    attended (⟨s, .entrusted⟩ :: ps) = attended ps ∧
    attended (⟨s, .subordinate⟩ :: ps) = attended ps := by
  simp [attended, eligible]

structure NoticeFacts where
  majorPublicInterest : Bool
  highAttention : Bool
  groupIncidentRisk : Bool
  otherMandatory : Bool
  needed : Bool
  majorPersonalOrProperty : Bool
  publicInterestSuit : Bool
  superiorDocumentRequires : Bool
  otherCourtGround : Bool

def mandatory (f : NoticeFacts) : Bool :=
  f.majorPublicInterest || f.highAttention || f.groupIncidentRisk || f.otherMandatory

def discretionaryGround (f : NoticeFacts) : Bool :=
  f.majorPersonalOrProperty || f.publicInterestSuit || f.superiorDocumentRequires ||
    f.otherCourtGround

/-- 第 4 条。none 仅表示本条未触发，实际通知另记。 -/
def notice (f : NoticeFacts) : Option NKind :=
  if mandatory f then some .duty
  else if f.needed && discretionaryGround f then some .permission
  else none

theorem duty_iff (f : NoticeFacts) :
    notice f = some .duty ↔ mandatory f = true := by
  unfold notice
  repeat' first | split | simp_all

theorem permission_iff (f : NoticeFacts) :
    notice f = some .permission ↔ mandatory f = false ∧
      f.needed = true ∧ discretionaryGround f = true := by
  cases hm : mandatory f <;> cases hn : f.needed <;> cases hd : discretionaryGround f <;>
    simp [notice, hm, hn, hd]

theorem no_notice_ground_iff (f : NoticeFacts) :
    notice f = none ↔ mandatory f = false ∧
      (f.needed = false ∨ discretionaryGround f = false) := by
  cases hm : mandatory f <;> cases hn : f.needed <;> cases hd : discretionaryGround f <;>
    simp [notice, hm, hn, hd]

/-- 同案同审级仍区分不同审理程序。 -/
structure Scope where
  obligationId : Nat  -- 同一被评价的出庭义务主体或共同被告组
  caseId : Nat
  instanceId : Nat
  proceedingId : Nat
  deriving DecidableEq, Repr

structure Hearing where
  scope : Scope
  ordinal : Nat  -- 程序内从零起的庭次
  people : List Participant
  deriving Repr

inductive Credit where
  | present | generallyRecognizable | noCredit
  deriving DecidableEq, Repr

def usable (now past : Hearing) : Bool :=
  decide (past.scope = now.scope ∧ past.ordinal < now.ordinal) && attended past.people

/-- 第 7 条。本庭已经实际到庭优先；called 只记法院是否通知本庭出庭。
已有适格到庭记录后，即使首次发通知也是要求再次出庭。 -/
def credit (now : Hearing) (called : Bool) (records : List Hearing) : Credit :=
  if attended now.people then .present
  else if !called && records.any (usable now) then .generallyRecognizable
  else .noCredit

theorem present_iff (now : Hearing) (called : Bool) (xs : List Hearing) :
    credit now called xs = .present ↔ attended now.people = true := by
  unfold credit
  repeat' first | split | simp_all

theorem recognition_iff (now : Hearing) (called : Bool) (xs : List Hearing) :
    credit now called xs = .generallyRecognizable ↔
      attended now.people = false ∧ called = false ∧
      ∃ h ∈ xs, (h.scope = now.scope ∧ h.ordinal < now.ordinal) ∧
        ∃ p ∈ h.people, eligible p.role = true := by
  unfold credit
  split
  · simp_all
  · simp_all [ite_eq_left_iff, List.any_eq_true, usable, attended, and_assoc]

theorem no_credit_iff (now : Hearing) (called : Bool) (xs : List Hearing) :
    credit now called xs = .noCredit ↔ attended now.people = false ∧
      (called = true ∨ ∀ h ∈ xs, usable now h = false) := by
  cases h : attended now.people <;> cases called <;>
    simp [credit, h]

theorem renewed_notice (now : Hearing) (xs : List Hearing) :
    credit now true xs = (if attended now.people then .present else .noCredit) := by
  simp [credit]

/-- 无论此前是否收到过通知，本庭通知均阻断曾经到庭带来的一般认定。 -/
theorem first_call_after_voluntary (now : Hearing) (xs : List Hearing)
    (prior : credit now false xs = .generallyRecognizable) :
    credit now true xs = .noCredit := by
  rw [renewed_notice, ((recognition_iff now false xs).mp prior).1]
  rfl

theorem unrelated_irrelevant (now h : Hearing) (called : Bool) (xs : List Hearing)
    (bad : h.scope ≠ now.scope ∨ now.ordinal ≤ h.ordinal) :
    credit now called (h :: xs) = credit now called xs := by
  have hn : ¬ (h.scope = now.scope ∧ h.ordinal < now.ordinal) := by
    rintro ⟨eq, lt⟩
    exact bad.elim (· eq) (Nat.not_le_of_lt lt)
  simp [credit, List.any_cons, usable, hn]

theorem other_proceedings (now : Hearing) (called : Bool) (xs : List Hearing)
    (outside : ∀ h ∈ xs, h.scope ≠ now.scope) (absent : attended now.people = false) :
    credit now called xs = .noCredit := by
  induction xs with
  | nil => simp [credit, absent]
  | cons h xs ih =>
    rw [unrelated_irrelevant now h called xs (.inl (outside h (by simp)))]
    exact ih fun x hx => outside x (by simp [hx])

/-- 第 8 条。前三类与兜底事由均以确实不能出庭为前提。 -/
inductive Reason where
  | forceMajeure | accident | irreplaceableDuty | otherValid | unsupported
  deriving DecidableEq, Repr

structure Absence where
  reason : Reason
  materials : Bool
  sealedByAgency : Bool
  signedByPrincipal : Bool
  application : Bool

structure Review where
  mustReviewReasonsAndEvidence : Bool
  mustSubmit : Bool
  formComplete : Bool
  mayGrantApplication : Bool
  mayPostponeExOfficio : Bool
  deriving Repr

/-- 第 9 条。针对提出不能出庭理由者，事由分类取法院认定，形式检查不代替实质审查。 -/
def review (a : Absence) : Review :=
  let valid := decide (a.reason ≠ .unsupported)
  ⟨true, valid, a.materials && (a.sealedByAgency || a.signedByPrincipal),
    valid && a.application, valid⟩

theorem evidence_iff (a : Absence) :
    (review a).formComplete = true ↔ a.materials = true ∧
      (a.sealedByAgency = true ∨ a.signedByPrincipal = true) := by
  simp [review]

theorem postponement (a : Absence) :
    (review a).mustReviewReasonsAndEvidence = true ∧
    ((review a).mustSubmit = true ↔ a.reason ≠ .unsupported) ∧
    ((review a).mayGrantApplication = true ↔ a.reason ≠ .unsupported ∧ a.application = true) ∧
    ((review a).mayPostponeExOfficio = true ↔ a.reason ≠ .unsupported) := by
  simp [review]

theorem deputy_then_appeal (c : Nat) :
    let first : Scope := ⟨0, c, 1, 0⟩
    let history : List Hearing := [⟨first, 0, [⟨.sole, .deputy⟩]⟩]
    let next : Hearing := ⟨first, 1, []⟩
    credit next false history = .generallyRecognizable ∧
    credit next true history = .noCredit ∧
    credit ⟨⟨0, c, 2, 0⟩, 0, [⟨.sole, .subordinate⟩]⟩ true history = .noCredit := by
  refine ⟨?_, rfl, ?_⟩
  · rw [recognition_iff]
    simp [attended, eligible]
  apply other_proceedings
  · simp
  · rfl

end CnLaw.Semantics.AdminHeadAppearance
