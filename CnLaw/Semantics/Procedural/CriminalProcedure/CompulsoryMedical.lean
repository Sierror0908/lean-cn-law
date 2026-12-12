import CnLaw.Kernel.Organization

/-!
刑事诉讼法（2018 年修正）第 302–306 条与法释〔2021〕1号第 630、637、639、645–647 条。
单案正面规则。法源和未建模的程序分支见 docs/legal-mapping.md。
-/
namespace CnLaw.Semantics.CompulsoryMedical

open CnLaw.Organization

/-- 同一行为、同一人。鉴定程序及依法不负刑事责任的认定均由外部提供。 -/
structure Findings where
  violence : FactStatus
  publicDanger : FactStatus
  seriousPersonalDanger : FactStatus
  mentalIllness : FactStatus
  lawfulAppraisal : FactStatus
  noCriminalLiability : FactStatus
  futureDanger : FactStatus
  criminalDegree : FactStatus

/-- 第 302 条文本层的许可条件。 -/
def statutory (f : Findings) : FactStatus :=
  .all [f.violence, f.publicDanger.or f.seriousPersonalDanger, f.mentalIllness,
    f.lawfulAppraisal, f.noCriminalLiability, f.futureDanger]

/-- 解释第 630 条另列社会危害性达到犯罪程度。 -/
def eligible (f : Findings) : FactStatus :=
  (statutory f).and f.criminalDegree

private theorem either_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem eligible_iff (f : Findings) :
    eligible f = .established ↔
      f.violence = .established ∧
      (f.publicDanger = .established ∨ f.seriousPersonalDanger = .established) ∧
      f.mentalIllness = .established ∧ f.lawfulAppraisal = .established ∧
      f.noCriminalLiability = .established ∧ f.futureDanger = .established ∧
      f.criminalDegree = .established := by
  simp [eligible, statutory, FactStatus.all, FactStatus.and_eq_established_iff,
    either_established, and_assoc]

theorem no_future_danger_excludes (f : Findings) (h : f.futureDanger = .negated) :
    statutory f = .negated ∧ eligible f = .negated := by
  have absorb (a : FactStatus) : a.and .negated = .negated := by cases a <;> rfl
  have hn : statutory f = .negated := by
    simp only [statutory, FactStatus.all, h, show FactStatus.negated.and .established = .negated from rfl, absorb]
  exact ⟨hn, by rw [eligible, hn]; rfl⟩

/-- 无论公共安全这一支如何认定，严重危害公民人身安全这一支已足以通过析取。 -/
theorem personal_danger_boundary (publicRisk future degree : FactStatus) :
    eligible ⟨.established, publicRisk, .established, .established, .established,
      .established, future, degree⟩ = future.and degree := by
  cases publicRisk <;> cases future <;> cases degree <;> rfl

/-- 第 304 条第 2 款，审理中总须通知法定代理人，未委托时另通知法律援助机构。 -/
inductive Notices where
  | representative
  | representativeAndLegalAid
  deriving DecidableEq, Repr

def hearingNotices (hasAgent : Bool) : Notices :=
  if hasAgent then .representative else .representativeAndLegalAid

theorem legal_aid_notice_iff (hasAgent : Bool) :
    hearingNotices hasAgent = .representativeAndLegalAid ↔ hasAgent = false := by
  cases hasAgent <;> decide

/-- 第 303、305 条。仅表示本次审理产生的强制医疗决定义务，不推断实际决定。
    none 表示尚无审理结论，some 中放法院经审理认定的事实。 -/
inductive OrderDuty where
  | decideWithinMonths (months : Nat)
  deriving DecidableEq, Repr

def courtDuty (reviewed : Option Findings) : Option OrderDuty :=
  reviewed.bind fun f =>
    if eligible f = .established then some (.decideWithinMonths 1) else none

theorem deadline_iff (reviewed : Option Findings) (months : Nat) :
    courtDuty reviewed = some (.decideWithinMonths months) ↔
      months = 1 ∧ ∃ f, reviewed = some f ∧ eligible f = .established := by
  cases reviewed with
  | none => simp [courtDuty]
  | some f =>
    by_cases h : eligible f = .established <;> simp [courtDuty, h] <;> exact eq_comm

theorem duty_absent_iff (reviewed : Option Findings) :
    courtDuty reviewed = none ↔ ∀ f, reviewed = some f → eligible f ≠ .established := by
  cases reviewed with
  | none => simp [courtDuty]
  | some f => by_cases h : eligible f = .established <;> simp [courtDuty, h]

theorem appraisal_alone_insufficient (f : Findings)
    (missing : f.violence ≠ .established ∨ f.futureDanger ≠ .established ∨
      f.criminalDegree ≠ .established ∨
      (f.publicDanger ≠ .established ∧ f.seriousPersonalDanger ≠ .established)) :
    courtDuty (some { f with
      mentalIllness := .established, lawfulAppraisal := .established,
      noCriminalLiability := .established }) = none := by
  simp only [duty_absent_iff, Option.some.injEq, forall_eq', ne_eq, eligible_iff]
  grind

/-- 第 306 条。以下均以正在执行本案强制医疗为前提，两个字段均为肯定方向。 -/
structure Assessment where
  personalDanger : FactStatus
  continuedNeed : FactStatus

/-- 定期诊断评估后，机构及时提出解除意见的条件。 -/
def reportStatus (a : Assessment) : FactStatus :=
  a.personalDanger.not.and a.continuedNeed.not

def timelyReportTo (original : OrgId) (a : Assessment) : Option OrgId :=
  if reportStatus a = .established then some original else none

theorem report_iff (a : Assessment) (original recipient : OrgId) :
    timelyReportTo original a = some recipient ↔
      a.personalDanger = .negated ∧ a.continuedNeed = .negated ∧ recipient = original := by
  obtain ⟨d, n⟩ := a
  cases d <;> cases n <;> simp [timelyReportTo, reportStatus, FactStatus.not, FactStatus.and, eq_comm]

/-- 第 306 条第 2 款、解释第 645 条。只表示本款下的申请主体和去向。 -/
inductive Applicant where
  | patient
  | closeRelative
  | other
  deriving DecidableEq, Repr

def applyTo (original : OrgId) : Applicant → Option OrgId
  | .patient | .closeRelative => some original
  | .other => none

theorem application_iff (original recipient : OrgId) (who : Applicant) :
    (applyTo original who = some recipient ↔
      (who = .patient ∨ who = .closeRelative) ∧ recipient = original) ∧
    (applyTo original who = none ↔ who = .other) := by
  cases who <;> simp [applyTo, eq_comm]

theorem application_independent (original : OrgId) (a : Assessment)
    (h : reportStatus a ≠ .established) :
    timelyReportTo original a = none ∧ applyTo original .patient = some original ∧
      applyTo original .closeRelative = some original := by
  simp [timelyReportTo, h, applyTo]

/-- 本案解除阶段最新文书。机构意见和个人申请均不能充当解除决定书。 -/
inductive ReleaseRecord where
  | awaitingReview
  | institutionOpinion
  | application (who : Applicant)
  | continuation (issuer : OrgId)
  | releaseReceived (issuer : OrgId)
  deriving DecidableEq, Repr

/-- 第 306 条结合解释第 647 条，在机构收到决定书当日判断解除执行义务。 -/
def releaseToday (original : OrgId) : ReleaseRecord → Bool
  | .releaseReceived issuer => decide (issuer = original)
  | _ => false

theorem release_iff (original : OrgId) (record : ReleaseRecord) :
    releaseToday original record = true ↔ record = .releaseReceived original := by
  cases record <;> simp [releaseToday]

theorem assessment_only_triggers_report (original : OrgId) (a : Assessment)
    (hd : a.personalDanger = .negated) (hn : a.continuedNeed = .negated) :
    timelyReportTo original a = some original ∧
    releaseToday original .institutionOpinion = false ∧
    ∀ other, other ≠ original → releaseToday original (.releaseReceived other) = false := by
  exact ⟨(report_iff ..).2 ⟨hd, hn, rfl⟩, rfl, fun _ h => by simp [releaseToday, h]⟩

end CnLaw.Semantics.CompulsoryMedical
