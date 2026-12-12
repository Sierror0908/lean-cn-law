import CnLaw.Kernel.Basic

/-!
《劳动争议调解仲裁法》第 36 条两款（2008-05-01 施行）及《劳动人事争议仲裁办案规则》
第 39 条、第 59 条第 2 款（2017-07-01 施行）。限仍应举行的同一次庭审、同一请求。
送达、正当理由与仲裁庭同意均由外部认定。只检验各款的授权条件，不决定如何行使裁量。
-/

namespace CnLaw.Semantics.LaborArbitrationAttendance

/-- 后两种均以收到书面开庭通知为前提。简易处理时另查简便送达的两项凭据。 -/
inductive Notice where
  | noWrittenReceipt
  | ordinary
  | simplified (confirmed otherEvidence : Bool)
  deriving DecidableEq, Repr

inductive Attendance where
  | stayed
  | absentWithCause
  | refusedWithoutCause
  | leftWithConsent
  | leftWithoutConsent
  deriving DecidableEq, Repr

structure Party where
  notice : Notice
  attendance : Attendance
  deriving Repr

/-- 两项分别对应申请人、被申请人的行为。即使两项均成立，也不表示可同时作出两种处理。 -/
structure Permissions where
  mayDeemWithdrawn : Bool
  mayAwardByDefault : Bool
  deriving DecidableEq, Repr

private def triggers (p : Party) : Bool :=
  let notified := match p.notice with
    | .noWrittenReceipt => false
    | .ordinary => true
    | .simplified confirmed evidence => confirmed && evidence
  notified && match p.attendance with
    | .refusedWithoutCause | .leftWithoutConsent => true
    | _ => false

def permissions (applicant respondent : Party) : Permissions :=
  ⟨triggers applicant, triggers respondent⟩

/-- 第 36 条第 1 款。对方的通知和出庭情况不替代申请人的要件。 -/
theorem withdrawal_iff (a r : Party) :
    (permissions a r).mayDeemWithdrawn = true ↔
      (a.notice = .ordinary ∨ a.notice = .simplified true true) ∧
      (a.attendance = .refusedWithoutCause ∨ a.attendance = .leftWithoutConsent) := by
  obtain ⟨n, t⟩ := a
  cases n <;> cases t <;> simp [permissions, triggers]

/-- 第 36 条第 2 款。缺席裁决只检验被申请人一侧的要件。 -/
theorem default_iff (a r : Party) :
    (permissions a r).mayAwardByDefault = true ↔
      (r.notice = .ordinary ∨ r.notice = .simplified true true) ∧
      (r.attendance = .refusedWithoutCause ∨ r.attendance = .leftWithoutConsent) := by
  obtain ⟨n, t⟩ := r
  cases n <;> cases t <;> simp [permissions, triggers]

/-- 对任一身份，未收到书面通知或简便送达缺任一凭据，均不能据该方行为采取相应措施。 -/
theorem notice_bar (n : Notice) (t : Attendance) (other : Party)
    (h : n = .noWrittenReceipt ∨ ∃ c e, n = .simplified c e ∧ (c = false ∨ e = false)) :
    (permissions ⟨n, t⟩ other).mayDeemWithdrawn = false ∧
    (permissions other ⟨n, t⟩).mayAwardByDefault = false := by
  rcases h with rfl | ⟨c, e, rfl, h⟩
  · exact ⟨rfl, rfl⟩
  rcases h with rfl | rfl <;> simp [permissions, triggers]

theorem attendance_bar (n : Notice) (t : Attendance) (other : Party)
    (h : t = .stayed ∨ t = .absentWithCause ∨ t = .leftWithConsent) :
    (permissions ⟨n, t⟩ other).mayDeemWithdrawn = false ∧
    (permissions other ⟨n, t⟩).mayAwardByDefault = false := by
  rcases h with rfl | rfl | rfl <;> simp [permissions, triggers]

/-- 双方均收到通常方式送达的书面通知，只有一方无故拒不到庭或擅自退庭。 -/
theorem one_party_only (t : Attendance)
    (h : t = .refusedWithoutCause ∨ t = .leftWithoutConsent) :
    permissions ⟨.ordinary, t⟩ ⟨.ordinary, .stayed⟩ = ⟨true, false⟩ ∧
    permissions ⟨.ordinary, .stayed⟩ ⟨.ordinary, t⟩ = ⟨false, true⟩ := by
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

end CnLaw.Semantics.LaborArbitrationAttendance
