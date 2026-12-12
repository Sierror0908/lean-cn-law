import CnLaw.Kernel.Basic

/-!
# 劳动争议调解仲裁法第 30 条：通常程序首次送达与答辩

办案规则第 33、80 条。输入为各自起算事件后已核定的工作日数，0 包括当日。
只处理已受理、申请书副本送达与被申请人收件一致、适用完整十日答辩期的情形。
不推算送达效力、日历或第 58 条简易处理中的期间调整。
-/

namespace CnLaw.Semantics.LaborArbitrationReply

/-- 依次记录从受理到收件、从收件到提交、从仲裁委收件到送达的用时。
当前未完成的环节记截至观察时的用时。提交后尚在途时，末段尚未起算。 -/
inductive History where
  | awaitingService (sinceAcceptance : Nat)
  | unanswered (service sinceService : Nat)
  | inTransit (service filing : Nat)
  | awaitingForward (service filing sinceReceipt : Nat)
  | forwarded (service filing forwarding : Nat)

inductive Timing where
  | notStarted | pending | overdue | timely | late
  deriving DecidableEq, Repr

/-- 未提交本身不阻碍程序。既不判定其他程序障碍，也不提前剥夺剩余答辩期。 -/
inductive NonFiling where
  | beforeService | noBar | alreadyFiled
  deriving DecidableEq, Repr

structure Assessment where
  applicationCopy : Timing
  reply : Timing
  replyCopy : Timing
  nonFiling : NonFiling
  deriving DecidableEq, Repr

def waiting (limit days : Nat) : Timing :=
  if days ≤ limit then .pending else .overdue

def completed (limit days : Nat) : Timing :=
  if days ≤ limit then .timely else .late

def assess : History → Assessment
  | .awaitingService a => ⟨waiting 5 a, .notStarted, .notStarted, .beforeService⟩
  | .unanswered a b => ⟨completed 5 a, waiting 10 b, .notStarted, .noBar⟩
  | .inTransit a b => ⟨completed 5 a, completed 10 b, .notStarted, .alreadyFiled⟩
  | .awaitingForward a b c => ⟨completed 5 a, completed 10 b, waiting 5 c, .alreadyFiled⟩
  | .forwarded a b c => ⟨completed 5 a, completed 10 b, completed 5 c, .alreadyFiled⟩

theorem within_limit (limit d : Nat) (h : d ≤ limit) :
    waiting limit d = .pending ∧ completed limit d = .timely := by
  simp [waiting, completed, h]

theorem past_limit (limit d : Nat) (h : limit < d) :
    waiting limit d = .overdue ∧ completed limit d = .late := by
  simp [waiting, completed, Nat.not_le.mpr h]

theorem day_zero (limit : Nat) :
    waiting limit 0 = .pending ∧ completed limit 0 = .timely :=
  within_limit _ _ (Nat.zero_le _)

theorem before_service (d : Nat) :
    assess (.awaitingService d) = ⟨waiting 5 d, .notStarted, .notStarted, .beforeService⟩ := rfl

theorem service_boundary (b : Nat) :
    (assess (.awaitingService 5)).applicationCopy = .pending ∧
    (assess (.awaitingService 6)).applicationCopy = .overdue ∧
    (assess (.unanswered 5 b)).applicationCopy = .timely ∧
    (assess (.unanswered 6 b)).applicationCopy = .late := by
  simp [assess, waiting, completed]

theorem reply_boundary (a : Nat) :
    (assess (.unanswered a 10)).reply = .pending ∧
    (assess (.inTransit a 10)).reply = .timely ∧
    (assess (.inTransit a 11)).reply = .late := by
  simp [assess, waiting, completed]

theorem unanswered_effect (a b : Nat) :
    ((assess (.unanswered a b)).reply = .overdue ↔ 10 < b) ∧
    (assess (.unanswered a b)).nonFiling = .noBar ∧
    (assess (.unanswered a b)).replyCopy = .notStarted := by
  simp [assess, waiting]

theorem filing_without_receipt (a b : Nat) :
    assess (.inTransit a b) = ⟨completed 5 a, completed 10 b, .notStarted, .alreadyFiled⟩ := rfl

/-- 即使先前送达或提交迟延，收到答辩书仍触发独立的五个工作日期限。 -/
theorem receipt_starts_forwarding (a b c : Nat) :
    (assess (.awaitingForward a b c)).replyCopy = waiting 5 c ∧
    (assess (.forwarded a b c)).replyCopy = completed 5 c := by
  exact ⟨rfl, rfl⟩

theorem forwarding_active_iff (h : History) :
    (assess h).replyCopy ≠ .notStarted ↔
      (∃ a b c, h = .awaitingForward a b c) ∨ (∃ a b c, h = .forwarded a b c) := by
  cases h <;> simp [assess, waiting, completed] <;> split <;> simp

theorem forwarding_boundary (a b : Nat) :
    (assess (.awaitingForward a b 5)).replyCopy = .pending ∧
    (assess (.awaitingForward a b 6)).replyCopy = .overdue ∧
    (assess (.forwarded a b 5)).replyCopy = .timely ∧
    (assess (.forwarded a b 6)).replyCopy = .late := by
  simp [assess, waiting, completed]

theorem day_eleven_unanswered :
    assess (.unanswered 5 11) = ⟨.timely, .overdue, .notStarted, .noBar⟩ := by decide

end CnLaw.Semantics.LaborArbitrationReply
