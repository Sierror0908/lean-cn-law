import CnLawNational.S.Economic.S064

/-!
《中华人民共和国个人信息保护法》第四十七条（2021-11-01 施行）。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f374e8245320413181742e6d1baf4366.html
输入限于本法适用、事实已查明的同一记录和处理目的。未触发不表示处理合法。
-/
namespace CnLaw.Semantics.PersonalInfoDeletion

open CnLawNational.S.Economic.S064 in
theorem source_locations :
    s_47.articleNo = 47 ∧ s_47.live "1" ∧ s_47.live "2" ∧
    [[1,1], [1,2], [1,3], [1,4], [1,5]].all s_47.hasPath = true := by
  decide

/-- 第一款各项已成立的事由。撤回限于该项处理所依赖的同意。 -/
inductive Ground where
  | purposeAchieved | purposeImpossible | noLongerNecessary
  | productOrServiceStopped | retentionExpired
  | consentWithdrawn
  | violatesLaw | violatesAdministrativeRegulation | breachesAgreement
  | otherUnderLawOrAdministrativeRegulation
  deriving DecidableEq, Repr

/-- 同一记录可有多项事由。daysLeft 只计法律、行政法规强制保存的剩余日数，
零表示没有未满的强制留存期，本身不能证明第一款第二项的保存期限曾存在。 -/
structure Facts where
  grounds : List Ground
  deleted : Bool
  daysLeft : Nat
  technicallyDifficult : Bool
  deriving Repr

inductive Route where
  | noGround | alreadyDeleted | restricted | deleteProactively
  deriving DecidableEq, Repr

def route (f : Facts) : Route :=
  if f.deleted then .alreadyDeleted
  else if f.grounds.isEmpty then .noGround
  else if f.daysLeft > 0 ∨ f.technicallyDifficult then .restricted
  else .deleteProactively

/-- 第一款的请求资格独立于第二款的履行限制。 -/
def mayRequest (f : Facts) : Bool := !f.grounds.isEmpty && !f.deleted

inductive Processing where
  | storage | necessarySecurity | marketing | other
  deriving DecidableEq, Repr

/-- 仅判断第二款的停止义务。返回 false 不提供积极授权。 -/
def mustStop (f : Facts) (p : Processing) : Bool :=
  route f == .restricted && p != .storage && p != .necessarySecurity

variable (f : Facts)

theorem alreadyDeleted_iff : route f = .alreadyDeleted ↔ f.deleted = true := by
  unfold route
  repeat' first | split | simp_all

theorem noGround_iff : route f = .noGround ↔ f.deleted = false ∧ f.grounds = [] := by
  unfold route
  repeat' first | split | simp_all

theorem request_iff :
    mayRequest f = true ↔ f.grounds ≠ [] ∧ f.deleted = false := by
  simp [mayRequest]

theorem restricted_iff : route f = .restricted ↔
    mayRequest f = true ∧ (0 < f.daysLeft ∨ f.technicallyDifficult = true) := by
  unfold route
  repeat' first | split | simp_all [mayRequest] | omega

theorem proactive_iff : route f = .deleteProactively ↔
    mayRequest f = true ∧ f.daysLeft = 0 ∧ f.technicallyDifficult = false := by
  unfold route
  repeat' first | split | simp_all [mayRequest] | omega
  grind

theorem stop_iff (p : Processing) : mustStop f p = true ↔
    f.grounds ≠ [] ∧ f.deleted = false ∧
    (0 < f.daysLeft ∨ f.technicallyDifficult = true) ∧
    p ≠ .storage ∧ p ≠ .necessarySecurity := by
  simp [mustStop, restricted_iff, request_iff, and_assoc]

/-- 在事由持续、尚未删除、没有新增留存要求时复算，技术条件按复算日重新认定。 -/
def reassess (elapsed : Nat) (difficult : Bool) : Facts :=
  { f with daysLeft := f.daysLeft - elapsed, technicallyDifficult := difficult }

theorem release_iff (elapsed : Nat) (difficult : Bool) :
    route (reassess f elapsed difficult) = .deleteProactively ↔
    mayRequest f = true ∧ f.daysLeft ≤ elapsed ∧ difficult = false := by
  simp [proactive_iff, reassess, mayRequest, Nat.sub_eq_zero_iff_le]

theorem restriction_persists (g : Ground) (hg : g ∈ f.grounds) (hd : f.deleted = false)
    (elapsed : Nat) (difficult : Bool) (h : elapsed < f.daysLeft ∨ difficult = true) :
    route (reassess f elapsed difficult) = .restricted ∧
    mustStop (reassess f elapsed difficult) .marketing = true := by
  have hn : f.grounds ≠ [] := by intro e; simp [e] at hg
  have hr : route (reassess f elapsed difficult) = .restricted := by
    rw [restricted_iff, request_iff]
    exact ⟨⟨hn, hd⟩, h.imp_left Nat.sub_pos_of_lt⟩
  exact ⟨hr, by simp [mustStop, hr]⟩

/-- 仅以同意为基础的营销。假定同一记录另有一日法定保存要求。 -/
def withdrawn : Facts := ⟨[.consentWithdrawn], false, 1, false⟩

theorem withdrawal_boundary :
    route withdrawn = .restricted ∧ mustStop withdrawn .marketing = true ∧
    route (reassess withdrawn 1 true) = .restricted ∧
    route (reassess withdrawn 1 false) = .deleteProactively ∧
    mayRequest (reassess withdrawn 1 false) = true ∧
    mayRequest { reassess withdrawn 1 false with deleted := true } = false := by
  decide

end CnLaw.Semantics.PersonalInfoDeletion
