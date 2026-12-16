import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 农民专业合作社成员退出、合同存续与内部结算
《中华人民共和国农民专业合作社法》（2018-07-01 施行）。
https://nyncw.sh.gov.cn/fl/20190621/0009-117708.html

第25–28、51条按同一普通合作社、成员与会计年度核对。第62条联合社另有规则。
申请、办理限制、除名程序、实际退社或除名与年度终了分别取证，不倒推出资格。
-/

namespace CnLaw.Semantics.Cooperative.MembershipExit
open CnLaw CnLaw.Organization

@[legal_source] def withdrawal : LawSource.SourceText :=
  ⟨⟨.registered "cn_03_021", "2018-07-01", 25, "1"⟩,
        "农民专业合作社成员要求退社的，应当在会计年度终了的三个月前向理事长或者理事会提出书面申请；其中，企业、事业单位或者社会组织成员退社，应当在会计年度终了的六个月前提出；章程另有规定的，从其规定。退社成员的成员资格自会计年度终了时终止。"⟩

/-- 以已校正的两个申请末日核查是否分别赶上三个月、六个月的提前期。
章程只在有适用的特别约定时替代相应要求，输入为替代后的整套申请条件是否满足。 -/
@[legal_model] structure Notice where
  specialCharter : FactStatus
  underCharter : FactStatus
  organizational : FactStatus
  threeMonths : FactStatus
  sixMonths : FactStatus
  written : FactStatus
  toChair : FactStatus
  toBoard : FactStatus

@[legal_model] def application : LegalModel (Notice → FactStatus) :=
  ⟨{ source := withdrawal
     methods := [.literal]
     conclusion := "无章程特别规定时核对书面、任一受理方及该类成员提前期。特别规定适用时改查包含未替代要件的完整方案。"
     scopeNote := "核对申请要求，不能推定资格已终止。适用何套规则未明则待核。"
     externalFacts := ["成员是否为企业、事业单位或社会组织，申请形式和对象，章程特别规定及其效力和覆盖范围。",
       "由会计年度终了倒推法定月数后的有效截止点和提交事实分别核定，不以固定天数代替月。"] },
   fun f =>
    match f.specialCharter with
    | .established => f.underCharter
    | .undetermined => .undetermined
    | .negated =>
      f.written.and ((f.toChair.or f.toBoard).and
        (match f.organizational with
         | .established => f.sixMonths
         | .negated => f.threeMonths
         | .undetermined => if f.threeMonths = f.sixMonths then f.threeMonths else .undetermined))⟩

theorem different_notice (chair board : FactStatus)
    (h : chair = .established ∨ board = .established) :
    let n : Notice := ⟨.negated, .undetermined, .negated, .established, .negated,
      .established, chair, board⟩
    application.expected n = .established ∧
      application.expected {n with organizational := .established} = .negated ∧
      application.expected {n with organizational := .undetermined} = .undetermined := by
  cases chair <;> cases board <;> first | decide | simp at h

theorem special_controls (n : Notice) :
    application.expected {n with specialCharter := .established} = n.underCharter := by rfl

theorem missed_both (n : Notice) :
    application.expected {n with specialCharter := .negated, threeMonths := .negated, sixMonths := .negated} = .negated := by
  cases n with
  | mk s c o t m w x y =>
    cases w <;> cases o <;> cases x <;> cases y <;> rfl

@[legal_model] def processable : LegalModel (Notice → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_021", "2018-07-01", 51, "1"⟩,
        "农民专业合作社因本法第四十八条第一款的原因解散，或者人民法院受理破产申请时，不能办理成员退社手续。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨withdrawal, .relatedProvision, "区分申请本身与办理时的禁止事由。"⟩]
     conclusion := "申请满足要求且两项禁办事由均被排除，才通过这两条的办理筛查。"
     scopeNote := "第48条第1款涵盖因合并或分立需要解散。仅提出破产申请不能证明法院受理。"
     externalFacts := ["办理时是否因第48条第1款所列事由解散、法院是否受理破产申请。"] },
   fun n dissolved accepted => (application.expected n).and (dissolved.or accepted).not⟩

theorem processing_iff (n : Notice) (d a : FactStatus) :
    processable.expected n d a = .established ↔
      application.expected n = .established ∧ d = .negated ∧ a = .negated := by
  change (application.expected n).and (d.or a).not = _ ↔ _
  cases application.expected n <;> cases d <;> cases a <;> decide

theorem acceptance_blocks (n : Notice) (d : FactStatus) :
    processable.expected n d .established = .negated := by
  change (application.expected n).and (d.or .established).not = _
  cases application.expected n <;> cases d <;> rfl

theorem unresolved_petition (n : Notice) (h : application.expected n = .established) :
    processable.expected n .negated .undetermined = .undetermined := by
  change (application.expected n).and _ = _
  rw [h]
  rfl

@[legal_source] def expulsionGround : LawSource.SourceText :=
  ⟨⟨.registered "cn_03_021", "2018-07-01", 26, "1"⟩,
        "农民专业合作社成员不遵守农民专业合作社的章程、成员大会或者成员代表大会的决议，或者严重危害其他成员及农民专业合作社利益的，可以予以除名。"⟩

/-- 各不遵守情形、法定的严重危害事实、两种表决与陈述机会分别核对。 -/
@[legal_model] structure Removal where
  charterBreach : FactStatus
  memberResolutionBreach : FactStatus
  delegateResolutionBreach : FactStatus
  seriousHarm : FactStatus
  membersApproved : FactStatus
  delegatesApproved : FactStatus
  chanceToSpeak : FactStatus

@[legal_model] def removalReview : LegalModel (Removal → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_021", "2018-07-01", 26, "2"⟩,
        "成员的除名，应当经成员大会或者成员代表大会表决通过。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨expulsionGround, .relatedProvision, "事由择一，除名保留选择。"⟩,
       ⟨⟨⟨.registered "cn_03_021", "2018-07-01", 26, "3"⟩,
        "在实施前款规定时，应当为该成员提供陈述意见的机会。"⟩, .relatedProvision, "表决时须提供陈述机会。"⟩]
     conclusion := "至少一个事由、任一有权大会通过和提供陈述机会共同构成此处的审核条件。"
     scopeNote := "不要求成员实际发言，不把可以除名改为应当除名，不判程序瑕疵的民事效力。"
     externalFacts := ["不遵守章程或决议、严重危害其他成员及合作社利益的事实，表决权限及结果、陈述机会。"] },
   fun r =>
    ((r.charterBreach.or r.memberResolutionBreach).or
      (r.delegateResolutionBreach.or r.seriousHarm)).and
        ((r.membersApproved.or r.delegatesApproved).and r.chanceToSpeak)⟩

theorem hearing_necessary (r : Removal) (h : removalReview.expected r = .established) :
    r.chanceToSpeak = .established := by
  simp only [removalReview, FactStatus.and_eq_established_iff] at h
  exact h.2.2

theorem vote_alone (m d : FactStatus) :
    removalReview.expected ⟨.negated, .negated, .negated, .negated, m, d, .established⟩ =
      .negated := by rfl

theorem delegates_can_approve (speech : FactStatus) :
    removalReview.expected ⟨.negated, .negated, .established, .negated, .negated,
      .established, speech⟩ = speech := by cases speech <;> rfl

@[legal_model] def yearEnd : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_021", "2018-07-01", 26, "4"⟩,
        "被除名成员的成员资格自会计年度终了时终止。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨withdrawal, .relatedProvision, "退社与除名采用同一年度终了节点。"⟩]
     conclusion := "既已确定退社或除名时，以对应会计年度终了作为该路径的资格终止节点。"
     scopeNote := "仅判定这两种退出事由的时间效果，不从申请、表决或程序审查直接推出退出。"
     externalFacts := ["已确定发生的退社、除名，相关会计年度是否已终了。"] },
   fun resigned removed ended => (resigned.or removed).and ended⟩

theorem before_close (r x : FactStatus) :
    yearEnd.expected r x .negated = .negated := by cases r <;> cases x <;> rfl

theorem either_at_close (r x : FactStatus) :
    yearEnd.expected r x .established = .established ↔
      r = .established ∨ x = .established := by cases r <;> cases x <;> decide

@[legal_model] def continued : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_021", "2018-07-01", 27, "1"⟩,
        "成员在其资格终止前与农民专业合作社已订立的合同，应当继续履行；章程另有规定或者与本社另有约定的除外。"⟩
     methods := [.literal]
     conclusion := "资格终止前与本社已订立的合同原则上继续履行，两项例外中任一适用即排除此默认结论。"
     scopeNote := "限已确认资格终止的成员。排除默认规则不等于合同消灭。"
     externalFacts := ["该合同的相对人和订立时点、适用的章程另规或成员与本社的另约。"] },
   fun prior charter bargain => prior.and (charter.or bargain).not⟩

theorem continuation_iff (p c b : FactStatus) :
    continued.expected p c b = .established ↔
      p = .established ∧ c = .negated ∧ b = .negated := by
  cases p <;> cases c <;> cases b <;> decide

theorem agreement_overrides (c : FactStatus) :
    continued.expected .established c .established = .negated ∧
    continued.expected .established .negated .undetermined = .undetermined := by
  cases c <;> decide

/-- 每次只核对一个成员、同一账户及一项候选盈余、亏损、债务。
账户记载分别对应出资额与公积金份额，后三项分别包含归属和时间条件。 -/
@[legal_model] structure Settlement where
  contribution : FactStatus
  reserve : FactStatus
  surplus : FactStatus
  loss : FactStatus
  debt : FactStatus

@[legal_model] def allocation : LegalModel (FactStatus → Settlement → Settlement) :=
  ⟨{ source := ⟨⟨.registered "cn_03_021", "2018-07-01", 28, "1"⟩,
        "成员资格终止的，农民专业合作社应当按照章程规定的方式和期限，退还记载在该成员账户内的出资额和公积金份额；对成员资格终止前的可分配盈余，依照本法第四十四条的规定向其返还。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_03_021", "2018-07-01", 28, "2"⟩,
        "资格终止的成员应当按照章程规定分摊资格终止前本社的亏损及债务。"⟩, .relatedProvision, "亏损及债务按章程在内部负担，亦有时间限制。"⟩]
     conclusion := "资格终止后，依章程方式和期限退还账户内两项，终止前可分配盈余适用第44条，另核终止前亏损及债务。"
     scopeNote := "输出各项义务范围，未判到期、履行、抵销或对外责任。"
     externalFacts := ["资格终止、账户记载、终止前可分配盈余、终止前本社亏损及债务各自查明。"] },
   fun ended f =>
    ⟨ended.and f.contribution, ended.and f.reserve, ended.and f.surplus,
      ended.and f.loss, ended.and f.debt⟩⟩

theorem account_entries (ended : FactStatus) (f : Settlement) :
    let r := allocation.expected ended f
    r.contribution = .established ∧ r.reserve = .established ↔
      ended = .established ∧ f.contribution = .established ∧ f.reserve = .established := by
  simp only [allocation, FactStatus.and_eq_established_iff]
  grind

theorem allocation_at_close (x : FactStatus) (f : Settlement) :
    allocation.expected (yearEnd.expected x .established .established) f = f := by
  have h : ∀ y : FactStatus, FactStatus.established.and y = y := by
    intro y
    cases y <;> rfl
  have hEnd : yearEnd.expected x .established .established = .established := by
    cases x <;> rfl
  rw [hEnd]
  cases f
  simp only [allocation, h]

theorem independent_balances (c r : FactStatus) :
    let a := allocation.expected .established ⟨c, r, .established, .undetermined, .negated⟩
    a.surplus = .established ∧ a.loss = .undetermined ∧ a.debt = .negated := by
  exact ⟨rfl, rfl, rfl⟩

theorem debt_scope (ended : FactStatus) (f : Settlement) :
    (allocation.expected ended f).debt = .established ↔
      ended = .established ∧ f.debt = .established :=
  FactStatus.and_eq_established_iff _ _

end CnLaw.Semantics.Cooperative.MembershipExit
