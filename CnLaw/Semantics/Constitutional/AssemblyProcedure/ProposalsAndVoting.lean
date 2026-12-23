import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国全国人民代表大会议事规则》会议主持与表决门槛、议案提出与撤回、选举通过门槛、罢免案与质询案、调查委员会提议

本文件核对 1989-04-04 通过、2021-03-11 修正并自 2021-03-12 施行的《中华人民共和国全国人民代表大会议事规则》（`cn_02_014`）中尚无既有专题覆盖的条文：第9条第2款主席团决定的过半数通过门槛、第12条第2款以代表团名义提出的议案、质询案、罢免案的过半数通过门槛、第23条第1款法定机关提出议案、第23条第2款一个代表团或者三十名以上代表联名提出议案、第29条议案在交付表决前经主席团同意撤回后审议终止、第40条第1款选举或者决定任命得票数超过全体代表半数始得当选或者通过、第44条第1款罢免案提出主体、第44条第2款罢免案应当写明罢免理由并提供有关材料、第48条质询案的提出条件、第49条质询案的内容要求、第52条第1款调查委员会提议主体。第4条会议法定人数与第59条表决议案门槛已由本仓既有专题（`CnLaw/Semantics/Constitutional/PublicOffice/Assembly.lean` 的 `Plenary`）覆盖，本文件不重复建模；第1条至第8条、第10条至第11条、第13条至第22条、第24条至第28条、第30条至第39条、第41条至第43条、第45条至第47条、第50条至第51条、第53条至第58条、第60条至第66条不在本专题范围。

每个模型只覆盖条文的一个义务、禁止或者状态结构，三态取值采用强 Kleene 逻辑，票数门槛与多数边界由定理锁定。
-/

open CnLaw CnLaw.Organization

namespace CnLaw.Semantics.Constitutional.AssemblyProcedure.ProposalsAndVoting

/-- 第9条第2款：主席团的决定，由主席团全体成员的过半数通过 -/
@[legal_model] def art9PresidiumDecision :
    LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_014", "2021-03-12"⟩ 9 "2"
       "主席团的决定，由主席团全体成员的过半数通过。"
     methods := [.literal]
     conclusion := "赞成的主席团成员数（`supportVotes`）和主席团全体成员数（`totalPresidiumMembers`）均已提供、`supportVotes` 不超过全体成员数且全体成员数小于赞成数两倍（即赞成数超过全体成员半数）的，主席团的决定通过（输出成立）；均已提供、赞成数未超过全体成员半数的，未通过（输出否定）；任一数值未提供（`none`）或者赞成数大于全体成员数（输入不一致）的，未定。"
     scopeNote := "只核第9条第2款主席团的决定由主席团全体成员过半数通过的票数门槛：以全体成员数为分母，赞成数严格超过半数（`totalPresidiumMembers < 2 * supportVotes`）为通过。主席团主持全国人民代表大会会议（第9条第1款）不在本模型范围；主席团成员名单、赞成票统计是否准确、弃权或者未按键的处理由适用者核实后作为外部事实提供；赞成数大于全体成员数按输入不一致处理为未定。一般表决门槛的内核 `CnLaw.Kernel.VotingThreshold` 不用于代替本条特定计算，本模型只按第9条第2款文本对照。"
     externalFacts := [
       "主席团决定时赞成的主席团成员数；未核定的填 none",
       "主席团全体成员数；未核定的填 none"
     ] },
   fun supportVotes totalPresidiumMembers =>
     match supportVotes, totalPresidiumMembers with
     | some y, some t => if t < y then .undetermined
         else FactStatus.ofBool (t < 2 * y)
     | _, _ => .undetermined⟩

-- `supportVotes`：赞成的主席团成员数
-- `totalPresidiumMembers`：主席团全体成员数

theorem art9_spec_both (y t : Nat) :
    art9PresidiumDecision.expected (some y) (some t) =
      if t < y then .undetermined else FactStatus.ofBool (t < 2 * y) := by
  rfl

theorem art9_spec_support_only (y : Nat) :
    art9PresidiumDecision.expected (some y) none = .undetermined := by
  rfl

theorem art9_spec_total_only (t : Nat) :
    art9PresidiumDecision.expected none (some t) = .undetermined := by
  rfl

theorem art9_spec_none :
    art9PresidiumDecision.expected none none = .undetermined := by
  rfl

theorem art9_boundaries :
    art9PresidiumDecision.expected (some 3) (some 5) = .established ∧
      art9PresidiumDecision.expected (some 2) (some 5) = .negated ∧
      art9PresidiumDecision.expected (some 3) (some 4) = .established ∧
      art9PresidiumDecision.expected (some 2) (some 4) = .negated ∧
      art9PresidiumDecision.expected (some 0) (some 0) = .negated := by
  decide

theorem art9_unknown_boundaries :
    art9PresidiumDecision.expected (some 2) none = .undetermined ∧
      art9PresidiumDecision.expected none (some 5) = .undetermined ∧
      art9PresidiumDecision.expected none none = .undetermined ∧
      art9PresidiumDecision.expected (some 6) (some 5) = .undetermined := by
  decide

theorem art9_over (y t : Nat) (hle : y ≤ t) (h : t < 2 * y) :
    art9PresidiumDecision.expected (some y) (some t) = .established := by
  rw [art9_spec_both, ite_eq_right (Nat.not_lt.mpr hle), decide_eq_true h]
  rfl

theorem art9_not_over (y t : Nat) (hle : y ≤ t) (h : ¬ t < 2 * y) :
    art9PresidiumDecision.expected (some y) (some t) = .negated := by
  rw [art9_spec_both, ite_eq_right (Nat.not_lt.mpr hle), decide_eq_false h]
  rfl

theorem art9_inconsistent (y t : Nat) (h : t < y) :
    art9PresidiumDecision.expected (some y) (some t) = .undetermined := by
  rw [art9_spec_both, ite_eq_left h]

/-- 第12条第2款：以代表团名义提出的议案、质询案、罢免案，由代表团全体代表的过半数通过 -/
@[legal_model] def art12DelegationMajority :
    LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_014", "2021-03-12"⟩ 12 "2"
       "以代表团名义提出的议案、质询案、罢免案，由代表团全体代表的过半数通过。"
     methods := [.literal]
     conclusion := "赞成票数（`supportVotes`）和代表团全体代表数（`totalDelegationRepresentatives`）均已提供、赞成票数不超过全体代表数且代表团全体代表数小于赞成票数两倍（即赞成票数超过代表团全体代表半数）的，以代表团名义提出的议案、质询案、罢免案通过（输出成立）；均已提供、赞成票数未超过全体代表半数的，未通过（输出否定）；任一数值未提供（`none`）或者赞成票数大于全体代表数（输入不一致）的，未定。"
     scopeNote := "只核第12条第2款以代表团名义提出的议案、质询案、罢免案由代表团全体代表过半数通过的票数门槛。本模型不判断某项议案、质询案、罢免案是否以代表团名义提出，该前提由适用者核实；代表团全体代表名单、赞成票统计是否准确由适用者核实；第12条第1款代表团审议议案和有关报告的组织形式不在本模型范围；第23条议案提出主体、第44条罢免案提出主体、第48条质询案提出条件分别另设模型；第59条大会全体会议表决议案门槛已有既有专题（`CnLaw/Semantics/Constitutional/PublicOffice/Assembly.lean` 的 `Plenary`），本模型不重复。"
     externalFacts := [
       "代表团表决时赞成的代表数；未核定的填 none",
       "代表团全体代表数；未核定的填 none"
     ] },
   fun supportVotes totalDelegationRepresentatives =>
     match supportVotes, totalDelegationRepresentatives with
     | some y, some t => if t < y then .undetermined
         else FactStatus.ofBool (t < 2 * y)
     | _, _ => .undetermined⟩

-- `supportVotes`：赞成票数
-- `totalDelegationRepresentatives`：代表团全体代表数

theorem art12_spec_both (y t : Nat) :
    art12DelegationMajority.expected (some y) (some t) =
      if t < y then .undetermined else FactStatus.ofBool (t < 2 * y) := by
  rfl

theorem art12_spec_support_only (y : Nat) :
    art12DelegationMajority.expected (some y) none = .undetermined := by
  rfl

theorem art12_spec_total_only (t : Nat) :
    art12DelegationMajority.expected none (some t) = .undetermined := by
  rfl

theorem art12_spec_none :
    art12DelegationMajority.expected none none = .undetermined := by
  rfl

theorem art12_boundaries :
    art12DelegationMajority.expected (some 3) (some 5) = .established ∧
      art12DelegationMajority.expected (some 2) (some 5) = .negated ∧
      art12DelegationMajority.expected (some 3) (some 4) = .established ∧
      art12DelegationMajority.expected (some 2) (some 4) = .negated ∧
      art12DelegationMajority.expected (some 0) (some 0) = .negated := by
  decide

theorem art12_unknown_boundaries :
    art12DelegationMajority.expected (some 2) none = .undetermined ∧
      art12DelegationMajority.expected none (some 5) = .undetermined ∧
      art12DelegationMajority.expected none none = .undetermined ∧
      art12DelegationMajority.expected (some 6) (some 5) = .undetermined := by
  decide

theorem art12_over (y t : Nat) (hle : y ≤ t) (h : t < 2 * y) :
    art12DelegationMajority.expected (some y) (some t) = .established := by
  rw [art12_spec_both, ite_eq_right (Nat.not_lt.mpr hle), decide_eq_true h]
  rfl

theorem art12_not_over (y t : Nat) (hle : y ≤ t) (h : ¬ t < 2 * y) :
    art12DelegationMajority.expected (some y) (some t) = .negated := by
  rw [art12_spec_both, ite_eq_right (Nat.not_lt.mpr hle), decide_eq_false h]
  rfl

theorem art12_inconsistent (y t : Nat) (h : t < y) :
    art12DelegationMajority.expected (some y) (some t) = .undetermined := by
  rw [art12_spec_both, ite_eq_left h]

/-- 第23条第1款：法定机关向全国人民代表大会提出属于职权范围内的议案 -/
@[legal_model] def art23OrganProposal :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_014", "2021-03-12"⟩ 23 "1"
       "主席团，全国人民代表大会常务委员会，全国人民代表大会各专门委员会，国务院，中央军事委员会，国家监察委员会，最高人民法院，最高人民检察院，可以向全国人民代表大会提出属于全国人民代表大会职权范围内的议案，由主席团决定列入会议议程。"
     methods := [.literal]
     conclusion := "提案主体属于第23条第1款列举的法定机关之一（`statutoryOrganProposer`）且议案属于全国人民代表大会职权范围（`withinNPCAuthority`）的，该法定机关可以向全国人民代表大会提出议案的状态（输出）成立；任一要件否定的，状态否定；要件未定的，状态未定。"
     scopeNote := "只核第23条第1款法定机关提出议案的主体资格与职权范围两项要件。提案主体是否属于主席团、全国人民代表大会常务委员会、全国人民代表大会各专门委员会、国务院、中央军事委员会、国家监察委员会、最高人民法院、最高人民检察院之一，以及议案是否属于全国人民代表大会职权范围，由适用者核实后作为外部事实提供；'由主席团决定列入会议议程'的议程决定不在本模型范围。第23条第2款一个代表团或者三十名以上代表联名提出议案另设 `art23DelegationProposal` 模型；第23条第3款会议举行前提出不影响提出权，提出时间不在本模型范围。"
     externalFacts := [
       "提案主体属于第23条第1款列举的法定机关之一的事实",
       "议案属于全国人民代表大会职权范围的事实"
     ] },
   fun statutoryOrganProposer withinNPCAuthority =>
     statutoryOrganProposer.and withinNPCAuthority⟩

-- `statutoryOrganProposer`：提案主体属于第23条第1款列举的法定机关之一
-- `withinNPCAuthority`：议案属于全国人民代表大会职权范围

theorem art23_organ_iff (a b : FactStatus) :
    art23OrganProposal.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem art23_organ_negated_iff (a b : FactStatus) :
    art23OrganProposal.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem art23_organ_undetermined_iff (a b : FactStatus) :
    art23OrganProposal.expected a b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art23_organ_boundaries :
    art23OrganProposal.expected .established .established = .established ∧
      art23OrganProposal.expected .established .negated = .negated ∧
      art23OrganProposal.expected .negated .established = .negated ∧
      art23OrganProposal.expected .established .undetermined = .undetermined ∧
      art23OrganProposal.expected .undetermined .undetermined = .undetermined := by
  decide

theorem art23_organ_unknown_boundaries :
    art23OrganProposal.expected .undetermined .established = .undetermined ∧
      art23OrganProposal.expected .undetermined .negated = .negated ∧
      art23OrganProposal.expected .established .undetermined = .undetermined ∧
      art23OrganProposal.expected .negated .undetermined = .negated := by
  decide

/-- 第23条第2款：一个代表团或者三十名以上代表联名提出属于职权范围内的议案 -/
@[legal_model] def art23DelegationProposal :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_014", "2021-03-12"⟩ 23 "2"
       "一个代表团或者三十名以上的代表联名，可以向全国人民代表大会提出属于全国人民代表大会职权范围内的议案，由主席团决定是否列入会议议程，或者先交有关的专门委员会审议、提出是否列入会议议程的意见，再决定是否列入会议议程，并将主席团通过的关于议案处理意见的报告印发会议。专门委员会审议的时候，可以邀请提案人列席会议、发表意见。"
     methods := [.literal]
     conclusion := "提案主体为一个代表团或者三十名以上代表联名（`delegationOrJointDeputiesProposer`）且议案属于全国人民代表大会职权范围（`withinNPCAuthority`）的，该代表团或者代表联名可以向全国人民代表大会提出议案的状态（输出）成立；任一要件否定的，状态否定；要件未定的，状态未定。"
     scopeNote := "只核第23条第2款一个代表团或者三十名以上代表联名提出属于全国人民代表大会职权范围内议案的提出权。是否为'一个代表团或者三十名以上的代表联名'（含代表联名人数计算）以及议案是否属于全国人民代表大会职权范围，由适用者核实后作为外部事实提供；'由主席团决定是否列入会议议程，或者先交有关的专门委员会审议、提出是否列入会议议程的意见，再决定是否列入会议议程，并将主席团通过的关于议案处理意见的报告印发会议'以及专门委员会审议时邀请提案人列席会议、发表意见的程序，不在本模型范围。第23条第1款法定机关提出议案另设 `art23OrganProposal` 模型；第23条第3款会议举行前提出不影响提出权，提出时间不在本模型范围。"
     externalFacts := [
       "由一个代表团或者三十名以上代表联名提出议案的事实",
       "议案属于全国人民代表大会职权范围的事实"
     ] },
   fun delegationOrJointDeputiesProposer withinNPCAuthority =>
     delegationOrJointDeputiesProposer.and withinNPCAuthority⟩

-- `delegationOrJointDeputiesProposer`：由一个代表团或者三十名以上代表联名提出
-- `withinNPCAuthority`：议案属于全国人民代表大会职权范围

theorem art23_delegation_iff (a b : FactStatus) :
    art23DelegationProposal.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem art23_delegation_negated_iff (a b : FactStatus) :
    art23DelegationProposal.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem art23_delegation_undetermined_iff (a b : FactStatus) :
    art23DelegationProposal.expected a b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art23_delegation_boundaries :
    art23DelegationProposal.expected .established .established = .established ∧
      art23DelegationProposal.expected .established .negated = .negated ∧
      art23DelegationProposal.expected .negated .established = .negated ∧
      art23DelegationProposal.expected .established .undetermined = .undetermined ∧
      art23DelegationProposal.expected .undetermined .undetermined = .undetermined := by
  decide

theorem art23_delegation_unknown_boundaries :
    art23DelegationProposal.expected .undetermined .established = .undetermined ∧
      art23DelegationProposal.expected .undetermined .negated = .negated ∧
      art23DelegationProposal.expected .established .undetermined = .undetermined ∧
      art23DelegationProposal.expected .negated .undetermined = .negated := by
  decide

/-- 第29条：列入会议议程的议案在交付表决前经主席团同意撤回后审议即行终止 -/
@[legal_model] def art29Withdrawal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_014", "2021-03-12"⟩ 29 "1"
       "列入会议议程的议案，在交付表决前，提案人要求撤回的，经主席团同意，会议对该议案的审议即行终止。"
     methods := [.literal]
     conclusion := "会议对该议案的审议即行终止的状态：在交付表决前（`beforeVote`）、提案人要求撤回（`proposerRequestsWithdrawal`）且经主席团同意（`presidiumConsents`）三项均成立的，状态成立；任一项否定的，状态否定；其余按强 Kleene 格为未定。"
     scopeNote := "只核第29条列入会议议程的议案在交付表决前提案人要求撤回并经主席团同意时，会议对该议案审议即行终止的结构。议案是否已经列入会议议程、是否在交付表决前、提出撤回的是否为提案人以及主席团是否同意，由适用者核实后作为外部事实提供；撤回后重新提出、已交付表决后要求撤回、撤回动议未获主席团同意的处理不在本模型范围。"
     externalFacts := [
       "该议案在交付表决前的事实",
       "提案人要求撤回该议案的事实",
       "主席团同意撤回的事实"
     ] },
   fun beforeVote proposerRequestsWithdrawal presidiumConsents =>
     (beforeVote.and proposerRequestsWithdrawal).and presidiumConsents⟩

-- `beforeVote`：在交付表决前
-- `proposerRequestsWithdrawal`：提案人要求撤回
-- `presidiumConsents`：经主席团同意

theorem art29_iff (a b c : FactStatus) :
    art29Withdrawal.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem art29_negated_iff (a b c : FactStatus) :
    art29Withdrawal.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem art29_undetermined_iff (a b c : FactStatus) :
    art29Withdrawal.expected a b c = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art29_boundaries :
    art29Withdrawal.expected .established .established .established = .established ∧
      art29Withdrawal.expected .established .established .negated = .negated ∧
      art29Withdrawal.expected .negated .established .established = .negated ∧
      art29Withdrawal.expected .established .established .undetermined = .undetermined ∧
      art29Withdrawal.expected .established .undetermined .established = .undetermined ∧
      art29Withdrawal.expected .undetermined .negated .established = .negated := by
  decide

theorem art29_unknown_boundaries :
    art29Withdrawal.expected .undetermined .established .established = .undetermined ∧
      art29Withdrawal.expected .established .undetermined .established = .undetermined ∧
      art29Withdrawal.expected .established .established .undetermined = .undetermined ∧
      art29Withdrawal.expected .negated .undetermined .undetermined = .negated ∧
      art29Withdrawal.expected .undetermined .undetermined .undetermined = .undetermined := by
  decide

/-- 第40条第1款：选举或者决定任命得票数超过全体代表半数始得当选或者通过 -/
@[legal_model] def art40ElectionMajority :
    LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_014", "2021-03-12"⟩ 40 "1"
       "全国人民代表大会会议选举或者决定任命，采用无记名投票方式。得票数超过全体代表的半数的，始得当选或者通过。"
     methods := [.literal]
     conclusion := "候选人的得票数（`votesForCandidate`）和全体代表数（`totalDeputies`）均已提供、得票数不超过全体代表数且全体代表数小于得票数两倍（即得票数超过全体代表半数）的，始得当选或者通过（输出成立）；均已提供、得票数未超过全体代表半数的，不得当选或者通过（输出否定）；任一数值未提供（`none`）或者得票数大于全体代表数（输入不一致）的，未定。"
     scopeNote := "只核第40条第1款选举或者决定任命得票数超过全体代表半数始得当选或者通过的票数门槛，以全体代表数为分母，得票数严格超过半数（`totalDeputies < 2 * votesForCandidate`）为通过。采用无记名投票方式、秘密写票处、当场宣布选举或者表决结果、公布候选人得票数等程序性要求（第40条第1句、第2款、第3款）不在本模型范围；第41条选举和决定任命的具体办法、第59条表决议案门槛（已有既有专题）不作为本模型内容；适用对象是否属于'选举或者决定任命'由适用者核实。弃权票、无效票的统计是否计入分母由适用者依适用规则核实后作为外部事实提供；得票数大于全体代表数按输入不一致处理为未定。"
     externalFacts := [
       "候选人得票数；未核定的填 none",
       "全体代表数；未核定的填 none"
     ] },
   fun votesForCandidate totalDeputies =>
     match votesForCandidate, totalDeputies with
     | some y, some t => if t < y then .undetermined
         else FactStatus.ofBool (t < 2 * y)
     | _, _ => .undetermined⟩

-- `votesForCandidate`：候选人得票数
-- `totalDeputies`：全体代表数

theorem art40_spec_both (y t : Nat) :
    art40ElectionMajority.expected (some y) (some t) =
      if t < y then .undetermined else FactStatus.ofBool (t < 2 * y) := by
  rfl

theorem art40_spec_votes_only (y : Nat) :
    art40ElectionMajority.expected (some y) none = .undetermined := by
  rfl

theorem art40_spec_total_only (t : Nat) :
    art40ElectionMajority.expected none (some t) = .undetermined := by
  rfl

theorem art40_spec_none :
    art40ElectionMajority.expected none none = .undetermined := by
  rfl

theorem art40_boundaries :
    art40ElectionMajority.expected (some 3) (some 5) = .established ∧
      art40ElectionMajority.expected (some 2) (some 5) = .negated ∧
      art40ElectionMajority.expected (some 3) (some 4) = .established ∧
      art40ElectionMajority.expected (some 2) (some 4) = .negated ∧
      art40ElectionMajority.expected (some 0) (some 0) = .negated := by
  decide

theorem art40_unknown_boundaries :
    art40ElectionMajority.expected (some 2) none = .undetermined ∧
      art40ElectionMajority.expected none (some 5) = .undetermined ∧
      art40ElectionMajority.expected none none = .undetermined ∧
      art40ElectionMajority.expected (some 6) (some 5) = .undetermined := by
  decide

theorem art40_over (y t : Nat) (hle : y ≤ t) (h : t < 2 * y) :
    art40ElectionMajority.expected (some y) (some t) = .established := by
  rw [art40_spec_both, ite_eq_right (Nat.not_lt.mpr hle), decide_eq_true h]
  rfl

theorem art40_not_over (y t : Nat) (hle : y ≤ t) (h : ¬ t < 2 * y) :
    art40ElectionMajority.expected (some y) (some t) = .negated := by
  rw [art40_spec_both, ite_eq_right (Nat.not_lt.mpr hle), decide_eq_false h]
  rfl

theorem art40_inconsistent (y t : Nat) (h : t < y) :
    art40ElectionMajority.expected (some y) (some t) = .undetermined := by
  rw [art40_spec_both, ite_eq_left h]

/-- 第44条第1款：主席团、三个以上的代表团或者十分之一以上的代表可以提出罢免案 -/
@[legal_model] def art44RecallProposers :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_014", "2021-03-12"⟩ 44 "1"
       "主席团、三个以上的代表团或者十分之一以上的代表，可以提出对全国人民代表大会常务委员会的组成人员，中华人民共和国主席、副主席，国务院的组成人员，中央军事委员会的组成人员，国家监察委员会主任，最高人民法院院长和最高人民检察院检察长的罢免案，由主席团交各代表团审议后，提请大会全体会议表决；或者依照本规则第六章的规定，由主席团提议，经大会全体会议决定，组织调查委员会，由全国人民代表大会下次会议根据调查委员会的报告审议决定。"
     methods := [.literal]
     conclusion := "提出罢免案的主体资格状态：主席团（`presidiumProposes`）、三个以上的代表团（`threeOrMoreDelegationsPropose`）或者十分之一以上的代表（`oneTenthOrMoreDeputiesPropose`）中任一方成立的，可以提出罢免案的状态（输出）成立；三方均明确否定的，状态否定；均未成立而有未定时，按强 Kleene 格为未定。"
     scopeNote := "只核第44条第1款有权提出罢免案的主体（主席团、三个以上的代表团或者十分之一以上的代表）。该款可提出罢免案的对象范围（全国人民代表大会常务委员会组成人员，中华人民共和国主席、副主席，国务院组成人员，中央军事委员会组成人员，国家监察委员会主任，最高人民法院院长、最高人民检察院检察长）以及'三个以上的代表团''十分之一以上的代表'的数量计算，由适用者核实后作为外部事实提供；'由主席团交各代表团审议后，提请大会全体会议表决；或者依照本规则第六章的规定，由主席团提议，经大会全体会议决定，组织调查委员会，由全国人民代表大会下次会议根据调查委员会的报告审议决定'的程序不在本模型范围。第44条第2款罢免案的形式要求另设 `art44RecallMotionForm` 模型；第44条第3款被提出罢免人员的申辩权利不在本模型范围。"
     externalFacts := [
       "主席团提出罢免案的事实",
       "三个以上的代表团提出罢免案的事实",
       "十分之一以上的代表提出罢免案的事实"
     ] },
   fun presidiumProposes threeOrMoreDelegationsPropose oneTenthOrMoreDeputiesPropose =>
     presidiumProposes.or (threeOrMoreDelegationsPropose.or oneTenthOrMoreDeputiesPropose)⟩

-- `presidiumProposes`：主席团提出罢免案
-- `threeOrMoreDelegationsPropose`：三个以上的代表团提出罢免案
-- `oneTenthOrMoreDeputiesPropose`：十分之一以上的代表提出罢免案

theorem art44_recall_proposer_iff (a b c : FactStatus) :
    art44RecallProposers.expected a b c = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem art44_recall_proposer_negated_iff (a b c : FactStatus) :
    art44RecallProposers.expected a b c = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem art44_recall_proposer_undetermined_iff (a b c : FactStatus) :
    art44RecallProposers.expected a b c = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧ c ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art44_recall_proposer_boundaries :
    art44RecallProposers.expected .established .negated .negated = .established ∧
      art44RecallProposers.expected .negated .established .negated = .established ∧
      art44RecallProposers.expected .negated .negated .established = .established ∧
      art44RecallProposers.expected .negated .negated .negated = .negated ∧
      art44RecallProposers.expected .undetermined .negated .negated = .undetermined ∧
      art44RecallProposers.expected .established .undetermined .undetermined = .established := by
  decide

theorem art44_recall_proposer_unknown_boundaries :
    art44RecallProposers.expected .undetermined .negated .negated = .undetermined ∧
      art44RecallProposers.expected .negated .undetermined .negated = .undetermined ∧
      art44RecallProposers.expected .negated .negated .undetermined = .undetermined ∧
      art44RecallProposers.expected .undetermined .undetermined .undetermined = .undetermined ∧
      art44RecallProposers.expected .negated .negated .negated = .negated := by
  decide

/-- 第44条第2款：罢免案应当写明罢免理由，并提供有关的材料 -/
@[legal_model] structure Art44RecallFormOutcome where
  /-- 罢免案形式要求的义务成立 -/
  dutyApplies : FactStatus
  /-- 未写明罢免理由或者未提供有关材料 -/
  violated : FactStatus

@[legal_model] def art44RecallMotionForm :
    LegalModel (FactStatus → FactStatus → Art44RecallFormOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_02_014", "2021-03-12"⟩ 44 "2"
       "罢免案应当写明罢免理由，并提供有关的材料。"
     methods := [.literal]
     conclusion := "提出罢免案（`recallMotionProposed`）时，写明罢免理由并提供有关材料的义务（`dutyApplies`）成立；义务成立而未写明罢免理由或者未提供有关的材料（`statedReasonsAndProvidedMaterials` 明确否定）的，违反（`violated`）成立；义务成立而形式要求是否满足未定时未定。"
     scopeNote := "只核第44条第2款罢免案应当写明罢免理由并提供有关材料的形式要求，将'写明罢免理由'与'提供有关的材料'合并为一个外部事实：两项均已满足的填肯定，任一项缺失的填否定，情况不明的填未定；理由是否成立、材料是否充分属于实质判断，不在本模型范围。第44条第1款罢免案提出主体另设 `art44RecallProposers` 模型；第44条第3款被提出罢免人员的申辩权利不在本模型范围；罢免案由主席团交各代表团审议后提请大会全体会议表决的程序不在本模型范围。"
     externalFacts := [
       "提出罢免案的事实",
       "罢免案已写明罢免理由并提供有关材料的事实"
     ] },
   fun recallMotionProposed statedReasonsAndProvidedMaterials =>
     { dutyApplies := recallMotionProposed
       violated := recallMotionProposed.and statedReasonsAndProvidedMaterials.not }⟩

-- `recallMotionProposed`：提出罢免案
-- `statedReasonsAndProvidedMaterials`：罢免案已写明罢免理由并提供有关材料

theorem art44_recall_form_duty_iff (a b : FactStatus) :
    (art44RecallMotionForm.expected a b).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> decide

theorem art44_recall_form_duty_negated_iff (a b : FactStatus) :
    (art44RecallMotionForm.expected a b).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> decide

theorem art44_recall_form_duty_undetermined_iff (a b : FactStatus) :
    (art44RecallMotionForm.expected a b).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> decide

theorem art44_recall_form_violation_iff (a b : FactStatus) :
    (art44RecallMotionForm.expected a b).violated = .established ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art44_recall_form_violation_negated_iff (a b : FactStatus) :
    (art44RecallMotionForm.expected a b).violated = .negated ↔
      a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art44_recall_form_violation_undetermined_iff (a b : FactStatus) :
    (art44RecallMotionForm.expected a b).violated = .undetermined ↔
      a ≠ .negated ∧ b ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art44_recall_form_boundaries :
    (art44RecallMotionForm.expected .established .negated).violated = .established ∧
      (art44RecallMotionForm.expected .established .established).violated = .negated ∧
      (art44RecallMotionForm.expected .established .undetermined).violated = .undetermined ∧
      (art44RecallMotionForm.expected .negated .negated).dutyApplies = .negated := by
  decide

theorem art44_recall_form_unknown_boundaries :
    (art44RecallMotionForm.expected .undetermined .negated).violated = .undetermined ∧
      (art44RecallMotionForm.expected .undetermined .established).violated = .negated ∧
      (art44RecallMotionForm.expected .undetermined .undetermined).dutyApplies = .undetermined ∧
      (art44RecallMotionForm.expected .negated .undetermined).violated = .negated ∧
      (art44RecallMotionForm.expected .established .undetermined).violated = .undetermined := by
  decide

/-- 第48条：全国人民代表大会会议期间质询案的提出条件 -/
@[legal_model] def art48InquiryMotionEligibility :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_014", "2021-03-12"⟩ 48 "1"
       "全国人民代表大会会议期间，一个代表团或者三十名以上的代表联名，可以书面提出对国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院的质询案。"
     methods := [.literal]
     conclusion := "可以书面提出质询案的状态：在全国人民代表大会会议期间（`duringSession`）、由一个代表团或者三十名以上代表联名（`delegationOrThirtyPlusDeputies`）、书面提出（`inWriting`）且质询对象属于国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院（`addresseeWithinStatutoryList`）四项均成立的，状态成立；任一项否定的，状态否定；均未否定而有未定时，按强 Kleene 格为未定。"
     scopeNote := "只核第48条全国人民代表大会会议期间质询案的提出条件：由一个代表团或者三十名以上代表联名，书面提出，对象为国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院。是否处于全国人民代表大会会议期间、联名代表人数是否达到三十名以上、是否采用书面形式以及质询对象是否在列举范围内，由适用者核实后作为外部事实提供。第49条质询案内容要求另设 `art49InquiryMotionContent` 模型；第50条质询案答复与再答复程序不在本模型范围；质询对象以外机关或者非书面形式的处理不在本模型范围。"
     externalFacts := [
       "处于全国人民代表大会会议期间的事实",
       "由一个代表团或者三十名以上代表联名的事实",
       "以书面形式提出的事实",
       "质询对象属于国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院的事实"
     ] },
   fun duringSession delegationOrThirtyPlusDeputies inWriting addresseeWithinStatutoryList =>
     ((duringSession.and delegationOrThirtyPlusDeputies).and inWriting).and
       addresseeWithinStatutoryList⟩

-- `duringSession`：全国人民代表大会会议期间
-- `delegationOrThirtyPlusDeputies`：一个代表团或者三十名以上代表联名
-- `inWriting`：书面提出
-- `addresseeWithinStatutoryList`：质询对象属于国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院

theorem art48_iff (a b c d : FactStatus) :
    art48InquiryMotionEligibility.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art48_negated_iff (a b c d : FactStatus) :
    art48InquiryMotionEligibility.expected a b c d = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art48_undetermined_iff (a b c d : FactStatus) :
    art48InquiryMotionEligibility.expected a b c d = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated ∧ d ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined ∨
          d = .undetermined) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art48_boundaries :
    art48InquiryMotionEligibility.expected .established .established .established .established =
        .established ∧
      art48InquiryMotionEligibility.expected .established .established .established .negated =
        .negated ∧
      art48InquiryMotionEligibility.expected .negated .established .established .established =
        .negated ∧
      art48InquiryMotionEligibility.expected .established .established .established .undetermined =
        .undetermined ∧
      art48InquiryMotionEligibility.expected .established .established .undetermined .established =
        .undetermined ∧
      art48InquiryMotionEligibility.expected .undetermined .negated .established .established =
        .negated := by
  decide

theorem art48_unknown_boundaries :
    art48InquiryMotionEligibility.expected .undetermined .established .established .established =
        .undetermined ∧
      art48InquiryMotionEligibility.expected .established .undetermined .established .established =
        .undetermined ∧
      art48InquiryMotionEligibility.expected .established .established .undetermined .established =
        .undetermined ∧
      art48InquiryMotionEligibility.expected .established .established .established .undetermined =
        .undetermined ∧
      art48InquiryMotionEligibility.expected .negated .undetermined .undetermined .undetermined =
        .negated ∧
      art48InquiryMotionEligibility.expected .undetermined .undetermined .undetermined .undetermined =
        .undetermined := by
  decide

/-- 第49条：质询案必须写明质询对象、质询的问题和内容 -/
@[legal_model] structure Art49InquiryContentOutcome where
  /-- 质询案内容要求的义务成立 -/
  dutyApplies : FactStatus
  /-- 质询案未写明质询对象、质询的问题和内容 -/
  violated : FactStatus

@[legal_model] def art49InquiryMotionContent :
    LegalModel (FactStatus → FactStatus → Art49InquiryContentOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_02_014", "2021-03-12"⟩ 49 "1"
       "质询案必须写明质询对象、质询的问题和内容。"
     methods := [.literal]
     conclusion := "提出质询案（`inquiryMotionSubmitted`）时，写明质询对象、质询的问题和内容的义务（`dutyApplies`）成立；义务成立而未写明质询对象、质询的问题和内容（`statesAddresseeQuestionAndContent` 明确否定）的，违反（`violated`）成立；义务成立而是否写明未定时未定。"
     scopeNote := "只核第49条质询案必须写明质询对象、质询的问题和内容的程式要求，将三项要素合并为一个外部事实：三项均已写明的填肯定，任一项缺失的填否定，情况不明的填未定；所写内容是否准确、充分属于实质判断，不在本模型范围。第48条质询案提出条件另设 `art48InquiryMotionEligibility` 模型；第50条质询案答复与再答复程序不在本模型范围。"
     externalFacts := [
       "提出质询案的事实",
       "质询案已写明质询对象、质询的问题和内容的事实"
     ] },
   fun inquiryMotionSubmitted statesAddresseeQuestionAndContent =>
     { dutyApplies := inquiryMotionSubmitted
       violated := inquiryMotionSubmitted.and statesAddresseeQuestionAndContent.not }⟩

-- `inquiryMotionSubmitted`：提出质询案
-- `statesAddresseeQuestionAndContent`：质询案已写明质询对象、质询的问题和内容

theorem art49_duty_iff (a b : FactStatus) :
    (art49InquiryMotionContent.expected a b).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> decide

theorem art49_duty_negated_iff (a b : FactStatus) :
    (art49InquiryMotionContent.expected a b).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> decide

theorem art49_duty_undetermined_iff (a b : FactStatus) :
    (art49InquiryMotionContent.expected a b).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> decide

theorem art49_violation_iff (a b : FactStatus) :
    (art49InquiryMotionContent.expected a b).violated = .established ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art49_violation_negated_iff (a b : FactStatus) :
    (art49InquiryMotionContent.expected a b).violated = .negated ↔
      a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art49_violation_undetermined_iff (a b : FactStatus) :
    (art49InquiryMotionContent.expected a b).violated = .undetermined ↔
      a ≠ .negated ∧ b ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art49_boundaries :
    (art49InquiryMotionContent.expected .established .negated).violated = .established ∧
      (art49InquiryMotionContent.expected .established .established).violated = .negated ∧
      (art49InquiryMotionContent.expected .established .undetermined).violated = .undetermined ∧
      (art49InquiryMotionContent.expected .negated .negated).dutyApplies = .negated := by
  decide

theorem art49_unknown_boundaries :
    (art49InquiryMotionContent.expected .undetermined .negated).violated = .undetermined ∧
      (art49InquiryMotionContent.expected .undetermined .established).violated = .negated ∧
      (art49InquiryMotionContent.expected .undetermined .undetermined).dutyApplies = .undetermined ∧
      (art49InquiryMotionContent.expected .negated .undetermined).violated = .negated ∧
      (art49InquiryMotionContent.expected .established .undetermined).violated = .undetermined := by
  decide

/-- 第52条第1款：主席团、三个以上的代表团或者十分之一以上的代表联名可以提议组织调查委员会 -/
@[legal_model] def art52InvestigationProposal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_014", "2021-03-12"⟩ 52 "1"
       "主席团、三个以上的代表团或者十分之一以上的代表联名，可以提议组织关于特定问题的调查委员会，由主席团提请大会全体会议决定。"
     methods := [.literal]
     conclusion := "提议组织关于特定问题的调查委员会的主体资格状态：主席团（`presidiumProposes`）、三个以上的代表团（`threeOrMoreDelegationsPropose`）或者十分之一以上的代表联名（`oneTenthOrMoreDeputiesJointlyPropose`）中任一方成立的，可以提议的状态（输出）成立；三方均明确否定的，状态否定；均未成立而有未定时，按强 Kleene 格为未定。"
     scopeNote := "只核第52条第1款有权提议组织关于特定问题的调查委员会的主体（主席团、三个以上的代表团、十分之一以上的代表联名）。'三个以上的代表团''十分之一以上的代表联名'的数量计算由适用者核实后作为外部事实提供；'由主席团提请大会全体会议决定'的提请与决定程序，以及第52条第2款调查委员会的组成、主席团在代表中提名、提请大会全体会议通过和聘请专家参加调查工作，不在本模型范围。第44条第1款罢免案提出主体另设 `art44RecallProposers` 模型，两处主体资格条文分别建模，不相互替代。"
     externalFacts := [
       "主席团提议组织调查委员会的事实",
       "三个以上的代表团提议组织调查委员会的事实",
       "十分之一以上的代表联名提议组织调查委员会的事实"
     ] },
   fun presidiumProposes threeOrMoreDelegationsPropose oneTenthOrMoreDeputiesJointlyPropose =>
     presidiumProposes.or
       (threeOrMoreDelegationsPropose.or oneTenthOrMoreDeputiesJointlyPropose)⟩

-- `presidiumProposes`：主席团提议组织调查委员会
-- `threeOrMoreDelegationsPropose`：三个以上的代表团提议组织调查委员会
-- `oneTenthOrMoreDeputiesJointlyPropose`：十分之一以上的代表联名提议组织调查委员会

theorem art52_proposal_iff (a b c : FactStatus) :
    art52InvestigationProposal.expected a b c = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem art52_proposal_negated_iff (a b c : FactStatus) :
    art52InvestigationProposal.expected a b c = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem art52_proposal_undetermined_iff (a b c : FactStatus) :
    art52InvestigationProposal.expected a b c = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧ c ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art52_proposal_boundaries :
    art52InvestigationProposal.expected .established .negated .negated = .established ∧
      art52InvestigationProposal.expected .negated .established .negated = .established ∧
      art52InvestigationProposal.expected .negated .negated .established = .established ∧
      art52InvestigationProposal.expected .negated .negated .negated = .negated ∧
      art52InvestigationProposal.expected .undetermined .negated .negated = .undetermined ∧
      art52InvestigationProposal.expected .established .undetermined .undetermined = .established := by
  decide

theorem art52_proposal_unknown_boundaries :
    art52InvestigationProposal.expected .undetermined .negated .negated = .undetermined ∧
      art52InvestigationProposal.expected .negated .undetermined .negated = .undetermined ∧
      art52InvestigationProposal.expected .negated .negated .undetermined = .undetermined ∧
      art52InvestigationProposal.expected .undetermined .undetermined .undetermined = .undetermined ∧
      art52InvestigationProposal.expected .negated .negated .negated = .negated := by
  decide

end CnLaw.Semantics.Constitutional.AssemblyProcedure.ProposalsAndVoting
