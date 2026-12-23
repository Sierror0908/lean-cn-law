import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国全国人民代表大会组织法》临时会议召集、议案提出、罢免案与质询案、常委会组成人员辞职义务、闭会期间任免、年度工作报告义务、调查委员会、代表建议答复与人身特别保护

本文件核对 1982-12-10 通过、2021-03-11 修正并自 2021-03-12 施行的《中华人民共和国全国人民代表大会组织法》（`cn_02_006`）中尚无既有专题覆盖的条文：第8条第2款临时召集全国人民代表大会会议、第16条法定机关提出议案、第17条一个代表团或者三十名以上的代表联名提出议案、第20条罢免案提出主体、第21条质询案提出条件、第23条第3款常委会组成人员不得担任国家行政机关、监察机关、审判机关和检察机关职务及辞职义务、第29条向常务委员会提出议案的主体、第30条常委会会议期间质询案的提出条件、第31条闭会期间根据总理提名和中央军委主席提名决定其他组成人员任免、第33条常委会向全国人民代表大会提出工作报告的义务、第41条组织特定问题调查委员会、第46条第2款对代表建议、批评和意见的办理答复义务、第49条第1款代表非经许可不受逮捕或者刑事审判、第49条第2款代表因现行犯被拘留时执行拘留的公安机关的报告义务。第34条第3款专门委员会审议法律案不得越期继续审议的规定已由本仓既有专题（`CnLaw/Semantics/Constitutional/PublicOffice/Assembly.lean` 的 `SpecialCommittee.no_carry_over`）覆盖，本文件不重复建模；第1条至第7条、第9条至第15条、第18条至第19条、第22条、第24条至第28条、第32条、第34条、第35条至第40条、第42条至第45条、第47条至第48条不在本专题范围。

每个模型只覆盖条文的一个义务、禁止或者状态结构，三态取值采用强 Kleene 逻辑。
-/

open CnLaw CnLaw.Organization

namespace CnLaw.Semantics.Constitutional.NPCOrganization.OrganizationLaw

/-- 第8条第2款：常务委员会认为必要，或者有五分之一以上的代表提议，可以临时召集全国人民代表大会会议 -/
@[legal_model] def art8TemporarySession :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_006", "2021-03-12"⟩ 8 "2"
       "全国人民代表大会常务委员会认为必要，或者有五分之一以上的全国人民代表大会代表提议，可以临时召集全国人民代表大会会议。"
     methods := [.literal]
     conclusion := "临时召集全国人民代表大会会议的状态：全国人民代表大会常务委员会认为必要（`standingCommitteeDeemsNecessary`）或者有五分之一以上的全国人民代表大会代表提议（`oneFifthOrMoreDeputiesPropose`）中任一方成立的，可以临时召集全国人民代表大会会议的状态（输出）成立；两方均明确否定的，状态否定；均未成立而有未定时，按强 Kleene 格为未定。"
     scopeNote := "只核第8条第2款临时召集全国人民代表大会会议的两项条件：全国人民代表大会常务委员会认为必要，或者有五分之一以上的全国人民代表大会代表提议。常务委员会是否认为必要、代表提议人数是否达到五分之一以上，由适用者核实后作为外部事实提供；第8条第1款全国人民代表大会每届任期五年，以及全国人民代表大会会议每年举行一次、由全国人民代表大会常务委员会召集的常规会议，不在本模型范围。"
     externalFacts := [
       "全国人民代表大会常务委员会认为必要的事实",
       "有五分之一以上的全国人民代表大会代表提议的事实"
     ] },
   fun standingCommitteeDeemsNecessary oneFifthOrMoreDeputiesPropose =>
     standingCommitteeDeemsNecessary.or oneFifthOrMoreDeputiesPropose⟩

-- `standingCommitteeDeemsNecessary`：全国人民代表大会常务委员会认为必要
-- `oneFifthOrMoreDeputiesPropose`：有五分之一以上的全国人民代表大会代表提议

theorem art8_iff (a b : FactStatus) :
    art8TemporarySession.expected a b = .established ↔
      a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art8_negated_iff (a b : FactStatus) :
    art8TemporarySession.expected a b = .negated ↔
      a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art8_undetermined_iff (a b : FactStatus) :
    art8TemporarySession.expected a b = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art8_boundaries :
    art8TemporarySession.expected .established .negated = .established ∧
      art8TemporarySession.expected .negated .established = .established ∧
      art8TemporarySession.expected .negated .negated = .negated ∧
      art8TemporarySession.expected .undetermined .negated = .undetermined ∧
      art8TemporarySession.expected .established .undetermined = .established := by
  decide

theorem art8_unknown_boundaries :
    art8TemporarySession.expected .undetermined .established = .established ∧
      art8TemporarySession.expected .negated .undetermined = .undetermined ∧
      art8TemporarySession.expected .undetermined .undetermined = .undetermined ∧
      art8TemporarySession.expected .negated .negated = .negated ∧
      art8TemporarySession.expected .undetermined .negated = .undetermined := by
  decide

/-- 第16条：法定机关向全国人民代表大会提出属于职权范围内的议案 -/
@[legal_model] def art16OrganProposal :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_006", "2021-03-12"⟩ 16 "1"
       "全国人民代表大会主席团，全国人民代表大会常务委员会，全国人民代表大会各专门委员会，国务院，中央军事委员会，国家监察委员会，最高人民法院，最高人民检察院，可以向全国人民代表大会提出属于全国人民代表大会职权范围内的议案。"
     methods := [.literal]
     conclusion := "提案主体属于第16条列举的法定机关之一（`statutoryNPCOrganProposer`）且议案属于全国人民代表大会职权范围（`withinNPCAuthority`）的，该法定机关可以向全国人民代表大会提出议案的状态（输出）成立；任一要件否定的，状态否定；要件未定的，状态未定。"
     scopeNote := "只核第16条法定机关提出议案的主体资格与职权范围两项要件。提案主体是否属于全国人民代表大会主席团、全国人民代表大会常务委员会、全国人民代表大会各专门委员会、国务院、中央军事委员会、国家监察委员会、最高人民法院、最高人民检察院之一，以及议案是否属于全国人民代表大会职权范围，由适用者核实后作为外部事实提供。第17条一个代表团或者三十名以上的代表联名提出议案另设 `art17DelegationProposal` 模型；主席团决定列入会议议程等程序不在本模型范围；第34条第3款专门委员会审议法律案不得越期继续审议的规定已有既有专题（`CnLaw/Semantics/Constitutional/PublicOffice/Assembly.lean` 的 `SpecialCommittee.no_carry_over`），本模型不重复。"
     externalFacts := [
       "提案主体属于第16条列举的法定机关之一的事实",
       "议案属于全国人民代表大会职权范围的事实"
     ] },
   fun statutoryNPCOrganProposer withinNPCAuthority =>
     statutoryNPCOrganProposer.and withinNPCAuthority⟩

-- `statutoryNPCOrganProposer`：提案主体属于第16条列举的法定机关之一
-- `withinNPCAuthority`：议案属于全国人民代表大会职权范围

theorem art16_iff (a b : FactStatus) :
    art16OrganProposal.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem art16_negated_iff (a b : FactStatus) :
    art16OrganProposal.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem art16_undetermined_iff (a b : FactStatus) :
    art16OrganProposal.expected a b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art16_boundaries :
    art16OrganProposal.expected .established .established = .established ∧
      art16OrganProposal.expected .established .negated = .negated ∧
      art16OrganProposal.expected .negated .established = .negated ∧
      art16OrganProposal.expected .established .undetermined = .undetermined ∧
      art16OrganProposal.expected .undetermined .undetermined = .undetermined := by
  decide

theorem art16_unknown_boundaries :
    art16OrganProposal.expected .undetermined .established = .undetermined ∧
      art16OrganProposal.expected .undetermined .negated = .negated ∧
      art16OrganProposal.expected .established .undetermined = .undetermined ∧
      art16OrganProposal.expected .negated .undetermined = .negated := by
  decide

/-- 第17条：一个代表团或者三十名以上的代表联名提出属于职权范围内的议案 -/
@[legal_model] def art17DelegationProposal :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_006", "2021-03-12"⟩ 17 "1"
       "一个代表团或者三十名以上的代表联名，可以向全国人民代表大会提出属于全国人民代表大会职权范围内的议案。"
     methods := [.literal]
     conclusion := "提案主体为一个代表团或者三十名以上的代表联名（`delegationOrJointDeputiesProposer`）且议案属于全国人民代表大会职权范围（`withinNPCAuthority`）的，该代表团或者代表联名可以向全国人民代表大会提出议案的状态（输出）成立；任一要件否定的，状态否定；要件未定的，状态未定。"
     scopeNote := "只核第17条一个代表团或者三十名以上的代表联名提出属于全国人民代表大会职权范围内议案的提出权。是否为'一个代表团或者三十名以上的代表联名'（含代表联名人数计算）以及议案是否属于全国人民代表大会职权范围，由适用者核实后作为外部事实提供；第16条法定机关提出议案另设 `art16OrganProposal` 模型；主席团决定列入会议议程等程序不在本模型范围。"
     externalFacts := [
       "由一个代表团或者三十名以上的代表联名提出议案的事实",
       "议案属于全国人民代表大会职权范围的事实"
     ] },
   fun delegationOrJointDeputiesProposer withinNPCAuthority =>
     delegationOrJointDeputiesProposer.and withinNPCAuthority⟩

-- `delegationOrJointDeputiesProposer`：由一个代表团或者三十名以上的代表联名提出
-- `withinNPCAuthority`：议案属于全国人民代表大会职权范围

theorem art17_iff (a b : FactStatus) :
    art17DelegationProposal.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem art17_negated_iff (a b : FactStatus) :
    art17DelegationProposal.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem art17_undetermined_iff (a b : FactStatus) :
    art17DelegationProposal.expected a b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art17_boundaries :
    art17DelegationProposal.expected .established .established = .established ∧
      art17DelegationProposal.expected .established .negated = .negated ∧
      art17DelegationProposal.expected .negated .established = .negated ∧
      art17DelegationProposal.expected .established .undetermined = .undetermined ∧
      art17DelegationProposal.expected .undetermined .undetermined = .undetermined := by
  decide

theorem art17_unknown_boundaries :
    art17DelegationProposal.expected .undetermined .established = .undetermined ∧
      art17DelegationProposal.expected .undetermined .negated = .negated ∧
      art17DelegationProposal.expected .established .undetermined = .undetermined ∧
      art17DelegationProposal.expected .negated .undetermined = .negated := by
  decide

/-- 第20条：主席团、三个以上的代表团或者十分之一以上的代表可以提出罢免案 -/
@[legal_model] def art20RecallProposers :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_006", "2021-03-12"⟩ 20 "1"
       "全国人民代表大会主席团、三个以上的代表团或者十分之一以上的代表，可以提出对全国人民代表大会常务委员会的组成人员，中华人民共和国主席、副主席，国务院和中央军事委员会的组成人员，国家监察委员会主任，最高人民法院院长和最高人民检察院检察长的罢免案，由主席团提请大会审议。"
     methods := [.literal]
     conclusion := "提出罢免案的主体资格状态：主席团（`presidiumProposes`）、三个以上的代表团（`threeOrMoreDelegationsPropose`）或者十分之一以上的代表（`oneTenthOrMoreDeputiesPropose`）中任一方成立的，可以提出罢免案的状态（输出）成立；三方均明确否定的，状态否定；均未成立而有未定时，按强 Kleene 格为未定。"
     scopeNote := "只核第20条有权提出罢免案的主体（全国人民代表大会主席团、三个以上的代表团或者十分之一以上的代表）。可提出罢免案的对象范围（全国人民代表大会常务委员会的组成人员，中华人民共和国主席、副主席，国务院和中央军事委员会的组成人员，国家监察委员会主任，最高人民法院院长和最高人民检察院检察长）以及'三个以上的代表团''十分之一以上的代表'的数量计算，由适用者核实后作为外部事实提供；'由主席团提请大会审议'的程序不在本模型范围。全国人民代表大会会议期间罢免案的其他程序不在本模型范围。"
     externalFacts := [
       "全国人民代表大会主席团提出罢免案的事实",
       "三个以上的代表团提出罢免案的事实",
       "十分之一以上的代表提出罢免案的事实"
     ] },
   fun presidiumProposes threeOrMoreDelegationsPropose oneTenthOrMoreDeputiesPropose =>
     presidiumProposes.or (threeOrMoreDelegationsPropose.or oneTenthOrMoreDeputiesPropose)⟩

-- `presidiumProposes`：全国人民代表大会主席团提出罢免案
-- `threeOrMoreDelegationsPropose`：三个以上的代表团提出罢免案
-- `oneTenthOrMoreDeputiesPropose`：十分之一以上的代表提出罢免案

theorem art20_iff (a b c : FactStatus) :
    art20RecallProposers.expected a b c = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem art20_negated_iff (a b c : FactStatus) :
    art20RecallProposers.expected a b c = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem art20_undetermined_iff (a b c : FactStatus) :
    art20RecallProposers.expected a b c = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧ c ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art20_boundaries :
    art20RecallProposers.expected .established .negated .negated = .established ∧
      art20RecallProposers.expected .negated .established .negated = .established ∧
      art20RecallProposers.expected .negated .negated .established = .established ∧
      art20RecallProposers.expected .negated .negated .negated = .negated ∧
      art20RecallProposers.expected .undetermined .negated .negated = .undetermined ∧
      art20RecallProposers.expected .established .undetermined .undetermined = .established := by
  decide

theorem art20_unknown_boundaries :
    art20RecallProposers.expected .undetermined .negated .negated = .undetermined ∧
      art20RecallProposers.expected .negated .undetermined .negated = .undetermined ∧
      art20RecallProposers.expected .negated .negated .undetermined = .undetermined ∧
      art20RecallProposers.expected .undetermined .undetermined .undetermined = .undetermined ∧
      art20RecallProposers.expected .negated .negated .negated = .negated := by
  decide

/-- 第21条：全国人民代表大会会议期间质询案的提出条件 -/
@[legal_model] def art21InquiryEligibility :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_006", "2021-03-12"⟩ 21 "1"
       "全国人民代表大会会议期间，一个代表团或者三十名以上的代表联名，可以书面提出对国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院的质询案。"
     methods := [.literal]
     conclusion := "可以书面提出质询案的状态：在全国人民代表大会会议期间（`duringNPCSession`）、由一个代表团或者三十名以上代表联名（`delegationOrThirtyPlusDeputies`）、书面提出（`inWriting`）且质询对象属于国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院（`addresseeWithinStatutoryList`）四项均成立的，状态成立；任一项否定的，状态否定；均未否定而有未定时，按强 Kleene 格为未定。"
     scopeNote := "只核第21条全国人民代表大会会议期间质询案的提出条件：由一个代表团或者三十名以上的代表联名，书面提出，对象为国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院。是否处于全国人民代表大会会议期间、联名代表人数是否达到三十名以上、是否采用书面形式以及质询对象是否在列举范围内，由适用者核实后作为外部事实提供。质询案的内容要求以及答复程序不在本模型范围；常委会会议期间的质询案另设 `art30SCInquiryEligibility` 模型。"
     externalFacts := [
       "处于全国人民代表大会会议期间的事实",
       "由一个代表团或者三十名以上代表联名的事实",
       "以书面形式提出的事实",
       "质询对象属于国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院的事实"
     ] },
   fun duringNPCSession delegationOrThirtyPlusDeputies inWriting addresseeWithinStatutoryList =>
     ((duringNPCSession.and delegationOrThirtyPlusDeputies).and inWriting).and
       addresseeWithinStatutoryList⟩

-- `duringNPCSession`：全国人民代表大会会议期间
-- `delegationOrThirtyPlusDeputies`：一个代表团或者三十名以上代表联名
-- `inWriting`：书面提出
-- `addresseeWithinStatutoryList`：质询对象属于国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院

theorem art21_iff (a b c d : FactStatus) :
    art21InquiryEligibility.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art21_negated_iff (a b c d : FactStatus) :
    art21InquiryEligibility.expected a b c d = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art21_undetermined_iff (a b c d : FactStatus) :
    art21InquiryEligibility.expected a b c d = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated ∧ d ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined ∨
          d = .undetermined) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art21_boundaries :
    art21InquiryEligibility.expected .established .established .established .established =
        .established ∧
      art21InquiryEligibility.expected .established .established .established .negated =
        .negated ∧
      art21InquiryEligibility.expected .negated .established .established .established =
        .negated ∧
      art21InquiryEligibility.expected .established .established .established .undetermined =
        .undetermined ∧
      art21InquiryEligibility.expected .established .established .undetermined .established =
        .undetermined ∧
      art21InquiryEligibility.expected .undetermined .negated .established .established =
        .negated := by
  decide

theorem art21_unknown_boundaries :
    art21InquiryEligibility.expected .undetermined .established .established .established =
        .undetermined ∧
      art21InquiryEligibility.expected .established .undetermined .established .established =
        .undetermined ∧
      art21InquiryEligibility.expected .established .established .undetermined .established =
        .undetermined ∧
      art21InquiryEligibility.expected .established .established .established .undetermined =
        .undetermined ∧
      art21InquiryEligibility.expected .negated .undetermined .undetermined .undetermined =
        .negated ∧
      art21InquiryEligibility.expected .undetermined .undetermined .undetermined .undetermined =
        .undetermined := by
  decide

/-- 第23条第3款：常委会组成人员不得担任国家行政机关、监察机关、审判机关和检察机关的职务，如果担任上述职务应当向常务委员会辞去常务委员会的职务 -/
@[legal_model] structure Art23ResignationOutcome where
  /-- 担任禁止兼任职务的辞职义务成立 -/
  dutyApplies : FactStatus
  /-- 担任禁止兼任职务而未辞去常务委员会的职务 -/
  violated : FactStatus

@[legal_model] def art23ResignationDuty :
    LegalModel (FactStatus → FactStatus → Art23ResignationOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_02_006", "2021-03-12"⟩ 23 "3"
       "常务委员会的组成人员不得担任国家行政机关、监察机关、审判机关和检察机关的职务；如果担任上述职务，应当向常务委员会辞去常务委员会的职务。"
     methods := [.literal]
     conclusion := "常务委员会组成人员担任国家行政机关、监察机关、审判机关和检察机关职务（`holdsProhibitedOffice`）时，向常务委员会辞去常务委员会职务的义务（`dutyApplies`）成立；义务成立而未辞去常务委员会的职务（`resignedFromStandingCommittee` 明确否定）的，违反（`violated`）成立；义务成立而是否辞职未定时未定。"
     scopeNote := "只核第23条第3款常委会组成人员不得担任国家行政机关、监察机关、审判机关和检察机关职务以及担任上述职务时向常务委员会辞职的义务，将'不得担任'的兼任事实与'辞去常务委员会的职务'的结果作为外部事实：担任上述职务且未辞职的填违反成立。辞职是否已经提出、何种程序办理以及是否担任国家行政机关、监察机关、审判机关、检察机关职务的认定，由适用者核实后作为外部事实提供；第23条第1款、第2款常委会的组成与产生不在本模型范围。"
     externalFacts := [
       "常务委员会组成人员担任国家行政机关、监察机关、审判机关和检察机关职务的事实",
       "该组成人员已向常务委员会辞去常务委员会职务的事实"
     ] },
   fun holdsProhibitedOffice resignedFromStandingCommittee =>
     { dutyApplies := holdsProhibitedOffice
       violated := holdsProhibitedOffice.and resignedFromStandingCommittee.not }⟩

-- `holdsProhibitedOffice`：常务委员会组成人员担任国家行政机关、监察机关、审判机关和检察机关职务
-- `resignedFromStandingCommittee`：已向常务委员会辞去常务委员会的职务

theorem art23_resignation_duty_iff (a b : FactStatus) :
    (art23ResignationDuty.expected a b).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> decide

theorem art23_resignation_duty_negated_iff (a b : FactStatus) :
    (art23ResignationDuty.expected a b).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> decide

theorem art23_resignation_duty_undetermined_iff (a b : FactStatus) :
    (art23ResignationDuty.expected a b).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> decide

theorem art23_resignation_violation_iff (a b : FactStatus) :
    (art23ResignationDuty.expected a b).violated = .established ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art23_resignation_violation_negated_iff (a b : FactStatus) :
    (art23ResignationDuty.expected a b).violated = .negated ↔
      a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art23_resignation_violation_undetermined_iff (a b : FactStatus) :
    (art23ResignationDuty.expected a b).violated = .undetermined ↔
      a ≠ .negated ∧ b ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art23_resignation_boundaries :
    (art23ResignationDuty.expected .established .negated).violated = .established ∧
      (art23ResignationDuty.expected .established .established).violated = .negated ∧
      (art23ResignationDuty.expected .established .undetermined).violated = .undetermined ∧
      (art23ResignationDuty.expected .negated .negated).dutyApplies = .negated := by
  decide

theorem art23_resignation_unknown_boundaries :
    (art23ResignationDuty.expected .undetermined .negated).violated = .undetermined ∧
      (art23ResignationDuty.expected .undetermined .established).violated = .negated ∧
      (art23ResignationDuty.expected .undetermined .undetermined).dutyApplies = .undetermined ∧
      (art23ResignationDuty.expected .negated .undetermined).violated = .negated ∧
      (art23ResignationDuty.expected .established .undetermined).violated = .undetermined := by
  decide

/-- 第29条：委员长会议、各专门委员会、国务院、中央军委、国家监委、最高法、最高检以及常务委员会组成人员十人以上联名向常务委员会提出属于职权范围内的议案 -/
@[legal_model] def art29StandingCommitteeProposal :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_006", "2021-03-12"⟩ 29 "1"
       "委员长会议，全国人民代表大会各专门委员会，国务院，中央军事委员会，国家监察委员会，最高人民法院，最高人民检察院，常务委员会组成人员十人以上联名，可以向常务委员会提出属于常务委员会职权范围内的议案。"
     methods := [.literal]
     conclusion := "提案主体属于第29条列举的委员长会议、全国人民代表大会各专门委员会、国务院、中央军事委员会、国家监察委员会、最高人民法院、最高人民检察院或者常务委员会组成人员十人以上联名之一（`statutorySCProposer`）且议案属于常务委员会职权范围（`withinSCAuthority`）的，可以向常务委员会提出议案的状态（输出）成立；任一要件否定的，状态否定；要件未定的，状态未定。"
     scopeNote := "只核第29条向常务委员会提出议案的主体资格与职权范围两项要件。提案主体是否属于委员长会议、全国人民代表大会各专门委员会、国务院、中央军事委员会、国家监察委员会、最高人民法院、最高人民检察院或者常务委员会组成人员十人以上联名之一（含联名人数计算），以及议案是否属于常务委员会职权范围，由适用者核实后作为外部事实提供；常务委员会会议审议议案的日程和表决程序不在本模型范围。向全国人民代表大会提出议案另设 `art16OrganProposal` 与 `art17DelegationProposal` 模型。"
     externalFacts := [
       "提案主体属于第29条列举的主体之一的事实",
       "议案属于常务委员会职权范围的事实"
     ] },
   fun statutorySCProposer withinSCAuthority =>
     statutorySCProposer.and withinSCAuthority⟩

-- `statutorySCProposer`：提案主体属于第29条列举的主体之一
-- `withinSCAuthority`：议案属于常务委员会职权范围

theorem art29_iff (a b : FactStatus) :
    art29StandingCommitteeProposal.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem art29_negated_iff (a b : FactStatus) :
    art29StandingCommitteeProposal.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem art29_undetermined_iff (a b : FactStatus) :
    art29StandingCommitteeProposal.expected a b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art29_boundaries :
    art29StandingCommitteeProposal.expected .established .established = .established ∧
      art29StandingCommitteeProposal.expected .established .negated = .negated ∧
      art29StandingCommitteeProposal.expected .negated .established = .negated ∧
      art29StandingCommitteeProposal.expected .established .undetermined = .undetermined ∧
      art29StandingCommitteeProposal.expected .undetermined .undetermined = .undetermined := by
  decide

theorem art29_unknown_boundaries :
    art29StandingCommitteeProposal.expected .undetermined .established = .undetermined ∧
      art29StandingCommitteeProposal.expected .undetermined .negated = .negated ∧
      art29StandingCommitteeProposal.expected .established .undetermined = .undetermined ∧
      art29StandingCommitteeProposal.expected .negated .undetermined = .negated := by
  decide

/-- 第30条：常务委员会会议期间质询案的提出条件 -/
@[legal_model] def art30SCInquiryEligibility :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_006", "2021-03-12"⟩ 30 "1"
       "常务委员会会议期间，常务委员会组成人员十人以上联名，可以向常务委员会书面提出对国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院的质询案。"
     methods := [.literal]
     conclusion := "可以书面提出质询案的状态：在常务委员会会议期间（`duringSCMeeting`）、常务委员会组成人员十人以上联名（`tenOrMoreSCMembersJointly`）、书面提出（`inWriting`）且质询对象属于国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院（`addresseeWithinStatutoryList`）四项均成立的，状态成立；任一项否定的，状态否定；均未否定而有未定时，按强 Kleene 格为未定。"
     scopeNote := "只核第30条常务委员会会议期间质询案的提出条件：常务委员会组成人员十人以上联名，书面向常务委员会提出，对象为国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院。是否处于常务委员会会议期间、联名人数是否达到十人以上、是否采用书面形式以及质询对象是否在列举范围内，由适用者核实后作为外部事实提供。全国人民代表大会会议期间的质询案另设 `art21InquiryEligibility` 模型；质询案的内容要求以及答复程序不在本模型范围。"
     externalFacts := [
       "处于常务委员会会议期间的事实",
       "常务委员会组成人员十人以上联名的事实",
       "以书面形式提出的事实",
       "质询对象属于国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院的事实"
     ] },
   fun duringSCMeeting tenOrMoreSCMembersJointly inWriting addresseeWithinStatutoryList =>
     ((duringSCMeeting.and tenOrMoreSCMembersJointly).and inWriting).and
       addresseeWithinStatutoryList⟩

-- `duringSCMeeting`：常务委员会会议期间
-- `tenOrMoreSCMembersJointly`：常务委员会组成人员十人以上联名
-- `inWriting`：书面提出
-- `addresseeWithinStatutoryList`：质询对象属于国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院

theorem art30_iff (a b c d : FactStatus) :
    art30SCInquiryEligibility.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art30_negated_iff (a b c d : FactStatus) :
    art30SCInquiryEligibility.expected a b c d = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art30_undetermined_iff (a b c d : FactStatus) :
    art30SCInquiryEligibility.expected a b c d = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated ∧ d ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined ∨
          d = .undetermined) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art30_boundaries :
    art30SCInquiryEligibility.expected .established .established .established .established =
        .established ∧
      art30SCInquiryEligibility.expected .established .established .established .negated =
        .negated ∧
      art30SCInquiryEligibility.expected .negated .established .established .established =
        .negated ∧
      art30SCInquiryEligibility.expected .established .established .established .undetermined =
        .undetermined ∧
      art30SCInquiryEligibility.expected .established .established .undetermined .established =
        .undetermined ∧
      art30SCInquiryEligibility.expected .undetermined .negated .established .established =
        .negated := by
  decide

theorem art30_unknown_boundaries :
    art30SCInquiryEligibility.expected .undetermined .established .established .established =
        .undetermined ∧
      art30SCInquiryEligibility.expected .established .undetermined .established .established =
        .undetermined ∧
      art30SCInquiryEligibility.expected .established .established .undetermined .established =
        .undetermined ∧
      art30SCInquiryEligibility.expected .established .established .established .undetermined =
        .undetermined ∧
      art30SCInquiryEligibility.expected .negated .undetermined .undetermined .undetermined =
        .negated ∧
      art30SCInquiryEligibility.expected .undetermined .undetermined .undetermined .undetermined =
        .undetermined := by
  decide

/-- 第31条：常务委员会在全国人民代表大会闭会期间根据国务院总理的提名决定国务院其他组成人员的任免 -/
@[legal_model] def art31StateCouncilAppointment :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_006", "2021-03-12"⟩ 31 "1"
       "常务委员会在全国人民代表大会闭会期间，根据国务院总理的提名，可以决定国务院其他组成人员的任免；根据中央军事委员会主席的提名，可以决定中央军事委员会其他组成人员的任免。"
     methods := [.literal]
     conclusion := "常务委员会在全国人民代表大会闭会期间（`duringNPCRecess`）并且根据国务院总理的提名（`nominatedByPremier`）两项均成立的，可以决定国务院其他组成人员任免的状态（输出）成立；任一要件否定的，状态否定；要件未定的，状态未定。"
     scopeNote := "只核第31条前半句常务委员会在全国人民代表大会闭会期间根据国务院总理的提名决定国务院其他组成人员任免的两项要件。是否处于全国人民代表大会闭会期间以及是否根据国务院总理的提名，由适用者核实后作为外部事实提供；'国务院其他组成人员'的范围以及决定任免的具体程序不在本模型范围。第31条后半句根据中央军事委员会主席的提名决定中央军事委员会其他组成人员的任免另设 `art31CMCAppointment` 模型。"
     externalFacts := [
       "处于全国人民代表大会闭会期间的事实",
       "根据国务院总理提名的事实"
     ] },
   fun duringNPCRecess nominatedByPremier =>
     duringNPCRecess.and nominatedByPremier⟩

-- `duringNPCRecess`：全国人民代表大会闭会期间
-- `nominatedByPremier`：根据国务院总理的提名

theorem art31_state_council_iff (a b : FactStatus) :
    art31StateCouncilAppointment.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem art31_state_council_negated_iff (a b : FactStatus) :
    art31StateCouncilAppointment.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem art31_state_council_undetermined_iff (a b : FactStatus) :
    art31StateCouncilAppointment.expected a b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art31_state_council_boundaries :
    art31StateCouncilAppointment.expected .established .established = .established ∧
      art31StateCouncilAppointment.expected .established .negated = .negated ∧
      art31StateCouncilAppointment.expected .negated .established = .negated ∧
      art31StateCouncilAppointment.expected .established .undetermined = .undetermined ∧
      art31StateCouncilAppointment.expected .undetermined .undetermined = .undetermined := by
  decide

theorem art31_state_council_unknown_boundaries :
    art31StateCouncilAppointment.expected .undetermined .established = .undetermined ∧
      art31StateCouncilAppointment.expected .undetermined .negated = .negated ∧
      art31StateCouncilAppointment.expected .established .undetermined = .undetermined ∧
      art31StateCouncilAppointment.expected .negated .undetermined = .negated := by
  decide

/-- 第31条：常务委员会在全国人民代表大会闭会期间根据中央军事委员会主席的提名决定中央军事委员会其他组成人员的任免 -/
@[legal_model] def art31CMCAppointment :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_006", "2021-03-12"⟩ 31 "1"
       "常务委员会在全国人民代表大会闭会期间，根据国务院总理的提名，可以决定国务院其他组成人员的任免；根据中央军事委员会主席的提名，可以决定中央军事委员会其他组成人员的任免。"
     methods := [.literal]
     conclusion := "常务委员会在全国人民代表大会闭会期间（`duringNPCRecess`）并且根据中央军事委员会主席的提名（`nominatedByCMCChair`）两项均成立的，可以决定中央军事委员会其他组成人员任免的状态（输出）成立；任一要件否定的，状态否定；要件未定的，状态未定。"
     scopeNote := "只核第31条后半句常务委员会在全国人民代表大会闭会期间根据中央军事委员会主席的提名决定中央军事委员会其他组成人员任免的两项要件。是否处于全国人民代表大会闭会期间以及是否根据中央军事委员会主席的提名，由适用者核实后作为外部事实提供；'中央军事委员会其他组成人员'的范围以及决定任免的具体程序不在本模型范围。第31条前半句根据国务院总理的提名决定国务院其他组成人员的任免另设 `art31StateCouncilAppointment` 模型。"
     externalFacts := [
       "处于全国人民代表大会闭会期间的事实",
       "根据中央军事委员会主席提名的事实"
     ] },
   fun duringNPCRecess nominatedByCMCChair =>
     duringNPCRecess.and nominatedByCMCChair⟩

-- `duringNPCRecess`：全国人民代表大会闭会期间
-- `nominatedByCMCChair`：根据中央军事委员会主席的提名

theorem art31_cmc_iff (a b : FactStatus) :
    art31CMCAppointment.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem art31_cmc_negated_iff (a b : FactStatus) :
    art31CMCAppointment.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem art31_cmc_undetermined_iff (a b : FactStatus) :
    art31CMCAppointment.expected a b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art31_cmc_boundaries :
    art31CMCAppointment.expected .established .established = .established ∧
      art31CMCAppointment.expected .established .negated = .negated ∧
      art31CMCAppointment.expected .negated .established = .negated ∧
      art31CMCAppointment.expected .established .undetermined = .undetermined ∧
      art31CMCAppointment.expected .undetermined .undetermined = .undetermined := by
  decide

theorem art31_cmc_unknown_boundaries :
    art31CMCAppointment.expected .undetermined .established = .undetermined ∧
      art31CMCAppointment.expected .undetermined .negated = .negated ∧
      art31CMCAppointment.expected .established .undetermined = .undetermined ∧
      art31CMCAppointment.expected .negated .undetermined = .negated := by
  decide

/-- 第33条：常务委员会在全国人民代表大会每次会议举行的时候，必须向全国人民代表大会提出工作报告 -/
@[legal_model] structure Art33AnnualReportOutcome where
  /-- 向全国人民代表大会提出工作报告的义务成立 -/
  dutyApplies : FactStatus
  /-- 未向全国人民代表大会提出工作报告 -/
  violated : FactStatus

@[legal_model] def art33AnnualReportDuty :
    LegalModel (FactStatus → FactStatus → Art33AnnualReportOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_02_006", "2021-03-12"⟩ 33 "1"
       "常务委员会在全国人民代表大会每次会议举行的时候，必须向全国人民代表大会提出工作报告。"
     methods := [.literal]
     conclusion := "全国人民代表大会每次会议举行（`npcSessionHeld`）时，常务委员会向全国人民代表大会提出工作报告的义务（`dutyApplies`）成立；义务成立而未向全国人民代表大会提出工作报告（`workReportSubmitted` 明确否定）的，违反（`violated`）成立；义务成立而是否提出工作报告未定时未定。"
     scopeNote := "只核第33条常务委员会在全国人民代表大会每次会议举行时向全国人民代表大会提出工作报告的义务，将会议是否举行与工作报告是否提出作为外部事实：会议举行而未提出报告的填违反成立。工作报告的形式、内容和审议程序不在本模型范围；全国人民代表大会会议每年举行一次的常规会议以及临时召集会议另设 `art8TemporarySession` 模型。"
     externalFacts := [
       "全国人民代表大会会议举行的事实",
       "常务委员会已向全国人民代表大会提出工作报告的事实"
     ] },
   fun npcSessionHeld workReportSubmitted =>
     { dutyApplies := npcSessionHeld
       violated := npcSessionHeld.and workReportSubmitted.not }⟩

-- `npcSessionHeld`：全国人民代表大会会议举行
-- `workReportSubmitted`：常务委员会已向全国人民代表大会提出工作报告

theorem art33_duty_iff (a b : FactStatus) :
    (art33AnnualReportDuty.expected a b).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> decide

theorem art33_duty_negated_iff (a b : FactStatus) :
    (art33AnnualReportDuty.expected a b).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> decide

theorem art33_duty_undetermined_iff (a b : FactStatus) :
    (art33AnnualReportDuty.expected a b).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> decide

theorem art33_violation_iff (a b : FactStatus) :
    (art33AnnualReportDuty.expected a b).violated = .established ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art33_violation_negated_iff (a b : FactStatus) :
    (art33AnnualReportDuty.expected a b).violated = .negated ↔
      a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art33_violation_undetermined_iff (a b : FactStatus) :
    (art33AnnualReportDuty.expected a b).violated = .undetermined ↔
      a ≠ .negated ∧ b ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art33_boundaries :
    (art33AnnualReportDuty.expected .established .negated).violated = .established ∧
      (art33AnnualReportDuty.expected .established .established).violated = .negated ∧
      (art33AnnualReportDuty.expected .established .undetermined).violated = .undetermined ∧
      (art33AnnualReportDuty.expected .negated .negated).dutyApplies = .negated := by
  decide

theorem art33_unknown_boundaries :
    (art33AnnualReportDuty.expected .undetermined .negated).violated = .undetermined ∧
      (art33AnnualReportDuty.expected .undetermined .established).violated = .negated ∧
      (art33AnnualReportDuty.expected .undetermined .undetermined).dutyApplies = .undetermined ∧
      (art33AnnualReportDuty.expected .negated .undetermined).violated = .negated ∧
      (art33AnnualReportDuty.expected .established .undetermined).violated = .undetermined := by
  decide

/-- 第41条：全国人民代表大会或者全国人民代表大会常务委员会可以组织对于特定问题的调查委员会 -/
@[legal_model] def art41InvestigationCommittee :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_006", "2021-03-12"⟩ 41 "1"
       "全国人民代表大会或者全国人民代表大会常务委员会可以组织对于特定问题的调查委员会。调查委员会的组织和工作，由全国人民代表大会或者全国人民代表大会常务委员会决定。"
     methods := [.literal]
     conclusion := "全国人民代表大会决定组织（`npcDecidesToOrganize`）或者全国人民代表大会常务委员会决定组织（`npcscDecidesToOrganize`）中任一方成立的，组织对于特定问题的调查委员会的状态（输出）成立；两方均明确否定的，状态否定；均未成立而有未定的，按强 Kleene 格为未定。"
     scopeNote := "只核第41条第1句全国人民代表大会或者全国人民代表大会常务委员会可以组织对于特定问题的调查委员会的主体资格。全国人民代表大会或者常务委员会是否作出组织决定以及'特定问题'的认定，由适用者核实后作为外部事实提供；'调查委员会的组织和工作，由全国人民代表大会或者全国人民代表大会常务委员会决定'以及调查委员会向全国人民代表大会会议提出调查报告等程序不在本模型范围。"
     externalFacts := [
       "全国人民代表大会决定组织调查委员会的事实",
       "全国人民代表大会常务委员会决定组织调查委员会的事实"
     ] },
   fun npcDecidesToOrganize npcscDecidesToOrganize =>
     npcDecidesToOrganize.or npcscDecidesToOrganize⟩

-- `npcDecidesToOrganize`：全国人民代表大会决定组织调查委员会
-- `npcscDecidesToOrganize`：全国人民代表大会常务委员会决定组织调查委员会

theorem art41_iff (a b : FactStatus) :
    art41InvestigationCommittee.expected a b = .established ↔
      a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art41_negated_iff (a b : FactStatus) :
    art41InvestigationCommittee.expected a b = .negated ↔
      a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art41_undetermined_iff (a b : FactStatus) :
    art41InvestigationCommittee.expected a b = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art41_boundaries :
    art41InvestigationCommittee.expected .established .negated = .established ∧
      art41InvestigationCommittee.expected .negated .established = .established ∧
      art41InvestigationCommittee.expected .negated .negated = .negated ∧
      art41InvestigationCommittee.expected .undetermined .negated = .undetermined ∧
      art41InvestigationCommittee.expected .established .undetermined = .established := by
  decide

theorem art41_unknown_boundaries :
    art41InvestigationCommittee.expected .undetermined .established = .established ∧
      art41InvestigationCommittee.expected .negated .undetermined = .undetermined ∧
      art41InvestigationCommittee.expected .undetermined .undetermined = .undetermined ∧
      art41InvestigationCommittee.expected .negated .negated = .negated ∧
      art41InvestigationCommittee.expected .undetermined .negated = .undetermined := by
  decide

/-- 第46条第2款：对代表提出的建议、批评和意见，有关机关、组织应当与代表联系沟通，充分听取意见，介绍有关情况，认真研究办理，及时予以答复 -/
@[legal_model] structure Art46ReplyOutcome where
  /-- 对代表建议、批评和意见的办理答复义务成立 -/
  dutyApplies : FactStatus
  /-- 未与代表联系沟通并及时予以答复 -/
  violated : FactStatus

@[legal_model] def art46ReplyDuty :
    LegalModel (FactStatus → FactStatus → Art46ReplyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_02_006", "2021-03-12"⟩ 46 "2"
       "对全国人民代表大会代表提出的建议、批评和意见，有关机关、组织应当与代表联系沟通，充分听取意见，介绍有关情况，认真研究办理，及时予以答复。"
     methods := [.literal]
     conclusion := "全国人民代表大会代表提出建议、批评和意见（`suggestionSubmitted`）时，有关机关、组织与代表联系沟通、认真研究办理并及时予以答复的义务（`dutyApplies`）成立；义务成立而未与代表联系沟通或者未认真研究办理并答复（`contactedAndHandled` 明确否定）的，违反（`violated`）成立；义务成立而是否办理答复未定时未定。"
     scopeNote := "只核第46条第2款有关机关、组织对全国人民代表大会代表提出的建议、批评和意见与代表联系沟通、认真研究办理并及时予以答复的义务，将'与代表联系沟通，充分听取意见，介绍有关情况，认真研究办理，及时予以答复'合并为一个外部事实：均已做到的填肯定，未做到的填否定，情况不明的填未定。第46条第1款由常务委员会办事机构交由有关机关、组织研究办理并负责答复的分办程序以及第46条第3款专门委员会和常务委员会办事机构的督促检查、年度报告和公开不在本模型范围。"
     externalFacts := [
       "全国人民代表大会代表提出建议、批评和意见的事实",
       "有关机关、组织已与代表联系沟通并认真研究办理、及时予以答复的事实"
     ] },
   fun suggestionSubmitted contactedAndHandled =>
     { dutyApplies := suggestionSubmitted
       violated := suggestionSubmitted.and contactedAndHandled.not }⟩

-- `suggestionSubmitted`：全国人民代表大会代表提出建议、批评和意见
-- `contactedAndHandled`：有关机关、组织已与代表联系沟通并认真研究办理、及时予以答复

theorem art46_duty_iff (a b : FactStatus) :
    (art46ReplyDuty.expected a b).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> decide

theorem art46_duty_negated_iff (a b : FactStatus) :
    (art46ReplyDuty.expected a b).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> decide

theorem art46_duty_undetermined_iff (a b : FactStatus) :
    (art46ReplyDuty.expected a b).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> decide

theorem art46_violation_iff (a b : FactStatus) :
    (art46ReplyDuty.expected a b).violated = .established ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art46_violation_negated_iff (a b : FactStatus) :
    (art46ReplyDuty.expected a b).violated = .negated ↔
      a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art46_violation_undetermined_iff (a b : FactStatus) :
    (art46ReplyDuty.expected a b).violated = .undetermined ↔
      a ≠ .negated ∧ b ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art46_boundaries :
    (art46ReplyDuty.expected .established .negated).violated = .established ∧
      (art46ReplyDuty.expected .established .established).violated = .negated ∧
      (art46ReplyDuty.expected .established .undetermined).violated = .undetermined ∧
      (art46ReplyDuty.expected .negated .negated).dutyApplies = .negated := by
  decide

theorem art46_unknown_boundaries :
    (art46ReplyDuty.expected .undetermined .negated).violated = .undetermined ∧
      (art46ReplyDuty.expected .undetermined .established).violated = .negated ∧
      (art46ReplyDuty.expected .undetermined .undetermined).dutyApplies = .undetermined ∧
      (art46ReplyDuty.expected .negated .undetermined).violated = .negated ∧
      (art46ReplyDuty.expected .established .undetermined).violated = .undetermined := by
  decide

/-- 第49条第1款：代表非经主席团许可（会议期间）或者非经常务委员会许可（闭会期间），不受逮捕或者刑事审判 -/
@[legal_model] def art49Permission :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_006", "2021-03-12"⟩ 49 "1"
       "全国人民代表大会代表非经全国人民代表大会主席团许可，在全国人民代表大会闭会期间非经全国人民代表大会常务委员会许可，不受逮捕或者刑事审判。"
     methods := [.literal]
     conclusion := "全国人民代表大会会议期间（`duringNPCSession`）经全国人民代表大会主席团许可（`presidiumPermits`），或者在全国人民代表大会闭会期间（`duringNPCSession` 明确否定）经全国人民代表大会常务委员会许可（`standingCommitteePermits`）的，对代表逮捕或者刑事审判的许可要件（输出）成立；会议期间未经主席团许可（即使经常务委员会许可），或者闭会期间未经常务委员会许可（即使经主席团许可）的，许可要件否定；许可情况未核定的，按强 Kleene 格为未定。"
     scopeNote := "只核第49条第1款代表非经许可不受逮捕或者刑事审判的许可机关：全国人民代表大会会议期间由全国人民代表大会主席团许可，全国人民代表大会闭会期间由全国人民代表大会常务委员会许可。是否处于全国人民代表大会会议期间、主席团是否许可、常务委员会是否许可，由适用者核实后作为外部事实提供；代表身份、逮捕或者刑事审判的具体情形以及许可程序不在本模型范围。第49条第2款代表因现行犯被拘留的报告义务另设 `art49DetentionReportDuty` 模型。"
     externalFacts := [
       "处于全国人民代表大会会议期间的事实",
       "全国人民代表大会主席团许可的事实",
       "全国人民代表大会常务委员会许可的事实"
     ] },
   fun duringNPCSession presidiumPermits standingCommitteePermits =>
     (duringNPCSession.and presidiumPermits).or
       (duringNPCSession.not.and standingCommitteePermits)⟩

-- `duringNPCSession`：全国人民代表大会会议期间
-- `presidiumPermits`：全国人民代表大会主席团许可
-- `standingCommitteePermits`：全国人民代表大会常务委员会许可

theorem art49_permission_iff (a b c : FactStatus) :
    art49Permission.expected a b c = .established ↔
      (a = .established ∧ b = .established) ∨
        (a = .negated ∧ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art49_permission_negated_iff (a b c : FactStatus) :
    art49Permission.expected a b c = .negated ↔
      (a = .established ∧ b = .negated) ∨
        (a = .negated ∧ c = .negated) ∨
          (b = .negated ∧ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art49_permission_undetermined_iff (a b c : FactStatus) :
    art49Permission.expected a b c = .undetermined ↔
      (a = .established ∧ b = .undetermined) ∨
        (a = .negated ∧ c = .undetermined) ∨
          (a = .undetermined ∧ ¬(b = .negated ∧ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art49_permission_boundaries :
    art49Permission.expected .established .established .negated = .established ∧
      art49Permission.expected .negated .negated .established = .established ∧
      art49Permission.expected .established .negated .established = .negated ∧
      art49Permission.expected .negated .established .negated = .negated ∧
      art49Permission.expected .established .undetermined .established = .undetermined := by
  decide

theorem art49_permission_unknown_boundaries :
    art49Permission.expected .negated .undetermined .undetermined = .undetermined ∧
      art49Permission.expected .undetermined .negated .negated = .negated ∧
      art49Permission.expected .undetermined .established .established = .undetermined ∧
      art49Permission.expected .established .undetermined .negated = .undetermined ∧
      art49Permission.expected .negated .undetermined .established = .established := by
  decide

/-- 第49条第2款：代表如果因为是现行犯被拘留，执行拘留的公安机关应当立即向主席团或者常务委员会报告 -/
@[legal_model] structure Art49DetentionReportOutcome where
  /-- 因现行犯被拘留时立即报告的义务成立 -/
  dutyApplies : FactStatus
  /-- 执行拘留的公安机关未立即向主席团或者常务委员会报告 -/
  violated : FactStatus

@[legal_model] def art49DetentionReportDuty :
    LegalModel (FactStatus → FactStatus → Art49DetentionReportOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_02_006", "2021-03-12"⟩ 49 "2"
       "全国人民代表大会代表如果因为是现行犯被拘留，执行拘留的公安机关应当立即向全国人民代表大会主席团或者全国人民代表大会常务委员会报告。"
     methods := [.literal]
     conclusion := "全国人民代表大会代表因为现行犯被拘留（`detainedAsFlagrantOffender`）时，执行拘留的公安机关立即向全国人民代表大会主席团或者全国人民代表大会常务委员会报告的义务（`dutyApplies`）成立；义务成立而未立即报告（`reportedImmediately` 明确否定）的，违反（`violated`）成立；义务成立而是否立即报告未定时未定。"
     scopeNote := "只核第49条第2款全国人民代表大会代表因现行犯被拘留时执行拘留的公安机关立即向全国人民代表大会主席团或者全国人民代表大会常务委员会报告的义务，将是否'立即'报告以及向主席团或者常务委员会报告合并为一个外部事实：已立即报告给法定机关的填肯定，未报告的填否定，情况不明的填未定。代表身份、现行犯的认定以及拘留措施本身是否合法不在本模型范围。第49条第1款许可机关另设 `art49Permission` 模型。"
     externalFacts := [
       "全国人民代表大会代表因为现行犯被拘留的事实",
       "执行拘留的公安机关已立即向全国人民代表大会主席团或者全国人民代表大会常务委员会报告的事实"
     ] },
   fun detainedAsFlagrantOffender reportedImmediately =>
     { dutyApplies := detainedAsFlagrantOffender
       violated := detainedAsFlagrantOffender.and reportedImmediately.not }⟩

-- `detainedAsFlagrantOffender`：全国人民代表大会代表因为现行犯被拘留
-- `reportedImmediately`：执行拘留的公安机关已立即向主席团或者常务委员会报告

theorem art49_detention_report_duty_iff (a b : FactStatus) :
    (art49DetentionReportDuty.expected a b).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> decide

theorem art49_detention_report_duty_negated_iff (a b : FactStatus) :
    (art49DetentionReportDuty.expected a b).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> decide

theorem art49_detention_report_duty_undetermined_iff (a b : FactStatus) :
    (art49DetentionReportDuty.expected a b).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> decide

theorem art49_detention_report_violation_iff (a b : FactStatus) :
    (art49DetentionReportDuty.expected a b).violated = .established ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art49_detention_report_violation_negated_iff (a b : FactStatus) :
    (art49DetentionReportDuty.expected a b).violated = .negated ↔
      a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art49_detention_report_violation_undetermined_iff (a b : FactStatus) :
    (art49DetentionReportDuty.expected a b).violated = .undetermined ↔
      a ≠ .negated ∧ b ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art49_detention_report_boundaries :
    (art49DetentionReportDuty.expected .established .negated).violated = .established ∧
      (art49DetentionReportDuty.expected .established .established).violated = .negated ∧
      (art49DetentionReportDuty.expected .established .undetermined).violated = .undetermined ∧
      (art49DetentionReportDuty.expected .negated .negated).dutyApplies = .negated := by
  decide

theorem art49_detention_report_unknown_boundaries :
    (art49DetentionReportDuty.expected .undetermined .negated).violated = .undetermined ∧
      (art49DetentionReportDuty.expected .undetermined .established).violated = .negated ∧
      (art49DetentionReportDuty.expected .undetermined .undetermined).dutyApplies = .undetermined ∧
      (art49DetentionReportDuty.expected .negated .undetermined).violated = .negated ∧
      (art49DetentionReportDuty.expected .established .undetermined).violated = .undetermined := by
  decide

end CnLaw.Semantics.Constitutional.NPCOrganization.OrganizationLaw
