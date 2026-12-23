import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国全国人民代表大会和地方各级人民代表大会代表法》第二章：会期工作、选举表决与罢免调查

版本：2025年3月11日第四次修正，2025年3月12日施行（全国目录编号 `cn_02_023`）。

## 已建模条款与阅读导航
本模块建模第二章中尚未覆盖的全部 9 条（第14、16、17、18、19、21、22、23、24条；第13、15、20条由既有 `Deputies.Duties` 维护，本模块不重复登记）：
- **第14条（第1—4款）**：代表团组成义务的层级不对称（县级以上必设 vs. 乡镇“根据实际需要，可以”）、会议审议参加义务、受推选或邀请列席主席团/专委会会议、围绕议题与遵守议事规则。
- **第16条**：全国人大代表专属的依照宪法程序提出修宪议案权（明确排除地方各级代表）。
- **第17条（第1—6款）与第23条**：三级选举提名与提意见权限矩阵、候选人选票四种操作（赞成、反对、弃权及**仅反对时可另选他人**）与第23条一般表决（仅赞成、反对、弃权、无另选他人）的精确不对称定理。
- **第18条（第1—2款）**：全国人大代表参加决定国务院组成人员与中央军委副主席/委员人选；县级以上代表表决通过本级专委会组成人员人选。
- **第19条**：审议议案和报告期间的询问权及本级有关国家机关派负责人或负责人员回答义务。
- **第21条（第1—4款）**：三级罢免案对象清单矩阵及必须写明罢免理由的形式要件。
- **第22条**：县级以上代表专属提议组织特定问题调查委员会权（明确排除乡镇代表）。
- **第24条**：会期提出建议、批评和意见的权利及明确具体、注重反映实际情况与问题的实质标准。
-/

namespace CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.DeputiesSessionWork

open CnLaw
open CnLaw.Organization

/-! ## 会期三级人大层级 -/

/-- 第二章条文（第14、16、17、18、21、22条）区分的三类人大层级。 -/
@[legal_model, legal_non_action] inductive SessionLevel where
  | national
  | localCountyPlus
  | township
  deriving DecidableEq, Repr

@[legal_model] def sessionLevelNpc : LegalModel (List SessionLevel) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 16) "1"
       "全国人民代表大会代表，有权依照宪法规定的程序向全国人民代表大会提出修改宪法的议案。"
     methods := [.literal]
     conclusion := "第16条主体限于全国人民代表大会代表。"
     scopeNote := "不含地方各级人民代表大会代表。" },
   [.national]⟩

@[legal_model] def sessionLevelNpcMapping : LegalModel.EnumerationMapping sessionLevelNpc where
  entries := [("全国人民代表大会代表", [.national])]

@[legal_model] def sessionLevelLocalPair : LegalModel (List SessionLevel) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 14) "1"
       "县级以上的各级人民代表大会代表按照选举单位、行政区域等组成代表团。乡、民族乡、镇的人民代表大会代表根据实际需要，可以组成代表团。"
     methods := [.literal]
     conclusion := "第14条第1款在代表团组成上区分县级以上各级与乡、民族乡、镇。"
     scopeNote := "县级以上地方与全国均适用县级以上规定。" },
   [.localCountyPlus, .township]⟩

@[legal_model] def sessionLevelLocalPairMapping : LegalModel.EnumerationMapping sessionLevelLocalPair where
  entries := [
    ("县级以上的各级人民代表大会代表", [.localCountyPlus]),
    ("乡、民族乡、镇的人民代表大会代表", [.township])]

@[legal_auxiliary "判断会期层级是否属于县级以上"]
def SessionLevel.isCountyPlus : SessionLevel → Bool
  | .national | .localCountyPlus => true
  | .township => false

/-! ## 第14条：代表团组成、会议审议与发言纪律 -/

/-- 第14条明列的代表应参加的三类会议形式。 -/
@[legal_model, legal_non_action] inductive SessionForum where
  | plenary
  | delegationPlenary
  | groupMeeting
  deriving DecidableEq, Repr

@[legal_model] def art14ForumList : LegalModel (List SessionForum) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 14) "2"
       "代表根据大会主席团、代表团的组织和安排，参加大会全体会议、代表团全体会议、小组会议，审议列入会议议程的各项议案、报告和其他议题。"
     methods := [.literal]
     conclusion := "代表依主席团、代表团安排参加大会全体会议、代表团全体会议、小组会议三类会议。"
     scopeNote := "列席主席团会议与专门委员会会议另依第3款须经推选或者受邀请。" },
   [.plenary, .delegationPlenary, .groupMeeting]⟩

@[legal_model] def art14ForumMapping : LegalModel.EnumerationMapping art14ForumList where
  entries := [
    ("大会全体会议", [.plenary]),
    ("代表团全体会议", [.delegationPlenary]),
    ("小组会议", [.groupMeeting])]

/-- 第14条会期组织与参会核验事实。 -/
@[legal_model] structure Art14Facts where
  level : SessionLevel
  actualNeedForTownshipDelegation : FactStatus
  delegationFormed : FactStatus
  attendedArrangedForum : FactStatus
  electedOrInvitedToPresidiumOrCommittee : FactStatus
  onTopicAndFollowsRules : FactStatus
  deriving DecidableEq, Repr

/-- 第14条综合核验：返回 `(代表团组成合规, 参会及议事纪律合规, 可列席主席团或专委会会议)`。
县级以上必须组成代表团；乡镇仅在具备实际需要时可以组成，未组成不构成违法。 -/
@[legal_model] def art14SessionParticipation :
    LegalModel (Art14Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 14) "1"
       "县级以上的各级人民代表大会代表按照选举单位、行政区域等组成代表团。乡、民族乡、镇的人民代表大会代表根据实际需要，可以组成代表团。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 14) "2"
          "代表根据大会主席团、代表团的组织和安排，参加大会全体会议、代表团全体会议、小组会议，审议列入会议议程的各项议案、报告和其他议题。",
        .relatedProvision, "第2款规定按安排参加三类会议审议。"⟩,
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 14) "3"
          "代表可以被推选或者受邀请列席主席团会议、专门委员会会议，发表意见。",
        .relatedProvision, "第3款规定列席主席团和专门委员会会议须经推选或邀请。"⟩,
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 14) "4"
          "代表应当围绕会议议题发表意见，遵守议事规则。",
        .relatedProvision, "第4款规定围绕议题发言并遵守议事规则。"⟩]
     conclusion := "县级以上组成代表团为法定常态要求，乡镇为视实际需要的裁量许可；列席主席团或专委会会议须经推选或邀请，发言须围绕议题并遵守议事规则。"
     scopeNote := "不替代第13条请假与第62条缺席计次规则。"
     externalFacts := ["人大层级、乡镇是否存在实际需要、代表团是否组成、参会情况、是否受推选或邀请、是否遵守议事规则。"] },
   fun f =>
     let delegationOk :=
       if f.level.isCountyPlus then f.delegationFormed
       else f.delegationFormed.not.or f.actualNeedForTownshipDelegation
     let disciplineOk := f.attendedArrangedForum.and f.onTopicAndFollowsRules
     (delegationOk, disciplineOk, f.electedOrInvitedToPresidiumOrCommittee)⟩

theorem art14_delegation_asymmetry (need att inv disc : FactStatus) :
    (art14SessionParticipation.expected ⟨.localCountyPlus, need, .negated, att, inv, disc⟩).1 = .negated ∧
    (art14SessionParticipation.expected ⟨.township, need, .negated, att, inv, disc⟩).1 = .established := by
  exact ⟨rfl, rfl⟩

theorem art14_discipline_iff (f : Art14Facts) :
    (art14SessionParticipation.expected f).2.1 = .established ↔
      f.attendedArrangedForum = .established ∧ f.onTopicAndFollowsRules = .established := by
  rcases f with ⟨l, n, d, a, i, r⟩
  cases a <;> cases r <;> simp [art14SessionParticipation, FactStatus.and]

theorem art14_session_participation_complete (f : Art14Facts) :
    art14SessionParticipation.expected f =
      (if f.level.isCountyPlus then f.delegationFormed
       else f.delegationFormed.not.or f.actualNeedForTownshipDelegation,
       f.attendedArrangedForum.and f.onTopicAndFollowsRules,
       f.electedOrInvitedToPresidiumOrCommittee) := by
  rfl

/-! ## 第16条：全国人大代表专属修宪议案权 -/

/-- 第16条：仅全国人大代表有权依照宪法规定程序向全国人大提出修改宪法的议案。 -/
@[legal_model] def art16ConstitutionalAmendment :
    LegalModel (SessionLevel → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 16) "1"
       "全国人民代表大会代表，有权依照宪法规定的程序向全国人民代表大会提出修改宪法的议案。"
     methods := [.literal]
     conclusion := "提出修改宪法议案的主体严格限于全国人大代表，且须遵守宪法规定的程序并向全国人大提出。"
     scopeNote := "地方各级人大代表不享有本条修宪提案权；具体五分之一以上全国人大代表提议门槛由宪法第64条规定。"
     externalFacts := ["代表层级、是否符合宪法规定的提议程序、是否向全国人大提出。"] },
   fun level constitutionalProcedure toNpc =>
     match level with
     | .national => constitutionalProcedure.and toNpc
     | .localCountyPlus | .township => .negated⟩

theorem art16_npc_exclusive_iff (l : SessionLevel) (p t : FactStatus) :
    art16ConstitutionalAmendment.expected l p t = .established ↔
      l = .national ∧ p = .established ∧ t = .established := by
  cases l <;> cases p <;> cases t <;> decide

/-! ## 第17条、第18条与第23条：选举提名权、选票另选他人规则与一般表决不对称 -/

/-- 第17条第6款与第23条涉及的投票/表决意思表示类别。 -/
@[legal_model, legal_non_action] inductive BallotChoice where
  | approve
  | oppose
  | abstain
  deriving DecidableEq, Repr

@[legal_model] def art17BallotChoiceList : LegalModel (List BallotChoice) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 17) "6"
       "代表对确定的候选人，可以投赞成票，可以投反对票，也可以投弃权票；表示反对的，可以另选他人。"
     methods := [.literal]
     conclusion := "选举中对确定候选人的基本票种分为赞成票、反对票、弃权票三类。"
     scopeNote := "是否可附加另选他人见 `art17ElectionBallotValid`。" },
   [.approve, .oppose, .abstain]⟩

@[legal_model] def art17BallotChoiceMapping : LegalModel.EnumerationMapping art17BallotChoiceList where
  entries := [
    ("投赞成票", [.approve]),
    ("投反对票", [.oppose]),
    ("投弃权票", [.abstain])]

/-- 第17条第2—5款与第18条涉及的选举与决定/表决对象类别。 -/
@[legal_model, legal_non_action] inductive ElectionTarget where
  | npcPresidiumNominees
  | localCountyPlusOfficesAndHigherDeputies
  | townshipChairAndGovLeaders
  | sameLevelPresidium
  | stateCouncilAndCmcMembers
  | specialCommitteeMembers
  deriving DecidableEq, Repr

@[legal_model] def art17TargetNpc : LegalModel (List ElectionTarget) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 17) "2"
       "全国人民代表大会代表有权对主席团提名的全国人民代表大会常务委员会组成人员的人选，中华人民共和国主席、副主席的人选，中央军事委员会主席的人选，国家监察委员会主任的人选，最高人民法院院长和最高人民检察院检察长的人选，全国人民代表大会各专门委员会的人选，提出意见。"
     methods := [.literal]
     conclusion := "全国人大代表对主席团提名的国家机关领导人选与专门委员会人选享有提出意见权。"
     scopeNote := "本款仅明文赋予提出意见权，不包含代表联名另提该批人选。" },
   [.npcPresidiumNominees]⟩

@[legal_model] def art17TargetNpcMapping : LegalModel.EnumerationMapping art17TargetNpc where
  entries := [("主席团提名的全国人民代表大会常务委员会组成人员的人选", [.npcPresidiumNominees])]

@[legal_model] def art17TargetLocal : LegalModel (List ElectionTarget) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 17) "3"
       "县级以上的地方各级人民代表大会代表有权依照法律规定的程序提出本级人民代表大会常务委员会的组成人员、人民政府领导人员、监察委员会主任、人民法院院长、人民检察院检察长以及上一级人民代表大会代表的人选，并有权对本级人民代表大会主席团和代表依法提出的人选提出意见。"
     methods := [.literal]
     conclusion := "县级以上地方代表对本级常委会组成人员、政府领导人、监委主任、法院院长、检察院检察长及上一级人大代表人选同时享有依法提名权与提意见权。"
     scopeNote := "具体联名提名人数依《地方组织法》《选举法》核定。" },
   [.localCountyPlusOfficesAndHigherDeputies]⟩

@[legal_model] def art17TargetLocalMapping : LegalModel.EnumerationMapping art17TargetLocal where
  entries := [("本级人民代表大会常务委员会的组成人员",
    [.localCountyPlusOfficesAndHigherDeputies])]

@[legal_model] def art17TargetTownship : LegalModel (List ElectionTarget) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 17) "4"
       "乡、民族乡、镇的人民代表大会代表有权依照法律规定的程序提出本级人民代表大会主席、副主席和人民政府领导人员的人选，并有权对本级人民代表大会主席团和代表依法提出的上述人员的人选提出意见。"
     methods := [.literal]
     conclusion := "乡镇代表对本级人大主席、副主席和人民政府领导人员人选享有依法提名权与提意见权。"
     scopeNote := "乡镇不设常委会、监委、法院、检察院，故对象仅限上述人员。" },
   [.townshipChairAndGovLeaders]⟩

@[legal_model] def art17TargetTownshipMapping : LegalModel.EnumerationMapping art17TargetTownship where
  entries := [("本级人民代表大会主席、副主席和人民政府领导人员的人选", [.townshipChairAndGovLeaders])]

@[legal_model] def art17TargetPresidium : LegalModel (List ElectionTarget) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 17) "5"
       "各级人民代表大会代表有权对本级人民代表大会主席团的人选，提出意见。"
     methods := [.literal]
     conclusion := "全部层级代表均对本级人大主席团人选享有提意见权。"
     scopeNote := "仅限本级主席团人选。" },
   [.sameLevelPresidium]⟩

@[legal_model] def art17TargetPresidiumMapping : LegalModel.EnumerationMapping art17TargetPresidium where
  entries := [("本级人民代表大会主席团的人选", [.sameLevelPresidium])]

@[legal_model] def art18TargetStateCouncil : LegalModel (List ElectionTarget) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 18) "1"
       "全国人民代表大会代表参加决定国务院组成人员和中央军事委员会副主席、委员的人选。"
     methods := [.literal]
     conclusion := "全国人大代表参加决定国务院组成人员和中央军事委员会副主席、委员人选。"
     scopeNote := "仅全国人大代表适用。" },
   [.stateCouncilAndCmcMembers]⟩

@[legal_model] def art18TargetStateCouncilMapping : LegalModel.EnumerationMapping art18TargetStateCouncil where
  entries := [("国务院组成人员和中央军事委员会副主席、委员的人选", [.stateCouncilAndCmcMembers])]

@[legal_model] def art18TargetSpecialCommittee : LegalModel (List ElectionTarget) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 18) "2"
       "县级以上的各级人民代表大会代表参加表决通过本级人民代表大会各专门委员会组成人员的人选。"
     methods := [.literal]
     conclusion := "县级以上各级人大代表参加表决通过本级人大各专门委员会组成人员人选。"
     scopeNote := "乡镇人大不设专门委员会，不适用本款。" },
   [.specialCommitteeMembers]⟩

@[legal_model] def art18TargetSpecialCommitteeMapping : LegalModel.EnumerationMapping art18TargetSpecialCommittee where
  entries := [("本级人民代表大会各专门委员会组成人员的人选", [.specialCommitteeMembers])]

/-- 第17条第1—5款选举提名与提意见权限：返回 `(有权依法提出人选, 有权提出意见)`。 -/
@[legal_model] def art17ElectionParticipation :
    LegalModel (SessionLevel → ElectionTarget → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 17) "1"
       "代表参加本级人民代表大会的各项选举。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨art17TargetNpc.reading.source, .relatedProvision, "第2款规定全国人大代表对主席团提名名单提意见。"⟩,
       ⟨art17TargetLocal.reading.source, .relatedProvision, "第3款规定县级以上地方代表提名与提意见。"⟩,
       ⟨art17TargetTownship.reading.source, .relatedProvision, "第4款规定乡镇代表提名与提意见。"⟩,
       ⟨art17TargetPresidium.reading.source, .relatedProvision, "第5款规定各级代表对本级主席团人选提意见。"⟩]
     conclusion := "全国人大代表对第2款主席团提名名单享有提意见权（未在本款赋予代表另行提名权）；县级以上地方与乡镇代表按对应本级对象同时享有依法提名权和提意见权；各级代表均对本级主席团人选享有提意见权。"
     scopeNote := "仅比较第17条第2—5款的明示提名与提意见权限分配。"
     externalFacts := ["代表层级、选举对象及提名是否遵循法定程序。"] },
   fun level target followsLawProcedure =>
     match level, target with
     | .national, .npcPresidiumNominees => (.negated, .established)
     | .localCountyPlus, .localCountyPlusOfficesAndHigherDeputies => (followsLawProcedure, .established)
     | .township, .townshipChairAndGovLeaders => (followsLawProcedure, .established)
     | _, .sameLevelPresidium => (.negated, .established)
     | _, _ => (.negated, .negated)⟩

theorem art17_nomination_asymmetry (p : FactStatus) :
    art17ElectionParticipation.expected .national .npcPresidiumNominees p = (.negated, .established) ∧
    art17ElectionParticipation.expected .localCountyPlus .localCountyPlusOfficesAndHigherDeputies .established =
      (.established, .established) ∧
    art17ElectionParticipation.expected .township .townshipChairAndGovLeaders .established =
      (.established, .established) := by
  exact ⟨rfl, rfl, rfl⟩

theorem art17_election_participation_complete (l : SessionLevel) (t : ElectionTarget) (p : FactStatus) :
    art17ElectionParticipation.expected l t p =
      match l, t with
      | .national, .npcPresidiumNominees => (.negated, .established)
      | .localCountyPlus, .localCountyPlusOfficesAndHigherDeputies => (p, .established)
      | .township, .townshipChairAndGovLeaders => (p, .established)
      | _, .sameLevelPresidium => (.negated, .established)
      | _, _ => (.negated, .negated) := by
  cases l <;> cases t <;> rfl

/-- 第17条第6款：选举选票中“另选他人”的精确法定边界——仅在投反对票时允许另选他人；
投赞成票或弃权票时附带另选他人不符合本款规定。 -/
@[legal_model] def art17ElectionBallotValid : LegalModel (BallotChoice → Bool → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 17) "6"
       "代表对确定的候选人，可以投赞成票，可以投反对票，也可以投弃权票；表示反对的，可以另选他人。"
     methods := [.literal]
     conclusion := "代表对确定候选人可投赞成、反对或弃权票；另选他人严格以“表示反对的”为前提条件，赞成或弃权均不得另选他人。"
     scopeNote := "仅核单名候选人项上的票种与另选他人组合，不替代《选举法》总票数超额废票规则。"
     externalFacts := ["代表对确定候选人的投票选项及是否另选他人。"] },
   fun choice writeInOther =>
     if writeInOther then decide (choice = .oppose) else true⟩

/-- 第18条第1—2款：参加决定国务院/中央军委人选（限全国人大代表）与表决通过本级专委会人选（限县级以上代表）。 -/
@[legal_model] def art18DecisionAndApproval :
    LegalModel (SessionLevel → ElectionTarget → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 18) "1"
       "全国人民代表大会代表参加决定国务院组成人员和中央军事委员会副主席、委员的人选。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨art18TargetSpecialCommittee.reading.source, .relatedProvision, "第2款规定县级以上代表表决通过本级专委会人选。"⟩]
     conclusion := "决定国务院及中央军委副主席、委员人选专属于全国人大代表；表决通过本级专门委员会人选限于县级以上各级代表，乡镇不适用。"
     scopeNote := "仅核主体层级与人事对象的法定匹配。"
     externalFacts := ["代表所属层级及所涉人事议题类别。"] },
   fun level target =>
     match level, target with
     | .national, .stateCouncilAndCmcMembers => .established
     | .national, .specialCommitteeMembers => .established
     | .localCountyPlus, .specialCommitteeMembers => .established
     | _, _ => .negated⟩

theorem art18_competence_iff (l : SessionLevel) (t : ElectionTarget) :
    art18DecisionAndApproval.expected l t = .established ↔
      (l = .national ∧ t = .stateCouncilAndCmcMembers) ∨
      ((l = .national ∨ l = .localCountyPlus) ∧ t = .specialCommitteeMembers) := by
  cases l <;> cases t <;> decide

/-- 第23条：一般议案/报告表决中，代表仅可表示赞成、反对或弃权，不存在“另选他人”选项。 -/
@[legal_model] def art23GeneralVoteValid : LegalModel (BallotChoice → Bool → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 23) "1"
       "代表参加本级人民代表大会表决，可以表示赞成，可以表示反对，也可以表示弃权。"
     methods := [.literal]
     conclusion := "一般表决只允许赞成、反对、弃权三种表示，不设另选他人路径。"
     scopeNote := "仅核表决表示方式，不涉及通过票数比例。" },
   fun _ writeInOther => !writeInOther⟩

/-- 第17条第6款 3×2 全组合边界定理：
1. 三种票（赞成、反对、弃权）不另选他人时一律合法；
2. 另选他人严格以投反对票为前提，赞成或弃权均不得另选他人。 -/
theorem art17_election_ballot_complete (c : BallotChoice) (w : Bool) :
    (art17ElectionBallotValid.expected c w = true ↔ w = false ∨ c = .oppose) ∧
    art17ElectionBallotValid.expected .approve false = true ∧
    art17ElectionBallotValid.expected .oppose false = true ∧
    art17ElectionBallotValid.expected .abstain false = true ∧
    art17ElectionBallotValid.expected .approve true = false ∧
    art17ElectionBallotValid.expected .oppose true = true ∧
    art17ElectionBallotValid.expected .abstain true = false := by
  cases c <;> cases w <;> decide

/-- 选举与一般表决核心边界定理：
1. 选举中不另选时三票皆合法，另选他人当且仅当表示反对；
2. 表示反对并另选他人在第17条第6款选举中合法，但在第23条一般表决中不合法。 -/
theorem art23_general_vote_no_writein (c : BallotChoice) (w : Bool) :
    art23GeneralVoteValid.expected c w = true ↔ w = false := by
  cases c <;> cases w <;> decide

theorem art17_vs_art23_writein_boundary (c : BallotChoice) (w : Bool) :
    (art17ElectionBallotValid.expected c w = true ↔ w = false ∨ c = .oppose) ∧
    (art17ElectionBallotValid.expected c true = true ↔ c = .oppose) ∧
    art17ElectionBallotValid.expected c false = true ∧
    art23GeneralVoteValid.expected c true = false ∧
    art17ElectionBallotValid.expected .oppose true = true := by
  cases c <;> cases w <;> decide

/-! ## 第19条：审议期间询问与机关答复义务 -/

/-- 第19条询问核验：代表在审议议案和报告时向本级有关国家机关提出询问，有关机关须派负责人或负责人员回答。 -/
@[legal_model] structure Art19InquiryFacts where
  duringBillOrReportDeliberation : FactStatus
  sameLevelRelevantOrgan : FactStatus
  inquiryRaised : FactStatus
  answeredByHeadOrResponsibleOfficial : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19DeliberationInquiry :
    LegalModel (Art19InquiryFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 19) "1"
       "代表在审议议案和报告时，可以向本级有关国家机关提出询问。有关国家机关应当派负责人或者负责人员回答询问。"
     methods := [.literal]
     conclusion := "在审议议案和报告期间向本级有关国家机关提出询问后，该机关负有派负责人或者负责人员回答的义务；第一项为触发答复义务，第二项为义务履行状态。"
     scopeNote := "区别于第20条须书面联名提出的质询案，本条不设联名人数门槛。"
     externalFacts := ["是否处于审议议案和报告期间、对象是否为本级有关国家机关、是否已提问、是否由负责人或负责人员回答。"] },
   fun f =>
     let dutyTriggered := FactStatus.all [f.duringBillOrReportDeliberation, f.sameLevelRelevantOrgan, f.inquiryRaised]
     let compliant := dutyTriggered.not.or f.answeredByHeadOrResponsibleOfficial
     (dutyTriggered, compliant)⟩

theorem art19_inquiry_duty_iff (f : Art19InquiryFacts) :
    ((art19DeliberationInquiry.expected f).1 = .established ↔
      f.duringBillOrReportDeliberation = .established ∧
      f.sameLevelRelevantOrgan = .established ∧
      f.inquiryRaised = .established) ∧
    ((art19DeliberationInquiry.expected f).2 = .established ↔
      f.duringBillOrReportDeliberation = .negated ∨
      f.sameLevelRelevantOrgan = .negated ∨
      f.inquiryRaised = .negated ∨
      f.answeredByHeadOrResponsibleOfficial = .established) := by
  rcases f with ⟨d, s, i, a⟩
  cases d <;> cases s <;> cases i <;> cases a <;> decide

/-! ## 第21条：三级罢免案对象清单与理由要件 -/

/-- 第21条第1—3款明列的罢免案对象类别。 -/
@[legal_model, legal_non_action] inductive RecallTarget where
  | npcScMembers
  | prcPresidentOrVp
  | stateCouncilMembers
  | cmcMembers
  | nationalSupervisoryDirector
  | spcPresident
  | sppProcuratorGeneral
  | localScMembers
  | localGovMembers
  | localSupervisoryDirector
  | localCourtPresident
  | localProcuratorGeneral
  | townshipCongressChairOrVice
  | townshipGovLeaders
  deriving DecidableEq, Repr

@[legal_model] def art21NpcTargets : LegalModel (List RecallTarget) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 21) "1"
       "全国人民代表大会代表有权依照法律规定的程序提出对全国人民代表大会常务委员会组成人员，中华人民共和国主席、副主席，国务院组成人员，中央军事委员会组成人员，国家监察委员会主任，最高人民法院院长，最高人民检察院检察长的罢免案。"
     methods := [.literal]
     conclusion := "全国人大罢免案对象涵盖七类最高国家机关组成人员或领导人。"
     scopeNote := "不含地方国家机关人员。" },
   [.npcScMembers, .prcPresidentOrVp, .stateCouncilMembers, .cmcMembers,
    .nationalSupervisoryDirector, .spcPresident, .sppProcuratorGeneral]⟩

@[legal_model] def art21NpcTargetMapping : LegalModel.EnumerationMapping art21NpcTargets where
  entries := [
    ("全国人民代表大会常务委员会组成人员", [.npcScMembers]),
    ("中华人民共和国主席、副主席", [.prcPresidentOrVp]),
    ("国务院组成人员", [.stateCouncilMembers]),
    ("中央军事委员会组成人员", [.cmcMembers]),
    ("国家监察委员会主任", [.nationalSupervisoryDirector]),
    ("最高人民法院院长", [.spcPresident]),
    ("最高人民检察院检察长", [.sppProcuratorGeneral])]

@[legal_model] def art21LocalTargets : LegalModel (List RecallTarget) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 21) "2"
       "县级以上的地方各级人民代表大会代表有权依照法律规定的程序提出对本级人民代表大会常务委员会组成人员，人民政府组成人员，监察委员会主任，人民法院院长，人民检察院检察长的罢免案。"
     methods := [.literal]
     conclusion := "县级以上地方罢免案对象涵盖五类本级国家机关组成人员或领导人。"
     scopeNote := "仅限本级机关。" },
   [.localScMembers, .localGovMembers, .localSupervisoryDirector,
    .localCourtPresident, .localProcuratorGeneral]⟩

@[legal_model] def art21LocalTargetMapping : LegalModel.EnumerationMapping art21LocalTargets where
  entries := [
    ("本级人民代表大会常务委员会组成人员", [.localScMembers]),
    ("人民政府组成人员", [.localGovMembers]),
    ("监察委员会主任", [.localSupervisoryDirector]),
    ("人民法院院长", [.localCourtPresident]),
    ("人民检察院检察长", [.localProcuratorGeneral])]

@[legal_model] def art21TownshipTargets : LegalModel (List RecallTarget) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 21) "3"
       "乡、民族乡、镇的人民代表大会代表有权依照法律规定的程序提出对本级人民代表大会主席、副主席和人民政府领导人员的罢免案。"
     methods := [.literal]
     conclusion := "乡镇罢免案对象限于本级人大主席、副主席和人民政府领导人员两类。"
     scopeNote := "乡镇不设常委会、监委、法院与检察院。" },
   [.townshipCongressChairOrVice, .townshipGovLeaders]⟩

@[legal_model] def art21TownshipTargetMapping : LegalModel.EnumerationMapping art21TownshipTargets where
  entries := [
    ("本级人民代表大会主席、副主席", [.townshipCongressChairOrVice]),
    ("人民政府领导人员", [.townshipGovLeaders])]

/-- 第21条第1—4款罢免案核验：须主体层级与罢免对象匹配、符合法定提出程序，且符合第4款“应当写明罢免的理由”。 -/
@[legal_model] def art21RecallMotion :
    LegalModel (SessionLevel → RecallTarget → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 21) "4"
       "罢免案应当写明罢免的理由。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨art21NpcTargets.reading.source, .relatedProvision, "第1款确定全国人大罢免案对象范围。"⟩,
       ⟨art21LocalTargets.reading.source, .relatedProvision, "第2款确定县级以上地方罢免案对象范围。"⟩,
       ⟨art21TownshipTargets.reading.source, .relatedProvision, "第3款确定乡镇罢免案对象范围。"⟩]
     conclusion := "罢免案须同时满足对应层级法定对象范围、依法定程序提出以及写明罢免理由三项要件。"
     scopeNote := "联名人数阈值依《全国人大组织法》《地方组织法》另核。"
     externalFacts := ["代表层级、罢免对象、是否符合法定提出程序、是否写明罢免理由。"] },
   fun level target statutoryProcedure statesReasons =>
     let targetOk :=
       match level with
       | .national => art21NpcTargets.expected.contains target
       | .localCountyPlus => art21LocalTargets.expected.contains target
       | .township => art21TownshipTargets.expected.contains target
     if targetOk then statutoryProcedure.and statesReasons else .negated⟩

theorem art21_missing_reasons_fails (l : SessionLevel) (t : RecallTarget) (p : FactStatus) :
    art21RecallMotion.expected l t p .negated = .negated := by
  cases l <;> cases t <;> cases p <;> decide

theorem art21_township_scope_iff (t : RecallTarget) (p r : FactStatus) :
    art21RecallMotion.expected .township t p r = .established ↔
      (t = .townshipCongressChairOrVice ∨ t = .townshipGovLeaders) ∧
      p = .established ∧ r = .established := by
  cases t <;> cases p <;> cases r <;> decide

theorem art21_recall_motion_complete_iff (l : SessionLevel) (t : RecallTarget) (p r : FactStatus) :
    art21RecallMotion.expected l t p r = .established ↔
      ((match l with
        | .national => art21NpcTargets.expected.contains t
        | .localCountyPlus => art21LocalTargets.expected.contains t
        | .township => art21TownshipTargets.expected.contains t) = true) ∧
      p = .established ∧ r = .established := by
  cases l <;> cases t <;> cases p <;> cases r <;> decide

/-! ## 第22条与第24条：特定问题调查委员会提议权与会期建议批评意见 -/

/-- 第22条：提议组织关于特定问题的调查委员会，仅限于县级以上的各级人民代表大会代表。 -/
@[legal_model] def art22SpecialInquiryProposal :
    LegalModel (SessionLevel → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 22) "1"
       "县级以上的各级人民代表大会代表有权依法提议组织关于特定问题的调查委员会。"
     methods := [.literal]
     conclusion := "县级以上（含全国与县级以上地方）代表依法享有提议组织特定问题调查委员会权，乡镇代表不享有该项权限。"
     scopeNote := "联名门槛与决定程序依组织法另核。"
     externalFacts := ["代表层级及是否依法定程序提议。"] },
   fun level followsLaw => if level.isCountyPlus then followsLaw else .negated⟩

theorem art22_inquiry_county_plus_iff (l : SessionLevel) (p : FactStatus) :
    art22SpecialInquiryProposal.expected l p = .established ↔
      l ≠ .township ∧ p = .established := by
  cases l <;> cases p <;> decide

/-- 第24条会期建议、批评和意见核验事实。 -/
@[legal_model] structure Art24SuggestionFacts where
  toSameLevelCongress : FactStatus
  clearAndSpecific : FactStatus
  reflectsActualConditionsAndProblems : FactStatus
  deriving DecidableEq, Repr

/-- 第24条：代表有权向本级人大提出建议、批评和意见，且应当明确具体、注重反映实际情况和问题。 -/
@[legal_model] def art24SessionSuggestion : LegalModel (Art24SuggestionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 24) "1"
       "代表有权向本级人民代表大会提出对各方面工作的建议、批评和意见。建议、批评和意见应当明确具体，注重反映实际情况和问题。"
     methods := [.literal]
     conclusion := "会期建议、批评和意见须向本级人大提出，并满足明确具体、注重反映实际情况和问题的质量要求。"
     scopeNote := "交办和答复期限见第四章第51条。"
     externalFacts := ["是否向本级人大提出、内容是否明确具体、是否注重反映实际情况和问题。"] },
   fun f => FactStatus.all [f.toSameLevelCongress, f.clearAndSpecific, f.reflectsActualConditionsAndProblems]⟩

theorem art24_suggestion_iff (f : Art24SuggestionFacts) :
    art24SessionSuggestion.expected f = .established ↔
      f.toSameLevelCongress = .established ∧
      f.clearAndSpecific = .established ∧
      f.reflectsActualConditionsAndProblems = .established := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

-- 回归检验
example : art16ConstitutionalAmendment.expected .localCountyPlus .established .established = .negated := by decide
example : art17ElectionBallotValid.expected .approve false = true := by decide
example : art17ElectionBallotValid.expected .oppose false = true := by decide
example : art17ElectionBallotValid.expected .abstain false = true := by decide
example : art17ElectionBallotValid.expected .approve true = false := by decide
example : art17ElectionBallotValid.expected .abstain true = false := by decide
example : art17ElectionBallotValid.expected .oppose true = true := by decide
example : art21RecallMotion.expected .national .stateCouncilMembers .established .established = .established := by decide
example : art22SpecialInquiryProposal.expected .township .established = .negated := by decide

end CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.DeputiesSessionWork
