import CnLaw.Semantics.CivilCommercial.Company.Part1Common

/-!
# 《中华人民共和国公司法》第三章第二节有限责任公司的组织机构（第 58–83 条）

正式法名：《中华人民共和国公司法》（2023 年 12 月 29 日第二次修订，2024 年 7 月 1 日施行，
法律编号 `cn_03_007`，版别键 `2023-12-29`）。

## 模块范围与阅读导航
本模块完整建模第三章第二节全部 **26 条**（第 58–83 条）：
- 第 58–66 条：股东会权力机构地位、九项职权/授权发债/书面一致决定、一人有限公司不设股东会、首次股东会、定期与临时会议（1/10 表决权、1/3 董事、监事会）、三级召集主持顺位、15 日前通知（含精确公历日距双候选分歧）、表决权比例及过半数/三分之二以上双重表决门槛；
- 第 67–75 条：董事会职权与章程限权不对抗善意相对人、≥3 名董事与 300 名职工代表董事门槛、审计委员会替代监事会、3 年任期/辞任与留任、无正当理由提前解任赔偿、董事会三级召集主持顺位、过半数出席且全体过半数一人一票表决、任意设经理及小规模公司单名董事；
- 第 76–83 条：监事会≥3 人且职工代表≥1/3（董高不得兼任）、3 年任期与留任、监事会七项职权、列席质询与调查权、要求报告与不得妨碍、每年至少一次会议且全体过半数一人一票、履职费用由公司承担及小规模公司单名监事或**全体股东一致同意不设监事**。
-/

namespace CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.LlcGovernance
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance

/-! ## 第 58–66 条：有限责任公司股东会 -/

/-- 第 58 条：有限责任公司股东会由全体股东组成，是公司权力机构，依法行使职权。 -/
@[legal_model] structure Art58Facts where
  composedOfAllShareholders : FactStatus
  exercisesPowersPerLaw : FactStatus

@[legal_model] def art58LlcShareholdersMeeting : LegalModel (Art58Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 58) "1" "有限责任公司股东会由全体股东组成。股东会是公司的权力机构，依照本法行使职权。")
    "有限责任公司股东会由全体股东组成并依法行使最高权力机构职权。"
    "一人有限公司不设股东会另适用第 60 条。"
    (fun f => f.composedOfAllShareholders.and f.exercisesPowersPerLaw)
    (externalFacts := ["公司是否设股东会及全体股东资格须查验股东名册。"])

theorem art58_shareholders_meeting_iff (f : Art58Facts) :
    (art58LlcShareholdersMeeting.expected f = .established ↔
      f.composedOfAllShareholders = .established ∧ f.exercisesPowersPerLaw = .established) ∧
    (art58LlcShareholdersMeeting.expected f = .negated ↔
      f.composedOfAllShareholders = .negated ∨ f.exercisesPowersPerLaw = .negated) := by
  simp [art58LlcShareholdersMeeting, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 59 条：股东会法定职权、授权董事会决议发行公司债券及全体股东书面一致同意免开会决定。 -/
@[legal_model] structure Art59Facts where
  matterWithinNinePowers : FactStatus
  bondIssuanceDelegatedToBoard : FactStatus
  unanimousWrittenConsentAllSignedOrSealed : FactStatus

@[legal_model] structure Art59Outcome where
  withinMeetingCompetence : FactStatus
  boardMayResolveBondIssuance : FactStatus
  validDirectDecisionWithoutMeeting : FactStatus

@[legal_model] def art59MeetingPowersAndWrittenConsent : LegalModel (Art59Facts → Art59Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 59) "1"
      "股东会行使下列职权：\n（一）选举和更换董事、监事，决定有关董事、监事的报酬事项；\n（二）审议批准董事会的报告；\n（三）审议批准监事会的报告；\n（四）审议批准公司的利润分配方案和弥补亏损方案；\n（五）对公司增加或者减少注册资本作出决议；\n（六）对发行公司债券作出决议；\n（七）对公司合并、分立、解散、清算或者变更公司形式作出决议；\n（八）修改公司章程；\n（九）公司章程规定的其他职权。")
    "股东会行使九项法定及章程职权；可授权董事会对发行公司债券作出决议；对第一款事项全体股东书面一致表示同意并签章的，可直接作出决定免召开股东会。"
    "2023 年修订删除了原“决定经营方针和投资计划”“审议批准年度财务预算决算方案”两项，并新增授权董事会发债。"
    (fun f =>
      { withinMeetingCompetence := f.matterWithinNinePowers
        boardMayResolveBondIssuance := f.bondIssuanceDelegatedToBoard
        validDirectDecisionWithoutMeeting :=
          f.matterWithinNinePowers.and f.unanimousWrittenConsentAllSignedOrSealed })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 59) "2" "股东会可以授权董事会对发行公司债券作出决议。",
        .relatedProvision, "第 59 条第 2 款允许授权董事会决议发行公司债券。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 59) "3"
        "对本条第一款所列事项股东以书面形式一致表示同意的，可以不召开股东会会议，直接作出决定，并由全体股东在决定文件上签名或者盖章。",
        .relatedProvision, "第 59 条第 3 款规定全体书面一致同意免开会直接决定。"⟩])
    (externalFacts := ["决议事项归属、发债授权决议及全体股东签章书面文件须核验。"])

theorem art59_meeting_powers_iff (f : Art59Facts) :
    ((art59MeetingPowersAndWrittenConsent.expected f).withinMeetingCompetence = .established ↔
      f.matterWithinNinePowers = .established) ∧
    ((art59MeetingPowersAndWrittenConsent.expected f).withinMeetingCompetence = .negated ↔
      f.matterWithinNinePowers = .negated) ∧
    ((art59MeetingPowersAndWrittenConsent.expected f).boardMayResolveBondIssuance = .established ↔
      f.bondIssuanceDelegatedToBoard = .established) ∧
    ((art59MeetingPowersAndWrittenConsent.expected f).boardMayResolveBondIssuance = .negated ↔
      f.bondIssuanceDelegatedToBoard = .negated) ∧
    ((art59MeetingPowersAndWrittenConsent.expected f).validDirectDecisionWithoutMeeting = .established ↔
      f.matterWithinNinePowers = .established ∧ f.unanimousWrittenConsentAllSignedOrSealed = .established) ∧
    ((art59MeetingPowersAndWrittenConsent.expected f).validDirectDecisionWithoutMeeting = .negated ↔
      f.matterWithinNinePowers = .negated ∨ f.unanimousWrittenConsentAllSignedOrSealed = .negated) := by
  simp [art59MeetingPowersAndWrittenConsent, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 60 条：一人有限责任公司不设股东会，唯一股东作出第 59 条第 1 款决定须书面签章并置备于公司。 -/
@[legal_model] structure Art60Facts where
  shareholderCount : Nat
  decisionInWritingSignedOrSealed : FactStatus
  keptAtCompany : FactStatus

@[legal_model] def art60SingleShareholderDecision : LegalModel (Art60Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 60) "1"
      "只有一个股东的有限责任公司不设股东会。股东作出前条第一款所列事项的决定时，应当采用书面形式，并由股东签名或者盖章后置备于公司。")
    "仅当股东人数为 1 人时适用不设股东会规则，其作出第 59 条第 1 款事项决定须书面签章并置备于公司。"
    "多股东公司须通过股东会或第 59 条第 3 款全体一致书面决定行权。"
    (fun f => FactStatus.all
      [FactStatus.ofBool (decide (f.shareholderCount = 1)),
       f.decisionInWritingSignedOrSealed, f.keptAtCompany])
    (externalFacts := ["股东人数、书面决定签章与置备档案须核查。"])

theorem art60_single_shareholder_iff (f : Art60Facts) :
    (art60SingleShareholderDecision.expected f = .established ↔
      f.shareholderCount = 1 ∧ f.decisionInWritingSignedOrSealed = .established ∧
      f.keptAtCompany = .established) ∧
    (art60SingleShareholderDecision.expected f = .negated ↔
      f.shareholderCount ≠ 1 ∨ f.decisionInWritingSignedOrSealed = .negated ∨
      f.keptAtCompany = .negated) := by
  simp [art60SingleShareholderDecision, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg]

/-- 第 61 条：首次股东会会议由出资最多的股东召集和主持，依法行使职权。 -/
@[legal_model] structure Art61Facts where
  convenerAndChairIsLargestContributor : FactStatus
  exercisesPowersPerLaw : FactStatus

@[legal_model] def art61FirstShareholdersMeeting : LegalModel (Art61Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 61) "1" "首次股东会会议由出资最多的股东召集和主持，依照本法规定行使职权。")
    "首次股东会会议须由出资最多的股东召集和主持并依法行权。"
    "若多名股东并列出资最多，可共同召集或协商确定主持人。"
    (fun f => f.convenerAndChairIsLargestContributor.and f.exercisesPowersPerLaw)
    (externalFacts := ["各股东认缴出资额排序及首次会议召集主持记录须核验。"])

theorem art61_first_meeting_iff (f : Art61Facts) :
    (art61FirstShareholdersMeeting.expected f = .established ↔
      f.convenerAndChairIsLargestContributor = .established ∧ f.exercisesPowersPerLaw = .established) ∧
    (art61FirstShareholdersMeeting.expected f = .negated ↔
      f.convenerAndChairIsLargestContributor = .negated ∨ f.exercisesPowersPerLaw = .negated) := by
  simp [art61FirstShareholdersMeeting, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 62 条：定期会议按章程召开；代表 ≥1/10 表决权的股东、≥1/3 董事或监事会提议的，应当召开临时股东会。 -/
@[legal_model] structure Art62Facts where
  totalVotingRights : Nat
  proposingShareholderVotes : Nat
  totalDirectors : Nat
  proposingDirectors : Nat
  supervisoryBoardProposed : FactStatus

@[legal_model] def art62ExtraordinaryMeetingTrigger : LegalModel (Art62Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 62) "1" "股东会会议分为定期会议和临时会议。")
    "满足代表总表决权 1/10 以上股东提议（`10 * v ≥ total ∧ total > 0`）、1/3 以上董事提议（`3 * d ≥ totalD ∧ totalD > 0`）或监事会提议三项之一的，公司负有召开临时股东会义务。"
    "采用精确整数交叉相乘避免除法截断误差；分母为 0 时算术条件不成立。"
    (fun f =>
      let shTrigger := FactStatus.ofBool (decide (0 < f.totalVotingRights ∧
        f.proposingShareholderVotes ≤ f.totalVotingRights ∧
        f.totalVotingRights ≤ 10 * f.proposingShareholderVotes))
      let dirTrigger := FactStatus.ofBool (decide (0 < f.totalDirectors ∧
        f.proposingDirectors ≤ f.totalDirectors ∧
        f.totalDirectors ≤ 3 * f.proposingDirectors))
      fsAny [shTrigger, dirTrigger, f.supervisoryBoardProposed])
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 62) "2"
      "定期会议应当按照公司章程的规定按时召开。代表十分之一以上表决权的股东、三分之一以上的董事或者监事会提议召开临时会议的，应当召开临时会议。",
      .relatedProvision, "第 62 条第 2 款设定临时会议三项强制触发条件。"⟩])
    (externalFacts := ["总表决权数、董事总数及书面提议送达事实须核实。"])

theorem art62_extraordinary_trigger_iff (f : Art62Facts) :
    (art62ExtraordinaryMeetingTrigger.expected f = .established ↔
      (0 < f.totalVotingRights ∧ f.proposingShareholderVotes ≤ f.totalVotingRights ∧
        f.totalVotingRights ≤ 10 * f.proposingShareholderVotes) ∨
      (0 < f.totalDirectors ∧ f.proposingDirectors ≤ f.totalDirectors ∧
        f.totalDirectors ≤ 3 * f.proposingDirectors) ∨
      f.supervisoryBoardProposed = .established) ∧
    (art62ExtraordinaryMeetingTrigger.expected f = .negated ↔
      ¬ (0 < f.totalVotingRights ∧ f.proposingShareholderVotes ≤ f.totalVotingRights ∧
          f.totalVotingRights ≤ 10 * f.proposingShareholderVotes) ∧
      ¬ (0 < f.totalDirectors ∧ f.proposingDirectors ≤ f.totalDirectors ∧
          f.totalDirectors ≤ 3 * f.proposingDirectors) ∧
      f.supervisoryBoardProposed = .negated) := by
  simp [art62ExtraordinaryMeetingTrigger, LegalModel.literal, fsAny,
    fs_or_est, fs_or_neg, fs_ofBool_est, fs_ofBool_neg]

/-- 第 63 条：股东会会议召集与主持三级递补顺位（董事会→监事会→代表 1/10 以上表决权股东；主持：董事长→副董事长→过半数董事推举）。 -/
@[legal_model] structure Art63Facts where
  boardFailsToConvene : FactStatus
  supervisoryBoardFailsToConvene : FactStatus
  totalVotingRights : Nat
  selfConveningShareholderVotes : Nat
  chairUnavailable : FactStatus
  viceChairUnavailable : FactStatus
  totalDirectors : Nat
  directorsElectingChair : Nat

@[legal_model] structure Art63Outcome where
  supervisoryBoardMayConvene : FactStatus
  shareholderMaySelfConvene : FactStatus
  majorityDirectorsMayElectMeetingChair : FactStatus

@[legal_model] def art63ConvocationAndChairLadder : LegalModel (Art63Facts → Art63Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 63) "1"
      "股东会会议由董事会召集，董事长主持；董事长不能履行职务或者不履行职务的，由副董事长主持；副董事长不能履行职务或者不履行职务的，由过半数的董事共同推举一名董事主持。")
    "董事会不履行召集职责时递补由监事会召集主持；监事会亦不召集主持时，代表 1/10 以上表决权的股东可自行召集和主持；董事长及副董事长均不能或不履职时，由全体董事过半数（严格大于一半）共同推举一名董事主持。"
    "注意有限责任公司股东自行召集无股份有限公司第 114 条第 2 款的“连续九十日以上”持股期限要求。"
    (fun f =>
      let tenthOk := FactStatus.ofBool (decide (0 < f.totalVotingRights ∧
        f.selfConveningShareholderVotes ≤ f.totalVotingRights ∧
        f.totalVotingRights ≤ 10 * f.selfConveningShareholderVotes))
      let majDirOk := FactStatus.ofBool (decide (f.directorsElectingChair ≤ f.totalDirectors ∧
        f.totalDirectors < 2 * f.directorsElectingChair))
      { supervisoryBoardMayConvene := f.boardFailsToConvene
        shareholderMaySelfConvene := FactStatus.all
          [f.boardFailsToConvene, f.supervisoryBoardFailsToConvene, tenthOk]
        majorityDirectorsMayElectMeetingChair := FactStatus.all
          [f.chairUnavailable, f.viceChairUnavailable, majDirOk] })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 63) "2"
      "董事会不能履行或者不履行召集股东会会议职责的，由监事会召集和主持；监事会不召集和主持的，代表十分之一以上表决权的股东可以自行召集和主持。",
      .relatedProvision, "第 63 条第 2 款规定监事会及 1/10 表决权股东顺位召集。"⟩])
    (externalFacts := ["董事会与监事会履职拒绝状态、表决权比例与董事推举记录须核实。"])

theorem art63_convocation_ladder_iff (f : Art63Facts) :
    ((art63ConvocationAndChairLadder.expected f).supervisoryBoardMayConvene = .established ↔
      f.boardFailsToConvene = .established) ∧
    ((art63ConvocationAndChairLadder.expected f).supervisoryBoardMayConvene = .negated ↔
      f.boardFailsToConvene = .negated) ∧
    ((art63ConvocationAndChairLadder.expected f).shareholderMaySelfConvene = .established ↔
      f.boardFailsToConvene = .established ∧ f.supervisoryBoardFailsToConvene = .established ∧
      0 < f.totalVotingRights ∧ f.selfConveningShareholderVotes ≤ f.totalVotingRights ∧
      f.totalVotingRights ≤ 10 * f.selfConveningShareholderVotes) ∧
    ((art63ConvocationAndChairLadder.expected f).shareholderMaySelfConvene = .negated ↔
      f.boardFailsToConvene = .negated ∨ f.supervisoryBoardFailsToConvene = .negated ∨
      ¬ (0 < f.totalVotingRights ∧ f.selfConveningShareholderVotes ≤ f.totalVotingRights ∧
          f.totalVotingRights ≤ 10 * f.selfConveningShareholderVotes)) ∧
    ((art63ConvocationAndChairLadder.expected f).majorityDirectorsMayElectMeetingChair = .established ↔
      f.chairUnavailable = .established ∧ f.viceChairUnavailable = .established ∧
      f.directorsElectingChair ≤ f.totalDirectors ∧ f.totalDirectors < 2 * f.directorsElectingChair) ∧
    ((art63ConvocationAndChairLadder.expected f).majorityDirectorsMayElectMeetingChair = .negated ↔
      f.chairUnavailable = .negated ∨ f.viceChairUnavailable = .negated ∨
      ¬ (f.directorsElectingChair ≤ f.totalDirectors ∧ f.totalDirectors < 2 * f.directorsElectingChair)) := by
  simp [art63ConvocationAndChairLadder, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg]

/-- 第 64 条：股东会召开 15 日前通知全体股东（含/不含第 15 日双口径及章程/全体约定例外）与出席股东签章会议记录。 -/
@[legal_model] structure Art64Facts where
  noticeDate : Ymd
  meetingDate : Ymd
  allShareholdersNotified : FactStatus
  charterOrUnanimousOverrideCompliant : FactStatus
  minutesPreparedAndSignedByAttending : FactStatus

@[legal_model] structure Art64Outcome where
  default15DayNoticeInclusive : Option FactStatus
  default15DayNoticeStrict : Option FactStatus
  overrideNoticeCompliant : FactStatus
  minutesCompliant : FactStatus

@[legal_model] def art64NoticeAndMinutes : LegalModel (Art64Facts → Art64Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 64) "1"
      "召开股东会会议，应当于会议召开十五日前通知全体股东；但是，公司章程另有规定或者全体股东另有约定的除外。")
    "默认须于会议召开 15 日前通知全体股东（分别给出含第 15 日 `d ≥ 15` 与严格早于 `d > 15` 两口径供对照），章程另有规定或全体股东另有约定的从其约定；股东会须作成会议记录并由出席会议股东签名或盖章。"
    "两项提前 15 日计日口径精确分歧当且仅当日距恰好等于 15 日。"
    (fun f =>
      { default15DayNoticeInclusive :=
          (meetsAdvanceNoticeDays f.noticeDate f.meetingDate 15 false).map fun ok =>
            f.allShareholdersNotified.and (FactStatus.ofBool ok)
        default15DayNoticeStrict :=
          (meetsAdvanceNoticeDays f.noticeDate f.meetingDate 15 true).map fun ok =>
            f.allShareholdersNotified.and (FactStatus.ofBool ok)
        overrideNoticeCompliant := f.charterOrUnanimousOverrideCompliant
        minutesCompliant := f.minutesPreparedAndSignedByAttending })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 64) "2"
      "股东会应当对所议事项的决定作成会议记录，出席会议的股东应当在会议记录上签名或者盖章。",
      .relatedProvision, "第 64 条第 2 款要求作成会议记录并由出席股东签名或盖章。"⟩])
    (externalFacts := ["通知发出日、开会日、章程特别约定及出席股东签章记录须核查。"])

theorem art64_notice_and_minutes_iff (f : Art64Facts) :
    (art64NoticeAndMinutes.expected f).default15DayNoticeInclusive =
      ((meetsAdvanceNoticeDays f.noticeDate f.meetingDate 15 false).map fun ok =>
        f.allShareholdersNotified.and (FactStatus.ofBool ok)) ∧
    (art64NoticeAndMinutes.expected f).default15DayNoticeStrict =
      ((meetsAdvanceNoticeDays f.noticeDate f.meetingDate 15 true).map fun ok =>
        f.allShareholdersNotified.and (FactStatus.ofBool ok)) ∧
    ((art64NoticeAndMinutes.expected f).overrideNoticeCompliant = .established ↔
      f.charterOrUnanimousOverrideCompliant = .established) ∧
    ((art64NoticeAndMinutes.expected f).overrideNoticeCompliant = .negated ↔
      f.charterOrUnanimousOverrideCompliant = .negated) ∧
    ((art64NoticeAndMinutes.expected f).minutesCompliant = .established ↔
      f.minutesPreparedAndSignedByAttending = .established) ∧
    ((art64NoticeAndMinutes.expected f).minutesCompliant = .negated ↔
      f.minutesPreparedAndSignedByAttending = .negated) := by
  simp [art64NoticeAndMinutes, LegalModel.literal]

/-- 第 64 条第 1 款“十五日前”候选解释 A（含端点 `d ≥ 15`，待复核）。 -/
@[legal_model] def art64Notice15InclusiveCandidate : LegalModel (Candidate (Ymd × Ymd)) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 64) "1"
      "召开股东会会议，应当于会议召开十五日前通知全体股东；但是，公司章程另有规定或者全体股东另有约定的除外。")
    "候选解释 A：距会议日恰好满 15 日（`d ≥ 15`）即满足“十五日前”通知要求。"
    "标为 `.unverified` 候选解释，与严格早于 15 日口径并列。"
    { id := "company_art64_15days_inclusive"
      provisionId := "cn_03_007#art64.1"
      methods := [.literal]
      basis := { kind := .statutoryText
                 sourceTitle := "中华人民共和国公司法第64条第1款（含第15日口径）"
                 effectiveDate := some 20240701
                 scopeNote := "d ≥ 15 含边界日" }
      status := .unverified
      applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.1.toOrdinal ≤ p.2.toOrdinal
      holds := fun p => meetsAdvanceNoticeDays p.1 p.2 15 false = some true }

/-- 第 64 条第 1 款“十五日前”候选解释 B（严格早于 `d > 15`，待复核）。 -/
@[legal_model] def art64Notice15StrictCandidate : LegalModel (Candidate (Ymd × Ymd)) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 64) "1"
      "召开股东会会议，应当于会议召开十五日前通知全体股东；但是，公司章程另有规定或者全体股东另有约定的除外。")
    "候选解释 B：须严格多于 15 个整日（`d > 15`）才满足“十五日前”通知要求。"
    "标为 `.unverified` 候选解释，与含端点 15 日口径并列。"
    { id := "company_art64_15days_strict"
      provisionId := "cn_03_007#art64.1"
      methods := [.literal]
      basis := { kind := .statutoryText
                 sourceTitle := "中华人民共和国公司法第64条第1款（严格早于15日口径）"
                 effectiveDate := some 20240701
                 scopeNote := "d > 15 严格早于边界日" }
      status := .unverified
      applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.1.toOrdinal ≤ p.2.toOrdinal
      holds := fun p => meetsAdvanceNoticeDays p.1 p.2 15 true = some true }

theorem art64_15day_candidates_exact_disagreement_iff (noticeDate meetingDate : Ymd)
    (hv1 : noticeDate.valid = true) (hv2 : meetingDate.valid = true)
    (hord : noticeDate.toOrdinal ≤ meetingDate.toOrdinal) :
    (art64Notice15InclusiveCandidate.expected.holds (noticeDate, meetingDate) ∧
      ¬ art64Notice15StrictCandidate.expected.holds (noticeDate, meetingDate)) ↔
    meetingDate.toOrdinal - noticeDate.toOrdinal = 15 := by
  simp only [art64Notice15InclusiveCandidate, art64Notice15StrictCandidate, LegalModel.literal,
    meetsAdvanceNoticeDays, calendarDaysBetween?, hv1, hv2, hord, decide_true, Bool.and_self,
    ↓reduceIte, Option.map_some, Option.some.injEq, Bool.false_eq_true, decide_eq_true_eq]
  omega

theorem art64_15day_candidates_disagree_witness :
    DisagreeOn
      (fun p : Ymd × Ymd => p.1.valid = true ∧ p.2.valid = true ∧ p.1.toOrdinal ≤ p.2.toOrdinal)
      art64Notice15InclusiveCandidate.expected.holds
      art64Notice15StrictCandidate.expected.holds := by
  refine ⟨(⟨2025, 6, 1⟩, ⟨2025, 6, 16⟩), by decide, Or.inl ?_⟩
  simp only [art64Notice15InclusiveCandidate, art64Notice15StrictCandidate, LegalModel.literal]
  exact ⟨by decide, by decide⟩

/-- 第 65 条：股东会默认按出资比例行使表决权，公司章程另有规定的从其规定。 -/
@[legal_model] structure Art65Facts where
  charterProvidesCustomVotingRatio : FactStatus
  followsCharterVotingRatio : FactStatus
  followsContributionRatio : FactStatus

@[legal_model] def art65LlcVotingWeight : LegalModel (Art65Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 65) "1" "股东会会议由股东按照出资比例行使表决权；但是，公司章程另有规定的除外。")
    "章程未另行约定时按出资比例行使表决权；章程另有约定（如按实缴或人头表决）的从其约定。"
    "不涵盖章程排除全部股东表决权等违反强制性规定的极端条款。"
    (fun f =>
      (f.charterProvidesCustomVotingRatio.and f.followsCharterVotingRatio).or
        (f.charterProvidesCustomVotingRatio.not.and f.followsContributionRatio))
    (externalFacts := ["公司章程是否存在表决权特别条款须核验。"])

theorem art65_voting_weight_iff (f : Art65Facts) :
    (art65LlcVotingWeight.expected f = .established ↔
      (f.charterProvidesCustomVotingRatio = .established ∧ f.followsCharterVotingRatio = .established) ∨
      (f.charterProvidesCustomVotingRatio = .negated ∧ f.followsContributionRatio = .established)) ∧
    (art65LlcVotingWeight.expected f = .negated ↔
      (f.charterProvidesCustomVotingRatio = .negated ∨ f.followsCharterVotingRatio = .negated) ∧
      (f.charterProvidesCustomVotingRatio = .established ∨ f.followsContributionRatio = .negated)) := by
  simp [art65LlcVotingWeight, LegalModel.literal, fs_or_est, fs_or_neg,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

/-- 第 66 条：有限责任公司股东会普通决议过半数（`2 * yes > total`）与六类特别决议三分之二以上（`3 * yes ≥ 2 * total`）。 -/
@[legal_model] structure Art66Facts where
  totalVotingRights : Nat
  yesVotingRights : Nat
  isSupermajorityMatter : FactStatus
  followsCharterProcedure : FactStatus

@[legal_model] structure Art66Outcome where
  ordinaryResolutionPasses : FactStatus
  supermajorityResolutionPasses : FactStatus
  resolutionAdopted : FactStatus

@[legal_model] def art66LlcResolutionThresholds : LegalModel (Art66Facts → Art66Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 66) "1" "股东会的议事方式和表决程序，除本法有规定的外，由公司章程规定。")
    "2023 年修订首次为有限责任公司普通决议增设法定最低门槛“代表过半数表决权的股东通过”（`2 * yes > total`）；修改章程、增减注册资本、合并、分立、解散、变更公司形式六类事项须代表三分之二以上表决权通过（`3 * yes ≥ 2 * total ∧ total > 0`）。"
    "分母为全部股东总表决权而非仅出席表决权（与股份有限公司第 116 条出席股东表决权基数形成鲜明对照）。"
    (fun f =>
      let ordOk := FactStatus.ofBool (decide (f.yesVotingRights ≤ f.totalVotingRights ∧
        f.totalVotingRights < 2 * f.yesVotingRights))
      let supOk := FactStatus.ofBool (decide (0 < f.totalVotingRights ∧
        f.yesVotingRights ≤ f.totalVotingRights ∧
        2 * f.totalVotingRights ≤ 3 * f.yesVotingRights))
      let voteOk :=
        (f.isSupermajorityMatter.and supOk).or (f.isSupermajorityMatter.not.and ordOk)
      { ordinaryResolutionPasses := ordOk
        supermajorityResolutionPasses := supOk
        resolutionAdopted := f.followsCharterProcedure.and voteOk })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 66) "2" "股东会作出决议，应当经代表过半数表决权的股东通过。",
        .relatedProvision, "第 66 条第 2 款确立普通决议全体表决权过半数法定底线。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 66) "3"
        "股东会作出修改公司章程、增加或者减少注册资本的决议，以及公司合并、分立、解散或者变更公司形式的决议，应当经代表三分之二以上表决权的股东通过。",
        .relatedProvision, "第 66 条第 3 款确立六类特别决议三分之二以上门槛。"⟩])
    (externalFacts := ["决议事项是否属六类特别事项、公司总表决权与赞成表决权数须核实。"])

theorem art66_resolution_thresholds_iff (f : Art66Facts) :
    ((art66LlcResolutionThresholds.expected f).ordinaryResolutionPasses = .established ↔
      f.yesVotingRights ≤ f.totalVotingRights ∧ f.totalVotingRights < 2 * f.yesVotingRights) ∧
    ((art66LlcResolutionThresholds.expected f).ordinaryResolutionPasses = .negated ↔
      ¬ (f.yesVotingRights ≤ f.totalVotingRights ∧ f.totalVotingRights < 2 * f.yesVotingRights)) ∧
    ((art66LlcResolutionThresholds.expected f).supermajorityResolutionPasses = .established ↔
      0 < f.totalVotingRights ∧ f.yesVotingRights ≤ f.totalVotingRights ∧
      2 * f.totalVotingRights ≤ 3 * f.yesVotingRights) ∧
    ((art66LlcResolutionThresholds.expected f).supermajorityResolutionPasses = .negated ↔
      ¬ (0 < f.totalVotingRights ∧ f.yesVotingRights ≤ f.totalVotingRights ∧
          2 * f.totalVotingRights ≤ 3 * f.yesVotingRights)) ∧
    ((art66LlcResolutionThresholds.expected f).resolutionAdopted = .established ↔
      f.followsCharterProcedure = .established ∧
      ((f.isSupermajorityMatter = .established ∧
          0 < f.totalVotingRights ∧ f.yesVotingRights ≤ f.totalVotingRights ∧
          2 * f.totalVotingRights ≤ 3 * f.yesVotingRights) ∨
       (f.isSupermajorityMatter = .negated ∧
          f.yesVotingRights ≤ f.totalVotingRights ∧ f.totalVotingRights < 2 * f.yesVotingRights))) ∧
    ((art66LlcResolutionThresholds.expected f).resolutionAdopted = .negated ↔
      f.followsCharterProcedure = .negated ∨
      ((f.isSupermajorityMatter = .negated ∨
          ¬ (0 < f.totalVotingRights ∧ f.yesVotingRights ≤ f.totalVotingRights ∧
              2 * f.totalVotingRights ≤ 3 * f.yesVotingRights)) ∧
       (f.isSupermajorityMatter = .established ∨
          ¬ (f.yesVotingRights ≤ f.totalVotingRights ∧ f.totalVotingRights < 2 * f.yesVotingRights)))) := by
  simp [art66LlcResolutionThresholds, LegalModel.literal, fs_and_est, fs_and_neg,
    fs_or_est, fs_or_neg, fs_not_est, fs_not_neg, fs_ofBool_est, fs_ofBool_neg]

/-! ## 第 67–75 条：有限责任公司董事会与经理 -/

/-- 第 67 条：董事会设立义务（第 75 条除外）、十项职权及章程对董事会职权限制不得对抗善意相对人。 -/
@[legal_model] structure Art67Facts where
  smallCompanySingleDirectorApplies : FactStatus
  hasBoardOfDirectors : FactStatus
  actionWithinTenPowers : FactStatus
  charterRestrictsBoardPower : FactStatus
  counterpartyBonaFide : FactStatus

@[legal_model] structure Art67Outcome where
  boardSetupCompliant : FactStatus
  internalPowerAuthorized : FactStatus
  externalActOpposableByCounterparty : FactStatus

@[legal_model] def art67BoardPowersAndBonaFideProtection : LegalModel (Art67Facts → Art67Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 67) "1" "有限责任公司设董事会，本法第七十五条另有规定的除外。")
    "除符合第 75 条设一名董事外，有限责任公司须设董事会并依法行使十项职权；公司章程对董事会职权的限制不得对抗善意相对人。"
    "2023 年修订将“不得对抗善意相对人”同步延伸至章程对董事会职权的限制（第 67 条第 3 款）。"
    (fun f =>
      { boardSetupCompliant := f.hasBoardOfDirectors.or f.smallCompanySingleDirectorApplies
        internalPowerAuthorized := f.actionWithinTenPowers.and f.charterRestrictsBoardPower.not
        externalActOpposableByCounterparty :=
          f.actionWithinTenPowers.and (f.charterRestrictsBoardPower.not.or f.counterpartyBonaFide) })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 67) "2"
        "董事会行使下列职权：\n（一）召集股东会会议，并向股东会报告工作；\n（二）执行股东会的决议；\n（三）决定公司的经营计划和投资方案；\n（四）制订公司的利润分配方案和弥补亏损方案；\n（五）制订公司增加或者减少注册资本以及发行公司债券的方案；\n（六）制订公司合并、分立、解散或者变更公司形式的方案；\n（七）决定公司内部管理机构的设置；\n（八）决定聘任或者解聘公司经理及其报酬事项，并根据经理的提名决定聘任或者解聘公司副经理、财务负责人及其报酬事项；\n（九）制定公司的基本管理制度；\n（十）公司章程规定或者股东会授予的其他职权。",
        .relatedProvision, "第 67 条第 2 款列明董事会十项法定职权。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 67) "3" "公司章程对董事会职权的限制不得对抗善意相对人。",
        .relatedProvision, "第 67 条第 3 款规定章程限权不得对抗善意相对人。"⟩])
    (externalFacts := ["是否属小规模公司、章程限权条款及相对人善意须核实。"])

theorem art67_board_powers_iff (f : Art67Facts) :
    ((art67BoardPowersAndBonaFideProtection.expected f).boardSetupCompliant = .established ↔
      f.hasBoardOfDirectors = .established ∨ f.smallCompanySingleDirectorApplies = .established) ∧
    ((art67BoardPowersAndBonaFideProtection.expected f).boardSetupCompliant = .negated ↔
      f.hasBoardOfDirectors = .negated ∧ f.smallCompanySingleDirectorApplies = .negated) ∧
    ((art67BoardPowersAndBonaFideProtection.expected f).internalPowerAuthorized = .established ↔
      f.actionWithinTenPowers = .established ∧ f.charterRestrictsBoardPower = .negated) ∧
    ((art67BoardPowersAndBonaFideProtection.expected f).internalPowerAuthorized = .negated ↔
      f.actionWithinTenPowers = .negated ∨ f.charterRestrictsBoardPower = .established) ∧
    ((art67BoardPowersAndBonaFideProtection.expected f).externalActOpposableByCounterparty = .established ↔
      f.actionWithinTenPowers = .established ∧
      (f.charterRestrictsBoardPower = .negated ∨ f.counterpartyBonaFide = .established)) ∧
    ((art67BoardPowersAndBonaFideProtection.expected f).externalActOpposableByCounterparty = .negated ↔
      f.actionWithinTenPowers = .negated ∨
      (f.charterRestrictsBoardPower = .established ∧ f.counterpartyBonaFide = .negated)) := by
  simp [art67BoardPowersAndBonaFideProtection, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_not_est, fs_not_neg]

/-- 第 68 条：董事会 ≥3 人（2023 年取消 13 人上限）、职工 ≥300 人且未设含职工代表监事会时董事会必含职工代表、设董事长 1 人。 -/
@[legal_model] structure Art68Facts where
  directorCount : Nat
  employeeCount : Nat
  hasSupervisoryBoardWithEmployeeRep : FactStatus
  boardHasDemocraticallyElectedEmployeeRep : FactStatus
  chairCount : Nat

@[legal_model] def art68BoardCompositionAndEmployeeDirector : LegalModel (Art68Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 68) "1"
      "有限责任公司董事会成员为三人以上，其成员中可以有公司职工代表。职工人数三百人以上的有限责任公司，除依法设监事会并有公司职工代表的外，其董事会成员中应当有公司职工代表。董事会中的职工代表由公司职工通过职工代表大会、职工大会或者其他形式民主选举产生。")
    "董事会成员不少于 3 人且设董事长 1 人；职工人数达到 300 人以上的，除非已依法设立包含职工代表的监事会，否则董事会中必须有经民主选举产生的职工代表。"
    "2023 年修订取消了 2018 版 13 人上限，并将职工代表董事规则与 300 人门槛及监事会豁免联动。"
    (fun f =>
      let needEmpDir :=
        (FactStatus.ofBool (decide (300 ≤ f.employeeCount))).and f.hasSupervisoryBoardWithEmployeeRep.not
      FactStatus.all
        [FactStatus.ofBool (decide (3 ≤ f.directorCount)),
         FactStatus.ofBool (decide (f.chairCount = 1)),
         fsImplies needEmpDir f.boardHasDemocraticallyElectedEmployeeRep])
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 68) "2"
      "董事会设董事长一人，可以设副董事长。董事长、副董事长的产生办法由公司章程规定。",
      .relatedProvision, "第 68 条第 2 款要求设董事长一人。"⟩])
    (externalFacts := ["在职职工总人数、监事会职工代表设置与民主选举程序须核实。"])

theorem art68_board_composition_iff (f : Art68Facts) :
    (art68BoardCompositionAndEmployeeDirector.expected f = .established ↔
      3 ≤ f.directorCount ∧ f.chairCount = 1 ∧
      ((f.employeeCount < 300 ∨ f.hasSupervisoryBoardWithEmployeeRep = .established) ∨
        f.boardHasDemocraticallyElectedEmployeeRep = .established)) ∧
    (art68BoardCompositionAndEmployeeDirector.expected f = .negated ↔
      f.directorCount < 3 ∨ f.chairCount ≠ 1 ∨
      (300 ≤ f.employeeCount ∧ f.hasSupervisoryBoardWithEmployeeRep = .negated ∧
        f.boardHasDemocraticallyElectedEmployeeRep = .negated)) := by
  simp [art68BoardCompositionAndEmployeeDirector, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg, fs_not_est, fs_not_neg,
    fs_ofBool_est, fs_ofBool_neg, Nat.not_le, and_assoc]

/-- 第 69 条：有限责任公司可依章程在董事会中设由董事组成的审计委员会行使监事会职权，不设监事会或监事（职工董事可加入）。 -/
@[legal_model] structure Art69Facts where
  charterAuthorizesAuditCommittee : FactStatus
  composedOfDirectors : FactStatus
  exercisesSupervisoryBoardPowers : FactStatus

@[legal_model] def art69LlcAuditCommittee : LegalModel (Art69Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 69) "1"
      "有限责任公司可以按照公司章程的规定在董事会中设置由董事组成的审计委员会，行使本法规定的监事会的职权，不设监事会或者监事。公司董事会成员中的职工代表可以成为审计委员会成员。")
    "有限责任公司依章程在董事会中设立由董事组成的审计委员会行使监事会职权的，可免设监事会或监事。"
    "注意与股份有限公司第 121 条第 2 款的鲜明文本差异：第 69 条未对有限责任公司审计委员会设定 3 人下限与过半数非执行/独立董事要求。"
    (fun f => FactStatus.all
      [f.charterAuthorizesAuditCommittee, f.composedOfDirectors, f.exercisesSupervisoryBoardPowers])
    (externalFacts := ["章程条款与审计委员会组成人员董事身份须核验。"])

theorem art69_llc_audit_committee_iff (f : Art69Facts) :
    (art69LlcAuditCommittee.expected f = .established ↔
      f.charterAuthorizesAuditCommittee = .established ∧ f.composedOfDirectors = .established ∧
      f.exercisesSupervisoryBoardPowers = .established) ∧
    (art69LlcAuditCommittee.expected f = .negated ↔
      f.charterAuthorizesAuditCommittee = .negated ∨ f.composedOfDirectors = .negated ∨
      f.exercisesSupervisoryBoardPowers = .negated) := by
  simp [art69LlcAuditCommittee, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 70 条：董事每届任期不超过 3 年（可连任）、书面通知公司送达即生效及任期届满/辞任致低于法定人数时的强制留任义务。 -/
@[legal_model] structure Art70Facts where
  termYears : Nat
  writtenResignationReceivedByCompany : FactStatus
  termExpiredWithoutReelection : FactStatus
  resignationDropsBelowStatutoryMinimum : FactStatus

@[legal_model] structure Art70Outcome where
  termLengthCompliant : FactStatus
  resignationEffective : FactStatus
  holdoverDutyRequired : FactStatus

@[legal_model] def art70DirectorTermResignationHoldover : LegalModel (Art70Facts → Art70Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 70) "1" "董事任期由公司章程规定，但每届任期不得超过三年。董事任期届满，连选可以连任。")
    "董事每届任期须在 1–3 年内（不超过 3 年）；辞任自书面通知送达公司之日生效；但任期届满未及时改选或辞任导致董事会成员低于法定人数的，在改选董事就任前原董事仍须继续履职。"
    "2023 年修订在第 70 条第 3 款明确董事辞任为单方到达生效意思表示，同时以但书保留留任履职义务。"
    (fun f =>
      { termLengthCompliant := FactStatus.ofBool (decide (1 ≤ f.termYears ∧ f.termYears ≤ 3))
        resignationEffective := f.writtenResignationReceivedByCompany
        holdoverDutyRequired := f.termExpiredWithoutReelection.or f.resignationDropsBelowStatutoryMinimum })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 70) "2"
        "董事任期届满未及时改选，或者董事在任期内辞任导致董事会成员低于法定人数的，在改选出的董事就任前，原董事仍应当依照法律、行政法规和公司章程的规定，履行董事职务。",
        .relatedProvision, "第 70 条第 2 款设定改选前法定留任履职义务。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 70) "3"
        "董事辞任的，应当以书面形式通知公司，公司收到通知之日辞任生效，但存在前款规定情形的，董事应当继续履行职务。",
        .relatedProvision, "第 70 条第 3 款明确辞任书面到达生效与留任但书。"⟩])
    (externalFacts := ["章程约定任期年数、书面辞呈送达日期及辞任后董事会剩余人数须核实。"])

theorem art70_director_term_iff (f : Art70Facts) :
    ((art70DirectorTermResignationHoldover.expected f).termLengthCompliant = .established ↔
      1 ≤ f.termYears ∧ f.termYears ≤ 3) ∧
    ((art70DirectorTermResignationHoldover.expected f).termLengthCompliant = .negated ↔
      f.termYears = 0 ∨ 3 < f.termYears) ∧
    ((art70DirectorTermResignationHoldover.expected f).resignationEffective = .established ↔
      f.writtenResignationReceivedByCompany = .established) ∧
    ((art70DirectorTermResignationHoldover.expected f).resignationEffective = .negated ↔
      f.writtenResignationReceivedByCompany = .negated) ∧
    ((art70DirectorTermResignationHoldover.expected f).holdoverDutyRequired = .established ↔
      f.termExpiredWithoutReelection = .established ∨ f.resignationDropsBelowStatutoryMinimum = .established) ∧
    ((art70DirectorTermResignationHoldover.expected f).holdoverDutyRequired = .negated ↔
      f.termExpiredWithoutReelection = .negated ∧ f.resignationDropsBelowStatutoryMinimum = .negated) := by
  simp [art70DirectorTermResignationHoldover, LegalModel.literal, fs_ofBool_est, fs_ofBool_neg,
    fs_or_est, fs_or_neg]
  constructor <;> intro h <;> omega

/-- 第 71 条：股东会决议解任董事（决议作出之日生效）及无正当理由任期届满前解任的赔偿请求权。 -/
@[legal_model] structure Art71Facts where
  shareholdersMeetingResolvedRemoval : FactStatus
  removedBeforeTermExpiry : FactStatus
  removalHadJustCause : FactStatus

@[legal_model] structure Art71Outcome where
  removalEffective : FactStatus
  directorMayClaimCompensation : FactStatus

@[legal_model] def art71DirectorRemoval : LegalModel (Art71Facts → Art71Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 71) "1" "股东会可以决议解任董事，决议作出之日解任生效。")
    "股东会可随时决议解任董事并自决议作出之日生效；若无正当理由在任期届满前解任，被解任董事可向公司请求赔偿。"
    "解任效力不以存在正当理由为前提，无正当理由仅触发赔偿请求权。"
    (fun f =>
      { removalEffective := f.shareholdersMeetingResolvedRemoval
        directorMayClaimCompensation := FactStatus.all
          [f.shareholdersMeetingResolvedRemoval, f.removedBeforeTermExpiry, f.removalHadJustCause.not] })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 71) "2"
      "无正当理由，在任期届满前解任董事的，该董事可以要求公司予以赔偿。",
      .relatedProvision, "第 71 条第 2 款赋予无因提前解任董事赔偿请求权。"⟩])
    (externalFacts := ["解任决议效力、任期届满日及是否存在正当理由须司法认定。"])

theorem art71_director_removal_iff (f : Art71Facts) :
    ((art71DirectorRemoval.expected f).removalEffective = .established ↔
      f.shareholdersMeetingResolvedRemoval = .established) ∧
    ((art71DirectorRemoval.expected f).removalEffective = .negated ↔
      f.shareholdersMeetingResolvedRemoval = .negated) ∧
    ((art71DirectorRemoval.expected f).directorMayClaimCompensation = .established ↔
      f.shareholdersMeetingResolvedRemoval = .established ∧
      f.removedBeforeTermExpiry = .established ∧ f.removalHadJustCause = .negated) ∧
    ((art71DirectorRemoval.expected f).directorMayClaimCompensation = .negated ↔
      f.shareholdersMeetingResolvedRemoval = .negated ∨
      f.removedBeforeTermExpiry = .negated ∨ f.removalHadJustCause = .established) := by
  simp [art71DirectorRemoval, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

/-- 第 72 条：董事会会议召集主持三级顺位（董事长→副董事长→过半数董事共同推举一名董事）。 -/
@[legal_model] structure Art72Facts where
  chairUnavailable : FactStatus
  viceChairUnavailable : FactStatus
  totalDirectors : Nat
  electingDirectors : Nat

@[legal_model] structure Art72Outcome where
  viceChairConvenesAndChairs : FactStatus
  electedDirectorConvenesAndChairs : FactStatus

@[legal_model] def art72BoardMeetingConvocation : LegalModel (Art72Facts → Art72Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 72) "1"
      "董事会会议由董事长召集和主持；董事长不能履行职务或者不履行职务的，由副董事长召集和主持；副董事长不能履行职务或者不履行职务的，由过半数的董事共同推举一名董事召集和主持。")
    "董事长不能或不履职时由副董事长召集主持；副董事长亦不能或不履职时，须由全体董事过半数（`2 * electing > total`）共同推举一名董事召集和主持。"
    "严格使用全体董事严格过半数门槛。"
    (fun f =>
      let majOk := FactStatus.ofBool (decide (f.electingDirectors ≤ f.totalDirectors ∧
        f.totalDirectors < 2 * f.electingDirectors))
      { viceChairConvenesAndChairs := f.chairUnavailable.and f.viceChairUnavailable.not
        electedDirectorConvenesAndChairs := FactStatus.all
          [f.chairUnavailable, f.viceChairUnavailable, majOk] })
    (externalFacts := ["董事长/副董事长履职状态与董事推举签名人数须核实。"])

theorem art72_board_convocation_iff (f : Art72Facts) :
    ((art72BoardMeetingConvocation.expected f).viceChairConvenesAndChairs = .established ↔
      f.chairUnavailable = .established ∧ f.viceChairUnavailable = .negated) ∧
    ((art72BoardMeetingConvocation.expected f).viceChairConvenesAndChairs = .negated ↔
      f.chairUnavailable = .negated ∨ f.viceChairUnavailable = .established) ∧
    ((art72BoardMeetingConvocation.expected f).electedDirectorConvenesAndChairs = .established ↔
      f.chairUnavailable = .established ∧ f.viceChairUnavailable = .established ∧
      f.electingDirectors ≤ f.totalDirectors ∧ f.totalDirectors < 2 * f.electingDirectors) ∧
    ((art72BoardMeetingConvocation.expected f).electedDirectorConvenesAndChairs = .negated ↔
      f.chairUnavailable = .negated ∨ f.viceChairUnavailable = .negated ∨
      ¬ (f.electingDirectors ≤ f.totalDirectors ∧ f.totalDirectors < 2 * f.electingDirectors)) := by
  simp [art72BoardMeetingConvocation, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg, fs_ofBool_est, fs_ofBool_neg]

/-- 第 73 条：有限责任公司董事会须过半数董事出席方可举行、全体董事过半数通过、一人一票及出席董事签名记录。 -/
@[legal_model] structure Art73Facts where
  totalDirectors : Nat
  attendingDirectors : Nat
  yesVotesOnePerDirector : Nat
  minutesSignedByAttendingDirectors : FactStatus

@[legal_model] structure Art73Outcome where
  quorumMet : FactStatus
  resolutionPassed : FactStatus
  fullyCompliant : FactStatus

@[legal_model] def art73LlcBoardQuorumAndVoting : LegalModel (Art73Facts → Art73Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 73) "1" "董事会的议事方式和表决程序，除本法有规定的外，由公司章程规定。")
    "2023 年修订统一有限责任公司董事会法定底线：须有过半数董事出席方可举行，决议须经全体董事过半数（一人一票）通过，并作成会议记录由出席董事签名。"
    "赞成票不得超过出席人数，出席人数不得超过董事总数。"
    (fun f =>
      let quorum := FactStatus.ofBool (decide (f.attendingDirectors ≤ f.totalDirectors ∧
        f.totalDirectors < 2 * f.attendingDirectors))
      let passed := FactStatus.ofBool (decide (f.yesVotesOnePerDirector ≤ f.attendingDirectors ∧
        f.attendingDirectors ≤ f.totalDirectors ∧
        f.totalDirectors < 2 * f.yesVotesOnePerDirector))
      { quorumMet := quorum
        resolutionPassed := passed
        fullyCompliant := FactStatus.all [quorum, passed, f.minutesSignedByAttendingDirectors] })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 73) "2" "董事会会议应当有过半数的董事出席方可举行。董事会作出决议，应当经全体董事的过半数通过。",
        .relatedProvision, "第 73 条第 2 款统一有限公司董事会出席与通过双过半门槛。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 73) "3" "董事会决议的表决，应当一人一票。",
        .relatedProvision, "第 73 条第 3 款确立董事表决一人一票。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 73) "4" "董事会应当对所议事项的决定作成会议记录，出席会议的董事应当在会议记录上签名。",
        .relatedProvision, "第 73 条第 4 款要求出席董事在会议记录签名。"⟩])
    (externalFacts := ["董事总人数、实际出席人数、赞成票及签名会议记录须核实。"])

theorem art73_llc_board_voting_iff (f : Art73Facts) :
    ((art73LlcBoardQuorumAndVoting.expected f).quorumMet = .established ↔
      f.attendingDirectors ≤ f.totalDirectors ∧ f.totalDirectors < 2 * f.attendingDirectors) ∧
    ((art73LlcBoardQuorumAndVoting.expected f).quorumMet = .negated ↔
      ¬ (f.attendingDirectors ≤ f.totalDirectors ∧ f.totalDirectors < 2 * f.attendingDirectors)) ∧
    ((art73LlcBoardQuorumAndVoting.expected f).resolutionPassed = .established ↔
      f.yesVotesOnePerDirector ≤ f.attendingDirectors ∧
      f.attendingDirectors ≤ f.totalDirectors ∧
      f.totalDirectors < 2 * f.yesVotesOnePerDirector) ∧
    ((art73LlcBoardQuorumAndVoting.expected f).resolutionPassed = .negated ↔
      ¬ (f.yesVotesOnePerDirector ≤ f.attendingDirectors ∧
          f.attendingDirectors ≤ f.totalDirectors ∧
          f.totalDirectors < 2 * f.yesVotesOnePerDirector)) ∧
    ((art73LlcBoardQuorumAndVoting.expected f).fullyCompliant = .established ↔
      f.attendingDirectors ≤ f.totalDirectors ∧ f.totalDirectors < 2 * f.attendingDirectors ∧
      f.yesVotesOnePerDirector ≤ f.attendingDirectors ∧
      f.totalDirectors < 2 * f.yesVotesOnePerDirector ∧
      f.minutesSignedByAttendingDirectors = .established) ∧
    ((art73LlcBoardQuorumAndVoting.expected f).fullyCompliant = .negated ↔
      ¬ (f.attendingDirectors ≤ f.totalDirectors ∧ f.totalDirectors < 2 * f.attendingDirectors) ∨
      ¬ (f.yesVotesOnePerDirector ≤ f.attendingDirectors ∧
          f.attendingDirectors ≤ f.totalDirectors ∧
          f.totalDirectors < 2 * f.yesVotesOnePerDirector) ∨
      f.minutesSignedByAttendingDirectors = .negated) := by
  simp [art73LlcBoardQuorumAndVoting, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, _, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2⟩, ⟨h3, h1, h4⟩, h5⟩

/-- 第 74 条：有限责任公司“可以”设经理（任意性，对比股份公司第 126 条必设经理），由董事会聘任解聘、依章程或董事会授权履职并列席董事会。 -/
@[legal_model] structure Art74Facts where
  companyHasManager : FactStatus
  appointedOrDismissedByBoard : FactStatus
  actsWithinCharterOrBoardGrant : FactStatus
  attendsBoardAsNonVoting : FactStatus

@[legal_model] def art74LlcOptionalManager : LegalModel (Art74Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 74) "1" "有限责任公司可以设经理，由董事会决定聘任或者解聘。")
    "有限责任公司不设经理亦合法；若设经理，须由董事会决定聘任解聘，对董事会负责并依章程或董事会授权行使职权，列席董事会会议。"
    "2023 年修订删去经理法定列举职权，完全交由公司章程与董事会授权确定。"
    (fun f => fsImplies f.companyHasManager
      (FactStatus.all [f.appointedOrDismissedByBoard, f.actsWithinCharterOrBoardGrant, f.attendsBoardAsNonVoting]))
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 74) "2"
      "经理对董事会负责，根据公司章程的规定或者董事会的授权行使职权。经理列席董事会会议。",
      .relatedProvision, "第 74 条第 2 款确定经理授权来源与列席董事会规则。"⟩])
    (externalFacts := ["是否设立经理、董事会聘任决议及授权范围须核验。"])

theorem art74_llc_manager_iff (f : Art74Facts) :
    (art74LlcOptionalManager.expected f = .established ↔
      f.companyHasManager = .negated ∨
      (f.appointedOrDismissedByBoard = .established ∧ f.actsWithinCharterOrBoardGrant = .established ∧
        f.attendsBoardAsNonVoting = .established)) ∧
    (art74LlcOptionalManager.expected f = .negated ↔
      f.companyHasManager = .established ∧
      (f.appointedOrDismissedByBoard = .negated ∨ f.actsWithinCharterOrBoardGrant = .negated ∨
        f.attendsBoardAsNonVoting = .negated)) := by
  simp [art74LlcOptionalManager, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg]

/-- 第 75 条：规模较小或者股东人数较少的有限责任公司，可不设董事会而设一名董事（可兼任经理）。 -/
@[legal_model] structure Art75Facts where
  smallScaleOrFewShareholders : FactStatus
  directorCount : Nat
  alsoServesAsManager : FactStatus

@[legal_model] def art75LlcSoleDirector : LegalModel (Art75Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 75) "1"
      "规模较小或者股东人数较少的有限责任公司，可以不设董事会，设一名董事，行使本法规定的董事会的职权。该董事可以兼任公司经理。")
    "规模较小或股东人数较少的有限责任公司可仅设一名董事行使董事会职权，且无论是否兼任经理均合法（2023 年修订以“一名董事”取代原“执行董事”称谓）。"
    "兼任与否均不阻碍单名董事合法性，保持 `alsoServesAsManager` 未查明状态在结果中可追溯或按逻辑保留。"
    (fun f => FactStatus.all
      [f.smallScaleOrFewShareholders, FactStatus.ofBool (decide (f.directorCount = 1)),
       f.alsoServesAsManager.or f.alsoServesAsManager.not])
    (externalFacts := ["公司规模或股东人数是否符合“较小/较少”标准须结合章程及实务认定。"])

theorem art75_llc_sole_director_iff (f : Art75Facts) :
    (art75LlcSoleDirector.expected f = .established ↔
      f.smallScaleOrFewShareholders = .established ∧ f.directorCount = 1 ∧
      (f.alsoServesAsManager = .established ∨ f.alsoServesAsManager = .negated)) ∧
    (art75LlcSoleDirector.expected f = .negated ↔
      f.smallScaleOrFewShareholders = .negated ∨ f.directorCount ≠ 1) := by
  simp only [art75LlcSoleDirector, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_not_est, fs_not_neg,
    fs_ofBool_est, fs_ofBool_neg, decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨by simp, ?_⟩
  cases f.smallScaleOrFewShareholders <;> cases f.alsoServesAsManager <;> simp

/-! ## 第 76–83 条：有限责任公司监事会与监事 -/

/-- 第 76 条：监事会设立（第 69/83 条除外）、≥3 人且职工代表 ≥1/3、全体过半数选主席及董高不得兼任监事。 -/
@[legal_model] structure Art76Facts where
  exemptByAuditCommitteeOrSmallCompany : FactStatus
  supervisorCount : Nat
  employeeRepSupervisorCount : Nat
  chairElectedByVotes : Nat
  directorOrOfficerConcurrentlySupervisor : FactStatus

@[legal_model] def art76LlcSupervisoryBoard : LegalModel (Art76Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 76) "1" "有限责任公司设监事会，本法第六十九条、第八十三条另有规定的除外。")
    "非豁免有限责任公司设监事会须满足：成员≥3 人、职工代表比例≥1/3（`3 * emp ≥ total`）、主席经全体监事过半数选举产生（`2 * chairVotes > total`），且董事、高级管理人员绝对不得兼任监事。"
    "即便在豁免设监事会情形下，董事与高级管理人员不得兼任监事的隔离禁令依然严格生效。"
    (fun f =>
      let boardOk := FactStatus.all
        [FactStatus.ofBool (decide (3 ≤ f.supervisorCount)),
         FactStatus.ofBool (decide (f.employeeRepSupervisorCount ≤ f.supervisorCount ∧
           f.supervisorCount ≤ 3 * f.employeeRepSupervisorCount)),
         FactStatus.ofBool (decide (f.chairElectedByVotes ≤ f.supervisorCount ∧
           f.supervisorCount < 2 * f.chairElectedByVotes))]
      f.directorOrOfficerConcurrentlySupervisor.not.and
        (f.exemptByAuditCommitteeOrSmallCompany.or boardOk))
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 76) "2"
        "监事会成员为三人以上。监事会成员应当包括股东代表和适当比例的公司职工代表，其中职工代表的比例不得低于三分之一，具体比例由公司章程规定。监事会中的职工代表由公司职工通过职工代表大会、职工大会或者其他形式民主选举产生。",
        .relatedProvision, "第 76 条第 2 款规定 3 人下限与 1/3 职工代表比例。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 76) "3"
        "监事会设主席一人，由全体监事过半数选举产生。监事会主席召集和主持监事会会议；监事会主席不能履行职务或者不履行职务的，由过半数的监事共同推举一名监事召集和主持监事会会议。",
        .relatedProvision, "第 76 条第 3 款规定监事会主席全体过半数选举产生。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 76) "4" "董事、高级管理人员不得兼任监事。",
        .relatedProvision, "第 76 条第 4 款确立董高不得兼任监事绝对禁令。"⟩])
    (externalFacts := ["监事会人数、职工代表民主选举记录及人员兼职情况须核查。"])

theorem art76_llc_supervisory_board_iff (f : Art76Facts) :
    (art76LlcSupervisoryBoard.expected f = .established ↔
      f.directorOrOfficerConcurrentlySupervisor = .negated ∧
      (f.exemptByAuditCommitteeOrSmallCompany = .established ∨
        (3 ≤ f.supervisorCount ∧
         f.employeeRepSupervisorCount ≤ f.supervisorCount ∧
         f.supervisorCount ≤ 3 * f.employeeRepSupervisorCount ∧
         f.chairElectedByVotes ≤ f.supervisorCount ∧
         f.supervisorCount < 2 * f.chairElectedByVotes))) ∧
    (art76LlcSupervisoryBoard.expected f = .negated ↔
      f.directorOrOfficerConcurrentlySupervisor = .established ∨
      (f.exemptByAuditCommitteeOrSmallCompany = .negated ∧
        (f.supervisorCount < 3 ∨
         ¬ (f.employeeRepSupervisorCount ≤ f.supervisorCount ∧
             f.supervisorCount ≤ 3 * f.employeeRepSupervisorCount) ∨
         ¬ (f.chairElectedByVotes ≤ f.supervisorCount ∧
             f.supervisorCount < 2 * f.chairElectedByVotes)))) := by
  simp [art76LlcSupervisoryBoard, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_not_est, fs_not_neg,
    fs_ofBool_est, fs_ofBool_neg, Nat.not_le, and_assoc]

/-- 第 77 条：监事每届固定任期 3 年（对比第 70 条董事“不得超过三年”）、可连任及低于法定人数时强制留任。 -/
@[legal_model] structure Art77Facts where
  termYears : Nat
  termExpiredWithoutReelection : FactStatus
  resignationDropsBelowMinimum : FactStatus

@[legal_model] structure Art77Outcome where
  statutoryFixed3YearTermCompliant : FactStatus
  holdoverDutyRequired : FactStatus

@[legal_model] def art77SupervisorTermAndHoldover : LegalModel (Art77Facts → Art77Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 77) "1" "监事的任期每届为三年。监事任期届满，连选可以连任。")
    "监事每届任期固定为 3 年（不同于第 70 条董事“不得超过三年”的弹性上限）；任期届满未及时改选或辞任致监事会低于法定人数时，原监事须继续履职。"
    "准确反映第 77 条“每届为三年”与第 70 条“不得超过三年”的文本差异。"
    (fun f =>
      { statutoryFixed3YearTermCompliant := FactStatus.ofBool (decide (f.termYears = 3))
        holdoverDutyRequired := f.termExpiredWithoutReelection.or f.resignationDropsBelowMinimum })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 77) "2"
      "监事任期届满未及时改选，或者监事在任期内辞任导致监事会成员低于法定人数的，在改选出的监事就任前，原监事仍应当依照法律、行政法规和公司章程的规定，履行监事职务。",
      .relatedProvision, "第 77 条第 2 款设定监事改选前强制留任义务。"⟩])
    (externalFacts := ["监事任期届次与辞任后剩余监事人数须核查。"])

theorem art77_supervisor_term_iff (f : Art77Facts) :
    ((art77SupervisorTermAndHoldover.expected f).statutoryFixed3YearTermCompliant = .established ↔
      f.termYears = 3) ∧
    ((art77SupervisorTermAndHoldover.expected f).statutoryFixed3YearTermCompliant = .negated ↔
      f.termYears ≠ 3) ∧
    ((art77SupervisorTermAndHoldover.expected f).holdoverDutyRequired = .established ↔
      f.termExpiredWithoutReelection = .established ∨ f.resignationDropsBelowMinimum = .established) ∧
    ((art77SupervisorTermAndHoldover.expected f).holdoverDutyRequired = .negated ↔
      f.termExpiredWithoutReelection = .negated ∧ f.resignationDropsBelowMinimum = .negated) := by
  simp [art77SupervisorTermAndHoldover, LegalModel.literal, fs_ofBool_est, fs_ofBool_neg,
    fs_or_est, fs_or_neg]

/-- 第 70 条与第 77 条任期文本差异定理：2 年任期符合第 70 条董事“不得超过三年”，但不符合第 77 条监事“每届为三年”。 -/
theorem art70_vs_art77_term_asymmetry :
    (art70DirectorTermResignationHoldover.expected ⟨2, .negated, .negated, .negated⟩).termLengthCompliant =
      .established ∧
    (art77SupervisorTermAndHoldover.expected ⟨2, .negated, .negated⟩).statutoryFixed3YearTermCompliant =
      .negated := by
  decide

/-- 第 78 条：监事会七项法定职权（检查财务、监督建议解任、要求纠正、提议/递补召集股东会、提案、依第 189 条起诉、章程职权）。 -/
@[legal_model] structure Art78Facts where
  isStatutorySupervisoryPower : FactStatus
  actingWithinLawAndCharter : FactStatus

@[legal_model] def art78SupervisoryBoardPowers : LegalModel (Art78Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 78) "1"
      "监事会行使下列职权：\n（一）检查公司财务；\n（二）对董事、高级管理人员执行职务的行为进行监督，对违反法律、行政法规、公司章程或者股东会决议的董事、高级管理人员提出解任的建议；\n（三）当董事、高级管理人员的行为损害公司的利益时，要求董事、高级管理人员予以纠正；\n（四）提议召开临时股东会会议，在董事会不履行本法规定的召集和主持股东会会议职责时召集和主持股东会会议；\n（五）向股东会会议提出提案；\n（六）依照本法第一百八十九条的规定，对董事、高级管理人员提起诉讼；\n（七）公司章程规定的其他职权。")
    "监事会在七项法定及章程职权范围内依法履职具有明确法定授权。"
    "股东代表诉讼前置程序详见第八章第 189 条。"
    (fun f => f.isStatutorySupervisoryPower.and f.actingWithinLawAndCharter)
    (externalFacts := ["监事会具体履职行为是否归属七项法定职权须对照核定。"])

theorem art78_supervisory_powers_iff (f : Art78Facts) :
    (art78SupervisoryBoardPowers.expected f = .established ↔
      f.isStatutorySupervisoryPower = .established ∧ f.actingWithinLawAndCharter = .established) ∧
    (art78SupervisoryBoardPowers.expected f = .negated ↔
      f.isStatutorySupervisoryPower = .negated ∨ f.actingWithinLawAndCharter = .negated) := by
  simp [art78SupervisoryBoardPowers, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 79 条：监事列席董事会提出质询/建议权，及经营异常时监事会调查并聘请会计师事务所（费用由公司承担）。 -/
@[legal_model] structure Art79Facts where
  isSupervisor : FactStatus
  abnormalOperationsDetected : FactStatus
  externalAuditAssistanceNecessary : FactStatus

@[legal_model] structure Art79Outcome where
  mayAttendBoardAndQuestion : FactStatus
  mayInvestigateAndHireAccountantAtCompanyCost : FactStatus

@[legal_model] def art79SupervisorAttendanceAndInvestigation : LegalModel (Art79Facts → Art79Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 79) "1" "监事可以列席董事会会议，并对董事会决议事项提出质询或者建议。")
    "监事有权列席董事会并提出质询建议；发现公司经营异常时监事会可调查，必要时可由公司承担费用聘请会计师事务所等协助。"
    "列席质询权为监事个人法定权利，调查聘请权由监事会行使。"
    (fun f =>
      { mayAttendBoardAndQuestion := f.isSupervisor
        mayInvestigateAndHireAccountantAtCompanyCost := FactStatus.all
          [f.isSupervisor, f.abnormalOperationsDetected, f.externalAuditAssistanceNecessary] })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 79) "2"
      "监事会发现公司经营情况异常，可以进行调查；必要时，可以聘请会计师事务所等协助其工作，费用由公司承担。",
      .relatedProvision, "第 79 条第 2 款赋予经营异常调查权及公司付费聘请中介权。"⟩])
    (externalFacts := ["监事资格、公司经营异常事实及聘请中介必要性须核查。"])

theorem art79_supervisor_investigation_iff (f : Art79Facts) :
    ((art79SupervisorAttendanceAndInvestigation.expected f).mayAttendBoardAndQuestion = .established ↔
      f.isSupervisor = .established) ∧
    ((art79SupervisorAttendanceAndInvestigation.expected f).mayAttendBoardAndQuestion = .negated ↔
      f.isSupervisor = .negated) ∧
    ((art79SupervisorAttendanceAndInvestigation.expected f).mayInvestigateAndHireAccountantAtCompanyCost = .established ↔
      f.isSupervisor = .established ∧ f.abnormalOperationsDetected = .established ∧
      f.externalAuditAssistanceNecessary = .established) ∧
    ((art79SupervisorAttendanceAndInvestigation.expected f).mayInvestigateAndHireAccountantAtCompanyCost = .negated ↔
      f.isSupervisor = .negated ∨ f.abnormalOperationsDetected = .negated ∨
      f.externalAuditAssistanceNecessary = .negated) := by
  simp [art79SupervisorAttendanceAndInvestigation, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg]

/-- 第 80 条：监事会可要求董高提交履职报告；董高须如实提供资料且不得妨碍监事会或监事履职。 -/
@[legal_model] structure Art80Facts where
  supervisoryBoardRequestedReport : FactStatus
  officerSubmittedTruthfulReportAndData : FactStatus
  officerObstructedSupervision : FactStatus

@[legal_model] def art80OfficerCooperationWithSupervisors : LegalModel (Art80Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 80) "1" "监事会可以要求董事、高级管理人员提交执行职务的报告。")
    "董事、高级管理人员在监事会要求时须提交履职报告，并须如实提供有关情况资料且不得妨碍监事会或监事行权。"
    "2023 年新增第 80 条第 1 款，强化监事会主动要求报告权。"
    (fun f =>
      (fsImplies f.supervisoryBoardRequestedReport f.officerSubmittedTruthfulReportAndData).and
        f.officerObstructedSupervision.not)
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 80) "2"
      "董事、高级管理人员应当如实向监事会提供有关情况和资料，不得妨碍监事会或者监事行使职权。",
      .relatedProvision, "第 80 条第 2 款要求如实提供资料并禁止妨碍履职。"⟩])
    (externalFacts := ["报告要求通知、提交内容真实性及是否存在妨碍行为须核实。"])

theorem art80_officer_cooperation_iff (f : Art80Facts) :
    (art80OfficerCooperationWithSupervisors.expected f = .established ↔
      (f.supervisoryBoardRequestedReport = .negated ∨ f.officerSubmittedTruthfulReportAndData = .established) ∧
      f.officerObstructedSupervision = .negated) ∧
    (art80OfficerCooperationWithSupervisors.expected f = .negated ↔
      (f.supervisoryBoardRequestedReport = .established ∧ f.officerSubmittedTruthfulReportAndData = .negated) ∨
      f.officerObstructedSupervision = .established) := by
  simp [art80OfficerCooperationWithSupervisors, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg, fs_not_est, fs_not_neg]

/-- 第 81 条：有限责任公司监事会每年至少召开 1 次会议、决议经全体监事过半数一人一票通过及出席监事签名记录。 -/
@[legal_model] structure Art81Facts where
  annualMeetingCount : Nat
  totalSupervisors : Nat
  yesVotesOnePerSupervisor : Nat
  minutesSignedByAttendingSupervisors : FactStatus

@[legal_model] structure Art81Outcome where
  annualFrequencyMet : FactStatus
  resolutionPassed : FactStatus
  fullyCompliant : FactStatus

@[legal_model] def art81LlcSupervisoryBoardMeetings : LegalModel (Art81Facts → Art81Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 81) "1" "监事会每年度至少召开一次会议，监事可以提议召开临时监事会会议。")
    "有限责任公司监事会每年度至少召开 1 次会议（对比股份有限公司第 132 条每 6 个月至少 1 次），决议须经全体监事过半数（一人一票）通过，并由出席监事在会议记录上签名。"
    "2023 年修订在第 81 条第 4 款新增监事会表决“应当一人一票”明文规定。"
    (fun f =>
      let freqOk := FactStatus.ofBool (decide (1 ≤ f.annualMeetingCount))
      let voteOk := FactStatus.ofBool (decide (f.yesVotesOnePerSupervisor ≤ f.totalSupervisors ∧
        f.totalSupervisors < 2 * f.yesVotesOnePerSupervisor))
      { annualFrequencyMet := freqOk
        resolutionPassed := voteOk
        fullyCompliant := FactStatus.all [freqOk, voteOk, f.minutesSignedByAttendingSupervisors] })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 81) "2" "监事会的议事方式和表决程序，除本法有规定的外，由公司章程规定。",
        .relatedProvision, "第 81 条第 2 款保留章程补充议事规则。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 81) "3" "监事会决议应当经全体监事的过半数通过。",
        .relatedProvision, "第 81 条第 3 款要求全体监事过半数通过。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 81) "4" "监事会决议的表决，应当一人一票。",
        .relatedProvision, "第 81 条第 4 款确立监事会一人一票原则。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 81) "5" "监事会应当对所议事项的决定作成会议记录，出席会议的监事应当在会议记录上签名。",
        .relatedProvision, "第 81 条第 5 款要求出席监事签名留存记录。"⟩])
    (externalFacts := ["年度会议次数、全体监事总数、赞成票与会议记录签名须核查。"])

theorem art81_llc_supervisory_meetings_iff (f : Art81Facts) :
    ((art81LlcSupervisoryBoardMeetings.expected f).annualFrequencyMet = .established ↔
      1 ≤ f.annualMeetingCount) ∧
    ((art81LlcSupervisoryBoardMeetings.expected f).annualFrequencyMet = .negated ↔
      f.annualMeetingCount = 0) ∧
    ((art81LlcSupervisoryBoardMeetings.expected f).resolutionPassed = .established ↔
      f.yesVotesOnePerSupervisor ≤ f.totalSupervisors ∧
      f.totalSupervisors < 2 * f.yesVotesOnePerSupervisor) ∧
    ((art81LlcSupervisoryBoardMeetings.expected f).resolutionPassed = .negated ↔
      ¬ (f.yesVotesOnePerSupervisor ≤ f.totalSupervisors ∧
          f.totalSupervisors < 2 * f.yesVotesOnePerSupervisor)) ∧
    ((art81LlcSupervisoryBoardMeetings.expected f).fullyCompliant = .established ↔
      1 ≤ f.annualMeetingCount ∧
      f.yesVotesOnePerSupervisor ≤ f.totalSupervisors ∧
      f.totalSupervisors < 2 * f.yesVotesOnePerSupervisor ∧
      f.minutesSignedByAttendingSupervisors = .established) ∧
    ((art81LlcSupervisoryBoardMeetings.expected f).fullyCompliant = .negated ↔
      f.annualMeetingCount = 0 ∨
      ¬ (f.yesVotesOnePerSupervisor ≤ f.totalSupervisors ∧
          f.totalSupervisors < 2 * f.yesVotesOnePerSupervisor) ∨
      f.minutesSignedByAttendingSupervisors = .negated) := by
  simp [art81LlcSupervisoryBoardMeetings, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg, Nat.not_le, Nat.lt_one_iff, and_assoc]

/-- 第 82 条：监事会行使职权所必需的费用，由公司承担。 -/
@[legal_model] structure Art82Facts where
  expenseNecessaryForSupervisoryPower : FactStatus
  companyBearsExpense : FactStatus

@[legal_model] def art82SupervisoryBoardExpenses : LegalModel (Art82Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 82) "1" "监事会行使职权所必需的费用，由公司承担。")
    "凡属监事会依法行使职权所必需的费用，均应由公司承担。"
    "非必要或越权开支不在强制由公司承担之列。"
    (fun f => fsImplies f.expenseNecessaryForSupervisoryPower f.companyBearsExpense)
    (externalFacts := ["费用是否属履职必需及实际报销承担情况须核验。"])

theorem art82_supervisory_expenses_iff (f : Art82Facts) :
    (art82SupervisoryBoardExpenses.expected f = .established ↔
      f.expenseNecessaryForSupervisoryPower = .negated ∨ f.companyBearsExpense = .established) ∧
    (art82SupervisoryBoardExpenses.expected f = .negated ↔
      f.expenseNecessaryForSupervisoryPower = .established ∧ f.companyBearsExpense = .negated) := by
  simp [art82SupervisoryBoardExpenses, LegalModel.literal, fs_implies_est, fs_implies_neg]

/-- 第 83 条：规模较小或股东人数较少的有限责任公司可设 1 名监事，或**经全体股东一致同意不设监事**。 -/
@[legal_model] structure Art83Facts where
  smallScaleOrFewShareholders : FactStatus
  supervisorCount : Nat
  unanimousShareholderConsentToNoSupervisor : FactStatus

@[legal_model] def art83SmallLlcSupervisorExemption : LegalModel (Art83Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 83) "1"
      "规模较小或者股东人数较少的有限责任公司，可以不设监事会，设一名监事，行使本法规定的监事会的职权；经全体股东一致同意，也可以不设监事。")
    "规模较小或股东人数较少的有限责任公司，可设 1 名监事，亦可经全体股东一致同意完全不设监事（对比股份有限公司第 133 条仅允许设 1 名监事而无全体股东一致同意免设选项）。"
    "2023 年修订首次赋予小规模有限责任公司经全体股东一致同意彻底不设监事的制度空间。"
    (fun f =>
      let oneSup := FactStatus.ofBool (decide (f.supervisorCount = 1))
      let zeroSup := (FactStatus.ofBool (decide (f.supervisorCount = 0))).and
        f.unanimousShareholderConsentToNoSupervisor
      f.smallScaleOrFewShareholders.and (oneSup.or zeroSup))
    (externalFacts := ["公司规模/股东人数、监事人数及全体股东一致同意书面决议须核实。"])

theorem art83_small_llc_supervisor_iff (f : Art83Facts) :
    (art83SmallLlcSupervisorExemption.expected f = .established ↔
      f.smallScaleOrFewShareholders = .established ∧
      (f.supervisorCount = 1 ∨
        (f.supervisorCount = 0 ∧ f.unanimousShareholderConsentToNoSupervisor = .established))) ∧
    (art83SmallLlcSupervisorExemption.expected f = .negated ↔
      f.smallScaleOrFewShareholders = .negated ∨
      (f.supervisorCount ≠ 1 ∧
        (f.supervisorCount ≠ 0 ∨ f.unanimousShareholderConsentToNoSupervisor = .negated))) := by
  simp [art83SmallLlcSupervisorExemption, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_ofBool_est, fs_ofBool_neg]

end CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.LlcGovernance
