import CnLaw.Semantics.CivilCommercial.Company.Part1Common
import CnLaw.Semantics.CivilCommercial.Company.LlcGovernance

/-!
# 《中华人民共和国公司法》第五章第二节至第四节股份有限公司治理机构（第 111–115、117–133 条）

正式法名：《中华人民共和国公司法》（2023 年 12 月 29 日第二次修订，2024 年 7 月 1 日施行，
法律编号 `cn_03_007`，版别键 `2023-12-29`）。

## 模块范围与阅读导航
本模块完整建模第五章第二节至第四节全部 **22 条**未建模条文（第 111–115、117–133 条；第 116 条表决权与特别决议门槛已由既有模块 `Company.ReductionRepurchase` 覆盖登记，本模块不重复登记）：
- 第 111–115、117–119 条：股份公司股东会职权与一人股份公司准用、年会与 2 个月内召开临时股东会六项情形（含未弥补亏损达股本 1/3、10% 股东请求）、三级召集顺位（含连续 90 日以上 10% 股东自行召集与 10 日书面答复）、20 日/15 日提前通知（含精确公历双候选分歧）及 1% 股东 10 日前临时提案（禁止公司提高持股比例、2 日内通知其他股东）、累积投票制、代理出席授权委托书与会议记录签名保存；
- 第 120–129 条：董事会设立与准用规则、**股份公司审计委员会（≥3 名、过半数非执行且独立、过半数一人一票，对比有限公司第 69 条）**、董事长/副董事长全体过半数选举及履职顺位、每年度至少两次董事会与 10 日前通知全员董监及 10 日内召集临时董事会、过半数出席与全体过半数一人一票、书面委托其他董事与异议记入记录免责、**必设经理（对比有限公司第 74 条“可以设经理”）**、董事兼任经理、小规模股份公司单名董事与董监高报酬定期披露；
- 第 130–133 条：股份公司监事会（≥3 人且职工代表 ≥1/3、设主席并可设副主席）、准用第 78–80 条及必要费用承担、**每 6 个月至少召开 1 次会议（对比有限公司第 81 条每年 1 次）**与小规模股份公司单名监事（**对比有限公司第 83 条，无全体股东一致同意不设监事选项**）。
-/

namespace CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.JscGovernance
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance
open CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.LlcGovernance

/-! ## 第 111–115、117–119 条：股份有限公司股东会 -/

/-- 第 111 条：股份有限公司股东会由全体股东组成，是公司权力机构，依法行使职权。 -/
@[legal_model] structure Art111Facts where
  composedOfAllShareholders : FactStatus
  exercisesPowersPerLaw : FactStatus

@[legal_model] def art111JscShareholdersMeeting : LegalModel (Art111Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 111) "1" "股份有限公司股东会由全体股东组成。股东会是公司的权力机构，依照本法行使职权。")
    "股份有限公司股东会由全体股东组成并依法行使权力机构职权。"
    "一人股份有限公司不设股东会准用第 60 条（见第 112 条第 2 款）。"
    (fun f => f.composedOfAllShareholders.and f.exercisesPowersPerLaw)
    (externalFacts := ["全体股东构成与职权行使合法性须核验。"])

theorem art111_jsc_meeting_iff (f : Art111Facts) :
    (art111JscShareholdersMeeting.expected f = .established ↔
      f.composedOfAllShareholders = .established ∧ f.exercisesPowersPerLaw = .established) ∧
    (art111JscShareholdersMeeting.expected f = .negated ↔
      f.composedOfAllShareholders = .negated ∨ f.exercisesPowersPerLaw = .negated) := by
  simp [art111JscShareholdersMeeting, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 112 条：准用第 59 条第 1–2 款（股东会职权与授权董事会发债，注意未准用第 59 条第 3 款全体书面免开会）及第 60 条一人公司不设股东会。 -/
@[legal_model] structure Art112Facts where
  exercisesArt59p1p2Powers : FactStatus
  isSingleShareholderJsc : FactStatus
  singleShareholderWrittenDecisionKept : FactStatus

@[legal_model] structure Art112Outcome where
  jscMeetingPowersValid : FactStatus
  singleShareholderJscDecisionCompliant : FactStatus

@[legal_model] def art112JscPowersAndSingleShareholder : LegalModel (Art112Facts → Art112Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 112) "1" "本法第五十九条第一款、第二款关于有限责任公司股东会职权的规定，适用于股份有限公司股东会。")
    "股份有限公司股东会准用第 59 条第 1–2 款职权与授权发债规则（不含第 59 条第 3 款全体书面免开会），且一人股份有限公司准用第 60 条不设股东会并书面签章置备决定。"
    "准确保留仅准用第 59 条第 1、2 款而不准用第 3 款的法条边界。"
    (fun f =>
      { jscMeetingPowersValid := f.exercisesArt59p1p2Powers
        singleShareholderJscDecisionCompliant :=
          fsImplies f.isSingleShareholderJsc f.singleShareholderWrittenDecisionKept })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 112) "2"
      "本法第六十条关于只有一个股东的有限责任公司不设股东会的规定，适用于只有一个股东的股份有限公司。",
      .relatedProvision, "第 112 条第 2 款准用第 60 条于一人股份有限公司。"⟩])
    (externalFacts := ["股东人数及书面决定置备状态须核查。"])

theorem art112_jsc_powers_iff (f : Art112Facts) :
    ((art112JscPowersAndSingleShareholder.expected f).jscMeetingPowersValid = .established ↔
      f.exercisesArt59p1p2Powers = .established) ∧
    ((art112JscPowersAndSingleShareholder.expected f).jscMeetingPowersValid = .negated ↔
      f.exercisesArt59p1p2Powers = .negated) ∧
    ((art112JscPowersAndSingleShareholder.expected f).singleShareholderJscDecisionCompliant = .established ↔
      f.isSingleShareholderJsc = .negated ∨ f.singleShareholderWrittenDecisionKept = .established) ∧
    ((art112JscPowersAndSingleShareholder.expected f).singleShareholderJscDecisionCompliant = .negated ↔
      f.isSingleShareholderJsc = .established ∧ f.singleShareholderWrittenDecisionKept = .negated) := by
  simp [art112JscPowersAndSingleShareholder, LegalModel.literal, fs_implies_est, fs_implies_neg]

/-- 第 113 条：股东会每年召开一次年会；具备六项情形之一的应当在 2 个月内（`Ymd.addMonthsClamped?`）召开临时股东会。 -/
@[legal_model] structure Art113Facts where
  currentDirectors : Nat
  charterDirectors : Nat
  statutoryMinDirectors : Nat
  totalShareCapitalFen : Nat
  uncoveredLossFen : Nat
  totalShares : Nat
  requestingShares : Nat
  boardDeemsNecessary : FactStatus
  supervisoryBoardProposed : FactStatus
  otherCharterTrigger : FactStatus
  triggerDate : Ymd
  convenedDate : Ymd

@[legal_model] structure Art113Outcome where
  extraordinaryMeetingRequired : FactStatus
  convenedWithin2Months : Option Bool

@[legal_model] def art113JscExtraordinaryMeeting : LegalModel (Art113Facts → Art113Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 113) "1"
      "股东会应当每年召开一次年会。有下列情形之一的，应当在两个月内召开临时股东会会议：\n（一）董事人数不足本法规定人数或者公司章程所定人数的三分之二时；\n（二）公司未弥补的亏损达股本总额三分之一时；\n（三）单独或者合计持有公司百分之十以上股份的股东请求时；\n（四）董事会认为必要时；\n（五）监事会提议召开时；\n（六）公司章程规定的其他情形。")
    "具备董事不足法定人数或章程人数 2/3（`3 * cur < 2 * charter`）、未弥补亏损达股本 1/3（`3 * loss ≥ capital`）、持股 10% 以上股东请求（`10 * req ≥ total`）、董事会认为必要、监事会提议或章程规定情形之一的，须于 2 个自然月内召开临时股东会。"
    "注意第 113 条第（三）项请求召开临时股东会仅要求持股 10% 以上，并无连续 90 日持股期限门槛（90 日门槛仅适用于第 114 条第 2 款股东自行召集）。"
    (fun f =>
      let t1 := FactStatus.ofBool (decide (f.currentDirectors < f.statutoryMinDirectors ∨
        3 * f.currentDirectors < 2 * f.charterDirectors))
      let t2 := FactStatus.ofBool (decide (0 < f.totalShareCapitalFen ∧
        f.totalShareCapitalFen ≤ 3 * f.uncoveredLossFen))
      let t3 := FactStatus.ofBool (decide (0 < f.totalShares ∧
        f.requestingShares ≤ f.totalShares ∧ f.totalShares ≤ 10 * f.requestingShares))
      { extraordinaryMeetingRequired := fsAny
          [t1, t2, t3, f.boardDeemsNecessary, f.supervisoryBoardProposed, f.otherCharterTrigger]
        convenedWithin2Months := withinCalendarMonths f.triggerDate f.convenedDate 2 })
    (externalFacts := ["董事人数、未弥补亏损数额（分）、请求股东持股比例及 2 个月起算日须核实。"])

theorem art113_extraordinary_meeting_iff (f : Art113Facts) :
    ((art113JscExtraordinaryMeeting.expected f).extraordinaryMeetingRequired = .established ↔
      (f.currentDirectors < f.statutoryMinDirectors ∨ 3 * f.currentDirectors < 2 * f.charterDirectors) ∨
      (0 < f.totalShareCapitalFen ∧ f.totalShareCapitalFen ≤ 3 * f.uncoveredLossFen) ∨
      (0 < f.totalShares ∧ f.requestingShares ≤ f.totalShares ∧ f.totalShares ≤ 10 * f.requestingShares) ∨
      f.boardDeemsNecessary = .established ∨ f.supervisoryBoardProposed = .established ∨
      f.otherCharterTrigger = .established) ∧
    ((art113JscExtraordinaryMeeting.expected f).extraordinaryMeetingRequired = .negated ↔
      ¬ (f.currentDirectors < f.statutoryMinDirectors ∨ 3 * f.currentDirectors < 2 * f.charterDirectors) ∧
      ¬ (0 < f.totalShareCapitalFen ∧ f.totalShareCapitalFen ≤ 3 * f.uncoveredLossFen) ∧
      ¬ (0 < f.totalShares ∧ f.requestingShares ≤ f.totalShares ∧ f.totalShares ≤ 10 * f.requestingShares) ∧
      f.boardDeemsNecessary = .negated ∧ f.supervisoryBoardProposed = .negated ∧
      f.otherCharterTrigger = .negated) ∧
    (art113JscExtraordinaryMeeting.expected f).convenedWithin2Months =
      withinCalendarMonths f.triggerDate f.convenedDate 2 := by
  simp [art113JscExtraordinaryMeeting, LegalModel.literal, fsAny,
    fs_or_est, fs_or_neg, fs_ofBool_est, fs_ofBool_neg]

/-- 第 114 条：股份公司股东会三级召集顺位、连续 90 日以上 10% 股东自行召集及 10 日内书面答复机制（2023 年新增第 3 款）。 -/
@[legal_model] structure Art114Facts where
  boardFailsToConvene : FactStatus
  supervisoryBoardFailsToConvene : FactStatus
  totalShares : Nat
  holderShares : Nat
  continuousHoldingDays : Nat
  requestReceiptDate : Ymd
  writtenDecisionReplyDate : Ymd
  writtenReplyIssued : FactStatus

@[legal_model] structure Art114Outcome where
  shareholderMaySelfConvene : FactStatus
  tenDayWrittenReplyCompliant : Option FactStatus

@[legal_model] def art114JscConvocationAndTenDayReply : LegalModel (Art114Facts → Art114Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 114) "1"
      "股东会会议由董事会召集，董事长主持；董事长不能履行职务或者不履行职务的，由副董事长主持；副董事长不能履行职务或者不履行职务的，由过半数的董事共同推举一名董事主持。")
    "董事会及监事会均不履职时，须连续 90 日以上单独或合计持有 10% 以上股份的股东方可自行召集主持；10% 以上股东请求召开临时股东会时，董事会、监事会须自收到请求起 10 日内决定是否召开并书面答复。"
    "显式刻画第 114 条第 2 款自行召集附加 90 日连续持股要求（对比有限公司第 63 条无 90 日要求）及 2023 年新增第 3 款 10 日书面答复期限。"
    (fun f =>
      let tenPct := FactStatus.ofBool (decide (0 < f.totalShares ∧
        f.holderShares ≤ f.totalShares ∧ f.totalShares ≤ 10 * f.holderShares))
      let days90 := FactStatus.ofBool (decide (90 ≤ f.continuousHoldingDays))
      { shareholderMaySelfConvene := FactStatus.all
          [f.boardFailsToConvene, f.supervisoryBoardFailsToConvene, tenPct, days90]
        tenDayWrittenReplyCompliant :=
          (withinCalendarDays f.requestReceiptDate f.writtenDecisionReplyDate 10 false).map fun ok =>
            f.writtenReplyIssued.and (FactStatus.ofBool ok) })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 114) "2"
        "董事会不能履行或者不履行召集股东会会议职责的，监事会应当及时召集和主持；监事会不召集和主持的，连续九十日以上单独或者合计持有公司百分之十以上股份的股东可以自行召集和主持。",
        .relatedProvision, "第 114 条第 2 款规定 90 日连续持股 + 10% 股份自行召集条件。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 114) "3"
        "单独或者合计持有公司百分之十以上股份的股东请求召开临时股东会会议的，董事会、监事会应当在收到请求之日起十日内作出是否召开临时股东会会议的决定，并书面答复股东。",
        .relatedProvision, "第 114 条第 3 款新增 10 日书面答复义务。"⟩])
    (externalFacts := ["连续持股天数、持股比例、董事会/监事会不履职状态及 10 日书面答复日期须核实。"])

theorem art114_jsc_convocation_iff (f : Art114Facts) :
    ((art114JscConvocationAndTenDayReply.expected f).shareholderMaySelfConvene = .established ↔
      f.boardFailsToConvene = .established ∧ f.supervisoryBoardFailsToConvene = .established ∧
      0 < f.totalShares ∧ f.holderShares ≤ f.totalShares ∧ f.totalShares ≤ 10 * f.holderShares ∧
      90 ≤ f.continuousHoldingDays) ∧
    ((art114JscConvocationAndTenDayReply.expected f).shareholderMaySelfConvene = .negated ↔
      f.boardFailsToConvene = .negated ∨ f.supervisoryBoardFailsToConvene = .negated ∨
      ¬ (0 < f.totalShares ∧ f.holderShares ≤ f.totalShares ∧ f.totalShares ≤ 10 * f.holderShares) ∨
      f.continuousHoldingDays < 90) ∧
    (art114JscConvocationAndTenDayReply.expected f).tenDayWrittenReplyCompliant =
      ((withinCalendarDays f.requestReceiptDate f.writtenDecisionReplyDate 10 false).map fun ok =>
        f.writtenReplyIssued.and (FactStatus.ofBool ok)) := by
  simp [art114JscConvocationAndTenDayReply, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg, Nat.not_le, and_assoc]

/-- 第 115 条：年会 20 日前/临时会 15 日前通知（双计日口径）、1% 股东 10 日前临时提案（禁提高比例、2 日内通知）、公开发行公告与未列明事项不得决议。 -/
@[legal_model] structure Art115Facts where
  isExtraordinaryMeeting : FactStatus
  noticeDate : Ymd
  meetingDate : Ymd
  isPublicOfferingCompany : FactStatus
  notifiedByAnnouncement : FactStatus
  totalShares : Nat
  proposerShares : Nat
  proposalSubmitDate : Ymd
  boardForwardDate : Ymd
  proposalClearAndLawfulAndInCompetence : FactStatus
  companyRaisedProposalRatioAbove1Pct : FactStatus
  matterListedInNotice : FactStatus

@[legal_model] structure Art115Outcome where
  noticeWindowInclusive : Option FactStatus
  noticeWindowStrict : Option FactStatus
  proposal1PctAnd10DayInclusive : Option FactStatus
  boardForwardedWithin2Days : Option Bool
  companyNoRatioInflationCompliant : FactStatus
  resolutionPermittedOnMatter : FactStatus

@[legal_model] def art115NoticeAndShareholderProposal : LegalModel (Art115Facts → Art115Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 115) "1"
      "召开股东会会议，应当将会议召开的时间、地点和审议的事项于会议召开二十日前通知各股东；临时股东会会议应当于会议召开十五日前通知各股东。")
    "年会 20 日前、临时会 15 日前通知（公开发行股份公司须以公告方式通知）；单独或合计持股 1% 以上股东（2023 年由 3% 降至 1% 且禁止公司提高比例）可在会前 10 日提出明确合法且属股东会职权的书面临时提案，董事会须于收到后 2 日内通知其他股东并提交审议；股东会不得对通知未列明事项作出决议。"
    "对年会 20 日与临时会 15 日同时输出含端点与严格早于两口径，保持三值不塌缩。"
    (fun f =>
      let formOk := fsImplies f.isPublicOfferingCompany f.notifiedByAnnouncement
      let annInc := meetsAdvanceNoticeDays f.noticeDate f.meetingDate 20 false
      let extInc := meetsAdvanceNoticeDays f.noticeDate f.meetingDate 15 false
      let annStr := meetsAdvanceNoticeDays f.noticeDate f.meetingDate 20 true
      let extStr := meetsAdvanceNoticeDays f.noticeDate f.meetingDate 15 true
      let onePct := FactStatus.ofBool (decide (0 < f.totalShares ∧
        f.proposerShares ≤ f.totalShares ∧ f.totalShares ≤ 100 * f.proposerShares))
      { noticeWindowInclusive :=
          match annInc, extInc with
          | some a, some e => some (formOk.and
              ((f.isExtraordinaryMeeting.and (FactStatus.ofBool e)).or
                (f.isExtraordinaryMeeting.not.and (FactStatus.ofBool a))))
          | _, _ => none
        noticeWindowStrict :=
          match annStr, extStr with
          | some a, some e => some (formOk.and
              ((f.isExtraordinaryMeeting.and (FactStatus.ofBool e)).or
                (f.isExtraordinaryMeeting.not.and (FactStatus.ofBool a))))
          | _, _ => none
        proposal1PctAnd10DayInclusive :=
          (meetsAdvanceNoticeDays f.proposalSubmitDate f.meetingDate 10 false).map fun ok =>
            FactStatus.all [onePct, FactStatus.ofBool ok, f.proposalClearAndLawfulAndInCompetence]
        boardForwardedWithin2Days := withinCalendarDays f.proposalSubmitDate f.boardForwardDate 2 false
        companyNoRatioInflationCompliant := f.companyRaisedProposalRatioAbove1Pct.not
        resolutionPermittedOnMatter := f.matterListedInNotice })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 115) "2"
        "单独或者合计持有公司百分之一以上股份的股东，可以在股东会会议召开十日前提出临时提案并书面提交董事会。临时提案应当有明确议题和具体决议事项。董事会应当在收到提案后二日内通知其他股东，并将该临时提案提交股东会审议；但临时提案违反法律、行政法规或者公司章程的规定，或者不属于股东会职权范围的除外。公司不得提高提出临时提案股东的持股比例。",
        .relatedProvision, "第 115 条第 2 款将临时提案持股门槛降至 1% 并禁止公司提高该比例。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 115) "3" "公开发行股份的公司，应当以公告方式作出前两款规定的通知。",
        .relatedProvision, "第 115 条第 3 款要求公开发行股份公司以公告方式通知。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 115) "4" "股东会不得对通知中未列明的事项作出决议。",
        .relatedProvision, "第 115 条第 4 款禁止对通知未列明事项作出决议。"⟩])
    (externalFacts := ["会议类型、通知公告日、提案持股比例、提交/转通知日期及议题列明状态须核实。"])

theorem art115_notice_and_proposal_iff (f : Art115Facts) :
    (art115NoticeAndShareholderProposal.expected f).noticeWindowInclusive =
      (match meetsAdvanceNoticeDays f.noticeDate f.meetingDate 20 false,
             meetsAdvanceNoticeDays f.noticeDate f.meetingDate 15 false with
       | some a, some e => some ((fsImplies f.isPublicOfferingCompany f.notifiedByAnnouncement).and
           ((f.isExtraordinaryMeeting.and (FactStatus.ofBool e)).or
             (f.isExtraordinaryMeeting.not.and (FactStatus.ofBool a))))
       | _, _ => none) ∧
    (art115NoticeAndShareholderProposal.expected f).noticeWindowStrict =
      (match meetsAdvanceNoticeDays f.noticeDate f.meetingDate 20 true,
             meetsAdvanceNoticeDays f.noticeDate f.meetingDate 15 true with
       | some a, some e => some ((fsImplies f.isPublicOfferingCompany f.notifiedByAnnouncement).and
           ((f.isExtraordinaryMeeting.and (FactStatus.ofBool e)).or
             (f.isExtraordinaryMeeting.not.and (FactStatus.ofBool a))))
       | _, _ => none) ∧
    (art115NoticeAndShareholderProposal.expected f).proposal1PctAnd10DayInclusive =
      ((meetsAdvanceNoticeDays f.proposalSubmitDate f.meetingDate 10 false).map fun ok =>
        FactStatus.all
          [FactStatus.ofBool (decide (0 < f.totalShares ∧
            f.proposerShares ≤ f.totalShares ∧ f.totalShares ≤ 100 * f.proposerShares)),
           FactStatus.ofBool ok, f.proposalClearAndLawfulAndInCompetence]) ∧
    (art115NoticeAndShareholderProposal.expected f).boardForwardedWithin2Days =
      withinCalendarDays f.proposalSubmitDate f.boardForwardDate 2 false ∧
    ((art115NoticeAndShareholderProposal.expected f).companyNoRatioInflationCompliant = .established ↔
      f.companyRaisedProposalRatioAbove1Pct = .negated) ∧
    ((art115NoticeAndShareholderProposal.expected f).companyNoRatioInflationCompliant = .negated ↔
      f.companyRaisedProposalRatioAbove1Pct = .established) ∧
    ((art115NoticeAndShareholderProposal.expected f).resolutionPermittedOnMatter = .established ↔
      f.matterListedInNotice = .established) ∧
    ((art115NoticeAndShareholderProposal.expected f).resolutionPermittedOnMatter = .negated ↔
      f.matterListedInNotice = .negated) := by
  simp [art115NoticeAndShareholderProposal, LegalModel.literal, fs_not_est, fs_not_neg]

/-- 第 115 条第 1 款年会“二十日前”候选解释 A（含第 20 日 `d ≥ 20`，待复核）。 -/
@[legal_model] def art115Annual20InclusiveCandidate : LegalModel (Candidate (Ymd × Ymd)) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 115) "1"
      "召开股东会会议，应当将会议召开的时间、地点和审议的事项于会议召开二十日前通知各股东；临时股东会会议应当于会议召开十五日前通知各股东。")
    "候选解释 A：年会通知日距开会日恰好满 20 日（`d ≥ 20`）即合规。"
    "标为 `.unverified` 候选解释，与严格早于 20 日口径并列。"
    { id := "company_art115_20days_inclusive"
      provisionId := "cn_03_007#art115.1"
      methods := [.literal]
      basis := { kind := .statutoryText
                 sourceTitle := "中华人民共和国公司法第115条第1款（含第20日口径）"
                 effectiveDate := some 20240701
                 scopeNote := "d ≥ 20 含边界日" }
      status := .unverified
      applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.1.toOrdinal ≤ p.2.toOrdinal
      holds := fun p => meetsAdvanceNoticeDays p.1 p.2 20 false = some true }

/-- 第 115 条第 1 款年会“二十日前”候选解释 B（严格早于 `d > 20`，待复核）。 -/
@[legal_model] def art115Annual20StrictCandidate : LegalModel (Candidate (Ymd × Ymd)) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 115) "1"
      "召开股东会会议，应当将会议召开的时间、地点和审议的事项于会议召开二十日前通知各股东；临时股东会会议应当于会议召开十五日前通知各股东。")
    "候选解释 B：年会通知日距开会日须严格大于 20 日（`d > 20`）才合规。"
    "标为 `.unverified` 候选解释，与含第 20 日口径并列。"
    { id := "company_art115_20days_strict"
      provisionId := "cn_03_007#art115.1"
      methods := [.literal]
      basis := { kind := .statutoryText
                 sourceTitle := "中华人民共和国公司法第115条第1款（严格早于20日口径）"
                 effectiveDate := some 20240701
                 scopeNote := "d > 20 严格早于边界日" }
      status := .unverified
      applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.1.toOrdinal ≤ p.2.toOrdinal
      holds := fun p => meetsAdvanceNoticeDays p.1 p.2 20 true = some true }

theorem art115_20day_candidates_exact_disagreement_iff (noticeDate meetingDate : Ymd)
    (hv1 : noticeDate.valid = true) (hv2 : meetingDate.valid = true)
    (hord : noticeDate.toOrdinal ≤ meetingDate.toOrdinal) :
    (art115Annual20InclusiveCandidate.expected.holds (noticeDate, meetingDate) ∧
      ¬ art115Annual20StrictCandidate.expected.holds (noticeDate, meetingDate)) ↔
    meetingDate.toOrdinal - noticeDate.toOrdinal = 20 := by
  simp only [art115Annual20InclusiveCandidate, art115Annual20StrictCandidate, LegalModel.literal,
    meetsAdvanceNoticeDays, calendarDaysBetween?, hv1, hv2, hord, decide_true, Bool.and_self,
    ↓reduceIte, Option.map_some, Option.some.injEq, Bool.false_eq_true, decide_eq_true_eq]
  omega

theorem art115_20day_candidates_disagree_witness :
    DisagreeOn
      (fun p : Ymd × Ymd => p.1.valid = true ∧ p.2.valid = true ∧ p.1.toOrdinal ≤ p.2.toOrdinal)
      art115Annual20InclusiveCandidate.expected.holds
      art115Annual20StrictCandidate.expected.holds := by
  refine ⟨(⟨2025, 5, 1⟩, ⟨2025, 5, 21⟩), by decide, Or.inl ?_⟩
  simp only [art115Annual20InclusiveCandidate, art115Annual20StrictCandidate, LegalModel.literal]
  exact ⟨by decide, by decide⟩

/-- 第 117 条：累积投票制（每股拥有与应选董事或监事人数相同的表决权，总票数 `shares * seats` 可集中使用）。 -/
@[legal_model] structure Art117Facts where
  authorizedByCharterOrMeeting : FactStatus
  heldShares : Nat
  seatsToElect : Nat
  castVotesTotal : Nat

@[legal_model] structure Art117Outcome where
  cumulativeVotingEnabled : FactStatus
  maxCumulativeVotes : Nat
  voteAllocationWithinLimit : FactStatus

@[legal_model] def art117CumulativeVoting : LegalModel (Art117Facts → Art117Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 117) "1" "股东会选举董事、监事，可以按照公司章程的规定或者股东会的决议，实行累积投票制。")
    "依章程或股东会决议实行累积投票制时，每一股份拥有与应选董事或监事人数相同的表决权，股东总票数 `heldShares * seatsToElect` 可集中投给一名或多名候选人，总投出票数不得超过该上限。"
    "精确整数乘法计算累积总票数。"
    (fun f =>
      let cap := f.heldShares * f.seatsToElect
      { cumulativeVotingEnabled := f.authorizedByCharterOrMeeting
        maxCumulativeVotes := cap
        voteAllocationWithinLimit :=
          f.authorizedByCharterOrMeeting.and (FactStatus.ofBool (decide (f.castVotesTotal ≤ cap))) })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 117) "2"
      "本法所称累积投票制，是指股东会选举董事或者监事时，每一股份拥有与应选董事或者监事人数相同的表决权，股东拥有的表决权可以集中使用。",
      .relatedProvision, "第 117 条第 2 款界定累积投票制总票数计算公式。"⟩])
    (externalFacts := ["章程或决议是否启用累积投票制、持股数、应选席位数及实际投出票数须核实。"])

theorem art117_cumulative_voting_iff (f : Art117Facts) :
    ((art117CumulativeVoting.expected f).cumulativeVotingEnabled = .established ↔
      f.authorizedByCharterOrMeeting = .established) ∧
    ((art117CumulativeVoting.expected f).cumulativeVotingEnabled = .negated ↔
      f.authorizedByCharterOrMeeting = .negated) ∧
    (art117CumulativeVoting.expected f).maxCumulativeVotes = f.heldShares * f.seatsToElect ∧
    ((art117CumulativeVoting.expected f).voteAllocationWithinLimit = .established ↔
      f.authorizedByCharterOrMeeting = .established ∧ f.castVotesTotal ≤ f.heldShares * f.seatsToElect) ∧
    ((art117CumulativeVoting.expected f).voteAllocationWithinLimit = .negated ↔
      f.authorizedByCharterOrMeeting = .negated ∨ f.heldShares * f.seatsToElect < f.castVotesTotal) := by
  simp [art117CumulativeVoting, LegalModel.literal, fs_and_est, fs_and_neg,
    fs_ofBool_est, fs_ofBool_neg, Nat.not_le]

/-- 第 118 条：股东委托代理人出席股东会须明确事项、权限和期限，提交授权委托书并在授权范围内行使表决权。 -/
@[legal_model] structure Art118Facts where
  specifiesMattersAuthorityAndTerm : FactStatus
  proxySubmittedToCompany : FactStatus
  votesWithinAuthorizedScope : FactStatus

@[legal_model] def art118ShareholderProxy : LegalModel (Art118Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 118) "1"
      "股东委托代理人出席股东会会议的，应当明确代理人代理的事项、权限和期限；代理人应当向公司提交股东授权委托书，并在授权范围内行使表决权。")
    "2023 年修订增设委托代理人须明确“事项、权限和期限”三要素，并须向公司提交授权委托书且在授权范围内表决。"
    "越权代理表决之效力结合民法典代理编认定。"
    (fun f => FactStatus.all [f.specifiesMattersAuthorityAndTerm, f.proxySubmittedToCompany, f.votesWithinAuthorizedScope])
    (externalFacts := ["授权委托书要素齐备性、提交记录与实际表决范围须核验。"])

theorem art118_proxy_iff (f : Art118Facts) :
    (art118ShareholderProxy.expected f = .established ↔
      f.specifiesMattersAuthorityAndTerm = .established ∧
      f.proxySubmittedToCompany = .established ∧ f.votesWithinAuthorizedScope = .established) ∧
    (art118ShareholderProxy.expected f = .negated ↔
      f.specifiesMattersAuthorityAndTerm = .negated ∨
      f.proxySubmittedToCompany = .negated ∨ f.votesWithinAuthorizedScope = .negated) := by
  simp [art118ShareholderProxy, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 119 条：股份公司股东会会议记录由主持人与出席会议的董事签名，并与出席股东签名册及代理委托书一并保存。 -/
@[legal_model] structure Art119Facts where
  minutesPrepared : FactStatus
  signedByChairAndAttendingDirectors : FactStatus
  archivedWithAttendanceRegisterAndProxies : FactStatus

@[legal_model] def art119JscMeetingMinutes : LegalModel (Art119Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 119) "1"
      "股东会应当对所议事项的决定作成会议记录，主持人、出席会议的董事应当在会议记录上签名。会议记录应当与出席股东的签名册及代理出席的委托书一并保存。")
    "股份有限公司股东会会议记录由主持人与出席会议的董事签名（区别于有限公司第 64 条第 2 款由出席股东签章），并与出席股东签名册和代理委托书一并归档保存。"
    "准确区分有限公司与股份公司股东会记录签名主体差异。"
    (fun f => FactStatus.all
      [f.minutesPrepared, f.signedByChairAndAttendingDirectors, f.archivedWithAttendanceRegisterAndProxies])
    (externalFacts := ["会议记录签名人及附件保存完整性须查验档案。"])

theorem art119_jsc_minutes_iff (f : Art119Facts) :
    (art119JscMeetingMinutes.expected f = .established ↔
      f.minutesPrepared = .established ∧ f.signedByChairAndAttendingDirectors = .established ∧
      f.archivedWithAttendanceRegisterAndProxies = .established) ∧
    (art119JscMeetingMinutes.expected f = .negated ↔
      f.minutesPrepared = .negated ∨ f.signedByChairAndAttendingDirectors = .negated ∨
      f.archivedWithAttendanceRegisterAndProxies = .negated) := by
  simp [art119JscMeetingMinutes, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-! ## 第 120–129 条：股份有限公司董事会、审计委员会与经理 -/

/-- 第 120 条：股份有限公司设董事会（第 128 条除外），并准用第 67 条、第 68 条第 1 款、第 70 条、第 71 条。 -/
@[legal_model] structure Art120Facts where
  smallJscSingleDirectorApplies : FactStatus
  hasBoardOfDirectors : FactStatus
  compliesWithArt67Art68p1Art70Art71 : FactStatus

@[legal_model] def art120JscBoardSetupAndCrossRef : LegalModel (Art120Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 120) "1" "股份有限公司设董事会，本法第一百二十八条另有规定的除外。")
    "股份有限公司除符合第 128 条设单名董事外须设董事会，且董事会职权、3 人下限与 300 人职工董事、3 年任期留任及解任赔偿均准用第 67、68(1)、70、71 条。"
    "2023 年修订取消了股份公司原 5–19 人董事会规模限制，统一改为 3 人以上（第 68 条第 1 款）。"
    (fun f => (f.hasBoardOfDirectors.or f.smallJscSingleDirectorApplies).and f.compliesWithArt67Art68p1Art70Art71)
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 120) "2"
      "本法第六十七条、第六十八条第一款、第七十条、第七十一条的规定，适用于股份有限公司。",
      .relatedProvision, "第 120 条第 2 款准用有限公司董事会四项核心条款。"⟩])
    (externalFacts := ["董事会设立与四项准用制度履行状态须核实。"])

theorem art120_jsc_board_iff (f : Art120Facts) :
    (art120JscBoardSetupAndCrossRef.expected f = .established ↔
      (f.hasBoardOfDirectors = .established ∨ f.smallJscSingleDirectorApplies = .established) ∧
      f.compliesWithArt67Art68p1Art70Art71 = .established) ∧
    (art120JscBoardSetupAndCrossRef.expected f = .negated ↔
      (f.hasBoardOfDirectors = .negated ∧ f.smallJscSingleDirectorApplies = .negated) ∨
      f.compliesWithArt67Art68p1Art70Art71 = .negated) := by
  simp [art120JscBoardSetupAndCrossRef, LegalModel.literal, fs_and_est, fs_and_neg,
    fs_or_est, fs_or_neg]

/-- 第 121 条：股份有限公司审计委员会——≥3 名董事、过半数非执行且独立、全体过半数一人一票通过，可替代监事会或监事。 -/
@[legal_model] structure Art121Facts where
  charterAuthorizesAuditCommittee : FactStatus
  memberCount : Nat
  nonExecIndependentCount : Nat
  yesVotesOnePerMember : Nat

@[legal_model] structure Art121Outcome where
  compositionCompliant : FactStatus
  resolutionPassed : FactStatus

@[legal_model] def art121JscAuditCommittee : LegalModel (Art121Facts → Art121Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 121) "1"
      "股份有限公司可以按照公司章程的规定在董事会中设置由董事组成的审计委员会，行使本法规定的监事会的职权，不设监事会或者监事。")
    "股份有限公司审计委员会须依章程设立、成员 ≥3 人、过半数成员不在公司担任除董事外其他职务且无影响独立客观判断的关系（`2 * indep > total`），决议经全体成员过半数（一人一票）通过。"
    "与有限责任公司第 69 条形成显著法定构成门槛对比。"
    (fun f =>
      let compOk := FactStatus.all
        [f.charterAuthorizesAuditCommittee,
         FactStatus.ofBool (decide (3 ≤ f.memberCount)),
         FactStatus.ofBool (decide (f.nonExecIndependentCount ≤ f.memberCount ∧
           f.memberCount < 2 * f.nonExecIndependentCount))]
      let voteOk := FactStatus.ofBool (decide (f.yesVotesOnePerMember ≤ f.memberCount ∧
        f.memberCount < 2 * f.yesVotesOnePerMember))
      { compositionCompliant := compOk
        resolutionPassed := voteOk })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 121) "2"
        "审计委员会成员为三名以上，过半数成员不得在公司担任除董事以外的其他职务，且不得与公司存在任何可能影响其独立客观判断的关系。公司董事会成员中的职工代表可以成为审计委员会成员。",
        .relatedProvision, "第 121 条第 2 款设定 3 人下限与过半数非执行独立门槛。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 121) "3" "审计委员会作出决议，应当经审计委员会成员的过半数通过。",
        .relatedProvision, "第 121 条第 3 款要求审计委员会全体成员过半数通过。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 121) "4" "审计委员会决议的表决，应当一人一票。",
        .relatedProvision, "第 121 条第 4 款确立审计委员会一人一票。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 121) "5" "审计委员会的议事方式和表决程序，除本法有规定的外，由公司章程规定。",
        .relatedProvision, "第 121 条第 5 款保留章程补充规则。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 121) "6" "公司可以按照公司章程的规定在董事会中设置其他委员会。",
        .relatedProvision, "第 121 条第 6 款允许设立其他专门委员会。"⟩])
    (externalFacts := ["章程条款、委员会人数、成员任职独立性及表决票数须核查。"])

theorem art121_jsc_audit_committee_iff (f : Art121Facts) :
    ((art121JscAuditCommittee.expected f).compositionCompliant = .established ↔
      f.charterAuthorizesAuditCommittee = .established ∧ 3 ≤ f.memberCount ∧
      f.nonExecIndependentCount ≤ f.memberCount ∧ f.memberCount < 2 * f.nonExecIndependentCount) ∧
    ((art121JscAuditCommittee.expected f).compositionCompliant = .negated ↔
      f.charterAuthorizesAuditCommittee = .negated ∨ f.memberCount < 3 ∨
      ¬ (f.nonExecIndependentCount ≤ f.memberCount ∧ f.memberCount < 2 * f.nonExecIndependentCount)) ∧
    ((art121JscAuditCommittee.expected f).resolutionPassed = .established ↔
      f.yesVotesOnePerMember ≤ f.memberCount ∧ f.memberCount < 2 * f.yesVotesOnePerMember) ∧
    ((art121JscAuditCommittee.expected f).resolutionPassed = .negated ↔
      ¬ (f.yesVotesOnePerMember ≤ f.memberCount ∧ f.memberCount < 2 * f.yesVotesOnePerMember)) := by
  simp [art121JscAuditCommittee, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg, Nat.not_le]

/-- 第 122 条：股份公司董事长 1 人（可设副董事长）由董事会全体董事过半数选举产生及三级履职顺位。 -/
@[legal_model] structure Art122Facts where
  totalDirectors : Nat
  votesElectingChair : Nat
  chairUnavailable : FactStatus
  viceChairUnavailable : FactStatus
  votesElectingActingDirector : Nat

@[legal_model] structure Art122Outcome where
  chairElectionValid : FactStatus
  viceChairActs : FactStatus
  majorityElectedDirectorActs : FactStatus

@[legal_model] def art122JscBoardChairAndSuccession : LegalModel (Art122Facts → Art122Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 122) "1" "董事会设董事长一人，可以设副董事长。董事长和副董事长由董事会以全体董事的过半数选举产生。")
    "股份有限公司董事长及副董事长须由董事会全体董事过半数选举产生（区别于有限公司第 68 条第 2 款由章程规定产生办法）；董事长不能或不履职时依次由副董事长、过半数董事共同推举的一名董事代履职。"
    "两项全体过半数均采用精确整数不等式 `2 * votes > total`。"
    (fun f =>
      { chairElectionValid := FactStatus.ofBool (decide (f.votesElectingChair ≤ f.totalDirectors ∧
          f.totalDirectors < 2 * f.votesElectingChair))
        viceChairActs := f.chairUnavailable.and f.viceChairUnavailable.not
        majorityElectedDirectorActs := FactStatus.all
          [f.chairUnavailable, f.viceChairUnavailable,
           FactStatus.ofBool (decide (f.votesElectingActingDirector ≤ f.totalDirectors ∧
             f.totalDirectors < 2 * f.votesElectingActingDirector))] })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 122) "2"
      "董事长召集和主持董事会会议，检查董事会决议的实施情况。副董事长协助董事长工作，董事长不能履行职务或者不履行职务的，由副董事长履行职务；副董事长不能履行职务或者不履行职务的，由过半数的董事共同推举一名董事履行职务。",
      .relatedProvision, "第 122 条第 2 款确立董事长三级履职递补顺位。"⟩])
    (externalFacts := ["全体董事人数、选举得票及董事长/副董事长履职状态须核实。"])

theorem art122_jsc_chair_iff (f : Art122Facts) :
    ((art122JscBoardChairAndSuccession.expected f).chairElectionValid = .established ↔
      f.votesElectingChair ≤ f.totalDirectors ∧ f.totalDirectors < 2 * f.votesElectingChair) ∧
    ((art122JscBoardChairAndSuccession.expected f).chairElectionValid = .negated ↔
      ¬ (f.votesElectingChair ≤ f.totalDirectors ∧ f.totalDirectors < 2 * f.votesElectingChair)) ∧
    ((art122JscBoardChairAndSuccession.expected f).viceChairActs = .established ↔
      f.chairUnavailable = .established ∧ f.viceChairUnavailable = .negated) ∧
    ((art122JscBoardChairAndSuccession.expected f).viceChairActs = .negated ↔
      f.chairUnavailable = .negated ∨ f.viceChairUnavailable = .established) ∧
    ((art122JscBoardChairAndSuccession.expected f).majorityElectedDirectorActs = .established ↔
      f.chairUnavailable = .established ∧ f.viceChairUnavailable = .established ∧
      f.votesElectingActingDirector ≤ f.totalDirectors ∧
      f.totalDirectors < 2 * f.votesElectingActingDirector) ∧
    ((art122JscBoardChairAndSuccession.expected f).majorityElectedDirectorActs = .negated ↔
      f.chairUnavailable = .negated ∨ f.viceChairUnavailable = .negated ∨
      ¬ (f.votesElectingActingDirector ≤ f.totalDirectors ∧
          f.totalDirectors < 2 * f.votesElectingActingDirector)) := by
  simp [art122JscBoardChairAndSuccession, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg, fs_ofBool_est, fs_ofBool_neg]

/-- 第 123 条：股份公司董事会每年至少召开 2 次、10 日前通知全体董事和监事；1/10 表决权/1/3 董事/监事会提议临时董事会时董事长须 10 日内召集主持。 -/
@[legal_model] structure Art123Facts where
  annualBoardMeetings : Nat
  noticeDate : Ymd
  meetingDate : Ymd
  notifiedAllDirectorsAndSupervisors : FactStatus
  totalVotingRights : Nat
  proposingShareholderVotes : Nat
  totalDirectors : Nat
  proposingDirectors : Nat
  supervisoryBoardProposed : FactStatus
  proposalReceiptDate : Ymd
  extraordinaryMeetingDate : Ymd

@[legal_model] structure Art123Outcome where
  annualMin2MeetingsMet : FactStatus
  regularNotice10DaysInclusive : Option FactStatus
  regularNotice10DaysStrict : Option FactStatus
  extraordinaryBoardTriggered : FactStatus
  chairConvenedWithin10Days : Option Bool

@[legal_model] def art123JscBoardMeetingsAndNotice : LegalModel (Art123Facts → Art123Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 123) "1" "董事会每年度至少召开两次会议，每次会议应当于会议召开十日前通知全体董事和监事。")
    "股份公司董事会每年至少召开 2 次，每次定期会须 10 日前通知全体董事和监事（同时保留含第 10 日与严格早于两口径）；1/10 表决权股东、1/3 以上董事或监事会提议临时董事会的，董事长须自接到提议后 10 日内召集主持。"
    "临时董事会通知方式和时限可另行规定（第 123 条第 3 款）。"
    (fun f =>
      let shTrig := FactStatus.ofBool (decide (0 < f.totalVotingRights ∧
        f.proposingShareholderVotes ≤ f.totalVotingRights ∧
        f.totalVotingRights ≤ 10 * f.proposingShareholderVotes))
      let dirTrig := FactStatus.ofBool (decide (0 < f.totalDirectors ∧
        f.proposingDirectors ≤ f.totalDirectors ∧
        f.totalDirectors ≤ 3 * f.proposingDirectors))
      { annualMin2MeetingsMet := FactStatus.ofBool (decide (2 ≤ f.annualBoardMeetings))
        regularNotice10DaysInclusive :=
          (meetsAdvanceNoticeDays f.noticeDate f.meetingDate 10 false).map fun ok =>
            f.notifiedAllDirectorsAndSupervisors.and (FactStatus.ofBool ok)
        regularNotice10DaysStrict :=
          (meetsAdvanceNoticeDays f.noticeDate f.meetingDate 10 true).map fun ok =>
            f.notifiedAllDirectorsAndSupervisors.and (FactStatus.ofBool ok)
        extraordinaryBoardTriggered := fsAny [shTrig, dirTrig, f.supervisoryBoardProposed]
        chairConvenedWithin10Days := withinCalendarDays f.proposalReceiptDate f.extraordinaryMeetingDate 10 false })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 123) "2"
        "代表十分之一以上表决权的股东、三分之一以上董事或者监事会，可以提议召开临时董事会会议。董事长应当自接到提议后十日内，召集和主持董事会会议。",
        .relatedProvision, "第 123 条第 2 款设定临时董事会三类提议主体与 10 日召集期限。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 123) "3" "董事会召开临时会议，可以另定召集董事会的通知方式和通知时限。",
        .relatedProvision, "第 123 条第 3 款允许临时董事会另定通知方式和时限。"⟩])
    (externalFacts := ["年度董事会次数、通知日期、提议送达日及临时会召开日须核实。"])

theorem art123_jsc_board_meetings_iff (f : Art123Facts) :
    ((art123JscBoardMeetingsAndNotice.expected f).annualMin2MeetingsMet = .established ↔
      2 ≤ f.annualBoardMeetings) ∧
    ((art123JscBoardMeetingsAndNotice.expected f).annualMin2MeetingsMet = .negated ↔
      f.annualBoardMeetings < 2) ∧
    (art123JscBoardMeetingsAndNotice.expected f).regularNotice10DaysInclusive =
      ((meetsAdvanceNoticeDays f.noticeDate f.meetingDate 10 false).map fun ok =>
        f.notifiedAllDirectorsAndSupervisors.and (FactStatus.ofBool ok)) ∧
    (art123JscBoardMeetingsAndNotice.expected f).regularNotice10DaysStrict =
      ((meetsAdvanceNoticeDays f.noticeDate f.meetingDate 10 true).map fun ok =>
        f.notifiedAllDirectorsAndSupervisors.and (FactStatus.ofBool ok)) ∧
    ((art123JscBoardMeetingsAndNotice.expected f).extraordinaryBoardTriggered = .established ↔
      (0 < f.totalVotingRights ∧ f.proposingShareholderVotes ≤ f.totalVotingRights ∧
        f.totalVotingRights ≤ 10 * f.proposingShareholderVotes) ∨
      (0 < f.totalDirectors ∧ f.proposingDirectors ≤ f.totalDirectors ∧
        f.totalDirectors ≤ 3 * f.proposingDirectors) ∨
      f.supervisoryBoardProposed = .established) ∧
    ((art123JscBoardMeetingsAndNotice.expected f).extraordinaryBoardTriggered = .negated ↔
      ¬ (0 < f.totalVotingRights ∧ f.proposingShareholderVotes ≤ f.totalVotingRights ∧
          f.totalVotingRights ≤ 10 * f.proposingShareholderVotes) ∧
      ¬ (0 < f.totalDirectors ∧ f.proposingDirectors ≤ f.totalDirectors ∧
          f.totalDirectors ≤ 3 * f.proposingDirectors) ∧
      f.supervisoryBoardProposed = .negated) ∧
    (art123JscBoardMeetingsAndNotice.expected f).chairConvenedWithin10Days =
      withinCalendarDays f.proposalReceiptDate f.extraordinaryMeetingDate 10 false := by
  simp [art123JscBoardMeetingsAndNotice, LegalModel.literal, fsAny,
    fs_or_est, fs_or_neg, fs_ofBool_est, fs_ofBool_neg, Nat.not_le]

/-- 第 124 条：股份公司董事会过半数出席、全体董事过半数一人一票通过及出席董事签名会议记录。 -/
@[legal_model] structure Art124Facts where
  totalDirectors : Nat
  attendingDirectors : Nat
  yesVotesOnePerDirector : Nat
  minutesSignedByAttendingDirectors : FactStatus

@[legal_model] structure Art124Outcome where
  quorumMet : FactStatus
  resolutionPassed : FactStatus
  fullyCompliant : FactStatus

@[legal_model] def art124JscBoardQuorumAndVoting : LegalModel (Art124Facts → Art124Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 124) "1" "董事会会议应当有过半数的董事出席方可举行。董事会作出决议，应当经全体董事的过半数通过。")
    "股份公司董事会须有过半数董事出席方可举行，决议经全体董事过半数（一人一票）通过，会议记录由出席董事签名。"
    "与有限责任公司第 73 条表决门槛完全一致。"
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
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 124) "2" "董事会决议的表决，应当一人一票。",
        .relatedProvision, "第 124 条第 2 款确立一人一票表决规则。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 124) "3" "董事会应当对所议事项的决定作成会议记录，出席会议的董事应当在会议记录上签名。",
        .relatedProvision, "第 124 条第 3 款要求出席董事签名留存记录。"⟩])
    (externalFacts := ["全体董事总数、实际出席及赞成人数和会议记录签名须核实。"])

theorem art124_jsc_board_voting_iff (f : Art124Facts) :
    ((art124JscBoardQuorumAndVoting.expected f).quorumMet = .established ↔
      f.attendingDirectors ≤ f.totalDirectors ∧ f.totalDirectors < 2 * f.attendingDirectors) ∧
    ((art124JscBoardQuorumAndVoting.expected f).quorumMet = .negated ↔
      ¬ (f.attendingDirectors ≤ f.totalDirectors ∧ f.totalDirectors < 2 * f.attendingDirectors)) ∧
    ((art124JscBoardQuorumAndVoting.expected f).resolutionPassed = .established ↔
      f.yesVotesOnePerDirector ≤ f.attendingDirectors ∧
      f.attendingDirectors ≤ f.totalDirectors ∧
      f.totalDirectors < 2 * f.yesVotesOnePerDirector) ∧
    ((art124JscBoardQuorumAndVoting.expected f).resolutionPassed = .negated ↔
      ¬ (f.yesVotesOnePerDirector ≤ f.attendingDirectors ∧
          f.attendingDirectors ≤ f.totalDirectors ∧
          f.totalDirectors < 2 * f.yesVotesOnePerDirector)) ∧
    ((art124JscBoardQuorumAndVoting.expected f).fullyCompliant = .established ↔
      f.attendingDirectors ≤ f.totalDirectors ∧ f.totalDirectors < 2 * f.attendingDirectors ∧
      f.yesVotesOnePerDirector ≤ f.attendingDirectors ∧
      f.totalDirectors < 2 * f.yesVotesOnePerDirector ∧
      f.minutesSignedByAttendingDirectors = .established) ∧
    ((art124JscBoardQuorumAndVoting.expected f).fullyCompliant = .negated ↔
      ¬ (f.attendingDirectors ≤ f.totalDirectors ∧ f.totalDirectors < 2 * f.attendingDirectors) ∨
      ¬ (f.yesVotesOnePerDirector ≤ f.attendingDirectors ∧
          f.attendingDirectors ≤ f.totalDirectors ∧
          f.totalDirectors < 2 * f.yesVotesOnePerDirector) ∨
      f.minutesSignedByAttendingDirectors = .negated) := by
  simp [art124JscBoardQuorumAndVoting, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, _, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2⟩, ⟨h3, h1, h4⟩, h5⟩

/-- 第 125 条：董事书面委托其他董事代为出席（不得委托非董事），以及违法/违章/违股东会决议致公司严重损失的参与董事赔偿责任与异议记入记录免责。 -/
@[legal_model] structure Art125Facts where
  attendedInPerson : FactStatus
  proxyIsAnotherDirector : FactStatus
  writtenProxyStatesScope : FactStatus
  participatedInResolution : FactStatus
  resolutionViolatedLawCharterOrMeeting : FactStatus
  causedSeriousLossToCompany : FactStatus
  dissentRecordedInMinutes : FactStatus

@[legal_model] structure Art125Outcome where
  attendanceValid : FactStatus
  directorLiableForDamages : FactStatus

@[legal_model] def art125BoardProxyAndDissentExemption : LegalModel (Art125Facts → Art125Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 125) "1"
      "董事会会议，应当由董事本人出席；董事因故不能出席，可以书面委托其他董事代为出席，委托书应当载明授权范围。")
    "董事须本人出席或书面委托其他董事（载明授权范围）代为出席；参与违法、违章或违反股东会决议且给公司造成严重损失的董事负赔偿责任，但经证明表决时曾表明异议并记载于会议记录的可免责。"
    "未表明异议或异议未记载于会议记录的参与董事不能依据第 2 款但书免责。"
    (fun f =>
      { attendanceValid := f.attendedInPerson.or (f.proxyIsAnotherDirector.and f.writtenProxyStatesScope)
        directorLiableForDamages := FactStatus.all
          [f.participatedInResolution, f.resolutionViolatedLawCharterOrMeeting,
           f.causedSeriousLossToCompany, f.dissentRecordedInMinutes.not] })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 125) "2"
      "董事应当对董事会的决议承担责任。董事会的决议违反法律、行政法规或者公司章程、股东会决议，给公司造成严重损失的，参与决议的董事对公司负赔偿责任；经证明在表决时曾表明异议并记载于会议记录的，该董事可以免除责任。",
      .relatedProvision, "第 125 条第 2 款确立董事决议赔偿责任与异议记载免责条件。"⟩])
    (externalFacts := ["受托人董事身份、书面授权范围、决议违法违章性、严重损失及异议记载须查验。"])

theorem art125_board_proxy_and_dissent_iff (f : Art125Facts) :
    ((art125BoardProxyAndDissentExemption.expected f).attendanceValid = .established ↔
      f.attendedInPerson = .established ∨
      (f.proxyIsAnotherDirector = .established ∧ f.writtenProxyStatesScope = .established)) ∧
    ((art125BoardProxyAndDissentExemption.expected f).attendanceValid = .negated ↔
      f.attendedInPerson = .negated ∧
      (f.proxyIsAnotherDirector = .negated ∨ f.writtenProxyStatesScope = .negated)) ∧
    ((art125BoardProxyAndDissentExemption.expected f).directorLiableForDamages = .established ↔
      f.participatedInResolution = .established ∧
      f.resolutionViolatedLawCharterOrMeeting = .established ∧
      f.causedSeriousLossToCompany = .established ∧
      f.dissentRecordedInMinutes = .negated) ∧
    ((art125BoardProxyAndDissentExemption.expected f).directorLiableForDamages = .negated ↔
      f.participatedInResolution = .negated ∨
      f.resolutionViolatedLawCharterOrMeeting = .negated ∨
      f.causedSeriousLossToCompany = .negated ∨
      f.dissentRecordedInMinutes = .established) := by
  simp [art125BoardProxyAndDissentExemption, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_not_est, fs_not_neg]

/-- 第 126 条：股份有限公司“设经理”（强制必设，对比有限公司第 74 条“可以设经理”），由董事会聘任解聘、依章程或董事会授权履职并列席董事会。 -/
@[legal_model] structure Art126Facts where
  companyHasManager : FactStatus
  appointedOrDismissedByBoard : FactStatus
  actsWithinCharterOrBoardGrant : FactStatus
  attendsBoardAsNonVoting : FactStatus

@[legal_model] def art126JscMandatoryManager : LegalModel (Art126Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 126) "1" "股份有限公司设经理，由董事会决定聘任或者解聘。")
    "股份有限公司必须设立经理（区别于有限责任公司第 74 条“可以设经理”），由董事会决定聘任或解聘，对董事会负责、依章程或董事会授权行权并列席董事会。"
    "准确建模第 126 条与第 74 条关于设立经理的强制 vs 任意制度差异。"
    (fun f => FactStatus.all
      [f.companyHasManager, f.appointedOrDismissedByBoard,
       f.actsWithinCharterOrBoardGrant, f.attendsBoardAsNonVoting])
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 126) "2"
      "经理对董事会负责，根据公司章程的规定或者董事会的授权行使职权。经理列席董事会会议。",
      .relatedProvision, "第 126 条第 2 款规定经理授权来源与列席董事会规则。"⟩])
    (externalFacts := ["公司是否实际设立经理、董事会聘任决议及授权范围须核验。"])

theorem art126_jsc_manager_iff (f : Art126Facts) :
    (art126JscMandatoryManager.expected f = .established ↔
      f.companyHasManager = .established ∧ f.appointedOrDismissedByBoard = .established ∧
      f.actsWithinCharterOrBoardGrant = .established ∧ f.attendsBoardAsNonVoting = .established) ∧
    (art126JscMandatoryManager.expected f = .negated ↔
      f.companyHasManager = .negated ∨ f.appointedOrDismissedByBoard = .negated ∨
      f.actsWithinCharterOrBoardGrant = .negated ∨ f.attendsBoardAsNonVoting = .negated) := by
  simp [art126JscMandatoryManager, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 74 条与第 126 条经理设置强制性对比定理：未设经理时有限责任公司合法，股份有限公司违反第 126 条。 -/
theorem art74_vs_art126_manager_mandatory_asymmetry :
    art74LlcOptionalManager.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art126JscMandatoryManager.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated := by
  decide

/-- 第 127 条：股份有限公司董事会可以决定由董事会成员兼任经理。 -/
@[legal_model] structure Art127Facts where
  boardDecidedConcurrentManager : FactStatus
  appointeeIsBoardMember : FactStatus

@[legal_model] def art127DirectorConcurrentManager : LegalModel (Art127Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 127) "1" "公司董事会可以决定由董事会成员兼任经理。")
    "经董事会决议，董事会成员可合法兼任公司经理。"
    "不突破第 130 条第 4 款董事高管不得兼任监事之禁令。"
    (fun f => f.boardDecidedConcurrentManager.and f.appointeeIsBoardMember)
    (externalFacts := ["董事会决议与兼任人董事身份须核实。"])

theorem art127_concurrent_manager_iff (f : Art127Facts) :
    (art127DirectorConcurrentManager.expected f = .established ↔
      f.boardDecidedConcurrentManager = .established ∧ f.appointeeIsBoardMember = .established) ∧
    (art127DirectorConcurrentManager.expected f = .negated ↔
      f.boardDecidedConcurrentManager = .negated ∨ f.appointeeIsBoardMember = .negated) := by
  simp [art127DirectorConcurrentManager, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 128 条：规模较小或股东人数较少的股份有限公司，可不设董事会而设一名董事（可兼任经理）。 -/
@[legal_model] structure Art128Facts where
  smallScaleOrFewShareholders : FactStatus
  directorCount : Nat
  alsoServesAsManager : FactStatus

@[legal_model] def art128JscSoleDirector : LegalModel (Art128Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 128) "1"
      "规模较小或者股东人数较少的股份有限公司，可以不设董事会，设一名董事，行使本法规定的董事会的职权。该董事可以兼任公司经理。")
    "2023 年修订首次允许规模较小或股东人数较少的股份有限公司不设董事会而仅设 1 名董事（可兼任经理）。"
    "兼任与否均合法。"
    (fun f => FactStatus.all
      [f.smallScaleOrFewShareholders, FactStatus.ofBool (decide (f.directorCount = 1)),
       f.alsoServesAsManager.or f.alsoServesAsManager.not])
    (externalFacts := ["公司规模或股东人数是否属较小/较少及董事人数须核验。"])

theorem art128_jsc_sole_director_iff (f : Art128Facts) :
    (art128JscSoleDirector.expected f = .established ↔
      f.smallScaleOrFewShareholders = .established ∧ f.directorCount = 1 ∧
      (f.alsoServesAsManager = .established ∨ f.alsoServesAsManager = .negated)) ∧
    (art128JscSoleDirector.expected f = .negated ↔
      f.smallScaleOrFewShareholders = .negated ∨ f.directorCount ≠ 1) := by
  simp only [art128JscSoleDirector, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_not_est, fs_not_neg,
    fs_ofBool_est, fs_ofBool_neg, decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨by simp, ?_⟩
  cases f.smallScaleOrFewShareholders <;> cases f.alsoServesAsManager <;> simp

/-- 第 129 条：股份有限公司应当定期向股东披露董事、监事、高级管理人员从公司获得报酬的情况。 -/
@[legal_model] structure Art129Facts where
  periodicallyDisclosedRemunerationToShareholders : FactStatus

@[legal_model] def art129RemunerationDisclosure : LegalModel (Art129Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 129) "1" "公司应当定期向股东披露董事、监事、高级管理人员从公司获得报酬的情况。")
    "股份有限公司负有定期向股东披露董监高薪酬的法定义务。"
    "上市公司尚须遵守证券法及证监会年报披露细则。"
    (fun f => f.periodicallyDisclosedRemunerationToShareholders)
    (externalFacts := ["定期向股东披露薪酬的报告记录须查验。"])

theorem art129_remuneration_disclosure_iff (f : Art129Facts) :
    (art129RemunerationDisclosure.expected f = .established ↔
      f.periodicallyDisclosedRemunerationToShareholders = .established) ∧
    (art129RemunerationDisclosure.expected f = .negated ↔
      f.periodicallyDisclosedRemunerationToShareholders = .negated) := by
  simp [art129RemunerationDisclosure, LegalModel.literal]

/-! ## 第 130–133 条：股份有限公司监事会与监事（及与有限公司跨条文不对称对照） -/

/-- 第 130 条：股份公司监事会（第 121/133 条除外）、≥3 人且职工代表 ≥1/3、全体过半数选主席/副主席、董高不得兼任及准用第 77 条任期。 -/
@[legal_model] structure Art130Facts where
  exemptByAuditCommitteeOrSmallJsc : FactStatus
  supervisorCount : Nat
  employeeRepSupervisorCount : Nat
  chairElectedByVotes : Nat
  directorOrOfficerConcurrentlySupervisor : FactStatus
  compliesWithArt77Term : FactStatus

@[legal_model] def art130JscSupervisoryBoard : LegalModel (Art130Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 130) "1" "股份有限公司设监事会，本法第一百二十一条第一款、第一百三十三条另有规定的除外。")
    "非豁免股份公司监事会须 ≥3 人、职工代表 ≥1/3、主席（及可选副主席）由全体监事过半数选举产生，董高不得兼任监事，且监事每届固定 3 年任期准用第 77 条。"
    "董高不得兼任监事禁令及第 77 条任期规则对所有设监事的股份公司统一适用。"
    (fun f =>
      let boardOk := FactStatus.all
        [FactStatus.ofBool (decide (3 ≤ f.supervisorCount)),
         FactStatus.ofBool (decide (f.employeeRepSupervisorCount ≤ f.supervisorCount ∧
           f.supervisorCount ≤ 3 * f.employeeRepSupervisorCount)),
         FactStatus.ofBool (decide (f.chairElectedByVotes ≤ f.supervisorCount ∧
           f.supervisorCount < 2 * f.chairElectedByVotes))]
      FactStatus.all
        [f.directorOrOfficerConcurrentlySupervisor.not, f.compliesWithArt77Term,
         f.exemptByAuditCommitteeOrSmallJsc.or boardOk])
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 130) "2"
        "监事会成员为三人以上。监事会成员应当包括股东代表和适当比例的公司职工代表，其中职工代表的比例不得低于三分之一，具体比例由公司章程规定。监事会中的职工代表由公司职工通过职工代表大会、职工大会或者其他形式民主选举产生。",
        .relatedProvision, "第 130 条第 2 款设定 3 人下限与 1/3 职工代表比例。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 130) "3"
        "监事会设主席一人，可以设副主席。监事会主席和副主席由全体监事过半数选举产生。监事会主席召集和主持监事会会议；监事会主席不能履行职务或者不履行职务的，由监事会副主席召集和主持监事会会议；监事会副主席不能履行职务或者不履行职务的，由过半数的监事共同推举一名监事召集和主持监事会会议。",
        .relatedProvision, "第 130 条第 3 款规定主席/副主席全体过半数选举与三级召集主持顺位。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 130) "4" "董事、高级管理人员不得兼任监事。",
        .relatedProvision, "第 130 条第 4 款确立董高不得兼任监事禁令。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 130) "5" "本法第七十七条关于有限责任公司监事任期的规定，适用于股份有限公司监事。",
        .relatedProvision, "第 130 条第 5 款准用第 77 条监事 3 年固定任期与留任义务。"⟩])
    (externalFacts := ["监事会人数、职工代表比例、选举票数、兼任核查及任期须核实。"])

theorem art130_jsc_supervisory_board_iff (f : Art130Facts) :
    (art130JscSupervisoryBoard.expected f = .established ↔
      f.directorOrOfficerConcurrentlySupervisor = .negated ∧
      f.compliesWithArt77Term = .established ∧
      (f.exemptByAuditCommitteeOrSmallJsc = .established ∨
        (3 ≤ f.supervisorCount ∧
         f.employeeRepSupervisorCount ≤ f.supervisorCount ∧
         f.supervisorCount ≤ 3 * f.employeeRepSupervisorCount ∧
         f.chairElectedByVotes ≤ f.supervisorCount ∧
         f.supervisorCount < 2 * f.chairElectedByVotes))) ∧
    (art130JscSupervisoryBoard.expected f = .negated ↔
      f.directorOrOfficerConcurrentlySupervisor = .established ∨
      f.compliesWithArt77Term = .negated ∨
      (f.exemptByAuditCommitteeOrSmallJsc = .negated ∧
        (f.supervisorCount < 3 ∨
         ¬ (f.employeeRepSupervisorCount ≤ f.supervisorCount ∧
             f.supervisorCount ≤ 3 * f.employeeRepSupervisorCount) ∨
         ¬ (f.chairElectedByVotes ≤ f.supervisorCount ∧
             f.supervisorCount < 2 * f.chairElectedByVotes)))) := by
  simp [art130JscSupervisoryBoard, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_not_est, fs_not_neg,
    fs_ofBool_est, fs_ofBool_neg, Nat.not_le, and_assoc]

/-- 第 131 条：准用第 78–80 条关于有限责任公司监事会职权、列席调查与报告协助的规定，且履职必需费用由公司承担。 -/
@[legal_model] structure Art131Facts where
  compliesWithArt78To80 : FactStatus
  expenseNecessaryForSupervisoryPower : FactStatus
  companyBearsExpense : FactStatus

@[legal_model] def art131JscSupervisoryPowersAndExpenses : LegalModel (Art131Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 131) "1" "本法第七十八条至第八十条的规定，适用于股份有限公司监事会。")
    "股份有限公司监事会完整准用第 78–80 条职权与监督保障机制，且行使职权所必需的费用由公司承担。"
    "将准用条文履行与必要费用承担并行检验。"
    (fun f => f.compliesWithArt78To80.and (fsImplies f.expenseNecessaryForSupervisoryPower f.companyBearsExpense))
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 131) "2" "监事会行使职权所必需的费用，由公司承担。",
      .relatedProvision, "第 131 条第 2 款要求公司承担监事会履职必需费用。"⟩])
    (externalFacts := ["第 78–80 条准用情形及费用必要性与报销情况须核实。"])

theorem art131_jsc_supervisory_powers_iff (f : Art131Facts) :
    (art131JscSupervisoryPowersAndExpenses.expected f = .established ↔
      f.compliesWithArt78To80 = .established ∧
      (f.expenseNecessaryForSupervisoryPower = .negated ∨ f.companyBearsExpense = .established)) ∧
    (art131JscSupervisoryPowersAndExpenses.expected f = .negated ↔
      f.compliesWithArt78To80 = .negated ∨
      (f.expenseNecessaryForSupervisoryPower = .established ∧ f.companyBearsExpense = .negated)) := by
  simp [art131JscSupervisoryPowersAndExpenses, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg]

/-- 第 132 条：股份公司监事会每 6 个月至少召开 1 次会议（对比有限公司第 81 条每年至少 1 次）、全体监事过半数一人一票及出席监事签名记录。 -/
@[legal_model] structure Art132Facts where
  meetingsInSixMonths : Nat
  totalSupervisors : Nat
  yesVotesOnePerSupervisor : Nat
  minutesSignedByAttendingSupervisors : FactStatus

@[legal_model] structure Art132Outcome where
  semiAnnualFrequencyMet : FactStatus
  resolutionPassed : FactStatus
  fullyCompliant : FactStatus

@[legal_model] def art132JscSupervisoryBoardMeetings : LegalModel (Art132Facts → Art132Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 132) "1" "监事会每六个月至少召开一次会议。监事可以提议召开临时监事会会议。")
    "股份有限公司监事会每 6 个月至少召开 1 次会议，决议经全体监事过半数（一人一票）通过，并由出席监事在会议记录上签名。"
    "与有限责任公司第 81 条每年度至少 1 次形成频次加倍的制度区分。"
    (fun f =>
      let freqOk := FactStatus.ofBool (decide (1 ≤ f.meetingsInSixMonths))
      let voteOk := FactStatus.ofBool (decide (f.yesVotesOnePerSupervisor ≤ f.totalSupervisors ∧
        f.totalSupervisors < 2 * f.yesVotesOnePerSupervisor))
      { semiAnnualFrequencyMet := freqOk
        resolutionPassed := voteOk
        fullyCompliant := FactStatus.all [freqOk, voteOk, f.minutesSignedByAttendingSupervisors] })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 132) "2" "监事会的议事方式和表决程序，除本法有规定的外，由公司章程规定。",
        .relatedProvision, "第 132 条第 2 款保留章程补充规则。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 132) "3" "监事会决议应当经全体监事的过半数通过。",
        .relatedProvision, "第 132 条第 3 款要求全体监事过半数通过。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 132) "4" "监事会决议的表决，应当一人一票。",
        .relatedProvision, "第 132 条第 4 款确立一人一票表决。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 132) "5" "监事会应当对所议事项的决定作成会议记录，出席会议的监事应当在会议记录上签名。",
        .relatedProvision, "第 132 条第 5 款要求出席监事在记录上签名。"⟩])
    (externalFacts := ["每 6 个月会议召开次数、监事总数、赞成票与会议记录签名须核实。"])

theorem art132_jsc_supervisory_meetings_iff (f : Art132Facts) :
    ((art132JscSupervisoryBoardMeetings.expected f).semiAnnualFrequencyMet = .established ↔
      1 ≤ f.meetingsInSixMonths) ∧
    ((art132JscSupervisoryBoardMeetings.expected f).semiAnnualFrequencyMet = .negated ↔
      f.meetingsInSixMonths = 0) ∧
    ((art132JscSupervisoryBoardMeetings.expected f).resolutionPassed = .established ↔
      f.yesVotesOnePerSupervisor ≤ f.totalSupervisors ∧
      f.totalSupervisors < 2 * f.yesVotesOnePerSupervisor) ∧
    ((art132JscSupervisoryBoardMeetings.expected f).resolutionPassed = .negated ↔
      ¬ (f.yesVotesOnePerSupervisor ≤ f.totalSupervisors ∧
          f.totalSupervisors < 2 * f.yesVotesOnePerSupervisor)) ∧
    ((art132JscSupervisoryBoardMeetings.expected f).fullyCompliant = .established ↔
      1 ≤ f.meetingsInSixMonths ∧
      f.yesVotesOnePerSupervisor ≤ f.totalSupervisors ∧
      f.totalSupervisors < 2 * f.yesVotesOnePerSupervisor ∧
      f.minutesSignedByAttendingSupervisors = .established) ∧
    ((art132JscSupervisoryBoardMeetings.expected f).fullyCompliant = .negated ↔
      f.meetingsInSixMonths = 0 ∨
      ¬ (f.yesVotesOnePerSupervisor ≤ f.totalSupervisors ∧
          f.totalSupervisors < 2 * f.yesVotesOnePerSupervisor) ∨
      f.minutesSignedByAttendingSupervisors = .negated) := by
  simp [art132JscSupervisoryBoardMeetings, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg, Nat.not_le, Nat.lt_one_iff, and_assoc]

/-- 第 133 条：规模较小或股东人数较少的股份有限公司，可不设监事会而设一名监事（**无第 83 条全体股东一致同意不设监事的豁免**）。 -/
@[legal_model] structure Art133Facts where
  smallScaleOrFewShareholders : FactStatus
  supervisorCount : Nat

@[legal_model] def art133SmallJscSoleSupervisor : LegalModel (Art133Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 133) "1"
      "规模较小或者股东人数较少的股份有限公司，可以不设监事会，设一名监事，行使本法规定的监事会的职权。")
    "规模较小或股东人数较少的股份有限公司可仅设 1 名监事，但本条未设置第 83 条“经全体股东一致同意也可以不设监事”的零监事选项（除非另依第 121 条在董事会设审计委员会）。"
    "忠实呈现有限公司（人合性）与股份公司（资合性）在最低监督机构留白上的立法有意区分。"
    (fun f => f.smallScaleOrFewShareholders.and (FactStatus.ofBool (decide (f.supervisorCount = 1))))
    (externalFacts := ["公司规模或股东人数与实际在任监事人数须核实。"])

theorem art133_small_jsc_supervisor_iff (f : Art133Facts) :
    (art133SmallJscSoleSupervisor.expected f = .established ↔
      f.smallScaleOrFewShareholders = .established ∧ f.supervisorCount = 1) ∧
    (art133SmallJscSoleSupervisor.expected f = .negated ↔
      f.smallScaleOrFewShareholders = .negated ∨ f.supervisorCount ≠ 1) := by
  simp [art133SmallJscSoleSupervisor, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg]

/-- 第 83 条与第 133 条小规模公司零监事制度不对称定理（立法有意制度设计 `constructiveLeave`）：
即使规模较小且全体股东一致同意，0 名监事方案在有限责任公司第 83 条下合法，而在股份有限公司第 133 条下不合法。 -/
theorem art83_vs_art133_zero_supervisor_asymmetry :
    art83SmallLlcSupervisorExemption.expected ⟨.established, 0, .established⟩ = .established ∧
    art133SmallJscSoleSupervisor.expected ⟨.established, 0⟩ = .negated := by
  decide

end CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.JscGovernance
