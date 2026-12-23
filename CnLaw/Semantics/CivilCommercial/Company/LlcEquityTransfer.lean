import CnLaw.Semantics.CivilCommercial.Company.Part1Common

/-!
# 《中华人民共和国公司法》第四章有限责任公司的股权转让（第 84–90 条）

正式法名：《中华人民共和国公司法》（2023 年 12 月 29 日第二次修订，2024 年 7 月 1 日施行，
法律编号 `cn_03_007`，版别键 `2023-12-29`）。

## 模块范围与阅读导航
本模块完整建模第四章全部 **7 条**（第 84–90 条）：
- 第 84 条：股东内部自由转让、对外转让书面通知（取消 2018 版“过半数同意”门槛）、同等条件优先购买权、30 日未答复视为放弃及多股东协商/按出资比例行使（章程可另行约定）；起算当日排除（`d ≥ 31`，对应《民法典》第 201、203 条）与含起算日/已届满日数（`d ≥ 30`）并列登记为 `.unverified` 双候选解释并证出 `d = 30` 精确分歧域；
- 第 85 条：法院强制执行转让股权的通知义务与满 20 日不行使优先购买权视为放弃；主模型与第 84 条统一采用 `withinCalendarDays ... false` 起算当日排除口径（`d ≥ 21`），并并列登记含起算日/已届满日数候选（`d ≥ 20`）证出 `d = 20` 精确分歧域，同时给出 6 档临界点对照与第 25 日跨条不对称证明；
- **与既有未入台账模块 `CnLaw/Semantics/CivilCommercial/Company/EquityPreemption.lean` 的单位换算说明**：既有 `EquityPreemption.lean` 将输入参数 `days : Nat` 定义为“相应起点后已届满的法定日数”（即第 `days` 个法定日 24 时届满后计为 `days`），故其 `days ≥ 30` / `days ≥ 20` 在按《民法典》第 201、203 条排除起算当日时对应本模块公历序数差 `d = calendarDaysBetween? > 30`（`d ≥ 31`）与 `d > 20`（`d ≥ 21`），在含起算当日读法下则直接对应 `d ≥ 30` 与 `d ≥ 20`；本模块保留既有 `EquityPreemption.lean` 不改，并以双候选显式对读消除暗含口径冲突；
- 第 86 条：书面通知公司变更股东名册与变更登记、公司拒答可诉及**受让人自记载于股东名册时起**主张行使股东权利；
- 第 87 条：股权转让后注销/换发出资证明书、修改章程及名册（**该项修章不需股东会表决**）；
- 第 88 条：未届出资期限股权转让（受让人主责 + 转让人补充责任）与已逾期或非货币显著低估股权转让（转让人与受让人连带责任 + 善意受让人不知且不应知免责例外）；
- 第 89 条：异议股东回购请求权三大法定情形、60 日协商期 + 90 日起诉期、**第 3 款控股股东滥用权利压迫回购**及 6 个月转让/注销期（`Ymd.addMonthsClamped?`）；
- 第 90 条：自然人股东死亡后合法继承人继承股东资格及章程除外规则。
-/

namespace CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.LlcEquityTransfer
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance

/-- 第 84 条：股东内部自由转让、对外转让书面通知与 30 日未答复视为放弃优先购买权（章程可另有规定）。 -/
@[legal_model] structure Art84Facts where
  transfereeIsExistingShareholder : FactStatus
  charterHasSpecialTransferRule : FactStatus
  compliesWithCharterRule : FactStatus
  writtenNoticeWithTermsSent : FactStatus
  equalConditionsOffered : FactStatus
  noticeReceiptDate : Ymd
  replyCheckDate : Ymd
  otherShareholderReplied : FactStatus

@[legal_model] structure Art84Outcome where
  transferProcedureCompliant : FactStatus
  preemptionDeemedWaivedAfter30Days : Option FactStatus

@[legal_model] def art84LlcEquityTransferAndPreemption : LegalModel (Art84Facts → Art84Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 84) "1" "有限责任公司的股东之间可以相互转让其全部或者部分股权。")
    "股东内部转让无需其他股东同意；对外转让须书面通知数量、价格、支付方式和期限，其他股东同等条件下享有优先购买权且自接到书面通知起 30 日内未答复视为放弃；公司章程另有规定的从其规定。"
    "2023 年修订取消了对外转让需“其他股东过半数同意”的前置门槛，仅保留书面通知与优先购买权。"
    (fun f =>
      let defaultRule := f.transfereeIsExistingShareholder.or
        (f.writtenNoticeWithTermsSent.and f.equalConditionsOffered)
      let in30 := withinCalendarDays f.noticeReceiptDate f.replyCheckDate 30 false
      { transferProcedureCompliant :=
          (f.charterHasSpecialTransferRule.and f.compliesWithCharterRule).or
            (f.charterHasSpecialTransferRule.not.and defaultRule)
        preemptionDeemedWaivedAfter30Days := in30.map fun within =>
          FactStatus.all [f.transfereeIsExistingShareholder.not, f.writtenNoticeWithTermsSent,
            FactStatus.ofBool (!within), f.otherShareholderReplied.not] })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 84) "2"
        "股东向股东以外的人转让股权的，应当将股权转让的数量、价格、支付方式和期限等事项书面通知其他股东，其他股东在同等条件下有优先购买权。股东自接到书面通知之日起三十日内未答复的，视为放弃优先购买权。两个以上股东行使优先购买权的，协商确定各自的购买比例；协商不成的，按照转让时各自的出资比例行使优先购买权。",
        .relatedProvision, "第 84 条第 2 款确立对外转让书面通知与 30 日视为放弃规则。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 84) "3" "公司章程对股权转让另有规定的，从其规定。",
        .relatedProvision, "第 84 条第 3 款确认公司章程自治优先。"⟩])
    (externalFacts := ["章程是否存在特别限制、书面通知送达日及同等条件核定须由证据确认。"])

theorem art84_transfer_and_preemption_iff (f : Art84Facts) :
    ((art84LlcEquityTransferAndPreemption.expected f).transferProcedureCompliant = .established ↔
      (f.charterHasSpecialTransferRule = .established ∧ f.compliesWithCharterRule = .established) ∨
      (f.charterHasSpecialTransferRule = .negated ∧
        (f.transfereeIsExistingShareholder = .established ∨
          (f.writtenNoticeWithTermsSent = .established ∧ f.equalConditionsOffered = .established)))) ∧
    ((art84LlcEquityTransferAndPreemption.expected f).transferProcedureCompliant = .negated ↔
      (f.charterHasSpecialTransferRule = .negated ∨ f.compliesWithCharterRule = .negated) ∧
      (f.charterHasSpecialTransferRule = .established ∨
        (f.transfereeIsExistingShareholder = .negated ∧
          (f.writtenNoticeWithTermsSent = .negated ∨ f.equalConditionsOffered = .negated)))) ∧
    (art84LlcEquityTransferAndPreemption.expected f).preemptionDeemedWaivedAfter30Days =
      ((withinCalendarDays f.noticeReceiptDate f.replyCheckDate 30 false).map fun within =>
        FactStatus.all [f.transfereeIsExistingShareholder.not, f.writtenNoticeWithTermsSent,
          FactStatus.ofBool (!within), f.otherShareholderReplied.not]) := by
  simp [art84LlcEquityTransferAndPreemption, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_not_est, fs_not_neg]

/-- 第 84 条第 2 款“三十日内未答复”失权端点候选解释 A（按《民法典》第 201、203 条排除起算当日，第 30 日仍在期内，日距 `d ≥ 31` 始视为放弃，待复核）。 -/
@[legal_model] def art84WaiverAfter30StartExcludedCandidate : LegalModel (Candidate (Ymd × Ymd)) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 84) "2"
      "股东向股东以外的人转让股权的，应当将股权转让的数量、价格、支付方式和期限等事项书面通知其他股东，其他股东在同等条件下有优先购买权。股东自接到书面通知之日起三十日内未答复的，视为放弃优先购买权。两个以上股东行使优先购买权的，协商确定各自的购买比例；协商不成的，按照转让时各自的出资比例行使优先购买权。")
    "候选解释 A：按《民法典》第 201、203 条起算当日不计入、次日起算满三十日对应日 24 时届满，故公历日距 `d ≤ 30` 仍在答复期内，`d ≥ 31` 始触发未答复视为放弃。"
    "标为 `.unverified` 候选解释，与含起算当日/已届满日数口径（`d ≥ 30`）并列；与既有 `Company/EquityPreemption.lean`（按已届满法定日数 `days ≥ 30`）在单位换算后语义等价。"
    { id := "company_art84_30days_waiver_start_excluded"
      provisionId := "cn_03_007#art84.2"
      methods := [.literal, .systematic]
      basis := { kind := .statutoryText
                 sourceTitle := "中华人民共和国公司法第84条第2款与民法典第201、203条"
                 effectiveDate := some 20240701
                 scopeNote := "起算当日不计入，公历日距 d ≥ 31 始失权" }
      status := .unverified
      applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.1.toOrdinal ≤ p.2.toOrdinal
      holds := fun p => withinCalendarDays p.1 p.2 30 false = some false }

/-- 第 84 条第 2 款“三十日内未答复”失权端点候选解释 B（含起算当日或直接以公历日距视同已届满日数，`d ≥ 30` 即视为放弃，待复核）。 -/
@[legal_model] def art84WaiverAt30ElapsedCandidate : LegalModel (Candidate (Ymd × Ymd)) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 84) "2"
      "股东向股东以外的人转让股权的，应当将股权转让的数量、价格、支付方式和期限等事项书面通知其他股东，其他股东在同等条件下有优先购买权。股东自接到书面通知之日起三十日内未答复的，视为放弃优先购买权。两个以上股东行使优先购买权的，协商确定各自的购买比例；协商不成的，按照转让时各自的出资比例行使优先购买权。")
    "候选解释 B：含收到通知当日计入首日（或将日距直接等同于已届满法定日数），公历日距 `d ≥ 30` 即视为超过三十日未答复放弃优先购买权。"
    "标为 `.unverified` 候选解释，与排除起算当日口径（`d ≥ 31`）并列，对应 `Company/EquityPreemption.lean` `days ≥ 30` 数值阈值。"
    { id := "company_art84_30days_waiver_elapsed"
      provisionId := "cn_03_007#art84.2"
      methods := [.literal]
      basis := { kind := .statutoryText
                 sourceTitle := "中华人民共和国公司法第84条第2款（含起算日/已届满日数口径）"
                 effectiveDate := some 20240701
                 scopeNote := "含起算当日，公历日距 d ≥ 30 失权" }
      status := .unverified
      applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.1.toOrdinal ≤ p.2.toOrdinal
      holds := fun p => withinCalendarDays p.1 p.2 30 true = some false }

theorem art84_30day_candidates_exact_disagreement_iff (noticeReceiptDate replyCheckDate : Ymd)
    (hv1 : noticeReceiptDate.valid = true) (hv2 : replyCheckDate.valid = true)
    (hord : noticeReceiptDate.toOrdinal ≤ replyCheckDate.toOrdinal) :
    (art84WaiverAt30ElapsedCandidate.expected.holds (noticeReceiptDate, replyCheckDate) ∧
      ¬ art84WaiverAfter30StartExcludedCandidate.expected.holds (noticeReceiptDate, replyCheckDate)) ↔
    replyCheckDate.toOrdinal - noticeReceiptDate.toOrdinal = 30 := by
  simp only [art84WaiverAt30ElapsedCandidate, art84WaiverAfter30StartExcludedCandidate,
    LegalModel.literal, withinCalendarDays, calendarDaysBetween?, hv1, hv2, hord, decide_true,
    Bool.and_self, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
    decide_eq_false_iff_not]
  omega

theorem art84_30day_candidates_disagree_witness :
    DisagreeOn
      (fun p : Ymd × Ymd => p.1.valid = true ∧ p.2.valid = true ∧ p.1.toOrdinal ≤ p.2.toOrdinal)
      art84WaiverAt30ElapsedCandidate.expected.holds
      art84WaiverAfter30StartExcludedCandidate.expected.holds := by
  refine ⟨(⟨2025, 5, 1⟩, ⟨2025, 5, 31⟩), by decide, Or.inl ?_⟩
  simp only [art84WaiverAt30ElapsedCandidate, art84WaiverAfter30StartExcludedCandidate,
    LegalModel.literal]
  exact ⟨by decide, by decide⟩

/-- 第 85 条：法院强制执行转让股权时须通知公司及全体股东，其他股东自通知之日起满 20 日不行使优先购买权视为放弃。 -/
@[legal_model] structure Art85Facts where
  courtNotifiedCompanyAndAllShareholders : FactStatus
  courtNoticeDate : Ymd
  checkDate : Ymd
  otherShareholderExercisedPreemption : FactStatus

@[legal_model] structure Art85Outcome where
  enforcementNoticeCompliant : FactStatus
  preemptionDeemedWaivedAt20Days : Option FactStatus

@[legal_model] def art85EnforcementEquityTransfer : LegalModel (Art85Facts → Art85Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 85) "1"
      "人民法院依照法律规定的强制执行程序转让股东的股权时，应当通知公司及全体股东，其他股东在同等条件下有优先购买权。其他股东自人民法院通知之日起满二十日不行使优先购买权的，视为放弃优先购买权。")
    "法院强制执行股权转让须通知公司及全体股东；主模型与第 84 条统一采用《民法典》第 201、203 条起算当日不计入口径（`withinCalendarDays ... 20 false`，日距 `d ≥ 21` 始视为满 20 日放弃），并另以双候选显式对照含起算日口径（`d ≥ 20`）。"
    "与第 84 条第 2 款意定对外转让“三十日内未答复”保持同一公历端点原语与 10 日期限差异，且本条无章程另行约定但书；与既有 `Company/EquityPreemption.lean`（按已届满法定日数 `days ≥ 20`）的单位换算关系见模块头说明。"
    (fun f =>
      let in20 := withinCalendarDays f.courtNoticeDate f.checkDate 20 false
      { enforcementNoticeCompliant := f.courtNotifiedCompanyAndAllShareholders
        preemptionDeemedWaivedAt20Days := in20.map fun within =>
          FactStatus.all [f.courtNotifiedCompanyAndAllShareholders,
            FactStatus.ofBool (!within), f.otherShareholderExercisedPreemption.not] })
    (externalFacts := ["法院执行通知送达公司与全体股东日期及行权表示须查验执行卷宗。"])

theorem art85_enforcement_transfer_iff (f : Art85Facts) :
    ((art85EnforcementEquityTransfer.expected f).enforcementNoticeCompliant = .established ↔
      f.courtNotifiedCompanyAndAllShareholders = .established) ∧
    ((art85EnforcementEquityTransfer.expected f).enforcementNoticeCompliant = .negated ↔
      f.courtNotifiedCompanyAndAllShareholders = .negated) ∧
    (art85EnforcementEquityTransfer.expected f).preemptionDeemedWaivedAt20Days =
      ((withinCalendarDays f.courtNoticeDate f.checkDate 20 false).map fun within =>
        FactStatus.all [f.courtNotifiedCompanyAndAllShareholders,
          FactStatus.ofBool (!within), f.otherShareholderExercisedPreemption.not]) := by
  simp [art85EnforcementEquityTransfer, LegalModel.literal]

/-- 第 85 条“满二十日不行使”失权端点候选解释 A（按《民法典》第 201、203 条排除起算当日，第 20 日仍在期内，日距 `d ≥ 21` 始视为放弃，待复核）。 -/
@[legal_model] def art85WaiverAfter20StartExcludedCandidate : LegalModel (Candidate (Ymd × Ymd)) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 85) "1"
      "人民法院依照法律规定的强制执行程序转让股东的股权时，应当通知公司及全体股东，其他股东在同等条件下有优先购买权。其他股东自人民法院通知之日起满二十日不行使优先购买权的，视为放弃优先购买权。")
    "候选解释 A：按《民法典》第 201、203 条起算当日不计入、次日起算满二十日对应日 24 时届满，故公历日距 `d ≤ 20` 仍在行权期内，`d ≥ 21` 始视为放弃。"
    "标为 `.unverified` 候选解释，与含起算当日/已届满日数口径（`d ≥ 20`）并列；与第 84 条候选解释 A 保持端点一致。"
    { id := "company_art85_20days_waiver_start_excluded"
      provisionId := "cn_03_007#art85.1"
      methods := [.literal, .systematic]
      basis := { kind := .statutoryText
                 sourceTitle := "中华人民共和国公司法第85条与民法典第201、203条"
                 effectiveDate := some 20240701
                 scopeNote := "起算当日不计入，公历日距 d ≥ 21 始失权" }
      status := .unverified
      applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.1.toOrdinal ≤ p.2.toOrdinal
      holds := fun p => withinCalendarDays p.1 p.2 20 false = some false }

/-- 第 85 条“满二十日不行使”失权端点候选解释 B（含起算当日或直接以公历日距视同已届满日数，`d ≥ 20` 即视为放弃，待复核）。 -/
@[legal_model] def art85WaiverAt20ElapsedCandidate : LegalModel (Candidate (Ymd × Ymd)) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 85) "1"
      "人民法院依照法律规定的强制执行程序转让股东的股权时，应当通知公司及全体股东，其他股东在同等条件下有优先购买权。其他股东自人民法院通知之日起满二十日不行使优先购买权的，视为放弃优先购买权。")
    "候选解释 B：含法院通知当日计入首日（或将日距直接等同于已届满法定日数），公历日距 `d ≥ 20` 即视为满二十日放弃优先购买权。"
    "标为 `.unverified` 候选解释，与排除起算当日口径（`d ≥ 21`）并列，对应 `Company/EquityPreemption.lean` `days ≥ 20` 数值阈值。"
    { id := "company_art85_20days_waiver_elapsed"
      provisionId := "cn_03_007#art85.1"
      methods := [.literal]
      basis := { kind := .statutoryText
                 sourceTitle := "中华人民共和国公司法第85条（含起算日/已届满日数口径）"
                 effectiveDate := some 20240701
                 scopeNote := "含起算当日，公历日距 d ≥ 20 失权" }
      status := .unverified
      applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.1.toOrdinal ≤ p.2.toOrdinal
      holds := fun p => withinCalendarDays p.1 p.2 20 true = some false }

theorem art85_20day_candidates_exact_disagreement_iff (courtNoticeDate checkDate : Ymd)
    (hv1 : courtNoticeDate.valid = true) (hv2 : checkDate.valid = true)
    (hord : courtNoticeDate.toOrdinal ≤ checkDate.toOrdinal) :
    (art85WaiverAt20ElapsedCandidate.expected.holds (courtNoticeDate, checkDate) ∧
      ¬ art85WaiverAfter20StartExcludedCandidate.expected.holds (courtNoticeDate, checkDate)) ↔
    checkDate.toOrdinal - courtNoticeDate.toOrdinal = 20 := by
  simp only [art85WaiverAt20ElapsedCandidate, art85WaiverAfter20StartExcludedCandidate,
    LegalModel.literal, withinCalendarDays, calendarDaysBetween?, hv1, hv2, hord, decide_true,
    Bool.and_self, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
    decide_eq_false_iff_not]
  omega

theorem art85_20day_candidates_disagree_witness :
    DisagreeOn
      (fun p : Ymd × Ymd => p.1.valid = true ∧ p.2.valid = true ∧ p.1.toOrdinal ≤ p.2.toOrdinal)
      art85WaiverAt20ElapsedCandidate.expected.holds
      art85WaiverAfter20StartExcludedCandidate.expected.holds := by
  refine ⟨(⟨2025, 5, 1⟩, ⟨2025, 5, 21⟩), by decide, Or.inl ?_⟩
  simp only [art85WaiverAt20ElapsedCandidate, art85WaiverAfter20StartExcludedCandidate,
    LegalModel.literal]
  exact ⟨by decide, by decide⟩

/-- 第 84、85 条六档临界点（`d = 19/20/21` 与 `d = 29/30/31`）双口径对照证明：
验证主模型（起算日排除 `d ≥ N + 1`）与含起算日/已届满日数口径（`d ≥ N`）仅在恰好 `d = 20` 与 `d = 30` 处分化，
其余档位输出完全一致。 -/
theorem art84_art85_six_boundary_points :
    let d0 : Ymd := ⟨2025, 5, 1⟩
    let d19 : Ymd := ⟨2025, 5, 20⟩
    let d20 : Ymd := ⟨2025, 5, 21⟩
    let d21 : Ymd := ⟨2025, 5, 22⟩
    let d29 : Ymd := ⟨2025, 5, 30⟩
    let d30 : Ymd := ⟨2025, 5, 31⟩
    let d31 : Ymd := ⟨2025, 6, 1⟩
    -- Art. 85 (N = 20): d = 19 / 20 / 21
    (art85EnforcementEquityTransfer.expected ⟨.established, d0, d19, .negated⟩).preemptionDeemedWaivedAt20Days = some .negated ∧
    ¬ art85WaiverAt20ElapsedCandidate.expected.holds (d0, d19) ∧
    (art85EnforcementEquityTransfer.expected ⟨.established, d0, d20, .negated⟩).preemptionDeemedWaivedAt20Days = some .negated ∧
    art85WaiverAt20ElapsedCandidate.expected.holds (d0, d20) ∧
    (art85EnforcementEquityTransfer.expected ⟨.established, d0, d21, .negated⟩).preemptionDeemedWaivedAt20Days = some .established ∧
    art85WaiverAt20ElapsedCandidate.expected.holds (d0, d21) ∧
    -- Art. 84 (N = 30): d = 29 / 30 / 31
    (art84LlcEquityTransferAndPreemption.expected ⟨.negated, .negated, .undetermined, .established, .established, d0, d29, .negated⟩).preemptionDeemedWaivedAfter30Days = some .negated ∧
    ¬ art84WaiverAt30ElapsedCandidate.expected.holds (d0, d29) ∧
    (art84LlcEquityTransferAndPreemption.expected ⟨.negated, .negated, .undetermined, .established, .established, d0, d30, .negated⟩).preemptionDeemedWaivedAfter30Days = some .negated ∧
    art84WaiverAt30ElapsedCandidate.expected.holds (d0, d30) ∧
    (art84LlcEquityTransferAndPreemption.expected ⟨.negated, .negated, .undetermined, .established, .established, d0, d31, .negated⟩).preemptionDeemedWaivedAfter30Days = some .established ∧
    art84WaiverAt30ElapsedCandidate.expected.holds (d0, d31) := by
  simp only [art84WaiverAt30ElapsedCandidate, art85WaiverAt20ElapsedCandidate, LegalModel.literal]
  decide

/-- 第 84 条第 2 款与第 85 条优先购买权失权期限对比定理：在通知后第 25 日（`21 ≤ 25 ≤ 30`），
无论采用排除起算日还是含起算日口径，法院强制执行场景均已满 20 日视为放弃，而意定对外转让场景尚在 30 日期限内未视为放弃。 -/
theorem art84_vs_art85_preemption_period_asymmetry :
    let d0 : Ymd := ⟨2025, 5, 1⟩
    let d25 : Ymd := ⟨2025, 5, 26⟩
    (art85EnforcementEquityTransfer.expected ⟨.established, d0, d25, .negated⟩).preemptionDeemedWaivedAt20Days =
      some .established ∧
    (art84LlcEquityTransferAndPreemption.expected
      ⟨.negated, .negated, .undetermined, .established, .established, d0, d25, .negated⟩).preemptionDeemedWaivedAfter30Days =
      some .negated := by
  decide

/-- 第 86 条：书面通知公司变更名册及登记、拒答可诉及受让人自记载于股东名册时起主张行使股东权利。 -/
@[legal_model] structure Art86Facts where
  writtenNoticeToCompany : FactStatus
  companyRefusedOrFailedInReasonableTime : FactStatus
  transfereeRecordedOnRegister : FactStatus

@[legal_model] structure Art86Outcome where
  partiesMaySueCompany : FactStatus
  transfereeMayExerciseShareholderRights : FactStatus

@[legal_model] def art86TransferNoticeAndRegisterEffect : LegalModel (Art86Facts → Art86Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 86) "1"
      "股东转让股权的，应当书面通知公司，请求变更股东名册；需要办理变更登记的，并请求公司向公司登记机关办理变更登记。公司拒绝或者在合理期限内不予答复的，转让人、受让人可以依法向人民法院提起诉讼。")
    "转让人书面通知公司变更名册/登记而公司拒绝或合理期限内不予答复的，转让人与受让人可诉至法院；受让人自记载于股东名册时起可向公司主张行使股东权利。"
    "2023 年修订明确以“记载于股东名册”作为受让人对公司主张股东权利的法定起算时点。"
    (fun f =>
      { partiesMaySueCompany := f.writtenNoticeToCompany.and f.companyRefusedOrFailedInReasonableTime
        transfereeMayExerciseShareholderRights := f.transfereeRecordedOnRegister })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 86) "2"
      "股权转让的，受让人自记载于股东名册时起可以向公司主张行使股东权利。",
      .relatedProvision, "第 86 条第 2 款明确受让人行权起算时点为记载于股东名册之时。"⟩])
    (externalFacts := ["书面通知送达、合理期限界定及股东名册更新日期须查验。"])

theorem art86_register_effect_iff (f : Art86Facts) :
    ((art86TransferNoticeAndRegisterEffect.expected f).partiesMaySueCompany = .established ↔
      f.writtenNoticeToCompany = .established ∧ f.companyRefusedOrFailedInReasonableTime = .established) ∧
    ((art86TransferNoticeAndRegisterEffect.expected f).partiesMaySueCompany = .negated ↔
      f.writtenNoticeToCompany = .negated ∨ f.companyRefusedOrFailedInReasonableTime = .negated) ∧
    ((art86TransferNoticeAndRegisterEffect.expected f).transfereeMayExerciseShareholderRights = .established ↔
      f.transfereeRecordedOnRegister = .established) ∧
    ((art86TransferNoticeAndRegisterEffect.expected f).transfereeMayExerciseShareholderRights = .negated ↔
      f.transfereeRecordedOnRegister = .negated) := by
  simp [art86TransferNoticeAndRegisterEffect, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 87 条：股权转让后注销旧出资证明书、签发新证明书并修改章程与股东名册（该项修章不需股东会表决）。 -/
@[legal_model] structure Art87Facts where
  cancelledOldCertificate : FactStatus
  issuedNewCertificate : FactStatus
  updatedCharterAndRegister : FactStatus
  shareholdersMeetingVotedOnCharterUpdate : FactStatus

@[legal_model] structure Art87Outcome where
  postTransferHousekeepingCompliant : FactStatus
  charterUpdateExemptFromMeetingVote : FactStatus

@[legal_model] def art87PostTransferDocuments : LegalModel (Art87Facts → Art87Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 87) "1"
      "依照本法转让股权后，公司应当及时注销原股东的出资证明书，向新股东签发出资证明书，并相应修改公司章程和股东名册中有关股东及其出资额的记载。对公司章程的该项修改不需再由股东会表决。")
    "股权依法转让后公司须及时换发出资证明书并修改章程和股东名册，且该项因股权转让引发的章程修改不需股东会表决（构成第 66 条第 3 款修章 2/3 表决的法定例外）。"
    "即使 `shareholdersMeetingVotedOnCharterUpdate = .negated`，只要完成三项更新即合规。"
    (fun f =>
      { postTransferHousekeepingCompliant := FactStatus.all
          [f.cancelledOldCertificate, f.issuedNewCertificate, f.updatedCharterAndRegister]
        charterUpdateExemptFromMeetingVote :=
          f.updatedCharterAndRegister.and (f.shareholdersMeetingVotedOnCharterUpdate.or f.shareholdersMeetingVotedOnCharterUpdate.not) })
    (externalFacts := ["出资证明书注销/新发及章程股东名册变更记录须查验。"])

theorem art87_post_transfer_docs_iff (f : Art87Facts) :
    ((art87PostTransferDocuments.expected f).postTransferHousekeepingCompliant = .established ↔
      f.cancelledOldCertificate = .established ∧ f.issuedNewCertificate = .established ∧
      f.updatedCharterAndRegister = .established) ∧
    ((art87PostTransferDocuments.expected f).postTransferHousekeepingCompliant = .negated ↔
      f.cancelledOldCertificate = .negated ∨ f.issuedNewCertificate = .negated ∨
      f.updatedCharterAndRegister = .negated) ∧
    ((art87PostTransferDocuments.expected f).charterUpdateExemptFromMeetingVote = .established ↔
      f.updatedCharterAndRegister = .established ∧
      (f.shareholdersMeetingVotedOnCharterUpdate = .established ∨
        f.shareholdersMeetingVotedOnCharterUpdate = .negated)) ∧
    ((art87PostTransferDocuments.expected f).charterUpdateExemptFromMeetingVote = .negated ↔
      f.updatedCharterAndRegister = .negated) := by
  simp only [art87PostTransferDocuments, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_not_est, fs_not_neg]
  refine ⟨by simp, by simp, by simp, ?_⟩
  cases f.updatedCharterAndRegister <;> cases f.shareholdersMeetingVotedOnCharterUpdate <;> decide

/-- 第 88 条：瑕疵股权与未届期股权转让的出资责任分配（未届期转让人补充责任 vs 逾期/低估连带责任及善意受让人免责）。 -/
@[legal_model] structure Art88Facts where
  isUnmaturedContributionTransfer : FactStatus
  transfereeDefaultedAfterMaturity : FactStatus
  isOverdueOrUndervaluedTransfer : FactStatus
  transfereeBonaFideUnaware : FactStatus

@[legal_model] structure Art88Outcome where
  transfereePrimaryDutyUnmatured : FactStatus
  transferorSupplementaryLiabilityUnmatured : FactStatus
  jointLiabilityDefectiveTransfer : FactStatus
  transferorSoleLiabilityDefectiveTransfer : FactStatus

@[legal_model] def art88TransferContributionLiability : LegalModel (Art88Facts → Art88Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 88) "1"
      "股东转让已认缴出资但未届出资期限的股权的，由受让人承担缴纳该出资的义务；受让人未按期足额缴纳出资的，转让人对受让人未按期缴纳的出资承担补充责任。")
    "转让未届出资期限股权的，受让人承担主缴纳义务，受让人逾期未足额缴纳时转让人承担补充责任；转让已逾期未缴或非货币显著低估股权的，转让人与受让人在出资不足范围内承担连带责任，但受让人不知道且不应当知道存在该情形的由转让人单独承担责任。"
    "完整区分未届期（主责+补充）与已逾期/低估（连带+善意免责）两套法定归责机制。"
    (fun f =>
      { transfereePrimaryDutyUnmatured := f.isUnmaturedContributionTransfer
        transferorSupplementaryLiabilityUnmatured :=
          f.isUnmaturedContributionTransfer.and f.transfereeDefaultedAfterMaturity
        jointLiabilityDefectiveTransfer :=
          f.isOverdueOrUndervaluedTransfer.and f.transfereeBonaFideUnaware.not
        transferorSoleLiabilityDefectiveTransfer :=
          f.isOverdueOrUndervaluedTransfer.and f.transfereeBonaFideUnaware })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 88) "2"
      "未按照公司章程规定的出资日期缴纳出资或者作为出资的非货币财产的实际价额显著低于所认缴的出资额的股东转让股权的，转让人与受让人在出资不足的范围内承担连带责任；受让人不知道且不应当知道存在上述情形的，由转让人承担责任。",
      .relatedProvision, "第 88 条第 2 款规定逾期/低估转让连带责任及善意受让人免责例外。"⟩])
    (externalFacts := ["转让时出资是否届期、非货币财产估值及受让人善意不知情状态须司法查明。"])

theorem art88_transfer_contribution_liability_iff (f : Art88Facts) :
    ((art88TransferContributionLiability.expected f).transfereePrimaryDutyUnmatured = .established ↔
      f.isUnmaturedContributionTransfer = .established) ∧
    ((art88TransferContributionLiability.expected f).transfereePrimaryDutyUnmatured = .negated ↔
      f.isUnmaturedContributionTransfer = .negated) ∧
    ((art88TransferContributionLiability.expected f).transferorSupplementaryLiabilityUnmatured = .established ↔
      f.isUnmaturedContributionTransfer = .established ∧ f.transfereeDefaultedAfterMaturity = .established) ∧
    ((art88TransferContributionLiability.expected f).transferorSupplementaryLiabilityUnmatured = .negated ↔
      f.isUnmaturedContributionTransfer = .negated ∨ f.transfereeDefaultedAfterMaturity = .negated) ∧
    ((art88TransferContributionLiability.expected f).jointLiabilityDefectiveTransfer = .established ↔
      f.isOverdueOrUndervaluedTransfer = .established ∧ f.transfereeBonaFideUnaware = .negated) ∧
    ((art88TransferContributionLiability.expected f).jointLiabilityDefectiveTransfer = .negated ↔
      f.isOverdueOrUndervaluedTransfer = .negated ∨ f.transfereeBonaFideUnaware = .established) ∧
    ((art88TransferContributionLiability.expected f).transferorSoleLiabilityDefectiveTransfer = .established ↔
      f.isOverdueOrUndervaluedTransfer = .established ∧ f.transfereeBonaFideUnaware = .established) ∧
    ((art88TransferContributionLiability.expected f).transferorSoleLiabilityDefectiveTransfer = .negated ↔
      f.isOverdueOrUndervaluedTransfer = .negated ∨ f.transfereeBonaFideUnaware = .negated) := by
  simp [art88TransferContributionLiability, LegalModel.literal, fs_and_est, fs_and_neg,
    fs_not_est, fs_not_neg]

/-- 第 89 条：异议股东回购请求权（三项决议事由 + 控股股东压迫回购）、60 日协商/90 日起诉期及 6 个月转让/注销处置期。 -/
@[legal_model] structure Art89Facts where
  votedAgainstResolution : FactStatus
  fiveYearsNoProfitDistDespiteProfit : FactStatus
  mergerDivisionOrMajorAssetTransfer : FactStatus
  charterTermExpiredAndExtended : FactStatus
  controllingShareholderAbuseSevereHarm : FactStatus
  resolutionDate : Ymd
  negotiationCheckDate : Ymd
  lawsuitFilingDate : Ymd
  buyoutDate : Ymd
  disposalCheckDate : Ymd
  transferredOrCancelled : FactStatus

@[legal_model] structure Art89Outcome where
  dissentBuyoutRightTriggered : FactStatus
  oppressionBuyoutRightTriggered : FactStatus
  negotiationWindow60DaysOpen : Option Bool
  lawsuitWithin90Days : Option Bool
  disposalWithin6MonthsCompliant : Option FactStatus

@[legal_model] def art89DissentingShareholderBuyout : LegalModel (Art89Facts → Art89Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 89) "1"
      "有下列情形之一的，对股东会该项决议投反对票的股东可以请求公司按照合理的价格收购其股权：\n（一）公司连续五年不向股东分配利润，而公司该五年连续盈利，并且符合本法规定的分配利润条件；\n（二）公司合并、分立、转让主要财产；\n（三）公司章程规定的营业期限届满或者章程规定的其他解散事由出现，股东会通过决议修改章程使公司存续。")
    "对法定三项决议投反对票的股东可请求公司以合理价格收购股权（60 日内未达成协议的自决议起 90 日内可起诉）；控股股东滥用权利严重损害公司或其他股东利益的，其他股东无需股东会决议即可请求公司合理价格回购；公司依本条收购的股权须在 6 个月内依法转让或注销。"
    "2023 年修订新增第 3 款“控股股东压迫回购”，不以股东会决议投反对票为前提；6 个月处置期使用 `Ymd.addMonthsClamped?` 精确计算。"
    (fun f =>
      let threeTriggers := fsAny
        [f.fiveYearsNoProfitDistDespiteProfit, f.mergerDivisionOrMajorAssetTransfer,
         f.charterTermExpiredAndExtended]
      let in6m := withinCalendarMonths f.buyoutDate f.disposalCheckDate 6
      { dissentBuyoutRightTriggered := f.votedAgainstResolution.and threeTriggers
        oppressionBuyoutRightTriggered := f.controllingShareholderAbuseSevereHarm
        negotiationWindow60DaysOpen := withinCalendarDays f.resolutionDate f.negotiationCheckDate 60 false
        lawsuitWithin90Days := withinCalendarDays f.resolutionDate f.lawsuitFilingDate 90 false
        disposalWithin6MonthsCompliant := in6m.map fun within =>
          (FactStatus.ofBool within).or f.transferredOrCancelled })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 89) "2"
        "自股东会决议作出之日起六十日内，股东与公司不能达成股权收购协议的，股东可以自股东会决议作出之日起九十日内向人民法院提起诉讼。",
        .relatedProvision, "第 89 条第 2 款设定 60 日协商与 90 日起诉期间。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 89) "3"
        "公司的控股股东滥用股东权利，严重损害公司或者其他股东利益的，其他股东有权请求公司按照合理的价格收购其股权。",
        .relatedProvision, "第 89 条第 3 款确立控股股东压迫情形下的独立回购请求权。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 89) "4"
        "公司因本条第一款、第三款规定的情形收购的本公司股权，应当在六个月内依法转让或者注销。",
        .relatedProvision, "第 89 条第 4 款设定回购股权 6 个月转让或注销义务。"⟩])
    (externalFacts := ["反对票表决记录、连续五年盈利分配条件、控股股东滥用事实及 60/90 日与 6 个月日期须核实。"])

theorem art89_buyout_right_iff (f : Art89Facts) :
    ((art89DissentingShareholderBuyout.expected f).dissentBuyoutRightTriggered = .established ↔
      f.votedAgainstResolution = .established ∧
      (f.fiveYearsNoProfitDistDespiteProfit = .established ∨
        f.mergerDivisionOrMajorAssetTransfer = .established ∨
        f.charterTermExpiredAndExtended = .established)) ∧
    ((art89DissentingShareholderBuyout.expected f).dissentBuyoutRightTriggered = .negated ↔
      f.votedAgainstResolution = .negated ∨
      (f.fiveYearsNoProfitDistDespiteProfit = .negated ∧
        f.mergerDivisionOrMajorAssetTransfer = .negated ∧
        f.charterTermExpiredAndExtended = .negated)) ∧
    ((art89DissentingShareholderBuyout.expected f).oppressionBuyoutRightTriggered = .established ↔
      f.controllingShareholderAbuseSevereHarm = .established) ∧
    ((art89DissentingShareholderBuyout.expected f).oppressionBuyoutRightTriggered = .negated ↔
      f.controllingShareholderAbuseSevereHarm = .negated) ∧
    (art89DissentingShareholderBuyout.expected f).negotiationWindow60DaysOpen =
      withinCalendarDays f.resolutionDate f.negotiationCheckDate 60 false ∧
    (art89DissentingShareholderBuyout.expected f).lawsuitWithin90Days =
      withinCalendarDays f.resolutionDate f.lawsuitFilingDate 90 false ∧
    (art89DissentingShareholderBuyout.expected f).disposalWithin6MonthsCompliant =
      ((withinCalendarMonths f.buyoutDate f.disposalCheckDate 6).map fun within =>
        (FactStatus.ofBool within).or f.transferredOrCancelled) := by
  simp [art89DissentingShareholderBuyout, LegalModel.literal, fsAny,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-- 第 90 条：自然人股东死亡后，其合法继承人可以继承股东资格，但公司章程另有规定的除外。 -/
@[legal_model] structure Art90Facts where
  deceasedWasNaturalPersonShareholder : FactStatus
  claimantIsLawfulHeir : FactStatus
  charterExcludesQualificationInheritance : FactStatus

@[legal_model] def art90ShareholderInheritance : LegalModel (Art90Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 90) "1"
      "自然人股东死亡后，其合法继承人可以继承股东资格；但是，公司章程另有规定的除外。")
    "自然人股东死亡后，除公司章程另有规定排除股东资格继承外，其合法继承人可继承股东资格。"
    "章程排除股东资格继承时，财产权益折价补偿由民法典继承编与公司章程确定。"
    (fun f => FactStatus.all
      [f.deceasedWasNaturalPersonShareholder, f.claimantIsLawfulHeir,
       f.charterExcludesQualificationInheritance.not])
    (externalFacts := ["死亡事实、法定/遗嘱继承人身份及公司章程特别条款须核实。"])

theorem art90_inheritance_iff (f : Art90Facts) :
    (art90ShareholderInheritance.expected f = .established ↔
      f.deceasedWasNaturalPersonShareholder = .established ∧
      f.claimantIsLawfulHeir = .established ∧
      f.charterExcludesQualificationInheritance = .negated) ∧
    (art90ShareholderInheritance.expected f = .negated ↔
      f.deceasedWasNaturalPersonShareholder = .negated ∨
      f.claimantIsLawfulHeir = .negated ∨
      f.charterExcludesQualificationInheritance = .established) := by
  simp [art90ShareholderInheritance, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

end CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.LlcEquityTransfer
