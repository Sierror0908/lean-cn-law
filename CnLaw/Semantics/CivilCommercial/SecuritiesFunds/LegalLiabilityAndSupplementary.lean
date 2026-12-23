import CnLaw.Semantics.CivilCommercial.SecuritiesFunds.Common

/-!
# 《中华人民共和国证券投资基金法》第十四章（下）与第十五章 法律责任续篇及附则（第 138–154 条）

正式法名：《中华人民共和国证券投资基金法》（2012 年修订，2015 年 4 月 24 日修正并施行，
法律编号 `cn_03_018`，版别键 `2015-04-24`）。
官方公开文本：https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f70635e95c74402c878c9f9a0a362c16.html

## 模块范围与阅读导航
本模块完整建模第十四章后段（第 138–151 条）与第十五章附则（第 152–154 条）全部 **17 条**：
- 第 138–144 条：销售支付机构违规划付、挪用结算资金/份额（100 万分界）、登记机构两款分级责任（第 1 款未妥善保存备份 vs 第 2 款隐匿伪造篡改毁损严格加重）、投顾/评价机构违规、IT 服务机构资料违法、律所/会所虚假文件没收业务收入并处 **1–5 倍** 罚款（显性刻画无固定兜底档时零业务收入 `1x..5x = 0` 的法定边界现象）、服务机构缺灾备或泄露非公开信息；
- 第 145–149 条：民事损害赔偿（管理人/托管人分别履职各自担责 vs 共同行为**连带赔偿责任**）、监管人员行政处分、非暴力拒绝阻碍治安管理处罚、证券市场禁入与刑事责任衔接；
- 第 150–151 条：**民事赔偿优先于罚款罚金清偿瀑布**（精确整数分守恒、顺位单调定理，及 `.unverified` 双候选解释精确刻画财产不足时是否涵盖“没收违法所得”之分歧域）、固有财产承担赔偿与罚款罚金（严禁动用基金财产）及罚没款全部上缴国库；
- 第 152–154 条：QDII/QFII 跨境证券投资批准与报国务院批准、公司型/合伙型证券投资基金适用本法、第 154 条施行日期边界（`2013-06-01` 精确 `Ymd` 比较并如实保留 2015 年修正决定留存 2012 年修订原施行日之立法史事实）。
-/

namespace CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.LegalLiabilityAndSupplementary
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation CnLaw.LegalModel
open CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint

/-! ## 第 138–144 条 · 支付、挪用、登记分级、投顾评价、IT、中介（零收入边界）与灾备保密罚则 -/

/-- 第 138 条基金销售支付机构未按规定划付结算资金处罚事实。 -/
@[legal_model] structure Art138Facts where
  violatedSettlementTransferRules : FactStatus
  instFineFen : Nat
  circumstancesSerious : FactStatus
  orderedToStopServiceBusiness : FactStatus
  responsibleWarnedAndQualRevoked : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art138PaymentTransferPenalty : LegalModel (Art138Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 138) "1"
      "基金销售支付机构未按照规定划付基金销售结算资金的，处十万元以上三十万元以下罚款；情节严重的，责令其停止基金服务业务。对直接负责的主管人员和其他直接责任人员给予警告，撤销基金从业资格，并处三万元以上十万元以下罚款。")
    "销售支付机构未按规定划付结算资金（第 99 条）处 10 万–30 万元罚款（情节严重停业），并对责任人员警告、撤销基金从业资格并处 3 万–10 万元罚款。"
    "全部金额采用人民币分精确比较。"
    (fun f =>
      fsImplies f.violatedSettlementTransferRules
        (FactStatus.all
          [inFineRange 10_000_000 30_000_000 f.instFineFen,
           fsImplies f.circumstancesSerious f.orderedToStopServiceBusiness,
           f.responsibleWarnedAndQualRevoked,
           inFineRange 3_000_000 10_000_000 f.responsibleFineFen]))
    (externalFacts := ["违规划付结算资金事实、情节严重认定、停业决定及机构/责任人员罚款与撤证。"])

theorem art138_penalty_iff (f : Art138Facts) :
    (art138PaymentTransferPenalty.expected f = .established ↔
      f.violatedSettlementTransferRules = .negated ∨
      (10_000_000 ≤ f.instFineFen ∧ f.instFineFen ≤ 30_000_000 ∧
       (f.circumstancesSerious = .negated ∨ f.orderedToStopServiceBusiness = .established) ∧
       f.responsibleWarnedAndQualRevoked = .established ∧
       3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 10_000_000)) ∧
    (art138PaymentTransferPenalty.expected f = .negated ↔
      f.violatedSettlementTransferRules = .established ∧
      (f.instFineFen < 10_000_000 ∨ 30_000_000 < f.instFineFen ∨
       (f.circumstancesSerious = .established ∧ f.orderedToStopServiceBusiness = .negated) ∨
       f.responsibleWarnedAndQualRevoked = .negated ∨
       f.responsibleFineFen < 3_000_000 ∨ 10_000_000 < f.responsibleFineFen)) := by
  simp only [art138PaymentTransferPenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 139 条挪用销售结算资金或基金份额双档处罚（100 万元分界）。 -/
@[legal_model] structure Art139Facts where
  misappropriatedSettlementOrUnits : FactStatus
  rectificationAndConfiscationOrdered : FactStatus
  illegalGainFen : Nat
  instFineFen : Nat
  responsibleWarned : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art139MisappropriationPenalty : LegalModel (Art139Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 139) "1"
      "挪用基金销售结算资金或者基金份额的，责令改正，没收违法所得，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足一百万元的，并处十万元以上一百万元以下罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处三万元以上三十万元以下罚款。")
    "挪用销售结算资金或基金份额（第 100 条第 2 款）须责令改正、没收违法所得并按 100 万元分界处 1–5 倍或 10 万–100 万元罚款；对责任人员警告并处 3 万–30 万元罚款。"
    "精确检验 100 万元分界双档与责任人员罚款。"
    (fun f =>
      fsImplies f.misappropriatedSettlementOrUnits
        (FactStatus.all
          [f.rectificationAndConfiscationOrdered,
           dualTierFineValid 100_000_000 1 5 10_000_000 100_000_000 f.illegalGainFen f.instFineFen,
           f.responsibleWarned, inFineRange 3_000_000 30_000_000 f.responsibleFineFen]))
    (externalFacts := ["挪用销售结算资金或份额事实、责令改正没收、违法所得及机构/责任人员罚款（分）。"])

theorem art139_penalty_iff (f : Art139Facts) :
    (art139MisappropriationPenalty.expected f = .established ↔
      f.misappropriatedSettlementOrUnits = .negated ∨
      (f.rectificationAndConfiscationOrdered = .established ∧
       ((100_000_000 ≤ f.illegalGainFen ∧ 1 * f.illegalGainFen ≤ f.instFineFen ∧ f.instFineFen ≤ 5 * f.illegalGainFen) ∨
        (f.illegalGainFen < 100_000_000 ∧ 10_000_000 ≤ f.instFineFen ∧ f.instFineFen ≤ 100_000_000)) ∧
       f.responsibleWarned = .established ∧
       3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 30_000_000)) ∧
    (art139MisappropriationPenalty.expected f = .negated ↔
      f.misappropriatedSettlementOrUnits = .established ∧
      (f.rectificationAndConfiscationOrdered = .negated ∨
       ((100_000_000 ≤ f.illegalGainFen ∧ (f.instFineFen < 1 * f.illegalGainFen ∨ 5 * f.illegalGainFen < f.instFineFen)) ∨
        (f.illegalGainFen < 100_000_000 ∧ (f.instFineFen < 10_000_000 ∨ 100_000_000 < f.instFineFen))) ∨
       f.responsibleWarned = .negated ∨
       f.responsibleFineFen < 3_000_000 ∨ 30_000_000 < f.responsibleFineFen)) := by
  simp only [art139MisappropriationPenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (dualTierFineValid_iff _ _ _ _ _ _ _).1, (dualTierFineValid_iff _ _ _ _ _ _ _).2,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 140 条份额登记机构两款分级责任核验事实（第 1 款未妥善保存备份 vs 第 2 款隐匿伪造篡改毁损）。 -/
@[legal_model] structure Art140Facts where
  p1PoorRetentionOrBackup : FactStatus
  p1RectificationAndWarningOrdered : FactStatus
  p1InstFineFen : Nat
  p1CircumstancesSerious : FactStatus
  p1StoppedServiceBusiness : FactStatus
  p1RespWarnedAndRevoked : FactStatus
  p1RespFineFen : Nat
  p2TamperedOrDestroyedData : FactStatus
  p2RectificationAndMandatoryStopOrdered : FactStatus
  p2InstFineFen : Nat
  p2RespWarnedAndRevoked : FactStatus
  p2RespFineFen : Nat

/-- 第 140 条输出：第 1 款一般失职处罚合规、第 2 款恶意毁损篡改必停业加重处罚合规。 -/
@[legal_model] structure Art140Outcome where
  p1PenaltyCompliant : FactStatus
  p2AggravatedPenaltyCompliant : FactStatus

@[legal_model] def art140RegistrarDataPenalties : LegalModel (Art140Facts → Art140Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 140) "1"
      "基金份额登记机构未妥善保存或者备份基金份额登记数据的，责令改正，给予警告，并处十万元以上三十万元以下罚款；情节严重的，责令其停止基金服务业务。对直接负责的主管人员和其他直接责任人员给予警告，撤销基金从业资格，并处三万元以上十万元以下罚款。")
    "第 1 款未妥善保存或备份数据处 10 万–30 万元（仅情节严重停业，责任人 3 万–10 万元）；第 2 款隐匿伪造篡改毁损数据处 10 万–100 万元且一律必令停止基金服务业务（不待情节严重，责任人升至 3 万–30 万元）。"
    "精确刻画两款在停业门槛（条件停业 vs 必令停业）及机构/个人罚款上限的严格递进。"
    (fun f =>
      { p1PenaltyCompliant :=
          fsImplies f.p1PoorRetentionOrBackup
            (FactStatus.all
              [f.p1RectificationAndWarningOrdered,
               inFineRange 10_000_000 30_000_000 f.p1InstFineFen,
               fsImplies f.p1CircumstancesSerious f.p1StoppedServiceBusiness,
               f.p1RespWarnedAndRevoked,
               inFineRange 3_000_000 10_000_000 f.p1RespFineFen])
        p2AggravatedPenaltyCompliant :=
          fsImplies f.p2TamperedOrDestroyedData
            (FactStatus.all
              [f.p2RectificationAndMandatoryStopOrdered,
               inFineRange 10_000_000 100_000_000 f.p2InstFineFen,
               f.p2RespWarnedAndRevoked,
               inFineRange 3_000_000 30_000_000 f.p2RespFineFen]) })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 140) "2"
          "基金份额登记机构隐匿、伪造、篡改、毁损基金份额登记数据的，责令改正，处十万元以上一百万元以下罚款，并责令其停止基金服务业务。对直接负责的主管人员和其他直接责任人员给予警告，撤销基金从业资格，并处三万元以上三十万元以下罚款。",
        .relatedProvision, "第 140 条第 2 款确立隐匿伪造篡改毁损登记数据的必停业加重罚则。"⟩])
    (externalFacts := ["登记数据保存/备份失职或恶意毁损篡改事实、责令改正/停业及两款机构与责任人罚款（分）。"])

theorem art140_registrar_penalties_iff (f : Art140Facts) :
    ((art140RegistrarDataPenalties.expected f).p1PenaltyCompliant = .established ↔
      f.p1PoorRetentionOrBackup = .negated ∨
      (f.p1RectificationAndWarningOrdered = .established ∧
       10_000_000 ≤ f.p1InstFineFen ∧ f.p1InstFineFen ≤ 30_000_000 ∧
       (f.p1CircumstancesSerious = .negated ∨ f.p1StoppedServiceBusiness = .established) ∧
       f.p1RespWarnedAndRevoked = .established ∧
       3_000_000 ≤ f.p1RespFineFen ∧ f.p1RespFineFen ≤ 10_000_000)) ∧
    ((art140RegistrarDataPenalties.expected f).p1PenaltyCompliant = .negated ↔
      f.p1PoorRetentionOrBackup = .established ∧
      (f.p1RectificationAndWarningOrdered = .negated ∨
       f.p1InstFineFen < 10_000_000 ∨ 30_000_000 < f.p1InstFineFen ∨
       (f.p1CircumstancesSerious = .established ∧ f.p1StoppedServiceBusiness = .negated) ∨
       f.p1RespWarnedAndRevoked = .negated ∨
       f.p1RespFineFen < 3_000_000 ∨ 10_000_000 < f.p1RespFineFen)) ∧
    ((art140RegistrarDataPenalties.expected f).p2AggravatedPenaltyCompliant = .established ↔
      f.p2TamperedOrDestroyedData = .negated ∨
      (f.p2RectificationAndMandatoryStopOrdered = .established ∧
       10_000_000 ≤ f.p2InstFineFen ∧ f.p2InstFineFen ≤ 100_000_000 ∧
       f.p2RespWarnedAndRevoked = .established ∧
       3_000_000 ≤ f.p2RespFineFen ∧ f.p2RespFineFen ≤ 30_000_000)) ∧
    ((art140RegistrarDataPenalties.expected f).p2AggravatedPenaltyCompliant = .negated ↔
      f.p2TamperedOrDestroyedData = .established ∧
      (f.p2RectificationAndMandatoryStopOrdered = .negated ∨
       f.p2InstFineFen < 10_000_000 ∨ 100_000_000 < f.p2InstFineFen ∨
       f.p2RespWarnedAndRevoked = .negated ∨
       f.p2RespFineFen < 3_000_000 ∨ 30_000_000 < f.p2RespFineFen)) := by
  simp only [art140RegistrarDataPenalties, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 141 条投顾/评价机构及从业人员违规执业处罚事实。 -/
@[legal_model] structure Art141Facts where
  violatedAdvisoryOrRatingRules : FactStatus
  instFineFen : Nat
  circumstancesSerious : FactStatus
  orderedToStopServiceBusiness : FactStatus
  responsibleWarnedAndQualRevoked : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art141AdvisoryAndRatingPenalty : LegalModel (Art141Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 141) "1"
      "基金投资顾问机构、基金评价机构及其从业人员违反本法规定开展投资顾问、基金评价服务的，处十万元以上三十万元以下罚款；情节严重的，责令其停止基金服务业务。对直接负责的主管人员和其他直接责任人员给予警告，撤销基金从业资格，并处三万元以上十万元以下罚款。")
    "投顾或评价机构违规执业（第 103、104 条）处 10 万–30 万元罚款（情节严重停业），并对责任人员警告、撤销基金从业资格并处 3 万–10 万元罚款。"
    "全部金额采用人民币分精确比较。"
    (fun f =>
      fsImplies f.violatedAdvisoryOrRatingRules
        (FactStatus.all
          [inFineRange 10_000_000 30_000_000 f.instFineFen,
           fsImplies f.circumstancesSerious f.orderedToStopServiceBusiness,
           f.responsibleWarnedAndQualRevoked,
           inFineRange 3_000_000 10_000_000 f.responsibleFineFen]))
    (externalFacts := ["违规开展投顾或评价服务事实、情节严重认定、停业及机构/责任人员罚款与撤证。"])

theorem art141_penalty_iff (f : Art141Facts) :
    (art141AdvisoryAndRatingPenalty.expected f = .established ↔
      f.violatedAdvisoryOrRatingRules = .negated ∨
      (10_000_000 ≤ f.instFineFen ∧ f.instFineFen ≤ 30_000_000 ∧
       (f.circumstancesSerious = .negated ∨ f.orderedToStopServiceBusiness = .established) ∧
       f.responsibleWarnedAndQualRevoked = .established ∧
       3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 10_000_000)) ∧
    (art141AdvisoryAndRatingPenalty.expected f = .negated ↔
      f.violatedAdvisoryOrRatingRules = .established ∧
      (f.instFineFen < 10_000_000 ∨ 30_000_000 < f.instFineFen ∨
       (f.circumstancesSerious = .established ∧ f.orderedToStopServiceBusiness = .negated) ∨
       f.responsibleWarnedAndQualRevoked = .negated ∨
       f.responsibleFineFen < 3_000_000 ∨ 10_000_000 < f.responsibleFineFen)) := by
  simp only [art141AdvisoryAndRatingPenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 142 条 IT 服务机构资料违法处罚事实。 -/
@[legal_model] structure Art142Facts where
  itMaterialsMissingFalseOrOmitted : FactStatus
  rectificationOrdered : FactStatus
  instFineFen : Nat
  responsibleWarned : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art142ItServiceMaterialsPenalty : LegalModel (Art142Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 142) "1"
      "信息技术系统服务机构未按照规定向国务院证券监督管理机构提供相关信息技术系统资料，或者提供的信息技术系统资料虚假、有重大遗漏的，责令改正，处三万元以上十万元以下罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处一万元以上三万元以下罚款。")
    "IT 服务机构未按规定提供系统资料或提供虚假/重大遗漏资料（第 105 条）的，责令改正并处 3 万–10 万元罚款；对责任人员警告并处 1 万–3 万元罚款。"
    "全部金额采用人民币分精确比较。"
    (fun f =>
      fsImplies f.itMaterialsMissingFalseOrOmitted
        (FactStatus.all
          [f.rectificationOrdered,
           inFineRange 3_000_000 10_000_000 f.instFineFen,
           f.responsibleWarned,
           inFineRange 1_000_000 3_000_000 f.responsibleFineFen]))
    (externalFacts := ["IT 系统资料未提供或虚假/重大遗漏事实、责令改正及机构与责任人员罚款（分）。"])

theorem art142_penalty_iff (f : Art142Facts) :
    (art142ItServiceMaterialsPenalty.expected f = .established ↔
      f.itMaterialsMissingFalseOrOmitted = .negated ∨
      (f.rectificationOrdered = .established ∧
       3_000_000 ≤ f.instFineFen ∧ f.instFineFen ≤ 10_000_000 ∧
       f.responsibleWarned = .established ∧
       1_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 3_000_000)) ∧
    (art142ItServiceMaterialsPenalty.expected f = .negated ↔
      f.itMaterialsMissingFalseOrOmitted = .established ∧
      (f.rectificationOrdered = .negated ∨
       f.instFineFen < 3_000_000 ∨ 10_000_000 < f.instFineFen ∨
       f.responsibleWarned = .negated ∨
       f.responsibleFineFen < 1_000_000 ∨ 3_000_000 < f.responsibleFineFen)) := by
  simp only [art142ItServiceMaterialsPenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 143 条会计师事务所、律师事务所未勤勉尽责致文件虚假/误导/重大遗漏处罚事实（业务收入 1–5 倍，无固定兜底档）。 -/
@[legal_model] structure Art143Facts where
  notDiligentAndFalseMisleadingOrOmitted : FactStatus
  rectificationConfiscationAndLicenseSanctionOrdered : FactStatus
  businessRevenueFen : Nat
  firmFineFen : Nat
  responsibleWarned : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art143IntermediaryFirmPenalty : LegalModel (Art143Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 143) "1"
      "会计师事务所、律师事务所未勤勉尽责，所出具的文件有虚假记载、误导性陈述或者重大遗漏的，责令改正，没收业务收入，暂停或者撤销相关业务许可，并处业务收入一倍以上五倍以下罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处三万元以上十万元以下罚款。")
    "会所/律所未勤勉尽责且出具文件虚假/误导/重大遗漏的，责令改正、没收业务收入、暂停或撤销相关业务许可并处业务收入 1–5 倍罚款；对责任人员警告并处 3 万–10 万元罚款。忠实保留法条未设“没有业务收入固定兜底罚款”之原文结构（业务收入为 0 时机构倍率罚款区间坍缩至 0，不擅自添设兜底金额）。"
    "严格遵守反隐藏冲突铁律：下方单独证明 `businessRevenueFen = 0` 时 `firmFineFen = 0` 是唯一落入 `1x..5x` 的整数值，供法学复核评估是否构成 `interpretiveGap` 或 `legislativeDefect`。"
    (fun f =>
      fsImplies f.notDiligentAndFalseMisleadingOrOmitted
        (FactStatus.all
          [f.rectificationConfiscationAndLicenseSanctionOrdered,
           inFineRange (1 * f.businessRevenueFen) (5 * f.businessRevenueFen) f.firmFineFen,
           f.responsibleWarned,
           inFineRange 3_000_000 10_000_000 f.responsibleFineFen]))
    (externalFacts := ["未勤勉尽责且文件虚假/误导/重大遗漏事实、业务收入（分）、责令改正没收及许可处分、事务所与责任人罚款（分）。"])

theorem art143_penalty_iff (f : Art143Facts) :
    (art143IntermediaryFirmPenalty.expected f = .established ↔
      f.notDiligentAndFalseMisleadingOrOmitted = .negated ∨
      (f.rectificationConfiscationAndLicenseSanctionOrdered = .established ∧
       f.businessRevenueFen ≤ f.firmFineFen ∧ f.firmFineFen ≤ 5 * f.businessRevenueFen ∧
       f.responsibleWarned = .established ∧
       3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 10_000_000)) ∧
    (art143IntermediaryFirmPenalty.expected f = .negated ↔
      f.notDiligentAndFalseMisleadingOrOmitted = .established ∧
      (f.rectificationConfiscationAndLicenseSanctionOrdered = .negated ∨
       f.firmFineFen < f.businessRevenueFen ∨ 5 * f.businessRevenueFen < f.firmFineFen ∨
       f.responsibleWarned = .negated ∨
       f.responsibleFineFen < 3_000_000 ∨ 10_000_000 < f.responsibleFineFen)) := by
  simp only [art143IntermediaryFirmPenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2, Nat.one_mul]
  grind

/-- 第 143 条无兜底固定档之精确边界现象：当业务收入为 0（如免费/尚未收款）时，任何正数机构罚款均落出 `1x..5x` 区间。 -/
theorem art143_zero_revenue_positive_fine_rejected (f : Art143Facts)
    (hviol : f.notDiligentAndFalseMisleadingOrOmitted = .established)
    (hrev0 : f.businessRevenueFen = 0) (hpos : 0 < f.firmFineFen) :
    art143IntermediaryFirmPenalty.expected f = .negated := by
  rw [(art143_penalty_iff f).2]
  exact ⟨hviol, Or.inr (Or.inr (Or.inl (by omega)))⟩

/-- 第 144 条基金服务机构未建应急风控/灾备或泄露非公开信息处罚事实。 -/
@[legal_model] structure Art144Facts where
  missingRiskOrBackupOrLeakedInfo : FactStatus
  instFineFen : Nat
  circumstancesSerious : FactStatus
  orderedToStopServiceBusiness : FactStatus
  responsibleWarnedAndQualRevoked : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art144ServiceRiskAndLeakPenalty : LegalModel (Art144Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 144) "1"
      "基金服务机构未建立应急等风险管理制度和灾难备份系统，或者泄露与基金份额持有人、基金投资运作相关的非公开信息的，处十万元以上三十万元以下罚款；情节严重的，责令其停止基金服务业务。对直接负责的主管人员和其他直接责任人员给予警告，撤销基金从业资格，并处三万元以上十万元以下罚款。")
    "基金服务机构违反第 107 条未建应急风控/灾备或泄露非公开信息的，处 10 万–30 万元罚款（情节严重停业），并对责任人员警告、撤销基金从业资格并处 3 万–10 万元罚款。"
    "全部金额采用人民币分精确比较。"
    (fun f =>
      fsImplies f.missingRiskOrBackupOrLeakedInfo
        (FactStatus.all
          [inFineRange 10_000_000 30_000_000 f.instFineFen,
           fsImplies f.circumstancesSerious f.orderedToStopServiceBusiness,
           f.responsibleWarnedAndQualRevoked,
           inFineRange 3_000_000 10_000_000 f.responsibleFineFen]))
    (externalFacts := ["未建风控灾备或泄密事实、情节严重认定、停业及机构/责任人员罚款与撤证。"])

theorem art144_penalty_iff (f : Art144Facts) :
    (art144ServiceRiskAndLeakPenalty.expected f = .established ↔
      f.missingRiskOrBackupOrLeakedInfo = .negated ∨
      (10_000_000 ≤ f.instFineFen ∧ f.instFineFen ≤ 30_000_000 ∧
       (f.circumstancesSerious = .negated ∨ f.orderedToStopServiceBusiness = .established) ∧
       f.responsibleWarnedAndQualRevoked = .established ∧
       3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 10_000_000)) ∧
    (art144ServiceRiskAndLeakPenalty.expected f = .negated ↔
      f.missingRiskOrBackupOrLeakedInfo = .established ∧
      (f.instFineFen < 10_000_000 ∨ 30_000_000 < f.instFineFen ∨
       (f.circumstancesSerious = .established ∧ f.orderedToStopServiceBusiness = .negated) ∨
       f.responsibleWarnedAndQualRevoked = .negated ∨
       f.responsibleFineFen < 3_000_000 ∨ 10_000_000 < f.responsibleFineFen)) := by
  simp only [art144ServiceRiskAndLeakPenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-! ## 第 145–149 条 · 民事赔偿（按份各自 vs 共同连带）、行政处分、治安处罚、市场禁入与刑责 -/

/-- 第 145 条民事损害赔偿与管理人/托管人各自担责 vs 共同行为连带责任核验事实。 -/
@[legal_model] structure Art145Facts where
  violatedThisLaw : FactStatus
  causedDamageToFundHoldersOrInvestors : FactStatus
  fiduciaryBreachedLawOrContract : FactStatus
  causedDamageToFundOrHolders : FactStatus
  jointActOfManagerAndCustodian : FactStatus

/-- 第 145 条输出：一般民事赔偿责任、管理人/托管人各自独立赔偿责任、管理人与托管人连带赔偿责任。 -/
@[legal_model] structure Art145Outcome where
  generalCivilCompensationLiable : FactStatus
  separateFiduciaryCompensationLiable : FactStatus
  jointAndSeveralFiduciaryLiable : FactStatus

@[legal_model] def art145CivilCompensationLiability : LegalModel (Art145Facts → Art145Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 145) "1"
      "违反本法规定，给基金财产、基金份额持有人或者投资人造成损害的，依法承担赔偿责任。")
    "违反本法致损须负民事赔偿责任；管理人、托管人履行各自职责中违法违约致损，非共同行为时分别对各自行为担责，因共同行为致损时承担连带赔偿责任。"
    "精确分离“各自担责”（`joint = .negated`）与“连带担责”（`joint = .established`），两者在共同行为事实确定时互斥。"
    (fun f =>
      let fidTrigger := f.fiduciaryBreachedLawOrContract.and f.causedDamageToFundOrHolders
      { generalCivilCompensationLiable := f.violatedThisLaw.and f.causedDamageToFundHoldersOrInvestors
        separateFiduciaryCompensationLiable := fidTrigger.and f.jointActOfManagerAndCustodian.not
        jointAndSeveralFiduciaryLiable := fidTrigger.and f.jointActOfManagerAndCustodian })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 145) "2"
          "基金管理人、基金托管人在履行各自职责的过程中，违反本法规定或者基金合同约定，给基金财产或者基金份额持有人造成损害的，应当分别对各自的行为依法承担赔偿责任；因共同行为给基金财产或者基金份额持有人造成损害的，应当承担连带赔偿责任。",
        .relatedProvision, "第 145 条第 2 款确立管理人与托管人各自赔偿与共同行为连带赔偿二分。"⟩])
    (externalFacts := ["违法违约行为、损害因果关系及是否属管理人与托管人共同行为。"])

theorem art145_civil_liability_iff (f : Art145Facts) :
    ((art145CivilCompensationLiability.expected f).generalCivilCompensationLiable = .established ↔
      f.violatedThisLaw = .established ∧ f.causedDamageToFundHoldersOrInvestors = .established) ∧
    ((art145CivilCompensationLiability.expected f).generalCivilCompensationLiable = .negated ↔
      f.violatedThisLaw = .negated ∨ f.causedDamageToFundHoldersOrInvestors = .negated) ∧
    ((art145CivilCompensationLiability.expected f).separateFiduciaryCompensationLiable = .established ↔
      f.fiduciaryBreachedLawOrContract = .established ∧ f.causedDamageToFundOrHolders = .established ∧
      f.jointActOfManagerAndCustodian = .negated) ∧
    ((art145CivilCompensationLiability.expected f).separateFiduciaryCompensationLiable = .negated ↔
      f.fiduciaryBreachedLawOrContract = .negated ∨ f.causedDamageToFundOrHolders = .negated ∨
      f.jointActOfManagerAndCustodian = .established) ∧
    ((art145CivilCompensationLiability.expected f).jointAndSeveralFiduciaryLiable = .established ↔
      f.fiduciaryBreachedLawOrContract = .established ∧ f.causedDamageToFundOrHolders = .established ∧
      f.jointActOfManagerAndCustodian = .established) ∧
    ((art145CivilCompensationLiability.expected f).jointAndSeveralFiduciaryLiable = .negated ↔
      f.fiduciaryBreachedLawOrContract = .negated ∨ f.causedDamageToFundOrHolders = .negated ∨
      f.jointActOfManagerAndCustodian = .negated) := by
  simp only [art145CivilCompensationLiability, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]
  grind

/-- 第 146 条监管人员渎职/滥权/徇私/受贿行政处分事实。 -/
@[legal_model] structure Art146Facts where
  isSecuritiesRegulatorStaff : FactStatus
  neglectsDuty : FactStatus
  abusesPower : FactStatus
  commitsFavoritismFraud : FactStatus
  solicitsOrAcceptsBribes : FactStatus

@[legal_model] def art146RegulatorDisciplinaryLiability : LegalModel (Art146Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 146) "1"
      "证券监督管理机构工作人员玩忽职守、滥用职权、徇私舞弊或者利用职务上的便利索取或者收受他人财物的，依法给予行政处分。")
    "证券监管机构工作人员实施玩忽职守、滥用职权、徇私舞弊或职务索贿受贿四类行为之一即触发依法行政处分。"
    "构成犯罪的另依第 149 条追究刑事责任。"
    (fun f =>
      f.isSecuritiesRegulatorStaff.and
        (fsAny [f.neglectsDuty, f.abusesPower, f.commitsFavoritismFraud, f.solicitsOrAcceptsBribes]))
    (externalFacts := ["人员监管身份及四类违纪违法事实。"])

theorem art146_regulator_discipline_iff (f : Art146Facts) :
    (art146RegulatorDisciplinaryLiability.expected f = .established ↔
      f.isSecuritiesRegulatorStaff = .established ∧
      (f.neglectsDuty = .established ∨ f.abusesPower = .established ∨
       f.commitsFavoritismFraud = .established ∨ f.solicitsOrAcceptsBribes = .established)) ∧
    (art146RegulatorDisciplinaryLiability.expected f = .negated ↔
      f.isSecuritiesRegulatorStaff = .negated ∨
      (f.neglectsDuty = .negated ∧ f.abusesPower = .negated ∧
       f.commitsFavoritismFraud = .negated ∧ f.solicitsOrAcceptsBribes = .negated)) := by
  simp only [art146RegulatorDisciplinaryLiability, LegalModel.literal, fsAny,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]
  grind

/-- 第 147 条非暴力威胁拒绝阻碍监督检查治安管理处罚事实。 -/
@[legal_model] structure Art147Facts where
  refusesOrObstructsLawfulSupervision : FactStatus
  usesViolenceOrThreats : FactStatus

@[legal_model] def art147PublicSecurityPenalty : LegalModel (Art147Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 147) "1"
      "拒绝、阻碍证券监督管理机构及其工作人员依法行使监督检查、调查职权未使用暴力、威胁方法的，依法给予治安管理处罚。")
    "拒绝、阻碍依法监督检查或调查且未使用暴力、威胁方法的，依法给予治安管理处罚；使用暴力、威胁方法的超出本条范围并衔接第 149 条刑事责任（妨害公务罪）。"
    "精确刻画“未使用暴力、威胁方法”的界分要件。"
    (fun f => f.refusesOrObstructsLawfulSupervision.and f.usesViolenceOrThreats.not)
    (externalFacts := ["拒绝阻碍依法执法事实及是否使用暴力或威胁方法。"])

theorem art147_public_security_iff (f : Art147Facts) :
    (art147PublicSecurityPenalty.expected f = .established ↔
      f.refusesOrObstructsLawfulSupervision = .established ∧ f.usesViolenceOrThreats = .negated) ∧
    (art147PublicSecurityPenalty.expected f = .negated ↔
      f.refusesOrObstructsLawfulSupervision = .negated ∨ f.usesViolenceOrThreats = .established) := by
  simp [art147PublicSecurityPenalty, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

/-- 第 148 条证券市场禁入措施触发事实。 -/
@[legal_model] structure Art148Facts where
  violatedLawAdminRegOrCsrcRule : FactStatus
  circumstancesSerious : FactStatus

@[legal_model] def art148MarketBanEligibility : LegalModel (Art148Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 148) "1"
      "违反法律、行政法规或者国务院证券监督管理机构的有关规定，情节严重的，国务院证券监督管理机构可以对有关责任人员采取证券市场禁入的措施。")
    "违反法律、行政法规或证监会有关规定且情节严重的，证监会可以对有关责任人员采取证券市场禁入措施。"
    "一般轻微违法未达“情节严重”门槛不得采取证券市场禁入。"
    (fun f => f.violatedLawAdminRegOrCsrcRule.and f.circumstancesSerious)
    (externalFacts := ["违法违规事实及情节严重认定。"])

theorem art148_market_ban_iff (f : Art148Facts) :
    (art148MarketBanEligibility.expected f = .established ↔
      f.violatedLawAdminRegOrCsrcRule = .established ∧ f.circumstancesSerious = .established) ∧
    (art148MarketBanEligibility.expected f = .negated ↔
      f.violatedLawAdminRegOrCsrcRule = .negated ∨ f.circumstancesSerious = .negated) := by
  simp [art148MarketBanEligibility, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 149 条违反本法构成犯罪追究刑事责任事实。 -/
@[legal_model] structure Art149Facts where
  violatedThisLaw : FactStatus
  constitutesCrime : FactStatus

@[legal_model] def art149CriminalLiability : LegalModel (Art149Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 149) "1"
      "违反本法规定，构成犯罪的，依法追究刑事责任。")
    "违反本法规定且构成犯罪的，依法追究刑事责任（与第 117 条移送司法机关相衔接）。"
    "具体罪名与量刑另依《刑法》核定。"
    (fun f => f.violatedThisLaw.and f.constitutesCrime)
    (externalFacts := ["违反本法事实及是否达到《刑法》入罪标准。"])

theorem art149_criminal_liability_iff (f : Art149Facts) :
    (art149CriminalLiability.expected f = .established ↔
      f.violatedThisLaw = .established ∧ f.constitutesCrime = .established) ∧
    (art149CriminalLiability.expected f = .negated ↔
      f.violatedThisLaw = .negated ∨ f.constitutesCrime = .negated) := by
  simp [art149CriminalLiability, LegalModel.literal, fs_and_est, fs_and_neg]

/-! ## 第 150–151 条 · 民事赔偿优先清偿瀑布（含双候选解释）与固有财产承担及上缴国库 -/

/-- 第 150 条民事赔偿优先于罚款罚金清偿瀑布输入（金额单位：人民币分）。 -/
@[legal_model] structure Art150Facts where
  availableAssetsFen : Nat
  civilCompensationDueFen : Nat
  adminAndCriminalFinesDueFen : Nat

/-- 第 150 条输出：民事优先实付额、罚款罚金实付额、支付后剩余财产额。 -/
@[legal_model] structure Art150Outcome where
  civilPaidFen : Nat
  finesPaidFen : Nat
  remainingAssetsFen : Nat

@[legal_model] def art150CivilPriorityWaterfall : LegalModel (Art150Facts → Art150Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 150) "1"
      "违反本法规定，应当承担民事赔偿责任和缴纳罚款、罚金，其财产不足以同时支付时，先承担民事赔偿责任。")
    "责任人财产先全额清偿民事赔偿责任（`min assets civilDue`），仅当民事赔偿获足额清偿后仍有余额时，方以剩余财产缴纳罚款与罚金（`min (assets - civilPaid) finesDue`）。"
    "全部以整数分精确守恒；就财产不足同时支付民事赔偿与“没收违法所得”之边界，见下方 `.unverified` 双候选解释。"
    (fun f =>
      let civilPaid := min f.availableAssetsFen f.civilCompensationDueFen
      let afterCivil := f.availableAssetsFen - civilPaid
      let finesPaid := min afterCivil f.adminAndCriminalFinesDueFen
      { civilPaidFen := civilPaid
        finesPaidFen := finesPaid
        remainingAssetsFen := afterCivil - finesPaid })
    (externalFacts := ["可供执行固有财产总额（分）、应承担民事赔偿额（分）及应缴纳罚款罚金额（分）。"])

theorem art150_waterfall_conservation_and_priority (f : Art150Facts) :
    let r := art150CivilPriorityWaterfall.expected f
    r.civilPaidFen = min f.availableAssetsFen f.civilCompensationDueFen ∧
    r.finesPaidFen = min (f.availableAssetsFen - r.civilPaidFen) f.adminAndCriminalFinesDueFen ∧
    r.civilPaidFen + r.finesPaidFen + r.remainingAssetsFen = f.availableAssetsFen ∧
    r.civilPaidFen ≤ f.civilCompensationDueFen ∧
    r.finesPaidFen ≤ f.adminAndCriminalFinesDueFen ∧
    (r.civilPaidFen < f.civilCompensationDueFen → r.finesPaidFen = 0 ∧ r.remainingAssetsFen = 0) ∧
    (f.civilCompensationDueFen + f.adminAndCriminalFinesDueFen ≤ f.availableAssetsFen →
      r.civilPaidFen = f.civilCompensationDueFen ∧ r.finesPaidFen = f.adminAndCriminalFinesDueFen) := by
  simp only [art150CivilPriorityWaterfall, LegalModel.literal]
  refine ⟨trivial, trivial, by omega, by omega, by omega, ?_, ?_⟩
  · intro h; omega
  · intro h; omega

/-- 第 150 条双候选解释输入：同时存在民事赔偿、罚款罚金、没收违法所得与可供执行财产（单位：人民币分）。 -/
@[legal_model] structure Art150ConfiscationFacts where
  availableAssetsFen : Nat
  civilDueFen : Nat
  finesDueFen : Nat
  confiscationDueFen : Nat

/-- 第 150 条候选解释 A（`.unverified`）：字面限缩读法——“先承担民事赔偿责任”仅针对原文列明的“罚款、罚金”，故仅当存在应缴罚款/罚金且财产不足以同时支付民事赔偿与罚款/罚金时（`0 < finesDueFen ∧ assets < civilDueFen + finesDueFen`）方触发国家罚没收缴让位。 -/
@[legal_model] def art150LiteralFinesOnlyCandidate : LegalModel (Candidate Art150ConfiscationFacts) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 150) "1"
      "违反本法规定，应当承担民事赔偿责任和缴纳罚款、罚金，其财产不足以同时支付时，先承担民事赔偿责任。")
    "候选解释 A（字面限缩）：第 150 条明文仅列“罚款、罚金”未列“没收违法所得”（对比第 151 条第 2 款并列列举“罚款、罚金和没收的违法所得”），故民事优先导致国家罚没收缴受限仅在 `0 < finesDueFen ∧ availableAssetsFen < civilDueFen + finesDueFen` 时成立。"
    "标为 `.unverified`，与体系扩张读法均非恒真亦非恒假，留待法学专家结合《证券法》第 220 条及执行司法解释复核。"
    { id := "cn_03_018_art150_literal_fines_only"
      provisionId := "cn_03_018:2015-04-24:150:1"
      methods := [.literal]
      basis :=
        { kind := .statutoryText
          sourceTitle := "中华人民共和国证券投资基金法（2015修正）第一百五十条、第一百五十一条第二款"
          effectiveDate := some 20150424
          scopeNote := "字面仅覆盖罚款、罚金：0 < finesDue ∧ assets < civilDue + finesDue（待法学复核）。" }
      status := .unverified
      applies := fun x => 0 < x.civilDueFen ∧ 0 < x.confiscationDueFen
      holds := fun x => 0 < x.finesDueFen ∧ x.availableAssetsFen < x.civilDueFen + x.finesDueFen }

/-- 第 150 条候选解释 B（`.unverified`）：体系扩张读法——财产不足以同时支付民事赔偿、罚款/罚金与没收违法所得（`assets < civilDueFen + finesDueFen + confiscationDueFen`）时，国家罚没收缴（含没收违法所得）均须让位于民事赔偿优先清偿。 -/
@[legal_model] def art150SystematicIncludesConfiscationCandidate :
    LegalModel (Candidate Art150ConfiscationFacts) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 150) "1"
      "违反本法规定，应当承担民事赔偿责任和缴纳罚款、罚金，其财产不足以同时支付时，先承担民事赔偿责任。")
    "候选解释 B（体系扩张）：基于保护投资人立法宗旨（第 1 条）及同类金融法民事优先原则，财产不足以同时支付民事赔偿、罚款/罚金与没收违法所得（`availableAssetsFen < civilDueFen + finesDueFen + confiscationDueFen`）时，国家罚没收缴（含没收违法所得）均须让位于民事赔偿。"
    "标为 `.unverified`，与字面限缩读法在罚款/罚金不足时同真、总资产充足时同假，并在精确非平凡域上严格分歧。"
    { id := "cn_03_018_art150_systematic_includes_confiscation"
      provisionId := "cn_03_018:2015-04-24:150:1"
      methods := [.systematic, .purposive]
      basis :=
        { kind := .statutoryText
          sourceTitle := "中华人民共和国证券投资基金法（2015修正）第一条、第一百五十条"
          effectiveDate := some 20150424
          scopeNote := "体系扩张至没收违法所得：assets < civilDue + finesDue + confiscationDue（待法学复核）。" }
      status := .unverified
      applies := fun x => 0 < x.civilDueFen ∧ 0 < x.confiscationDueFen
      holds := fun x => x.availableAssetsFen < x.civilDueFen + x.finesDueFen + x.confiscationDueFen }

theorem art150_confiscation_priority_candidates_disagree_iff (x : Art150ConfiscationFacts)
    (_hc : 0 < x.civilDueFen) (_hk : 0 < x.confiscationDueFen) :
    (art150SystematicIncludesConfiscationCandidate.expected.holds x ∧
      ¬ art150LiteralFinesOnlyCandidate.expected.holds x) ↔
      (x.finesDueFen = 0 ∨ x.civilDueFen + x.finesDueFen ≤ x.availableAssetsFen) ∧
      x.availableAssetsFen < x.civilDueFen + x.finesDueFen + x.confiscationDueFen := by
  simp only [art150SystematicIncludesConfiscationCandidate, art150LiteralFinesOnlyCandidate,
    LegalModel.literal]
  omega

theorem art150_confiscation_priority_disagreement_witness :
    DisagreeOn
      (fun x => 0 < x.civilDueFen ∧ 0 < x.confiscationDueFen)
      art150SystematicIncludesConfiscationCandidate.expected.holds
      art150LiteralFinesOnlyCandidate.expected.holds ∧
    (let bothTrue : Art150ConfiscationFacts := ⟨100, 80, 50, 40⟩
     art150LiteralFinesOnlyCandidate.expected.holds bothTrue ∧
     art150SystematicIncludesConfiscationCandidate.expected.holds bothTrue) ∧
    (let bothFalse : Art150ConfiscationFacts := ⟨200, 80, 50, 40⟩
     ¬ art150LiteralFinesOnlyCandidate.expected.holds bothFalse ∧
     ¬ art150SystematicIncludesConfiscationCandidate.expected.holds bothFalse) := by
  refine ⟨⟨⟨140, 80, 50, 40⟩, by decide, ?_⟩, ?_, ?_⟩
  · simp only [art150SystematicIncludesConfiscationCandidate, art150LiteralFinesOnlyCandidate,
      LegalModel.literal]
    decide
  · simp only [art150SystematicIncludesConfiscationCandidate, art150LiteralFinesOnlyCandidate,
      LegalModel.literal]
    decide
  · simp only [art150SystematicIncludesConfiscationCandidate, art150LiteralFinesOnlyCandidate,
      LegalModel.literal]
    decide

/-- 第 151 条固有财产承担赔偿罚款罚金（严禁动用基金财产）及罚没款全部上缴国库事实。 -/
@[legal_model] structure Art151Facts where
  paidStrictlyFromOwnAssets : FactStatus
  usedFundPropertyToPay : FactStatus
  allFinesAndConfiscationsRemittedToTreasury : FactStatus

/-- 第 151 条输出：机构承担责任资金来源合规、罚没款上缴国库合规。 -/
@[legal_model] structure Art151Outcome where
  ownAssetsSourceCompliant : FactStatus
  treasuryRemittanceCompliant : FactStatus

@[legal_model] def art151OwnAssetsAndTreasury : LegalModel (Art151Facts → Art151Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 151) "1"
      "依照本法规定，基金管理人、基金托管人、基金服务机构应当承担的民事赔偿责任和缴纳的罚款、罚金，由基金管理人、基金托管人、基金服务机构以其固有财产承担。")
    "管理人、托管人与服务机构承担民事赔偿和罚款罚金必须完全以其固有财产承担（严禁动用基金财产）；依法收缴的罚款、罚金与没收的违法所得必须全部上缴国库。"
    "与第 5 条、第 100 条基金财产及客户资金独立性首尾呼应。"
    (fun f =>
      { ownAssetsSourceCompliant := f.paidStrictlyFromOwnAssets.and f.usedFundPropertyToPay.not
        treasuryRemittanceCompliant := f.allFinesAndConfiscationsRemittedToTreasury })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 151) "2"
          "依法收缴的罚款、罚金和没收的违法所得，应当全部上缴国库。",
        .relatedProvision, "第 151 条第 2 款要求罚款、罚金与没收违法所得全部上缴国库。"⟩])
    (externalFacts := ["赔款与罚款资金来源账户、是否动用基金财产及罚没款上缴国库凭证。"])

theorem art151_own_assets_treasury_iff (f : Art151Facts) :
    ((art151OwnAssetsAndTreasury.expected f).ownAssetsSourceCompliant = .established ↔
      f.paidStrictlyFromOwnAssets = .established ∧ f.usedFundPropertyToPay = .negated) ∧
    ((art151OwnAssetsAndTreasury.expected f).ownAssetsSourceCompliant = .negated ↔
      f.paidStrictlyFromOwnAssets = .negated ∨ f.usedFundPropertyToPay = .established) ∧
    ((art151OwnAssetsAndTreasury.expected f).treasuryRemittanceCompliant = .established ↔
      f.allFinesAndConfiscationsRemittedToTreasury = .established) ∧
    ((art151OwnAssetsAndTreasury.expected f).treasuryRemittanceCompliant = .negated ↔
      f.allFinesAndConfiscationsRemittedToTreasury = .negated) := by
  simp [art151OwnAssetsAndTreasury, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_not_est, fs_not_neg]

/-! ## 第 152–154 条 · 跨境基金批准（QDII/QFII）、公司型/合伙型基金适用及施行日期 -/

/-- 第 152 条境内募集投境外基金（QDII）与合格境外投资者境内投资（QFII）批准核验事实。 -/
@[legal_model] structure Art152Facts where
  isCrossBorderQdiiOrQfiiActivity : FactStatus
  approvedByCsrc : FactStatus
  implementingRulesJointlyMadeAndStateCouncilApproved : FactStatus

@[legal_model] def art152CrossBorderSecuritiesInvestment : LegalModel (Art152Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 152) "1"
      "在中华人民共和国境内募集投资境外证券的基金，以及合格境外投资者在境内进行证券投资，应当经国务院证券监督管理机构批准，具体办法由国务院证券监督管理机构会同国务院有关部门规定，报国务院批准。")
    "境内募集投资境外证券的基金及合格境外投资者境内证券投资须经证监会批准，且配套具体办法须由证监会会同国务院有关部门规定并报国务院批准。"
    "未涉及跨境证券投资时不触发本条特别审批。"
    (fun f =>
      fsImplies f.isCrossBorderQdiiOrQfiiActivity
        (f.approvedByCsrc.and f.implementingRulesJointlyMadeAndStateCouncilApproved))
    (externalFacts := ["是否属 QDII/QFII 跨境证券投资、证监会批准文件及国务院批准之具体办法依据。"])

theorem art152_cross_border_iff (f : Art152Facts) :
    (art152CrossBorderSecuritiesInvestment.expected f = .established ↔
      f.isCrossBorderQdiiOrQfiiActivity = .negated ∨
      (f.approvedByCsrc = .established ∧
       f.implementingRulesJointlyMadeAndStateCouncilApproved = .established)) ∧
    (art152CrossBorderSecuritiesInvestment.expected f = .negated ↔
      f.isCrossBorderQdiiOrQfiiActivity = .established ∧
      (f.approvedByCsrc = .negated ∨
       f.implementingRulesJointlyMadeAndStateCouncilApproved = .negated)) := by
  simp only [art152CrossBorderSecuritiesInvestment, LegalModel.literal,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg]
  grind

/-- 第 153 条公司型/合伙型证券投资基金适用本法核验事实。 -/
@[legal_model] structure Art153Facts where
  publicOrNonPublicRaising : FactStatus
  purposeIsSecuritiesInvestment : FactStatus
  isCompanyOrPartnership : FactStatus
  assetsManagedByManagerOrGeneralPartner : FactStatus

@[legal_model] def art153CorporateOrPartnershipFundScope : LegalModel (Art153Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 153) "1"
      "公开或者非公开募集资金，以进行证券投资活动为目的设立的公司或者合伙企业，资产由基金管理人或者普通合伙人管理的，其证券投资活动适用本法。")
    "同时具备公开或非公开募资、以证券投资活动为目的、组织形态为公司或合伙企业、且资产由基金管理人或普通合伙人管理四要件的，其证券投资活动适用本法。"
    "将公司型与合伙型证券投资基金纳入本法统一规范，避免仅以组织法形式规避基金监管。"
    (fun f => FactStatus.all
      [f.publicOrNonPublicRaising, f.purposeIsSecuritiesInvestment,
       f.isCompanyOrPartnership, f.assetsManagedByManagerOrGeneralPartner])
    (externalFacts := ["募资方式、设立目的、公司/合伙形态及资产是否由管理人或普通合伙人管理。"])

theorem art153_corporate_partnership_fund_iff (f : Art153Facts) :
    (art153CorporateOrPartnershipFundScope.expected f = .established ↔
      f.publicOrNonPublicRaising = .established ∧
      f.purposeIsSecuritiesInvestment = .established ∧
      f.isCompanyOrPartnership = .established ∧
      f.assetsManagedByManagerOrGeneralPartner = .established) ∧
    (art153CorporateOrPartnershipFundScope.expected f = .negated ↔
      f.publicOrNonPublicRaising = .negated ∨
      f.purposeIsSecuritiesInvestment = .negated ∨
      f.isCompanyOrPartnership = .negated ∨
      f.assetsManagedByManagerOrGeneralPartner = .negated) := by
  simp [art153CorporateOrPartnershipFundScope, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg]

/-- 第 154 条施行日期核验（历史条文留存 2012 年修订版 2013-06-01 施行日；2015-04-24 修正决定自公布之日起施行）。 -/
@[legal_model] structure Art154Facts where
  queryDate? : Option Ymd

@[legal_model] def art154EffectiveDateClause : LegalModel (Art154Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 154) "1"
      "本法自2013年6月1日起施行。")
    "第 154 条原文载明 2012 年修订版自 2013 年 6 月 1 日起施行；查询日期早于 2013-06-01 为否定、自 2013-06-01 起为成立，缺失或非法公历日期（如 2013-02-29）保持 `.undetermined`。"
    "须区分历史条文留存的原施行日（2013-06-01）与 2015 年 4 月 24 日修正决定的生效日（公布日起施行），本模型仅忠实刻画第 154 条所载 2013-06-01 日期界限，不以原施行日溯及覆盖 2015 年修正条文。"
    (fun f =>
      match f.queryDate? with
      | none => .undetermined
      | some d => fsOfOptionBool (onOrAfterEffectiveDate { year := 2013, month := 6, day := 1 } d))
    (externalFacts := ["待核验的公历日期及个案适用条文是否属于 2015-04-24 修正改动条款。"])

theorem art154_effective_date_iff (f : Art154Facts) :
    (art154EffectiveDateClause.expected f = .established ↔
      match f.queryDate? with
      | none => False
      | some d => onOrAfterEffectiveDate { year := 2013, month := 6, day := 1 } d = some true) ∧
    (art154EffectiveDateClause.expected f = .negated ↔
      match f.queryDate? with
      | none => False
      | some d => onOrAfterEffectiveDate { year := 2013, month := 6, day := 1 } d = some false) := by
  cases h : f.queryDate? with
  | none =>
    simp [art154EffectiveDateClause, LegalModel.literal, h]
  | some d =>
    simp [art154EffectiveDateClause, LegalModel.literal, h,
      fsOfOptionBool_est, fsOfOptionBool_neg]

theorem art154_effective_date_boundaries :
    art154EffectiveDateClause.expected ⟨some { year := 2013, month := 5, day := 31 }⟩ = .negated ∧
    art154EffectiveDateClause.expected ⟨some { year := 2013, month := 6, day := 1 }⟩ = .established ∧
    art154EffectiveDateClause.expected ⟨some { year := 2013, month := 2, day := 29 }⟩ = .undetermined ∧
    art154EffectiveDateClause.expected ⟨none⟩ = .undetermined := by
  decide

end CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.LegalLiabilityAndSupplementary
