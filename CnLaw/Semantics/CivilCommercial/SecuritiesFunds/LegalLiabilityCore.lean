import CnLaw.Semantics.CivilCommercial.SecuritiesFunds.Common

/-!
# 《中华人民共和国证券投资基金法》第十四章 法律责任（上）（第 120–128、131–137 条）

正式法名：《中华人民共和国证券投资基金法》（2012 年修订，2015 年 4 月 24 日修正并施行，
法律编号 `cn_03_018`，版别键 `2015-04-24`）。
官方公开文本：https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f70635e95c74402c878c9f9a0a362c16.html

## 模块范围与阅读导航
本模块完整建模第十四章法律责任前段未认领条款共 **16 条**（第 120–128、131–137 条；
第 119 条已由仓库既有 `Findings` 覆盖，第 129、130 条由社区在途 PR 覆盖，本模块严格排除、零重叠）：
- 全部行政罚款、违法所得分界阈值与募集金额比例罚款均采用人民币整数“分”精确建模
  （1 万元 = `1_000_000` 分，10 万元 = `10_000_000` 分，30 万元 = `30_000_000` 分，
   50 万元 = `50_000_000` 分，100 万元 = `100_000_000` 分）；
- 精确刻画机构罚款与直接负责主管人员/其他直接责任人员双轨追责、警告/暂停或撤销资格、
  必罚 vs 裁量“可以处罚”（第 126、132 条）、1%–5% 所募资金比例罚款（第 127 条）、
  以及 100 万 / 50 万 / 30 万分界双档（1–5 倍 vs 固定兜底区间）衔接边界与连续性；
- 第 123 条第 2 款显性刻画侵占、挪用所得归入基金财产及“法律、行政法规另有规定”例外。
-/

namespace CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.LegalLiabilityCore
open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint

/-! ## 第 120–126 条 · 申报、禁业、分账、第 20/23 条禁令、擅自托管与相互持股罚则 -/

/-- 第 120 条两款违反第 17 条双轨处罚核验事实（金额单位：人民币分）。 -/
@[legal_model] structure Art120Facts where
  individualFailedArt17p1 : FactStatus
  individualRectificationOrdered : FactStatus
  individualFineFen : Nat
  institutionViolatedArt17p2 : FactStatus
  instRectificationOrdered : FactStatus
  instFineFen : Nat
  responsibleWarnedAndQualSanctioned : FactStatus
  responsibleFineFen : Nat

/-- 第 120 条输出：第 1 款个人未申报处罚合规、第 2 款机构未建制/备案双轨处罚合规。 -/
@[legal_model] structure Art120Outcome where
  p1PersonalPenaltyCompliant : FactStatus
  p2InstitutionalPenaltyCompliant : FactStatus

@[legal_model] def art120Art17Penalty : LegalModel (Art120Facts → Art120Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 120) "1"
      "基金管理人的董事、监事、高级管理人员和其他从业人员，基金托管人的专门基金托管部门的高级管理人员和其他从业人员，未按照本法第十七条第一款规定申报的，责令改正，处三万元以上十万元以下罚款。")
    "违反第 17 条第 1 款未申报者须责令改正并处 3 万–10 万元罚款；机构违反第 17 条第 2 款须责令改正并处 10 万–100 万元罚款，同时对直接责任人员给予警告、暂停或撤销基金从业资格并处 3 万–30 万元罚款。"
    "两款罚则独立核验，全部金额以人民币分精确校验。"
    (fun f =>
      { p1PersonalPenaltyCompliant :=
          fsImplies f.individualFailedArt17p1
            (f.individualRectificationOrdered.and (inFineRange 3_000_000 10_000_000 f.individualFineFen))
        p2InstitutionalPenaltyCompliant :=
          fsImplies f.institutionViolatedArt17p2
            (FactStatus.all
              [f.instRectificationOrdered,
               inFineRange 10_000_000 100_000_000 f.instFineFen,
               f.responsibleWarnedAndQualSanctioned,
               inFineRange 3_000_000 30_000_000 f.responsibleFineFen]) })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 120) "2"
          "基金管理人、基金托管人违反本法第十七条第二款规定的，责令改正，处十万元以上一百万元以下罚款；对直接负责的主管人员和其他直接责任人员给予警告，暂停或者撤销基金从业资格，并处三万元以上三十万元以下罚款。",
        .relatedProvision, "第 120 条第 2 款规定机构及责任人员双轨处罚。"⟩])
    (externalFacts := ["违反第 17 条两款查明事实、责令改正、警告与资格处分及罚款金额（分）。"])

theorem art120_penalty_iff (f : Art120Facts) :
    ((art120Art17Penalty.expected f).p1PersonalPenaltyCompliant = .established ↔
      f.individualFailedArt17p1 = .negated ∨
      (f.individualRectificationOrdered = .established ∧
       3_000_000 ≤ f.individualFineFen ∧ f.individualFineFen ≤ 10_000_000)) ∧
    ((art120Art17Penalty.expected f).p1PersonalPenaltyCompliant = .negated ↔
      f.individualFailedArt17p1 = .established ∧
      (f.individualRectificationOrdered = .negated ∨
       f.individualFineFen < 3_000_000 ∨ 10_000_000 < f.individualFineFen)) ∧
    ((art120Art17Penalty.expected f).p2InstitutionalPenaltyCompliant = .established ↔
      f.institutionViolatedArt17p2 = .negated ∨
      (f.instRectificationOrdered = .established ∧
       10_000_000 ≤ f.instFineFen ∧ f.instFineFen ≤ 100_000_000 ∧
       f.responsibleWarnedAndQualSanctioned = .established ∧
       3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 30_000_000)) ∧
    ((art120Art17Penalty.expected f).p2InstitutionalPenaltyCompliant = .negated ↔
      f.institutionViolatedArt17p2 = .established ∧
      (f.instRectificationOrdered = .negated ∨
       f.instFineFen < 10_000_000 ∨ 100_000_000 < f.instFineFen ∨
       f.responsibleWarnedAndQualSanctioned = .negated ∨
       f.responsibleFineFen < 3_000_000 ∨ 30_000_000 < f.responsibleFineFen)) := by
  simp only [art120Art17Penalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 121 条违反第 18 条双档罚款（100 万元分界）与情节严重撤销资格核验事实。 -/
@[legal_model] structure Art121Facts where
  violatedArt18 : FactStatus
  rectificationAndConfiscationOrdered : FactStatus
  illegalGainFen : Nat
  fineFen : Nat
  circumstancesSerious : FactStatus
  qualificationRevoked : FactStatus

@[legal_model] def art121Art18Penalty : LegalModel (Art121Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 121) "1"
      "基金管理人的董事、监事、高级管理人员和其他从业人员，基金托管人的专门基金托管部门的高级管理人员和其他从业人员违反本法第十八条规定的，责令改正，没收违法所得，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足一百万元的，并处十万元以上一百万元以下罚款；情节严重的，撤销基金从业资格。")
    "违反第 18 条须责令改正、没收违法所得并按 100 万元分界适用 1–5 倍或 10 万–100 万元罚款；情节严重须撤销基金从业资格。"
    "违法所得恰等于 100 万元时，1 倍下限为 100 万元，与不足 100 万元档上限 100 万元无缝衔接。"
    (fun f =>
      fsImplies f.violatedArt18
        (FactStatus.all
          [f.rectificationAndConfiscationOrdered,
           dualTierFineValid 100_000_000 1 5 10_000_000 100_000_000 f.illegalGainFen f.fineFen,
           fsImplies f.circumstancesSerious f.qualificationRevoked]))
    (externalFacts := ["违反第 18 条事实、违法所得与罚款金额（分）、责令改正没收、情节严重认定及资格撤销决定。"])

theorem art121_penalty_iff (f : Art121Facts) :
    (art121Art18Penalty.expected f = .established ↔
      f.violatedArt18 = .negated ∨
      (f.rectificationAndConfiscationOrdered = .established ∧
       ((100_000_000 ≤ f.illegalGainFen ∧ 1 * f.illegalGainFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.illegalGainFen) ∨
        (f.illegalGainFen < 100_000_000 ∧ 10_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 100_000_000)) ∧
       (f.circumstancesSerious = .negated ∨ f.qualificationRevoked = .established))) ∧
    (art121Art18Penalty.expected f = .negated ↔
      f.violatedArt18 = .established ∧
      (f.rectificationAndConfiscationOrdered = .negated ∨
       ((100_000_000 ≤ f.illegalGainFen ∧ (f.fineFen < 1 * f.illegalGainFen ∨ 5 * f.illegalGainFen < f.fineFen)) ∨
        (f.illegalGainFen < 100_000_000 ∧ (f.fineFen < 10_000_000 ∨ 100_000_000 < f.fineFen))) ∨
       (f.circumstancesSerious = .established ∧ f.qualificationRevoked = .negated))) := by
  simp only [art121Art18Penalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (dualTierFineValid_iff _ _ _ _ _ _ _).1, (dualTierFineValid_iff _ _ _ _ _ _ _).2]
  grind

/-- 第 122 条未分别管理或分账保管双轨处罚核验事实。 -/
@[legal_model] structure Art122Facts where
  failedSeparateManagementOrAccounting : FactStatus
  rectificationOrdered : FactStatus
  instFineFen : Nat
  responsibleWarnedAndQualSanctioned : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art122SegregationPenalty : LegalModel (Art122Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 122) "1"
      "基金管理人、基金托管人违反本法规定，未对基金财产实行分别管理或者分账保管，责令改正，处五万元以上五十万元以下罚款；对直接负责的主管人员和其他直接责任人员给予警告，暂停或者撤销基金从业资格，并处三万元以上三十万元以下罚款。")
    "管理人或托管人未实行分别管理或分账保管的，责令改正并处机构 5 万–50 万元罚款，并对直接责任人员警告、暂停或撤销基金从业资格且并处 3 万–30 万元罚款。"
    "全部金额采用人民币分精确比较。"
    (fun f =>
      fsImplies f.failedSeparateManagementOrAccounting
        (FactStatus.all
          [f.rectificationOrdered, inFineRange 5_000_000 50_000_000 f.instFineFen,
           f.responsibleWarnedAndQualSanctioned,
           inFineRange 3_000_000 30_000_000 f.responsibleFineFen]))
    (externalFacts := ["未分别管理或分账保管事实、责令改正、机构及责任人员罚款金额（分）与资格处分。"])

theorem art122_penalty_iff (f : Art122Facts) :
    (art122SegregationPenalty.expected f = .established ↔
      f.failedSeparateManagementOrAccounting = .negated ∨
      (f.rectificationOrdered = .established ∧
       5_000_000 ≤ f.instFineFen ∧ f.instFineFen ≤ 50_000_000 ∧
       f.responsibleWarnedAndQualSanctioned = .established ∧
       3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 30_000_000)) ∧
    (art122SegregationPenalty.expected f = .negated ↔
      f.failedSeparateManagementOrAccounting = .established ∧
      (f.rectificationOrdered = .negated ∨
       f.instFineFen < 5_000_000 ∨ 50_000_000 < f.instFineFen ∨
       f.responsibleWarnedAndQualSanctioned = .negated ∨
       f.responsibleFineFen < 3_000_000 ∨ 30_000_000 < f.responsibleFineFen)) := by
  simp only [art122SegregationPenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 123 条第 20 条禁令双档处罚（100 万元分界）、机构追加追责与侵占挪用收益归入基金财产事实。 -/
@[legal_model] structure Art123Facts where
  committedArt20Act : FactStatus
  rectificationAndConfiscationOrdered : FactStatus
  illegalGainFen : Nat
  fineFen : Nat
  actorIsInstitution : FactStatus
  responsibleWarnedAndQualSanctioned : FactStatus
  responsibleFineFen : Nat
  isEmbezzlementOrMisappropriationGain : FactStatus
  otherLawOrRegulationOverridesReturn : FactStatus
  gainReturnedToFundProperty : FactStatus

/-- 第 123 条输出：第 1 款行政处罚合规、第 2 款侵占挪用收益归入基金财产合规。 -/
@[legal_model] structure Art123Outcome where
  p1AdminPenaltyCompliant : FactStatus
  p2DisgorgementToFundCompliant : FactStatus

@[legal_model] def art123Art20PenaltyAndDisgorgement : LegalModel (Art123Facts → Art123Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 123) "1"
      "基金管理人、基金托管人及其董事、监事、高级管理人员和其他从业人员有本法第二十条所列行为之一的，责令改正，没收违法所得，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足一百万元的，并处十万元以上一百万元以下罚款；基金管理人、基金托管人有上述行为的，还应当对其直接负责的主管人员和其他直接责任人员给予警告，暂停或者撤销基金从业资格，并处三万元以上三十万元以下罚款。")
    "触犯第 20 条禁令须责令改正、没收违法所得并按 100 万元分界处 1–5 倍或 10 万–100 万元罚款；系管理人/托管人机构实施的还须追加追责直接责任人员（警告/暂停或撤销资格 + 3 万–30 万元）；侵占挪用所得原则归入基金财产（法律、行政法规另有规定除外）。"
    "精确区分个人单轨与机构双轨追责，以及第 2 款“但书”法定例外。"
    (fun f =>
      let instExtra :=
        fsImplies f.actorIsInstitution
          (f.responsibleWarnedAndQualSanctioned.and
            (inFineRange 3_000_000 30_000_000 f.responsibleFineFen))
      { p1AdminPenaltyCompliant :=
          fsImplies f.committedArt20Act
            (FactStatus.all
              [f.rectificationAndConfiscationOrdered,
               dualTierFineValid 100_000_000 1 5 10_000_000 100_000_000 f.illegalGainFen f.fineFen,
               instExtra])
        p2DisgorgementToFundCompliant :=
          fsImplies f.isEmbezzlementOrMisappropriationGain
            (f.gainReturnedToFundProperty.or f.otherLawOrRegulationOverridesReturn) })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 123) "2"
          "基金管理人、基金托管人及其董事、监事、高级管理人员和其他从业人员侵占、挪用基金财产而取得的财产和收益，归入基金财产。但是，法律、行政法规另有规定的，依照其规定。",
        .relatedProvision, "第 123 条第 2 款确立侵占挪用基金财产所得归入基金财产规则及法定例外。"⟩])
    (externalFacts := ["触犯第 20 条事实、行为主体是否为机构、违法所得与罚款金额（分）、归入基金财产及法定例外。"])

theorem art123_penalty_and_disgorgement_iff (f : Art123Facts) :
    ((art123Art20PenaltyAndDisgorgement.expected f).p1AdminPenaltyCompliant = .established ↔
      f.committedArt20Act = .negated ∨
      (f.rectificationAndConfiscationOrdered = .established ∧
       ((100_000_000 ≤ f.illegalGainFen ∧ 1 * f.illegalGainFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.illegalGainFen) ∨
        (f.illegalGainFen < 100_000_000 ∧ 10_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 100_000_000)) ∧
       (f.actorIsInstitution = .negated ∨
        (f.responsibleWarnedAndQualSanctioned = .established ∧
         3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 30_000_000)))) ∧
    ((art123Art20PenaltyAndDisgorgement.expected f).p1AdminPenaltyCompliant = .negated ↔
      f.committedArt20Act = .established ∧
      (f.rectificationAndConfiscationOrdered = .negated ∨
       ((100_000_000 ≤ f.illegalGainFen ∧ (f.fineFen < 1 * f.illegalGainFen ∨ 5 * f.illegalGainFen < f.fineFen)) ∨
        (f.illegalGainFen < 100_000_000 ∧ (f.fineFen < 10_000_000 ∨ 100_000_000 < f.fineFen))) ∨
       (f.actorIsInstitution = .established ∧
        (f.responsibleWarnedAndQualSanctioned = .negated ∨
         f.responsibleFineFen < 3_000_000 ∨ 30_000_000 < f.responsibleFineFen)))) ∧
    ((art123Art20PenaltyAndDisgorgement.expected f).p2DisgorgementToFundCompliant = .established ↔
      f.isEmbezzlementOrMisappropriationGain = .negated ∨
      f.gainReturnedToFundProperty = .established ∨
      f.otherLawOrRegulationOverridesReturn = .established) ∧
    ((art123Art20PenaltyAndDisgorgement.expected f).p2DisgorgementToFundCompliant = .negated ↔
      f.isEmbezzlementOrMisappropriationGain = .established ∧
      f.gainReturnedToFundProperty = .negated ∧
      f.otherLawOrRegulationOverridesReturn = .negated) := by
  simp only [art123Art20PenaltyAndDisgorgement, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg, fs_or_est, fs_or_neg,
    (dualTierFineValid_iff _ _ _ _ _ _ _).1, (dualTierFineValid_iff _ _ _ _ _ _ _).2,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 124 条股东/实际控制人违反第 23 条双档与责任人员处罚事实（含基金或证券从业资格处分）。 -/
@[legal_model] structure Art124Facts where
  violatedArt23 : FactStatus
  rectificationAndConfiscationOrdered : FactStatus
  illegalGainFen : Nat
  fineFen : Nat
  responsibleWarnedAndFundOrSecQualSanctioned : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art124ShareholderViolationPenalty : LegalModel (Art124Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 124) "1"
      "基金管理人的股东、实际控制人违反本法第二十三条规定的，责令改正，没收违法所得，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足一百万元的，并处十万元以上一百万元以下罚款；对直接负责的主管人员和其他直接责任人员给予警告，暂停或者撤销基金或证券从业资格，并处三万元以上三十万元以下罚款。")
    "股东或实际控制人违反第 23 条的，责令改正、没收违法所得并按 100 万元分界处 1–5 倍或 10 万–100 万元罚款；对责任人员给予警告、暂停或撤销基金或证券从业资格并处 3 万–30 万元罚款。"
    "注意本条资格处分范围涵盖“基金或证券从业资格”。"
    (fun f =>
      fsImplies f.violatedArt23
        (FactStatus.all
          [f.rectificationAndConfiscationOrdered,
           dualTierFineValid 100_000_000 1 5 10_000_000 100_000_000 f.illegalGainFen f.fineFen,
           f.responsibleWarnedAndFundOrSecQualSanctioned,
           inFineRange 3_000_000 30_000_000 f.responsibleFineFen]))
    (externalFacts := ["违反第 23 条事实、违法所得与罚款金额（分）及责任人员警告、资格处分与罚款。"])

theorem art124_penalty_iff (f : Art124Facts) :
    (art124ShareholderViolationPenalty.expected f = .established ↔
      f.violatedArt23 = .negated ∨
      (f.rectificationAndConfiscationOrdered = .established ∧
       ((100_000_000 ≤ f.illegalGainFen ∧ 1 * f.illegalGainFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.illegalGainFen) ∨
        (f.illegalGainFen < 100_000_000 ∧ 10_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 100_000_000)) ∧
       f.responsibleWarnedAndFundOrSecQualSanctioned = .established ∧
       3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 30_000_000)) ∧
    (art124ShareholderViolationPenalty.expected f = .negated ↔
      f.violatedArt23 = .established ∧
      (f.rectificationAndConfiscationOrdered = .negated ∨
       ((100_000_000 ≤ f.illegalGainFen ∧ (f.fineFen < 1 * f.illegalGainFen ∨ 5 * f.illegalGainFen < f.fineFen)) ∨
        (f.illegalGainFen < 100_000_000 ∧ (f.fineFen < 10_000_000 ∨ 100_000_000 < f.fineFen))) ∨
       f.responsibleWarnedAndFundOrSecQualSanctioned = .negated ∨
       f.responsibleFineFen < 3_000_000 ∨ 30_000_000 < f.responsibleFineFen)) := by
  simp only [art124ShareholderViolationPenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (dualTierFineValid_iff _ _ _ _ _ _ _).1, (dualTierFineValid_iff _ _ _ _ _ _ _).2,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 125 条未经核准擅自从事基金托管业务双档处罚核验事实。 -/
@[legal_model] structure Art125Facts where
  unauthorizedCustodyBusiness : FactStatus
  stopAndConfiscationOrdered : FactStatus
  illegalGainFen : Nat
  fineFen : Nat
  responsibleWarned : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art125UnauthorizedCustodyPenalty : LegalModel (Art125Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 125) "1"
      "未经核准，擅自从事基金托管业务的，责令停止，没收违法所得，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足一百万元的，并处十万元以上一百万元以下罚款；对直接负责的主管人员和其他直接责任人员给予警告，并处三万元以上三十万元以下罚款。")
    "未经核准擅自从事基金托管业务的，责令停止、没收违法所得并按 100 万元分界处 1–5 倍或 10 万–100 万元罚款；对直接责任人员警告并处 3 万–30 万元罚款。"
    "全部金额采用人民币分精确比较。"
    (fun f =>
      fsImplies f.unauthorizedCustodyBusiness
        (FactStatus.all
          [f.stopAndConfiscationOrdered,
           dualTierFineValid 100_000_000 1 5 10_000_000 100_000_000 f.illegalGainFen f.fineFen,
           f.responsibleWarned,
           inFineRange 3_000_000 30_000_000 f.responsibleFineFen]))
    (externalFacts := ["未经核准从事托管业务事实、责令停止没收及机构与责任人员罚款金额（分）。"])

theorem art125_penalty_iff (f : Art125Facts) :
    (art125UnauthorizedCustodyPenalty.expected f = .established ↔
      f.unauthorizedCustodyBusiness = .negated ∨
      (f.stopAndConfiscationOrdered = .established ∧
       ((100_000_000 ≤ f.illegalGainFen ∧ 1 * f.illegalGainFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.illegalGainFen) ∨
        (f.illegalGainFen < 100_000_000 ∧ 10_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 100_000_000)) ∧
       f.responsibleWarned = .established ∧
       3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 30_000_000)) ∧
    (art125UnauthorizedCustodyPenalty.expected f = .negated ↔
      f.unauthorizedCustodyBusiness = .established ∧
      (f.stopAndConfiscationOrdered = .negated ∨
       ((100_000_000 ≤ f.illegalGainFen ∧ (f.fineFen < 1 * f.illegalGainFen ∨ 5 * f.illegalGainFen < f.fineFen)) ∨
        (f.illegalGainFen < 100_000_000 ∧ (f.fineFen < 10_000_000 ∨ 100_000_000 < f.fineFen))) ∨
       f.responsibleWarned = .negated ∨
       f.responsibleFineFen < 3_000_000 ∨ 30_000_000 < f.responsibleFineFen)) := by
  simp only [art125UnauthorizedCustodyPenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (dualTierFineValid_iff _ _ _ _ _ _ _).1, (dualTierFineValid_iff _ _ _ _ _ _ _).2,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 126 条管理人与托管人相互出资或持股处罚（责令改正 + 可选 ≤ 10 万元罚款）。 -/
@[legal_model] structure Art126Facts where
  mutualContributionOrShareholding : FactStatus
  rectificationOrdered : FactStatus
  fineFen : Nat

@[legal_model] def art126MutualHoldingPenalty : LegalModel (Art126Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 126) "1"
      "基金管理人、基金托管人违反本法规定，相互出资或者持有股份的，责令改正，可以处十万元以下罚款。")
    "管理人与托管人违反第 35 条相互出资或持股时，须责令改正，并可裁量处 10 万元以下（含 0 元不罚款至 10_000_000 分）罚款。"
    "通过允许 `fineFen = 0` 忠实反映“可以处十万元以下罚款”的裁量边界。"
    (fun f =>
      fsImplies f.mutualContributionOrShareholding
        (f.rectificationOrdered.and (inFineRange 0 10_000_000 f.fineFen)))
    (externalFacts := ["相互出资或持股事实、责令改正及实际罚款额（分，0 表示不予罚款）。"])

theorem art126_penalty_iff (f : Art126Facts) :
    (art126MutualHoldingPenalty.expected f = .established ↔
      f.mutualContributionOrShareholding = .negated ∨
      (f.rectificationOrdered = .established ∧ f.fineFen ≤ 10_000_000)) ∧
    (art126MutualHoldingPenalty.expected f = .negated ↔
      f.mutualContributionOrShareholding = .established ∧
      (f.rectificationOrdered = .negated ∨ 10_000_000 < f.fineFen)) := by
  simp only [art126MutualHoldingPenalty, LegalModel.literal,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  constructor <;> constructor <;> intro h <;> first | grind | omega

/-! ## 第 127–128、131–137 条 · 擅自公募（1%–5%）、动用募资（50 万分界）、信披、召集、私募与服务机构罚则 -/

/-- 第 127 条擅自公开或变相公开募集基金处罚核验事实（所募资金 1%–5% 精确交叉相乘）。 -/
@[legal_model] structure Art127Facts where
  unauthorizedPublicRaising : FactStatus
  stopRefundWithInterestAndConfiscateOrdered : FactStatus
  raisedFundsFen : Nat
  instFineFen : Nat
  responsibleWarned : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art127UnauthorizedPublicRaisingPenalty : LegalModel (Art127Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 127) "1"
      "违反本法规定，擅自公开或者变相公开募集基金的，责令停止，返还所募资金和加计的银行同期存款利息，没收违法所得，并处所募资金金额百分之一以上百分之五以下罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处五万元以上五十万元以下罚款。")
    "擅自公开或变相公开募集基金须责令停止、返还所募资金及加计银行同期存款利息、没收违法所得，并处所募资金 1%–5% 罚款（精确交叉相乘 `raisedFen ≤ 100 * instFineFen ∧ 20 * instFineFen ≤ raisedFen`），对责任人员警告并处 5 万–50 万元罚款。"
    "采用无除法整数交叉相乘精确检验 1% 与 5% 上下界。"
    (fun f =>
      let pctFineOk :=
        FactStatus.ofBool (decide (f.raisedFundsFen ≤ 100 * f.instFineFen ∧ 20 * f.instFineFen ≤ f.raisedFundsFen))
      fsImplies f.unauthorizedPublicRaising
        (FactStatus.all
          [f.stopRefundWithInterestAndConfiscateOrdered, pctFineOk,
           f.responsibleWarned, inFineRange 5_000_000 50_000_000 f.responsibleFineFen]))
    (externalFacts := ["擅自公募或变相公募事实、所募资金金额（分）、责令停止返本付息没收及机构与责任人员罚款。"])

theorem art127_penalty_iff (f : Art127Facts) :
    (art127UnauthorizedPublicRaisingPenalty.expected f = .established ↔
      f.unauthorizedPublicRaising = .negated ∨
      (f.stopRefundWithInterestAndConfiscateOrdered = .established ∧
       f.raisedFundsFen ≤ 100 * f.instFineFen ∧ 20 * f.instFineFen ≤ f.raisedFundsFen ∧
       f.responsibleWarned = .established ∧
       5_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 50_000_000)) ∧
    (art127UnauthorizedPublicRaisingPenalty.expected f = .negated ↔
      f.unauthorizedPublicRaising = .established ∧
      (f.stopRefundWithInterestAndConfiscateOrdered = .negated ∨
       100 * f.instFineFen < f.raisedFundsFen ∨ f.raisedFundsFen < 20 * f.instFineFen ∨
       f.responsibleWarned = .negated ∨
       f.responsibleFineFen < 5_000_000 ∨ 50_000_000 < f.responsibleFineFen)) := by
  simp only [art127UnauthorizedPublicRaisingPenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg,
    decide_eq_true_eq, decide_eq_false_iff_not,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 128 条违反第 59 条动用募集资金处罚事实（50 万元分界 1–5 倍 vs 5 万–50 万元）。 -/
@[legal_model] structure Art128Facts where
  misusedRaisedFundsArt59 : FactStatus
  refundAndConfiscationOrdered : FactStatus
  illegalGainFen : Nat
  instFineFen : Nat
  responsibleWarned : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art128MisuseRaisedFundsPenalty : LegalModel (Art128Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 128) "1"
      "违反本法第五十九条规定，动用募集的资金的，责令返还，没收违法所得，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足五十万元的，并处五万元以上五十万元以下罚款；对直接负责的主管人员和其他直接责任人员给予警告，并处三万元以上三十万元以下罚款。")
    "违反第 59 条动用募集资金须责令返还、没收违法所得并按 50 万元分界处 1–5 倍或 5 万–50 万元罚款；对直接责任人员警告并处 3 万–30 万元罚款。"
    "违法所得恰为 50 万元时上下两档于 50 万元无缝衔接。"
    (fun f =>
      fsImplies f.misusedRaisedFundsArt59
        (FactStatus.all
          [f.refundAndConfiscationOrdered,
           dualTierFineValid 50_000_000 1 5 5_000_000 50_000_000 f.illegalGainFen f.instFineFen,
           f.responsibleWarned, inFineRange 3_000_000 30_000_000 f.responsibleFineFen]))
    (externalFacts := ["动用募集资金事实、返还没收记录、违法所得及机构/责任人员罚款（分）。"])

theorem art128_penalty_iff (f : Art128Facts) :
    (art128MisuseRaisedFundsPenalty.expected f = .established ↔
      f.misusedRaisedFundsArt59 = .negated ∨
      (f.refundAndConfiscationOrdered = .established ∧
       ((50_000_000 ≤ f.illegalGainFen ∧ 1 * f.illegalGainFen ≤ f.instFineFen ∧ f.instFineFen ≤ 5 * f.illegalGainFen) ∨
        (f.illegalGainFen < 50_000_000 ∧ 5_000_000 ≤ f.instFineFen ∧ f.instFineFen ≤ 50_000_000)) ∧
       f.responsibleWarned = .established ∧
       3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 30_000_000)) ∧
    (art128MisuseRaisedFundsPenalty.expected f = .negated ↔
      f.misusedRaisedFundsArt59 = .established ∧
      (f.refundAndConfiscationOrdered = .negated ∨
       ((50_000_000 ≤ f.illegalGainFen ∧ (f.instFineFen < 1 * f.illegalGainFen ∨ 5 * f.illegalGainFen < f.instFineFen)) ∨
        (f.illegalGainFen < 50_000_000 ∧ (f.instFineFen < 5_000_000 ∨ 50_000_000 < f.instFineFen))) ∨
       f.responsibleWarned = .negated ∨
       f.responsibleFineFen < 3_000_000 ∨ 30_000_000 < f.responsibleFineFen)) := by
  simp only [art128MisuseRaisedFundsPenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (dualTierFineValid_iff _ _ _ _ _ _ _).1, (dualTierFineValid_iff _ _ _ _ _ _ _).2,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 131 条信息披露违法双轨处罚事实（第 129、130 条由在途 PR 覆盖，严格排除）。 -/
@[legal_model] structure Art131Facts where
  disclosureViolationOccurred : FactStatus
  rectificationAndConfiscationOrdered : FactStatus
  instFineFen : Nat
  responsibleWarnedAndQualSanctioned : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art131DisclosureViolationPenalty : LegalModel (Art131Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 131) "1"
      "基金信息披露义务人不依法披露基金信息或者披露的信息有虚假记载、误导性陈述或者重大遗漏的，责令改正，没收违法所得，并处十万元以上一百万元以下罚款；对直接负责的主管人员和其他直接责任人员给予警告，暂停或者撤销基金从业资格，并处三万元以上三十万元以下罚款。")
    "信息披露义务人不依法披露或披露虚假记载、误导性陈述、重大遗漏的，责令改正、没收违法所得并处 10 万–100 万元罚款，对责任人员警告、暂停或撤销基金从业资格并处 3 万–30 万元罚款。"
    "衔接第 74、77 条信息披露实质规范。"
    (fun f =>
      fsImplies f.disclosureViolationOccurred
        (FactStatus.all
          [f.rectificationAndConfiscationOrdered,
           inFineRange 10_000_000 100_000_000 f.instFineFen,
           f.responsibleWarnedAndQualSanctioned,
           inFineRange 3_000_000 30_000_000 f.responsibleFineFen]))
    (externalFacts := ["信息披露违法事实、责令改正没收及机构/责任人员罚款与资格处分。"])

theorem art131_penalty_iff (f : Art131Facts) :
    (art131DisclosureViolationPenalty.expected f = .established ↔
      f.disclosureViolationOccurred = .negated ∨
      (f.rectificationAndConfiscationOrdered = .established ∧
       10_000_000 ≤ f.instFineFen ∧ f.instFineFen ≤ 100_000_000 ∧
       f.responsibleWarnedAndQualSanctioned = .established ∧
       3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 30_000_000)) ∧
    (art131DisclosureViolationPenalty.expected f = .negated ↔
      f.disclosureViolationOccurred = .established ∧
      (f.rectificationAndConfiscationOrdered = .negated ∨
       f.instFineFen < 10_000_000 ∨ 100_000_000 < f.instFineFen ∨
       f.responsibleWarnedAndQualSanctioned = .negated ∨
       f.responsibleFineFen < 3_000_000 ∨ 30_000_000 < f.responsibleFineFen)) := by
  simp only [art131DisclosureViolationPenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 132 条未按规定召集持有人大会处罚事实（责令改正 + 可选 ≤ 5 万元 + 责任人警告/资格处分）。 -/
@[legal_model] structure Art132Facts where
  failedToConveneMeetingPerRules : FactStatus
  rectificationOrdered : FactStatus
  instFineFen : Nat
  responsibleWarnedAndQualSanctioned : FactStatus

@[legal_model] def art132FailureToConvenePenalty : LegalModel (Art132Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 132) "1"
      "基金管理人或者基金托管人不按照规定召集基金份额持有人大会的，责令改正，可以处五万元以下罚款；对直接负责的主管人员和其他直接责任人员给予警告，暂停或者撤销基金从业资格。")
    "管理人或托管人不按规定召集持有人大会的，责令改正并可处 5 万元以下（含 0 元）罚款，同时对直接责任人员给予警告、暂停或撤销基金从业资格。"
    "注意本条对责任人员规定警告及资格处分而未设个人金钱罚款。"
    (fun f =>
      fsImplies f.failedToConveneMeetingPerRules
        (FactStatus.all
          [f.rectificationOrdered, inFineRange 0 5_000_000 f.instFineFen,
           f.responsibleWarnedAndQualSanctioned]))
    (externalFacts := ["未按规定召集持有人大会事实、责令改正、机构裁量罚款额及责任人员处分。"])

theorem art132_penalty_iff (f : Art132Facts) :
    (art132FailureToConvenePenalty.expected f = .established ↔
      f.failedToConveneMeetingPerRules = .negated ∨
      (f.rectificationOrdered = .established ∧ f.instFineFen ≤ 5_000_000 ∧
       f.responsibleWarnedAndQualSanctioned = .established)) ∧
    (art132FailureToConvenePenalty.expected f = .negated ↔
      f.failedToConveneMeetingPerRules = .established ∧
      (f.rectificationOrdered = .negated ∨ 5_000_000 < f.instFineFen ∨
       f.responsibleWarnedAndQualSanctioned = .negated)) := by
  simp only [art132FailureToConvenePenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  constructor <;> constructor <;> intro h <;> first | grind | omega

/-- 第 133 条未经登记擅用“基金/基金管理”名称双档处罚（100 万元分界）。 -/
@[legal_model] structure Art133Facts where
  unregisteredNameUse : FactStatus
  confiscationOrdered : FactStatus
  illegalGainFen : Nat
  instFineFen : Nat
  responsibleWarned : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art133UnregisteredNamePenalty : LegalModel (Art133Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 133) "1"
      "违反本法规定，未经登记，使用“基金”或者“基金管理”字样或者近似名称进行证券投资活动的，没收违法所得，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足一百万元的，并处十万元以上一百万元以下罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处三万元以上三十万元以下罚款。")
    "违反第 90 条未经登记擅用名称从事证券投资活动的，没收违法所得并按 100 万元分界处 1–5 倍或 10 万–100 万元罚款；对责任人员警告并处 3 万–30 万元罚款。"
    "精确核验 100 万元分界双档与责任人员罚款区间。"
    (fun f =>
      fsImplies f.unregisteredNameUse
        (FactStatus.all
          [f.confiscationOrdered,
           dualTierFineValid 100_000_000 1 5 10_000_000 100_000_000 f.illegalGainFen f.instFineFen,
           f.responsibleWarned, inFineRange 3_000_000 30_000_000 f.responsibleFineFen]))
    (externalFacts := ["未经登记擅用名称违法事实、没收违法所得及机构/责任人员罚款（分）。"])

theorem art133_penalty_iff (f : Art133Facts) :
    (art133UnregisteredNamePenalty.expected f = .established ↔
      f.unregisteredNameUse = .negated ∨
      (f.confiscationOrdered = .established ∧
       ((100_000_000 ≤ f.illegalGainFen ∧ 1 * f.illegalGainFen ≤ f.instFineFen ∧ f.instFineFen ≤ 5 * f.illegalGainFen) ∨
        (f.illegalGainFen < 100_000_000 ∧ 10_000_000 ≤ f.instFineFen ∧ f.instFineFen ≤ 100_000_000)) ∧
       f.responsibleWarned = .established ∧
       3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 30_000_000)) ∧
    (art133UnregisteredNamePenalty.expected f = .negated ↔
      f.unregisteredNameUse = .established ∧
      (f.confiscationOrdered = .negated ∨
       ((100_000_000 ≤ f.illegalGainFen ∧ (f.instFineFen < 1 * f.illegalGainFen ∨ 5 * f.illegalGainFen < f.instFineFen)) ∨
        (f.illegalGainFen < 100_000_000 ∧ (f.instFineFen < 10_000_000 ∨ 100_000_000 < f.instFineFen))) ∨
       f.responsibleWarned = .negated ∨
       f.responsibleFineFen < 3_000_000 ∨ 30_000_000 < f.responsibleFineFen)) := by
  simp only [art133UnregisteredNamePenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (dualTierFineValid_iff _ _ _ _ _ _ _).1, (dualTierFineValid_iff _ _ _ _ _ _ _).2,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 134 条私募基金募集完毕未备案处罚核验事实。 -/
@[legal_model] structure Art134Facts where
  privateFundUnfiledAfterRaising : FactStatus
  instFineFen : Nat
  responsibleWarned : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art134PrivateUnfiledPenalty : LegalModel (Art134Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 134) "1"
      "违反本法规定，非公开募集基金募集完毕，基金管理人未备案的，处十万元以上三十万元以下罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处三万元以上十万元以下罚款。")
    "私募募集完毕未向协会备案（第 94 条）的，对机构处 10 万–30 万元罚款，对责任人员警告并处 3 万–10 万元罚款。"
    "精确检验两轨罚款上下界。"
    (fun f =>
      fsImplies f.privateFundUnfiledAfterRaising
        (FactStatus.all
          [inFineRange 10_000_000 30_000_000 f.instFineFen,
           f.responsibleWarned, inFineRange 3_000_000 10_000_000 f.responsibleFineFen]))
    (externalFacts := ["私募募集完毕未备案事实及机构与责任人员罚款金额（分）。"])

theorem art134_penalty_iff (f : Art134Facts) :
    (art134PrivateUnfiledPenalty.expected f = .established ↔
      f.privateFundUnfiledAfterRaising = .negated ∨
      (10_000_000 ≤ f.instFineFen ∧ f.instFineFen ≤ 30_000_000 ∧
       f.responsibleWarned = .established ∧
       3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 10_000_000)) ∧
    (art134PrivateUnfiledPenalty.expected f = .negated ↔
      f.privateFundUnfiledAfterRaising = .established ∧
      (f.instFineFen < 10_000_000 ∨ 30_000_000 < f.instFineFen ∨
       f.responsibleWarned = .negated ∨
       f.responsibleFineFen < 3_000_000 ∨ 10_000_000 < f.responsibleFineFen)) := by
  simp only [art134PrivateUnfiledPenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 135 条向合格投资者之外私募或转让份额双档处罚（100 万元分界）。 -/
@[legal_model] structure Art135Facts where
  raisedOrTransferredToNonQualified : FactStatus
  confiscationOrdered : FactStatus
  illegalGainFen : Nat
  instFineFen : Nat
  responsibleWarned : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art135NonQualifiedPrivatePenalty : LegalModel (Art135Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 135) "1"
      "违反本法规定，向合格投资者之外的单位或者个人非公开募集资金或者转让基金份额的，没收违法所得，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足一百万元的，并处十万元以上一百万元以下罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处三万元以上三十万元以下罚款。")
    "向合格投资者之外非公开募集或转让份额的，没收违法所得并按 100 万元分界处 1–5 倍或 10 万–100 万元罚款；对责任人员警告并处 3 万–30 万元罚款。"
    "同时衔接第 91 条募集限制与第 92 条第 2 款转让限制。"
    (fun f =>
      fsImplies f.raisedOrTransferredToNonQualified
        (FactStatus.all
          [f.confiscationOrdered,
           dualTierFineValid 100_000_000 1 5 10_000_000 100_000_000 f.illegalGainFen f.instFineFen,
           f.responsibleWarned, inFineRange 3_000_000 30_000_000 f.responsibleFineFen]))
    (externalFacts := ["向非合格投资者募集或转让份额事实、没收违法所得及机构/责任人员罚款（分）。"])

theorem art135_penalty_iff (f : Art135Facts) :
    (art135NonQualifiedPrivatePenalty.expected f = .established ↔
      f.raisedOrTransferredToNonQualified = .negated ∨
      (f.confiscationOrdered = .established ∧
       ((100_000_000 ≤ f.illegalGainFen ∧ 1 * f.illegalGainFen ≤ f.instFineFen ∧ f.instFineFen ≤ 5 * f.illegalGainFen) ∨
        (f.illegalGainFen < 100_000_000 ∧ 10_000_000 ≤ f.instFineFen ∧ f.instFineFen ≤ 100_000_000)) ∧
       f.responsibleWarned = .established ∧
       3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 30_000_000)) ∧
    (art135NonQualifiedPrivatePenalty.expected f = .negated ↔
      f.raisedOrTransferredToNonQualified = .established ∧
      (f.confiscationOrdered = .negated ∨
       ((100_000_000 ≤ f.illegalGainFen ∧ (f.instFineFen < 1 * f.illegalGainFen ∨ 5 * f.illegalGainFen < f.instFineFen)) ∨
        (f.illegalGainFen < 100_000_000 ∧ (f.instFineFen < 10_000_000 ∨ 100_000_000 < f.instFineFen))) ∨
       f.responsibleWarned = .negated ∨
       f.responsibleFineFen < 3_000_000 ∨ 30_000_000 < f.responsibleFineFen)) := by
  simp only [art135NonQualifiedPrivatePenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (dualTierFineValid_iff _ _ _ _ _ _ _).1, (dualTierFineValid_iff _ _ _ _ _ _ _).2,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 136 条擅自从事公募基金服务业务双档处罚（30 万元分界 1–5 倍 vs 10 万–30 万元）。 -/
@[legal_model] structure Art136Facts where
  unauthorizedPublicFundService : FactStatus
  rectificationAndConfiscationOrdered : FactStatus
  illegalGainFen : Nat
  instFineFen : Nat
  responsibleWarned : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art136UnauthorizedServicePenalty : LegalModel (Art136Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 136) "1"
      "违反本法规定，擅自从事公开募集基金的基金服务业务的，责令改正，没收违法所得，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足三十万元的，并处十万元以上三十万元以下罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处三万元以上十万元以下罚款。")
    "擅自从事公募基金服务业务（第 97 条）须责令改正、没收违法所得并按 30 万元分界处 1–5 倍或 10 万–30 万元罚款；对责任人员警告并处 3 万–10 万元罚款。"
    "违法所得恰为 30 万元时上下两档于 30 万元处无缝衔接。"
    (fun f =>
      fsImplies f.unauthorizedPublicFundService
        (FactStatus.all
          [f.rectificationAndConfiscationOrdered,
           dualTierFineValid 30_000_000 1 5 10_000_000 30_000_000 f.illegalGainFen f.instFineFen,
           f.responsibleWarned, inFineRange 3_000_000 10_000_000 f.responsibleFineFen]))
    (externalFacts := ["擅自从事公募服务业务事实、责令改正没收、违法所得及机构/责任人员罚款（分）。"])

theorem art136_penalty_iff (f : Art136Facts) :
    (art136UnauthorizedServicePenalty.expected f = .established ↔
      f.unauthorizedPublicFundService = .negated ∨
      (f.rectificationAndConfiscationOrdered = .established ∧
       ((30_000_000 ≤ f.illegalGainFen ∧ 1 * f.illegalGainFen ≤ f.instFineFen ∧ f.instFineFen ≤ 5 * f.illegalGainFen) ∨
        (f.illegalGainFen < 30_000_000 ∧ 10_000_000 ≤ f.instFineFen ∧ f.instFineFen ≤ 30_000_000)) ∧
       f.responsibleWarned = .established ∧
       3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 10_000_000)) ∧
    (art136UnauthorizedServicePenalty.expected f = .negated ↔
      f.unauthorizedPublicFundService = .established ∧
      (f.rectificationAndConfiscationOrdered = .negated ∨
       ((30_000_000 ≤ f.illegalGainFen ∧ (f.instFineFen < 1 * f.illegalGainFen ∨ 5 * f.illegalGainFen < f.instFineFen)) ∨
        (f.illegalGainFen < 30_000_000 ∧ (f.instFineFen < 10_000_000 ∨ 30_000_000 < f.instFineFen))) ∨
       f.responsibleWarned = .negated ∨
       f.responsibleFineFen < 3_000_000 ∨ 10_000_000 < f.responsibleFineFen)) := by
  simp only [art136UnauthorizedServicePenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (dualTierFineValid_iff _ _ _ _ _ _ _).1, (dualTierFineValid_iff _ _ _ _ _ _ _).2,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

/-- 第 137 条销售机构未充分揭示风险并误导购买不适当产品处罚事实（情节严重停业 + 责任人必撤资格）。 -/
@[legal_model] structure Art137Facts where
  failedRiskDisclosureAndMisledPurchase : FactStatus
  instFineFen : Nat
  circumstancesSerious : FactStatus
  orderedToStopServiceBusiness : FactStatus
  responsibleWarnedAndQualRevoked : FactStatus
  responsibleFineFen : Nat

@[legal_model] def art137SalesMisleadingPenalty : LegalModel (Art137Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 137) "1"
      "基金销售机构未向投资人充分揭示投资风险并误导其购买与其风险承担能力不相当的基金产品的，处十万元以上三十万元以下罚款；情节严重的，责令其停止基金服务业务。对直接负责的主管人员和其他直接责任人员给予警告，撤销基金从业资格，并处三万元以上十万元以下罚款。")
    "销售机构未充分揭示风险并误导购买不适当产品的，处 10 万–30 万元罚款（情节严重须责令停止基金服务业务），并对直接责任人员给予警告、直接撤销基金从业资格（无暂停档）且并处 3 万–10 万元罚款。"
    "衔接第 98 条适当性义务。"
    (fun f =>
      fsImplies f.failedRiskDisclosureAndMisledPurchase
        (FactStatus.all
          [inFineRange 10_000_000 30_000_000 f.instFineFen,
           fsImplies f.circumstancesSerious f.orderedToStopServiceBusiness,
           f.responsibleWarnedAndQualRevoked,
           inFineRange 3_000_000 10_000_000 f.responsibleFineFen]))
    (externalFacts := ["未充分揭示风险并误导销售事实、情节严重认定、停业决定及机构/责任人员罚款与撤证决定。"])

theorem art137_penalty_iff (f : Art137Facts) :
    (art137SalesMisleadingPenalty.expected f = .established ↔
      f.failedRiskDisclosureAndMisledPurchase = .negated ∨
      (10_000_000 ≤ f.instFineFen ∧ f.instFineFen ≤ 30_000_000 ∧
       (f.circumstancesSerious = .negated ∨ f.orderedToStopServiceBusiness = .established) ∧
       f.responsibleWarnedAndQualRevoked = .established ∧
       3_000_000 ≤ f.responsibleFineFen ∧ f.responsibleFineFen ≤ 10_000_000)) ∧
    (art137SalesMisleadingPenalty.expected f = .negated ↔
      f.failedRiskDisclosureAndMisledPurchase = .established ∧
      (f.instFineFen < 10_000_000 ∨ 30_000_000 < f.instFineFen ∨
       (f.circumstancesSerious = .established ∧ f.orderedToStopServiceBusiness = .negated) ∨
       f.responsibleWarnedAndQualRevoked = .negated ∨
       f.responsibleFineFen < 3_000_000 ∨ 10_000_000 < f.responsibleFineFen)) := by
  simp only [art137SalesMisleadingPenalty, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg,
    (inFineRange_iff _ _ _).1, (inFineRange_iff _ _ _).2]
  grind

end CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.LegalLiabilityCore
