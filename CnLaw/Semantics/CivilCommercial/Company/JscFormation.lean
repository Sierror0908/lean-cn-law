import CnLaw.Semantics.CivilCommercial.Company.Part1Common

/-!
# 《中华人民共和国公司法》第五章第一节股份有限公司的设立（第 91–110 条）

正式法名：《中华人民共和国公司法》（2023 年 12 月 29 日第二次修订，2024 年 7 月 1 日施行，
法律编号 `cn_03_007`，版别键 `2023-12-29`）。

## 模块范围与阅读导航
本模块完整建模第五章第一节全部 **20 条**（第 91–110 条）：
- 第 91–95 条：发起设立与募集设立、1–200 名发起人且过半数境内住所（2023 年下限由 2 人放宽至 1 人）、强制发起人协议（对比有限公司第 43 条任意性）、共同制订章程与十三项必备条款；
- 第 96–101 条：已发行股本注册资本与先缴足后募集禁令、募集设立发起人 35% 认购底线（`20 * p ≥ 7 * total`）、成立前全额实缴、发起人出资不足连带责任、公开募集招股书/认股书与法定验资；
- 第 102–107 条：股东名册、成立大会（30 日召开、15 日前通知、过半数表决权出席）、六项职权与出席过半数通过、募足失败/逾 30 日未开会退还股款加银行利息与不得抽回股本例外、会后 30 日申请登记及第 44/49/51/52/53 条准用；
- 第 108–110 条：有限公司变更为股份公司折合实收股本不高于净资产、公司文件置备与股份公司股东知情权（会计账簿凭证须连续 180 日以上且持股 ≥3%，章程仅可降低持股比例门槛；含全资子公司穿透与上市公司证券法衔接）。
-/

namespace CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.JscFormation
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance

/-- 第 91 条：股份有限公司可采取发起设立（发起人认购全部设立时应发行股份）或募集设立（发起人认购一部分，其余向特定对象或社会公开募集）。 -/
@[legal_model] structure Art91Facts where
  initialIssuedShares : Nat
  promoterSubscribedShares : Nat
  offeredRemainderToSpecificOrPublic : FactStatus

@[legal_model] structure Art91Outcome where
  isPromoterIncorporation : FactStatus
  isOfferingIncorporation : FactStatus

@[legal_model] def art91JscIncorporationModes : LegalModel (Art91Facts → Art91Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 91) "1" "设立股份有限公司，可以采取发起设立或者募集设立的方式。")
    "发起设立要求发起人认购全部设立时应发行股份；募集设立要求发起人认购一部分（`0 < promoter < total`）且其余股份向特定对象或社会公开募集。"
    "2023 年修订将定向募集明确写入“向特定对象募集”。"
    (fun f =>
      let allSub := FactStatus.ofBool (decide (0 < f.initialIssuedShares ∧
        f.promoterSubscribedShares = f.initialIssuedShares))
      let partSub := FactStatus.ofBool (decide (0 < f.promoterSubscribedShares ∧
        f.promoterSubscribedShares < f.initialIssuedShares))
      { isPromoterIncorporation := allSub
        isOfferingIncorporation := partSub.and f.offeredRemainderToSpecificOrPublic })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 91) "2" "发起设立，是指由发起人认购设立公司时应发行的全部股份而设立公司。",
        .relatedProvision, "第 91 条第 2 款界定发起设立。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 91) "3"
        "募集设立，是指由发起人认购设立公司时应发行股份的一部分，其余股份向特定对象募集或者向社会公开募集而设立公司。",
        .relatedProvision, "第 91 条第 3 款界定募集设立。"⟩])
    (externalFacts := ["发起人认购股数、总发行股数及募集对象类别须查验章程与募集方案。"])

theorem art91_incorporation_modes_iff (f : Art91Facts) :
    ((art91JscIncorporationModes.expected f).isPromoterIncorporation = .established ↔
      0 < f.initialIssuedShares ∧ f.promoterSubscribedShares = f.initialIssuedShares) ∧
    ((art91JscIncorporationModes.expected f).isPromoterIncorporation = .negated ↔
      ¬ (0 < f.initialIssuedShares ∧ f.promoterSubscribedShares = f.initialIssuedShares)) ∧
    ((art91JscIncorporationModes.expected f).isOfferingIncorporation = .established ↔
      0 < f.promoterSubscribedShares ∧ f.promoterSubscribedShares < f.initialIssuedShares ∧
      f.offeredRemainderToSpecificOrPublic = .established) ∧
    ((art91JscIncorporationModes.expected f).isOfferingIncorporation = .negated ↔
      ¬ (0 < f.promoterSubscribedShares ∧ f.promoterSubscribedShares < f.initialIssuedShares) ∨
      f.offeredRemainderToSpecificOrPublic = .negated) := by
  simp [art91JscIncorporationModes, LegalModel.literal, fs_and_est, fs_and_neg,
    fs_ofBool_est, fs_ofBool_neg, and_assoc]

/-- 第 92 条：设立股份有限公司须有 1 人以上 200 人以下发起人，且半数以上发起人在中国境内有住所（`2 * domestic ≥ total`）。 -/
@[legal_model] structure Art92Facts where
  promoterCount : Nat
  prcDomiciledPromoters : Nat

@[legal_model] def art92PromoterCountAndDomicile : LegalModel (Art92Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 92) "1"
      "设立股份有限公司，应当有一人以上二百人以下为发起人，其中应当有半数以上的发起人在中华人民共和国境内有住所。")
    "股份有限公司发起人须为 1–200 人（含两端点），且须有半数以上（按“以上”含本数即 `f.promoterCount ≤ 2 * f.prcDomiciledPromoters`）发起人在中华人民共和国境内有住所。"
    "2023 年修订将发起人下限从 2 人降至 1 人，允许设立一人股份有限公司；采用“半数以上”含本数口径（`2 * domestic ≥ total`，区分于“过半数”严格大于一半）。"
    (fun f => FactStatus.ofBool (decide (1 ≤ f.promoterCount ∧ f.promoterCount ≤ 200 ∧
      f.prcDomiciledPromoters ≤ f.promoterCount ∧
      f.promoterCount ≤ 2 * f.prcDomiciledPromoters)))
    (externalFacts := ["发起人总人数及各发起人法定住所所在地须由设立文件核实。"])

theorem art92_promoter_count_iff (f : Art92Facts) :
    (art92PromoterCountAndDomicile.expected f = .established ↔
      1 ≤ f.promoterCount ∧ f.promoterCount ≤ 200 ∧
      f.prcDomiciledPromoters ≤ f.promoterCount ∧
      f.promoterCount ≤ 2 * f.prcDomiciledPromoters) ∧
    (art92PromoterCountAndDomicile.expected f = .negated ↔
      ¬ (1 ≤ f.promoterCount ∧ f.promoterCount ≤ 200 ∧
          f.prcDomiciledPromoters ≤ f.promoterCount ∧
          f.promoterCount ≤ 2 * f.prcDomiciledPromoters)) := by
  simp [art92PromoterCountAndDomicile, LegalModel.literal, fs_ofBool_est, fs_ofBool_neg]

theorem art92_promoter_boundaries :
    art92PromoterCountAndDomicile.expected ⟨0, 0⟩ = .negated ∧
    art92PromoterCountAndDomicile.expected ⟨1, 1⟩ = .established ∧
    art92PromoterCountAndDomicile.expected ⟨1, 0⟩ = .negated ∧
    art92PromoterCountAndDomicile.expected ⟨200, 100⟩ = .established ∧
    art92PromoterCountAndDomicile.expected ⟨200, 99⟩ = .negated ∧
    art92PromoterCountAndDomicile.expected ⟨201, 201⟩ = .negated := by
  decide

/-- 第 93 条：发起人承担筹办事务，且应当签订发起人协议明确设立期权利义务（强制性，对比有限公司第 43 条“可以”）。 -/
@[legal_model] structure Art93Facts where
  promotersHandlePreparatoryAffairs : FactStatus
  signedPromoterAgreement : FactStatus
  clarifiesRightsAndDuties : FactStatus

@[legal_model] def art93PromoterDutiesAndAgreement : LegalModel (Art93Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 93) "1" "股份有限公司发起人承担公司筹办事务。")
    "股份有限公司发起人承担筹办事务，且必须签订明确各自设立期权利义务的发起人协议（区别于有限责任公司第 43 条的任意性设立协议）。"
    "一人发起设立的股份有限公司不存在多方签约对象，实务中由唯一发起人出具设立文件替代。"
    (fun f => FactStatus.all
      [f.promotersHandlePreparatoryAffairs, f.signedPromoterAgreement, f.clarifiesRightsAndDuties])
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 93) "2"
      "发起人应当签订发起人协议，明确各自在公司设立过程中的权利和义务。",
      .relatedProvision, "第 93 条第 2 款要求发起人应当签订发起人协议。"⟩])
    (externalFacts := ["发起人协议签署及筹办分工须查验设立档案。"])

theorem art93_promoter_agreement_iff (f : Art93Facts) :
    (art93PromoterDutiesAndAgreement.expected f = .established ↔
      f.promotersHandlePreparatoryAffairs = .established ∧
      f.signedPromoterAgreement = .established ∧ f.clarifiesRightsAndDuties = .established) ∧
    (art93PromoterDutiesAndAgreement.expected f = .negated ↔
      f.promotersHandlePreparatoryAffairs = .negated ∨
      f.signedPromoterAgreement = .negated ∨ f.clarifiesRightsAndDuties = .negated) := by
  simp [art93PromoterDutiesAndAgreement, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 94 条：设立股份有限公司应当由发起人共同制订公司章程。 -/
@[legal_model] structure Art94Facts where
  jointlyFormulatedByPromoters : FactStatus

@[legal_model] def art94PromoterJointCharter : LegalModel (Art94Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 94) "1" "设立股份有限公司，应当由发起人共同制订公司章程。")
    "股份有限公司章程由全体发起人共同制订（募集设立的尚须经第 104 条成立大会通过）。"
    "不替代募集设立阶段成立大会的章程审议通过程序。"
    (fun f => f.jointlyFormulatedByPromoters)
    (externalFacts := ["公司章程制订主体及全体发起人签署事实须核实。"])

theorem art94_promoter_charter_iff (f : Art94Facts) :
    (art94PromoterJointCharter.expected f = .established ↔ f.jointlyFormulatedByPromoters = .established) ∧
    (art94PromoterJointCharter.expected f = .negated ↔ f.jointlyFormulatedByPromoters = .negated) := by
  simp [art94PromoterJointCharter, LegalModel.literal]

/-- 第 95 条：股份有限公司章程十三项必备记载事项（含类别股专项披露条件）。 -/
@[legal_model] structure Art95Facts where
  hasCoreCorporateAndShareFields : FactStatus
  issuesClassShares : FactStatus
  statesClassShareCountsAndRights : FactStatus
  hasPromotersGovernanceAndDissolutionFields : FactStatus
  hasNoticeAndOtherMeetingFields : FactStatus

@[legal_model] def art95JscCharterContents : LegalModel (Art95Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 95) "1"
      "股份有限公司章程应当载明下列事项：\n（一）公司名称和住所；\n（二）公司经营范围；\n（三）公司设立方式；\n（四）公司注册资本、已发行的股份数和设立时发行的股份数，面额股的每股金额；\n（五）发行类别股的，每一类别股的股份数及其权利和义务；\n（六）发起人的姓名或者名称、认购的股份数、出资方式；\n（七）董事会的组成、职权和议事规则；\n（八）公司法定代表人的产生、变更办法；\n（九）监事会的组成、职权和议事规则；\n（十）公司利润分配办法；\n（十一）公司的解散事由与清算办法；\n（十二）公司的通知和公告办法；\n（十三）股东会认为需要规定的其他事项。")
    "股份有限公司章程须载明十三项法定事项；凡发行类别股的，必须载明每一类别股的股份数及其权利义务。"
    "未发行类别股的股份有限公司不触发第（五）项记载义务。"
    (fun f => FactStatus.all
      [f.hasCoreCorporateAndShareFields,
       fsImplies f.issuesClassShares f.statesClassShareCountsAndRights,
       f.hasPromotersGovernanceAndDissolutionFields, f.hasNoticeAndOtherMeetingFields])
    (externalFacts := ["章程条款文本与是否发行类别股须核验登记章程。"])

theorem art95_jsc_charter_iff (f : Art95Facts) :
    (art95JscCharterContents.expected f = .established ↔
      f.hasCoreCorporateAndShareFields = .established ∧
      (f.issuesClassShares = .negated ∨ f.statesClassShareCountsAndRights = .established) ∧
      f.hasPromotersGovernanceAndDissolutionFields = .established ∧
      f.hasNoticeAndOtherMeetingFields = .established) ∧
    (art95JscCharterContents.expected f = .negated ↔
      f.hasCoreCorporateAndShareFields = .negated ∨
      (f.issuesClassShares = .established ∧ f.statesClassShareCountsAndRights = .negated) ∨
      f.hasPromotersGovernanceAndDissolutionFields = .negated ∨
      f.hasNoticeAndOtherMeetingFields = .negated) := by
  simp [art95JscCharterContents, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg]

/-- 第 96 条：股份公司注册资本为已发行股本总额；发起人认购股份缴足前不得向他人募集股份；特别最低限额从其规定。 -/
@[legal_model] structure Art96Facts where
  offeringSharesToOthers : FactStatus
  promotersPaidInFull : FactStatus
  specialMinCapitalApplies : FactStatus
  meetsSpecialMinCapital : FactStatus

@[legal_model] def art96JscRegisteredCapitalAndOfferingBar : LegalModel (Art96Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 96) "1"
      "股份有限公司的注册资本为在公司登记机关登记的已发行股份的股本总额。在发起人认购的股份缴足前，不得向他人募集股份。")
    "在发起人认购的股份全额缴足之前，禁止向他人募集股份；法律、行政法规及国务院决定对最低注册资本另有规定的，须符合该最低限额。"
    "2023 年修订将股份有限公司注册资本口径与授权资本制（第 152 条）衔接，改按“已发行股份的股本总额”登记。"
    (fun f =>
      (fsImplies f.offeringSharesToOthers f.promotersPaidInFull).and
        (fsImplies f.specialMinCapitalApplies f.meetsSpecialMinCapital))
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 96) "2"
      "法律、行政法规以及国务院决定对股份有限公司注册资本最低限额另有规定的，从其规定。",
      .relatedProvision, "第 96 条第 2 款保留特别行业注册资本最低限额优先。"⟩])
    (externalFacts := ["发起人实缴股款凭证、募集启动时间及特别行业资本门槛须核实。"])

theorem art96_offering_bar_iff (f : Art96Facts) :
    (art96JscRegisteredCapitalAndOfferingBar.expected f = .established ↔
      (f.offeringSharesToOthers = .negated ∨ f.promotersPaidInFull = .established) ∧
      (f.specialMinCapitalApplies = .negated ∨ f.meetsSpecialMinCapital = .established)) ∧
    (art96JscRegisteredCapitalAndOfferingBar.expected f = .negated ↔
      (f.offeringSharesToOthers = .established ∧ f.promotersPaidInFull = .negated) ∨
      (f.specialMinCapitalApplies = .established ∧ f.meetsSpecialMinCapital = .negated)) := by
  simp [art96JscRegisteredCapitalAndOfferingBar, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg]

/-- 第 97 条：发起设立须认足全部设立时应发行股份；募集设立发起人认购不得少于 35%（`20 * p ≥ 7 * total`），另有规定除外。 -/
@[legal_model] structure Art97Facts where
  isOfferingMode : FactStatus
  initialSharesTotal : Nat
  promoterSubscribedShares : Nat
  statuteSetsAlternativeRatio : FactStatus
  meetsAlternativeRatio : FactStatus

@[legal_model] def art97PromoterSubscriptionFloor : LegalModel (Art97Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 97) "1"
      "以发起设立方式设立股份有限公司的，发起人应当认足公司章程规定的公司设立时应发行的股份。")
    "发起设立须由发起人认足 100% 设立时应发行股份；募集设立的发起人认购股份不得少于设立时应发行股份总数的 35%（精确整数不等式 `7 * total ≤ 20 * promoter`），法律、行政法规另有规定的从其规定。"
    "精确整数乘积彻底避免浮点或整数除法取整误差。"
    (fun f =>
      let fullOk := FactStatus.ofBool (decide (0 < f.initialSharesTotal ∧
        f.promoterSubscribedShares = f.initialSharesTotal))
      let floor35Ok := FactStatus.ofBool (decide (0 < f.initialSharesTotal ∧
        f.promoterSubscribedShares ≤ f.initialSharesTotal ∧
        7 * f.initialSharesTotal ≤ 20 * f.promoterSubscribedShares))
      let offeringOk :=
        (f.statuteSetsAlternativeRatio.and f.meetsAlternativeRatio).or
          (f.statuteSetsAlternativeRatio.not.and floor35Ok)
      (f.isOfferingMode.and offeringOk).or (f.isOfferingMode.not.and fullOk))
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 97) "2"
      "以募集设立方式设立股份有限公司的，发起人认购的股份不得少于公司章程规定的公司设立时应发行股份总数的百分之三十五；但是，法律、行政法规另有规定的，从其规定。",
      .relatedProvision, "第 97 条第 2 款设定募集设立发起人 35% 认购下限。"⟩])
    (externalFacts := ["设立方式、设立时应发行股份总数、发起人认购数及特别法比例规定须核验。"])

theorem art97_promoter_subscription_iff (f : Art97Facts) :
    (art97PromoterSubscriptionFloor.expected f = .established ↔
      (f.isOfferingMode = .established ∧
        ((f.statuteSetsAlternativeRatio = .established ∧ f.meetsAlternativeRatio = .established) ∨
         (f.statuteSetsAlternativeRatio = .negated ∧
           0 < f.initialSharesTotal ∧ f.promoterSubscribedShares ≤ f.initialSharesTotal ∧
           7 * f.initialSharesTotal ≤ 20 * f.promoterSubscribedShares))) ∨
      (f.isOfferingMode = .negated ∧
        0 < f.initialSharesTotal ∧ f.promoterSubscribedShares = f.initialSharesTotal)) ∧
    (art97PromoterSubscriptionFloor.expected f = .negated ↔
      (f.isOfferingMode = .negated ∨
        ((f.statuteSetsAlternativeRatio = .negated ∨ f.meetsAlternativeRatio = .negated) ∧
         (f.statuteSetsAlternativeRatio = .established ∨
           ¬ (0 < f.initialSharesTotal ∧ f.promoterSubscribedShares ≤ f.initialSharesTotal ∧
               7 * f.initialSharesTotal ≤ 20 * f.promoterSubscribedShares)))) ∧
      (f.isOfferingMode = .established ∨
        ¬ (0 < f.initialSharesTotal ∧ f.promoterSubscribedShares = f.initialSharesTotal))) := by
  simp [art97PromoterSubscriptionFloor, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_not_est, fs_not_neg,
    fs_ofBool_est, fs_ofBool_neg]

theorem art97_35pct_exact_boundaries :
    art97PromoterSubscriptionFloor.expected ⟨.established, 100, 35, .negated, .undetermined⟩ = .established ∧
    art97PromoterSubscriptionFloor.expected ⟨.established, 100, 34, .negated, .undetermined⟩ = .negated ∧
    art97PromoterSubscriptionFloor.expected ⟨.negated, 100, 99, .negated, .undetermined⟩ = .negated ∧
    art97PromoterSubscriptionFloor.expected ⟨.negated, 100, 100, .negated, .undetermined⟩ = .established := by
  decide

/-- 第 98 条：发起人须在公司成立前按认购股份全额实缴股款，并适用第 48 条与第 49 条第 2 款出资形式及过户规则。 -/
@[legal_model] structure Art98Facts where
  paidFullBeforeEstablishment : FactStatus
  compliesWithArt48AndArt49p2 : FactStatus

@[legal_model] def art98PromoterPreEstablishmentFullPayment : LegalModel (Art98Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 98) "1" "发起人应当在公司成立前按照其认购的股份全额缴纳股款。")
    "2023 年修订确立股份有限公司设立实缴制：发起人必须在公司成立前全额缴纳认购股款，且出资形式与手续准用第 48 条和第 49 条第 2 款。"
    "区别于有限责任公司第 47 条“成立后五年内认缴缴足”。"
    (fun f => f.paidFullBeforeEstablishment.and f.compliesWithArt48AndArt49p2)
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 98) "2"
      "发起人的出资，适用本法第四十八条、第四十九条第二款关于有限责任公司股东出资的规定。",
      .relatedProvision, "第 98 条第 2 款准用第 48 条与第 49 条第 2 款。"⟩])
    (externalFacts := ["成立前实缴凭证及非货币财产评估过户手续须核验。"])

theorem art98_pre_establishment_payment_iff (f : Art98Facts) :
    (art98PromoterPreEstablishmentFullPayment.expected f = .established ↔
      f.paidFullBeforeEstablishment = .established ∧ f.compliesWithArt48AndArt49p2 = .established) ∧
    (art98PromoterPreEstablishmentFullPayment.expected f = .negated ↔
      f.paidFullBeforeEstablishment = .negated ∨ f.compliesWithArt48AndArt49p2 = .negated) := by
  simp [art98PromoterPreEstablishmentFullPayment, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 99 条：发起人不按认购股份缴款或非货币财产实际价额显著低于所认购股份的，其他发起人在出资不足范围内承担连带责任。 -/
@[legal_model] structure Art99Facts where
  promoterUnpaidSubscribedShares : FactStatus
  nonMonetarySignificantlyUndervalued : FactStatus
  subscribedValueFen : Nat
  actualPaidOrFairValueFen : Nat

@[legal_model] structure Art99Outcome where
  otherPromotersJointlyLiable : FactStatus
  shortfallCapFen : Nat

@[legal_model] def art99PromotersJointShortfallLiability : LegalModel (Art99Facts → Art99Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 99) "1"
      "发起人不按照其认购的股份缴纳股款，或者作为出资的非货币财产的实际价额显著低于所认购的股份的，其他发起人与该发起人在出资不足的范围内承担连带责任。")
    "任一发起人未缴足认购股款或非货币财产实际价额显著低于所认购股份的，其余全体发起人在差额范围内承担连带责任。"
    "与有限责任公司第 50 条设立股东连带责任制度结构对称。"
    (fun f =>
      { otherPromotersJointlyLiable := f.promoterUnpaidSubscribedShares.or f.nonMonetarySignificantlyUndervalued
        shortfallCapFen := f.subscribedValueFen - f.actualPaidOrFairValueFen })
    (externalFacts := ["认购股款实缴数额及非货币财产公允价值差额（整数分）须评估查明。"])

theorem art99_promoters_joint_liability_iff (f : Art99Facts) :
    ((art99PromotersJointShortfallLiability.expected f).otherPromotersJointlyLiable = .established ↔
      f.promoterUnpaidSubscribedShares = .established ∨ f.nonMonetarySignificantlyUndervalued = .established) ∧
    ((art99PromotersJointShortfallLiability.expected f).otherPromotersJointlyLiable = .negated ↔
      f.promoterUnpaidSubscribedShares = .negated ∧ f.nonMonetarySignificantlyUndervalued = .negated) ∧
    (art99PromotersJointShortfallLiability.expected f).shortfallCapFen =
      f.subscribedValueFen - f.actualPaidOrFairValueFen := by
  simp [art99PromotersJointShortfallLiability, LegalModel.literal, fs_or_est, fs_or_neg]

/-- 第 100 条：向社会公开募集股份须公告招股说明书、制作含第 154 条第 2–3 款事项的认股书，认股人签章并足额缴款。 -/
@[legal_model] structure Art100Facts where
  publicOfferingToSociety : FactStatus
  prospectusAnnounced : FactStatus
  subscriptionFormCompliantAndSigned : FactStatus
  subscriberPaidFull : FactStatus

@[legal_model] def art100PublicOfferingProspectusAndSubscription : LegalModel (Art100Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 100) "1"
      "发起人向社会公开募集股份，应当公告招股说明书，并制作认股书。认股书应当载明本法第一百五十四条第二款、第三款所列事项，由认股人填写认购的股份数、金额、住所，并签名或者盖章。认股人应当按照所认购股份足额缴纳股款。")
    "向社会公开募集股份须同时完成公告招股说明书、制作并签署合规认股书以及认股人足额缴纳股款三项法定环节。"
    "定向向特定对象募集不触发面向社会公众公告招股说明书义务。"
    (fun f => fsImplies f.publicOfferingToSociety
      (FactStatus.all [f.prospectusAnnounced, f.subscriptionFormCompliantAndSigned, f.subscriberPaidFull]))
    (externalFacts := ["招股说明书公告、认股书必备条款及股款缴纳凭证须核验。"])

theorem art100_public_offering_iff (f : Art100Facts) :
    (art100PublicOfferingProspectusAndSubscription.expected f = .established ↔
      f.publicOfferingToSociety = .negated ∨
      (f.prospectusAnnounced = .established ∧ f.subscriptionFormCompliantAndSigned = .established ∧
        f.subscriberPaidFull = .established)) ∧
    (art100PublicOfferingProspectusAndSubscription.expected f = .negated ↔
      f.publicOfferingToSociety = .established ∧
      (f.prospectusAnnounced = .negated ∨ f.subscriptionFormCompliantAndSigned = .negated ∨
        f.subscriberPaidFull = .negated)) := by
  simp [art100PublicOfferingProspectusAndSubscription, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg]

/-- 第 101 条：向社会公开募集股份股款缴足后，须经依法设立的验资机构验资并出具证明。 -/
@[legal_model] structure Art101Facts where
  publicOfferingPaidInFull : FactStatus
  verifiedByLawfulInstitutionWithCert : FactStatus

@[legal_model] def art101PublicOfferingCapitalVerification : LegalModel (Art101Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 101) "1" "向社会公开募集股份的股款缴足后，应当经依法设立的验资机构验资并出具证明。")
    "社会公开募集股款缴足后必须经法定验资机构验资并出具验资证明。"
    "仅限向社会公开募集场景，发起设立一般不强制法定验资。"
    (fun f => fsImplies f.publicOfferingPaidInFull f.verifiedByLawfulInstitutionWithCert)
    (externalFacts := ["验资机构资质及验资报告出具事实须核验。"])

theorem art101_capital_verification_iff (f : Art101Facts) :
    (art101PublicOfferingCapitalVerification.expected f = .established ↔
      f.publicOfferingPaidInFull = .negated ∨ f.verifiedByLawfulInstitutionWithCert = .established) ∧
    (art101PublicOfferingCapitalVerification.expected f = .negated ↔
      f.publicOfferingPaidInFull = .established ∧ f.verifiedByLawfulInstitutionWithCert = .negated) := by
  simp [art101PublicOfferingCapitalVerification, LegalModel.literal, fs_implies_est, fs_implies_neg]

/-- 第 102 条：股份有限公司股东名册置备及四项法定记载事项（发行纸面股票时须载明股票编号）。 -/
@[legal_model] structure Art102Facts where
  keptAtCompany : FactStatus
  hasNameDomicileAndShareDetails : FactStatus
  issuesPaperStockCertificates : FactStatus
  recordsCertificateNumbers : FactStatus
  recordsAcquisitionDates : FactStatus

@[legal_model] def art102JscShareholderRegister : LegalModel (Art102Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 102) "1"
      "股份有限公司应当制作股东名册并置备于公司。股东名册应当记载下列事项：\n（一）股东的姓名或者名称及住所；\n（二）各股东所认购的股份种类及股份数；\n（三）发行纸面形式的股票的，股票的编号；\n（四）各股东取得股份的日期。")
    "股份有限公司股东名册须置备于公司并完整记载股东身份、股份种类数量与取得日期；若发行纸面股票，尚须记载股票编号。"
    "2023 年修订取消无记名股票，股东名册统一记载记名股东。"
    (fun f => FactStatus.all
      [f.keptAtCompany, f.hasNameDomicileAndShareDetails,
       fsImplies f.issuesPaperStockCertificates f.recordsCertificateNumbers,
       f.recordsAcquisitionDates])
    (externalFacts := ["股东名册置备地点、记载项目及是否发行纸面股票须查验。"])

theorem art102_jsc_register_iff (f : Art102Facts) :
    (art102JscShareholderRegister.expected f = .established ↔
      f.keptAtCompany = .established ∧ f.hasNameDomicileAndShareDetails = .established ∧
      (f.issuesPaperStockCertificates = .negated ∨ f.recordsCertificateNumbers = .established) ∧
      f.recordsAcquisitionDates = .established) ∧
    (art102JscShareholderRegister.expected f = .negated ↔
      f.keptAtCompany = .negated ∨ f.hasNameDomicileAndShareDetails = .negated ∨
      (f.issuesPaperStockCertificates = .established ∧ f.recordsCertificateNumbers = .negated) ∨
      f.recordsAcquisitionDates = .negated) := by
  simp [art102JscShareholderRegister, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg]

/-- 第 103 条：募集设立成立大会——股款缴足起 30 日内召开、15 日前通知/公告、持有表决权过半数认股人出席；发起设立依章程或发起人协议。 -/
@[legal_model] structure Art103Facts where
  isOfferingIncorporation : FactStatus
  fullPaymentDate : Ymd
  noticeOrAnnouncementDate : Ymd
  meetingDate : Ymd
  totalSubscriberVotes : Nat
  attendingSubscriberVotes : Nat
  promoterModeFollowsCharterOrAgreement : FactStatus

@[legal_model] structure Art103Outcome where
  convenedWithin30Days : Option Bool
  notice15DaysInclusive : Option Bool
  notice15DaysStrict : Option Bool
  offeringQuorumMet : FactStatus
  promoterModeCompliant : FactStatus

@[legal_model] def art103OrganizationalMeeting : LegalModel (Art103Facts → Art103Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 103) "1"
      "募集设立股份有限公司的发起人应当自公司设立时应发行股份的股款缴足之日起三十日内召开公司成立大会。发起人应当在成立大会召开十五日前将会议日期通知各认股人或者予以公告。成立大会应当有持有表决权过半数的认股人出席，方可举行。")
    "募集设立的成立大会须在股款缴足起 30 日内召开、15 日前通知或公告（保留含第 15 日与严格早于两口径）且持有表决权过半数认股人出席（`2 * attending > total`）；发起设立的成立大会程序依章程或发起人协议。"
    "2023 年修订将“创立大会”更名为“成立大会”，并明确发起设立亦召开成立大会（按章程或发起人协议）。"
    (fun f =>
      { convenedWithin30Days := withinCalendarDays f.fullPaymentDate f.meetingDate 30 false
        notice15DaysInclusive := meetsAdvanceNoticeDays f.noticeOrAnnouncementDate f.meetingDate 15 false
        notice15DaysStrict := meetsAdvanceNoticeDays f.noticeOrAnnouncementDate f.meetingDate 15 true
        offeringQuorumMet := f.isOfferingIncorporation.and
          (FactStatus.ofBool (decide (f.attendingSubscriberVotes ≤ f.totalSubscriberVotes ∧
            f.totalSubscriberVotes < 2 * f.attendingSubscriberVotes)))
        promoterModeCompliant := f.isOfferingIncorporation.not.and f.promoterModeFollowsCharterOrAgreement })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 103) "2"
      "以发起设立方式设立股份有限公司成立大会的召开和表决程序由公司章程或者发起人协议规定。",
      .relatedProvision, "第 103 条第 2 款确定发起设立成立大会章程/协议自治。"⟩])
    (externalFacts := ["股款缴足日期、通知公告日、成立大会召开日及出席认股人表决权数须核实。"])

theorem art103_organizational_meeting_iff (f : Art103Facts) :
    (art103OrganizationalMeeting.expected f).convenedWithin30Days =
      withinCalendarDays f.fullPaymentDate f.meetingDate 30 false ∧
    (art103OrganizationalMeeting.expected f).notice15DaysInclusive =
      meetsAdvanceNoticeDays f.noticeOrAnnouncementDate f.meetingDate 15 false ∧
    (art103OrganizationalMeeting.expected f).notice15DaysStrict =
      meetsAdvanceNoticeDays f.noticeOrAnnouncementDate f.meetingDate 15 true ∧
    ((art103OrganizationalMeeting.expected f).offeringQuorumMet = .established ↔
      f.isOfferingIncorporation = .established ∧
      f.attendingSubscriberVotes ≤ f.totalSubscriberVotes ∧
      f.totalSubscriberVotes < 2 * f.attendingSubscriberVotes) ∧
    ((art103OrganizationalMeeting.expected f).offeringQuorumMet = .negated ↔
      f.isOfferingIncorporation = .negated ∨
      ¬ (f.attendingSubscriberVotes ≤ f.totalSubscriberVotes ∧
          f.totalSubscriberVotes < 2 * f.attendingSubscriberVotes)) ∧
    ((art103OrganizationalMeeting.expected f).promoterModeCompliant = .established ↔
      f.isOfferingIncorporation = .negated ∧ f.promoterModeFollowsCharterOrAgreement = .established) ∧
    ((art103OrganizationalMeeting.expected f).promoterModeCompliant = .negated ↔
      f.isOfferingIncorporation = .established ∨ f.promoterModeFollowsCharterOrAgreement = .negated) := by
  simp [art103OrganizationalMeeting, LegalModel.literal, fs_and_est, fs_and_neg,
    fs_not_est, fs_not_neg, fs_ofBool_est, fs_ofBool_neg]

/-- 第 104 条：成立大会六项职权及出席会议认股人所持表决权过半数通过。 -/
@[legal_model] structure Art104Facts where
  matterWithinSixPowers : FactStatus
  attendingSubscriberVotes : Nat
  yesVotes : Nat

@[legal_model] def art104OrganizationalMeetingPowersAndVote : LegalModel (Art104Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 104) "1"
      "公司成立大会行使下列职权：\n（一）审议发起人关于公司筹办情况的报告；\n（二）通过公司章程；\n（三）选举董事、监事；\n（四）对公司的设立费用进行审核；\n（五）对发起人非货币财产出资的作价进行审核；\n（六）发生不可抗力或者经营条件发生重大变化直接影响公司设立的，可以作出不设立公司的决议。")
    "成立大会在六项法定职权内作出决议，须经出席会议的认股人所持表决权过半数（`2 * yes > attending`）通过。"
    "注意分母为出席会议的认股人表决权，且须已满足第 103 条第 1 款过半数出席前提。"
    (fun f => f.matterWithinSixPowers.and
      (FactStatus.ofBool (decide (f.yesVotes ≤ f.attendingSubscriberVotes ∧
        f.attendingSubscriberVotes < 2 * f.yesVotes))))
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 104) "2"
      "成立大会对前款所列事项作出决议，应当经出席会议的认股人所持表决权过半数通过。",
      .relatedProvision, "第 104 条第 2 款设定出席认股人表决权过半数通过门槛。"⟩])
    (externalFacts := ["审议事项归属、出席表决权总数及赞成票数须查验成立大会记录。"])

theorem art104_org_meeting_vote_iff (f : Art104Facts) :
    (art104OrganizationalMeetingPowersAndVote.expected f = .established ↔
      f.matterWithinSixPowers = .established ∧
      f.yesVotes ≤ f.attendingSubscriberVotes ∧ f.attendingSubscriberVotes < 2 * f.yesVotes) ∧
    (art104OrganizationalMeetingPowersAndVote.expected f = .negated ↔
      f.matterWithinSixPowers = .negated ∨
      ¬ (f.yesVotes ≤ f.attendingSubscriberVotes ∧ f.attendingSubscriberVotes < 2 * f.yesVotes)) := by
  simp [art104OrganizationalMeetingPowersAndVote, LegalModel.literal,
    fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg]

/-- 第 105 条：未募足或缴足后 30 日内未召开成立大会时认股人可要求返还股款并加算银行同期存款利息；除此及决议不设立外不得抽回股本。 -/
@[legal_model] structure Art105Facts where
  sharesUndersubscribed : FactStatus
  missed30DayOrgMeetingDeadline : FactStatus
  orgMeetingResolvedNotToEstablish : FactStatus

@[legal_model] structure Art105Outcome where
  subscriberMayDemandRefundWithInterest : FactStatus
  capitalWithdrawalPermitted : FactStatus

@[legal_model] def art105RefundAndWithdrawalBar : LegalModel (Art105Facts → Art105Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 105) "1"
      "公司设立时应发行的股份未募足，或者发行股份的股款缴足后，发起人在三十日内未召开成立大会的，认股人可以按照所缴股款并加算银行同期存款利息，要求发起人返还。")
    "未募足股份或股款缴足后发起人逾 30 日未召开成立大会的，认股人可要求发起人返还股款并加算银行同期存款利息；仅在上述两情形或成立大会决议不设立公司时允许抽回股本，否则绝对禁止抽回。"
    "显式区分第 1 款两项带息退还事由与第 2 款三项允许抽回股本例外。"
    (fun f =>
      let refundGround := f.sharesUndersubscribed.or f.missed30DayOrgMeetingDeadline
      { subscriberMayDemandRefundWithInterest := refundGround
        capitalWithdrawalPermitted := refundGround.or f.orgMeetingResolvedNotToEstablish })
    (supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 105) "2"
      "发起人、认股人缴纳股款或者交付非货币财产出资后，除未按期募足股份、发起人未按期召开成立大会或者成立大会决议不设立公司的情形外，不得抽回其股本。",
      .relatedProvision, "第 105 条第 2 款确立禁止抽回股本及三项法定例外。"⟩])
    (externalFacts := ["募足状态、30 日期限届满情况及成立大会决议内容须核实。"])

theorem art105_refund_and_withdrawal_iff (f : Art105Facts) :
    ((art105RefundAndWithdrawalBar.expected f).subscriberMayDemandRefundWithInterest = .established ↔
      f.sharesUndersubscribed = .established ∨ f.missed30DayOrgMeetingDeadline = .established) ∧
    ((art105RefundAndWithdrawalBar.expected f).subscriberMayDemandRefundWithInterest = .negated ↔
      f.sharesUndersubscribed = .negated ∧ f.missed30DayOrgMeetingDeadline = .negated) ∧
    ((art105RefundAndWithdrawalBar.expected f).capitalWithdrawalPermitted = .established ↔
      f.sharesUndersubscribed = .established ∨ f.missed30DayOrgMeetingDeadline = .established ∨
      f.orgMeetingResolvedNotToEstablish = .established) ∧
    ((art105RefundAndWithdrawalBar.expected f).capitalWithdrawalPermitted = .negated ↔
      f.sharesUndersubscribed = .negated ∧ f.missed30DayOrgMeetingDeadline = .negated ∧
      f.orgMeetingResolvedNotToEstablish = .negated) := by
  simp [art105RefundAndWithdrawalBar, LegalModel.literal, fs_or_est, fs_or_neg, or_assoc, and_assoc]

/-- 第 106 条：董事会应当授权代表于公司成立大会结束后 30 日内向公司登记机关申请设立登记。 -/
@[legal_model] structure Art106Facts where
  boardAuthorizedRepresentative : FactStatus
  orgMeetingEndDate : Ymd
  registrationApplicationDate : Ymd

@[legal_model] def art106PostOrgMeetingRegistration : LegalModel (Art106Facts → Option FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 106) "1"
      "董事会应当授权代表，于公司成立大会结束后三十日内向公司登记机关申请设立登记。")
    "董事会须授权代表并在成立大会结束后 30 日内（精确公历日距 `d ≤ 30`）申请设立登记；日期非法或倒序时失败关闭返回 `none`。"
    "2023 年修订由“董事会申请”细化为“董事会应当授权代表申请”。"
    (fun f =>
      (withinCalendarDays f.orgMeetingEndDate f.registrationApplicationDate 30 false).map fun ok =>
        f.boardAuthorizedRepresentative.and (FactStatus.ofBool ok))
    (externalFacts := ["董事会授权决议、成立大会结束日及设立登记申请提交日须核实。"])

theorem art106_post_meeting_registration_iff (f : Art106Facts) :
    art106PostOrgMeetingRegistration.expected f =
      ((withinCalendarDays f.orgMeetingEndDate f.registrationApplicationDate 30 false).map fun ok =>
        f.boardAuthorizedRepresentative.and (FactStatus.ofBool ok)) := by
  rfl

/-- 第 107 条：本法第 44 条、第 49 条第 3 款、第 51 条、第 52 条、第 53 条的规定，适用于股份有限公司。 -/
@[legal_model] structure Art107Facts where
  art44PreIncorpCompliant : FactStatus
  art49p3DefaultLiabilityApplied : FactStatus
  art51BoardCallCompliant : FactStatus
  art52ForfeitureCompliant : FactStatus
  art53NoCapitalWithdrawalCompliant : FactStatus

@[legal_model] def art107LlcCapitalRulesAppliedToJsc : LegalModel (Art107Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 107) "1"
      "本法第四十四条、第四十九条第三款、第五十一条、第五十二条、第五十三条的规定，适用于股份有限公司。")
    "设立中民事责任、出资违约损害赔偿、董事会核查催缴、失权程序及禁止抽逃出资五项制度全部准用于股份有限公司。"
    "准用规则的具体分支细则分别由第三章第一节对应模块建模。"
    (fun f => FactStatus.all
      [f.art44PreIncorpCompliant, f.art49p3DefaultLiabilityApplied,
       f.art51BoardCallCompliant, f.art52ForfeitureCompliant, f.art53NoCapitalWithdrawalCompliant])
    (externalFacts := ["五项准用制度在具体股份有限公司中的触发事实须分别查明。"])

theorem art107_cross_ref_iff (f : Art107Facts) :
    (art107LlcCapitalRulesAppliedToJsc.expected f = .established ↔
      f.art44PreIncorpCompliant = .established ∧ f.art49p3DefaultLiabilityApplied = .established ∧
      f.art51BoardCallCompliant = .established ∧ f.art52ForfeitureCompliant = .established ∧
      f.art53NoCapitalWithdrawalCompliant = .established) ∧
    (art107LlcCapitalRulesAppliedToJsc.expected f = .negated ↔
      f.art44PreIncorpCompliant = .negated ∨ f.art49p3DefaultLiabilityApplied = .negated ∨
      f.art51BoardCallCompliant = .negated ∨ f.art52ForfeitureCompliant = .negated ∨
      f.art53NoCapitalWithdrawalCompliant = .negated) := by
  simp [art107LlcCapitalRulesAppliedToJsc, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 108 条：有限责任公司变更为股份有限公司时，折合的实收股本总额不得高于公司净资产额；公开发行增资须依法办理。 -/
@[legal_model] structure Art108Facts where
  convertedPaidInShareCapitalFen : Nat
  companyNetAssetsFen : Nat
  publicOfferingForCapitalIncrease : FactStatus
  publicOfferingLawfullyHandled : FactStatus

@[legal_model] def art108LlcToJscNetAssetCap : LegalModel (Art108Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 108) "1"
      "有限责任公司变更为股份有限公司时，折合的实收股本总额不得高于公司净资产额。有限责任公司变更为股份有限公司，为增加注册资本公开发行股份时，应当依法办理。")
    "有限公司股改折合的实收股本总额（整数分）不得高于审计确定的公司净资产额；同步公开发行股份增资的须依法办理证券发行核准/注册手续。"
    "精确整数分额比较杜绝折股超净资产虚增资本。"
    (fun f =>
      (FactStatus.ofBool (decide (f.convertedPaidInShareCapitalFen ≤ f.companyNetAssetsFen))).and
        (fsImplies f.publicOfferingForCapitalIncrease f.publicOfferingLawfullyHandled))
    (externalFacts := ["股改基准日经审计净资产额（分）、折股总额及公开发行批文须核查。"])

theorem art108_net_asset_cap_iff (f : Art108Facts) :
    (art108LlcToJscNetAssetCap.expected f = .established ↔
      f.convertedPaidInShareCapitalFen ≤ f.companyNetAssetsFen ∧
      (f.publicOfferingForCapitalIncrease = .negated ∨ f.publicOfferingLawfullyHandled = .established)) ∧
    (art108LlcToJscNetAssetCap.expected f = .negated ↔
      f.companyNetAssetsFen < f.convertedPaidInShareCapitalFen ∨
      (f.publicOfferingForCapitalIncrease = .established ∧ f.publicOfferingLawfullyHandled = .negated)) := by
  simp [art108LlcToJscNetAssetCap, LegalModel.literal, fs_and_est, fs_and_neg,
    fs_implies_est, fs_implies_neg, fs_ofBool_est, fs_ofBool_neg, Nat.not_le]

/-- 第 109 条：股份有限公司应当将章程、股东名册、三会会议记录、财务会计报告、债券持有人名册置备于本公司。 -/
@[legal_model] structure Art109Facts where
  charterAndRegisterKept : FactStatus
  threeMeetingsMinutesKept : FactStatus
  financialReportsAndBondRegisterKept : FactStatus

@[legal_model] def art109JscDocumentPlacement : LegalModel (Art109Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 109) "1"
      "股份有限公司应当将公司章程、股东名册、股东会会议记录、董事会会议记录、监事会会议记录、财务会计报告、债券持有人名册置备于本公司。")
    "股份有限公司须在本公司置备上述七类完整治理与财务文件（2023 年删除无记名股票存根）。"
    "仅要求置备于本公司，供股东依法查阅复制。"
    (fun f => FactStatus.all
      [f.charterAndRegisterKept, f.threeMeetingsMinutesKept, f.financialReportsAndBondRegisterKept])
    (externalFacts := ["七类法定文件的实际置备状态须现场核查。"])

theorem art109_doc_placement_iff (f : Art109Facts) :
    (art109JscDocumentPlacement.expected f = .established ↔
      f.charterAndRegisterKept = .established ∧ f.threeMeetingsMinutesKept = .established ∧
      f.financialReportsAndBondRegisterKept = .established) ∧
    (art109JscDocumentPlacement.expected f = .negated ↔
      f.charterAndRegisterKept = .negated ∨ f.threeMeetingsMinutesKept = .negated ∨
      f.financialReportsAndBondRegisterKept = .negated) := by
  simp [art109JscDocumentPlacement, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 110 条：股份有限公司股东知情权——一般查阅复制与建议质询；会计账簿凭证须连续 180 日以上且持股 ≥3%（章程仅可降低比例门槛），穿透全资子公司，上市公司并守证券法。 -/
@[legal_model] structure Art110Facts where
  isJscShareholder : FactStatus
  continuousHoldingDays : Nat
  totalShares : Nat
  holderShares : Nat
  charterLowerRatioThresholdMet : FactStatus
  compliesWithArt57p2p3p4 : FactStatus
  targetIsWhollyOwnedSubsidiary : FactStatus
  isListedCompany : FactStatus
  compliesWithSecuritiesLaw : FactStatus

@[legal_model] structure Art110Outcome where
  basicInspectCopyAndInquirePermitted : FactStatus
  accountingBooksEligibleByStatuteOrLowerCharterRatio : FactStatus
  accountingBooksInspectionPermitted : FactStatus
  whollyOwnedSubsidiaryPenetrationPermitted : FactStatus

@[legal_model] def art110JscInspectionRight : LegalModel (Art110Facts → Art110Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 110) "1"
      "股东有权查阅、复制公司章程、股东名册、股东会会议记录、董事会会议决议、监事会会议决议、财务会计报告，对公司的经营提出建议或者质询。")
    "股份有限公司任意股东有权查阅复制基础文件并提出建议质询；查阅会计账簿、会计凭证须同时满足“连续持股 180 日以上”与“单独或合计持股 3% 以上（`100 * held ≥ 3 * total`）或满足公司章程规定的较低持股比例”并适用第 57 条第 2–4 款；全资子公司同步穿透；上市公司须并守证券法。"
    "注意文本精确边界：第 110 条第 2 款授权章程对“持股比例”设较低规定，未明文授权章程缩短“连续一百八十日以上”持股期限；与有限责任公司第 57 条第 2 款零门槛形成显著制度区分。"
    (fun f =>
      let secOk := fsImplies f.isListedCompany f.compliesWithSecuritiesLaw
      let basicOk := FactStatus.all [f.isJscShareholder, secOk]
      let daysOk := FactStatus.ofBool (decide (180 ≤ f.continuousHoldingDays))
      let ratio3Ok := FactStatus.ofBool (decide (0 < f.totalShares ∧
        f.holderShares ≤ f.totalShares ∧ 3 * f.totalShares ≤ 100 * f.holderShares))
      let eligible := daysOk.and (ratio3Ok.or f.charterLowerRatioThresholdMet)
      { basicInspectCopyAndInquirePermitted := basicOk
        accountingBooksEligibleByStatuteOrLowerCharterRatio := eligible
        accountingBooksInspectionPermitted := FactStatus.all
          [basicOk, eligible, f.compliesWithArt57p2p3p4]
        whollyOwnedSubsidiaryPenetrationPermitted := basicOk.and f.targetIsWhollyOwnedSubsidiary })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 110) "2"
        "连续一百八十日以上单独或者合计持有公司百分之三以上股份的股东要求查阅公司的会计账簿、会计凭证的，适用本法第五十七条第二款、第三款、第四款的规定。公司章程对持股比例有较低规定的，从其规定。",
        .relatedProvision, "第 110 条第 2 款确立 180 日+3% 门槛及章程降低比例例外。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 110) "3" "股东要求查阅、复制公司全资子公司相关材料的，适用前两款的规定。",
        .relatedProvision, "第 110 条第 3 款确立股份公司全资子公司穿透查阅复制。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 110) "4"
        "上市公司股东查阅、复制相关材料的，应当遵守《中华人民共和国证券法》等法律、行政法规的规定。",
        .relatedProvision, "第 110 条第 4 款衔接上市公司证券法特别规则。"⟩])
    (externalFacts := ["连续持股天数、持股比例、章程较低比例条款及是否上市公司须核实。"])

theorem art110_jsc_inspection_iff (f : Art110Facts) :
    ((art110JscInspectionRight.expected f).basicInspectCopyAndInquirePermitted = .established ↔
      f.isJscShareholder = .established ∧
      (f.isListedCompany = .negated ∨ f.compliesWithSecuritiesLaw = .established)) ∧
    ((art110JscInspectionRight.expected f).basicInspectCopyAndInquirePermitted = .negated ↔
      f.isJscShareholder = .negated ∨
      (f.isListedCompany = .established ∧ f.compliesWithSecuritiesLaw = .negated)) ∧
    ((art110JscInspectionRight.expected f).accountingBooksEligibleByStatuteOrLowerCharterRatio = .established ↔
      180 ≤ f.continuousHoldingDays ∧
      ((0 < f.totalShares ∧ f.holderShares ≤ f.totalShares ∧ 3 * f.totalShares ≤ 100 * f.holderShares) ∨
        f.charterLowerRatioThresholdMet = .established)) ∧
    ((art110JscInspectionRight.expected f).accountingBooksEligibleByStatuteOrLowerCharterRatio = .negated ↔
      f.continuousHoldingDays < 180 ∨
      (¬ (0 < f.totalShares ∧ f.holderShares ≤ f.totalShares ∧ 3 * f.totalShares ≤ 100 * f.holderShares) ∧
        f.charterLowerRatioThresholdMet = .negated)) ∧
    ((art110JscInspectionRight.expected f).accountingBooksInspectionPermitted = .established ↔
      f.isJscShareholder = .established ∧
      (f.isListedCompany = .negated ∨ f.compliesWithSecuritiesLaw = .established) ∧
      180 ≤ f.continuousHoldingDays ∧
      ((0 < f.totalShares ∧ f.holderShares ≤ f.totalShares ∧ 3 * f.totalShares ≤ 100 * f.holderShares) ∨
        f.charterLowerRatioThresholdMet = .established) ∧
      f.compliesWithArt57p2p3p4 = .established) ∧
    ((art110JscInspectionRight.expected f).accountingBooksInspectionPermitted = .negated ↔
      f.isJscShareholder = .negated ∨
      (f.isListedCompany = .established ∧ f.compliesWithSecuritiesLaw = .negated) ∨
      f.continuousHoldingDays < 180 ∨
      (¬ (0 < f.totalShares ∧ f.holderShares ≤ f.totalShares ∧ 3 * f.totalShares ≤ 100 * f.holderShares) ∧
        f.charterLowerRatioThresholdMet = .negated) ∨
      f.compliesWithArt57p2p3p4 = .negated) ∧
    ((art110JscInspectionRight.expected f).whollyOwnedSubsidiaryPenetrationPermitted = .established ↔
      f.isJscShareholder = .established ∧
      (f.isListedCompany = .negated ∨ f.compliesWithSecuritiesLaw = .established) ∧
      f.targetIsWhollyOwnedSubsidiary = .established) ∧
    ((art110JscInspectionRight.expected f).whollyOwnedSubsidiaryPenetrationPermitted = .negated ↔
      f.isJscShareholder = .negated ∨
      (f.isListedCompany = .established ∧ f.compliesWithSecuritiesLaw = .negated) ∨
      f.targetIsWhollyOwnedSubsidiary = .negated) := by
  simp [art110JscInspectionRight, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg, fs_implies_est, fs_implies_neg,
    fs_ofBool_est, fs_ofBool_neg, Nat.not_le, and_assoc, or_assoc]

end CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.JscFormation
