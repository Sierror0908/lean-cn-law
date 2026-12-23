import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.Common
import CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.MedicalInstitutionAndPostMarket

/-!
# 《中华人民共和国药品管理法》第十一章 法律责任（前半部未认领条款：第 114、119、125 至 138 条）

- **正式法名**：《中华人民共和国药品管理法》（全国目录 `cn_04_007`）
- **版本与施行**：2019 年 8 月 26 日修订，2019 年 12 月 1 日施行（版本键 `2019-12-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/药品管理法`）。
- **已建模条款**：第十一章未认领的前半部 16 条（第 114、119、125 至 138 条）。
  第 117、121 条已由主干既有模块覆盖；第 115、116、118、120、122、123、124 条由另案平行专题覆盖，本模块严格隔离不触碰。
- **核心跨条不对称与双候选解释证明**：
  1. `art134_distributor_vs_hospital_suspension_asymmetry`：逾期未报疑似不良反应时，药品经营企业须责令停产停业整顿并罚 5–50 万元，医疗机构仅罚 5–50 万元不责令停业；
  2. `art81_art134_manufacturer_omission_asymmetry` 及双候选解释对 `art81Art134Art126DualCandidates`（含 `DisagreeOn` 与精确分歧域定理 `art81_art134_art126_exact_disagreement_domain`）：
     第 81 条第 1 款明文将“药品生产企业”列为疑似不良反应报告义务主体，而第 134 条三款仅列持有人、药品经营企业与医疗机构，并列保留第 134 条严格文义排他读法与第 126 条 GMP 兜底适用读法；
  3. 全部定额罚款、货值保底倍数罚款（第 129、133、135 条）与个人收入百分比罚款（第 126 条 10%–50%）均采用精确整数“分”与整数交叉相乘，零浮点舍入误差。
-/

namespace CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.EnterpriseLiabilityDisjoint

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.Administrative.DrugAdministrationDisjoint
open CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.MedicalInstitutionAndPostMarket

/-! ## 第 114、119 条：刑事责任总纲与使用单位假劣药处罚 -/

/-- 第 114 条：违反本法构成犯罪依法追究刑事责任要件。 -/
@[legal_model] structure Art114Facts where
  violatesThisLaw : FactStatus
  constitutesCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art114CriminalLiabilityEscalation : LegalModel (Art114Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 114) "1"
      "违反本法规定，构成犯罪的，依法追究刑事责任。")
    "违反本法规定且构成犯罪的，依法追究刑事责任；行刑移送程序衔接第113条。"
    "具体罪名构成要件由刑法生产销售提供假药/劣药罪等规定确定。"
    (fun f => f.violatesThisLaw.and f.constitutesCrime)
    (externalFacts := ["是否违反本法规定", "行为是否构成犯罪"])

theorem art114_criminal_liability_iff (f : Art114Facts) :
    (art114CriminalLiabilityEscalation.expected f = .established ↔
      f.violatesThisLaw = .established ∧ f.constitutesCrime = .established) ∧
    (art114CriminalLiabilityEscalation.expected f = .negated ↔
      f.violatesThisLaw = .negated ∨ f.constitutesCrime = .negated) := by
  simp [art114CriminalLiabilityEscalation, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第 119 条：药品使用单位使用假药/劣药处罚分流与医疗卫生人员执业证书吊销要件。 -/
@[legal_model] structure Art119Facts where
  isDrugUsingUnit : FactStatus
  usedCounterfeitDrug : FactStatus
  usedSubstandardDrug : FactStatus
  circumstancesSerious : FactStatus
  responsibleStaffHoldsMedicalPracticeCert : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art119Outcome where
  applyCounterfeitSalePenaltyTrack : FactStatus
  applyRetailSubstandardPenaltyTrack : FactStatus
  mustRevokeMedicalPracticeCert : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art119DrugUsingUnitCounterfeitSubstandard : LegalModel (Art119Facts → Art119Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 119) "1"
      "药品使用单位使用假药、劣药的，按照销售假药、零售劣药的规定处罚；情节严重的，法定代表人、主要负责人、直接负责的主管人员和其他责任人员有医疗卫生人员执业证书的，还应当吊销执业证书。")
    "药品使用单位使用假药的参照销售假药处罚，使用劣药的参照“零售劣药”（而非批发劣药）处罚；情节严重且责任人员持有医疗卫生人员执业证书的，还必须吊销其执业证书。"
    "销售假药与零售劣药的具体货值保底档次分属第116条（另案专题覆盖）与既有模块第117条，本条仅刻画引致分流及执业证书吊销要件。"
    (fun f =>
      let counterfeitTrack := f.isDrugUsingUnit.and f.usedCounterfeitDrug
      let retailSubTrack := f.isDrugUsingUnit.and f.usedSubstandardDrug
      let revokeCert := FactStatus.all
        [f.isDrugUsingUnit, f.usedCounterfeitDrug.or f.usedSubstandardDrug,
         f.circumstancesSerious, f.responsibleStaffHoldsMedicalPracticeCert]
      ⟨counterfeitTrack, retailSubTrack, revokeCert⟩)
    (externalFacts := ["是否为药品使用单位", "是否使用假药", "是否使用劣药", "是否情节严重", "责任人员是否持有医疗卫生人员执业证书"])

theorem art119_revoke_practice_cert_iff (f : Art119Facts) :
    ((art119DrugUsingUnitCounterfeitSubstandard.expected f).mustRevokeMedicalPracticeCert = .established ↔
      f.isDrugUsingUnit = .established ∧
      (f.usedCounterfeitDrug = .established ∨ f.usedSubstandardDrug = .established) ∧
      f.circumstancesSerious = .established ∧
      f.responsibleStaffHoldsMedicalPracticeCert = .established) ∧
    ((art119DrugUsingUnitCounterfeitSubstandard.expected f).mustRevokeMedicalPracticeCert = .negated ↔
      f.isDrugUsingUnit = .negated ∨
      (f.usedCounterfeitDrug = .negated ∧ f.usedSubstandardDrug = .negated) ∨
      f.circumstancesSerious = .negated ∨
      f.responsibleStaffHoldsMedicalPracticeCert = .negated) := by
  simp [art119DrugUsingUnitCounterfeitSubstandard, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_or_eq_established_iff, fs_all_cons_negated_iff, fs_or_eq_negated_iff]

/-! ## 第 125 至 128 条：无批临床试验/包材/标签、GXP 梯度与 10%–50% 收入罚、七项程序违法 -/

/-- 第 125 条：三类违法行为之 50–500 万元罚款与情节严重吊证及个人 2–20 万元罚要件。 -/
@[legal_model] structure Art125Facts where
  unapprovedClinicalTrial : FactStatus
  usesUnreviewedDirectContactPackagingOrSells : FactStatus
  usesUnapprovedLabelOrInsert : FactStatus
  circumstancesSerious : FactStatus
  unitFineFen : Option Nat
  personalFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art125Outcome where
  violationTriggered : FactStatus
  unitFineInRange : FactStatus
  seriousLicenseRevocationAndBanTriggered : FactStatus
  seriousPersonalFineInRange : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art125TrialPackagingLabelPenalties : LegalModel (Art125Facts → Art125Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 125) "1"
      "违反本法规定，有下列行为之一的，没收违法生产、销售的药品和违法所得以及包装材料、容器，责令停产停业整顿，并处五十万元以上五百万元以下的罚款；情节严重的，吊销药品批准证明文件、药品生产许可证、药品经营许可证，对法定代表人、主要负责人、直接负责的主管人员和其他责任人员处二万元以上二十万元以下的罚款，十年直至终身禁止从事药品生产经营活动：\n（一）未经批准开展药物临床试验；\n（二）使用未经审评的直接接触药品的包装材料或者容器生产药品，或者销售该类药品；\n（三）使用未经核准的标签、说明书。")
    "存在三项违法之一即触发没收、责令停产停业整顿与50万至500万元罚款；情节严重的还须吊销批准证明文件及生产经营许可证，并对责任人员处2万至20万元罚款及10年直至终身禁业。"
    "金额统一折算为整数“分”：50万元 = 50_000_000 分，500万元 = 500_000_000 分，2万元 = 2_000_000 分，20万元 = 20_000_000 分。"
    (fun f =>
      let viol := anyFactStatus
        [f.unapprovedClinicalTrial, f.usesUnreviewedDirectContactPackagingOrSells,
         f.usesUnapprovedLabelOrInsert]
      let unitFineOk := viol.and (inFineRangeFen f.unitFineFen 50000000 500000000)
      let serious := viol.and f.circumstancesSerious
      let persFineOk := serious.and (inFineRangeFen f.personalFineFen 2000000 20000000)
      ⟨viol, unitFineOk, serious, persFineOk⟩)
    (externalFacts := ["是否触犯三项违法行为之一", "是否情节严重", "单位罚款额（分）", "责任人员罚款额（分）"])

theorem art125_exact_fine_boundaries :
    (art125TrialPackagingLabelPenalties.expected
      ⟨.established, .negated, .negated, .established, some 50000000, some 2000000⟩).unitFineInRange = .established ∧
    (art125TrialPackagingLabelPenalties.expected
      ⟨.established, .negated, .negated, .established, some 49999999, some 2000000⟩).unitFineInRange = .negated ∧
    (art125TrialPackagingLabelPenalties.expected
      ⟨.established, .negated, .negated, .established, some 500000000, some 20000000⟩).seriousPersonalFineInRange = .established ∧
    (art125TrialPackagingLabelPenalties.expected
      ⟨.established, .negated, .negated, .established, some 500000000, some 20000001⟩).seriousPersonalFineInRange = .negated := by
  decide

/-- 第 126 条：未遵守 GXP（GMP/GSP/GLP/GCP）三阶梯处罚、5 年机构禁业与 10%–50% 收入罚要件。 -/
@[legal_model] structure Art126Facts where
  otherProvisionApplies : FactStatus
  violatedGxpNorm : FactStatus
  overdueNotRectified : FactStatus
  circumstancesSerious : FactStatus
  isNonClinicalOrClinicalTrialInst : FactStatus
  unitFineFen : Option Nat
  responsiblePersonIncomeFen : Option Nat
  responsiblePersonFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art126Outcome where
  art126Applies : FactStatus
  overdueUnitFineInRange : FactStatus
  seriousUnitFineInRange : FactStatus
  seriousPersonalIncomeFineInRange : FactStatus
  fiveYearResearchBanTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art126GxpViolationPenalties : LegalModel (Art126Facts → Art126Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 126) "1"
      "除本法另有规定的情形外，药品上市许可持有人、药品生产企业、药品经营企业、药物非临床安全性评价研究机构、药物临床试验机构等未遵守药品生产质量管理规范、药品经营质量管理规范、药物非临床研究质量管理规范、药物临床试验质量管理规范等的，责令限期改正，给予警告；逾期不改正的，处十万元以上五十万元以下的罚款；情节严重的，处五十万元以上二百万元以下的罚款，责令停产停业整顿直至吊销药品批准证明文件、药品生产许可证、药品经营许可证等，药物非临床安全性评价研究机构、药物临床试验机构等五年内不得开展药物非临床安全性评价研究、药物临床试验，对法定代表人、主要负责人、直接负责的主管人员和其他责任人员，没收违法行为发生期间自本单位所获收入，并处所获收入百分之十以上百分之五十以下的罚款，十年直至终身禁止从事药品生产经营等活动。")
    "除本法另有规定外，未遵守 GMP/GSP/GLP/GCP 先责令限期改正并警告；逾期不改正处10万至50万元罚款；情节严重处50万至200万元罚款、停产停业整顿直至吊证、试验机构5年禁业，并对责任人员没收期间收入并处所获收入10%至50%罚款（精确整数交叉相乘）及10年至终身禁业。"
    "收入百分比罚款严格采用 `10 * incomeFen ≤ 100 * fineFen ∧ 100 * fineFen ≤ 50 * incomeFen`，零除法截断误差。"
    (fun f =>
      let applies := f.otherProvisionApplies.not.and f.violatedGxpNorm
      let overdueOk := FactStatus.all
        [applies, f.overdueNotRectified, f.circumstancesSerious.not,
         inFineRangeFen f.unitFineFen 10000000 50000000]
      let serious := applies.and f.circumstancesSerious
      let seriousUnitOk := serious.and (inFineRangeFen f.unitFineFen 50000000 200000000)
      let seriousPersOk := serious.and
        (inIncomePercentRangeFen f.responsiblePersonFineFen f.responsiblePersonIncomeFen 10 50)
      let fiveYrBan := serious.and f.isNonClinicalOrClinicalTrialInst
      ⟨applies, overdueOk, seriousUnitOk, seriousPersOk, fiveYrBan⟩)
    (externalFacts := ["是否存在本法另有规定情形", "是否未遵守 GXP 规范", "是否逾期不改正", "是否情节严重", "是否为非临床或临床试验机构", "单位罚款与个人收入/罚款（分）"])

theorem art126_income_percentage_exact_cross_multiplication :
    (art126GxpViolationPenalties.expected
      ⟨.negated, .established, .established, .established, .established,
       some 50000000, some 10000005, some 1000001⟩).seriousPersonalIncomeFineInRange = .established ∧
    (art126GxpViolationPenalties.expected
      ⟨.negated, .established, .established, .established, .established,
       some 50000000, some 10000005, some 1000000⟩).seriousPersonalIncomeFineInRange = .negated ∧
    (art126GxpViolationPenalties.expected
      ⟨.negated, .established, .established, .established, .established,
       some 50000000, some 10000005, some 5000002⟩).seriousPersonalIncomeFineInRange = .established ∧
    (art126GxpViolationPenalties.expected
      ⟨.negated, .established, .established, .established, .established,
       some 50000000, some 10000005, some 5000003⟩).seriousPersonalIncomeFineInRange = .negated := by
  decide

/-- 第 127 条：七项程序与上市后管理违法逾期不改正 10–50 万元罚款要件。 -/
@[legal_model] structure Art127Facts where
  bioequivalenceTrialUnfiled : FactStatus
  trialSafetyRiskUnaddressedOrUnreported : FactStatus
  traceabilitySystemNotImplemented : FactStatus
  annualReportNotSubmitted : FactStatus
  nonMajorChangeNotFiledOrReported : FactStatus
  postMarketRiskPlanNotFormulated : FactStatus
  postMarketResearchOrEvalNotConducted : FactStatus
  overdueNotRectified : FactStatus
  fineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art127Outcome where
  violationTriggered : FactStatus
  overdueFineInRange : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art127SevenProceduralViolations : LegalModel (Art127Facts → Art127Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 127) "1"
      "违反本法规定，有下列行为之一的，责令限期改正，给予警告；逾期不改正的，处十万元以上五十万元以下的罚款：\n（一）开展生物等效性试验未备案；\n（二）药物临床试验期间，发现存在安全性问题或者其他风险，临床试验申办者未及时调整临床试验方案、暂停或者终止临床试验，或者未向国务院药品监督管理部门报告；\n（三）未按照规定建立并实施药品追溯制度；\n（四）未按照规定提交年度报告；\n（五）未按照规定对药品生产过程中的变更进行备案或者报告；\n（六）未制定药品上市后风险管理计划；\n（七）未按照规定开展药品上市后研究或者上市后评价。")
    "触犯生物等效性试验未备案等七项行为之一的，先责令限期改正并警告；逾期不改正的处10万至50万元罚款。"
    "对应实体义务分别见第19、22、36、37、79、77、83条。"
    (fun f =>
      let viol := anyFactStatus
        [f.bioequivalenceTrialUnfiled, f.trialSafetyRiskUnaddressedOrUnreported,
         f.traceabilitySystemNotImplemented, f.annualReportNotSubmitted,
         f.nonMajorChangeNotFiledOrReported, f.postMarketRiskPlanNotFormulated,
         f.postMarketResearchOrEvalNotConducted]
      let fineOk := FactStatus.all
        [viol, f.overdueNotRectified, inFineRangeFen f.fineFen 10000000 50000000]
      ⟨viol, fineOk⟩)
    (externalFacts := ["是否触犯七项违法行为之一", "是否逾期不改正", "罚款额（分）"])

theorem art127_seven_grounds_iff (f : Art127Facts) :
    ((art127SevenProceduralViolations.expected f).violationTriggered = .established ↔
      f.bioequivalenceTrialUnfiled = .established ∨
      f.trialSafetyRiskUnaddressedOrUnreported = .established ∨
      f.traceabilitySystemNotImplemented = .established ∨
      f.annualReportNotSubmitted = .established ∨
      f.nonMajorChangeNotFiledOrReported = .established ∨
      f.postMarketRiskPlanNotFormulated = .established ∨
      f.postMarketResearchOrEvalNotConducted = .established) ∧
    ((art127SevenProceduralViolations.expected f).violationTriggered = .negated ↔
      f.bioequivalenceTrialUnfiled = .negated ∧
      f.trialSafetyRiskUnaddressedOrUnreported = .negated ∧
      f.traceabilitySystemNotImplemented = .negated ∧
      f.annualReportNotSubmitted = .negated ∧
      f.nonMajorChangeNotFiledOrReported = .negated ∧
      f.postMarketRiskPlanNotFormulated = .negated ∧
      f.postMarketResearchOrEvalNotConducted = .negated) := by
  simp [art127SevenProceduralViolations, LegalModel.literal, fs_any_cons_established_iff, fs_any_nil, fs_any_cons_negated_iff]

/-- 第 128 条：标签说明书不符合规定（排除假劣药处罚）责令改正警告及情节严重吊销注册证书要件。 -/
@[legal_model] structure Art128Facts where
  punishableAsCounterfeitOrSubstandard : FactStatus
  labelOrInsertNonConforming : FactStatus
  circumstancesSerious : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art128Outcome where
  art128RectifyWarningApplies : FactStatus
  revokeRegistrationCertTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art128LabelInsertMinorDefectPenalty : LegalModel (Art128Facts → Art128Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 128) "1"
      "除依法应当按照假药、劣药处罚的外，药品包装未按照规定印有、贴有标签或者附有说明书，标签、说明书未按照规定注明相关信息或者印有规定标志的，责令改正，给予警告；情节严重的，吊销药品注册证书。")
    "排除应按假药、劣药处罚情形后，包装未按规定印贴标签或附说明书、未注明相关信息或规定标志的，责令改正并警告；情节严重的吊销药品注册证书。"
    "若因未标明/更改有效期或产品批号构成劣药（第98条第3款第3、4项），优先适用假劣药罚则而不落入本条。"
    (fun f =>
      let applies := f.punishableAsCounterfeitOrSubstandard.not.and f.labelOrInsertNonConforming
      ⟨applies, applies.and f.circumstancesSerious⟩)
    (externalFacts := ["是否依法应当按假药/劣药处罚", "标签说明书是否未按规定印贴注明信息或标志", "是否情节严重"])

theorem art128_counterfeit_substandard_excludes_art128 (f : Art128Facts) :
    ((art128LabelInsertMinorDefectPenalty.expected f).art128RectifyWarningApplies = .established ↔
      f.punishableAsCounterfeitOrSubstandard = .negated ∧
      f.labelOrInsertNonConforming = .established) ∧
    ((art128LabelInsertMinorDefectPenalty.expected f).art128RectifyWarningApplies = .negated ↔
      f.punishableAsCounterfeitOrSubstandard = .established ∨
      f.labelOrInsertNonConforming = .negated) := by
  simp [art128LabelInsertMinorDefectPenalty, LegalModel.literal, fs_and_eq_established_iff, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_not_eq_negated_iff]

/-! ## 第 129 至 133 条：违法购进/记录/平台/进口未备案/制剂市售罚则（含 5 万元货值保底） -/

/-- 第 129 条：未从合法渠道购进药品之 5 万元保底与 2–10 倍 / 10–30 倍罚款及吊证要件。 -/
@[legal_model] structure Art129Facts where
  purchasedFromUnqualifiedChannel : FactStatus
  circumstancesSerious : FactStatus
  goodsValueFen : Option Nat
  fineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art129Outcome where
  ordinaryFineInRange : FactStatus
  seriousFineInRange : FactStatus
  seriousLicenseRevocationTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art129UnlawfulProcurementPenalty : LegalModel (Art129Facts → Art129Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 129) "1"
      "违反本法规定，药品上市许可持有人、药品生产企业、药品经营企业或者医疗机构未从药品上市许可持有人或者具有药品生产、经营资格的企业购进药品的，责令改正，没收违法购进的药品和违法所得，并处违法购进药品货值金额二倍以上十倍以下的罚款；情节严重的，并处货值金额十倍以上三十倍以下的罚款，吊销药品批准证明文件、药品生产许可证、药品经营许可证或者医疗机构执业许可证；货值金额不足五万元的，按五万元计算。")
    "未从合法渠道购进药品的，货值不足5万元按5万元计算，一般处2倍至10倍罚款（保底区间10万至50万元），情节严重处10倍至30倍罚款（保底区间50万至150万元）并吊销相应许可证件。"
    "对应第55条合法购进义务；货值保底 `5_000_000` 分。"
    (fun f =>
      let ordOk := FactStatus.all
        [f.purchasedFromUnqualifiedChannel, f.circumstancesSerious.not,
         inGoodsValueMultiplierRangeFen f.fineFen f.goodsValueFen 5000000 2 10]
      let ser := f.purchasedFromUnqualifiedChannel.and f.circumstancesSerious
      let serFineOk := ser.and
        (inGoodsValueMultiplierRangeFen f.fineFen f.goodsValueFen 5000000 10 30)
      ⟨ordOk, serFineOk, ser⟩)
    (externalFacts := ["是否未从合法渠道购进药品", "是否情节严重", "违法购进货值金额（分）", "罚款额（分）"])

theorem art129_five_wan_floor_exact_boundaries :
    (art129UnlawfulProcurementPenalty.expected
      ⟨.established, .negated, some 100000, some 10000000⟩).ordinaryFineInRange = .established ∧
    (art129UnlawfulProcurementPenalty.expected
      ⟨.established, .negated, some 100000, some 9999999⟩).ordinaryFineInRange = .negated ∧
    (art129UnlawfulProcurementPenalty.expected
      ⟨.established, .established, some 100000, some 50000000⟩).seriousFineInRange = .established ∧
    (art129UnlawfulProcurementPenalty.expected
      ⟨.established, .established, some 100000, some 150000001⟩).seriousFineInRange = .negated := by
  decide

/-- 第 130 条：药品经营企业购销记录、零售说明或处方调配违法要件。 -/
@[legal_model] structure Art130Facts where
  failedPurchaseSaleRecord : FactStatus
  retailFailedExplainUsageDosage : FactStatus
  improperPrescriptionDispensing : FactStatus
  circumstancesSerious : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art130Outcome where
  rectifyAndWarningTriggered : FactStatus
  revokeDistributionLicenseTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art130DistributorRecordAndDispensingPenalty : LegalModel (Art130Facts → Art130Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 130) "1"
      "违反本法规定，药品经营企业购销药品未按照规定进行记录，零售药品未正确说明用法、用量等事项，或者未按照规定调配处方的，责令改正，给予警告；情节严重的，吊销药品经营许可证。")
    "药品经营企业未按规定记录购销、零售未正确说明用法用量等或未按规定调配处方的，责令改正并警告；情节严重的吊销药品经营许可证。"
    "对应实体义务见第57条与第58条。"
    (fun f =>
      let viol := anyFactStatus
        [f.failedPurchaseSaleRecord, f.retailFailedExplainUsageDosage,
         f.improperPrescriptionDispensing]
      ⟨viol, viol.and f.circumstancesSerious⟩)
    (externalFacts := ["是否未按规定记录购销", "零售是否未正确说明用法用量等", "是否未按规定调配处方", "是否情节严重"])

theorem art130_violation_iff (f : Art130Facts) :
    ((art130DistributorRecordAndDispensingPenalty.expected f).rectifyAndWarningTriggered = .established ↔
      f.failedPurchaseSaleRecord = .established ∨ f.retailFailedExplainUsageDosage = .established ∨
      f.improperPrescriptionDispensing = .established) ∧
    ((art130DistributorRecordAndDispensingPenalty.expected f).rectifyAndWarningTriggered = .negated ↔
      f.failedPurchaseSaleRecord = .negated ∧ f.retailFailedExplainUsageDosage = .negated ∧
      f.improperPrescriptionDispensing = .negated) := by
  simp [art130DistributorRecordAndDispensingPenalty, LegalModel.literal, fs_any_cons_established_iff, fs_any_nil, fs_any_cons_negated_iff]

/-- 第 131 条：药品网售第三方平台未履行审核、报告、停服义务之 20–200 万 / 200–500 万元罚款要件。 -/
@[legal_model] structure Art131Facts where
  failedAuditReportOrStopServiceDuty : FactStatus
  circumstancesSerious : FactStatus
  fineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art131Outcome where
  ordinaryFineInRange : FactStatus
  seriousFineAndSuspensionInRange : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art131OnlinePlatformPenalty : LegalModel (Art131Facts → Art131Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 131) "1"
      "违反本法规定，药品网络交易第三方平台提供者未履行资质审核、报告、停止提供网络交易平台服务等义务的，责令改正，没收违法所得，并处二十万元以上二百万元以下的罚款；情节严重的，责令停业整顿，并处二百万元以上五百万元以下的罚款。")
    "药品网售第三方平台未履行资质审核、报告或停服义务的，责令改正、没收违法所得并处20万至200万元罚款；情节严重的责令停业整顿并处200万至500万元罚款。"
    "对应第62条义务；金额精确折算为整数“分”。"
    (fun f =>
      let ordOk := FactStatus.all
        [f.failedAuditReportOrStopServiceDuty, f.circumstancesSerious.not,
         inFineRangeFen f.fineFen 20000000 200000000]
      let serOk := FactStatus.all
        [f.failedAuditReportOrStopServiceDuty, f.circumstancesSerious,
         inFineRangeFen f.fineFen 200000000 500000000]
      ⟨ordOk, serOk⟩)
    (externalFacts := ["平台是否未履行资质审核/报告/停服等义务", "是否情节严重", "罚款额（分）"])

theorem art131_platform_fine_boundaries :
    (art131OnlinePlatformPenalty.expected ⟨.established, .negated, some 20000000⟩).ordinaryFineInRange = .established ∧
    (art131OnlinePlatformPenalty.expected ⟨.established, .negated, some 200000001⟩).ordinaryFineInRange = .negated ∧
    (art131OnlinePlatformPenalty.expected ⟨.established, .established, some 200000000⟩).seriousFineAndSuspensionInRange = .established ∧
    (art131OnlinePlatformPenalty.expected ⟨.established, .established, some 500000001⟩).seriousFineAndSuspensionInRange = .negated := by
  decide

/-- 第 132 条：进口已获注册证书药品未向口岸药监备案逾期吊销注册证书要件。 -/
@[legal_model] structure Art132Facts where
  importedRegisteredDrug : FactStatus
  failedPortDrugAdminFiling : FactStatus
  overdueNotRectified : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art132Outcome where
  rectifyWarningTriggered : FactStatus
  revokeRegistrationCertTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art132ImportPortFilingPenalty : LegalModel (Art132Facts → Art132Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 132) "1"
      "进口已获得药品注册证书的药品，未按照规定向允许药品进口的口岸所在地药品监督管理部门备案的，责令限期改正，给予警告；逾期不改正的，吊销药品注册证书。")
    "进口已获药品注册证书的药品未按规定向口岸所在地药监部门备案的，先责令限期改正并警告；逾期不改正的直接吊销药品注册证书。"
    "进口未取得注册证书药品的严厉处罚另见第124条第1款第1项（另案专题覆盖）。"
    (fun f =>
      let viol := f.importedRegisteredDrug.and f.failedPortDrugAdminFiling
      ⟨viol, viol.and f.overdueNotRectified⟩)
    (externalFacts := ["是否进口已获药品注册证书的药品", "是否未按规定向口岸药监部门备案", "是否逾期不改正"])

theorem art132_overdue_revokes_cert_iff (f : Art132Facts) :
    ((art132ImportPortFilingPenalty.expected f).revokeRegistrationCertTriggered = .established ↔
      f.importedRegisteredDrug = .established ∧ f.failedPortDrugAdminFiling = .established ∧
      f.overdueNotRectified = .established) ∧
    ((art132ImportPortFilingPenalty.expected f).revokeRegistrationCertTriggered = .negated ↔
      f.importedRegisteredDrug = .negated ∨ f.failedPortDrugAdminFiling = .negated ∨
      f.overdueNotRectified = .negated) := by
  simp [art132ImportPortFilingPenalty, LegalModel.literal, fs_and_eq_established_iff, and_assoc, fs_and_eq_negated_iff, or_assoc]

/-- 第 133 条：医疗机构制剂市场销售之 5 万元货值保底与 2–5 倍 / 5–15 倍罚款要件。 -/
@[legal_model] structure Art133Facts where
  medicalInstSoldPreparationOnMarket : FactStatus
  circumstancesSerious : FactStatus
  goodsValueFen : Option Nat
  fineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art133Outcome where
  ordinaryFineInRange : FactStatus
  seriousFineInRange : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art133MedicalPreparationMarketSalePenalty : LegalModel (Art133Facts → Art133Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 133) "1"
      "违反本法规定，医疗机构将其配制的制剂在市场上销售的，责令改正，没收违法销售的制剂和违法所得，并处违法销售制剂货值金额二倍以上五倍以下的罚款；情节严重的，并处货值金额五倍以上十五倍以下的罚款；货值金额不足五万元的，按五万元计算。")
    "医疗机构将其配制制剂在市场上销售的，货值不足5万元按5万元计算，一般处2倍至5倍罚款（保底区间10万至25万元），情节严重处5倍至15倍罚款（保底区间25万至75万元）。"
    "对应第76条第3款禁止市场销售红线。"
    (fun f =>
      let ordOk := FactStatus.all
        [f.medicalInstSoldPreparationOnMarket, f.circumstancesSerious.not,
         inGoodsValueMultiplierRangeFen f.fineFen f.goodsValueFen 5000000 2 5]
      let serOk := FactStatus.all
        [f.medicalInstSoldPreparationOnMarket, f.circumstancesSerious,
         inGoodsValueMultiplierRangeFen f.fineFen f.goodsValueFen 5000000 5 15]
      ⟨ordOk, serOk⟩)
    (externalFacts := ["医疗机构是否将自配制剂在市场销售", "是否情节严重", "违法销售制剂货值金额（分）", "罚款额（分）"])

theorem art133_five_wan_floor_exact_boundaries :
    (art133MedicalPreparationMarketSalePenalty.expected
      ⟨.established, .negated, some 2000000, some 10000000⟩).ordinaryFineInRange = .established ∧
    (art133MedicalPreparationMarketSalePenalty.expected
      ⟨.established, .negated, some 2000000, some 25000001⟩).ordinaryFineInRange = .negated ∧
    (art133MedicalPreparationMarketSalePenalty.expected
      ⟨.established, .established, some 2000000, some 25000000⟩).seriousFineInRange = .established ∧
    (art133MedicalPreparationMarketSalePenalty.expected
      ⟨.established, .established, some 2000000, some 75000001⟩).seriousFineInRange = .negated := by
  decide

/-! ## 第 134 至 138 条：不良反应未报三主体分化与生产企业双读法、拒不召回、境外法人、从重与虚假检验 -/

/-- 第 134 条：未按规定监测或报告疑似不良反应三类法定处罚主体与非持有人生产企业缺口核验要件。 -/
@[legal_model] structure Art134Facts where
  entity : Art81ReportingEntity
  failedAdrMonitoringOrReporting : FactStatus
  overdueNotRectified : FactStatus
  fineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art134Outcome where
  coveredDirectlyByArt134 : FactStatus
  overdueSuspensionOrdered : FactStatus
  overdueFineInRange : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art134AdrReportingPenalties : LegalModel (Art134Facts → Art134Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 134) "1"
      "药品上市许可持有人未按照规定开展药品不良反应监测或者报告疑似药品不良反应的，责令限期改正，给予警告；逾期不改正的，责令停产停业整顿，并处十万元以上一百万元以下的罚款。")
    "第134条分三款规定逾期不改正罚则：持有人责令停产停业整顿并罚10万至100万元；药品经营企业责令停产停业整顿并罚5万至50万元；医疗机构仅罚5万至50万元而不责令停业；三款均未直接列举非持有人之独立药品生产企业。"
    "非持有人药品生产企业在第81条第1款有法定报告义务但第134条未单列罚则的体系解释问题，见双候选解释对 `art81Art134Art126DualCandidates`。"
    (fun f =>
      match f.entity with
      | .mah =>
        let trig := f.failedAdrMonitoringOrReporting.and f.overdueNotRectified
        ⟨.established, trig, trig.and (inFineRangeFen f.fineFen 10000000 100000000)⟩
      | .drugDistributor =>
        let trig := f.failedAdrMonitoringOrReporting.and f.overdueNotRectified
        ⟨.established, trig, trig.and (inFineRangeFen f.fineFen 5000000 50000000)⟩
      | .medicalInstitution =>
        let trig := f.failedAdrMonitoringOrReporting.and f.overdueNotRectified
        ⟨.established, .negated, trig.and (inFineRangeFen f.fineFen 5000000 50000000)⟩
      | .drugManufacturer =>
        ⟨.negated, .negated, .negated⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 134) "2"
        "药品经营企业未按照规定报告疑似药品不良反应的，责令限期改正，给予警告；逾期不改正的，责令停产停业整顿，并处五万元以上五十万元以下的罚款。")
        "第2款明确药品经营企业逾期不改正须责令停产停业整顿并罚5万至50万元。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 134) "3"
        "医疗机构未按照规定报告疑似药品不良反应的，责令限期改正，给予警告；逾期不改正的，处五万元以上五十万元以下的罚款。")
        "第3款明确医疗机构逾期不改正处5万至50万元罚款，不附加责令停业整顿。"
    ])
    (externalFacts := ["义务主体类别", "是否未按规定监测或报告疑似不良反应", "是否逾期不改正", "罚款额（分）"])

/-- 跨款不对称定理（第 134 条第 2 款 vs. 第 3 款）：
同等未报告疑似不良反应且逾期不改正、同样罚款 10 万元时，药品经营企业触发“责令停产停业整顿”，
而医疗机构仅处罚款、不触发停业整顿（体现保障医疗机构诊疗连续性的制度留白）。 -/
theorem art134_distributor_vs_hospital_suspension_asymmetry :
    (art134AdrReportingPenalties.expected ⟨.drugDistributor, .established, .established, some 10000000⟩).overdueSuspensionOrdered = .established ∧
    (art134AdrReportingPenalties.expected ⟨.medicalInstitution, .established, .established, some 10000000⟩).overdueSuspensionOrdered = .negated ∧
    (art134AdrReportingPenalties.expected ⟨.medicalInstitution, .established, .established, some 10000000⟩).overdueFineInRange = .established := by
  decide

/-- 跨条覆盖缺口定理（第 81 条第 1 款 vs. 第 134 条）：
独立受托“药品生产企业”在第 81 条第 1 款下明确负有发现疑似不良反应及时报告义务且未报告即违法，
但在第 134 条三款明列处罚主体中并不被直接覆盖。 -/
theorem art81_art134_manufacturer_omission_asymmetry :
    let d : Ymd := ⟨2025, 1, 1⟩
    (art81AdrReportingAndEmergencyTimeline.expected
      ⟨some .drugManufacturer, .established, .negated, .negated, .negated, d, d, d, d⟩).entityReportingCompliant = .negated ∧
    (art134AdrReportingPenalties.expected
      ⟨.drugManufacturer, .established, .established, some 10000000⟩).coveredDirectlyByArt134 = .negated := by
  decide

/-- 第 81/134/126 条联动分析输入（用于独立药品生产企业未报告疑似不良反应双候选解释对照）。 -/
@[legal_model] structure Art81Art134Art126Facts where
  entity : Art81ReportingEntity
  failedAdrReporting : FactStatus
  overdueNotRectified : FactStatus
  treatedAsGmpPharmacovigilanceBreach : FactStatus
  deriving DecidableEq, Repr

/-- 双候选解释对（均暂标 `.unverified`）：
1. `drug_art134_literal_exhaustive`：严格依行政处罚法定原则，仅第 134 条明列的三类主体承担逾期不改正罚款责任，独立药品生产企业不落入第 134 条直接处罚；
2. `drug_art126_gmp_fallback`：第 134 条对非持有人药品生产企业未作专门规定，其违反第 81 条第 1 款药物警戒/不良反应报告义务落入第 126 条“除本法另有规定的情形外……未遵守 GMP 等”兜底罚则。 -/
@[legal_model] def art81Art134Art126DualCandidates :
    LegalModel (Candidate Art81Art134Art126Facts × Candidate Art81Art134Art126Facts) :=
  art134AdrReportingPenalties.withExpected
    ({ id := "drug_art134_literal_exhaustive"
       provisionId := "cn_04_007#art134"
       methods := [.literal]
       basis := { kind := .statutoryText
                  sourceTitle := "中华人民共和国药品管理法第一百三十四条（严格文义三主体排他读法）"
                  effectiveDate := some 20191201
                  scopeNote := "仅当违法主体属于第134条三款明列的持有人、药品经营企业或医疗机构且逾期未改时，方可科处逾期行政罚款。" }
       status := .unverified
       applies := fun f => f.failedAdrReporting = .established ∧ f.overdueNotRectified = .established
       holds := fun f =>
         (art134AdrReportingPenalties.expected
           ⟨f.entity, f.failedAdrReporting, f.overdueNotRectified, some 10000000⟩).coveredDirectlyByArt134 = .established },
     { id := "drug_art126_gmp_fallback"
       provisionId := "cn_04_007#art126"
       methods := [.systematic]
       basis := { kind := .statutoryText
                  sourceTitle := "中华人民共和国药品管理法第八十一条第一款、第一百二十六条与第一百三十四条（GMP 兜底衔接读法）"
                  effectiveDate := some 20191201
                  scopeNote := "在独立药品生产企业未被第134条单列时，若其未报告疑似不良反应构成违反 GMP 药物警戒要求，通过第126条“除本法另有规定的情形外”触发逾期罚款。" }
       status := .unverified
       applies := fun f => f.failedAdrReporting = .established ∧ f.overdueNotRectified = .established
       holds := fun f =>
         (art134AdrReportingPenalties.expected
           ⟨f.entity, f.failedAdrReporting, f.overdueNotRectified, some 10000000⟩).coveredDirectlyByArt134 = .established ∨
         (f.entity = .drugManufacturer ∧
          (art126GxpViolationPenalties.expected
            ⟨.negated, f.treatedAsGmpPharmacovigilanceBreach, f.overdueNotRectified, .negated,
             .negated, some 10000000, none, none⟩).overdueUnitFineInRange = .established) })
    "第81条第1款、第134条与第126条在独立受托药品生产企业未报告疑似不良反应上的双候选解释对照，两项候选均暂标 `.unverified`。"
    "待法学专家结合行政处罚法定原则与《药品生产质量管理规范》药物警戒配套规则裁定是否属立法疏漏或可由第126条承接。"

/-- 非空真分歧定理：独立受托药品生产企业未报告疑似不良反应、逾期不改正且该行为构成违反 GMP 药物警戒要求时，
第 134 条严格文义读法与第 126 条 GMP 兜底读法给出相反可罚结论。 -/
theorem art81_art134_art126_dual_reading_divergence :
    DisagreeOn
      art81Art134Art126DualCandidates.expected.1.applies
      art81Art134Art126DualCandidates.expected.1.holds
      art81Art134Art126DualCandidates.expected.2.holds := by
  refine ⟨⟨.drugManufacturer, .established, .established, .established⟩, ⟨rfl, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
  · dsimp only [art81Art134Art126DualCandidates, art134AdrReportingPenalties,
      art126GxpViolationPenalties, LegalModel.withExpected, LegalModel.literal]
    decide
  · dsimp only [art81Art134Art126DualCandidates, art134AdrReportingPenalties,
      LegalModel.withExpected, LegalModel.literal]
    decide

/-- 全称精确分歧域定理：在适用前提下，第 134 条严格文义读法与第 126 条 GMP 兜底读法发生分歧，
当且仅当违法主体为独立受托 `drugManufacturer` 且未报告行为被认定构成违反 GMP 药物警戒要求。 -/
theorem art81_art134_art126_exact_disagreement_domain (f : Art81Art134Art126Facts)
    (hap : art81Art134Art126DualCandidates.expected.1.applies f) :
    (art81Art134Art126DualCandidates.expected.2.holds f ∧
     ¬ art81Art134Art126DualCandidates.expected.1.holds f) ↔
      f.entity = .drugManufacturer ∧ f.treatedAsGmpPharmacovigilanceBreach = .established := by
  rcases hap with ⟨hf, ho⟩
  cases he : f.entity <;> cases hg : f.treatedAsGmpPharmacovigilanceBreach <;>
    simp [art81Art134Art126DualCandidates, art134AdrReportingPenalties,
      art126GxpViolationPenalties, LegalModel.withExpected, LegalModel.literal,
      he, hg, hf, ho, inFineRangeFen, FactStatus.all, FactStatus.and, FactStatus.not,
      FactStatus.ofBool]

/-- 第 135 条：责令召回后持有人拒不召回（10 万元保底 5–10 倍 + 情节严重吊证与个人 2–20 万）及下游拒不配合（10–50 万）要件。 -/
@[legal_model] structure Art135Facts where
  provincialOrderIssued : FactStatus
  mahRefusesRecall : FactStatus
  circumstancesSerious : FactStatus
  recallGoodsValueFen : Option Nat
  mahFineFen : Option Nat
  personalFineFen : Option Nat
  downstreamRefusesCooperation : FactStatus
  downstreamFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art135Outcome where
  mahRefusalFineInRange : FactStatus
  mahSeriousPersonalFineInRange : FactStatus
  downstreamRefusalFineInRange : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art135RecallRefusalPenalties : LegalModel (Art135Facts → Art135Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 135) "1"
      "药品上市许可持有人在省、自治区、直辖市人民政府药品监督管理部门责令其召回后，拒不召回的，处应召回药品货值金额五倍以上十倍以下的罚款；货值金额不足十万元的，按十万元计算；情节严重的，吊销药品批准证明文件、药品生产许可证、药品经营许可证，对法定代表人、主要负责人、直接负责的主管人员和其他责任人员，处二万元以上二十万元以下的罚款。药品生产企业、药品经营企业、医疗机构拒不配合召回的，处十万元以上五十万元以下的罚款。")
    "省级药监责令召回后持有人拒不召回的，应召回货值不足10万元按10万元计算，处5倍至10倍罚款（保底50万至100万元）；情节严重吊证并罚责任人员2万至20万元；生产经营企业或医疗机构拒不配合召回的处10万至50万元罚款。"
    "对应第82条主动召回与省级药监责令召回规则。"
    (fun f =>
      let mahRef := f.provincialOrderIssued.and f.mahRefusesRecall
      let mahFineOk := mahRef.and
        (inGoodsValueMultiplierRangeFen f.mahFineFen f.recallGoodsValueFen 10000000 5 10)
      let persFineOk := FactStatus.all
        [mahRef, f.circumstancesSerious, inFineRangeFen f.personalFineFen 2000000 20000000]
      let downOk := f.downstreamRefusesCooperation.and
        (inFineRangeFen f.downstreamFineFen 10000000 50000000)
      ⟨mahFineOk, persFineOk, downOk⟩)
    (externalFacts := ["省级药监是否责令召回", "持有人是否拒不召回", "是否情节严重", "应召回货值/持有人罚款/个人罚款（分）", "下游主体是否拒不配合及罚款（分）"])

theorem art135_ten_wan_floor_exact_boundaries :
    (art135RecallRefusalPenalties.expected
      ⟨.established, .established, .established, some 3000000, some 50000000, some 2000000,
       .established, some 10000000⟩).mahRefusalFineInRange = .established ∧
    (art135RecallRefusalPenalties.expected
      ⟨.established, .established, .established, some 3000000, some 49999999, some 2000000,
       .established, some 10000000⟩).mahRefusalFineInRange = .negated ∧
    (art135RecallRefusalPenalties.expected
      ⟨.established, .established, .established, some 3000000, some 100000000, some 20000000,
       .established, some 50000000⟩).mahSeriousPersonalFineInRange = .established ∧
    (art135RecallRefusalPenalties.expected
      ⟨.established, .established, .established, some 3000000, some 100000000, some 20000000,
       .established, some 50000001⟩).downstreamRefusalFineInRange = .negated := by
  decide

/-- 第 136 条：境外持有人境内指定企业法人未履责直接适用持有人法律责任要件。 -/
@[legal_model] structure Art136Facts where
  mahIsOverseasEnterprise : FactStatus
  isDesignatedDomesticCorporateEntity : FactStatus
  failedStatutoryMahObligation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art136OverseasDesigneeMahLiability : LegalModel (Art136Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 136) "1"
      "药品上市许可持有人为境外企业的，其指定的在中国境内的企业法人未依照本法规定履行相关义务的，适用本法有关药品上市许可持有人法律责任的规定。")
    "境外持有人指定的中国境内企业法人未依法履行相关义务的，直接适用本法关于药品上市许可持有人的全部法律责任规定。"
    "与第38条境内企业法人指定及连带责任义务一一对应。"
    (fun f => FactStatus.all
      [f.mahIsOverseasEnterprise, f.isDesignatedDomesticCorporateEntity,
       f.failedStatutoryMahObligation])
    (externalFacts := ["持有人是否为境外企业", "对象是否为其指定的中国境内企业法人", "是否未依法履行相关义务"])

theorem art136_designee_liability_iff (f : Art136Facts) :
    (art136OverseasDesigneeMahLiability.expected f = .established ↔
      f.mahIsOverseasEnterprise = .established ∧
      f.isDesignatedDomesticCorporateEntity = .established ∧
      f.failedStatutoryMahObligation = .established) ∧
    (art136OverseasDesigneeMahLiability.expected f = .negated ↔
      f.mahIsOverseasEnterprise = .negated ∨
      f.isDesignatedDomesticCorporateEntity = .negated ∨
      f.failedStatutoryMahObligation = .negated) := by
  simp [art136OverseasDesigneeMahLiability, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_all_cons_negated_iff]

/-- 第 137 条：六项法定从重处罚情形要件。 -/
@[legal_model] structure Art137Facts where
  impersonationInvolvingSpecialManagedDrugs : FactStatus
  counterfeitOrSubstandardTargetingPregnantOrChildren : FactStatus
  counterfeitOrSubstandardBiologicalProduct : FactStatus
  counterfeitOrSubstandardCausedPersonalInjury : FactStatus
  recidivistAfterCounterfeitOrSubstandardSanction : FactStatus
  refusedInspectionTamperedEvidenceOrSeizedItems : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art137AggravatingCircumstances : LegalModel (Art137Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 137) "1"
      "有下列行为之一的，在本法规定的处罚幅度内从重处罚：\n（一）以麻醉药品、精神药品、医疗用毒性药品、放射性药品、药品类易制毒化学品冒充其他药品，或者以其他药品冒充上述药品；\n（二）生产、销售以孕产妇、儿童为主要使用对象的假药、劣药；\n（三）生产、销售的生物制品属于假药、劣药；\n（四）生产、销售假药、劣药，造成人身伤害后果；\n（五）生产、销售假药、劣药，经处理后再犯；\n（六）拒绝、逃避监督检查，伪造、销毁、隐匿有关证据材料，或者擅自动用查封、扣押物品。")
    "具备特殊管理药品冒充、涉孕产妇儿童假劣药、假劣生物制品、致人身伤害、经处理后再犯或拒绝逃避检查篡改隐匿证据擅动查封扣押物品六项之一，即在本法处罚幅度内从重处罚。"
    "从重处罚系在法定幅度内选择较高档次，不超出法定最高幅上限。"
    (fun f => anyFactStatus
      [f.impersonationInvolvingSpecialManagedDrugs,
       f.counterfeitOrSubstandardTargetingPregnantOrChildren,
       f.counterfeitOrSubstandardBiologicalProduct,
       f.counterfeitOrSubstandardCausedPersonalInjury,
       f.recidivistAfterCounterfeitOrSubstandardSanction,
       f.refusedInspectionTamperedEvidenceOrSeizedItems])
    (externalFacts := ["是否触犯六项法定从重处罚情形之一"])

theorem art137_aggravated_iff (f : Art137Facts) :
    (art137AggravatingCircumstances.expected f = .established ↔
      f.impersonationInvolvingSpecialManagedDrugs = .established ∨
      f.counterfeitOrSubstandardTargetingPregnantOrChildren = .established ∨
      f.counterfeitOrSubstandardBiologicalProduct = .established ∨
      f.counterfeitOrSubstandardCausedPersonalInjury = .established ∨
      f.recidivistAfterCounterfeitOrSubstandardSanction = .established ∨
      f.refusedInspectionTamperedEvidenceOrSeizedItems = .established) ∧
    (art137AggravatingCircumstances.expected f = .negated ↔
      f.impersonationInvolvingSpecialManagedDrugs = .negated ∧
      f.counterfeitOrSubstandardTargetingPregnantOrChildren = .negated ∧
      f.counterfeitOrSubstandardBiologicalProduct = .negated ∧
      f.counterfeitOrSubstandardCausedPersonalInjury = .negated ∧
      f.recidivistAfterCounterfeitOrSubstandardSanction = .negated ∧
      f.refusedInspectionTamperedEvidenceOrSeizedItems = .negated) := by
  simp [art137AggravatingCircumstances, LegalModel.literal, fs_any_cons_established_iff, fs_any_nil, fs_any_cons_negated_iff]

/-- 第 138 条：药品检验机构出具虚假检验报告（单位 20–100 万、个人 ≤ 5 万、情节严重撤资格）及不实致损赔偿要件。 -/
@[legal_model] structure Art138Facts where
  issuedFalseInspectionReport : FactStatus
  circumstancesSerious : FactStatus
  unitFineFen : Option Nat
  personalFineFen : Option Nat
  untrueInspectionResultCausedLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art138Outcome where
  unitFineInRange : FactStatus
  personalFineInRange : FactStatus
  revokeInspectionQualTriggered : FactStatus
  civilCompensationTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art138FalseInspectionReportLiability : LegalModel (Art138Facts → Art138Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 138) "1"
      "药品检验机构出具虚假检验报告的，责令改正，给予警告，对单位并处二十万元以上一百万元以下的罚款；对直接负责的主管人员和其他直接责任人员依法给予降级、撤职、开除处分，没收违法所得，并处五万元以下的罚款；情节严重的，撤销其检验资格。药品检验机构出具的检验结果不实，造成损失的，应当承担相应的赔偿责任。")
    "药品检验机构出具虚假检验报告的，对单位并处20万至100万元罚款，对责任人员给予降级撤职开除处分、没收违法所得并处5万元以下罚款，情节严重的撤销检验资格；出具检验结果不实造成损失的另行承担相应民事赔偿责任。"
    "不实检验结果致损赔偿（句2）不以故意出具“虚假”报告（句1）为前提，两轨独立判定。"
    (fun f =>
      let unitOk := f.issuedFalseInspectionReport.and
        (inFineRangeFen f.unitFineFen 20000000 100000000)
      let persOk := f.issuedFalseInspectionReport.and
        (atMostFineFen f.personalFineFen 5000000)
      let revoke := f.issuedFalseInspectionReport.and f.circumstancesSerious
      ⟨unitOk, persOk, revoke, f.untrueInspectionResultCausedLoss⟩)
    (externalFacts := ["是否出具虚假检验报告", "是否情节严重", "单位罚款与个人罚款（分）", "是否因检验结果不实造成损失"])

theorem art138_fine_and_civil_separation :
    (art138FalseInspectionReportLiability.expected
      ⟨.established, .established, some 20000000, some 5000000, .negated⟩).unitFineInRange = .established ∧
    (art138FalseInspectionReportLiability.expected
      ⟨.established, .established, some 20000000, some 5000001, .negated⟩).personalFineInRange = .negated ∧
    (art138FalseInspectionReportLiability.expected
      ⟨.negated, .negated, none, none, .established⟩).civilCompensationTriggered = .established := by
  decide

/-! ## 全输出字段三态普遍刻画定理（第 114、119、125 至 138 条） -/

theorem art114_to_art138_full_tristate_spec
    (f114 : Art114Facts) (f119 : Art119Facts) (f125 : Art125Facts) (f126 : Art126Facts)
    (f127 : Art127Facts) (f128 : Art128Facts) (f129 : Art129Facts) (f130 : Art130Facts)
    (f131 : Art131Facts) (f132 : Art132Facts) (f133 : Art133Facts) (f134 : Art134Facts)
    (f135 : Art135Facts) (f136 : Art136Facts) (f137 : Art137Facts) (f138 : Art138Facts) :
    (art114CriminalLiabilityEscalation.expected f114 = .negated ↔
      f114.violatesThisLaw = .negated ∨ f114.constitutesCrime = .negated) ∧
    ((art119DrugUsingUnitCounterfeitSubstandard.expected f119).applyCounterfeitSalePenaltyTrack = .established ↔
      f119.isDrugUsingUnit = .established ∧ f119.usedCounterfeitDrug = .established) ∧
    ((art119DrugUsingUnitCounterfeitSubstandard.expected f119).applyCounterfeitSalePenaltyTrack = .negated ↔
      f119.isDrugUsingUnit = .negated ∨ f119.usedCounterfeitDrug = .negated) ∧
    ((art119DrugUsingUnitCounterfeitSubstandard.expected f119).applyRetailSubstandardPenaltyTrack = .established ↔
      f119.isDrugUsingUnit = .established ∧ f119.usedSubstandardDrug = .established) ∧
    ((art119DrugUsingUnitCounterfeitSubstandard.expected f119).applyRetailSubstandardPenaltyTrack = .negated ↔
      f119.isDrugUsingUnit = .negated ∨ f119.usedSubstandardDrug = .negated) ∧
    ((art119DrugUsingUnitCounterfeitSubstandard.expected f119).mustRevokeMedicalPracticeCert = .negated ↔
      f119.isDrugUsingUnit = .negated ∨
      (f119.usedCounterfeitDrug = .negated ∧ f119.usedSubstandardDrug = .negated) ∨
      f119.circumstancesSerious = .negated ∨
      f119.responsibleStaffHoldsMedicalPracticeCert = .negated) ∧
    ((art125TrialPackagingLabelPenalties.expected f125).violationTriggered = .established ↔
      f125.unapprovedClinicalTrial = .established ∨
      f125.usesUnreviewedDirectContactPackagingOrSells = .established ∨
      f125.usesUnapprovedLabelOrInsert = .established) ∧
    ((art125TrialPackagingLabelPenalties.expected f125).violationTriggered = .negated ↔
      f125.unapprovedClinicalTrial = .negated ∧
      f125.usesUnreviewedDirectContactPackagingOrSells = .negated ∧
      f125.usesUnapprovedLabelOrInsert = .negated) ∧
    ((art125TrialPackagingLabelPenalties.expected f125).unitFineInRange =
      (art125TrialPackagingLabelPenalties.expected f125).violationTriggered.and
        (inFineRangeFen f125.unitFineFen 50000000 500000000)) ∧
    ((art125TrialPackagingLabelPenalties.expected f125).seriousLicenseRevocationAndBanTriggered =
      (art125TrialPackagingLabelPenalties.expected f125).violationTriggered.and f125.circumstancesSerious) ∧
    ((art125TrialPackagingLabelPenalties.expected f125).seriousPersonalFineInRange =
      (art125TrialPackagingLabelPenalties.expected f125).seriousLicenseRevocationAndBanTriggered.and
        (inFineRangeFen f125.personalFineFen 2000000 20000000)) ∧
    ((art126GxpViolationPenalties.expected f126).art126Applies = .established ↔
      f126.otherProvisionApplies = .negated ∧ f126.violatedGxpNorm = .established) ∧
    ((art126GxpViolationPenalties.expected f126).art126Applies = .negated ↔
      f126.otherProvisionApplies = .established ∨ f126.violatedGxpNorm = .negated) ∧
    ((art126GxpViolationPenalties.expected f126).overdueUnitFineInRange =
      FactStatus.all
        [(art126GxpViolationPenalties.expected f126).art126Applies,
         f126.overdueNotRectified, f126.circumstancesSerious.not,
         inFineRangeFen f126.unitFineFen 10000000 50000000]) ∧
    ((art126GxpViolationPenalties.expected f126).seriousUnitFineInRange =
      ((art126GxpViolationPenalties.expected f126).art126Applies.and f126.circumstancesSerious).and
        (inFineRangeFen f126.unitFineFen 50000000 200000000)) ∧
    ((art126GxpViolationPenalties.expected f126).seriousPersonalIncomeFineInRange =
      ((art126GxpViolationPenalties.expected f126).art126Applies.and f126.circumstancesSerious).and
        (inIncomePercentRangeFen f126.responsiblePersonFineFen f126.responsiblePersonIncomeFen 10 50)) ∧
    ((art126GxpViolationPenalties.expected f126).fiveYearResearchBanTriggered =
      ((art126GxpViolationPenalties.expected f126).art126Applies.and f126.circumstancesSerious).and
        f126.isNonClinicalOrClinicalTrialInst) ∧
    ((art127SevenProceduralViolations.expected f127).violationTriggered = .negated ↔
      f127.bioequivalenceTrialUnfiled = .negated ∧
      f127.trialSafetyRiskUnaddressedOrUnreported = .negated ∧
      f127.traceabilitySystemNotImplemented = .negated ∧
      f127.annualReportNotSubmitted = .negated ∧
      f127.nonMajorChangeNotFiledOrReported = .negated ∧
      f127.postMarketRiskPlanNotFormulated = .negated ∧
      f127.postMarketResearchOrEvalNotConducted = .negated) ∧
    ((art127SevenProceduralViolations.expected f127).overdueFineInRange =
      FactStatus.all
        [(art127SevenProceduralViolations.expected f127).violationTriggered,
         f127.overdueNotRectified, inFineRangeFen f127.fineFen 10000000 50000000]) ∧
    ((art128LabelInsertMinorDefectPenalty.expected f128).art128RectifyWarningApplies = .negated ↔
      f128.punishableAsCounterfeitOrSubstandard = .established ∨
      f128.labelOrInsertNonConforming = .negated) ∧
    ((art128LabelInsertMinorDefectPenalty.expected f128).revokeRegistrationCertTriggered =
      (art128LabelInsertMinorDefectPenalty.expected f128).art128RectifyWarningApplies.and
        f128.circumstancesSerious) ∧
    ((art129UnlawfulProcurementPenalty.expected f129).ordinaryFineInRange =
      FactStatus.all
        [f129.purchasedFromUnqualifiedChannel, f129.circumstancesSerious.not,
         inGoodsValueMultiplierRangeFen f129.fineFen f129.goodsValueFen 5000000 2 10]) ∧
    ((art129UnlawfulProcurementPenalty.expected f129).seriousFineInRange =
      (f129.purchasedFromUnqualifiedChannel.and f129.circumstancesSerious).and
        (inGoodsValueMultiplierRangeFen f129.fineFen f129.goodsValueFen 5000000 10 30)) ∧
    ((art129UnlawfulProcurementPenalty.expected f129).seriousLicenseRevocationTriggered =
      f129.purchasedFromUnqualifiedChannel.and f129.circumstancesSerious) ∧
    ((art130DistributorRecordAndDispensingPenalty.expected f130).rectifyAndWarningTriggered = .negated ↔
      f130.failedPurchaseSaleRecord = .negated ∧
      f130.retailFailedExplainUsageDosage = .negated ∧
      f130.improperPrescriptionDispensing = .negated) ∧
    ((art130DistributorRecordAndDispensingPenalty.expected f130).revokeDistributionLicenseTriggered =
      (art130DistributorRecordAndDispensingPenalty.expected f130).rectifyAndWarningTriggered.and
        f130.circumstancesSerious) ∧
    ((art131OnlinePlatformPenalty.expected f131).ordinaryFineInRange =
      FactStatus.all
        [f131.failedAuditReportOrStopServiceDuty, f131.circumstancesSerious.not,
         inFineRangeFen f131.fineFen 20000000 200000000]) ∧
    ((art131OnlinePlatformPenalty.expected f131).seriousFineAndSuspensionInRange =
      FactStatus.all
        [f131.failedAuditReportOrStopServiceDuty, f131.circumstancesSerious,
         inFineRangeFen f131.fineFen 200000000 500000000]) ∧
    ((art132ImportPortFilingPenalty.expected f132).rectifyWarningTriggered = .established ↔
      f132.importedRegisteredDrug = .established ∧ f132.failedPortDrugAdminFiling = .established) ∧
    ((art132ImportPortFilingPenalty.expected f132).rectifyWarningTriggered = .negated ↔
      f132.importedRegisteredDrug = .negated ∨ f132.failedPortDrugAdminFiling = .negated) ∧
    ((art132ImportPortFilingPenalty.expected f132).revokeRegistrationCertTriggered = .negated ↔
      f132.importedRegisteredDrug = .negated ∨ f132.failedPortDrugAdminFiling = .negated ∨
      f132.overdueNotRectified = .negated) ∧
    ((art133MedicalPreparationMarketSalePenalty.expected f133).ordinaryFineInRange =
      FactStatus.all
        [f133.medicalInstSoldPreparationOnMarket, f133.circumstancesSerious.not,
         inGoodsValueMultiplierRangeFen f133.fineFen f133.goodsValueFen 5000000 2 5]) ∧
    ((art133MedicalPreparationMarketSalePenalty.expected f133).seriousFineInRange =
      FactStatus.all
        [f133.medicalInstSoldPreparationOnMarket, f133.circumstancesSerious,
         inGoodsValueMultiplierRangeFen f133.fineFen f133.goodsValueFen 5000000 5 15]) ∧
    ((art134AdrReportingPenalties.expected f134).coveredDirectlyByArt134 =
      if f134.entity == .drugManufacturer then .negated else .established) ∧
    ((art134AdrReportingPenalties.expected f134).overdueSuspensionOrdered =
      if f134.entity == .mah || f134.entity == .drugDistributor then
        f134.failedAdrMonitoringOrReporting.and f134.overdueNotRectified
      else .negated) ∧
    ((art134AdrReportingPenalties.expected f134).overdueFineInRange =
      match f134.entity with
      | .mah =>
        (f134.failedAdrMonitoringOrReporting.and f134.overdueNotRectified).and
          (inFineRangeFen f134.fineFen 10000000 100000000)
      | .drugDistributor | .medicalInstitution =>
        (f134.failedAdrMonitoringOrReporting.and f134.overdueNotRectified).and
          (inFineRangeFen f134.fineFen 5000000 50000000)
      | .drugManufacturer => .negated) ∧
    ((art135RecallRefusalPenalties.expected f135).mahRefusalFineInRange =
      (f135.provincialOrderIssued.and f135.mahRefusesRecall).and
        (inGoodsValueMultiplierRangeFen f135.mahFineFen f135.recallGoodsValueFen 10000000 5 10)) ∧
    ((art135RecallRefusalPenalties.expected f135).mahSeriousPersonalFineInRange =
      FactStatus.all
        [f135.provincialOrderIssued.and f135.mahRefusesRecall, f135.circumstancesSerious,
         inFineRangeFen f135.personalFineFen 2000000 20000000]) ∧
    ((art135RecallRefusalPenalties.expected f135).downstreamRefusalFineInRange =
      f135.downstreamRefusesCooperation.and (inFineRangeFen f135.downstreamFineFen 10000000 50000000)) ∧
    (art136OverseasDesigneeMahLiability.expected f136 = .negated ↔
      f136.mahIsOverseasEnterprise = .negated ∨
      f136.isDesignatedDomesticCorporateEntity = .negated ∨
      f136.failedStatutoryMahObligation = .negated) ∧
    (art137AggravatingCircumstances.expected f137 = .negated ↔
      f137.impersonationInvolvingSpecialManagedDrugs = .negated ∧
      f137.counterfeitOrSubstandardTargetingPregnantOrChildren = .negated ∧
      f137.counterfeitOrSubstandardBiologicalProduct = .negated ∧
      f137.counterfeitOrSubstandardCausedPersonalInjury = .negated ∧
      f137.recidivistAfterCounterfeitOrSubstandardSanction = .negated ∧
      f137.refusedInspectionTamperedEvidenceOrSeizedItems = .negated) ∧
    ((art138FalseInspectionReportLiability.expected f138).unitFineInRange =
      f138.issuedFalseInspectionReport.and (inFineRangeFen f138.unitFineFen 20000000 100000000)) ∧
    ((art138FalseInspectionReportLiability.expected f138).personalFineInRange =
      f138.issuedFalseInspectionReport.and (atMostFineFen f138.personalFineFen 5000000)) ∧
    ((art138FalseInspectionReportLiability.expected f138).revokeInspectionQualTriggered =
      f138.issuedFalseInspectionReport.and f138.circumstancesSerious) ∧
    ((art138FalseInspectionReportLiability.expected f138).civilCompensationTriggered =
      f138.untrueInspectionResultCausedLoss) := by
  have h134 :
      ((art134AdrReportingPenalties.expected f134).coveredDirectlyByArt134 =
        if f134.entity == .drugManufacturer then .negated else .established) ∧
      ((art134AdrReportingPenalties.expected f134).overdueSuspensionOrdered =
        if f134.entity == .mah || f134.entity == .drugDistributor then
          f134.failedAdrMonitoringOrReporting.and f134.overdueNotRectified
        else .negated) ∧
      ((art134AdrReportingPenalties.expected f134).overdueFineInRange =
        match f134.entity with
        | .mah =>
          (f134.failedAdrMonitoringOrReporting.and f134.overdueNotRectified).and
            (inFineRangeFen f134.fineFen 10000000 100000000)
        | .drugDistributor | .medicalInstitution =>
          (f134.failedAdrMonitoringOrReporting.and f134.overdueNotRectified).and
            (inFineRangeFen f134.fineFen 5000000 50000000)
        | .drugManufacturer => .negated) := by
    cases he : f134.entity <;>
      simp [art134AdrReportingPenalties, LegalModel.literal, he]
  simp [art114CriminalLiabilityEscalation, art119DrugUsingUnitCounterfeitSubstandard,
    art125TrialPackagingLabelPenalties, art126GxpViolationPenalties,
    art127SevenProceduralViolations, art128LabelInsertMinorDefectPenalty,
    art129UnlawfulProcurementPenalty, art130DistributorRecordAndDispensingPenalty,
    art131OnlinePlatformPenalty, art132ImportPortFilingPenalty,
    art133MedicalPreparationMarketSalePenalty, art135RecallRefusalPenalties,
    art136OverseasDesigneeMahLiability, art137AggravatingCircumstances,
    art138FalseInspectionReportLiability, LegalModel.literal,
    fs_all_cons_negated_iff, fs_all_nil_negated,
    fs_any_cons_established_iff, fs_any_cons_negated_iff, fs_any_nil_established, fs_any_nil_negated,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    or_assoc, h134]

end CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.EnterpriseLiabilityDisjoint
