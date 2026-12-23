import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans
import CnLaw.Semantics.Administrative.FoodSafety.GeneralAndRiskStandards
import CnLaw.Semantics.Administrative.FoodSafety.ProductionAndProcessControl
import CnLaw.Semantics.Administrative.FoodSafety.LabelsAdsAndSpecialFoods

/-!
# 《中华人民共和国食品安全法》法律责任（互斥条款）与附则（第127、129、137–147、149–154条）

2025 年 9 月 12 日修正，自 2025 年 12 月 1 日起施行（全国目录 `cn_04_052`）。
本模块严格避开开放 PR 占用的第 122–126、128、130–136 条及主分支既有第 148 条，独立覆盖第九章与第十章其余 19 条实质规则：

1. **第九章 法律责任互斥条款（第127、129、137–147、149条）**：
   - 第127条：小作坊与食品摊贩违法处罚适用省级具体管理办法；
   - 第129条：进出口四类严重违法由出入境检验检疫机构依第124条处罚，记录/审核违规依第126条处罚；
   - 第137条：风险监测评估虚假信息责任人撤职/开除及执业证书吊销；
   - 第138条：食品检验机构/人员出具虚假报告精确整数分罚款（检验费不足1万元处5万–10万元；满1万元处5–10倍，证出1万元临界点连续性）、开除后10个自然年禁业（采用 `TimePeriod.Ymd.addYearsClamped?` 并附起算日双候选解释与 `DisagreeOn` 见证）、刑罚或重大事故开除终身禁业、聘用禁业人员撤销资质及消费者连带赔偿责任；
   - 第139条：认证机构虚假认证结论精确整数分罚款（同为1万元/5–10倍/5万–10万元连续档次）、情节严重停业撤销批准文件公告、人员撤销执业资格与连带责任；
   - 第140条：虚假食品广告与违法保健食品广告依广告法处罚、广告经营发布者及虚假推荐者连带责任、直接衔接第73条第2款的违规推荐追责、虚假宣传情节严重暂停销售后仍销售处精确整数分2万–5万元罚款；
   - 第141条：编造散布虚假食安信息治安处罚及媒体行政与民事四项责任；
   - 第142–145条：县级以上地方政府（第142、143条）与食安/卫生/农业部门（第144、145条）分级处分梯度、严重后果引咎辞职及第145条须“造成不良后果”触发门槛；
   - 第146–147、149条：违法执法损害赔偿与处分、精确整数分财产不足时“民事赔偿责任优先于罚款罚金”分配规则，以及构成犯罪追究刑事责任保留。
2. **第十章 附则（第150–154条）**：
   - 第150条：法定用语界定（精确刻画“食品”排除以治疗为目的物品、“食品安全”无毒无害营养及无急/亚急/慢性危害、“食品安全事故”危害或可能危害健康）；
   - 第151–154条：转基因与食盐未作规定补充适用其他法律法规、五类特殊领域立法与监管权限分派（含铁路民航、保健食品、食品相关产品、国境口岸、军队中央军委）、国务院体制调整授权及第154条 2015-10-01 原施行日（区别于 2025-12-01 修正案施行日）。
-/

namespace CnLaw.Semantics.Administrative.FoodSafety.LiabilityAndSupplementary

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.Administrative.FoodSafety.GeneralAndRiskStandards
open CnLaw.Semantics.Administrative.FoodSafety.ProductionAndProcessControl
open CnLaw.Semantics.Administrative.FoodSafety.LabelsAdsAndSpecialFoods

/-- 检验费/认证费五倍以上十倍以下（不足一万元处五万元以上十万元以下）精确整数分罚款上下限（1元 = 100分）。 -/
@[legal_auxiliary "第138/139条费用倍数与不足1万元定额罚款精确整数分上下限计算函数"]
def feeFineBoundsFen (feeFen : Nat) : Nat × Nat :=
  if feeFen < 1000000 then (5000000, 10000000)
  else (5 * feeFen, 10 * feeFen)

/-- 精确公历自然年禁业期核验（排除起算日对应日口径）：若目标日期早于或等于满 `years` 年之日，仍处禁业期内。 -/
@[legal_auxiliary "精确公历自然年禁业期核验助手（排除起算日对应日口径）"]
def withinBanYears (decisionDate checkDate : Ymd) (years : Nat) : FactStatus :=
  if !decisionDate.valid || !checkDate.valid then .undetermined
  else if checkDate.lt decisionDate then .undetermined
  else
    match decisionDate.addYearsClamped? years with
    | none => .undetermined
    | some endDate => FactStatus.ofBool (checkDate.le endDate)

/-- 精确公历自然年禁业期核验（含起算日口径，供候选解释对照）。 -/
@[legal_auxiliary "精确公历自然年禁业期核验助手（含起算日口径，供候选解释对照）"]
def withinBanYearsInclusive (decisionDate checkDate : Ymd) (years : Nat) : FactStatus :=
  if !decisionDate.valid || !checkDate.valid then .undetermined
  else if checkDate.lt decisionDate then .undetermined
  else
    match decisionDate.addYearsInclusive? years with
    | none => .undetermined
    | some endDate => FactStatus.ofBool (checkDate.le endDate)

/-! ## 第九章 法律责任（互斥条款：第127、129、137–147、149条） -/

/-- 第127条小作坊与食品摊贩处罚适用核查输入。 -/
@[legal_model] structure Art127SmallVendorPenaltyFacts where
  isSmallWorkshopOrVendorViolation : FactStatus
  punishedPerProvincialConcreteRules : FactStatus
  deriving DecidableEq, Repr

/-- 第127条：对食品生产加工小作坊、食品摊贩等违法行为的处罚，依照省、自治区、直辖市制定的具体管理办法执行。 -/
@[legal_model] def art127SmallVendorPenaltyModel :
    LegalModel (Art127SmallVendorPenaltyFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 127) "1"
    "对食品生产加工小作坊、食品摊贩等的违法行为的处罚，依照省、自治区、直辖市制定的具体管理办法执行。").literalModel
    "小作坊和食品摊贩违法处罚须依据省级制定的具体管理办法执行。"
    "非小作坊或摊贩违法不适用本条省级转致规则。"
    (fun f => f.isSmallWorkshopOrVendorViolation.not.or f.punishedPerProvincialConcreteRules)

theorem art127_small_vendor_penalty_iff (f : Art127SmallVendorPenaltyFacts) :
    (art127SmallVendorPenaltyModel.expected f = .established ↔
      f.isSmallWorkshopOrVendorViolation = .negated ∨
      f.punishedPerProvincialConcreteRules = .established) ∧
    (art127SmallVendorPenaltyModel.expected f = .negated ↔
      f.isSmallWorkshopOrVendorViolation = .established ∧
      f.punishedPerProvincialConcreteRules = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art127SmallVendorPenaltyModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fs_or_established_iff, fs_not_established_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第129条进出口违法处罚分轨核查输入。 -/
@[legal_model] structure Art129ImportExportPenaltyFacts where
  item1FalseMaterialImportSubstandard : FactStatus
  item2NoStdOrNovelImportWithoutReview : FactStatus
  item3UnlawfulExport : FactStatus
  item4ImporterRefusedOrderedRecall : FactStatus
  para2FailedImportRecordsOrOverseasAudit : FactStatus
  deriving DecidableEq, Repr

/-- 第129条双输出：`(触发出入境机构依第124条处罚, 触发出入境机构依第126条处罚)`。 -/
@[legal_model] structure Art129ImportExportPenaltyResult where
  triggersArt124PenaltyByCiq : FactStatus
  triggersArt126PenaltyByCiq : FactStatus
  deriving DecidableEq, Repr

/-- 第129条：四类实质进出口违法由出入境检验检疫机构依第124条处罚；未建进口销售记录或境外审核制度依第126条处罚。 -/
@[legal_model] def art129ImportExportPenaltyModel :
    LegalModel (Art129ImportExportPenaltyFacts → Art129ImportExportPenaltyResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 129) "1"
    "违反本法规定，有下列情形之一的，由出入境检验检疫机构依照本法第一百二十四条的规定给予处罚：\n\n（一）提供虚假材料，进口不符合我国食品安全国家标准的食品、食品添加剂、食品相关产品；\n\n（二）进口尚无食品安全国家标准的食品，未提交所执行的标准并经国务院卫生行政部门审查，或者进口利用新的食品原料生产的食品或者进口食品添加剂新品种、食品相关产品新品种，未通过安全性评估；\n\n（三）未遵守本法的规定出口食品；\n\n（四）进口商在有关主管部门责令其依照本法规定召回进口的食品后，仍拒不召回。").literalModel
    "明确区分出入境检验检疫机构依第124条（四类重度进出口违法）与依第126条（未履行记录或境外审核制度）两条独立转致处罚轨道。"
    "仅建模第129条触发与转致路由，不涉开放 PR 占用的第124、126条实体量罚。"
    (fun f =>
      { triggersArt124PenaltyByCiq := fsAny
          [f.item1FalseMaterialImportSubstandard, f.item2NoStdOrNovelImportWithoutReview,
           f.item3UnlawfulExport, f.item4ImporterRefusedOrderedRecall]
        triggersArt126PenaltyByCiq := f.para2FailedImportRecordsOrOverseasAudit })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 129) "2"
        "违反本法规定，进口商未建立并遵守食品、食品添加剂进口和销售记录制度、境外出口商或者生产企业审核制度的，由出入境检验检疫机构依照本法第一百二十六条的规定给予处罚。")
        "第129条第2款规定未建进口销售记录或境外审核制度依第126条处罚。"])

theorem art129_import_export_penalty_iff (f : Art129ImportExportPenaltyFacts) :
    ((art129ImportExportPenaltyModel.expected f).triggersArt124PenaltyByCiq = .established ↔
      f.item1FalseMaterialImportSubstandard = .established ∨
      f.item2NoStdOrNovelImportWithoutReview = .established ∨
      f.item3UnlawfulExport = .established ∨
      f.item4ImporterRefusedOrderedRecall = .established) ∧
    ((art129ImportExportPenaltyModel.expected f).triggersArt124PenaltyByCiq = .negated ↔
      f.item1FalseMaterialImportSubstandard = .negated ∧
      f.item2NoStdOrNovelImportWithoutReview = .negated ∧
      f.item3UnlawfulExport = .negated ∧
      f.item4ImporterRefusedOrderedRecall = .negated) ∧
    ((art129ImportExportPenaltyModel.expected f).triggersArt126PenaltyByCiq = .established ↔
      f.para2FailedImportRecordsOrOverseasAudit = .established) ∧
    ((art129ImportExportPenaltyModel.expected f).triggersArt126PenaltyByCiq = .negated ↔
      f.para2FailedImportRecordsOrOverseasAudit = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art129ImportExportPenaltyModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fsAny, fs_or_established_iff, FactStatus.or_eq_negated_iff]

/-- 第137条虚假风险监测评估信息追责核查输入。 -/
@[legal_model] structure Art137FalseMonitoringFacts where
  providedFalseMonitoringOrAssessmentInfo : FactStatus
  holdsPracticeQualification : FactStatus
  deriving DecidableEq, Repr

/-- 第137条双输出：`(触发撤职/开除处分, 触发吊销执业证书)`。 -/
@[legal_model] structure Art137FalseMonitoringResult where
  triggersRemovalOrDismissal : FactStatus
  triggersCertificateRevocation : FactStatus
  deriving DecidableEq, Repr

/-- 第137条：技术机构、技术人员提供虚假监测或评估信息的，依法撤职、开除处分；有执业资格的吊销执业证书。 -/
@[legal_model] def art137FalseMonitoringModel :
    LegalModel (Art137FalseMonitoringFacts → Art137FalseMonitoringResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 137) "1"
    "违反本法规定，承担食品安全风险监测、风险评估工作的技术机构、技术人员提供虚假监测、评估信息的，依法对技术机构直接负责的主管人员和技术人员给予撤职、开除处分；有执业资格的，由授予其资格的主管部门吊销执业证书。").literalModel
    "提供虚假监测或评估信息即触发直接负责主管人员与技术人员撤职、开除处分；具备执业资格者另行触发吊销执业证书。"
    "无执业资格人员仅触发处分而不触发吊销证书。"
    (fun f =>
      { triggersRemovalOrDismissal := f.providedFalseMonitoringOrAssessmentInfo
        triggersCertificateRevocation :=
          f.providedFalseMonitoringOrAssessmentInfo.and f.holdsPracticeQualification })

theorem art137_false_monitoring_iff (f : Art137FalseMonitoringFacts) :
    ((art137FalseMonitoringModel.expected f).triggersRemovalOrDismissal = .established ↔
      f.providedFalseMonitoringOrAssessmentInfo = .established) ∧
    ((art137FalseMonitoringModel.expected f).triggersRemovalOrDismissal = .negated ↔
      f.providedFalseMonitoringOrAssessmentInfo = .negated) ∧
    ((art137FalseMonitoringModel.expected f).triggersCertificateRevocation = .established ↔
      f.providedFalseMonitoringOrAssessmentInfo = .established ∧
      f.holdsPracticeQualification = .established) ∧
    ((art137FalseMonitoringModel.expected f).triggersCertificateRevocation = .negated ↔
      f.providedFalseMonitoringOrAssessmentInfo = .negated ∨
      f.holdsPracticeQualification = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art137FalseMonitoringModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第138条食品检验机构与人员虚假检验报告法律责任核查输入（精确整数分罚款 + 精确10年公历禁业 + 终身禁业 + 连带责任）。 -/
@[legal_model] structure Art138FalseTestReportFacts where
  issuedFalseTestReport : FactStatus
  inspectionFeeFen : Nat
  proposedFineFen : Nat
  causedMajorFoodSafetyAccident : FactStatus
  receivedDismissalPenalty : FactStatus
  dismissalDate : Ymd
  employmentCheckDate : Ymd
  receivedCriminalPenaltyForFoodSafety : FactStatus
  agencyHiredBannedStaff : FactStatus
  harmedConsumerLawfulRights : FactStatus
  deriving DecidableEq, Repr

/-- 第138条六输出：`(罚款落入法定精确分档区间, 强制开除处分, 10个自然年禁业期内, 终身禁业, 聘用禁业人员触发撤销机构资质, 与生产经营者承担连带责任)`。 -/
@[legal_model] structure Art138FalseTestReportResult where
  fineInStatutoryRange : FactStatus
  mandatoryDismissal : FactStatus
  underTenYearBan : FactStatus
  underLifetimeBan : FactStatus
  agencyRevokedForHiringBanned : FactStatus
  jointCivilLiability : FactStatus
  deriving DecidableEq, Repr

/-- 第138条：虚假检验报告撤销资质、没收费用并处5–10倍罚款（不足1万元处5万–10万元）；致重大事故必开除；开除10年禁业；刑罚或致重大事故开除终身禁业；聘用禁业者撤销资质；害消费者权益连带赔偿。 -/
@[legal_model] def art138FalseTestReportModel :
    LegalModel (Art138FalseTestReportFacts → Art138FalseTestReportResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 138) "1"
    "违反本法规定，食品检验机构、食品检验人员出具虚假检验报告的，由授予其资质的主管部门或者机构撤销该食品检验机构的检验资质，没收所收取的检验费用，并处检验费用五倍以上十倍以下罚款，检验费用不足一万元的，并处五万元以上十万元以下罚款；依法对食品检验机构直接负责的主管人员和食品检验人员给予撤职或者开除处分；导致发生重大食品安全事故的，对直接负责的主管人员和食品检验人员给予开除处分。").literalModel
    "以精确整数分计算检验费5–10倍与不足1万元（1000000分）处5万–10万元罚款区间，以精确公历 `addYearsClamped? 10` 刻画开除后10年禁业，区分终身禁业、聘用禁业人员撤销资质及消费者连带责任。"
    "金额单位全部采用精确整数分（1元 = 100分），10年禁业期严禁固定3650天近似。"
    (fun f =>
      let (lo, hi) := feeFineBoundsFen f.inspectionFeeFen
      let fineOk := f.issuedFalseTestReport.and
        (FactStatus.ofBool (decide (lo ≤ f.proposedFineFen ∧ f.proposedFineFen ≤ hi)))
      let tenYr := f.receivedDismissalPenalty.and
        (withinBanYears f.dismissalDate f.employmentCheckDate 10)
      let lifeBan := f.receivedCriminalPenaltyForFoodSafety.or
        (FactStatus.all [f.issuedFalseTestReport, f.causedMajorFoodSafetyAccident, f.receivedDismissalPenalty])
      { fineInStatutoryRange := fineOk
        mandatoryDismissal := f.issuedFalseTestReport.and f.causedMajorFoodSafetyAccident
        underTenYearBan := tenYr
        underLifetimeBan := lifeBan
        agencyRevokedForHiringBanned := f.agencyHiredBannedStaff
        jointCivilLiability := f.issuedFalseTestReport.and f.harmedConsumerLawfulRights })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 138) "2"
        "违反本法规定，受到开除处分的食品检验机构人员，自处分决定作出之日起十年内不得从事食品检验工作；因食品安全违法行为受到刑事处罚或者因出具虚假检验报告导致发生重大食品安全事故受到开除处分的食品检验机构人员，终身不得从事食品检验工作。食品检验机构聘用不得从事食品检验工作的人员的，由授予其资质的主管部门或者机构撤销该食品检验机构的检验资质。")
        "第138条第2款规定10年禁业、终身禁业及聘用禁业人员撤销资质。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 138) "3"
        "食品检验机构出具虚假检验报告，使消费者的合法权益受到损害的，应当与食品生产经营者承担连带责任。")
        "第138条第3款规定对消费者合法权益损害承担连带责任。"])

theorem art138_false_test_report_iff (f : Art138FalseTestReportFacts) :
    ((art138FalseTestReportModel.expected f).fineInStatutoryRange = .established ↔
      f.issuedFalseTestReport = .established ∧
      (feeFineBoundsFen f.inspectionFeeFen).1 ≤ f.proposedFineFen ∧
      f.proposedFineFen ≤ (feeFineBoundsFen f.inspectionFeeFen).2) ∧
    ((art138FalseTestReportModel.expected f).fineInStatutoryRange = .negated ↔
      f.issuedFalseTestReport = .negated ∨
      ¬ ((feeFineBoundsFen f.inspectionFeeFen).1 ≤ f.proposedFineFen ∧
         f.proposedFineFen ≤ (feeFineBoundsFen f.inspectionFeeFen).2)) ∧
    ((art138FalseTestReportModel.expected f).mandatoryDismissal = .established ↔
      f.issuedFalseTestReport = .established ∧ f.causedMajorFoodSafetyAccident = .established) ∧
    ((art138FalseTestReportModel.expected f).mandatoryDismissal = .negated ↔
      f.issuedFalseTestReport = .negated ∨ f.causedMajorFoodSafetyAccident = .negated) ∧
    ((art138FalseTestReportModel.expected f).underTenYearBan = .established ↔
      f.receivedDismissalPenalty = .established ∧
      f.dismissalDate.valid = true ∧ f.employmentCheckDate.valid = true ∧
      f.employmentCheckDate.lt f.dismissalDate = false ∧
      ∃ d, f.dismissalDate.addYearsClamped? 10 = some d ∧ f.employmentCheckDate.le d = true) ∧
    ((art138FalseTestReportModel.expected f).underTenYearBan = .negated ↔
      f.receivedDismissalPenalty = .negated ∨
      (f.dismissalDate.valid = true ∧ f.employmentCheckDate.valid = true ∧
       f.employmentCheckDate.lt f.dismissalDate = false ∧
       ∃ d, f.dismissalDate.addYearsClamped? 10 = some d ∧ f.employmentCheckDate.le d = false)) ∧
    ((art138FalseTestReportModel.expected f).underLifetimeBan = .established ↔
      f.receivedCriminalPenaltyForFoodSafety = .established ∨
      (f.issuedFalseTestReport = .established ∧ f.causedMajorFoodSafetyAccident = .established ∧
       f.receivedDismissalPenalty = .established)) ∧
    ((art138FalseTestReportModel.expected f).underLifetimeBan = .negated ↔
      f.receivedCriminalPenaltyForFoodSafety = .negated ∧
      (f.issuedFalseTestReport = .negated ∨ f.causedMajorFoodSafetyAccident = .negated ∨
       f.receivedDismissalPenalty = .negated)) ∧
    ((art138FalseTestReportModel.expected f).agencyRevokedForHiringBanned = .established ↔
      f.agencyHiredBannedStaff = .established) ∧
    ((art138FalseTestReportModel.expected f).agencyRevokedForHiringBanned = .negated ↔
      f.agencyHiredBannedStaff = .negated) ∧
    ((art138FalseTestReportModel.expected f).jointCivilLiability = .established ↔
      f.issuedFalseTestReport = .established ∧ f.harmedConsumerLawfulRights = .established) ∧
    ((art138FalseTestReportModel.expected f).jointCivilLiability = .negated ↔
      f.issuedFalseTestReport = .negated ∨ f.harmedConsumerLawfulRights = .negated) := by
  rcases f with ⟨rep, fee, fine, maj, dis, dDate, cDate, crim, hire, harm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [art138FalseTestReportModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.and_eq_established_iff, fs_ofBool_established_iff]
  · simp [art138FalseTestReportModel, LawSource.SourceText.literalModel, LegalModel.literal,
      fs_and_negated_iff, fs_ofBool_negated_iff]
  · simp [art138FalseTestReportModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.and_eq_established_iff]
  · simp [art138FalseTestReportModel, LawSource.SourceText.literalModel, LegalModel.literal,
      fs_and_negated_iff]
  · simp only [art138FalseTestReportModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.and_eq_established_iff, withinBanYears]
    cases hv1 : dDate.valid <;> cases hv2 : cDate.valid <;> cases hlt : cDate.lt dDate
    all_goals try simp
    cases hy : dDate.addYearsClamped? 10 <;> simp [fs_ofBool_established_iff]
  · simp only [art138FalseTestReportModel, LawSource.SourceText.literalModel, LegalModel.literal,
      fs_and_negated_iff, withinBanYears]
    cases hv1 : dDate.valid <;> cases hv2 : cDate.valid <;> cases hlt : cDate.lt dDate
    all_goals try simp
    cases hy : dDate.addYearsClamped? 10 <;> simp [fs_ofBool_negated_iff]
  · simp [art138FalseTestReportModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, fs_or_established_iff, FactStatus.and_eq_established_iff]
  · simp [art138FalseTestReportModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.or_eq_negated_iff, fs_and_negated_iff]
  · simp [art138FalseTestReportModel, LawSource.SourceText.literalModel, LegalModel.literal]
  · simp [art138FalseTestReportModel, LawSource.SourceText.literalModel, LegalModel.literal]
  · simp [art138FalseTestReportModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.and_eq_established_iff]
  · simp [art138FalseTestReportModel, LawSource.SourceText.literalModel, LegalModel.literal,
      fs_and_negated_iff]

/-- 第138/139条检验费/认证费罚款精确整数分档次模型。 -/
@[legal_model] def art138FeeBoundsModel : LegalModel (Nat → Nat × Nat) :=
  art138FalseTestReportModel.withExpected feeFineBoundsFen

/-- 第138/139条1万元（1000000分）临界点罚款区间精确分档、连续且单调不降定理。 -/
theorem art138_139_fee_threshold_continuous_and_monotone (fee1 fee2 : Nat) (h : fee1 ≤ fee2) :
    (fee1 < 1000000 → art138FeeBoundsModel.expected fee1 = (5000000, 10000000)) ∧
    (1000000 ≤ fee1 → art138FeeBoundsModel.expected fee1 = (5 * fee1, 10 * fee1)) ∧
    art138FeeBoundsModel.expected 999999 = (5000000, 10000000) ∧
    art138FeeBoundsModel.expected 1000000 = (5000000, 10000000) ∧
    (art138FeeBoundsModel.expected fee1).1 ≤ (art138FeeBoundsModel.expected fee2).1 ∧
    (art138FeeBoundsModel.expected fee1).2 ≤ (art138FeeBoundsModel.expected fee2).2 := by
  refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
  · intro hlt
    simp [art138FeeBoundsModel, LegalModel.withExpected, feeFineBoundsFen, hlt]
  · intro hge
    have hnot : ¬ fee1 < 1000000 := by omega
    simp [art138FeeBoundsModel, LegalModel.withExpected, feeFineBoundsFen, hnot]
  · unfold art138FeeBoundsModel LegalModel.withExpected feeFineBoundsFen
    dsimp
    split <;> split <;> omega
  · unfold art138FeeBoundsModel LegalModel.withExpected feeFineBoundsFen
    dsimp
    split <;> split <;> omega

/-- 第138条第2款“自处分决定作出之日起十年内”候选解释一：排除起算日对应日口径（`Ymd.addYearsClamped? 10`）。 -/
@[legal_model] def art138BanExcludedCandidate : Candidate (Ymd × Ymd) where
  id := "food_safety_art138_10years_start_excluded"
  provisionId := "cn_04_052#art138"
  methods := [.systematic]
  basis := { kind := .statutoryText, sourceTitle := "食品安全法第138条第2款排除起算日对应日口径", effectiveDate := some 20251201 }
  status := .unverified
  applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.2.lt p.1 = false
  holds := fun p => withinBanYears p.1 p.2 10 = .established

/-- 第138条第2款“自处分决定作出之日起十年内”候选解释二：计入起算日字面口径（`Ymd.addYearsInclusive? 10`）。 -/
@[legal_model] def art138BanIncludedCandidate : Candidate (Ymd × Ymd) where
  id := "food_safety_art138_10years_start_included"
  provisionId := "cn_04_052#art138"
  methods := [.literal]
  basis := { kind := .statutoryText, sourceTitle := "食品安全法第138条第2款含起算日字面口径", effectiveDate := some 20251201 }
  status := .unverified
  applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.2.lt p.1 = false
  holds := fun p => withinBanYearsInclusive p.1 p.2 10 = .established

@[legal_model] def art138BanCandidatesModel : LegalModel (Candidate (Ymd × Ymd) × Candidate (Ymd × Ymd)) :=
  art138FalseTestReportModel.withExpected (art138BanExcludedCandidate, art138BanIncludedCandidate)

theorem art138_ban_disagree_domain_iff (decD chkD : Ymd)
    (hd : decD.valid = true) (hc : chkD.valid = true) (hlt : chkD.lt decD = false) :
    (art138BanExcludedCandidate.holds (decD, chkD) ∧ ¬ art138BanIncludedCandidate.holds (decD, chkD)) ↔
      (∃ dEx dIn, decD.addYearsClamped? 10 = some dEx ∧ decD.addYearsInclusive? 10 = some dIn ∧
        chkD.le dEx = true ∧ chkD.le dIn = false) := by
  have hInNe : decD.addYearsInclusive? 10 ≠ none := by
    unfold Ymd.addYearsInclusive? Ymd.addMonthsInclusive?
    simp [hd]
    split <;> simp
  simp only [art138BanExcludedCandidate, art138BanIncludedCandidate,
    withinBanYears, withinBanYearsInclusive, hd, hc, hlt]
  cases hEx : decD.addYearsClamped? 10 <;> cases hIn : decD.addYearsInclusive? 10
  · exact absurd hIn hInNe
  · simp [fs_ofBool_established_iff]
  · exact absurd hIn hInNe
  · simp [fs_ofBool_established_iff]

theorem art138_ban_disagreeOn :
    DisagreeOn (fun p : Ymd × Ymd => p.1.valid = true ∧ p.2.valid = true ∧ p.2.lt p.1 = false)
      art138BanExcludedCandidate.holds art138BanIncludedCandidate.holds := by
  refine ⟨({ year := 2026, month := 1, day := 10 }, { year := 2036, month := 1, day := 10 }), ?_, ?_⟩
  · decide
  · left
    simp only [art138BanExcludedCandidate, art138BanIncludedCandidate]
    constructor <;> decide

/-- 第139条认证机构出具虚假认证结论法律责任核查输入。 -/
@[legal_model] structure Art139FalseCertificationFacts where
  issuedFalseCertification : FactStatus
  certificationFeeFen : Nat
  proposedFineFen : Nat
  circumstancesSerious : FactStatus
  harmedConsumerLawfulRights : FactStatus
  deriving DecidableEq, Repr

/-- 第139条四输出：`(罚款落入精确分档区间, 情节严重责令停业直至撤销批准文件并公告, 责任人员撤销执业资格, 与生产经营者连带赔偿)`。 -/
@[legal_model] structure Art139FalseCertificationResult where
  fineInStatutoryRange : FactStatus
  severeSuspensionOrRevocation : FactStatus
  staffQualificationRevoked : FactStatus
  jointCivilLiability : FactStatus
  deriving DecidableEq, Repr

/-- 第139条：认证机构出具虚假认证结论没收费用并处5–10倍罚款（不足1万元处5万–10万元）；情节严重停业直至撤销批准文件公告；撤销责任人员执业资格；损害消费者权益连带赔偿。 -/
@[legal_model] def art139FalseCertificationModel :
    LegalModel (Art139FalseCertificationFacts → Art139FalseCertificationResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 139) "1"
    "违反本法规定，认证机构出具虚假认证结论，由认证认可监督管理部门没收所收取的认证费用，并处认证费用五倍以上十倍以下罚款，认证费用不足一万元的，并处五万元以上十万元以下罚款；情节严重的，责令停业，直至撤销认证机构批准文件，并向社会公布；对直接负责的主管人员和负有直接责任的认证人员，撤销其执业资格。").literalModel
    "认证机构虚假认证适用精确整数分5–10倍/5万–10万元罚款档次、撤销责任人员执业资格；情节严重升级至停业/撤销批准文件并公告；损害消费者合法权益的承担连带责任。"
    "与第138条共用精确整数分 `feeFineBoundsFen` 档次函数。"
    (fun f =>
      let (lo, hi) := feeFineBoundsFen f.certificationFeeFen
      { fineInStatutoryRange := f.issuedFalseCertification.and
          (FactStatus.ofBool (decide (lo ≤ f.proposedFineFen ∧ f.proposedFineFen ≤ hi)))
        severeSuspensionOrRevocation := f.issuedFalseCertification.and f.circumstancesSerious
        staffQualificationRevoked := f.issuedFalseCertification
        jointCivilLiability := f.issuedFalseCertification.and f.harmedConsumerLawfulRights })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 139) "2"
        "认证机构出具虚假认证结论，使消费者的合法权益受到损害的，应当与食品生产经营者承担连带责任。")
        "第139条第2款规定损害消费者合法权益连带责任。"])

theorem art139_false_certification_iff (f : Art139FalseCertificationFacts) :
    ((art139FalseCertificationModel.expected f).fineInStatutoryRange = .established ↔
      f.issuedFalseCertification = .established ∧
      (feeFineBoundsFen f.certificationFeeFen).1 ≤ f.proposedFineFen ∧
      f.proposedFineFen ≤ (feeFineBoundsFen f.certificationFeeFen).2) ∧
    ((art139FalseCertificationModel.expected f).fineInStatutoryRange = .negated ↔
      f.issuedFalseCertification = .negated ∨
      ¬ ((feeFineBoundsFen f.certificationFeeFen).1 ≤ f.proposedFineFen ∧
         f.proposedFineFen ≤ (feeFineBoundsFen f.certificationFeeFen).2)) ∧
    ((art139FalseCertificationModel.expected f).severeSuspensionOrRevocation = .established ↔
      f.issuedFalseCertification = .established ∧ f.circumstancesSerious = .established) ∧
    ((art139FalseCertificationModel.expected f).severeSuspensionOrRevocation = .negated ↔
      f.issuedFalseCertification = .negated ∨ f.circumstancesSerious = .negated) ∧
    ((art139FalseCertificationModel.expected f).staffQualificationRevoked = .established ↔
      f.issuedFalseCertification = .established) ∧
    ((art139FalseCertificationModel.expected f).staffQualificationRevoked = .negated ↔
      f.issuedFalseCertification = .negated) ∧
    ((art139FalseCertificationModel.expected f).jointCivilLiability = .established ↔
      f.issuedFalseCertification = .established ∧ f.harmedConsumerLawfulRights = .established) ∧
    ((art139FalseCertificationModel.expected f).jointCivilLiability = .negated ↔
      f.issuedFalseCertification = .negated ∨ f.harmedConsumerLawfulRights = .negated) := by
  rcases f with ⟨a, fee, fine, s, h⟩
  simp [art139FalseCertificationModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_negated_iff,
    fs_ofBool_established_iff, fs_ofBool_negated_iff]

/-- 第140条虚假食品广告、违规推荐与暂停销售后仍销售责任核查输入（直接衔接第73条第2款）。 -/
@[legal_model] structure Art140FoodAdLiabilityFacts where
  falseFoodAdOrUnapprovedHealthAd : FactStatus
  adOperatorOrEndorserInFalsePromo : FactStatus
  harmedConsumerLawfulRights : FactStatus
  art73Facts : Art73FoodAdvertisingFacts
  recommendationViolationSerious : FactStatus
  falsePromoSeriousSuspendedByProvince : FactStatus
  continuedSellingAfterSuspension : FactStatus
  proposedContinuedSaleFineFen : Nat
  deriving DecidableEq, Repr

/-- 第140条五输出：`(依广告法处罚, 广告经营发布者及虚假推荐者连带责任, 第4款违规推荐处分触发, 第4款情节严重开除触发, 暂停销售后仍销售精确2万–5万元分档罚款合法)`。 -/
@[legal_model] structure Art140FoodAdLiabilityResult where
  triggersAdLawPenalty : FactStatus
  jointCivilLiability : FactStatus
  triggersUnlawfulRecPenalty : FactStatus
  triggersUnlawfulRecDismissal : FactStatus
  continuedSaleFineInRange : FactStatus
  deriving DecidableEq, Repr

/-- 第140条：虚假/违法保健食品广告依广告法处罚；广告经营发布者与虚假推荐者连带责任；违规推荐直接衔接第73条第2款没收所得及处分；暂停销售后仍销售处2万–5万元罚款。 -/
@[legal_model] def art140FoodAdLiabilityModel :
    LegalModel (Art140FoodAdLiabilityFacts → Art140FoodAdLiabilityResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 140) "5"
    "对食品作虚假宣传且情节严重的，由省级以上人民政府食品安全监督管理部门决定暂停销售该食品，并向社会公布；仍然销售该食品的，由县级以上人民政府食品安全监督管理部门没收违法所得和违法销售的食品，并处二万元以上五万元以下罚款。").literalModel
    "整合第140条五款：虚假及违法保健食品广告依广告法追责、广告主外主体连带责任、直接以第73条第2款违规推荐否定结果驱动第4款处分梯度，以及暂停销售后仍销售精确整数分2000000–5000000分（2万–5万元）罚款区间。"
    "第4款违规推荐直接调用 `(art73FoodAdvertisingModel.expected f.art73Facts).recommendationCompliant.not`。"
    (fun f =>
      let recViolated := (art73FoodAdvertisingModel.expected f.art73Facts).recommendationCompliant.not
      let contViol := f.falsePromoSeriousSuspendedByProvince.and f.continuedSellingAfterSuspension
      { triggersAdLawPenalty := f.falseFoodAdOrUnapprovedHealthAd
        jointCivilLiability := f.adOperatorOrEndorserInFalsePromo.and f.harmedConsumerLawfulRights
        triggersUnlawfulRecPenalty := recViolated
        triggersUnlawfulRecDismissal := recViolated.and f.recommendationViolationSerious
        continuedSaleFineInRange := contViol.and
          (FactStatus.ofBool (decide (2000000 ≤ f.proposedContinuedSaleFineFen ∧
            f.proposedContinuedSaleFineFen ≤ 5000000))) })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 140) "1"
        "违反本法规定，在广告中对食品作虚假宣传，欺骗消费者，或者发布未取得批准文件、广告内容与批准文件不一致的保健食品广告的，依照《中华人民共和国广告法》的规定给予处罚。")
        "第140条第1款规定依广告法处罚。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 140) "2"
        "广告经营者、发布者设计、制作、发布虚假食品广告，使消费者的合法权益受到损害的，应当与食品生产经营者承担连带责任。")
        "第140条第2款规定广告经营者、发布者连带责任。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 140) "3"
        "社会团体或者其他组织、个人在虚假广告或者其他虚假宣传中向消费者推荐食品，使消费者的合法权益受到损害的，应当与食品生产经营者承担连带责任。")
        "第140条第3款规定虚假宣传推荐者连带责任。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 140) "4"
        "违反本法规定，食品安全监督管理等部门、食品检验机构、食品行业协会以广告或者其他形式向消费者推荐食品，消费者组织以收取费用或者其他牟取利益的方式向消费者推荐食品的，由有关主管部门没收违法所得，依法对直接负责的主管人员和其他直接责任人员给予记大过、降级或者撤职处分；情节严重的，给予开除处分。")
        "第140条第4款规定衔接第73条第2款的违规推荐追责。"])

theorem art140_food_ad_liability_iff (f : Art140FoodAdLiabilityFacts) :
    ((art140FoodAdLiabilityModel.expected f).triggersAdLawPenalty = .established ↔
      f.falseFoodAdOrUnapprovedHealthAd = .established) ∧
    ((art140FoodAdLiabilityModel.expected f).triggersAdLawPenalty = .negated ↔
      f.falseFoodAdOrUnapprovedHealthAd = .negated) ∧
    ((art140FoodAdLiabilityModel.expected f).jointCivilLiability = .established ↔
      f.adOperatorOrEndorserInFalsePromo = .established ∧
      f.harmedConsumerLawfulRights = .established) ∧
    ((art140FoodAdLiabilityModel.expected f).jointCivilLiability = .negated ↔
      f.adOperatorOrEndorserInFalsePromo = .negated ∨
      f.harmedConsumerLawfulRights = .negated) ∧
    ((art140FoodAdLiabilityModel.expected f).triggersUnlawfulRecPenalty = .established ↔
      (art73FoodAdvertisingModel.expected f.art73Facts).recommendationCompliant = .negated) ∧
    ((art140FoodAdLiabilityModel.expected f).triggersUnlawfulRecPenalty = .negated ↔
      (art73FoodAdvertisingModel.expected f.art73Facts).recommendationCompliant = .established) ∧
    ((art140FoodAdLiabilityModel.expected f).triggersUnlawfulRecDismissal = .established ↔
      (art73FoodAdvertisingModel.expected f.art73Facts).recommendationCompliant = .negated ∧
      f.recommendationViolationSerious = .established) ∧
    ((art140FoodAdLiabilityModel.expected f).triggersUnlawfulRecDismissal = .negated ↔
      (art73FoodAdvertisingModel.expected f.art73Facts).recommendationCompliant = .established ∨
      f.recommendationViolationSerious = .negated) ∧
    ((art140FoodAdLiabilityModel.expected f).continuedSaleFineInRange = .established ↔
      f.falsePromoSeriousSuspendedByProvince = .established ∧
      f.continuedSellingAfterSuspension = .established ∧
      2000000 ≤ f.proposedContinuedSaleFineFen ∧ f.proposedContinuedSaleFineFen ≤ 5000000) ∧
    ((art140FoodAdLiabilityModel.expected f).continuedSaleFineInRange = .negated ↔
      f.falsePromoSeriousSuspendedByProvince = .negated ∨
      f.continuedSellingAfterSuspension = .negated ∨
      ¬ (2000000 ≤ f.proposedContinuedSaleFineFen ∧ f.proposedContinuedSaleFineFen ≤ 5000000)) := by
  rcases f with ⟨a, b, c, a73, s, susp, cont, fine⟩
  simp [art140FoodAdLiabilityModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_not_established_iff, fs_and_negated_iff,
    fs_not_negated_iff, fs_ofBool_established_iff, fs_ofBool_negated_iff, and_assoc, or_assoc]

/-- 第141条编造散布虚假食品安全信息法律责任核查输入。 -/
@[legal_model] structure Art141FalseInfoLiabilityFacts where
  fabricatedOrSpreadFalseInfo : FactStatus
  constitutesPublicSecurityViolation : FactStatus
  isMediaOutlet : FactStatus
  harmedLawfulRightsOfOthers : FactStatus
  deriving DecidableEq, Repr

/-- 第141条三输出：`(触发公安机关治安管理处罚, 触发媒体行政处罚与人员处分, 触发媒体消除影响恢复名誉赔偿赔礼道歉民事责任)`。 -/
@[legal_model] structure Art141FalseInfoLiabilityResult where
  triggersPublicSecurityPenalty : FactStatus
  triggersMediaAdminPenalty : FactStatus
  triggersMediaCivilLiability : FactStatus
  deriving DecidableEq, Repr

/-- 第141条：编造散布虚假信息构成违反治安管理由公安处罚；媒体编造散布由主管部门处罚处分，损害合法权益承担民事责任。 -/
@[legal_model] def art141FalseInfoLiabilityModel :
    LegalModel (Art141FalseInfoLiabilityFacts → Art141FalseInfoLiabilityResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 141) "2"
    "媒体编造、散布虚假食品安全信息的，由有关主管部门依法给予处罚，并对直接负责的主管人员和其他直接责任人员给予处分；使公民、法人或者其他组织的合法权益受到损害的，依法承担消除影响、恢复名誉、赔偿损失、赔礼道歉等民事责任。").literalModel
    "编造散布虚假食安信息构成违反治安管理的由公安机关治安处罚；媒体实施该行为触发行政处罚与人员处分，且造成合法权益损害时另负消除影响、恢复名誉、赔偿损失、赔礼道歉等民事责任。"
    "三项责任路径分别独立判定。"
    (fun f =>
      let mediaAct := f.fabricatedOrSpreadFalseInfo.and f.isMediaOutlet
      { triggersPublicSecurityPenalty :=
          f.fabricatedOrSpreadFalseInfo.and f.constitutesPublicSecurityViolation
        triggersMediaAdminPenalty := mediaAct
        triggersMediaCivilLiability := mediaAct.and f.harmedLawfulRightsOfOthers })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 141) "1"
        "违反本法规定，编造、散布虚假食品安全信息，构成违反治安管理行为的，由公安机关依法给予治安管理处罚。")
        "第141条第1款规定构成违反治安管理由公安机关处罚。"])

theorem art141_false_info_liability_iff (f : Art141FalseInfoLiabilityFacts) :
    ((art141FalseInfoLiabilityModel.expected f).triggersPublicSecurityPenalty = .established ↔
      f.fabricatedOrSpreadFalseInfo = .established ∧
      f.constitutesPublicSecurityViolation = .established) ∧
    ((art141FalseInfoLiabilityModel.expected f).triggersPublicSecurityPenalty = .negated ↔
      f.fabricatedOrSpreadFalseInfo = .negated ∨
      f.constitutesPublicSecurityViolation = .negated) ∧
    ((art141FalseInfoLiabilityModel.expected f).triggersMediaAdminPenalty = .established ↔
      f.fabricatedOrSpreadFalseInfo = .established ∧ f.isMediaOutlet = .established) ∧
    ((art141FalseInfoLiabilityModel.expected f).triggersMediaAdminPenalty = .negated ↔
      f.fabricatedOrSpreadFalseInfo = .negated ∨ f.isMediaOutlet = .negated) ∧
    ((art141FalseInfoLiabilityModel.expected f).triggersMediaCivilLiability = .established ↔
      f.fabricatedOrSpreadFalseInfo = .established ∧ f.isMediaOutlet = .established ∧
      f.harmedLawfulRightsOfOthers = .established) ∧
    ((art141FalseInfoLiabilityModel.expected f).triggersMediaCivilLiability = .negated ↔
      f.fabricatedOrSpreadFalseInfo = .negated ∨ f.isMediaOutlet = .negated ∨
      f.harmedLawfulRightsOfOthers = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art141FalseInfoLiabilityModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_negated_iff, and_assoc, or_assoc]

/-- 第142条县级以上地方政府四项严重失职追责核查输入。 -/
@[legal_model] structure Art142LocalGovtSevereFacts where
  item1UntimelyAccidentCoordWithLoss : FactStatus
  item2UntimelyRegionalRectificationWithLoss : FactStatus
  item3ConcealedFalsifiedDelayedReport : FactStatus
  item4EspeciallyMajorOrConsecutiveMajorAccidents : FactStatus
  circumstancesHeavier : FactStatus
  circumstancesSerious : FactStatus
  causedSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第142条四输出：`(触发记大过基准处分, 触发降级或撤职, 触发开除, 触发主要负责人引咎辞职)`。 -/
@[legal_model] structure Art142LocalGovtSevereResult where
  triggersMajorDemerit : FactStatus
  triggersDemotionOrRemoval : FactStatus
  triggersDismissal : FactStatus
  triggersPrincipalResignation : FactStatus
  deriving DecidableEq, Repr

/-- 第142条：县级以上地方政府四项严重失职按情节给予记大过/降级撤职/开除处分，造成严重后果的主要负责人还应当引咎辞职。 -/
@[legal_model] def art142LocalGovtSevereModel :
    LegalModel (Art142LocalGovtSevereFacts → Art142LocalGovtSevereResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 142) "1"
    "违反本法规定，县级以上地方人民政府有下列行为之一的，对直接负责的主管人员和其他直接责任人员给予记大过处分；情节较重的，给予降级或者撤职处分；情节严重的，给予开除处分；造成严重后果的，其主要负责人还应当引咎辞职：\n\n（一）对发生在本行政区域内的食品安全事故，未及时组织协调有关部门开展有效处置，造成不良影响或者损失；\n\n（二）对本行政区域内涉及多环节的区域性食品安全问题，未及时组织整治，造成不良影响或者损失；\n\n（三）隐瞒、谎报、缓报食品安全事故；\n\n（四）本行政区域内发生特别重大食品安全事故，或者连续发生重大食品安全事故。").literalModel
    "四项失职情形任一成立即触发记大过处分，并随情节较重（降级或撤职）、情节严重（开除）及造成严重后果（主要负责人引咎辞职）逐级叠加。"
    "准确锁定四项触发与四级处分/引咎辞职对应关系。"
    (fun f =>
      let act := fsAny
        [f.item1UntimelyAccidentCoordWithLoss, f.item2UntimelyRegionalRectificationWithLoss,
         f.item3ConcealedFalsifiedDelayedReport, f.item4EspeciallyMajorOrConsecutiveMajorAccidents]
      { triggersMajorDemerit := act
        triggersDemotionOrRemoval := act.and f.circumstancesHeavier
        triggersDismissal := act.and f.circumstancesSerious
        triggersPrincipalResignation := act.and f.causedSeriousConsequences })

theorem art142_local_govt_severe_iff (f : Art142LocalGovtSevereFacts) :
    ((art142LocalGovtSevereModel.expected f).triggersMajorDemerit = .established ↔
      f.item1UntimelyAccidentCoordWithLoss = .established ∨
      f.item2UntimelyRegionalRectificationWithLoss = .established ∨
      f.item3ConcealedFalsifiedDelayedReport = .established ∨
      f.item4EspeciallyMajorOrConsecutiveMajorAccidents = .established) ∧
    ((art142LocalGovtSevereModel.expected f).triggersMajorDemerit = .negated ↔
      f.item1UntimelyAccidentCoordWithLoss = .negated ∧
      f.item2UntimelyRegionalRectificationWithLoss = .negated ∧
      f.item3ConcealedFalsifiedDelayedReport = .negated ∧
      f.item4EspeciallyMajorOrConsecutiveMajorAccidents = .negated) ∧
    ((art142LocalGovtSevereModel.expected f).triggersDemotionOrRemoval = .established ↔
      (f.item1UntimelyAccidentCoordWithLoss = .established ∨
       f.item2UntimelyRegionalRectificationWithLoss = .established ∨
       f.item3ConcealedFalsifiedDelayedReport = .established ∨
       f.item4EspeciallyMajorOrConsecutiveMajorAccidents = .established) ∧
      f.circumstancesHeavier = .established) ∧
    ((art142LocalGovtSevereModel.expected f).triggersDemotionOrRemoval = .negated ↔
      (f.item1UntimelyAccidentCoordWithLoss = .negated ∧
       f.item2UntimelyRegionalRectificationWithLoss = .negated ∧
       f.item3ConcealedFalsifiedDelayedReport = .negated ∧
       f.item4EspeciallyMajorOrConsecutiveMajorAccidents = .negated) ∨
      f.circumstancesHeavier = .negated) ∧
    ((art142LocalGovtSevereModel.expected f).triggersDismissal = .established ↔
      (f.item1UntimelyAccidentCoordWithLoss = .established ∨
       f.item2UntimelyRegionalRectificationWithLoss = .established ∨
       f.item3ConcealedFalsifiedDelayedReport = .established ∨
       f.item4EspeciallyMajorOrConsecutiveMajorAccidents = .established) ∧
      f.circumstancesSerious = .established) ∧
    ((art142LocalGovtSevereModel.expected f).triggersDismissal = .negated ↔
      (f.item1UntimelyAccidentCoordWithLoss = .negated ∧
       f.item2UntimelyRegionalRectificationWithLoss = .negated ∧
       f.item3ConcealedFalsifiedDelayedReport = .negated ∧
       f.item4EspeciallyMajorOrConsecutiveMajorAccidents = .negated) ∨
      f.circumstancesSerious = .negated) ∧
    ((art142LocalGovtSevereModel.expected f).triggersPrincipalResignation = .established ↔
      (f.item1UntimelyAccidentCoordWithLoss = .established ∨
       f.item2UntimelyRegionalRectificationWithLoss = .established ∨
       f.item3ConcealedFalsifiedDelayedReport = .established ∨
       f.item4EspeciallyMajorOrConsecutiveMajorAccidents = .established) ∧
      f.causedSeriousConsequences = .established) ∧
    ((art142LocalGovtSevereModel.expected f).triggersPrincipalResignation = .negated ↔
      (f.item1UntimelyAccidentCoordWithLoss = .negated ∧
       f.item2UntimelyRegionalRectificationWithLoss = .negated ∧
       f.item3ConcealedFalsifiedDelayedReport = .negated ∧
       f.item4EspeciallyMajorOrConsecutiveMajorAccidents = .negated) ∨
      f.causedSeriousConsequences = .negated) := by
  rcases f with ⟨i1, i2, i3, i4, h, s, c⟩
  simp [art142LocalGovtSevereModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fsAny, FactStatus.and_eq_established_iff, fs_or_established_iff, fs_and_negated_iff,
    FactStatus.or_eq_negated_iff]

/-- 第143条县级以上地方政府两项一般失职追责核查输入。 -/
@[legal_model] structure Art143LocalGovtGeneralFacts where
  item1FailedDutiesMechanismOrResponsibility : FactStatus
  item2FailedEmergencyPlanOrImmediateActivation : FactStatus
  causedSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第143条双输出：`(触发警告/记过/记大过处分, 造成严重后果触发降级或撤职处分)`。 -/
@[legal_model] structure Art143LocalGovtGeneralResult where
  triggersWarningToMajorDemerit : FactStatus
  triggersDemotionOrRemoval : FactStatus
  deriving DecidableEq, Repr

/-- 第143条：地方政府未确定职责机制责任制或未制定/启动应急预案，予警告/记过/记大过；造成严重后果予降级或撤职。 -/
@[legal_model] def art143LocalGovtGeneralModel :
    LegalModel (Art143LocalGovtGeneralFacts → Art143LocalGovtGeneralResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 143) "1"
    "违反本法规定，县级以上地方人民政府有下列行为之一的，对直接负责的主管人员和其他直接责任人员给予警告、记过或者记大过处分；造成严重后果的，给予降级或者撤职处分：\n\n（一）未确定有关部门的食品安全监督管理职责，未建立健全食品安全全程监督管理工作机制和信息共享机制，未落实食品安全监督管理责任制；\n\n（二）未制定本行政区域的食品安全事故应急预案，或者发生食品安全事故后未按规定立即成立事故处置指挥机构、启动应急预案。").literalModel
    "两项地方政府制度及应急履职瑕疵任一成立即触发警告/记过/记大过处分；造成严重后果升级为降级或撤职。"
    "区别于第142条，本条不设开除与引咎辞职档位。"
    (fun f =>
      let act := f.item1FailedDutiesMechanismOrResponsibility.or
        f.item2FailedEmergencyPlanOrImmediateActivation
      { triggersWarningToMajorDemerit := act
        triggersDemotionOrRemoval := act.and f.causedSeriousConsequences })

theorem art143_local_govt_general_iff (f : Art143LocalGovtGeneralFacts) :
    ((art143LocalGovtGeneralModel.expected f).triggersWarningToMajorDemerit = .established ↔
      f.item1FailedDutiesMechanismOrResponsibility = .established ∨
      f.item2FailedEmergencyPlanOrImmediateActivation = .established) ∧
    ((art143LocalGovtGeneralModel.expected f).triggersWarningToMajorDemerit = .negated ↔
      f.item1FailedDutiesMechanismOrResponsibility = .negated ∧
      f.item2FailedEmergencyPlanOrImmediateActivation = .negated) ∧
    ((art143LocalGovtGeneralModel.expected f).triggersDemotionOrRemoval = .established ↔
      (f.item1FailedDutiesMechanismOrResponsibility = .established ∨
       f.item2FailedEmergencyPlanOrImmediateActivation = .established) ∧
      f.causedSeriousConsequences = .established) ∧
    ((art143LocalGovtGeneralModel.expected f).triggersDemotionOrRemoval = .negated ↔
      (f.item1FailedDutiesMechanismOrResponsibility = .negated ∧
       f.item2FailedEmergencyPlanOrImmediateActivation = .negated) ∨
      f.causedSeriousConsequences = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art143LocalGovtGeneralModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_and_negated_iff,
    FactStatus.or_eq_negated_iff]

/-- 第144条监管等部门五项严重失职追责核查输入。 -/
@[legal_model] structure Art144DeptSevereFacts where
  item1ConcealedFalsifiedDelayedReport : FactStatus
  item2MishandledAccidentCausingSpread : FactStatus
  item3FailedMeasuresAfterUnsafeAssessment : FactStatus
  item4GrantedUnqualifiedOrUltraViresLicense : FactStatus
  item5DerelictionCausingAccident : FactStatus
  circumstancesHeavier : FactStatus
  circumstancesSerious : FactStatus
  causedSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第144条四输出：`(触发记大过, 触发降级或撤职, 触发开除, 触发主要负责人引咎辞职)`。 -/
@[legal_model] structure Art144DeptSevereResult where
  triggersMajorDemerit : FactStatus
  triggersDemotionOrRemoval : FactStatus
  triggersDismissal : FactStatus
  triggersPrincipalResignation : FactStatus
  deriving DecidableEq, Repr

/-- 第144条：食安/卫生/农业等部门五项严重失职按梯度予记大过/降级撤职/开除，造成严重后果主要负责人引咎辞职。 -/
@[legal_model] def art144DeptSevereModel :
    LegalModel (Art144DeptSevereFacts → Art144DeptSevereResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 144) "1"
    "违反本法规定，县级以上人民政府食品安全监督管理、卫生行政、农业行政等部门有下列行为之一的，对直接负责的主管人员和其他直接责任人员给予记大过处分；情节较重的，给予降级或者撤职处分；情节严重的，给予开除处分；造成严重后果的，其主要负责人还应当引咎辞职：\n\n（一）隐瞒、谎报、缓报食品安全事故；\n\n（二）未按规定查处食品安全事故，或者接到食品安全事故报告未及时处理，造成事故扩大或者蔓延；\n\n（三）经食品安全风险评估得出食品、食品添加剂、食品相关产品不安全结论后，未及时采取相应措施，造成食品安全事故或者不良社会影响；\n\n（四）对不符合条件的申请人准予许可，或者超越法定职权准予许可；\n\n（五）不履行食品安全监督管理职责，导致发生食品安全事故。").literalModel
    "监管、卫生、农业等部门五项严重失职行为任一成立即触发记大过处分，按情节较重、情节严重与造成严重后果逐级对应降级/撤职、开除与主要负责人引咎辞职。"
    "完整保留五项法定失职情形及四档追责结构。"
    (fun f =>
      let act := fsAny
        [f.item1ConcealedFalsifiedDelayedReport, f.item2MishandledAccidentCausingSpread,
         f.item3FailedMeasuresAfterUnsafeAssessment, f.item4GrantedUnqualifiedOrUltraViresLicense,
         f.item5DerelictionCausingAccident]
      { triggersMajorDemerit := act
        triggersDemotionOrRemoval := act.and f.circumstancesHeavier
        triggersDismissal := act.and f.circumstancesSerious
        triggersPrincipalResignation := act.and f.causedSeriousConsequences })

theorem art144_dept_severe_iff (f : Art144DeptSevereFacts) :
    ((art144DeptSevereModel.expected f).triggersMajorDemerit = .established ↔
      f.item1ConcealedFalsifiedDelayedReport = .established ∨
      f.item2MishandledAccidentCausingSpread = .established ∨
      f.item3FailedMeasuresAfterUnsafeAssessment = .established ∨
      f.item4GrantedUnqualifiedOrUltraViresLicense = .established ∨
      f.item5DerelictionCausingAccident = .established) ∧
    ((art144DeptSevereModel.expected f).triggersMajorDemerit = .negated ↔
      f.item1ConcealedFalsifiedDelayedReport = .negated ∧
      f.item2MishandledAccidentCausingSpread = .negated ∧
      f.item3FailedMeasuresAfterUnsafeAssessment = .negated ∧
      f.item4GrantedUnqualifiedOrUltraViresLicense = .negated ∧
      f.item5DerelictionCausingAccident = .negated) ∧
    ((art144DeptSevereModel.expected f).triggersDemotionOrRemoval = .established ↔
      (f.item1ConcealedFalsifiedDelayedReport = .established ∨
       f.item2MishandledAccidentCausingSpread = .established ∨
       f.item3FailedMeasuresAfterUnsafeAssessment = .established ∨
       f.item4GrantedUnqualifiedOrUltraViresLicense = .established ∨
       f.item5DerelictionCausingAccident = .established) ∧
      f.circumstancesHeavier = .established) ∧
    ((art144DeptSevereModel.expected f).triggersDemotionOrRemoval = .negated ↔
      (f.item1ConcealedFalsifiedDelayedReport = .negated ∧
       f.item2MishandledAccidentCausingSpread = .negated ∧
       f.item3FailedMeasuresAfterUnsafeAssessment = .negated ∧
       f.item4GrantedUnqualifiedOrUltraViresLicense = .negated ∧
       f.item5DerelictionCausingAccident = .negated) ∨
      f.circumstancesHeavier = .negated) ∧
    ((art144DeptSevereModel.expected f).triggersDismissal = .established ↔
      (f.item1ConcealedFalsifiedDelayedReport = .established ∨
       f.item2MishandledAccidentCausingSpread = .established ∨
       f.item3FailedMeasuresAfterUnsafeAssessment = .established ∨
       f.item4GrantedUnqualifiedOrUltraViresLicense = .established ∨
       f.item5DerelictionCausingAccident = .established) ∧
      f.circumstancesSerious = .established) ∧
    ((art144DeptSevereModel.expected f).triggersDismissal = .negated ↔
      (f.item1ConcealedFalsifiedDelayedReport = .negated ∧
       f.item2MishandledAccidentCausingSpread = .negated ∧
       f.item3FailedMeasuresAfterUnsafeAssessment = .negated ∧
       f.item4GrantedUnqualifiedOrUltraViresLicense = .negated ∧
       f.item5DerelictionCausingAccident = .negated) ∨
      f.circumstancesSerious = .negated) ∧
    ((art144DeptSevereModel.expected f).triggersPrincipalResignation = .established ↔
      (f.item1ConcealedFalsifiedDelayedReport = .established ∨
       f.item2MishandledAccidentCausingSpread = .established ∨
       f.item3FailedMeasuresAfterUnsafeAssessment = .established ∨
       f.item4GrantedUnqualifiedOrUltraViresLicense = .established ∨
       f.item5DerelictionCausingAccident = .established) ∧
      f.causedSeriousConsequences = .established) ∧
    ((art144DeptSevereModel.expected f).triggersPrincipalResignation = .negated ↔
      (f.item1ConcealedFalsifiedDelayedReport = .negated ∧
       f.item2MishandledAccidentCausingSpread = .negated ∧
       f.item3FailedMeasuresAfterUnsafeAssessment = .negated ∧
       f.item4GrantedUnqualifiedOrUltraViresLicense = .negated ∧
       f.item5DerelictionCausingAccident = .negated) ∨
      f.causedSeriousConsequences = .negated) := by
  rcases f with ⟨i1, i2, i3, i4, i5, h, s, c⟩
  simp [art144DeptSevereModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fsAny, FactStatus.and_eq_established_iff, fs_or_established_iff, fs_and_negated_iff,
    FactStatus.or_eq_negated_iff]

/-- 第145条监管等部门三项须“造成不良后果”失职追责核查输入。 -/
@[legal_model] structure Art145DeptAdverseFacts where
  item1FailedInfoReportOrMutualNotice : FactStatus
  item2FailedInfoPublication : FactStatus
  item3NonCoopAbuseNeglectMalpractice : FactStatus
  causedAdverseConsequences : FactStatus
  circumstancesHeavier : FactStatus
  circumstancesSerious : FactStatus
  deriving DecidableEq, Repr

/-- 第145条三输出：`(触发警告/记过/记大过, 触发降级或撤职, 触发开除)`。 -/
@[legal_model] structure Art145DeptAdverseResult where
  triggersWarningToMajorDemerit : FactStatus
  triggersDemotionOrRemoval : FactStatus
  triggersDismissal : FactStatus
  deriving DecidableEq, Repr

/-- 第145条：三项失职行为并“造成不良后果”的，按情节给予警告/记过/记大过、降级或撤职、开除处分。 -/
@[legal_model] def art145DeptAdverseModel :
    LegalModel (Art145DeptAdverseFacts → Art145DeptAdverseResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 145) "1"
    "违反本法规定，县级以上人民政府食品安全监督管理、卫生行政、农业行政等部门有下列行为之一，造成不良后果的，对直接负责的主管人员和其他直接责任人员给予警告、记过或者记大过处分；情节较重的，给予降级或者撤职处分；情节严重的，给予开除处分：\n\n（一）在获知有关食品安全信息后，未按规定向上级主管部门和本级人民政府报告，或者未按规定相互通报；\n\n（二）未按规定公布食品安全信息；\n\n（三）不履行法定职责，对查处食品安全违法行为不配合，或者滥用职权、玩忽职守、徇私舞弊。").literalModel
    "三项行为须叠加“造成不良后果”门槛方触发本条处分体系，并随情节较重、情节严重升格至降级撤职或开除。"
    "严格保留“造成不良后果”法定构成要件，未造成不良后果时不触发本条处分。"
    (fun f =>
      let trig := (fsAny [f.item1FailedInfoReportOrMutualNotice, f.item2FailedInfoPublication,
        f.item3NonCoopAbuseNeglectMalpractice]).and f.causedAdverseConsequences
      { triggersWarningToMajorDemerit := trig
        triggersDemotionOrRemoval := trig.and f.circumstancesHeavier
        triggersDismissal := trig.and f.circumstancesSerious })

theorem art145_dept_adverse_iff (f : Art145DeptAdverseFacts) :
    ((art145DeptAdverseModel.expected f).triggersWarningToMajorDemerit = .established ↔
      (f.item1FailedInfoReportOrMutualNotice = .established ∨
       f.item2FailedInfoPublication = .established ∨
       f.item3NonCoopAbuseNeglectMalpractice = .established) ∧
      f.causedAdverseConsequences = .established) ∧
    ((art145DeptAdverseModel.expected f).triggersWarningToMajorDemerit = .negated ↔
      (f.item1FailedInfoReportOrMutualNotice = .negated ∧
       f.item2FailedInfoPublication = .negated ∧
       f.item3NonCoopAbuseNeglectMalpractice = .negated) ∨
      f.causedAdverseConsequences = .negated) ∧
    ((art145DeptAdverseModel.expected f).triggersDemotionOrRemoval = .established ↔
      (f.item1FailedInfoReportOrMutualNotice = .established ∨
       f.item2FailedInfoPublication = .established ∨
       f.item3NonCoopAbuseNeglectMalpractice = .established) ∧
      f.causedAdverseConsequences = .established ∧
      f.circumstancesHeavier = .established) ∧
    ((art145DeptAdverseModel.expected f).triggersDemotionOrRemoval = .negated ↔
      (f.item1FailedInfoReportOrMutualNotice = .negated ∧
       f.item2FailedInfoPublication = .negated ∧
       f.item3NonCoopAbuseNeglectMalpractice = .negated) ∨
      f.causedAdverseConsequences = .negated ∨
      f.circumstancesHeavier = .negated) ∧
    ((art145DeptAdverseModel.expected f).triggersDismissal = .established ↔
      (f.item1FailedInfoReportOrMutualNotice = .established ∨
       f.item2FailedInfoPublication = .established ∨
       f.item3NonCoopAbuseNeglectMalpractice = .established) ∧
      f.causedAdverseConsequences = .established ∧
      f.circumstancesSerious = .established) ∧
    ((art145DeptAdverseModel.expected f).triggersDismissal = .negated ↔
      (f.item1FailedInfoReportOrMutualNotice = .negated ∧
       f.item2FailedInfoPublication = .negated ∧
       f.item3NonCoopAbuseNeglectMalpractice = .negated) ∨
      f.causedAdverseConsequences = .negated ∨
      f.circumstancesSerious = .negated) := by
  rcases f with ⟨i1, i2, i3, adv, h, s⟩
  simp [art145DeptAdverseModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fsAny, FactStatus.and_eq_established_iff, fs_or_established_iff, fs_and_negated_iff,
    FactStatus.or_eq_negated_iff, and_assoc, or_assoc]

/-- 第146条违法执法损害赔偿与处分核查输入。 -/
@[legal_model] structure Art146UnlawfulEnforcementFacts where
  unlawfullyExecutedInspectionOrCoercion : FactStatus
  causedLossToOperator : FactStatus
  deriving DecidableEq, Repr

/-- 第146条：履行监管职责过程中违法实施检查、强制措施给生产经营者造成损失的，依法赔偿并对责任人员处分。 -/
@[legal_model] def art146UnlawfulEnforcementModel :
    LegalModel (Art146UnlawfulEnforcementFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 146) "1"
    "食品安全监督管理等部门在履行食品安全监督管理职责过程中，违法实施检查、强制等执法措施，给生产经营者造成损失的，应当依法予以赔偿，对直接负责的主管人员和其他直接责任人员依法给予处分。").literalModel
    "违法实施检查或强制等执法措施且给生产经营者造成损失的，同时触发依法赔偿与责任人员处分。"
    "须同时具备违法执法行为与造成损失两项事实。"
    (fun f => f.unlawfullyExecutedInspectionOrCoercion.and f.causedLossToOperator)

theorem art146_unlawful_enforcement_iff (f : Art146UnlawfulEnforcementFacts) :
    (art146UnlawfulEnforcementModel.expected f = .established ↔
      f.unlawfullyExecutedInspectionOrCoercion = .established ∧
      f.causedLossToOperator = .established) ∧
    (art146UnlawfulEnforcementModel.expected f = .negated ↔
      f.unlawfullyExecutedInspectionOrCoercion = .negated ∨
      f.causedLossToOperator = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art146UnlawfulEnforcementModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第147条民事赔偿责任优先精确整数分分配核查输入。 -/
@[legal_model] structure Art147CivilPriorityFacts where
  violatedLawAndCausedDamage : FactStatus
  availableAssetsFen : Nat
  civilDamagesFen : Nat
  finesFen : Nat
  deriving DecidableEq, Repr

/-- 第147条三输出：`(触发民事赔偿责任, 民事优先受偿额（分）, 剩余清偿罚款罚金额（分）)`。 -/
@[legal_model] structure Art147CivilPriorityResult where
  civilLiabilityTriggered : FactStatus
  civilPaidFen : Nat
  finePaidFen : Nat
  deriving DecidableEq, Repr

/-- 第147条：违反本法造成损害依法承担赔偿责任；财产不足以同时承担民事赔偿和缴纳罚款、罚金时，先承担民事赔偿责任。 -/
@[legal_model] def art147CivilPriorityModel :
    LegalModel (Art147CivilPriorityFacts → Art147CivilPriorityResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 147) "1"
    "违反本法规定，造成人身、财产或者其他损害的，依法承担赔偿责任。生产经营者财产不足以同时承担民事赔偿责任和缴纳罚款、罚金时，先承担民事赔偿责任。").literalModel
    "以精确整数分刻画民事赔偿责任优先原则：民事赔偿先从可用财产中足额优先受偿（`min assets civil`），罚款罚金仅就剩余财产（`min (assets - civilPaid) fines`）清偿。"
    "财产不足时严禁先扣罚没而压减民事赔偿，零浮点误差。"
    (fun f =>
      let civilPaid := min f.availableAssetsFen f.civilDamagesFen
      let rem := f.availableAssetsFen - civilPaid
      let finePaid := min rem f.finesFen
      { civilLiabilityTriggered := f.violatedLawAndCausedDamage
        civilPaidFen := civilPaid
        finePaidFen := finePaid })

theorem art147_civil_priority_iff (f : Art147CivilPriorityFacts) :
    ((art147CivilPriorityModel.expected f).civilLiabilityTriggered = .established ↔
      f.violatedLawAndCausedDamage = .established) ∧
    ((art147CivilPriorityModel.expected f).civilLiabilityTriggered = .negated ↔
      f.violatedLawAndCausedDamage = .negated) ∧
    (art147CivilPriorityModel.expected f).civilPaidFen = min f.availableAssetsFen f.civilDamagesFen ∧
    (art147CivilPriorityModel.expected f).finePaidFen =
      min (f.availableAssetsFen - min f.availableAssetsFen f.civilDamagesFen) f.finesFen ∧
    (art147CivilPriorityModel.expected f).civilPaidFen +
      (art147CivilPriorityModel.expected f).finePaidFen ≤ f.availableAssetsFen ∧
    ((f.availableAssetsFen < f.civilDamagesFen + f.finesFen ∧
      f.availableAssetsFen ≤ f.civilDamagesFen) →
      (art147CivilPriorityModel.expected f).civilPaidFen = f.availableAssetsFen ∧
      (art147CivilPriorityModel.expected f).finePaidFen = 0) ∧
    (f.civilDamagesFen + f.finesFen ≤ f.availableAssetsFen →
      (art147CivilPriorityModel.expected f).civilPaidFen = f.civilDamagesFen ∧
      (art147CivilPriorityModel.expected f).finePaidFen = f.finesFen) := by
  rcases f with ⟨v, a, c, fi⟩
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · simp [art147CivilPriorityModel, LawSource.SourceText.literalModel, LegalModel.literal]
  · simp [art147CivilPriorityModel, LawSource.SourceText.literalModel, LegalModel.literal]
  · simp only [art147CivilPriorityModel, LawSource.SourceText.literalModel, LegalModel.literal]
    omega
  · intro h
    simp only [art147CivilPriorityModel, LawSource.SourceText.literalModel, LegalModel.literal] at h ⊢
    omega
  · intro h
    simp only [art147CivilPriorityModel, LawSource.SourceText.literalModel, LegalModel.literal] at h ⊢
    omega

/-- 第149条刑事责任保留核查输入。 -/
@[legal_model] structure Art149CriminalReservationFacts where
  violatedThisLaw : FactStatus
  constitutesCrime : FactStatus
  deriving DecidableEq, Repr

/-- 第149条：违反本法规定，构成犯罪的，依法追究刑事责任。 -/
@[legal_model] def art149CriminalReservationModel :
    LegalModel (Art149CriminalReservationFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 149) "1" "违反本法规定，构成犯罪的，依法追究刑事责任。").literalModel
    "违反本法且构成犯罪的，依法追究刑事责任。"
    "两项前提同时成立方触发刑事责任追究。"
    (fun f => f.violatedThisLaw.and f.constitutesCrime)

theorem art149_criminal_reservation_iff (f : Art149CriminalReservationFacts) :
    (art149CriminalReservationModel.expected f = .established ↔
      f.violatedThisLaw = .established ∧ f.constitutesCrime = .established) ∧
    (art149CriminalReservationModel.expected f = .negated ↔
      f.violatedThisLaw = .negated ∨ f.constitutesCrime = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art149CriminalReservationModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-! ## 第十章 附则（第150–154条） -/

/-- 第150条核心法定用语界定核查输入。 -/
@[legal_model] structure Art150StatutoryDefinitionsFacts where
  forHumanEatingOrDrinkingFinishedOrRaw : FactStatus
  isTraditionalFoodAndTcmItem : FactStatus
  isForTherapeuticTreatmentPurpose : FactStatus
  nonToxicAndHarmless : FactStatus
  meetsNutritionalRequirements : FactStatus
  causesAcuteSubacuteOrChronicHarm : FactStatus
  foodborneDiseaseOrContaminationOrigin : FactStatus
  harmsOrMayHarmHumanHealth : FactStatus
  deriving DecidableEq, Repr

/-- 第150条三输出：`(构成法定“食品”——排除治疗目的物品, 构成法定“食品安全”, 构成法定“食品安全事故”)`。 -/
@[legal_model] structure Art150StatutoryDefinitionsResult where
  isStatutoryFood : FactStatus
  meetsFoodSafetyDefinition : FactStatus
  isFoodSafetyAccident : FactStatus
  deriving DecidableEq, Repr

/-- 第150条：界定“食品”（含传统药食同源物品但排除以治疗为目的物品）、“食品安全”及“食品安全事故”等十项法定用语。 -/
@[legal_model] def art150StatutoryDefinitionsModel :
    LegalModel (Art150StatutoryDefinitionsFacts → Art150StatutoryDefinitionsResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 150) "2"
    "食品，指各种供人食用或者饮用的成品和原料以及按照传统既是食品又是中药材的物品，但是不包括以治疗为目的的物品。").literalModel
    "核心用语严格界定：“食品”涵盖供人食用饮用成品原料及传统药食同源物品但明确排除以治疗为目的物品；“食品安全”要求无毒无害、符合营养要求且不造成急/亚急/慢性危害；“食品安全事故”指源于食品且对人体健康有危害或可能有危害的事故。"
    "三项核心概念均以双向充要定理精确刻画，并附其余法定定义条文为关联法源。"
    (fun f =>
      { isStatutoryFood :=
          (f.forHumanEatingOrDrinkingFinishedOrRaw.or f.isTraditionalFoodAndTcmItem).and
            f.isForTherapeuticTreatmentPurpose.not
        meetsFoodSafetyDefinition := FactStatus.all
          [f.nonToxicAndHarmless, f.meetsNutritionalRequirements,
           f.causesAcuteSubacuteOrChronicHarm.not]
        isFoodSafetyAccident :=
          f.foodborneDiseaseOrContaminationOrigin.and f.harmsOrMayHarmHumanHealth })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 150) "3"
        "食品安全，指食品无毒、无害，符合应当有的营养要求，对人体健康不造成任何急性、亚急性或者慢性危害。")
        "第150条第3款界定“食品安全”。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 150) "4"
        "预包装食品，指预先定量包装或者制作在包装材料、容器中的食品。")
        "第150条第4款界定“预包装食品”。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 150) "5"
        "食品添加剂，指为改善食品品质和色、香、味以及为防腐、保鲜和加工工艺的需要而加入食品中的人工合成或者天然物质，包括营养强化剂。")
        "第150条第5款界定“食品添加剂”。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 150) "11"
        "食品安全事故，指食源性疾病、食品污染等源于食品，对人体健康有危害或者可能有危害的事故。")
        "第150条第11款界定“食品安全事故”。"])

theorem art150_statutory_definitions_iff (f : Art150StatutoryDefinitionsFacts) :
    ((art150StatutoryDefinitionsModel.expected f).isStatutoryFood = .established ↔
      (f.forHumanEatingOrDrinkingFinishedOrRaw = .established ∨
       f.isTraditionalFoodAndTcmItem = .established) ∧
      f.isForTherapeuticTreatmentPurpose = .negated) ∧
    ((art150StatutoryDefinitionsModel.expected f).isStatutoryFood = .negated ↔
      (f.forHumanEatingOrDrinkingFinishedOrRaw = .negated ∧
       f.isTraditionalFoodAndTcmItem = .negated) ∨
      f.isForTherapeuticTreatmentPurpose = .established) ∧
    ((art150StatutoryDefinitionsModel.expected f).meetsFoodSafetyDefinition = .established ↔
      f.nonToxicAndHarmless = .established ∧
      f.meetsNutritionalRequirements = .established ∧
      f.causesAcuteSubacuteOrChronicHarm = .negated) ∧
    ((art150StatutoryDefinitionsModel.expected f).meetsFoodSafetyDefinition = .negated ↔
      f.nonToxicAndHarmless = .negated ∨
      f.meetsNutritionalRequirements = .negated ∨
      f.causesAcuteSubacuteOrChronicHarm = .established) ∧
    ((art150StatutoryDefinitionsModel.expected f).isFoodSafetyAccident = .established ↔
      f.foodborneDiseaseOrContaminationOrigin = .established ∧
      f.harmsOrMayHarmHumanHealth = .established) ∧
    ((art150StatutoryDefinitionsModel.expected f).isFoodSafetyAccident = .negated ↔
      f.foodborneDiseaseOrContaminationOrigin = .negated ∨
      f.harmsOrMayHarmHumanHealth = .negated) := by
  rcases f with ⟨a, b, c, d, e, g, h, i⟩
  simp [art150StatutoryDefinitionsModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第151条转基因食品与食盐补充适用核查输入。 -/
@[legal_model] structure Art151GmoSaltFallbackFacts where
  isGmoFoodOrEdibleSalt : FactStatus
  providedByThisLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第151条：转基因食品和食盐的食品安全管理，本法未作规定的，适用其他法律、行政法规的规定。 -/
@[legal_model] def art151GmoSaltFallbackModel :
    LegalModel (Art151GmoSaltFallbackFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 151) "1"
    "转基因食品和食盐的食品安全管理，本法未作规定的，适用其他法律、行政法规的规定。").literalModel
    "仅在对象属转基因食品或食盐且本法未作规定时，补充适用其他法律、行政法规；本法已有规定的优先适用本法。"
    "精确刻画补充适用冲突规则。"
    (fun f => f.isGmoFoodOrEdibleSalt.and f.providedByThisLaw.not)

theorem art151_gmo_salt_fallback_iff (f : Art151GmoSaltFallbackFacts) :
    (art151GmoSaltFallbackModel.expected f = .established ↔
      f.isGmoFoodOrEdibleSalt = .established ∧ f.providedByThisLaw = .negated) ∧
    (art151GmoSaltFallbackModel.expected f = .negated ↔
      f.isGmoFoodOrEdibleSalt = .negated ∨ f.providedByThisLaw = .established) := by
  rcases f with ⟨a, b⟩
  simp [art151GmoSaltFallbackModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_not_established_iff, fs_and_negated_iff, fs_not_negated_iff]

/-- 第152条五类特殊监管领域类别。 -/
@[legal_model, legal_non_action] inductive SpecialRegimeDomain where
  | railwayAndCivilAviation
  | healthFoodConcreteRules
  | foodRelatedProductProduction
  | borderPortSupervision
  | militaryDedicatedAndSelfSupplied
  deriving DecidableEq, Repr

/-- 第152条五类特殊领域主管机关类别。 -/
@[legal_model, legal_non_action] inductive SpecialRegimeAuthority where
  | stateCouncilFoodSafetyJointDepts
  | stateCouncilFoodSafetyAdminAlone
  | ciqAgency
  | centralMilitaryCommission
  deriving DecidableEq, Repr

/-- 第152条特殊领域权限分派核查输入。 -/
@[legal_model] structure Art152SpecialRegimesFacts where
  domain : SpecialRegimeDomain
  authority : SpecialRegimeAuthority
  conformsToThisLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第152条：铁路民航由国务院食安监管会同有关部门制定；保健食品与食品相关产品生产由国务院食安监管部门制定；国境口岸由出入境检验检疫机构监管；军队专用及自供食品由中央军委制定。 -/
@[legal_model] def art152SpecialRegimesModel :
    LegalModel (Art152SpecialRegimesFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 152) "1"
    "铁路、民航运营中食品安全的管理办法由国务院食品安全监督管理部门会同国务院有关部门依照本法制定。").literalModel
    "五类特殊领域的立法与监管权限一一对应且须依照本法：铁路民航须联署制定、保健食品与食品相关产品生产归国务院食安监管部门、国境口岸归出入境检验检疫机构、军队专用与自供食品归中央军事委员会。"
    "跨领域越权制定或监管一律判定否定。"
    (fun f =>
      let matched : FactStatus :=
        match f.domain, f.authority with
        | .railwayAndCivilAviation, .stateCouncilFoodSafetyJointDepts => .established
        | .healthFoodConcreteRules, .stateCouncilFoodSafetyAdminAlone => .established
        | .foodRelatedProductProduction, .stateCouncilFoodSafetyAdminAlone => .established
        | .borderPortSupervision, .ciqAgency => .established
        | .militaryDedicatedAndSelfSupplied, .centralMilitaryCommission => .established
        | _, _ => .negated
      matched.and f.conformsToThisLaw)
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 152) "2"
        "保健食品的具体管理办法由国务院食品安全监督管理部门依照本法制定。")
        "第152条第2款规定保健食品具体管理办法制定主体。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 152) "3"
        "食品相关产品生产活动的具体管理办法由国务院食品安全监督管理部门依照本法制定。")
        "第152条第3款规定食品相关产品生产活动具体管理办法制定主体。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 152) "4"
        "国境口岸食品的监督管理由出入境检验检疫机构依照本法以及有关法律、行政法规的规定实施。")
        "第152条第4款规定国境口岸食品由出入境检验检疫机构监管。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 152) "5"
        "军队专用食品和自供食品的食品安全管理办法由中央军事委员会依照本法制定。")
        "第152条第5款规定军队专用和自供食品由中央军事委员会制定。"])

theorem art152_special_regimes_iff (f : Art152SpecialRegimesFacts) :
    (art152SpecialRegimesModel.expected f = .established ↔
      f.conformsToThisLaw = .established ∧
      ((f.domain = .railwayAndCivilAviation ∧ f.authority = .stateCouncilFoodSafetyJointDepts) ∨
       (f.domain = .healthFoodConcreteRules ∧ f.authority = .stateCouncilFoodSafetyAdminAlone) ∨
       (f.domain = .foodRelatedProductProduction ∧ f.authority = .stateCouncilFoodSafetyAdminAlone) ∨
       (f.domain = .borderPortSupervision ∧ f.authority = .ciqAgency) ∨
       (f.domain = .militaryDedicatedAndSelfSupplied ∧ f.authority = .centralMilitaryCommission))) ∧
    (art152SpecialRegimesModel.expected f = .negated ↔
      f.conformsToThisLaw = .negated ∨
      ¬ ((f.domain = .railwayAndCivilAviation ∧ f.authority = .stateCouncilFoodSafetyJointDepts) ∨
         (f.domain = .healthFoodConcreteRules ∧ f.authority = .stateCouncilFoodSafetyAdminAlone) ∨
         (f.domain = .foodRelatedProductProduction ∧ f.authority = .stateCouncilFoodSafetyAdminAlone) ∨
         (f.domain = .borderPortSupervision ∧ f.authority = .ciqAgency) ∨
         (f.domain = .militaryDedicatedAndSelfSupplied ∧ f.authority = .centralMilitaryCommission))) := by
  rcases f with ⟨d, a, c⟩
  cases d <;> cases a <;> cases c <;> decide

@[legal_model] def art152SpecialRegimeDomainListModel : LegalModel (List SpecialRegimeDomain) :=
  art152SpecialRegimesModel.withExpected
    [.railwayAndCivilAviation, .healthFoodConcreteRules, .foodRelatedProductProduction,
     .borderPortSupervision, .militaryDedicatedAndSelfSupplied]

@[legal_model] def art152SpecialRegimeDomainMapping : EnumerationMapping art152SpecialRegimeDomainListModel :=
  art152SpecialRegimeDomainListModel.mapAtoms
    [("铁路、民航运营中食品安全", .railwayAndCivilAviation),
     ("保健食品的具体管理办法", .healthFoodConcreteRules),
     ("食品相关产品生产活动的具体管理办法", .foodRelatedProductProduction),
     ("国境口岸食品的监督管理", .borderPortSupervision),
     ("军队专用食品和自供食品", .militaryDedicatedAndSelfSupplied)]

@[legal_model] def art152SpecialRegimeAuthorityListModel : LegalModel (List SpecialRegimeAuthority) :=
  art152SpecialRegimesModel.withExpected
    [.stateCouncilFoodSafetyJointDepts, .stateCouncilFoodSafetyAdminAlone,
     .ciqAgency, .centralMilitaryCommission]

@[legal_model] def art152SpecialRegimeAuthorityMapping : EnumerationMapping art152SpecialRegimeAuthorityListModel :=
  art152SpecialRegimeAuthorityListModel.mapAtoms
    [("由国务院食品安全监督管理部门会同国务院有关部门依照本法制定", .stateCouncilFoodSafetyJointDepts),
     ("由国务院食品安全监督管理部门依照本法制定", .stateCouncilFoodSafetyAdminAlone),
     ("出入境检验检疫机构", .ciqAgency),
     ("中央军事委员会", .centralMilitaryCommission)]

@[legal_model, legal_organization_use] def art152SpecialRegimeAuthorityRefs :
    OrganizationReferences art152SpecialRegimeAuthorityMapping :=
  art152SpecialRegimeAuthorityMapping.orgRefs fun
    | .centralMilitaryCommission =>
      some (.organization CnLaw.Semantics.OrganizationAuthority.centralMilitaryCommissionOrgId)
    | _ => none

/-- 第153条国务院监管体制调整授权核查输入。 -/
@[legal_model] structure Art153SystemAdjustmentFacts where
  decidedByStateCouncil : FactStatus
  basedOnActualNeeds : FactStatus
  deriving DecidableEq, Repr

/-- 第153条：国务院根据实际需要，可以对食品安全监督管理体制作出调整。 -/
@[legal_model] def art153SystemAdjustmentModel :
    LegalModel (Art153SystemAdjustmentFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 153) "1" "国务院根据实际需要，可以对食品安全监督管理体制作出调整。").literalModel
    "仅国务院可根据实际需要对食品安全监督管理体制作出调整，地方政府或部门无权单方变更法定监管体制。"
    "须同时具备国务院主体与实际需要两项前提。"
    (fun f => f.decidedByStateCouncil.and f.basedOnActualNeeds)

theorem art153_system_adjustment_iff (f : Art153SystemAdjustmentFacts) :
    (art153SystemAdjustmentModel.expected f = .established ↔
      f.decidedByStateCouncil = .established ∧ f.basedOnActualNeeds = .established) ∧
    (art153SystemAdjustmentModel.expected f = .negated ↔
      f.decidedByStateCouncil = .negated ∨ f.basedOnActualNeeds = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art153SystemAdjustmentModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第154条施行日期核查输入。 -/
@[legal_model] structure Art154CommencementFacts where
  effectiveDate : Ymd
  deriving DecidableEq, Repr

/-- 第154条：本法（2015年修订文本）自2015年10月1日起施行（注：2025年9月12日修正决定自2025年12月1日起施行）。 -/
@[legal_model] def art154CommencementModel : LegalModel (Art154CommencementFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 154) "1" "本法自2015年10月1日起施行。").literalModel
    "以精确公历日期刻画第154条2015-10-01施行日期边界；无效日期失败关闭为 `.undetermined`。"
    "2025年修正新增内容（如第41、81、82、132条修正项）依2025年9月12日全国人大常委会决定自2025-12-01起施行。"
    (fun f =>
      if !f.effectiveDate.valid then .undetermined
      else FactStatus.ofBool (({ year := 2015, month := 10, day := 1 } : Ymd).le f.effectiveDate))

theorem art154_commencement_iff (f : Art154CommencementFacts) :
    (art154CommencementModel.expected f = .established ↔
      f.effectiveDate.valid = true ∧
      ({ year := 2015, month := 10, day := 1 } : Ymd).le f.effectiveDate = true) ∧
    (art154CommencementModel.expected f = .negated ↔
      f.effectiveDate.valid = true ∧
      ({ year := 2015, month := 10, day := 1 } : Ymd).le f.effectiveDate = false) := by
  rcases f with ⟨d⟩
  simp only [art154CommencementModel, LawSource.SourceText.literalModel, LegalModel.literal]
  cases hv : d.valid <;> simp [fs_ofBool_established_iff, fs_ofBool_negated_iff]

end CnLaw.Semantics.Administrative.FoodSafety.LiabilityAndSupplementary
