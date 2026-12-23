import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.Common

/-!
# 《中华人民共和国药品管理法》第十章 监督管理（未认领条款：第 99、101 至 113 条）

- **正式法名**：《中华人民共和国药品管理法》（全国目录 `cn_04_007`）
- **版本与施行**：2019 年 8 月 26 日修订，2019 年 12 月 1 日施行（版本键 `2019-12-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/药品管理法`）。
- **已建模条款**：第十章未覆盖的 14 条（第 99 条、第 101 至 113 条）。
  第 98 条与第 100 条已由主干既有模块 `CnLaw.Semantics.Administrative.DrugAdministration.InspectionConclusion` 覆盖，本模块严格隔离不重复登记。
- **核心双候选解释分歧证明**：
  - `art102ReinspectionDualCandidates`、`art102_seven_day_start_rule_divergence` 与 `art102_exact_disagreement_domain`：
    针对第 102 条“自收到药品检验结果之日起七日内”申请复验期限，并列建立不含收到当日（民法典/行政程序通用起算规则，截止第 7 日）与
    包含收到当日（字面起算当日计入读法，截止第 6 日）两项非恒真 `.unverified` 候选解释，证出非空真分歧并全称刻画其精确分歧域。
-/

namespace CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.SupervisionAndInspection

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.Administrative.DrugAdministrationDisjoint

/-! ## 第 99、101 至 105 条：监督检查、公告更正、复验七日双读法、GXP 检查、检查员与信用档案 -/

/-- 第 99 条：监督检查、延伸检查、高风险重点检查、风险控制措施及出示证件保密要件。 -/
@[legal_model] structure Art99Facts where
  subjectCooperatesWithoutRefusalOrConcealment : FactStatus
  evidenceShowsPossibleSafetyHazard : FactStatus
  riskControlMeasuresTakenAndPublished : FactStatus
  inspectorsShowedCredentialsAndKeptTradeSecrets : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art99Outcome where
  subjectCooperationCompliant : FactStatus
  enforcementActionCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art99SupervisionInspectionAndRiskControl : LegalModel (Art99Facts → Art99Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 99) "1"
      "药品监督管理部门应当依照法律、法规的规定对药品研制、生产、经营和药品使用单位使用药品等活动进行监督检查，必要时可以对为药品研制、生产、经营、使用提供产品或者服务的单位和个人进行延伸检查，有关单位和个人应当予以配合，不得拒绝和隐瞒。")
    "被检查及延伸检查单位和个人须配合检查不得拒绝隐瞒；药监部门对高风险药品实施重点监督检查，有证据证明可能存在安全隐患的须采取告诫约谈整改暂停等措施并及时公布，检查时须出示证明文件并对商业秘密保密。"
    "拒绝逃避监督检查的从重处罚见第137条第6项。"
    (fun f =>
      let riskOk := f.evidenceShowsPossibleSafetyHazard.not.or f.riskControlMeasuresTakenAndPublished
      ⟨f.subjectCooperatesWithoutRefusalOrConcealment,
       riskOk.and f.inspectorsShowedCredentialsAndKeptTradeSecrets⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 99) "2"
        "药品监督管理部门应当对高风险的药品实施重点监督检查。")
        "第2款明确高风险药品重点监督检查。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 99) "3"
        "对有证据证明可能存在安全隐患的，药品监督管理部门根据监督检查情况，应当采取告诫、约谈、限期整改以及暂停生产、销售、使用、进口等措施，并及时公布检查处理结果。")
        "第3款明确有证据证明存在安全隐患时的风险控制措施与结果公布义务。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 99) "4"
        "药品监督管理部门进行监督检查时，应当出示证明文件，对监督检查中知悉的商业秘密应当保密。")
        "第4款明确检查出示证明文件与商业秘密保密义务。"
    ])
    (externalFacts := ["被检查及延伸检查对象是否配合无拒绝隐瞒", "是否有证据证明可能存在安全隐患", "是否采取风控措施并及时公布", "检查人员是否出示证件并保守商业秘密"])

theorem art99_enforcement_compliant_iff (f : Art99Facts) :
    ((art99SupervisionInspectionAndRiskControl.expected f).enforcementActionCompliant = .established ↔
      (f.evidenceShowsPossibleSafetyHazard = .negated ∨
       f.riskControlMeasuresTakenAndPublished = .established) ∧
      f.inspectorsShowedCredentialsAndKeptTradeSecrets = .established) ∧
    ((art99SupervisionInspectionAndRiskControl.expected f).enforcementActionCompliant = .negated ↔
      (f.evidenceShowsPossibleSafetyHazard = .established ∧
       f.riskControlMeasuresTakenAndPublished = .negated) ∨
      f.inspectorsShowedCredentialsAndKeptTradeSecrets = .negated) := by
  simp [art99SupervisionInspectionAndRiskControl, LegalModel.literal, fs_and_eq_established_iff, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 101 条：国家及省级药品质量抽查检验结果定期公告与原范围更正要件。 -/
@[legal_model] structure Art101Facts where
  issuerIsStateCouncilOrProvincialDrugAdmin : FactStatus
  periodicallyAnnouncesSamplingResults : FactStatus
  announcementWasImproper : FactStatus
  correctedWithinOriginalAnnouncementScope : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art101SamplingResultAnnouncement : LegalModel (Art101Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 101) "1"
      "国务院和省、自治区、直辖市人民政府的药品监督管理部门应当定期公告药品质量抽查检验结果；公告不当的，应当在原公告范围内予以更正。")
    "仅国务院和省级药监部门定期公告药品质量抽查检验结果；公告不当的，必须在原公告范围内予以更正。"
    "药品抽查检验免费抽样购买样品及7日/15日扣押处理期限见既有模块第100条。"
    (fun f =>
      let corrOk := f.announcementWasImproper.not.or f.correctedWithinOriginalAnnouncementScope
      FactStatus.all
        [f.issuerIsStateCouncilOrProvincialDrugAdmin, f.periodicallyAnnouncesSamplingResults, corrOk])
    (externalFacts := ["公告机关是否为国务院或省级药监部门", "是否定期公告抽检结果", "是否存在公告不当", "是否在原公告范围内更正"])

theorem art101_improper_announcement_requires_same_scope_correction (f : Art101Facts) :
    (art101SamplingResultAnnouncement.expected f = .established ↔
      f.issuerIsStateCouncilOrProvincialDrugAdmin = .established ∧
      f.periodicallyAnnouncesSamplingResults = .established ∧
      (f.announcementWasImproper = .negated ∨
       f.correctedWithinOriginalAnnouncementScope = .established)) ∧
    (art101SamplingResultAnnouncement.expected f = .negated ↔
      f.issuerIsStateCouncilOrProvincialDrugAdmin = .negated ∨
      f.periodicallyAnnouncesSamplingResults = .negated ∨
      (f.announcementWasImproper = .established ∧
       f.correctedWithinOriginalAnnouncementScope = .negated)) := by
  simp [art101SamplingResultAnnouncement, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_all_cons_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 102 条：复验申请法定受理机构渠道枚举。 -/
@[legal_model, legal_non_action] inductive Art102ReinspectionTarget where
  | originalInspectionInstitute
  | higherDrugAdminInstitute
  | stateCouncilDrugAdminInstitute
  deriving DecidableEq, Repr

@[legal_model] def art102ReinspectionTargets : LegalModel (List Art102ReinspectionTarget) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 102) "1"
      "当事人对药品检验结果有异议的，可以自收到药品检验结果之日起七日内向原药品检验机构或者上一级药品监督管理部门设置或者指定的药品检验机构申请复验，也可以直接向国务院药品监督管理部门设置或者指定的药品检验机构申请复验。受理复验的药品检验机构应当在国务院药品监督管理部门规定的时间内作出复验结论。")
    "第102条明列三类法定复验受理检验机构。"
    "向三类法定渠道以外的机构申请复验（`targetInstitute = none`）不满足本条渠道要件。"
    [.originalInspectionInstitute, .higherDrugAdminInstitute,
     .stateCouncilDrugAdminInstitute]

@[legal_model] def art102ReinspectionTargetTerms : LegalModel.EnumerationMapping art102ReinspectionTargets :=
  art102ReinspectionTargets.mapAtoms [
    ("原药品检验机构", .originalInspectionInstitute),
    ("上一级药品监督管理部门设置或者指定的药品检验机构", .higherDrugAdminInstitute),
    ("国务院药品监督管理部门设置或者指定的药品检验机构", .stateCouncilDrugAdminInstitute)
  ]

/-- 第 102 条：药品检验异议复验申请 7 日公历期（双起算口径并列）要件（`targetInstitute = none` 表示非法定复验机构）。 -/
@[legal_model] structure Art102Facts where
  partyObjectsToInspectionResult : FactStatus
  targetInstitute : Option Art102ReinspectionTarget
  receiptDate : Ymd
  applicationDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] structure Art102Outcome where
  validReinspectionTarget : FactStatus
  timelyStartExcluded : FactStatus
  timelyStartIncluded : FactStatus
  applicationAdmissibleStartExcluded : FactStatus
  applicationAdmissibleStartIncluded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art102ReinspectionApplication : LegalModel (Art102Facts → Art102Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 102) "1"
      "当事人对药品检验结果有异议的，可以自收到药品检验结果之日起七日内向原药品检验机构或者上一级药品监督管理部门设置或者指定的药品检验机构申请复验，也可以直接向国务院药品监督管理部门设置或者指定的药品检验机构申请复验。受理复验的药品检验机构应当在国务院药品监督管理部门规定的时间内作出复验结论。")
    "当事人对药品检验结果有异议的，须在自收到之日起七日内向原检验机构、上一级药监部门设置指定机构或直接向国务院药监部门设置指定机构申请复验；模型并列给出“起算日不计入（第7日止）”与“起算日计入（第6日止）”两种精确公历口径。"
    "七日是否包含收到当日留交双候选解释对 `art102ReinspectionDualCandidates` 显性呈现，不在模型层单方裁断。"
    (fun f =>
      let targetOk :=
        match f.targetInstitute with
        | some _ => FactStatus.established
        | none => FactStatus.negated
      let tExcl := withinCalendarDays f.receiptDate f.applicationDate 7
      let tIncl := withinCalendarDaysInclusive f.receiptDate f.applicationDate 7
      let admExcl := FactStatus.all [f.partyObjectsToInspectionResult, targetOk, tExcl]
      let admIncl := FactStatus.all [f.partyObjectsToInspectionResult, targetOk, tIncl]
      ⟨targetOk, tExcl, tIncl, admExcl, admIncl⟩)
    (externalFacts := ["当事人是否对检验结果有异议", "申请复验机构类别", "收到检验结果公历日期", "提交复验申请公历日期"])

/-- 第 102 条双候选解释对（均暂标 `.unverified`）：
1. `drug_art102_start_excluded`：依民法典/行政程序通例，“自收到之日起七日内”不含收到当日（`applicationDate ≤ receiptDate + 7`）；
2. `drug_art102_start_included`：按字面起算当日计入口径（`applicationDate ≤ receiptDate + 6`）。 -/
@[legal_model] def art102ReinspectionDualCandidates :
    LegalModel (Candidate Art102Facts × Candidate Art102Facts) :=
  art102ReinspectionApplication.withExpected
    ({ id := "drug_art102_start_excluded"
       provisionId := "cn_04_007#art102p1"
       methods := [.systematic]
       basis := { kind := .statutoryText
                  sourceTitle := "中华人民共和国药品管理法第一百零二条（不含收到当日计算七日）"
                  effectiveDate := some 20191201
                  scopeNote := "按法律期间通例自收到次日起算七个公历日，满七日当日（receiptDate + 7）提交申请仍属有效期内。" }
       status := .unverified
       applies := fun f =>
         f.partyObjectsToInspectionResult = .established ∧
         f.targetInstitute.isSome = true ∧
         f.receiptDate.valid = true ∧ f.applicationDate.valid = true ∧
         f.applicationDate.lt f.receiptDate = false
       holds := fun f => (art102ReinspectionApplication.expected f).applicationAdmissibleStartExcluded = .established },
     { id := "drug_art102_start_included"
       provisionId := "cn_04_007#art102p1"
       methods := [.literal]
       basis := { kind := .statutoryText
                  sourceTitle := "中华人民共和国药品管理法第一百零二条（包含收到当日字面七日）"
                  effectiveDate := some 20191201
                  scopeNote := "按字面“自收到之日起”将收到当日计为第一日，第七日为 receiptDate + 6，receiptDate + 7 已逾期。" }
       status := .unverified
       applies := fun f =>
         f.partyObjectsToInspectionResult = .established ∧
         f.targetInstitute.isSome = true ∧
         f.receiptDate.valid = true ∧ f.applicationDate.valid = true ∧
         f.applicationDate.lt f.receiptDate = false
       holds := fun f => (art102ReinspectionApplication.expected f).applicationAdmissibleStartIncluded = .established })
    "第102条“自收到药品检验结果之日起七日内”并列保留不含起算日与包含起算日两项非恒真候选解释，供法学复核确认行政期间口径。"
    "两项候选解释均暂标 `.unverified`，不在形式化模型层替专家裁定最终口径。"

/-- 非空真分歧定理：2025-05-01 收到检验结果、2025-05-08（第 +7 日）向原检验机构申请复验时，
两项候选解释给出相反受理结论。 -/
theorem art102_seven_day_start_rule_divergence :
    DisagreeOn
      art102ReinspectionDualCandidates.expected.1.applies
      art102ReinspectionDualCandidates.expected.1.holds
      art102ReinspectionDualCandidates.expected.2.holds := by
  refine ⟨⟨.established, some .originalInspectionInstitute, ⟨2025, 5, 1⟩, ⟨2025, 5, 8⟩⟩,
          ⟨rfl, rfl, rfl, rfl, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
  · dsimp only [art102ReinspectionDualCandidates, art102ReinspectionApplication,
      LegalModel.withExpected, LegalModel.literal]
    decide
  · dsimp only [art102ReinspectionDualCandidates, art102ReinspectionApplication,
      LegalModel.withExpected, LegalModel.literal]
    decide

/-- 全称精确分歧域定理：在适用前提下，第 102 条两项候选解释发生分歧，
当且仅当提交日期落在不含起算日截止日（`receiptDate + 7`）以内且严格晚于含起算日截止日（`receiptDate + 6`）。 -/
theorem art102_exact_disagreement_domain (f : Art102Facts)
    (hap : art102ReinspectionDualCandidates.expected.1.applies f) :
    (art102ReinspectionDualCandidates.expected.1.holds f ∧
     ¬ art102ReinspectionDualCandidates.expected.2.holds f) ↔
      (∃ c7, f.receiptDate.addDays? 7 = some c7 ∧ f.applicationDate.le c7 = true) ∧
      (∀ c6, f.receiptDate.addDays? 6 = some c6 → f.applicationDate.le c6 = false) := by
  rcases hap with ⟨hobj, htarg, hrv, hav, hord⟩
  have htarget :
      (match f.targetInstitute with
       | some _ => FactStatus.established
       | none => FactStatus.negated) = .established := by
    cases ht : f.targetInstitute with
    | none => simp [ht] at htarg
    | some _ => rfl
  have h1 :
      art102ReinspectionDualCandidates.expected.1.holds f ↔
        ∃ c7, f.receiptDate.addDays? 7 = some c7 ∧ f.applicationDate.le c7 = true := by
    simp only [art102ReinspectionDualCandidates, art102ReinspectionApplication,
      LegalModel.withExpected, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil,
      hobj, htarget, true_and, and_true, (withinCalendarDays_spec f.receiptDate f.applicationDate 7).1,
      hrv, hav, hord]
  have h2 :
      art102ReinspectionDualCandidates.expected.2.holds f ↔
        ∃ c6, f.receiptDate.addDays? 6 = some c6 ∧ f.applicationDate.le c6 = true := by
    simp only [art102ReinspectionDualCandidates, art102ReinspectionApplication,
      LegalModel.withExpected, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil,
      hobj, htarget, true_and, and_true,
      (withinCalendarDaysInclusive_spec f.receiptDate f.applicationDate 7).1,
      hrv, hav, hord]
    simp
  rw [h1, h2]
  constructor
  · rintro ⟨hc7, hnot⟩
    refine ⟨hc7, fun c6 h6 => ?_⟩
    cases hle : f.applicationDate.le c6 with
    | false => rfl
    | true => exact absurd ⟨c6, h6, hle⟩ hnot
  · rintro ⟨hc7, hall⟩
    refine ⟨hc7, fun ⟨c6, h6, hle⟩ => ?_⟩
    have hf := hall c6 h6
    rw [hf] at hle
    exact Bool.noConfusion hle

/-- 第 103 条：GMP/GSP/GLP/GCP 质量管理规范遵守情况持续检查要件。 -/
@[legal_model] structure Art103Facts where
  inspectsApplicableGxpCompliance : FactStatus
  supervisesContinuousStatutoryConformity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art103GxpComplianceInspection : LegalModel (Art103Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 103) "1"
      "药品监督管理部门应当对药品上市许可持有人、药品生产企业、药品经营企业和药物非临床安全性评价研究机构、药物临床试验机构等遵守药品生产质量管理规范、药品经营质量管理规范、药物非临床研究质量管理规范、药物临床试验质量管理规范等情况进行检查，监督其持续符合法定要求。")
    "药监部门须对持有人、生产企业、经营企业及非临床/临床试验机构遵守 GMP/GSP/GLP/GCP 情况开展检查，监督持续符合法定要求。"
    "未遵守四项质量管理规范的行政责任见第126条。"
    (fun f => f.inspectsApplicableGxpCompliance.and f.supervisesContinuousStatutoryConformity)
    (externalFacts := ["是否对适用主体遵守 GXP 情况进行检查", "是否监督其持续符合法定要求"])

theorem art103_gxp_inspection_iff (f : Art103Facts) :
    (art103GxpComplianceInspection.expected f = .established ↔
      f.inspectsApplicableGxpCompliance = .established ∧
      f.supervisesContinuousStatutoryConformity = .established) ∧
    (art103GxpComplianceInspection.expected f = .negated ↔
      f.inspectsApplicableGxpCompliance = .negated ∨
      f.supervisesContinuousStatutoryConformity = .negated) := by
  simp [art103GxpComplianceInspection, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第 104 条：职业化、专业化药品检查员队伍及任职素质要件。 -/
@[legal_model] structure Art104Facts where
  inspectorFamiliarWithDrugLawsAndRegs : FactStatus
  inspectorPossessesPharmaceuticalExpertise : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art104DrugInspectorQualification : LegalModel (Art104Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 104) "1"
      "国家建立职业化、专业化药品检查员队伍。检查员应当熟悉药品法律法规，具备药品专业知识。")
    "职业化、专业化药品检查员必须同时熟悉药品法律法规并具备药品专业知识。"
    "检查员具体分级分类考核管理由国家配套制度规定。"
    (fun f => f.inspectorFamiliarWithDrugLawsAndRegs.and f.inspectorPossessesPharmaceuticalExpertise)
    (externalFacts := ["检查员是否熟悉药品法律法规", "检查员是否具备药品专业知识"])

theorem art104_inspector_qual_iff (f : Art104Facts) :
    (art104DrugInspectorQualification.expected f = .established ↔
      f.inspectorFamiliarWithDrugLawsAndRegs = .established ∧
      f.inspectorPossessesPharmaceuticalExpertise = .established) ∧
    (art104DrugInspectorQualification.expected f = .negated ↔
      f.inspectorFamiliarWithDrugLawsAndRegs = .negated ∨
      f.inspectorPossessesPharmaceuticalExpertise = .negated) := by
  simp [art104DrugInspectorQualification, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第 105 条：药品安全信用档案公开更新与不良信用记录增加检查频次/联合惩戒要件。 -/
@[legal_model] structure Art105Facts where
  maintainsCreditArchivePublicAndUpdated : FactStatus
  hasAdverseCreditRecord : FactStatus
  increasedInspectionFrequency : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art105Outcome where
  jointDisciplinarySanctionsAuthorized : FactStatus
  creditSupervisionCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art105DrugSafetyCreditArchive : LegalModel (Art105Facts → Art105Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 105) "1"
      "药品监督管理部门建立药品上市许可持有人、药品生产企业、药品经营企业、药物非临床安全性评价研究机构、药物临床试验机构和医疗机构药品安全信用档案，记录许可颁发、日常监督检查结果、违法行为查处等情况，依法向社会公布并及时更新；对有不良信用记录的，增加监督检查频次，并可以按照国家规定实施联合惩戒。")
    "药监部门须对六类主体建立、公布并及时更新药品安全信用档案；对有不良信用记录的必须增加监督检查频次，并可依法实施联合惩戒。"
    "联合惩戒为“可以”授权条款，增加监督检查频次为“应当/必行”监管动作。"
    (fun f =>
      let freqOk := f.hasAdverseCreditRecord.not.or f.increasedInspectionFrequency
      ⟨f.hasAdverseCreditRecord, f.maintainsCreditArchivePublicAndUpdated.and freqOk⟩)
    (externalFacts := ["是否建立公布并及时更新信用档案", "主体是否存在不良信用记录", "是否增加监督检查频次"])

theorem art105_adverse_credit_requires_higher_frequency (f : Art105Facts) :
    ((art105DrugSafetyCreditArchive.expected f).creditSupervisionCompliant = .established ↔
      f.maintainsCreditArchivePublicAndUpdated = .established ∧
      (f.hasAdverseCreditRecord = .negated ∨ f.increasedInspectionFrequency = .established)) ∧
    ((art105DrugSafetyCreditArchive.expected f).creditSupervisionCompliant = .negated ↔
      f.maintainsCreditArchivePublicAndUpdated = .negated ∨
      (f.hasAdverseCreditRecord = .established ∧ f.increasedInspectionFrequency = .negated)) := by
  simp [art105DrugSafetyCreditArchive, LegalModel.literal, fs_and_eq_established_iff, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-! ## 第 106 至 113 条：举报保护、信息统一公布、应急、约谈、反地方保护、利益回避与行刑衔接 -/

/-- 第 106 条：投诉举报渠道、查证属实奖励、举报人保密及禁止所在单位打击报复要件。 -/
@[legal_model] structure Art106Facts where
  publishedEmailPhoneAndHandlesReportsTimely : FactStatus
  reportVerifiedTrue : FactStatus
  rewardGrantedPerRegulations : FactStatus
  whistleblowerInfoKeptConfidential : FactStatus
  employerRetaliatedAgainstInternalWhistleblower : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art106Outcome where
  retaliationProhibitionViolated : FactStatus
  agencyHandlingCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art106WhistleblowerProtectionAndReward : LegalModel (Art106Facts → Art106Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 106) "1"
      "药品监督管理部门应当公布本部门的电子邮件地址、电话，接受咨询、投诉、举报，并依法及时答复、核实、处理。对查证属实的举报，按照有关规定给予举报人奖励。")
    "药监部门须公布渠道及时答复核实处理、对查证属实举报按规定奖励并对举报人信息保密；举报人举报所在单位的，严禁该单位以解除变更劳动合同或其他方式打击报复。"
    "第2款明确保密义务与禁止所在单位打击报复红线。"
    (fun f =>
      let rewOk := f.reportVerifiedTrue.not.or f.rewardGrantedPerRegulations
      let agencyOk := FactStatus.all
        [f.publishedEmailPhoneAndHandlesReportsTimely, rewOk, f.whistleblowerInfoKeptConfidential]
      ⟨f.employerRetaliatedAgainstInternalWhistleblower, agencyOk⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 106) "2"
        "药品监督管理部门应当对举报人的信息予以保密，保护举报人的合法权益。举报人举报所在单位的，该单位不得以解除、变更劳动合同或者其他方式对举报人进行打击报复。")
        "第2款明确举报人信息保密及禁止所在单位打击报复。"
    ])
    (externalFacts := ["是否公布邮箱电话并及时处理", "举报是否查证属实及是否按规定奖励", "举报人信息是否保密", "所在单位是否打击报复"])

theorem art106_whistleblower_agency_iff (f : Art106Facts) :
    ((art106WhistleblowerProtectionAndReward.expected f).agencyHandlingCompliant = .established ↔
      f.publishedEmailPhoneAndHandlesReportsTimely = .established ∧
      (f.reportVerifiedTrue = .negated ∨ f.rewardGrantedPerRegulations = .established) ∧
      f.whistleblowerInfoKeptConfidential = .established) ∧
    ((art106WhistleblowerProtectionAndReward.expected f).agencyHandlingCompliant = .negated ↔
      f.publishedEmailPhoneAndHandlesReportsTimely = .negated ∨
      (f.reportVerifiedTrue = .established ∧ f.rewardGrantedPerRegulations = .negated) ∨
      f.whistleblowerInfoKeptConfidential = .negated) := by
  simp [art106WhistleblowerProtectionAndReward, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_all_cons_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 107 条：药品安全信息发布权限主体枚举。 -/
@[legal_model, legal_non_action] inductive Art107Publisher where
  | stateCouncilDrugAdmin
  | relevantProvincialDrugAdmin
  | unauthorizedEntity
  deriving DecidableEq, Repr

@[legal_model] def art107Publishers : LegalModel (List Art107Publisher) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 107) "1"
      "国家实行药品安全信息统一公布制度。国家药品安全总体情况、药品安全风险警示信息、重大药品安全事件及其调查处理信息和国务院确定需要统一公布的其他信息由国务院药品监督管理部门统一公布。药品安全风险警示信息和重大药品安全事件及其调查处理信息的影响限于特定区域的，也可以由有关省、自治区、直辖市人民政府药品监督管理部门公布。未经授权不得发布上述信息。")
    "第107条第1款区分国务院药监部门、特定区域有关省级药监部门与未经授权主体三类发布身份。"
    "未经授权严禁发布统一公布范围信息。"
    [.stateCouncilDrugAdmin, .relevantProvincialDrugAdmin, .unauthorizedEntity]

@[legal_model] def art107PublisherTerms : LegalModel.EnumerationMapping art107Publishers :=
  art107Publishers.mapAtoms [
    ("国务院药品监督管理部门", .stateCouncilDrugAdmin),
    ("有关省、自治区、直辖市人民政府药品监督管理部门", .relevantProvincialDrugAdmin),
    ("未经授权", .unauthorizedEntity)
  ]

/-- 第 107 条：药品安全信息统一公布制度、区域例外及禁止编造散布虚假信息要件。 -/
@[legal_model] structure Art107Facts where
  publisher : Art107Publisher
  impactLimitedToSpecificProvince : FactStatus
  isWarningOrMajorEventInfo : FactStatus
  timelyAccurateComprehensiveWithExplanation : FactStatus
  fabricatesOrSpreadsFalseDrugSafetyInfo : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art107Outcome where
  publisherAuthorized : FactStatus
  informationReleaseLawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art107UnifiedSafetyInfoRelease : LegalModel (Art107Facts → Art107Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 107) "1"
      "国家实行药品安全信息统一公布制度。国家药品安全总体情况、药品安全风险警示信息、重大药品安全事件及其调查处理信息和国务院确定需要统一公布的其他信息由国务院药品监督管理部门统一公布。药品安全风险警示信息和重大药品安全事件及其调查处理信息的影响限于特定区域的，也可以由有关省、自治区、直辖市人民政府药品监督管理部门公布。未经授权不得发布上述信息。")
    "国家实行药品安全信息统一公布制度：一般由国务院药监部门统一公布，仅影响限于特定区域的警示与重大事件信息方可由有关省级药监部门公布，未经授权严禁发布；发布须及时准确全面避免误导，严禁编造散布虚假信息。"
    "编造、散布虚假药品安全信息构成违反治安管理行为的治安处罚见第143条。"
    (fun f =>
      let auth :=
        match f.publisher with
        | .stateCouncilDrugAdmin => FactStatus.established
        | .relevantProvincialDrugAdmin =>
          f.impactLimitedToSpecificProvince.and f.isWarningOrMajorEventInfo
        | .unauthorizedEntity => FactStatus.negated
      let lawful := FactStatus.all
        [auth, f.timelyAccurateComprehensiveWithExplanation,
         f.fabricatesOrSpreadsFalseDrugSafetyInfo.not]
      ⟨auth, lawful⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 107) "2"
        "公布药品安全信息，应当及时、准确、全面，并进行必要的说明，避免误导。")
        "第2款明确药品安全信息公布及时准确全面及避免误导要求。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 107) "3"
        "任何单位和个人不得编造、散布虚假药品安全信息。")
        "第3款确立禁止编造、散布虚假药品安全信息红线。"
    ])
    (externalFacts := ["发布主体类别", "影响是否限于特定区域且属警示/重大事件信息", "发布是否及时准确全面并避免误导", "是否编造或散布虚假信息"])

theorem art107_provincial_release_limited_to_local_warning_or_event :
    (art107UnifiedSafetyInfoRelease.expected
      ⟨.relevantProvincialDrugAdmin, .established, .established, .established, .negated⟩).publisherAuthorized = .established ∧
    (art107UnifiedSafetyInfoRelease.expected
      ⟨.relevantProvincialDrugAdmin, .negated, .established, .established, .negated⟩).publisherAuthorized = .negated ∧
    (art107UnifiedSafetyInfoRelease.expected
      ⟨.unauthorizedEntity, .established, .established, .established, .negated⟩).publisherAuthorized = .negated := by
  decide

/-- 第 108 条：药品安全事件应急预案、单位处置方案演练与即时应急响应要件。 -/
@[legal_model] structure Art108Facts where
  countyOrAboveGovHasEmergencyPlan : FactStatus
  unitHasDisposalPlanWithTrainingAndDrills : FactStatus
  drugSafetyIncidentOccurred : FactStatus
  govAndUnitImmediatelyRespondedToPreventExpansion : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art108EmergencyPlanAndResponse : LegalModel (Art108Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 108) "1"
      "县级以上人民政府应当制定药品安全事件应急预案。药品上市许可持有人、药品生产企业、药品经营企业和医疗机构等应当制定本单位的药品安全事件处置方案，并组织开展培训和应急演练。")
    "县级以上政府须制定应急预案，有关单位须制定处置方案并开展培训演练；发生药品安全事件时政府与单位均须立即应对处置防止危害扩大。"
    "瞒报谎报缓报漏报药品安全事件的政府及监管部门处分见第148条与第149条。"
    (fun f =>
      let respOk := f.drugSafetyIncidentOccurred.not.or
        f.govAndUnitImmediatelyRespondedToPreventExpansion
      FactStatus.all
        [f.countyOrAboveGovHasEmergencyPlan, f.unitHasDisposalPlanWithTrainingAndDrills, respOk])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 108) "2"
        "发生药品安全事件，县级以上人民政府应当按照应急预案立即组织开展应对工作；有关单位应当立即采取有效措施进行处置，防止危害扩大。")
        "第2款明确事件发生后政府即时应对与有关单位立即处置防止危害扩大义务。"
    ])
    (externalFacts := ["政府是否制定应急预案", "单位是否制定处置方案并开展培训演练", "是否发生药品安全事件", "发生事件后是否立即响应防止危害扩大"])

theorem art108_emergency_iff (f : Art108Facts) :
    (art108EmergencyPlanAndResponse.expected f = .established ↔
      f.countyOrAboveGovHasEmergencyPlan = .established ∧
      f.unitHasDisposalPlanWithTrainingAndDrills = .established ∧
      (f.drugSafetyIncidentOccurred = .negated ∨
       f.govAndUnitImmediatelyRespondedToPreventExpansion = .established)) ∧
    (art108EmergencyPlanAndResponse.expected f = .negated ↔
      f.countyOrAboveGovHasEmergencyPlan = .negated ∨
      f.unitHasDisposalPlanWithTrainingAndDrills = .negated ∨
      (f.drugSafetyIncidentOccurred = .established ∧
       f.govAndUnitImmediatelyRespondedToPreventExpansion = .negated)) := by
  simp [art108EmergencyPlanAndResponse, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_all_cons_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 109 条：系统性风险/区域性重大隐患未消除之责任约谈、立即整改与考核纳入要件。 -/
@[legal_model] structure Art109Facts where
  drugAdminFailedDetectSystemicRiskOrEliminateHazard : FactStatus
  localGovFailedDutyOrRegionalMajorHazard : FactStatus
  principalLeaderInterviewedByCompetentAuthority : FactStatus
  immediatelyRectifiedAndRecordedInAppraisal : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art109Outcome where
  interviewTriggered : FactStatus
  accountabilityFollowUpCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art109RegulatoryAccountabilityInterview : LegalModel (Art109Facts → Art109Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 109) "1"
      "药品监督管理部门未及时发现药品安全系统性风险，未及时消除监督管理区域内药品安全隐患的，本级人民政府或者上级人民政府药品监督管理部门应当对其主要负责人进行约谈。")
    "药监部门未及时发现系统性风险/消除隐患或地方政府未履责/消除区域性重大隐患的，应当对其主要负责人进行约谈，被约谈方须立即整改并将约谈及整改情况纳入评议考核记录。"
    "未消除重大隐患引发特别重大或连续重大事件的处分追责见第148条与第149条。"
    (fun f =>
      let trig := f.drugAdminFailedDetectSystemicRiskOrEliminateHazard.or
        f.localGovFailedDutyOrRegionalMajorHazard
      let followUp := trig.not.or
        (f.principalLeaderInterviewedByCompetentAuthority.and
          f.immediatelyRectifiedAndRecordedInAppraisal)
      ⟨trig, followUp⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 109) "2"
        "地方人民政府未履行药品安全职责，未及时消除区域性重大药品安全隐患的，上级人民政府或者上级人民政府药品监督管理部门应当对其主要负责人进行约谈。")
        "第2款规定地方人民政府主要负责人被约谈情形。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 109) "3"
        "被约谈的部门和地方人民政府应当立即采取措施，对药品监督管理工作进行整改。")
        "第3款明确被约谈方立即整改义务。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 109) "4"
        "约谈情况和整改情况应当纳入有关部门和地方人民政府药品监督管理工作评议、考核记录。")
        "第4款明确约谈与整改纳入评议考核记录。"
    ])
    (externalFacts := ["药监部门是否未及时发现系统性风险或消除隐患", "地方政府是否未履责或未消除区域性重大隐患", "是否依法约谈主要负责人", "是否立即整改并纳入评议考核记录"])

theorem art109_interview_trigger_iff (f : Art109Facts) :
    ((art109RegulatoryAccountabilityInterview.expected f).interviewTriggered = .established ↔
      f.drugAdminFailedDetectSystemicRiskOrEliminateHazard = .established ∨
      f.localGovFailedDutyOrRegionalMajorHazard = .established) ∧
    ((art109RegulatoryAccountabilityInterview.expected f).interviewTriggered = .negated ↔
      f.drugAdminFailedDetectSystemicRiskOrEliminateHazard = .negated ∧
      f.localGovFailedDutyOrRegionalMajorHazard = .negated) := by
  simp [art109RegulatoryAccountabilityInterview, LegalModel.literal, fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第 110 条：禁止地方保护主义限制排斥外地药品准入要件。 -/
@[legal_model] structure Art110Facts where
  targetsNonLocalMahOrManufacturerDrugs : FactStatus
  restrictsOrExcludesViaLocalInspectionOrApproval : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art110AntiLocalProtectionism : LegalModel (Art110Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 110) "1"
      "地方人民政府及其药品监督管理部门不得以要求实施药品检验、审批等手段限制或者排斥非本地区药品上市许可持有人、药品生产企业生产的药品进入本地区。")
    "地方人民政府及其药监部门绝对禁止以要求实施药品检验、审批等手段限制或排斥非本地区持有人、生产企业的药品进入本地区。"
    "与反垄断法滥用行政权力排除限制竞争规则相衔接。"
    (fun f => (f.targetsNonLocalMahOrManufacturerDrugs.and
      f.restrictsOrExcludesViaLocalInspectionOrApproval).not)
    (externalFacts := ["是否针对非本地区持有人或生产企业的药品", "是否以要求药品检验或审批等手段限制排斥进入本地区"])

theorem art110_local_protectionism_barred (f : Art110Facts) :
    art110AntiLocalProtectionism.expected f = .negated ↔
      f.targetsNonLocalMahOrManufacturerDrugs = .established ∧
      f.restrictsOrExcludesViaLocalInspectionOrApproval = .established := by
  simp [art110AntiLocalProtectionism, LegalModel.literal, fs_not_eq_negated_iff,
    fs_and_eq_established_iff]

/-- 第 111 条：药监部门、专业技术机构及其工作人员禁止参与药品生产经营及推荐监制监销要件。 -/
@[legal_model] structure Art111Facts where
  agencyOrTechInstParticipatesInDrugBusiness : FactStatus
  agencyOrTechInstRecommendsOrSupervisesMfgSaleInItsName : FactStatus
  staffParticipatesInDrugBusiness : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art111Outcome where
  conflictOfInterestViolated : FactStatus
  impartialityCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art111RegulatoryConflictOfInterestBan : LegalModel (Art111Facts → Art111Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 111) "1"
      "药品监督管理部门及其设置或者指定的药品专业技术机构不得参与药品生产经营活动，不得以其名义推荐或者监制、监销药品。")
    "药监部门及其设置指定的专业技术机构禁止参与药品生产经营并禁止以其名义推荐或监制、监销药品；其工作人员亦禁止参与药品生产经营活动。"
    "违反本条的没收违法收入与处分见第145条。"
    (fun f =>
      let viol := anyFactStatus
        [f.agencyOrTechInstParticipatesInDrugBusiness,
         f.agencyOrTechInstRecommendsOrSupervisesMfgSaleInItsName,
         f.staffParticipatesInDrugBusiness]
      ⟨viol, viol.not⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 111) "2"
        "药品监督管理部门及其设置或者指定的药品专业技术机构的工作人员不得参与药品生产经营活动。")
        "第2款明确监管部门与专业技术机构工作人员个人禁止参与药品生产经营。"
    ])
    (externalFacts := ["部门或技术机构是否参与药品生产经营", "是否以其名义推荐或监制监销药品", "工作人员是否参与药品生产经营"])

theorem art111_conflict_violation_iff (f : Art111Facts) :
    ((art111RegulatoryConflictOfInterestBan.expected f).conflictOfInterestViolated = .established ↔
      f.agencyOrTechInstParticipatesInDrugBusiness = .established ∨
      f.agencyOrTechInstRecommendsOrSupervisesMfgSaleInItsName = .established ∨
      f.staffParticipatesInDrugBusiness = .established) ∧
    ((art111RegulatoryConflictOfInterestBan.expected f).conflictOfInterestViolated = .negated ↔
      f.agencyOrTechInstParticipatesInDrugBusiness = .negated ∧
      f.agencyOrTechInstRecommendsOrSupervisesMfgSaleInItsName = .negated ∧
      f.staffParticipatesInDrugBusiness = .negated) := by
  simp [art111RegulatoryConflictOfInterestBan, LegalModel.literal, fs_any_cons_established_iff, fs_any_nil, fs_any_cons_negated_iff]

/-- 第 112 条：五类特殊管理药品国务院特殊管理规定优先适用要件。 -/
@[legal_model] structure Art112Facts where
  isFiveSpecialManagedDrugCategory : FactStatus
  stateCouncilHasOtherSpecialManagementRules : FactStatus
  compliesWithThoseSpecialRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art112SpecialManagedDrugPrecedence : LegalModel (Art112Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 112) "1"
      "国务院对麻醉药品、精神药品、医疗用毒性药品、放射性药品、药品类易制毒化学品等有其他特殊管理规定的，依照其规定。")
    "对麻醉药品、精神药品、医疗用毒性药品、放射性药品、药品类易制毒化学品等，国务院另有特殊管理规定的，优先依照其规定执行。"
    "对应《麻醉药品和精神药品管理条例》《医疗用毒性药品管理办法》等国务院行政法规。"
    (fun f =>
      let specialApplies := f.isFiveSpecialManagedDrugCategory.and
        f.stateCouncilHasOtherSpecialManagementRules
      specialApplies.not.or f.compliesWithThoseSpecialRules)
    (externalFacts := ["是否属五类特殊管理药品", "国务院是否另有特殊管理规定", "是否遵守该特殊管理规定"])

theorem art112_special_rules_precedence_iff (f : Art112Facts) :
    (art112SpecialManagedDrugPrecedence.expected f = .established ↔
      (f.isFiveSpecialManagedDrugCategory = .negated ∨
       f.stateCouncilHasOtherSpecialManagementRules = .negated) ∨
      f.compliesWithThoseSpecialRules = .established) ∧
    (art112SpecialManagedDrugPrecedence.expected f = .negated ↔
      (f.isFiveSpecialManagedDrugCategory = .established ∧
       f.stateCouncilHasOtherSpecialManagementRules = .established) ∧
      f.compliesWithThoseSpecialRules = .negated) := by
  simp [art112SpecialManagedDrugPrecedence, LegalModel.literal, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_and_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 113 条：药品违法行为行刑双向移送与检验认定无害化处理协助要件。 -/
@[legal_model] structure Art113Facts where
  drugAdminFoundSuspectedCrime : FactStatus
  transferredTimelyToPublicSecurity : FactStatus
  judicialExemptedCrimeButAdminLiabilityNeeded : FactStatus
  judicialTransferredTimelyToDrugAdmin : FactStatus
  judicialRequestedTestingOpinionOrDisposalAssist : FactStatus
  relevantDeptsTimelyProvidedAssistance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art113CriminalAdminTwoWayTransfer : LegalModel (Art113Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 113) "1"
      "药品监督管理部门发现药品违法行为涉嫌犯罪的，应当及时将案件移送公安机关。")
    "行刑双向衔接：药监部门发现涉嫌犯罪须及时移送公安机关；司法机关认定依法不需追刑责或免予刑事处罚但需追行政责任的须及时移送药监部门；司法机关商请提供检验结论、认定意见及涉案药品无害化处理协助的有关部门须及时协助。"
    "构成犯罪依法追究刑事责任的总纲条款见第114条。"
    (fun f =>
      let adminToCrim := f.drugAdminFoundSuspectedCrime.not.or f.transferredTimelyToPublicSecurity
      let crimToAdmin := f.judicialExemptedCrimeButAdminLiabilityNeeded.not.or
        f.judicialTransferredTimelyToDrugAdmin
      let assist := f.judicialRequestedTestingOpinionOrDisposalAssist.not.or
        f.relevantDeptsTimelyProvidedAssistance
      FactStatus.all [adminToCrim, crimToAdmin, assist])
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 113) "2"
        "对依法不需要追究刑事责任或者免予刑事处罚，但应当追究行政责任的，公安机关、人民检察院、人民法院应当及时将案件移送药品监督管理部门。")
        "第2款明确反向行刑衔接（刑事不追责/免刑转行政移送）。",
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 113) "3"
        "公安机关、人民检察院、人民法院商请药品监督管理部门、生态环境主管部门等部门提供检验结论、认定意见以及对涉案药品进行无害化处理等协助的，有关部门应当及时提供，予以协助。")
        "第3款明确司法商请检验结论、认定意见及无害化处理之及时协助义务。"
    ])
    (externalFacts := ["药监是否发现涉嫌犯罪并及时移送公安", "司法机关免刑或不追刑但需追行政责任时是否及时移送药监", "司法机关商请检验认定无害化处理协助时有关部门是否及时协助"])

theorem art113_two_way_transfer_iff (f : Art113Facts) :
    (art113CriminalAdminTwoWayTransfer.expected f = .established ↔
      (f.drugAdminFoundSuspectedCrime = .negated ∨ f.transferredTimelyToPublicSecurity = .established) ∧
      (f.judicialExemptedCrimeButAdminLiabilityNeeded = .negated ∨
       f.judicialTransferredTimelyToDrugAdmin = .established) ∧
      (f.judicialRequestedTestingOpinionOrDisposalAssist = .negated ∨
       f.relevantDeptsTimelyProvidedAssistance = .established)) ∧
    (art113CriminalAdminTwoWayTransfer.expected f = .negated ↔
      (f.drugAdminFoundSuspectedCrime = .established ∧ f.transferredTimelyToPublicSecurity = .negated) ∨
      (f.judicialExemptedCrimeButAdminLiabilityNeeded = .established ∧
       f.judicialTransferredTimelyToDrugAdmin = .negated) ∨
      (f.judicialRequestedTestingOpinionOrDisposalAssist = .established ∧
       f.relevantDeptsTimelyProvidedAssistance = .negated)) := by
  simp [art113CriminalAdminTwoWayTransfer, LegalModel.literal, fs_all_cons_established_iff, fs_all_nil, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_all_cons_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-! ## 全输出字段三态普遍刻画定理（第 99、101 至 113 条） -/

theorem art99_to_art113_full_tristate_spec
    (f99 : Art99Facts) (f101 : Art101Facts) (f102 : Art102Facts) (f103 : Art103Facts)
    (f104 : Art104Facts) (f105 : Art105Facts) (f106 : Art106Facts) (f107 : Art107Facts)
    (f108 : Art108Facts) (f109 : Art109Facts) (f110 : Art110Facts) (f111 : Art111Facts)
    (f112 : Art112Facts) (f113 : Art113Facts) :
    ((art99SupervisionInspectionAndRiskControl.expected f99).subjectCooperationCompliant =
      f99.subjectCooperatesWithoutRefusalOrConcealment) ∧
    ((art99SupervisionInspectionAndRiskControl.expected f99).enforcementActionCompliant = .negated ↔
      (f99.evidenceShowsPossibleSafetyHazard = .established ∧
       f99.riskControlMeasuresTakenAndPublished = .negated) ∨
      f99.inspectorsShowedCredentialsAndKeptTradeSecrets = .negated) ∧
    (art101SamplingResultAnnouncement.expected f101 = .negated ↔
      f101.issuerIsStateCouncilOrProvincialDrugAdmin = .negated ∨
      f101.periodicallyAnnouncesSamplingResults = .negated ∨
      (f101.announcementWasImproper = .established ∧
       f101.correctedWithinOriginalAnnouncementScope = .negated)) ∧
    ((art102ReinspectionApplication.expected f102).validReinspectionTarget =
      if f102.targetInstitute.isNone then .negated else .established) ∧
    ((art102ReinspectionApplication.expected f102).timelyStartExcluded =
      withinCalendarDays f102.receiptDate f102.applicationDate 7) ∧
    ((art102ReinspectionApplication.expected f102).timelyStartIncluded =
      withinCalendarDaysInclusive f102.receiptDate f102.applicationDate 7) ∧
    ((art102ReinspectionApplication.expected f102).applicationAdmissibleStartExcluded =
      FactStatus.all
        [f102.partyObjectsToInspectionResult,
         (art102ReinspectionApplication.expected f102).validReinspectionTarget,
         withinCalendarDays f102.receiptDate f102.applicationDate 7]) ∧
    ((art102ReinspectionApplication.expected f102).applicationAdmissibleStartIncluded =
      FactStatus.all
        [f102.partyObjectsToInspectionResult,
         (art102ReinspectionApplication.expected f102).validReinspectionTarget,
         withinCalendarDaysInclusive f102.receiptDate f102.applicationDate 7]) ∧
    (art103GxpComplianceInspection.expected f103 = .negated ↔
      f103.inspectsApplicableGxpCompliance = .negated ∨
      f103.supervisesContinuousStatutoryConformity = .negated) ∧
    (art104DrugInspectorQualification.expected f104 = .negated ↔
      f104.inspectorFamiliarWithDrugLawsAndRegs = .negated ∨
      f104.inspectorPossessesPharmaceuticalExpertise = .negated) ∧
    ((art105DrugSafetyCreditArchive.expected f105).jointDisciplinarySanctionsAuthorized =
      f105.hasAdverseCreditRecord) ∧
    ((art105DrugSafetyCreditArchive.expected f105).creditSupervisionCompliant = .negated ↔
      f105.maintainsCreditArchivePublicAndUpdated = .negated ∨
      (f105.hasAdverseCreditRecord = .established ∧ f105.increasedInspectionFrequency = .negated)) ∧
    ((art106WhistleblowerProtectionAndReward.expected f106).retaliationProhibitionViolated =
      f106.employerRetaliatedAgainstInternalWhistleblower) ∧
    ((art106WhistleblowerProtectionAndReward.expected f106).agencyHandlingCompliant = .negated ↔
      f106.publishedEmailPhoneAndHandlesReportsTimely = .negated ∨
      (f106.reportVerifiedTrue = .established ∧ f106.rewardGrantedPerRegulations = .negated) ∨
      f106.whistleblowerInfoKeptConfidential = .negated) ∧
    ((art107UnifiedSafetyInfoRelease.expected f107).publisherAuthorized = .established ↔
      f107.publisher = .stateCouncilDrugAdmin ∨
      (f107.publisher = .relevantProvincialDrugAdmin ∧
       f107.impactLimitedToSpecificProvince = .established ∧
       f107.isWarningOrMajorEventInfo = .established)) ∧
    ((art107UnifiedSafetyInfoRelease.expected f107).publisherAuthorized = .negated ↔
      f107.publisher = .unauthorizedEntity ∨
      (f107.publisher = .relevantProvincialDrugAdmin ∧
       (f107.impactLimitedToSpecificProvince = .negated ∨
        f107.isWarningOrMajorEventInfo = .negated))) ∧
    ((art107UnifiedSafetyInfoRelease.expected f107).informationReleaseLawful =
      FactStatus.all
        [(art107UnifiedSafetyInfoRelease.expected f107).publisherAuthorized,
         f107.timelyAccurateComprehensiveWithExplanation,
         f107.fabricatesOrSpreadsFalseDrugSafetyInfo.not]) ∧
    (art108EmergencyPlanAndResponse.expected f108 = .negated ↔
      f108.countyOrAboveGovHasEmergencyPlan = .negated ∨
      f108.unitHasDisposalPlanWithTrainingAndDrills = .negated ∨
      (f108.drugSafetyIncidentOccurred = .established ∧
       f108.govAndUnitImmediatelyRespondedToPreventExpansion = .negated)) ∧
    ((art109RegulatoryAccountabilityInterview.expected f109).interviewTriggered = .negated ↔
      f109.drugAdminFailedDetectSystemicRiskOrEliminateHazard = .negated ∧
      f109.localGovFailedDutyOrRegionalMajorHazard = .negated) ∧
    ((art109RegulatoryAccountabilityInterview.expected f109).accountabilityFollowUpCompliant = .established ↔
      (f109.drugAdminFailedDetectSystemicRiskOrEliminateHazard = .negated ∧
       f109.localGovFailedDutyOrRegionalMajorHazard = .negated) ∨
      (f109.principalLeaderInterviewedByCompetentAuthority = .established ∧
       f109.immediatelyRectifiedAndRecordedInAppraisal = .established)) ∧
    ((art109RegulatoryAccountabilityInterview.expected f109).accountabilityFollowUpCompliant = .negated ↔
      (f109.drugAdminFailedDetectSystemicRiskOrEliminateHazard = .established ∨
       f109.localGovFailedDutyOrRegionalMajorHazard = .established) ∧
      (f109.principalLeaderInterviewedByCompetentAuthority = .negated ∨
       f109.immediatelyRectifiedAndRecordedInAppraisal = .negated)) ∧
    (art110AntiLocalProtectionism.expected f110 = .established ↔
      f110.targetsNonLocalMahOrManufacturerDrugs = .negated ∨
      f110.restrictsOrExcludesViaLocalInspectionOrApproval = .negated) ∧
    ((art111RegulatoryConflictOfInterestBan.expected f111).conflictOfInterestViolated = .negated ↔
      f111.agencyOrTechInstParticipatesInDrugBusiness = .negated ∧
      f111.agencyOrTechInstRecommendsOrSupervisesMfgSaleInItsName = .negated ∧
      f111.staffParticipatesInDrugBusiness = .negated) ∧
    ((art111RegulatoryConflictOfInterestBan.expected f111).impartialityCompliant =
      (art111RegulatoryConflictOfInterestBan.expected f111).conflictOfInterestViolated.not) ∧
    (art112SpecialManagedDrugPrecedence.expected f112 = .negated ↔
      f112.isFiveSpecialManagedDrugCategory = .established ∧
      f112.stateCouncilHasOtherSpecialManagementRules = .established ∧
      f112.compliesWithThoseSpecialRules = .negated) ∧
    (art113CriminalAdminTwoWayTransfer.expected f113 = .negated ↔
      (f113.drugAdminFoundSuspectedCrime = .established ∧
       f113.transferredTimelyToPublicSecurity = .negated) ∨
      (f113.judicialExemptedCrimeButAdminLiabilityNeeded = .established ∧
       f113.judicialTransferredTimelyToDrugAdmin = .negated) ∨
      (f113.judicialRequestedTestingOpinionOrDisposalAssist = .established ∧
       f113.relevantDeptsTimelyProvidedAssistance = .negated)) := by
  have h102 :
      ((art102ReinspectionApplication.expected f102).validReinspectionTarget =
        if f102.targetInstitute.isNone then .negated else .established) ∧
      ((art102ReinspectionApplication.expected f102).timelyStartExcluded =
        withinCalendarDays f102.receiptDate f102.applicationDate 7) ∧
      ((art102ReinspectionApplication.expected f102).timelyStartIncluded =
        withinCalendarDaysInclusive f102.receiptDate f102.applicationDate 7) ∧
      ((art102ReinspectionApplication.expected f102).applicationAdmissibleStartExcluded =
        FactStatus.all
          [f102.partyObjectsToInspectionResult,
           (art102ReinspectionApplication.expected f102).validReinspectionTarget,
           withinCalendarDays f102.receiptDate f102.applicationDate 7]) ∧
      ((art102ReinspectionApplication.expected f102).applicationAdmissibleStartIncluded =
        FactStatus.all
          [f102.partyObjectsToInspectionResult,
           (art102ReinspectionApplication.expected f102).validReinspectionTarget,
           withinCalendarDaysInclusive f102.receiptDate f102.applicationDate 7]) := by
    cases ht : f102.targetInstitute <;> simp [art102ReinspectionApplication, LegalModel.literal, ht]
  have h107 :
      ((art107UnifiedSafetyInfoRelease.expected f107).publisherAuthorized = .established ↔
        f107.publisher = .stateCouncilDrugAdmin ∨
        (f107.publisher = .relevantProvincialDrugAdmin ∧
         f107.impactLimitedToSpecificProvince = .established ∧
         f107.isWarningOrMajorEventInfo = .established)) ∧
      ((art107UnifiedSafetyInfoRelease.expected f107).publisherAuthorized = .negated ↔
        f107.publisher = .unauthorizedEntity ∨
        (f107.publisher = .relevantProvincialDrugAdmin ∧
         (f107.impactLimitedToSpecificProvince = .negated ∨
          f107.isWarningOrMajorEventInfo = .negated))) ∧
      ((art107UnifiedSafetyInfoRelease.expected f107).informationReleaseLawful =
        FactStatus.all
          [(art107UnifiedSafetyInfoRelease.expected f107).publisherAuthorized,
           f107.timelyAccurateComprehensiveWithExplanation,
           f107.fabricatesOrSpreadsFalseDrugSafetyInfo.not]) := by
    cases hp : f107.publisher <;>
      simp [art107UnifiedSafetyInfoRelease, LegalModel.literal, hp,
        fs_and_eq_established_iff, fs_and_eq_negated_iff]
  simp [art99SupervisionInspectionAndRiskControl, art101SamplingResultAnnouncement,
    art103GxpComplianceInspection,
    art104DrugInspectorQualification, art105DrugSafetyCreditArchive,
    art106WhistleblowerProtectionAndReward,
    art108EmergencyPlanAndResponse, art109RegulatoryAccountabilityInterview,
    art110AntiLocalProtectionism, art111RegulatoryConflictOfInterestBan,
    art112SpecialManagedDrugPrecedence, art113CriminalAdminTwoWayTransfer,
    LegalModel.literal,
    fs_all_cons_negated_iff, fs_all_nil_negated,
    fs_any_cons_negated_iff, fs_any_nil_negated,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff,
    and_assoc, h102, h107]

end CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.SupervisionAndInspection
