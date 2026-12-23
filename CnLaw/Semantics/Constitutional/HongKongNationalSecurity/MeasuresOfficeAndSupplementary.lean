import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国香港特别行政区维护国家安全法》特别调查措施、驻港国安公署与附则（第 43、45、48–54、58–61、63–65 条）

- 正式法名：《中华人民共和国香港特别行政区维护国家安全法》（全国目录 `cn_02_047`）
- 版本与生效：2020 年 6 月 30 日第十三届全国人民代表大会常务委员会第二十次会议通过，同日公布施行
  （官方全文见中国人大网 `http://www.npc.gov.cn/npc/c2/c30834/202007/t20200701_306793.html`，固定镜像 `lexifina/china-law@8cfb75cf/法律/香港特别行政区维护国家安全法`）
- 已建模条款：第四章未覆盖 2 条（第 43、45 条）、第五章未覆盖 11 条（第 48–54、58–61 条）与第六章未覆盖 3 条（第 63–65 条），共 16 条；与既有 `JurisdictionAndProcedure.lean`（第 36–42、44、46–47、55–57、62、66 条）及本专题前两模块合计完成《香港国安法》66/66 条全法覆盖。
- 阅读导航：
  1. 警务处国安部门七项特别措施（全量 7 项含第 6 项行政长官审批与第 7 项合理怀疑门槛）、国安委监督与实施细则授权，以及第 45 条剩余本地程序法规则（第 43、45 条）
  2. 驻港国安公署设立、四项职责（全量 4 项及第 4 项挂钩第 55 条管辖）、人员双重守法与国家监察监督、中央财政保障及中联办/特派员公署/驻军/香港国安委/外国机构协同机制（第 48–54 条）
  3. 第 55 条公署管辖案件下的辩护律师委托时点、公正审判权、如实作证义务，以及第 60 条公署执行职务豁免与第 50 条非职务行为守法边界、第 61 条港府配合义务（第 58–61 条）
  4. 三级办案保密义务、第 64 条全部 7 项内地—香港刑罚术语法定对照表（含“没收财产”对应“充公犯罪所得”边界与 `.negated`/`.undetermined` 返 `none`）与第 65 条全国人大常委会专属解释权（第 63–65 条）
- 共用计算口径与边界：
  - 所有需外部认定的事实均采用三态 `CnLaw.Organization.FactStatus`，各条定理同步刻画 `= .established` 与 `= .negated` 充要条件以数学锁定 `.undetermined` 不塌缩。
  - 严格证明第 50 条第 2 款与第 60 条第 1–2 款的交叉边界：公署人员仅在“依据本法执行职务”时享有不受香港特区管辖及免于检查搜查扣押的豁免，非职务行为既不享有第 60 条豁免，仍受第 50 条第 2 款遵守香港法律与第 3 款国家监察监督约束。
-/

namespace CnLaw.Semantics.Constitutional.HongKongNationalSecurity.MeasuresOfficeAndSupplementary

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.LawSource

/-! ## 三值逻辑辅助引理 -/

@[legal_auxiliary "三值列表合取为 negated 的充要条件（数学锁定 undetermined 不塌缩）"]
private theorem all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, List.mem_cons, exists_eq_or_imp]
    rw [← all_eq_negated_iff xs]
    cases x <;> cases FactStatus.all xs <;> simp [FactStatus.and]

@[legal_auxiliary "三值二元合取为 negated 的充要条件"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值二元析取为 established 的充要条件"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定为 established 的充要条件"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值否定为 negated 的充要条件"]
private theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

/-! ## 一、警务处国安部门七项特别措施与剩余本地诉讼程序（第 43、45 条） -/

/-- 第 43 条第 1 款明列的七项特别侦查措施。 -/
@[legal_model, legal_non_action] inductive Art43SpecialMeasure where
  | searchPremisesVehiclesAndDevices
  | surrenderTravelDocOrRestrictDeparture
  | freezeAndApplyRestraintConfiscationOrders
  | requireRemovalOfInfoOrAssistance
  | requireForeignPoliticalOrgOrAgentInfo
  | interceptionAndCovertSurveillance
  | requireAnswersMaterialsOrInformation
  deriving DecidableEq, Repr

@[legal_model] def art43SpecialMeasures : LegalModel (List Art43SpecialMeasure) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 43 "1"
    "香港特别行政区政府警务处维护国家安全部门办理危害国家安全犯罪案件时，可以采取香港特别行政区现行法律准予警方等执法部门在调查严重犯罪案件时采取的各种措施，并可以采取以下措施：\n（一）搜查可能存有犯罪证据的处所、车辆、船只、航空器以及其他有关地方和电子设备；\n（二）要求涉嫌实施危害国家安全犯罪行为的人员交出旅行证件或者限制其离境；\n（三）对用于或者意图用于犯罪的财产、因犯罪所得的收益等与犯罪相关的财产，予以冻结，申请限制令、押记令、没收令以及充公；\n（四）要求信息发布人或者有关服务商移除信息或者提供协助；\n（五）要求外国及境外政治性组织，外国及境外当局或者政治性组织的代理人提供资料；\n（六）经行政长官批准，对有合理理由怀疑涉及实施危害国家安全犯罪的人员进行截取通讯和秘密监察；\n（七）对有合理理由怀疑拥有与侦查有关的资料或者管有有关物料的人员，要求其回答问题和提交资料或者物料。").literalModel
    "第 43 条第 1 款列明警务处维护国家安全部门办理危害国家安全犯罪案件时的七项特别措施，其中第（六）项截取通讯和秘密监察明文以“经行政长官批准”且“有合理理由怀疑”为双前置门槛，第（七）项要求“有合理理由怀疑”。"
    "各措施具体申请与手令程序由第 43 条第 3 款授权行政长官会同国安委制定的《第四十三条实施细则》进一步规定。"
    [.searchPremisesVehiclesAndDevices, .surrenderTravelDocOrRestrictDeparture,
     .freezeAndApplyRestraintConfiscationOrders, .requireRemovalOfInfoOrAssistance,
     .requireForeignPoliticalOrgOrAgentInfo, .interceptionAndCovertSurveillance,
     .requireAnswersMaterialsOrInformation]

@[legal_model] def art43SpecialMeasuresMapping : EnumerationMapping art43SpecialMeasures :=
  art43SpecialMeasures.mapAtoms
    [("搜查可能存有犯罪证据的处所、车辆、船只、航空器以及其他有关地方和电子设备", .searchPremisesVehiclesAndDevices),
     ("要求涉嫌实施危害国家安全犯罪行为的人员交出旅行证件或者限制其离境", .surrenderTravelDocOrRestrictDeparture),
     ("对用于或者意图用于犯罪的财产、因犯罪所得的收益等与犯罪相关的财产，予以冻结，申请限制令、押记令、没收令以及充公", .freezeAndApplyRestraintConfiscationOrders),
     ("要求信息发布人或者有关服务商移除信息或者提供协助", .requireRemovalOfInfoOrAssistance),
     ("要求外国及境外政治性组织，外国及境外当局或者政治性组织的代理人提供资料", .requireForeignPoliticalOrgOrAgentInfo),
     ("经行政长官批准，对有合理理由怀疑涉及实施危害国家安全犯罪的人员进行截取通讯和秘密监察", .interceptionAndCovertSurveillance),
     ("对有合理理由怀疑拥有与侦查有关的资料或者管有有关物料的人员，要求其回答问题和提交资料或者物料", .requireAnswersMaterialsOrInformation)]

@[legal_model] structure Art43MeasureFacts where
  isPoliceNsDeptHandlingNsCase : FactStatus
  isOtherAuthorizedAgencyTakingArt43P1Measure : FactStatus
  measure : Art43SpecialMeasure
  measureObjectPreconditionMet : FactStatus
  chiefExecutiveApproved : FactStatus
  reasonableSuspicionExists : FactStatus
  ceWithCommitteeAuthorizedForRules : FactStatus

@[legal_model] structure Art43Outcome where
  measureAuthorizedByPrimaryStatute : FactStatus
  institutionalSupervisionDutyExists : FactStatus
  concreteMeasureSupervisionTriggered : FactStatus
  implementationRulesAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43MeasureGate : LegalModel (Art43MeasureFacts → Art43Outcome) :=
  art43SpecialMeasures.withExpected
    (fun f =>
      let specificGate := match f.measure with
        | .interceptionAndCovertSurveillance => f.chiefExecutiveApproved.and f.reasonableSuspicionExists
        | .requireAnswersMaterialsOrInformation => f.reasonableSuspicionExists
        | _ => f.measureObjectPreconditionMet
      { measureAuthorizedByPrimaryStatute := f.isPoliceNsDeptHandlingNsCase.and specificGate
        institutionalSupervisionDutyExists := FactStatus.ofBool (art43SpecialMeasures.expected.contains f.measure)
        concreteMeasureSupervisionTriggered :=
          f.isPoliceNsDeptHandlingNsCase.or f.isOtherAuthorizedAgencyTakingArt43P1Measure
        implementationRulesAuthority := f.ceWithCommitteeAuthorizedForRules })
    (conclusion := "第 1 款权限严格限于警务处维护国家安全部门办理危害国家安全犯罪案件，且第（一）至（五）项须同时满足对应法定对象要件（`measureObjectPreconditionMet`），第（六）项须经行政长官批准且存在合理怀疑，第（七）项须存在合理怀疑；第 2 款区分国安委的常态制度性监督职责（`institutionalSupervisionDutyExists`）与对警务处国安部门或其他依法采取第 1 款措施的有关执法机构之具体行为监督（`concreteMeasureSupervisionTriggered`，换其他依法执法机构不丢失监督，亦不反向授予其他机构第 1 款权力）；第 3 款 `implementationRulesAuthority` 如实传递外部核定之行政长官会同国安委联合制定权结果。")
    (scopeNote := "第（一）至（五）项的法定对象要件分别为：可能存有犯罪证据的处所/车辆/设备、涉嫌实施危害国安犯罪的人员、与犯罪相关的财产、信息发布人或有关服务商、外国/境外政治性组织或其代理人（具体手令与申请程序另见自 2020-07-07 施行、2026-03-23 修订之《第四十三条实施细则》）；第 3 款输出仅传递外部核定之联合主体授权判断，不独立推出行政长官单独行事的制定权。")

theorem art43_item6_interception_requires_ce_approval_and_suspicion (f : Art43MeasureFacts) :
    (art43MeasureGate.expected f).institutionalSupervisionDutyExists = .established ∧
    (art43MeasureGate.expected f).concreteMeasureSupervisionTriggered =
      f.isPoliceNsDeptHandlingNsCase.or f.isOtherAuthorizedAgencyTakingArt43P1Measure ∧
    (art43MeasureGate.expected f).implementationRulesAuthority = f.ceWithCommitteeAuthorizedForRules ∧
    (f.measure = .interceptionAndCovertSurveillance →
      (art43MeasureGate.expected f).measureAuthorizedByPrimaryStatute =
        f.isPoliceNsDeptHandlingNsCase.and (f.chiefExecutiveApproved.and f.reasonableSuspicionExists)) ∧
    (f.measure = .requireAnswersMaterialsOrInformation →
      (art43MeasureGate.expected f).measureAuthorizedByPrimaryStatute =
        f.isPoliceNsDeptHandlingNsCase.and f.reasonableSuspicionExists) ∧
    (f.measure ≠ .interceptionAndCovertSurveillance →
      f.measure ≠ .requireAnswersMaterialsOrInformation →
      (art43MeasureGate.expected f).measureAuthorizedByPrimaryStatute =
        f.isPoliceNsDeptHandlingNsCase.and f.measureObjectPreconditionMet) := by
  rcases f with ⟨dept, otherAg, m, obj, ce, susp, rules⟩
  have hmem : art43SpecialMeasures.expected.contains m = true := by cases m <;> decide
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_⟩
  · change FactStatus.ofBool (art43SpecialMeasures.expected.contains m) = .established
    rw [hmem]; rfl
  · intro hm; subst hm; rfl
  · intro hm; subst hm; rfl
  · intro h1 h2
    cases m <;> try contradiction
    all_goals rfl

/-- 第 43 条对象要件与跨执法机构监督分离定理：
（1）第（一）至（五）项对不符合对象要件（如无关设备/非涉嫌者/无犯罪关联财产/无关旁人/普通本地商户）均返回 `.negated`，对象未明时返回 `.undetermined`；
（2）其他有权执法机构依法采取第 1 款措施时，第 2 款国安委具体监督保持 `.established`，同时第 1 款警务处国安部门专属主法条授权仍为 `.negated`（不反向扩权）；
（3）未采取具体措施时，具体行为监督为 `.negated` 而制度性监督职责仍为 `.established`。 -/
theorem art43_object_preconditions_and_other_agency_supervision :
    (art43MeasureGate.expected ⟨.established, .negated, .searchPremisesVehiclesAndDevices, .negated, .negated, .negated, .established⟩).measureAuthorizedByPrimaryStatute = .negated ∧
    (art43MeasureGate.expected ⟨.established, .negated, .searchPremisesVehiclesAndDevices, .undetermined, .negated, .negated, .established⟩).measureAuthorizedByPrimaryStatute = .undetermined ∧
    (art43MeasureGate.expected ⟨.negated, .established, .searchPremisesVehiclesAndDevices, .established, .negated, .negated, .established⟩).concreteMeasureSupervisionTriggered = .established ∧
    (art43MeasureGate.expected ⟨.negated, .established, .searchPremisesVehiclesAndDevices, .established, .negated, .negated, .established⟩).measureAuthorizedByPrimaryStatute = .negated ∧
    (art43MeasureGate.expected ⟨.negated, .negated, .searchPremisesVehiclesAndDevices, .negated, .negated, .negated, .established⟩).concreteMeasureSupervisionTriggered = .negated ∧
    (art43MeasureGate.expected ⟨.negated, .negated, .searchPremisesVehiclesAndDevices, .negated, .negated, .negated, .established⟩).institutionalSupervisionDutyExists = .established :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 第 45 条明列的香港特区四级审理危害国家安全犯罪案件的法院。 -/
@[legal_model, legal_non_action] inductive HksarTrialCourt where
  | magistratesCourt
  | districtCourt
  | highCourt
  | courtOfFinalAppeal
  deriving DecidableEq, Repr

@[legal_model] def art45Courts : LegalModel (List HksarTrialCourt) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 45 "1"
    "除本法另有规定外，裁判法院、区域法院、高等法院和终审法院应当按照香港特别行政区的其他法律处理就危害国家安全犯罪案件提起的刑事检控程序。").literalModel
    "第 45 条明列裁判法院、区域法院、高等法院与终审法院四级法院，确立“本法另有规定优先，否则适用香港特区其他法律”的剩余程序适用规则。"
    "与第 41 条第 1 款及第 62 条本法优先规则一致。"
    [.magistratesCourt, .districtCourt, .highCourt, .courtOfFinalAppeal]

@[legal_model] def art45CourtsMapping : EnumerationMapping art45Courts :=
  art45Courts.mapAtoms
    [("裁判法院", .magistratesCourt),
     ("区域法院", .districtCourt),
     ("高等法院", .highCourt),
     ("终审法院", .courtOfFinalAppeal)]

@[legal_model] structure Art45Facts where
  court : Option HksarTrialCourt
  nslProvidesOtherwise : FactStatus

@[legal_model] def art45ResidualLocalLaw : LegalModel (Art45Facts → FactStatus) :=
  art45Courts.withExpected
    (fun f =>
      match f.court with
      | none => .undetermined
      | some c => (FactStatus.ofBool (art45Courts.expected.contains c)).and f.nslProvidesOtherwise.not)
    (conclusion := "四级香港法院处理危害国家安全犯罪刑事检控程序时，仅在本法未另有规定时适用香港特区其他法律。")
    (scopeNote := "本法另有规定（如第 42 条保释、第 44 条指定法官、第 46 条三人审判庭、第 47 条证明书）时优先适用本法。")

theorem art45_other_hk_law_applies_iff_no_nsl_override (c : HksarTrialCourt) (ov : FactStatus) :
    art45ResidualLocalLaw.expected ⟨some c, ov⟩ = ov.not ∧
    art45ResidualLocalLaw.expected ⟨none, ov⟩ = .undetermined := by
  have hmem : art45Courts.expected.contains c = true := by cases c <;> decide
  refine ⟨?_, rfl⟩
  change (FactStatus.ofBool (art45Courts.expected.contains c)).and ov.not = ov.not
  rw [hmem, FactStatus.ofBool, FactStatus.established_and]

/-! ## 二、中央人民政府驻港维护国家安全公署（第 48–54、58–61 条） -/

@[legal_model] structure Art48OsnsFacts where
  establishedByCpgInHksar : FactStatus
  staffJointlyDispatchedByCpgNsOrgans : FactStatus
  actsAccordingToLaw : FactStatus

@[legal_model] def art48OsnsEstablishment : LegalModel (Art48OsnsFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 48 "1"
    "中央人民政府在香港特别行政区设立维护国家安全公署。中央人民政府驻香港特别行政区维护国家安全公署依法履行维护国家安全职责，行使相关权力。").literalModel
    "驻港国安公署由中央人民政府设立、人员由中央人民政府维护国家安全有关机关联合派出，并依法履职行权。"
    "公署具体四项职责与管辖门槛见第 49、55 条。"
    (fun f => FactStatus.all [f.establishedByCpgInHksar, f.staffJointlyDispatchedByCpgNsOrgans, f.actsAccordingToLaw])
    (supporting := [.related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 48 "2"
      "驻香港特别行政区维护国家安全公署人员由中央人民政府维护国家安全的有关机关联合派出。")
      "第 48 条第 2 款规定人员联合派出机制。"])

theorem art48_osns_establishment_iff (f : Art48OsnsFacts) :
    (art48OsnsEstablishment.expected f = .established ↔
      f.establishedByCpgInHksar = .established ∧
      f.staffJointlyDispatchedByCpgNsOrgans = .established ∧
      f.actsAccordingToLaw = .established) ∧
    (art48OsnsEstablishment.expected f = .negated ↔
      f.establishedByCpgInHksar = .negated ∨
      f.staffJointlyDispatchedByCpgNsOrgans = .negated ∨
      f.actsAccordingToLaw = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  exact ⟨by rw [FactStatus.all_eq_established_iff]; simp, by rw [all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]⟩

/-- 第 49 条驻港国安公署的四项法定职责。 -/
@[legal_model, legal_non_action] inductive OsnsDuty where
  | analyzeSituationAndAdviseStrategyPolicy
  | superviseGuideCoordinateSupportHksar
  | collectAnalyzeNsIntel
  | handleNsCrimesAccordingToLaw
  deriving DecidableEq, Repr

@[legal_model] def art49OsnsDuties : LegalModel (List OsnsDuty) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 49 "1"
    "驻香港特别行政区维护国家安全公署的职责为：\n（一）分析研判香港特别行政区维护国家安全形势，就维护国家安全重大战略和重要政策提出意见和建议；\n（二）监督、指导、协调、支持香港特别行政区履行维护国家安全的职责；\n（三）收集分析国家安全情报信息；\n（四）依法办理危害国家安全犯罪案件。").literalModel
    "第 49 条明列驻港国安公署的四项职责；第（四）项直接办理犯罪案件须以第 55 条管辖触发为前提。"
    "第（二）项明确公署对香港特区履行维护国家安全职责负监督、指导、协调、支持职责。"
    [.analyzeSituationAndAdviseStrategyPolicy, .superviseGuideCoordinateSupportHksar,
     .collectAnalyzeNsIntel, .handleNsCrimesAccordingToLaw]

@[legal_model] def art49OsnsDutiesMapping : EnumerationMapping art49OsnsDuties :=
  art49OsnsDuties.mapAtoms
    [("分析研判香港特别行政区维护国家安全形势，就维护国家安全重大战略和重要政策提出意见和建议", .analyzeSituationAndAdviseStrategyPolicy),
     ("监督、指导、协调、支持香港特别行政区履行维护国家安全的职责", .superviseGuideCoordinateSupportHksar),
     ("收集分析国家安全情报信息", .collectAnalyzeNsIntel),
     ("依法办理危害国家安全犯罪案件", .handleNsCrimesAccordingToLaw)]

@[legal_model] structure Art49DutyFacts where
  isOsns : FactStatus
  duty : OsnsDuty
  art55JurisdictionTriggered : FactStatus

@[legal_model] def art49OsnsCompetence : LegalModel (Art49DutyFacts → FactStatus) :=
  art49OsnsDuties.withExpected
    (fun f =>
      let gate := match f.duty with
        | .handleNsCrimesAccordingToLaw => f.art55JurisdictionTriggered
        | _ => .established
      f.isOsns.and gate)
    (conclusion := "驻港国安公署前三项职责常态行使，第（四）项直接办理危害国家安全犯罪案件须以第 55 条管辖成立为前提。")
    (scopeNote := "第 55 条三要件具体审查另见既有 `JurisdictionAndProcedure.lean`。")

theorem art49_case_handling_requires_art55 (f : Art49DutyFacts) :
    (f.duty = .handleNsCrimesAccordingToLaw →
      art49OsnsCompetence.expected f = f.isOsns.and f.art55JurisdictionTriggered) ∧
    (f.duty ≠ .handleNsCrimesAccordingToLaw →
      art49OsnsCompetence.expected f = f.isOsns) := by
  rcases f with ⟨osns, d, a55⟩
  constructor
  · intro hd; subst hd; rfl
  · intro hd
    cases d
    · exact FactStatus.and_established osns
    · exact FactStatus.and_established osns
    · exact FactStatus.and_established osns
    · contradiction

/-- 第 50 条驻港国安公署及其人员的依法履职、双重守法（全国性法律 + 香港特区法律）与国家监察监督义务。 -/
@[legal_model] structure Art50ComplianceFacts where
  strictlyFollowsLawAndSupervision : FactStatus
  infringesAnyLawfulRights : FactStatus
  obeysNationalLaws : FactStatus
  obeysHksarLaws : FactStatus
  subjectToNationalSupervisoryOrgans : FactStatus

@[legal_model] def art50OsnsCompliance : LegalModel (Art50ComplianceFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 50 "2"
    "驻香港特别行政区维护国家安全公署人员除须遵守全国性法律外，还应当遵守香港特别行政区法律。").literalModel
    "公署及其人员合规须同时满足：严格依法履职接受监督、不侵害任何个人和组织合法权益、遵守全国性法律、遵守香港特区法律并依法接受国家监察机关监督。"
    "与第 60 条执行职务豁免衔接：第 60 条仅豁免“依据本法执行职务的行为”不受香港特区管辖，非职务行为既不享豁免且仍受本条双重守法与监察监督约束。"
    (fun f => FactStatus.all [f.strictlyFollowsLawAndSupervision, f.infringesAnyLawfulRights.not,
      f.obeysNationalLaws, f.obeysHksarLaws, f.subjectToNationalSupervisoryOrgans])
    (supporting := [
      .related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 50 "1"
        "驻香港特别行政区维护国家安全公署应当严格依法履行职责，依法接受监督，不得侵害任何个人和组织的合法权益。")
        "第 50 条第 1 款依法履职与不得侵害合法权益义务。",
      .related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 50 "3"
        "驻香港特别行政区维护国家安全公署人员依法接受国家监察机关的监督。")
        "第 50 条第 3 款接受国家监察机关监督。"])

theorem art50_osns_compliance_iff (f : Art50ComplianceFacts) :
    (art50OsnsCompliance.expected f = .established ↔
      f.strictlyFollowsLawAndSupervision = .established ∧
      f.infringesAnyLawfulRights = .negated ∧
      f.obeysNationalLaws = .established ∧
      f.obeysHksarLaws = .established ∧
      f.subjectToNationalSupervisoryOrgans = .established) ∧
    (art50OsnsCompliance.expected f = .negated ↔
      f.strictlyFollowsLawAndSupervision = .negated ∨
      f.infringesAnyLawfulRights = .established ∨
      f.obeysNationalLaws = .negated ∨
      f.obeysHksarLaws = .negated ∨
      f.subjectToNationalSupervisoryOrgans = .negated) := by
  change (FactStatus.all _ = .established ↔ _) ∧ (FactStatus.all _ = .negated ↔ _)
  constructor
  · rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, not_eq_established_iff]
  · rw [all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, not_eq_negated_iff]

@[legal_model] structure Art51FundingFacts where
  isOsnsExpenditure : FactStatus
  fundedByCentralFinance : FactStatus

@[legal_model] def art51OsnsCentralFunding : LegalModel (Art51FundingFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 51 "1"
    "驻香港特别行政区维护国家安全公署的经费由中央财政保障。").literalModel
    "驻港国安公署经费由中央财政保障（区别于第 19 条香港特区维护国家安全开支由特区政府一般收入拨款）。"
    "不从香港特区政府一般收入列支公署经费。"
    (fun f => f.isOsnsExpenditure.and f.fundedByCentralFinance)

theorem art51_central_funding_iff (f : Art51FundingFacts) :
    (art51OsnsCentralFunding.expected f = .established ↔
      f.isOsnsExpenditure = .established ∧ f.fundedByCentralFinance = .established) ∧
    (art51OsnsCentralFunding.expected f = .negated ↔
      f.isOsnsExpenditure = .negated ∨ f.fundedByCentralFinance = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩

/-- 第 52 条驻港国安公署协同联系的三家中央驻港机构。 -/
@[legal_model, legal_non_action] inductive CentralOrganInHk where
  | liaisonOffice
  | mfaCommissionersOffice
  | plaHongKongGarrison
  deriving DecidableEq, Repr

@[legal_model] def art52CentralOrgansInHk : LegalModel (List CentralOrganInHk) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 52 "1"
    "驻香港特别行政区维护国家安全公署应当加强与中央人民政府驻香港特别行政区联络办公室、外交部驻香港特别行政区特派员公署、中国人民解放军驻香港部队的工作联系和工作协同。").literalModel
    "第 52 条明列驻港国安公署须加强工作联系与协同的三家中央驻港机构。"
    "各机构仍依基本法与驻军法等行使各自法定职权。"
    [.liaisonOffice, .mfaCommissionersOffice, .plaHongKongGarrison]

@[legal_model] def art52CentralOrgansInHkMapping : EnumerationMapping art52CentralOrgansInHk :=
  art52CentralOrgansInHk.mapAtoms
    [("中央人民政府驻香港特别行政区联络办公室", .liaisonOffice),
     ("外交部驻香港特别行政区特派员公署", .mfaCommissionersOffice),
     ("中国人民解放军驻香港部队", .plaHongKongGarrison)]

@[legal_model] structure Art52CoordFacts where
  coordinatedWith : CentralOrganInHk → FactStatus

@[legal_model] def art52CentralOrgansCoordination : LegalModel (Art52CoordFacts → FactStatus) :=
  art52CentralOrgansInHk.withExpected
    (fun f => FactStatus.all (art52CentralOrgansInHk.expected.map f.coordinatedWith))
    (conclusion := "驻港国安公署须与中联办、外交部驻港特派员公署及解放军驻港部队全部三家中央驻港机构建立工作联系与协同。")
    (scopeNote := "仅刻画第 52 条横向协同义务。")

theorem art52_coordination_iff (f : Art52CoordFacts) :
    (art52CentralOrgansCoordination.expected f = .established ↔
      ∀ o ∈ art52CentralOrgansInHk.expected, f.coordinatedWith o = .established) ∧
    (art52CentralOrgansCoordination.expected f = .negated ↔
      ∃ o ∈ art52CentralOrgansInHk.expected, f.coordinatedWith o = .negated) := by
  change (FactStatus.all (art52CentralOrgansInHk.expected.map f.coordinatedWith) = .established ↔ _) ∧
    (FactStatus.all (art52CentralOrgansInHk.expected.map f.coordinatedWith) = .negated ↔ _)
  constructor
  · rw [FactStatus.all_eq_established_iff]
    constructor
    · exact fun h o ho => h _ (List.mem_map_of_mem ho)
    · intro h x hx; rcases List.mem_map.mp hx with ⟨o, ho, rfl⟩; exact h o ho
  · rw [all_eq_negated_iff]
    constructor
    · rintro ⟨x, hx, hneg⟩; rcases List.mem_map.mp hx with ⟨o, ho, rfl⟩; exact ⟨o, ho, hneg⟩
    · rintro ⟨o, ho, hneg⟩; exact ⟨_, List.mem_map_of_mem ho, hneg⟩

@[legal_model] structure Art53HkCoordFacts where
  osnsCommitteeCoordMechanismBuilt : FactStatus
  osnsWorkingDeptsHksarOrgansCollabBuilt : FactStatus

@[legal_model] def art53HkCoordinationMechanisms : LegalModel (Art53HkCoordFacts → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 53 "1"
    "驻香港特别行政区维护国家安全公署应当与香港特别行政区维护国家安全委员会建立协调机制，监督、指导香港特别行政区维护国家安全工作。").literalModel
    "第一分量为第 53 条第 1 款公署与香港国安委的协调与监督指导机制；第二分量为第 53 条第 2 款公署工作部门与香港特区有关国安机关的协作机制（信息共享与行动配合）。"
    "双层机制分设，兼顾决策协调与行动协作。"
    (fun f => (f.osnsCommitteeCoordMechanismBuilt, f.osnsWorkingDeptsHksarOrgansCollabBuilt))
    (supporting := [.related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 53 "2"
      "驻香港特别行政区维护国家安全公署的工作部门应当与香港特别行政区维护国家安全的有关机关建立协作机制，加强信息共享和行动配合。")
      "第 53 条第 2 款规定工作部门间协作机制。"])

theorem art53_dual_coordination_iff (f : Art53HkCoordFacts) :
    art53HkCoordinationMechanisms.expected f =
      (f.osnsCommitteeCoordMechanismBuilt, f.osnsWorkingDeptsHksarOrgansCollabBuilt) := rfl

/-- 第 54 条加强管理和服务的三类在港外国/境外机构与组织。 -/
@[legal_model, legal_non_action] inductive Art54ManagedEntity where
  | foreignOrIntlOrgOfficeInHk
  | foreignOrExternalNgoInHk
  | foreignOrExternalNewsAgencyInHk
  deriving DecidableEq, Repr

@[legal_model] def art54ManagedEntities : LegalModel (List Art54ManagedEntity) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 54 "1"
    "驻香港特别行政区维护国家安全公署、外交部驻香港特别行政区特派员公署会同香港特别行政区政府采取必要措施，加强对外国和国际组织驻香港特别行政区机构、在香港特别行政区的外国和境外非政府组织和新闻机构的管理和服务。").literalModel
    "第 54 条明确由驻港国安公署、外交部驻港特派员公署会同香港特区政府共同对三类在港外国/境外机构加强管理和服务。"
    "措施须为“必要措施”且兼顾管理与服务并遵守相关国际法与香港基本法。"
    [.foreignOrIntlOrgOfficeInHk, .foreignOrExternalNgoInHk, .foreignOrExternalNewsAgencyInHk]

@[legal_model] def art54ManagedEntitiesMapping : EnumerationMapping art54ManagedEntities :=
  art54ManagedEntities.mapAtoms
    [("外国和国际组织驻香港特别行政区机构", .foreignOrIntlOrgOfficeInHk),
     ("在香港特别行政区的外国和境外非政府组织", .foreignOrExternalNgoInHk),
     ("新闻机构", .foreignOrExternalNewsAgencyInHk)]

@[legal_model] structure Art54ManagementFacts where
  triAgencyJointAction : FactStatus
  entity : Option Art54ManagedEntity
  measuresNecessary : FactStatus

@[legal_model] def art54ForeignOrgManagement : LegalModel (Art54ManagementFacts → FactStatus) :=
  art54ManagedEntities.withExpected
    (fun f =>
      match f.entity with
      | none => .undetermined
      | some e =>
        FactStatus.all [f.triAgencyJointAction,
          FactStatus.ofBool (art54ManagedEntities.expected.contains e), f.measuresNecessary])
    (conclusion := "驻港国安公署、特派员公署会同香港特区政府三方协同且措施必要时，可对三类明列在港外国/境外机构加强管理和服务。")
    (scopeNote := "仅限本条三类明列主体，不自动涵盖本地一般民间团体。")

theorem art54_management_iff (e : Art54ManagedEntity) (joint nec : FactStatus) :
    (art54ForeignOrgManagement.expected ⟨joint, some e, nec⟩ = .established ↔
      joint = .established ∧ nec = .established) ∧
    (art54ForeignOrgManagement.expected ⟨joint, some e, nec⟩ = .negated ↔
      joint = .negated ∨ nec = .negated) ∧
    art54ForeignOrgManagement.expected ⟨joint, none, nec⟩ = .undetermined := by
  have hmem : art54ManagedEntities.expected.contains e = true := by cases e <;> decide
  refine ⟨?_, ?_, rfl⟩
  · change FactStatus.all [joint, FactStatus.ofBool (art54ManagedEntities.expected.contains e), nec] = .established ↔ _
    rw [hmem, FactStatus.all_eq_established_iff]; simp [FactStatus.ofBool]
  · change FactStatus.all [joint, FactStatus.ofBool (art54ManagedEntities.expected.contains e), nec] = .negated ↔ _
    rw [hmem, all_eq_negated_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, FactStatus.ofBool, reduceCtorEq, false_or]

@[legal_model] structure Art58RightsFacts where
  isArt55OsnsJurisdiction : FactStatus
  firstInterrogatedByOsns : FactStatus
  coerciveMeasureTakenByOsns : FactStatus
  lawfullyArrestedOrDetained : FactStatus

@[legal_model] structure Art58RightsOutcome where
  rightToRetainDefenceLawyer : FactStatus
  rightToTimelyFairJudicialTrial : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58Art55ProceduralRights : LegalModel (Art58RightsFacts → Art58RightsOutcome) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 58 "1"
    "根据本法第五十五条规定管辖案件时，犯罪嫌疑人自被驻香港特别行政区维护国家安全公署第一次讯问或者采取强制措施之日起，有权委托律师作为辩护人。辩护律师可以依法为犯罪嫌疑人、被告人提供法律帮助。").literalModel
    "在第 55 条公署管辖案件中：（1）自第一次讯问或者采取强制措施之日起（二者先发生者即触发）犯罪嫌疑人有权委托辩护律师；（2）被合法拘捕后享有尽早接受司法机关公正审判的权利。"
    "具体辩护律师执业与会见程序另依第 57 条适用《中华人民共和国刑事诉讼法》规定。"
    (fun f =>
      { rightToRetainDefenceLawyer := f.isArt55OsnsJurisdiction.and (f.firstInterrogatedByOsns.or f.coerciveMeasureTakenByOsns)
        rightToTimelyFairJudicialTrial := f.isArt55OsnsJurisdiction.and f.lawfullyArrestedOrDetained })
    (supporting := [.related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 58 "2"
      "犯罪嫌疑人、被告人被合法拘捕后，享有尽早接受司法机关公正审判的权利。")
      "第 58 条第 2 款规定尽早接受司法机关公正审判权。"])

theorem art58_defence_lawyer_right_iff (f : Art58RightsFacts) :
    ((art58Art55ProceduralRights.expected f).rightToRetainDefenceLawyer = .established ↔
      f.isArt55OsnsJurisdiction = .established ∧
      (f.firstInterrogatedByOsns = .established ∨ f.coerciveMeasureTakenByOsns = .established)) ∧
    ((art58Art55ProceduralRights.expected f).rightToRetainDefenceLawyer = .negated ↔
      f.isArt55OsnsJurisdiction = .negated ∨
      (f.firstInterrogatedByOsns = .negated ∧ f.coerciveMeasureTakenByOsns = .negated)) ∧
    ((art58Art55ProceduralRights.expected f).rightToTimelyFairJudicialTrial = .established ↔
      f.isArt55OsnsJurisdiction = .established ∧ f.lawfullyArrestedOrDetained = .established) ∧
    ((art58Art55ProceduralRights.expected f).rightToTimelyFairJudicialTrial = .negated ↔
      f.isArt55OsnsJurisdiction = .negated ∨ f.lawfullyArrestedOrDetained = .negated) := by
  refine ⟨?_, ?_, FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩
  · change f.isArt55OsnsJurisdiction.and (f.firstInterrogatedByOsns.or f.coerciveMeasureTakenByOsns) = .established ↔ _
    rw [FactStatus.and_eq_established_iff, or_eq_established_iff]
  · change f.isArt55OsnsJurisdiction.and (f.firstInterrogatedByOsns.or f.coerciveMeasureTakenByOsns) = .negated ↔ _
    rw [and_eq_negated_iff, FactStatus.or_eq_negated_iff]

@[legal_model] structure Art59WitnessFacts where
  isArt55OsnsJurisdiction : FactStatus
  knowsNslCrimeCaseFacts : FactStatus

@[legal_model] def art59TruthfulTestimonyDuty : LegalModel (Art59WitnessFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 59 "1"
    "根据本法第五十五条规定管辖案件时，任何人如果知道本法规定的危害国家安全犯罪案件情况，都有如实作证的义务。").literalModel
    "在第 55 条公署管辖案件中，知悉本法危害国家安全犯罪案件情况的任何人均负如实作证义务。"
    "对应《刑事诉讼法》第 62 条证人作证规则，不区分居民身份。"
    (fun f => f.isArt55OsnsJurisdiction.and f.knowsNslCrimeCaseFacts)

theorem art59_witness_duty_iff (f : Art59WitnessFacts) :
    (art59TruthfulTestimonyDuty.expected f = .established ↔
      f.isArt55OsnsJurisdiction = .established ∧ f.knowsNslCrimeCaseFacts = .established) ∧
    (art59TruthfulTestimonyDuty.expected f = .negated ↔
      f.isArt55OsnsJurisdiction = .negated ∨ f.knowsNslCrimeCaseFacts = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩

/-- 第 60 条驻港国安公署及其人员、车辆的职务豁免边界模型（严格区分第 1 款行为管辖主体与第 2 款人员及车辆免检搜扣对象）。 -/
@[legal_model] structure Art60ImmunityFacts where
  isOsnsOrPersonnel : FactStatus
  isOsnsVehicleOrConveyance : FactStatus
  performingDutyUnderNsl : FactStatus
  holdsOsnsCredentialsOrCert : FactStatus
  otherHksarRightsAndImmunitiesPreserved : FactStatus

@[legal_model] structure Art60ImmunityOutcome where
  exemptFromHksarJurisdiction : FactStatus
  exemptFromHksarInspectionSearchDetention : FactStatus
  otherStatutoryRightsPreserved : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art60OsnsImmunity : LegalModel (Art60ImmunityFacts → Art60ImmunityOutcome) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 60 "1"
    "驻香港特别行政区维护国家安全公署及其人员依据本法执行职务的行为，不受香港特别行政区管辖。").literalModel
    "第 60 条第 1 款管辖豁免仅及于驻港国安公署及其人员依据本法执行职务的行为（不自动赋予单纯车辆第 1 款行为管辖豁免）；第 2 款免受香港执法人员检查、搜查和扣押同时覆盖持有公署制发证件或证明文件且在执行职务时的人员和车辆等；第 3 款保留驻港国安公署及其人员依香港特区法律享有的其他权利和豁免。"
    "非职务私人行为即便持证亦不享有第 1、2 款豁免；持证执行职务的公署车辆享有第 2 款免受检查搜查扣押豁免而不触发第 1 款行为管辖豁免，未持证车辆不享有第 2 款豁免。"
    (fun f =>
      let p2Subject := f.isOsnsOrPersonnel.or f.isOsnsVehicleOrConveyance
      { exemptFromHksarJurisdiction := f.isOsnsOrPersonnel.and f.performingDutyUnderNsl
        exemptFromHksarInspectionSearchDetention :=
          FactStatus.all [p2Subject, f.performingDutyUnderNsl, f.holdsOsnsCredentialsOrCert]
        otherStatutoryRightsPreserved := f.isOsnsOrPersonnel.and f.otherHksarRightsAndImmunitiesPreserved })
    (supporting := [
      .related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 60 "2"
        "持有驻香港特别行政区维护国家安全公署制发的证件或者证明文件的人员和车辆等在执行职务时不受香港特别行政区执法人员检查、搜查和扣押。")
        "第 60 条第 2 款执行职务且持证件的人员和车辆等免受检查搜查扣押。",
      .related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 60 "3"
        "驻香港特别行政区维护国家安全公署及其人员享有香港特别行政区法律规定的其他权利和豁免。")
        "第 60 条第 3 款其他权利和豁免。"])

/-- 跨条文边界定理（第 50 条第 2–3 款 vs 第 60 条第 1–3 款）：
当公署人员并非依据本法执行职务（例如非职务私人行为）时，即使持有公署证件，也不享有第 60 条第 1 款管辖豁免与第 2 款免受检查搜查扣押豁免（均为 `.negated`），同时第 3 款依香港特区法律享有的其他权利和豁免仍按输入保留，且若违反香港特区法律即违背第 50 条合规义务。 -/
theorem art50_art60_non_duty_acts_not_immune :
    art60OsnsImmunity.expected ⟨.established, .negated, .negated, .established, .established⟩ =
      ⟨.negated, .negated, .established⟩ ∧
    art50OsnsCompliance.expected ⟨.established, .negated, .established, .negated, .established⟩ = .negated :=
  ⟨rfl, rfl⟩

/-- 第 60 条第 2 款持证与未持证执行职务车辆对照定理：
（1）持证执行职务的公署车辆免受检查搜查扣押（第 2 款 `.established`），但不被误赋予第 1 款公署及人员行为管辖豁免（`.negated`）；
（2）未持证执行职务的车辆第 1、2 款均为 `.negated`。 -/
theorem art60_vehicle_credentialed_vs_uncredentialed_contrasts :
    art60OsnsImmunity.expected ⟨.negated, .established, .established, .established, .negated⟩ =
      ⟨.negated, .established, .negated⟩ ∧
    art60OsnsImmunity.expected ⟨.negated, .established, .established, .negated, .negated⟩ =
      ⟨.negated, .negated, .negated⟩ :=
  ⟨rfl, rfl⟩

theorem art60_universal_immunity_iff (f : Art60ImmunityFacts) :
    ((art60OsnsImmunity.expected f).exemptFromHksarJurisdiction = .established ↔
      f.isOsnsOrPersonnel = .established ∧ f.performingDutyUnderNsl = .established) ∧
    ((art60OsnsImmunity.expected f).exemptFromHksarJurisdiction = .negated ↔
      f.isOsnsOrPersonnel = .negated ∨ f.performingDutyUnderNsl = .negated) ∧
    ((art60OsnsImmunity.expected f).exemptFromHksarInspectionSearchDetention = .established ↔
      (f.isOsnsOrPersonnel = .established ∨ f.isOsnsVehicleOrConveyance = .established) ∧
      f.performingDutyUnderNsl = .established ∧ f.holdsOsnsCredentialsOrCert = .established) ∧
    ((art60OsnsImmunity.expected f).exemptFromHksarInspectionSearchDetention = .negated ↔
      (f.isOsnsOrPersonnel = .negated ∧ f.isOsnsVehicleOrConveyance = .negated) ∨
      f.performingDutyUnderNsl = .negated ∨ f.holdsOsnsCredentialsOrCert = .negated) ∧
    (art60OsnsImmunity.expected f).otherStatutoryRightsPreserved =
      f.isOsnsOrPersonnel.and f.otherHksarRightsAndImmunitiesPreserved := by
  refine ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _, ?_, ?_, rfl⟩
  · change FactStatus.all _ = .established ↔ _
    rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      or_eq_established_iff]
  · change FactStatus.all _ = .negated ↔ _
    rw [all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      FactStatus.or_eq_negated_iff]

@[legal_model] structure Art61CoopFacts where
  osnsPerformingDutiesUnderNsl : FactStatus
  isHksarGovDept : FactStatus
  obstructionActOccurred : FactStatus

@[legal_model] def art61HksarCooperationWithOsns : LegalModel (Art61CoopFacts → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 61 "1"
    "驻香港特别行政区维护国家安全公署依据本法规定履行职责时，香港特别行政区政府有关部门须提供必要的便利和配合，对妨碍有关执行职务的行为依法予以制止并追究责任。").literalModel
    "第一分量为香港特区政府有关部门提供必要便利和配合的义务；第二分量为发生妨碍执行职务行为时依法制止并追究责任的义务。"
    "以驻港国安公署“依据本法规定履行职责”为前置条件。"
    (fun f =>
      let base := f.osnsPerformingDutiesUnderNsl.and f.isHksarGovDept
      (base, base.and f.obstructionActOccurred))

theorem art61_cooperation_iff (f : Art61CoopFacts) :
    ((art61HksarCooperationWithOsns.expected f).1 = .established ↔
      f.osnsPerformingDutiesUnderNsl = .established ∧ f.isHksarGovDept = .established) ∧
    ((art61HksarCooperationWithOsns.expected f).1 = .negated ↔
      f.osnsPerformingDutiesUnderNsl = .negated ∨ f.isHksarGovDept = .negated) ∧
    ((art61HksarCooperationWithOsns.expected f).2 = .established ↔
      f.osnsPerformingDutiesUnderNsl = .established ∧ f.isHksarGovDept = .established ∧ f.obstructionActOccurred = .established) ∧
    ((art61HksarCooperationWithOsns.expected f).2 = .negated ↔
      f.osnsPerformingDutiesUnderNsl = .negated ∨ f.isHksarGovDept = .negated ∨ f.obstructionActOccurred = .negated) := by
  refine ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _, ?_, ?_⟩
  · change (f.osnsPerformingDutiesUnderNsl.and f.isHksarGovDept).and f.obstructionActOccurred = .established ↔ _
    rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff, and_assoc]
  · change (f.osnsPerformingDutiesUnderNsl.and f.isHksarGovDept).and f.obstructionActOccurred = .negated ↔ _
    rw [and_eq_negated_iff, and_eq_negated_iff, or_assoc]

/-! ## 三、保密义务、内地—香港刑罚术语对照与专属解释权（第 63–65 条） -/

/-- 第 63 条负有保密义务的三类主体。 -/
@[legal_model, legal_non_action] inductive Art63ConfidentialityActor where
  | enforcementOrJudicialOrganAndStaff
  | defenceOrLitigationLawyer
  | cooperatingEntityOrIndividual
  deriving DecidableEq, Repr

@[legal_model] def art63Actors : LegalModel (List Art63ConfidentialityActor) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 63 "1"
    "办理本法规定的危害国家安全犯罪案件的有关执法、司法机关及其人员或者办理其他危害国家安全犯罪案件的香港特别行政区执法、司法机关及其人员，应当对办案过程中知悉的国家秘密、商业秘密和个人隐私予以保密。").literalModel
    "第 63 条分三款对执法司法机关人员、辩护/诉讼代理律师及配合办案的有关机构组织个人分别确立保密义务。"
    "前两款明列国家秘密、商业秘密和个人隐私三类信息；第 3 款要求对“案件有关情况”予以保密。"
    [.enforcementOrJudicialOrganAndStaff, .defenceOrLitigationLawyer, .cooperatingEntityOrIndividual]
    (supporting := [
      .related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 63 "2"
        "担任辩护人或者诉讼代理人的律师应当保守在执业活动中知悉的国家秘密、商业秘密和个人隐私。")
        "第 63 条第 2 款律师保密义务。",
      .related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 63 "3"
        "配合办案的有关机构、组织和个人应当对案件有关情况予以保密。")
        "第 63 条第 3 款配合办案主体保密义务。"])

@[legal_model] def art63ActorsMapping : EnumerationMapping art63Actors :=
  art63Actors.mapAtoms
    [("有关执法、司法机关及其人员", .enforcementOrJudicialOrganAndStaff),
     ("担任辩护人或者诉讼代理人的律师", .defenceOrLitigationLawyer),
     ("配合办案的有关机构、组织和个人", .cooperatingEntityOrIndividual)]

@[legal_model] structure Art63Facts where
  actor : Option Art63ConfidentialityActor
  learnedProtectedInfoInCase : FactStatus

@[legal_model] def art63ConfidentialityDuty : LegalModel (Art63Facts → FactStatus) :=
  art63Actors.withExpected
    (fun f =>
      match f.actor with
      | none => .undetermined
      | some a => (FactStatus.ofBool (art63Actors.expected.contains a)).and f.learnedProtectedInfoInCase)
    (conclusion := "三类主体在办案、执业或配合办案中知悉对应受保护信息时均负法定保密义务。")
    (scopeNote := "第 1 款覆盖“办理本法犯罪的有关机关”及“办理其他危害国家安全犯罪的香港特区机关”。")

theorem art63_confidentiality_iff (a : Art63ConfidentialityActor) (info : FactStatus) :
    art63ConfidentialityDuty.expected ⟨some a, info⟩ = info ∧
    art63ConfidentialityDuty.expected ⟨none, info⟩ = .undetermined := by
  have hmem : art63Actors.expected.contains a = true := by cases a <;> decide
  refine ⟨?_, rfl⟩
  change (FactStatus.ofBool (art63Actors.expected.contains a)).and info = info
  rw [hmem, FactStatus.ofBool]
  exact FactStatus.established_and info

/-- 第 64 条内地刑罚与行政处分术语枚举（共 7 项）。 -/
@[legal_model, legal_non_action] inductive MainlandPenaltyTerm where
  | fixedTermImprisonment
  | lifeImprisonment
  | confiscationOfProperty
  | fine
  | criminalDetention
  | publicSurveillance
  | revocationOfLicenceOrPermit
  deriving DecidableEq, Repr

@[legal_model] def art64MainlandTerms : LegalModel (List MainlandPenaltyTerm) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 64 "1"
    "香港特别行政区适用本法时，本法规定的“有期徒刑”“无期徒刑”“没收财产”和“罚金”分别指“监禁”“终身监禁”“充公犯罪所得”和“罚款”，“拘役”参照适用香港特别行政区相关法律规定的“监禁”“入劳役中心”“入教导所”，“管制”参照适用香港特别行政区相关法律规定的“社会服务令”“入感化院”，“吊销执照或者营业许可证”指香港特别行政区相关法律规定的“取消注册或者注册豁免，或者取消牌照”。").literalModel
    "第 64 条明列香港特区适用本法时的 7 项内地刑罚/处分术语对应香港本地法律术语转换表。"
    "注意两项关键边界：（1）本条仅在“香港特别行政区适用本法时”（第 40 条）适用，第 55 条公署管辖案件依第 57 条适用内地刑诉法及刑罚体系；（2）“没收财产”在内地刑法可及合法个人财产，而本条将其对应为“充公犯罪所得”，存在实质外延收窄。"
    [.fixedTermImprisonment, .lifeImprisonment, .confiscationOfProperty,
     .fine, .criminalDetention, .publicSurveillance, .revocationOfLicenceOrPermit]

@[legal_model] def art64MainlandTermsMapping : EnumerationMapping art64MainlandTerms :=
  art64MainlandTerms.mapAtoms
    [("有期徒刑", .fixedTermImprisonment),
     ("无期徒刑", .lifeImprisonment),
     ("没收财产", .confiscationOfProperty),
     ("罚金", .fine),
     ("拘役", .criminalDetention),
     ("管制", .publicSurveillance),
     ("吊销执照或者营业许可证", .revocationOfLicenceOrPermit)]

/-- 第 64 条对应香港法律术语及适用方式（`isReferenceApplicable = false` 为“指”，`true` 为“参照适用”）。 -/
@[legal_model] structure HkTermTranslation where
  hkEquivalents : List String
  isReferenceApplicable : Bool
  narrowsToCrimeProceeds : Bool
  deriving DecidableEq, Repr

@[legal_model] def art64TerminologyTranslation : LegalModel (FactStatus → MainlandPenaltyTerm → Option HkTermTranslation) :=
  art64MainlandTerms.withExpected
    (fun hksarApplying term =>
      match hksarApplying with
      | .established => some (match term with
        | .fixedTermImprisonment => ⟨["监禁"], false, false⟩
        | .lifeImprisonment => ⟨["终身监禁"], false, false⟩
        | .confiscationOfProperty => ⟨["充公犯罪所得"], false, true⟩
        | .fine => ⟨["罚款"], false, false⟩
        | .criminalDetention => ⟨["监禁", "入劳役中心", "入教导所"], true, false⟩
        | .publicSurveillance => ⟨["社会服务令", "入感化院"], true, false⟩
        | .revocationOfLicenceOrPermit => ⟨["取消注册或者注册豁免，或者取消牌照"], false, false⟩)
      | _ => none)
    (conclusion := "仅当香港特区适用本法成立时返回精确对应的香港本地术语转换；非香港特区管辖或待核时返回 none。")
    (scopeNote := "显性标注“拘役”“管制”为参照适用（`isReferenceApplicable = true`）以及“没收财产”→“充公犯罪所得”的语义转换标记（`narrowsToCrimeProceeds = true`，仅供与内地《刑法》第 59 条可及合法个人财产之一般没收财产对比，绝不得据此推出免除第 32 条对用于或拟用于犯罪资金、工具之追缴没收）。")

theorem art64_translation_scope_and_narrowing (t : MainlandPenaltyTerm) :
    art64TerminologyTranslation.expected .established .fixedTermImprisonment = some ⟨["监禁"], false, false⟩ ∧
    art64TerminologyTranslation.expected .established .lifeImprisonment = some ⟨["终身监禁"], false, false⟩ ∧
    art64TerminologyTranslation.expected .established .confiscationOfProperty = some ⟨["充公犯罪所得"], false, true⟩ ∧
    art64TerminologyTranslation.expected .established .fine = some ⟨["罚款"], false, false⟩ ∧
    art64TerminologyTranslation.expected .established .criminalDetention = some ⟨["监禁", "入劳役中心", "入教导所"], true, false⟩ ∧
    art64TerminologyTranslation.expected .established .publicSurveillance = some ⟨["社会服务令", "入感化院"], true, false⟩ ∧
    art64TerminologyTranslation.expected .established .revocationOfLicenceOrPermit = some ⟨["取消注册或者注册豁免，或者取消牌照"], false, false⟩ ∧
    art64TerminologyTranslation.expected .negated t = none ∧
    art64TerminologyTranslation.expected .undetermined t = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 第 65 条本法解释权归属机关枚举。 -/
@[legal_model, legal_non_action] inductive InterpretationAuthorityOrgan where
  | npcsc
  | otherOrgan
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第65条将本法解释权专属于全国人民代表大会常务委员会，保留其他机关构造子以证明排他性"] InterpretationAuthorityOrgan.otherOrgan

@[legal_model] def art65InterpretationHolder : LegalModel (List InterpretationAuthorityOrgan) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 65 "1"
    "本法的解释权属于全国人民代表大会常务委员会。").literalModel
    "本法解释权专属于全国人民代表大会常务委员会。"
    "不排除香港法院在审理案件中依据基本法与本法适用法律条款，但终局立法解释权专属于全国人大常委会。"
    [.npcsc]

@[legal_model] def art65InterpretationHolderMapping : EnumerationMapping art65InterpretationHolder :=
  art65InterpretationHolder.mapSingle "全国人民代表大会常务委员会"

@[legal_model, legal_organization_use] def art65InterpretationHolderRefs :
    OrganizationReferences art65InterpretationHolderMapping :=
  art65InterpretationHolderMapping.uniformOrgId CnLaw.Semantics.OrganizationAuthority.npcscOrgId

@[legal_model] def art65ExclusiveInterpretationPower : LegalModel (Option InterpretationAuthorityOrgan → FactStatus) :=
  art65InterpretationHolder.withExpected
    (fun mo => match mo with
      | none => .undetermined
      | some .npcsc => .established
      | some .otherOrgan => .negated)
    (conclusion := "仅全国人民代表大会常务委员会享有本法的专属解释权，其他机关均不享有该专属解释权。")
    (scopeNote := "2022 年 12 月 30 日全国人大常委会关于第 14 条与第 47 条的解释即依本条及宪法第 67 条第 4 项作出。")

theorem art65_exclusive_to_npcsc :
    art65ExclusiveInterpretationPower.expected (some .npcsc) = .established ∧
    art65ExclusiveInterpretationPower.expected (some .otherOrgan) = .negated ∧
    art65ExclusiveInterpretationPower.expected none = .undetermined :=
  ⟨rfl, rfl, rfl⟩

/-! ## 四、匿名临界回归样例 -/

example :
    (art43MeasureGate.expected ⟨.established, .negated, .interceptionAndCovertSurveillance, .established, .negated, .established, .established⟩).measureAuthorizedByPrimaryStatute = .negated := rfl

example :
    (art43MeasureGate.expected ⟨.established, .negated, .interceptionAndCovertSurveillance, .established, .undetermined, .established, .established⟩).measureAuthorizedByPrimaryStatute = .undetermined := rfl

example :
    art60OsnsImmunity.expected ⟨.established, .negated, .established, .negated, .established⟩ = ⟨.established, .negated, .established⟩ := rfl

end CnLaw.Semantics.Constitutional.HongKongNationalSecurity.MeasuresOfficeAndSupplementary
