import CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-!
# 《中华人民共和国民用航空法》第四章第二、三节：运输机场与通用机场（第 65–72 条）

本模块基于 2025 年 12 月 27 日修订通过、2026 年 7 月 1 日施行的《中华人民共和国民用航空法》（`cn_05_024`），
对第四章第二节运输机场（第 65–68 条）及第三节通用机场（第 69–72 条）全部 8 条进行纯内核三态建模与全称双向性质证明：
- 第 65–66 条：全国运输机场布局与建设规划（国务院发改会同民航制定经批准实施）及省级规划衔接，新建改建扩建运输机场规划符合性硬红线（不符合规划的不得批准）；
- 第 67–68 条：运输机场开放运营许可硬门槛、国际机场设立（省级政府报国务院批准）、口岸查验与双建设标准（口岸查验基础设施标准 + 口岸公共卫生核心能力建设标准）及对外公告与资料统一对外提供；
- 第 69–72 条：通用机场分类分级管理、省级政府因地制宜确定规模标准、省级发改编制布局规划（征得地区民航管理机构和其他相关单位同意报省级政府批准）与审批核准备案、县级以上质量与安全生产监管，以及对公众开放通用机场“许可制”与其他通用机场“备案制”双轨准入。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.TransportAndGeneralAirports

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-! ## 第六十五条至第六十八条：运输机场规划、运营许可与国际机场 -/

/-- 第六十五条第一、二款：全国与省级运输机场规划制定及纳入国民经济社会发展规划合规判定。
返回（全国运输机场规划合规，省级运输机场规划与衔接合规）。 -/
@[legal_model] def art65TransportAirportPlanningModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 65, "1"⟩
      "全国运输机场的布局和建设规划，由国务院发展改革部门会同国务院民用航空主管部门制定，并按照国家规定的程序，经批准后组织实施。")
    "全国运输机场规划由国务院发改会同民航主管部门制定并按国家程序批准实施；省级政府须依据全国规划制定本行政区域运输机场规划、报经批准并纳入本级国民经济和社会发展规划。"
    "两项输出区分全国规划与省级规划编制衔接程序。"
    (fun natDraftedByNdrcAndCaac natApprovedByProcedure
         provBasedOnNationalPlan provApprovedByProcedure provIncludedInEconSocPlan =>
      (natDraftedByNdrcAndCaac.and natApprovedByProcedure,
       provBasedOnNationalPlan.and (provApprovedByProcedure.and provIncludedInEconSocPlan)))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 65, "2"⟩
        "省、自治区、直辖市人民政府应当根据全国运输机场布局和建设规划，制定本行政区域内的运输机场建设规划，并按照国家规定的程序报经批准后，将运输机场建设工作纳入本级国民经济和社会发展规划。")
        "第二款：省级运输机场规划须依据全国规划、报批并纳入国民经济社会发展规划。"])
    (externalFacts := ["全国规划是否由发改会同民航制定及经批准、省级规划是否依据全国规划、是否报经批准、是否纳入本级国民经济社会发展规划。"])

/-- 第六十五条：全国与省级运输机场规划双输出全称充要条件。 -/
theorem art65_transport_airport_planning_iff (nd na pb pa pe : FactStatus) :
    ((art65TransportAirportPlanningModel.expected nd na pb pa pe).1 = .established ↔
      nd = .established ∧ na = .established) ∧
    ((art65TransportAirportPlanningModel.expected nd na pb pa pe).1 = .negated ↔
      nd = .negated ∨ na = .negated) ∧
    ((art65TransportAirportPlanningModel.expected nd na pb pa pe).2 = .established ↔
      pb = .established ∧ pa = .established ∧ pe = .established) ∧
    ((art65TransportAirportPlanningModel.expected nd na pb pa pe).2 = .negated ↔
      pb = .negated ∨ pa = .negated ∨ pe = .negated) := by
  simp [art65TransportAirportPlanningModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第六十六条第一、二款：运输机场新建改建扩建的规划符合性硬否决与实施准入判定。
返回（可依法予以批准，可依法组织实施）。 -/
@[legal_model] def art66TransportAirportConstructionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 66, "1"⟩
      "新建、改建和扩建运输机场，应当符合依法制定的运输机场布局和建设规划以及相关技术标准，按照国家有关规定报经批准后实施。")
    "运输机场新建、改建、扩建必须符合依法制定的布局和建设规划及相关技术标准并报经批准后实施；不符合规划的项目一律不得批准。"
    "第二款“不得批准”作为规划符合性的绝对硬红线。"
    (fun conformsToLayoutAndBuildPlan meetsTechStandards approvalObtained =>
      let approvable := conformsToLayoutAndBuildPlan.and meetsTechStandards
      (approvable, approvable.and approvalObtained))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 66, "2"⟩ "不符合依法制定的运输机场布局和建设规划的运输机场建设项目，不得批准。")
        "第二款：不符合布局与建设规划的项目绝对不得批准。"])
    (externalFacts := ["是否符合依法制定的运输机场布局和建设规划、是否符合相关技术标准、是否按国家有关规定报经批准。"])

/-- 第六十六条：运输机场建设可批性与可实施性双输出全称充要条件。 -/
theorem art66_transport_airport_construction_iff (plan tech app : FactStatus) :
    ((art66TransportAirportConstructionModel.expected plan tech app).1 = .established ↔
      plan = .established ∧ tech = .established) ∧
    ((art66TransportAirportConstructionModel.expected plan tech app).1 = .negated ↔
      plan = .negated ∨ tech = .negated) ∧
    ((art66TransportAirportConstructionModel.expected plan tech app).2 = .established ↔
      plan = .established ∧ tech = .established ∧ app = .established) ∧
    ((art66TransportAirportConstructionModel.expected plan tech app).2 = .negated ↔
      plan = .negated ∨ tech = .negated ∨ app = .negated) := by
  simp [art66TransportAirportConstructionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    and_assoc, or_assoc]

/-- 第六十七条：运输机场依法取得机场运营许可证方可开放运营。 -/
@[legal_model] def art67TransportAirportOperatingLicenseModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 67, "1"⟩ "运输机场应当依法取得机场运营许可证，方可开放运营。")
    "运输机场须依法取得机场运营许可证方可开放运营；未取证不得开放运营。"
    "非运输机场不落入本条（通用机场见第七十二条）。"
    (fun isTransportAirport holdsAirportOperatingLicense =>
      isTransportAirport.not.or holdsAirportOperatingLicense)
    (externalFacts := ["是否属于运输机场、是否已依法取得机场运营许可证。"])

/-- 第六十七条：运输机场开放运营许可全称充要条件。 -/
theorem art67_transport_airport_operating_license_iff (tr lic : FactStatus) :
    (art67TransportAirportOperatingLicenseModel.expected tr lic = .established ↔
      tr = .negated ∨ lic = .established) ∧
    (art67TransportAirportOperatingLicenseModel.expected tr lic = .negated ↔
      tr = .established ∧ lic = .negated) := by
  simp [art67TransportAirportOperatingLicenseModel, LegalModel.literal,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第六十八条：国际机场设立、口岸查验与对外公告资料输入事实。 -/
@[legal_model] structure Art68InternationalAirportFacts where
  submittedByProvincialGov : FactStatus
  approvedByStateCouncil : FactStatus
  hasIntlNavigationConditions : FactStatus
  portInspectionByImmigrationCustomsEtc : FactStatus
  meetsPortInfraStandard : FactStatus
  meetsPortPublicHealthStandard : FactStatus
  openingAnnouncedByCaac : FactStatus
  infoProvidedExternallyByCaac : FactStatus

/-- 第六十八条第一至三款：返回（设立审批合规，口岸查验及双建设标准合规，对外公告与资料统一提供合规）。 -/
@[legal_model] def art68InternationalAirportModel :
    LegalModel (Art68InternationalAirportFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 68, "1"⟩ "设立国际机场，由机场所在地省、自治区、直辖市人民政府报请国务院批准。")
    "设立国际机场须由所在地省级政府报请国务院批准；须具备国际通航条件、由移民管理和海关等依法承担口岸查验并同时符合口岸查验基建标准与口岸公共卫生核心能力标准；开放使用对外公告及国际机场资料由国务院民航主管部门统一对外提供。"
    "三项输出分别锁定设立报批、口岸条件与双标准、以及对外发布专有权。"
    (fun f =>
      (f.submittedByProvincialGov.and f.approvedByStateCouncil,
       f.hasIntlNavigationConditions.and
         (f.portInspectionByImmigrationCustomsEtc.and
           (f.meetsPortInfraStandard.and f.meetsPortPublicHealthStandard)),
       f.openingAnnouncedByCaac.and f.infoProvidedExternallyByCaac))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 68, "2"⟩
        "国际机场应当具备国际通航条件，口岸查验工作由移民管理、海关等口岸查验机构依法承担。口岸查验基础设施建设应当符合国家口岸查验基础设施建设标准和口岸公共卫生核心能力建设标准。")
        "第二款：国际通航条件、口岸查验机构及口岸双建设标准。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 68, "3"⟩
        "国际机场的开放使用，由国务院民用航空主管部门对外公告；国际机场资料由国务院民用航空主管部门统一对外提供。")
        "第三款：民航主管部门对外公告与统一对外提供国际机场资料。"])
    (externalFacts := ["是否省级政府报请国务院批准、是否具国际通航条件、口岸查验机构及双标准达标情况、是否由民航主管部门对外公告与统一对外提供资料。"])

/-- 第六十八条：国际机场设立、口岸双标准与对外发布三输出全称充要条件。 -/
theorem art68_international_airport_iff (f : Art68InternationalAirportFacts) :
    ((art68InternationalAirportModel.expected f).1 = .established ↔
      f.submittedByProvincialGov = .established ∧ f.approvedByStateCouncil = .established) ∧
    ((art68InternationalAirportModel.expected f).1 = .negated ↔
      f.submittedByProvincialGov = .negated ∨ f.approvedByStateCouncil = .negated) ∧
    ((art68InternationalAirportModel.expected f).2.1 = .established ↔
      f.hasIntlNavigationConditions = .established ∧
      f.portInspectionByImmigrationCustomsEtc = .established ∧
      f.meetsPortInfraStandard = .established ∧
      f.meetsPortPublicHealthStandard = .established) ∧
    ((art68InternationalAirportModel.expected f).2.1 = .negated ↔
      f.hasIntlNavigationConditions = .negated ∨
      f.portInspectionByImmigrationCustomsEtc = .negated ∨
      f.meetsPortInfraStandard = .negated ∨
      f.meetsPortPublicHealthStandard = .negated) ∧
    ((art68InternationalAirportModel.expected f).2.2 = .established ↔
      f.openingAnnouncedByCaac = .established ∧ f.infoProvidedExternallyByCaac = .established) ∧
    ((art68InternationalAirportModel.expected f).2.2 = .negated ↔
      f.openingAnnouncedByCaac = .negated ∨ f.infoProvidedExternallyByCaac = .negated) := by
  simp [art68InternationalAirportModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第六十九条至第七十二条：通用机场分类分级、省级统筹布局与双轨开放准入 -/

/-- 第六十九条明列的通用机场分类分级管理的三项依据维度。 -/
@[legal_model, legal_non_action] inductive Art69ClassificationCriterion where
  | businessType
  | constructionScale
  | technicalStandard
  deriving DecidableEq, Repr

/-- 第六十九条：通用机场分类分级管理依据范围模型。 -/
@[legal_model] def art69CriteriaModel : LegalModel (List Art69ClassificationCriterion) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 69, "1"⟩
      "通用机场根据业务类型、建设规模和标准，实施分类分级管理，具体办法由国务院民用航空主管部门制定。")
    "通用机场须综合业务类型、建设规模与标准实施分类分级管理，具体办法由国务院民用航空主管部门制定。"
    "三项依据维度完整列明。"
    [.businessType, .constructionScale, .technicalStandard]

/-- 第六十九条三项分类分级依据词项映射。 -/
@[legal_model] def art69CriteriaMapping :
    LegalModel.EnumerationMapping art69CriteriaModel :=
  art69CriteriaModel.mapAtoms
    [("业务类型", .businessType), ("建设规模", .constructionScale), ("标准", .technicalStandard)]

/-- 第六十九条：通用机场分类分级管理制度合规判定。 -/
@[legal_model] def art69GeneralAirportClassificationModel :
    LegalModel ((Art69ClassificationCriterion → FactStatus) → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 69, "1"⟩
      "通用机场根据业务类型、建设规模和标准，实施分类分级管理，具体办法由国务院民用航空主管部门制定。")
    "分类分级管理办法须由国务院民航主管部门制定，并综合考量业务类型、建设规模和标准三项维度。"
    "缺任一维度或制定主体不适格即不符合本条。"
    (fun criterionApplied rulesIssuedByCaac =>
      (allOf (art69CriteriaModel.expected.map criterionApplied)).and rulesIssuedByCaac)
    (externalFacts := ["是否依据业务类型、建设规模、标准分类分级，具体办法是否由国务院民航主管部门制定。"])

/-- 第六十九条：通用机场分类分级管理全称充要条件。 -/
theorem art69_general_airport_classification_iff (c : Art69ClassificationCriterion → FactStatus)
    (caac : FactStatus) :
    (art69GeneralAirportClassificationModel.expected c caac = .established ↔
      c .businessType = .established ∧ c .constructionScale = .established ∧
      c .technicalStandard = .established ∧ caac = .established) ∧
    (art69GeneralAirportClassificationModel.expected c caac = .negated ↔
      c .businessType = .negated ∨ c .constructionScale = .negated ∨
      c .technicalStandard = .negated ∨ caac = .negated) := by
  simp [art69GeneralAirportClassificationModel, art69CriteriaModel, LegalModel.literal, allOf,
    and_est_iff, and_neg_iff, and_assoc, or_assoc]

/-- 第七十条：省级政府因地制宜推进通用机场建设五项综合考量因素判定。 -/
@[legal_model] def art70ProvincialGeneralAirportPushModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 70, "1"⟩
      "省、自治区、直辖市人民政府应当综合考虑本行政区域内人口、土地、空域资源、交通运输、产业基础等条件，因地制宜推进通用机场建设，合理确定通用机场建设规模和标准。")
    "省级政府推进通用机场建设须综合考虑人口、土地、空域资源、交通运输、产业基础等条件，合理确定建设规模与标准。"
    "五项法定条件加合理确定规模标准合取核验。"
    (fun population land airspace transport industryBase reasonableScaleAndStd =>
      population.and (land.and (airspace.and (transport.and (industryBase.and reasonableScaleAndStd)))))
    (externalFacts := ["是否综合考虑人口、土地、空域资源、交通运输、产业基础及是否合理确定建设规模与标准。"])

/-- 第七十条：省级统筹推进通用机场建设全称充要条件。 -/
theorem art70_provincial_general_airport_push_iff (pop lnd air trn ind std : FactStatus) :
    (art70ProvincialGeneralAirportPushModel.expected pop lnd air trn ind std = .established ↔
      pop = .established ∧ lnd = .established ∧ air = .established ∧
      trn = .established ∧ ind = .established ∧ std = .established) ∧
    (art70ProvincialGeneralAirportPushModel.expected pop lnd air trn ind std = .negated ↔
      pop = .negated ∨ lnd = .negated ∨ air = .negated ∨
      trn = .negated ∨ ind = .negated ∨ std = .negated) := by
  simp [art70ProvincialGeneralAirportPushModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第七十一条第一至三款：通用机场省级布局规划、项目审批核准备案与工程质量安全监管。
返回（布局规划编制审批合规，项目审批核准备案合规，工程质量安全生产监管合规）。 -/
@[legal_model] def art71GeneralAirportLayoutAndSupervisionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 71, "1"⟩
      "省、自治区、直辖市人民政府发展改革部门组织编制本行政区域内通用机场布局规划，征得地区民用航空管理机构和其他相关单位同意后，报省、自治区、直辖市人民政府批准。")
    "省级发改编制通用机场布局规划须征得地区民航管理机构和其他相关单位同意并报省级政府批准；新建改扩建须由省级政府依据布局规划按规定审批、核准或备案；县级以上地方政府有关部门须加强工程质量与安全生产监管。"
    "三项输出分别锁定第一款布局规划、第二款项目审批核准备案、第三款质量与安全监管。"
    (fun draftedByProvNdrc consentRegionalCaacAndOthers approvedByProvGov
         projectHandledByProvGovPerPlan qualitySupervision safetySupervision =>
      (draftedByProvNdrc.and (consentRegionalCaacAndOthers.and approvedByProvGov),
       projectHandledByProvGovPerPlan,
       qualitySupervision.and safetySupervision))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 71, "2"⟩
        "新建、改建和扩建通用机场，由省、自治区、直辖市人民政府根据通用机场布局规划，按照国家有关规定审批、核准或者备案。")
        "第二款：省级政府依布局规划审批、核准或者备案通用机场项目。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 71, "3"⟩
        "县级以上地方人民政府有关部门应当加强对本行政区域内通用机场建设工程的质量和安全生产监督管理。")
        "第三款：县级以上地方政府有关部门质量与安全生产监督管理职责。"])
    (externalFacts := ["省级发改是否组织编制、是否征得地区民航管理机构和其他相关单位同意、是否报省级政府批准、项目是否由省级政府依规划审批核准备案、是否落实质量和安全生产监管。"])

/-- 第七十一条：通用机场规划、项目准入与质量安全监管三输出全称充要条件。 -/
theorem art71_general_airport_layout_and_supervision_iff (dr cons app proj qual safe : FactStatus) :
    ((art71GeneralAirportLayoutAndSupervisionModel.expected dr cons app proj qual safe).1 = .established ↔
      dr = .established ∧ cons = .established ∧ app = .established) ∧
    ((art71GeneralAirportLayoutAndSupervisionModel.expected dr cons app proj qual safe).1 = .negated ↔
      dr = .negated ∨ cons = .negated ∨ app = .negated) ∧
    ((art71GeneralAirportLayoutAndSupervisionModel.expected dr cons app proj qual safe).2.1 = .established ↔
      proj = .established) ∧
    ((art71GeneralAirportLayoutAndSupervisionModel.expected dr cons app proj qual safe).2.1 = .negated ↔
      proj = .negated) ∧
    ((art71GeneralAirportLayoutAndSupervisionModel.expected dr cons app proj qual safe).2.2 = .established ↔
      qual = .established ∧ safe = .established) ∧
    ((art71GeneralAirportLayoutAndSupervisionModel.expected dr cons app proj qual safe).2.2 = .negated ↔
      qual = .negated ∨ safe = .negated) := by
  simp [art71GeneralAirportLayoutAndSupervisionModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第七十二条第一、二款：通用机场双轨开放准入（对公众开放→许可制，其他通用机场→备案制）。
返回（适用许可制而非备案制，开放运营准入合规）。 -/
@[legal_model] def art72GeneralAirportDualTrackAccessModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 72, "1"⟩
      "国务院民用航空主管部门规定的对公众开放的通用机场应当依法取得机场运营许可证，方可开放运营。")
    "民航主管部门规定的对公众开放通用机场实行机场运营许可证制度；其他通用机场实行按规定备案制度。"
    "基于强克莱尼三值逻辑（不预设排中律），当是否属于对公众开放的通用机场（openToPublicPerCaac）未决时，除许可与备案均已确定否定而致整体否定外，准入结论保持未决（.undetermined）。"
    (fun openToPublicPerCaac holdsOperatingLicense filedWithCaac =>
      let publicTrack := openToPublicPerCaac.and holdsOperatingLicense
      let nonPublicTrack := openToPublicPerCaac.not.and filedWithCaac
      (openToPublicPerCaac, publicTrack.or nonPublicTrack))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 72, "2"⟩ "其他通用机场应当按照国务院民用航空主管部门的规定进行备案。")
        "第二款：非对公众开放的其他通用机场实行备案管理。"])
    (externalFacts := ["是否属于民航主管部门规定的对公众开放的通用机场、是否已取得机场运营许可证、是否已按规定备案。"])

/-- 第七十二条：通用机场许可制与备案制双轨准入双输出全称充要条件。 -/
theorem art72_general_airport_dual_track_iff (pub lic fil : FactStatus) :
    ((art72GeneralAirportDualTrackAccessModel.expected pub lic fil).1 = .established ↔ pub = .established) ∧
    ((art72GeneralAirportDualTrackAccessModel.expected pub lic fil).1 = .negated ↔ pub = .negated) ∧
    ((art72GeneralAirportDualTrackAccessModel.expected pub lic fil).2 = .established ↔
      (pub = .established ∧ lic = .established) ∨ (pub = .negated ∧ fil = .established)) ∧
    ((art72GeneralAirportDualTrackAccessModel.expected pub lic fil).2 = .negated ↔
      (pub = .negated ∨ lic = .negated) ∧ (pub = .established ∨ fil = .negated)) := by
  simp [art72GeneralAirportDualTrackAccessModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

end CnLaw.Semantics.Economic.CivilAviation.TransportAndGeneralAirports
