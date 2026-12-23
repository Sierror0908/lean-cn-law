import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国农村集体经济组织法》扶持措施、争议解决、成员派生诉讼与附则过渡

2024 年 6 月 28 日通过，2025 年 5 月 1 日起施行，现行有效（`cn_03_024`）。
官方文本来源：全国人大网（`http://www.npc.gov.cn/npc/c2/c30834/202406/t20240628_437883.html`），
逐字核对自固定镜像 `lexifina/china-law@8cfb75cf/法律/农村集体经济组织法`。

本模块建模并证明第六章全部条文（第 49–55 条）、第七章未覆盖条文（第 56、59、60、62、63 条）
与第八章附则全部条文（第 64–67 条），合计 16 条：
- 第 49–55 条：财政资金与四类优先扶助地区、税收优惠与产权改革税费减免、公益及村务运转支出成本核算、
  政策性/商业性金融与集体股权质押贷款及担保保险、村庄规划建设用地与耕地指标交易收益保障、人才培养与公共基础设施支持；
- 第 56 条：内部争议“调解—农村土地承包仲裁/直接诉讼”多轨救济，以及第 56 条第 2 款检察建议/公益诉讼触发条件；
  同时显性证明第 56 条第 2 款仅限“确认成员身份时”与第 8 条第 3 款保护妇女“各项权益”之间的救济范围不对称（待法学复核）；
- 第 59、60 条（覆盖总账线索 `ca75a9afa105`）：组织直接诉权、成员派生诉讼三阶段状态机与 15 日等待期两种计日候选口径及其边界分歧，
  严格证明两个实质问题：（1）完全民事行为能力成员总数不足 10 人时绝对门槛形成结构性无法启动死锁（附 `min 10 total` 补丁定理）；
  （2）当唯一致损被告为监事本身时，第 60 条第 2 款字面仅允许向“监事会或者监事”提交前置书面请求而未设向理事会请求分流或紧急免除 15 日等待路径；
- 第 62–63 条：地方政府非法干预或监管失职的上级政府责令改正机制，以及组织行政复议与行政诉讼救济权；
- 第 64–67 条：未设立组织时村委会/村民小组依法代行职能与参照适用规则、施行前既有登记与名称延续有效、
  施行前产权改革已确认成员免予重新确认，以及 `2025-05-01` 施行日期的精确 `Ymd` 日历边界。
-/

namespace CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CollectiveSupportAndRemedies

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值析取成立的纯逻辑辅助定理，不承载独立法律判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第六章 扶持措施（第 49–55 条） -/

/-- 第 49 条第 2 款：国家给予优先扶助的四类重点地区。 -/
@[legal_model, legal_non_action] inductive PrioritySupportRegion where
  | underdeveloped
  | oldRevolutionary
  | ethnic
  | border
  deriving DecidableEq, Repr

@[legal_model] def prioritySupportRegions : LegalModel (List PrioritySupportRegion) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 49 "2"
       "各级财政支持的农业发展和农村建设项目，依法将适宜的项目优先交由符合条件的农村集体经济组织承担。国家对欠发达地区和革命老区、民族地区、边疆地区的农村集体经济组织给予优先扶助。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 49 "1"
          "县级以上人民政府应当合理安排资金，支持农村集体经济组织发展新型农村集体经济、服务集体成员。",
        .relatedProvision, "第49条第1款财政资金安排义务。"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 49 "3"
          "县级以上人民政府有关部门应当依法加强对财政补助资金使用情况的监督。",
        .relatedProvision, "第49条第3款财政补助资金监管义务。"⟩]
     conclusion := "国家对欠发达地区、革命老区、民族地区、边疆地区的农村集体经济组织给予优先扶助。"
     scopeNote := "地区属性由国家有关区域认定文件确定。" },
   [.underdeveloped, .oldRevolutionary, .ethnic, .border]⟩

@[legal_model] def prioritySupportRegionsMapping :
    LegalModel.EnumerationMapping prioritySupportRegions :=
  { entries := [
      ("欠发达地区", [.underdeveloped]),
      ("革命老区", [.oldRevolutionary]),
      ("民族地区", [.ethnic]),
      ("边疆地区", [.border])] }

/-- 第 49 条第 2 款：财政支持的农业发展和农村建设项目优先交由农村集体经济组织承担的条件（项目适宜 + 组织符合条件）。 -/
@[legal_model] def fiscalProjectPriorityEligible :
    LegalModel (FactStatus → FactStatus → Option PrioritySupportRegion → FactStatus × Bool) :=
  ⟨{ source := prioritySupportRegions.reading.source
     methods := [.literal]
     conclusion := "财政支持的农业农村建设项目在同时满足“项目适宜”与“组织符合条件”时，依法优先交由该农村集体经济组织承担；落入四类重点地区同时享有国家优先扶助标识。"
     scopeNote := "不替代政府采购或招投标程序中的其他法定资格审查。"
     externalFacts := ["项目是否适宜由集体经济组织承担、该组织是否符合承担条件、所属地区类别。"] },
   fun projectSuitable orgQualified region =>
     (projectSuitable.and orgQualified,
      match region with
      | some r => prioritySupportRegions.expected.contains r
      | none => false)⟩

theorem art49_priority_project_iff (s q : FactStatus) (r : Option PrioritySupportRegion) :
    (fiscalProjectPriorityEligible.expected s q r).1 = .established ↔
      s = .established ∧ q = .established :=
  FactStatus.and_eq_established_iff s q

/-- 第 50、51 条：税收优惠享受条件与公益/村务运转支出成本列支。 -/
@[legal_model] def taxPreferenceAndCostAccounting :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 50 "2"
       "农村集体经济组织开展生产经营管理活动或者因开展农村集体产权制度改革办理土地、房屋权属变更，按照国家规定享受税收优惠。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 50 "1"
          "农村集体经济组织依法履行纳税义务，依法享受税收优惠。",
        .relatedProvision, "第50条第1款明确依法纳税与依法享惠并重。"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 51 "1"
          "农村集体经济组织用于集体公益和综合服务、保障村级组织和村务运转等支出，按照国家规定计入相应成本。",
        .relatedProvision, "第51条规定集体公益、综合服务及保障村级组织和村务运转支出按国家规定计入相应成本。"⟩]
     conclusion := "开展生产经营管理或因产权制度改革办理土地房屋权属变更且符合国家规定时享受税收优惠；用于集体公益综合服务及村务运转的支出符合国家规定时计入相应成本。"
     scopeNote := "具体税种减免幅度与成本列支科目由财政税务部门配套文件规定。"
     externalFacts := ["是否开展生产经营或产权改革土地房屋权属变更、是否符合国家税收优惠规定、是否发生集体公益/村务运转支出、是否符合国家成本核算规定。"] },
   fun qualifyingTaxActivity meetsTaxRules publicWelfareOrVillageOps meetsCostRules =>
     (qualifyingTaxActivity.and meetsTaxRules, publicWelfareOrVillageOps.and meetsCostRules)⟩

theorem art50_art51_tax_and_cost_iff (a b c d : FactStatus) :
    (taxPreferenceAndCostAccounting.expected a b c d).1 = .established ↔
      a = .established ∧ b = .established :=
  FactStatus.and_eq_established_iff a b

theorem art51_cost_accounting_iff (a b c d : FactStatus) :
    (taxPreferenceAndCostAccounting.expected a b c d).2 = .established ↔
      c = .established ∧ d = .established :=
  FactStatus.and_eq_established_iff c d

/-- 第 52 条：四类金融扶持服务主体。 -/
@[legal_model, legal_non_action] inductive FinancialSupportProvider where
  | policyFinanceInstitution
  | commercialFinanceInstitution
  | financingGuaranteeInstitution
  | insuranceInstitution
  deriving DecidableEq, Repr

@[legal_model] def financialSupportProviders : LegalModel (List FinancialSupportProvider) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 52 "2"
       "国家鼓励商业性金融机构为农村集体经济组织及其成员提供多样化金融服务，优先支持符合条件的农村集体经济发展项目，支持农村集体经济组织开展集体经营性财产股权质押贷款；鼓励融资担保机构为农村集体经济组织提供融资担保服务；鼓励保险机构为农村集体经济组织提供保险服务。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 52 "1"
          "国家鼓励政策性金融机构立足职能定位，在业务范围内采取多种形式对农村集体经济组织发展新型农村集体经济提供多渠道资金支持。",
        .relatedProvision, "第52条第1款鼓励政策性金融机构在业务范围内提供多渠道资金支持。"⟩]
     conclusion := "第52条覆盖政策性金融机构、商业性金融机构（含集体经营性财产股权质押贷款）、融资担保机构和保险机构四类金融扶持主体。"
     scopeNote := "属鼓励引导性支持规范，不强制商业机构豁免风控审查。" },
   [.policyFinanceInstitution, .commercialFinanceInstitution,
    .financingGuaranteeInstitution, .insuranceInstitution]⟩

@[legal_model] def financialSupportProvidersMapping :
    LegalModel.EnumerationMapping financialSupportProviders :=
  { entries := [
      ("政策性金融机构", [.policyFinanceInstitution]),
      ("商业性金融机构", [.commercialFinanceInstitution]),
      ("融资担保机构", [.financingGuaranteeInstitution]),
      ("保险机构", [.insuranceInstitution])] }

theorem art52_all_financial_providers_covered (p : FinancialSupportProvider) :
    financialSupportProviders.expected.contains p = true := by
  cases p <;> decide

/-- 第 53–55 条：用地规划指标收益、人才培养与基础设施配置支持义务。 -/
@[legal_model] structure LandTalentInfraSupportFacts where
  villagePlanArrangesLand : FactStatus
  reclaimedQuotaIncomeProtected : FactStatus
  talentPlanAndIncentiveSet : FactStatus
  publicFacilityInfraSupported : FactStatus

@[legal_model] def landTalentInfraSupportMet :
    LegalModel (LandTalentInfraSupportFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 53 "1"
       "乡镇人民政府编制村庄规划应当根据实际需要合理安排集体经济发展各项建设用地。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 53 "2"
          "土地整理新增耕地形成土地指标交易的收益，应当保障农村集体经济组织和相关权利人的合法权益。",
        .relatedProvision, "第53条第2款保障新增耕地土地指标交易收益权益。"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 54 "1"
          "县级人民政府和乡镇人民政府、街道办事处应当加强农村集体经济组织经营管理队伍建设，制定农村集体经济组织人才培养计划，完善激励机制，支持和引导各类人才服务新型农村集体经济发展。",
        .relatedProvision, "第54条规定县级与乡镇/街道的人才培养计划与激励机制义务。"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 55 "1"
          "各级人民政府应当在用水、用电、用气以及网络、交通等公共设施和农村人居环境基础设施配置方面为农村集体经济组织建设发展提供支持。",
        .relatedProvision, "第55条规定各级政府水电气网交通与农村人居环境基础设施配置支持义务。"⟩]
     conclusion := "分别输出第53条用地与耕地指标收益保障、第54条人才培养激励、第55条水电气网交通及人居基础设施支持三项政府履职状态。"
     scopeNote := "三项义务分属不同层级政府，分别独立核验。"
     externalFacts := ["村庄规划建设用地安排、新增耕地指标交易收益保障、人才培养计划与激励落实、公共设施与基础设施配置支持。"] },
   fun f =>
     (f.villagePlanArrangesLand.and f.reclaimedQuotaIncomeProtected,
      f.talentPlanAndIncentiveSet,
      f.publicFacilityInfraSupported)⟩

theorem art53_land_support_iff (f : LandTalentInfraSupportFacts) :
    (landTalentInfraSupportMet.expected f).1 = .established ↔
      f.villagePlanArrangesLand = .established ∧ f.reclaimedQuotaIncomeProtected = .established :=
  FactStatus.and_eq_established_iff _ _

theorem art54_talent_support_iff (f : LandTalentInfraSupportFacts) :
    (landTalentInfraSupportMet.expected f).2.1 = .established ↔
      f.talentPlanAndIncentiveSet = .established := Iff.rfl

theorem art55_infra_support_iff (f : LandTalentInfraSupportFacts) :
    (landTalentInfraSupportMet.expected f).2.2 = .established ↔
      f.publicFacilityInfraSupported = .established := Iff.rfl

/-! ## 第七章 争议解决、组织诉权、成员派生诉讼与行政救济（第 56、59、60、62、63 条） -/

/-- 第 56 条第 1 款：内部争议的可选调解与后续仲裁/诉讼路径状态。 -/
@[legal_model] structure InternalDisputeFacts where
  membershipObjection : FactStatus
  internalGovernanceOrDistributionDispute : FactStatus
  unwillingOrMediationFailed : FactStatus

@[legal_model] structure InternalDisputeRoutes where
  mediationAvailable : FactStatus
  arbitrationAvailable : FactStatus
  directLitigationAvailable : FactStatus

/-- 第 56 条第 1 款：成员身份确认异议或内部管理、运行、收益分配纠纷，可请求乡镇/街道或县级农业农村部门调解；
不愿调解或调解不成的，可申请农村土地承包仲裁或直接提起诉讼（调解并非仲裁或诉讼强制前置）。 -/
@[legal_model] def internalDisputeRoutes :
    LegalModel (InternalDisputeFacts → InternalDisputeRoutes) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 56 "1"
       "对确认农村集体经济组织成员身份有异议，或者农村集体经济组织因内部管理、运行、收益分配等发生纠纷的，当事人可以请求乡镇人民政府、街道办事处或者县级人民政府农业农村主管部门调解解决；不愿调解或者调解不成的，可以向农村土地承包仲裁机构申请仲裁，也可以直接向人民法院提起诉讼。"
     methods := [.literal]
     conclusion := "只要落入成员确认异议或内部管理/运行/收益分配纠纷，当事人可请求行政调解；不愿调解或调解不成时，农村土地承包仲裁与直接起诉两条途径均并行开放。"
     scopeNote := "仅核第56条第1款争议路径开放性，不替代诉讼时效或具体仲裁管辖受案范围审查。"
     externalFacts := ["是否属成员身份确认异议或内部管理运行收益分配纠纷、当事人是否不愿调解或调解不成。"] },
   fun f =>
     let covered := f.membershipObjection.or f.internalGovernanceOrDistributionDispute
     let postMediation := covered.and f.unwillingOrMediationFailed
     { mediationAvailable := covered
       arbitrationAvailable := postMediation
       directLitigationAvailable := postMediation }⟩

theorem art56p1_arbitration_and_litigation_iff (f : InternalDisputeFacts) :
    (internalDisputeRoutes.expected f).directLitigationAvailable = .established ↔
      (f.membershipObjection = .established ∨ f.internalGovernanceOrDistributionDispute = .established) ∧
      f.unwillingOrMediationFailed = .established := by
  simp only [internalDisputeRoutes, FactStatus.and_eq_established_iff, or_eq_established_iff]

/-- 第 56 条第 2 款：检察建议或公益诉讼的触发条件（严格按字面区分“成员身份确认阶段”与其他权益侵害阶段）。 -/
@[legal_model] structure WomenRightsProcuratorialFacts where
  duringMembershipConfirmation : FactStatus
  infringesWomenRights : FactStatus
  harmsPublicInterest : FactStatus

@[legal_model] def procuratorialPublicInterestTriggered :
    LegalModel (WomenRightsProcuratorialFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 56 "2"
       "确认农村集体经济组织成员身份时侵害妇女合法权益，导致社会公共利益受损的，检察机关可以发出检察建议或者依法提起公益诉讼。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 8 "3"
          "妇女享有与男子平等的权利，不得以妇女未婚、结婚、离婚、丧偶、户无男性等为由，侵害妇女在农村集体经济组织中的各项权益。",
        .relatedProvision, "第8条第3款禁止以婚育户籍等理由侵害妇女在组织中的“各项权益”，但第56条第2款字面仅写“确认农村集体经济组织成员身份时”。"⟩]
     conclusion := "字面口径下，须同时满足发生在成员身份确认时、侵害妇女合法权益、导致社会公共利益受损三要件，方直接触发第56条第2款检察建议或公益诉讼权限。"
     scopeNote := "已确认成员资格后在收益分配或土地补偿费分配中歧视妇女且损及公共利益的，落入第8条第3款实体禁止但未落入第56条第2款字面阶段限定，属待法学复核的解释空白（interpretiveGap）。"
     externalFacts := ["侵权是否发生在确认成员身份环节、是否侵害妇女合法权益、是否导致社会公共利益受损。"] },
   fun f => FactStatus.all [f.duringMembershipConfirmation, f.infringesWomenRights, f.harmsPublicInterest]⟩

/-- 候选解释（体系/目的扩张）：依《妇女权益保障法》第77条与本法第8条第3款，将收益分配等全部集体经济组织权益侵害导致的公益受损纳入检察公益诉讼。 -/
@[legal_auxiliary "第56条第2款体系扩张候选解释（覆盖全部集体权益侵害），仅作多解释对照，不代表有权结论"]
def procuratorialPublicInterestExpanded (f : WomenRightsProcuratorialFacts) : FactStatus :=
  f.infringesWomenRights.and f.harmsPublicInterest

/-- 跨条文范围不对称证明（待复核解释空白）：
已确认成员身份的妇女在后续集体收益或土地补偿费分配中遭性别歧视并损及社会公共利益时，
第 56 条第 2 款字面不触发（`.negated`），体系扩张读法触发（`.established`）。 -/
theorem art56p2_vs_art8p3_scope_asymmetry :
    let postConfirmCase : WomenRightsProcuratorialFacts :=
      ⟨.negated, .established, .established⟩
    procuratorialPublicInterestTriggered.expected postConfirmCase = .negated ∧
    procuratorialPublicInterestExpanded postConfirmCase = .established := by
  decide

/-- 第 59 条：集体经济组织对侵害自身合法权益行为的直接诉权。 -/
@[legal_model] def orgDirectLitigationStanding : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 59 "1"
       "对于侵害农村集体经济组织合法权益的行为，农村集体经济组织可以依法向人民法院提起诉讼。"
     methods := [.literal]
     conclusion := "只要存在侵害农村集体经济组织合法权益的行为，组织自身即享有依法起诉的诉权。"
     scopeNote := "仅核组织自身诉权成立前提，不替代诉讼时效或代表人授权审查。"
     externalFacts := ["是否存在侵害农村集体经济组织合法权益的行为。"] },
   fun infringed => infringed⟩

theorem art59_standing_iff (x : FactStatus) :
    orgDirectLitigationStanding.expected x = .established ↔ x = .established := Iff.rfl

/-! ### 第 60 条：职务侵权赔偿与成员派生诉讼（总账线索 `ca75a9afa105` + 监事自审分流空白） -/

/-- 第 60 条第 1 款所列三类可能致损的职务人员身份。 -/
@[legal_model, legal_non_action] inductive Art60DefendantRole where
  | councilMember
  | supervisor
  | seniorManager
  deriving DecidableEq, Repr

@[legal_model] def art60DefendantRoles : LegalModel (List Art60DefendantRole) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 60 "1"
       "农村集体经济组织理事会成员、监事会成员或者监事、主要经营管理人员执行职务时违反法律法规或者农村集体经济组织章程的规定，给农村集体经济组织造成损失的，应当依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "理事会成员、监事会成员或者监事、主要经营管理人员三类人员执行职务违法违章致损的，均依法承担赔偿责任。"
     scopeNote := "三类人员同为第60条第1款潜在被告，但第60条第2款前置书面请求仅指向监事会或者监事。" },
   [.councilMember, .supervisor, .seniorManager]⟩

@[legal_model] def art60DefendantRolesMapping :
    LegalModel.EnumerationMapping art60DefendantRoles :=
  { entries := [
      ("理事会成员", [.councilMember]),
      ("监事会成员或者监事", [.supervisor]),
      ("主要经营管理人员", [.seniorManager])] }

/-- 第 60 条第 1–3 款成员派生诉讼三阶段输入：
- `totalCapableMembers`：本组织具有完全民事行为能力的成员总数；
- `requestingCapableMembers`：联名提出书面请求的具有完全民事行为能力的成员人数（须 `≤ totalCapableMembers`）；
- `daysSinceRequest`：自监事会或者监事收到书面请求之日起的相对整日差（`d = 核查日 - 收到请求日`）；
- `supervisoryRefused`：监事会或者监事是否已明确拒绝提起诉讼；
- `supervisoryStillNotSued`：截至当前，监事会或者监事是否仍未提起诉讼。 -/
@[legal_model] structure DerivativeSuitFacts where
  defendantRole : Art60DefendantRole
  dutyBreachCausingLoss : FactStatus
  orgFailedToSueTimely : FactStatus
  totalCapableMembers : Nat
  requestingCapableMembers : Nat
  writtenRequestToSupervisors : FactStatus
  supervisoryRefused : FactStatus
  daysSinceRequest : Option Nat
  supervisoryStillNotSued : FactStatus

/-- 第 60 条第 3 款十五日等待期的两种计日候选口径输出（以 `daysSinceRequest = some d` 为相对整日差 `d = 核查日 - 收到请求日`）：
- `includeStartDay`：计入首日（`d = 0` 计作第 1 日；等价于满 15 个完整日即届满），
  未明确拒绝时 `d ≤ 14` 仍在十五日等待期内，`15 ≤ d`（即 `14 < d`）仍未起诉即满足等待期要件；
- `excludeStartDay`：不含首日的相对日序口径（`d = 0` 不计入，参照民法典期间起算惯例），
  未明确拒绝时 `d ≤ 15` 仍在十五日等待期内，`15 < d`（即 `16 ≤ d`）仍未起诉方满足等待期要件。 -/
@[legal_model] structure Art60WaitingDayReadings where
  includeStartDay : FactStatus
  excludeStartDay : FactStatus
  deriving DecidableEq, Repr

/-- 第 60 条派生诉讼判定输出：赔偿责任成立、前置书面请求合格，以及成员以自己名义提起派生诉讼的两种计日候选口径判定。 -/
@[legal_model] structure DerivativeSuitOutcome where
  compensationLiability : FactStatus
  preSuitDemandValid : FactStatus
  memberDerivativeStanding : Art60WaitingDayReadings
  deriving DecidableEq, Repr

/-- 第 60 条第 1–3 款字面规则（并列十五日等待期两种计日候选口径）：
- 第 1 款：职务违法违章造成损失即触发赔偿责任；
- 第 2 款：组织未及时起诉时，须 `requestingCapableMembers ≤ totalCapableMembers` 且 `10 ≤ requestingCapableMembers`，
  并向监事会或监事提出书面请求；计数矛盾（总人数为 0 或请求人数大于总人数）返回未定；
- 第 3 款：监事会或监事明确拒绝起诉，或自收到书面请求之日起十五日等待期届满仍未起诉的，
  提出书面请求的成员可以为组织利益以自己名义起诉；因本法未明文规定收到请求当日是否计入，
  `memberDerivativeStanding` 并列输出计入首日（`includeStartDay`：`15 ≤ d`）与不含首日相对日序（`excludeStartDay`：`15 < d`）两种候选读法，不自行判定法定计日。 -/
@[legal_model] def derivativeSuitAssessment :
    LegalModel (DerivativeSuitFacts → DerivativeSuitOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 60 "2"
       "前款规定的人员有前款行为的，农村集体经济组织理事会、监事会或者监事应当向人民法院提起诉讼；未及时提起诉讼的，十名以上具有完全民事行为能力的农村集体经济组织成员可以书面请求监事会或者监事向人民法院提起诉讼。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨art60DefendantRoles.reading.source, .relatedProvision, "第60条第1款明确理事会成员、监事会成员或监事、主要经营管理人员均可能成为致损被告。"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 60 "3"
          "监事会或者监事收到书面请求后拒绝提起诉讼或者自收到请求之日起十五日内未提起诉讼的，前款规定的提出书面请求的农村集体经济组织成员可以为农村集体经济组织的利益，以自己的名义向人民法院提起诉讼。",
        .relatedProvision, "第60条第3款规定拒绝起诉或十五日内未起诉为成员自行起诉的前置条件。"⟩]
     conclusion := "第60条以绝对人数“十名以上”完全民事行为能力成员和“向监事会或者监事书面请求”作为派生诉讼强制前置，且需待拒绝起诉或十五日等待期届满仍未起诉；针对收到请求当日是否计入，并列计入首日（15 ≤ d 满足等待期）与不含首日相对日序（15 < d 满足等待期）两种未核验候选口径。"
     scopeNote := "忠实保留绝对人数10人门槛与单一监事受理路径，不自行添加不足10人替代规则或紧急免等待例外；d 为相对整日差（d = 核查日 - 收到请求日），includeStartDay 以 d ≤ 14 为等待期内、15 ≤ d（14 < d）届满，excludeStartDay 以 d ≤ 15 为等待期内、15 < d（16 ≤ d）届满，本函数不判定法定计日或节假日顺延。"
     assumptions := ["相对整日差 d = 核查日 - 收到请求日；收到请求当日是否计入的两项计日候选均保持 unverified 并列登记，不推定法定计日规则。"]
     externalFacts := ["致损事实、组织未及时起诉事实、完全民事行为能力成员总数与联名人数、书面请求对象、拒绝与否、收到请求后的相对整日差 d 及截至当前监事会或者监事是否仍未起诉。"] },
   fun f =>
     let countStatus :=
       if f.totalCapableMembers = 0 ∨ f.requestingCapableMembers > f.totalCapableMembers then
         .undetermined
       else
         FactStatus.ofBool (decide (10 ≤ f.requestingCapableMembers))
     let demand := FactStatus.all
       [f.dutyBreachCausingLoss, f.orgFailedToSueTimely, countStatus, f.writtenRequestToSupervisors]
     let evalStanding (expired : Nat → Bool) : FactStatus :=
       let waitExpired : FactStatus := match f.daysSinceRequest with
         | none => .undetermined
         | some d => FactStatus.ofBool (expired d)
       let trigger := f.supervisoryRefused.or (waitExpired.and f.supervisoryStillNotSued)
       demand.and trigger
     { compensationLiability := f.dutyBreachCausingLoss
       preSuitDemandValid := demand
       memberDerivativeStanding :=
         { includeStartDay := evalStanding (fun d => decide (14 < d))
           excludeStartDay := evalStanding (fun d => decide (15 < d)) } }⟩

@[legal_model] def art60IncludeStartDayCandidate :
    Interpretation.Candidate DerivativeSuitFacts where
  id := "rural-collective.art60.wait15.include-start-day"
  provisionId := "cn_03_024:2025-05-01:60.3"
  methods := [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国农村集体经济组织法》第60条第3款（计入首日/满15个完整日即届满口径）"
    effectiveDate := some 20250501
    scopeNote := "候选解释：将收到书面请求当日（d = 0）计入十五日（等价于满 15 个完整日未起诉即届满），d ≤ 14 仍在等待期内、15 ≤ d 触发派生诉权；法定计日口径待法学复核。" }
  status := .unverified
  applies := fun f =>
    (derivativeSuitAssessment.expected f).preSuitDemandValid = .established ∧
    f.supervisoryRefused = .negated ∧
    f.supervisoryStillNotSued = .established ∧
    f.daysSinceRequest.isSome = true
  holds := fun f =>
    (derivativeSuitAssessment.expected f).memberDerivativeStanding.includeStartDay = .established

@[legal_model] def art60ExcludeStartDayCandidate :
    Interpretation.Candidate DerivativeSuitFacts where
  id := "rural-collective.art60.wait15.exclude-start-day"
  provisionId := "cn_03_024:2025-05-01:60.3"
  methods := [.systematic]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "《中华人民共和国农村集体经济组织法》第60条第3款（不含首日之相对日序口径）"
    effectiveDate := some 20250501
    scopeNote := "候选解释：参照民法典不含首日的相对日序计期（d = 0 不计入），d ≤ 15 仍在等待期内、15 < d（即 16 ≤ d）方触发派生诉权；法定计日口径待法学复核。" }
  status := .unverified
  applies := fun f =>
    (derivativeSuitAssessment.expected f).preSuitDemandValid = .established ∧
    f.supervisoryRefused = .negated ∧
    f.supervisoryStillNotSued = .established ∧
    f.daysSinceRequest.isSome = true
  holds := fun f =>
    (derivativeSuitAssessment.expected f).memberDerivativeStanding.excludeStartDay = .established

@[legal_model] structure Art60DayCountCandidateSet where
  candidates : List (Interpretation.Candidate DerivativeSuitFacts)

@[legal_model] def art60DayCountCandidates : LegalModel Art60DayCountCandidateSet :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 60 "3"
       "监事会或者监事收到书面请求后拒绝提起诉讼或者自收到请求之日起十五日内未提起诉讼的，前款规定的提出书面请求的农村集体经济组织成员可以为农村集体经济组织的利益，以自己的名义向人民法院提起诉讼。"
     supporting := [
       ⟨derivativeSuitAssessment.reading.source, .relatedProvision,
         "第60条第2款规定十名以上完全民事行为能力成员前置书面请求。"⟩]
     methods := [.literal, .systematic]
     conclusion := "《农村集体经济组织法》未明文规定第60条第3款十五日等待期是否计入收到请求当日，并列计入首日（15 ≤ d 满足等待期）与不含首日相对日序（15 < d 满足等待期）两项未核验候选读法，二者在 d = 15 处直接分歧。"
     scopeNote := "两项候选解释均保持 unverified，不判定法定计日或节假日顺延，交法学复核裁断。"
     externalFacts := ["前置书面请求是否成立、监事会或监事是否明确拒绝、截至当前是否仍未起诉及相对整日差 d。"] },
   ⟨[art60IncludeStartDayCandidate, art60ExcludeStartDayCandidate]⟩⟩

/-- **反隐藏冲突核心缺陷定理一（总账线索 `ca75a9afa105`）**：
对任意具有完全民事行为能力的成员总数严格少于 10 人（`0 < totalCapableMembers < 10`）的小规模农村集体经济组织，
无论有多少成员联名（任意 `requestingCapableMembers ≤ totalCapableMembers`），第 60 条第 2 款前置书面请求与第 3 款成员派生诉讼（在全部两种计日候选口径下）恒为 `.negated`（结构性无法启动）。 -/
theorem art60_small_org_deadlock (f : DerivativeSuitFacts)
    (hPos : 0 < f.totalCapableMembers)
    (hSmall : f.totalCapableMembers < 10)
    (hSub : f.requestingCapableMembers ≤ f.totalCapableMembers) :
    (derivativeSuitAssessment.expected f).preSuitDemandValid = .negated ∧
    (derivativeSuitAssessment.expected f).memberDerivativeStanding.includeStartDay = .negated ∧
    (derivativeSuitAssessment.expected f).memberDerivativeStanding.excludeStartDay = .negated := by
  have hNotBad : ¬ (f.totalCapableMembers = 0 ∨ f.requestingCapableMembers > f.totalCapableMembers) := by omega
  have hNotTen : ¬ (10 ≤ f.requestingCapableMembers) := by omega
  unfold derivativeSuitAssessment
  dsimp only
  simp only [hNotBad, ↓reduceIte, hNotTen, decide_false, FactStatus.ofBool]
  have hDem : FactStatus.all [f.dutyBreachCausingLoss, f.orgFailedToSueTimely,
      .negated, f.writtenRequestToSupervisors] = .negated := by
    cases f.dutyBreachCausingLoss <;> cases f.orgFailedToSueTimely <;>
      cases f.writtenRequestToSupervisors <;> rfl
  rw [hDem]
  exact ⟨rfl, rfl, rfl⟩

/-- 第 60 条第 3 款十五日等待期两种计日候选口径的精确边界与 `d = 15` 处分歧：
1. 计入首日口径（`includeStartDay`）：`d = 14` 仍不可自诉、`d = 15` 可自诉，对任意 `d` 当且仅当 `15 ≤ d` 满足；
2. 不含首日相对日序口径（`excludeStartDay`）：`d = 15` 仍不可自诉、`d = 16` 可自诉，对任意 `d` 当且仅当 `16 ≤ d` 满足；
3. 明确拒绝起诉时，两种口径均无需等待十五日即可自诉；
4. 两项候选解释均保持 `isCurrent = false`（`unverified`），并在 `d = 15` 处构成非空真 `Interpretation.DisagreeOn`。 -/
theorem art60_fifteen_day_boundary (d : Nat) :
    let mk := fun days =>
      ({ defendantRole := .councilMember
         dutyBreachCausingLoss := .established
         orgFailedToSueTimely := .established
         totalCapableMembers := 20
         requestingCapableMembers := 10
         writtenRequestToSupervisors := .established
         supervisoryRefused := .negated
         daysSinceRequest := some days
         supervisoryStillNotSued := .established } : DerivativeSuitFacts)
    (derivativeSuitAssessment.expected (mk 14)).memberDerivativeStanding.includeStartDay = .negated ∧
    (derivativeSuitAssessment.expected (mk 15)).memberDerivativeStanding.includeStartDay = .established ∧
    ((derivativeSuitAssessment.expected (mk d)).memberDerivativeStanding.includeStartDay = .established ↔ 15 ≤ d) ∧
    (derivativeSuitAssessment.expected (mk 15)).memberDerivativeStanding.excludeStartDay = .negated ∧
    (derivativeSuitAssessment.expected (mk 16)).memberDerivativeStanding.excludeStartDay = .established ∧
    ((derivativeSuitAssessment.expected (mk d)).memberDerivativeStanding.excludeStartDay = .established ↔ 16 ≤ d) ∧
    (derivativeSuitAssessment.expected { mk 1 with supervisoryRefused := .established }).memberDerivativeStanding.includeStartDay = .established ∧
    (derivativeSuitAssessment.expected { mk 1 with supervisoryRefused := .established }).memberDerivativeStanding.excludeStartDay = .established ∧
    art60IncludeStartDayCandidate.isCurrent = false ∧
    art60ExcludeStartDayCandidate.isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun f : DerivativeSuitFacts =>
        (derivativeSuitAssessment.expected f).preSuitDemandValid = .established ∧
        f.supervisoryRefused = .negated ∧
        f.supervisoryStillNotSued = .established ∧
        f.daysSinceRequest.isSome = true)
      art60IncludeStartDayCandidate.holds
      art60ExcludeStartDayCandidate.holds := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, ?_, by decide, by decide, rfl, rfl, ?_⟩
  · by_cases h : 14 < d
    · have hle : 15 ≤ d := by omega
      simp [derivativeSuitAssessment, h, hle, FactStatus.all, FactStatus.ofBool, FactStatus.or, FactStatus.and]
    · have hle : ¬ 15 ≤ d := by omega
      simp [derivativeSuitAssessment, h, hle, FactStatus.all, FactStatus.ofBool, FactStatus.or, FactStatus.and]
  · by_cases h : 15 < d
    · have hle : 16 ≤ d := by omega
      simp [derivativeSuitAssessment, h, hle, FactStatus.all, FactStatus.ofBool, FactStatus.or, FactStatus.and]
    · have hle : ¬ 16 ≤ d := by omega
      simp [derivativeSuitAssessment, h, hle, FactStatus.all, FactStatus.ofBool, FactStatus.or, FactStatus.and]
  · refine ⟨⟨.councilMember, .established, .established, 20, 10, .established, .negated, some 15, .established⟩,
      ⟨by decide, rfl, rfl, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
    simp [art60ExcludeStartDayCandidate, derivativeSuitAssessment, FactStatus.all, FactStatus.ofBool,
      FactStatus.or, FactStatus.and]

/-- 第 60 条第 3 款等待支全称三态充要定理（任意满足前置书面请求的案件、任意相对整日差 `d` 与任意
`supervisoryStillNotSued` 三态，在无明确拒绝时同时锁定 `includeStartDay` 与 `excludeStartDay` 两项末端结果）：
- 计入首日口径：肯定 ↔ `15 ≤ d ∧ stillNotSued = .established`，否定 ↔ `d ≤ 14 ∨ stillNotSued = .negated`，
  未定 ↔ `15 ≤ d ∧ stillNotSued = .undetermined`；
- 不含首日口径：肯定 ↔ `16 ≤ d ∧ stillNotSued = .established`，否定 ↔ `d ≤ 15 ∨ stillNotSued = .negated`，
  未定 ↔ `16 ≤ d ∧ stillNotSued = .undetermined`。
两种计日均为未核验候选口径，不裁断法定起算。 -/
theorem art60_wait_branch_tri_state_iff (f : DerivativeSuitFacts) (d : Nat)
    (hDem : (derivativeSuitAssessment.expected f).preSuitDemandValid = .established)
    (hNoRefuse : f.supervisoryRefused = .negated)
    (hDays : f.daysSinceRequest = some d) :
    let out := (derivativeSuitAssessment.expected f).memberDerivativeStanding
    (out.includeStartDay = .established ↔ 15 ≤ d ∧ f.supervisoryStillNotSued = .established) ∧
    (out.includeStartDay = .negated ↔ d ≤ 14 ∨ f.supervisoryStillNotSued = .negated) ∧
    (out.includeStartDay = .undetermined ↔ 15 ≤ d ∧ f.supervisoryStillNotSued = .undetermined) ∧
    (out.excludeStartDay = .established ↔ 16 ≤ d ∧ f.supervisoryStillNotSued = .established) ∧
    (out.excludeStartDay = .negated ↔ d ≤ 15 ∨ f.supervisoryStillNotSued = .negated) ∧
    (out.excludeStartDay = .undetermined ↔ 16 ≤ d ∧ f.supervisoryStillNotSued = .undetermined) := by
  dsimp only [derivativeSuitAssessment] at hDem ⊢
  rw [hDem, hNoRefuse, hDays]
  have h1 :
      ((FactStatus.established.and (FactStatus.negated.or
          ((FactStatus.ofBool (decide (14 < d))).and f.supervisoryStillNotSued))) = .established ↔
        15 ≤ d ∧ f.supervisoryStillNotSued = .established) ∧
      ((FactStatus.established.and (FactStatus.negated.or
          ((FactStatus.ofBool (decide (14 < d))).and f.supervisoryStillNotSued))) = .negated ↔
        d ≤ 14 ∨ f.supervisoryStillNotSued = .negated) ∧
      ((FactStatus.established.and (FactStatus.negated.or
          ((FactStatus.ofBool (decide (14 < d))).and f.supervisoryStillNotSued))) = .undetermined ↔
        15 ≤ d ∧ f.supervisoryStillNotSued = .undetermined) := by
    by_cases h14 : 14 < d
    · have h15 : 15 ≤ d := by omega
      have hnot14 : ¬ (d ≤ 14) := by omega
      cases f.supervisoryStillNotSued <;>
        simp [h14, h15, hnot14, FactStatus.ofBool, FactStatus.or, FactStatus.and]
    · have hle14 : d ≤ 14 := by omega
      have hnot15 : ¬ (15 ≤ d) := by omega
      cases f.supervisoryStillNotSued <;>
        simp [h14, hle14, hnot15, FactStatus.ofBool, FactStatus.or, FactStatus.and]
  have h2 :
      ((FactStatus.established.and (FactStatus.negated.or
          ((FactStatus.ofBool (decide (15 < d))).and f.supervisoryStillNotSued))) = .established ↔
        16 ≤ d ∧ f.supervisoryStillNotSued = .established) ∧
      ((FactStatus.established.and (FactStatus.negated.or
          ((FactStatus.ofBool (decide (15 < d))).and f.supervisoryStillNotSued))) = .negated ↔
        d ≤ 15 ∨ f.supervisoryStillNotSued = .negated) ∧
      ((FactStatus.established.and (FactStatus.negated.or
          ((FactStatus.ofBool (decide (15 < d))).and f.supervisoryStillNotSued))) = .undetermined ↔
        16 ≤ d ∧ f.supervisoryStillNotSued = .undetermined) := by
    by_cases h15 : 15 < d
    · have h16 : 16 ≤ d := by omega
      have hnot15 : ¬ (d ≤ 15) := by omega
      cases f.supervisoryStillNotSued <;>
        simp [h15, h16, hnot15, FactStatus.ofBool, FactStatus.or, FactStatus.and]
    · have hle15 : d ≤ 15 := by omega
      have hnot16 : ¬ (16 ≤ d) := by omega
      cases f.supervisoryStillNotSued <;>
        simp [h15, hle15, hnot16, FactStatus.ofBool, FactStatus.or, FactStatus.and]
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩

/-- 第 60 条第 3 款明确拒绝支保留定理：前置书面请求成立且监事会或监事明确拒绝起诉时，
无论等待日数与 `supervisoryStillNotSued` 取何值，两种计日候选口径下的派生诉权均为肯定。 -/
theorem art60_refusal_branch_preserved (f : DerivativeSuitFacts)
    (hDem : (derivativeSuitAssessment.expected f).preSuitDemandValid = .established)
    (hRefuse : f.supervisoryRefused = .established) :
    (derivativeSuitAssessment.expected f).memberDerivativeStanding.includeStartDay = .established ∧
    (derivativeSuitAssessment.expected f).memberDerivativeStanding.excludeStartDay = .established := by
  dsimp only [derivativeSuitAssessment] at hDem ⊢
  rw [hDem, hRefuse]
  exact ⟨rfl, rfl⟩

/-- 第 60 条第 3 款 `d = 16` 下 `supervisoryStillNotSued` 三态对照见证（显式排除删除 `supervisoryStillNotSued` 合取的错接）：
监事已起诉（`.negated`）双否、未查明（`.undetermined`）双未定、仍未起诉（`.established`）双肯定；明确拒绝支仍双肯定。 -/
theorem art60_wait_stillNotSued_tri_state_witnesses :
    let mk := fun (refused stillNotSued : FactStatus) (days : Nat) =>
      ({ defendantRole := .councilMember
         dutyBreachCausingLoss := .established
         orgFailedToSueTimely := .established
         totalCapableMembers := 20
         requestingCapableMembers := 10
         writtenRequestToSupervisors := .established
         supervisoryRefused := refused
         daysSinceRequest := some days
         supervisoryStillNotSued := stillNotSued } : DerivativeSuitFacts)
    (derivativeSuitAssessment.expected (mk .negated .negated 16)).memberDerivativeStanding =
      ⟨.negated, .negated⟩ ∧
    (derivativeSuitAssessment.expected (mk .negated .undetermined 16)).memberDerivativeStanding =
      ⟨.undetermined, .undetermined⟩ ∧
    (derivativeSuitAssessment.expected (mk .negated .established 16)).memberDerivativeStanding =
      ⟨.established, .established⟩ ∧
    (derivativeSuitAssessment.expected (mk .established .negated 1)).memberDerivativeStanding =
      ⟨.established, .established⟩ := by
  decide

/-- **反隐藏冲突发现二（第 60 条第 1–2 款监事自审分流空白，待法学复核）**：
当致损被告本身就是监事（`defendantRole = .supervisor`）且成员向理事会（而非向被告监事本人）提出书面请求时
（`writtenRequestToSupervisors = .negated`），第 60 条第 2 款字面仅接受向“监事会或者监事”提出书面请求，
从而在全部两种计日候选口径下均否决成员前置请求与派生诉权——与《公司法》第 189 条区分“对董事向监事会请求、对监事向董事会请求”的双向交叉监督机制形成鲜明空白。 -/
theorem art60_supervisor_defendant_self_petition_gap (f : DerivativeSuitFacts)
    (_hSup : f.defendantRole = .supervisor)
    (hToCouncilInstead : f.writtenRequestToSupervisors = .negated) :
    (derivativeSuitAssessment.expected f).preSuitDemandValid = .negated ∧
    (derivativeSuitAssessment.expected f).memberDerivativeStanding.includeStartDay = .negated ∧
    (derivativeSuitAssessment.expected f).memberDerivativeStanding.excludeStartDay = .negated := by
  unfold derivativeSuitAssessment
  dsimp only
  rw [hToCouncilInstead]
  have hDem : FactStatus.all [f.dutyBreachCausingLoss, f.orgFailedToSueTimely,
      if f.totalCapableMembers = 0 ∨ f.requestingCapableMembers > f.totalCapableMembers then
        .undetermined else FactStatus.ofBool (decide (10 ≤ f.requestingCapableMembers)),
      .negated] = .negated := by
    cases f.dutyBreachCausingLoss <;> cases f.orgFailedToSueTimely <;>
      cases (if f.totalCapableMembers = 0 ∨ f.requestingCapableMembers > f.totalCapableMembers then
        .undetermined else FactStatus.ofBool (decide (10 ≤ f.requestingCapableMembers))) <;> rfl
  rw [hDem]
  exact ⟨rfl, rfl, rfl⟩

/-- 候选修法补丁（小规模组织门槛）：将绝对人数门槛修正为 `min 10 totalCapableMembers`，保证任何有至少 1 名完全民事行为能力成员的组织均有可达子集。 -/
@[legal_auxiliary "第60条小规模组织派生诉讼门槛修法补丁对照，不代表现行法条明文"]
def art60PatchedMinRequesters (totalCapableMembers : Nat) : Nat :=
  min 10 totalCapableMembers

@[legal_auxiliary "第60条小规模组织派生诉讼门槛修法补丁的可达性证明，不代表现行成文法结论"]
theorem art60_patched_threshold_always_satisfiable (total : Nat) (hPos : 0 < total) :
    ∃ req : Nat, 0 < req ∧ req ≤ total ∧ art60PatchedMinRequesters total ≤ req := by
  refine ⟨total, hPos, Nat.le_refl _, ?_⟩
  unfold art60PatchedMinRequesters
  omega

/-! ### 第 62–63 条：地方政府不当干预追责与组织行政救济权 -/

/-- 第 62 条：地方人民政府及其有关部门非法干预或监管失职的上级政府责令改正与追责。 -/
@[legal_model] def localGovViolationRemedies :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 62 "1"
       "地方人民政府及其有关部门非法干预农村集体经济组织经营管理和财产管理活动或者未依法履行相应监管职责的，由上级人民政府责令限期改正；情节严重的，依法追究相关责任人员的法律责任。"
     methods := [.literal]
     conclusion := "地方政府或其有关部门存在非法干预或未依法履职任一情形的，由上级人民政府责令限期改正；情节严重的，依法追究相关责任人员法律责任。"
     scopeNote := "仅判别行政监督追责触发要件，具体处分类型依公务员法及政务处分法确定。"
     externalFacts := ["是否存在非法干预经营或财产管理活动、是否未依法履行监管职责、是否情节严重。"] },
   fun illegalInterference regulatoryDereliction serious =>
     let base := illegalInterference.or regulatoryDereliction
     (base, base.and serious)⟩

theorem art62_superior_order_iff (i d s : FactStatus) :
    (localGovViolationRemedies.expected i d s).1 = .established ↔
      i = .established ∨ d = .established :=
  or_eq_established_iff i d

theorem art62_serious_accountability_iff (i d s : FactStatus) :
    (localGovViolationRemedies.expected i d s).2 = .established ↔
      (i = .established ∨ d = .established) ∧ s = .established := by
  simp [localGovViolationRemedies, FactStatus.and_eq_established_iff, or_eq_established_iff]

/-- 第 63 条：农村集体经济组织不服行政机关行政行为时的行政复议与行政诉讼双轨救济。 -/
@[legal_model] def orgAdminRemedyStanding : LegalModel (FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 63 "1"
       "农村集体经济组织对行政机关的行政行为不服的，可以依法申请行政复议或者提起行政诉讼。"
     methods := [.literal]
     conclusion := "组织对行政行为不服的，依法享有申请行政复议和提起行政诉讼两项救济权。"
     scopeNote := "具体复议前置或起诉期限依《行政复议法》《行政诉讼法》另行核验。"
     externalFacts := ["是否存在对组织作出且组织不服的行政机关行政行为。"] },
   fun aggrievedByAdminAct => (aggrievedByAdminAct, aggrievedByAdminAct)⟩

theorem art63_remedies_iff (a : FactStatus) :
    (orgAdminRemedyStanding.expected a).1 = .established ∧
    (orgAdminRemedyStanding.expected a).2 = .established ↔ a = .established := by
  cases a <;> decide

/-! ## 第八章 附则：代行职能、存量过渡保护与施行日期（第 64–67 条） -/

/-- 第 64 条：未设立农村集体经济组织时，村民委员会、村民小组依法代行职能并参照适用本法。 -/
@[legal_model] def actingInLieuRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 64 "1"
       "未设立农村集体经济组织的，村民委员会、村民小组可以依法代行农村集体经济组织的职能。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 64 "2"
          "村民委员会、村民小组依法代行农村集体经济组织职能的，讨论决定有关集体财产和成员权益的事项参照适用本法的相关规定。",
        .relatedProvision, "第64条第2款要求代行职能讨论集体财产和成员权益事项时参照适用本法。"⟩]
     conclusion := "仅在尚未设立农村集体经济组织时，村民委员会或村民小组方可依法代行职能；在代行状态下讨论决定集体财产和成员权益事项时，须参照适用本法相关规定。"
     scopeNote := "已设立农村集体经济组织的，村委会或村民小组不得依据本条代行。"
     externalFacts := ["是否已设立农村集体经济组织、是否由村委会/村民小组依法代行、待决事项是否涉及集体财产或成员权益。"] },
   fun orgEstablished isVillageCommitteeOrGroup propertyOrMemberRightsMatter =>
     let mayAct := orgEstablished.not.and isVillageCommitteeOrGroup
     (mayAct, mayAct.and propertyOrMemberRightsMatter)⟩

theorem art64_no_acting_when_org_established (v m : FactStatus) :
    (actingInLieuRule.expected .established v m).1 = .negated ∧
    (actingInLieuRule.expected .established v m).2 = .negated := by
  cases v <;> cases m <;> decide

theorem art64_reference_application_iff (e v m : FactStatus) :
    (actingInLieuRule.expected e v m).2 = .established ↔
      e = .negated ∧ v = .established ∧ m = .established := by
  cases e <;> cases v <;> cases m <;> decide

/-- 第 67 条：本法法定施行日期（2025 年 5 月 1 日），采用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历表示。 -/
@[legal_model] def statuteEffectiveDate : LegalModel Ymd :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 67 "1"
       "本法自2025年5月1日起施行。"
     methods := [.literal]
     conclusion := "《中华人民共和国农村集体经济组织法》自公历 2025 年 5 月 1 日起施行。"
     scopeNote := "使用精确公历日期 Ymd，仅表达文本施行起始日，不自动决定个案溯及力。" },
   ⟨2025, 5, 1⟩⟩

/-- 第 67 条：在任意有效公历日期 `d` 检验本法是否已到达施行日（`2025-05-01 ≤ d`）；非法日期失败关闭返回 `none`。 -/
@[legal_model] def statuteInForceOn : LegalModel (Ymd → Option Bool) :=
  ⟨{ source := statuteEffectiveDate.reading.source
     methods := [.literal]
     conclusion := "2025年5月1日当日及之后返回 true，此前返回 false，无效公历日期返回 none。"
     scopeNote := "仅判定施行起始边界，不替代废止或修正事件登记。" },
   fun d =>
     if d.valid then some (statuteEffectiveDate.expected.le d)
     else none⟩

theorem art67_effective_date_boundary :
    statuteInForceOn.expected ⟨2025, 4, 30⟩ = some false ∧
    statuteInForceOn.expected ⟨2025, 5, 1⟩ = some true ∧
    statuteInForceOn.expected ⟨2025, 2, 29⟩ = none := by
  decide

/-- 第 65 条：本法施行前（`< 2025-05-01`）已按国家规定登记的组织及其名称，在法人登记证书有效期限内继续有效。 -/
@[legal_model] structure PreEnactmentRegistrationFacts where
  registeredDate : Ymd
  registeredUnderStateRules : FactStatus
  certificateExpiryDate : Ymd
  queryDate : Ymd

@[legal_model] def preEnactmentRegistrationContinuesValid :
    LegalModel (PreEnactmentRegistrationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 65 "1"
       "本法施行前已经按照国家规定登记的农村集体经济组织及其名称，本法施行后在法人登记证书有效期限内继续有效。"
     methods := [.literal, .systematic]
     supporting := [⟨statuteEffectiveDate.reading.source, .relatedProvision, "第67条确定施行日为2025-05-01。"⟩]
     conclusion := "登记日早于 2025-05-01、按国家规定登记，且查询日处于本法施行后且不超过证书有效期限（`queryDate ≤ certificateExpiryDate`）时，原登记与名称继续有效。"
     scopeNote := "任一公历日期无效时失败关闭返回未定；证书届满后须按本法换证变更。"
     externalFacts := ["原登记日期、是否按国家规定登记、登记证书有效期届满日、查询日。"] },
   fun f =>
     if !(f.registeredDate.valid && f.certificateExpiryDate.valid && f.queryDate.valid) then
       .undetermined
     else
       let preEnactment := FactStatus.ofBool (f.registeredDate.lt statuteEffectiveDate.expected)
       let withinCertTerm := FactStatus.ofBool
         (statuteEffectiveDate.expected.le f.queryDate && f.queryDate.le f.certificateExpiryDate)
       FactStatus.all [preEnactment, f.registeredUnderStateRules, withinCertTerm]⟩

theorem art65_transitional_boundaries :
    preEnactmentRegistrationContinuesValid.expected
      ⟨⟨2024, 12, 1⟩, .established, ⟨2029, 12, 1⟩, ⟨2025, 5, 1⟩⟩ = .established ∧
    preEnactmentRegistrationContinuesValid.expected
      ⟨⟨2024, 12, 1⟩, .established, ⟨2029, 12, 1⟩, ⟨2029, 12, 2⟩⟩ = .negated ∧
    preEnactmentRegistrationContinuesValid.expected
      ⟨⟨2025, 5, 1⟩, .established, ⟨2030, 5, 1⟩, ⟨2025, 6, 1⟩⟩ = .negated := by
  decide

/-- 第 66 条：本法施行前开展农村集体产权制度改革时已被确认的成员，本法施行后不需要重新确认。 -/
@[legal_model] def exemptFromReconfirmation :
    LegalModel (Ymd → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 66 "1"
       "本法施行前农村集体经济组织开展农村集体产权制度改革时已经被确认的成员，本法施行后不需要重新确认。"
     methods := [.literal, .systematic]
     supporting := [⟨statuteEffectiveDate.reading.source, .relatedProvision, "第67条确定施行日为2025-05-01。"⟩]
     conclusion := "确认日期早于 2025-05-01 且系在农村集体产权制度改革中已被确认的成员，本法施行后免予重新确认。"
     scopeNote := "日期非法时返回未定；不排除本法施行后因第17条法定丧失事由发生的身份变动。"
     externalFacts := ["成员确认日期、是否系在农村集体产权制度改革时已被确认。"] },
   fun confirmedDate confirmedInReform =>
     if !confirmedDate.valid then .undetermined
     else (FactStatus.ofBool (confirmedDate.lt statuteEffectiveDate.expected)).and confirmedInReform⟩

theorem art66_reform_member_exempt_boundary :
    exemptFromReconfirmation.expected ⟨2025, 4, 30⟩ .established = .established ∧
    exemptFromReconfirmation.expected ⟨2025, 5, 1⟩ .established = .negated ∧
    exemptFromReconfirmation.expected ⟨2025, 2, 30⟩ .established = .undetermined := by
  decide

/-! ### 匿名纯内核回归例 -/

example :
    (fiscalProjectPriorityEligible.expected .established .established (some .oldRevolutionary)) = (.established, true) ∧
    (internalDisputeRoutes.expected ⟨.established, .negated, .established⟩).arbitrationAvailable = .established ∧
    (internalDisputeRoutes.expected ⟨.established, .negated, .established⟩).directLitigationAvailable = .established ∧
    (localGovViolationRemedies.expected .established .negated .established) = (.established, .established) := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art49_priority_project_negated_iff (s q : FactStatus)
    (r : Option PrioritySupportRegion) :
    (fiscalProjectPriorityEligible.expected s q r).1 = .negated ↔
      s = .negated ∨ q = .negated := by
  simp [fiscalProjectPriorityEligible, FactStatus.and_eq_negated_iff]

theorem art50_art51_tax_and_cost_negated_iff (a b c d : FactStatus) :
    ((taxPreferenceAndCostAccounting.expected a b c d).1 = .negated ↔
      a = .negated ∨ b = .negated) ∧
    ((taxPreferenceAndCostAccounting.expected a b c d).2 = .negated ↔
      c = .negated ∨ d = .negated) := by
  simp [taxPreferenceAndCostAccounting, FactStatus.and_eq_negated_iff]

theorem art53_to_55_support_tristate_iff (f : LandTalentInfraSupportFacts) :
    ((landTalentInfraSupportMet.expected f).1 = .negated ↔
      f.villagePlanArrangesLand = .negated ∨ f.reclaimedQuotaIncomeProtected = .negated) ∧
    (landTalentInfraSupportMet.expected f).2.1 = f.talentPlanAndIncentiveSet ∧
    (landTalentInfraSupportMet.expected f).2.2 = f.publicFacilityInfraSupported := by
  simp [landTalentInfraSupportMet, FactStatus.and_eq_negated_iff]

theorem art56p1_internalDisputeRoutes_tristate_iff (f : InternalDisputeFacts) :
    ((internalDisputeRoutes.expected f).mediationAvailable = .established ↔
      f.membershipObjection = .established ∨ f.internalGovernanceOrDistributionDispute = .established) ∧
    ((internalDisputeRoutes.expected f).mediationAvailable = .negated ↔
      f.membershipObjection = .negated ∧ f.internalGovernanceOrDistributionDispute = .negated) ∧
    (internalDisputeRoutes.expected f).arbitrationAvailable =
      (internalDisputeRoutes.expected f).directLitigationAvailable ∧
    ((internalDisputeRoutes.expected f).directLitigationAvailable = .negated ↔
      (f.membershipObjection = .negated ∧ f.internalGovernanceOrDistributionDispute = .negated) ∨
      f.unwillingOrMediationFailed = .negated) := by
  simp [internalDisputeRoutes, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art56p2_procuratorial_tristate_iff (f : WomenRightsProcuratorialFacts) :
    (procuratorialPublicInterestTriggered.expected f = .established ↔
      f.duringMembershipConfirmation = .established ∧
      f.infringesWomenRights = .established ∧
      f.harmsPublicInterest = .established) ∧
    (procuratorialPublicInterestTriggered.expected f = .negated ↔
      f.duringMembershipConfirmation = .negated ∨
      f.infringesWomenRights = .negated ∨
      f.harmsPublicInterest = .negated) := by
  simp [procuratorialPublicInterestTriggered, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem art59_standing_eq (x : FactStatus) :
    orgDirectLitigationStanding.expected x = x :=
  rfl

theorem art62_localGovViolationRemedies_negated_iff (i d s : FactStatus) :
    ((localGovViolationRemedies.expected i d s).1 = .negated ↔
      i = .negated ∧ d = .negated) ∧
    ((localGovViolationRemedies.expected i d s).2 = .negated ↔
      (i = .negated ∧ d = .negated) ∨ s = .negated) := by
  simp [localGovViolationRemedies, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem art63_remedies_eq (a : FactStatus) :
    orgAdminRemedyStanding.expected a = (a, a) :=
  rfl

theorem art64_actingInLieu_tristate_iff (e v m : FactStatus) :
    ((actingInLieuRule.expected e v m).1 = .established ↔
      e = .negated ∧ v = .established) ∧
    ((actingInLieuRule.expected e v m).1 = .negated ↔
      e = .established ∨ v = .negated) ∧
    ((actingInLieuRule.expected e v m).2 = .negated ↔
      e = .established ∨ v = .negated ∨ m = .negated) := by
  simp [actingInLieuRule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, or_assoc]

theorem art66_exemptFromReconfirmation_tristate_iff (d : Ymd) (c : FactStatus) :
    (exemptFromReconfirmation.expected d c = .established ↔
      d.valid = true ∧ d.lt statuteEffectiveDate.expected = true ∧ c = .established) ∧
    (exemptFromReconfirmation.expected d c = .negated ↔
      d.valid = true ∧ (d.lt statuteEffectiveDate.expected = false ∨ c = .negated)) := by
  cases hv : d.valid <;>
    simp [exemptFromReconfirmation, hv, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_established_iff,
      FactStatus.ofBool_eq_negated_iff]

end CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CollectiveSupportAndRemedies
