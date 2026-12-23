import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国农民专业合作社法》成员资格与入社、成员代表大会阈值及治理任职回避

2017 年 12 月 27 日修订，2018 年 7 月 1 日起施行，现行有效（`cn_03_021`）。
官方文本来源：全国人大网（`http://www.npc.gov.cn/npc/c2/c12435/201905/t20190521_275660.html`），
逐字核对自固定镜像 `lexifina/china-law@8cfb75cf/法律/农民专业合作社法`。

本模块建模并证明第三章未覆盖条文（第 19、21、23、24 条）与第四章未覆盖条文（第 29、32–35、37–38 条），合计 11 条：
- 第 19、24 条：公民与企事业单位/社会组织入社资格、禁止具有管理公共事务职能的单位加入、成员名册备案、
  已成立合作社入社的书面申请+大会表决+第 20 条农民 80% 与单位上限复核；
  并显性证出第 19 条“具有民事行为能力的公民”未写明“完全民事行为能力”对限制民事行为能力人的解释分歧（待法学复核）；
- 第 21、23 条：五项成员法定权利与五项成员法定义务；
- 第 29 条：成员大会九项法定职权；
- 第 32 条：成员代表大会设立门槛（超过 150 人，即 `≥ 151`）与代表人数规则（一般为总人数 10%，最低 51 人）；
  区分法定无例外最低人数下限（恒为 51 人）与按总人数 10% 向下取整的一般比例参考人数，并列展示“文字 51 人底线读法”与“10% 与 51 人取大值之严格参考口径”；
  **精确算术证出 `151 ≤ n ≤ 509` 整个区间内 51 人下限严格高于 10% 指导比例（在 `n = 151` 时下限达 33.77%，超指导比例三倍），并对任意可设立人数全称证明两类人数输出（含 `n = 600`、`n = 609` 复验），
  且第 32 条第 1 款允许代表大会行使“全部职权”却未规定代表大会独立表决门槛与附加表决权处理规则**；
- 第 33–35、37–38 条：理事长法定代表人、理事会/监事会一人一票、会议记录签名、理事长/理事可兼任经理但不得兼任监事、
  同业竞业兼职禁令（并显性证出第 37 条未将现任“监事”列入同业禁任主体的不对称空白）以及执行相关公务人员全面禁任规则。
-/

namespace CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeMembersAndGovernance

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的纯逻辑辅助定理，不承载独立法律判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第三章 成员资格、权利义务与入社程序（第 19、21、23、24 条） -/

/-- 第 19 条第 1 款：可申请加入农民专业合作社的主体类别与行为能力/公共职能属性。 -/
@[legal_model, legal_non_action] inductive ApplicantCategory where
  | citizen
  | businessRelatedEnterprise
  | businessRelatedPublicInstitution
  | businessRelatedSocialOrg
  deriving DecidableEq, Repr

@[legal_model] def applicantCategories : LegalModel (List ApplicantCategory) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 19 "1"
       "具有民事行为能力的公民，以及从事与农民专业合作社业务直接有关的生产经营活动的企业、事业单位或者社会组织，能够利用农民专业合作社提供的服务，承认并遵守农民专业合作社章程，履行章程规定的入社手续的，可以成为农民专业合作社的成员。但是，具有管理公共事务职能的单位不得加入农民专业合作社。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 19 "2"
          "农民专业合作社应当置备成员名册，并报登记机关。",
        .relatedProvision, "第19条第2款规定置备成员名册并报登记机关义务。"⟩]
     conclusion := "合格申请人涵盖具有民事行为能力的公民以及从事直接相关生产经营的企业、事业单位和社会组织，但具有管理公共事务职能的单位一律禁止加入。"
     scopeNote := "公民仅写“具有民事行为能力”而未写“完全民事行为能力”，限制民事行为能力人能否入社存在解释分歧（见下方对照）。" },
   [.citizen, .businessRelatedEnterprise, .businessRelatedPublicInstitution, .businessRelatedSocialOrg]⟩

@[legal_model] def applicantCategoriesMapping :
    LegalModel.EnumerationMapping applicantCategories :=
  { entries := [
      ("公民", [.citizen]),
      ("企业", [.businessRelatedEnterprise]),
      ("事业单位", [.businessRelatedPublicInstitution]),
      ("社会组织", [.businessRelatedSocialOrg])] }

/-- 第 19 条第 1 款成员资格审查事实：
对公民区分 `hasFullCivilCapacity`（完全民事行为能力）与 `hasLimitedCivilCapacity`（限制民事行为能力），
以忠实暴露“具有民事行为能力”的文义边界。 -/
@[legal_model] structure MemberQualificationFacts where
  category : ApplicantCategory
  hasFullCivilCapacity : FactStatus
  hasLimitedCivilCapacity : FactStatus
  engagesDirectlyRelatedBusiness : FactStatus
  hasPublicAffairsManagementFunction : FactStatus
  canUseCoopServices : FactStatus
  acceptsAndObeysCharter : FactStatus
  completedCharterFormalities : FactStatus

/-- 第 19 条第 1 款字面资格模型（“具有民事行为能力”按字面包含完全或限制民事行为能力；单位须从事直接相关经营且非公共事务管理单位）。 -/
@[legal_model] def memberQualificationLiteral :
    LegalModel (MemberQualificationFacts → FactStatus) :=
  ⟨{ source := applicantCategories.reading.source
     methods := [.literal]
     conclusion := "字面口径下，公民具备完全或限制民事行为能力即满足“具有民事行为能力”；单位须从事与合作社业务直接有关的生产经营且不具有管理公共事务职能；二者均须能够利用服务、承认遵守章程并履行入社手续。"
     scopeNote := "若采实务限缩读法（仅限完全民事行为能力公民），对限制民事行为能力公民结论相反（见下方分歧定理）。"
     externalFacts := ["申请人类别、民事行为能力状态、是否从事直接相关生产经营、是否具有管理公共事务职能、能否利用服务、是否承认遵守章程并履行入社手续。"] },
   fun f =>
     let subjectOk := match f.category with
       | .citizen => f.hasFullCivilCapacity.or f.hasLimitedCivilCapacity
       | _ => f.engagesDirectlyRelatedBusiness.and f.hasPublicAffairsManagementFunction.not
     FactStatus.all [subjectOk, f.canUseCoopServices, f.acceptsAndObeysCharter,
       f.completedCharterFormalities]⟩

/-- 候选解释（实务限缩读法）：要求公民具备完全民事行为能力（对照《农村集体经济组织法》第 26 条）。 -/
@[legal_auxiliary "第19条第1款限制民事行为能力公民资格的体系限缩候选解释，待法学复核"]
def memberQualificationFullCapacityOnly (f : MemberQualificationFacts) : FactStatus :=
  let subjectOk := match f.category with
    | .citizen => f.hasFullCivilCapacity
    | _ => f.engagesDirectlyRelatedBusiness.and f.hasPublicAffairsManagementFunction.not
  FactStatus.all [subjectOk, f.canUseCoopServices, f.acceptsAndObeysCharter,
    f.completedCharterFormalities]

theorem art19_public_affairs_unit_always_barred (f : MemberQualificationFacts)
    (hUnit : f.category ≠ .citizen)
    (hPub : f.hasPublicAffairsManagementFunction = .established) :
    memberQualificationLiteral.expected f = .negated := by
  unfold memberQualificationLiteral
  dsimp only
  cases hc : f.category with
  | citizen => exact absurd hc hUnit
  | businessRelatedEnterprise | businessRelatedPublicInstitution | businessRelatedSocialOrg =>
    rw [hPub]
    cases f.engagesDirectlyRelatedBusiness <;>
      cases f.canUseCoopServices <;>
      cases f.acceptsAndObeysCharter <;>
      cases f.completedCharterFormalities <;> rfl

/-- 解释分歧证明（待法学复核）：对年满十六周岁未满十八周岁非以自己劳动收入为主要生活来源的限制民事行为能力公民，
第 19 条第 1 款字面读法认可其具备“民事行为能力”，而“完全民事行为能力”限缩读法予以否定。 -/
theorem art19_limitedCapacity_citizen_divergence :
    Interpretation.DisagreeOn
      (fun f : MemberQualificationFacts =>
        f.category = .citizen ∧ f.hasFullCivilCapacity = .negated ∧
        f.hasLimitedCivilCapacity = .established)
      (fun f => memberQualificationLiteral.expected f = .established)
      (fun f => memberQualificationFullCapacityOnly f = .established) := by
  refine ⟨⟨.citizen, .negated, .established, .negated, .negated,
      .established, .established, .established⟩, ⟨rfl, rfl, rfl⟩, Or.inl ⟨by decide, by decide⟩⟩

/-- 第 21 条：农民专业合作社成员享有的五项法定权利。 -/
@[legal_model, legal_non_action] inductive CoopMemberRight where
  | attendVoteElectDemocraticManage
  | useServicesAndFacilities
  | shareSurplus
  | inspectRecordsAndAuditReports
  | otherCharterRights
  deriving DecidableEq, Repr

@[legal_model] def coopMemberRights : LegalModel (List CoopMemberRight) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 21 "1"
       "农民专业合作社成员享有下列权利："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 21 "1.1"
          "（一）参加成员大会，并享有表决权、选举权和被选举权，按照章程规定对本社实行民主管理；",
        .relatedProvision, "第1项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 21 "1.2"
          "（二）利用本社提供的服务和生产经营设施；",
        .relatedProvision, "第2项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 21 "1.3"
          "（三）按照章程规定或者成员大会决议分享盈余；",
        .relatedProvision, "第3项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 21 "1.4"
          "（四）查阅本社的章程、成员名册、成员大会或者成员代表大会记录、理事会会议决议、监事会会议决议、财务会计报告、会计账簿和财务审计报告；",
        .relatedProvision, "第4项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 21 "1.5"
          "（五）章程规定的其他权利。",
        .relatedProvision, "第5项"⟩]
     conclusion := "成员享有民主参与、利用服务设施、分享盈余、广泛查阅财务审计及会议账簿资料与章程其他权利共五项。"
     scopeNote := "第4项赋予成员直接查阅会计账簿和财务审计报告权，未附加《公司法》式书面说明目的的前置限制。" },
   [.attendVoteElectDemocraticManage, .useServicesAndFacilities, .shareSurplus,
    .inspectRecordsAndAuditReports, .otherCharterRights]⟩

@[legal_model] def coopMemberRightsMapping : LegalModel.EnumerationMapping coopMemberRights :=
  { entries := [
      ("参加成员大会", [.attendVoteElectDemocraticManage]),
      ("利用本社提供的服务和生产经营设施", [.useServicesAndFacilities]),
      ("分享盈余", [.shareSurplus]),
      ("查阅本社的章程", [.inspectRecordsAndAuditReports]),
      ("章程规定的其他权利", [.otherCharterRights])] }

theorem art21_member_rights_complete (r : CoopMemberRight) :
    coopMemberRights.expected.contains r = true := by
  cases r <;> decide

/-- 第 23 条：农民专业合作社成员承担的五项法定义务。 -/
@[legal_model, legal_non_action] inductive CoopMemberDuty where
  | executeResolutions
  | contributeCapitalPerCharter
  | transactWithCoopPerCharter
  | shareLossesPerCharter
  | otherCharterDuties
  deriving DecidableEq, Repr

@[legal_model] def coopMemberDuties : LegalModel (List CoopMemberDuty) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 23 "1"
       "农民专业合作社成员承担下列义务："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 23 "1.1"
          "（一）执行成员大会、成员代表大会和理事会的决议；", .relatedProvision, "第1项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 23 "1.2"
          "（二）按照章程规定向本社出资；", .relatedProvision, "第2项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 23 "1.3"
          "（三）按照章程规定与本社进行交易；", .relatedProvision, "第3项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 23 "1.4"
          "（四）按照章程规定承担亏损；", .relatedProvision, "第4项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 23 "1.5"
          "（五）章程规定的其他义务。", .relatedProvision, "第5项"⟩]
     conclusion := "成员须履行执行决议、按章程出资、按章程交易、按章程承担亏损（受第6条有限责任上限约束）及其他章程义务。"
     scopeNote := "第4项承担亏损上限受第6条账户内出资额和公积金份额之和限制。" },
   [.executeResolutions, .contributeCapitalPerCharter, .transactWithCoopPerCharter,
    .shareLossesPerCharter, .otherCharterDuties]⟩

@[legal_model] def coopMemberDutiesMapping : LegalModel.EnumerationMapping coopMemberDuties :=
  { entries := [
      ("执行成员大会、成员代表大会和理事会的决议", [.executeResolutions]),
      ("按照章程规定向本社出资", [.contributeCapitalPerCharter]),
      ("按照章程规定与本社进行交易", [.transactWithCoopPerCharter]),
      ("按照章程规定承担亏损", [.shareLossesPerCharter]),
      ("章程规定的其他义务", [.otherCharterDuties])] }

theorem art23_member_duties_complete (d : CoopMemberDuty) :
    coopMemberDuties.expected.contains d = true := by
  cases d <;> decide

/-- 第 24 条：加入已成立农民专业合作社的完整实质与程序要件（联动第 19、20 条）。
`postFarmers` / `postOtherCitizens` / `postUnits` 为吸纳该申请人后的成员结构计数。 -/
@[legal_model] structure AdmissionApplicationFacts where
  applicantQualification : MemberQualificationFacts
  postFarmers : Nat
  postOtherCitizens : Nat
  postUnits : Nat
  writtenApplicationToChairOrBoard : FactStatus
  approvedByAssemblyOrDelegates : FactStatus

@[legal_model] def admissionToEstablishedCoopValid :
    LegalModel (AdmissionApplicationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 24 "1"
       "符合本法第十九条、第二十条规定的公民、企业、事业单位或者社会组织，要求加入已成立的农民专业合作社，应当向理事长或者理事会提出书面申请，经成员大会或者成员代表大会表决通过后，成为本社成员。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨applicantCategories.reading.source, .relatedProvision, "第19条主体资格与公共事务单位排除。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 20 "1"
          "农民专业合作社的成员中，农民至少应当占成员总数的百分之八十。",
        .relatedProvision, "第20条第1款要求吸纳后农民仍占至少80%。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 20 "2"
          "成员总数二十人以下的，可以有一个企业、事业单位或者社会组织成员；成员总数超过二十人的，企业、事业单位和社会组织成员不得超过成员总数的百分之五。",
        .relatedProvision, "第20条第2款单位成员上限限制。"⟩]
     conclusion := "加入已成立合作社须同时满足第19条主体资格、吸纳后仍符合第20条农民≥80%与单位上限、向理事长或理事会书面申请，并经成员大会或成员代表大会表决通过。"
     scopeNote := "吸纳后总人数为零（数据矛盾）返回未定。"
     externalFacts := ["申请人资格事实、吸纳后三类成员人数、书面申请提交对象及大会表决结果。"] },
   fun f =>
     let total := f.postFarmers + f.postOtherCitizens + f.postUnits
     let ratioOk :=
       if total = 0 then .undetermined
       else
         let farmerOk := 4 * total ≤ 5 * f.postFarmers
         let unitOk := if total ≤ 20 then f.postUnits ≤ 1 else 20 * f.postUnits ≤ total
         FactStatus.ofBool (decide (farmerOk ∧ unitOk))
     FactStatus.all [memberQualificationLiteral.expected f.applicantQualification,
       ratioOk, f.writtenApplicationToChairOrBoard, f.approvedByAssemblyOrDelegates]⟩

theorem art24_admission_blocks_unit_cap_breach (q : MemberQualificationFacts) :
    admissionToEstablishedCoopValid.expected ⟨q, 16, 2, 2, .established, .established⟩ = .negated := by
  unfold admissionToEstablishedCoopValid
  dsimp only
  cases memberQualificationLiteral.expected q <;> rfl

theorem art24_admission_accepts_compliant_farmer :
    let q : MemberQualificationFacts :=
      ⟨.citizen, .established, .negated, .negated, .negated, .established, .established, .established⟩
    admissionToEstablishedCoopValid.expected ⟨q, 8, 1, 1, .established, .established⟩ = .established := by
  decide

/-! ## 第四章 成员大会职权、成员代表大会阈值与治理任职回避（第 29、32–35、37–38 条） -/

/-- 第 29 条：农民专业合作社成员大会的九项法定职权。 -/
@[legal_model, legal_non_action] inductive CoopAssemblyPower where
  | amendCharter
  | electRecallOfficers
  | decideDisposalInvestGuarantee
  | approveReportSurplusLoss
  | decideMergerDivisionDissolutionFederation
  | decideHiredStaffTerms
  | reviewMembershipAndExpulsion
  | decideReserveExtractionAndUse
  | otherCharterPowers
  deriving DecidableEq, Repr

@[legal_model] def coopAssemblyPowers : LegalModel (List CoopAssemblyPower) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 29 "1"
       "农民专业合作社成员大会由全体成员组成，是本社的权力机构，行使下列职权："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 29 "1.1" "（一）修改章程；", .relatedProvision, "第1项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 29 "1.2" "（二）选举和罢免理事长、理事、执行监事或者监事会成员；", .relatedProvision, "第2项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 29 "1.3" "（三）决定重大财产处置、对外投资、对外担保和生产经营活动中的其他重大事项；", .relatedProvision, "第3项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 29 "1.4" "（四）批准年度业务报告、盈余分配方案、亏损处理方案；", .relatedProvision, "第4项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 29 "1.5" "（五）对合并、分立、解散、清算，以及设立、加入联合社等作出决议；", .relatedProvision, "第5项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 29 "1.6" "（六）决定聘用经营管理人员和专业技术人员的数量、资格和任期；", .relatedProvision, "第6项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 29 "1.7" "（七）听取理事长或者理事会关于成员变动情况的报告，对成员的入社、除名等作出决议；", .relatedProvision, "第7项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 29 "1.8" "（八）公积金的提取及使用；", .relatedProvision, "第8项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 29 "1.9" "（九）章程规定的其他职权。", .relatedProvision, "第9项"⟩]
     conclusion := "成员大会由全体成员组成，依法行使九项法定职权。"
     scopeNote := "第1项修改章程与第5项合并、分立、解散、设立或加入联合社适用第30条第2款三分之二以上特别表决门槛。" },
   [.amendCharter, .electRecallOfficers, .decideDisposalInvestGuarantee,
    .approveReportSurplusLoss, .decideMergerDivisionDissolutionFederation,
    .decideHiredStaffTerms, .reviewMembershipAndExpulsion,
    .decideReserveExtractionAndUse, .otherCharterPowers]⟩

@[legal_model] def coopAssemblyPowersMapping : LegalModel.EnumerationMapping coopAssemblyPowers :=
  { entries := [
      ("修改章程", [.amendCharter]),
      ("选举和罢免理事长、理事、执行监事或者监事会成员", [.electRecallOfficers]),
      ("决定重大财产处置、对外投资、对外担保和生产经营活动中的其他重大事项", [.decideDisposalInvestGuarantee]),
      ("批准年度业务报告、盈余分配方案、亏损处理方案", [.approveReportSurplusLoss]),
      ("对合并、分立、解散、清算，以及设立、加入联合社等作出决议", [.decideMergerDivisionDissolutionFederation]),
      ("决定聘用经营管理人员和专业技术人员的数量、资格和任期", [.decideHiredStaffTerms]),
      ("听取理事长或者理事会关于成员变动情况的报告，对成员的入社、除名等作出决议", [.reviewMembershipAndExpulsion]),
      ("公积金的提取及使用", [.decideReserveExtractionAndUse]),
      ("章程规定的其他职权", [.otherCharterPowers])] }

theorem art29_assembly_powers_complete (p : CoopAssemblyPower) :
    coopAssemblyPowers.expected.contains p = true := by
  cases p <;> decide

/-! ### 第 32 条：成员代表大会设立门槛与 10% / 51 人下限算术区间分析 -/

/-- 第 32 条：成员代表大会设立资格（严格超过 150 人，即 `150 < totalMembers`）与两类代表人数口径输出：
- `eligible`：是否达到超过 150 人的法定设立门槛（`150 < totalMembers`）；
- `statutoryMinFloor`：第 32 条第 2 款明文无例外法定最低人数底线（恒为 `51`，不因成员总数超过 510 人而抬高；例如 600 人选 59 名代表未低于 51 人法定底线，是否具备偏离“一般为 10%”之正当理由须结合章程与实务另核）；
- `generalTenPercentFloorEstimate`：按第 32 条第 2 款“一般为成员总人数的百分之十”向下取整计算口径（`totalMembers / 10`）得到的一般比例参考人数；
- `strictMaxGuidelineEstimate`：将“一般 10%（向下取整）”与“最低 51 人”取大值（`max (totalMembers / 10) 51`）的严格并列参考口径（仅作与文字 51 人底线并列对照的测算口径，不替代无例外的法定最低人数 `51`）；
- `floorOverridesTenPercent`：在已达设立门槛时，法定 51 人底线是否严格高于 10% 向下取整一般比例。 -/
@[legal_model] structure DelegateAssemblySpec where
  eligible : Bool
  statutoryMinFloor : Nat
  generalTenPercentFloorEstimate : Nat
  strictMaxGuidelineEstimate : Nat
  floorOverridesTenPercent : Bool
  deriving DecidableEq, Repr

@[legal_model] def delegateAssemblySpec : LegalModel (Nat → DelegateAssemblySpec) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 32 "1"
       "农民专业合作社成员超过一百五十人的，可以按照章程规定设立成员代表大会。成员代表大会按照章程规定可以行使成员大会的部分或者全部职权。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 32 "2"
          "依法设立成员代表大会的，成员代表人数一般为成员总人数的百分之十，最低人数为五十一人。",
        .relatedProvision, "第32条第2款同时给出“一般为百分之十”的原则比例与“最低人数为五十一人”的无例外底线。"⟩]
     conclusion := "成员总数超过150人（不含150人）方可依章程设立成员代表大会；第32条第2款无例外法定最低人数恒为51人，按总人数10%向下取整所得参考人数与取大值口径分别输出；在151至509人区间内，法定51人底线恒严格高于10%向下取整一般比例，至510人及以上10%一般比例才不低于51人。"
     scopeNote := "明确区分无例外法定最低人数（statutoryMinFloor = 51）与10%向下取整一般参考人数（totalMembers / 10）及取大值严格参考口径（max (totalMembers / 10) 51），不把“一般为10%”直接抬升为强制底线；第32条第1款允许成员代表大会依章程行使成员大会“全部职权”（对比《农村集体经济组织法》第28条保留五项核心职权），且未规定代表大会的独立表决门槛及附加表决权处理规则，属待复核解释空白。"
     assumptions := ["“一般为成员总人数的百分之十”在算术测算字段中采用整数向下取整口径（totalMembers / 10）；取大值口径 max (totalMembers / 10) 51 仅作与文字51人底线并列的严格解释参考，二者分歧留交法学复核。"]
     externalFacts := ["合作社在册成员总人数。"] },
   fun totalMembers =>
     let elig := decide (150 < totalMembers)
     let tenPct := totalMembers / 10
     { eligible := elig
       statutoryMinFloor := 51
       generalTenPercentFloorEstimate := tenPct
       strictMaxGuidelineEstimate := max tenPct 51
       floorOverridesTenPercent := elig && decide (tenPct < 51) }⟩

/-- 第 32 条第 2 款代表人数合规判定的两种并列候选口径输出（输入为 `(totalMembers, delegateCount)`）：
- `literalStatutoryFloorMet`：文字底线读法（超过 150 人且代表数不低于法定无例外最低 51 人，是否具备偏离一般 10% 比例的正当理由另行核查）；
- `strictMaxGuidelineMet`：严格比例底线并列口径（超过 150 人且代表数不低于 `max (totalMembers / 10) 51`）。 -/
@[legal_model] structure Art32DelegateCountReadings where
  literalStatutoryFloorMet : Bool
  strictMaxGuidelineMet : Bool
  deriving DecidableEq, Repr

@[legal_model] def art32DelegateCountAssessment :
    LegalModel (Nat × Nat → Art32DelegateCountReadings) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 32 "2"
       "依法设立成员代表大会的，成员代表人数一般为成员总人数的百分之十，最低人数为五十一人。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨delegateAssemblySpec.reading.source, .relatedProvision,
         "第32条第1款规定成员超过150人方可按章程设立成员代表大会。"⟩]
     conclusion := "将第32条第2款“最低人数为五十一人”的文字硬性底线与“按10%向下取整与51人取大值”的严格参照口径并列输出，二者在成员数 ≥ 520 且代表数介于 51 与 floor(n/10)-1 之间（如 600 人选 59 人、609 人选 59 人）时严格分歧。"
     scopeNote := "仅在未另行查明偏离一般10%比例的正当章程/实务理由前并列呈现两种口径，不直接按一般10%比例替代法定51人底线否定代表配置。"
     externalFacts := ["合作社在册成员总人数、拟配置或实选成员代表人数，以及章程是否存在偏离一般10%比例的正当安排。"] },
   fun input =>
     let spec := delegateAssemblySpec.expected input.1
     { literalStatutoryFloorMet := spec.eligible && decide (spec.statutoryMinFloor ≤ input.2)
       strictMaxGuidelineMet := spec.eligible && decide (spec.strictMaxGuidelineEstimate ≤ input.2) }⟩

@[legal_model] def art32LiteralFloorCandidate :
    Interpretation.Candidate (Nat × Nat) where
  id := "coop.art32.delegates.literal-floor-51"
  provisionId := "cn_03_021:2018-07-01:32.2"
  methods := [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国农民专业合作社法》第32条第2款（文字底线 51 人读法）"
    effectiveDate := some 20180701
    scopeNote := "仅以条文明文“最低人数为五十一人”作为无例外硬性下限；“一般为百分之十”属原则性指导比例，偏离时是否具正当理由须另核。" }
  status := .unverified
  applies := fun input => 150 < input.1
  holds := fun input => (art32DelegateCountAssessment.expected input).literalStatutoryFloorMet = true

@[legal_model] def art32StrictMaxGuidelineCandidate :
    Interpretation.Candidate (Nat × Nat) where
  id := "coop.art32.delegates.strict-max-ten-percent-or-51"
  provisionId := "cn_03_021:2018-07-01:32.2"
  methods := [.systematic]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "《中华人民共和国农民专业合作社法》第32条第2款（无正当偏离理由时按 10% 向下取整与 51 人取大值之严格参考口径）"
    effectiveDate := some 20180701
    scopeNote := "在无充分理由偏离“一般为百分之十”假设下，以 max (n / 10) 51 作为严格下限参考，与文字 51 人底线并列留交法学复核。" }
  status := .unverified
  applies := fun input => 150 < input.1
  holds := fun input => (art32DelegateCountAssessment.expected input).strictMaxGuidelineMet = true

@[legal_model] structure Art32DelegateCountCandidateSet where
  candidates : List (Interpretation.Candidate (Nat × Nat))

@[legal_model] def art32DelegateCountCandidates :
    LegalModel Art32DelegateCountCandidateSet :=
  ⟨{ source := art32DelegateCountAssessment.reading.source
     supporting := art32DelegateCountAssessment.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "并列第32条第2款文字51人底线读法与10%向下取整取大值严格参考口径（均保持 unverified），二者在 (600, 59)、(609, 59) 等情形分歧。"
     scopeNote := "两项候选解释均保持 unverified，交由法学复核评估一般比例的规范约束力。"
     externalFacts := ["成员总人数、代表人数及是否存在偏离一般10%比例的正当理由。"] },
   ⟨[art32LiteralFloorCandidate, art32StrictMaxGuidelineCandidate]⟩⟩

/-- 第 32 条临界边界：150 人不可设，151 人可设。 -/
theorem art32_eligibility_boundary :
    (delegateAssemblySpec.expected 150).eligible = false ∧
    (delegateAssemblySpec.expected 151).eligible = true := by
  decide

/-- **精确算术区间与全称输出定理（第 32 条第 1–2 款）**：
对任意成员总数 `n`（涵盖全部可设立人数 `150 < n`）：
1. `eligible = decide (150 < n)`；
2. 法定无例外最低人数 `statutoryMinFloor` 恒等于 `51`；
3. 按 10% 向下取整一般比例估计 `generalTenPercentFloorEstimate` 恒等于 `n / 10`；
4. 取大值严格参考口径 `strictMaxGuidelineEstimate` 恒等于 `max (n / 10) 51`；
5. 当且仅当 `151 ≤ n ≤ 509` 时，`floorOverridesTenPercent = true`（法定 51 人底线严格高于 10% 向下取整一般比例）。 -/
theorem art32_floor_overrides_ten_percent_band (n : Nat) :
    (delegateAssemblySpec.expected n).eligible = decide (150 < n) ∧
    (delegateAssemblySpec.expected n).statutoryMinFloor = 51 ∧
    (delegateAssemblySpec.expected n).generalTenPercentFloorEstimate = n / 10 ∧
    (delegateAssemblySpec.expected n).strictMaxGuidelineEstimate = max (n / 10) 51 ∧
    ((delegateAssemblySpec.expected n).floorOverridesTenPercent = true ↔
      151 ≤ n ∧ n ≤ 509) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold delegateAssemblySpec
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem art32_151_member_exceeds_one_third :
    let spec := delegateAssemblySpec.expected 151
    spec.eligible = true ∧
    spec.statutoryMinFloor = 51 ∧
    spec.generalTenPercentFloorEstimate = 15 ∧
    spec.strictMaxGuidelineEstimate = 51 ∧
    3 * spec.statutoryMinFloor > 151 := by
  decide

/-- 第 32 条第 2 款 600 人与 609 人复验及双口径分歧定理：
- `n = 600` 与 `n = 609` 均可设立代表大会，无例外法定最低人数均为 `51`，10% 向下取整参考人数均为 `60`，
  取大值严格参考口径均为 `60`，且 `floorOverridesTenPercent = false`；
- 600 人选 59 名代表（及 609 人选 59 名代表）均满足法定 51 人底线（`literalStatutoryFloorMet = true`），
  但不满足 `max (n / 10) 51` 严格参考口径（`strictMaxGuidelineMet = false`），两项 `unverified` 候选读法构成非空真 `Interpretation.DisagreeOn`。 -/
theorem art32_600_and_609_floor_vs_guideline_verification :
    let s600 := delegateAssemblySpec.expected 600
    let s609 := delegateAssemblySpec.expected 609
    s600.eligible = true ∧ s600.statutoryMinFloor = 51 ∧
    s600.generalTenPercentFloorEstimate = 60 ∧ s600.strictMaxGuidelineEstimate = 60 ∧
    s600.floorOverridesTenPercent = false ∧
    s609.eligible = true ∧ s609.statutoryMinFloor = 51 ∧
    s609.generalTenPercentFloorEstimate = 60 ∧ s609.strictMaxGuidelineEstimate = 60 ∧
    s609.floorOverridesTenPercent = false ∧
    art32DelegateCountAssessment.expected (600, 59) = ⟨true, false⟩ ∧
    art32DelegateCountAssessment.expected (609, 59) = ⟨true, false⟩ ∧
    art32LiteralFloorCandidate.isCurrent = false ∧
    art32StrictMaxGuidelineCandidate.isCurrent = false ∧
    Interpretation.DisagreeOn (fun input : Nat × Nat => 150 < input.1)
      art32LiteralFloorCandidate.holds
      art32StrictMaxGuidelineCandidate.holds := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨(600, 59), by omega, Or.inl ⟨rfl, ?_⟩⟩
  simp [art32StrictMaxGuidelineCandidate, art32DelegateCountAssessment, delegateAssemblySpec]

/-- 第 32 条第 2 款双末端判定全称充要定理：对任意成员总数 `n` 与代表人数 `k`，
分别锁定文字底线支与严格参考支两项末端输出：
- `literalStatutoryFloorMet = true ↔ 150 < n ∧ 51 ≤ k`（法定无例外 51 人底线，保留章程允许及偏离一般 10% 正当理由另核边界）；
- `strictMaxGuidelineMet = true ↔ 150 < n ∧ max 51 (n / 10) ≤ k`（向下取整 10% 与 51 人取大值严格参考口径，保留已声明取整与未核验候选边界）。 -/
theorem art32_delegate_count_assessment_iff (n k : Nat) :
    ((art32DelegateCountAssessment.expected (n, k)).literalStatutoryFloorMet = true ↔
      150 < n ∧ 51 ≤ k) ∧
    ((art32DelegateCountAssessment.expected (n, k)).strictMaxGuidelineMet = true ↔
      150 < n ∧ max 51 (n / 10) ≤ k) := by
  unfold art32DelegateCountAssessment delegateAssemblySpec
  dsimp only
  constructor
  · simp [Bool.and_eq_true, decide_eq_true_eq]
  · rw [Nat.max_comm 51 (n / 10)]
    simp [Bool.and_eq_true, decide_eq_true_eq]

/-- 第 32 条第 2 款末端判定正常对照见证（显式排除恒定 `(true, false)` 等错接）：
520 人选 52 名双真、520 人选 50 名双否、150 人选 51 名因未超过 150 人双否，600/609 人选 59 名分歧而选 60 名双真。 -/
theorem art32_delegate_count_assessment_witnesses :
    art32DelegateCountAssessment.expected (520, 52) = ⟨true, true⟩ ∧
    art32DelegateCountAssessment.expected (520, 50) = ⟨false, false⟩ ∧
    art32DelegateCountAssessment.expected (150, 51) = ⟨false, false⟩ ∧
    art32DelegateCountAssessment.expected (600, 59) = ⟨true, false⟩ ∧
    art32DelegateCountAssessment.expected (600, 60) = ⟨true, true⟩ ∧
    art32DelegateCountAssessment.expected (609, 59) = ⟨true, false⟩ ∧
    art32DelegateCountAssessment.expected (609, 60) = ⟨true, true⟩ := by
  decide

/-! ### 第 33–35、37–38 条：组织机构、会议记录签名、兼职规则与竞业/公务禁任矩阵 -/

/-- 第 33、35、37、38 条共同涉及的合作社五类核心职务。 -/
@[legal_model, legal_non_action] inductive CoopOfficeRole where
  | chair
  | director
  | supervisor
  | manager
  | financeAccountingStaff
  deriving DecidableEq, Repr

@[legal_model] def coopOfficeRoles : LegalModel (List CoopOfficeRole) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 38 "1"
       "执行与农民专业合作社业务有关公务的人员，不得担任农民专业合作社的理事长、理事、监事、经理或者财务会计人员。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 33 "2"
          "农民专业合作社可以设执行监事或者监事会。理事长、理事、经理和财务会计人员不得兼任监事。",
        .relatedProvision, "第33条第2款列明理事长、理事、经理和财务会计人员不得兼任监事。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 35 "1"
          "农民专业合作社的理事长或者理事会可以按照成员大会的决定聘任经理和财务会计人员，理事长或者理事可以兼任经理。经理按照章程规定或者理事会的决定，可以聘任其他人员。",
        .relatedProvision, "第35条第1款允许理事长或理事兼任经理。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 37 "1"
          "农民专业合作社的理事长、理事、经理不得兼任业务性质相同的其他农民专业合作社的理事长、理事、监事、经理。",
        .relatedProvision, "第37条规定同业竞业兼职禁止。"⟩]
     conclusion := "第33、35、37、38条共同围绕理事长、理事、监事、经理、财务会计人员五类职务设定内部兼任许可/禁止与外部公务、同业禁任规则。"
     scopeNote := "仅登记五类核心职务，其他一般聘用人员见第35条第1款末句。" },
   [.chair, .director, .supervisor, .manager, .financeAccountingStaff]⟩

@[legal_model] def coopOfficeRolesMapping : LegalModel.EnumerationMapping coopOfficeRoles :=
  { entries := [
      ("理事长", [.chair]),
      ("理事", [.director]),
      ("监事", [.supervisor]),
      ("经理", [.manager]),
      ("财务会计人员", [.financeAccountingStaff])] }

/-- 第 33 条第 1–4 款：法定代表人、民主选举、一人一票表决与内部不得兼任监事核验。 -/
@[legal_model] structure OrgGovernanceFacts where
  hasOneChairAsLegalRep : FactStatus
  officersElectedFromMembers : FactStatus
  boardAndSupervisorOnePersonOneVote : FactStatus
  officeHolderRole : CoopOfficeRole
  alsoServesAsSupervisor : Bool

@[legal_model] def orgGovernanceCompliant : LegalModel (OrgGovernanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 33 "1"
       "农民专业合作社设理事长一名，可以设理事会。理事长为本社的法定代表人。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 33 "2"
          "农民专业合作社可以设执行监事或者监事会。理事长、理事、经理和财务会计人员不得兼任监事。",
        .relatedProvision, "第33条第2款禁止理事长、理事、经理和财务会计人员兼任监事。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 33 "3"
          "理事长、理事、执行监事或者监事会成员，由成员大会从本社成员中选举产生，依照本法和章程的规定行使职权，对成员大会负责。",
        .relatedProvision, "第33条第3款要求从本社成员中选举产生。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 33 "4"
          "理事会会议、监事会会议的表决，实行一人一票。",
        .relatedProvision, "第33条第4款规定理事会、监事会表决实行一人一票。"⟩]
     conclusion := "须设一名理事长为法定代表人、选举产生理事与监事自本社成员、理事会监事会实行一人一票，且理事长、理事、经理、财务会计人员绝对不得兼任监事。"
     scopeNote := "理事会、执行监事或监事会均为可选设置（“可以设”），但一经设置即须遵守上述全部要求。"
     externalFacts := ["理事长及法定代表人设置、是否从本社成员中选举、是否实行一人一票、具体职务是否违规兼任监事。"] },
   fun f =>
     let noForbiddenOverlap := match f.officeHolderRole with
       | .supervisor => .established
       | _ => FactStatus.ofBool (!f.alsoServesAsSupervisor)
     FactStatus.all [f.hasOneChairAsLegalRep, f.officersElectedFromMembers,
       f.boardAndSupervisorOnePersonOneVote, noForbiddenOverlap]⟩

/-- 第 35 条第 1–2 款：理事长/理事可兼任经理（但结合第 33 条第 2 款仍不得兼任监事）。 -/
@[legal_model] def dualHatManagerPermitted : LegalModel (CoopOfficeRole → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 35 "1"
       "农民专业合作社的理事长或者理事会可以按照成员大会的决定聘任经理和财务会计人员，理事长或者理事可以兼任经理。经理按照章程规定或者理事会的决定，可以聘任其他人员。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 35 "2"
          "经理按照章程规定和理事长或者理事会授权，负责具体生产经营活动。",
        .relatedProvision, "第35条第2款规定经理按章程与授权负责生产经营。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 33 "2"
          "农民专业合作社可以设执行监事或者监事会。理事长、理事、经理和财务会计人员不得兼任监事。",
        .relatedProvision, "监事不可兼任经理。"⟩]
     conclusion := "理事长和理事可依法兼任经理；监事不得兼任经理（反之经理亦不得兼任监事）。"
     scopeNote := "聘任经理仍须按照成员大会关于数量、资格和任期的决定（第29条第6项）。" },
   fun r => match r with
     | .chair | .director | .manager => true
     | .supervisor | .financeAccountingStaff => false⟩

theorem art33_supervisor_incompatibility_barred (r : CoopOfficeRole) (hNotSup : r ≠ .supervisor) :
    orgGovernanceCompliant.expected ⟨.established, .established, .established, r, true⟩ = .negated := by
  cases r with
  | supervisor => exact absurd rfl hNotSup
  | chair | director | manager | financeAccountingStaff => rfl

theorem art33_art35_chair_may_be_manager_not_supervisor :
    dualHatManagerPermitted.expected .chair = true ∧
    dualHatManagerPermitted.expected .director = true ∧
    dualHatManagerPermitted.expected .supervisor = false ∧
    orgGovernanceCompliant.expected ⟨.established, .established, .established, .chair, true⟩ = .negated ∧
    orgGovernanceCompliant.expected ⟨.established, .established, .established, .manager, true⟩ = .negated := by
  decide

theorem art35_dualHatManagerPermitted_iff (r : CoopOfficeRole) :
    dualHatManagerPermitted.expected r = true ↔
      r = .chair ∨ r = .director ∨ r = .manager := by
  cases r <;> decide

/-- 第 34 条：会议记录作成与出席人员签名双重要件。 -/
@[legal_model] def coopMinutesValid : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 34 "1"
       "农民专业合作社的成员大会、成员代表大会、理事会、监事会，应当将所议事项的决定作成会议记录，出席会议的成员、成员代表、理事、监事应当在会议记录上签名。"
     methods := [.literal]
     conclusion := "四类会议须将所议事项决定作成会议记录，且出席会议的成员、成员代表、理事、监事须在会议记录上签名。"
     scopeNote := "仅核会议记录作成与出席者签名形式要件，不直接判定缺漏个别签名是否导致决议无效。"
     externalFacts := ["是否将所议事项决定作成会议记录、出席人员是否在会议记录上签名。"] },
   fun minutesCreated attendeesSigned => minutesCreated.and attendeesSigned⟩

theorem art34_minutes_iff (c s : FactStatus) :
    coopMinutesValid.expected c s = .established ↔ c = .established ∧ s = .established :=
  FactStatus.and_eq_established_iff c s

/-- 第 37 条：同业竞业兼职禁止（字面矩阵）。
前项主体为本合作社的理事长、理事、经理；后项禁止兼任职位为业务性质相同的其他合作社的理事长、理事、监事、经理。 -/
@[legal_model] def competingCoopDualOfficeBarred :
    LegalModel (CoopOfficeRole → CoopOfficeRole → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 37 "1"
       "农民专业合作社的理事长、理事、经理不得兼任业务性质相同的其他农民专业合作社的理事长、理事、监事、经理。"
     methods := [.literal]
     conclusion := "仅当两社业务性质相同、在本社任理事长/理事/经理，且拟在另一社兼任理事长/理事/监事/经理时，直接触发第37条禁令；本社现任监事或财务会计人员不在前项字面受限主体范围内。"
     scopeNote := "忠实保留前项（理事长、理事、经理）与后项（理事长、理事、监事、经理）的不对称范围，提示本社监事同业兼任的立法空白（待法学复核）。"
     externalFacts := ["两合作社业务性质是否相同、当事人分别在两社担任的职务。"] },
   fun homeRole otherRole sameBusinessNature =>
     let homeCovered := match homeRole with
       | .chair | .director | .manager => true
       | .supervisor | .financeAccountingStaff => false
     let otherCovered := match otherRole with
       | .chair | .director | .supervisor | .manager => true
       | .financeAccountingStaff => false
     (FactStatus.ofBool (homeCovered && otherCovered)).and sameBusinessNature⟩

/-- **反隐藏冲突发现（第 37 条同业竞业不对称空白，待法学复核）**：
同业合作社的理事长不可兼任另一同业社的监事（`.established`），但本社现任监事兼任另一同业社的理事长或经理在字面上却不触发第 37 条禁令（`.negated`），
形成“单向禁止、反向遗漏”的监督利益冲突空白。 -/
theorem art37_incumbent_supervisor_compete_asymmetry :
    competingCoopDualOfficeBarred.expected .chair .supervisor .established = .established ∧
    competingCoopDualOfficeBarred.expected .supervisor .chair .established = .negated ∧
    competingCoopDualOfficeBarred.expected .supervisor .manager .established = .negated := by
  decide

theorem art37_competingCoopDualOfficeBarred_tri_state_iff (home other : CoopOfficeRole)
    (same : FactStatus) :
    (competingCoopDualOfficeBarred.expected home other same = .established ↔
      (home = .chair ∨ home = .director ∨ home = .manager) ∧
      (other = .chair ∨ other = .director ∨ other = .supervisor ∨ other = .manager) ∧
      same = .established) ∧
    (competingCoopDualOfficeBarred.expected home other same = .negated ↔
      (home = .supervisor ∨ home = .financeAccountingStaff) ∨
      other = .financeAccountingStaff ∨
      same = .negated) := by
  cases home <;> cases other <;> cases same <;> decide

/-- 第 38 条：执行与农民专业合作社业务有关公务的人员不得担任五类职务中任何一项。 -/
@[legal_model] def publicOfficialDisqualified :
    LegalModel (FactStatus → CoopOfficeRole → FactStatus) :=
  ⟨{ source := coopOfficeRoles.reading.source
     methods := [.literal]
     conclusion := "只要当事人属于执行与农民专业合作社业务有关公务的人员，即绝对禁止担任理事长、理事、监事、经理或财务会计人员中的任何一职。"
     scopeNote := "涵盖第38条列明的全部五类核心职务。"
     externalFacts := ["是否属于执行与农民专业合作社业务有关公务的人员、拟任职务类别。"] },
   fun performsRelatedOfficialDuty role =>
     performsRelatedOfficialDuty.and (FactStatus.ofBool (coopOfficeRoles.expected.contains role))⟩

theorem art38_disqualifies_all_five_roles (r : CoopOfficeRole) :
    publicOfficialDisqualified.expected .established r = .established ∧
    publicOfficialDisqualified.expected .negated r = .negated := by
  cases r <;> decide

/-! ### 匿名纯内核回归例 -/

example :
    (delegateAssemblySpec.expected 509).floorOverridesTenPercent = true ∧
    (delegateAssemblySpec.expected 510).floorOverridesTenPercent = false ∧
    (delegateAssemblySpec.expected 510).statutoryMinFloor = 51 ∧
    (delegateAssemblySpec.expected 510).generalTenPercentFloorEstimate = 51 ∧
    (delegateAssemblySpec.expected 600).statutoryMinFloor = 51 ∧
    (delegateAssemblySpec.expected 600).generalTenPercentFloorEstimate = 60 ∧
    (delegateAssemblySpec.expected 609).statutoryMinFloor = 51 ∧
    (delegateAssemblySpec.expected 609).generalTenPercentFloorEstimate = 60 ∧
    coopMinutesValid.expected .established .negated = .negated := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art19_memberQualification_tristate_iff (f : MemberQualificationFacts) :
    (memberQualificationLiteral.expected f = .established ↔
      (match f.category with
       | .citizen => f.hasFullCivilCapacity = .established ∨ f.hasLimitedCivilCapacity = .established
       | _ => f.engagesDirectlyRelatedBusiness = .established ∧
              f.hasPublicAffairsManagementFunction = .negated) ∧
      f.canUseCoopServices = .established ∧
      f.acceptsAndObeysCharter = .established ∧
      f.completedCharterFormalities = .established) ∧
    (memberQualificationLiteral.expected f = .negated ↔
      (match f.category with
       | .citizen => f.hasFullCivilCapacity = .negated ∧ f.hasLimitedCivilCapacity = .negated
       | _ => f.engagesDirectlyRelatedBusiness = .negated ∨
              f.hasPublicAffairsManagementFunction = .established) ∨
      f.canUseCoopServices = .negated ∨
      f.acceptsAndObeysCharter = .negated ∨
      f.completedCharterFormalities = .negated) := by
  cases hc : f.category <;>
    simp [memberQualificationLiteral, hc, FactStatus.all, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
      FactStatus.or_eq_negated_iff, FactStatus.not_eq_established_iff,
      FactStatus.not_eq_negated_iff]

theorem art33_orgGovernance_tristate_iff (f : OrgGovernanceFacts) :
    (orgGovernanceCompliant.expected f = .established ↔
      f.hasOneChairAsLegalRep = .established ∧
      f.officersElectedFromMembers = .established ∧
      f.boardAndSupervisorOnePersonOneVote = .established ∧
      (f.officeHolderRole = .supervisor ∨ f.alsoServesAsSupervisor = false)) ∧
    (orgGovernanceCompliant.expected f = .negated ↔
      f.hasOneChairAsLegalRep = .negated ∨
      f.officersElectedFromMembers = .negated ∨
      f.boardAndSupervisorOnePersonOneVote = .negated ∨
      (f.officeHolderRole ≠ .supervisor ∧ f.alsoServesAsSupervisor = true)) := by
  cases hr : f.officeHolderRole <;> cases hs : f.alsoServesAsSupervisor <;>
    simp [orgGovernanceCompliant, hr, hs, FactStatus.all, FactStatus.ofBool,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art34_minutes_negated_iff (c s : FactStatus) :
    coopMinutesValid.expected c s = .negated ↔
      c = .negated ∨ s = .negated :=
  FactStatus.and_eq_negated_iff c s

theorem art38_publicOfficialDisqualified_eq (d : FactStatus) (r : CoopOfficeRole) :
    publicOfficialDisqualified.expected d r = d := by
  cases r <;> cases d <;> rfl

end CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeMembersAndGovernance
