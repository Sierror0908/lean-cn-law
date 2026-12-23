import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 《中华人民共和国军人地位和权益保障法》总则与军人地位全章建模（第 1、3–20 条）

- 正式法名：《中华人民共和国军人地位和权益保障法》（`cn_04_075`）
- 版本与施行日：2021 年 6 月 10 日第十三届全国人民代表大会常务委员会第二十九次会议通过，
  中华人民共和国主席令第八十六号公布，自 2021 年 8 月 1 日起施行（edition: `"2021-08-01"`）
- 本模块覆盖条款：第 1、3、4、5、6、7、8、9、10、11、12、13、14、15、16、17、18、19、20 条（共 19 条；
  第 2 条已由既有模块 `CnLaw.Semantics.Administrative.ServicememberStatus.ServicememberStatus` 建模，本模块不重复登记）

## 阅读导航
1. **总则与治理体系（第 1、3–11 条）**：立法宗旨与宪法依据、军人神圣职责、全社会尊崇与组织/公民责任分层、
   工作根本目的与三项原则、中央/县级以上政府/团级以上军队单位/三级军地协调机构/基层组织四层分工、
   财政预算事权匹配、评比考核层级边界（县级以上）、社会捐赠与志愿服务税收优惠双门槛、8 月 1 日建军节精确公历判定及突出贡献表彰。
2. **军人地位、职责、政治民主权利与履职保护（第 12–20 条）**：政治忠诚与听党指挥、紧急救助严重威胁触发、
   实战戒备与能力素质、现代化建设与依法参加突发事件应急救援、宪法政治权利、官兵一致与四项军队民主权利、
   公民法定义务与军纪双重遵守、依法履职法律保护与因执行任务致损国家赔偿/补偿及社会协助、特定权益与特定义务法定原则。

## 共用计算口径与模型边界
- 外部事实一律采用 `CnLaw.Organization.FactStatus` 三值强克林逻辑（`.established` / `.negated` / `.undetermined`），
  缺证保持 `.undetermined`，绝不静默塌缩为否定。
- 日期判定（第 10 条建军节）采用 `CnLaw.TimePeriod.Ymd` 与 `Ymd.valid`，无效公历日期一律返回 `.undetermined`。
- 所有公开规则均提供全称成立（`= .established ↔ ...`）与全称否定（`= .negated ↔ ...`）双向刻画，锁定全部输入参数与输出字段。
- 本模块所有术语（如“现役军人”“基层组织”“严重威胁”“突出贡献”等）均严格限定于本法作用域；具体考核指标、税收优惠标准与国家赔偿细则由配套法规另行规定。
-/

namespace CnLaw.Semantics.Administrative.ServicememberStatusFull.GeneralAndStatusDuties

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值强克林逻辑合取成立充要辅助引理"]
private theorem fs_and_est (a b : FactStatus) :
    FactStatus.and a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑合取否定充要辅助引理"]
private theorem fs_and_neg (a b : FactStatus) :
    FactStatus.and a b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑析取成立充要辅助引理"]
private theorem fs_or_est (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑析取否定充要辅助引理"]
private theorem fs_or_neg (a b : FactStatus) :
    FactStatus.or a b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "布尔转三值逻辑成立充要辅助引理"]
private theorem fs_ofBool_est (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "布尔转三值逻辑否定充要辅助引理"]
private theorem fs_ofBool_neg (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide

/-! ## 第 1 条：立法目的与宪法依据 -/

/-- 第 1 条明列的四项立法目的。 -/
@[legal_model, legal_non_action] inductive LegislativePurpose where
  | protectStatusAndRights
  | motivateMissionFulfillment
  | makeRespectedProfession
  | promoteDefenseModernization
  deriving DecidableEq, Repr

/-- 第 1 条明列立法目的全集。 -/
@[legal_model] def art1PurposesScope : LegalModel (List LegislativePurpose) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 1, "1"⟩, "为了保障军人地位和合法权益，激励军人履行职责使命，让军人成为全社会尊崇的职业，促进国防和军队现代化建设，根据宪法，制定本法。"⟩
    "第 1 条明列保障军人地位和合法权益、激励履行职责使命、让军人成为全社会尊崇的职业、促进国防和军队现代化建设四项立法目的，并以宪法为立法依据。"
    "仅刻画本法第 1 条立法宗旨与宪法依据，不替代具体权利义务条款。"
    [.protectStatusAndRights, .motivateMissionFulfillment, .makeRespectedProfession,
     .promoteDefenseModernization]

/-- 第 1 条立法目的明列词项映射。 -/
@[legal_model] def art1PurposesMapping : LegalModel.EnumerationMapping art1PurposesScope :=
  art1PurposesScope.mapAtoms
    [("保障军人地位和合法权益", .protectStatusAndRights),
     ("激励军人履行职责使命", .motivateMissionFulfillment),
     ("让军人成为全社会尊崇的职业", .makeRespectedProfession),
     ("促进国防和军队现代化建设", .promoteDefenseModernization)]

/-- 判定具体实施举措是否符合第 1 条规定的宪法依据与特定立法目的。 -/
@[legal_model] def art1PurposeAlignment
    (purpose : LegislativePurpose)
    (conformsToConstitution servesPurpose : FactStatus) : FactStatus :=
  match purpose with
  | .protectStatusAndRights | .motivateMissionFulfillment
  | .makeRespectedProfession | .promoteDefenseModernization =>
    FactStatus.and conformsToConstitution servesPurpose

/-- 第 1 条立法宗旨一致性模型绑定。 -/
@[legal_model] def art1PurposeAlignmentModel :
    LegalModel (LegislativePurpose → FactStatus → FactStatus → FactStatus) :=
  art1PurposesScope.withExpected art1PurposeAlignment
    "举措须同时符合宪法依据并服务于第 1 条所列立法目的，任一否定则不符，缺证保持未定。"
    "仅用于合宪性与立法宗旨校验，不直接创设具体给付请求权。"

/-- 第 1 条全称三态刻画：宗旨一致性成立当且仅当宪法依据与目的服务均成立，否定当且仅当任一否定。 -/
theorem art1_purpose_alignment_iff
    (p : LegislativePurpose) (c s : FactStatus) :
    (art1PurposeAlignment p c s = .established ↔ c = .established ∧ s = .established) ∧
    (art1PurposeAlignment p c s = .negated ↔ c = .negated ∨ s = .negated) := by
  cases p <;> simp [art1PurposeAlignment, fs_and_est, fs_and_neg]

/-! ## 第 3 条：军人神圣职责与崇高使命 -/

/-- 第 3 条明列的军人捍卫与保卫的四类核心利益。 -/
@[legal_model, legal_non_action] inductive ProtectedInterest where
  | stateSovereignty
  | stateSecurity
  | developmentInterests
  | peoplePeacefulLabor
  deriving DecidableEq, Repr

/-- 第 3 条核心保护利益全集。 -/
@[legal_model] def art3InterestsScope : LegalModel (List ProtectedInterest) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 3, "1"⟩, "军人肩负捍卫国家主权、安全、发展利益和保卫人民的和平劳动的神圣职责和崇高使命。"⟩
    "第 3 条明列军人肩负捍卫国家主权、安全、发展利益和保卫人民的和平劳动四项神圣职责与崇高使命。"
    "仅针对本法现役军人；具体作战与执勤指令依军事法规另行下达。"
    [.stateSovereignty, .stateSecurity, .developmentInterests, .peoplePeacefulLabor]

/-- 第 3 条保护利益明列词项映射。 -/
@[legal_model] def art3InterestsMapping : LegalModel.EnumerationMapping art3InterestsScope :=
  art3InterestsScope.mapAtoms
    [("国家主权", .stateSovereignty),
     ("安全", .stateSecurity),
     ("发展利益", .developmentInterests),
     ("人民的和平劳动", .peoplePeacefulLabor)]

/-- 判定现役军人是否对第 3 条所列核心利益肩负神圣职责与崇高使命。 -/
@[legal_model] def art3SacredDutyApplies
    (isActiveServicemember : FactStatus)
    (interest : ProtectedInterest) : FactStatus :=
  match interest with
  | .stateSovereignty | .stateSecurity | .developmentInterests | .peoplePeacefulLabor =>
    isActiveServicemember

/-- 第 3 条职责适用模型绑定。 -/
@[legal_model] def art3SacredDutyModel :
    LegalModel (FactStatus → ProtectedInterest → FactStatus) :=
  art3InterestsScope.withExpected art3SacredDutyApplies
    "凡属本法现役军人，均对国家主权、安全、发展利益与人民和平劳动肩负神圣职责；非现役返回否定，身份未定保持未定。"
    "仅刻画第 3 条总体使命归属，不替代第 12–15 条专项义务。"

/-- 第 3 条全称三态刻画：对四类法定核心利益，职责成立当且仅当现役军人身份成立，否定当且仅当身份否定。 -/
theorem art3_sacred_duty_iff (active : FactStatus) (i : ProtectedInterest) :
    (art3SacredDutyApplies active i = .established ↔ active = .established) ∧
    (art3SacredDutyApplies active i = .negated ↔ active = .negated) := by
  cases i <;> simp [art3SacredDutyApplies]

/-! ## 第 4 条：全社会尊崇与组织/公民保障责任分层 -/

/-- 第 4 条第 2 款区分的保障与维护责任主体类别。 -/
@[legal_model, legal_non_action] inductive Art4DutyActor where
  | stateOrgan
  | armedForces
  | politicalParty
  | massOrganization
  | enterpriseOrInstitution
  | socialOrganization
  | otherOrganization
  | citizen
  deriving DecidableEq, Repr

/-- 第 4 条第 2 款明列责任主体全集。 -/
@[legal_model] def art4ActorsScope : LegalModel (List Art4DutyActor) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 4, "2"⟩, "一切国家机关和武装力量、各政党和群团组织、企业事业单位、社会组织和其他组织都有依法保障军人地位和权益的责任，全体公民都应当依法维护军人合法权益。"⟩
    "第 4 条第 2 款将义务主体分为七类组织主体（负依法保障军人地位和权益的责任）与全体公民（负依法维护军人合法权益的义务）。"
    "严格保留组织主体的“保障地位和权益责任”与公民个体的“维护合法权益义务”之法定表述区分。"
    [.stateOrgan, .armedForces, .politicalParty, .massOrganization,
     .enterpriseOrInstitution, .socialOrganization, .otherOrganization, .citizen]

/-- 第 4 条第 2 款责任主体词项映射。 -/
@[legal_model] def art4ActorsMapping : LegalModel.EnumerationMapping art4ActorsScope :=
  art4ActorsScope.mapAtoms
    [("国家机关", .stateOrgan),
     ("武装力量", .armedForces),
     ("政党", .politicalParty),
     ("群团组织", .massOrganization),
     ("企业事业单位", .enterpriseOrInstitution),
     ("社会组织", .socialOrganization),
     ("其他组织", .otherOrganization),
     ("全体公民", .citizen)]

/-- 第 4 条第 2 款的“武装力量”复用宪法第 29 条已登记组织类别。 -/
@[legal_model, legal_organization_use] def art4ActorsOrgRefs :
    OrganizationReferences art4ActorsMapping :=
  art4ActorsMapping.orgRefs fun
    | .armedForces => some (.organizationType Constitution.StateInstitutions.armedForcesType)
    | _ => none

/-- 第 4 条输出：组织保障地位和权益责任、公民维护合法权益义务与国家社会尊崇优待义务。 -/
@[legal_model] structure Art4DutyResult where
  /-- 第 4 条第 2 款前句：组织依法保障军人地位和权益的责任。 -/
  orgGuaranteeResponsibility : FactStatus
  /-- 第 4 条第 2 款后句：公民依法维护军人合法权益的义务。 -/
  citizenUpholdDuty : FactStatus
  /-- 第 4 条第 1 款：国家和社会尊重、优待军人并保障相称地位和权益。 -/
  stateSocietyRespectAndCommensurate : FactStatus
  deriving DecidableEq, Repr

/-- 依第 4 条判定不同主体的保障与维护责任分层。 -/
@[legal_model] def art4EvaluateDuties
    (actor : Art4DutyActor)
    (isValidActorStatus : FactStatus)
    (supportsCommensurateRespect : FactStatus) : Art4DutyResult :=
  match actor with
  | .citizen =>
    { orgGuaranteeResponsibility := .negated
      citizenUpholdDuty := isValidActorStatus
      stateSocietyRespectAndCommensurate := FactStatus.and isValidActorStatus supportsCommensurateRespect }
  | .stateOrgan | .armedForces | .politicalParty | .massOrganization
  | .enterpriseOrInstitution | .socialOrganization | .otherOrganization =>
    { orgGuaranteeResponsibility := isValidActorStatus
      citizenUpholdDuty := .negated
      stateSocietyRespectAndCommensurate := FactStatus.and isValidActorStatus supportsCommensurateRespect }

/-- 第 4 条双款责任模型绑定。 -/
@[legal_model] def art4DutiesModel :
    LegalModel (Art4DutyActor → FactStatus → FactStatus → Art4DutyResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 4, "1"⟩, "军人是全社会尊崇的职业。国家和社会尊重、优待军人，保障军人享有与其职业特点、担负职责使命和所做贡献相称的地位和权益，经常开展各种形式的拥军优属活动。"⟩
    "第 4 条确立军人职业尊崇地位，并区分七类组织的依法保障地位和权益责任与全体公民的依法维护合法权益义务。"
    "组织与公民两项专属责任互斥；具体优待内容与行政责任由后文各章另行规定。"
    (methods := [.literal, .systematic])
    (supporting := [art4ActorsScope.asRelatedSupport "第 4 条第 2 款明列组织与公民两轨责任主体。"])
    (externalFacts := ["主体身份是否经核定及具体行为是否体现尊重、优待与相称保障。"])
    art4EvaluateDuties

/-- 第 4 条全称双轨三态刻画：组织保障责任与公民维护义务按主体严格互斥，且第 1 款尊崇相称保障要求双要件齐备。 -/
theorem art4_duties_iff (a : Art4DutyActor) (v r : FactStatus) :
    ((art4EvaluateDuties a v r).orgGuaranteeResponsibility = .established ↔ a ≠ .citizen ∧ v = .established) ∧
    ((art4EvaluateDuties a v r).orgGuaranteeResponsibility = .negated ↔ a = .citizen ∨ v = .negated) ∧
    ((art4EvaluateDuties a v r).citizenUpholdDuty = .established ↔ a = .citizen ∧ v = .established) ∧
    ((art4EvaluateDuties a v r).citizenUpholdDuty = .negated ↔ a ≠ .citizen ∨ v = .negated) ∧
    ((art4EvaluateDuties a v r).stateSocietyRespectAndCommensurate = .established ↔
      v = .established ∧ r = .established) ∧
    ((art4EvaluateDuties a v r).stateSocietyRespectAndCommensurate = .negated ↔
      v = .negated ∨ r = .negated) := by
  cases a <;> simp [art4EvaluateDuties, fs_and_est, fs_and_neg]

/-! ## 第 5 条：工作领导、根本目的与三项原则 -/

/-- 判定军人地位和权益保障工作方案是否全面遵循第 5 条五项原则要件。 -/
@[legal_model] def art5PrinciplesCompliant
    (upholdsPartyLeadership
     servesCombatReadiness
     unifiesRightsAndDuties
     combinesMaterialAndSpiritual
     adaptsToSocioEconomicDev : FactStatus) : FactStatus :=
  FactStatus.and upholdsPartyLeadership
    (FactStatus.and servesCombatReadiness
      (FactStatus.and unifiesRightsAndDuties
        (FactStatus.and combinesMaterialAndSpiritual adaptsToSocioEconomicDev)))

/-- 第 5 条原则模型绑定。 -/
@[legal_model] def art5PrinciplesModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 5, "1"⟩, "军人地位和权益保障工作，坚持中国共产党的领导，以服务军队战斗力建设为根本目的，遵循权利与义务相统一、物质保障与精神激励相结合、保障水平与国民经济和社会发展相适应的原则。"⟩
    "保障工作须同时满足坚持党的领导、服务军队战斗力建设及三项工作原则共五项要件。"
    "仅刻画总体原则合规性，具体标准与评价由配套政策核定。"
    (externalFacts := ["方案对五项原则要素的实质遵循情况。"])
    art5PrinciplesCompliant

/-- 第 5 条全称三态刻画：合规成立当且仅当五项原则全部成立，否定当且仅当任一项否定。 -/
theorem art5_principles_iff (p1 p2 p3 p4 p5 : FactStatus) :
    (art5PrinciplesCompliant p1 p2 p3 p4 p5 = .established ↔
      p1 = .established ∧ p2 = .established ∧ p3 = .established ∧
      p4 = .established ∧ p5 = .established) ∧
    (art5PrinciplesCompliant p1 p2 p3 p4 p5 = .negated ↔
      p1 = .negated ∨ p2 = .negated ∨ p3 = .negated ∨
      p4 = .negated ∨ p5 = .negated) := by
  simp [art5PrinciplesCompliant, fs_and_est, fs_and_neg]

/-! ## 第 6 条：四层保障管理职责与军地联系协调分工 -/

/-- 第 6 条区分的各级地方、军队与基层责任主体类别。 -/
@[legal_model, legal_non_action] inductive Art6AuthorityBody where
  /-- 第 1 款：中央军事委员会政治工作部门。 -/
  | cmcPoliticalWorkDept
  /-- 第 1 款：国务院退役军人工作主管部门。 -/
  | stateCouncilVeteransDept
  /-- 第 1 款：中央和国家有关机关及中央军事委员会有关部门。 -/
  | centralRelatedDept
  /-- 第 2 款前句：县级以上地方各级人民政府。 -/
  | localGovCountyAndAbove
  /-- 第 2 款后句：军队团级以上单位政治工作部门。 -/
  | militaryRegimentAndAbovePolDept
  /-- 第 3 款：省军区（卫戍区、警备区）、军分区（警备区）和县级人民武装部。 -/
  | provincialSubdistrictOrCountyPafd
  /-- 第 4 款：乡镇人民政府、街道办事处、基层群众性自治组织。 -/
  | townshipStreetOrGrassrootsOrg
  /-- 范围外对照组：军队营级及以下单位（不具有第 2 款团级以上本单位主管职责）。 -/
  | militaryBelowRegiment
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于验证第 6 条第 2 款“团级以上”门槛的越界对照组，非本条明列主管主体"]
  Art6AuthorityBody.militaryBelowRegiment

/-- 第 6 条明列七类法定职责主体集合。 -/
@[legal_model] def art6BodiesScope : LegalModel (List Art6AuthorityBody) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 6, "1"⟩, "中央军事委员会政治工作部门、国务院退役军人工作主管部门以及中央和国家有关机关、中央军事委员会有关部门按照职责分工做好军人地位和权益保障工作。"⟩
    "第 6 条四款分设中央分工部门、县级以上地方人民政府、军队团级以上单位政治工作部门、三级军地联系协调机构与乡镇街道及基层群众性自治组织。"
    "团级以下军队单位不具有第 6 条第 2 款本单位政治工作部门主管职责。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 6, "2"⟩, "县级以上地方各级人民政府负责本行政区域内有关军人地位和权益保障工作。军队团级以上单位政治工作部门负责本单位的军人地位和权益保障工作。"⟩
        "第 6 条第 2 款确立地方县级以上与军队团级以上主管门槛。",
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 6, "3"⟩, "省军区（卫戍区、警备区）、军分区（警备区）和县、自治县、市、市辖区的人民武装部，负责所在行政区域人民政府与军队单位之间军人地位和权益保障方面的联系协调工作，并根据需要建立工作协调机制。"⟩
        "第 6 条第 3 款确立军地联系协调专属主体。",
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 6, "4"⟩, "乡镇人民政府、街道办事处、基层群众性自治组织应当按照职责做好军人地位和权益保障工作。"⟩
        "第 6 条第 4 款确立基层组织职责。"])
    [.cmcPoliticalWorkDept, .stateCouncilVeteransDept, .centralRelatedDept,
     .localGovCountyAndAbove, .militaryRegimentAndAbovePolDept,
     .provincialSubdistrictOrCountyPafd, .townshipStreetOrGrassrootsOrg]

/-- 第 6 条主体明列词项映射。 -/
@[legal_model] def art6BodiesMapping : LegalModel.EnumerationMapping art6BodiesScope :=
  art6BodiesScope.mapAtoms
    [("中央军事委员会政治工作部门", .cmcPoliticalWorkDept),
     ("国务院退役军人工作主管部门", .stateCouncilVeteransDept),
     ("中央和国家有关机关", .centralRelatedDept),
     ("县级以上地方各级人民政府", .localGovCountyAndAbove),
     ("军队团级以上单位政治工作部门", .militaryRegimentAndAbovePolDept),
     ("省军区（卫戍区、警备区）、军分区（警备区）和县、自治县、市、市辖区的人民武装部",
      .provincialSubdistrictOrCountyPafd),
     ("乡镇人民政府、街道办事处、基层群众性自治组织", .townshipStreetOrGrassrootsOrg)]

/-- 第 6 条输出：五项法定分工职责状态。 -/
@[legal_model] structure Art6CompetenceResult where
  /-- 第 1 款：中央职责分工保障。 -/
  centralDivisionDuty : FactStatus
  /-- 第 2 款前句：县级以上地方本行政区域负责职责。 -/
  regionalGovDuty : FactStatus
  /-- 第 2 款后句：军队团级以上单位本单位负责职责。 -/
  militaryUnitDuty : FactStatus
  /-- 第 3 款：所在行政区域政府与军队单位之间联系协调职责。 -/
  civilMilitaryLiaisonDuty : FactStatus
  /-- 第 4 款：基层按职责做好保障工作。 -/
  grassrootsDuty : FactStatus
  deriving DecidableEq, Repr

/-- 依第 6 条判定各类主体在所属管辖/职责范围内的具体法定分工。 -/
@[legal_model] def art6EvaluateCompetence
    (body : Art6AuthorityBody)
    (withinJurisdictionOrRemit : FactStatus) : Art6CompetenceResult :=
  match body with
  | .cmcPoliticalWorkDept | .stateCouncilVeteransDept | .centralRelatedDept =>
    ⟨withinJurisdictionOrRemit, .negated, .negated, .negated, .negated⟩
  | .localGovCountyAndAbove =>
    ⟨.negated, withinJurisdictionOrRemit, .negated, .negated, .negated⟩
  | .militaryRegimentAndAbovePolDept =>
    ⟨.negated, .negated, withinJurisdictionOrRemit, .negated, .negated⟩
  | .provincialSubdistrictOrCountyPafd =>
    ⟨.negated, .negated, .negated, withinJurisdictionOrRemit, .negated⟩
  | .townshipStreetOrGrassrootsOrg =>
    ⟨.negated, .negated, .negated, .negated, withinJurisdictionOrRemit⟩
  | .militaryBelowRegiment =>
    ⟨.negated, .negated, .negated, .negated, .negated⟩

/-- 第 6 条分工模型绑定。 -/
@[legal_model] def art6CompetenceModel :
    LegalModel (Art6AuthorityBody → FactStatus → Art6CompetenceResult) :=
  art6BodiesScope.withExpected art6EvaluateCompetence
    "第 6 条五项职能按法定层级与主体严格分工，各主体在法定管辖或职责范围内履职；团级以下军队单位不具有团级以上主管职责。"
    "仅刻画第 6 条职能划分；具体机关设立与内部授权另核。"

/-- 第 6 条全称全字段三态刻画：精确锁定五项职能各自成立与否定的充要条件，并确认团级以下无本条主管职责。 -/
theorem art6_competence_iff (b : Art6AuthorityBody) (w : FactStatus) :
    ((art6EvaluateCompetence b w).centralDivisionDuty = .established ↔
      (b = .cmcPoliticalWorkDept ∨ b = .stateCouncilVeteransDept ∨ b = .centralRelatedDept) ∧ w = .established) ∧
    ((art6EvaluateCompetence b w).centralDivisionDuty = .negated ↔
      (b ≠ .cmcPoliticalWorkDept ∧ b ≠ .stateCouncilVeteransDept ∧ b ≠ .centralRelatedDept) ∨ w = .negated) ∧
    ((art6EvaluateCompetence b w).regionalGovDuty = .established ↔
      b = .localGovCountyAndAbove ∧ w = .established) ∧
    ((art6EvaluateCompetence b w).regionalGovDuty = .negated ↔
      b ≠ .localGovCountyAndAbove ∨ w = .negated) ∧
    ((art6EvaluateCompetence b w).militaryUnitDuty = .established ↔
      b = .militaryRegimentAndAbovePolDept ∧ w = .established) ∧
    ((art6EvaluateCompetence b w).militaryUnitDuty = .negated ↔
      b ≠ .militaryRegimentAndAbovePolDept ∨ w = .negated) ∧
    ((art6EvaluateCompetence b w).civilMilitaryLiaisonDuty = .established ↔
      b = .provincialSubdistrictOrCountyPafd ∧ w = .established) ∧
    ((art6EvaluateCompetence b w).civilMilitaryLiaisonDuty = .negated ↔
      b ≠ .provincialSubdistrictOrCountyPafd ∨ w = .negated) ∧
    ((art6EvaluateCompetence b w).grassrootsDuty = .established ↔
      b = .townshipStreetOrGrassrootsOrg ∧ w = .established) ∧
    ((art6EvaluateCompetence b w).grassrootsDuty = .negated ↔
      b ≠ .townshipStreetOrGrassrootsOrg ∨ w = .negated) := by
  cases b <;> simp [art6EvaluateCompetence]

/-! ## 第 7 条：经费列入预算与事权支出责任相适应原则 -/

/-- 第 7 条明列的财政预算分级层级。 -/
@[legal_model, legal_non_action] inductive BudgetLevel where
  | central
  | localGov
  deriving DecidableEq, Repr

/-- 第 7 条预算主体全集。 -/
@[legal_model] def art7BudgetLevelScope : LegalModel (List BudgetLevel) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 7, "1"⟩, "军人地位和权益保障所需经费，由中央和地方按照事权和支出责任相适应的原则列入预算。"⟩
    "军人地位和权益保障所需经费由中央和地方按事权与支出责任相适应原则列入预算。"
    "不硬编码具体中央与地方财政分担比例。"
    [.central, .localGov]

/-- 第 7 条预算主体词项映射。 -/
@[legal_model] def art7BudgetLevelMapping : LegalModel.EnumerationMapping art7BudgetLevelScope :=
  art7BudgetLevelScope.mapAtoms [("中央", .central), ("地方", .localGov)]

/-- 判定某级财政是否须按第 7 条将相关保障经费列入预算。 -/
@[legal_model] def art7BudgetInclusionRequired
    (level : BudgetLevel)
    (isRequiredProtectionFunding
     matchesPowerAndExpenditureResponsibility : FactStatus) : FactStatus :=
  match level with
  | .central | .localGov =>
    FactStatus.and isRequiredProtectionFunding matchesPowerAndExpenditureResponsibility

/-- 第 7 条经费预算模型绑定。 -/
@[legal_model] def art7BudgetInclusionModel :
    LegalModel (BudgetLevel → FactStatus → FactStatus → FactStatus) :=
  art7BudgetLevelScope.withExpected art7BudgetInclusionRequired
    "中央或地方财政须将属于保障所需经费且与本级事权和支出责任相适应的支出列入预算。"
    "事权与支出责任的具体划分依预算法及财政体制规定核定。"

/-- 第 7 条全称三态刻画。 -/
theorem art7_budget_inclusion_iff (lv : BudgetLevel) (f m : FactStatus) :
    (art7BudgetInclusionRequired lv f m = .established ↔ f = .established ∧ m = .established) ∧
    (art7BudgetInclusionRequired lv f m = .negated ↔ f = .negated ∨ m = .negated) := by
  cases lv <;> simp [art7BudgetInclusionRequired, fs_and_est, fs_and_neg]

/-! ## 第 8 条：评比与考核评价主体门槛（县级以上限定） -/

/-- 第 8 条区分的评比考核机关类别。 -/
@[legal_model, legal_non_action] inductive Art8EvaluationOrgan where
  | centralAndStateRelatedOrgan
  | localGovCountyAndAboveOrDept
  | militaryOrganAtAllLevels
  /-- 范围外对照组：乡镇人民政府或街道办事处（第 8 条仅明列“县级以上地方人民政府及其有关部门”）。 -/
  | townshipOrStreetLevel
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于对照第 6 条第 4 款与第 8 条“县级以上”门槛差异的对照组，非第 8 条明列评比考核机关"]
  Art8EvaluationOrgan.townshipOrStreetLevel

/-- 第 8 条明列的三类评比考核机关集合。 -/
@[legal_model] def art8OrgansScope : LegalModel (List Art8EvaluationOrgan) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 8, "1"⟩, "中央和国家有关机关、县级以上地方人民政府及其有关部门、军队各级机关，应当将军人地位和权益保障工作情况作为拥军优属、拥政爱民等工作评比和有关单位负责人以及工作人员考核评价的重要内容。"⟩
    "第 8 条将评比与考核评价义务赋予中央和国家有关机关、县级以上地方人民政府及其有关部门与军队各级机关，未覆盖乡镇级人民政府。"
    "仅刻画第 8 条法定评比考核义务主体边界，不排除上级政府在考核体系中对乡镇作出衔接规定。"
    [.centralAndStateRelatedOrgan, .localGovCountyAndAboveOrDept, .militaryOrganAtAllLevels]

/-- 第 8 条机关词项映射。 -/
@[legal_model] def art8OrgansMapping : LegalModel.EnumerationMapping art8OrgansScope :=
  art8OrgansScope.mapAtoms
    [("中央和国家有关机关", .centralAndStateRelatedOrgan),
     ("县级以上地方人民政府及其有关部门", .localGovCountyAndAboveOrDept),
     ("军队各级机关", .militaryOrganAtAllLevels)]

/-- 第 8 条输出：工作评比重要内容与负责人及工作人员考核评价重要内容。 -/
@[legal_model] structure Art8EvaluationResult where
  includedInDoubleSupportRating : FactStatus
  includedInPersonnelAssessment : FactStatus
  deriving DecidableEq, Repr

/-- 依第 8 条判定机关是否负有将保障工作纳入评比与考核评价的义务。 -/
@[legal_model] def art8EvaluationDuty
    (organ : Art8EvaluationOrgan)
    (hasRelevantWorkRecord : FactStatus) : Art8EvaluationResult :=
  match organ with
  | .centralAndStateRelatedOrgan | .localGovCountyAndAboveOrDept | .militaryOrganAtAllLevels =>
    ⟨hasRelevantWorkRecord, hasRelevantWorkRecord⟩
  | .townshipOrStreetLevel =>
    ⟨.negated, .negated⟩

/-- 第 8 条评比考核模型绑定。 -/
@[legal_model] def art8EvaluationModel :
    LegalModel (Art8EvaluationOrgan → FactStatus → Art8EvaluationResult) :=
  art8OrgansScope.withExpected art8EvaluationDuty
    "三类法定机关均应当将保障工作情况同时纳入拥军优属/拥政爱民评比和有关单位负责人及工作人员考核评价；乡镇级不触发本条直接义务。"
    "具体考核权重与评比程序由各机关另行制定。"

/-- 第 8 条全称全字段三态刻画：精准锁定县级以上门槛与双项纳入义务。 -/
theorem art8_evaluation_duty_iff (o : Art8EvaluationOrgan) (r : FactStatus) :
    ((art8EvaluationDuty o r).includedInDoubleSupportRating = .established ↔
      o ≠ .townshipOrStreetLevel ∧ r = .established) ∧
    ((art8EvaluationDuty o r).includedInDoubleSupportRating = .negated ↔
      o = .townshipOrStreetLevel ∨ r = .negated) ∧
    ((art8EvaluationDuty o r).includedInPersonnelAssessment = .established ↔
      o ≠ .townshipOrStreetLevel ∧ r = .established) ∧
    ((art8EvaluationDuty o r).includedInPersonnelAssessment = .negated ↔
      o = .townshipOrStreetLevel ∨ r = .negated) := by
  cases o <;> simp [art8EvaluationDuty]

/-! ## 第 9 条：社会力量支持与税收优惠双门槛 -/

/-- 第 9 条明列的社会力量支持方式。 -/
@[legal_model, legal_non_action] inductive SocialSupportMode where
  | donation
  | volunteerService
  | otherLawfulSupport
  deriving DecidableEq, Repr

/-- 第 9 条社会力量支持方式全集。 -/
@[legal_model] def art9SupportModesScope : LegalModel (List SocialSupportMode) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 9, "1"⟩, "国家鼓励和引导群团组织、企业事业单位、社会组织、个人等社会力量依法通过捐赠、志愿服务等方式为军人权益保障提供支持，符合规定条件的，依法享受税收优惠等政策。"⟩
    "第 9 条明列捐赠、志愿服务及其他依法支持方式，并对税收优惠等政策增设“符合规定条件”门槛。"
    "“等政策”及税收优惠具体减免比例由税收法律法规另行核定。"
    [.donation, .volunteerService, .otherLawfulSupport]

/-- 第 9 条支持方式词项映射。 -/
@[legal_model] def art9SupportModesMapping : LegalModel.EnumerationMapping art9SupportModesScope :=
  art9SupportModesScope.mapAtoms
    [("捐赠", .donation),
     ("志愿服务", .volunteerService),
     ("等方式", .otherLawfulSupport)]

/-- 第 9 条输出：国家鼓励引导状态与依法享受税收优惠资格。 -/
@[legal_model] structure Art9SupportResult where
  encouragedByState : FactStatus
  taxPreferenceEligible : FactStatus
  deriving DecidableEq, Repr

/-- 依第 9 条判定社会力量支持行为是否受国家鼓励以及是否享有税收优惠等政策。 -/
@[legal_model] def art9EvaluateSocialSupport
    (mode : SocialSupportMode)
    (isLawfulSupportForServicememberRights
     meetsPrescribedTaxConditions : FactStatus) : Art9SupportResult :=
  match mode with
  | .donation | .volunteerService | .otherLawfulSupport =>
    { encouragedByState := isLawfulSupportForServicememberRights
      taxPreferenceEligible := FactStatus.and isLawfulSupportForServicememberRights meetsPrescribedTaxConditions }

/-- 第 9 条社会支持模型绑定。 -/
@[legal_model] def art9SocialSupportModel :
    LegalModel (SocialSupportMode → FactStatus → FactStatus → Art9SupportResult) :=
  art9SupportModesScope.withExpected art9EvaluateSocialSupport
    "社会力量依法提供支持即受国家鼓励引导；享受税收优惠须额外满足“符合规定条件”，缺此条件不自动享有税收优惠。"
    "是否符合税法公益捐赠扣除等规定条件须外部核定。"

/-- 第 9 条全称全字段三态刻画：鼓励状态仅看依法提供支持，税收优惠须叠加符合规定条件。 -/
theorem art9_social_support_iff (m : SocialSupportMode) (l c : FactStatus) :
    ((art9EvaluateSocialSupport m l c).encouragedByState = .established ↔ l = .established) ∧
    ((art9EvaluateSocialSupport m l c).encouragedByState = .negated ↔ l = .negated) ∧
    ((art9EvaluateSocialSupport m l c).taxPreferenceEligible = .established ↔
      l = .established ∧ c = .established) ∧
    ((art9EvaluateSocialSupport m l c).taxPreferenceEligible = .negated ↔
      l = .negated ∨ c = .negated) := by
  cases m <;> simp [art9EvaluateSocialSupport, fs_and_est, fs_and_neg]

/-! ## 第 10 条：8 月 1 日中国人民解放军建军节与庆祝纪念义务 -/

/-- 判定给定公历日期是否为第 10 条规定的中国人民解放军建军节（每年 8 月 1 日）。
无效公历日期返回 `.undetermined`。 -/
@[legal_model] def art10IsArmyDay (d : Ymd) : FactStatus :=
  if d.valid then
    FactStatus.ofBool (d.month == 8 && d.day == 1)
  else
    .undetermined

/-- 第 10 条明列在建军节负有组织开展庆祝、纪念活动义务的两类主体。 -/
@[legal_model, legal_non_action] inductive Art10Organizer where
  | peoplesGovAtAnyLevel
  | militaryUnit
  /-- 范围外对照组：一般企业或个人（非第 10 条强制组织主体）。 -/
  | nonStatutoryEntity
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于验证第 10 条强制组织主体边界的对照组，非第 10 条明列主体"]
  Art10Organizer.nonStatutoryEntity

/-- 第 10 条明列组织主体集合。 -/
@[legal_model] def art10OrganizersScope : LegalModel (List Art10Organizer) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 10, "1"⟩, "每年8月1日为中国人民解放军建军节。各级人民政府和军队单位应当在建军节组织开展庆祝、纪念等活动。"⟩
    "每年 8 月 1 日为建军节，各级人民政府和军队单位应当在建军节组织开展庆祝、纪念等活动。"
    "无效公历日期保持未定；非政府/非军队单位自发开展庆祝不受禁止，但不负本条强制义务。"
    [.peoplesGovAtAnyLevel, .militaryUnit]

/-- 第 10 条组织主体词项映射。 -/
@[legal_model] def art10OrganizersMapping : LegalModel.EnumerationMapping art10OrganizersScope :=
  art10OrganizersScope.mapAtoms
    [("各级人民政府", .peoplesGovAtAnyLevel),
     ("军队单位", .militaryUnit)]

/-- 判定主体于指定公历日期是否负有第 10 条规定的建军节庆祝、纪念活动组织义务。 -/
@[legal_model] def art10CelebrationDuty (org : Art10Organizer) (d : Ymd) : FactStatus :=
  match org with
  | .nonStatutoryEntity => .negated
  | .peoplesGovAtAnyLevel | .militaryUnit => art10IsArmyDay d

/-- 第 10 条建军节判定与活动义务模型绑定。 -/
@[legal_model] def art10ArmyDayModel :
    LegalModel ((Ymd → FactStatus) × (Art10Organizer → Ymd → FactStatus)) :=
  art10OrganizersScope.withExpected (art10IsArmyDay, art10CelebrationDuty)
    "有效公历日期为 8 月 1 日时为建军节，触发各级人民政府和军队单位的庆祝、纪念组织义务；无效日期保持未定。"
    "仅以公历年月日核验建军节日期与组织主体范围。"

/-- 第 10 条建军节全称三态刻画：严格区分有效 8 月 1 日、有效非 8 月 1 日与非法公历日期。 -/
theorem art10_army_day_iff (d : Ymd) :
    (art10IsArmyDay d = .established ↔ d.valid = true ∧ d.month = 8 ∧ d.day = 1) ∧
    (art10IsArmyDay d = .negated ↔ d.valid = true ∧ (d.month ≠ 8 ∨ d.day ≠ 1)) ∧
    (art10IsArmyDay d = .undetermined ↔ d.valid = false) := by
  by_cases hv : d.valid = true
  · cases h1 : (d.month == 8) <;> cases h2 : (d.day == 1)
    · have hm : d.month ≠ 8 := by simpa [beq_eq_false_iff_ne] using h1
      simp [art10IsArmyDay, hv, h1, h2, hm, FactStatus.ofBool]
    · have hm : d.month ≠ 8 := by simpa [beq_eq_false_iff_ne] using h1
      simp [art10IsArmyDay, hv, h1, h2, hm, FactStatus.ofBool]
    · have hm : d.month = 8 := by simpa [beq_iff_eq] using h1
      have hd : d.day ≠ 1 := by simpa [beq_eq_false_iff_ne] using h2
      simp [art10IsArmyDay, hv, h2, hm, hd, FactStatus.ofBool]
    · have hm : d.month = 8 := by simpa [beq_iff_eq] using h1
      have hd : d.day = 1 := by simpa [beq_iff_eq] using h2
      simp [art10IsArmyDay, hv, hm, hd, FactStatus.ofBool]
  · have hvf : d.valid = false := by cases h : d.valid <;> simp_all
    simp [art10IsArmyDay, hvf]

/-- 第 10 条组织义务全称三态刻画。 -/
theorem art10_celebration_duty_iff (org : Art10Organizer) (d : Ymd) :
    (art10CelebrationDuty org d = .established ↔
      org ≠ .nonStatutoryEntity ∧ d.valid = true ∧ d.month = 8 ∧ d.day = 1) ∧
    (art10CelebrationDuty org d = .negated ↔
      org = .nonStatutoryEntity ∨ (d.valid = true ∧ (d.month ≠ 8 ∨ d.day ≠ 1))) := by
  have h := art10_army_day_iff d
  cases org <;> simp [art10CelebrationDuty, h.1, h.2.1]

/-! ## 第 11 条：突出贡献表彰与奖励 -/

/-- 判定单位或个人是否依第 11 条享有表彰、奖励资格。 -/
@[legal_model] def art11CommendationEligible
    (madeOutstandingContribution compliesWithStateProvisions : FactStatus) : FactStatus :=
  FactStatus.and madeOutstandingContribution compliesWithStateProvisions

/-- 第 11 条表彰奖励模型绑定。 -/
@[legal_model] def art11CommendationModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 11, "1"⟩, "对在军人地位和权益保障工作中做出突出贡献的单位和个人，按照国家有关规定给予表彰、奖励。"⟩
    "在保障工作中做出突出贡献且符合国家有关规定条件的单位和个人，给予表彰、奖励。"
    "突出贡献认定及表彰奖励审批程序由国家有关规定细化。"
    (externalFacts := ["单位或个人是否在保障工作中做出突出贡献并符合国家表彰奖励规定。"])
    art11CommendationEligible

/-- 第 11 条全称三态刻画。 -/
theorem art11_commendation_iff (c p : FactStatus) :
    (art11CommendationEligible c p = .established ↔ c = .established ∧ p = .established) ∧
    (art11CommendationEligible c p = .negated ↔ c = .negated ∨ p = .negated) := by
  simp [art11CommendationEligible, fs_and_est, fs_and_neg]

/-! ## 第 12 条：政治忠诚与服从命令义务 -/

/-- 判定主体是否负有第 12 条规定的政治忠诚、听党指挥、服从命令与巩固制度义务。 -/
@[legal_model] def art12PoliticalLoyaltyDuty
    (isActiveServicemember : FactStatus) : FactStatus :=
  isActiveServicemember

/-- 第 12 条模型绑定。 -/
@[legal_model] def art12PoliticalLoyaltyModel : LegalModel (FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 12, "1"⟩, "军人是中国共产党领导的国家武装力量基本成员，必须忠于祖国，忠于中国共产党，听党指挥，坚决服从命令，认真履行巩固中国共产党的领导和社会主义制度的重要职责使命。"⟩
    "凡本法现役军人，均必须履行第 12 条规定的政治忠诚、听党指挥、坚决服从命令及巩固党的领导和社会主义制度职责使命。"
    "仅限本法现役军人身份触发；非现役人员不适用本条专属军纪约束。"
    (externalFacts := ["人员是否处于本法界定的现役军人身份。"])
    art12PoliticalLoyaltyDuty

/-- 第 12 条全称三态刻画。 -/
theorem art12_political_loyalty_iff (active : FactStatus) :
    (art12PoliticalLoyaltyDuty active = .established ↔ active = .established) ∧
    (art12PoliticalLoyaltyDuty active = .negated ↔ active = .negated) := by
  simp [art12PoliticalLoyaltyDuty]

/-! ## 第 13 条：人民子弟兵常态职责与严重威胁紧急救助义务 -/

/-- 第 13 条输出：常态爱民保民义务与严重威胁触发的挺身而出积极救助义务。 -/
@[legal_model] structure Art13PeopleProtectionResult where
  standingServiceAndProtectionDuty : FactStatus
  emergencyRescueDuty : FactStatus
  deriving DecidableEq, Repr

/-- 依第 13 条判定军人的常态保民义务与紧急救助义务。 -/
@[legal_model] def art13EvaluateDuty
    (isActiveServicemember
     publicLifeOrPropertyUnderSevereThreat : FactStatus) : Art13PeopleProtectionResult :=
  { standingServiceAndProtectionDuty := isActiveServicemember
    emergencyRescueDuty := FactStatus.and isActiveServicemember publicLifeOrPropertyUnderSevereThreat }

/-- 第 13 条模型绑定。 -/
@[legal_model] def art13PeopleProtectionModel :
    LegalModel (FactStatus → FactStatus → Art13PeopleProtectionResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 13, "1"⟩, "军人是人民子弟兵，应当热爱人民，全心全意为人民服务，保卫人民生命财产安全，当遇到人民群众生命财产受到严重威胁时，挺身而出、积极救助。"⟩
    "现役军人常态负有热爱人民与保卫人民生命财产安全义务；当遇到人民群众生命财产受到严重威胁时，叠加触发挺身而出、积极救助义务。"
    "“严重威胁”属于外部事实判定，未核定时紧急救助触发状态保持未定。"
    (externalFacts := ["现役军人身份及现场是否存在人民群众生命财产受到严重威胁的情形。"])
    art13EvaluateDuty

/-- 第 13 条全称双输出三态刻画。 -/
theorem art13_people_protection_iff (a t : FactStatus) :
    ((art13EvaluateDuty a t).standingServiceAndProtectionDuty = .established ↔ a = .established) ∧
    ((art13EvaluateDuty a t).standingServiceAndProtectionDuty = .negated ↔ a = .negated) ∧
    ((art13EvaluateDuty a t).emergencyRescueDuty = .established ↔
      a = .established ∧ t = .established) ∧
    ((art13EvaluateDuty a t).emergencyRescueDuty = .negated ↔
      a = .negated ∨ t = .negated) := by
  simp [art13EvaluateDuty, fs_and_est, fs_and_neg]

/-! ## 第 14 条：实战戒备与战斗能力素质要求 -/

/-- 判定现役军人是否满足第 14 条规定的实战戒备、战斗精神与任务完成要求。 -/
@[legal_model] def art14CombatReadinessDuty
    (isActiveServicemember combatReadyByActualStandards : FactStatus) :
    FactStatus × FactStatus :=
  (isActiveServicemember, FactStatus.and isActiveServicemember combatReadyByActualStandards)

/-- 第 14 条模型绑定。 -/
@[legal_model] def art14CombatReadinessModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 14, "1"⟩, "军人是捍卫国家主权、统一、领土完整的坚强力量，应当具备巩固国防、抵抗侵略、保卫祖国所需的战斗精神和能力素质，按照实战要求始终保持戒备状态，苦练杀敌本领，不怕牺牲，能打胜仗，坚决完成任务。"⟩
    "第 14 条规定现役军人负有实战戒备与战斗精神素质法定义务，并可据实战标准核验履职达标状态。"
    "具体军事训练与战备等级标准依军队条令条例核定。"
    (externalFacts := ["现役军人身份及按实战要求保持戒备与能力素质达标情况。"])
    art14CombatReadinessDuty

/-- 第 14 条全称双输出三态刻画。 -/
theorem art14_combat_readiness_iff (a r : FactStatus) :
    ((art14CombatReadinessDuty a r).1 = .established ↔ a = .established) ∧
    ((art14CombatReadinessDuty a r).1 = .negated ↔ a = .negated) ∧
    ((art14CombatReadinessDuty a r).2 = .established ↔ a = .established ∧ r = .established) ∧
    ((art14CombatReadinessDuty a r).2 = .negated ↔ a = .negated ∨ r = .negated) := by
  simp [art14CombatReadinessDuty, fs_and_est, fs_and_neg]

/-! ## 第 15 条：现代化建设与依法参加突发事件应急救援 -/

/-- 第 15 条输出：投身现代化建设义务与依法参加突发事件应急救援和处置义务。 -/
@[legal_model] structure Art15ModernizationAndRescueResult where
  modernizationParticipationDuty : FactStatus
  lawfulEmergencyRescueDuty : FactStatus
  deriving DecidableEq, Repr

/-- 依第 15 条判定军人参加社会主义现代化建设与依法参加突发事件应急救援义务。 -/
@[legal_model] def art15EvaluateDuty
    (isActiveServicemember
     emergencyEventOccurs
     lawfullyDispatched : FactStatus) : Art15ModernizationAndRescueResult :=
  { modernizationParticipationDuty := isActiveServicemember
    lawfulEmergencyRescueDuty :=
      FactStatus.and isActiveServicemember (FactStatus.and emergencyEventOccurs lawfullyDispatched) }

/-- 第 15 条模型绑定。 -/
@[legal_model] def art15ModernizationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Art15ModernizationAndRescueResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 15, "1"⟩, "军人是中国特色社会主义现代化建设的重要力量，应当积极投身全面建设社会主义现代化国家的事业，依法参加突发事件的应急救援和处置工作。"⟩
    "现役军人应当投身现代化建设事业，并在发生突发事件且依法调度时参加应急救援和处置工作。"
    "具体调用批准权限依突发事件应对法与军队参加抢险救灾条例核定。"
    (externalFacts := ["现役军人身份、突发事件发生事实与依法调度批准状态。"])
    art15EvaluateDuty

/-- 第 15 条全称双输出三态刻画。 -/
theorem art15_modernization_and_rescue_iff (a e d : FactStatus) :
    ((art15EvaluateDuty a e d).modernizationParticipationDuty = .established ↔ a = .established) ∧
    ((art15EvaluateDuty a e d).modernizationParticipationDuty = .negated ↔ a = .negated) ∧
    ((art15EvaluateDuty a e d).lawfulEmergencyRescueDuty = .established ↔
      a = .established ∧ e = .established ∧ d = .established) ∧
    ((art15EvaluateDuty a e d).lawfulEmergencyRescueDuty = .negated ↔
      a = .negated ∨ e = .negated ∨ d = .negated) := by
  simp [art15EvaluateDuty, fs_and_est, fs_and_neg]

/-! ## 第 16 条：军人政治权利 -/

/-- 第 16 条明列的四项政治权利与管理事务参与领域。 -/
@[legal_model, legal_non_action] inductive Art16PoliticalRight where
  | electStatePowerOrganMembers
  | manageStateAffairs
  | manageEconomicAndCulturalAffairs
  | manageSocialAffairs
  deriving DecidableEq, Repr

/-- 第 16 条政治权利明列全集。 -/
@[legal_model] def art16RightsScope : LegalModel (List Art16PoliticalRight) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 16, "1"⟩, "军人享有宪法和法律规定的政治权利，依法参加国家权力机关组成人员选举，依法参加管理国家事务、管理经济和文化事业、管理社会事务。"⟩
    "军人依法享有选举国家权力机关组成人员及参与管理国家、经济文化、社会事务等宪法和法律规定的政治权利。"
    "是否被依法剥夺政治权利须作为外部法律状态核定。"
    [.electStatePowerOrganMembers, .manageStateAffairs,
     .manageEconomicAndCulturalAffairs, .manageSocialAffairs]

/-- 第 16 条政治权利词项映射。 -/
@[legal_model] def art16RightsMapping : LegalModel.EnumerationMapping art16RightsScope :=
  art16RightsScope.mapAtoms
    [("参加国家权力机关组成人员选举", .electStatePowerOrganMembers),
     ("管理国家事务", .manageStateAffairs),
     ("管理经济和文化事业", .manageEconomicAndCulturalAffairs),
     ("管理社会事务", .manageSocialAffairs)]

/-- 判定军人是否享有第 16 条所列政治权利（须具军人身份且未被依法剥夺政治权利）。 -/
@[legal_model] def art16PoliticalRightEligible
    (isActiveServicemember notDeprivedOfPoliticalRights : FactStatus)
    (right : Art16PoliticalRight) : FactStatus :=
  match right with
  | .electStatePowerOrganMembers | .manageStateAffairs
  | .manageEconomicAndCulturalAffairs | .manageSocialAffairs =>
    FactStatus.and isActiveServicemember notDeprivedOfPoliticalRights

/-- 第 16 条政治权利模型绑定。 -/
@[legal_model] def art16PoliticalRightModel :
    LegalModel (FactStatus → FactStatus → Art16PoliticalRight → FactStatus) :=
  art16RightsScope.withExpected art16PoliticalRightEligible
    "现役军人未被依法剥夺政治权利的，依法享有选举及参与管理国家、经济文化、社会事务权利。"
    "具体选举办法依《中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法》执行。"

/-- 第 16 条全称三态刻画。 -/
theorem art16_political_right_iff (a n : FactStatus) (r : Art16PoliticalRight) :
    (art16PoliticalRightEligible a n r = .established ↔ a = .established ∧ n = .established) ∧
    (art16PoliticalRightEligible a n r = .negated ↔ a = .negated ∨ n = .negated) := by
  cases r <;> simp [art16PoliticalRightEligible, fs_and_est, fs_and_neg]

/-! ## 第 17 条：官兵一致与军队民主权利 -/

/-- 第 17 条第 2 款明列的四项军队民主权利。 -/
@[legal_model, legal_non_action] inductive MilitaryDemocraticRight where
  | rightToKnow
  | rightToParticipate
  | rightToSuggest
  | rightToSupervise
  deriving DecidableEq, Repr

/-- 第 17 条第 2 款民主权利全集。 -/
@[legal_model] def art17DemocraticRightsScope : LegalModel (List MilitaryDemocraticRight) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 17, "2"⟩, "军队建立健全军人代表会议、军人委员会等民主制度，保障军人知情权、参与权、建议权和监督权。"⟩
    "军队通过军人代表会议、军人委员会等民主制度保障军人知情权、参与权、建议权和监督权。"
    "仅刻画军队内部政治人格平等与四项民主权利归属，具体议事程序依军队民主制度条例核定。"
    [.rightToKnow, .rightToParticipate, .rightToSuggest, .rightToSupervise]

/-- 第 17 条第 2 款民主权利词项映射。 -/
@[legal_model] def art17DemocraticRightsMapping :
    LegalModel.EnumerationMapping art17DemocraticRightsScope :=
  art17DemocraticRightsScope.mapAtoms
    [("知情权", .rightToKnow),
     ("参与权", .rightToParticipate),
     ("建议权", .rightToSuggest),
     ("监督权", .rightToSupervise)]

/-- 第 17 条输出：政治和人格一律平等保障与四项军队民主权利保障。 -/
@[legal_model] structure Art17EqualityAndDemocracyResult where
  politicalAndPersonalityEquality : FactStatus
  democraticRightGuaranteed : FactStatus
  deriving DecidableEq, Repr

/-- 依第 17 条判定军人之间政治人格平等及民主权利保障状态。 -/
@[legal_model] def art17EvaluateRights
    (isActiveServicemember : FactStatus)
    (right : MilitaryDemocraticRight) : Art17EqualityAndDemocracyResult :=
  match right with
  | .rightToKnow | .rightToParticipate | .rightToSuggest | .rightToSupervise =>
    { politicalAndPersonalityEquality := isActiveServicemember
      democraticRightGuaranteed := isActiveServicemember }

/-- 第 17 条双款模型绑定。 -/
@[legal_model] def art17EqualityAndDemocracyModel :
    LegalModel (FactStatus → MilitaryDemocraticRight → Art17EqualityAndDemocracyResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 17, "1"⟩, "军队实行官兵一致，军人之间在政治和人格上一律平等，应当互相尊重、平等对待。"⟩
    "现役军人之间在政治和人格上一律平等，并通过军队民主制度享有知情权、参与权、建议权和监督权。"
    "官兵一致不影响作战指挥与职务隶属关系；民主权利具体行使边界依军事法规确定。"
    (methods := [.literal, .systematic])
    (supporting := [art17DemocraticRightsScope.asRelatedSupport "第 17 条第 2 款规定军队民主制度与四项民主权利。"])
    art17EvaluateRights

/-- 第 17 条全称双输出三态刻画。 -/
theorem art17_equality_and_democracy_iff (a : FactStatus) (r : MilitaryDemocraticRight) :
    ((art17EvaluateRights a r).politicalAndPersonalityEquality = .established ↔ a = .established) ∧
    ((art17EvaluateRights a r).politicalAndPersonalityEquality = .negated ↔ a = .negated) ∧
    ((art17EvaluateRights a r).democraticRightGuaranteed = .established ↔ a = .established) ∧
    ((art17EvaluateRights a r).democraticRightGuaranteed = .negated ↔ a = .negated) := by
  cases r <;> simp [art17EvaluateRights]

/-! ## 第 18 条：模范守法与严守军事法规军纪双重义务 -/

/-- 第 18 条输出：宪法法律及公民义务遵守状态与军事法规军纪遵守状态及综合合规状态。 -/
@[legal_model] structure Art18ComplianceResult where
  citizenLawDutyApplies : FactStatus
  militaryDisciplineDutyApplies : FactStatus
  fullArt18Compliance : FactStatus
  deriving DecidableEq, Repr

/-- 依第 18 条判定军人双重守法守纪义务与实际合规状态。 -/
@[legal_model] def art18EvaluateCompliance
    (isActiveServicemember
     obeysConstitutionAndCitizenDuties
     obeysMilitaryRegsAndDiscipline
     upholdsGoodConductAndCoreValues : FactStatus) : Art18ComplianceResult :=
  { citizenLawDutyApplies := isActiveServicemember
    militaryDisciplineDutyApplies := isActiveServicemember
    fullArt18Compliance :=
      FactStatus.and isActiveServicemember
        (FactStatus.and obeysConstitutionAndCitizenDuties
          (FactStatus.and obeysMilitaryRegsAndDiscipline upholdsGoodConductAndCoreValues)) }

/-- 第 18 条模型绑定。 -/
@[legal_model] def art18ComplianceModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art18ComplianceResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 18, "1"⟩, "军人必须模范遵守宪法和法律，认真履行宪法和法律规定的公民义务，严格遵守军事法规、军队纪律，作风优良，带头践行社会主义核心价值观。"⟩
    "现役军人同时负有模范遵守宪法法律及公民义务、严格遵守军事法规和军队纪律及优良作风与核心价值观实践要求。"
    "违纪或违法具体处分依军队纪律条令与相关法律另行核定。"
    (externalFacts := ["现役军人身份及遵守国家法律、军事法规纪律和作风践行情况。"])
    art18EvaluateCompliance

/-- 第 18 条全称全字段三态刻画。 -/
theorem art18_compliance_iff (a l m v : FactStatus) :
    ((art18EvaluateCompliance a l m v).citizenLawDutyApplies = .established ↔ a = .established) ∧
    ((art18EvaluateCompliance a l m v).citizenLawDutyApplies = .negated ↔ a = .negated) ∧
    ((art18EvaluateCompliance a l m v).militaryDisciplineDutyApplies = .established ↔ a = .established) ∧
    ((art18EvaluateCompliance a l m v).militaryDisciplineDutyApplies = .negated ↔ a = .negated) ∧
    ((art18EvaluateCompliance a l m v).fullArt18Compliance = .established ↔
      a = .established ∧ l = .established ∧ m = .established ∧ v = .established) ∧
    ((art18EvaluateCompliance a l m v).fullArt18Compliance = .negated ↔
      a = .negated ∨ l = .negated ∨ m = .negated ∨ v = .negated) := by
  simp [art18EvaluateCompliance, fs_and_est, fs_and_neg]

/-! ## 第 19 条：依法履职法律保护、因执行任务致损国家赔偿/补偿与社会协助 -/

/-- 第 19 条输出：依法履职受法律保护、因执行任务致损国家赔偿/补偿与社会提供必要支持协助义务。 -/
@[legal_model] structure Art19DutyProtectionResult where
  /-- 第 19 条第 1 款：军人依法履行职责的行为受法律保护。 -/
  lawfulDutyProtected : FactStatus
  /-- 第 19 条第 2 款：因执行任务给公民、法人或者其他组织合法权益造成损害由国家赔偿或补偿。 -/
  stateCompensationOrIndemnity : FactStatus
  /-- 第 19 条第 3 款：公民、法人和其他组织提供必要支持和协助义务。 -/
  societyAssistanceDuty : FactStatus
  deriving DecidableEq, Repr

/-- 依第 19 条三款综合判定军人履职保护、国家赔补触发与社会协助义务。 -/
@[legal_model] def art19EvaluateDutyProtection
    (isActiveServicemember
     actingLawfullyInDuty
     causedDamageToLawfulRightsWhileExecutingTask : FactStatus) : Art19DutyProtectionResult :=
  let lawfulAct := FactStatus.and isActiveServicemember actingLawfullyInDuty
  { lawfulDutyProtected := lawfulAct
    stateCompensationOrIndemnity :=
      FactStatus.and isActiveServicemember causedDamageToLawfulRightsWhileExecutingTask
    societyAssistanceDuty := lawfulAct }

/-- 第 19 条三款模型绑定。 -/
@[legal_model] def art19DutyProtectionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Art19DutyProtectionResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 19, "1"⟩, "国家为军人履行职责提供保障，军人依法履行职责的行为受法律保护。"⟩
    "第 19 条三款区分依法履职法律保护与社会协助（须现役且依法履职），以及因执行任务致合法权益受损时的国家赔偿或补偿责任（须现役且因执行任务造成合法权益损害）。"
    "赔偿（违法或过错侵权）与补偿（合法执行任务致损）的具体区分及标准依国家赔偿法及配套规定另核。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 19, "2"⟩, "军人因执行任务给公民、法人或者其他组织的合法权益造成损害的，按照有关规定由国家予以赔偿或者补偿。"⟩
        "第 19 条第 2 款确立因执行任务致损的国家赔补渠道。",
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 19, "3"⟩, "公民、法人和其他组织应当为军人依法履行职责提供必要的支持和协助。"⟩
        "第 19 条第 3 款确立公民、法人和其他组织的必要支持协助义务。"])
    (externalFacts := ["现役军人身份、行为是否属于依法履行职责、是否因执行任务造成合法权益损害。"])
    art19EvaluateDutyProtection

/-- 第 19 条全称三输出三态刻画：区分依法履职保护/社会协助与因执行任务致损国家赔补的独立要件。 -/
theorem art19_duty_protection_iff (a l d : FactStatus) :
    ((art19EvaluateDutyProtection a l d).lawfulDutyProtected = .established ↔
      a = .established ∧ l = .established) ∧
    ((art19EvaluateDutyProtection a l d).lawfulDutyProtected = .negated ↔
      a = .negated ∨ l = .negated) ∧
    ((art19EvaluateDutyProtection a l d).stateCompensationOrIndemnity = .established ↔
      a = .established ∧ d = .established) ∧
    ((art19EvaluateDutyProtection a l d).stateCompensationOrIndemnity = .negated ↔
      a = .negated ∨ d = .negated) ∧
    ((art19EvaluateDutyProtection a l d).societyAssistanceDuty = .established ↔
      a = .established ∧ l = .established) ∧
    ((art19EvaluateDutyProtection a l d).societyAssistanceDuty = .negated ↔
      a = .negated ∨ l = .negated) := by
  simp [art19EvaluateDutyProtection, fs_and_est, fs_and_neg]

/-! ## 第 20 条：特定权益与特定义务法定原则 -/

/-- 判定军人因履行职责产生的特定权益或特定义务是否具备第 20 条法定依据。 -/
@[legal_model] def art20StatutoryBasisForSpecialRightsOrDuties
    (isActiveServicemember
     arisesFromDutyFulfillment
     prescribedByThisOrRelatedStatutes : FactStatus) : FactStatus :=
  FactStatus.and isActiveServicemember
    (FactStatus.and arisesFromDutyFulfillment prescribedByThisOrRelatedStatutes)

/-- 第 20 条法定原则模型绑定。 -/
@[legal_model] def art20StatutoryBasisModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 20, "1"⟩, "军人因履行职责享有的特定权益、承担的特定义务，由本法和有关法律法规规定。"⟩
    "军人因履职享有的特定权益或承担的特定义务须以本法或有关法律法规明文规定为依据，缺乏法定依据不自动成立。"
    "不排除宪法一般权利义务及后文具体优待条款的独立适用。"
    (externalFacts := ["现役军人身份、与履行职责的关联性及本法或有关法律法规的具体授权依据。"])
    art20StatutoryBasisForSpecialRightsOrDuties

/-- 第 20 条全称三态刻画。 -/
theorem art20_statutory_basis_iff (a d s : FactStatus) :
    (art20StatutoryBasisForSpecialRightsOrDuties a d s = .established ↔
      a = .established ∧ d = .established ∧ s = .established) ∧
    (art20StatutoryBasisForSpecialRightsOrDuties a d s = .negated ↔
      a = .negated ∨ d = .negated ∨ s = .negated) := by
  simp [art20StatutoryBasisForSpecialRightsOrDuties, fs_and_est, fs_and_neg]

end CnLaw.Semantics.Administrative.ServicememberStatusFull.GeneralAndStatusDuties
