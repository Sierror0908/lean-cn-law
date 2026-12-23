import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国农村集体经济组织法》总则、成员权利义务、名称住所与变更注销登记

2024 年 6 月 28 日通过，2025 年 5 月 1 日起施行，现行有效（`cn_03_024`）。
官方文本来源：全国人大网（`http://www.npc.gov.cn/npc/c2/c30834/202406/t20240628_437883.html`），
逐字核对自固定镜像 `lexifina/china-law@8cfb75cf/法律/农村集体经济组织法`。

本模块建模并证明下列尚未覆盖条文的实质法律规则（与既有 `CollectiveEconomy` 专题零重叠）：
- 第一章总则（第 1–10 条）：立法依据与定位、三级区域性组织与双层经营体制、四项基本原则、
  十二项法定职能、特别法人资格与破产法排除及对外出资有限责任、守法诚信义务、
  集体财产保护与妇女平等权益禁歧视、国家扶持与社会参与、三级行政指导与监督职权分工；
- 第二章成员（第 13–14 条）：十项成员权利（并与第 15 条非成员可享有的三项权利作真子集校验）与六项成员义务；
- 第三章组织登记（第 21、25 条）：法定名称必备要素与主要办事机构住所规则、变更登记与注销登记终止节点。

全模块遵循三值事实口径（`FactStatus`）：未核定事实绝不静默折叠为否定或成立；金额采用精确整数（分）。
-/

namespace CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CollectiveFoundationAndMembers

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的纯逻辑辅助定理，不承载独立法律判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的纯逻辑辅助定理，不承载独立法律判断"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第一章 总则（第 1–10 条） -/

/-- 第 2 条：农村集体经济组织的三级区域层级。 -/
@[legal_model, legal_non_action] inductive OrgTier where
  | township
  | village
  | group
  deriving DecidableEq, Repr

@[legal_model] def orgTiers : LegalModel (List OrgTier) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 2 "1"
       "本法所称农村集体经济组织，是指以土地集体所有为基础，依法代表成员集体行使所有权，实行家庭承包经营为基础、统分结合双层经营体制的区域性经济组织，包括乡镇级农村集体经济组织、村级农村集体经济组织、组级农村集体经济组织。"
     methods := [.literal]
     conclusion := "本法覆盖乡镇级、村级、组级三类区域性农村集体经济组织。"
     scopeNote := "仅登记三类法定层级，不推定某一村或村民小组在事实上已经完成设立登记。" },
   [.township, .village, .group]⟩

@[legal_model] def orgTiersMapping : LegalModel.EnumerationMapping orgTiers :=
  { entries := [
      ("乡镇级农村集体经济组织", [.township]),
      ("村级农村集体经济组织", [.village]),
      ("组级农村集体经济组织", [.group])] }

/-- 第 2 条：农村集体经济组织的构成要素核验。
须同时满足土地集体所有基础、依法代表成员集体行使所有权、统分结合双层经营体制以及属于三类法定层级之一。 -/
@[legal_model] structure OrgDefinitionFacts where
  collectiveLandBasis : FactStatus
  representsCollectiveOwnership : FactStatus
  dualTierOperatingSystem : FactStatus
  tier : Option OrgTier

@[legal_model] def qualifiesAsCollectiveOrg : LegalModel (OrgDefinitionFacts → FactStatus) :=
  ⟨{ source := orgTiers.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 1 "1"
          "为了维护农村集体经济组织及其成员的合法权益，规范农村集体经济组织及其运行管理，促进新型农村集体经济高质量发展，巩固和完善农村基本经营制度和社会主义基本经济制度，推进乡村全面振兴，加快建设农业强国，促进共同富裕，根据宪法，制定本法。",
        .relatedProvision, "第1条明确本法以宪法为依据、维护农村集体经济组织及其成员合法权益与农村基本经营制度。"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 3 "1"
          "农村集体经济组织是发展壮大新型农村集体经济、巩固社会主义公有制、促进共同富裕的重要主体，是健全乡村治理体系、实现乡村善治的重要力量，是提升中国共产党农村基层组织凝聚力、巩固党在农村执政根基的重要保障。",
        .relatedProvision, "第3条界定农村集体经济组织的经济主体定位与乡村治理定位。"⟩]
     conclusion := "须以土地集体所有为基础、依法代表成员集体行使所有权、实行家庭承包经营为基础的统分结合双层经营体制，并具有明确法定区域层级。"
     scopeNote := "层级尚未核定时保留未定；不以本项替代第19条设立条件或第22条登记程序。"
     externalFacts := ["土地集体所有基础、代表成员集体行使所有权、双层经营体制及所属乡镇/村/组层级。"] },
   fun f =>
     let tierStatus := match f.tier with
       | some t => FactStatus.ofBool (orgTiers.expected.contains t)
       | none => .undetermined
     FactStatus.all [f.collectiveLandBasis, f.representsCollectiveOwnership,
       f.dualTierOperatingSystem, tierStatus]⟩

theorem qualifiesAsCollectiveOrg_iff (f : OrgDefinitionFacts) :
    qualifiesAsCollectiveOrg.expected f = .established ↔
      f.collectiveLandBasis = .established ∧
      f.representsCollectiveOwnership = .established ∧
      f.dualTierOperatingSystem = .established ∧
      f.tier.isSome = true := by
  cases ht : f.tier with
  | none =>
    simp [qualifiesAsCollectiveOrg, ht, FactStatus.all_eq_established_iff]
  | some t =>
    cases t <;> simp [qualifiesAsCollectiveOrg, ht, orgTiers, FactStatus.all_eq_established_iff,
      FactStatus.ofBool]

/-- 第 1 条、第 3 条、第 4 条、第 7 条：基本原则与合规经营要求。 -/
@[legal_model, legal_non_action] inductive StatutoryPrinciple where
  | partyLeadership
  | collectiveOwnership
  | democraticManagement
  | laborBasedDistribution
  deriving DecidableEq, Repr

@[legal_model] def statutoryPrinciples : LegalModel (List StatutoryPrinciple) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 4 "1"
       "农村集体经济组织应当坚持以下原则："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 4 "1.1"
          "（一）坚持中国共产党的领导，在乡镇党委、街道党工委和村党组织的领导下依法履职；",
        .relatedProvision, "第4条第1项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 4 "1.2"
          "（二）坚持社会主义集体所有制，维护集体及其成员的合法权益；",
        .relatedProvision, "第4条第2项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 4 "1.3"
          "（三）坚持民主管理，农村集体经济组织成员依照法律法规和农村集体经济组织章程平等享有权利、承担义务；",
        .relatedProvision, "第4条第3项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 4 "1.4"
          "（四）坚持按劳分配为主体、多种分配方式并存，促进农村共同富裕。",
        .relatedProvision, "第4条第4项"⟩]
     conclusion := "农村集体经济组织须同时坚持党的领导、社会主义集体所有制、民主管理与按劳分配为主体的分配原则。"
     scopeNote := "原则性核验用于统筹检验治理与分配规范，不替代具体行为条款的构成要件。" },
   [.partyLeadership, .collectiveOwnership, .democraticManagement, .laborBasedDistribution]⟩

@[legal_model] def statutoryPrinciplesMapping :
    LegalModel.EnumerationMapping statutoryPrinciples :=
  { entries := [
      ("坚持中国共产党的领导", [.partyLeadership]),
      ("坚持社会主义集体所有制", [.collectiveOwnership]),
      ("坚持民主管理", [.democraticManagement]),
      ("坚持按劳分配为主体、多种分配方式并存", [.laborBasedDistribution])] }

@[legal_model] def legislativePurposeCompliance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 1 "1"
       "为了维护农村集体经济组织及其成员的合法权益，规范农村集体经济组织及其运行管理，促进新型农村集体经济高质量发展，巩固和完善农村基本经营制度和社会主义基本经济制度，推进乡村全面振兴，加快建设农业强国，促进共同富裕，根据宪法，制定本法。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 3 "1"
          "农村集体经济组织是发展壮大新型农村集体经济、巩固社会主义公有制、促进共同富裕的重要主体，是健全乡村治理体系、实现乡村善治的重要力量，是提升中国共产党农村基层组织凝聚力、巩固党在农村执政根基的重要保障。",
        .relatedProvision, "第3条明定重要主体、治理力量与执政根基保障定位。"⟩]
     conclusion := "依宪法制定的本法以维护集体及成员合法权益、规范运行管理和巩固农村基本经营制度为适用指引。"
     scopeNote := "仅表达立法宗旨与主体定位的合取检验，不直接创设具体处罚。"
     externalFacts := ["维护集体与成员合法权益、规范运行管理、符合农村基本经营制度。"] },
   fun rightsProtected governedProperly basicSystemUpheld =>
     FactStatus.all [rightsProtected, governedProperly, basicSystemUpheld]⟩

theorem legislativePurposeCompliance_iff (a b c : FactStatus) :
    legislativePurposeCompliance.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  simp [legislativePurposeCompliance, FactStatus.all_eq_established_iff]

@[legal_model] def governanceRolePositioning :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 3 "1"
       "农村集体经济组织是发展壮大新型农村集体经济、巩固社会主义公有制、促进共同富裕的重要主体，是健全乡村治理体系、实现乡村善治的重要力量，是提升中国共产党农村基层组织凝聚力、巩固党在农村执政根基的重要保障。"
     methods := [.literal]
     conclusion := "第3条赋予农村集体经济组织经济主体、乡村善治力量与农村基层执政根基保障三重制度定位。"
     scopeNote := "三重定位并列核验，任一明确受阻均否定全面履职状态。"
     externalFacts := ["集体经济发展履职、参与乡村善治、在党组织领导下发挥凝聚力。"] },
   fun econRole governanceRole grassrootsRole =>
     FactStatus.all [econRole, governanceRole, grassrootsRole]⟩

theorem governanceRolePositioning_iff (a b c : FactStatus) :
    governanceRolePositioning.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  simp [governanceRolePositioning, FactStatus.all_eq_established_iff]

@[legal_model] def adheresToAllPrinciples :
    LegalModel ((StatutoryPrinciple → FactStatus) → FactStatus) :=
  ⟨{ source := statutoryPrinciples.reading.source
     methods := [.literal]
     conclusion := "四项法定原则均须遵守，任一项明确违背即不满足第4条合规要求。"
     scopeNote := "逐项输入外部查明结果，未核定项保留未定。"
     externalFacts := ["四项原则各自的遵守状态。"] },
   fun check => FactStatus.all (statutoryPrinciples.expected.map check)⟩

theorem adheresToAllPrinciples_iff (check : StatutoryPrinciple → FactStatus) :
    adheresToAllPrinciples.expected check = .established ↔
      ∀ p ∈ statutoryPrinciples.expected, check p = .established := by
  simp [adheresToAllPrinciples, FactStatus.all_eq_established_iff]

@[legal_model] structure OperationalConductFacts where
  compliesWithLaw : FactStatus
  observesSocialMorality : FactStatus
  observesBusinessEthics : FactStatus
  actsInGoodFaith : FactStatus
  bearsSocialResponsibility : FactStatus

@[legal_model] def operationalConductCompliant :
    LegalModel (OperationalConductFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 7 "1"
       "农村集体经济组织从事经营管理和服务活动，应当遵守法律法规，遵守社会公德、商业道德，诚实守信，承担社会责任。"
     methods := [.literal]
     conclusion := "经营管理和服务活动须同时满足守法、遵守社会公德与商业道德、诚实守信及承担社会责任五项义务。"
     scopeNote := "仅核第7条一般行为规范，具体违约、侵权或行政责任另依特别条款判断。"
     externalFacts := ["合规性、社会公德、商业道德、诚信履行与社会责任状态。"] },
   fun f => FactStatus.all [f.compliesWithLaw, f.observesSocialMorality,
     f.observesBusinessEthics, f.actsInGoodFaith, f.bearsSocialResponsibility]⟩

theorem operationalConductCompliant_iff (f : OperationalConductFacts) :
    operationalConductCompliant.expected f = .established ↔
      f.compliesWithLaw = .established ∧
      f.observesSocialMorality = .established ∧
      f.observesBusinessEthics = .established ∧
      f.actsInGoodFaith = .established ∧
      f.bearsSocialResponsibility = .established := by
  simp [operationalConductCompliant, FactStatus.all_eq_established_iff]

/-! ### 第 5 条：十二项法定职能 -/

/-- 第 5 条：农村集体经济组织依法代表成员集体行使所有权所履行的十二项职能。 -/
@[legal_model, legal_non_action] inductive CollectiveFunction where
  | contractRuralLand
  | handleHomesteadMatters
  | developProtectLandResources
  | manageCollectiveConstructionLand
  | operateCollectiveProperty
  | decideEnterpriseOwnershipChange
  | distributeCollectiveIncome
  | distributeLandCompensation
  | provideMemberServices
  | supportVillagersCommittee
  | supportOtherRuralOrganizations
  | otherFunctionsByLawOrCharter
  deriving DecidableEq, Repr

@[legal_model] def collectiveFunctions : LegalModel (List CollectiveFunction) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 5 "1"
       "农村集体经济组织依法代表成员集体行使所有权，履行下列职能："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 5 "1.1" "（一）发包农村土地；", .relatedProvision, "第1项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 5 "1.2" "（二）办理农村宅基地申请、使用事项；", .relatedProvision, "第2项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 5 "1.3" "（三）合理开发利用和保护耕地、林地、草地等土地资源并进行监督；", .relatedProvision, "第3项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 5 "1.4" "（四）使用集体经营性建设用地或者通过出让、出租等方式交由单位、个人使用；", .relatedProvision, "第4项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 5 "1.5" "（五）组织开展集体财产经营、管理；", .relatedProvision, "第5项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 5 "1.6" "（六）决定集体出资的企业所有权变动；", .relatedProvision, "第6项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 5 "1.7" "（七）分配、使用集体收益；", .relatedProvision, "第7项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 5 "1.8" "（八）分配、使用集体土地被征收征用的土地补偿费等；", .relatedProvision, "第8项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 5 "1.9" "（九）为成员的生产经营提供技术、信息等服务；", .relatedProvision, "第9项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 5 "1.10" "（十）支持和配合村民委员会在村党组织领导下开展村民自治；", .relatedProvision, "第10项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 5 "1.11" "（十一）支持农村其他经济组织、社会组织依法发挥作用；", .relatedProvision, "第11项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 5 "1.12" "（十二）法律法规和农村集体经济组织章程规定的其他职能。", .relatedProvision, "第12项"⟩]
     conclusion := "第5条逐项列举农村集体经济组织代表成员集体行使所有权的十二项职能，第12项为开放兜底。"
     scopeNote := "仅登记职能范围，具体行使须遵守第26、28、30条的内部决策权限分配。" },
   [.contractRuralLand, .handleHomesteadMatters, .developProtectLandResources,
    .manageCollectiveConstructionLand, .operateCollectiveProperty,
    .decideEnterpriseOwnershipChange, .distributeCollectiveIncome,
    .distributeLandCompensation, .provideMemberServices, .supportVillagersCommittee,
    .supportOtherRuralOrganizations, .otherFunctionsByLawOrCharter]⟩

@[legal_model] def collectiveFunctionsMapping :
    LegalModel.EnumerationMapping collectiveFunctions :=
  { entries := [
      ("发包农村土地", [.contractRuralLand]),
      ("办理农村宅基地申请、使用事项", [.handleHomesteadMatters]),
      ("合理开发利用和保护耕地、林地、草地等土地资源并进行监督", [.developProtectLandResources]),
      ("使用集体经营性建设用地或者通过出让、出租等方式交由单位、个人使用", [.manageCollectiveConstructionLand]),
      ("组织开展集体财产经营、管理", [.operateCollectiveProperty]),
      ("决定集体出资的企业所有权变动", [.decideEnterpriseOwnershipChange]),
      ("分配、使用集体收益", [.distributeCollectiveIncome]),
      ("分配、使用集体土地被征收征用的土地补偿费等", [.distributeLandCompensation]),
      ("为成员的生产经营提供技术、信息等服务", [.provideMemberServices]),
      ("支持和配合村民委员会在村党组织领导下开展村民自治", [.supportVillagersCommittee]),
      ("支持农村其他经济组织、社会组织依法发挥作用", [.supportOtherRuralOrganizations]),
      ("法律法规和农村集体经济组织章程规定的其他职能", [.otherFunctionsByLawOrCharter])] }

@[legal_model] def isStatutoryCollectiveFunction : LegalModel (CollectiveFunction → Bool) :=
  ⟨{ source := collectiveFunctions.reading.source
     methods := [.literal]
     conclusion := "第5条列明的全部十二项均属于法定职能清单。"
     scopeNote := "第12项的具体外延须由其他法律法规或经备案的章程另行核定。" },
   fun fn => collectiveFunctions.expected.contains fn⟩

theorem collectiveFunctions_complete (fn : CollectiveFunction) :
    isStatutoryCollectiveFunction.expected fn = true := by
  cases fn <;> decide

/-! ### 第 6 条：特别法人资格、不适用破产法与对外出资有限责任 -/

/-- 第 6 条第 1–3 款的法人状态与对外债务责任边界结果。 -/
@[legal_model] structure LegalPersonStatus where
  specialLegalPerson : FactStatus
  bankruptcyLawApplicable : Bool
  investedEntityLiabilityCapFen : Nat

/-- 第 6 条：登记取得特别法人资格；绝对不适用破产法律；对外出资设立公司、合作社等市场主体时以出资额为限承担责任（单位：分）。 -/
@[legal_model] def legalPersonAndLiability :
    LegalModel (FactStatus → Nat → Nat → LegalPersonStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 6 "1"
       "农村集体经济组织依照本法登记，取得特别法人资格，依法从事与其履行职能相适应的民事活动。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 6 "2"
          "农村集体经济组织不适用有关破产法律的规定。",
        .relatedProvision, "第6条第2款明定破产法绝对排除，与农民专业合作社法第55条形成制度区分。"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 6 "3"
          "农村集体经济组织可以依法出资设立或者参与设立公司、农民专业合作社等市场主体，以其出资为限对其设立或者参与设立的市场主体的债务承担责任。",
        .relatedProvision, "第6条第3款限定对外出资设立市场主体的债务责任上限为其出资额。"⟩]
     conclusion := "依法登记后取得特别法人资格；任何情形下均不适用破产法律；对所出资市场主体债务的责任上限为 min(所涉债务, 出资额)。"
     scopeNote := "金额单位为分。对外有限责任以依法出资设立公司、合作社等市场主体为前提，不包含违反第35条第2款第7项担任普通合伙人的情形。"
     externalFacts := ["是否依照本法完成登记、出资额（分）与所投市场主体债务额（分）。"] },
   fun registered contributionFen entityDebtFen =>
     { specialLegalPerson := registered
       bankruptcyLawApplicable := false
       investedEntityLiabilityCapFen := min entityDebtFen contributionFen }⟩

theorem art6_bankruptcy_always_excluded (reg : FactStatus) (contrib debt : Nat) :
    (legalPersonAndLiability.expected reg contrib debt).bankruptcyLawApplicable = false := rfl

theorem art6_invested_liability_bounded (reg : FactStatus) (contrib debt : Nat) :
    (legalPersonAndLiability.expected reg contrib debt).investedEntityLiabilityCapFen ≤ contrib ∧
    (legalPersonAndLiability.expected reg contrib debt).investedEntityLiabilityCapFen ≤ debt := by
  simp [legalPersonAndLiability]
  omega

theorem art6_specialLegalPerson_iff (reg : FactStatus) (contrib debt : Nat) :
    (legalPersonAndLiability.expected reg contrib debt).specialLegalPerson = .established ↔
      reg = .established := Iff.rfl

/-! ### 第 8 条：集体财产保护与妇女平等权益禁歧视 -/

/-- 第 8 条第 2 款列举的六类禁止对集体财产实施的侵害行为。 -/
@[legal_model, legal_non_action] inductive PropertyInfringement where
  | encroach
  | misappropriate
  | withhold
  | loot
  | privatelyDivide
  | destroy
  deriving DecidableEq, Repr

@[legal_model] def prohibitedPropertyActs : LegalModel (List PropertyInfringement) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 8 "2"
       "农村集体经济组织成员集体所有的财产受法律保护，任何组织和个人不得侵占、挪用、截留、哄抢、私分、破坏。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 8 "1"
          "国家保护农村集体经济组织及其成员的合法权益，任何组织和个人不得侵犯。",
        .relatedProvision, "第8条第1款总括保护组织与成员合法权益。"⟩]
     conclusion := "侵占、挪用、截留、哄抢、私分、破坏六类行为对一切组织与个人绝对禁止。"
     scopeNote := "仅识别第8条第2款明列侵害类型，民事返还、行政处罚或刑事责任另依相关条款判断。" },
   [.encroach, .misappropriate, .withhold, .loot, .privatelyDivide, .destroy]⟩

@[legal_model] def prohibitedPropertyActsMapping :
    LegalModel.EnumerationMapping prohibitedPropertyActs :=
  { entries := [
      ("侵占", [.encroach]),
      ("挪用", [.misappropriate]),
      ("截留", [.withhold]),
      ("哄抢", [.loot]),
      ("私分", [.privatelyDivide]),
      ("破坏", [.destroy])] }

/-- 第 8 条第 3 款列举的五类禁止侵害妇女权益的歧视性理由。 -/
@[legal_model, legal_non_action] inductive ProhibitedGenderPretext where
  | unmarried
  | married
  | divorced
  | widowed
  | noMaleInHousehold
  deriving DecidableEq, Repr

@[legal_model] def prohibitedGenderPretexts : LegalModel (List ProhibitedGenderPretext) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 8 "3"
       "妇女享有与男子平等的权利，不得以妇女未婚、结婚、离婚、丧偶、户无男性等为由，侵害妇女在农村集体经济组织中的各项权益。"
     methods := [.literal]
     conclusion := "未婚、结婚、离婚、丧偶、户无男性五类理由均不得作为限制或侵害妇女在农村集体经济组织中各项权益的依据。"
     scopeNote := "第8条第3款含“等”字开放列举，且涵盖组织中的“各项权益”（不限于成员身份确认阶段，参见第56条第2款对照）。" },
   [.unmarried, .married, .divorced, .widowed, .noMaleInHousehold]⟩

@[legal_model] def prohibitedGenderPretextsMapping :
    LegalModel.EnumerationMapping prohibitedGenderPretexts :=
  { entries := [
      ("未婚", [.unmarried]),
      ("结婚", [.married]),
      ("离婚", [.divorced]),
      ("丧偶", [.widowed]),
      ("户无男性", [.noMaleInHousehold])] }

/-- 第 8 条第 3 款：只要基于法定禁止歧视事由（任一列举事由或其他歧视性理由）对妇女在组织中的任一权益实施侵害，即构成违法侵害。 -/
@[legal_model] def violatesWomenEqualRights :
    LegalModel (Option ProhibitedGenderPretext → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := prohibitedGenderPretexts.reading.source
     methods := [.literal]
     conclusion := "在侵害妇女组织权益事实成立时，凡援引五类明列歧视理由之一或其他歧视性理由，均违反第8条第3款。"
     scopeNote := "不区分成员确认、收益分配或土地补偿费分配环节；非歧视性正当法定事由另核。"
     externalFacts := ["是否援引明列或兜底歧视理由、是否侵害妇女在农村集体经济组织中的权益。"] },
   fun listedPretext otherPretext infringesRight =>
     let pretextPresent := match listedPretext with
       | some p => FactStatus.ofBool (prohibitedGenderPretexts.expected.contains p)
       | none => otherPretext
     pretextPresent.and infringesRight⟩

theorem art8_listed_pretext_violates (p : ProhibitedGenderPretext) (other : FactStatus) :
    violatesWomenEqualRights.expected (some p) other .established = .established := by
  cases p <;> rfl

theorem art8_no_infringement_negated (p : Option ProhibitedGenderPretext) (other : FactStatus) :
    violatesWomenEqualRights.expected p other .negated = .negated := by
  cases p <;> simp [violatesWomenEqualRights, FactStatus.and]
  · cases other <;> rfl
  · rename_i x; cases x <;> rfl

/-! ### 第 9 条、第 10 条：国家扶持渠道与三级行政指导监督职权 -/

/-- 第 9 条第 1 款列举的六类国家扶持政策渠道。 -/
@[legal_model, legal_non_action] inductive NationalSupportChannel where
  | fiscal
  | tax
  | finance
  | land
  | talent
  | industrialPolicy
  deriving DecidableEq, Repr

@[legal_model] def nationalSupportChannels : LegalModel (List NationalSupportChannel) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 9 "1"
       "国家通过财政、税收、金融、土地、人才以及产业政策等扶持措施，促进农村集体经济组织发展，壮大新型农村集体经济。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 9 "2"
          "国家鼓励和支持机关、企事业单位、社会团体等组织和个人为农村集体经济组织提供帮助和服务。",
        .relatedProvision, "第9条第2款鼓励社会力量帮扶服务。"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 9 "3"
          "对发展农村集体经济组织事业做出突出贡献的组织和个人，按照国家规定给予表彰和奖励。",
        .relatedProvision, "第9条第3款规定突出贡献表彰奖励。"⟩]
     conclusion := "国家扶持措施涵盖财政、税收、金融、土地、人才和产业政策六大明列渠道及兜底措施。"
     scopeNote := "具体财政、税收、金融、用地、人才措施见第六章第49–55条。" },
   [.fiscal, .tax, .finance, .land, .talent, .industrialPolicy]⟩

@[legal_model] def nationalSupportChannelsMapping :
    LegalModel.EnumerationMapping nationalSupportChannels :=
  { entries := [
      ("财政", [.fiscal]),
      ("税收", [.tax]),
      ("金融", [.finance]),
      ("土地", [.land]),
      ("人才", [.talent]),
      ("产业政策", [.industrialPolicy])] }

/-- 第 9 条第 3 款：对发展农村集体经济组织事业作出突出贡献的组织和个人按国家规定给予表彰奖励。 -/
@[legal_model] def outstandingContributionAwardEligible :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 9 "3"
       "对发展农村集体经济组织事业做出突出贡献的组织和个人，按照国家规定给予表彰和奖励。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨nationalSupportChannels.reading.source, .relatedProvision, "第9条第1款国家扶持总纲。"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 9 "2"
          "国家鼓励和支持机关、企事业单位、社会团体等组织和个人为农村集体经济组织提供帮助和服务。",
        .relatedProvision, "第9条第2款覆盖组织与个人两类帮扶主体。"⟩]
     conclusion := "作出突出贡献且符合国家规定的表彰奖励条件时，可依法获得表彰和奖励。"
     scopeNote := "不自行限定“突出贡献”的量化标准，保留国家规定评定要件。"
     externalFacts := ["是否作出突出贡献、是否符合国家有关表彰奖励规定。"] },
   fun outstanding conformsToStateRules => outstanding.and conformsToStateRules⟩

theorem art9_award_iff (o s : FactStatus) :
    outstandingContributionAwardEligible.expected o s = .established ↔
      o = .established ∧ s = .established :=
  FactStatus.and_eq_established_iff o s

/-- 第 10 条：三级农业农村主管与基层政府监督指导主体。 -/
@[legal_model, legal_non_action] inductive SupervisoryOrganLevel where
  | stateCouncilAgriRural
  | countyAndAboveAgriRural
  | townshipOrStreet
  deriving DecidableEq, Repr

@[legal_model] def supervisoryOrganLevels : LegalModel (List SupervisoryOrganLevel) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 10 "1"
       "国务院农业农村主管部门负责指导全国农村集体经济组织的建设和发展。国务院其他有关部门在各自职责范围内负责有关的工作。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 10 "2"
          "县级以上地方人民政府农业农村主管部门负责本行政区域内农村集体经济组织的登记管理、运行监督指导以及承包地、宅基地等集体财产管理和产权流转交易等的监督指导。县级以上地方人民政府其他有关部门在各自职责范围内负责有关的工作。",
        .relatedProvision, "第10条第2款规定县级以上地方农业农村主管部门的登记管理与监督指导职责。"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 10 "3"
          "乡镇人民政府、街道办事处负责本行政区域内农村集体经济组织的监督管理等。",
        .relatedProvision, "第10条第3款规定乡镇政府、街道办事处的日常监督管理职责。"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 10 "4"
          "县级以上人民政府农业农村主管部门应当会同有关部门加强对农村集体经济组织工作的综合协调，指导、协调、扶持、推动农村集体经济组织的建设和发展。",
        .relatedProvision, "第10条第4款规定综合协调职责。"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 10 "5"
          "地方各级人民政府和县级以上人民政府农业农村主管部门应当采取措施，建立健全集体财产监督管理服务体系，加强基层队伍建设，配备与集体财产监督管理工作相适应的专业人员。",
        .relatedProvision, "第10条第5款规定监督管理服务体系与专业人员配备义务。"⟩]
     conclusion := "第10条划分国务院农业农村部门全国指导、县级以上地方农业农村部门登记与产权监督指导、乡镇政府/街道办事处本辖区监督管理三级职权。"
     scopeNote := "其他有关部门在各自职责范围内的工作由单行法另行确定。" },
   [.stateCouncilAgriRural, .countyAndAboveAgriRural, .townshipOrStreet]⟩

@[legal_model] def supervisoryOrganLevelsMapping :
    LegalModel.EnumerationMapping supervisoryOrganLevels :=
  { entries := [
      ("国务院农业农村主管部门", [.stateCouncilAgriRural]),
      ("县级以上地方人民政府农业农村主管部门", [.countyAndAboveAgriRural]),
      ("乡镇人民政府、街道办事处", [.townshipOrStreet])] }

/-- 第 10 条第 2 款：登记管理与产权流转交易监督指导专属于县级以上地方人民政府农业农村主管部门，乡镇政府与街道办事处不具备设立登记职权。 -/
@[legal_model] def hasRegistrationCompetence : LegalModel (SupervisoryOrganLevel → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 10 "2"
       "县级以上地方人民政府农业农村主管部门负责本行政区域内农村集体经济组织的登记管理、运行监督指导以及承包地、宅基地等集体财产管理和产权流转交易等的监督指导。县级以上地方人民政府其他有关部门在各自职责范围内负责有关的工作。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 10 "3"
          "乡镇人民政府、街道办事处负责本行政区域内农村集体经济组织的监督管理等。",
        .relatedProvision, "乡镇政府与街道办事处负责本行政区域监督管理，非登记发证机关。"⟩]
     conclusion := "仅县级以上地方人民政府农业农村主管部门依法负责本行政区域内的登记管理职权。"
     scopeNote := "国务院农业农村主管部门负责全国指导与制定登记办法（第22条第2款），不直接办理地方登记。" },
   fun lvl => match lvl with
     | .countyAndAboveAgriRural => true
     | .stateCouncilAgriRural | .townshipOrStreet => false⟩

theorem art10_registration_competence_unique (lvl : SupervisoryOrganLevel) :
    hasRegistrationCompetence.expected lvl = true ↔ lvl = .countyAndAboveAgriRural := by
  cases lvl <;> decide

/-! ## 第二章 成员权利与义务（第 13–14 条） -/

/-- 第 13 条：农村集体经济组织成员享有的十项法定权利。 -/
@[legal_model, legal_non_action] inductive MemberRight where
  | electAndBeElected
  | attendAndVote
  | inspectAndCopyRecords
  | superviseOperationsAndIncome
  | contractCollectiveLand
  | applyForHomestead
  | shareCollectiveIncome
  | shareLandCompensation
  | enjoyServicesAndWelfare
  | otherRightsByLawOrCharter
  deriving DecidableEq, Repr

@[legal_model] def memberRights : LegalModel (List MemberRight) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 13 "1"
       "农村集体经济组织成员享有下列权利："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 13 "1.1"
          "（一）依照法律法规和农村集体经济组织章程选举和被选举为成员代表、理事会成员、监事会成员或者监事；",
        .relatedProvision, "第1项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 13 "1.2"
          "（二）依照法律法规和农村集体经济组织章程参加成员大会、成员代表大会，参与表决决定农村集体经济组织重大事项和重要事务；",
        .relatedProvision, "第2项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 13 "1.3"
          "（三）查阅、复制农村集体经济组织财务会计报告、会议记录等资料，了解有关情况；",
        .relatedProvision, "第3项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 13 "1.4"
          "（四）监督农村集体经济组织的生产经营管理活动和集体收益的分配、使用，并提出意见和建议；",
        .relatedProvision, "第4项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 13 "1.5"
          "（五）依法承包农村集体经济组织发包的农村土地；",
        .relatedProvision, "第5项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 13 "1.6"
          "（六）依法申请取得宅基地使用权；",
        .relatedProvision, "第6项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 13 "1.7"
          "（七）参与分配集体收益；",
        .relatedProvision, "第7项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 13 "1.8"
          "（八）集体土地被征收征用时参与分配土地补偿费等；",
        .relatedProvision, "第8项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 13 "1.9"
          "（九）享受农村集体经济组织提供的服务和福利；",
        .relatedProvision, "第9项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 13 "1.10"
          "（十）法律法规和农村集体经济组织章程规定的其他权利。",
        .relatedProvision, "第10项"⟩]
     conclusion := "成员享有涵盖民主治理、知情监督、承包与宅基地、收益与土地补偿分配及服务福利在内的十项法定权利。"
     scopeNote := "成员大会表决权还受第26条第1款完全民事行为能力要件约束；第10项由其他法律法规与章程另定。" },
   [.electAndBeElected, .attendAndVote, .inspectAndCopyRecords,
    .superviseOperationsAndIncome, .contractCollectiveLand, .applyForHomestead,
    .shareCollectiveIncome, .shareLandCompensation, .enjoyServicesAndWelfare,
    .otherRightsByLawOrCharter]⟩

@[legal_model] def memberRightsMapping : LegalModel.EnumerationMapping memberRights :=
  { entries := [
      ("选举和被选举为成员代表、理事会成员、监事会成员或者监事", [.electAndBeElected]),
      ("参加成员大会、成员代表大会，参与表决决定农村集体经济组织重大事项和重要事务", [.attendAndVote]),
      ("查阅、复制农村集体经济组织财务会计报告、会议记录等资料，了解有关情况", [.inspectAndCopyRecords]),
      ("监督农村集体经济组织的生产经营管理活动和集体收益的分配、使用，并提出意见和建议", [.superviseOperationsAndIncome]),
      ("依法承包农村集体经济组织发包的农村土地", [.contractCollectiveLand]),
      ("依法申请取得宅基地使用权", [.applyForHomestead]),
      ("参与分配集体收益", [.shareCollectiveIncome]),
      ("集体土地被征收征用时参与分配土地补偿费等", [.shareLandCompensation]),
      ("享受农村集体经济组织提供的服务和福利", [.enjoyServicesAndWelfare]),
      ("法律法规和农村集体经济组织章程规定的其他权利", [.otherRightsByLawOrCharter])] }

/-- 第 13 条与第 15 条体系对照：成员权中仅第 7、9、10 项可依第 15 条经四分之三以上同意授予符合条件的非成员，
其余七项核心身份权（选举、表决、查阅复制、监督、承包土地、申请宅基地、土地补偿费分配）专属于正式成员。 -/
@[legal_model] def extendableToNonMemberByArt15 : LegalModel (MemberRight → Bool) :=
  ⟨{ source := memberRights.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 15 "1"
          "非农村集体经济组织成员长期在农村集体经济组织工作，对集体做出贡献的，经农村集体经济组织成员大会全体成员四分之三以上同意，可以享有本法第十三条第七项、第九项、第十项规定的权利。",
        .relatedProvision, "第15条将非成员可获授权利严格限定于第13条第7、9、10项。"⟩]
     conclusion := "只有参与分配集体收益、享受服务和福利以及法律法规与章程规定的其他权利可依第15条授予非成员，其余七项核心成员权不可转授。"
     scopeNote := "仅判定可授予权利清单，不替代第15条长期工作、贡献及四分之三表决要件。" },
   fun r => match r with
     | .shareCollectiveIncome | .enjoyServicesAndWelfare | .otherRightsByLawOrCharter => true
     | _ => false⟩

theorem art13_art15_core_member_rights_exclusive :
    extendableToNonMemberByArt15.expected .shareCollectiveIncome = true ∧
    extendableToNonMemberByArt15.expected .enjoyServicesAndWelfare = true ∧
    extendableToNonMemberByArt15.expected .otherRightsByLawOrCharter = true ∧
    extendableToNonMemberByArt15.expected .electAndBeElected = false ∧
    extendableToNonMemberByArt15.expected .attendAndVote = false ∧
    extendableToNonMemberByArt15.expected .contractCollectiveLand = false ∧
    extendableToNonMemberByArt15.expected .applyForHomestead = false ∧
    extendableToNonMemberByArt15.expected .shareLandCompensation = false := by
  decide

/-- 第 14 条：农村集体经济组织成员须履行的六项法定义务。 -/
@[legal_model, legal_non_action] inductive MemberDuty where
  | obeyLawAndCharter
  | executeLawfulDecisions
  | safeguardOrgInterests
  | rationallyUseProtectResources
  | participateSupportActivities
  | otherDutiesByLawOrCharter
  deriving DecidableEq, Repr

@[legal_model] def memberDuties : LegalModel (List MemberDuty) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 14 "1"
       "农村集体经济组织成员履行下列义务："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 14 "1.1"
          "（一）遵守法律法规和农村集体经济组织章程；", .relatedProvision, "第1项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 14 "1.2"
          "（二）执行农村集体经济组织依照法律法规和农村集体经济组织章程作出的决定；", .relatedProvision, "第2项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 14 "1.3"
          "（三）维护农村集体经济组织合法权益；", .relatedProvision, "第3项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 14 "1.4"
          "（四）合理利用和保护集体土地等资源；", .relatedProvision, "第4项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 14 "1.5"
          "（五）参与、支持农村集体经济组织的生产经营管理活动和公益活动；", .relatedProvision, "第5项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 14 "1.6"
          "（六）法律法规和农村集体经济组织章程规定的其他义务。", .relatedProvision, "第6项"⟩]
     conclusion := "成员须履行遵守法律章程、执行依法依章作出的决定、维护权益、合理利用保护资源、参与支持经营公益活动及其他法定义务共六项。"
     scopeNote := "第2项明确以“依照法律法规和农村集体经济组织章程作出”为前提，违法决定不在成员强制执行义务范围内（参见第57、61条）。" },
   [.obeyLawAndCharter, .executeLawfulDecisions, .safeguardOrgInterests,
    .rationallyUseProtectResources, .participateSupportActivities, .otherDutiesByLawOrCharter]⟩

@[legal_model] def memberDutiesMapping : LegalModel.EnumerationMapping memberDuties :=
  { entries := [
      ("遵守法律法规和农村集体经济组织章程", [.obeyLawAndCharter]),
      ("执行农村集体经济组织依照法律法规和农村集体经济组织章程作出的决定", [.executeLawfulDecisions]),
      ("维护农村集体经济组织合法权益", [.safeguardOrgInterests]),
      ("合理利用和保护集体土地等资源", [.rationallyUseProtectResources]),
      ("参与、支持农村集体经济组织的生产经营管理活动和公益活动", [.participateSupportActivities]),
      ("法律法规和农村集体经济组织章程规定的其他义务", [.otherDutiesByLawOrCharter])] }

/-- 第 14 条第 2 项：成员对组织决定的执行义务以该决定依照法律法规和章程作出为前提。 -/
@[legal_model] def boundToExecuteDecision : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 14 "1.2"
       "（二）执行农村集体经济组织依照法律法规和农村集体经济组织章程作出的决定；"
     methods := [.literal, .systematic]
     supporting := [⟨memberDuties.reading.source, .relatedProvision, "第14条项首"⟩]
     conclusion := "仅在成员身份确立且决定依法依章作出时，成员负有本项执行义务。"
     scopeNote := "决定涉嫌违法侵害成员权益时，成员可依第57条请求法院撤销或依第61条提请行政责令改正。"
     externalFacts := ["主体是否为本组织成员、该决定是否依照法律法规和章程作出。"] },
   fun isMember decisionLawful => isMember.and decisionLawful⟩

theorem art14_unlawful_decision_no_duty (isMember : FactStatus) :
    boundToExecuteDecision.expected isMember .negated = .negated := by
  cases isMember <;> rfl

theorem art14_duty_iff (m l : FactStatus) :
    boundToExecuteDecision.expected m l = .established ↔
      m = .established ∧ l = .established :=
  FactStatus.and_eq_established_iff m l

/-! ## 第三章 名称、住所与变更注销登记（第 21、25 条） -/

/-- 第 21 条第 1 款：名称中可标明的八类所在行政区划或基层区域层级。 -/
@[legal_model, legal_non_action] inductive NameDivisionTag where
  | county
  | nonDistrictedCity
  | municipalDistrict
  | township
  | ethnicTownship
  | town
  | village
  | group
  deriving DecidableEq, Repr

@[legal_model] def nameDivisionTags : LegalModel (List NameDivisionTag) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 21 "1"
       "农村集体经济组织的名称中应当标明“集体经济组织”字样，以及所在县、不设区的市、市辖区、乡、民族乡、镇、村或者组的名称。"
     methods := [.literal]
     conclusion := "法定名称须标明“集体经济组织”字样，并标明八类所在区域名称之一。"
     scopeNote := "仅核对第21条第1款必备字样与区域标识，不核查重名或字号禁用规则；既有登记名称适用第65条过渡规则。" },
   [.county, .nonDistrictedCity, .municipalDistrict, .township,
    .ethnicTownship, .town, .village, .group]⟩

@[legal_model] def nameDivisionTagsMapping : LegalModel.EnumerationMapping nameDivisionTags :=
  { entries := [
      ("县", [.county]),
      ("不设区的市", [.nonDistrictedCity]),
      ("市辖区", [.municipalDistrict]),
      ("乡", [.township]),
      ("民族乡", [.ethnicTownship]),
      ("镇", [.town]),
      ("村", [.village]),
      ("组", [.group])] }

/-- 第 21 条第 1–2 款：名称与住所合规性检查。 -/
@[legal_model] structure NameAndDomicileFacts where
  hasStatutoryKeyword : FactStatus
  divisionTag : Option NameDivisionTag
  domicileIsPrincipalOffice : FactStatus

@[legal_model] def nameAndDomicileCompliant :
    LegalModel (NameAndDomicileFacts → FactStatus) :=
  ⟨{ source := nameDivisionTags.reading.source
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 21 "2"
          "农村集体经济组织以其主要办事机构所在地为住所。",
        .relatedProvision, "第21条第2款界定法定住所为主要办事机构所在地。"⟩]
     conclusion := "名称须同时包含“集体经济组织”字样与所在区域名称，且以主要办事机构所在地作为法定住所。"
     scopeNote := "区域标签未核定时保留未定；本条不替代第65条对本法施行前既有名称有效期的过渡保护。"
     externalFacts := ["名称是否标明“集体经济组织”字样、所在区域名称类别、登记住所是否为主要办事机构所在地。"] },
   fun f =>
     let divStatus := match f.divisionTag with
       | some tag => FactStatus.ofBool (nameDivisionTags.expected.contains tag)
       | none => .undetermined
     FactStatus.all [f.hasStatutoryKeyword, divStatus, f.domicileIsPrincipalOffice]⟩

theorem art21_name_and_domicile_iff (f : NameAndDomicileFacts) :
    nameAndDomicileCompliant.expected f = .established ↔
      f.hasStatutoryKeyword = .established ∧
      f.divisionTag.isSome = true ∧
      f.domicileIsPrincipalOffice = .established := by
  cases ht : f.divisionTag with
  | none =>
    simp [nameAndDomicileCompliant, ht, FactStatus.all_eq_established_iff]
  | some t =>
    cases t <;> simp [nameAndDomicileCompliant, ht, nameDivisionTags,
      FactStatus.all_eq_established_iff, FactStatus.ofBool]

/-- 第 25 条：变更登记触发与注销登记终止结果。 -/
@[legal_model] structure RegistrationLifecycleOutput where
  mustFileChangeRegistration : FactStatus
  orgTerminated : FactStatus

/-- 第 25 条第 1–2 款：合并、分立或登记事项变动触发变更登记义务；因合并、分立等解散的，依法办理注销登记后方终止。 -/
@[legal_model] def registrationLifecycle :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RegistrationLifecycleOutput) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 25 "1"
       "农村集体经济组织合并、分立或者登记事项变动的，应当办理变更登记。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 25 "2"
          "农村集体经济组织因合并、分立等原因需要解散的，依法办理注销登记后终止。",
        .relatedProvision, "第25条第2款明定注销登记为法人终止的法定节点。"⟩]
     conclusion := "发生合并、分立或登记事项变动任一情形即须办理变更登记；需要解散的组织须依法完成注销登记后方告终止，仅有解散事由尚不终止。"
     scopeNote := "仅核第25条登记触发与终止节点，不替代第23、24条合并分立报批及债权人通知程序。"
     externalFacts := ["是否发生合并、分立、登记事项变动；是否存在解散事由及是否已依法办理注销登记。"] },
   fun merged divided itemChanged dissolutionRequired deregistered =>
     { mustFileChangeRegistration := (merged.or divided).or itemChanged
       orgTerminated := dissolutionRequired.and deregistered }⟩

theorem art25_change_registration_iff (m d i s r : FactStatus) :
    (registrationLifecycle.expected m d i s r).mustFileChangeRegistration = .established ↔
      m = .established ∨ d = .established ∨ i = .established := by
  simp only [registrationLifecycle, or_eq_established_iff, or_assoc]

theorem art25_deregistration_required_for_termination (m d i s : FactStatus) :
    (registrationLifecycle.expected m d i s .negated).orgTerminated = .negated ∧
    (registrationLifecycle.expected m d i .established .established).orgTerminated = .established := by
  unfold registrationLifecycle
  dsimp only
  cases s <;> decide

/-! ### 匿名纯内核回归例 -/

example :
    qualifiesAsCollectiveOrg.expected ⟨.established, .established, .established, some .village⟩ = .established ∧
    qualifiesAsCollectiveOrg.expected ⟨.established, .established, .established, none⟩ = .undetermined ∧
    (legalPersonAndLiability.expected .established 100_000_000 250_000_000).investedEntityLiabilityCapFen = 100_000_000 ∧
    (legalPersonAndLiability.expected .established 100_000_000 250_000_000).bankruptcyLawApplicable = false ∧
    nameAndDomicileCompliant.expected ⟨.established, some .village, .established⟩ = .established ∧
    nameAndDomicileCompliant.expected ⟨.negated, some .village, .established⟩ = .negated := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem qualifiesAsCollectiveOrg_negated_iff (f : OrgDefinitionFacts) :
    qualifiesAsCollectiveOrg.expected f = .negated ↔
      f.collectiveLandBasis = .negated ∨
      f.representsCollectiveOwnership = .negated ∨
      f.dualTierOperatingSystem = .negated := by
  cases ht : f.tier with
  | none =>
    simp [qualifiesAsCollectiveOrg, ht, FactStatus.all, FactStatus.and_eq_negated_iff]
  | some t =>
    cases t <;>
      simp [qualifiesAsCollectiveOrg, orgTiers, ht, FactStatus.all,
        FactStatus.and_eq_negated_iff, FactStatus.ofBool]

theorem legislativePurposeCompliance_negated_iff (a b c : FactStatus) :
    legislativePurposeCompliance.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  simp [legislativePurposeCompliance, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem governanceRolePositioning_negated_iff (a b c : FactStatus) :
    governanceRolePositioning.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  simp [governanceRolePositioning, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem adheresToAllPrinciples_negated_iff (check : StatutoryPrinciple → FactStatus) :
    adheresToAllPrinciples.expected check = .negated ↔
      ∃ p ∈ statutoryPrinciples.expected, check p = .negated := by
  simp [adheresToAllPrinciples, FactStatus.all_eq_negated_iff]

theorem operationalConductCompliant_negated_iff (f : OperationalConductFacts) :
    operationalConductCompliant.expected f = .negated ↔
      f.compliesWithLaw = .negated ∨
      f.observesSocialMorality = .negated ∨
      f.observesBusinessEthics = .negated ∨
      f.actsInGoodFaith = .negated ∨
      f.bearsSocialResponsibility = .negated := by
  simp [operationalConductCompliant, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art6_specialLegalPerson_eq (reg : FactStatus) (contrib debt : Nat) :
    (legalPersonAndLiability.expected reg contrib debt).specialLegalPerson = reg :=
  rfl

theorem art8_violatesWomenEqualRights_tristate_iff
    (p : Option ProhibitedGenderPretext) (other inf : FactStatus) :
    (violatesWomenEqualRights.expected p other inf = .established ↔
      (p.isSome = true ∨ other = .established) ∧ inf = .established) ∧
    (violatesWomenEqualRights.expected p other inf = .negated ↔
      (p = none ∧ other = .negated) ∨ inf = .negated) := by
  cases p with
  | none =>
    simp [violatesWomenEqualRights, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]
  | some pr =>
    cases pr <;>
      simp [violatesWomenEqualRights, prohibitedGenderPretexts, FactStatus.ofBool,
        FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art9_award_negated_iff (o s : FactStatus) :
    outstandingContributionAwardEligible.expected o s = .negated ↔
      o = .negated ∨ s = .negated := by
  simp [outstandingContributionAwardEligible, FactStatus.and_eq_negated_iff]

theorem art14_duty_negated_iff (m l : FactStatus) :
    boundToExecuteDecision.expected m l = .negated ↔
      m = .negated ∨ l = .negated := by
  simp [boundToExecuteDecision, FactStatus.and_eq_negated_iff]

theorem art21_name_and_domicile_negated_iff (f : NameAndDomicileFacts) :
    nameAndDomicileCompliant.expected f = .negated ↔
      f.hasStatutoryKeyword = .negated ∨ f.domicileIsPrincipalOffice = .negated := by
  cases hd : f.divisionTag with
  | none =>
    simp [nameAndDomicileCompliant, hd, FactStatus.all, FactStatus.and_eq_negated_iff]
  | some tag =>
    cases tag <;>
      simp [nameAndDomicileCompliant, nameDivisionTags, hd, FactStatus.all,
        FactStatus.and_eq_negated_iff, FactStatus.ofBool]

theorem art25_registrationLifecycle_tristate_iff (m d i s r : FactStatus) :
    ((registrationLifecycle.expected m d i s r).mustFileChangeRegistration = .negated ↔
      m = .negated ∧ d = .negated ∧ i = .negated) ∧
    ((registrationLifecycle.expected m d i s r).orgTerminated = .established ↔
      s = .established ∧ r = .established) ∧
    ((registrationLifecycle.expected m d i s r).orgTerminated = .negated ↔
      s = .negated ∨ r = .negated) := by
  simp [registrationLifecycle, FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, and_assoc]

end CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CollectiveFoundationAndMembers
