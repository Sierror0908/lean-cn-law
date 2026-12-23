import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 赡养中的照料、住房、财产和协议监督
《中华人民共和国老年人权益保障法》2018-12-29 第三次修正并施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_3c63a2ea4deb48c3810cfe7390a591e8.html
-/

namespace CnLaw.Semantics.Social.ElderSupport.HousingAndPerformance
open CnLaw CnLaw.Organization

/- 对象为第2条规定的老年人。每次只核一名相对人与一项财产或一份协议。 -/

@[legal_auxiliary "提取三值析取成立条件供身份及财产判断共用"]
private theorem orTrue (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model] structure Relation where
  child : FactStatus
  otherStatutorySupporter : FactStatus
  otherRelative : FactStatus
  spouseOfSupporter : FactStatus

@[legal_model] structure Roles where
  supporter : FactStatus
  mustAssist : FactStatus
  family : FactStatus

@[legal_model] def roles : LegalModel (Relation → Roles) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 14, "2"⟩,
        "赡养人是指老年人的子女以及其他依法负有赡养义务的人。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_012", "2018-12-29", 14, "3"⟩,
        "赡养人的配偶应当协助赡养人履行赡养义务。"⟩, .relatedProvision, "配偶的协助义务单列。"⟩,
       ⟨⟨⟨.registered "cn_06_012", "2018-12-29", 16, "2"⟩,
        "老年人自有的或者承租的住房，子女或者其他亲属不得侵占，不得擅自改变产权关系或者租赁关系。"⟩, .relatedProvision, "住房禁止以子女或者其他亲属为主体。"⟩]
     conclusion := "子女或其他法定赡养人进入赡养人范围，赡养人的配偶承担协助义务。另核亲属范围。"
     scopeNote := "按第2条年满六十周岁的公民核对，只识别身份，不推定履行能力。"
     externalFacts := ["子女关系、其他依法负有赡养义务的依据、其他亲属关系、是否为赡养人的配偶。"] },
   fun r => ⟨r.child.or r.otherStatutorySupporter, r.spouseOfSupporter, r.child.or r.otherRelative⟩⟩

theorem supporter_iff (r : Relation) :
    (roles.expected r).supporter = .established ↔
      r.child = .established ∨ r.otherStatutorySupporter = .established := orTrue _ _

theorem spouse_only (k : FactStatus) :
    roles.expected ⟨.negated, .negated, k, .established⟩ = ⟨.negated, .established, k⟩ := by
  cases k <;> rfl

@[legal_model] def personalCare :
    LegalModel (Relation → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 15, "2"⟩,
        "对生活不能自理的老年人，赡养人应当承担照料责任；不能亲自照料的，可以按照老年人的意愿委托他人或者养老机构等照料。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨roles.reading.source, .relatedProvision, "确定照料责任主体。"⟩]
     conclusion := "不能自理触发赡养人的照料责任。不能亲自照料时，符合老人意愿的委托方案才满足本款明示路径。"
     scopeNote := "分别输出照料责任和特定方案的委托许可，不判断其他委托依据，也不把许可当成履行。"
     externalFacts := ["身份、不能自理、不能亲自照料、方案符合本人意愿各自核定。"] },
   fun r dependent unable wishes =>
     let care := (roles.expected r).supporter.and dependent
     (care, care.and (unable.and wishes))⟩

theorem delegation_iff (r : Relation) (d u w : FactStatus) :
    (personalCare.expected r d u w).2 = .established ↔
      (((r.child = .established ∨ r.otherStatutorySupporter = .established) ∧
       d = .established) ∧ u = .established ∧ w = .established) := by
  simp only [personalCare, FactStatus.and_eq_established_iff, supporter_iff]

theorem no_consent_to_arrangement (r : Relation) (h : (roles.expected r).supporter = .established)
    (u : FactStatus) :
    personalCare.expected r .established u .negated = (.established, .negated) := by
  simp only [personalCare, h]
  cases u <;> rfl

@[legal_model] structure Home where
  owned : FactStatus
  rented : FactStatus
  occupiedWrongfully : FactStatus
  titleChangedWithoutAuthority : FactStatus
  leaseChangedWithoutAuthority : FactStatus

@[legal_model] def housing : LegalModel (Relation → Home → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 16, "3"⟩,
        "老年人自有的住房，赡养人有维修的义务。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨roles.reading.source, .relatedProvision, "维修义务的主体。"⟩,
       ⟨⟨⟨.registered "cn_06_012", "2018-12-29", 16, "2"⟩,
        "老年人自有的或者承租的住房，子女或者其他亲属不得侵占，不得擅自改变产权关系或者租赁关系。"⟩, .relatedProvision, "对照亲属不得侵占或擅改关系的房屋范围。"⟩]
     conclusion := "维修看赡养人和自有住房。另核子女或其他亲属对自有、承租住房的侵占或擅自改变产权、租赁关系行为。"
     scopeNote := "输出本条维修义务与侵害命中。承租房其他维修责任及第1款居住安排另查。"
     externalFacts := ["同一住房的所有、承租、侵占事实和两类未经授权变更分别查明。"] },
   fun r h =>
     let acts := h.occupiedWrongfully.or (h.titleChangedWithoutAuthority.or h.leaseChangedWithoutAuthority)
     ((roles.expected r).supporter.and h.owned,
      (roles.expected r).family.and ((h.owned.or h.rented).and acts))⟩

theorem repair_iff (r : Relation) (h : Home) :
    (housing.expected r h).1 = .established ↔
      (r.child = .established ∨ r.otherStatutorySupporter = .established) ∧
      h.owned = .established := by
  simp only [housing, FactStatus.and_eq_established_iff, supporter_iff]

theorem housing_violation_iff (r : Relation) (h : Home) :
    (housing.expected r h).2 = .established ↔
      (r.child = .established ∨ r.otherRelative = .established) ∧
      (h.owned = .established ∨ h.rented = .established) ∧
      (h.occupiedWrongfully = .established ∨ h.titleChangedWithoutAuthority = .established ∨
       h.leaseChangedWithoutAuthority = .established) := by
  simp only [housing, roles, FactStatus.and_eq_established_iff, orTrue]

theorem rented_only (s p t : FactStatus) :
    housing.expected ⟨.established, s, .undetermined, .negated⟩
      ⟨.negated, .established, p, t, .established⟩ = (.negated, .established) := by
  cases p <;> cases t <;> rfl

theorem ownership_unresolved (s : FactStatus) :
    housing.expected ⟨.established, s, .negated, .negated⟩
      ⟨.undetermined, .established, .established, .negated, .negated⟩ =
        (.undetermined, .established) := rfl

@[legal_model] structure AssetFacts where
  inheritanceDue : FactStatus
  giftDue : FactStatus
  misappropriate : FactStatus
  seize : FactStatus
  transfer : FactStatus
  conceal : FactStatus
  damage : FactStatus

@[legal_model] def incoming : LegalModel (Relation → AssetFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 22, "2"⟩,
        "老年人有依法继承父母、配偶、子女或者其他亲属遗产的权利，有接受赠与的权利。子女或者其他亲属不得侵占、抢夺、转移、隐匿或者损毁应当由老年人继承或者接受赠与的财产。"⟩
     methods := [.literal]
     conclusion := "核对亲属侵害应由老人继承或接受赠与的财产。任一列明行为均可命中，无须五者齐备。"
     scopeNote := "仅核第2款禁止行为。第1款既有财产权和第3款遗嘱必要份额另查。"
     externalFacts := ["分别认定亲属身份、继承或受赠权属及针对该财产的五种行为。"] },
   fun r a => (roles.expected r).family.and ((a.inheritanceDue.or a.giftDue).and
     (a.misappropriate.or (a.seize.or (a.transfer.or (a.conceal.or a.damage)))))⟩

theorem asset_iff (r : Relation) (a : AssetFacts) :
    incoming.expected r a = .established ↔
      (r.child = .established ∨ r.otherRelative = .established) ∧
      (a.inheritanceDue = .established ∨ a.giftDue = .established) ∧
      (a.misappropriate = .established ∨ a.seize = .established ∨ a.transfer = .established ∨
       a.conceal = .established ∨ a.damage = .established) := by
  simp only [incoming, roles, FactStatus.and_eq_established_iff, orTrue]

theorem relative_conceals_gift (d : FactStatus) :
    incoming.expected ⟨.negated, .negated, .established, .negated⟩
      ⟨.negated, d, .negated, .negated, .negated, .established, .negated⟩ = d := by
  cases d <;> rfl

@[legal_model] structure Observer where
  grassrootsAutonomy : FactStatus
  elderOrganization : FactStatus
  supporterUnit : FactStatus

@[legal_model] def supervision : LegalModel (Observer → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 20, "2"⟩,
        "基层群众性自治组织、老年人组织或者赡养人所在单位监督协议的履行。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_012", "2018-12-29", 20, "1"⟩,
        "经老年人同意，赡养人之间可以就履行赡养义务签订协议。赡养协议的内容不得违反法律的规定和老年人的意愿。"⟩, .relatedProvision, "本款监督所涉协议及其内容要求。"⟩]
     conclusion := "有可供监督履行的赡养协议时，基层群众性自治组织、老年人组织或赡养人所在单位进入监督范围。"
     scopeNote := "对同一协议核对主体是否列明。不推定已经履行、已经违约或已有监督行为。"
     externalFacts := ["三类组织身份，是否存在第1款所述可监督履行的协议。"] },
   fun o agreement => agreement.and
     (o.grassrootsAutonomy.or (o.elderOrganization.or o.supporterUnit))⟩

@[legal_model] def urge : LegalModel (Observer → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_012", "2018-12-29", 24, "1"⟩,
        "赡养人、扶养人不履行赡养、扶养义务的，基层群众性自治组织、老年人组织或者赡养人、扶养人所在单位应当督促其履行。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨supervision.reading.source, .relatedProvision, "区分协议监督与不履行时的督促。"⟩]
     conclusion := "赡养人不履行时，所列组织负督促义务，无须先证成存在协议。"
     scopeNote := "仅核赡养分支。扶养人及其所在单位另核，不将二者合并。"
     externalFacts := ["对应组织身份、赡养义务及其不履行。"] },
   fun o failed => failed.and
     (o.grassrootsAutonomy.or (o.elderOrganization.or o.supporterUnit))⟩

theorem supervisor_iff (o : Observer) (a : FactStatus) :
    supervision.expected o a = .established ↔ a = .established ∧
      (o.grassrootsAutonomy = .established ∨ o.elderOrganization = .established ∨
       o.supporterUnit = .established) := by
  simp only [supervision, FactStatus.and_eq_established_iff, orTrue]

theorem urge_iff (o : Observer) (f : FactStatus) :
    urge.expected o f = .established ↔ f = .established ∧
      (o.grassrootsAutonomy = .established ∨ o.elderOrganization = .established ∨
       o.supporterUnit = .established) := by
  simp only [urge, FactStatus.and_eq_established_iff, orTrue]

theorem independent_triggers (a f g u : FactStatus) :
    let o : Observer := ⟨g, .established, u⟩
    supervision.expected o a = a ∧ urge.expected o f = f := by
  cases g <;> cases a <;> cases f <;> exact ⟨rfl, rfl⟩

example : urge.expected ⟨.negated, .negated, .established⟩ .established = .established ∧
    supervision.expected ⟨.negated, .negated, .established⟩ .negated = .negated := by decide

/-! ## NormVerify 逐条原文—规则机器对照投影（第14、15、16、20、22、24条） -/

@[legal_model, legal_non_action] inductive ElderSupportRuleClause where
  | art14p1SupportObligations
  | art14p2SupporterDefinition
  | art14p3SpouseAssistance
  | art15p1MedicalCareAndExpenses
  | art15p2CareResponsibility
  | art15p2DelegatedCarePermission
  | art16p1ArrangeHousingDuty
  | art16p1ForbidInferiorHousing
  | art16p2ForbidHousingInterference
  | art16p3OwnHousingRepairDuty
  | art20p1SupportAgreementPermission
  | art20p1AgreementContentBar
  | art20p2SupervisePerformance
  | art22p1PersonalPropertyRights
  | art22p1ForbidPropertyInfringement
  | art22p2InheritanceAndGiftRights
  | art22p2ForbidAssetInterference
  | art22p3WillReserveSpouseShare
  | art24UrgePerformanceDuty
  deriving DecidableEq, Repr

@[legal_model] def art14p1Scope : LegalModel (List ElderSupportRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 14) "1"
    "赡养人应当履行对老年人经济上供养、生活上照料和精神上慰藉的义务，照顾老年人的特殊需要。").literalModel
    "赡养人应当履行对老年人经济上供养、生活上照料和精神上慰藉的义务，照顾老年人的特殊需要。"
    "对应第14条第1款赡养人供养、照料与慰藉基本义务。"
    [.art14p1SupportObligations]

@[legal_model] def art14p1Map : LegalModel.EnumerationMapping art14p1Scope :=
  art14p1Scope.mapSingleExplicit "赡养人应当履行对老年人经济上供养、生活上照料和精神上慰藉的义务，照顾老年人的特殊需要" [.art14p1SupportObligations]

@[norm_projection] def art14p1Proj : LegalModel.EnumerationProjection art14p1Scope :=
  art14p1Map.statement .duty "赡养人"
    (decode := art14p1Map.decodeWrapped "赡养人应当")

@[legal_model] def art14p2Scope : LegalModel (List ElderSupportRuleClause) :=
  ⟨roles.reading, [.art14p2SupporterDefinition]⟩

@[legal_model] def art14p2Map : LegalModel.EnumerationMapping art14p2Scope :=
  art14p2Scope.mapSingleExplicit "赡养人是指老年人的子女以及其他依法负有赡养义务的人" [.art14p2SupporterDefinition]

@[norm_projection] def art14p2Proj : LegalModel.EnumerationProjection art14p2Scope :=
  art14p2Map.statement .composition "赡养人"
    (decode := art14p2Map.decodeWrapped "赡养人是")

@[legal_model] def art14p3Scope : LegalModel (List ElderSupportRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 14) "3"
    "赡养人的配偶应当协助赡养人履行赡养义务。").literalModel
    "赡养人的配偶应当协助赡养人履行赡养义务。"
    "对应第14条第3款赡养人配偶的协助义务。"
    [.art14p3SpouseAssistance]

@[legal_model] def art14p3Map : LegalModel.EnumerationMapping art14p3Scope :=
  art14p3Scope.mapSingleExplicit "赡养人的配偶应当协助赡养人履行赡养义务" [.art14p3SpouseAssistance]

@[norm_projection] def art14p3Proj : LegalModel.EnumerationProjection art14p3Scope :=
  art14p3Map.statement .duty "赡养人的配偶"
    (decode := art14p3Map.decodeWrapped "赡养人的配偶应当")

@[legal_model] def art15p1Scope : LegalModel (List ElderSupportRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 15) "1"
    "赡养人应当使患病的老年人及时得到治疗和护理；对经济困难的老年人，应当提供医疗费用。").literalModel
    "赡养人应当使患病的老年人及时得到治疗和护理；对经济困难的老年人，应当提供医疗费用。"
    "对应第15条第1款医疗护理与医疗费用保障义务。"
    [.art15p1MedicalCareAndExpenses]

@[legal_model] def art15p1Map : LegalModel.EnumerationMapping art15p1Scope :=
  art15p1Scope.mapSingleExplicit "赡养人应当使患病的老年人及时得到治疗和护理；对经济困难的老年人，应当提供医疗费用" [.art15p1MedicalCareAndExpenses]

@[norm_projection] def art15p1Proj : LegalModel.EnumerationProjection art15p1Scope :=
  art15p1Map.statement .duty "赡养人"
    (decode := art15p1Map.decodeExact
      "使患病的老年人及时得到治疗和护理；对经济困难的老年人提供医疗费用"
      "赡养人应当使患病的老年人及时得到治疗和护理；对经济困难的老年人，应当提供医疗费用")
    (prerequisites := ["老年人患病", "老年人经济困难"])

@[legal_model] def art15p2DutyScope : LegalModel (List ElderSupportRuleClause) :=
  ⟨personalCare.reading, [.art15p2CareResponsibility]⟩

@[legal_model] def art15p2DutyMap : LegalModel.EnumerationMapping art15p2DutyScope :=
  art15p2DutyScope.mapSingleExplicit "对生活不能自理的老年人，赡养人应当承担照料责任" [.art15p2CareResponsibility]

@[norm_projection] def art15p2DutyProj : LegalModel.EnumerationProjection art15p2DutyScope :=
  art15p2DutyMap.statement .duty "赡养人"
    (decode := art15p2DutyMap.decodeWrapped "对生活不能自理的老年人，赡养人应当")
    (prerequisites := ["老年人生活不能自理"])
    (paragraphRelations := [.duty, .permission])

@[legal_model] def art15p2PermScope : LegalModel (List ElderSupportRuleClause) :=
  ⟨personalCare.reading, [.art15p2DelegatedCarePermission]⟩

@[legal_model] def art15p2PermMap : LegalModel.EnumerationMapping art15p2PermScope :=
  art15p2PermScope.mapSingleExplicit "不能亲自照料的，可以按照老年人的意愿委托他人或者养老机构等照料" [.art15p2DelegatedCarePermission]

@[norm_projection] def art15p2PermProj : LegalModel.EnumerationProjection art15p2PermScope :=
  art15p2PermMap.statement .permission "赡养人"
    (decode := art15p2PermMap.decodeWrapped "不能亲自照料的，可以")
    (prerequisites := ["不能亲自照料"])
    (paragraphRelations := [.duty, .permission])

@[legal_model] def art16p1DutyScope : LegalModel (List ElderSupportRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 16) "1"
    "赡养人应当妥善安排老年人的住房，").literalModel
    "赡养人应当妥善安排老年人的住房，"
    "对应第16条第1款前句妥善安排住房义务。"
    [.art16p1ArrangeHousingDuty]

@[legal_model] def art16p1DutyMap : LegalModel.EnumerationMapping art16p1DutyScope :=
  art16p1DutyScope.mapSingleExplicit "赡养人应当妥善安排老年人的住房" [.art16p1ArrangeHousingDuty]

@[norm_projection] def art16p1DutyProj : LegalModel.EnumerationProjection art16p1DutyScope :=
  art16p1DutyMap.statement .duty "赡养人"
    (decode := art16p1DutyMap.decodeWrapped "赡养人应当")

@[legal_model] def art16p1BarScope : LegalModel (List ElderSupportRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 16) "1"
    "不得强迫老年人居住或者迁居条件低劣的房屋。").literalModel
    "不得强迫老年人居住或者迁居条件低劣的房屋。"
    "对应第16条第1款后句禁止强迫居住低劣房屋规范。"
    [.art16p1ForbidInferiorHousing]

@[legal_model] def art16p1BarMap : LegalModel.EnumerationMapping art16p1BarScope :=
  art16p1BarScope.mapSingleExplicit "不得强迫老年人居住或者迁居条件低劣的房屋" [.art16p1ForbidInferiorHousing]

@[norm_projection] def art16p1BarProj : LegalModel.EnumerationProjection art16p1BarScope :=
  art16p1BarMap.statement .prohibition "赡养人"
    (decode := art16p1BarMap.decodeWrapped "不得")

@[legal_model] def art16p2Scope : LegalModel (List ElderSupportRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 16) "2"
    "老年人自有的或者承租的住房，子女或者其他亲属不得侵占，不得擅自改变产权关系或者租赁关系。").literalModel
    "老年人自有的或者承租的住房，子女或者其他亲属不得侵占，不得擅自改变产权关系或者租赁关系。"
    "对应第16条第2款禁止亲属侵占或擅改住房产权租赁关系规范。"
    [.art16p2ForbidHousingInterference]

@[legal_model] def art16p2Map : LegalModel.EnumerationMapping art16p2Scope :=
  art16p2Scope.mapSingleExplicit "老年人自有的或者承租的住房，子女或者其他亲属不得侵占，不得擅自改变产权关系或者租赁关系" [.art16p2ForbidHousingInterference]

@[norm_projection] def art16p2Proj : LegalModel.EnumerationProjection art16p2Scope :=
  art16p2Map.statement .prohibition "子女或者其他亲属"
    (decode := art16p2Map.decodeExact
      "侵占老年人自有的或者承租的住房，擅自改变产权关系或者租赁关系"
      "老年人自有的或者承租的住房，子女或者其他亲属不得侵占，不得擅自改变产权关系或者租赁关系")
    (prerequisites := ["住房为老年人自有或者承租"])

@[legal_model] def art16p3Scope : LegalModel (List ElderSupportRuleClause) :=
  ⟨housing.reading, [.art16p3OwnHousingRepairDuty]⟩

@[legal_model] def art16p3Map : LegalModel.EnumerationMapping art16p3Scope :=
  art16p3Scope.mapSingleExplicit "老年人自有的住房，赡养人有维修的义务" [.art16p3OwnHousingRepairDuty]

@[norm_projection] def art16p3Proj : LegalModel.EnumerationProjection art16p3Scope :=
  art16p3Map.statement .duty "赡养人"
    (decode := art16p3Map.decodeExact "维修老年人自有的住房" "老年人自有的住房，赡养人有维修的义务")
    (prerequisites := ["住房为老年人自有"])

@[legal_model] def art20p1PermScope : LegalModel (List ElderSupportRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 20) "1"
    "经老年人同意，赡养人之间可以就履行赡养义务签订协议。").literalModel
    "经老年人同意，赡养人之间可以就履行赡养义务签订协议。"
    "对应第20条第1款前句经同意签订赡养协议之许可。"
    [.art20p1SupportAgreementPermission]

@[legal_model] def art20p1PermMap : LegalModel.EnumerationMapping art20p1PermScope :=
  art20p1PermScope.mapSingleExplicit "经老年人同意，赡养人之间可以就履行赡养义务签订协议" [.art20p1SupportAgreementPermission]

@[norm_projection] def art20p1PermProj : LegalModel.EnumerationProjection art20p1PermScope :=
  art20p1PermMap.statement .permission "赡养人"
    (decode := art20p1PermMap.decodeWrapped "经老年人同意，赡养人之间可以")
    (prerequisites := ["经老年人同意"])

@[legal_model] def art20p1BarScope : LegalModel (List ElderSupportRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 20) "1"
    "赡养协议的内容不得违反法律的规定和老年人的意愿。").literalModel
    "赡养协议的内容不得违反法律的规定和老年人的意愿。"
    "对应第20条第1款后句协议内容合法及合意限制。"
    [.art20p1AgreementContentBar]

@[legal_model] def art20p1BarMap : LegalModel.EnumerationMapping art20p1BarScope :=
  art20p1BarScope.mapSingleExplicit "赡养协议的内容不得违反法律的规定和老年人的意愿" [.art20p1AgreementContentBar]

@[norm_projection] def art20p1BarProj : LegalModel.EnumerationProjection art20p1BarScope :=
  art20p1BarMap.statement .prohibition "赡养人"
    (decode := art20p1BarMap.decodeExact
      "赡养协议的内容违反法律的规定和老年人的意愿"
      "赡养协议的内容不得违反法律的规定和老年人的意愿")

@[legal_model] def art20p2Scope : LegalModel (List ElderSupportRuleClause) :=
  ⟨supervision.reading, [.art20p2SupervisePerformance]⟩

@[legal_model] def art20p2Map : LegalModel.EnumerationMapping art20p2Scope :=
  art20p2Scope.mapSingleExplicit "基层群众性自治组织、老年人组织或者赡养人所在单位监督协议的履行" [.art20p2SupervisePerformance]

@[norm_projection] def art20p2Proj : LegalModel.EnumerationProjection art20p2Scope :=
  art20p2Map.statement .authority "基层群众性自治组织、老年人组织或者赡养人所在单位"
    (decode := art20p2Map.decodeWrapped "基层群众性自治组织、老年人组织或者赡养人所在单位")

@[legal_model] def art22p1RightScope : LegalModel (List ElderSupportRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 22) "1"
    "老年人对个人的财产，依法享有占有、使用、收益和处分的权利，").literalModel
    "老年人对个人的财产，依法享有占有、使用、收益和处分的权利，"
    "对应第22条第1款前句老年人个人财产权。"
    [.art22p1PersonalPropertyRights]

@[legal_model] def art22p1RightMap : LegalModel.EnumerationMapping art22p1RightScope :=
  art22p1RightScope.mapSingleExplicit "老年人对个人的财产，依法享有占有、使用、收益和处分的权利" [.art22p1PersonalPropertyRights]

@[norm_projection] def art22p1RightProj : LegalModel.EnumerationProjection art22p1RightScope :=
  art22p1RightMap.statement .right "老年人"
    (decode := art22p1RightMap.decodeExact
      "对个人的财产依法享有占有、使用、收益和处分的权利"
      "老年人对个人的财产，依法享有占有、使用、收益和处分的权利")

@[legal_model] def art22p1BarScope : LegalModel (List ElderSupportRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 22) "1"
    "子女或者其他亲属不得干涉，不得以窃取、骗取、强行索取等方式侵犯老年人的财产权益。").literalModel
    "子女或者其他亲属不得干涉，不得以窃取、骗取、强行索取等方式侵犯老年人的财产权益。"
    "对应第22条第1款后句禁止干涉或侵犯老年人个人财产权益规范。"
    [.art22p1ForbidPropertyInfringement]

@[legal_model] def art22p1BarMap : LegalModel.EnumerationMapping art22p1BarScope :=
  art22p1BarScope.mapSingleExplicit "子女或者其他亲属不得干涉，不得以窃取、骗取、强行索取等方式侵犯老年人的财产权益" [.art22p1ForbidPropertyInfringement]

@[norm_projection] def art22p1BarProj : LegalModel.EnumerationProjection art22p1BarScope :=
  art22p1BarMap.statement .prohibition "子女或者其他亲属"
    (decode := art22p1BarMap.decodeExact
      "干涉老年人对个人财产的占有、使用、收益和处分，以窃取、骗取、强行索取等方式侵犯老年人的财产权益"
      "子女或者其他亲属不得干涉，不得以窃取、骗取、强行索取等方式侵犯老年人的财产权益")

@[legal_model] def art22p2RightScope : LegalModel (List ElderSupportRuleClause) :=
  ⟨incoming.reading, [.art22p2InheritanceAndGiftRights]⟩

@[legal_model] def art22p2RightMap : LegalModel.EnumerationMapping art22p2RightScope :=
  art22p2RightScope.mapSingleExplicit "老年人有依法继承父母、配偶、子女或者其他亲属遗产的权利，有接受赠与的权利" [.art22p2InheritanceAndGiftRights]

@[norm_projection] def art22p2RightProj : LegalModel.EnumerationProjection art22p2RightScope :=
  art22p2RightMap.statement .right "老年人"
    (decode := art22p2RightMap.decodeExact
      "依法继承父母、配偶、子女或者其他亲属遗产的权利，接受赠与的权利"
      "老年人有依法继承父母、配偶、子女或者其他亲属遗产的权利，有接受赠与的权利")
    (paragraphRelations := [.right, .prohibition])

@[legal_model] def art22p2BarScope : LegalModel (List ElderSupportRuleClause) :=
  ⟨incoming.reading, [.art22p2ForbidAssetInterference]⟩

@[legal_model] def art22p2BarMap : LegalModel.EnumerationMapping art22p2BarScope :=
  art22p2BarScope.mapSingleExplicit "子女或者其他亲属不得侵占、抢夺、转移、隐匿或者损毁应当由老年人继承或者接受赠与的财产" [.art22p2ForbidAssetInterference]

@[norm_projection] def art22p2BarProj : LegalModel.EnumerationProjection art22p2BarScope :=
  art22p2BarMap.statement .prohibition "子女或者其他亲属"
    (decode := art22p2BarMap.decodeWrapped "子女或者其他亲属不得")
    (paragraphRelations := [.right, .prohibition])

@[legal_model] def art22p3Scope : LegalModel (List ElderSupportRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_012", "2018-12-29"⟩ (.ordinary 22) "3"
    "老年人以遗嘱处分财产，应当依法为老年配偶保留必要的份额。").literalModel
    "老年人以遗嘱处分财产，应当依法为老年配偶保留必要的份额。"
    "对应第22条第3款遗嘱处分财产为老年配偶保留必要份额义务。"
    [.art22p3WillReserveSpouseShare]

@[legal_model] def art22p3Map : LegalModel.EnumerationMapping art22p3Scope :=
  art22p3Scope.mapSingleExplicit "老年人以遗嘱处分财产，应当依法为老年配偶保留必要的份额" [.art22p3WillReserveSpouseShare]

@[norm_projection] def art22p3Proj : LegalModel.EnumerationProjection art22p3Scope :=
  art22p3Map.statement .duty "老年人"
    (decode := art22p3Map.decodeExact
      "以遗嘱处分财产时依法为老年配偶保留必要的份额"
      "老年人以遗嘱处分财产，应当依法为老年配偶保留必要的份额")
    (prerequisites := ["以遗嘱处分财产"])

@[legal_model] def art24Scope : LegalModel (List ElderSupportRuleClause) :=
  ⟨urge.reading, [.art24UrgePerformanceDuty]⟩

@[legal_model] def art24Map : LegalModel.EnumerationMapping art24Scope :=
  art24Scope.mapSingleExplicit
    "赡养人、扶养人不履行赡养、扶养义务的，基层群众性自治组织、老年人组织或者赡养人、扶养人所在单位应当督促其履行"
    [.art24UrgePerformanceDuty]

@[norm_projection] def art24Proj : LegalModel.EnumerationProjection art24Scope :=
  art24Map.statement .duty "基层群众性自治组织、老年人组织或者赡养人、扶养人所在单位"
    (decode := art24Map.decodeExact
      "督促赡养人、扶养人履行赡养、扶养义务"
      "赡养人、扶养人不履行赡养、扶养义务的，基层群众性自治组织、老年人组织或者赡养人、扶养人所在单位应当督促其履行")
    (prerequisites := ["赡养人、扶养人不履行赡养、扶养义务"])

end CnLaw.Semantics.Social.ElderSupport.HousingAndPerformance
