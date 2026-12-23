import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国家庭教育促进法》第43、48至52条 家庭教育指导措施与机构责任
2021-10-23 通过，2022-01-01 施行，2026-12-16 核对。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_5e7f62e58b53493da4a434e840eef947.html
-/

namespace CnLaw.Semantics.Social.FamilyEducation.Interventions
open CnLaw CnLaw.Organization

@[legal_auxiliary "不同条文均用到三值析取的成立条件"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

/-- 第一项指向制止、管教、告知及针对性指导，第二项指向依相关法律处理。 -/
@[legal_model] structure SchoolDuties where
  targetedResponse : FactStatus
  otherLaw : FactStatus

@[legal_model] def school :
    LegalModel (FactStatus → FactStatus → FactStatus → SchoolDuties) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2021-10-23", 43, "1"⟩,
        "中小学校发现未成年学生严重违反校规校纪的，应当及时制止、管教，告知其父母或者其他监护人，并为其父母或者其他监护人提供有针对性的家庭教育指导服务；发现未成年学生有不良行为或者严重不良行为的，按照有关法律规定处理。"⟩
     methods := [.literal]
     conclusion := "中小学校发现严重违纪应及时制止、管教、告知监护人并提供针对性指导。发现不良行为或严重不良行为，另依有关法律处理。"
     scopeNote := "限中小学校的未成年学生。两类情形可并存，不互相推定。"
     externalFacts := ["学校发现的严重违反校规校纪、不良行为、严重不良行为分别认定。"] },
   fun breach misconduct serious => ⟨breach, misconduct.or serious⟩⟩

theorem school_duties_iff (b m s : FactStatus) :
    ((school.expected b m s).targetedResponse = .established ∧
      (school.expected b m s).otherLaw = .established) ↔
        b = .established ∧ (m = .established ∨ s = .established) := by
  simp only [school, either]

theorem school_distinctions :
    (school.expected .established .negated .negated).otherLaw = .negated ∧
    (school.expected .negated .established .negated).targetedResponse = .negated ∧
    (school.expected .established .undetermined .established).otherLaw = .established := by decide

/-- 对同一家庭可分别发现监护人与被委托人的问题，督促的必要性也分别核定。 -/
@[legal_model] structure Intervention where
  criticizeAndDissuade : FactStatus
  urgeGuidance : FactStatus

@[legal_source] def unitText : LawSource.SourceText := ⟨⟨.registered "cn_06_028", "2021-10-23", 48, "1"⟩,
        "未成年人住所地的居民委员会、村民委员会、妇女联合会，未成年人的父母或者其他监护人所在单位，以及中小学校、幼儿园等有关密切接触未成年人的单位，发现父母或者其他监护人拒绝、怠于履行家庭教育责任，或者非法阻碍其他监护人实施家庭教育的，应当予以批评教育、劝诫制止，必要时督促其接受家庭教育指导。"⟩

@[legal_model] def guardian :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Intervention) :=
  ⟨{ source := unitText
     methods := [.literal]
     conclusion := "监护人拒绝、怠于履责或非法阻碍另一监护人实施家庭教育，法定单位应批评教育、劝诫制止，必要时还须督促接受指导。"
     scopeNote := "仅判断本款主体发现相应事实时的义务，督促不等于办案机关责令。"
     externalFacts := ["单位及住所、工作或密切接触关系符合本款，发现的拒绝、怠于履责或非法阻碍事实，以及督促必要性。"] },
   fun refusal neglect obstruction necessary =>
     let cause := refusal.or (neglect.or obstruction)
     ⟨cause, cause.and necessary⟩⟩

theorem basic_duty_iff (r n o k : FactStatus) :
    (guardian.expected r n o k).criticizeAndDissuade = .established ↔
      r = .established ∨ n = .established ∨ o = .established := by
  simp only [guardian, either]

theorem urging_iff (r n o k : FactStatus) :
    (guardian.expected r n o k).urgeGuidance = .established ↔
      (r = .established ∨ n = .established ∨ o = .established) ∧ k = .established := by
  simp only [guardian, FactStatus.and_eq_established_iff, either]

theorem obstruction_alone (k : FactStatus) :
    (guardian.expected .negated .negated .established k).criticizeAndDissuade = .established ∧
    (guardian.expected .negated .negated .established k).urgeGuidance = k := by
  cases k <;> exact ⟨rfl, rfl⟩

@[legal_model] def entrusted :
    LegalModel (FactStatus → FactStatus → FactStatus → Intervention) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2021-10-23", 48, "2"⟩,
        "未成年人的父母或者其他监护人依法委托他人代为照护未成年人，有关单位发现被委托人不依法履行家庭教育责任的，适用前款规定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨unitText, .relatedProvision, "转用第一款的措施和必要性条件。"⟩]
     conclusion := "依法委托且有关单位发现受托人不依法履责时，适用前款措施。"
     scopeNote := "不把监护人自身过错作为受托人分支的附加要件，不推定委托人免责。"
     externalFacts := ["依法委托照护、有关单位发现受托人不依法履行家庭教育责任、督促必要性。"] },
   fun lawful failure necessary =>
     let cause := lawful.and failure
     ⟨cause, cause.and necessary⟩⟩

theorem entrusted_iff (l f k : FactStatus) :
    (entrusted.expected l f k).urgeGuidance = .established ↔
      l = .established ∧ f = .established ∧ k = .established := by
  simp only [entrusted, FactStatus.and_eq_established_iff, and_assoc]

theorem entrusted_independent (k : FactStatus) :
    (guardian.expected .negated .negated .negated k).criticizeAndDissuade = .negated ∧
    (entrusted.expected .established .established k).criticizeAndDissuade = .established ∧
    (entrusted.expected .undetermined .established k).criticizeAndDissuade = .undetermined :=
  ⟨rfl, rfl, rfl⟩

/-- 限公安机关、检察院、法院。监护人侵害须由不正确实施家庭教育引起。 -/
@[legal_model] structure CaseFacts where
  duringCase : FactStatus
  seriousMisconduct : FactStatus
  criminalAct : FactStatus
  improperEducation : FactStatus
  resultingHarm : FactStatus

@[legal_model] def authorityGround : LegalModel (CaseFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2021-10-23", 49, "1"⟩,
        "公安机关、人民检察院、人民法院在办理案件过程中，发现未成年人存在严重不良行为或者实施犯罪行为，或者未成年人的父母或者其他监护人不正确实施家庭教育侵害未成年人合法权益的，根据情况对父母或者其他监护人予以训诫，并可以责令其接受家庭教育指导。"⟩
     methods := [.literal]
     conclusion := "办案中发现严重不良行为、实施犯罪行为或监护人不正确实施家庭教育侵害未成年人合法权益，具备本条事实基础。"
     scopeNote := "训诫须根据情况，责令监护人接受指导是权限。只查启动评价的事实，不直接推断应训诫、已责令或可制发法院指导令。"
     externalFacts := ["办案场景、发现的严重不良行为或犯罪行为、监护人不正确实施家庭教育及由此造成的权益侵害。"] },
   fun f => f.duringCase.and (f.seriousMisconduct.or
     (f.criminalAct.or (f.improperEducation.and f.resultingHarm)))⟩

theorem case_ground_iff (f : CaseFacts) :
    authorityGround.expected f = .established ↔
      f.duringCase = .established ∧
        (f.seriousMisconduct = .established ∨ f.criminalAct = .established ∨
          f.improperEducation = .established ∧ f.resultingHarm = .established) := by
  simp only [authorityGround, FactStatus.and_eq_established_iff, either]

theorem outside_case (f : CaseFacts) :
    authorityGround.expected {f with duringCase := .negated} = .negated := rfl

theorem educational_harm (h : FactStatus) :
    authorityGround.expected ⟨.established, .negated, .negated, .established, h⟩ = h := by
  cases h <;> rfl

theorem misconduct_levels :
    (school.expected .negated .established .negated).otherLaw = .established ∧
    authorityGround.expected ⟨.established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    authorityGround.expected ⟨.established, .established, .negated,
      .undetermined, .undetermined⟩ = .established := by decide

/-- 第50、51条均区分限期改正及对直接负责的主管人员和其他直接责任人员的处分。 -/
@[legal_model] structure Accountability where
  correction : FactStatus
  personnelDiscipline : FactStatus

@[legal_model] def publicBody :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Accountability) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2021-10-23", 50, "1"⟩,
        "负有家庭教育工作职责的政府部门、机构有下列情形之一的，由其上级机关或者主管单位责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法予以处分："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_06_028", "2021-10-23", 50, "1.1"⟩,
        "（一）不履行家庭教育工作职责；"⟩, .relatedProvision, "不履职。"⟩,
       ⟨⟨⟨.registered "cn_06_028", "2021-10-23", 50, "1.2"⟩,
        "（二）截留、挤占、挪用或者虚报、冒领家庭教育工作经费；"⟩, .relatedProvision, "经费违法。"⟩,
       ⟨⟨⟨.registered "cn_06_028", "2021-10-23", 50, "1.3"⟩,
        "（三）其他滥用职权、玩忽职守或者徇私舞弊的情形。"⟩, .relatedProvision, "其他滥权、失职或徇私舞弊。"⟩]
     conclusion := "负有职责的政府部门、机构有任一项情形，由上级机关或者主管单位责令限期改正，严重时依法处分直接责任人员。"
     scopeNote := "仅给出责任条件，不认定人员身份、处分种类或执行结果。"
     externalFacts := ["单位负有家庭教育工作职责，各项情形及情节严重程度另核。"] },
   fun omission funds abuse serious =>
     let cause := omission.or (funds.or abuse)
     ⟨cause, cause.and serious⟩⟩

theorem public_discipline_iff (o f a s : FactStatus) :
    (publicBody.expected o f a s).personnelDiscipline = .established ↔
      (o = .established ∨ f = .established ∨ a = .established) ∧ s = .established := by
  simp only [publicBody, FactStatus.and_eq_established_iff, either]

theorem funds_alone (s : FactStatus) :
    (publicBody.expected .negated .established .negated s).correction = .established ∧
    (publicBody.expected .negated .established .negated s).personnelDiscipline = s := by
  cases s <;> exact ⟨rfl, rfl⟩

@[legal_model] def guidanceProvider :
    LegalModel (FactStatus → FactStatus → FactStatus → Accountability) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2021-10-23", 51, "1"⟩,
        "家庭教育指导机构、中小学校、幼儿园、婴幼儿照护服务机构、早期教育服务机构违反本法规定，不履行或者不正确履行家庭教育指导服务职责的，由主管部门责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法予以处分。"⟩
     methods := [.literal]
     conclusion := "本条所列主体违反本法，不履行或不正确履行指导服务职责，主管部门责令限期改正，情节严重时依法处分直接责任人员。"
     scopeNote := "限本条列明主体与违反本法的履职事实。身份及责任人员须独立认定。"
     externalFacts := ["列明主体、不履职或错误履职已违反本法、情节严重性。"] },
   fun omission improper serious =>
     let cause := omission.or improper
     ⟨cause, cause.and serious⟩⟩

theorem guidance_discipline_iff (o i s : FactStatus) :
    (guidanceProvider.expected o i s).personnelDiscipline = .established ↔
      (o = .established ∨ i = .established) ∧ s = .established := by
  simp only [guidanceProvider, FactStatus.and_eq_established_iff, either]

theorem correction_before_severity :
    (guidanceProvider.expected .negated .established .undetermined).correction = .established ∧
    (guidanceProvider.expected .negated .established .undetermined).personnelDiscipline =
      .undetermined := by decide

/-- 第52条加重措施针对服务机构本身，与第51条人员处分分开。 -/
@[legal_model] structure ServiceMeasures where
  correction : FactStatus
  intensified : FactStatus

@[legal_model] def serviceBody :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ServiceMeasures) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2021-10-23", 52, "1"⟩,
        "家庭教育服务机构有下列情形之一的，由主管部门责令限期改正；拒不改正或者情节严重的，由主管部门责令停业整顿、吊销营业执照或者撤销登记："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_06_028", "2021-10-23", 52, "1.1"⟩,
        "（一）未依法办理设立手续；"⟩, .relatedProvision, "设立手续。"⟩,
       ⟨⟨⟨.registered "cn_06_028", "2021-10-23", 52, "1.2"⟩,
        "（二）从事超出许可业务范围的行为或作虚假、引人误解宣传，产生不良后果；"⟩, .relatedProvision, "该项整体适用由外部核定。"⟩,
       ⟨⟨⟨.registered "cn_06_028", "2021-10-23", 52, "1.3"⟩,
        "（三）侵犯未成年人及其父母或者其他监护人合法权益。"⟩, .relatedProvision, "侵犯合法权益。"⟩]
     conclusion := "任一项成立由主管部门责令限期改正。拒不改正或情节严重时，进入停业整顿、吊销营业执照或者撤销登记的处理层次。"
     scopeNote := "仅查两层措施的条件。第二项整体作为输入，不裁断不良后果的修饰范围，也不替主管部门选择措施。"
     externalFacts := ["家庭教育服务机构身份、三项情形、经要求仍拒不改正的事实、严重程度。"] },
   fun setup business rights refusal serious =>
     let cause := setup.or (business.or rights)
     ⟨cause, cause.and (refusal.or serious)⟩⟩

theorem service_correction_iff (a b c r s : FactStatus) :
    (serviceBody.expected a b c r s).correction = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  simp only [serviceBody, either]

theorem escalation_iff (a b c r s : FactStatus) :
    (serviceBody.expected a b c r s).intensified = .established ↔
      (a = .established ∨ b = .established ∨ c = .established) ∧
        (r = .established ∨ s = .established) := by
  simp only [serviceBody, FactStatus.and_eq_established_iff, either]

theorem service_alternatives :
    (serviceBody.expected .established .negated .negated .established .negated).intensified =
      .established ∧
    (serviceBody.expected .negated .negated .established .negated .established).intensified =
      .established ∧
    (serviceBody.expected .negated .negated .negated .negated .established).intensified =
      .negated := by decide

/-! ## 逐条原文—规则机器核验投影（第 43、48 至 52 条） -/

/-- 本模块各条家庭教育干预措施与法律责任分句类别。 -/
@[legal_model, legal_non_action] inductive InterventionNormClause where
  | art43SchoolDisciplineAndGuidance
  | art43SchoolMisconductOtherLaw
  | art48p1CommunityIntervention
  | art48p2EntrustedIntervention
  | art49AuthorityReprimandAndOrder
  | art50GovernmentDepartmentLiability
  | art51GuidanceProviderLiability
  | art52ServiceAgencyLiability
  deriving DecidableEq, Repr

@[legal_model] def art43DisciplineClause : LegalModel (List InterventionNormClause) :=
  (school.reading.source.atPosition (.ordinary 43) "1"
    "中小学校发现未成年学生严重违反校规校纪的，应当及时制止、管教，告知其父母或者其他监护人，并为其父母或者其他监护人提供有针对性的家庭教育指导服务；").literalModel
    "中小学校发现未成年学生严重违反校规校纪的，应当及时制止、管教、告知监护人并提供有针对性的家庭教育指导服务。"
    "仅核对第 43 条第 1 款前句的校规违纪处置义务。"
    [.art43SchoolDisciplineAndGuidance]

@[legal_model] def art43DisciplineMapping : LegalModel.EnumerationMapping art43DisciplineClause :=
  art43DisciplineClause.mapSingleExplicit
    "中小学校发现未成年学生严重违反校规校纪的，应当及时制止、管教，告知其父母或者其他监护人，并为其父母或者其他监护人提供有针对性的家庭教育指导服务"
    [.art43SchoolDisciplineAndGuidance]

@[norm_projection] def art43DisciplineProjection : LegalModel.EnumerationProjection art43DisciplineClause :=
  art43DisciplineMapping.statement .duty "中小学校"
    (decode := art43DisciplineMapping.decodeExact
      "及时制止、管教，告知其父母或者其他监护人，并为其父母或者其他监护人提供有针对性的家庭教育指导服务"
      "中小学校发现未成年学生严重违反校规校纪的，应当及时制止、管教，告知其父母或者其他监护人，并为其父母或者其他监护人提供有针对性的家庭教育指导服务")
    (prerequisites := ["发现未成年学生严重违反校规校纪"])
    (proceduralTiming := some "发现时")

@[legal_model] def art43MisconductClause : LegalModel (List InterventionNormClause) :=
  (school.reading.source.atPosition (.ordinary 43) "1"
    "发现未成年学生有不良行为或者严重不良行为的，按照有关法律规定处理。").literalModel
    "中小学校发现未成年学生有不良行为或者严重不良行为的，按照有关法律规定处理。"
    "仅核对第 43 条第 1 款后句的不良行为转致处理程序。"
    [.art43SchoolMisconductOtherLaw]

@[legal_model] def art43MisconductMapping : LegalModel.EnumerationMapping art43MisconductClause :=
  art43MisconductClause.mapSingleExplicit
    "发现未成年学生有不良行为或者严重不良行为的，按照有关法律规定处理"
    [.art43SchoolMisconductOtherLaw]

@[norm_projection] def art43MisconductProjection : LegalModel.EnumerationProjection art43MisconductClause :=
  art43MisconductMapping.statement .procedure "中小学校"
    (decode := art43MisconductMapping.decodeExact
      "按照有关法律规定处理"
      "发现未成年学生有不良行为或者严重不良行为的，按照有关法律规定处理")
    (prerequisites := ["发现未成年学生有不良行为或者严重不良行为"])

@[legal_model] def art48p1GuardianClause : LegalModel (List InterventionNormClause) :=
  (unitText.atPosition (.ordinary 48) "1"
    "发现父母或者其他监护人拒绝、怠于履行家庭教育责任，或者非法阻碍其他监护人实施家庭教育的，应当予以批评教育、劝诫制止，必要时督促其接受家庭教育指导。").literalModel
    "居民委员会、村民委员会、妇女联合会、所在单位及密切接触未成年人的单位发现监护人拒绝、怠于履责或非法阻碍的，应当批评教育、劝诫制止，必要时督促接受指导。"
    "仅核对第 48 条第 1 款的有关单位批评劝诫与督促义务。"
    [.art48p1CommunityIntervention]

@[legal_model] def art48p1GuardianMapping : LegalModel.EnumerationMapping art48p1GuardianClause :=
  art48p1GuardianClause.mapSingleExplicit
    "发现父母或者其他监护人拒绝、怠于履行家庭教育责任，或者非法阻碍其他监护人实施家庭教育的，应当予以批评教育、劝诫制止，必要时督促其接受家庭教育指导"
    [.art48p1CommunityIntervention]

@[norm_projection] def art48p1GuardianProjection : LegalModel.EnumerationProjection art48p1GuardianClause :=
  art48p1GuardianMapping.statement .duty
    "未成年人住所地的居民委员会、村民委员会、妇女联合会，未成年人的父母或者其他监护人所在单位，以及中小学校、幼儿园等有关密切接触未成年人的单位"
    (decode := art48p1GuardianMapping.decodeExact
      "予以批评教育、劝诫制止，必要时督促其接受家庭教育指导"
      "发现父母或者其他监护人拒绝、怠于履行家庭教育责任，或者非法阻碍其他监护人实施家庭教育的，应当予以批评教育、劝诫制止，必要时督促其接受家庭教育指导")
    (prerequisites := ["发现父母或者其他监护人拒绝、怠于履行家庭教育责任，或者非法阻碍其他监护人实施家庭教育"])
    (proceduralTiming := some "发现时")

@[legal_model] def art48p1Subjects : LegalModel (List InterventionNormClause) :=
  (unitText.atPosition (.ordinary 48) "1"
    "未成年人住所地的居民委员会、村民委员会、妇女联合会，未成年人的父母或者其他监护人所在单位，以及中小学校、幼儿园等有关密切接触未成年人的单位，").literalModel
    "第 48 条第 1 款列举的干预主体范围。"
    "覆盖上游抽取层未纳入引文的主体前缀原文。"
    [.art48p1CommunityIntervention]

@[legal_model] def art48p1SubjectsMapping : LegalModel.EnumerationMapping art48p1Subjects :=
  art48p1Subjects.mapSingleExplicit
    "未成年人住所地的居民委员会、村民委员会、妇女联合会，未成年人的父母或者其他监护人所在单位，以及中小学校、幼儿园等有关密切接触未成年人的单位"
    [.art48p1CommunityIntervention]

@[legal_model] def art48p2EntrustedClause : LegalModel (List InterventionNormClause) :=
  entrusted.reading.source.literalModel
    "依法委托他人代为照护未成年人，有关单位发现被委托人不依法履行家庭教育责任的，适用第 48 条第 1 款。"
    "仅核对第 48 条第 2 款的受托人准用程序。"
    [.art48p2EntrustedIntervention]

@[legal_model] def art48p2EntrustedMapping : LegalModel.EnumerationMapping art48p2EntrustedClause :=
  art48p2EntrustedClause.mapSingleExplicit
    "未成年人的父母或者其他监护人依法委托他人代为照护未成年人，有关单位发现被委托人不依法履行家庭教育责任的，适用前款规定"
    [.art48p2EntrustedIntervention]

@[norm_projection] def art48p2EntrustedProjection : LegalModel.EnumerationProjection art48p2EntrustedClause :=
  art48p2EntrustedMapping.statement .procedure "有关单位"
    (decode := art48p2EntrustedMapping.decodeExact
      "适用前款规定"
      "未成年人的父母或者其他监护人依法委托他人代为照护未成年人，有关单位发现被委托人不依法履行家庭教育责任的，适用前款规定")
    (prerequisites := ["未成年人的父母或者其他监护人依法委托他人代为照护未成年人",
      "发现被委托人不依法履行家庭教育责任"])

@[legal_model] def art49AuthorityClause : LegalModel (List InterventionNormClause) :=
  (authorityGround.reading.source.atPosition (.ordinary 49) "1"
    "根据情况对父母或者其他监护人予以训诫，并可以责令其接受家庭教育指导。").literalModel
    "公安机关、人民检察院、人民法院在办案中发现法定情形的，根据情况对监护人予以训诫并可责令接受家庭教育指导。"
    "仅核对第 49 条第 1 款的办案机关训诫与责令权限。"
    [.art49AuthorityReprimandAndOrder]

@[legal_model] def art49AuthorityMapping : LegalModel.EnumerationMapping art49AuthorityClause :=
  art49AuthorityClause.mapSingleExplicit
    "根据情况对父母或者其他监护人予以训诫，并可以责令其接受家庭教育指导"
    [.art49AuthorityReprimandAndOrder]

@[norm_projection] def art49AuthorityProjection : LegalModel.EnumerationProjection art49AuthorityClause :=
  art49AuthorityMapping.statement .authority "公安机关、人民检察院、人民法院"
    (decode := art49AuthorityMapping.decodeExact
      "对父母或者其他监护人予以训诫，并可以责令其接受家庭教育指导"
      "根据情况对父母或者其他监护人予以训诫，并可以责令其接受家庭教育指导")
    (prerequisites := ["在办理案件过程中",
      "发现未成年人存在严重不良行为或者实施犯罪行为，或者未成年人的父母或者其他监护人不正确实施家庭教育侵害未成年人合法权益"])

@[legal_model] def art49Prefix : LegalModel (List InterventionNormClause) :=
  (authorityGround.reading.source.atPosition (.ordinary 49) "1"
    "公安机关、人民检察院、人民法院在办理案件过程中，发现未成年人存在严重不良行为或者实施犯罪行为，或者未成年人的父母或者其他监护人不正确实施家庭教育侵害未成年人合法权益的，").literalModel
    "第 49 条第 1 款办案机关与法定发现情形前缀。"
    "覆盖上游抽取层未纳入引文的主体及条件前缀原文。"
    [.art49AuthorityReprimandAndOrder]

@[legal_model] def art49PrefixMapping : LegalModel.EnumerationMapping art49Prefix :=
  art49Prefix.mapSingleExplicit
    "公安机关、人民检察院、人民法院在办理案件过程中，发现未成年人存在严重不良行为或者实施犯罪行为，或者未成年人的父母或者其他监护人不正确实施家庭教育侵害未成年人合法权益的"
    [.art49AuthorityReprimandAndOrder]

/-- 第 50 条政府部门与机构失职的三项法定情形。 -/
@[legal_model, legal_non_action] inductive Art50Ground where
  | omission
  | fundMisuse
  | abuseOrNeglect
  deriving DecidableEq, Repr

@[legal_model] def art50PublicBodyClause : LegalModel (List InterventionNormClause) :=
  publicBody.reading.source.literalModel
    "负有家庭教育工作职责的政府部门、机构有法定三项情形之一的，责令限期改正；情节严重的，依法处分直接责任人员。"
    "仅核对第 50 条第 1 款的罚则统领句。"
    [.art50GovernmentDepartmentLiability]

@[legal_model] def art50PublicBodyMapping : LegalModel.EnumerationMapping art50PublicBodyClause :=
  art50PublicBodyClause.mapSingleExplicit
    "负有家庭教育工作职责的政府部门、机构有下列情形之一的，由其上级机关或者主管单位责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法予以处分："
    [.art50GovernmentDepartmentLiability]

@[norm_projection] def art50PublicBodyProjection : LegalModel.EnumerationProjection art50PublicBodyClause :=
  art50PublicBodyMapping.statement .penalty "负有家庭教育工作职责的政府部门、机构"
    (decode := art50PublicBodyMapping.decodeExact
      "由其上级机关或者主管单位责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法予以处分"
      "负有家庭教育工作职责的政府部门、机构有下列情形之一的，由其上级机关或者主管单位责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法予以处分：")
    (prerequisites := ["有下列情形之一：不履行家庭教育工作职责；截留、挤占、挪用或者虚报、冒领家庭教育工作经费；其他滥用职权、玩忽职守或者徇私舞弊的情形"])

@[legal_model] def art50Grounds : LegalModel (List Art50Ground) :=
  (⟨⟨.registered "cn_06_028", "2021-10-23", .ordinary 50, "1"⟩,
    "（一）不履行家庭教育工作职责；\n（二）截留、挤占、挪用或者虚报、冒领家庭教育工作经费；\n（三）其他滥用职权、玩忽职守或者徇私舞弊的情形。"⟩ : LawSource.SourceText).literalModel
    "第 50 条所列三项政府部门、机构追责情形。"
    "逐项覆盖第 50 条第 1 款三项列举原文。"
    [.omission, .fundMisuse, .abuseOrNeglect]

@[legal_model] def art50GroundsMapping : LegalModel.EnumerationMapping art50Grounds :=
  art50Grounds.mapAtoms
    [("不履行家庭教育工作职责", .omission),
     ("截留、挤占、挪用或者虚报、冒领家庭教育工作经费", .fundMisuse),
     ("其他滥用职权、玩忽职守或者徇私舞弊的情形", .abuseOrNeglect)]

@[legal_model] def art51GuidanceClause : LegalModel (List InterventionNormClause) :=
  (guidanceProvider.reading.source.atPosition (.ordinary 51) "1"
    "违反本法规定，不履行或者不正确履行家庭教育指导服务职责的，由主管部门责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法予以处分。").literalModel
    "家庭教育指导机构、中小学校、幼儿园、婴幼儿照护服务机构、早期教育服务机构违反本法规定不履行或不正确履行职责的，责令限期改正；情节严重的，依法处分直接责任人员。"
    "仅核对第 51 条第 1 款的指导服务主体法律责任。"
    [.art51GuidanceProviderLiability]

@[legal_model] def art51GuidanceMapping : LegalModel.EnumerationMapping art51GuidanceClause :=
  art51GuidanceClause.mapSingleExplicit
    "违反本法规定，不履行或者不正确履行家庭教育指导服务职责的，由主管部门责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法予以处分"
    [.art51GuidanceProviderLiability]

@[norm_projection] def art51GuidanceProjection : LegalModel.EnumerationProjection art51GuidanceClause :=
  art51GuidanceMapping.statement .penalty
    "家庭教育指导机构、中小学校、幼儿园、婴幼儿照护服务机构、早期教育服务机构"
    (decode := art51GuidanceMapping.decodeExact
      "由主管部门责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法予以处分"
      "违反本法规定，不履行或者不正确履行家庭教育指导服务职责的，由主管部门责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法予以处分")
    (prerequisites := ["违反本法规定，不履行或者不正确履行家庭教育指导服务职责"])

@[legal_model] def art51Subjects : LegalModel (List InterventionNormClause) :=
  (guidanceProvider.reading.source.atPosition (.ordinary 51) "1"
    "家庭教育指导机构、中小学校、幼儿园、婴幼儿照护服务机构、早期教育服务机构").literalModel
    "第 51 条列举的五类家庭教育指导服务主体。"
    "覆盖上游抽取层未纳入引文的主体前缀原文。"
    [.art51GuidanceProviderLiability]

@[legal_model] def art51SubjectsMapping : LegalModel.EnumerationMapping art51Subjects :=
  art51Subjects.mapSingleExplicit
    "家庭教育指导机构、中小学校、幼儿园、婴幼儿照护服务机构、早期教育服务机构"
    [.art51GuidanceProviderLiability]

/-- 第 52 条家庭教育服务机构违法的三项法定情形。 -/
@[legal_model, legal_non_action] inductive Art52Ground where
  | unestablished
  | outOfScopeOrFalseAds
  | rightsInfringement
  deriving DecidableEq, Repr

@[legal_model] def art52ServiceClause : LegalModel (List InterventionNormClause) :=
  serviceBody.reading.source.literalModel
    "家庭教育服务机构有法定三项情形之一的，责令限期改正；拒不改正或者情节严重的，责令停业整顿、吊销营业执照或者撤销登记。"
    "仅核对第 52 条第 1 款的罚则统领句。"
    [.art52ServiceAgencyLiability]

@[legal_model] def art52ServiceMapping : LegalModel.EnumerationMapping art52ServiceClause :=
  art52ServiceClause.mapSingleExplicit
    "家庭教育服务机构有下列情形之一的，由主管部门责令限期改正；拒不改正或者情节严重的，由主管部门责令停业整顿、吊销营业执照或者撤销登记："
    [.art52ServiceAgencyLiability]

@[norm_projection] def art52ServiceProjection : LegalModel.EnumerationProjection art52ServiceClause :=
  art52ServiceMapping.statement .penalty "家庭教育服务机构"
    (decode := art52ServiceMapping.decodeExact
      "由主管部门责令限期改正；拒不改正或者情节严重的，由主管部门责令停业整顿、吊销营业执照或者撤销登记"
      "家庭教育服务机构有下列情形之一的，由主管部门责令限期改正；拒不改正或者情节严重的，由主管部门责令停业整顿、吊销营业执照或者撤销登记：")
    (prerequisites := ["有下列情形之一：未依法办理设立手续；从事超出许可业务范围的行为或作虚假、引人误解宣传，产生不良后果；侵犯未成年人及其父母或者其他监护人合法权益"])

@[legal_model] def art52Grounds : LegalModel (List Art52Ground) :=
  (⟨⟨.registered "cn_06_028", "2021-10-23", .ordinary 52, "1"⟩,
    "（一）未依法办理设立手续；\n（二）从事超出许可业务范围的行为或作虚假、引人误解宣传，产生不良后果；\n（三）侵犯未成年人及其父母或者其他监护人合法权益。"⟩ : LawSource.SourceText).literalModel
    "第 52 条所列三项家庭教育服务机构追责情形。"
    "逐项覆盖第 52 条第 1 款三项列举原文。"
    [.unestablished, .outOfScopeOrFalseAds, .rightsInfringement]

@[legal_model] def art52GroundsMapping : LegalModel.EnumerationMapping art52Grounds :=
  art52Grounds.mapAtoms
    [("未依法办理设立手续", .unestablished),
     ("从事超出许可业务范围的行为或作虚假、引人误解宣传，产生不良后果", .outOfScopeOrFalseAds),
     ("侵犯未成年人及其父母或者其他监护人合法权益", .rightsInfringement)]

end CnLaw.Semantics.Social.FamilyEducation.Interventions
