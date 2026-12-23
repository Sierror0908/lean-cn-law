import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 中小企业遭遇强制活动、检查和收费时的保护
《中华人民共和国中小企业促进法》2017-09-01 修订，2018-01-01 施行。
https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250306_1958895.html

第52、56条区分行为依据与检查组织。第55条第2款首分句进入第54条，
再与强制参加活动等事由一起进入第60条。一次核对同一中小企业的一组相关事实。
各项事实均由外部核定，未查清保留未定。否定只排除相应路径。
-/

namespace CnLaw.Semantics.Economic.SMESafeguards.InspectionsAndCharges
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans (localGovernmentType)

@[legal_model] def governments : LegalModel (List OrgType) :=
  ⟨{ source := .inEdition ⟨"cn_05_033", "2017-09-01"⟩ 52 "1"
        "地方各级人民政府应当依法实施行政许可，依法开展管理工作，不得实施没有法律、法规依据的检查，不得强制或者变相强制中小企业参加考核、评比、表彰、培训等活动。"
     methods := [.literal]
     conclusion := "地方各级均在内，不把后文查处部门的县级起点移到行为主体上。"
     scopeNote := "仅识别第52条的主体类别，具体行为归属另核。" },
   [localGovernmentType]⟩

@[legal_model] def governmentTerms : LegalModel.EnumerationMapping governments :=
  { entries := [("地方各级人民政府", [localGovernmentType])] }

@[legal_model, legal_organization_use] def governmentRefs :
    OrganizationReferences governmentTerms := ⟨fun t => some (.organizationType t)⟩

/-- 被要求参加的活动类别。未明列活动的涵摄另核。 -/
@[legal_model, legal_non_action] inductive Activity where
  | assessment | ranking | commendation | training
  deriving DecidableEq, Repr

@[legal_model] def activities : LegalModel (List Activity) :=
  ⟨{ governments.reading with
     conclusion := "列出四类活动，等字所及的其他活动单独核定。"
     scopeNote := "活动属于列举范围仍须查明是否存在强制。" },
   [.assessment, .ranking, .commendation, .training]⟩

@[legal_model] def activityTerms : LegalModel.EnumerationMapping activities :=
  { entries := [("考核", [.assessment]), ("评比", [.ranking]),
                ("表彰", [.commendation]), ("培训", [.training])] }

/-- 每类活动分别查是否被要求参加，避免把不同活动上的强制事实混用。 -/
@[legal_model] structure Participation where
  compelled : Activity → FactStatus
  disguised : Activity → FactStatus
  otherCoveredCoercion : FactStatus

@[legal_model] def coercion : LegalModel (Participation → FactStatus) :=
  ⟨{ governments.reading with
     conclusion := "任一项直接或变相强制即满足行为要件，其他同类强制独立保留。"
     scopeNote := "仅判断行为，未判断行为人。"
     externalFacts := ["各项强制事实，未列活动的同类性及强制事实。"] },
   fun p => activities.expected.foldr
     (fun a rest => ((p.compelled a).or (p.disguised a)).or rest) p.otherCoveredCoercion⟩

/-- 分别返回无依据检查和强制参加活动两项禁止的违反状态。 -/
@[legal_model] def localViolations :
    LegalModel (FactStatus → FactStatus → FactStatus → Participation → FactStatus × FactStatus) :=
  ⟨{ governments.reading with
     conclusion := "检查须查法律或法规依据，禁止强制参加活动不以发生检查为前提。"
     scopeNote := "只核两项禁止，不评价许可和一般管理工作。"
     externalFacts := ["行为是否归属于所列政府、检查事实、是否有法律或法规依据、参加活动情况。"] },
   fun localActor inspection basis p =>
     (localActor.and (inspection.and basis.not), localActor.and (coercion.expected p))⟩

theorem inspection_basis (b : FactStatus) (p : Participation) :
    (localViolations.expected .established .established b p).1 = b.not := by
  cases b <;> rfl

theorem disguised_training (p : Participation) (h : p.disguised .training = .established)
    (basis : FactStatus) :
    localViolations.expected .established .negated basis p = (.negated, .established) := by
  have right (x : FactStatus) : x.or .established = .established := by cases x <;> rfl
  have left (x : FactStatus) : FactStatus.established.or x = .established := by rfl
  simp only [localViolations, coercion, activities, List.foldr_cons, List.foldr_nil, h, right, left]
  rfl

/-- 同部门合并义务和本级政府组织合并或联合检查的义务。 -/
@[legal_model] structure Coordination where
  departmental : FactStatus
  governmentOrganized : FactStatus
  deriving DecidableEq

/-- 对同一拟合并组计项，能否合并按对应路径核定。 -/
@[legal_model] def coordinate :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus → Coordination) :=
  ⟨{ source := governments.reading.source.atPosition 56 "1"
        "县级以上地方各级人民政府有关部门对中小企业实施监督检查应当依法进行，建立随机抽查机制。同一部门对中小企业实施的多项监督检查能够合并进行的，应当合并进行；不同部门对中小企业实施的多项监督检查能够合并完成的，由本级人民政府组织有关部门实施合并或者联合检查。"
     methods := [.literal, .systematic]
     conclusion := "承接首句的部门范围。同一部门应合并，不同部门由本级政府组织，允许合并或联合。"
     scopeNote := "只核第二句。不同层级如何协调另核，不从合并推断检查本身合法。"
     assumptions := ["多项按至少两项，混合计划可分别核对其中各组。"]
     externalFacts := ["县级以上地方政府有关部门对中小企业监督检查的场景、项数、部门是否相同、可合并性。"] },
   fun covered count same feasible =>
     let multiple := match count with
       | none => FactStatus.undetermined
       | some n => FactStatus.ofBool (decide (2 ≤ n))
     let required := (covered.and multiple).and feasible
     ⟨required.and same, required.and same.not⟩⟩

theorem below_multiple (c s f : FactStatus) (n : Nat) (h : n < 2) :
    coordinate.expected c (some n) s f = ⟨.negated, .negated⟩ := by
  cases c <;> simp [coordinate, Nat.not_le.mpr h, FactStatus.ofBool, FactStatus.and]

theorem multiple_routes (n : Nat) (h : 2 ≤ n) (s : FactStatus) :
    coordinate.expected .established (some n) s .established = ⟨s, s.not⟩ := by
  cases s <;> simp [coordinate, h, FactStatus.ofBool, FactStatus.and, FactStatus.not]

theorem unknown_count (c s f : FactStatus) :
    (coordinate.expected c none s f).departmental ≠ .established ∧
    (coordinate.expected c none s f).governmentOrganized ≠ .established := by
  cases c <;> cases s <;> cases f <;> decide

example : coordinate.expected .established none .negated .established =
    ⟨.negated, .undetermined⟩ := by decide

theorem infeasible (c s : FactStatus) (n : Option Nat) :
    coordinate.expected c n s .negated = ⟨.negated, .negated⟩ := by
  unfold coordinate
  simp only
  cases c.and (match n with
    | none => FactStatus.undetermined
    | some k => FactStatus.ofBool (decide (2 ≤ k))) <;> rfl

example : coordinate.expected .established (some 1) .established .established =
    ⟨.negated, .negated⟩ := by decide
example : coordinate.expected .established (some 2) .negated .established =
    ⟨.negated, .established⟩ := by decide
example : coordinate.expected .established (some 3) .established .established =
    ⟨.established, .negated⟩ := by decide

/-- 针对同一收费要求。提标、扩围分别核定有无授权。 -/
@[legal_model] structure Charge where
  administrative : FactStatus
  listed : FactStatus
  unauthorizedIncrease : FactStatus
  unauthorizedExtension : FactStatus

@[legal_model] def feeBreach : LegalModel (Charge → FactStatus) :=
  ⟨{ source := governments.reading.source.atPosition 55 "2"
        "任何单位不得对中小企业执行目录清单之外的行政事业性收费，不得对中小企业擅自提高收费标准、扩大收费范围；严禁以各种方式强制中小企业赞助捐赠、订购报刊、加入社团、接受指定服务；严禁行业组织依靠代行政府职能或者利用行政资源擅自设立收费项目、提高收费标准。"
     methods := [.literal]
     conclusion := "目录外一支须属行政事业性收费。擅自提标或扩围单列，不以目录外为条件。"
     scopeNote := "仅核第一分句。对提标扩围禁令的适用范围须另核，不据此认定一般市场调价违法。"
     externalFacts := ["收费性质、适用目录收录情况、构成本条擅自提标或扩围的事实。"] },
   fun x => (x.administrative.and x.listed.not).or
     (x.unauthorizedIncrease.or x.unauthorizedExtension)⟩

theorem listed_still_restricted (a i e : FactStatus) :
    feeBreach.expected ⟨a, .established, i, e⟩ = .established ↔
      i = .established ∨ e = .established := by
  cases a <;> cases i <;> cases e <;> decide

theorem catalogue_scope (a l : FactStatus) :
    feeBreach.expected ⟨a, l, .negated, .negated⟩ = a.and l.not := by
  cases a <;> cases l <;> rfl

/-- 同一单位对该企业的行为。收费违反其他法律法规的事实单独保留。 -/
@[legal_model] structure Exaction where
  unitActor : FactStatus
  charging : FactStatus
  terms : Charge
  otherFeeViolation : FactStatus
  fine : FactStatus
  fineBasis : FactStatus
  levy : FactStatus

/-- 违反第54条，同时构成企业拒绝和举报、控告的依据。 -/
@[legal_model] def refusal : LegalModel (Exaction → FactStatus) :=
  ⟨{ source := governments.reading.source.atPosition 54 "1"
        "任何单位不得违反法律、法规向中小企业收取费用，不得实施没有法律、法规依据的罚款，不得向中小企业摊派财物。中小企业对违反上述规定的行为有权拒绝和举报、控告。"
     methods := [.literal, .systematic]
     supporting := [⟨feeBreach.reading.source, .relatedProvision, "本法自身的收费禁令也是法律依据。"⟩]
     conclusion := "违法收费、无依据罚款、摊派财物任一成立即可。仅罚款一支取依据的否定。"
     scopeNote := "核拒绝和举报、控告的共同依据，不判断权利已行使或款项已返还。"
     externalFacts := ["单位身份、收费及违法事由、罚款及其法律法规依据、摊派财物事实。"] },
   fun x => x.unitActor.and
     ((x.charging.and ((feeBreach.expected x.terms).or x.otherFeeViolation)).or
       ((x.fine.and x.fineBasis.not).or x.levy))⟩

theorem refusal_iff (x : Exaction) :
    refusal.expected x = .established ↔ x.unitActor = .established ∧
      ((x.charging = .established ∧
        (feeBreach.expected x.terms = .established ∨ x.otherFeeViolation = .established)) ∨
       (x.fine = .established ∧ x.fineBasis = .negated) ∨ x.levy = .established) := by
  have disj (a b : FactStatus) : a.or b = .established ↔
      a = .established ∨ b = .established := by cases a <;> cases b <;> decide
  have neg (a : FactStatus) : a.not = .established ↔ a = .negated := by cases a <;> decide
  simp only [refusal, FactStatus.and_eq_established_iff, disj, neg]

theorem catalogue_to_refusal (x : Exaction) (i e : FactStatus) :
    refusal.expected { x with
      unitActor := .established, charging := .established,
      terms := ⟨.established, .negated, i, e⟩ } = .established := by rfl

theorem fine_alone (t : Charge) (b : FactStatus) :
    refusal.expected ⟨.established, .negated, t, .undetermined, .established, b, .negated⟩ =
      b.not := by cases b <;> rfl

/-- 第60条不把行为人限于地方政府。其他违法收费等包括第54条以外的违法依据。 -/
@[legal_model] structure CaseFacts where
  participation : Participation
  demand : Exaction
  otherIllegalExaction : FactStatus
  otherInfringement : FactStatus

/-- 对同一部门和一名待核人员分别返回查处义务、依法处分的适用状态。 -/
@[legal_model] def enforcement :
    LegalModel (CaseFacts → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := governments.reading.source.atPosition 60 "1"
        "县级以上地方各级人民政府有关部门在各自职责范围内，对强制或者变相强制中小企业参加考核、评比、表彰、培训等活动的行为，违法向中小企业收费、罚款、摊派财物的行为，以及其他侵犯中小企业合法权益的行为进行查处，并对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨coercion.reading.source, .relatedProvision, "复用强制行为要件，不移入第52条主体限制。"⟩,
       ⟨refusal.reading.source, .relatedProvision, "复用违法行为，不要求企业先拒绝或举报。"⟩]
     conclusion := "县级以上地方政府有关部门在职责内查处。处分另查直接负责的主管人员或其他直接责任人员身份。"
     scopeNote := "保留其他侵权事由。不推断处分种类、程序或已经作出处分。"
     externalFacts := ["行为、其他侵权、部门层级和身份、职责范围、两类直接责任归属。"] },
   fun x department withinDuty supervisor otherResponsible =>
     let grounds := (coercion.expected x.participation).or
       ((refusal.expected x.demand).or (x.otherIllegalExaction.or x.otherInfringement))
     let investigate := (department.and withinDuty).and grounds
     (investigate, investigate.and (supervisor.or otherResponsible))⟩

theorem outside_duty (x : CaseFacts) (d s r : FactStatus) :
    enforcement.expected x d .negated s r = (.negated, .negated) := by cases d <;> rfl

theorem direct_responsibility (x : CaseFacts) (d w s r : FactStatus) :
    (enforcement.expected x d w s r).2 = .established ↔
      (enforcement.expected x d w s r).1 = .established ∧
      (s = .established ∨ r = .established) := by
  simp only [enforcement, FactStatus.and_eq_established_iff]
  have disj (a b : FactStatus) : a.or b = .established ↔
      a = .established ∨ b = .established := by cases a <;> cases b <;> decide
  rw [disj s r]

theorem investigation_without_discipline (x : CaseFacts)
    (h : refusal.expected x.demand = .established) :
    enforcement.expected x .established .established .negated .negated =
      (.established, .negated) := by
  simp only [enforcement, h]
  cases coercion.expected x.participation <;> rfl

theorem residual_ground (x : CaseFacts) (h : x.otherInfringement = .established)
    (s r : FactStatus) :
    (enforcement.expected x .established .established s r).1 = .established := by
  have right (a : FactStatus) : a.or .established = .established := by cases a <;> rfl
  simp only [enforcement, h, right]
  rfl

/-- 行为人非地方政府时，第52条主体不符，不消灭第60条的独立查处事由。 -/
theorem coercion_beyond_government (x : CaseFacts) (h : coercion.expected x.participation = .established)
    (s r : FactStatus) :
    (localViolations.expected .negated .negated .undetermined x.participation).2 = .negated ∧
    (enforcement.expected x .established .established s r).1 = .established := by
  simp only [enforcement, h]
  exact ⟨rfl, rfl⟩

example : coercion.expected ⟨fun _ => .negated, fun _ => .negated, .undetermined⟩ =
    .undetermined := by decide

example : enforcement.expected
    ⟨⟨fun _ => .negated, fun _ => .negated, .negated⟩,
     ⟨.established, .established, ⟨.established, .established, .negated, .negated⟩,
      .negated, .negated, .undetermined, .negated⟩, .negated, .negated⟩
    .established .established .established .negated = (.negated, .negated) := by decide

-- 固定跨条引用的条款位置和机关投影，防止计算不变时错移法源。
example : [localViolations.reading.source, refusal.reading.source, feeBreach.reading.source,
    coordinate.reading.source, enforcement.reading.source].map
      (fun t => (t.provision.article, t.provision.paragraph)) =
    [(52, "1"), (54, "1"), (55, "2"), (56, "1"), (60, "1")] := by rfl

example : governmentRefs.referent localGovernmentType =
    some (.organizationType localGovernmentType) := by rfl

/-! ## 逐条机器核验投影（第52、54、55、56、60条） -/

@[legal_model, legal_non_action] inductive SafeguardNormClause where
  | art52p1LicenseAndAdmin
  | art52p1NoUnlawfulInspectionOrCoercion
  | art54p1NoIllegalExaction
  | art54p1RightToRefuseAndReport
  | art55p1CatalogueSystem
  | art55p2NoExtraCatalogueOrRateHike
  | art55p2NoForcedSponsorshipOrServices
  | art55p2NoTradeAssocAbuse
  | art56p1LawfulInspectionAndRandomCheck
  | art56p1SameDeptMerge
  | art56p1CrossDeptJointCheck
  | art60p1InvestigateAndDiscipline
  deriving DecidableEq, Repr

@[legal_model] def art52p1DutyModel : LegalModel (List SafeguardNormClause) :=
  (governments.reading.source.atPosition 52 "1"
    "地方各级人民政府应当依法实施行政许可，依法开展管理工作").literalModel
    "地方各级人民政府应当依法实施行政许可并依法开展管理工作。"
    "仅核对第52条第1款前段依法许可与管理义务。"
    [.art52p1LicenseAndAdmin]

@[legal_model] def art52p1DutyMapping : LegalModel.EnumerationMapping art52p1DutyModel :=
  art52p1DutyModel.mapSingleExplicit "地方各级人民政府应当依法实施行政许可，依法开展管理工作" [.art52p1LicenseAndAdmin]

@[norm_projection] def art52p1DutyProjection : LegalModel.EnumerationProjection art52p1DutyModel :=
  art52p1DutyMapping.statement .duty "地方各级人民政府"
    (decode := art52p1DutyMapping.decodeExact
      "依法实施行政许可，依法开展管理工作"
      "地方各级人民政府应当依法实施行政许可，依法开展管理工作")

@[legal_model] def art52p1BanModel : LegalModel (List SafeguardNormClause) :=
  (governments.reading.source.atPosition 52 "1"
    "不得实施没有法律、法规依据的检查，不得强制或者变相强制中小企业参加考核、评比、表彰、培训等活动。").literalModel
    "地方各级人民政府不得实施无依据检查，不得强制或变相强制中小企业参加考核、评比、表彰、培训等活动。"
    "仅核对第52条第1款后段禁止性规范。"
    [.art52p1NoUnlawfulInspectionOrCoercion]

@[legal_model] def art52p1BanMapping : LegalModel.EnumerationMapping art52p1BanModel :=
  art52p1BanModel.mapSingleExplicit "不得实施没有法律、法规依据的检查，不得强制或者变相强制中小企业参加考核、评比、表彰、培训等活动"
  [.art52p1NoUnlawfulInspectionOrCoercion]

@[norm_projection] def art52p1BanProjection : LegalModel.EnumerationProjection art52p1BanModel :=
  art52p1BanMapping.statement .prohibition "地方各级人民政府"
    (decode := art52p1BanMapping.decodeExact
      "实施没有法律、法规依据的检查，强制或者变相强制中小企业参加考核、评比、表彰、培训等活动"
      "不得实施没有法律、法规依据的检查，不得强制或者变相强制中小企业参加考核、评比、表彰、培训等活动")

@[legal_model] def art54p1BanModel : LegalModel (List SafeguardNormClause) :=
  (governments.reading.source.atPosition 54 "1"
    "任何单位不得违反法律、法规向中小企业收取费用，不得实施没有法律、法规依据的罚款，不得向中小企业摊派财物。").literalModel
    "任何单位不得违法向中小企业收费、实施无依据罚款或摊派财物。"
    "仅核对第54条第1款前句禁止规范。"
    [.art54p1NoIllegalExaction]

@[legal_model] def art54p1BanMapping : LegalModel.EnumerationMapping art54p1BanModel :=
  art54p1BanModel.mapSingleExplicit "任何单位不得违反法律、法规向中小企业收取费用，不得实施没有法律、法规依据的罚款，不得向中小企业摊派财物" [.art54p1NoIllegalExaction]

@[norm_projection] def art54p1BanProjection : LegalModel.EnumerationProjection art54p1BanModel :=
  art54p1BanMapping.statement .prohibition "任何单位"
    (decode := art54p1BanMapping.decodeExact
      "违反法律、法规向中小企业收取费用，实施没有法律、法规依据的罚款，向中小企业摊派财物"
      "任何单位不得违反法律、法规向中小企业收取费用，不得实施没有法律、法规依据的罚款，不得向中小企业摊派财物")

@[legal_model] def art54p1RightModel : LegalModel (List SafeguardNormClause) :=
  (governments.reading.source.atPosition 54 "1"
    "中小企业对违反上述规定的行为有权拒绝和举报、控告。").literalModel
    "中小企业对违反前句禁止规定的行为有权拒绝、举报与控告。"
    "仅核对第54条第1款后句权利规范。"
    [.art54p1RightToRefuseAndReport]

@[legal_model] def art54p1RightMapping : LegalModel.EnumerationMapping art54p1RightModel :=
  art54p1RightModel.mapSingleExplicit "中小企业对违反上述规定的行为有权拒绝和举报、控告" [.art54p1RightToRefuseAndReport]

@[norm_projection] def art54p1RightProjection : LegalModel.EnumerationProjection art54p1RightModel :=
  art54p1RightMapping.statement .right "中小企业"
    (decode := art54p1RightMapping.decodeExact
      "对违反上述规定的行为拒绝和举报、控告"
      "中小企业对违反上述规定的行为有权拒绝和举报、控告")

@[legal_model] def art55p1Model : LegalModel (List SafeguardNormClause) :=
  (governments.reading.source.atPosition 55 "1"
    "国家建立和实施涉企行政事业性收费目录清单制度，收费目录清单及其实施情况向社会公开，接受社会监督。").literalModel
    "国家建立并公开实施涉企行政事业性收费目录清单制度并接受社会监督。"
    "仅核对第55条第1款。"
    [.art55p1CatalogueSystem]

@[legal_model] def art55p1Mapping : LegalModel.EnumerationMapping art55p1Model :=
  art55p1Model.mapSingleExplicit "国家建立和实施涉企行政事业性收费目录清单制度，收费目录清单及其实施情况向社会公开，接受社会监督" [.art55p1CatalogueSystem]

@[norm_projection] def art55p1Projection : LegalModel.EnumerationProjection art55p1Model :=
  art55p1Mapping.statement .duty "国家"
    (decode := art55p1Mapping.decodeExact
      "建立和实施涉企行政事业性收费目录清单制度，收费目录清单及其实施情况向社会公开，接受社会监督"
      "国家建立和实施涉企行政事业性收费目录清单制度，收费目录清单及其实施情况向社会公开，接受社会监督")

@[legal_model] def art55p2Clause1Model : LegalModel (List SafeguardNormClause) :=
  (governments.reading.source.atPosition 55 "2"
    "任何单位不得对中小企业执行目录清单之外的行政事业性收费，不得对中小企业擅自提高收费标准、扩大收费范围").literalModel
    "任何单位不得对中小企业执行目录外行政事业性收费或擅自提标、扩围。"
    "仅核对第55条第2款第一分句。"
    [.art55p2NoExtraCatalogueOrRateHike]

@[legal_model] def art55p2Clause1Mapping : LegalModel.EnumerationMapping art55p2Clause1Model :=
  art55p2Clause1Model.mapSingleExplicit "任何单位不得对中小企业执行目录清单之外的行政事业性收费，不得对中小企业擅自提高收费标准、扩大收费范围"
  [.art55p2NoExtraCatalogueOrRateHike]

@[norm_projection] def art55p2Clause1Projection : LegalModel.EnumerationProjection art55p2Clause1Model :=
  art55p2Clause1Mapping.statement .prohibition "任何单位"
    (decode := art55p2Clause1Mapping.decodeExact
      "对中小企业执行目录清单之外的行政事业性收费，对中小企业擅自提高收费标准、扩大收费范围"
      "任何单位不得对中小企业执行目录清单之外的行政事业性收费，不得对中小企业擅自提高收费标准、扩大收费范围")

@[legal_model] def art55p2Clause2Model : LegalModel (List SafeguardNormClause) :=
  (governments.reading.source.atPosition 55 "2"
    "严禁以各种方式强制中小企业赞助捐赠、订购报刊、加入社团、接受指定服务").literalModel
    "严禁任何单位以各种方式强制中小企业赞助捐赠、订购报刊、加入社团或接受指定服务。"
    "仅核对第55条第2款第二分句。"
    [.art55p2NoForcedSponsorshipOrServices]

@[legal_model] def art55p2Clause2Mapping : LegalModel.EnumerationMapping art55p2Clause2Model :=
  art55p2Clause2Model.mapSingleExplicit "严禁以各种方式强制中小企业赞助捐赠、订购报刊、加入社团、接受指定服务" [.art55p2NoForcedSponsorshipOrServices]

@[norm_projection] def art55p2Clause2Projection : LegalModel.EnumerationProjection art55p2Clause2Model :=
  art55p2Clause2Mapping.statement .prohibition "任何单位"
    (decode := art55p2Clause2Mapping.decodeExact
      "以各种方式强制中小企业赞助捐赠、订购报刊、加入社团、接受指定服务"
      "严禁以各种方式强制中小企业赞助捐赠、订购报刊、加入社团、接受指定服务")

@[legal_model] def art55p2Clause3Model : LegalModel (List SafeguardNormClause) :=
  (governments.reading.source.atPosition 55 "2"
    "严禁行业组织依靠代行政府职能或者利用行政资源擅自设立收费项目、提高收费标准。").literalModel
    "严禁行业组织依靠代行政府职能或利用行政资源擅自设立收费项目、提高收费标准。"
    "仅核对第55条第2款第三分句。"
    [.art55p2NoTradeAssocAbuse]

@[legal_model] def art55p2Clause3Mapping : LegalModel.EnumerationMapping art55p2Clause3Model :=
  art55p2Clause3Model.mapSingleExplicit "严禁行业组织依靠代行政府职能或者利用行政资源擅自设立收费项目、提高收费标准" [.art55p2NoTradeAssocAbuse]

@[norm_projection] def art55p2Clause3Projection : LegalModel.EnumerationProjection art55p2Clause3Model :=
  art55p2Clause3Mapping.statement .prohibition "行业组织"
    (decode := art55p2Clause3Mapping.decodeExact
      "依靠代行政府职能或者利用行政资源擅自设立收费项目、提高收费标准"
      "严禁行业组织依靠代行政府职能或者利用行政资源擅自设立收费项目、提高收费标准")

@[legal_model] def art56p1Clause1Model : LegalModel (List SafeguardNormClause) :=
  (governments.reading.source.atPosition 56 "1"
    "县级以上地方各级人民政府有关部门对中小企业实施监督检查应当依法进行，建立随机抽查机制。").literalModel
    "县级以上地方政府有关部门对中小企业实施监督检查应当依法进行并建立随机抽查机制。"
    "仅核对第56条第1款第一句。"
    [.art56p1LawfulInspectionAndRandomCheck]

@[legal_model] def art56p1Clause1Mapping : LegalModel.EnumerationMapping art56p1Clause1Model :=
  art56p1Clause1Model.mapSingleExplicit "县级以上地方各级人民政府有关部门对中小企业实施监督检查应当依法进行，建立随机抽查机制"
  [.art56p1LawfulInspectionAndRandomCheck]

@[norm_projection] def art56p1Clause1Projection : LegalModel.EnumerationProjection art56p1Clause1Model :=
  art56p1Clause1Mapping.statement .duty "县级以上地方各级人民政府有关部门"
    (decode := art56p1Clause1Mapping.decodeExact
      "依法进行监督检查，建立随机抽查机制"
      "县级以上地方各级人民政府有关部门对中小企业实施监督检查应当依法进行，建立随机抽查机制")

@[legal_model] def art56p1Clause2Model : LegalModel (List SafeguardNormClause) :=
  (governments.reading.source.atPosition 56 "1"
    "同一部门对中小企业实施的多项监督检查能够合并进行的，应当合并进行").literalModel
    "同一部门对中小企业实施的多项监督检查能够合并进行的应当合并进行。"
    "仅核对第56条第1款第二句前分句。"
    [.art56p1SameDeptMerge]

@[legal_model] def art56p1Clause2Mapping : LegalModel.EnumerationMapping art56p1Clause2Model :=
  art56p1Clause2Model.mapSingleExplicit "同一部门对中小企业实施的多项监督检查能够合并进行的，应当合并进行" [.art56p1SameDeptMerge]

@[norm_projection] def art56p1Clause2Projection : LegalModel.EnumerationProjection art56p1Clause2Model :=
  art56p1Clause2Mapping.statement .procedure "同一部门"
    (decode := art56p1Clause2Mapping.decodeExact
      "对中小企业实施的多项监督检查能够合并进行的，应当合并进行"
      "同一部门对中小企业实施的多项监督检查能够合并进行的，应当合并进行")
    (prerequisites := ["多项监督检查能够合并进行"])

@[legal_model] def art56p1Clause3Model : LegalModel (List SafeguardNormClause) :=
  (governments.reading.source.atPosition 56 "1"
    "不同部门对中小企业实施的多项监督检查能够合并完成的，由本级人民政府组织有关部门实施合并或者联合检查。").literalModel
    "不同部门对中小企业实施的多项监督检查能够合并完成的，由本级人民政府组织实施合并或联合检查。"
    "仅核对第56条第1款第二句后分句。"
    [.art56p1CrossDeptJointCheck]

@[legal_model] def art56p1Clause3Mapping : LegalModel.EnumerationMapping art56p1Clause3Model :=
  art56p1Clause3Model.mapSingleExplicit "不同部门对中小企业实施的多项监督检查能够合并完成的，由本级人民政府组织有关部门实施合并或者联合检查"
  [.art56p1CrossDeptJointCheck]

@[norm_projection] def art56p1Clause3Projection : LegalModel.EnumerationProjection art56p1Clause3Model :=
  art56p1Clause3Mapping.statement .procedure "不同部门"
    (decode := art56p1Clause3Mapping.decodeExact
      "对中小企业实施的多项监督检查能够合并完成的，由本级人民政府组织有关部门实施合并或者联合检查"
      "不同部门对中小企业实施的多项监督检查能够合并完成的，由本级人民政府组织有关部门实施合并或者联合检查")
    (prerequisites := ["多项监督检查能够合并完成"])

@[legal_model] def art60p1Model : LegalModel (List SafeguardNormClause) :=
  enforcement.reading.source.literalModel
    "县级以上地方政府有关部门在职责范围内对强制参加活动、违法收费罚款摊派等侵权行为查处并依法处分直接责任人员。"
    "仅核对第60条第1款。"
    [.art60p1InvestigateAndDiscipline]

@[legal_model] def art60p1Mapping : LegalModel.EnumerationMapping art60p1Model :=
  art60p1Model.mapSingleExplicit "县级以上地方各级人民政府有关部门在各自职责范围内，对强制或者变相强制中小企业参加考核、评比、表彰、培训等活动的行为，违法向中小企业收费、罚款、摊派财物的行为，以及其他侵犯中小企业合法权益的行为进行查处，并对直接负责的主管人员和其他直接责任人员依法给予处分"
  [.art60p1InvestigateAndDiscipline]

@[norm_projection] def art60p1Projection : LegalModel.EnumerationProjection art60p1Model :=
  art60p1Mapping.statement .penalty "县级以上地方各级人民政府有关部门"
    (decode := art60p1Mapping.decodeExact
      "对强制或者变相强制中小企业参加考核、评比、表彰、培训等活动的行为，违法向中小企业收费、罚款、摊派财物的行为，以及其他侵犯中小企业合法权益的行为进行查处，并对直接负责的主管人员和其他直接责任人员依法给予处分"
      "县级以上地方各级人民政府有关部门在各自职责范围内，对强制或者变相强制中小企业参加考核、评比、表彰、培训等活动的行为，违法向中小企业收费、罚款、摊派财物的行为，以及其他侵犯中小企业合法权益的行为进行查处，并对直接负责的主管人员和其他直接责任人员依法给予处分")
    (prerequisites := ["存在强制或者变相强制参加活动、违法收费罚款摊派、其他侵犯合法权益的行为"])

end CnLaw.Semantics.Economic.SMESafeguards.InspectionsAndCharges
