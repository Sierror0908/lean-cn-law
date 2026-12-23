import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 职业教育法中的上岗培训、学徒培养协议和证书用途
《中华人民共和国职业教育法》2022-04-20 修订，2022-05-01 施行。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202304/t20230428_3083946.html
-/

namespace CnLaw.Semantics.Administrative.VocationalEducation.TrainingPathways
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的确证条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "并列条件至少有一项已排除才可确证其缺失"]
private theorem missing (a b : FactStatus) :
    (a.and b).not = .established ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "未定事实不能作反面认定"]
private theorem absent (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 同一企业招用的劳动者可以同时落入两类工种。 -/
@[legal_model] structure Worker where
  technicalTrade : FactStatus
  preDutySafety : FactStatus
  preDutyTechnique : FactStatus
  specifiedOccupation : FactStatus
  trained : FactStatus
  occupationalQualification : FactStatus
  specialOperationQualification : FactStatus

@[legal_model] structure Gaps where
  technical : FactStatus
  specified : FactStatus

@[legal_model] def onboarding : LegalModel (Worker → Gaps) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 24, "2"⟩,
        "企业应当按照国家有关规定实行培训上岗制度。企业招用的从事技术工种的劳动者，上岗前必须进行安全生产教育和技术培训；招用的从事涉及公共安全、人身健康、生命财产安全等特定职业（工种）的劳动者，必须经过培训并依法取得职业资格或者特种作业资格。"⟩
     methods := [.literal]
     conclusion := "技术工种上岗前须有安全生产教育和技术培训。特定职业须经培训并依法取得适用的两类资格之一。"
     scopeNote := "各自返回相应工种的要件缺口。两类工种可以交叠，两项培训事实按各自标准取证。"
     externalFacts := ["技术工种和特定职业的适用性、上岗前教育培训及特定职业培训分别核定。",
       "只计依法取得且适用于本岗位的职业资格或特种作业资格。"] },
   fun w =>
     ⟨w.technicalTrade.and (w.preDutySafety.and w.preDutyTechnique).not,
      w.specifiedOccupation.and (w.trained.and
        (w.occupationalQualification.or w.specialOperationQualification)).not⟩⟩

theorem technical_gap_iff (w : Worker) :
    (onboarding.expected w).technical = .established ↔ w.technicalTrade = .established ∧
      (w.preDutySafety = .negated ∨ w.preDutyTechnique = .negated) := by
  simp only [onboarding, FactStatus.and_eq_established_iff, missing]

theorem specified_gap_iff (w : Worker) :
    (onboarding.expected w).specified = .established ↔
      w.specifiedOccupation = .established ∧ (w.trained = .negated ∨
        w.occupationalQualification = .negated ∧ w.specialOperationQualification = .negated) := by
  simp only [onboarding, FactStatus.and_eq_established_iff, missing, FactStatus.or_eq_negated_iff]

theorem overlapping_trades (s q : FactStatus) :
    let gaps := onboarding.expected
      ⟨.established, s, .established, .established, .established, q, .established⟩
    gaps.technical = s.not ∧ gaps.specified = .negated := by
  cases s <;> cases q <;> exact ⟨rfl, rfl⟩

/-- 两项分别核对联合办学和委托实施职业教育的合同缺口。 -/
@[legal_model] structure Cooperation where
  jointGap : FactStatus
  mandateGap : FactStatus

@[legal_model] def contracts :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Cooperation) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 28, "1"⟩,
        "联合举办职业学校、职业培训机构的，举办者应当签订联合办学协议，约定各方权利义务。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_029", "2022-04-20", 28, "3"⟩,
        "行业主管部门、工会等群团组织、行业组织、企业、事业单位等委托学校、职业培训机构实施职业教育的，应当签订委托合同。"⟩, .relatedProvision, "委托实施职业教育另查委托合同。"⟩]
     conclusion := "联合举办要签订联合办学协议且约定权利义务。委托场景另查是否签订委托合同。"
     scopeNote := "核同一合作项目中各项义务，允许并存。未要求必须制作不同的纸质文件。"
     externalFacts := ["联合举办关系、联合办学协议签订及权利义务约定情况。",
       "是否属于第三款委托关系，委托合同是否签订。"] },
   fun joint signed terms entrusted mandate =>
     ⟨joint.and (signed.and terms).not, entrusted.and mandate.not⟩⟩

theorem joint_gap_iff (j s t e m : FactStatus) :
    (contracts.expected j s t e m).jointGap = .established ↔
      j = .established ∧ (s = .negated ∨ t = .negated) := by
  simp only [contracts, FactStatus.and_eq_established_iff, missing]

theorem mandate_gap_iff (j s t e m : FactStatus) :
    (contracts.expected j s t e m).mandateGap = .established ↔
      e = .established ∧ m = .negated := by
  simp only [contracts, FactStatus.and_eq_established_iff, absent]

theorem signed_without_terms (m : FactStatus) :
    let gaps := contracts.expected .established .established .negated .established m
    gaps.jointGap = .established ∧ gaps.mandateGap = m.not := by
  cases m <;> exact ⟨rfl, rfl⟩

@[legal_model] def apprenticeshipGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 30, "2"⟩,
        "企业与职业学校联合招收学生，以工学结合的方式进行学徒培养的，应当签订学徒培养协议。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_029", "2022-04-20", 30, "1"⟩,
        "国家推行中国特色学徒制，引导企业按照岗位总量的一定比例设立学徒岗位，鼓励和支持有技术技能人才培养能力的企业特别是产教融合型企业与职业学校、职业培训机构开展合作，对新招用职工、在岗职工和转岗职工进行学徒培训，或者与职业学校联合招收学生，以工学结合的方式进行学徒培养。有关企业可以按照规定享受补贴。"⟩, .relatedProvision,
        "第一款还列有职工培训，不能把该事实直接代入第二款联合招收学生条件。"⟩]
     conclusion := "企业与职业学校联合招收学生并以工学结合方式培养学徒时，须签订学徒培养协议。"
     scopeNote := "仅核第二款协议缺口，不评价其他劳动合同、补贴或一般校企合作义务。"
     externalFacts := ["联合招生主体和对象、工学结合学徒培养方式及协议签订情况。"] },
   fun recruited integrated signed => recruited.and (integrated.and signed.not)⟩

theorem apprenticeship_gap_iff (r i s : FactStatus) :
    apprenticeshipGap.expected r i s = .established ↔
      r = .established ∧ i = .established ∧ s = .negated := by
  simp only [apprenticeshipGap, FactStatus.and_eq_established_iff, absent]

theorem no_joint_recruitment (i s : FactStatus) :
    apprenticeshipGap.expected .negated i s = .negated := by rfl

theorem distinct_agreements (s : FactStatus) :
    (contracts.expected .established .established .established .established .established).jointGap =
      .negated ∧ apprenticeshipGap.expected .established .established s = s.not := by
  cases s <;> exact ⟨rfl, rfl⟩

@[legal_model] def trainingCertificate :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 51, "1"⟩,
        "接受职业学校教育，达到相应学业要求，经学校考核合格的，取得相应的学业证书；接受职业培训，经职业培训机构或者职业学校考核合格的，取得相应的培训证书；经符合国家规定的专门机构考核合格的，取得相应的职业资格证书或者职业技能等级证书。"⟩
     methods := [.literal]
     conclusion := "相应培训证书要求接受职业培训，并经职业培训机构或职业学校考核合格。"
     scopeNote := "仅核培训证书条件。专门机构考核、职业资格或职业技能等级证书另核。"
     externalFacts := ["接受职业培训及职业培训机构、职业学校对同一培训的考核合格事实。"] },
   fun trained provider school => trained.and (provider.or school)⟩

theorem training_certificate_iff (t p s : FactStatus) :
    trainingCertificate.expected t p s = .established ↔
      t = .established ∧ (p = .established ∨ s = .established) := by
  simp only [trainingCertificate, FactStatus.and_eq_established_iff, either]

theorem certificate_without_required_qualification (p : FactStatus) :
    trainingCertificate.expected .established p .established = .established ∧
    (onboarding.expected ⟨.negated, .undetermined, .undetermined, .established,
      .established, .negated, .negated⟩).specified = .established := by
  cases p <;> exact ⟨rfl, rfl⟩

@[legal_model] def academicCredit : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 51, "3"⟩,
        "接受职业培训取得的职业技能等级证书、培训证书等学习成果，经职业学校认定，可以转化为相应的学历教育学分；达到相应职业学校学业要求的，可以取得相应的学业证书。"⟩
     methods := [.literal]
     conclusion := "职业培训取得的相应学习成果经职业学校认定，方具备本句的学分转化路径。"
     scopeNote := "包括但不限于培训证书。可转化不等于已经折算学分或取得学业证书。"
     externalFacts := ["是否为本款学习成果、职业学校是否认定该成果。"] },
   fun result recognized => result.and recognized⟩

theorem credit_route_iff (r s : FactStatus) :
    academicCredit.expected r s = .established ↔ r = .established ∧ s = .established := by
  simp only [academicCredit, FactStatus.and_eq_established_iff]

theorem credit_tracks_recognition (s : FactStatus) :
    academicCredit.expected .established s = s := FactStatus.established_and _

example : (onboarding.expected ⟨.negated, .negated, .negated, .established, .established,
    .negated, .undetermined⟩).specified = .undetermined := by rfl

example : apprenticeshipGap.expected .established .undetermined .negated =
    .undetermined := by rfl

example : trainingCertificate.expected .established .established .negated =
    .established := by rfl

/-! ## NormVerify 逐条原文—规则机器对照投影（第24、28、30、51条） -/

/-- 第24条第1款：企业对职工和准备招用人员有计划实施职业教育义务。 -/
@[legal_model, legal_non_action] inductive Art24p1Duty where
  | providePlannedEmployeeVocationalEducation
  deriving DecidableEq, Repr

@[legal_model] def art24p1Scope : LegalModel (List Art24p1Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 24) "1"
    "企业应当根据本单位实际，有计划地对本单位的职工和准备招用的人员实施职业教育，并可以设置专职或者兼职实施职业教育的岗位。").literalModel
    "企业应当根据实际有计划地对职工和准备招用人员实施职业教育并可设专兼职岗位。"
    "对应第24条第1款。"
    [.providePlannedEmployeeVocationalEducation]

@[legal_model] def art24p1Mapping : LegalModel.EnumerationMapping art24p1Scope :=
  art24p1Scope.mapSingle "企业应当根据本单位实际，有计划地对本单位的职工和准备招用的人员实施职业教育，并可以设置专职或者兼职实施职业教育的岗位"

@[norm_projection] def art24p1Projection : LegalModel.EnumerationProjection art24p1Scope :=
  art24p1Mapping.statement .duty "企业"
    (decode := art24p1Mapping.decodeWrapped "企业")

/-- 第24条第2款：企业培训上岗制度、技术工种上岗前培训与特定职业资格义务。 -/
@[legal_model, legal_non_action] inductive Art24p2Duty where
  | implementPreDutyTrainingAndQualification
  deriving DecidableEq, Repr

@[legal_model] def art24p2Scope : LegalModel (List Art24p2Duty) :=
  ⟨onboarding.reading, [.implementPreDutyTrainingAndQualification]⟩

@[legal_model] def art24p2Mapping : LegalModel.EnumerationMapping art24p2Scope :=
  art24p2Scope.mapSingle "企业应当按照国家有关规定实行培训上岗制度。企业招用的从事技术工种的劳动者，上岗前必须进行安全生产教育和技术培训；招用的从事涉及公共安全、人身健康、生命财产安全等特定职业（工种）的劳动者，必须经过培训并依法取得职业资格或者特种作业资格"

@[norm_projection] def art24p2Projection : LegalModel.EnumerationProjection art24p2Scope :=
  art24p2Mapping.statement .duty "企业"
    (decode := art24p2Mapping.decodeExact
      "应当按照国家有关规定实行培训上岗制度；招用的从事技术工种的劳动者，上岗前必须进行安全生产教育和技术培训；招用的从事涉及公共安全、人身健康、生命财产安全等特定职业（工种）的劳动者，必须经过培训并依法取得职业资格或者特种作业资格"
      "企业应当按照国家有关规定实行培训上岗制度。企业招用的从事技术工种的劳动者，上岗前必须进行安全生产教育和技术培训；招用的从事涉及公共安全、人身健康、生命财产安全等特定职业（工种）的劳动者，必须经过培训并依法取得职业资格或者特种作业资格")
    (proceduralTiming := some "上岗前")

/-- 第24条第3款：企业开展职业教育情况纳入社会责任报告义务。 -/
@[legal_model, legal_non_action] inductive Art24p3Report where
  | includeInSocialResponsibilityReport
  deriving DecidableEq, Repr

@[legal_model] def art24p3Scope : LegalModel (List Art24p3Report) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 24) "3"
    "企业开展职业教育的情况应当纳入企业社会责任报告。").literalModel
    "企业开展职业教育的情况应当纳入企业社会责任报告。"
    "对应第24条第3款。"
    [.includeInSocialResponsibilityReport]

@[legal_model] def art24p3Mapping : LegalModel.EnumerationMapping art24p3Scope :=
  art24p3Scope.mapSingle "企业开展职业教育的情况应当纳入企业社会责任报告"

@[norm_projection] def art24p3Projection : LegalModel.EnumerationProjection art24p3Scope :=
  art24p3Mapping.statement .duty "企业"
    (decode := art24p3Mapping.decodeWrapped "企业")

/-- 第28条第1款：联合举办职业学校或培训机构签订联合办学协议义务。 -/
@[legal_model, legal_non_action] inductive Art28p1Joint where
  | signJointSchoolingAgreement
  deriving DecidableEq, Repr

@[legal_model] def art28p1Scope : LegalModel (List Art28p1Joint) :=
  ⟨contracts.reading, [.signJointSchoolingAgreement]⟩

@[legal_model] def art28p1Mapping : LegalModel.EnumerationMapping art28p1Scope :=
  art28p1Scope.mapSingle "联合举办职业学校、职业培训机构的，举办者应当签订联合办学协议，约定各方权利义务"

@[norm_projection] def art28p1Projection : LegalModel.EnumerationProjection art28p1Scope :=
  art28p1Mapping.statement .duty "联合举办职业学校、职业培训机构的举办者"
    (decode := art28p1Mapping.decodeWrapped "联合举办职业学校、职业培训机构的，举办者应当")
    (prerequisites := ["联合举办职业学校、职业培训机构"])

/-- 第28条第2款：地方各级政府及行业主管部门支持社会力量参与联合办学义务。 -/
@[legal_model, legal_non_action] inductive Art28p2Support where
  | supportSocialJointSchooling
  deriving DecidableEq, Repr

@[legal_model] def art28p2Scope : LegalModel (List Art28p2Support) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 28) "2"
    "地方各级人民政府及行业主管部门支持社会力量依法参与联合办学，举办多种形式的职业学校、职业培训机构。").literalModel
    "地方各级政府及行业主管部门支持社会力量依法参与联合办学。"
    "对应第28条第2款。"
    [.supportSocialJointSchooling]

@[legal_model] def art28p2Mapping : LegalModel.EnumerationMapping art28p2Scope :=
  art28p2Scope.mapSingle "地方各级人民政府及行业主管部门支持社会力量依法参与联合办学，举办多种形式的职业学校、职业培训机构"

@[norm_projection] def art28p2Projection : LegalModel.EnumerationProjection art28p2Scope :=
  art28p2Mapping.statement .duty "地方各级人民政府及行业主管部门"
    (decode := art28p2Mapping.decodeWrapped "地方各级人民政府及行业主管部门")

/-- 第28条第3款：委托学校或培训机构实施职业教育签订委托合同义务。 -/
@[legal_model, legal_non_action] inductive Art28p3Mandate where
  | signEntrustmentContract
  deriving DecidableEq, Repr

@[legal_model] def art28p3Scope : LegalModel (List Art28p3Mandate) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 28) "3"
    "行业主管部门、工会等群团组织、行业组织、企业、事业单位等委托学校、职业培训机构实施职业教育的，应当签订委托合同。").literalModel
    "委托学校、职业培训机构实施职业教育的应当签订委托合同。"
    "对应第28条第3款。"
    [.signEntrustmentContract]

@[legal_model] def art28p3Mapping : LegalModel.EnumerationMapping art28p3Scope :=
  art28p3Scope.mapSingle "行业主管部门、工会等群团组织、行业组织、企业、事业单位等委托学校、职业培训机构实施职业教育的，应当签订委托合同"

@[norm_projection] def art28p3Projection : LegalModel.EnumerationProjection art28p3Scope :=
  art28p3Mapping.statement .duty "行业主管部门、工会等群团组织、行业组织、企业、事业单位等"
    (decode := art28p3Mapping.decodeWrapped "行业主管部门、工会等群团组织、行业组织、企业、事业单位等委托学校、职业培训机构实施职业教育的，应当")
    (prerequisites := ["委托学校、职业培训机构实施职业教育"])

/-- 第30条第1款：国家推行中国特色学徒制及补贴政策目的条款。 -/
@[legal_model, legal_non_action] inductive Art30p1Policy where
  | promoteChineseApprenticeship
  deriving DecidableEq, Repr

@[legal_model] def art30p1Scope : LegalModel (List Art30p1Policy) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 30) "1"
    "国家推行中国特色学徒制，引导企业按照岗位总量的一定比例设立学徒岗位，鼓励和支持有技术技能人才培养能力的企业特别是产教融合型企业与职业学校、职业培训机构开展合作，对新招用职工、在岗职工和转岗职工进行学徒培训，或者与职业学校联合招收学生，以工学结合的方式进行学徒培养。有关企业可以按照规定享受补贴。").literalModel
    "国家推行中国特色学徒制并支持校企合作学徒培训与按规定享受补贴。"
    "对应第30条第1款。"
    [.promoteChineseApprenticeship]

@[legal_model] def art30p1Mapping : LegalModel.EnumerationMapping art30p1Scope :=
  art30p1Scope.mapSingle "国家推行中国特色学徒制，引导企业按照岗位总量的一定比例设立学徒岗位，鼓励和支持有技术技能人才培养能力的企业特别是产教融合型企业与职业学校、职业培训机构开展合作，对新招用职工、在岗职工和转岗职工进行学徒培训，或者与职业学校联合招收学生，以工学结合的方式进行学徒培养。有关企业可以按照规定享受补贴"

@[norm_projection] def art30p1Projection : LegalModel.EnumerationProjection art30p1Scope :=
  art30p1Mapping.statement .purpose "国家"
    (decode := art30p1Mapping.decodeWrapped "国家")

/-- 第30条第2款：联合招生工学结合学徒培养签订学徒培养协议义务。 -/
@[legal_model, legal_non_action] inductive Art30p2Agreement where
  | signApprenticeshipAgreement
  deriving DecidableEq, Repr

@[legal_model] def art30p2Scope : LegalModel (List Art30p2Agreement) :=
  ⟨apprenticeshipGap.reading, [.signApprenticeshipAgreement]⟩

@[legal_model] def art30p2Mapping : LegalModel.EnumerationMapping art30p2Scope :=
  art30p2Scope.mapSingle "企业与职业学校联合招收学生，以工学结合的方式进行学徒培养的，应当签订学徒培养协议"

@[norm_projection] def art30p2Projection : LegalModel.EnumerationProjection art30p2Scope :=
  art30p2Mapping.statement .duty "企业"
    (decode := art30p2Mapping.decodeWrapped "企业与职业学校联合招收学生，以工学结合的方式进行学徒培养的，应当")
    (prerequisites := ["企业与职业学校联合招收学生，以工学结合的方式进行学徒培养"])

/-- 第51条第1款第1段：职业学校教育考核合格取得学业证书。 -/
@[legal_model, legal_non_action] inductive Art51p1Diploma where
  | obtainAcademicCertificate
  deriving DecidableEq, Repr

@[legal_model] def art51p1DiplomaScope : LegalModel (List Art51p1Diploma) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 51) "1"
    "接受职业学校教育，达到相应学业要求，经学校考核合格的，取得相应的学业证书；").literalModel
    "接受职业学校教育达到相应学业要求经学校考核合格的取得学业证书。"
    "对应第51条第1款第1段。"
    [.obtainAcademicCertificate]

@[legal_model] def art51p1DiplomaMapping : LegalModel.EnumerationMapping art51p1DiplomaScope :=
  art51p1DiplomaScope.mapSingle "接受职业学校教育，达到相应学业要求，经学校考核合格的，取得相应的学业证书"

@[norm_projection] def art51p1DiplomaProjection : LegalModel.EnumerationProjection art51p1DiplomaScope :=
  art51p1DiplomaMapping.statement .permission "接受职业学校教育的学生"
    (decode := art51p1DiplomaMapping.decodeWrapped "接受职业学校教育，")
    (prerequisites := ["达到相应学业要求", "经学校考核合格"])

/-- 第51条第1款第2段：接受职业培训考核合格取得培训证书。 -/
@[legal_model, legal_non_action] inductive Art51p1TrainCert where
  | obtainTrainingCertificate
  deriving DecidableEq, Repr

@[legal_model] def art51p1TrainCertScope : LegalModel (List Art51p1TrainCert) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 51) "1"
    "接受职业培训，经职业培训机构或者职业学校考核合格的，取得相应的培训证书；").literalModel
    "接受职业培训经职业培训机构或职业学校考核合格的取得培训证书。"
    "对应第51条第1款第2段。"
    [.obtainTrainingCertificate]

@[legal_model] def art51p1TrainCertMapping : LegalModel.EnumerationMapping art51p1TrainCertScope :=
  art51p1TrainCertScope.mapSingle "接受职业培训，经职业培训机构或者职业学校考核合格的，取得相应的培训证书"

@[norm_projection] def art51p1TrainCertProjection : LegalModel.EnumerationProjection art51p1TrainCertScope :=
  art51p1TrainCertMapping.statement .permission "接受职业培训的人员"
    (decode := art51p1TrainCertMapping.decodeWrapped "接受职业培训，")
    (prerequisites := ["经职业培训机构或者职业学校考核合格"])

/-- 第51条第1款第3段：专门机构考核合格取得职业资格或技能等级证书。 -/
@[legal_model, legal_non_action] inductive Art51p1QualCert where
  | obtainQualificationOrSkillCertificate
  deriving DecidableEq, Repr

@[legal_model] def art51p1QualCertScope : LegalModel (List Art51p1QualCert) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 51) "1"
    "经符合国家规定的专门机构考核合格的，取得相应的职业资格证书或者职业技能等级证书。").literalModel
    "经符合国家规定的专门机构考核合格的取得职业资格证书或职业技能等级证书。"
    "对应第51条第1款第3段。"
    [.obtainQualificationOrSkillCertificate]

@[legal_model] def art51p1QualCertMapping : LegalModel.EnumerationMapping art51p1QualCertScope :=
  art51p1QualCertScope.mapSingle "经符合国家规定的专门机构考核合格的，取得相应的职业资格证书或者职业技能等级证书"

@[norm_projection] def art51p1QualCertProjection : LegalModel.EnumerationProjection art51p1QualCertScope :=
  art51p1QualCertMapping.statement .permission "经符合国家规定的专门机构考核合格的人员"
    (decode := art51p1QualCertMapping.decodeWrapped "经符合国家规定的专门机构考核合格的，")
    (prerequisites := ["经符合国家规定的专门机构考核合格"])

/-- 第51条第2款：各类证书作为受教育者从业凭证效力。 -/
@[legal_model, legal_non_action] inductive Art51p2Effect where
  | serveAsEmploymentCredential
  deriving DecidableEq, Repr

@[legal_model] def art51p2Scope : LegalModel (List Art51p2Effect) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 51) "2"
    "学业证书、培训证书、职业资格证书和职业技能等级证书，按照国家有关规定，作为受教育者从业的凭证。").literalModel
    "四类证书按照国家有关规定作为受教育者从业凭证。"
    "对应第51条第2款。"
    [.serveAsEmploymentCredential]

@[legal_model] def art51p2Mapping : LegalModel.EnumerationMapping art51p2Scope :=
  art51p2Scope.mapSingle "学业证书、培训证书、职业资格证书和职业技能等级证书，按照国家有关规定，作为受教育者从业的凭证"

@[norm_projection] def art51p2Projection : LegalModel.EnumerationProjection art51p2Scope :=
  art51p2Mapping.statement .effect "学业证书、培训证书、职业资格证书和职业技能等级证书"
    (decode := art51p2Mapping.decodeWrapped "学业证书、培训证书、职业资格证书和职业技能等级证书，")

/-- 第51条第3款：职业培训学习成果经认定转化为学历教育学分及取得学业证书。 -/
@[legal_model, legal_non_action] inductive Art51p3Credit where
  | convertToAcademicCreditsAndDiploma
  deriving DecidableEq, Repr

@[legal_model] def art51p3Scope : LegalModel (List Art51p3Credit) :=
  ⟨academicCredit.reading, [.convertToAcademicCreditsAndDiploma]⟩

@[legal_model] def art51p3Mapping : LegalModel.EnumerationMapping art51p3Scope :=
  art51p3Scope.mapSingle "接受职业培训取得的职业技能等级证书、培训证书等学习成果，经职业学校认定，可以转化为相应的学历教育学分；达到相应职业学校学业要求的，可以取得相应的学业证书"

@[norm_projection] def art51p3Projection : LegalModel.EnumerationProjection art51p3Scope :=
  art51p3Mapping.statement .permission "接受职业培训取得职业技能等级证书、培训证书等学习成果的人员"
    (decode := art51p3Mapping.decodeWrapped "接受职业培训取得的职业技能等级证书、培训证书等学习成果，")
    (prerequisites := ["经职业学校认定"])

/-- 第51条第4款：高等职业学校教育达到学位标准依法申请相应学位。 -/
@[legal_model, legal_non_action] inductive Art51p4Degree where
  | applyForAcademicDegree
  deriving DecidableEq, Repr

@[legal_model] def art51p4Scope : LegalModel (List Art51p4Degree) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 51) "4"
    "接受高等职业学校教育，学业水平达到国家规定的学位标准的，可以依法申请相应学位。").literalModel
    "接受高等职业学校教育学业水平达到国家规定学位标准的可以依法申请相应学位。"
    "对应第51条第4款。"
    [.applyForAcademicDegree]

@[legal_model] def art51p4Mapping : LegalModel.EnumerationMapping art51p4Scope :=
  art51p4Scope.mapSingle "接受高等职业学校教育，学业水平达到国家规定的学位标准的，可以依法申请相应学位"

@[norm_projection] def art51p4Projection : LegalModel.EnumerationProjection art51p4Scope :=
  art51p4Mapping.statement .permission "接受高等职业学校教育的学生"
    (decode := art51p4Mapping.decodeWrapped "接受高等职业学校教育，")
    (prerequisites := ["学业水平达到国家规定的学位标准"])

end CnLaw.Semantics.Administrative.VocationalEducation.TrainingPathways
