import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 预防未成年人犯罪法不良行为干预、学校告知与返校条件
《中华人民共和国预防未成年人犯罪法》2020-12-26修订，2021-06-01施行。
https://tjca.miit.gov.cn/zwgk/zcwj/flfg/art/2021/art_9e4015c0908a45d1ae98d0bc6bc95899.html
-/

namespace CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取以任一事实确认为成立条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取以任一事实确被排除为否定条件"]
private theorem failed (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "否定要件不能由待定代替"]
private theorem absent (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_model] def guardianGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2020-12-26", 29, "1"⟩,
        "未成年人的父母或者其他监护人发现未成年人有不良行为的，应当及时制止并加强管教。"⟩
     methods := [.literal]
     conclusion := "监护人发现不良行为后应及时制止并加强管教，缺一即有缺项。"
     scopeNote := "限父母或者其他监护人。发现事实针对第28条意义的不良行为。"
     externalFacts := ["监护人是否发现该未成年人有不良行为、是否及时制止、是否加强管教。"] },
   fun found stopped guidance => found.and (stopped.and guidance).not⟩

theorem guardian_gap_iff (f s g : FactStatus) :
    guardianGap.expected f s g = .established ↔
      f = .established ∧ (s = .negated ∨ g = .negated) := by
  simp only [guardianGap, FactStatus.and_eq_established_iff, absent, failed]

@[legal_model] def localGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2020-12-26", 30, "1"⟩,
        "公安机关、居民委员会、村民委员会发现本辖区内未成年人有不良行为的，应当及时制止，并督促其父母或者其他监护人依法履行监护职责。"⟩
     methods := [.literal]
     conclusion := "发现本辖区内未成年人有不良行为，须及时制止，并督促监护人依法履责。"
     scopeNote := "限公安机关、居民委员会、村民委员会，只核本条规定的辖区内情形。"
     externalFacts := ["是否属本辖区、该主体是否发现不良行为、是否及时制止、是否督促监护人依法履责。"] },
   fun localCase found stopped urged =>
     (localCase.and found).and (stopped.and urged).not⟩

theorem local_gap_iff (l f s u : FactStatus) :
    localGap.expected l f s u = .established ↔
      (l = .established ∧ f = .established) ∧ (s = .negated ∨ u = .negated) := by
  simp only [localGap, FactStatus.and_eq_established_iff, absent, failed]

theorem separate_follow_up (l : FactStatus) :
    guardianGap.expected .established .established .negated = .established ∧
    localGap.expected l .established .established .negated = l := by
  cases l <;> exact ⟨rfl, rfl⟩

@[legal_model] structure SchoolResponse where
  baselineDuty : FactStatus
  discretion : FactStatus

@[legal_model] def school :
    LegalModel (FactStatus → FactStatus → FactStatus → SchoolResponse) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2020-12-26", 31, "1"⟩,
        "学校对有不良行为的未成年学生，应当加强管理教育，不得歧视；对拒不改正或者情节严重的，学校可以根据情况予以处分或者采取以下管理教育措施："⟩
     methods := [.literal]
     conclusion := "有不良行为的未成年学生，学校应加强管理教育且不得歧视。拒不改正或情节严重时可以视情况处分或采取管理教育措施。"
     scopeNote := "只核第31条本身的权限门槛，不选择具体措施，不排除第33条等其他依据。"
     externalFacts := ["该校未成年学生是否有法定不良行为、是否拒不改正、情节是否严重。"] },
   fun behavior refusal serious =>
     ⟨behavior, behavior.and (refusal.or serious)⟩⟩

theorem discretion_iff (b r s : FactStatus) :
    (school.expected b r s).discretion = .established ↔
      b = .established ∧ (r = .established ∨ s = .established) := by
  simp only [school, FactStatus.and_eq_established_iff, either]

theorem baseline_without_discretion :
    (school.expected .established .negated .negated).baselineDuty = .established ∧
    (school.expected .established .negated .negated).discretion = .negated ∧
    (school.expected .established .negated .established).discretion = .established ∧
    (school.expected .established .established .negated).discretion = .established :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] def noticeGap :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2020-12-26", 32, "1"⟩,
        "学校和家庭应当加强沟通，建立家校合作机制。学校决定对未成年学生采取管理教育措施的，应当及时告知其父母或者其他监护人；未成年学生的父母或者其他监护人应当支持、配合学校进行管理教育。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨school.reading.source, .relatedProvision, "第31条的权限不证明已决定采取措施。"⟩]
     conclusion := "学校决定采取管理教育措施而未及时告知父母或者其他监护人的，存在告知缺项。"
     scopeNote := "按实际决定判断，决定依据不限第31条。单独处分是否兼属管理教育措施另核。"
     externalFacts := ["学校是否已决定对未成年学生采取管理教育措施，是否及时告知其父母或者其他监护人。"] },
   fun decided informed => decided.and informed.not⟩

theorem notice_gap_iff (d i : FactStatus) :
    noticeGap.expected d i = .established ↔
      d = .established ∧ i = .negated := by
  simp only [noticeGap, FactStatus.and_eq_established_iff, absent]

theorem discretion_before_decision (d : FactStatus) :
    (school.expected .established .negated .established).discretion = .established ∧
    noticeGap.expected d .negated = d :=
  ⟨rfl, FactStatus.and_established d⟩

@[legal_model] structure Attendance where
  contactAndInquire : FactStatus
  urgeReturn : FactStatus

@[legal_model] def attendance :
    LegalModel (FactStatus → FactStatus → FactStatus → Attendance) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2020-12-26", 34, "1"⟩,
        "未成年学生旷课、逃学的，学校应当及时联系其父母或者其他监护人，了解有关情况；无正当理由的，学校和未成年学生的父母或者其他监护人应当督促其返校学习。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_013", "2020-12-26", 28, "1.2"⟩,
        "（二）多次旷课、逃学；"⟩, .relatedProvision, "本条联系义务未照搬第28条的多次表述。"⟩]
     conclusion := "发生旷课或逃学，学校应及时联系监护人并了解情况。无正当理由时学校与监护人应督促返校。"
     scopeNote := "只核第34条义务，既不追加次数门槛，也不从一次普通缺勤推定旷课或逃学。"
     externalFacts := ["未成年学生是否旷课、是否逃学、是否有正当理由。"] },
   fun absentClass truant justified =>
     let event := absentClass.or truant
     ⟨event, event.and justified.not⟩⟩

theorem contact_iff (a t j : FactStatus) :
    (attendance.expected a t j).contactAndInquire = .established ↔
      a = .established ∨ t = .established :=
  either a t

theorem urge_return_iff (a t j : FactStatus) :
    (attendance.expected a t j).urgeReturn = .established ↔
      (a = .established ∨ t = .established) ∧ j = .negated := by
  simp only [attendance, FactStatus.and_eq_established_iff, either, absent]

theorem reason_outstanding :
    (attendance.expected .established .negated .undetermined).contactAndInquire = .established ∧
    (attendance.expected .established .negated .undetermined).urgeReturn = .undetermined ∧
    (attendance.expected .negated .established .negated).urgeReturn = .established :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] structure GroupResponse where
  stopPromptly : FactStatus
  reportImmediately : FactStatus

@[legal_model] def group :
    LegalModel (FactStatus → FactStatus → FactStatus → GroupResponse) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2020-12-26", 37, "1"⟩,
        "未成年人的父母或者其他监护人、学校发现未成年人组织或者参加实施不良行为的团伙，应当及时制止；发现该团伙有违法犯罪嫌疑的，应当立即向公安机关报告。"⟩
     methods := [.literal]
     conclusion := "发现组织或参加团伙须及时制止。发现该团伙有违法犯罪嫌疑还须立即向公安机关报告。"
     scopeNote := "限监护人或学校已发现未成年人组织或参加相关团伙的路径。不裁断单独获知其他团伙线索时的义务。"
     externalFacts := ["同一主体是否发现未成年人组织或参加实施不良行为的团伙，是否发现该团伙有违法犯罪嫌疑。"] },
   fun organized joined suspected =>
     let found := organized.or joined
     ⟨found, found.and suspected⟩⟩

theorem report_iff (o j s : FactStatus) :
    (group.expected o j s).reportImmediately = .established ↔
      (o = .established ∨ j = .established) ∧ s = .established := by
  simp only [group, FactStatus.and_eq_established_iff, either]

theorem same_group (s : FactStatus) :
    (group.expected .negated .established s).stopPromptly = .established ∧
    (group.expected .negated .established s).reportImmediately = s :=
  ⟨rfl, FactStatus.established_and s⟩

/-! ### 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive EarlyInterventionClause where
  | art29Para1GuardianStop
  | art30Para1LocalAuthorityStop
  | art31Para1SchoolBaseline
  | art31Para1SchoolDiscretionStem
  | art31Item1Admonition
  | art31Item2BehaviorRules
  | art31Item3TopicEducation
  | art31Item4CampusService
  | art31Item5PsychIntervention
  | art31Item6OtherMeasures
  | art32Para1HomeSchoolCoop
  | art32Para1SchoolNotice
  | art32Para1GuardianSupport
  | art34Para1SchoolContact
  | art34Para1UrgeReturn
  | art37Para1StopGang
  | art37Para1ReportSuspectedCrime
  deriving DecidableEq

@[legal_model] def art29Para1Model : LegalModel (List EarlyInterventionClause) :=
  guardianGap.reading.source.literalModel
    "未成年人父母或其他监护人发现不良行为须及时制止并加强管教。"
    "仅核对第 29 条第 1 款。"
    [.art29Para1GuardianStop]
@[legal_model] def art29Para1Map : LegalModel.EnumerationMapping art29Para1Model :=
  art29Para1Model.mapSingleExplicit "未成年人的父母或者其他监护人发现未成年人有不良行为的，应当及时制止并加强管教" [.art29Para1GuardianStop]
@[norm_projection] def art29Para1Projection : LegalModel.EnumerationProjection art29Para1Model :=
  art29Para1Map.statement .duty "未成年人的父母或者其他监护人"
    (decode := art29Para1Map.decodeExact
      "及时制止并加强管教"
      "未成年人的父母或者其他监护人发现未成年人有不良行为的，应当及时制止并加强管教")
    (prerequisites := ["发现未成年人有不良行为"])

@[legal_model] def art30Para1Model : LegalModel (List EarlyInterventionClause) :=
  localGap.reading.source.literalModel
    "公安机关、居委会、村委会发现本辖区未成年人有不良行为须及时制止并督促监护人履责。"
    "仅核对第 30 条第 1 款。"
    [.art30Para1LocalAuthorityStop]
@[legal_model] def art30Para1Map : LegalModel.EnumerationMapping art30Para1Model :=
  art30Para1Model.mapSingleExplicit
    "公安机关、居民委员会、村民委员会发现本辖区内未成年人有不良行为的，应当及时制止，并督促其父母或者其他监护人依法履行监护职责"
    [.art30Para1LocalAuthorityStop]
@[norm_projection] def art30Para1Projection : LegalModel.EnumerationProjection art30Para1Model :=
  art30Para1Map.statement .duty "公安机关、居民委员会、村民委员会"
    (decode := art30Para1Map.decodeExact
      "及时制止，并督促其父母或者其他监护人依法履行监护职责"
      "公安机关、居民委员会、村民委员会发现本辖区内未成年人有不良行为的，应当及时制止，并督促其父母或者其他监护人依法履行监护职责")
    (prerequisites := ["发现本辖区内未成年人有不良行为"])

@[legal_model] def art31Para1BaselineModel : LegalModel (List EarlyInterventionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 31 "1"
    "学校对有不良行为的未成年学生，应当加强管理教育，不得歧视；").literalModel
    "学校对有不良行为的未成年学生加强管理教育且不得歧视。"
    "仅核对第 31 条第 1 款第 1 分句。"
    [.art31Para1SchoolBaseline]
@[legal_model] def art31Para1BaselineMap : LegalModel.EnumerationMapping art31Para1BaselineModel :=
  art31Para1BaselineModel.mapSingleExplicit "学校对有不良行为的未成年学生，应当加强管理教育，不得歧视" [.art31Para1SchoolBaseline]
@[norm_projection] def art31Para1BaselineProjection : LegalModel.EnumerationProjection art31Para1BaselineModel :=
  art31Para1BaselineMap.statement .duty "学校"
    (decode := art31Para1BaselineMap.decodeExact
      "加强管理教育，不得歧视"
      "学校对有不良行为的未成年学生，应当加强管理教育，不得歧视")
    (prerequisites := ["对有不良行为的未成年学生"])

@[legal_model] def art31Para1DiscretionModel : LegalModel (List EarlyInterventionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 31 "1"
    "对拒不改正或者情节严重的，学校可以根据情况予以处分或者采取以下管理教育措施：").literalModel
    "对拒不改正或情节严重的未成年学生学校可视情况处分或采取管理教育措施。"
    "仅核对第 31 条第 1 款第 2 分句统领句。"
    [.art31Para1SchoolDiscretionStem]
@[legal_model] def art31Para1DiscretionMap : LegalModel.EnumerationMapping art31Para1DiscretionModel :=
  art31Para1DiscretionModel.mapSingleExplicit
    "对拒不改正或者情节严重的，学校可以根据情况予以处分或者采取以下管理教育措施"
    [.art31Para1SchoolDiscretionStem]
@[norm_projection] def art31Para1DiscretionProjection : LegalModel.EnumerationProjection art31Para1DiscretionModel :=
  art31Para1DiscretionMap.statement .permission "学校"
    (decode := art31Para1DiscretionMap.decodeExact
      "根据情况予以处分或者采取管理教育措施：予以训导；要求遵守特定的行为规范；要求参加特定的专题教育；要求参加校内服务活动；要求接受社会工作者或者其他专业人员的心理辅导和行为干预；其他适当的管理教育措施"
      "对拒不改正或者情节严重的，学校可以根据情况予以处分或者采取以下管理教育措施")
    (prerequisites := ["对拒不改正或者情节严重的未成年学生"])

@[legal_model] def art31Para1ItemsModel : LegalModel (List EarlyInterventionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 31 "1"
    "学校对有不良行为的未成年学生，应当加强管理教育，不得歧视；对拒不改正或者情节严重的，学校可以根据情况予以处分或者采取以下管理教育措施：\n（一）予以训导；\n（二）要求遵守特定的行为规范；\n（三）要求参加特定的专题教育；\n（四）要求参加校内服务活动；\n（五）要求接受社会工作者或者其他专业人员的心理辅导和行为干预；\n（六）其他适当的管理教育措施。").literalModel
    "第 31 条六项列明学校可采取的管理教育措施。"
    "核对第 31 条全部六项全文。"
    [.art31Item1Admonition, .art31Item2BehaviorRules, .art31Item3TopicEducation,
     .art31Item4CampusService, .art31Item5PsychIntervention, .art31Item6OtherMeasures]
@[legal_model] def art31Para1ItemsMap : LegalModel.EnumerationMapping art31Para1ItemsModel :=
  art31Para1ItemsModel.mapAtoms [
    ("（一）予以训导", .art31Item1Admonition),
    ("（二）要求遵守特定的行为规范", .art31Item2BehaviorRules),
    ("（三）要求参加特定的专题教育", .art31Item3TopicEducation),
    ("（四）要求参加校内服务活动", .art31Item4CampusService),
    ("（五）要求接受社会工作者或者其他专业人员的心理辅导和行为干预", .art31Item5PsychIntervention),
    ("（六）其他适当的管理教育措施", .art31Item6OtherMeasures)
  ]

@[legal_model] def art32Para1CoopModel : LegalModel (List EarlyInterventionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 32 "1"
    "学校和家庭应当加强沟通，建立家校合作机制。").literalModel
    "学校和家庭加强沟通并建立家校合作机制。"
    "仅核对第 32 条第 1 款第 1 句。"
    [.art32Para1HomeSchoolCoop]
@[legal_model] def art32Para1CoopMap : LegalModel.EnumerationMapping art32Para1CoopModel :=
  art32Para1CoopModel.mapSingleExplicit "学校和家庭应当加强沟通，建立家校合作机制" [.art32Para1HomeSchoolCoop]
@[norm_projection] def art32Para1CoopProjection : LegalModel.EnumerationProjection art32Para1CoopModel :=
  art32Para1CoopMap.statement .duty "学校和家庭"
    (decode := art32Para1CoopMap.decodeExact
      "加强沟通，建立家校合作机制"
      "学校和家庭应当加强沟通，建立家校合作机制")

@[legal_model] def art32Para1NoticeModel : LegalModel (List EarlyInterventionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 32 "1"
    "学校决定对未成年学生采取管理教育措施的，应当及时告知其父母或者其他监护人；").literalModel
    "学校决定采取管理教育措施时应当及时告知父母或其他监护人。"
    "仅核对第 32 条第 1 款第 2 分句。"
    [.art32Para1SchoolNotice]
@[legal_model] def art32Para1NoticeMap : LegalModel.EnumerationMapping art32Para1NoticeModel :=
  art32Para1NoticeModel.mapSingleExplicit "学校决定对未成年学生采取管理教育措施的，应当及时告知其父母或者其他监护人" [.art32Para1SchoolNotice]
@[norm_projection] def art32Para1NoticeProjection : LegalModel.EnumerationProjection art32Para1NoticeModel :=
  art32Para1NoticeMap.statement .duty "学校"
    (decode := art32Para1NoticeMap.decodeExact
      "及时告知其父母或者其他监护人"
      "学校决定对未成年学生采取管理教育措施的，应当及时告知其父母或者其他监护人")
    (prerequisites := ["决定对未成年学生采取管理教育措施"])

@[legal_model] def art32Para1SupportModel : LegalModel (List EarlyInterventionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 32 "1"
    "未成年学生的父母或者其他监护人应当支持、配合学校进行管理教育。").literalModel
    "未成年学生的父母或其他监护人应当支持、配合学校进行管理教育。"
    "仅核对第 32 条第 1 款第 3 分句。"
    [.art32Para1GuardianSupport]
@[legal_model] def art32Para1SupportMap : LegalModel.EnumerationMapping art32Para1SupportModel :=
  art32Para1SupportModel.mapSingleExplicit "未成年学生的父母或者其他监护人应当支持、配合学校进行管理教育" [.art32Para1GuardianSupport]
@[norm_projection] def art32Para1SupportProjection : LegalModel.EnumerationProjection art32Para1SupportModel :=
  art32Para1SupportMap.statement .duty "未成年学生的父母或者其他监护人"
    (decode := art32Para1SupportMap.decodeExact
      "支持、配合学校进行管理教育"
      "未成年学生的父母或者其他监护人应当支持、配合学校进行管理教育")

@[legal_model] def art34Para1ContactModel : LegalModel (List EarlyInterventionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 34 "1"
    "未成年学生旷课、逃学的，学校应当及时联系其父母或者其他监护人，了解有关情况；").literalModel
    "未成年学生旷课、逃学时学校及时联系父母或其他监护人了解情况。"
    "仅核对第 34 条第 1 款第 1 分句。"
    [.art34Para1SchoolContact]
@[legal_model] def art34Para1ContactMap : LegalModel.EnumerationMapping art34Para1ContactModel :=
  art34Para1ContactModel.mapSingleExplicit "未成年学生旷课、逃学的，学校应当及时联系其父母或者其他监护人，了解有关情况" [.art34Para1SchoolContact]
@[norm_projection] def art34Para1ContactProjection : LegalModel.EnumerationProjection art34Para1ContactModel :=
  art34Para1ContactMap.statement .duty "学校"
    (decode := art34Para1ContactMap.decodeExact
      "及时联系其父母或者其他监护人，了解有关情况"
      "未成年学生旷课、逃学的，学校应当及时联系其父母或者其他监护人，了解有关情况")
    (prerequisites := ["未成年学生旷课、逃学"])

@[legal_model] def art34Para1ReturnModel : LegalModel (List EarlyInterventionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 34 "1"
    "无正当理由的，学校和未成年学生的父母或者其他监护人应当督促其返校学习。").literalModel
    "无正当理由旷课、逃学的学校与监护人应当督促其返校学习。"
    "仅核对第 34 条第 1 款第 2 分句。"
    [.art34Para1UrgeReturn]
@[legal_model] def art34Para1ReturnMap : LegalModel.EnumerationMapping art34Para1ReturnModel :=
  art34Para1ReturnModel.mapSingleExplicit "无正当理由的，学校和未成年学生的父母或者其他监护人应当督促其返校学习" [.art34Para1UrgeReturn]
@[norm_projection] def art34Para1ReturnProjection : LegalModel.EnumerationProjection art34Para1ReturnModel :=
  art34Para1ReturnMap.statement .duty "学校和未成年学生的父母或者其他监护人"
    (decode := art34Para1ReturnMap.decodeExact
      "督促其返校学习"
      "无正当理由的，学校和未成年学生的父母或者其他监护人应当督促其返校学习")
    (prerequisites := ["无正当理由"])

@[legal_model] def art37Para1StopModel : LegalModel (List EarlyInterventionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 37 "1"
    "未成年人的父母或者其他监护人、学校发现未成年人组织或者参加实施不良行为的团伙，应当及时制止；").literalModel
    "监护人、学校发现未成年人组织或参加实施不良行为的团伙须及时制止。"
    "仅核对第 37 条第 1 款第 1 分句。"
    [.art37Para1StopGang]
@[legal_model] def art37Para1StopMap : LegalModel.EnumerationMapping art37Para1StopModel :=
  art37Para1StopModel.mapSingleExplicit
    "未成年人的父母或者其他监护人、学校发现未成年人组织或者参加实施不良行为的团伙，应当及时制止"
    [.art37Para1StopGang]
@[norm_projection] def art37Para1StopProjection : LegalModel.EnumerationProjection art37Para1StopModel :=
  art37Para1StopMap.statement .duty "未成年人的父母或者其他监护人、学校"
    (decode := art37Para1StopMap.decodeExact
      "发现未成年人组织或者参加实施不良行为的团伙，应当及时制止"
      "未成年人的父母或者其他监护人、学校发现未成年人组织或者参加实施不良行为的团伙，应当及时制止")
    (prerequisites := ["发现未成年人组织或者参加实施不良行为的团伙"])
    (proceduralTiming := some "发现时")

@[legal_model] def art37Para1ReportModel : LegalModel (List EarlyInterventionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 37 "1"
    "发现该团伙有违法犯罪嫌疑的，应当立即向公安机关报告。").literalModel
    "发现团伙有违法犯罪嫌疑的应当立即向公安机关报告。"
    "仅核对第 37 条第 1 款第 2 分句。"
    [.art37Para1ReportSuspectedCrime]
@[legal_model] def art37Para1ReportMap : LegalModel.EnumerationMapping art37Para1ReportModel :=
  art37Para1ReportModel.mapSingleExplicit "发现该团伙有违法犯罪嫌疑的，应当立即向公安机关报告" [.art37Para1ReportSuspectedCrime]
@[norm_projection] def art37Para1ReportProjection : LegalModel.EnumerationProjection art37Para1ReportModel :=
  art37Para1ReportMap.statement .duty "未成年人的父母或者其他监护人、学校"
    (decode := art37Para1ReportMap.decodeExact
      "发现该团伙有违法犯罪嫌疑的，应当立即向公安机关报告"
      "发现该团伙有违法犯罪嫌疑的，应当立即向公安机关报告")
    (prerequisites := ["发现该团伙有违法犯罪嫌疑"])
    (proceduralTiming := some "发现时")

end CnLaw.Semantics.Social.JuvenileEducation.EarlyIntervention
