import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 无障碍社会服务与考试便利的改正及处分条件
《中华人民共和国无障碍环境建设法》2023-06-28 通过，2023-09-01 施行。
https://gxca.miit.gov.cn/zwgk/zcwj/flfg/art/2024/art_340a68cb6a8e45ae81c121630dd37346.html
-/

namespace CnLaw.Semantics.Social.AccessibleServices.ServiceAndExam
open CnLaw CnLaw.Organization

@[legal_auxiliary "展开三值合取的真值表，供下列各组并列要件使用"]
private theorem both (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "展开三值析取的真值表，供下列各组选择要件使用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "反向条件要求相反事实确已排除，未核实的输入不能充当否定"]
private theorem absent (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 同一公共服务场所的常设配备和特定事项的传统渠道分开检查。 -/
@[legal_model] structure VenueCheck where
  baseline : FactStatus
  traditionalLapse : FactStatus

@[legal_model] def venue :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → VenueCheck) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-06-28", 39, "1"⟩,
        "公共服务场所应当配备必要的无障碍设备和辅助器具，标注指引无障碍设施，为残疾人、老年人提供无障碍服务。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_06_029", "2023-06-28", 39, "2"⟩,
        "公共服务场所涉及医疗健康、社会保障、金融业务、生活缴费等服务事项的，应当保留现场指导、人工办理等传统服务方式。"⟩, .relatedProvision, "列举事项等还要求保留传统服务方式。"⟩]
     conclusion := "配备、指引和提供服务并列，第二款范围内不保留传统方式的缺口另计。"
     scopeNote := "限已认定的公共服务场所。未落入第二款的事项仍核第一款。"
     externalFacts := ["必要设备和辅助器具、设施标注指引、面向残疾人和老年人的服务是否达标。",
       "是否办理第二款范围内事项、现场指导和人工办理等传统方式是否按要求保留。"] },
   fun equipped guided served covered retained =>
     ⟨equipped.and (guided.and served), covered.and retained.not⟩⟩

theorem baseline_iff (e g s c t : FactStatus) :
    (venue.expected e g s c t).baseline = .established ↔
      e = .established ∧ g = .established ∧ s = .established := by
  simp only [venue, both]

theorem traditional_lapse_iff (e g s c t : FactStatus) :
    (venue.expected e g s c t).traditionalLapse = .established ↔
      c = .established ∧ t = .negated := by
  simp only [venue, both, absent]

theorem digital_only (c : FactStatus) :
    (venue.expected .established .established .established c .negated).baseline = .established ∧
    (venue.expected .established .established .established c .negated).traditionalLapse = c := by
  cases c <;> exact ⟨rfl, rfl⟩

@[legal_model] def counter :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-06-28", 40, "1"⟩,
        "行政服务机构、社区服务机构以及供水、供电、供气、供热等公共服务机构，应当设置低位服务台或者无障碍服务窗口，配备电子信息显示屏、手写板、语音提示等设备，为残疾人、老年人提供无障碍服务。"⟩
     methods := [.literal]
     conclusion := "低位服务台和无障碍窗口可以择一，另须满足设备与服务要求。"
     scopeNote := "限本条所列等公共服务机构，考察本条合规，不据此确认第39条合规。"
     externalFacts := ["两类服务设施分别是否设置，法定设备配备和向残疾人、老年人提供服务是否达标。"] },
   fun low window devices service => (low.or window).and (devices.and service)⟩

theorem counter_iff (l w d s : FactStatus) :
    counter.expected l w d s = .established ↔
      (l = .established ∨ w = .established) ∧ d = .established ∧ s = .established := by
  simp only [counter, both, either]

theorem window_instead (l d s : FactStatus) :
    counter.expected l .established d s = d.and s := by
  cases l <;> cases d <;> cases s <;> rfl

theorem equipment_still_needed (l w s : FactStatus) :
    counter.expected l w .negated s = .negated := by
  cases l <;> cases w <;> cases s <;> rfl

/-- 只核法定主体在特定活动中的强制服务义务。鼓励性条款另列，兼具不同身份时分别评价。 -/
@[legal_model] def legalDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-06-28", 41, "1"⟩,
        "司法机关、仲裁机构、法律援助机构应当依法为残疾人、老年人参加诉讼、仲裁活动和获得法律援助提供无障碍服务。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_029", "2023-06-28", 41, "2"⟩,
        "国家鼓励律师事务所、公证机构、司法鉴定机构、基层法律服务所等法律服务机构，结合所提供的服务内容提供无障碍服务。"⟩, .relatedProvision, "其他法律服务机构的鼓励性规定。"⟩]
     conclusion := "第一款主体在相应活动中对残疾人或老年人负有法定无障碍服务义务。"
     scopeNote := "第一款主体与诉讼、仲裁或获得法律援助的活动须相匹配。不从第二款单独推出第一款义务。"
     externalFacts := ["机关或机构是否属第一款主体，活动是否相应，参加人或受援人是否为残疾人、老年人。"] },
   fun listed matching disabled older => listed.and (matching.and (disabled.or older))⟩

theorem legal_duty_iff (l m d o : FactStatus) :
    legalDuty.expected l m d o = .established ↔
      l = .established ∧ m = .established ∧ (d = .established ∨ o = .established) := by
  simp only [legalDuty, both, either]

theorem older_participant (d : FactStatus) :
    legalDuty.expected .established .established d .established = .established := by
  exact (legal_duty_iff ..).mpr ⟨rfl, rfl, .inr rfl⟩

theorem encouragement_alone (m d o : FactStatus) :
    legalDuty.expected .negated m d o = .negated := rfl

/-- 按单场考试、同一考生核对。国家举办分支含条文列举的四类考试，学校统一考试另列。 -/
@[legal_model] structure Exam where
  listedStateExam : FactStatus
  schoolOrganized : FactStatus
  unified : FactStatus
  disabledCandidate : FactStatus

@[legal_model] def accommodation : LegalModel (Exam → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-06-28", 43, "2"⟩,
        "国家举办的教育考试、职业资格考试、技术技能考试、招录招聘考试以及各类学校组织的统一考试，应当为有残疾的考生提供便利服务。"⟩
     methods := [.literal]
     conclusion := "国家举办的列举考试或者学校组织的统一考试对有残疾考生负便利服务义务。"
     scopeNote := "只核第二款。考试性质外部认定，不把学校组织的任一考试都当作统一考试。"
     externalFacts := ["是否属于国家举办的教育、职业资格、技术技能、招录招聘考试，是否学校组织、统一考试，考生残疾情况。"] },
   fun x => (x.listedStateExam.or (x.schoolOrganized.and x.unified)).and x.disabledCandidate⟩

theorem accommodation_iff (x : Exam) :
    accommodation.expected x = .established ↔
      (x.listedStateExam = .established ∨
        x.schoolOrganized = .established ∧ x.unified = .established) ∧
      x.disabledCandidate = .established := by
  simp only [accommodation, both, either]

theorem school_only (u : FactStatus) :
    accommodation.expected ⟨.negated, .established, u, .established⟩ = u := by
  cases u <;> rfl

theorem listed_exam (s u d : FactStatus) :
    accommodation.expected ⟨.established, s, u, d⟩ = d := by
  cases d <;> rfl

/-- 两条路径各自的首次处置依据和针对特定责任人员的处分依据。 -/
@[legal_model] structure Response where
  firstMeasure : FactStatus
  discipline : FactStatus

/-- 实际责令、届期未改、拒不改正各有证明对象，不把法定应责令直接视为已责令。 -/
@[legal_model] structure FollowUp where
  ordered : FactStatus
  overdueUncorrected : FactStatus
  refusedCorrection : FactStatus
  directlyResponsible : FactStatus

@[legal_model] def publicResponse :
    LegalModel (FactStatus → FactStatus → FollowUp → Response) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-06-28", 68, "1"⟩,
        "负有公共服务职责的部门和单位未依法提供无障碍社会服务的，由本级人民政府或者上级主管部门责令限期改正；逾期未改正的，对直接负责的主管人员和其他直接责任人员依法给予处分。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨venue.reading.source, .relatedProvision, "公共服务场所。"⟩,
       ⟨counter.reading.source, .relatedProvision, "服务窗口与设备。"⟩,
       ⟨legalDuty.reading.source, .relatedProvision, "司法、仲裁和法律援助活动。"⟩]
     conclusion := "负有公共服务职责且未依法提供无障碍社会服务，应责令限期改正。已责令而逾期未改，依法处分直接责任人员。"
     scopeNote := "限第68条路径。设施缺项是否构成未依法提供服务须另核。"
     externalFacts := ["公共服务职责和未依法提供无障碍社会服务的认定，本级政府或上级主管部门已责令限期改正。",
       "期限届满是否仍未改正，是否直接负责的主管人员或其他直接责任人员。"] },
   fun publicRole omission f =>
     let basis := publicRole.and omission
     ⟨basis, basis.and (f.ordered.and (f.overdueUncorrected.and f.directlyResponsible))⟩⟩

theorem public_first_iff (p o : FactStatus) (f : FollowUp) :
    (publicResponse.expected p o f).firstMeasure = .established ↔
      p = .established ∧ o = .established := by
  simp only [publicResponse, both]

theorem public_discipline_iff (p o : FactStatus) (f : FollowUp) :
    (publicResponse.expected p o f).discipline = .established ↔
      (p = .established ∧ o = .established) ∧ f.ordered = .established ∧
      f.overdueUncorrected = .established ∧ f.directlyResponsible = .established := by
  simp only [publicResponse, both]

theorem public_overdue (r : FactStatus) :
    (publicResponse.expected .established .established
      ⟨.established, .established, r, .established⟩).discipline = .established := rfl

theorem order_outstanding (a : FactStatus) :
    (publicResponse.expected .established .established
      ⟨.negated, .undetermined, .undetermined, a⟩).firstMeasure = .established ∧
    (publicResponse.expected .established .established
      ⟨.negated, .undetermined, .undetermined, a⟩).discipline = .negated := ⟨rfl, rfl⟩

@[legal_model] def examResponse :
    LegalModel (Exam → FactStatus → FactStatus → FollowUp → Response) :=
  ⟨{ source := ⟨⟨.registered "cn_06_029", "2023-06-28", 69, "1"⟩,
        "考试举办者、组织者未依法向有残疾的考生提供便利服务的，由本级人民政府或者上级主管部门予以批评并责令改正；拒不改正的，对直接负责的主管人员和其他直接责任人员依法给予处分。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨accommodation.reading.source, .relatedProvision, "第43条第二款列明的考试路径。"⟩]
     conclusion := "举办者或组织者未依法提供考试便利，应受批评并被责令改正。拒不改正时依法处分直接责任人员。"
     scopeNote := "只核第43条第二款衔接路径。不要求先证明逾期，不从单纯逾期推断拒不改正。"
     externalFacts := ["是否举办者或组织者、是否依法提供便利，本级政府或上级主管部门是否已责令改正。",
       "是否拒不改正，是否直接负责的主管人员或其他直接责任人员。"] },
   fun x organizer provided f =>
     let basis := (accommodation.expected x).and (organizer.and provided.not)
     ⟨basis, basis.and (f.ordered.and (f.refusedCorrection.and f.directlyResponsible))⟩⟩

theorem exam_first_iff (x : Exam) (o p : FactStatus) (f : FollowUp) :
    (examResponse.expected x o p f).firstMeasure = .established ↔
      accommodation.expected x = .established ∧ o = .established ∧ p = .negated := by
  simp only [examResponse, both, absent]

theorem exam_discipline_iff (x : Exam) (o p : FactStatus) (f : FollowUp) :
    (examResponse.expected x o p f).discipline = .established ↔
      (examResponse.expected x o p f).firstMeasure = .established ∧
      f.ordered = .established ∧ f.refusedCorrection = .established ∧
      f.directlyResponsible = .established := by
  simp only [examResponse, both]

theorem overdue_not_refusal (r : FactStatus) :
    (examResponse.expected ⟨.negated, .established, .established, .established⟩
      .established .negated ⟨.established, .established, r, .established⟩).discipline = r := by
  cases r <;> rfl

theorem refusal_independent_of_time (t : FactStatus) :
    (examResponse.expected ⟨.established, .negated, .negated, .established⟩
      .established .negated ⟨.established, t, .established, .established⟩).discipline =
        .established := rfl

/-! ## NormVerify 逐条原文—规则机器对照投影（第39、40、41、43、68、69条） -/

@[legal_model, legal_non_action] inductive AccessServiceRuleClause where
  | art39p1VenueAccessibleEquipAndService
  | art39p2RetainTraditionalService
  | art40LowCounterAndDevices
  | art41p1JudicialArbitrationLegalAid
  | art41p2EncourageOtherLegalServices
  | art43p1EducationVenueAccessibility
  | art43p2DisabledExamineeConvenience
  | art68PublicServiceOmissionSanction
  | art69ExamConvenienceOmissionSanction
  deriving DecidableEq, Repr

@[legal_model] def art39p1Scope : LegalModel (List AccessServiceRuleClause) :=
  ⟨venue.reading, [.art39p1VenueAccessibleEquipAndService]⟩
@[legal_model] def art39p1Map : LegalModel.EnumerationMapping art39p1Scope :=
  art39p1Scope.mapSingleExplicit "公共服务场所应当配备必要的无障碍设备和辅助器具，标注指引无障碍设施，为残疾人、老年人提供无障碍服务"
  [.art39p1VenueAccessibleEquipAndService]
@[norm_projection] def art39p1Proj : LegalModel.EnumerationProjection art39p1Scope :=
  art39p1Map.statement .duty "公共服务场所"
    (decode := art39p1Map.decodeWrapped "公共服务场所应当")

@[legal_model] def art39p2Scope : LegalModel (List AccessServiceRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_029", "2023-06-28"⟩ (.ordinary 39) "2"
    "公共服务场所涉及医疗健康、社会保障、金融业务、生活缴费等服务事项的，应当保留现场指导、人工办理等传统服务方式。").literalModel
    "特定公共服务事项保留现场指导、人工办理等传统服务方式义务。" "对应第39条第2款。" [.art39p2RetainTraditionalService]
@[legal_model] def art39p2Map : LegalModel.EnumerationMapping art39p2Scope :=
  art39p2Scope.mapSingleExplicit "公共服务场所涉及医疗健康、社会保障、金融业务、生活缴费等服务事项的，应当保留现场指导、人工办理等传统服务方式"
  [.art39p2RetainTraditionalService]
@[norm_projection] def art39p2Proj : LegalModel.EnumerationProjection art39p2Scope :=
  art39p2Map.statement .duty "公共服务场所"
    (decode := art39p2Map.decodeWrapped "公共服务场所涉及医疗健康、社会保障、金融业务、生活缴费等服务事项的，应当")
    (prerequisites := ["涉及医疗健康、社会保障、金融业务、生活缴费等服务事项"])

@[legal_model] def art40Scope : LegalModel (List AccessServiceRuleClause) :=
  ⟨counter.reading, [.art40LowCounterAndDevices]⟩
@[legal_model] def art40Map : LegalModel.EnumerationMapping art40Scope :=
  art40Scope.mapSingleExplicit
    "行政服务机构、社区服务机构以及供水、供电、供气、供热等公共服务机构，应当设置低位服务台或者无障碍服务窗口，配备电子信息显示屏、手写板、语音提示等设备，为残疾人、老年人提供无障碍服务"
    [.art40LowCounterAndDevices]
@[norm_projection] def art40Proj : LegalModel.EnumerationProjection art40Scope :=
  art40Map.statement .duty "行政服务机构、社区服务机构以及供水、供电、供气、供热等公共服务机构"
    (decode := art40Map.decodeWrapped "行政服务机构、社区服务机构以及供水、供电、供气、供热等公共服务机构，应当")

@[legal_model] def art41p1Scope : LegalModel (List AccessServiceRuleClause) :=
  ⟨legalDuty.reading, [.art41p1JudicialArbitrationLegalAid]⟩
@[legal_model] def art41p1Map : LegalModel.EnumerationMapping art41p1Scope :=
  art41p1Scope.mapSingleExplicit "司法机关、仲裁机构、法律援助机构应当依法为残疾人、老年人参加诉讼、仲裁活动和获得法律援助提供无障碍服务"
  [.art41p1JudicialArbitrationLegalAid]
@[norm_projection] def art41p1Proj : LegalModel.EnumerationProjection art41p1Scope :=
  art41p1Map.statement .duty "司法机关、仲裁机构、法律援助机构"
    (decode := art41p1Map.decodeWrapped "司法机关、仲裁机构、法律援助机构应当")

@[legal_model] def art41p2Scope : LegalModel (List AccessServiceRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_029", "2023-06-28"⟩ (.ordinary 41) "2"
    "国家鼓励律师事务所、公证机构、司法鉴定机构、基层法律服务所等法律服务机构，结合所提供的服务内容提供无障碍服务。").literalModel
    "国家鼓励其他法律服务机构提供无障碍服务。" "对应第41条第2款。" [.art41p2EncourageOtherLegalServices]
@[legal_model] def art41p2Map : LegalModel.EnumerationMapping art41p2Scope :=
  art41p2Scope.mapSingleExplicit "国家鼓励律师事务所、公证机构、司法鉴定机构、基层法律服务所等法律服务机构，结合所提供的服务内容提供无障碍服务"
  [.art41p2EncourageOtherLegalServices]
@[norm_projection] def art41p2Proj : LegalModel.EnumerationProjection art41p2Scope :=
  art41p2Map.statement .permission "国家"
    (decode := art41p2Map.decodeExact
      "鼓励法律服务机构结合所提供的服务内容提供无障碍服务"
      "国家鼓励律师事务所、公证机构、司法鉴定机构、基层法律服务所等法律服务机构，结合所提供的服务内容提供无障碍服务")

@[legal_model] def art43p1Scope : LegalModel (List AccessServiceRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_029", "2023-06-28"⟩ (.ordinary 43) "1"
    "教育行政部门和教育机构应当加强教育场所的无障碍环境建设，为有残疾的师生、员工提供无障碍服务。").literalModel
    "教育行政部门和教育机构加强教育场所无障碍建设义务。" "对应第43条第1款。" [.art43p1EducationVenueAccessibility]
@[legal_model] def art43p1Map : LegalModel.EnumerationMapping art43p1Scope :=
  art43p1Scope.mapSingleExplicit "教育行政部门和教育机构应当加强教育场所的无障碍环境建设，为有残疾的师生、员工提供无障碍服务" [.art43p1EducationVenueAccessibility]
@[norm_projection] def art43p1Proj : LegalModel.EnumerationProjection art43p1Scope :=
  art43p1Map.statement .duty "教育行政部门和教育机构"
    (decode := art43p1Map.decodeWrapped "教育行政部门和教育机构应当")

@[legal_model] def art43p2Scope : LegalModel (List AccessServiceRuleClause) :=
  ⟨accommodation.reading, [.art43p2DisabledExamineeConvenience]⟩
@[legal_model] def art43p2Map : LegalModel.EnumerationMapping art43p2Scope :=
  art43p2Scope.mapSingleExplicit "国家举办的教育考试、职业资格考试、技术技能考试、招录招聘考试以及各类学校组织的统一考试，应当为有残疾的考生提供便利服务"
  [.art43p2DisabledExamineeConvenience]
@[norm_projection] def art43p2Proj : LegalModel.EnumerationProjection art43p2Scope :=
  art43p2Map.statement .duty "国家举办的教育考试、职业资格考试、技术技能考试、招录招聘考试以及各类学校组织的统一考试的组织者"
    (decode := art43p2Map.decodeWrapped "国家举办的教育考试、职业资格考试、技术技能考试、招录招聘考试以及各类学校组织的统一考试，应当")

@[legal_model] def art68Scope : LegalModel (List AccessServiceRuleClause) :=
  ⟨publicResponse.reading, [.art68PublicServiceOmissionSanction]⟩
@[legal_model] def art68Map : LegalModel.EnumerationMapping art68Scope :=
  art68Scope.mapSingleExplicit
    "负有公共服务职责的部门和单位未依法提供无障碍社会服务的，由本级人民政府或者上级主管部门责令限期改正；逾期未改正的，对直接负责的主管人员和其他直接责任人员依法给予处分"
    [.art68PublicServiceOmissionSanction]
@[norm_projection] def art68Proj : LegalModel.EnumerationProjection art68Scope :=
  art68Map.statement .penalty "本级人民政府或者上级主管部门"
    (decode := art68Map.decodeWrapped "负有公共服务职责的部门和单位未依法提供无障碍社会服务的，由本级人民政府或者上级主管部门")
    (prerequisites := ["负有公共服务职责的部门和单位未依法提供无障碍社会服务"])
    (proceduralTiming := some "限期")

@[legal_model] def art69Scope : LegalModel (List AccessServiceRuleClause) :=
  ⟨examResponse.reading, [.art69ExamConvenienceOmissionSanction]⟩
@[legal_model] def art69Map : LegalModel.EnumerationMapping art69Scope :=
  art69Scope.mapSingleExplicit
    "考试举办者、组织者未依法向有残疾的考生提供便利服务的，由本级人民政府或者上级主管部门予以批评并责令改正；拒不改正的，对直接负责的主管人员和其他直接责任人员依法给予处分"
    [.art69ExamConvenienceOmissionSanction]
@[norm_projection] def art69Proj : LegalModel.EnumerationProjection art69Scope :=
  art69Map.statement .penalty "本级人民政府或者上级主管部门"
    (decode := art69Map.decodeWrapped "考试举办者、组织者未依法向有残疾的考生提供便利服务的，由本级人民政府或者上级主管部门")
    (prerequisites := ["考试举办者、组织者未依法向有残疾的考生提供便利服务"])

end CnLaw.Semantics.Social.AccessibleServices.ServiceAndExam
