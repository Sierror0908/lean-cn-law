import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国教师法》教师资格、聘任与考核结果
2009-08-27 施行（本次核对 2026-12-15）
https://www.gjxfj.gov.cn/gjxfj/fgwj/flfg/webinfo/2014/05/1601761496653503.htm

第14条的犯罪性质和刑罚必须落在同一罪项上。按已确定归属的罪项逐项取证，
不把不同案件中的片段拼接成新的资格障碍。聘任合同与考核则分别核查，
即使考核程序存在问题，结果是否被实际采用也仍是独立事实。
-/

namespace CnLaw.Semantics.Teachers.QualificationReview
open CnLaw CnLaw.Organization

/-- 同一罪项的主观性质以及该罪所受刑罚是否达到有期徒刑以上。
并罚情形的法律归属由外部核定。 -/
@[legal_model] structure Count where
  intentional : FactStatus
  atLeastFixedTerm : FactStatus
  deriving DecidableEq

/-- 第一参数独立核对剥夺政治权利。第三参数表示是否已查清全部相关罪项。
未查清时，已知的肯定事由仍可独立触发，未见事由则保持未定。 -/
@[legal_model] def bar : LegalModel (FactStatus → List Count → Bool → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 14, "1"⟩,
        "受到剥夺政治权利或者故意犯罪受到有期徒刑以上刑事处罚的，不能取得教师资格；已经取得教师资格的，丧失教师资格。"⟩
     methods := [.literal]
     conclusion := "剥夺政治权利独立触发，另一分支须同一罪项系故意犯罪且受有期徒刑以上刑事处罚。"
     scopeNote := "仅计算第14条共同障碍，不判断罪名、判决效力、缓刑适用或其他从业限制。"
     externalFacts := ["剥夺政治权利、各相关罪项的故意与刑罚档次、已核记录是否完整。"] },
   fun deprived counts complete => deprived.or
     (counts.foldr (fun c rest => (c.intentional.and c.atLeastFixedTerm).or rest)
       (if complete then .negated else .undetermined))⟩

@[legal_auxiliary "析取成立的纯三值真值表"]
private theorem eitherPositive (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem bar_iff (d : FactStatus) (cs : List Count) (b : Bool) :
    bar.expected d cs b = .established ↔ d = .established ∨
      ∃ c ∈ cs, c.intentional = .established ∧ c.atLeastFixedTerm = .established := by
  simp only [bar, eitherPositive]
  apply or_congr_right
  induction cs with
  | nil => cases b <;> simp
  | cons c cs ih =>
    simp only [List.foldr_cons, eitherPositive, FactStatus.and_eq_established_iff, ih,
      List.mem_cons, or_and_right, exists_or, exists_eq_left]

theorem no_cross_count :
    bar.expected .negated [⟨.established, .negated⟩, ⟨.negated, .established⟩] true =
      .negated := by decide

theorem independent_deprivation (cs : List Count) (b : Bool) :
    bar.expected .established cs b = .established := rfl

theorem incomplete_record :
    bar.expected .negated [] false = .undetermined ∧
    bar.expected .negated [⟨.established, .established⟩] false = .established := by decide

/-- 只在障碍发生前已取得教师资格时发生丧失。 -/
@[legal_model] def loss : LegalModel (FactStatus → FactStatus → List Count → Bool → FactStatus) :=
  ⟨{ source := bar.reading.source
     methods := [.literal]
     conclusion := "已经取得资格者遇第14条事由丧失资格。未取得者只涉及取得限制。"
     scopeNote := "区分丧失与行政撤销，不判断证书收缴和劳动关系。"
     externalFacts := ["事由发生前是否已经取得资格及同一人的第14条证据。"] },
   fun held d cs b => held.and (bar.expected d cs b)⟩

theorem loss_requires_prior (held d : FactStatus) (cs : List Count) (b : Bool) :
    loss.expected held d cs b = .established ↔ held = .established ∧
      (d = .established ∨ ∃ c ∈ cs, c.intentional = .established ∧ c.atLeastFixedTerm = .established) := by
  simp only [loss, FactStatus.and_eq_established_iff, bar_iff]

/-- 在第10条中国公民申请场景下逐项举证。 -/
@[legal_model] structure Applicant where
  observesLaw : FactStatus
  lovesEducation : FactStatus
  goodCharacter : FactStatus
  education : FactStatus
  nationalExam : FactStatus
  teachingAbility : FactStatus
  recognized : FactStatus

@[legal_model] def qualification :
    LegalModel (Applicant → FactStatus → List Count → Bool → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 10, "2"⟩,
        "中国公民凡遵守宪法和法律，热爱教育事业，具有良好的思想品德，具备本法规定的学历或者经国家教师资格考试合格，有教育教学能力，经认定合格的，可以取得教师资格。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨bar.reading.source, .relatedProvision, "法定取得障碍。"⟩]
     conclusion := "学历或者国家教师资格考试合格满足其中一项，其余正面条件和无第14条障碍仍需分别核实。"
     scopeNote := "核对第10条与第14条，学历和考试适用标准另核。不作实际发证决定。"
     externalFacts := ["中国公民身份已核，守法、热爱教育、品德、学历、考试、教学能力、认定结果和障碍事实。"] },
   fun f d cs b => FactStatus.all [f.observesLaw, f.lovesEducation, f.goodCharacter,
     f.education.or f.nationalExam, f.teachingAbility, f.recognized, (bar.expected d cs b).not]⟩

theorem entry_iff (f : Applicant) (d : FactStatus) (cs : List Count) (b : Bool) :
    qualification.expected f d cs b = .established ↔
      f.observesLaw = .established ∧ f.lovesEducation = .established ∧
      f.goodCharacter = .established ∧ (f.education = .established ∨ f.nationalExam = .established) ∧
      f.teachingAbility = .established ∧ f.recognized = .established ∧
      bar.expected d cs b = .negated := by
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [qualification, FactStatus.all, FactStatus.and_eq_established_iff, eitherPositive,
    hn, and_true]

theorem exam_without_recognition (r : FactStatus) :
    qualification.expected ⟨.established, .established, .established, .negated,
      .established, .established, r⟩ .negated [] true = r := by
  cases r <;> rfl

theorem loss_excludes_entry (f : Applicant) (h d : FactStatus) (cs : List Count) (b : Bool)
    (lost : loss.expected h d cs b = .established) :
    qualification.expected f d cs b ≠ .established := by
  intro ok
  have bad := ((FactStatus.and_eq_established_iff h (bar.expected d cs b)).mp lost).2
  have valid := ((entry_iff f d cs b).mp ok).2.2.2.2.2.2
  rw [bad] at valid
  contradiction

/-- 学校已经实施聘任制，按同一合同分别查平等地位、双方签订及三类明确内容。 -/
@[legal_model] def appointment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 17, "1"⟩,
        "学校和其他教育机构应当逐步实行教师聘任制。教师的聘任应当遵循双方地位平等的原则，由学校和教师签订聘任合同，明确规定双方的权利、义务和责任。"⟩
     methods := [.literal]
     conclusion := "双方地位平等、双方签订和权利义务责任约定明确共同构成本条核对事项。"
     scopeNote := "不把逐步实行解释为全部学校均已实施，不判断合同效力。"
     externalFacts := ["平等地位、学校与教师签订合同、双方权利、义务、责任是否明确。"] },
   fun equal signed rights duties liability => FactStatus.all [equal, signed, rights, duties, liability]⟩

theorem terms_after_signature (r d l : FactStatus) :
    appointment.expected .established .established r d l = .established ↔
      r = .established ∧ d = .established ∧ l = .established := by
  simp [appointment, FactStatus.all, FactStatus.and_eq_established_iff]

theorem unequal_terms (r d l : FactStatus) :
    appointment.expected .negated .established r d l = .negated := rfl

/-- 学校或其他教育机构对同一教师的考核材料。 -/
@[legal_model] structure Review where
  politicalThought : FactStatus
  professionalLevel : FactStatus
  workAttitude : FactStatus
  performance : FactStatus
  objective : FactStatus
  fair : FactStatus
  accurate : FactStatus
  heardTeacher : FactStatus
  heardPeers : FactStatus
  heardStudents : FactStatus

@[legal_model] def dimensions : LegalModel (Review → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 22, "1"⟩,
        "学校或者其他教育机构应当对教师的政治思想、业务水平、工作态度和工作成绩进行考核。"⟩
     methods := [.literal]
     conclusion := "考核应覆盖政治思想、业务水平、工作态度和工作成绩。"
     scopeNote := "只核内容覆盖，不认定成绩优劣及教育行政部门指导监督情况。"
     externalFacts := ["四项内容是否各有考核。"] },
   fun r => FactStatus.all [r.politicalThought, r.professionalLevel, r.workAttitude, r.performance]⟩

theorem coverage_iff (r : Review) :
    dimensions.expected r = .established ↔
      r.politicalThought = .established ∧ r.professionalLevel = .established ∧
      r.workAttitude = .established ∧ r.performance = .established := by
  simp [dimensions, FactStatus.all, FactStatus.and_eq_established_iff]

theorem scores_alone (r : Review) :
    dimensions.expected {r with performance := .established, workAttitude := .negated} = .negated := by
  cases r.politicalThought <;> cases r.professionalLevel <;> rfl

@[legal_model] def reviewQuality : LegalModel (Review → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 23, "1"⟩,
        "考核应当客观、公正、准确，充分听取教师本人、其他教师以及学生的意见。"⟩
     methods := [.literal]
     conclusion := "客观、公正、准确及充分听取三方意见须一并核对。"
     scopeNote := "不从听取意见推断同意结果，充分程度由外部核定。"
     externalFacts := ["客观性、公正性、准确性，以及是否分别充分听取教师本人、其他教师和学生意见。"] },
   fun r => FactStatus.all [r.objective, r.fair, r.accurate, r.heardTeacher, r.heardPeers, r.heardStudents]⟩

theorem voices_iff (r : Review) (o : r.objective = .established)
    (f : r.fair = .established) (a : r.accurate = .established) :
    reviewQuality.expected r = .established ↔
      r.heardTeacher = .established ∧ r.heardPeers = .established ∧ r.heardStudents = .established := by
  simp [reviewQuality, FactStatus.all, FactStatus.and_eq_established_iff, o, f, a]

/-- 就一项受聘任教、晋升工资或实施奖惩的决定核对。
前项为考核内容与质量，后项为存在考核结果且决定以该结果为依据。 -/
@[legal_model] def useOfResult :
    LegalModel (Review → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 24, "1"⟩,
        "教师考核结果是受聘任教、晋升工资、实施奖惩的依据。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨dimensions.reading.source, .relatedProvision, "内容覆盖。"⟩,
       ⟨reviewQuality.reading.source, .relatedProvision, "质量和意见。"⟩]
     conclusion := "考核结果是任教聘任、工资晋升和奖惩的依据。分别核实考核本身及结果是否实际作为决定依据。"
     scopeNote := "不推定唯一依据、自动晋升、当然解聘或程序瑕疵的效力。"
     externalFacts := ["具体决定属于所列事项，是否形成考核结果及是否以该结果为依据。"] },
   fun r existsResult used => ((dimensions.expected r).and (reviewQuality.expected r), existsResult.and used)⟩

theorem basis_independent (r : Review) (a u : FactStatus) :
    (useOfResult.expected r a u).2 = .established ↔
      a = .established ∧ u = .established := FactStatus.and_eq_established_iff a u

theorem result_despite_omitted_students :
    useOfResult.expected ⟨.established, .established, .established, .established,
      .established, .established, .established, .established, .established, .negated⟩
        .established .established = (.negated, .established) := by decide

/-! ## NormVerify 逐条原文—规则对照投影（第 10、14、17、22、23、24 条） -/

/-- 第 10、14、17、22、23、24 条逐条机器核验规范项。 -/
@[legal_model, legal_non_action] inductive QualificationNormClause where
  | art10p1System
  | art10p2Qualification
  | art14p1NoAcquire
  | art14p1LoseQualification
  | art17p1GradualAppointment
  | art17p1AppointmentContract
  | art17p2ImplementationRules
  | art22p1AssessmentDuty
  | art22p2GuidanceSupervision
  | art23p1AssessmentStandards
  | art24p1ResultBasis
  deriving DecidableEq

@[legal_model] def art10p1Model : LegalModel (List QualificationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 10 "1"
    "国家实行教师资格制度。").literalModel
    "国家实行教师资格制度。"
    "仅核对第 10 条第 1 款。"
    [.art10p1System]

@[legal_model] def art10p1Mapping : LegalModel.EnumerationMapping art10p1Model :=
  art10p1Model.mapSingleExplicit "国家实行教师资格制度" [.art10p1System]

@[norm_projection] def art10p1Projection : LegalModel.EnumerationProjection art10p1Model :=
  art10p1Mapping.statement .other "国家"
    (decode := art10p1Mapping.decodeExact "实行教师资格制度" "国家实行教师资格制度")

@[legal_model] def art10p2Model : LegalModel (List QualificationNormClause) :=
  qualification.reading.source.literalModel
    "中国公民满足全部法定正面条件并经认定合格的，可以取得教师资格。"
    "仅核对第 10 条第 2 款。"
    [.art10p2Qualification]

@[legal_model] def art10p2Mapping : LegalModel.EnumerationMapping art10p2Model :=
  art10p2Model.mapSingleExplicit
    "中国公民凡遵守宪法和法律，热爱教育事业，具有良好的思想品德，具备本法规定的学历或者经国家教师资格考试合格，有教育教学能力，经认定合格的，可以取得教师资格"
    [.art10p2Qualification]

@[norm_projection] def art10p2Projection : LegalModel.EnumerationProjection art10p2Model :=
  art10p2Mapping.statement .permission "中国公民"
    (decode := art10p2Mapping.decodeExact "可以取得教师资格"
      "中国公民凡遵守宪法和法律，热爱教育事业，具有良好的思想品德，具备本法规定的学历或者经国家教师资格考试合格，有教育教学能力，经认定合格的，可以取得教师资格")
    (prerequisites := [
      "遵守宪法和法律", "热爱教育事业", "具有良好的思想品德",
      "具备本法规定的学历或者经国家教师资格考试合格", "有教育教学能力", "经认定合格"])

@[legal_model] def art14p1NoAcquireModel : LegalModel (List QualificationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 14 "1"
    "受到剥夺政治权利或者故意犯罪受到有期徒刑以上刑事处罚的，不能取得教师资格；").literalModel
    "受到剥夺政治权利或者故意犯罪受到有期徒刑以上刑事处罚的，不能取得教师资格。"
    "仅核对第 14 条第 1 款前分句。"
    [.art14p1NoAcquire]

@[legal_model] def art14p1NoAcquireMapping : LegalModel.EnumerationMapping art14p1NoAcquireModel :=
  art14p1NoAcquireModel.mapSingleExplicit
    "受到剥夺政治权利或者故意犯罪受到有期徒刑以上刑事处罚的，不能取得教师资格"
    [.art14p1NoAcquire]

@[norm_projection] def art14p1NoAcquireProjection :
    LegalModel.EnumerationProjection art14p1NoAcquireModel :=
  art14p1NoAcquireMapping.statement .prohibition
    "受到剥夺政治权利或者故意犯罪受到有期徒刑以上刑事处罚的人员"
    (decode := art14p1NoAcquireMapping.decodeExact "不能取得教师资格"
      "受到剥夺政治权利或者故意犯罪受到有期徒刑以上刑事处罚的，不能取得教师资格")
    (prerequisites := ["受到剥夺政治权利或者故意犯罪受到有期徒刑以上刑事处罚"])

@[legal_model] def art14p1LoseModel : LegalModel (List QualificationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 14 "1"
    "已经取得教师资格的，丧失教师资格。").literalModel
    "已经取得教师资格而遇第 14 条法定障碍事由的，丧失教师资格。"
    "仅核对第 14 条第 1 款后分句。"
    [.art14p1LoseQualification]

@[legal_model] def art14p1LoseMapping : LegalModel.EnumerationMapping art14p1LoseModel :=
  art14p1LoseModel.mapSingleExplicit "已经取得教师资格的，丧失教师资格" [.art14p1LoseQualification]

@[norm_projection] def art14p1LoseProjection :
    LegalModel.EnumerationProjection art14p1LoseModel :=
  art14p1LoseMapping.statement .effect "已经取得教师资格的人员"
    (decode := art14p1LoseMapping.decodeExact "丧失教师资格"
      "已经取得教师资格的，丧失教师资格")
    (prerequisites := ["受到剥夺政治权利或者故意犯罪受到有期徒刑以上刑事处罚"])

@[legal_model] def art17p1GradualModel : LegalModel (List QualificationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 17 "1"
    "学校和其他教育机构应当逐步实行教师聘任制。").literalModel
    "学校和其他教育机构应当逐步实行教师聘任制。"
    "仅核对第 17 条第 1 款第一句。"
    [.art17p1GradualAppointment]

@[legal_model] def art17p1GradualMapping : LegalModel.EnumerationMapping art17p1GradualModel :=
  art17p1GradualModel.mapSingleExplicit "学校和其他教育机构应当逐步实行教师聘任制" [.art17p1GradualAppointment]

@[norm_projection] def art17p1GradualProjection :
    LegalModel.EnumerationProjection art17p1GradualModel :=
  art17p1GradualMapping.statement .duty "学校和其他教育机构"
    (decode := art17p1GradualMapping.decodeExact "逐步实行教师聘任制"
      "学校和其他教育机构应当逐步实行教师聘任制")
    (proceduralTiming := some "逐步")

@[legal_model] def art17p1ContractModel : LegalModel (List QualificationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 17 "1"
    "教师的聘任应当遵循双方地位平等的原则，由学校和教师签订聘任合同，明确规定双方的权利、义务和责任。").literalModel
    "教师聘任遵循双方地位平等原则，由学校和教师签订聘任合同明确双方权利、义务和责任。"
    "仅核对第 17 条第 1 款第二句。"
    [.art17p1AppointmentContract]

@[legal_model] def art17p1ContractMapping : LegalModel.EnumerationMapping art17p1ContractModel :=
  art17p1ContractModel.mapSingleExplicit
    "教师的聘任应当遵循双方地位平等的原则，由学校和教师签订聘任合同，明确规定双方的权利、义务和责任"
    [.art17p1AppointmentContract]

@[norm_projection] def art17p1ContractProjection :
    LegalModel.EnumerationProjection art17p1ContractModel :=
  art17p1ContractMapping.statement .procedure "学校和教师"
    (decode := art17p1ContractMapping.decodeExact
      "遵循双方地位平等的原则签订聘任合同，明确规定双方的权利、义务和责任"
      "教师的聘任应当遵循双方地位平等的原则，由学校和教师签订聘任合同，明确规定双方的权利、义务和责任")

@[legal_model] def art17p2Model : LegalModel (List QualificationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 17 "2"
    "实施教师聘任制的步骤、办法由国务院教育行政部门规定。").literalModel
    "实施教师聘任制的步骤和办法由国务院教育行政部门规定。"
    "仅核对第 17 条第 2 款。"
    [.art17p2ImplementationRules]

@[legal_model] def art17p2Mapping : LegalModel.EnumerationMapping art17p2Model :=
  art17p2Model.mapSingleExplicit "实施教师聘任制的步骤、办法由国务院教育行政部门规定" [.art17p2ImplementationRules]

@[norm_projection] def art17p2Projection : LegalModel.EnumerationProjection art17p2Model :=
  art17p2Mapping.statement .authority "国务院教育行政部门"
    (decode := art17p2Mapping.decodeExact "规定实施教师聘任制的步骤、办法"
      "实施教师聘任制的步骤、办法由国务院教育行政部门规定")

@[legal_model] def art22p1Model : LegalModel (List QualificationNormClause) :=
  dimensions.reading.source.literalModel
    "学校或者其他教育机构应当对教师政治思想、业务水平、工作态度和工作成绩进行考核。"
    "仅核对第 22 条第 1 款。"
    [.art22p1AssessmentDuty]

@[legal_model] def art22p1Mapping : LegalModel.EnumerationMapping art22p1Model :=
  art22p1Model.mapSingleExplicit
    "学校或者其他教育机构应当对教师的政治思想、业务水平、工作态度和工作成绩进行考核"
    [.art22p1AssessmentDuty]

@[norm_projection] def art22p1Projection : LegalModel.EnumerationProjection art22p1Model :=
  art22p1Mapping.statement .duty "学校或者其他教育机构"
    (decode := art22p1Mapping.decodeExact
      "对教师的政治思想、业务水平、工作态度和工作成绩进行考核"
      "学校或者其他教育机构应当对教师的政治思想、业务水平、工作态度和工作成绩进行考核")

@[legal_model] def art22p2Model : LegalModel (List QualificationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 22 "2"
    "教育行政部门对教师的考核工作进行指导、监督。").literalModel
    "教育行政部门对教师考核工作进行指导和监督。"
    "仅核对第 22 条第 2 款。"
    [.art22p2GuidanceSupervision]

@[legal_model] def art22p2Mapping : LegalModel.EnumerationMapping art22p2Model :=
  art22p2Model.mapSingleExplicit "教育行政部门对教师的考核工作进行指导、监督" [.art22p2GuidanceSupervision]

@[norm_projection] def art22p2Projection : LegalModel.EnumerationProjection art22p2Model :=
  art22p2Mapping.statement .authority "教育行政部门"
    (decode := art22p2Mapping.decodeExact "对教师的考核工作进行指导、监督"
      "教育行政部门对教师的考核工作进行指导、监督")

@[legal_model] def art23p1Model : LegalModel (List QualificationNormClause) :=
  reviewQuality.reading.source.literalModel
    "考核应当客观、公正、准确，充分听取教师本人、其他教师以及学生的意见。"
    "仅核对第 23 条第 1 款。"
    [.art23p1AssessmentStandards]

@[legal_model] def art23p1Mapping : LegalModel.EnumerationMapping art23p1Model :=
  art23p1Model.mapSingleExplicit "考核应当客观、公正、准确，充分听取教师本人、其他教师以及学生的意见" [.art23p1AssessmentStandards]

@[norm_projection] def art23p1Projection : LegalModel.EnumerationProjection art23p1Model :=
  art23p1Mapping.statement .duty "考核实施者"

@[legal_model] def art24p1Model : LegalModel (List QualificationNormClause) :=
  useOfResult.reading.source.literalModel
    "教师考核结果是受聘任教、晋升工资、实施奖惩的依据。"
    "仅核对第 24 条第 1 款。"
    [.art24p1ResultBasis]

@[legal_model] def art24p1Mapping : LegalModel.EnumerationMapping art24p1Model :=
  art24p1Model.mapSingleExplicit "教师考核结果是受聘任教、晋升工资、实施奖惩的依据" [.art24p1ResultBasis]

@[norm_projection] def art24p1Projection : LegalModel.EnumerationProjection art24p1Model :=
  art24p1Mapping.statement .other "教师考核结果"
    (decode := art24p1Mapping.decodeExact "作为受聘任教、晋升工资、实施奖惩的依据"
      "教师考核结果是受聘任教、晋升工资、实施奖惩的依据")

end CnLaw.Semantics.Teachers.QualificationReview
