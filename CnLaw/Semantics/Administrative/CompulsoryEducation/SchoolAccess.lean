import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国义务教育法》入学保障、随班就读与开除禁令
2018-12-29 施行（本次核对 2026-12-15）
https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3517364.html

第12条以同一儿童和同一受教育地为单位。第19、27条分别检验随班就读与学生管理。
第57条只追踪已核实的法定行为，不把学习帮助缺失当作拒收，不以学生违纪程度
替代对学校行为严重性的判断。
-/

namespace CnLaw.Semantics.CompulsoryEducation.SchoolAccess
open CnLaw CnLaw.Organization

/-- 适龄举证、户籍地匹配、监护人工作地匹配、居住地匹配。
后两项中的人员须为父母或其他法定监护人，地点均与本次接受义务教育地点比较。 -/
@[legal_model] structure Locality where
  schoolAge : FactStatus
  registeredHere : FactStatus
  guardianWorksHere : FactStatus
  guardianLivesHere : FactStatus

/-- 三项为免试、户籍地就近入学、非户籍地平等条件的适用。 -/
@[legal_model] def access : LegalModel (Locality → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 12, "1"⟩,
        "适龄儿童、少年免试入学。地方各级人民政府应当保障适龄儿童、少年在户籍所在地学校就近入学。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_008", "2018-12-29", 12, "2"⟩,
        "父母或者其他法定监护人在非户籍所在地工作或者居住的适龄儿童、少年，在其父母或者其他法定监护人工作或者居住地接受义务教育的，当地人民政府应当为其提供平等接受义务教育的条件。具体办法由省、自治区、直辖市规定。"⟩, .relatedProvision, "非户籍地平等条件及地方实施办法。"⟩]
     conclusion := "免试不以户籍地为限。户籍地保障就近入学，在监护人工作地或居住地异地就学时当地政府提供平等条件。"
     scopeNote := "不指定具体学校，不判断省级实施办法中的材料要求及第3款另行保障。"
     externalFacts := ["适龄、户籍地及法定监护人与本次受教育地的工作或居住联系。"] },
   fun f => (f.schoolAge, f.schoolAge.and f.registeredHere,
     (f.schoolAge.and f.registeredHere.not).and (f.guardianWorksHere.or f.guardianLivesHere))⟩

theorem home_access (w r : FactStatus) :
    access.expected ⟨.established, .established, w, r⟩ =
      (.established, .established, .negated) := rfl

theorem nonlocal_links (w r : FactStatus) :
    access.expected ⟨.established, .negated, w, r⟩ =
      (.established, .negated, .established) ↔ w = .established ∨ r = .established := by
  cases w <;> cases r <;> decide

theorem unknown_home (r : FactStatus) :
    access.expected ⟨.established, .undetermined, .established, r⟩ =
      (.established, .undetermined, .undetermined) := rfl

theorem no_double_location (f : Locality) (h : (access.expected f).2.1 = .established) :
    (access.expected f).2.2 = .negated := by
  obtain ⟨_, hr⟩ := (FactStatus.and_eq_established_iff _ _).mp
    (show f.schoolAge.and f.registeredHere = .established from h)
  change ((f.schoolAge.and f.registeredHere.not).and _) = .negated
  rw [hr]
  cases f.schoolAge <;> rfl

/-- 逐一核对同一普通学校与适龄儿童、少年的随班就读事实。
拒收须有独立证据，尚在办理与拒收不同。 -/
@[legal_model] structure Inclusion where
  disability : FactStatus
  ableToAttend : FactStatus
  refused : FactStatus
  learningHelp : FactStatus
  rehabilitationHelp : FactStatus

/-- 第一项为接收义务，第二项为违反该义务的拒收，第三项为两类帮助都已提供。 -/
@[legal_model] def inclusion : LegalModel (Inclusion → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 19, "2"⟩,
        "普通学校应当接收具有接受普通教育能力的残疾适龄儿童、少年随班就读，并为其学习、康复提供帮助。"⟩
     methods := [.literal]
     conclusion := "普通学校应接收具有接受普通教育能力的残疾适龄儿童、少年随班就读，另需提供学习和康复帮助。"
     scopeNote := "在负有相应招生职责的普通学校核对。第三项为帮助事实，并不判断在特定个案中的义务是否已发生。"
     externalFacts := ["残疾、接受普通教育能力、是否实际拒收、两种帮助是否提供。"] },
   fun f =>
     let eligible := f.disability.and f.ableToAttend
     (eligible, eligible.and f.refused, f.learningHelp.and f.rehabilitationHelp)⟩

theorem refusal_iff (f : Inclusion) :
    (inclusion.expected f).2.1 = .established ↔
      (f.disability = .established ∧ f.ableToAttend = .established) ∧ f.refused = .established := by
  simp only [inclusion, FactStatus.and_eq_established_iff]

theorem missing_capacity (a b : FactStatus) :
    (inclusion.expected ⟨.established, .undetermined, .established, a, b⟩).2.1 =
      .undetermined := rfl

theorem support_separate (r : FactStatus) :
    inclusion.expected ⟨.established, .established, .negated, .established, r⟩ =
      (.established, .negated, r) := by
  cases r <;> rfl

/-- 第一项为应批评教育而未予批评教育，第二项为本条所禁的开除。
按学校对该次违反管理制度行为的处置审查。 -/
@[legal_model] def discipline :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 27, "1"⟩,
        "对违反学校管理制度的学生，学校应当予以批评教育，不得开除。"⟩
     methods := [.literal]
     conclusion := "学校须批评教育违反学校管理制度的学生，并受不得开除的独立约束。"
     scopeNote := "仅核义务教育阶段第27条场景，其他情形的开除是否合法另查。"
     externalFacts := ["违反管理制度、是否已予批评教育、学校有无就该事开除学生。"] },
   fun breach educated expelled => (breach.and educated.not, breach.and expelled)⟩

theorem education_no_defence (e : FactStatus) :
    (discipline.expected .established e .established).2 = .established := rfl

theorem omission_without_expulsion :
    discipline.expected .established .negated .negated = (.established, .negated) := by decide

/-- 同一学校的相关事实。其他违反本法的开除单独举证。
严重性和特定人员的直接责任均针对已核行为，不能从学生违纪反推。 -/
@[legal_model] structure Incident where
  pupil : Inclusion
  tracking : FactStatus
  breach : FactStatus
  educated : FactStatus
  expelledForBreach : FactStatus
  otherUnlawfulExpulsion : FactStatus
  unapprovedText : FactStatus
  serious : FactStatus
  directlyResponsible : FactStatus

/-- 输出限期改正的触发和对特定人员依法处分的触发。 -/
@[legal_model] def response : LegalModel (Incident → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 57, "1"⟩,
        "学校有下列情形之一的，由县级人民政府教育行政部门责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分："⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_008", "2018-12-29", 57, "1.1"⟩,
        "（一）拒绝接收具有接受普通教育能力的残疾适龄儿童、少年随班就读的；"⟩, .relatedProvision, "随班就读拒收。"⟩,
       ⟨⟨⟨.registered "cn_04_008", "2018-12-29", 57, "1.2"⟩,
        "（二）分设重点班和非重点班的；"⟩, .relatedProvision, "分设重点班、非重点班。"⟩,
       ⟨⟨⟨.registered "cn_04_008", "2018-12-29", 57, "1.3"⟩,
        "（三）违反本法规定开除学生的；"⟩, .relatedProvision, "违反本法开除。"⟩,
       ⟨⟨⟨.registered "cn_04_008", "2018-12-29", 57, "1.4"⟩,
        "（四）选用未经审定的教科书的。"⟩, .relatedProvision, "选用未经审定的教科书。"⟩,
       ⟨inclusion.reading.source, .relatedProvision, "接收义务范围。"⟩,
       ⟨discipline.reading.source, .relatedProvision, "违纪处置中的开除禁令。"⟩]
     conclusion := "任一行为触发县级政府教育行政部门责令限期改正。情节严重时依法处分直接负责的主管人员和其他直接责任人员。"
     scopeNote := "每次核对一组相关行为和一名人员。未核处分种类、履行期限及其他条文后果。"
     externalFacts := ["学校各项行为、情节是否严重，以及当事人是否为直接负责的主管人员或其他直接责任人员。"] },
   fun i =>
     let unlawful := (discipline.expected i.breach i.educated i.expelledForBreach).2.or
       i.otherUnlawfulExpulsion
     let action := ((inclusion.expected i.pupil).2.1.or i.tracking).or
       (unlawful.or i.unapprovedText)
     (action, (action.and i.serious).and i.directlyResponsible)⟩

theorem sanction_iff (i : Incident) :
    (response.expected i).2 = .established ↔
      ((response.expected i).1 = .established ∧ i.serious = .established) ∧
         i.directlyResponsible = .established := by
  simp only [response, FactStatus.and_eq_established_iff]

theorem refusal_correction (i : Incident)
    (h : (inclusion.expected i.pupil).2.1 = .established) :
    (response.expected i).1 = .established := by
  change (((inclusion.expected i.pupil).2.1.or i.tracking).or _) = .established
  rw [h]
  rfl

theorem expulsion_correction (i : Incident) (hb : i.breach = .established)
    (he : i.expelledForBreach = .established) :
    (response.expected i).1 = .established := by
  change (((inclusion.expected i.pupil).2.1.or i.tracking).or
    (((i.breach.and i.expelledForBreach).or i.otherUnlawfulExpulsion).or i.unapprovedText)) =
      .established
  rw [hb, he]
  cases (inclusion.expected i.pupil).2.1.or i.tracking <;> rfl

theorem correction_without_sanction (i : Incident) (h : i.tracking = .established)
    (m : i.serious = .negated) :
    response.expected i = (.established, .negated) := by
  simp only [response, h, m]
  cases (inclusion.expected i.pupil).2.1 <;> rfl

theorem textbook_missing_responsibility (i : Incident)
    (h : i.unapprovedText = .established) (s : i.serious = .established)
    (u : i.directlyResponsible = .undetermined) :
    response.expected i = (.established, .undetermined) := by
  simp only [response, h, s, u]
  cases ((discipline.expected i.breach i.educated i.expelledForBreach).2.or
      i.otherUnlawfulExpulsion) <;>
    cases ((inclusion.expected i.pupil).2.1.or i.tracking) <;> rfl

/-! ## NormVerify 逐条原文—规则机器对照投影（第12、19、27、57条） -/

/-- 第12条第1款第1句：适龄儿童、少年免试入学权利。 -/
@[legal_model, legal_non_action] inductive Art12p1Right where
  | examFreeEnrollment
  deriving DecidableEq, Repr

@[legal_model] def art12p1RightScope : LegalModel (List Art12p1Right) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 12) "1"
    "适龄儿童、少年免试入学。").literalModel
    "适龄儿童、少年享有免试入学权利。"
    "对应第12条第1款第1句。"
    [.examFreeEnrollment]

@[legal_model] def art12p1RightMapping : LegalModel.EnumerationMapping art12p1RightScope :=
  art12p1RightScope.mapSingle "适龄儿童、少年免试入学"

@[norm_projection] def art12p1RightProjection : LegalModel.EnumerationProjection art12p1RightScope :=
  art12p1RightMapping.statement .right "适龄儿童、少年"
    (decode := art12p1RightMapping.decodeWrapped "适龄儿童、少年")

/-- 第12条第1款第2句：地方各级人民政府保障户籍地就近入学义务。 -/
@[legal_model, legal_non_action] inductive Art12p1Duty where
  | guaranteeNearbyEnrollment
  deriving DecidableEq, Repr

@[legal_model] def art12p1DutyScope : LegalModel (List Art12p1Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 12) "1"
    "地方各级人民政府应当保障适龄儿童、少年在户籍所在地学校就近入学。").literalModel
    "地方各级人民政府应当保障适龄儿童、少年在户籍所在地学校就近入学。"
    "对应第12条第1款第2句。"
    [.guaranteeNearbyEnrollment]

@[legal_model] def art12p1DutyMapping : LegalModel.EnumerationMapping art12p1DutyScope :=
  art12p1DutyScope.mapSingle "地方各级人民政府应当保障适龄儿童、少年在户籍所在地学校就近入学"

@[norm_projection] def art12p1DutyProjection : LegalModel.EnumerationProjection art12p1DutyScope :=
  art12p1DutyMapping.statement .duty "地方各级人民政府"
    (decode := art12p1DutyMapping.decodeWrapped "地方各级人民政府应当")

/-- 第12条第2款第1句：当地人民政府提供平等接受义务教育条件义务。 -/
@[legal_model, legal_non_action] inductive Art12p2Equal where
  | provideEqualEducationConditions
  deriving DecidableEq, Repr

@[legal_model] def art12p2EqualScope : LegalModel (List Art12p2Equal) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 12) "2"
    "父母或者其他法定监护人在非户籍所在地工作或者居住的适龄儿童、少年，在其父母或者其他法定监护人工作或者居住地接受义务教育的，当地人民政府应当为其提供平等接受义务教育的条件。").literalModel
    "当地人民政府应当为在非户籍地随监护人就学的适龄儿童、少年提供平等条件。"
    "对应第12条第2款第1句。"
    [.provideEqualEducationConditions]

@[legal_model] def art12p2EqualMapping : LegalModel.EnumerationMapping art12p2EqualScope :=
  art12p2EqualScope.mapSingle "父母或者其他法定监护人在非户籍所在地工作或者居住的适龄儿童、少年，在其父母或者其他法定监护人工作或者居住地接受义务教育的，当地人民政府应当为其提供平等接受义务教育的条件"

@[norm_projection] def art12p2EqualProjection : LegalModel.EnumerationProjection art12p2EqualScope :=
  art12p2EqualMapping.statement .duty "当地人民政府"
    (decode := art12p2EqualMapping.decodeExact
      "为在其父母或者其他法定监护人工作或者居住地接受义务教育的适龄儿童、少年提供平等接受义务教育的条件"
      "父母或者其他法定监护人在非户籍所在地工作或者居住的适龄儿童、少年，在其父母或者其他法定监护人工作或者居住地接受义务教育的，当地人民政府应当为其提供平等接受义务教育的条件")
    (prerequisites :=
      ["父母或者其他法定监护人在非户籍所在地工作或者居住",
       "适龄儿童、少年在其父母或者其他法定监护人工作或者居住地接受义务教育"])

/-- 第12条第2款第2句：省、自治区、直辖市规定具体办法。 -/
@[legal_model, legal_non_action] inductive Art12p2Rules where
  | formulateProvincialRules
  deriving DecidableEq, Repr

@[legal_model] def art12p2RulesScope : LegalModel (List Art12p2Rules) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 12) "2"
    "具体办法由省、自治区、直辖市规定。").literalModel
    "具体办法由省、自治区、直辖市规定。"
    "对应第12条第2款第2句。"
    [.formulateProvincialRules]

@[legal_model] def art12p2RulesMapping : LegalModel.EnumerationMapping art12p2RulesScope :=
  art12p2RulesScope.mapSingle "具体办法由省、自治区、直辖市规定"

@[norm_projection] def art12p2RulesProjection : LegalModel.EnumerationProjection art12p2RulesScope :=
  art12p2RulesMapping.statement .procedure "省、自治区、直辖市"
    (decode := art12p2RulesMapping.decodeExact
      "规定具体办法"
      "具体办法由省、自治区、直辖市规定")

/-- 第12条第3款：县级人民政府教育行政部门保障军人子女接受义务教育。 -/
@[legal_model, legal_non_action] inductive Art12p3Military where
  | guaranteeMilitaryChildrenEducation
  deriving DecidableEq, Repr

@[legal_model] def art12p3Scope : LegalModel (List Art12p3Military) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 12) "3"
    "县级人民政府教育行政部门对本行政区域内的军人子女接受义务教育予以保障。").literalModel
    "县级人民政府教育行政部门对本行政区域内军人子女接受义务教育予以保障。"
    "对应第12条第3款。"
    [.guaranteeMilitaryChildrenEducation]

@[legal_model] def art12p3Mapping : LegalModel.EnumerationMapping art12p3Scope :=
  art12p3Scope.mapSingle "县级人民政府教育行政部门对本行政区域内的军人子女接受义务教育予以保障"

@[norm_projection] def art12p3Projection : LegalModel.EnumerationProjection art12p3Scope :=
  art12p3Mapping.statement .duty "县级人民政府教育行政部门"
    (decode := art12p3Mapping.decodeWrapped "县级人民政府教育行政部门")

/-- 第19条第1款第1句：县级以上地方人民政府设置特殊教育学校（班）义务。 -/
@[legal_model, legal_non_action] inductive Art19p1Setup where
  | establishSpecialEducationSchools
  deriving DecidableEq, Repr

@[legal_model] def art19p1SetupScope : LegalModel (List Art19p1Setup) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 19) "1"
    "县级以上地方人民政府根据需要设置相应的实施特殊教育的学校（班），对视力残疾、听力语言残疾和智力残疾的适龄儿童、少年实施义务教育。").literalModel
    "县级以上地方人民政府根据需要设置特殊教育学校（班）实施义务教育。"
    "对应第19条第1款第1句。"
    [.establishSpecialEducationSchools]

@[legal_model] def art19p1SetupMapping : LegalModel.EnumerationMapping art19p1SetupScope :=
  art19p1SetupScope.mapSingle "县级以上地方人民政府根据需要设置相应的实施特殊教育的学校（班），对视力残疾、听力语言残疾和智力残疾的适龄儿童、少年实施义务教育"

@[norm_projection] def art19p1SetupProjection : LegalModel.EnumerationProjection art19p1SetupScope :=
  art19p1SetupMapping.statement .duty "县级以上地方人民政府"
    (decode := art19p1SetupMapping.decodeWrapped "县级以上地方人民政府")
    (prerequisites := ["根据需要"])

/-- 第19条第1款第2句：特殊教育学校（班）场所和设施配置义务。 -/
@[legal_model, legal_non_action] inductive Art19p1Facility where
  | equipAdaptedPremisesAndFacilities
  deriving DecidableEq, Repr

@[legal_model] def art19p1FacilityScope : LegalModel (List Art19p1Facility) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 19) "1"
    "特殊教育学校（班）应当具备适应残疾儿童、少年学习、康复、生活特点的场所和设施。").literalModel
    "特殊教育学校（班）应当具备适应残疾儿童、少年学习康复生活特点的场所设施。"
    "对应第19条第1款第2句。"
    [.equipAdaptedPremisesAndFacilities]

@[legal_model] def art19p1FacilityMapping : LegalModel.EnumerationMapping art19p1FacilityScope :=
  art19p1FacilityScope.mapSingle "特殊教育学校（班）应当具备适应残疾儿童、少年学习、康复、生活特点的场所和设施"

@[norm_projection] def art19p1FacilityProjection : LegalModel.EnumerationProjection art19p1FacilityScope :=
  art19p1FacilityMapping.statement .duty "特殊教育学校（班）"
    (decode := art19p1FacilityMapping.decodeWrapped "特殊教育学校（班）")

/-- 第19条第2款：普通学校接收随班就读并提供学习康复帮助义务。 -/
@[legal_model, legal_non_action] inductive Art19p2Duty where
  | admitAndAssistDisabledStudents
  deriving DecidableEq, Repr

@[legal_model] def art19p2Scope : LegalModel (List Art19p2Duty) :=
  ⟨inclusion.reading, [.admitAndAssistDisabledStudents]⟩

@[legal_model] def art19p2Mapping : LegalModel.EnumerationMapping art19p2Scope :=
  art19p2Scope.mapSingle "普通学校应当接收具有接受普通教育能力的残疾适龄儿童、少年随班就读，并为其学习、康复提供帮助"

@[norm_projection] def art19p2Projection : LegalModel.EnumerationProjection art19p2Scope :=
  art19p2Mapping.statement .duty "普通学校"
    (decode := art19p2Mapping.decodeWrapped "普通学校")
    (prerequisites := ["残疾适龄儿童、少年具有接受普通教育能力"])

/-- 第27条前段：学校对违反管理制度学生予以批评教育（上游抽取省略末句不得开除）。 -/
@[legal_model, legal_non_action] inductive Art27Criticism where
  | educateBreachingStudent
  deriving DecidableEq, Repr

@[legal_model] def art27CriticismScope : LegalModel (List Art27Criticism) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 27) "1"
    "对违反学校管理制度的学生，学校应当予以批评教育").literalModel
    "对违反学校管理制度的学生，学校应当予以批评教育。"
    "对应第27条前段；受上游抽取省略末句限制保留部分覆盖边界。"
    [.educateBreachingStudent]

@[legal_model] def art27CriticismMapping : LegalModel.EnumerationMapping art27CriticismScope :=
  art27CriticismScope.mapSingle "对违反学校管理制度的学生，学校应当予以批评教育"

@[norm_projection] def art27CriticismProjection : LegalModel.EnumerationProjection art27CriticismScope :=
  art27CriticismMapping.statement .duty "学校"
    (decode := art27CriticismMapping.decodeExact
      "对违反学校管理制度的学生予以批评教育"
      "对违反学校管理制度的学生，学校应当予以批评教育")
    (prerequisites := ["学生违反学校管理制度"])

/-- 第27条末段词项映射：补全上游抽取省略“不得开除”之完整原文映射。 -/
@[legal_model, legal_non_action] inductive Art27ExpelBan where
  | forbidExpulsion
  deriving DecidableEq, Repr

@[legal_model] def art27ExpelScope : LegalModel (List Art27ExpelBan) :=
  ⟨discipline.reading, [.forbidExpulsion]⟩

@[legal_model] def art27ExpelMapping : LegalModel.EnumerationMapping art27ExpelScope :=
  art27ExpelScope.mapSingle "不得开除"

/-- 第57条：学校四类违法情形之责令限期改正及处分责任（含上游抽取省略子项引文之边界）。 -/
@[legal_model, legal_non_action] inductive Art57Penalty where
  | orderCorrectionAndSanction
  deriving DecidableEq, Repr

@[legal_model] def art57Scope : LegalModel (List Art57Penalty) :=
  ⟨response.reading, [.orderCorrectionAndSanction]⟩

@[legal_model] def art57Mapping : LegalModel.EnumerationMapping art57Scope :=
  art57Scope.mapSingle "学校有下列情形之一的，由县级人民政府教育行政部门责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分"

@[norm_projection] def art57Projection : LegalModel.EnumerationProjection art57Scope :=
  art57Mapping.statement .penalty "学校"
    (decode := art57Mapping.decodeWrapped "学校有下列情形之一的，")
    (prerequisites :=
      ["拒绝接收具有接受普通教育能力的残疾适龄儿童、少年随班就读的",
       "分设重点班和非重点班的",
       "违反本法规定开除学生的",
       "选用未经审定的教科书的"])

/-- 第57条四项违法情形词项映射（补全上游抽取省略子项原文之完整映射）。 -/
@[legal_model, legal_non_action] inductive Art57Item where
  | refuseInclusion
  | divideKeyClasses
  | unlawfulExpulsion
  | unapprovedTextbook
  deriving DecidableEq, Repr

@[legal_model] def art57ItemsScope : LegalModel (List Art57Item) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_008", "2018-12-29"⟩ (.ordinary 57) "1"
    "学校有下列情形之一的，由县级人民政府教育行政部门责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分：\n（一）拒绝接收具有接受普通教育能力的残疾适龄儿童、少年随班就读的；\n（二）分设重点班和非重点班的；\n（三）违反本法规定开除学生的；\n（四）选用未经审定的教科书的。").literalModel
    "明列第57条四项学校违法情形。"
    "与统领句投影共同覆盖第57条全部实质原文；受上游抽取省略子项限制保留部分覆盖边界。"
    [.refuseInclusion, .divideKeyClasses, .unlawfulExpulsion, .unapprovedTextbook]

@[legal_model] def art57ItemsMapping : LegalModel.EnumerationMapping art57ItemsScope :=
  art57ItemsScope.mapAtoms
    [("拒绝接收具有接受普通教育能力的残疾适龄儿童、少年随班就读的", .refuseInclusion),
     ("分设重点班和非重点班的", .divideKeyClasses),
     ("违反本法规定开除学生的", .unlawfulExpulsion),
     ("选用未经审定的教科书的", .unapprovedTextbook)]

end CnLaw.Semantics.CompulsoryEducation.SchoolAccess
