import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国高等教育法》高校办学与校内分工
2018-12-29 第二次修正并施行。核对文本
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201901/t20190117_780649.html

第17条区分基本年限与调整。第39、41、42条区分党委、校长和学术委员会的任务。
第47、48、51条分别查教师职务条件、聘任手续和考核依据。
以本法适用的高校为对象，未核实或证据冲突的单项事实记为未定。
-/

namespace CnLaw.Semantics.HigherEducation.Governance
open CnLaw CnLaw.Organization

/-- 专科、本科、硕士研究生、博士研究生。 -/
@[legal_model, legal_non_action] inductive Program where
  | junior | bachelor | master | doctoral
  deriving DecidableEq, Repr

/-- 每项带基本年限下限、上限，单位为年。 -/
@[legal_model] def bands : LegalModel (List (Program × Nat × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 17, "1"⟩,
        "专科教育的基本修业年限为二至三年，本科教育的基本修业年限为四至五年，硕士研究生教育的基本修业年限为二至三年，博士研究生教育的基本修业年限为三至四年。"⟩
     methods := [.literal]
     conclusion := "按教育层次配对上下限，至包括两端。"
     scopeNote := "只列基本区间，不直接限制学生实际在校时间。" },
   [(.junior, 2, 3), (.bachelor, 4, 5), (.master, 2, 3), (.doctoral, 3, 4)]⟩

@[legal_model] def bandTerms : LegalModel.EnumerationMapping bands :=
  { entries := [("专科教育的基本修业年限为二至三年", [(.junior, 2, 3)]),
                ("本科教育的基本修业年限为四至五年", [(.bachelor, 4, 5)]),
                ("硕士研究生教育的基本修业年限为二至三年", [(.master, 2, 3)]),
                ("博士研究生教育的基本修业年限为三至四年", [(.doctoral, 3, 4)])] }

/-- 分子、分母给出精确年数。缺值或分母为零无法比较。 -/
@[legal_model] def inBand : LegalModel (Option Program → Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := bands.reading.source
     methods := [.literal]
     conclusion := "同乘正分母后核对所属层次的两个端点，保留非整数年。"
     scopeNote := "只查是否在基本区间内，不判断调整是否合法。"
     externalFacts := ["教育层次及以年计的待查时长。"] },
   fun p duration => match p, duration with
   | some level, some (n, d+1) =>
     FactStatus.ofBool (bands.expected.any fun (l, lo, hi) =>
       decide (level = l ∧ lo * (d+1) ≤ n ∧ n ≤ hi * (d+1)))
   | _, _ => .undetermined⟩

example : inBand.expected (some .doctoral) (some (7,2)) = .established ∧
    inBand.expected (some .master) (some (7,2)) = .negated := by decide

theorem missing_duration (p : Option Program) (n : Nat) (t : Option (Nat × Nat)) :
    inBand.expected p none = .undetermined ∧
    inBand.expected p (some (n, 0)) = .undetermined ∧
    inBand.expected none t = .undetermined := by cases p <;> exact ⟨rfl, rfl, rfl⟩

/-- 独立列出四档预期，涵盖任意精度的两端内外。 -/
theorem exact_ranges (n d : Nat) :
    let k := d+1
    let fits := fun p => inBand.expected (some p) (some (n,k)) = .established
    (fits .junior ↔ 2*k ≤ n ∧ n ≤ 3*k) ∧
    (fits .bachelor ↔ 4*k ≤ n ∧ n ≤ 5*k) ∧
    (fits .master ↔ 2*k ≤ n ∧ n ≤ 3*k) ∧
    (fits .doctoral ↔ 3*k ≤ n ∧ n ≤ 4*k) := by
  simp [inBand, bands, FactStatus.ofBool, List.any_cons]
  <;> grind

theorem endpoints (p : Program) :
    let lo := match p with
      | .junior | .master => 2
      | .bachelor => 4
      | .doctoral => 3
    let test := fun n => inBand.expected (some p) (some (n,1))
    test (lo-1) = .negated ∧ test lo = .established ∧
    test (lo+1) = .established ∧ test (lo+2) = .negated := by
  cases p <;> decide

/-- 分别输出适当延长义务的触发、本校调整的明文依据。 -/
@[legal_model] def variation : LegalModel (FactStatus → FactStatus → FactStatus →
    FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 17, "1"⟩,
        "非全日制高等学历教育的修业年限应当适当延长。高等学校根据实际需要，可以对本学校的修业年限作出调整。"⟩
     methods := [.literal]
     conclusion := "非全日制且属高等学历教育触发延长要求。本校有实际需要可调整，两者分别核对。"
     scopeNote := "不量化适当程度，不从本条推断其他规范是否要求批准。"
     externalFacts := ["非全日制、高等学历教育、调整对象属本校、实际需要。"] },
   fun partTime diploma own need => (partTime.and diploma, own.and need)⟩

theorem adjustment_independent (p e o n : FactStatus) :
    ((variation.expected p e o n).1 = .established ↔ p = .established ∧ e = .established) ∧
    ((variation.expected p e o n).2 = .established ↔ o = .established ∧ n = .established) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_established_iff _ _⟩

/-- 同一高校两类举办依据分开取证。只在归类唯一明确时检查相应体制。 -/
@[legal_model] def governance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 39, "1"⟩,
        "国家举办的高等学校实行中国共产党高等学校基层委员会领导下的校长负责制。"⟩
     supporting := [⟨⟨⟨.registered "cn_04_035", "2018-12-29", 39, "2"⟩,
        "社会力量举办的高等学校的内部管理体制按照国家有关社会力量办学的规定确定。"⟩, .relatedProvision, "社会力量举办时转致国家有关规定。"⟩]
     methods := [.literal]
     conclusion := "国家举办须同时落实党委领导和校长负责，社会力量举办另查其适用规定。"
     scopeNote := "仅查内部体制，不由举办者推定校内具体任免有效。"
     externalFacts := ["国家举办、社会力量举办、党委领导、该领导下校长负责、符合社会力量办学规定。"] },
   fun state social leadership responsibility compliance =>
     match state, social with
     | .established, .negated => leadership.and responsibility
     | .negated, .established => compliance
     | _, _ => .undetermined⟩

theorem distinct_regimes (l r c : FactStatus) :
    (governance.expected .established .negated l r c = .established ↔
      l = .established ∧ r = .established) ∧
    governance.expected .negated .established l r c = c :=
  ⟨FactStatus.and_eq_established_iff _ _, rfl⟩

theorem ambiguous_sponsor (s l r c : FactStatus) :
    governance.expected s s l r c = .undetermined ∧
    governance.expected s .undetermined l r c = .undetermined ∧
    governance.expected .undetermined s l r c = .undetermined := by
  cases s <;> exact ⟨rfl,rfl,rfl⟩

/-- 国家举办高校设置内部机构并任命负责人。分别检查设置、任职两组分工。 -/
@[legal_model] def internalOffice :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 41, "1.3"⟩,
        "（三）拟订内部组织机构的设置方案，推荐副校长人选，任免内部组织机构的负责人；"⟩
     supporting := [⟨⟨⟨.registered "cn_04_035", "2018-12-29", 41, "1"⟩,
        "高等学校的校长全面负责本学校的教学、科学研究和其他行政管理工作，行使下列职权："⟩, .relatedProvision, "校长职权的主体。"⟩,
       ⟨governance.reading.source, .relatedProvision, "国家举办高校。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 39, "1"⟩,
        "讨论决定学校内部组织机构的设置和内部组织机构负责人的人选"⟩, .relatedProvision, "党委讨论决定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "校长拟订设置方案、任命负责人，分别与党委对设置、人选的讨论决定配对。"
     scopeNote := "只查国家举办高校同一机构和同一人选，未推导表决程序或任命效力。"
     externalFacts := ["已核定为国家举办高校、校长拟案、党委决定设置、党委决定人选、校长任命。"] },
   fun state plan setting candidate appoint => match state with
   | .established => (plan.and setting, candidate.and appoint)
   | _ => (.undetermined, .undetermined)⟩

theorem divided_powers (p s c a : FactStatus) :
    ((internalOffice.expected .established p s c a).1 = .established ↔ p = .established ∧ s = .established) ∧
    ((internalOffice.expected .established p s c a).2 = .established ↔ c = .established ∧ a = .established) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_established_iff _ _⟩

theorem outside_state_regime (p s c a : FactStatus) :
    internalOffice.expected .negated p s c a = (.undetermined, .undetermined) ∧
    internalOffice.expected .undetermined p s c a = (.undetermined, .undetermined) := ⟨rfl,rfl⟩

/-- 第42条按事项分组。末组三类专指前四项以外的其他事项。 -/
@[legal_model, legal_non_action] inductive Matter where
  | discipline | major | teachingPlan | researchPlan
  | teachingResult | researchResult
  | dispute
  | misconduct
  | development | evaluation | standards
  deriving DecidableEq, Repr

@[legal_model] def plans : LegalModel (List Matter) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 42, "1.1"⟩,
        "（一）审议学科建设、专业设置，教学、科学研究计划方案；"⟩
     methods := [.literal]
     conclusion := "学科建设、专业设置及两类计划方案须审议。"
     scopeNote := "只列第1项事项，具体履职另核。" },
   [.discipline, .major, .teachingPlan, .researchPlan]⟩

@[legal_model] def plansTerms : LegalModel.EnumerationMapping plans :=
  { entries := [("学科建设", [.discipline]), ("专业设置", [.major]), ("教学", [.teachingPlan]), ("科学研究计划方案", [.researchPlan])] }

@[legal_model] def results : LegalModel (List Matter) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 42, "1.2"⟩,
        "（二）评定教学、科学研究成果；"⟩
     methods := [.literal]
     conclusion := "教学与科研成果均属评定对象。"
     scopeNote := "只列第2项事项，具体履职另核。" },
   [.teachingResult, .researchResult]⟩

@[legal_model] def resultsTerms : LegalModel.EnumerationMapping results :=
  { entries := [("教学", [.teachingResult]), ("科学研究成果", [.researchResult])] }

@[legal_model] def disputes : LegalModel (List Matter) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 42, "1.3"⟩,
        "（三）调查、处理学术纠纷；"⟩
     methods := [.literal]
     conclusion := "纠纷对应调查与处理。"
     scopeNote := "只列第3项事项，具体履职另核。" },
   [.dispute]⟩

@[legal_model] def disputesTerms : LegalModel.EnumerationMapping disputes :=
  { entries := [("学术纠纷", [.dispute])] }

@[legal_model] def misconduct : LegalModel (List Matter) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 42, "1.4"⟩,
        "（四）调查、认定学术不端行为；"⟩
     methods := [.literal]
     conclusion := "不端行为对应调查与认定。"
     scopeNote := "只列第4项事项，具体履职另核。" },
   [.misconduct]⟩

@[legal_model] def misconductTerms : LegalModel.EnumerationMapping misconduct :=
  { entries := [("学术不端行为", [.misconduct])] }

@[legal_model] def otherMatters : LegalModel (List Matter) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 42, "1.5"⟩,
        "（五）按照章程审议、决定有关学术发展、学术评价、学术规范的其他事项。"⟩
     methods := [.literal]
     conclusion := "三类其他事项还要核对章程。"
     scopeNote := "只列第5项事项，具体履职另核。" },
   [.development, .evaluation, .standards]⟩

@[legal_model] def otherMattersTerms : LegalModel.EnumerationMapping otherMatters :=
  { entries := [("学术发展", [.development]), ("学术评价", [.evaluation]), ("学术规范", [.standards])] }

/-- 同一事项的履职证据。章程依据只用于第五项，审议与决定分别核对。 -/
@[legal_model] structure AcademicRecord where
  deliberated : FactStatus
  assessed : FactStatus
  investigated : FactStatus
  handled : FactStatus
  identified : FactStatus
  charterBasis : FactStatus
  decided : FactStatus

@[legal_model] def committee : LegalModel (Option Matter → AcademicRecord → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 42, "1"⟩,
        "高等学校设立学术委员会，履行下列职责："⟩
     supporting := [⟨plans.reading.source, .relatedProvision, "学科建设、专业设置及两类计划方案须审议。"⟩,
       ⟨results.reading.source, .relatedProvision, "教学与科研成果均属评定对象。"⟩,
       ⟨disputes.reading.source, .relatedProvision, "纠纷对应调查与处理。"⟩,
       ⟨misconduct.reading.source, .relatedProvision, "不端行为对应调查与认定。"⟩,
       ⟨otherMatters.reading.source, .relatedProvision, "三类其他事项还要核对章程。"⟩]
     methods := [.literal]
     conclusion := "按事项核对学术委员会有依据且完成所列职责的证据。调查还须区分后续处理和认定。"
     scopeNote := "第五项查依章程审议并决定的完整场景，不推定任一事项必有最终决定权。"
     externalFacts := ["事项归类、委员会实际行为、第五项章程依据。"] },
   fun matter f => match matter with
   | none => .undetermined
   | some m =>
     if m ∈ plans.expected then f.deliberated
     else if m ∈ results.expected then f.assessed
     else if m ∈ disputes.expected then f.investigated.and f.handled
     else if m ∈ misconduct.expected then f.investigated.and f.identified
     else if m ∈ otherMatters.expected then FactStatus.all [f.charterBasis, f.deliberated, f.decided]
     else .undetermined⟩

theorem committee_routes (f : AcademicRecord) (m : Matter) :
    committee.expected (some m) f = match m with
      | .discipline | .major | .teachingPlan | .researchPlan => f.deliberated
      | .teachingResult | .researchResult => f.assessed
      | .dispute => f.investigated.and f.handled
      | .misconduct => f.investigated.and f.identified
      | .development | .evaluation | .standards =>
        f.charterBasis.and (f.deliberated.and f.decided) := by
  cases m <;> simp [committee, plans, results, disputes, misconduct, otherMatters,
    FactStatus.all, FactStatus.and_established]

theorem unresolved_matter (f : AcademicRecord) :
    committee.expected none f = .undetermined ∧
    committee.expected (some .standards)
      { f with charterBasis := .undetermined, deliberated := .established, decided := .established } =
      .undetermined := by exact ⟨rfl,rfl⟩

theorem handling_is_not_identification (f : AcademicRecord) :
    let g := { f with investigated := .established, handled := .established, identified := .negated }
    committee.expected (some .dispute) g = .established ∧
    committee.expected (some .misconduct) g = .negated := by exact ⟨rfl,rfl⟩

/-- 助教、讲师、副教授、教授。 -/
@[legal_model, legal_non_action] inductive Rank where
  | assistant | lecturer | associate | professor
  deriving DecidableEq, Repr

@[legal_model] def ranks : LegalModel (List Rank) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 47, "1"⟩,
        "教师职务设助教、讲师、副教授、教授。"⟩
     methods := [.literal]
     conclusion := "四种职务都要核对基本条件。"
     scopeNote := "不推定学校实际设置全部职务。" },
   [.assistant, .lecturer, .associate, .professor]⟩

@[legal_model] def rankTerms : LegalModel.EnumerationMapping ranks :=
  { entries := [("助教", [.assistant]), ("讲师", [.lecturer]), ("副教授", [.associate]), ("教授", [.professor])] }

/-- 对应第2款各项，第三、四项各拆为两个可分别查明的要件。 -/
@[legal_model] structure Basic where
  qualified : FactStatus
  systematicTheory : FactStatus
  teachingAbility : FactStatus
  researchAbility : FactStatus
  courses : FactStatus
  prescribedHours : FactStatus

@[legal_model] def basicConditions : LegalModel (Basic → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 47, "2"⟩,
        "高等学校的教师取得前款规定的职务应当具备下列基本条件："⟩
     supporting := [⟨ranks.reading.source, .relatedProvision, "四种职务。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 47, "2.1"⟩,
        "（一）取得高等学校教师资格；"⟩, .relatedProvision, "资格。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 47, "2.2"⟩,
        "（二）系统地掌握本学科的基础理论；"⟩, .relatedProvision, "本学科基础理论。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 47, "2.3"⟩,
        "（三）具备相应职务的教育教学能力和科学研究能力；"⟩, .relatedProvision, "两项能力。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 47, "2.4"⟩,
        "（四）承担相应职务的课程和规定课时的教学任务。"⟩, .relatedProvision, "课程和课时。"⟩]
     methods := [.literal]
     conclusion := "各项须同时具备，教学能力不能替代科研能力。"
     scopeNote := "对相应职务检查基本条件，不代替任职评定。"
     externalFacts := ["高校教师资格、系统掌握理论、两种能力、承担相应课程和规定课时。"] },
   fun b => FactStatus.all [b.qualified, b.systematicTheory, b.teachingAbility,
     b.researchAbility, b.courses, b.prescribedHours]⟩

theorem cumulative_basics (b : Basic) :
    basicConditions.expected b = .established ↔
      b.qualified = .established ∧ b.systematicTheory = .established ∧
      b.teachingAbility = .established ∧ b.researchAbility = .established ∧
      b.courses = .established ∧ b.prescribedHours = .established := by
  simp [basicConditions, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 在系统掌握理论之上另查坚实程度。成果的突出程度和作品水平由外部评定。 -/
@[legal_model] structure Senior where
  solidTheory : FactStatus
  teachingExperience : FactStatus
  researchExperience : FactStatus
  teachingDistinction : FactStatus
  paper : FactStatus
  book : FactStatus
  outstandingResults : FactStatus

@[legal_model] def rankConditions : LegalModel (Option Rank → Basic → Senior → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 47, "3"⟩,
        "教授、副教授除应当具备以上基本任职条件外，还应当对本学科具有系统而坚实的基础理论和比较丰富的教学、科学研究经验，教学成绩显著，论文或者著作达到较高水平或者有突出的教学、科学研究成果。"⟩
     supporting := [⟨basicConditions.reading.source, .relatedProvision, "基本条件仍须满足。"⟩]
     methods := [.literal]
     conclusion := "教授、副教授累加理论、经验与教学成绩要求。末段的或者限于作品或成果路径。"
     scopeNote := "仅核第2、3款，具体任职条件及评定结果另查。"
     externalFacts := ["职务、理论坚实程度、两类经验是否比较丰富、教学成绩是否显著、论文或著作是否达到较高水平、教学科研成果是否突出。"] },
   fun rank b s => match rank with
   | none => .undetermined
   | some .assistant | some .lecturer => basicConditions.expected b
   | some .associate | some .professor =>
     FactStatus.all [basicConditions.expected b, s.solidTheory, s.teachingExperience,
       s.researchExperience, s.teachingDistinction, (s.paper.or s.book).or s.outstandingResults]⟩

theorem senior_conditions (r : Rank) (b : Basic) (s : Senior) :
    rankConditions.expected (some r) b s = .established ↔
    basicConditions.expected b = .established ∧
      (r = .assistant ∨ r = .lecturer ∨
        (s.solidTheory = .established ∧ s.teachingExperience = .established ∧
         s.researchExperience = .established ∧ s.teachingDistinction = .established ∧
         (s.paper = .established ∨ s.book = .established ∨ s.outstandingResults = .established))) := by
  have alt (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  cases r <;> simp [rankConditions, FactStatus.all, FactStatus.and_eq_established_iff, alt, or_assoc]

theorem missing_rank (b : Basic) (s : Senior) :
    rankConditions.expected none b s = .undetermined := rfl

/-- 查同一聘任。先核评定、职责条件任期，再独立核双方原则与签约主体。 -/
@[legal_model] structure Appointment where
  reviewedEligible : FactStatus
  duties : FactStatus
  conditions : FactStatus
  term : FactStatus
  equal : FactStatus
  voluntary : FactStatus
  presidentSigned : FactStatus
  teacherSigned : FactStatus

@[legal_model] def appointment : LegalModel (Appointment → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 48, "1"⟩,
        "高等学校实行教师聘任制。教师经评定具备任职条件的，由高等学校按照教师职务的职责、条件和任期聘任。"⟩
     supporting := [⟨⟨⟨.registered "cn_04_035", "2018-12-29", 48, "2"⟩,
        "高等学校的教师的聘任，应当遵循双方平等自愿的原则，由高等学校校长与受聘教师签订聘任合同。"⟩, .relatedProvision, "平等自愿与合同签订。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 41, "1.4"⟩,
        "（四）聘任与解聘教师以及内部其他工作人员，对学生进行学籍管理并实施奖励或者处分；"⟩, .relatedProvision, "校长的教师聘任职权。"⟩]
     methods := [.literal, .systematic]
     conclusion := "分别检查高校聘任的评定与岗位要求、双方平等自愿与签订合同。"
     scopeNote := "不以第47条列明条件替代实际评定，不裁断合同效力。"
     externalFacts := ["聘前经评定具备任职条件、符合职务职责及条件和任期、平等、自愿、校长与受聘教师各自签订同一合同。"] },
   fun a => (FactStatus.all [a.reviewedEligible, a.duties, a.conditions, a.term],
     FactStatus.all [a.equal, a.voluntary, a.presidentSigned, a.teacherSigned])⟩

theorem appointment_checks (a : Appointment) :
    appointment.expected a = (.established, .established) ↔
      (a.reviewedEligible = .established ∧ a.duties = .established ∧
       a.conditions = .established ∧ a.term = .established) ∧
      (a.equal = .established ∧ a.voluntary = .established ∧
       a.presidentSigned = .established ∧ a.teacherSigned = .established) := by
  simp [appointment, FactStatus.all, FactStatus.and_eq_established_iff]

theorem signatures_without_review (a : Appointment) :
    appointment.expected { a with
      reviewedEligible := .negated, equal := .established,
      voluntary := .established, presidentSigned := .established, teacherSigned := .established } =
      (.negated, .established) := rfl

/-- 针对高校教师聘任这一用途。考核覆盖四方面与结果实际用作依据分别查证。 -/
@[legal_model] def assessmentBasis :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 51, "2"⟩,
        "高等学校应当对教师、管理人员和教学辅助人员及其他专业技术人员的思想政治表现、职业道德、业务水平和工作实绩进行考核，考核结果作为聘任或者解聘、晋升、奖励或者处分的依据。"⟩
     methods := [.literal]
     conclusion := "先查考核的四方面是否齐全，再查四方面齐全且结果用作聘任依据。"
     scopeNote := "只取教师聘任场景，不给考核赋权重或由考核推出必聘。"
     externalFacts := ["是否考核思想政治表现、职业道德、业务水平、工作实绩，以及结果是否作为聘任依据。"] },
   fun political ethics proficiency work used =>
     let covered := FactStatus.all [political, ethics, proficiency, work]
     (covered, covered.and used)⟩

theorem assessment_and_use (p e b w u : FactStatus) :
    (assessmentBasis.expected p e b w u).2 = .established ↔
      (p = .established ∧ e = .established ∧ b = .established ∧ w = .established) ∧
      u = .established := by
  simp [assessmentBasis, FactStatus.all, FactStatus.and_eq_established_iff]

theorem use_unverified (u : FactStatus) :
    assessmentBasis.expected .established .established .established .established u =
      (.established, u) := by cases u <;> rfl

/- 按条核对主引与辅引顺序，防止改动条号或款项后计算仍然通过。 -/
example :
    [bands.reading, variation.reading, governance.reading, internalOffice.reading].flatMap
      (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun t => (t.provision.article, t.provision.paragraph))) =
    [(17,"1"), (17,"1"), (39,"1"), (39,"2"), (41,"1.3"), (41,"1"), (39,"1"), (39,"1")] := rfl

example :
    (committee.reading.source :: committee.reading.supporting.map (·.source)).map
      (fun t => (t.provision.article, t.provision.paragraph)) =
    [(42,"1"), (42,"1.1"), (42,"1.2"), (42,"1.3"), (42,"1.4"), (42,"1.5")] := rfl

example :
    [basicConditions.reading, rankConditions.reading, appointment.reading, assessmentBasis.reading].flatMap
      (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun t => (t.provision.article, t.provision.paragraph))) =
    [(47,"2"), (47,"1"), (47,"2.1"), (47,"2.2"), (47,"2.3"), (47,"2.4"),
     (47,"3"), (47,"2"), (48,"1"), (48,"2"), (41,"1.4"), (51,"2")] := rfl

/-! ## NormVerify 逐条原文—规则机器对照投影（第17、39、41、42、47、48、51条） -/

/-- 第17条第1句：专科、本科、硕士、博士基本修业年限界定。 -/
@[legal_model, legal_non_action] inductive Art17Bands where
  | defineBasicStudyDurations
  deriving DecidableEq, Repr

@[legal_model] def art17BandsScope : LegalModel (List Art17Bands) :=
  ⟨bands.reading, [.defineBasicStudyDurations]⟩

@[legal_model] def art17BandsMapping : LegalModel.EnumerationMapping art17BandsScope :=
  art17BandsScope.mapSingle "专科教育的基本修业年限为二至三年，本科教育的基本修业年限为四至五年，硕士研究生教育的基本修业年限为二至三年，博士研究生教育的基本修业年限为三至四年"

@[norm_projection] def art17BandsProjection : LegalModel.EnumerationProjection art17BandsScope :=
  art17BandsMapping.statement .composition "专科教育、本科教育、硕士研究生教育、博士研究生教育"
    (decode := art17BandsMapping.decodeExact
      "基本修业年限分别为二至三年、四至五年、二至三年、三至四年"
      "专科教育的基本修业年限为二至三年，本科教育的基本修业年限为四至五年，硕士研究生教育的基本修业年限为二至三年，博士研究生教育的基本修业年限为三至四年")
    (quantityConstraint := some "专科二至三年；本科四至五年；硕士二至三年；博士三至四年")

/-- 第17条第2句：非全日制高等学历教育修业年限适当延长义务。 -/
@[legal_model, legal_non_action] inductive Art17PartTime where
  | extendPartTimeDuration
  deriving DecidableEq, Repr

@[legal_model] def art17PartTimeScope : LegalModel (List Art17PartTime) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 17) "1"
    "非全日制高等学历教育的修业年限应当适当延长。").literalModel
    "非全日制高等学历教育的修业年限应当适当延长。"
    "对应第17条第2句。"
    [.extendPartTimeDuration]

@[legal_model] def art17PartTimeMapping : LegalModel.EnumerationMapping art17PartTimeScope :=
  art17PartTimeScope.mapSingle "非全日制高等学历教育的修业年限应当适当延长"

@[norm_projection] def art17PartTimeProjection : LegalModel.EnumerationProjection art17PartTimeScope :=
  art17PartTimeMapping.statement .duty "非全日制高等学历教育"
    (decode := art17PartTimeMapping.decodeWrapped "非全日制高等学历教育的")

/-- 第17条第3句：高等学校根据实际需要调整本学校修业年限许可。 -/
@[legal_model, legal_non_action] inductive Art17Adjust where
  | adjustOwnSchoolDuration
  deriving DecidableEq, Repr

@[legal_model] def art17AdjustScope : LegalModel (List Art17Adjust) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 17) "1"
    "高等学校根据实际需要，可以对本学校的修业年限作出调整。").literalModel
    "高等学校根据实际需要可以对本学校的修业年限作出调整。"
    "对应第17条第3句。"
    [.adjustOwnSchoolDuration]

@[legal_model] def art17AdjustMapping : LegalModel.EnumerationMapping art17AdjustScope :=
  art17AdjustScope.mapSingle "高等学校根据实际需要，可以对本学校的修业年限作出调整"

@[norm_projection] def art17AdjustProjection : LegalModel.EnumerationProjection art17AdjustScope :=
  art17AdjustMapping.statement .permission "高等学校"
    (decode := art17AdjustMapping.decodeWrapped "高等学校")
    (prerequisites := ["根据实际需要"])
    (territorialScope := some "本学校")

/-- 第39条第1款第1句：国家举办高等学校实行党委领导下的校长负责制。 -/
@[legal_model, legal_non_action] inductive Art39p1System where
  | stateUniversityGovernanceSystem
  deriving DecidableEq, Repr

@[legal_model] def art39p1SystemScope : LegalModel (List Art39p1System) :=
  ⟨governance.reading, [.stateUniversityGovernanceSystem]⟩

@[legal_model] def art39p1SystemMapping : LegalModel.EnumerationMapping art39p1SystemScope :=
  art39p1SystemScope.mapSingle "国家举办的高等学校实行中国共产党高等学校基层委员会领导下的校长负责制"

@[norm_projection] def art39p1SystemProjection : LegalModel.EnumerationProjection art39p1SystemScope :=
  art39p1SystemMapping.statement .other "国家举办的高等学校"
    (decode := art39p1SystemMapping.decodeWrapped "国家举办的高等学校")

/-- 第39条第1款第2句：中国共产党高等学校基层委员会领导职责。 -/
@[legal_model, legal_non_action] inductive Art39p1Party where
  | partyCommitteeLeadershipDuties
  deriving DecidableEq, Repr

@[legal_model] def art39p1PartyScope : LegalModel (List Art39p1Party) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 39) "1"
    "中国共产党高等学校基层委员会按照中国共产党章程和有关规定，统一领导学校工作，支持校长独立负责地行使职权，其领导职责主要是：执行中国共产党的路线、方针、政策，坚持社会主义办学方向，领导学校的思想政治工作和德育工作，讨论决定学校内部组织机构的设置和内部组织机构负责人的人选，讨论决定学校的改革、发展和基本管理制度等重大事项，保证以培养人才为中心的各项任务的完成。").literalModel
    "中国共产党高等学校基层委员会统一领导学校工作并履行法定重大事项领导职责。"
    "对应第39条第1款第2句。"
    [.partyCommitteeLeadershipDuties]

@[legal_model] def art39p1PartyMapping : LegalModel.EnumerationMapping art39p1PartyScope :=
  art39p1PartyScope.mapSingle "中国共产党高等学校基层委员会按照中国共产党章程和有关规定，统一领导学校工作，支持校长独立负责地行使职权，其领导职责主要是：执行中国共产党的路线、方针、政策，坚持社会主义办学方向，领导学校的思想政治工作和德育工作，讨论决定学校内部组织机构的设置和内部组织机构负责人的人选，讨论决定学校的改革、发展和基本管理制度等重大事项，保证以培养人才为中心的各项任务的完成"

@[norm_projection] def art39p1PartyProjection : LegalModel.EnumerationProjection art39p1PartyScope :=
  art39p1PartyMapping.statement .authority "中国共产党高等学校基层委员会"
    (decode := art39p1PartyMapping.decodeExact
      "统一领导学校工作，支持校长独立负责地行使职权，履行领导职责：执行中国共产党的路线、方针、政策，坚持社会主义办学方向，领导学校的思想政治工作和德育工作，讨论决定学校内部组织机构的设置和内部组织机构负责人的人选，讨论决定学校的改革、发展和基本管理制度等重大事项，保证以培养人才为中心的各项任务的完成"
      "中国共产党高等学校基层委员会按照中国共产党章程和有关规定，统一领导学校工作，支持校长独立负责地行使职权，其领导职责主要是：执行中国共产党的路线、方针、政策，坚持社会主义办学方向，领导学校的思想政治工作和德育工作，讨论决定学校内部组织机构的设置和内部组织机构负责人的人选，讨论决定学校的改革、发展和基本管理制度等重大事项，保证以培养人才为中心的各项任务的完成")
    (prerequisites := ["按照中国共产党章程和有关规定"])

/-- 第39条第2款：社会力量举办高等学校内部管理体制确定原则。 -/
@[legal_model, legal_non_action] inductive Art39p2Social where
  | socialSponsoredGovernanceRegime
  deriving DecidableEq, Repr

@[legal_model] def art39p2Scope : LegalModel (List Art39p2Social) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 39) "2"
    "社会力量举办的高等学校的内部管理体制按照国家有关社会力量办学的规定确定。").literalModel
    "社会力量举办的高等学校内部管理体制按国家有关社会力量办学规定确定。"
    "对应第39条第2款。"
    [.socialSponsoredGovernanceRegime]

@[legal_model] def art39p2Mapping : LegalModel.EnumerationMapping art39p2Scope :=
  art39p2Scope.mapSingle "社会力量举办的高等学校的内部管理体制按照国家有关社会力量办学的规定确定"

@[norm_projection] def art39p2Projection : LegalModel.EnumerationProjection art39p2Scope :=
  art39p2Mapping.statement .other "社会力量举办的高等学校"
    (decode := art39p2Mapping.decodeWrapped "社会力量举办的高等学校的")

/-- 第41条第1款：高等学校校长职权（含上游抽取省略六项子目引文之边界）。 -/
@[legal_model, legal_non_action] inductive Art41p1Powers where
  | exercisePresidentialPowers
  deriving DecidableEq, Repr

@[legal_model] def art41p1Scope : LegalModel (List Art41p1Powers) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 41) "1"
    "高等学校的校长全面负责本学校的教学、科学研究和其他行政管理工作，行使下列职权：").literalModel
    "高等学校校长全面负责教学科研及其他行政管理工作并行使六项职权。"
    "对应第41条第1款统领句；受上游抽取省略子项限制保留部分覆盖边界。"
    [.exercisePresidentialPowers]

@[legal_model] def art41p1Mapping : LegalModel.EnumerationMapping art41p1Scope :=
  art41p1Scope.mapSingle "高等学校的校长全面负责本学校的教学、科学研究和其他行政管理工作，行使下列职权"

@[norm_projection] def art41p1Projection : LegalModel.EnumerationProjection art41p1Scope :=
  art41p1Mapping.statement .authority "高等学校的校长"
    (decode := art41p1Mapping.decodeExact
      "全面负责本学校的教学、科学研究和其他行政管理工作，行使下列职权：拟订发展规划，制定具体规章制度和年度工作计划并组织实施；组织教学活动、科学研究和思想品德教育；拟订内部组织机构的设置方案，推荐副校长人选，任免内部组织机构的负责人；聘任与解聘教师以及内部其他工作人员，对学生进行学籍管理并实施奖励或者处分；拟订和执行年度经费预算方案，保护和管理校产，维护学校的合法权益；章程规定的其他职权"
      "高等学校的校长全面负责本学校的教学、科学研究和其他行政管理工作，行使下列职权")

/-- 第41条第1款六项校长职权词项映射（补全上游抽取省略子项原文之完整映射）。 -/
@[legal_model, legal_non_action] inductive Art41p1Item where
  | planAndRules | teachingAndResearch | internalOrgAndStaff
  | personnelAndStudents | budgetAndAssets | otherCharterPowers
  deriving DecidableEq, Repr

@[legal_model] def art41p1ItemsScope : LegalModel (List Art41p1Item) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 41) "1"
    "高等学校的校长全面负责本学校的教学、科学研究和其他行政管理工作，行使下列职权：\n（一）拟订发展规划，制定具体规章制度和年度工作计划并组织实施；\n（二）组织教学活动、科学研究和思想品德教育；\n（三）拟订内部组织机构的设置方案，推荐副校长人选，任免内部组织机构的负责人；\n（四）聘任与解聘教师以及内部其他工作人员，对学生进行学籍管理并实施奖励或者处分；\n（五）拟订和执行年度经费预算方案，保护和管理校产，维护学校的合法权益；\n（六）章程规定的其他职权。").literalModel
    "明列第41条第1款六项高等学校校长职权。"
    "与统领句投影共同覆盖第41条第1款全部实质原文；受上游抽取省略子项限制保留部分覆盖边界。"
    [.planAndRules, .teachingAndResearch, .internalOrgAndStaff,
     .personnelAndStudents, .budgetAndAssets, .otherCharterPowers]

@[legal_model] def art41p1ItemsMapping : LegalModel.EnumerationMapping art41p1ItemsScope :=
  art41p1ItemsScope.mapAtoms
    [("拟订发展规划，制定具体规章制度和年度工作计划并组织实施", .planAndRules),
     ("组织教学活动、科学研究和思想品德教育", .teachingAndResearch),
     ("拟订内部组织机构的设置方案，推荐副校长人选，任免内部组织机构的负责人", .internalOrgAndStaff),
     ("聘任与解聘教师以及内部其他工作人员，对学生进行学籍管理并实施奖励或者处分", .personnelAndStudents),
     ("拟订和执行年度经费预算方案，保护和管理校产，维护学校的合法权益", .budgetAndAssets),
     ("章程规定的其他职权", .otherCharterPowers)]

/-- 第41条第2款：校长主持校长办公会议或校务会议处理前款事项程序。 -/
@[legal_model, legal_non_action] inductive Art41p2Meeting where
  | chairPresidentialOrAdministrativeMeeting
  deriving DecidableEq, Repr

@[legal_model] def art41p2Scope : LegalModel (List Art41p2Meeting) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 41) "2"
    "高等学校的校长主持校长办公会议或者校务会议，处理前款规定的有关事项。").literalModel
    "高等学校校长主持校长办公会议或者校务会议处理前款事项。"
    "对应第41条第2款。"
    [.chairPresidentialOrAdministrativeMeeting]

@[legal_model] def art41p2Mapping : LegalModel.EnumerationMapping art41p2Scope :=
  art41p2Scope.mapSingle "高等学校的校长主持校长办公会议或者校务会议，处理前款规定的有关事项"

@[norm_projection] def art41p2Projection : LegalModel.EnumerationProjection art41p2Scope :=
  art41p2Mapping.statement .procedure "高等学校的校长"
    (decode := art41p2Mapping.decodeWrapped "高等学校的校长")

/-- 第42条：学术委员会五项职责（含上游抽取省略子项引文之边界）。 -/
@[legal_model, legal_non_action] inductive Art42Duties where
  | performAcademicCommitteeDuties
  deriving DecidableEq, Repr

@[legal_model] def art42Scope : LegalModel (List Art42Duties) :=
  ⟨committee.reading, [.performAcademicCommitteeDuties]⟩

@[legal_model] def art42Mapping : LegalModel.EnumerationMapping art42Scope :=
  art42Scope.mapSingle "高等学校设立学术委员会，履行下列职责"

@[norm_projection] def art42Projection : LegalModel.EnumerationProjection art42Scope :=
  art42Mapping.statement .authority "高等学校学术委员会"
    (decode := art42Mapping.decodeExact
      "履行下列职责：审议学科建设、专业设置，教学、科学研究计划方案；评定教学、科学研究成果；调查、处理学术纠纷；调查、认定学术不端行为；按照章程审议、决定有关学术发展、学术评价、学术规范的其他事项"
      "高等学校设立学术委员会，履行下列职责")

/-- 第42条五项职责完整词项映射（补全上游抽取省略子项及动词表述之完整映射）。 -/
@[legal_model, legal_non_action] inductive Art42Item where
  | deliberatePlans | assessResults | handleDisputes | identifyMisconduct | otherCharterMatters
  deriving DecidableEq, Repr

@[legal_model] def art42ItemsScope : LegalModel (List Art42Item) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 42) "1"
    "高等学校设立学术委员会，履行下列职责：\n（一）审议学科建设、专业设置，教学、科学研究计划方案；\n（二）评定教学、科学研究成果；\n（三）调查、处理学术纠纷；\n（四）调查、认定学术不端行为；\n（五）按照章程审议、决定有关学术发展、学术评价、学术规范的其他事项。").literalModel
    "明列第42条五项学术委员会完整职责表述。"
    "与统领句投影共同覆盖第42条全部实质原文；受上游抽取省略子项限制保留部分覆盖边界。"
    [.deliberatePlans, .assessResults, .handleDisputes, .identifyMisconduct, .otherCharterMatters]

@[legal_model] def art42ItemsMapping : LegalModel.EnumerationMapping art42ItemsScope :=
  art42ItemsScope.mapAtoms
    [("审议学科建设、专业设置，教学、科学研究计划方案", .deliberatePlans),
     ("评定教学、科学研究成果", .assessResults),
     ("调查、处理学术纠纷", .handleDisputes),
     ("调查、认定学术不端行为", .identifyMisconduct),
     ("按照章程审议、决定有关学术发展、学术评价、学术规范的其他事项", .otherCharterMatters)]

/-- 第47条第1款：高等学校实行教师职务制度及四档职务设置。 -/
@[legal_model, legal_non_action] inductive Art47p1System where
  | teacherRankSystemAndTiers
  deriving DecidableEq, Repr

@[legal_model] def art47p1Scope : LegalModel (List Art47p1System) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 47) "1"
    "高等学校实行教师职务制度。高等学校教师职务根据学校所承担的教学、科学研究等任务的需要设置。教师职务设助教、讲师、副教授、教授。").literalModel
    "高等学校实行教师职务制度并按任务需要设助教、讲师、副教授、教授。"
    "对应第47条第1款。"
    [.teacherRankSystemAndTiers]

@[legal_model] def art47p1Mapping : LegalModel.EnumerationMapping art47p1Scope :=
  art47p1Scope.mapSingle "高等学校实行教师职务制度。高等学校教师职务根据学校所承担的教学、科学研究等任务的需要设置。教师职务设助教、讲师、副教授、教授"

@[norm_projection] def art47p1Projection : LegalModel.EnumerationProjection art47p1Scope :=
  art47p1Mapping.statement .other "高等学校"
    (decode := art47p1Mapping.decodeExact
      "实行教师职务制度；教师职务根据学校所承担的教学、科学研究等任务的需要设置；教师职务设助教、讲师、副教授、教授"
      "高等学校实行教师职务制度。高等学校教师职务根据学校所承担的教学、科学研究等任务的需要设置。教师职务设助教、讲师、副教授、教授")

/-- 第47条第2款：教师取得前款职务四项基本条件（含上游抽取省略子项引文之边界）。 -/
@[legal_model, legal_non_action] inductive Art47p2Basic where
  | meetBasicTeacherRankConditions
  deriving DecidableEq, Repr

@[legal_model] def art47p2Scope : LegalModel (List Art47p2Basic) :=
  ⟨basicConditions.reading, [.meetBasicTeacherRankConditions]⟩

@[legal_model] def art47p2Mapping : LegalModel.EnumerationMapping art47p2Scope :=
  art47p2Scope.mapSingle "高等学校的教师取得前款规定的职务应当具备下列基本条件"

@[norm_projection] def art47p2Projection : LegalModel.EnumerationProjection art47p2Scope :=
  art47p2Mapping.statement .duty "高等学校的教师"
    (decode := art47p2Mapping.decodeExact
      "取得前款规定的职务应当具备下列基本条件：取得高等学校教师资格；系统地掌握本学科的基础理论；具备相应职务的教育教学能力和科学研究能力；承担相应职务的课程和规定课时的教学任务"
      "高等学校的教师取得前款规定的职务应当具备下列基本条件")

/-- 第47条第2款四项基本条件词项映射（补全上游抽取省略子项原文之完整映射）。 -/
@[legal_model, legal_non_action] inductive Art47p2Item where
  | qualification | theory | abilities | teachingLoad
  deriving DecidableEq, Repr

@[legal_model] def art47p2ItemsScope : LegalModel (List Art47p2Item) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 47) "2"
    "高等学校的教师取得前款规定的职务应当具备下列基本条件：\n（一）取得高等学校教师资格；\n（二）系统地掌握本学科的基础理论；\n（三）具备相应职务的教育教学能力和科学研究能力；\n（四）承担相应职务的课程和规定课时的教学任务。").literalModel
    "明列第47条第2款四项高校教师基本任职条件。"
    "与统领句投影共同覆盖第47条第2款全部实质原文；受上游抽取省略子项限制保留部分覆盖边界。"
    [.qualification, .theory, .abilities, .teachingLoad]

@[legal_model] def art47p2ItemsMapping : LegalModel.EnumerationMapping art47p2ItemsScope :=
  art47p2ItemsScope.mapAtoms
    [("取得高等学校教师资格", .qualification),
     ("系统地掌握本学科的基础理论", .theory),
     ("具备相应职务的教育教学能力和科学研究能力", .abilities),
     ("承担相应职务的课程和规定课时的教学任务", .teachingLoad)]

/-- 第47条第3款：教授、副教授附加任职条件义务。 -/
@[legal_model, legal_non_action] inductive Art47p3Senior where
  | meetSeniorRankConditions
  deriving DecidableEq, Repr

@[legal_model] def art47p3Scope : LegalModel (List Art47p3Senior) :=
  ⟨rankConditions.reading, [.meetSeniorRankConditions]⟩

@[legal_model] def art47p3Mapping : LegalModel.EnumerationMapping art47p3Scope :=
  art47p3Scope.mapSingle "教授、副教授除应当具备以上基本任职条件外，还应当对本学科具有系统而坚实的基础理论和比较丰富的教学、科学研究经验，教学成绩显著，论文或者著作达到较高水平或者有突出的教学、科学研究成果"

@[norm_projection] def art47p3Projection : LegalModel.EnumerationProjection art47p3Scope :=
  art47p3Mapping.statement .duty "教授、副教授"
    (decode := art47p3Mapping.decodeWrapped "教授、副教授")

/-- 第47条第4款：国务院规定高等学校教师职务具体任职条件职权。 -/
@[legal_model, legal_non_action] inductive Art47p4Power where
  | prescribeDetailedTeacherRankConditions
  deriving DecidableEq, Repr

@[legal_model] def art47p4Scope : LegalModel (List Art47p4Power) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 47) "4"
    "高等学校教师职务的具体任职条件由国务院规定。").literalModel
    "高等学校教师职务的具体任职条件由国务院规定。"
    "对应第47条第4款。"
    [.prescribeDetailedTeacherRankConditions]

@[legal_model] def art47p4Mapping : LegalModel.EnumerationMapping art47p4Scope :=
  art47p4Scope.mapSingle "高等学校教师职务的具体任职条件由国务院规定"

@[norm_projection] def art47p4Projection : LegalModel.EnumerationProjection art47p4Scope :=
  art47p4Mapping.statement .authority "国务院"
    (decode := art47p4Mapping.decodeExact
      "规定高等学校教师职务的具体任职条件"
      "高等学校教师职务的具体任职条件由国务院规定")

/-- 第48条第1款：高等学校实行教师聘任制及按职责条件任期聘任。 -/
@[legal_model, legal_non_action] inductive Art48p1System where
  | appointQualifiedTeachersByContract
  deriving DecidableEq, Repr

@[legal_model] def art48p1Scope : LegalModel (List Art48p1System) :=
  ⟨appointment.reading, [.appointQualifiedTeachersByContract]⟩

@[legal_model] def art48p1Mapping : LegalModel.EnumerationMapping art48p1Scope :=
  art48p1Scope.mapSingle "高等学校实行教师聘任制。教师经评定具备任职条件的，由高等学校按照教师职务的职责、条件和任期聘任"

@[norm_projection] def art48p1Projection : LegalModel.EnumerationProjection art48p1Scope :=
  art48p1Mapping.statement .other "高等学校"
    (decode := art48p1Mapping.decodeExact
      "实行教师聘任制；教师经评定具备任职条件的，由高等学校按照教师职务的职责、条件和任期聘任"
      "高等学校实行教师聘任制。教师经评定具备任职条件的，由高等学校按照教师职务的职责、条件和任期聘任")
    (prerequisites := ["教师经评定具备任职条件"])

/-- 第48条第2款：教师聘任遵循平等自愿原则并由校长与受聘教师签约义务。 -/
@[legal_model, legal_non_action] inductive Art48p2Contract where
  | signEqualVoluntaryAppointmentContract
  deriving DecidableEq, Repr

@[legal_model] def art48p2Scope : LegalModel (List Art48p2Contract) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 48) "2"
    "高等学校的教师的聘任，应当遵循双方平等自愿的原则，由高等学校校长与受聘教师签订聘任合同。").literalModel
    "高校教师聘任遵循双方平等自愿原则并由校长与受聘教师签订聘任合同。"
    "对应第48条第2款。"
    [.signEqualVoluntaryAppointmentContract]

@[legal_model] def art48p2Mapping : LegalModel.EnumerationMapping art48p2Scope :=
  art48p2Scope.mapSingle "高等学校的教师的聘任，应当遵循双方平等自愿的原则，由高等学校校长与受聘教师签订聘任合同"

@[norm_projection] def art48p2Projection : LegalModel.EnumerationProjection art48p2Scope :=
  art48p2Mapping.statement .duty "高等学校"
    (decode := art48p2Mapping.decodeExact
      "教师的聘任应当遵循双方平等自愿的原则，由高等学校校长与受聘教师签订聘任合同"
      "高等学校的教师的聘任，应当遵循双方平等自愿的原则，由高等学校校长与受聘教师签订聘任合同")

/-- 第51条第1款：高等学校为教师培训科研学术交流提供便利条件义务。 -/
@[legal_model, legal_non_action] inductive Art51p1Facilitate where
  | facilitateTeacherTrainingAndResearch
  deriving DecidableEq, Repr

@[legal_model] def art51p1Scope : LegalModel (List Art51p1Facilitate) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 51) "1"
    "高等学校应当为教师参加培训、开展科学研究和进行学术交流提供便利条件。").literalModel
    "高等学校应当为教师参加培训开展科学研究和进行学术交流提供便利条件。"
    "对应第51条第1款。"
    [.facilitateTeacherTrainingAndResearch]

@[legal_model] def art51p1Mapping : LegalModel.EnumerationMapping art51p1Scope :=
  art51p1Scope.mapSingle "高等学校应当为教师参加培训、开展科学研究和进行学术交流提供便利条件"

@[norm_projection] def art51p1Projection : LegalModel.EnumerationProjection art51p1Scope :=
  art51p1Mapping.statement .duty "高等学校"
    (decode := art51p1Mapping.decodeWrapped "高等学校应当")

/-- 第51条第2款前段：高等学校对教师及其他人员四方面进行考核义务。 -/
@[legal_model, legal_non_action] inductive Art51p2Assess where
  | assessFourPerformanceDimensions
  deriving DecidableEq, Repr

@[legal_model] def art51p2AssessScope : LegalModel (List Art51p2Assess) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 51) "2"
    "高等学校应当对教师、管理人员和教学辅助人员及其他专业技术人员的思想政治表现、职业道德、业务水平和工作实绩进行考核").literalModel
    "高等学校应当对教职工思想政治表现、职业道德、业务水平和工作实绩进行考核。"
    "对应第51条第2款前段。"
    [.assessFourPerformanceDimensions]

@[legal_model] def art51p2AssessMapping : LegalModel.EnumerationMapping art51p2AssessScope :=
  art51p2AssessScope.mapSingle "高等学校应当对教师、管理人员和教学辅助人员及其他专业技术人员的思想政治表现、职业道德、业务水平和工作实绩进行考核"

@[norm_projection] def art51p2AssessProjection : LegalModel.EnumerationProjection art51p2AssessScope :=
  art51p2AssessMapping.statement .duty "高等学校"
    (decode := art51p2AssessMapping.decodeWrapped "高等学校应当")

/-- 第51条第2款后段：考核结果作为聘任解聘晋升奖励处分依据。 -/
@[legal_model, legal_non_action] inductive Art51p2Basis where
  | useAssessmentAsPersonnelBasis
  deriving DecidableEq, Repr

@[legal_model] def art51p2BasisScope : LegalModel (List Art51p2Basis) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 51) "2"
    "考核结果作为聘任或者解聘、晋升、奖励或者处分的依据。").literalModel
    "考核结果作为聘任或者解聘、晋升、奖励或者处分的依据。"
    "对应第51条第2款后段。"
    [.useAssessmentAsPersonnelBasis]

@[legal_model] def art51p2BasisMapping : LegalModel.EnumerationMapping art51p2BasisScope :=
  art51p2BasisScope.mapSingle "考核结果作为聘任或者解聘、晋升、奖励或者处分的依据"

@[norm_projection] def art51p2BasisProjection : LegalModel.EnumerationProjection art51p2BasisScope :=
  art51p2BasisMapping.statement .other "高等学校"
    (decode := art51p2BasisMapping.decodeExact
      "将考核结果作为聘任或者解聘、晋升、奖励或者处分的依据"
      "考核结果作为聘任或者解聘、晋升、奖励或者处分的依据")
    (prerequisites := ["考核结果"])

end CnLaw.Semantics.HigherEducation.Governance
