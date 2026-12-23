import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers

/-!
# 残疾人的就业与公共参与保障
《中华人民共和国残疾人保障法》2018-10-26 修正版，第2、32、33、36、38、64、54、56条。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e9c44b3164b84489b5c315e27753dc24.html

先核定义，再区分集中就业、比例和优惠，继而核歧视救济及考试、选举便利。
每次核同一人或单位、同一事件。未核实或证据冲突的事实填未定，否定仅针对所问条件。
-/

namespace CnLaw.Semantics.Social.DisabilitySafeguards.Participation
open CnLaw CnLaw.Organization

/-- 同一人按第2条第1款核对组织或功能状况以及由此涉及的活动能力丧失。 -/
@[legal_model] def definitionTest : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ 2 "1"
        "残疾人是指在心理、生理、人体结构上，某种组织、功能丧失或者不正常，全部或者部分丧失以正常方式从事某种活动能力的人。"
     methods := [.literal]
     conclusion := "组织或功能出现所述情形，还须有活动能力丧失。部分丧失也满足后一条件。"
     scopeNote := "限同一项活动，全部与仅部分丧失同时确证视为证据冲突。不评残、不发证。"
     externalFacts := ["心理、生理、人体结构上的组织或功能丧失或不正常，以及以正常方式从事某种活动能力的全部、部分丧失。"] },
   fun impairment total partialLoss =>
     if total = .established ∧ partialLoss = .established then .undetermined
     else impairment.and (total.or partialLoss)⟩

@[legal_model, legal_non_action] inductive Category where
  | vision | hearing | speech | physical | intellectual | mental | multiple | other
  deriving DecidableEq, Repr

@[legal_model] def categories : LegalModel (List Category) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ 2 "2"
        "残疾人包括视力残疾、听力残疾、言语残疾、肢体残疾、智力残疾、精神残疾、多重残疾和其他残疾的人。"
     methods := [.literal]
     conclusion := "多重残疾与其他残疾各有位置。"
     scopeNote := "类别须依残疾标准核定，不能从视力残疾直接推出盲人身份。" },
   [.vision, .hearing, .speech, .physical, .intellectual, .mental, .multiple, .other]⟩

@[legal_model] def categoriesTerms : LegalModel.EnumerationMapping categories :=
  { entries := [("视力残疾", [.vision]),
                ("听力残疾", [.hearing]),
                ("言语残疾", [.speech]),
                ("肢体残疾", [.physical]),
                ("智力残疾", [.intellectual]),
                ("精神残疾", [.mental]),
                ("多重残疾", [.multiple]),
                ("其他残疾", [.other])] }

/-- 核同一人某一类别的证据，允许逐类查询。类别标签不能弥补定义事实缺失。 -/
@[legal_model] def categoryCheck :
    LegalModel (FactStatus → FactStatus → FactStatus → Category → (Category → FactStatus) → FactStatus) :=
  ⟨{ source := categories.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨definitionTest.reading.source, .relatedProvision, "先核定义，再核类别。"⟩]
     conclusion := "在符合定义的基础上逐类核定，其他残疾也需要证据。"
     scopeNote := "两层证据不一致时未定，不自行推定多重残疾或其他残疾。"
     externalFacts := ["各类别按适用标准作出的认定。"] },
   fun i t p category evidence =>
     if definitionTest.expected i t p = .established ∧ categories.expected.contains category then
       evidence category
     else .undetermined⟩

theorem category_evidence (c : Category) (f : Category → FactStatus) :
    categoryCheck.expected .established .negated .established c f = f c ∧
    categoryCheck.expected .undetermined .negated .established c f = .undetermined ∧
    categoryCheck.expected .established .established .established c f = .undetermined := by
  cases c <;> exact ⟨rfl, rfl, rfl⟩

theorem partial_loss (i : FactStatus) :
    definitionTest.expected i .negated .established = i ∧
    definitionTest.expected i .negated .negated = .negated := by
  cases i <;> decide

theorem capacity_alternatives (a b : FactStatus) :
    definitionTest.expected .established a b = .established ↔
      (a = .established ∨ b = .established) ∧ ¬ (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> decide

@[legal_model, legal_non_action] inductive WelfareUnit where
  | enterprise | massage | other
  deriving DecidableEq, Repr

@[legal_model] def units : LegalModel (List WelfareUnit) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ 32 "1"
        "残疾人福利企业、盲人按摩机构和其他福利性单位"
     methods := [.literal]
     conclusion := "盲人按摩机构属于集中就业的列举载体。"
     scopeNote := "其他福利性单位须已有福利性质依据，不能仅凭名称判断。" },
   [.enterprise, .massage, .other]⟩

@[legal_model] def unitsTerms : LegalModel.EnumerationMapping units :=
  { entries := [("残疾人福利企业", [.enterprise]),
                ("盲人按摩机构", [.massage]),
                ("其他福利性单位", [.other])] }

/-- 前项核举办及载体，后项再核实际集中安排。 -/
@[legal_model] def placement :
    LegalModel (FactStatus → Option WelfareUnit → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ 32 "1"
        "政府和社会举办残疾人福利企业、盲人按摩机构和其他福利性单位，集中安排残疾人就业。"
     methods := [.literal]
     conclusion := "政府和社会举办的载体与实际集中安排分查。"
     scopeNote := "仅核本条所述路径，不据机构名称认定税收优惠。"
     externalFacts := ["举办背景、机构类别和实际集中安排残疾人就业的情况。"] },
   fun hosted unit actual =>
     let route := hosted.and (unit.elim .undetermined fun u => .ofBool (units.expected.contains u))
     (route, route.and actual)⟩

theorem massage_not_automatic (actual : FactStatus) :
    placement.expected .established (some .massage) actual = (.established, actual) := by
  cases actual <;> decide

theorem unknown_unit (a : FactStatus) :
    placement.expected .established none a = (.undetermined, FactStatus.and .undetermined a) := by rfl

@[legal_model, legal_non_action] inductive Employer where
  | state | group | enterpriseOrInstitution | privateNonprofit
  deriving DecidableEq, Repr

@[legal_model] def employers : LegalModel (List Employer) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ 33 "2"
        "国家机关、社会团体、企业事业单位、民办非企业单位"
     methods := [.literal]
     conclusion := "按原文四组识别按比例安排义务主体。"
     scopeNote := "仅用于本款，社会团体的具体资格另核。" },
   [.state, .group, .enterpriseOrInstitution, .privateNonprofit]⟩

@[legal_model] def employersTerms : LegalModel.EnumerationMapping employers :=
  { entries := [("国家机关", [.state]),
                ("社会团体", [.group]),
                ("企业事业单位", [.enterpriseOrInstitution]),
                ("民办非企业单位", [.privateNonprofit])] }

@[legal_model, legal_organization_use] def employerRefs : OrganizationReferences employersTerms :=
  ⟨fun
    | .group => some (.organizationType Constitution.IndependentPowers.socialGroupType)
    | _ => none⟩

/-- 同一正分母下的实际和规定比例分子。分母已约去，零门槛或缺证均不作比较。
依次返回未达标转按国家规定履行、超过比例受鼓励。 -/
@[legal_model] def quota :
    LegalModel (Option Employer → Option (Nat × Nat) → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ 33 "2"
        "国家机关、社会团体、企业事业单位、民办非企业单位应当按照规定的比例安排残疾人就业，并为其选择适当的工种和岗位。达不到规定比例的，按照国家有关规定履行保障残疾人就业义务。国家鼓励用人单位超过规定比例安排残疾人就业。"
     methods := [.literal]
     conclusion := "达不到和超过都是严格比较，等于时两项均不触发。"
     scopeNote := "只比较列明主体的两项分支，不评价工种岗位或核算保障金。"
     assumptions := ["同一期间同一计量口径精确通分，不取整。"]
     externalFacts := ["主体归类及有效比例。主体未确认属于列举范围、比例无效或证据冲突时对应输入为 none。"] },
   fun who rates =>
     match who, rates with
     | some e, some (actual, target + 1) =>
       if employers.expected.contains e then
         (.ofBool (decide (actual < target + 1)), .ofBool (decide (target + 1 < actual)))
       else (.undetermined, .undetermined)
     | _, _ => (.undetermined, .undetermined)⟩

theorem quota_comparison (e : Employer) (a n : Nat) :
    ((quota.expected (some e) (some (a, n+1))).1 = .established ↔ a ≤ n) ∧
    ((quota.expected (some e) (some (a, n+1))).2 = .established ↔ n+2 ≤ a) := by
  have test (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  cases e <;> simp [quota, employers, test] <;> omega

theorem quota_edges (e : Employer) (n : Nat) :
    quota.expected (some e) (some (n, n+1)) = (.established, .negated) ∧
    quota.expected (some e) (some (n+1, n+1)) = (.negated, .negated) ∧
    quota.expected (some e) (some (n+2, n+1)) = (.negated, .established) := by
  have h : ¬ n + 1 < n := by omega
  cases e <;> simp [quota, employers, FactStatus.ofBool, h]

theorem quota_unknown (e : Option Employer) (r : Option (Nat × Nat)) (a : Nat) :
    quota.expected none r = (.undetermined, .undetermined) ∧
    quota.expected e none = (.undetermined, .undetermined) ∧
    quota.expected e (some (a, 0)) = (.undetermined, .undetermined) := by
  cases e <;> exact ⟨rfl, rfl, rfl⟩

/-- 只筛选用人单位税惠对象，按比例与集中安置分别核定。 -/
@[legal_model] def taxScope :
    LegalModel (Option Employer → Option (Nat × Nat) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ 36 "1"
        "国家对安排残疾人就业达到、超过规定比例或者集中安排残疾人就业的用人单位和从事个体经营的残疾人，依法给予税收优惠"
     methods := [.literal, .systematic]
     supporting := [⟨quota.reading.source, .relatedProvision, "按比例安排的比较基准。"⟩]
     conclusion := "达到含等于。集中安排是独立路径，不以同时达标为条件。"
     scopeNote := "仅查已核定用人单位的对象条件，不计算税额或处理个体经营。"
     externalFacts := ["第33条主体与比例证据、依法核定的集中安排事实。"] },
   fun e r central => (quota.expected e r).1.not.or central⟩

theorem tax_boundary (e : Employer) (n : Nat) (c : FactStatus) :
    taxScope.expected (some e) (some (n, n+1)) c = c ∧
    taxScope.expected (some e) (some (n+1, n+1)) c = .established ∧
    taxScope.expected (some e) (some (n+2, n+1)) c = .established := by
  have h := quota_edges e n
  simp only [taxScope, h.1, h.2.1, h.2.2]
  cases c <;> decide

theorem concentration_independent (e : Option Employer) (r : Option (Nat × Nat)) :
    taxScope.expected e r .established = .established ∧
    taxScope.expected e none .negated = .undetermined := by
  simp only [taxScope, (quota_unknown e r 0).2.1]
  cases (quota.expected e r).1 <;> decide

@[legal_model, legal_non_action] inductive Matter where
  | recruitment | confirmation | promotion | title | pay | benefits | rest | insurance
  deriving DecidableEq, Repr

@[legal_model] def matters : LegalModel (List Matter) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ 38 "2"
        "招用、转正、晋级、职称评定、劳动报酬、生活福利、休息休假、社会保险"
     methods := [.literal]
     conclusion := "分别识别八类职工权益事项。"
     scopeNote := "列举后的等字另由具体事项的适用依据处理。" },
   [.recruitment, .confirmation, .promotion, .title, .pay, .benefits, .rest, .insurance]⟩

@[legal_model] def mattersTerms : LegalModel.EnumerationMapping matters :=
  { entries := [("招用", [.recruitment]),
                ("转正", [.confirmation]),
                ("晋级", [.promotion]),
                ("职称评定", [.title]),
                ("劳动报酬", [.pay]),
                ("生活福利", [.benefits]),
                ("休息休假", [.rest]),
                ("社会保险", [.insurance])] }

/-- 有明列项时直接核该项。没有已确认的明列项时，由外部核定事项是否仍在本款范围。 -/
@[legal_model] def breach :
    LegalModel (Option Matter → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ 38 "2"
        "在职工的招用、转正、晋级、职称评定、劳动报酬、生活福利、休息休假、社会保险等方面，不得歧视残疾人。"
     methods := [.literal]
     conclusion := "明列事项无需再证明属于其他同类事项，但均须查明针对残疾人的歧视。"
     scopeNote := "仅核本款违反情形。未获晋级本身不足以认定歧视。"
     externalFacts := ["事项归类、无明列匹配时的范围判断、歧视事实。事实不清不能填否。"] },
   fun matter scope discrimination =>
     let covered := matter.elim scope fun m => .ofBool (matters.expected.contains m)
     covered.and discrimination⟩

theorem listed_equal (m : Matter) (s d : FactStatus) :
    breach.expected (some m) s d = d := by
  cases m <;> cases d <;> rfl

theorem unlisted_scope (s d : FactStatus) :
    breach.expected none s d = .established ↔ s = .established ∧ d = .established := by
  cases s <;> cases d <;> decide

/-- 对同一违反第38条第2款的情形，依次核有关主管部门的改正命令与劳动者的起诉路径。 -/
@[legal_model] def relief :
    LegalModel (Option Matter → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ 64 "1"
        "违反本法规定，在职工的招用等方面歧视残疾人的，由有关主管部门责令改正；残疾人劳动者可以依法向人民法院提起诉讼。"
     methods := [.literal, .systematic]
     supporting := [⟨breach.reading.source, .relatedProvision, "本专题核对的禁止歧视情形。"⟩]
     conclusion := "改正职责取决于违反禁止歧视规定。起诉另核残疾人劳动者身份，不增设先行改正命令。"
     scopeNote := "仅核法条所列路径，不判管辖、受理或其他诉权。"
     externalFacts := ["拟起诉人是否属于本条残疾人劳动者，求职者身份有争议时保持未定。"] },
   fun m s d worker =>
     let violation := breach.expected m s d
     (violation, violation.and worker)⟩

theorem remedies_split (m : Matter) (s d w : FactStatus) :
    relief.expected (some m) s d w = (d, d.and w) := by
  simp only [relief, listed_equal]

theorem applicant_uncertain (s : FactStatus) :
    relief.expected (some .recruitment) s .established .undetermined =
      (.established, .undetermined) := by rfl

theorem uncertain_matter (w : FactStatus) :
    relief.expected none .undetermined .established w =
      (.undetermined, FactStatus.and .undetermined w) := by rfl

@[legal_model, legal_non_action] inductive Exam where
  | admission | qualification | appointment
  deriving DecidableEq, Repr

@[legal_model] def exams : LegalModel (List Exam) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ 54 "4"
        "升学考试、职业资格考试和任职考试"
     methods := [.literal]
     conclusion := "三类考试均须另查国家举办及盲人参加事实。"
     scopeNote := "只核第4款。" },
   [.admission, .qualification, .appointment]⟩

@[legal_model] def examsTerms : LegalModel.EnumerationMapping exams :=
  { entries := [("升学考试", [.admission]),
                ("职业资格考试", [.qualification]),
                ("任职考试", [.appointment])] }


@[legal_model, legal_non_action] inductive Support where
  | braille | electronic | staff
  deriving DecidableEq, Repr

@[legal_model] def supports : LegalModel (List Support) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ 54 "4"
        "盲文试卷、电子试卷或者由专门的工作人员予以协助"
     methods := [.literal]
     conclusion := "三种便利方式可择一。"
     scopeNote := "第三种须有专门工作人员实际协助。" },
   [.braille, .electronic, .staff]⟩

@[legal_model] def supportsTerms : LegalModel.EnumerationMapping supports :=
  { entries := [("盲文试卷", [.braille]),
                ("电子试卷", [.electronic]),
                ("由专门的工作人员予以协助", [.staff])] }

/-- 先核义务，再查有无任何一种方式已经落实。第二项为义务已触发且三种均缺。 -/
@[legal_model] def examAccess :
    LegalModel (Option Exam → FactStatus → FactStatus → (Support → FactStatus) →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ 54 "4"
        "国家举办的各类升学考试、职业资格考试和任职考试，有盲人参加的，应当为盲人提供盲文试卷、电子试卷或者由专门的工作人员予以协助。"
     methods := [.literal]
     conclusion := "国家举办的列举考试有盲人参加时，三种方式均未落实才认定此项欠缺。"
     scopeNote := "限本款考试便利，不推及选举。未确认考试属列举类别时用 none。非国家举办或举办主体不明时不作义务结论。"
     externalFacts := ["考试类型、国家举办、盲人参加、为该盲人实际提供各方式的情况。"] },
   fun exam national blind provided =>
     let kind := exam.elim FactStatus.undetermined fun e => .ofBool (exams.expected.contains e)
     let duty := kind.and blind
     let missing := FactStatus.all (supports.expected.map fun x => (provided x).not)
     if national = .established then (duty, duty.and missing) else (.undetermined, .undetermined)⟩

theorem exam_missing_iff (e : Exam) (n b : FactStatus) (p : Support → FactStatus) :
    (examAccess.expected (some e) n b p).2 = .established ↔
      (n = .established ∧ b = .established) ∧
      p .braille = .negated ∧ p .electronic = .negated ∧ p .staff = .negated := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  cases n <;> cases e <;> simp [examAccess, exams, supports, FactStatus.all, FactStatus.ofBool,
    FactStatus.and_eq_established_iff, neg]

theorem exam_organizer (e : Option Exam) (n b : FactStatus) (p : Support → FactStatus)
    (h : n ≠ .established) :
    examAccess.expected e n b p = (.undetermined, .undetermined) := by
  simp [examAccess, h]

theorem exam_unknown (p : Support → FactStatus) :
    (examAccess.expected none .established .established p).1 = .undetermined ∧
    (examAccess.expected none .established .established p).2 ≠ .established := by
  exact ⟨rfl, (FactStatus.and_undetermined_not_established _).2⟩

example (e : Exam) :
    examAccess.expected (some e) .established .established
      (fun x => if x = .staff then .established else .negated) = (.established, .negated) := by
  cases e <;> decide

/-- 对已核实参加选举的残疾人，分别核一般便利义务与盲文选票义务。
组织选举的部门身份不明或不符时，不对该主体作出结论。 -/
@[legal_model] def ballot :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_004", "2018-10-26"⟩ 56 "1"
        "组织选举的部门应当为残疾人参加选举提供便利；有条件的，应当为盲人提供盲文选票。"
     methods := [.literal]
     conclusion := "有条件只限定分号后的盲文选票义务。"
     scopeNote := "不判断其他规范是否提出更高要求，不将大字选票视作本条明列替代。"
     externalFacts := ["组织选举部门身份、参加者是否为盲人、是否有提供条件。"] },
   fun organizer blind feasible =>
     if organizer = .established then (.established, blind.and feasible)
     else (.undetermined, .undetermined)⟩

theorem ballot_conditions (b c : FactStatus) :
    (ballot.expected .established b c).1 = .established ∧
    ((ballot.expected .established b c).2 = .established ↔
      b = .established ∧ c = .established) := by
  exact ⟨rfl, FactStatus.and_eq_established_iff b c⟩

theorem ballot_limits (b c : FactStatus) :
    ballot.expected .established .established .undetermined = (.established, .undetermined) ∧
    ballot.expected .established b .negated = (.established, .negated) ∧
    ballot.expected .negated b c = (.undetermined, .undetermined) ∧
    ballot.expected .undetermined b c = (.undetermined, .undetermined) := by
  cases b <;> exact ⟨rfl, rfl, rfl, rfl⟩

-- 集中核对容易错挂的定义与类别、明列范围与效果、禁止与救济的条款位置。
example :
    [definitionTest.provision, categories.provision, categoryCheck.provision,
     units.provision, placement.provision, employers.provision, quota.provision,
     taxScope.provision, matters.provision, breach.provision, relief.provision,
     exams.provision, supports.provision, examAccess.provision, ballot.provision].map
      (fun p => (p.article, p.paragraph)) =
    [(2,"1"), (2,"2"), (2,"2"), (32,"1"), (32,"1"), (33,"2"), (33,"2"),
     (36,"1"), (38,"2"), (38,"2"), (64,"1"), (54,"4"), (54,"4"), (54,"4"), (56,"1")] := rfl

example : employerRefs.referent .group =
    some (.organizationType Constitution.IndependentPowers.socialGroupType) := rfl

/-! ### 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive ParticipationClause where
  | art2Para1Definition
  | art2Para2Categories
  | art2Para3StandardByStateCouncil
  | art32Para1ConcentratedEmployment
  | art33Para1QuotaSystem
  | art33Para2QuotaDuty
  | art33Para2ShortfallObligation
  | art33Para2ExceedEncouragement
  | art33Para3MeasuresByStateCouncil
  | art36Para1TaxAndSupport
  | art36Para1FeeExemption
  | art36Para2DedicatedProducts
  | art36Para3GovProcurement
  | art36Para4PublicWelfarePosts
  | art36Para5BusinessLicensePriority
  | art36Para6RuralProductionHelp
  | art38Para1PropertyAutonomy
  | art38Para2AntiDiscrimination
  | art38Para3WorkplaceAccommodation
  | art38Para4BlindMassageProtection
  | art54Para1AccessibleInfo
  | art54Para2PublicInfoAccess
  | art54Para3TechProducts
  | art54Para4BlindExamSupport
  | art56Para1ElectionFacilitation
  | art64Para1CorrectionOrder
  | art64Para1WorkerLawsuit
  deriving DecidableEq

@[legal_model] def art2Para1Model : LegalModel (List ParticipationClause) :=
  definitionTest.reading.source.literalModel
    "界定残疾人的法定概念。"
    "仅核对第 2 条第 1 款。"
    [.art2Para1Definition]
@[legal_model] def art2Para1Map : LegalModel.EnumerationMapping art2Para1Model :=
  art2Para1Model.mapSingleExplicit
    "残疾人是指在心理、生理、人体结构上，某种组织、功能丧失或者不正常，全部或者部分丧失以正常方式从事某种活动能力的人"
    [.art2Para1Definition]
@[norm_projection] def art2Para1Projection : LegalModel.EnumerationProjection art2Para1Model :=
  art2Para1Map.statement .composition "残疾人"
    (decode := art2Para1Map.decodeExact
      "指在心理、生理、人体结构上，某种组织、功能丧失或者不正常，全部或者部分丧失以正常方式从事某种活动能力的人"
      "残疾人是指在心理、生理、人体结构上，某种组织、功能丧失或者不正常，全部或者部分丧失以正常方式从事某种活动能力的人")

@[legal_model] def art2Para2Model : LegalModel (List ParticipationClause) :=
  categories.reading.source.literalModel
    "列举残疾人的八类法定残疾类别。"
    "仅核对第 2 条第 2 款。"
    [.art2Para2Categories]
@[legal_model] def art2Para2Map : LegalModel.EnumerationMapping art2Para2Model :=
  art2Para2Model.mapSingleExplicit
    "残疾人包括视力残疾、听力残疾、言语残疾、肢体残疾、智力残疾、精神残疾、多重残疾和其他残疾的人"
    [.art2Para2Categories]
@[norm_projection] def art2Para2Projection : LegalModel.EnumerationProjection art2Para2Model :=
  art2Para2Map.statement .composition "残疾人"
    (decode := art2Para2Map.decodeExact
      "包括视力残疾、听力残疾、言语残疾、肢体残疾、智力残疾、精神残疾、多重残疾和其他残疾的人"
      "残疾人包括视力残疾、听力残疾、言语残疾、肢体残疾、智力残疾、精神残疾、多重残疾和其他残疾的人")

@[legal_model] def art2Para3Model : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 2 "3"
    "残疾标准由国务院规定。").literalModel
    "残疾标准由国务院规定。"
    "仅核对第 2 条第 3 款。"
    [.art2Para3StandardByStateCouncil]
@[legal_model] def art2Para3Map : LegalModel.EnumerationMapping art2Para3Model :=
  art2Para3Model.mapSingleExplicit "残疾标准由国务院规定" [.art2Para3StandardByStateCouncil]
@[norm_projection] def art2Para3Projection : LegalModel.EnumerationProjection art2Para3Model :=
  art2Para3Map.statement .authority "国务院"
    (decode := art2Para3Map.decodeExact
      "规定残疾标准"
      "残疾标准由国务院规定")

@[legal_model] def art32Para1Model : LegalModel (List ParticipationClause) :=
  placement.reading.source.literalModel
    "政府和社会举办三类福利性单位集中安排残疾人就业。"
    "仅核对第 32 条第 1 款。"
    [.art32Para1ConcentratedEmployment]
@[legal_model] def art32Para1Map : LegalModel.EnumerationMapping art32Para1Model :=
  art32Para1Model.mapSingleExplicit
    "政府和社会举办残疾人福利企业、盲人按摩机构和其他福利性单位，集中安排残疾人就业"
    [.art32Para1ConcentratedEmployment]
@[norm_projection] def art32Para1Projection : LegalModel.EnumerationProjection art32Para1Model :=
  art32Para1Map.statement .duty "政府和社会"
    (decode := art32Para1Map.decodeExact
      "举办残疾人福利企业、盲人按摩机构和其他福利性单位，集中安排残疾人就业"
      "政府和社会举办残疾人福利企业、盲人按摩机构和其他福利性单位，集中安排残疾人就业")

@[legal_model] def art33Para1Model : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 33 "1"
    "国家实行按比例安排残疾人就业制度。").literalModel
    "国家实行按比例安排残疾人就业制度。"
    "仅核对第 33 条第 1 款。"
    [.art33Para1QuotaSystem]
@[legal_model] def art33Para1Map : LegalModel.EnumerationMapping art33Para1Model :=
  art33Para1Model.mapSingleExplicit "国家实行按比例安排残疾人就业制度" [.art33Para1QuotaSystem]
@[norm_projection] def art33Para1Projection : LegalModel.EnumerationProjection art33Para1Model :=
  art33Para1Map.statement .procedure "国家"
    (decode := art33Para1Map.decodeExact
      "实行按比例安排残疾人就业制度"
      "国家实行按比例安排残疾人就业制度")

@[legal_model] def art33Para2DutyModel : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 33 "2"
    "国家机关、社会团体、企业事业单位、民办非企业单位应当按照规定的比例安排残疾人就业，并为其选择适当的工种和岗位。").literalModel
    "列明四类用人单位按规定比例安排残疾人就业并选择适当工种和岗位。"
    "仅核对第 33 条第 2 款第 1 句。"
    [.art33Para2QuotaDuty]
@[legal_model] def art33Para2DutyMap : LegalModel.EnumerationMapping art33Para2DutyModel :=
  art33Para2DutyModel.mapSingleExplicit
    "国家机关、社会团体、企业事业单位、民办非企业单位应当按照规定的比例安排残疾人就业，并为其选择适当的工种和岗位"
    [.art33Para2QuotaDuty]
@[norm_projection] def art33Para2DutyProjection : LegalModel.EnumerationProjection art33Para2DutyModel :=
  art33Para2DutyMap.statement .duty "国家机关、社会团体、企业事业单位、民办非企业单位"
    (decode := art33Para2DutyMap.decodeExact
      "按照规定的比例安排残疾人就业，并为其选择适当的工种和岗位"
      "国家机关、社会团体、企业事业单位、民办非企业单位应当按照规定的比例安排残疾人就业，并为其选择适当的工种和岗位")

@[legal_model] def art33Para2ShortfallModel : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 33 "2"
    "达不到规定比例的，按照国家有关规定履行保障残疾人就业义务。").literalModel
    "达不到规定比例的按国家有关规定履行保障残疾人就业义务。"
    "仅核对第 33 条第 2 款第 2 句。"
    [.art33Para2ShortfallObligation]
@[legal_model] def art33Para2ShortfallMap : LegalModel.EnumerationMapping art33Para2ShortfallModel :=
  art33Para2ShortfallModel.mapSingleExplicit "达不到规定比例的，按照国家有关规定履行保障残疾人就业义务" [.art33Para2ShortfallObligation]
@[norm_projection] def art33Para2ShortfallProjection : LegalModel.EnumerationProjection art33Para2ShortfallModel :=
  art33Para2ShortfallMap.statement .duty "达不到规定比例的用人单位"
    (decode := art33Para2ShortfallMap.decodeExact
      "按照国家有关规定履行保障残疾人就业义务"
      "达不到规定比例的，按照国家有关规定履行保障残疾人就业义务")
    (prerequisites := ["用人单位安排残疾人就业达不到规定比例"])

@[legal_model] def art33Para2ExceedModel : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 33 "2"
    "国家鼓励用人单位超过规定比例安排残疾人就业。").literalModel
    "国家鼓励用人单位超过规定比例安排残疾人就业。"
    "仅核对第 33 条第 2 款第 3 句。"
    [.art33Para2ExceedEncouragement]
@[legal_model] def art33Para2ExceedMap : LegalModel.EnumerationMapping art33Para2ExceedModel :=
  art33Para2ExceedModel.mapSingleExplicit "国家鼓励用人单位超过规定比例安排残疾人就业" [.art33Para2ExceedEncouragement]
@[norm_projection] def art33Para2ExceedProjection : LegalModel.EnumerationProjection art33Para2ExceedModel :=
  art33Para2ExceedMap.statement .permission "用人单位"
    (decode := art33Para2ExceedMap.decodeExact
      "超过规定比例安排残疾人就业（国家鼓励）"
      "国家鼓励用人单位超过规定比例安排残疾人就业")

@[legal_model] def art33Para3Model : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 33 "3"
    "残疾人就业的具体办法由国务院规定。").literalModel
    "残疾人就业的具体办法由国务院规定。"
    "仅核对第 33 条第 3 款。"
    [.art33Para3MeasuresByStateCouncil]
@[legal_model] def art33Para3Map : LegalModel.EnumerationMapping art33Para3Model :=
  art33Para3Model.mapSingleExplicit "残疾人就业的具体办法由国务院规定" [.art33Para3MeasuresByStateCouncil]
@[norm_projection] def art33Para3Projection : LegalModel.EnumerationProjection art33Para3Model :=
  art33Para3Map.statement .procedure "国务院"
    (decode := art33Para3Map.decodeExact
      "规定残疾人就业的具体办法"
      "残疾人就业的具体办法由国务院规定")

@[legal_model] def art36Para1TaxModel : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 36 "1"
    "国家对安排残疾人就业达到、超过规定比例或者集中安排残疾人就业的用人单位和从事个体经营的残疾人，依法给予税收优惠，并在生产、经营、技术、资金、物资、场地等方面给予扶持。").literalModel
    "符合条件的用人单位及个体经营残疾人依法享受税收优惠和生产经营扶持。"
    "仅核对第 36 条第 1 款第 1 句。"
    [.art36Para1TaxAndSupport]
@[legal_model] def art36Para1TaxMap : LegalModel.EnumerationMapping art36Para1TaxModel :=
  art36Para1TaxModel.mapSingleExplicit
    "国家对安排残疾人就业达到、超过规定比例或者集中安排残疾人就业的用人单位和从事个体经营的残疾人，依法给予税收优惠，并在生产、经营、技术、资金、物资、场地等方面给予扶持"
    [.art36Para1TaxAndSupport]
@[norm_projection] def art36Para1TaxProjection : LegalModel.EnumerationProjection art36Para1TaxModel :=
  art36Para1TaxMap.statement .right "安排残疾人就业达到、超过规定比例或者集中安排残疾人就业的用人单位和从事个体经营的残疾人"
    (decode := art36Para1TaxMap.decodeExact
      "依法享受税收优惠，并在生产、经营、技术、资金、物资、场地等方面获得扶持"
      "国家对安排残疾人就业达到、超过规定比例或者集中安排残疾人就业的用人单位和从事个体经营的残疾人，依法给予税收优惠，并在生产、经营、技术、资金、物资、场地等方面给予扶持")
    (prerequisites := ["用人单位安排残疾人就业达到、超过规定比例或者集中安排残疾人就业，或者残疾人从事个体经营"])

@[legal_model] def art36Para1FeeModel : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 36 "1"
    "国家对从事个体经营的残疾人，免除行政事业性收费。").literalModel
    "从事个体经营的残疾人免除行政事业性收费。"
    "仅核对第 36 条第 1 款第 2 句。"
    [.art36Para1FeeExemption]
@[legal_model] def art36Para1FeeMap : LegalModel.EnumerationMapping art36Para1FeeModel :=
  art36Para1FeeModel.mapSingleExplicit "国家对从事个体经营的残疾人，免除行政事业性收费" [.art36Para1FeeExemption]
@[norm_projection] def art36Para1FeeProjection : LegalModel.EnumerationProjection art36Para1FeeModel :=
  art36Para1FeeMap.statement .exemption "从事个体经营的残疾人"
    (decode := art36Para1FeeMap.decodeExact
      "免除行政事业性收费"
      "国家对从事个体经营的残疾人，免除行政事业性收费")
    (prerequisites := ["残疾人从事个体经营"])

@[legal_model] def art36Para2Model : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 36 "2"
    "县级以上地方人民政府及其有关部门应当确定适合残疾人生产、经营的产品、项目，优先安排残疾人福利性单位生产或者经营，并根据残疾人福利性单位的生产特点确定某些产品由其专产。").literalModel
    "县级以上地方人民政府及其有关部门优先安排适合残疾人生产经营的产品项目及专产。"
    "仅核对第 36 条第 2 款。"
    [.art36Para2DedicatedProducts]
@[legal_model] def art36Para2Map : LegalModel.EnumerationMapping art36Para2Model :=
  art36Para2Model.mapSingleExplicit
    "县级以上地方人民政府及其有关部门应当确定适合残疾人生产、经营的产品、项目，优先安排残疾人福利性单位生产或者经营，并根据残疾人福利性单位的生产特点确定某些产品由其专产"
    [.art36Para2DedicatedProducts]
@[norm_projection] def art36Para2Projection : LegalModel.EnumerationProjection art36Para2Model :=
  art36Para2Map.statement .duty "县级以上地方人民政府及其有关部门"
    (decode := art36Para2Map.decodeExact
      "确定适合残疾人生产、经营的产品、项目，优先安排残疾人福利性单位生产或者经营，并根据残疾人福利性单位的生产特点确定某些产品由其专产"
      "县级以上地方人民政府及其有关部门应当确定适合残疾人生产、经营的产品、项目，优先安排残疾人福利性单位生产或者经营，并根据残疾人福利性单位的生产特点确定某些产品由其专产")

@[legal_model] def art36Para3Model : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 36 "3"
    "政府采购，在同等条件下应当优先购买残疾人福利性单位的产品或者服务。").literalModel
    "政府采购在同等条件下优先购买残疾人福利性单位的产品或者服务。"
    "仅核对第 36 条第 3 款。"
    [.art36Para3GovProcurement]
@[legal_model] def art36Para3Map : LegalModel.EnumerationMapping art36Para3Model :=
  art36Para3Model.mapSingleExplicit "政府采购，在同等条件下应当优先购买残疾人福利性单位的产品或者服务" [.art36Para3GovProcurement]
@[norm_projection] def art36Para3Projection : LegalModel.EnumerationProjection art36Para3Model :=
  art36Para3Map.statement .duty "政府采购部门"
    (decode := art36Para3Map.decodeExact
      "在同等条件下优先购买残疾人福利性单位的产品或者服务"
      "政府采购，在同等条件下应当优先购买残疾人福利性单位的产品或者服务")
    (prerequisites := ["政府采购中残疾人福利性单位的产品或者服务与其他供应商条件同等"])

@[legal_model] def art36Para4Model : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 36 "4"
    "地方各级人民政府应当开发适合残疾人就业的公益性岗位。").literalModel
    "地方各级人民政府开发适合残疾人就业的公益性岗位。"
    "仅核对第 36 条第 4 款。"
    [.art36Para4PublicWelfarePosts]
@[legal_model] def art36Para4Map : LegalModel.EnumerationMapping art36Para4Model :=
  art36Para4Model.mapSingleExplicit "地方各级人民政府应当开发适合残疾人就业的公益性岗位" [.art36Para4PublicWelfarePosts]
@[norm_projection] def art36Para4Projection : LegalModel.EnumerationProjection art36Para4Model :=
  art36Para4Map.statement .duty "地方各级人民政府"
    (decode := art36Para4Map.decodeExact
      "开发适合残疾人就业的公益性岗位"
      "地方各级人民政府应当开发适合残疾人就业的公益性岗位")

@[legal_model] def art36Para5Model : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 36 "5"
    "对申请从事个体经营的残疾人，有关部门应当优先核发营业执照。").literalModel
    "有关部门对申请从事个体经营的残疾人优先核发营业执照。"
    "仅核对第 36 条第 5 款。"
    [.art36Para5BusinessLicensePriority]
@[legal_model] def art36Para5Map : LegalModel.EnumerationMapping art36Para5Model :=
  art36Para5Model.mapSingleExplicit "对申请从事个体经营的残疾人，有关部门应当优先核发营业执照" [.art36Para5BusinessLicensePriority]
@[norm_projection] def art36Para5Projection : LegalModel.EnumerationProjection art36Para5Model :=
  art36Para5Map.statement .duty "有关部门"
    (decode := art36Para5Map.decodeExact
      "对申请从事个体经营的残疾人优先核发营业执照"
      "对申请从事个体经营的残疾人，有关部门应当优先核发营业执照")
    (prerequisites := ["残疾人申请从事个体经营"])

@[legal_model] def art36Para6Model : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 36 "6"
    "对从事各类生产劳动的农村残疾人，有关部门应当在生产服务、技术指导、农用物资供应、农副产品购销和信贷等方面，给予帮助。").literalModel
    "有关部门对从事生产劳动的农村残疾人在生产服务与信贷等方面给予帮助。"
    "仅核对第 36 条第 6 款。"
    [.art36Para6RuralProductionHelp]
@[legal_model] def art36Para6Map : LegalModel.EnumerationMapping art36Para6Model :=
  art36Para6Model.mapSingleExplicit
    "对从事各类生产劳动的农村残疾人，有关部门应当在生产服务、技术指导、农用物资供应、农副产品购销和信贷等方面，给予帮助"
    [.art36Para6RuralProductionHelp]
@[norm_projection] def art36Para6Projection : LegalModel.EnumerationProjection art36Para6Model :=
  art36Para6Map.statement .duty "有关部门"
    (decode := art36Para6Map.decodeExact
      "对从事各类生产劳动的农村残疾人在生产服务、技术指导、农用物资供应、农副产品购销和信贷等方面给予帮助"
      "对从事各类生产劳动的农村残疾人，有关部门应当在生产服务、技术指导、农用物资供应、农副产品购销和信贷等方面，给予帮助")
    (prerequisites := ["农村残疾人从事各类生产劳动"])

@[legal_model] def art38Para1Model : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 38 "1"
    "国家保护残疾人福利性单位的财产所有权和经营自主权，其合法权益不受侵犯。").literalModel
    "国家保护残疾人福利性单位的财产所有权和经营自主权。"
    "仅核对第 38 条第 1 款。"
    [.art38Para1PropertyAutonomy]
@[legal_model] def art38Para1Map : LegalModel.EnumerationMapping art38Para1Model :=
  art38Para1Model.mapSingleExplicit "国家保护残疾人福利性单位的财产所有权和经营自主权，其合法权益不受侵犯" [.art38Para1PropertyAutonomy]
@[norm_projection] def art38Para1Projection : LegalModel.EnumerationProjection art38Para1Model :=
  art38Para1Map.statement .duty "国家"
    (decode := art38Para1Map.decodeExact
      "保护残疾人福利性单位的财产所有权和经营自主权，其合法权益不受侵犯"
      "国家保护残疾人福利性单位的财产所有权和经营自主权，其合法权益不受侵犯")

@[legal_model] def art38Para2Model : LegalModel (List ParticipationClause) :=
  breach.reading.source.literalModel
    "在职工招用、转正、晋级、职称评定、劳动报酬、生活福利、休息休假、社会保险等方面不得歧视残疾人。"
    "仅核对第 38 条第 2 款。"
    [.art38Para2AntiDiscrimination]
@[legal_model] def art38Para2Map : LegalModel.EnumerationMapping art38Para2Model :=
  art38Para2Model.mapSingleExplicit
    "在职工的招用、转正、晋级、职称评定、劳动报酬、生活福利、休息休假、社会保险等方面，不得歧视残疾人"
    [.art38Para2AntiDiscrimination]
@[norm_projection] def art38Para2Projection : LegalModel.EnumerationProjection art38Para2Model :=
  art38Para2Map.statement .prohibition "任何单位"
    (decode := art38Para2Map.decodeExact
      "在职工的招用、转正、晋级、职称评定、劳动报酬、生活福利、休息休假、社会保险等方面歧视残疾人"
      "在职工的招用、转正、晋级、职称评定、劳动报酬、生活福利、休息休假、社会保险等方面，不得歧视残疾人")

@[legal_model] def art38Para3Model : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 38 "3"
    "残疾职工所在单位应当根据残疾职工的特点，提供适当的劳动条件和劳动保护，并根据实际需要对劳动场所、劳动设备和生活设施进行改造。").literalModel
    "残疾职工所在单位提供适当劳动条件保护并根据需要进行设施改造。"
    "仅核对第 38 条第 3 款。"
    [.art38Para3WorkplaceAccommodation]
@[legal_model] def art38Para3Map : LegalModel.EnumerationMapping art38Para3Model :=
  art38Para3Model.mapSingleExplicit
    "残疾职工所在单位应当根据残疾职工的特点，提供适当的劳动条件和劳动保护，并根据实际需要对劳动场所、劳动设备和生活设施进行改造"
    [.art38Para3WorkplaceAccommodation]
@[norm_projection] def art38Para3Projection : LegalModel.EnumerationProjection art38Para3Model :=
  art38Para3Map.statement .duty "残疾职工所在单位"
    (decode := art38Para3Map.decodeExact
      "根据残疾职工的特点，提供适当的劳动条件和劳动保护，并根据实际需要对劳动场所、劳动设备和生活设施进行改造"
      "残疾职工所在单位应当根据残疾职工的特点，提供适当的劳动条件和劳动保护，并根据实际需要对劳动场所、劳动设备和生活设施进行改造")

@[legal_model] def art38Para4Model : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 38 "4"
    "国家采取措施，保障盲人保健和医疗按摩人员从业的合法权益。").literalModel
    "国家采取措施保障盲人保健和医疗按摩人员从业的合法权益。"
    "仅核对第 38 条第 4 款。"
    [.art38Para4BlindMassageProtection]
@[legal_model] def art38Para4Map : LegalModel.EnumerationMapping art38Para4Model :=
  art38Para4Model.mapSingleExplicit "国家采取措施，保障盲人保健和医疗按摩人员从业的合法权益" [.art38Para4BlindMassageProtection]
@[norm_projection] def art38Para4Projection : LegalModel.EnumerationProjection art38Para4Model :=
  art38Para4Map.statement .duty "国家"
    (decode := art38Para4Map.decodeExact
      "采取措施，保障盲人保健和医疗按摩人员从业的合法权益"
      "国家采取措施，保障盲人保健和医疗按摩人员从业的合法权益")

@[legal_model] def art54Para1Model : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 54 "1"
    "国家采取措施，为残疾人信息交流无障碍创造条件。").literalModel
    "国家采取措施为残疾人信息交流无障碍创造条件。"
    "仅核对第 54 条第 1 款。"
    [.art54Para1AccessibleInfo]
@[legal_model] def art54Para1Map : LegalModel.EnumerationMapping art54Para1Model :=
  art54Para1Model.mapSingleExplicit "国家采取措施，为残疾人信息交流无障碍创造条件" [.art54Para1AccessibleInfo]
@[norm_projection] def art54Para1Projection : LegalModel.EnumerationProjection art54Para1Model :=
  art54Para1Map.statement .purpose "国家"
    (decode := art54Para1Map.decodeExact
      "采取措施，为残疾人信息交流无障碍创造条件"
      "国家采取措施，为残疾人信息交流无障碍创造条件")

@[legal_model] def art54Para2Model : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 54 "2"
    "各级人民政府和有关部门应当采取措施，为残疾人获取公共信息提供便利。").literalModel
    "各级人民政府和有关部门采取措施为残疾人获取公共信息提供便利。"
    "仅核对第 54 条第 2 款。"
    [.art54Para2PublicInfoAccess]
@[legal_model] def art54Para2Map : LegalModel.EnumerationMapping art54Para2Model :=
  art54Para2Model.mapSingleExplicit "各级人民政府和有关部门应当采取措施，为残疾人获取公共信息提供便利" [.art54Para2PublicInfoAccess]
@[norm_projection] def art54Para2Projection : LegalModel.EnumerationProjection art54Para2Model :=
  art54Para2Map.statement .duty "各级人民政府和有关部门"
    (decode := art54Para2Map.decodeExact
      "采取措施，为残疾人获取公共信息提供便利"
      "各级人民政府和有关部门应当采取措施，为残疾人获取公共信息提供便利")

@[legal_model] def art54Para3Model : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 54 "3"
    "国家和社会研制、开发适合残疾人使用的信息交流技术和产品。").literalModel
    "国家和社会研制、开发适合残疾人使用的信息交流技术和产品。"
    "仅核对第 54 条第 3 款。"
    [.art54Para3TechProducts]
@[legal_model] def art54Para3Map : LegalModel.EnumerationMapping art54Para3Model :=
  art54Para3Model.mapSingleExplicit "国家和社会研制、开发适合残疾人使用的信息交流技术和产品" [.art54Para3TechProducts]
@[norm_projection] def art54Para3Projection : LegalModel.EnumerationProjection art54Para3Model :=
  art54Para3Map.statement .purpose "国家和社会"
    (decode := art54Para3Map.decodeExact
      "研制、开发适合残疾人使用的信息交流技术和产品"
      "国家和社会研制、开发适合残疾人使用的信息交流技术和产品")

@[legal_model] def art54Para4Model : LegalModel (List ParticipationClause) :=
  examAccess.reading.source.literalModel
    "国家举办的列明三类考试有盲人参加时须提供盲文试卷、电子试卷或专门人员协助。"
    "仅核对第 54 条第 4 款。"
    [.art54Para4BlindExamSupport]
@[legal_model] def art54Para4Map : LegalModel.EnumerationMapping art54Para4Model :=
  art54Para4Model.mapSingleExplicit
    "国家举办的各类升学考试、职业资格考试和任职考试，有盲人参加的，应当为盲人提供盲文试卷、电子试卷或者由专门的工作人员予以协助"
    [.art54Para4BlindExamSupport]
@[norm_projection] def art54Para4Projection : LegalModel.EnumerationProjection art54Para4Model :=
  art54Para4Map.statement .duty "国家举办的各类升学考试、职业资格考试和任职考试的组织单位"
    (decode := art54Para4Map.decodeExact
      "为盲人提供盲文试卷、电子试卷或者由专门的工作人员予以协助"
      "国家举办的各类升学考试、职业资格考试和任职考试，有盲人参加的，应当为盲人提供盲文试卷、电子试卷或者由专门的工作人员予以协助")
    (prerequisites := ["有盲人参加考试"])

@[legal_model] def art56Para1Model : LegalModel (List ParticipationClause) :=
  ballot.reading.source.literalModel
    "组织选举的部门为残疾人参加选举提供便利，有条件的为盲人提供盲文选票。"
    "仅核对第 56 条第 1 款。"
    [.art56Para1ElectionFacilitation]
@[legal_model] def art56Para1Map : LegalModel.EnumerationMapping art56Para1Model :=
  art56Para1Model.mapSingleExplicit
    "组织选举的部门应当为残疾人参加选举提供便利；有条件的，应当为盲人提供盲文选票"
    [.art56Para1ElectionFacilitation]
@[norm_projection] def art56Para1Projection : LegalModel.EnumerationProjection art56Para1Model :=
  art56Para1Map.statement .duty "组织选举的部门"
    (decode := art56Para1Map.decodeExact
      "为残疾人参加选举提供便利；有条件的，应当为盲人提供盲文选票"
      "组织选举的部门应当为残疾人参加选举提供便利；有条件的，应当为盲人提供盲文选票")

@[legal_model] def art64Para1OrderModel : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 64 "1"
    "违反本法规定，在职工的招用等方面歧视残疾人的，由有关主管部门责令改正；").literalModel
    "在职工招用等方面歧视残疾人的由有关主管部门责令改正。"
    "仅核对第 64 条第 1 款第 1 分句。"
    [.art64Para1CorrectionOrder]
@[legal_model] def art64Para1OrderMap : LegalModel.EnumerationMapping art64Para1OrderModel :=
  art64Para1OrderModel.mapSingleExplicit "违反本法规定，在职工的招用等方面歧视残疾人的，由有关主管部门责令改正" [.art64Para1CorrectionOrder]
@[norm_projection] def art64Para1OrderProjection : LegalModel.EnumerationProjection art64Para1OrderModel :=
  art64Para1OrderMap.statement .penalty "有关主管部门"
    (decode := art64Para1OrderMap.decodeExact
      "责令改正"
      "违反本法规定，在职工的招用等方面歧视残疾人的，由有关主管部门责令改正")
    (prerequisites := ["违反本法规定，在职工的招用等方面歧视残疾人"])

@[legal_model] def art64Para1SuitModel : LegalModel (List ParticipationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 64 "1"
    "残疾人劳动者可以依法向人民法院提起诉讼。").literalModel
    "受到歧视的残疾人劳动者可以依法向人民法院提起诉讼。"
    "仅核对第 64 条第 1 款第 2 分句。"
    [.art64Para1WorkerLawsuit]
@[legal_model] def art64Para1SuitMap : LegalModel.EnumerationMapping art64Para1SuitModel :=
  art64Para1SuitModel.mapSingleExplicit "残疾人劳动者可以依法向人民法院提起诉讼" [.art64Para1WorkerLawsuit]
@[norm_projection] def art64Para1SuitProjection : LegalModel.EnumerationProjection art64Para1SuitModel :=
  art64Para1SuitMap.statement .right "残疾人劳动者"
    (decode := art64Para1SuitMap.decodeExact
      "可以依法向人民法院提起诉讼"
      "残疾人劳动者可以依法向人民法院提起诉讼")
    (prerequisites := ["在职工的招用等方面受到歧视"])

end CnLaw.Semantics.Social.DisabilitySafeguards.Participation
