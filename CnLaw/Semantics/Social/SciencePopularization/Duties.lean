import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国科学技术普及法》科普活动和公共资源
2024-12-25 修订施行。科技部公布文本 https://most.gov.cn/xxgk/xinxifenlei/fdzdgknr/fgzc/flfg/202412/t20241226_192778.html
第20、22、40条区分学校、机构和个人，第35、36条查内容与处置，
第44、46、47、51条查预算、场馆、资源和项目。各取相关分句。
同一事项的冲突证据在相应事实记未定。条件否定只说明该条件不成立。
-/
namespace CnLaw.Semantics.SciencePopularization
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.LocalOrgans

/-- 只在主体或对象已核属本条时评价其履行或适用情况。 -/
@[legal_model] def withinScope (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

@[legal_auxiliary "展开三值析取的成立条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model] def university : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ 20 "2"
       "高等学校应当发挥科教资源优势，开设科技相关通识课程，开展科研诚信和科技伦理教育，把科普纳入社会服务职能，提供必要保障。"
     methods := [.literal]
     conclusion := "核对通识课程、两方面教育、纳入职能与必要保障，不能用开课代替其余事项。"
     scopeNote := "只核高校的这五项，不据此评价发挥优势的程度。"
     externalFacts := ["高校身份及各项履行事实。"] },
   fun school course integrity ethics service support =>
     withinScope school (course.and (integrity.and (ethics.and (service.and support))))⟩

theorem university_iff (s c i e f b : FactStatus) :
    university.expected s c i e f b = .established ↔
      s = .established ∧ c = .established ∧ i = .established ∧ e = .established ∧
      f = .established ∧ b = .established := by
  cases s <;> simp [university, withinScope, FactStatus.and_eq_established_iff]

/-- 研发机构、高校与职业学校的资格分别取证，允许身份重合。 -/
@[legal_model, legal_non_action] inductive Institution where
  | research
  | university
  | vocational
  deriving DecidableEq

@[legal_model] def organizers : LegalModel (List Institution) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ 22 "1"
       "科学研究和技术开发机构、高等学校应当支持和组织科学技术人员、教师开展科普活动，"
     methods := [.literal]
     conclusion := "两类机构各负支持和组织义务。"
     scopeNote := "只列义务主体，人员是活动参加者。"
     externalFacts := ["按法定类别核定机构身份。"] },
   [.research, .university]⟩

@[legal_model] def organizerTerms : LegalModel.EnumerationMapping organizers :=
  { entries := [("科学研究和技术开发机构", [.research]), ("高等学校", [.university])] }

/-- 首项核支持和组织是否均已履行，次项只核设置专职岗位和专门场所的许可条件。 -/
@[legal_model] def organization : LegalModel ((Institution → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ 22 "1"
       "科学研究和技术开发机构、高等学校应当支持和组织科学技术人员、教师开展科普活动，有条件的可以设置专职科普岗位和专门科普场所，"
     methods := [.literal]
     conclusion := "有条件修饰可以设置的事项，不限制支持和组织义务。"
     scopeNote := "支持和组织均针对科学技术人员、教师开展科普活动。未设置不推定失职。"
     externalFacts := ["主体资格、支持、组织、设置条件。"] },
   fun q support organize capacity =>
     let eligible := organizers.expected.foldr (fun i acc => (q i).or acc) .negated
     (withinScope eligible (support.and organize), withinScope eligible capacity)⟩

theorem organization_iff (q : Institution → FactStatus) (s o c : FactStatus) :
    (organization.expected q s o c).1 = .established ↔
      (q .research = .established ∨ q .university = .established) ∧
      s = .established ∧ o = .established := by
  simp [organization, organizers, withinScope, either]
  split <;> simp_all [FactStatus.and_eq_established_iff]

theorem capacity_only_for_setting (q : Institution → FactStatus)
    (h : q .university = .established) (c : FactStatus) :
    organization.expected q .established .negated c = (.negated, c) := by
  simp [organization, organizers, withinScope, either, h, FactStatus.and]

/-- 第40条第1款的两种身份可以兼具。 -/
@[legal_model, legal_non_action] inductive Participant where
  | scientist
  | teacher
  deriving DecidableEq

@[legal_model] def participants : LegalModel (List Participant) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ 40 "1"
       "科学技术人员和教师应当发挥自身优势和专长，积极参与和支持科普活动。"
     methods := [.literal]
     conclusion := "任一身份即负义务，参与和支持并列。"
     scopeNote := "只查积极参与和支持，不评价专长发挥程度。"
     externalFacts := ["科技人员、教师身份及两项履行事实。"] },
   [.scientist, .teacher]⟩

@[legal_model] def participantTerms : LegalModel.EnumerationMapping participants :=
  { entries := [("科学技术人员", [.scientist]), ("教师", [.teacher])] }

@[legal_model] def participation :
    LegalModel ((Participant → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨participants.reading, fun q joinIn support =>
    withinScope (participants.expected.foldr (fun i acc => (q i).or acc) .negated)
      (joinIn.and support)⟩

@[legal_model] def encouragement : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ 40 "3"
       "鼓励和支持老年科学技术人员积极参与科普工作。"
     methods := [.literal]
     conclusion := "年龄与科技人员身份共同限定鼓励和支持的对象。"
     scopeNote := "只核鼓励范围，不设年龄线。"
     externalFacts := ["科技人员身份与老年资格。"] },
   fun scientist senior => scientist.and senior⟩

theorem participation_iff (q : Participant → FactStatus) (j s : FactStatus) :
    participation.expected q j s = .established ↔
      (q .scientist = .established ∨ q .teacher = .established) ∧ j = .established ∧ s = .established := by
  simp [participation, participants, withinScope, either]
  split <;> simp_all [FactStatus.and_eq_established_iff]

theorem senior_still_obliged (t s : FactStatus) :
    encouragement.expected .established .established = .established ∧
    participation.expected (fun | .scientist => .established | .teacher => t) .negated s = .negated := by
  cases t <;> cases s <;> decide

/-! ## 内容与处置。内容不合要求不直接推出主管部门或网络服务提供者已触发义务。 -/

@[legal_model, legal_non_action] inductive Content where
  | product
  | service
  | information
  deriving DecidableEq

@[legal_model] def contents : LegalModel (List Content) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ 35 "1"
       "组织和个人提供的科普产品和服务、发布的科普信息应当具有合法性、科学性，不得有虚假错误的内容。"
     methods := [.literal]
     conclusion := "提供与发布各限定相应对象。"
     scopeNote := "逐件核对组织或个人的科普内容。"
     externalFacts := ["产品、服务的提供和信息的发布。"] },
   [.product, .service, .information]⟩

@[legal_model] def contentTerms : LegalModel.EnumerationMapping contents :=
  { entries := [("科普产品", [.product]), ("服务", [.service]), ("科普信息", [.information])] }

@[legal_model] def quality :
    LegalModel ((Content → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ contents.reading with
     conclusion := "合法性与科学性须兼具，另须无虚假错误内容。"
     externalFacts := ["对象是否落入相应提供或发布范围、合法性、科学性、有无虚假错误。"] },
   fun q lawful scientific falseContent =>
     withinScope (contents.expected.foldr (fun i acc => (q i).or acc) .negated)
       (lawful.and (scientific.and falseContent.not))⟩

theorem quality_iff (q : Content → FactStatus) (l s f : FactStatus) :
    quality.expected q l s f = .established ↔
      (q .product = .established ∨ q .service = .established ∨ q .information = .established) ∧
      l = .established ∧ s = .established ∧ f = .negated := by
  have neg : f.not = .established ↔ f = .negated := by cases f <;> decide
  simp [quality, contents, withinScope, either]
  split <;> simp_all [FactStatus.and_eq_established_iff]

/-- 首项仅核信息是否达到处置条件，次项核职责内部门是否须及时澄清和纠正。 -/
@[legal_model] def clarification : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ 36 "1"
       "对传播范围广、社会危害大的虚假错误信息，科学技术或者有关主管部门应当按照职责分工及时予以澄清和纠正。"
     methods := [.literal]
     conclusion := "传播广和危害大并列，具体部门还须在职责分工内。"
     scopeNote := "不量化及时，不指定唯一机关。"
     externalFacts := ["虚假错误、传播范围、社会危害、是否为负有相应职责的科学技术或者有关主管部门。"] },
   fun falseInfo wide harmful competent =>
     let trigger := falseInfo.and (wide.and harmful)
     (trigger, withinScope competent trigger)⟩

@[legal_model] def containment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ 36 "2"
       "网络服务提供者发现用户传播虚假错误信息的，应当立即采取处置措施，防止信息扩散。"
     methods := [.literal]
     conclusion := "发现针对用户传播虚假错误信息这一完整事实，触发立即处置义务。"
     scopeNote := "不指定措施种类，不以主管部门先行澄清为前提。"
     externalFacts := ["提供者身份、是否发现用户传播虚假错误信息。"] },
   fun provider discovery => withinScope provider discovery⟩

theorem clarification_iff (f w h c : FactStatus) :
    (clarification.expected f w h c).2 = .established ↔
      c = .established ∧ f = .established ∧ w = .established ∧ h = .established := by
  cases c <;> simp [clarification, withinScope, FactStatus.and_eq_established_iff]

theorem discovery_without_wide_spread (h : FactStatus) :
    clarification.expected .established .negated h .established = (.negated, .negated) ∧
    containment.expected .established .established = .established := by
  cases h <;> decide

theorem distinct_evidence (c d : FactStatus) (hc : c ≠ .established) :
    clarification.expected .established .established .established c =
      (.established, .undetermined) ∧
    containment.expected c d = .undetermined ∧
    containment.expected .established .undetermined = .undetermined := by
  simp [clarification, containment, withinScope, hc, FactStatus.and]

/-! ## 经费和设施 -/

@[legal_model, legal_non_action] inductive Government where
  | central
  | local
  deriving DecidableEq

@[legal_model] def governments : LegalModel (List Government) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ 44 "1"
       "各级人民政府应当将科普经费列入本级预算，"
     methods := [.literal]
     conclusion := "各级包括中央和地方，本级分别核算。"
     scopeNote := "只核预算列入，不核经费增幅。"
     externalFacts := ["具体政府身份及预算归属。"] },
   [.central, .local]⟩

@[legal_model] def governmentTerms : LegalModel.EnumerationMapping governments :=
  { entries := [("各级人民政府", [.central, .local])] }

@[legal_model, legal_organization_use] def governmentRefs : OrganizationReferences governmentTerms :=
  ⟨fun
    | .central => some (.organization OrganizationAuthority.stateCouncilOrgId)
    | .local => some (.organizationType localGovernmentType)⟩

@[legal_model] def budget : LegalModel ((Government → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ governments.reading with conclusion := "同一政府的中央与地方身份互斥，须核清后再查本级列支。" },
   fun q listed =>
     match governments.expected.map q with
     | [.established, .established] => .undetermined
     | [.established, _] | [_, .established] => listed
     | _ => .undetermined⟩

@[legal_model] def department : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ 44 "2"
       "各级人民政府有关部门应当根据需要安排经费支持科普工作。"
     methods := [.literal]
     conclusion := "另查有关部门有需要却未安排支持经费的情形。"
     scopeNote := "不以部门安排替代政府列入本级预算。"
     externalFacts := ["有关部门资格、经费需要、是否已安排。"] },
   fun relevant need arranged => withinScope relevant (need.and arranged.not)⟩

theorem funding_separate (listed : FactStatus) (n a : FactStatus) :
    budget.expected (fun g => match g with
      | .central => .negated
      | .local => .established) listed = listed ∧
    (department.expected .established n a = .established ↔
      n = .established ∧ a = .negated) := by
  cases n <;> cases a <;> exact ⟨rfl, by decide⟩

theorem conflicting_levels (l : FactStatus) :
    budget.expected (fun _ => .established) l = .undetermined := by rfl

/-- 第46条第1款分别查建设支持与运营绩效评估对象，不把符合建设规划移作评估条件。 -/
@[legal_model] def assessment : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ 46 "1"
       "各级人民政府应当对符合规划的科普场馆、设施建设给予支持，开展财政性资金资助的科普场馆运营绩效评估，"
     methods := [.literal]
     conclusion := "两项输出分别核建设支持和运营绩效评估的对象条件。"
     scopeNote := "由各级人民政府履行。按科普场馆或设施建设、受资助科普场馆分别取证。"
     externalFacts := ["是否属于科普场馆或设施建设、是否符合规划、是否为科普场馆、是否受财政性资金资助。"] },
   fun construction planned isVenue funded =>
     (construction.and planned, isVenue.and funded)⟩

@[legal_model, legal_non_action] inductive YouthRate where
  | free
  | preferential
  deriving DecidableEq

@[legal_model] def rates : LegalModel (List YouthRate) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ 46 "2"
       "对青少年实行免费或者优惠，"
     methods := [.literal]
     conclusion := "任一待遇可满足青少年票价要求。"
     scopeNote := "仅政府投资建设的科普场馆，不设具体折扣。"
     externalFacts := ["是否实际免费或优惠。"] },
   [.free, .preferential]⟩

@[legal_model] def rateTerms : LegalModel.EnumerationMapping rates :=
  { entries := [("免费", [.free]), ("优惠", [.preferential])] }

/-- 分开核人员、开放和青少年待遇的合取，以及有无擅自改作他用。 -/
@[legal_model] def venue : LegalModel (FactStatus → FactStatus → FactStatus → (YouthRate → FactStatus) → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ 46 "2"
       "政府投资建设的科普场馆，应当配备必要的专职人员，常年向公众开放，对青少年实行免费或者优惠，并不得擅自改为他用；"
     methods := [.literal]
     conclusion := "人员、常年开放、青少年待遇三项均须满足，另查擅自改用。"
     scopeNote := "不推定公众一律免费，不计算责任后果。"
     externalFacts := ["政府投资建设的科普场馆、必要专职人员、常年向公众开放、青少年待遇、是否实际改用及该改用是否擅自。"] },
   fun built staff yearRound price changed unauthorized =>
     let youth := rates.expected.foldr (fun r acc => (price r).or acc) .negated
     (withinScope built (staff.and (yearRound.and youth)),
      withinScope built (match changed, unauthorized with
       | .negated, .established => .undetermined
       | _, _ => changed.and unauthorized))⟩

@[legal_model] def subsidy : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ 46 "2"
       "经费困难的，政府可以根据需要予以补贴，使其正常运行。"
     methods := [.literal]
     conclusion := "承接同款场馆范围，经费困难时按需可补贴。"
     scopeNote := "仅核补贴依据，不推导必然给付。"
     supporting := [⟨venue.reading.source, .relatedProvision, "同款前句限定场馆范围。"⟩]
     externalFacts := ["政府投资建设的科普场馆、经费困难、补贴需要。"] },
   fun built hardship need => withinScope built (hardship.and need)⟩

theorem access_iff (b s y c u : FactStatus) (p : YouthRate → FactStatus) :
    (venue.expected b s y p c u).1 = .established ↔
      b = .established ∧ s = .established ∧ y = .established ∧
      (p .free = .established ∨ p .preferential = .established) := by
  cases b <;> simp [venue, withinScope, rates, FactStatus.and_eq_established_iff, either]

/-- 已改用时区分擅自性待核与已否定。未改用却报擅自改用，证据矛盾。 -/
theorem authorization_pending (s y : FactStatus) (p : YouthRate → FactStatus) :
    (venue.expected .established s y p .established .undetermined).2 = .undetermined ∧
    (venue.expected .established s y p .established .negated).2 = .negated ∧
    (venue.expected .established s y p .negated .established).2 = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem subsidy_iff (b h n : FactStatus) :
    subsidy.expected b h n = .established ↔
      b = .established ∧ h = .established ∧ n = .established := by
  cases b <;> simp [subsidy, withinScope, FactStatus.and_eq_established_iff]

theorem aid_does_not_waive (p : YouthRate → FactStatus) (s : FactStatus) :
    subsidy.expected .established .established .established = .established ∧
    venue.expected .established s .negated p .established .established =
      (.negated, .established) := by
  cases s <;> exact ⟨rfl, rfl⟩

theorem funding_is_not_construction (plan s y c u : FactStatus) (p : YouthRate → FactStatus) :
    (assessment.expected .established plan .established .established).2 = .established ∧
    venue.expected .undetermined s y p c u = (.undetermined, .undetermined) := by
  exact ⟨rfl, rfl⟩

@[legal_model] def resourceBodies : LegalModel (List Institution) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ 47 "2"
       "利用财政性资金设立的科学研究和技术开发机构、高等学校、职业学校，有条件的应当向公众开放科技基础设施和科技资源，"
     methods := [.literal]
     conclusion := "三类机构均受财政性资金设立与有条件两项限制。"
     scopeNote := "仅核向公众开放两类资源的义务。"
     externalFacts := ["机构身份、设立资金和开放条件。"] },
   [.research, .university, .vocational]⟩

@[legal_model] def resourceTerms : LegalModel.EnumerationMapping resourceBodies :=
  { entries := [("科学研究和技术开发机构", [.research]), ("高等学校", [.university]),
                ("职业学校", [.vocational])] }

@[legal_model] def resources :
    LegalModel ((Institution → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨resourceBodies.reading, fun q publicFunds capacity =>
    withinScope (resourceBodies.expected.foldr (fun i acc => (q i).or acc) .negated)
      (publicFunds.and capacity)⟩

theorem resources_iff (q : Institution → FactStatus) (f c : FactStatus) :
    resources.expected q f c = .established ↔
      (q .research = .established ∨ q .university = .established ∨ q .vocational = .established) ∧
      f = .established ∧ c = .established := by
  simp [resources, resourceBodies, withinScope, either]
  split <;> simp_all [FactStatus.and_eq_established_iff]

theorem vocational_only (f c : FactStatus) :
    let q : Institution → FactStatus := fun
      | .vocational => .established
      | _ => .negated
    resources.expected q f c = f.and c ∧
    organization.expected q .established .established c = (.undetermined, .undetermined) := by
  exact ⟨rfl, rfl⟩

@[legal_model] def project : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ 51 "1"
       "利用财政性资金设立科学技术计划项目，除涉密项目外，应当结合任务需求，合理设置科普工作任务，"
     methods := [.literal]
     conclusion := "涉密是例外，任务需求影响如何合理设置。"
     scopeNote := "只判断是否应设置，不据例外推导禁止科普。"
     externalFacts := ["科技计划项目身份、利用财政性资金设立、是否涉密。"] },
   fun program publicFunds classified => withinScope program (publicFunds.and classified.not)⟩

theorem project_iff (p f c : FactStatus) :
    project.expected p f c = .established ↔
      p = .established ∧ f = .established ∧ c = .negated := by
  cases p <;> cases f <;> cases c <;> decide

theorem secrecy_boundary (p : FactStatus) :
    project.expected .established .established .undetermined = .undetermined ∧
    project.expected .established p .established = .negated := by
  cases p <;> decide

example : assessment.expected .established .negated .established .established =
    (.negated, .established) := by decide

example : assessment.expected .established .established .negated .established =
    (.established, .negated) := by decide

example : venue.expected .established .established .established
    (fun | .free => .negated | .preferential => .established) .established .undetermined =
    (.established, .undetermined) := by decide

-- 回归核对条款位置，防止相邻条号或同条不同款错接。
example :
    [university.reading.source, organizers.reading.source, organization.reading.source,
     participants.reading.source, encouragement.reading.source, contents.reading.source,
     clarification.reading.source, containment.reading.source, governments.reading.source,
     department.reading.source, assessment.reading.source, rates.reading.source,
     venue.reading.source, subsidy.reading.source, resourceBodies.reading.source,
     project.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(20,"2"), (22,"1"), (22,"1"), (40,"1"), (40,"3"), (35,"1"), (36,"1"), (36,"2"),
     (44,"1"), (44,"2"), (46,"1"), (46,"2"), (46,"2"), (46,"2"), (47,"2"), (51,"1")] := by
  rfl

example : governmentRefs.referent .central =
    some (.organization OrganizationAuthority.stateCouncilOrgId) ∧
    governmentRefs.referent .local = some (.organizationType localGovernmentType) := by
  exact ⟨rfl, rfl⟩

/-! ## NormVerify 逐条原文—规则机器对照投影（第20、22、35、36、40、44、46、47、51条） -/

/-- 第20条第1款各级各类学校及其他教育机构科普教育义务。 -/
@[legal_model, legal_non_action] inductive Art20p1Duty where
  | schoolQualityEducationSciencePop
  deriving DecidableEq, Repr

@[legal_model] def art20p1Scope : LegalModel (List Art20p1Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_017", "2024-12-25"⟩ (.ordinary 20) "1"
    "各级各类学校及其他教育机构，应当把科普作为素质教育的重要内容，加强科学教育，提升师生科学文化素质，支持和组织师生开展多种形式的科普活动。").literalModel
    "各级各类学校及其他教育机构应当把科普作为素质教育重要内容并组织开展科普活动。"
    "对应第20条第1款。"
    [.schoolQualityEducationSciencePop]

@[legal_model] def art20p1Mapping : LegalModel.EnumerationMapping art20p1Scope :=
  art20p1Scope.mapSingle
    "各级各类学校及其他教育机构，应当把科普作为素质教育的重要内容，加强科学教育，提升师生科学文化素质，支持和组织师生开展多种形式的科普活动"

@[norm_projection] def art20p1Projection : LegalModel.EnumerationProjection art20p1Scope :=
  art20p1Mapping.statement .duty "各级各类学校及其他教育机构"
    (decode := art20p1Mapping.decodeWrapped "各级各类学校及其他教育机构，应当")

/-- 第20条第2款高等学校科普与科研诚信伦理教育义务。 -/
@[legal_model, legal_non_action] inductive Art20p2Duty where
  | universitySciencePopAndEthics
  deriving DecidableEq, Repr

@[legal_model] def art20p2Scope : LegalModel (List Art20p2Duty) :=
  ⟨university.reading, [.universitySciencePopAndEthics]⟩

@[legal_model] def art20p2Mapping : LegalModel.EnumerationMapping art20p2Scope :=
  art20p2Scope.mapSingle
    "高等学校应当发挥科教资源优势，开设科技相关通识课程，开展科研诚信和科技伦理教育，把科普纳入社会服务职能，提供必要保障"

@[norm_projection] def art20p2Projection : LegalModel.EnumerationProjection art20p2Scope :=
  art20p2Mapping.statement .duty "高等学校"
    (decode := art20p2Mapping.decodeWrapped "高等学校应当")

/-- 第20条第3款中小学校与特殊教育学校科学教育义务。 -/
@[legal_model, legal_non_action] inductive Art20p3Duty where
  | primarySecondaryScienceEducation
  deriving DecidableEq, Repr

@[legal_model] def art20p3Scope : LegalModel (List Art20p3Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_017", "2024-12-25"⟩ (.ordinary 20) "3"
    "中小学校、特殊教育学校应当利用校内、校外资源，提高科学教育质量，完善科学教育课程和实践活动，激发学生对科学的兴趣，培养科学思维、创新意识和创新能力。").literalModel
    "中小学校与特殊教育学校应当利用校内外资源提高科学教育质量并培养创新能力。"
    "对应第20条第3款。"
    [.primarySecondaryScienceEducation]

@[legal_model] def art20p3Mapping : LegalModel.EnumerationMapping art20p3Scope :=
  art20p3Scope.mapSingle
    "中小学校、特殊教育学校应当利用校内、校外资源，提高科学教育质量，完善科学教育课程和实践活动，激发学生对科学的兴趣，培养科学思维、创新意识和创新能力"

@[norm_projection] def art20p3Projection : LegalModel.EnumerationProjection art20p3Scope :=
  art20p3Mapping.statement .duty "中小学校、特殊教育学校"
    (decode := art20p3Mapping.decodeWrapped "中小学校、特殊教育学校应当")

/-- 第20条第4款学前教育机构科学启蒙教育义务。 -/
@[legal_model, legal_non_action] inductive Art20p4Duty where
  | preschoolScienceEnlightenment
  deriving DecidableEq, Repr

@[legal_model] def art20p4Scope : LegalModel (List Art20p4Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_017", "2024-12-25"⟩ (.ordinary 20) "4"
    "学前教育机构应当根据学前儿童年龄特点和身心发展规律，加强科学启蒙教育，培育、保护好奇心和探索意识。").literalModel
    "学前教育机构应当根据学前儿童年龄特点和身心发展规律加强科学启蒙教育。"
    "对应第20条第4款。"
    [.preschoolScienceEnlightenment]

@[legal_model] def art20p4Mapping : LegalModel.EnumerationMapping art20p4Scope :=
  art20p4Scope.mapSingle
    "学前教育机构应当根据学前儿童年龄特点和身心发展规律，加强科学启蒙教育，培育、保护好奇心和探索意识"

@[norm_projection] def art20p4Projection : LegalModel.EnumerationProjection art20p4Scope :=
  art20p4Mapping.statement .duty "学前教育机构"
    (decode := art20p4Mapping.decodeWrapped "学前教育机构应当")

/-- 第22条科研机构与高校支持和组织开展科普活动并保障运行义务。 -/
@[legal_model, legal_non_action] inductive Art22Duty where
  | supportOrganizeAndIntegrateSciencePop
  deriving DecidableEq, Repr

@[legal_model] def art22DutyScope : LegalModel (List Art22Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_017", "2024-12-25"⟩ (.ordinary 22) "1"
    "科学研究和技术开发机构、高等学校应当支持和组织科学技术人员、教师开展科普活动，有条件的可以设置专职科普岗位和专门科普场所，使科普成为机构运行的重要内容，为开展科普活动提供必要的支持和保障，促进科技研发、科技成果转化与科普紧密结合。").literalModel
    "科研机构与高等学校应当支持和组织科技人员与教师开展科普活动并提供必要保障。"
    "对应第22条整款主职责抽取记录。"
    [.supportOrganizeAndIntegrateSciencePop]

@[legal_model] def art22DutyMapping : LegalModel.EnumerationMapping art22DutyScope :=
  art22DutyScope.mapSingle
    "科学研究和技术开发机构、高等学校应当支持和组织科学技术人员、教师开展科普活动，有条件的可以设置专职科普岗位和专门科普场所，使科普成为机构运行的重要内容，为开展科普活动提供必要的支持和保障，促进科技研发、科技成果转化与科普紧密结合"

@[norm_projection] def art22DutyProjection : LegalModel.EnumerationProjection art22DutyScope :=
  art22DutyMapping.statement .duty "科学研究和技术开发机构、高等学校"
    (decode := art22DutyMapping.decodeExact
      "支持和组织科学技术人员、教师开展科普活动，使科普成为机构运行的重要内容，为开展科普活动提供必要的支持和保障，促进科技研发、科技成果转化与科普紧密结合"
      "科学研究和技术开发机构、高等学校应当支持和组织科学技术人员、教师开展科普活动，有条件的可以设置专职科普岗位和专门科普场所，使科普成为机构运行的重要内容，为开展科普活动提供必要的支持和保障，促进科技研发、科技成果转化与科普紧密结合")

/-- 第22条有条件设置专职科普岗位和专门科普场所许可。 -/
@[legal_model, legal_non_action] inductive Art22FacilityPerm where
  | establishDedicatedPostsAndVenues
  deriving DecidableEq, Repr

@[legal_model] def art22FacilityScope : LegalModel (List Art22FacilityPerm) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_017", "2024-12-25"⟩ (.ordinary 22) "1"
    "有条件的可以设置专职科普岗位和专门科普场所").literalModel
    "有条件的科研机构和高等学校可以设置专职科普岗位和专门科普场所。"
    "对应第22条许可分句。"
    [.establishDedicatedPostsAndVenues]

@[legal_model] def art22FacilityMapping : LegalModel.EnumerationMapping art22FacilityScope :=
  art22FacilityScope.mapSingle "有条件的可以设置专职科普岗位和专门科普场所"

@[norm_projection] def art22FacilityProjection :
    LegalModel.EnumerationProjection art22FacilityScope :=
  art22FacilityMapping.statement .permission "科学研究和技术开发机构、高等学校"
    (decode := art22FacilityMapping.decodeWrapped "有条件的可以")
    (prerequisites := ["有条件的"])

/-- 第35条前段：科普产品、服务和信息应当具有合法性、科学性义务。 -/
@[legal_model, legal_non_action] inductive Art35QualityDuty where
  | lawfulAndScientificContent
  deriving DecidableEq, Repr

@[legal_model] def art35DutyScope : LegalModel (List Art35QualityDuty) :=
  ⟨contents.reading, [.lawfulAndScientificContent]⟩

@[legal_model] def art35DutyMapping : LegalModel.EnumerationMapping art35DutyScope :=
  art35DutyScope.mapSingle
    "组织和个人提供的科普产品和服务、发布的科普信息应当具有合法性、科学性，不得有虚假错误的内容"

@[norm_projection] def art35DutyProjection : LegalModel.EnumerationProjection art35DutyScope :=
  art35DutyMapping.statement .duty "组织和个人"
    (decode := art35DutyMapping.decodeWrapped "组织和个人" "，不得有虚假错误的内容")

/-- 第35条后段：不得有虚假错误内容禁令。 -/
@[legal_model, legal_non_action] inductive Art35NoFalseRule where
  | noFalseOrErroneousContent
  deriving DecidableEq, Repr

@[legal_model] def art35NoFalseScope : LegalModel (List Art35NoFalseRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_017", "2024-12-25"⟩ (.ordinary 35) "1"
    "不得有虚假错误的内容。").literalModel
    "科普产品、服务和信息不得有虚假错误的内容。"
    "对应第35条禁止分句。"
    [.noFalseOrErroneousContent]

@[legal_model] def art35NoFalseMapping : LegalModel.EnumerationMapping art35NoFalseScope :=
  art35NoFalseScope.mapSingle "不得有虚假错误的内容"

@[norm_projection] def art35NoFalseProjection :
    LegalModel.EnumerationProjection art35NoFalseScope :=
  art35NoFalseMapping.statement .prohibition "组织和个人"

/-- 第36条第1款前句：国家加强科普信息发布和传播的监测与评估义务。 -/
@[legal_model, legal_non_action] inductive Art36p1MonitorDuty where
  | monitorAndEvaluateInfoSpread
  deriving DecidableEq, Repr

@[legal_model] def art36p1MonitorScope : LegalModel (List Art36p1MonitorDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_017", "2024-12-25"⟩ (.ordinary 36) "1"
    "国家加强对科普信息发布和传播的监测与评估。").literalModel
    "国家加强对科普信息发布和传播的监测与评估。"
    "对应第36条第1款第1句。"
    [.monitorAndEvaluateInfoSpread]

@[legal_model] def art36p1MonitorMapping : LegalModel.EnumerationMapping art36p1MonitorScope :=
  art36p1MonitorScope.mapSingle "国家加强对科普信息发布和传播的监测与评估"

@[norm_projection] def art36p1MonitorProjection :
    LegalModel.EnumerationProjection art36p1MonitorScope :=
  art36p1MonitorMapping.statement .duty "国家"
    (decode := art36p1MonitorMapping.decodeWrapped "国家")

/-- 第36条第1款后句：主管部门按职责分工及时澄清和纠正虚假错误信息义务。 -/
@[legal_model, legal_non_action] inductive Art36p1ClarifyDuty where
  | clarifyAndCorrectFalseInfo
  deriving DecidableEq, Repr

@[legal_model] def art36p1ClarifyScope : LegalModel (List Art36p1ClarifyDuty) :=
  ⟨clarification.reading, [.clarifyAndCorrectFalseInfo]⟩

@[legal_model] def art36p1ClarifyMapping : LegalModel.EnumerationMapping art36p1ClarifyScope :=
  art36p1ClarifyScope.mapSingle
    "对传播范围广、社会危害大的虚假错误信息，科学技术或者有关主管部门应当按照职责分工及时予以澄清和纠正"

@[norm_projection] def art36p1ClarifyProjection :
    LegalModel.EnumerationProjection art36p1ClarifyScope :=
  art36p1ClarifyMapping.statement .duty "科学技术或者有关主管部门"
    (decode := art36p1ClarifyMapping.decodeExact
      "对传播范围广、社会危害大的虚假错误信息及时予以澄清和纠正"
      "对传播范围广、社会危害大的虚假错误信息，科学技术或者有关主管部门应当按照职责分工及时予以澄清和纠正")
    (prerequisites := ["传播范围广、社会危害大的虚假错误信息"])
    (proceduralTiming := some "及时")

/-- 第36条第2款网络服务提供者发现用户传播虚假错误信息立即处置义务。 -/
@[legal_model, legal_non_action] inductive Art36p2ContainDuty where
  | containFalseInfoSpreadImmediately
  deriving DecidableEq, Repr

@[legal_model] def art36p2Scope : LegalModel (List Art36p2ContainDuty) :=
  ⟨containment.reading, [.containFalseInfoSpreadImmediately]⟩

@[legal_model] def art36p2Mapping : LegalModel.EnumerationMapping art36p2Scope :=
  art36p2Scope.mapSingle "网络服务提供者发现用户传播虚假错误信息的，应当立即采取处置措施，防止信息扩散"

@[norm_projection] def art36p2Projection : LegalModel.EnumerationProjection art36p2Scope :=
  art36p2Mapping.statement .duty "网络服务提供者"
    (decode := art36p2Mapping.decodeWrapped "网络服务提供者发现用户传播虚假错误信息的，应当")
    (prerequisites := ["发现用户传播虚假错误信息"])
    (proceduralTiming := some "立即")

/-- 第40条第1款科学技术人员和教师积极参与和支持科普活动义务。 -/
@[legal_model, legal_non_action] inductive Art40p1Duty where
  | participateAndSupportSciencePop
  deriving DecidableEq, Repr

@[legal_model] def art40p1Scope : LegalModel (List Art40p1Duty) :=
  ⟨participants.reading, [.participateAndSupportSciencePop]⟩

@[legal_model] def art40p1Mapping : LegalModel.EnumerationMapping art40p1Scope :=
  art40p1Scope.mapSingle "科学技术人员和教师应当发挥自身优势和专长，积极参与和支持科普活动"

@[norm_projection] def art40p1Projection : LegalModel.EnumerationProjection art40p1Scope :=
  art40p1Mapping.statement .duty "科学技术人员和教师"
    (decode := art40p1Mapping.decodeWrapped "科学技术人员和教师应当")

/-- 第40条第2款科技领军人才和团队带头开展科普义务。 -/
@[legal_model, legal_non_action] inductive Art40p2Duty where
  | leadSciencePopActivities
  deriving DecidableEq, Repr

@[legal_model] def art40p2Scope : LegalModel (List Art40p2Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_017", "2024-12-25"⟩ (.ordinary 40) "2"
    "科技领军人才和团队应当发挥表率作用，带头开展科普。").literalModel
    "科技领军人才和团队应当发挥表率作用，带头开展科普。"
    "对应第40条第2款。"
    [.leadSciencePopActivities]

@[legal_model] def art40p2Mapping : LegalModel.EnumerationMapping art40p2Scope :=
  art40p2Scope.mapSingle "科技领军人才和团队应当发挥表率作用，带头开展科普"

@[norm_projection] def art40p2Projection : LegalModel.EnumerationProjection art40p2Scope :=
  art40p2Mapping.statement .duty "科技领军人才和团队"
    (decode := art40p2Mapping.decodeWrapped "科技领军人才和团队应当")

/-- 第40条第3款鼓励和支持老年科学技术人员积极参与科普工作。 -/
@[legal_model, legal_non_action] inductive Art40p3Purpose where
  | encourageSeniorScientists
  deriving DecidableEq, Repr

@[legal_model] def art40p3Scope : LegalModel (List Art40p3Purpose) :=
  ⟨encouragement.reading, [.encourageSeniorScientists]⟩

@[legal_model] def art40p3Mapping : LegalModel.EnumerationMapping art40p3Scope :=
  art40p3Scope.mapSingle "鼓励和支持老年科学技术人员积极参与科普工作"

@[norm_projection] def art40p3Projection : LegalModel.EnumerationProjection art40p3Scope :=
  art40p3Mapping.statement .purpose "国家"

/-- 第44条第1款各级人民政府将科普经费列入本级预算并完善投入保障机制义务。 -/
@[legal_model, legal_non_action] inductive Art44p1BudgetDuty where
  | includeSciencePopInBudget
  deriving DecidableEq, Repr

@[legal_model] def art44p1Scope : LegalModel (List Art44p1BudgetDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_017", "2024-12-25"⟩ (.ordinary 44) "1"
    "各级人民政府应当将科普经费列入本级预算，完善科普投入经费保障机制，逐步提高科普投入水平，保障科普工作顺利开展。").literalModel
    "各级人民政府应当将科普经费列入本级预算并逐步提高科普投入水平。"
    "对应第44条第1款。"
    [.includeSciencePopInBudget]

@[legal_model] def art44p1Mapping : LegalModel.EnumerationMapping art44p1Scope :=
  art44p1Scope.mapSingle
    "各级人民政府应当将科普经费列入本级预算，完善科普投入经费保障机制，逐步提高科普投入水平，保障科普工作顺利开展"

@[norm_projection] def art44p1Projection : LegalModel.EnumerationProjection art44p1Scope :=
  art44p1Mapping.statement .duty "各级人民政府"
    (decode := art44p1Mapping.decodeWrapped "各级人民政府应当")

/-- 第44条第2款各级人民政府有关部门根据需要安排经费支持科普工作义务。 -/
@[legal_model, legal_non_action] inductive Art44p2DeptDuty where
  | arrangeDepartmentalFunding
  deriving DecidableEq, Repr

@[legal_model] def art44p2Scope : LegalModel (List Art44p2DeptDuty) :=
  ⟨department.reading, [.arrangeDepartmentalFunding]⟩

@[legal_model] def art44p2Mapping : LegalModel.EnumerationMapping art44p2Scope :=
  art44p2Scope.mapSingle "各级人民政府有关部门应当根据需要安排经费支持科普工作"

@[norm_projection] def art44p2Projection : LegalModel.EnumerationProjection art44p2Scope :=
  art44p2Mapping.statement .duty "各级人民政府有关部门"
    (decode := art44p2Mapping.decodeWrapped "各级人民政府有关部门应当")
    (prerequisites := ["根据需要"])

/-- 第46条第1款各级人民政府支持科普场馆设施建设并开展运营绩效评估义务。 -/
@[legal_model, legal_non_action] inductive Art46p1SupportDuty where
  | supportVenuesAndEvaluatePerformance
  deriving DecidableEq, Repr

@[legal_model] def art46p1Scope : LegalModel (List Art46p1SupportDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_017", "2024-12-25"⟩ (.ordinary 46) "1"
    "各级人民政府应当对符合规划的科普场馆、设施建设给予支持，开展财政性资金资助的科普场馆运营绩效评估，保障科普场馆有效运行。").literalModel
    "各级人民政府应当支持符合规划的科普场馆设施建设并开展财政资助场馆运营绩效评估。"
    "对应第46条第1款。"
    [.supportVenuesAndEvaluatePerformance]

@[legal_model] def art46p1Mapping : LegalModel.EnumerationMapping art46p1Scope :=
  art46p1Scope.mapSingle
    "各级人民政府应当对符合规划的科普场馆、设施建设给予支持，开展财政性资金资助的科普场馆运营绩效评估，保障科普场馆有效运行"

@[norm_projection] def art46p1Projection : LegalModel.EnumerationProjection art46p1Scope :=
  art46p1Mapping.statement .duty "各级人民政府"
    (decode := art46p1Mapping.decodeWrapped "各级人民政府应当")
    (prerequisites := ["符合规划的科普场馆、设施建设"])

/-- 第46条第2款前段：政府投资建设的科普场馆运行与开放义务。 -/
@[legal_model, legal_non_action] inductive Art46p2VenueDuty where
  | operateAndOpenPublicVenue
  deriving DecidableEq, Repr

@[legal_model] def art46p2VenueScope : LegalModel (List Art46p2VenueDuty) :=
  ⟨venue.reading, [.operateAndOpenPublicVenue]⟩

@[legal_model] def art46p2VenueMapping : LegalModel.EnumerationMapping art46p2VenueScope :=
  art46p2VenueScope.mapSingle
    "政府投资建设的科普场馆，应当配备必要的专职人员，常年向公众开放，对青少年实行免费或者优惠，并不得擅自改为他用"

@[norm_projection] def art46p2VenueProjection :
    LegalModel.EnumerationProjection art46p2VenueScope :=
  art46p2VenueMapping.statement .duty "政府投资建设的科普场馆"
    (decode := art46p2VenueMapping.decodeWrapped "政府投资建设的科普场馆，应当")
    (prerequisites := ["政府投资建设的科普场馆"])
    (proceduralTiming := some "常年")

/-- 第46条第2款后段：经费困难时政府根据需要予以补贴许可。 -/
@[legal_model, legal_non_action] inductive Art46p2SubsidyPerm where
  | subsidizeVenueOperation
  deriving DecidableEq, Repr

@[legal_model] def art46p2SubsidyScope : LegalModel (List Art46p2SubsidyPerm) :=
  ⟨subsidy.reading, [.subsidizeVenueOperation]⟩

@[legal_model] def art46p2SubsidyMapping : LegalModel.EnumerationMapping art46p2SubsidyScope :=
  art46p2SubsidyScope.mapSingle "经费困难的，政府可以根据需要予以补贴，使其正常运行"

@[norm_projection] def art46p2SubsidyProjection :
    LegalModel.EnumerationProjection art46p2SubsidyScope :=
  art46p2SubsidyMapping.statement .permission "政府"
    (decode := art46p2SubsidyMapping.decodeWrapped "经费困难的，政府")
    (prerequisites := ["经费困难的政府投资建设的科普场馆"])

/-- 第46条第3款尚无条件建立科普场馆的地方利用现有设施开展科普义务。 -/
@[legal_model, legal_non_action] inductive Art46p3ExistingDuty where
  | utilizeExistingFacilitiesForSciencePop
  deriving DecidableEq, Repr

@[legal_model] def art46p3Scope : LegalModel (List Art46p3ExistingDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_017", "2024-12-25"⟩ (.ordinary 46) "3"
    "尚无条件建立科普场馆的地方，应当利用现有的科技、教育、文化、旅游、医疗卫生、体育、交通运输、应急等设施开展科普，并设立科普画廊、橱窗等。").literalModel
    "尚无条件建立科普场馆的地方应当利用现有公共设施开展科普并设立科普画廊、橱窗等。"
    "对应第46条第3款。"
    [.utilizeExistingFacilitiesForSciencePop]

@[legal_model] def art46p3Mapping : LegalModel.EnumerationMapping art46p3Scope :=
  art46p3Scope.mapSingle
    "尚无条件建立科普场馆的地方，应当利用现有的科技、教育、文化、旅游、医疗卫生、体育、交通运输、应急等设施开展科普，并设立科普画廊、橱窗等"

@[norm_projection] def art46p3Projection : LegalModel.EnumerationProjection art46p3Scope :=
  art46p3Mapping.statement .duty "尚无条件建立科普场馆的地方"
    (decode := art46p3Mapping.decodeWrapped "尚无条件建立科普场馆的地方，应当")
    (prerequisites := ["尚无条件建立科普场馆的地方"])

/-- 第47条第1款国家建设完善开放共享的国家科普资源库和公共服务平台义务。 -/
@[legal_model, legal_non_action] inductive Art47p1PlatformDuty where
  | buildNationalSciencePopPlatform
  deriving DecidableEq, Repr

@[legal_model] def art47p1Scope : LegalModel (List Art47p1PlatformDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_017", "2024-12-25"⟩ (.ordinary 47) "1"
    "国家建设完善开放、共享的国家科普资源库和科普资源公共服务平台，推动全社会科普资源共建共享。").literalModel
    "国家建设完善开放、共享的国家科普资源库和公共服务平台并推动共建共享。"
    "对应第47条第1款。"
    [.buildNationalSciencePopPlatform]

@[legal_model] def art47p1Mapping : LegalModel.EnumerationMapping art47p1Scope :=
  art47p1Scope.mapSingle
    "国家建设完善开放、共享的国家科普资源库和科普资源公共服务平台，推动全社会科普资源共建共享"

@[norm_projection] def art47p1Projection : LegalModel.EnumerationProjection art47p1Scope :=
  art47p1Mapping.statement .duty "国家"
    (decode := art47p1Mapping.decodeWrapped "国家")

/-- 第47条第2款财政设立机构有条件向公众开放科技基础设施和科技资源义务。 -/
@[legal_model, legal_non_action] inductive Art47p2OpenDuty where
  | openScienceFacilitiesAndResources
  deriving DecidableEq, Repr

@[legal_model] def art47p2Scope : LegalModel (List Art47p2OpenDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_017", "2024-12-25"⟩ (.ordinary 47) "2"
    "利用财政性资金设立的科学研究和技术开发机构、高等学校、职业学校，有条件的应当向公众开放科技基础设施和科技资源，为公众了解、认识、参与科学研究活动提供便利。").literalModel
    "利用财政性资金设立的科研机构、高等学校、职业学校有条件的应当向公众开放科技基础设施和资源。"
    "对应第47条第2款。"
    [.openScienceFacilitiesAndResources]

@[legal_model] def art47p2Mapping : LegalModel.EnumerationMapping art47p2Scope :=
  art47p2Scope.mapSingle
    "利用财政性资金设立的科学研究和技术开发机构、高等学校、职业学校，有条件的应当向公众开放科技基础设施和科技资源，为公众了解、认识、参与科学研究活动提供便利"

@[norm_projection] def art47p2Projection : LegalModel.EnumerationProjection art47p2Scope :=
  art47p2Mapping.statement .duty "利用财政性资金设立的科学研究和技术开发机构、高等学校、职业学校"
    (decode := art47p2Mapping.decodeWrapped
      "利用财政性资金设立的科学研究和技术开发机构、高等学校、职业学校，有条件的应当")
    (prerequisites := ["有条件的"])

/-- 第51条财政性资金科技计划项目合理设置科普工作任务义务（涉密项目除外）。 -/
@[legal_model, legal_non_action] inductive Art51ProjectDuty where
  | setSciencePopTasksInFundedProjects
  deriving DecidableEq, Repr

@[legal_model] def art51Scope : LegalModel (List Art51ProjectDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_017", "2024-12-25"⟩ (.ordinary 51) "1"
    "利用财政性资金设立科学技术计划项目，除涉密项目外，应当结合任务需求，合理设置科普工作任务，充分发挥社会效益。").literalModel
    "利用财政性资金设立科学技术计划项目除涉密项目外应当结合任务需求合理设置科普工作任务。"
    "对应第51条。"
    [.setSciencePopTasksInFundedProjects]

@[legal_model] def art51Mapping : LegalModel.EnumerationMapping art51Scope :=
  art51Scope.mapSingle
    "利用财政性资金设立科学技术计划项目，除涉密项目外，应当结合任务需求，合理设置科普工作任务，充分发挥社会效益"

@[norm_projection] def art51Projection : LegalModel.EnumerationProjection art51Scope :=
  art51Mapping.statement .duty "利用财政性资金设立科学技术计划项目的单位"
    (decode := art51Mapping.decodeWrapped "利用财政性资金设立科学技术计划项目，除涉密项目外，应当")
    (prerequisites := ["利用财政性资金设立科学技术计划项目", "非涉密项目"])
    (exceptions := ["涉密项目"])

end CnLaw.Semantics.SciencePopularization
