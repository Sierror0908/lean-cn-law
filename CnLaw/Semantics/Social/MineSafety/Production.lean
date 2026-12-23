import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国矿山安全法》从建设到事故后复产（2009-08-27 修正）
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_a0a7d16765044801bd54f837b5303aa5.html

第7、8、12条核工程程序，第24、26、27、29条核工会参与和人员条件，
第36、39条区分抢救、伤亡报告和复产。另对照《安全生产法》第34条第2款
及《煤矿安全生产条例》第59条第1款。
每次对同一工程、人员或事故取证。主体和场景合并为适用性证据，错主体、
矛盾或未核定均不作个案结论。其余事实有争议时输入未定。必要条件满足不授予许可。
-/

namespace CnLaw.Semantics.MineSafety.Production
open CnLaw CnLaw.Organization

/-- 适用主体或场景未成立时，不能把条件计算当作该个案的法律结论。 -/
@[legal_model] def withinScope (scope result : FactStatus) : FactStatus :=
  match scope with
  | .established => result
  | _ => .undetermined

/-- 安全设施相对主体工程的三个时间节点。 -/
@[legal_model, legal_non_action] inductive Stage where
  | design | construction | operation
  deriving DecidableEq, Repr

@[legal_model] def stages : LegalModel (List Stage) :=
  ⟨{ source := ⟨⟨.registered "cn_06_008", "2009-08-27", 7, "1"⟩,
        "矿山建设工程的安全设施必须和主体工程同时设计、同时施工、同时投入生产和使用。"⟩
     methods := [.literal]
     conclusion := "三个同步节点缺一不可，投产和使用合为原文最后一个节点。"
     scopeNote := "限矿山建设工程。"
     externalFacts := ["两个工程各节点的对应关系。"] },
   [.design, .construction, .operation]⟩

@[legal_model] def stageTerms : LegalModel.EnumerationMapping stages :=
  { entries := [("同时设计", [.design]), ("同时施工", [.construction]),
                ("同时投入生产和使用", [.operation])] }

@[legal_model] def synchronous : LegalModel (FactStatus → (Stage → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_008", "2009-08-27", 7, "1"⟩,
        "矿山建设工程的安全设施必须和主体工程同时设计、同时施工、同时投入生产和使用。"⟩
     methods := [.literal]
     conclusion := "逐一核对安全设施与主体工程同步。"
     scopeNote := "在各阶段均应履行时核查。"
     externalFacts := ["矿山建设工程身份及每个节点是否同步。"] },
   fun project evidence => withinScope project (FactStatus.all (stages.expected.map evidence))⟩

theorem all_stages (e : Stage → FactStatus) :
    synchronous.expected .established e = .established ↔
      e .design = .established ∧ e .construction = .established ∧ e .operation = .established := by
  simp [synchronous, withinScope, stages, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] def design : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_008", "2009-08-27", 8, "1"⟩,
        "矿山建设工程的设计文件，必须符合矿山安全规程和行业技术规范，并按照国家规定经管理矿山企业的主管部门批准；不符合矿山安全规程和行业技术规范的，不得批准。"⟩
     methods := [.literal]
     conclusion := "分别返回不得批准的实体事由和设计文件满足两项标准且已获批准的状态。"
     scopeNote := "只核设计文件，不代替安全设施设计审查。"
     externalFacts := ["矿山工程、符合安全规程、符合行业技术规范、按国家规定获主管部门批准。"] },
   fun project rules technical approved =>
     let conforms := rules.and technical
     (withinScope project conforms.not, withinScope project (conforms.and approved))⟩

@[legal_model] def review : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_008", "2009-08-27", 8, "2"⟩,
        "矿山建设工程安全设施的设计必须有劳动行政主管部门参加审查。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨design.reading.source, .relatedProvision, "另核文件标准和批准。"⟩]
     conclusion := "设计文件条件与劳动行政主管部门参加安全设施设计审查须分别满足。"
     scopeNote := "只核本法所列程序，不认定现时职权承继。"
     externalFacts := ["矿山工程、规程与规范符合性、批准事实、劳动行政主管部门参加审查。"] },
   fun project rules technical approved joined =>
     withinScope project ((design.expected project rules technical approved).2.and joined)⟩

theorem review_iff (r t a j : FactStatus) :
    review.expected .established r t a j = .established ↔
      ((r = .established ∧ t = .established) ∧ a = .established) ∧ j = .established := by
  simp [review, design, withinScope, FactStatus.and_eq_established_iff]

theorem approval_cannot_cure (t j : FactStatus) :
    (design.expected .established .negated t .established).1 = .established ∧
    review.expected .established .negated t .established j = .negated := by
  cases t <;> cases j <;> decide

@[legal_model] def construction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_008", "2009-08-27", 12, "1"⟩,
        "矿山建设工程必须按照管理矿山企业的主管部门批准的设计文件施工。"⟩
     methods := [.literal]
     conclusion := "施工前已有批准并按该设计文件施工才满足本款。"
     scopeNote := "不从技术符合性推定批准。"
     externalFacts := ["矿山施工、施工前文件获主管部门批准、实际施工与该文件一致。"] },
   fun project prior follows => withinScope project (prior.and follows)⟩

@[legal_model] def acceptance : LegalModel (
    FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_008", "2009-08-27", 12, "2"⟩,
        "矿山建设工程安全设施竣工后，由管理矿山企业的主管部门验收，并须有劳动行政主管部门参加；不符合矿山安全规程和行业技术规范的，不得验收，不得投入生产。"⟩
     methods := [.literal]
     conclusion := "分别核对主管部门验收且劳动行政主管部门参加，以及不符标准触发的验收和投产禁令。"
     scopeNote := "限已竣工的矿山安全设施。验收程序发生不等于合格。"
     externalFacts := ["竣工场景、主管部门验收、劳动行政主管部门参加、设施符合安全规程及行业技术规范的各自证据。"] },
   fun completed authority labour rules technical =>
     (withinScope completed (authority.and labour),
      withinScope completed (rules.and technical).not)⟩

@[legal_model] def builderTest : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_016", "2021-09-01", 34, "2"⟩,
        "矿山、金属冶炼建设项目和用于生产、储存、装卸危险物品的建设项目竣工投入生产或者使用前，应当由建设单位负责组织对安全设施进行验收；验收合格后，方可投入生产和使用。"⟩
     methods := [.literal]
     conclusion := "建设单位负责组织验收，投产使用前须已验收合格。"
     scopeNote := "只核矿山项目这一必要条件，不推定旧法程序当然消灭。"
     externalFacts := ["矿山竣工拟投产使用、建设单位组织、该次验收在投产使用前已合格。"] },
   fun completed builder passedBefore => withinScope completed (builder.and passedBefore)⟩

theorem prior_approval (p f : FactStatus) :
    construction.expected .established p f = .established ↔
      p = .established ∧ f = .established := by
  exact FactStatus.and_eq_established_iff p f

theorem barred_despite_inspection (a l r : FactStatus) :
    (acceptance.expected .established a l r .negated).2 = .established := by
  cases r <;> rfl

/-- 同一竣工项目只有建设单位组织且事前验收合格。两套文字的程序检验不同，可同时满足。 -/
theorem organizer_difference (l : FactStatus) :
    (acceptance.expected .established .negated l .established .established).1 = .negated ∧
    builderTest.expected .established .established .established = .established ∧
    (acceptance.expected .established .established .established .established .established).1 =
      .established := by
  cases l <;> decide

theorem pass_before_use (b p : FactStatus) :
    builderTest.expected .established b p = .established ↔
      b = .established ∧ p = .established := by
  exact FactStatus.and_eq_established_iff b p

@[legal_model] def unionMeeting : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_008", "2009-08-27", 24, "2"⟩,
        "矿山企业召开讨论有关安全生产的会议，应当有工会代表参加，工会有权提出意见和建议。"⟩
     methods := [.literal]
     conclusion := "分别判断工会意见建议权的会议条件和应有代表参加却缺席的情形。"
     scopeNote := "不因缺席消灭权利，不判断会议效力。"
     externalFacts := ["矿山企业召开会议、讨论安全生产、工会代表参加。"] },
   fun meeting safety present =>
     (withinScope meeting safety, withinScope meeting (safety.and present.not))⟩

theorem voice_despite_absence (s p : FactStatus) :
    unionMeeting.expected .established s p = (.established, .established) ↔
      s = .established ∧ p = .negated := by
  cases s <;> cases p <;> decide

@[legal_model] def basicTraining : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_008", "2009-08-27", 26, "1"⟩,
        "矿山企业必须对职工进行安全教育、培训；未经安全教育、培训的，不得上岗作业。"⟩
     methods := [.literal]
     conclusion := "安全教育和培训均须在上岗前完成。"
     scopeNote := "矿山企业职工的一般条件。"
     externalFacts := ["职工身份、上岗前安全教育、上岗前培训。"] },
   fun worker education training => withinScope worker (education.and training)⟩

@[legal_model] def specialWork : LegalModel (
    FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_008", "2009-08-27", 26, "2"⟩,
        "矿山企业安全生产的特种作业人员必须接受专门培训，经考核合格取得操作资格证书的，方可上岗作业。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨basicTraining.reading.source, .relatedProvision, "同一职工的一般上岗条件。"⟩]
     conclusion := "特种作业人员仍属职工，一般条件之外还须专门培训、考核合格并取得操作资格证书。"
     scopeNote := "只核上岗前条件。证书事实不推定考核结果。"
     externalFacts := ["本企业特种作业职工身份、上岗前教育、培训、专门培训、考核合格及相应证书。"] },
   fun special education training dedicated passed certificate =>
     withinScope special ((basicTraining.expected special education training).and
       (dedicated.and (passed.and certificate)))⟩

theorem special_work_iff (e t d p c : FactStatus) :
    specialWork.expected .established e t d p c = .established ↔
      (e = .established ∧ t = .established) ∧
        d = .established ∧ p = .established ∧ c = .established := by
  simp [specialWork, basicTraining, withinScope, FactStatus.and_eq_established_iff]

theorem special_scope (s e t d p c : FactStatus) (h : s ≠ .established) :
    specialWork.expected s e t d p c = .undetermined := by
  cases s <;> simp_all [specialWork, withinScope]

example : specialWork.expected .established .established .established .established
    .established .undetermined = .undetermined := by decide

@[legal_model] def director : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_008", "2009-08-27", 27, "1"⟩,
        "矿长必须经过考核，具备安全专业知识，具有领导安全生产和处理矿山事故的能力。"⟩
     methods := [.literal]
     conclusion := "经过考核之外还要安全专业知识、领导安全生产和处理矿山事故两种能力。"
     scopeNote := "限矿长。另法的考核合格要求另查，不增设矿长持证条件。"
     externalFacts := ["矿长身份、经过考核、专业知识、领导安全生产能力、事故处理能力。"] },
   fun chief assessed knowledge leadership response =>
     withinScope chief ((assessed.and knowledge).and (leadership.and response))⟩

theorem director_iff (a k l r : FactStatus) :
    director.expected .established a k l r = .established ↔
      (a = .established ∧ k = .established) ∧ l = .established ∧ r = .established := by
  simp [director, withinScope, FactStatus.and_eq_established_iff]

@[legal_model] def minorHiring : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_008", "2009-08-27", 29, "1"⟩,
        "矿山企业不得录用未成年人从事矿山井下劳动。"⟩
     methods := [.literal]
     conclusion := "招用未成年人且录用目的为矿山井下劳动，命中录用禁令。"
     scopeNote := "只查录用行为，不判断其他用工限制。"
     externalFacts := ["矿山企业、未成年人身份、录用、该次录用指向井下劳动。"] },
   fun mine minor hired underground =>
     withinScope mine (minor.and (hired.and underground))⟩

@[legal_model] def femaleAssignment : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_008", "2009-08-27", 29, "2"⟩,
        "不得分配女职工从事矿山井下劳动。"⟩
     methods := [.literal]
     conclusion := "分配女职工从事矿山井下劳动命中禁令，不要求本次新录用。"
     scopeNote := "只查分配行为，特殊劳动保护内容另查。"
     externalFacts := ["矿山企业、女职工身份、分配、所分配工作在井下。"] },
   fun mine female assigned underground =>
     withinScope mine (female.and (assigned.and underground))⟩

/-- 同为未成年女职工，井下录用与井下分配仍可分别成立。 -/
theorem hiring_vs_assignment (h a : FactStatus) :
    (minorHiring.expected .established .established h .established,
     femaleAssignment.expected .established .established a .established) = (h, a) := by
  cases h <;> cases a <;> decide

theorem protected_groups (m f h a u v : FactStatus) :
    (minorHiring.expected .established m h u = .established ↔
      m = .established ∧ h = .established ∧ u = .established) ∧
    (femaleAssignment.expected .established f a v = .established ↔
      f = .established ∧ a = .established ∧ v = .established) := by
  simp [minorHiring, femaleAssignment, withinScope, FactStatus.and_eq_established_iff]

theorem underground_required (m f h a : FactStatus) :
    minorHiring.expected .established m h .negated = .negated ∧
    femaleAssignment.expected .established f a .negated = .negated := by
  constructor
  · cases m <;> cases h <;> decide
  · cases f <;> cases a <;> decide

/-- 第36条报告对象按法定职能区分，具体机构及现行承继须外查。 -/
@[legal_model, legal_non_action] inductive Recipient where
  | labour | mining
  deriving DecidableEq, Repr

@[legal_model] def recipients : LegalModel (List Recipient) :=
  ⟨{ source := ⟨⟨.registered "cn_06_008", "2009-08-27", 36, "1"⟩,
        "对伤亡事故必须立即如实报告劳动行政主管部门和管理矿山企业的主管部门。"⟩
     methods := [.literal]
     conclusion := "伤亡事故并列两个报告对象。"
     scopeNote := "限原文职能，不要求不同实体。"
     externalFacts := ["各职能的实际承接机关。"] },
   [.labour, .mining]⟩

@[legal_model] def recipientTerms : LegalModel.EnumerationMapping recipients :=
  { entries := [("劳动行政主管部门", [.labour]), ("管理矿山企业的主管部门", [.mining])] }

@[legal_model] def response : LegalModel (
    FactStatus → FactStatus → FactStatus → (Recipient → FactStatus) → (Recipient → FactStatus) → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_008", "2009-08-27", 36, "1"⟩,
        "发生矿山事故，矿山企业必须立即组织抢救，防止事故扩大，减少人员伤亡和财产损失，对伤亡事故必须立即如实报告劳动行政主管部门和管理矿山企业的主管部门。"⟩
     methods := [.literal]
     conclusion := "依次输出应立即组织抢救、触发本条伤亡报告、触发且对两方均立即如实报告。"
     scopeNote := "事故抢救不以有伤亡为条件。第三项不成立不能单独推断漏报。"
     externalFacts := ["矿山企业身份、矿山事故发生、该事故导致人员伤亡、分别对各方立即报告和如实报告。"] },
   fun mine accident casualty immediate truthful =>
     match accident, casualty with
     | .negated, .established => (.undetermined, .undetermined, .undetermined)
     | _, _ =>
       let rescue := withinScope mine accident
       let duty := withinScope mine (accident.and casualty)
       let delivered := FactStatus.all (recipients.expected.map fun r => (immediate r).and (truthful r))
       (rescue, duty, withinScope mine (duty.and delivered))⟩

theorem inconsistent_accident (m : FactStatus) (i t : Recipient → FactStatus) :
    response.expected m .negated .established i t =
      (.undetermined, .undetermined, .undetermined) := by rfl

theorem rescue_without_casualties (i t : Recipient → FactStatus) :
    response.expected .established .established .negated i t =
      (.established, .negated, .negated) ∧
    (response.expected .established .established .undetermined i t).1 = .established ∧
    (response.expected .established .established .undetermined i t).2.1 = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem dual_report (c : FactStatus) (i t : Recipient → FactStatus) :
    (response.expected .established .established c i t).2.2 = .established ↔
      c = .established ∧ (i .labour = .established ∧ t .labour = .established) ∧
        i .mining = .established ∧ t .mining = .established := by
  simp [response, withinScope, recipients, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 仅核煤矿企业一侧的报告触发条件，未展开报告程序。 -/
@[legal_model] def coalReport : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "moj-1706" "煤矿安全生产条例", "2024-05-01", 59, "1"⟩,
        "发生煤矿生产安全事故后，煤矿企业及其负责人应当迅速采取有效措施组织抢救，并依照《生产安全事故报告和调查处理条例》的规定立即如实向当地应急管理部门、负有煤矿安全生产监督管理职责的部门和所在地矿山安全监察机构报告。"⟩
     methods := [.literal]
     conclusion := "煤矿生产安全事故触发报告义务，不以人员伤亡为前提。"
     scopeNote := "仅判断是否触发。负责人责任和实际报告对象、时间、内容另核。"
     externalFacts := ["煤矿企业身份、发生煤矿生产安全事故。"] },
   fun coal accident => withinScope coal accident⟩

/-- 同一无伤亡煤矿生产安全事故。第36条的伤亡条件不构成其他报告义务的例外。 -/
theorem coal_without_casualties (i t : Recipient → FactStatus) :
    (response.expected .established .established .negated i t).2.1 = .negated ∧
    coalReport.expected .established .established = .established := by
  exact ⟨rfl, rfl⟩

@[legal_model] def restart : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_008", "2009-08-27", 39, "1"⟩,
        "矿山事故发生后，应当尽快消除现场危险，查明事故原因，提出防范措施。现场危险消除后，方可恢复生产。"⟩
     methods := [.literal]
     conclusion := "分别检查复产前已经消除现场危险、查明原因且提出防范措施。后两项不能替代消险。"
     scopeNote := "只查事故后复产的明示先决条件和另两项工作，不判尽快与否或其他复产程序。"
     externalFacts := ["矿山事故后复产场景、复产前已消险、查明原因、已提出防范措施。"] },
   fun afterAccident clearedBefore cause measures =>
     (withinScope afterAccident clearedBefore, withinScope afterAccident (cause.and measures))⟩

theorem prevention_no_substitute (c m : FactStatus) :
    (restart.expected .established .negated c m).1 = .negated ∧
    (restart.expected .established .undetermined c m).1 = .undetermined ∧
    (restart.expected .established .established c m = (.established, .established) ↔
      c = .established ∧ m = .established) := by
  cases c <;> cases m <;> decide

-- 按工程、人员、事故和两项对照法源分别核对定位，防止移动条号而保留原引句。
example :
    [stages.reading.source.provision,
     synchronous.reading.source.provision,
     design.reading.source.provision,
     review.reading.source.provision,
     construction.reading.source.provision,
     acceptance.reading.source.provision].map
      (fun p => (p.article, p.paragraph)) =
      [(7, "1"), (7, "1"), (8, "1"), (8, "2"), (12, "1"), (12, "2")] := by decide

example :
    [unionMeeting.reading.source.provision,
     basicTraining.reading.source.provision,
     specialWork.reading.source.provision,
     director.reading.source.provision,
     minorHiring.reading.source.provision,
     femaleAssignment.reading.source.provision].map
      (fun p => (p.article, p.paragraph)) =
      [(24, "2"), (26, "1"), (26, "2"), (27, "1"), (29, "1"), (29, "2")] := by decide

example :
    [recipients.reading.source.provision,
     response.reading.source.provision,
     restart.reading.source.provision,
     builderTest.reading.source.provision,
     coalReport.reading.source.provision].map
      (fun p => (p.article, p.paragraph)) =
      [(36, "1"), (36, "1"), (39, "1"), (34, "2"), (59, "1")] := by decide

/-! ## 法条原文规范抽取对照投影（第 7、8、12、24、26、27、29、36、39 条） -/

@[legal_model, legal_non_action] inductive MineSafetyNormClause where
  | art7p1Sync
  | art8p1Design | art8p1NoApprove | art8p2LabourReview | art8p3Rules
  | art12p1FollowDesign | art12p2Accept | art12p2NoOperate
  | art24p1UnionDemand | art24p2UnionAttend | art24p2UnionAdvise
  | art26p1Training | art26p1NoUntrained | art26p2SpecialTrain | art26p2SpecialCert
  | art27p1Director | art27p2SafetyStaff
  | art29p1NoMinors | art29p2WomenProtect | art29p2NoWomenUnderground
  | art36p1Rescue | art36p1Report
  | art39p1ClearDanger | art39p1Resume
  deriving DecidableEq, Repr

@[legal_model] def art7p1SyncScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 7 "1" "矿山建设工程的安全设施必须和主体工程同时设计、同时施工、同时投入生产和使用。")
    "矿山建设工程安全设施须与主体工程三同时。" "限第7条第1款。" [.art7p1Sync]
@[legal_model] def art7p1SyncMapping :=
  art7p1SyncScope.mapSingleExplicit "矿山建设工程的安全设施必须和主体工程同时设计、同时施工、同时投入生产和使用。" [.art7p1Sync]
@[norm_projection] def art7p1SyncProjection :=
  art7p1SyncMapping.statement .duty "矿山建设工程"
    (decode := art7p1SyncMapping.decodeExact "安全设施必须和主体工程同时设计、同时施工、同时投入生产和使用" "矿山建设工程的安全设施必须和主体工程同时设计、同时施工、同时投入生产和使用。")

@[legal_model] def art8p1DesignScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 8 "1" "矿山建设工程的设计文件，必须符合矿山安全规程和行业技术规范，并按照国家规定经管理矿山企业的主管部门批准；不符合矿山安全规程和行业技术规范的，不得批准。")
    "设计文件须符合矿山安全规程与行业技术规范并经主管部门批准。" "限第8条第1款设计文件义务。" [.art8p1Design]
@[legal_model] def art8p1DesignMapping :=
  art8p1DesignScope.mapSingleExplicit "矿山建设工程的设计文件，必须符合矿山安全规程和行业技术规范，并按照国家规定经管理矿山企业的主管部门批准；不符合矿山安全规程和行业技术规范的，不得批准。"
  [.art8p1Design]
@[norm_projection] def art8p1DesignProjection :=
  art8p1DesignMapping.statement .duty "矿山建设工程设计文件编制单位"
    (decode := art8p1DesignMapping.decodeExact
      "设计文件必须符合矿山安全规程和行业技术规范，并按照国家规定经管理矿山企业的主管部门批准"
      "矿山建设工程的设计文件，必须符合矿山安全规程和行业技术规范，并按照国家规定经管理矿山企业的主管部门批准；不符合矿山安全规程和行业技术规范的，不得批准。")

@[legal_model] def art8p1NoApproveScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 8 "1" "不符合矿山安全规程和行业技术规范的，不得批准。")
    "不符合安全规程和行业技术规范的设计文件不得批准。" "限第8条第1款不得批准禁令。" [.art8p1NoApprove]
@[legal_model] def art8p1NoApproveMapping :=
  art8p1NoApproveScope.mapSingleExplicit "不符合矿山安全规程和行业技术规范的，不得批准。" [.art8p1NoApprove]
@[norm_projection] def art8p1NoApproveProjection :=
  art8p1NoApproveMapping.statement .prohibition "管理矿山企业的主管部门"
    (decode := art8p1NoApproveMapping.decodeExact
      "不得批准不符合矿山安全规程和行业技术规范的设计文件"
      "不符合矿山安全规程和行业技术规范的，不得批准。")
    (prerequisites := ["设计文件不符合矿山安全规程和行业技术规范"])

@[legal_model] def art8p2LabourReviewScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 8 "2" "矿山建设工程安全设施的设计必须有劳动行政主管部门参加审查。")
    "矿山安全设施设计须有劳动行政主管部门参加审查。" "限第8条第2款。" [.art8p2LabourReview]
@[legal_model] def art8p2LabourReviewMapping :=
  art8p2LabourReviewScope.mapSingleExplicit "矿山建设工程安全设施的设计必须有劳动行政主管部门参加审查。" [.art8p2LabourReview]
@[norm_projection] def art8p2LabourReviewProjection :=
  art8p2LabourReviewMapping.statement .duty "矿山建设工程安全设施的设计单位"
    (decode := art8p2LabourReviewMapping.decodeExact "设计必须有劳动行政主管部门参加审查" "矿山建设工程安全设施的设计必须有劳动行政主管部门参加审查。")

@[legal_model] def art8p3RulesScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 8 "3" "矿山安全规程和行业技术规范，由国务院管理矿山企业的主管部门制定。")
    "矿山安全规程和行业技术规范由国务院管理矿山企业的主管部门制定。" "限第8条第3款。" [.art8p3Rules]
@[legal_model] def art8p3RulesMapping :=
  art8p3RulesScope.mapSingleExplicit "矿山安全规程和行业技术规范，由国务院管理矿山企业的主管部门制定。" [.art8p3Rules]
@[norm_projection] def art8p3RulesProjection :=
  art8p3RulesMapping.statement .authority "国务院管理矿山企业的主管部门"
    (decode := art8p3RulesMapping.decodeExact
      "制定矿山安全规程和行业技术规范"
      "矿山安全规程和行业技术规范，由国务院管理矿山企业的主管部门制定。")

@[legal_model] def art12p1FollowDesignScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 12 "1" "矿山建设工程必须按照管理矿山企业的主管部门批准的设计文件施工。")
    "矿山建设工程须按主管部门批准的设计文件施工。" "限第12条第1款。" [.art12p1FollowDesign]
@[legal_model] def art12p1FollowDesignMapping :=
  art12p1FollowDesignScope.mapSingleExplicit "矿山建设工程必须按照管理矿山企业的主管部门批准的设计文件施工。" [.art12p1FollowDesign]
@[norm_projection] def art12p1FollowDesignProjection :=
  art12p1FollowDesignMapping.statement .duty "矿山建设工程施工单位"
    (decode := art12p1FollowDesignMapping.decodeExact "必须按照管理矿山企业的主管部门批准的设计文件施工" "矿山建设工程必须按照管理矿山企业的主管部门批准的设计文件施工。")

@[legal_model] def art12p2AcceptScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 12 "2" "矿山建设工程安全设施竣工后，由管理矿山企业的主管部门验收，并须有劳动行政主管部门参加；")
    "安全设施竣工后由主管部门验收并须劳动行政主管部门参加。" "限第12条第2款首分句。" [.art12p2Accept]
@[legal_model] def art12p2AcceptMapping :=
  art12p2AcceptScope.mapSingleExplicit "矿山建设工程安全设施竣工后，由管理矿山企业的主管部门验收，并须有劳动行政主管部门参加；" [.art12p2Accept]
@[norm_projection] def art12p2AcceptProjection :=
  art12p2AcceptMapping.statement .procedure "管理矿山企业的主管部门"
    (decode := art12p2AcceptMapping.decodeExact "矿山建设工程安全设施竣工后，由管理矿山企业的主管部门验收，并须有劳动行政主管部门参加" "矿山建设工程安全设施竣工后，由管理矿山企业的主管部门验收，并须有劳动行政主管部门参加；")
    (prerequisites := ["矿山建设工程安全设施竣工后"]) (proceduralTiming := some "竣工后")

@[legal_model] def art12p2NoOperateScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 12 "2" "不符合矿山安全规程和行业技术规范的，不得验收，不得投入生产。")
    "不符合安全规程与技术规范的不得验收投产。"
    "限第12条第2款末分句；下方投影主体字段「验收部门」沿用上游快照 CnLawNational/N/Social/S008.lean，仅核对抽取字段一致性，不将矿山企业违规开工投产归责于验收部门，两项禁令的履行主体须结合个案另行区分。"
    [.art12p2NoOperate]
@[legal_model] def art12p2NoOperateMapping :=
  art12p2NoOperateScope.mapSingleExplicit "不符合矿山安全规程和行业技术规范的，不得验收，不得投入生产。" [.art12p2NoOperate]
@[norm_projection] def art12p2NoOperateProjection :=
  art12p2NoOperateMapping.statement .prohibition "验收部门"
    (decode := art12p2NoOperateMapping.decodeExact "不得验收，不得投入生产" "不符合矿山安全规程和行业技术规范的，不得验收，不得投入生产。")
    (prerequisites := ["不符合矿山安全规程和行业技术规范"])

@[legal_model] def art24p1UnionDemandScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 24 "1" "矿山企业违反有关安全的法律、法规，工会有权要求企业行政方面或者有关部门认真处理。")
    "矿山企业违反安全法律法规时工会有权要求认真处理。" "限第24条第1款。" [.art24p1UnionDemand]
@[legal_model] def art24p1UnionDemandMapping :=
  art24p1UnionDemandScope.mapSingleExplicit "矿山企业违反有关安全的法律、法规，工会有权要求企业行政方面或者有关部门认真处理。" [.art24p1UnionDemand]
@[norm_projection] def art24p1UnionDemandProjection :=
  art24p1UnionDemandMapping.statement .right "矿山企业工会"
    (decode := art24p1UnionDemandMapping.decodeExact
      "要求企业行政方面或者有关部门认真处理矿山企业违反有关安全的法律、法规的行为"
      "矿山企业违反有关安全的法律、法规，工会有权要求企业行政方面或者有关部门认真处理。")
    (prerequisites := ["矿山企业违反有关安全的法律、法规"])

@[legal_model] def art24p2UnionAttendScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 24 "2" "矿山企业召开讨论有关安全生产的会议，应当有工会代表参加")
    "矿山企业召开安全生产会议应当有工会代表参加。" "限第24条第2款首分句。" [.art24p2UnionAttend]
@[legal_model] def art24p2UnionAttendMapping :=
  art24p2UnionAttendScope.mapSingleExplicit "矿山企业召开讨论有关安全生产的会议，应当有工会代表参加" [.art24p2UnionAttend]
@[norm_projection] def art24p2UnionAttendProjection :=
  art24p2UnionAttendMapping.statement .duty "矿山企业"
    (decode := art24p2UnionAttendMapping.decodeExact
      "召开讨论有关安全生产的会议时，应当有工会代表参加"
      "矿山企业召开讨论有关安全生产的会议，应当有工会代表参加")
    (prerequisites := ["召开讨论有关安全生产的会议"])

@[legal_model] def art24p2UnionAdviseScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 24 "2" "工会有权提出意见和建议")
    "工会有权在安全生产会议上提出意见和建议。" "限第24条第2款末分句。" [.art24p2UnionAdvise]
@[legal_model] def art24p2UnionAdviseMapping :=
  art24p2UnionAdviseScope.mapSingleExplicit "工会有权提出意见和建议" [.art24p2UnionAdvise]
@[norm_projection] def art24p2UnionAdviseProjection :=
  art24p2UnionAdviseMapping.statement .right "矿山企业工会"
    (decode := art24p2UnionAdviseMapping.decodeExact
      "在矿山企业召开讨论有关安全生产的会议上提出意见和建议"
      "工会有权提出意见和建议")
    (prerequisites := ["矿山企业召开讨论有关安全生产的会议"])

@[legal_model] def art26p1TrainingScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 26 "1" "矿山企业必须对职工进行安全教育、培训")
    "矿山企业必须对职工进行安全教育、培训。" "限第26条第1款首分句。" [.art26p1Training]
@[legal_model] def art26p1TrainingMapping :=
  art26p1TrainingScope.mapSingleExplicit "矿山企业必须对职工进行安全教育、培训" [.art26p1Training]
@[norm_projection] def art26p1TrainingProjection :=
  art26p1TrainingMapping.statement .duty "矿山企业"
    (decode := art26p1TrainingMapping.decodeExact "对职工进行安全教育、培训" "矿山企业必须对职工进行安全教育、培训")

@[legal_model] def art26p1NoUntrainedScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 26 "1" "未经安全教育、培训的，不得上岗作业")
    "未经安全教育培训的职工不得上岗作业。" "限第26条第1款末分句。" [.art26p1NoUntrained]
@[legal_model] def art26p1NoUntrainedMapping :=
  art26p1NoUntrainedScope.mapSingleExplicit "未经安全教育、培训的，不得上岗作业" [.art26p1NoUntrained]
@[norm_projection] def art26p1NoUntrainedProjection :=
  art26p1NoUntrainedMapping.statement .prohibition "未经安全教育、培训的职工"
    (decode := art26p1NoUntrainedMapping.decodeExact "上岗作业" "未经安全教育、培训的，不得上岗作业")
    (prerequisites := ["未经安全教育、培训"])

@[legal_model] def art26p2SpecialTrainScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 26 "2" "矿山企业安全生产的特种作业人员必须接受专门培训")
    "矿山特种作业人员必须接受专门培训。" "限第26条第2款首分句。" [.art26p2SpecialTrain]
@[legal_model] def art26p2SpecialTrainMapping :=
  art26p2SpecialTrainScope.mapSingleExplicit "矿山企业安全生产的特种作业人员必须接受专门培训" [.art26p2SpecialTrain]
@[norm_projection] def art26p2SpecialTrainProjection :=
  art26p2SpecialTrainMapping.statement .duty "矿山企业安全生产的特种作业人员"
    (decode := art26p2SpecialTrainMapping.decodeExact "接受专门培训" "矿山企业安全生产的特种作业人员必须接受专门培训")

@[legal_model] def art26p2SpecialCertScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 26 "2" "经考核合格取得操作资格证书的，方可上岗作业")
    "特种作业人员经考核合格持证后方可上岗。" "限第26条第2款末分句。" [.art26p2SpecialCert]
@[legal_model] def art26p2SpecialCertMapping :=
  art26p2SpecialCertScope.mapSingleExplicit "经考核合格取得操作资格证书的，方可上岗作业" [.art26p2SpecialCert]
@[norm_projection] def art26p2SpecialCertProjection :=
  art26p2SpecialCertMapping.statement .permission "矿山企业安全生产的特种作业人员"
    (decode := art26p2SpecialCertMapping.decodeExact "上岗作业" "经考核合格取得操作资格证书的，方可上岗作业")
    (prerequisites := ["经考核合格取得操作资格证书"])

@[legal_model] def art27p1DirectorScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 27 "1" "矿长必须经过考核，具备安全专业知识，具有领导安全生产和处理矿山事故的能力")
    "矿长须经考核并具备安全专业知识与领导处置能力。" "限第27条第1款。" [.art27p1Director]
@[legal_model] def art27p1DirectorMapping :=
  art27p1DirectorScope.mapSingleExplicit "矿长必须经过考核，具备安全专业知识，具有领导安全生产和处理矿山事故的能力" [.art27p1Director]
@[norm_projection] def art27p1DirectorProjection :=
  art27p1DirectorMapping.statement .duty "矿长"
    (decode := art27p1DirectorMapping.decodeExact "经过考核，具备安全专业知识，具有领导安全生产和处理矿山事故的能力" "矿长必须经过考核，具备安全专业知识，具有领导安全生产和处理矿山事故的能力")

@[legal_model] def art27p2SafetyStaffScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 27 "2" "矿山企业安全工作人员必须具备必要的安全专业知识和矿山安全工作经验")
    "矿山企业安全工作人员须具备必要安全专业知识与工作经验。" "限第27条第2款。" [.art27p2SafetyStaff]
@[legal_model] def art27p2SafetyStaffMapping :=
  art27p2SafetyStaffScope.mapSingleExplicit "矿山企业安全工作人员必须具备必要的安全专业知识和矿山安全工作经验" [.art27p2SafetyStaff]
@[norm_projection] def art27p2SafetyStaffProjection :=
  art27p2SafetyStaffMapping.statement .duty "矿山企业安全工作人员"
    (decode := art27p2SafetyStaffMapping.decodeExact "具备必要的安全专业知识和矿山安全工作经验" "矿山企业安全工作人员必须具备必要的安全专业知识和矿山安全工作经验")

@[legal_model] def art29p1NoMinorsScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 29 "1" "矿山企业不得录用未成年人从事矿山井下劳动")
    "矿山企业不得录用未成年人从事井下劳动。" "限第29条第1款。" [.art29p1NoMinors]
@[legal_model] def art29p1NoMinorsMapping :=
  art29p1NoMinorsScope.mapSingleExplicit "矿山企业不得录用未成年人从事矿山井下劳动" [.art29p1NoMinors]
@[norm_projection] def art29p1NoMinorsProjection :=
  art29p1NoMinorsMapping.statement .prohibition "矿山企业"
    (decode := art29p1NoMinorsMapping.decodeExact "录用未成年人从事矿山井下劳动" "矿山企业不得录用未成年人从事矿山井下劳动")

@[legal_model] def art29p2WomenProtectScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 29 "2" "矿山企业对女职工按照国家规定实行特殊劳动保护")
    "矿山企业对女职工按国家规定实行特殊劳动保护。" "限第29条第2款首分句。" [.art29p2WomenProtect]
@[legal_model] def art29p2WomenProtectMapping :=
  art29p2WomenProtectScope.mapSingleExplicit "矿山企业对女职工按照国家规定实行特殊劳动保护" [.art29p2WomenProtect]
@[norm_projection] def art29p2WomenProtectProjection :=
  art29p2WomenProtectMapping.statement .duty "矿山企业"
    (decode := art29p2WomenProtectMapping.decodeExact "对女职工按照国家规定实行特殊劳动保护" "矿山企业对女职工按照国家规定实行特殊劳动保护")

@[legal_model] def art29p2NoWomenUndergroundScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 29 "2" "不得分配女职工从事矿山井下劳动")
    "矿山企业不得分配女职工从事井下劳动。" "限第29条第2款末分句。" [.art29p2NoWomenUnderground]
@[legal_model] def art29p2NoWomenUndergroundMapping :=
  art29p2NoWomenUndergroundScope.mapSingleExplicit "不得分配女职工从事矿山井下劳动" [.art29p2NoWomenUnderground]
@[norm_projection] def art29p2NoWomenUndergroundProjection :=
  art29p2NoWomenUndergroundMapping.statement .prohibition "矿山企业"
    (decode := art29p2NoWomenUndergroundMapping.decodeExact "分配女职工从事矿山井下劳动" "不得分配女职工从事矿山井下劳动")

@[legal_model] def art36p1RescueScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 36 "1" "发生矿山事故，矿山企业必须立即组织抢救，防止事故扩大，减少人员伤亡和财产损失")
    "发生矿山事故须立即组织抢救防止扩大减少损失。" "限第36条第1款抢救分句。" [.art36p1Rescue]
@[legal_model] def art36p1RescueMapping :=
  art36p1RescueScope.mapSingleExplicit "发生矿山事故，矿山企业必须立即组织抢救，防止事故扩大，减少人员伤亡和财产损失" [.art36p1Rescue]
@[norm_projection] def art36p1RescueProjection :=
  art36p1RescueMapping.statement .duty "矿山企业"
    (decode := art36p1RescueMapping.decodeExact "立即组织抢救，防止事故扩大，减少人员伤亡和财产损失" "发生矿山事故，矿山企业必须立即组织抢救，防止事故扩大，减少人员伤亡和财产损失")
    (prerequisites := ["发生矿山事故"]) (proceduralTiming := some "立即")

@[legal_model] def art36p1ReportScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 36 "1" "对伤亡事故必须立即如实报告劳动行政主管部门和管理矿山企业的主管部门")
    "伤亡事故须立即如实报告劳动行政主管部门和管理矿山企业的主管部门。" "限第36条第1款报告分句。" [.art36p1Report]
@[legal_model] def art36p1ReportMapping :=
  art36p1ReportScope.mapSingleExplicit "对伤亡事故必须立即如实报告劳动行政主管部门和管理矿山企业的主管部门" [.art36p1Report]
@[norm_projection] def art36p1ReportProjection :=
  art36p1ReportMapping.statement .duty "矿山企业"
    (decode := art36p1ReportMapping.decodeExact "立即如实报告劳动行政主管部门和管理矿山企业的主管部门" "对伤亡事故必须立即如实报告劳动行政主管部门和管理矿山企业的主管部门")
    (prerequisites := ["发生矿山事故"]) (proceduralTiming := some "立即")

@[legal_model] def art39p1ClearDangerScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 39 "1" "矿山事故发生后，应当尽快消除现场危险，查明事故原因，提出防范措施。")
    "事故后须尽快消除现场危险、查明原因并提出防范措施。" "限第39条第1款首句。" [.art39p1ClearDanger]
@[legal_model] def art39p1ClearDangerMapping :=
  art39p1ClearDangerScope.mapSingleExplicit "矿山事故发生后，应当尽快消除现场危险，查明事故原因，提出防范措施。" [.art39p1ClearDanger]
@[norm_projection] def art39p1ClearDangerProjection :=
  art39p1ClearDangerMapping.statement .duty "矿山企业"
    (decode := art39p1ClearDangerMapping.decodeExact "尽快消除现场危险，查明事故原因，提出防范措施" "矿山事故发生后，应当尽快消除现场危险，查明事故原因，提出防范措施。")
    (prerequisites := ["矿山事故发生后"]) (proceduralTiming := some "尽快")

@[legal_model] def art39p1ResumeScope : LegalModel (List MineSafetyNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_06_008", "2009-08-27"⟩ 39 "1" "现场危险消除后，方可恢复生产。")
    "现场危险消除后方可恢复生产。" "限第39条第1款末句。" [.art39p1Resume]
@[legal_model] def art39p1ResumeMapping :=
  art39p1ResumeScope.mapSingleExplicit "现场危险消除后，方可恢复生产。" [.art39p1Resume]
@[norm_projection] def art39p1ResumeProjection :=
  art39p1ResumeMapping.statement .permission "矿山企业"
    (decode := art39p1ResumeMapping.decodeExact "恢复生产" "现场危险消除后，方可恢复生产。")
    (prerequisites := ["现场危险消除后"])

end CnLaw.Semantics.MineSafety.Production
