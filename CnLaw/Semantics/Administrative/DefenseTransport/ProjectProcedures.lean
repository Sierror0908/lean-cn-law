import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国防交通法》规划报批与贯彻国防要求的项目程序
2016年9月3日通过，2017年1月1日起施行。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202307/t20230724_3205417.html

第16条第1款检查规划编报，第26、31条检查具体项目提出，
第29条第1款区分类别范围确定与公布，第27条第1款、第32条比较协商与签约。
每次核对同一事项。主体资格或事项适用性未经肯定时不评判该主体履行情况。
否定仅表示所核环节不齐，不能推断行为无效或主体免责。
-/

namespace CnLaw.Semantics.Administrative.DefenseTransport.ProjectProcedures
open CnLaw CnLaw.Organization

/-- 两个事件在同一程序中的先后位次，非日期。无法确定先后时不填，
同位次仅指已证实同时。只比较已发生的事件，不据缺证推定未实施。 -/
@[legal_auxiliary "通用的可缺失整数序对比较，不指定事件及其法律效果"]
def strictlyOrdered : Option (Nat × Nat) → FactStatus
  | none => .undetermined
  | some (a, b) => FactStatus.ofBool (decide (a < b))

@[legal_auxiliary "通用证据筛选，只在适用性获肯定时返回待查结果"]
def assessed (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

@[legal_model] def planSubmission :
    LegalModel (FactStatus → FactStatus → Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_061", "2016-09-03"⟩ 16 "1"
        "国防交通工程设施建设规划，由县级以上人民政府国防交通主管机构会同本级人民政府交通主管部门编制，经本级人民政府发展改革部门审核后，报本级人民政府批准。"
     methods := [.literal]
     conclusion := "县级以上国防交通主管机构与本级交通主管部门共同编制，本级发展改革部门审核须先于报本级政府批准。"
     scopeNote := "只核编制参与及审核与报批的顺序，不推定批准结果，不判断第2、3款。"
     externalFacts := ["牵头机构是否属于县级以上人民政府，是否会同本级交通主管部门编制，本级发展改革部门审核和报本级政府批准的位次。"] },
   fun competent joint steps => assessed competent (joint.and (strictlyOrdered steps))⟩

/-- 报请批准不等于获批。同级共同编制和严格先后均不可省。 -/
theorem plan_submission_iff (c j : FactStatus) (a b : Nat) :
    planSubmission.expected c j (some (a,b)) = .established ↔
      c = .established ∧ j = .established ∧ a < b := by
  cases c <;> cases j <;> by_cases h : a < b <;>
    simp [planSubmission, assessed, strictlyOrdered, h, FactStatus.ofBool] <;> decide

theorem plan_order_boundary (n : Nat) :
    planSubmission.expected .established .established (some (n,n+1)) = .established ∧
    planSubmission.expected .established .established (some (n,n)) = .negated ∧
    planSubmission.expected .established .established (some (n+1,n)) = .negated := by
  simp [planSubmission, assessed, strictlyOrdered,
    Nat.not_lt_of_ge (Nat.le_succ n), FactStatus.ofBool] <;> decide

theorem plan_order_unknown (c j : FactStatus) :
    planSubmission.expected c j none = .undetermined ↔
      c ≠ .established ∨ j ≠ .negated := by
  cases c <;> cases j <;> decide

/-- 两类项目均向有关军事机关及时通报并征求意见。序对分别记汇总和提出。
通报与征求之间不另加严格先后，也不把征求意见解释为取得同意。 -/
@[legal_model] def proposalSteps (competent notified consulted : FactStatus)
    (steps : Option (Nat × Nat)) : FactStatus :=
  assessed competent (notified.and (consulted.and (strictlyOrdered steps)))

@[legal_model] def facilityProposal :
    LegalModel (FactStatus → FactStatus → FactStatus → Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_061", "2016-09-03"⟩ 26 "1"
        "县级以上人民政府国防交通主管机构应当及时向有关军事机关通报交通工程设施建设情况，并征求其贯彻国防要求的意见，汇总后提出需要贯彻国防要求的具体项目。"
     methods := [.literal]
     conclusion := "及时通报交通工程设施建设情况并征求贯彻国防要求的意见，汇总后才能提出具体项目。"
     scopeNote := "仅核具体项目提出程序，不将提出视为协商完成。"
     externalFacts := ["县级以上人民政府国防交通主管机构身份、向有关军事机关及时通报及征求意见、汇总和提出位次。"] },
   proposalSteps⟩

theorem facility_proposal_iff (c t r : FactStatus) (a b : Nat) :
    facilityProposal.expected c t r (some (a,b)) = .established ↔
      c = .established ∧ t = .established ∧ r = .established ∧ a < b := by
  cases c <;> by_cases h : a < b <;>
    simp [facilityProposal, proposalSteps, assessed, FactStatus.and_eq_established_iff,
      strictlyOrdered, FactStatus.ofBool, h]

@[legal_model] def carrierProposal :
    LegalModel (FactStatus → FactStatus → FactStatus → Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_061", "2016-09-03"⟩ 31 "1"
        "县级以上人民政府国防交通主管机构应当及时将掌握的民用运载工具基本情况通报有关军事机关，并征求其贯彻国防要求的意见，汇总后提出需要贯彻国防要求的民用运载工具的具体项目。"
     methods := [.literal]
     conclusion := "及时通报掌握的民用运载工具基本情况并征求贯彻国防要求的意见，汇总后才能提出具体项目。"
     scopeNote := "仅核具体项目提出程序，不将提出视为协商完成。"
     externalFacts := ["县级以上人民政府国防交通主管机构身份、向有关军事机关及时通报及征求意见、汇总和提出位次。"] },
   proposalSteps⟩

theorem proposals_missing_order (c t r : FactStatus) :
    (facilityProposal.expected c t r none = .undetermined ∧
     carrierProposal.expected c t r none = .undetermined) ↔
      c ≠ .established ∨ (t ≠ .negated ∧ r ≠ .negated) := by
  cases c <;> cases t <;> cases r <;> decide

theorem proposal_order_boundary (n : Nat) :
    facilityProposal.expected .established .established .established (some (n,n+1)) = .established ∧
    facilityProposal.expected .established .established .established (some (n,n)) = .negated ∧
    facilityProposal.expected .established .established .established (some (n+1,n)) = .negated ∧
    carrierProposal.expected .established .established .established (some (n+1,n)) = .negated ∧
    carrierProposal.expected .established .established .established (some (n,n)) = .negated ∧
    carrierProposal.expected .established .established .established (some (n,n+1)) = .established := by
  simp [facilityProposal, carrierProposal, proposalSteps, assessed, strictlyOrdered,
    Nat.not_lt_of_ge (Nat.le_succ n), FactStatus.ofBool] <;> decide

/-- 会同方按本条所指职能区分。前三类为协商时的本级政府部门，
军事机关为有关军事机关，最后两类只参与全国类别和范围的确定。 -/
@[legal_model, legal_non_action] inductive Partner where
  | development
  | finance
  | transport
  | militaryAuthority
  | councilDepartments
  | militaryDepartments
  deriving DecidableEq, Repr

@[legal_model] def nationalPartners :
    LegalModel (List Partner) :=
  ⟨{ source := .inEdition ⟨"cn_04_061", "2016-09-03"⟩ 29 "1"
        "国务院有关部门和军队有关部门"
     methods := [.literal]
     conclusion := "逐一核对会同方，不能以其中一个部门代替其他部门。"
     scopeNote := "只列会同方，牵头主体和协商相对方另核。"
     externalFacts := ["各部门实际参与及法定身份。"] },
   [.councilDepartments, .militaryDepartments]⟩

@[legal_model] def nationalPartnersMapping : LegalModel.EnumerationMapping nationalPartners :=
  { entries := [("国务院有关部门", [.councilDepartments]),
      ("军队有关部门", [.militaryDepartments])] }

@[legal_model] def carrierScope :
    LegalModel (FactStatus → FactStatus → (Partner → FactStatus) → FactStatus → FactStatus →
      FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_061", "2016-09-03"⟩ 29 "1"
        "国家国防交通主管机构应当根据国防需要，会同国务院有关部门和军队有关部门，确定需要贯彻国防要求的民用运载工具的类别和范围，及时向社会公布。"
     methods := [.literal]
     conclusion := "国家国防交通主管机构根据国防需要会同两方确定类别和范围。分别检查确定环节及连同及时向社会公布在内的完整程序。"
     scopeNote := "只核类别和范围，不把公布当作具体项目提出或征用。"
     externalFacts := ["国家主管机构身份、以国防需要为据、各方参与、类别及范围确定、及时向社会公布。"] },
   fun national need joined category extent published =>
     let fixed := need.and ((FactStatus.all (nationalPartners.expected.map joined)).and
       (category.and extent))
     (assessed national fixed, assessed national (fixed.and published))⟩

theorem public_scope_iff (n d : FactStatus) (p : Partner → FactStatus) (c e a : FactStatus) :
    (carrierScope.expected n d p c e a).2 = .established ↔
      n = .established ∧ d = .established ∧ p .councilDepartments = .established ∧
      p .militaryDepartments = .established ∧ c = .established ∧ e = .established ∧
      a = .established := by
  cases n <;> simp [carrierScope, assessed, nationalPartners, FactStatus.all,
    FactStatus.and_eq_established_iff, and_assoc]

/-- 合并核对全国公布和具体项目提出，及时公布不能替代向军事机关通报。 -/
theorem carrier_proposal_and_publication (published c t r : FactStatus) (a b : Nat) :
    ((carrierScope.expected .established .established (fun _ => .established)
      .established .established published).2 = .established ∧
      carrierProposal.expected c t r (some (a,b)) = .established) ↔
      published = .established ∧ c = .established ∧ t = .established ∧
      r = .established ∧ a < b := by
  rw [public_scope_iff]
  cases c <;> by_cases h : a < b <;>
    simp [carrierProposal, proposalSteps, assessed, FactStatus.and_eq_established_iff,
      strictlyOrdered, FactStatus.ofBool, h]

theorem publication_separate (a : FactStatus) :
    carrierScope.expected .established .established (fun _ => .established)
      .established .established a = (.established, a) := by
  cases a <;> rfl

@[legal_model] def facilityPartners :
    LegalModel (List Partner) :=
  ⟨{ source := .inEdition ⟨"cn_04_061", "2016-09-03"⟩ 27 "1"
        "本级人民政府发展改革部门、财政部门、交通主管部门和有关军事机关"
     methods := [.literal]
     conclusion := "逐一核对会同方，不能以其中一个部门代替其他部门。"
     scopeNote := "只列会同方，牵头主体和协商相对方另核。"
     externalFacts := ["各部门实际参与及法定身份。"] },
   [.development, .finance, .transport, .militaryAuthority]⟩

@[legal_model] def facilityPartnersMapping : LegalModel.EnumerationMapping facilityPartners :=
  { entries := [("本级人民政府发展改革部门", [.development]),
      ("财政部门", [.finance]),
      ("交通主管部门", [.transport]),
      ("有关军事机关", [.militaryAuthority])] }

@[legal_model] def carrierPartners :
    LegalModel (List Partner) :=
  ⟨{ source := .inEdition ⟨"cn_04_061", "2016-09-03"⟩ 32 "1"
        "本级人民政府财政部门、交通主管部门和有关军事机关"
     methods := [.literal]
     conclusion := "逐一核对会同方，不能以其中一个部门代替其他部门。"
     scopeNote := "只列会同方，牵头主体和协商相对方另核。"
     externalFacts := ["各部门实际参与及法定身份。"] },
   [.finance, .transport, .militaryAuthority]⟩

@[legal_model] def carrierPartnersMapping : LegalModel.EnumerationMapping carrierPartners :=
  { entries := [("本级人民政府财政部门", [.finance]),
      ("交通主管部门", [.transport]),
      ("有关军事机关", [.militaryAuthority])] }

@[legal_model] def facilityTerms :
    LegalModel (FactStatus → FactStatus → (Partner → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_061", "2016-09-03"⟩ 27 "1"
        "对需要贯彻国防要求的交通工程设施建设项目，由有关人民政府国防交通主管机构会同本级人民政府发展改革部门、财政部门、交通主管部门和有关军事机关，与建设单位协商确定贯彻国防要求的具体事宜。"
     methods := [.literal]
     conclusion := "有关政府国防交通主管机构须会同四方，与建设单位协商确定具体事宜。"
     scopeNote := "限需要贯彻国防要求的交通工程设施建设项目，不判断其他规定是否要求签约。"
     externalFacts := ["项目适用性、有关人民政府国防交通主管机构身份、会同事实及与建设单位协商确定的结果。"] },
   fun required competent joined agreed =>
     assessed (required.and competent)
       ((FactStatus.all (facilityPartners.expected.map joined)).and agreed)⟩

@[legal_model] def carrierTerms :
    LegalModel (FactStatus → FactStatus → (Partner → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_061", "2016-09-03"⟩ 32 "1"
        "对需要贯彻国防要求的民用运载工具的具体项目，由县级以上人民政府国防交通主管机构会同本级人民政府财政部门、交通主管部门和有关军事机关，与有关公民和组织协商确定贯彻国防要求的具体事宜，并签订相关协议。"
     methods := [.literal]
     conclusion := "县级以上人民政府国防交通主管机构须会同三方，与有关公民和组织协商确定具体事宜，并签订相关协议。"
     scopeNote := "限需要贯彻国防要求的民用运载工具具体项目，只核本条程序，不判断协议效力。"
     externalFacts := ["项目适用性、法定牵头资格、各方参与、与有关公民和组织协商确定的结果及相关协议签订事实。"] },
   fun required competent joined agreed signed =>
     assessed (required.and competent)
       ((FactStatus.all (carrierPartners.expected.map joined)).and (agreed.and signed))⟩

theorem facility_terms_iff (r c : FactStatus) (p : Partner → FactStatus) (a : FactStatus) :
    facilityTerms.expected r c p a = .established ↔
      r = .established ∧ c = .established ∧ p .development = .established ∧
      p .finance = .established ∧ p .transport = .established ∧
      p .militaryAuthority = .established ∧ a = .established := by
  cases r <;> cases c <;> simp [facilityTerms, assessed, facilityPartners, FactStatus.all,
    FactStatus.and_eq_established_iff, and_assoc]

theorem carrier_terms_iff (r c : FactStatus) (p : Partner → FactStatus) (a s : FactStatus) :
    carrierTerms.expected r c p a s = .established ↔
      r = .established ∧ c = .established ∧ p .finance = .established ∧
      p .transport = .established ∧ p .militaryAuthority = .established ∧
      a = .established ∧ s = .established := by
  cases r <;> cases c <;> simp [carrierTerms, assessed, carrierPartners, FactStatus.all,
    FactStatus.and_eq_established_iff, and_assoc]

/-- 共同三方都参加且已协商确定时，改变发展改革部门参与事实及签约事实，
两条分别随不同事实变化。未列入会同名单也不表示禁止参加。 -/
theorem distinct_requirements (d s : FactStatus) :
    let p : Partner → FactStatus := fun role => if role = .development then d else .established
    facilityTerms.expected .established .established p .established = d ∧
    carrierTerms.expected .established .established p .established s = s := by
  cases d <;> cases s <;> decide

theorem unconfirmed_lead (r c : FactStatus) (h : c ≠ .established)
    (p : Partner → FactStatus) (a s : FactStatus) :
    facilityTerms.expected r c p a = .undetermined ∧
    carrierTerms.expected r c p a s = .undetermined := by
  cases r <;> cases c <;> first | contradiction | exact ⟨rfl, rfl⟩

example : carrierTerms.expected .established .established (fun _ => .established)
    .established .negated = .negated := by decide

example : carrierScope.expected .negated .established (fun _ => .established)
    .established .established .established = (.undetermined, .undetermined) := by decide

-- 相近程序分属不同条文，连同三份会同方名单一起校验条号，防止错挂。
example :
    [planSubmission.reading.source, facilityProposal.reading.source,
     facilityPartners.reading.source, facilityTerms.reading.source,
     nationalPartners.reading.source, carrierScope.reading.source,
     carrierProposal.reading.source, carrierPartners.reading.source,
     carrierTerms.reading.source].map (fun src => src.provision.article) =
      [16, 26, 27, 27, 29, 29, 31, 32, 32] := by rfl

/-! ## NormVerify 逐条原文—规则机器对照投影（第16、26、27、29、31、32条） -/

/-- 第16条第1款国防交通工程设施建设规划编制、审核与报批程序。 -/
@[legal_model, legal_non_action] inductive Art16p1PlanProc where
  | compileReviewAndSubmitPlan
  deriving DecidableEq, Repr

@[legal_model] def art16p1Scope : LegalModel (List Art16p1PlanProc) :=
  ⟨planSubmission.reading, [.compileReviewAndSubmitPlan]⟩

@[legal_model] def art16p1Mapping : LegalModel.EnumerationMapping art16p1Scope :=
  art16p1Scope.mapSingle
    "国防交通工程设施建设规划，由县级以上人民政府国防交通主管机构会同本级人民政府交通主管部门编制，经本级人民政府发展改革部门审核后，报本级人民政府批准"

@[norm_projection] def art16p1Projection : LegalModel.EnumerationProjection art16p1Scope :=
  art16p1Mapping.statement .procedure "县级以上人民政府国防交通主管机构会同本级人民政府交通主管部门"
    (decode := art16p1Mapping.decodeExact
      "编制国防交通工程设施建设规划，经本级人民政府发展改革部门审核后，报本级人民政府批准"
      "国防交通工程设施建设规划，由县级以上人民政府国防交通主管机构会同本级人民政府交通主管部门编制，经本级人民政府发展改革部门审核后，报本级人民政府批准")

/-- 第16条第2款下级国防交通工程设施建设规划依据上一级规划编制义务。 -/
@[legal_model, legal_non_action] inductive Art16p2LowerDuty where
  | followUpperLevelPlan
  deriving DecidableEq, Repr

@[legal_model] def art16p2Scope : LegalModel (List Art16p2LowerDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 16) "2"
    "下级国防交通工程设施建设规划应当依据上一级国防交通工程设施建设规划编制。").literalModel
    "下级国防交通工程设施建设规划应当依据上一级规划编制。"
    "对应第16条第2款。"
    [.followUpperLevelPlan]

@[legal_model] def art16p2Mapping : LegalModel.EnumerationMapping art16p2Scope :=
  art16p2Scope.mapSingle "下级国防交通工程设施建设规划应当依据上一级国防交通工程设施建设规划编制"

@[norm_projection] def art16p2Projection : LegalModel.EnumerationProjection art16p2Scope :=
  art16p2Mapping.statement .duty "下级国防交通工程设施建设规划编制单位"
    (decode := art16p2Mapping.decodeWrapped "下级国防交通工程设施建设规划应当")
    (prerequisites := ["编制下级国防交通工程设施建设规划"])

/-- 第16条第3款前句：编制国防交通工程设施建设规划征求军事机关与有关部门意见程序。 -/
@[legal_model, legal_non_action] inductive Art16p3ConsultProc where
  | consultMilitaryAndDepartments
  deriving DecidableEq, Repr

@[legal_model] def art16p3ConsultScope : LegalModel (List Art16p3ConsultProc) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 16) "3"
    "编制国防交通工程设施建设规划，应当征求有关军事机关和本级人民政府有关部门的意见。").literalModel
    "编制国防交通工程设施建设规划应当征求有关军事机关和本级人民政府有关部门的意见。"
    "对应第16条第3款第1句。"
    [.consultMilitaryAndDepartments]

@[legal_model] def art16p3ConsultMapping : LegalModel.EnumerationMapping art16p3ConsultScope :=
  art16p3ConsultScope.mapSingle "编制国防交通工程设施建设规划，应当征求有关军事机关和本级人民政府有关部门的意见"

@[norm_projection] def art16p3ConsultProjection :
    LegalModel.EnumerationProjection art16p3ConsultScope :=
  art16p3ConsultMapping.statement .procedure "编制国防交通工程设施建设规划的单位"
    (decode := art16p3ConsultMapping.decodeWrapped "编制国防交通工程设施建设规划，应当")
    (prerequisites := ["编制国防交通工程设施建设规划"])

/-- 第16条第3款后句：编制综合交通运输规划征求国防交通主管机构意见并纳入相关内容义务。 -/
@[legal_model, legal_non_action] inductive Art16p3IntegrateDuty where
  | consultAndIncludeDefenseContent
  deriving DecidableEq, Repr

@[legal_model] def art16p3IntegrateScope : LegalModel (List Art16p3IntegrateDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 16) "3"
    "县级以上人民政府有关部门编制综合交通运输体系发展规划和交通工程设施建设规划，应当征求本级人民政府国防交通主管机构的意见，并纳入国防交通工程设施建设的相关内容。").literalModel
    "县级以上人民政府有关部门编制相关规划应当征求国防交通主管机构意见并纳入国防交通建设内容。"
    "对应第16条第3款第2句。"
    [.consultAndIncludeDefenseContent]

@[legal_model] def art16p3IntegrateMapping : LegalModel.EnumerationMapping art16p3IntegrateScope :=
  art16p3IntegrateScope.mapSingle
    "县级以上人民政府有关部门编制综合交通运输体系发展规划和交通工程设施建设规划，应当征求本级人民政府国防交通主管机构的意见，并纳入国防交通工程设施建设的相关内容"

@[norm_projection] def art16p3IntegrateProjection :
    LegalModel.EnumerationProjection art16p3IntegrateScope :=
  art16p3IntegrateMapping.statement .duty "县级以上人民政府有关部门"
    (decode := art16p3IntegrateMapping.decodeWrapped "县级以上人民政府有关部门")
    (prerequisites := ["编制综合交通运输体系发展规划和交通工程设施建设规划"])

/-- 第26条及时通报交通工程设施建设情况、征求意见并汇总提出具体项目义务。 -/
@[legal_model, legal_non_action] inductive Art26ProposalDuty where
  | notifyConsultAndProposeFacilityProjects
  deriving DecidableEq, Repr

@[legal_model] def art26Scope : LegalModel (List Art26ProposalDuty) :=
  ⟨facilityProposal.reading, [.notifyConsultAndProposeFacilityProjects]⟩

@[legal_model] def art26Mapping : LegalModel.EnumerationMapping art26Scope :=
  art26Scope.mapSingle
    "县级以上人民政府国防交通主管机构应当及时向有关军事机关通报交通工程设施建设情况，并征求其贯彻国防要求的意见，汇总后提出需要贯彻国防要求的具体项目"

@[norm_projection] def art26Projection : LegalModel.EnumerationProjection art26Scope :=
  art26Mapping.statement .duty "县级以上人民政府国防交通主管机构"
    (decode := art26Mapping.decodeWrapped "县级以上人民政府国防交通主管机构应当")
    (proceduralTiming := some "及时")

/-- 第27条第1款前置对象范围词项映射（补全上游抽取省略句首部分）。 -/
@[legal_model, legal_non_action] inductive Art27p1Premise where
  | defenseRequiredFacilityProject
  deriving DecidableEq, Repr

@[legal_model] def art27p1PremiseScope : LegalModel (List Art27p1Premise) :=
  ⟨facilityTerms.reading, [.defenseRequiredFacilityProject]⟩

@[legal_model] def art27p1PremiseMapping : LegalModel.EnumerationMapping art27p1PremiseScope :=
  art27p1PremiseScope.mapSingle "对需要贯彻国防要求的交通工程设施建设项目"

/-- 第27条第1款与建设单位协商确定贯彻国防要求具体事宜程序。 -/
@[legal_model, legal_non_action] inductive Art27p1NegotiateProc where
  | negotiateFacilityDefenseDetails
  deriving DecidableEq, Repr

@[legal_model] def art27p1NegotiateScope : LegalModel (List Art27p1NegotiateProc) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 27) "1"
    "由有关人民政府国防交通主管机构会同本级人民政府发展改革部门、财政部门、交通主管部门和有关军事机关，与建设单位协商确定贯彻国防要求的具体事宜。").literalModel
    "有关人民政府国防交通主管机构会同四部门与建设单位协商确定贯彻国防要求的具体事宜。"
    "对应第27条第1款抽取记录。"
    [.negotiateFacilityDefenseDetails]

@[legal_model] def art27p1NegotiateMapping : LegalModel.EnumerationMapping art27p1NegotiateScope :=
  art27p1NegotiateScope.mapSingle
    "由有关人民政府国防交通主管机构会同本级人民政府发展改革部门、财政部门、交通主管部门和有关军事机关，与建设单位协商确定贯彻国防要求的具体事宜"

@[norm_projection] def art27p1NegotiateProjection :
    LegalModel.EnumerationProjection art27p1NegotiateScope :=
  art27p1NegotiateMapping.statement .procedure
    "有关人民政府国防交通主管机构会同本级人民政府发展改革部门、财政部门、交通主管部门和有关军事机关"
    (decode := art27p1NegotiateMapping.decodeWrapped
      "由有关人民政府国防交通主管机构会同本级人民政府发展改革部门、财政部门、交通主管部门和有关军事机关，")
    (prerequisites := ["对需要贯彻国防要求的交通工程设施建设项目"])

/-- 第27条第2款前句：因贯彻国防要求增加的费用由国家承担义务。 -/
@[legal_model, legal_non_action] inductive Art27p2CostDuty where
  | stateBearsAddedDefenseCost
  deriving DecidableEq, Repr

@[legal_model] def art27p2CostScope : LegalModel (List Art27p2CostDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 27) "2"
    "交通工程设施新建、改建、扩建项目因贯彻国防要求增加的费用由国家承担。").literalModel
    "交通工程设施新建、改建、扩建项目因贯彻国防要求增加的费用由国家承担。"
    "对应第27条第2款第1句。"
    [.stateBearsAddedDefenseCost]

@[legal_model] def art27p2CostMapping : LegalModel.EnumerationMapping art27p2CostScope :=
  art27p2CostScope.mapSingle "交通工程设施新建、改建、扩建项目因贯彻国防要求增加的费用由国家承担"

@[norm_projection] def art27p2CostProjection :
    LegalModel.EnumerationProjection art27p2CostScope :=
  art27p2CostMapping.statement .duty "国家"
    (decode := art27p2CostMapping.decodeExact
      "承担因贯彻国防要求增加的费用"
      "交通工程设施新建、改建、扩建项目因贯彻国防要求增加的费用由国家承担")
    (prerequisites := ["交通工程设施新建、改建、扩建项目因贯彻国防要求增加费用"])

/-- 第27条第2款后句：有关部门对项目实施予以支持和保障义务。 -/
@[legal_model, legal_non_action] inductive Art27p2SupportDuty where
  | supportProjectImplementation
  deriving DecidableEq, Repr

@[legal_model] def art27p2SupportScope : LegalModel (List Art27p2SupportDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 27) "2"
    "有关部门应当对项目的实施予以支持和保障。").literalModel
    "有关部门应当对项目的实施予以支持和保障。"
    "对应第27条第2款第2句。"
    [.supportProjectImplementation]

@[legal_model] def art27p2SupportMapping : LegalModel.EnumerationMapping art27p2SupportScope :=
  art27p2SupportScope.mapSingle "有关部门应当对项目的实施予以支持和保障"

@[norm_projection] def art27p2SupportProjection :
    LegalModel.EnumerationProjection art27p2SupportScope :=
  art27p2SupportMapping.statement .duty "有关部门"
    (decode := art27p2SupportMapping.decodeWrapped "有关部门应当")

/-- 第29条第1款确定需要贯彻国防要求的民用运载工具类别范围并及时公布义务。 -/
@[legal_model, legal_non_action] inductive Art29p1ScopeDuty where
  | determineAndPublishCarrierScope
  deriving DecidableEq, Repr

@[legal_model] def art29p1Scope : LegalModel (List Art29p1ScopeDuty) :=
  ⟨carrierScope.reading, [.determineAndPublishCarrierScope]⟩

@[legal_model] def art29p1Mapping : LegalModel.EnumerationMapping art29p1Scope :=
  art29p1Scope.mapSingle
    "国家国防交通主管机构应当根据国防需要，会同国务院有关部门和军队有关部门，确定需要贯彻国防要求的民用运载工具的类别和范围，及时向社会公布"

@[norm_projection] def art29p1Projection : LegalModel.EnumerationProjection art29p1Scope :=
  art29p1Mapping.statement .duty "国家国防交通主管机构"
    (decode := art29p1Mapping.decodeWrapped "国家国防交通主管机构应当根据国防需要，")
    (prerequisites := ["根据国防需要"])
    (proceduralTiming := some "及时")

/-- 第29条第2款国家鼓励建造、购置、经营规定类别和范围内的民用运载工具及其相关设备。 -/
@[legal_model, legal_non_action] inductive Art29p2EncouragePurpose where
  | encourageCivilianCarrierProvision
  deriving DecidableEq, Repr

@[legal_model] def art29p2Scope : LegalModel (List Art29p2EncouragePurpose) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 29) "2"
    "国家鼓励公民和组织建造、购置、经营前款规定的类别和范围内的民用运载工具及其相关设备。").literalModel
    "国家鼓励公民和组织建造、购置、经营规定类别和范围内的民用运载工具及其相关设备。"
    "对应第29条第2款。"
    [.encourageCivilianCarrierProvision]

@[legal_model] def art29p2Mapping : LegalModel.EnumerationMapping art29p2Scope :=
  art29p2Scope.mapSingle
    "国家鼓励公民和组织建造、购置、经营前款规定的类别和范围内的民用运载工具及其相关设备"

@[norm_projection] def art29p2Projection : LegalModel.EnumerationProjection art29p2Scope :=
  art29p2Mapping.statement .purpose "国家"
    (decode := art29p2Mapping.decodeWrapped "国家")

/-- 第31条及时通报民用运载工具基本情况、征求意见并汇总提出具体项目义务。 -/
@[legal_model, legal_non_action] inductive Art31ProposalDuty where
  | notifyConsultAndProposeCarrierProjects
  deriving DecidableEq, Repr

@[legal_model] def art31Scope : LegalModel (List Art31ProposalDuty) :=
  ⟨carrierProposal.reading, [.notifyConsultAndProposeCarrierProjects]⟩

@[legal_model] def art31Mapping : LegalModel.EnumerationMapping art31Scope :=
  art31Scope.mapSingle
    "县级以上人民政府国防交通主管机构应当及时将掌握的民用运载工具基本情况通报有关军事机关，并征求其贯彻国防要求的意见，汇总后提出需要贯彻国防要求的民用运载工具的具体项目"

@[norm_projection] def art31Projection : LegalModel.EnumerationProjection art31Scope :=
  art31Mapping.statement .duty "县级以上人民政府国防交通主管机构"
    (decode := art31Mapping.decodeWrapped "县级以上人民政府国防交通主管机构应当")
    (proceduralTiming := some "及时")

/-- 第32条前置对象范围词项映射（补全上游抽取省略句首部分）。 -/
@[legal_model, legal_non_action] inductive Art32Premise where
  | defenseRequiredCarrierProject
  deriving DecidableEq, Repr

@[legal_model] def art32PremiseScope : LegalModel (List Art32Premise) :=
  ⟨carrierTerms.reading, [.defenseRequiredCarrierProject]⟩

@[legal_model] def art32PremiseMapping : LegalModel.EnumerationMapping art32PremiseScope :=
  art32PremiseScope.mapSingle "对需要贯彻国防要求的民用运载工具的具体项目"

/-- 第32条与有关公民和组织协商确定具体事宜并签订相关协议程序。 -/
@[legal_model, legal_non_action] inductive Art32NegotiateProc where
  | negotiateAndSignCarrierAgreement
  deriving DecidableEq, Repr

@[legal_model] def art32NegotiateScope : LegalModel (List Art32NegotiateProc) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_061", "2016-09-03"⟩ (.ordinary 32) "1"
    "由县级以上人民政府国防交通主管机构会同本级人民政府财政部门、交通主管部门和有关军事机关，与有关公民和组织协商确定贯彻国防要求的具体事宜，并签订相关协议。").literalModel
    "县级以上人民政府国防交通主管机构会同三部门与有关公民和组织协商确定具体事宜并签订协议。"
    "对应第32条抽取记录。"
    [.negotiateAndSignCarrierAgreement]

@[legal_model] def art32NegotiateMapping : LegalModel.EnumerationMapping art32NegotiateScope :=
  art32NegotiateScope.mapSingle
    "由县级以上人民政府国防交通主管机构会同本级人民政府财政部门、交通主管部门和有关军事机关，与有关公民和组织协商确定贯彻国防要求的具体事宜，并签订相关协议"

@[norm_projection] def art32NegotiateProjection :
    LegalModel.EnumerationProjection art32NegotiateScope :=
  art32NegotiateMapping.statement .procedure
    "县级以上人民政府国防交通主管机构会同本级人民政府财政部门、交通主管部门和有关军事机关"
    (decode := art32NegotiateMapping.decodeWrapped
      "由县级以上人民政府国防交通主管机构会同本级人民政府财政部门、交通主管部门和有关军事机关，")
    (prerequisites := ["对需要贯彻国防要求的民用运载工具的具体项目"])

end CnLaw.Semantics.Administrative.DefenseTransport.ProjectProcedures
