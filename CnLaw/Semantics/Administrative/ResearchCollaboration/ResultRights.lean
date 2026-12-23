import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国促进科技成果转化法》职务成果与合作转化
2015年修正，2015-10-01施行。https://www.most.gov.cn/xxgk/xinxifenlei/fdzdgknr/fgzc/flfg/201512/t20151204_122621.html

第2、19、42条从同一成果与单位的关系判断个人行为。
第40、41条分别核对合作各方的权益和保密义务。未触发某一条的效果
不说明行为当然合法。所有事实均区分已证实、已否定与待核定。
-/

namespace CnLaw.Semantics.ResearchCollaboration.ResultRights
open CnLaw CnLaw.Organization

/-- 逐项核定成果的来源、实用价值及与所查单位的联系。 -/
@[legal_model] structure ResultFacts where
  fromResearchAndDevelopment : FactStatus
  practical : FactStatus
  assignedTask : FactStatus
  mainlyUnitResources : FactStatus

@[legal_model] def serviceResult : LegalModel (ResultFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-08-29", 2, "1"⟩,
        "本法所称科技成果，是指通过科学研究与技术开发所产生的具有实用价值的成果。职务科技成果，是指执行研究开发机构、高等院校和企业等单位的工作任务，或者主要是利用上述单位的物质技术条件所完成的科技成果。"⟩
     methods := [.literal]
     conclusion := "先符合科技成果定义，再查执行单位任务或主要利用单位物质技术条件，二者有一即可。"
     scopeNote := "单位不限于列举的三类。限本法职务科技成果，不判断专利申请权。"
     externalFacts := ["研发来源、实用价值、任务归属和资源利用是否达到主要程度。"] },
   fun f => (f.fromResearchAndDevelopment.and f.practical).and
     (f.assignedTask.or f.mainlyUnitResources)⟩

theorem service_iff (f : ResultFacts) :
    serviceResult.expected f = .established ↔
      (f.fromResearchAndDevelopment = .established ∧ f.practical = .established) ∧
      (f.assignedTask = .established ∨ f.mainlyUnitResources = .established) := by
  simp only [serviceResult, FactStatus.and_eq_established_iff]
  cases f.assignedTask <;> cases f.mainlyUnitResources <;> simp [FactStatus.or]

theorem unverified_resources (task : FactStatus) :
    serviceResult.expected ⟨.established, .established, task, .undetermined⟩ =
      if task = .established then .established else .undetermined := by
  cases task <;> decide

/-- 取得事实包括单位为国家设立的研究开发机构或高等院校。
协议须涵盖所查转化活动。返回可依约转化且单位应予支持的条件。 -/
@[legal_model] def agreedConversion :
    LegalModel (ResultFacts → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-08-29", 19, "1"⟩,
        "国家设立的研究开发机构、高等院校所取得的职务科技成果，完成人和参加人在不变更职务科技成果权属的前提下，可以根据与本单位的协议进行该项科技成果的转化，并享有协议规定的权益。该单位对上述科技成果转化活动应当予以支持。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨serviceResult.reading.source, .relatedProvision, "先依本法判断职务属性。"⟩]
     conclusion := "完成人、参加人均可依约转化，但须保持权属不变。单位的支持义务指向该项活动。"
     scopeNote := "仅判断本款依据，协议具体权益另核。"
     externalFacts := ["该类单位已取得成果、行为人是完成人或参加人、权属不变、活动符合与本单位的协议。"] },
   fun f acquired eligible unchanged covered =>
     (((serviceResult.expected f).and acquired).and eligible).and (unchanged.and covered)⟩

theorem support_iff (f : ResultFacts) (a e u c : FactStatus) :
    agreedConversion.expected f a e u c = .established ↔
      ((serviceResult.expected f = .established ∧ a = .established) ∧ e = .established) ∧
      (u = .established ∧ c = .established) := by
  simp only [agreedConversion, FactStatus.and_eq_established_iff]

theorem change_blocks_support (f : ResultFacts) (a e c : FactStatus) :
    agreedConversion.expected f a e .negated c = .negated := by
  change FactStatus.and _ .negated = .negated
  generalize FactStatus.and _ e = x
  cases x <;> rfl

/-- 单独核查阻碍禁令。参加人身份本身不能代替完成人或课题负责人身份。 -/
@[legal_model] def obstruction :
    LegalModel (ResultFacts → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-08-29", 19, "2"⟩,
        "科技成果完成人或者课题负责人，不得阻碍职务科技成果的转化，不得将职务科技成果及其技术资料和数据占为己有，侵犯单位的合法权益。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨serviceResult.reading.source, .relatedProvision, "阻碍对象须属职务科技成果。"⟩]
     conclusion := "本款另列完成人或课题负责人，阻碍禁令未以第一款的协议为条件。"
     scopeNote := "只核阻碍转化，不核侵占。"
     externalFacts := ["完成人身份、课题负责人身份、阻碍事实。"] },
   fun f creator lead obstructs =>
     (serviceResult.expected f).and ((creator.or lead).and obstructs)⟩

theorem obstruction_iff (f : ResultFacts) (c l b : FactStatus) :
    obstruction.expected f c l b = .established ↔
      serviceResult.expected f = .established ∧
      ((c = .established ∨ l = .established) ∧ b = .established) := by
  simp only [obstruction, FactStatus.and_eq_established_iff]
  cases c <;> cases l <;> simp [FactStatus.or]

/-- 对照仅为参加人与兼任课题负责人的参加人。 -/
theorem lead_without_authorship (f : ResultFacts) (h : serviceResult.expected f = .established)
    (c : FactStatus) :
    agreedConversion.expected f .established .established .established c = c ∧
    obstruction.expected f .negated .established .established = .established ∧
    obstruction.expected f .negated .negated .established = .negated := by
  cases c <;> simp [agreedConversion, obstruction, h, FactStatus.and, FactStatus.or]

/-- 核对行为人是否为所查单位的职工。转让的实质定性由外部核定。 -/
@[legal_model] def prohibitedTransfer :
    LegalModel (ResultFacts → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-08-29", 42, "3"⟩,
        "职工不得将职务科技成果擅自转让或者变相转让。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨serviceResult.reading.source, .relatedProvision, "核实转让标的的职务属性。"⟩]
     conclusion := "职工擅自转让或变相转让任一成立即命中本款禁令。"
     scopeNote := "不从合同名称推断变相转让，不判断赔偿责任。"
     externalFacts := ["职工身份、擅自转让、变相转让分别核定。"] },
   fun f employee unauthorized disguised =>
     ((serviceResult.expected f).and employee).and (unauthorized.or disguised)⟩

theorem transfer_iff (f : ResultFacts) (e u d : FactStatus) :
    prohibitedTransfer.expected f e u d = .established ↔
      (serviceResult.expected f = .established ∧ e = .established) ∧
      (u = .established ∨ d = .established) := by
  simp only [prohibitedTransfer, FactStatus.and_eq_established_iff]
  cases u <;> cases d <;> simp [FactStatus.or]

/-- 同一职工先依约转化，另行变相转让。两次行为分别判断。 -/
theorem agreement_no_immunity (f : ResultFacts) (a e u c : FactStatus)
    (h : agreedConversion.expected f a e u c = .established) :
    prohibitedTransfer.expected f .established .negated .established = .established := by
  exact (transfer_iff _ _ _ _).2 ⟨⟨((support_iff _ _ _ _ _).1 h).1.1.1, rfl⟩, .inr rfl⟩

/-- 首项为合同约定义务，其余各项只查补充规则。原成果、新发明与合作产出分别核对。 -/
@[legal_model] structure DefaultRights where
  mustSetOwnershipByContract : FactStatus
  originalToCompleter : FactStatus
  newJointlyOwned : FactStatus
  eachMayImplement : FactStatus
  consentRequired : FactStatus
  consentMissing : FactStatus

/-- 合同按所查事项取证，部分约定时分别运行。新发明与所查成果是否为合作产出分别输入。 -/
@[legal_model] def defaults :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → DefaultRights) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-08-29", 40, "1"⟩,
        "科技成果完成单位与其他单位合作进行科技成果转化的，应当依法由合同约定该科技成果有关权益的归属。合同未作约定的，按照下列原则办理："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_04_028", "2015-08-29", 40, "1.1"⟩,
        "（一）在合作转化中无新的发明创造的，该科技成果的权益，归该科技成果完成单位；"⟩, .relatedProvision, "无新发明创造时原成果的权益。"⟩,
       ⟨⟨⟨.registered "cn_04_028", "2015-08-29", 40, "1.2"⟩,
        "（二）在合作转化中产生新的发明创造的，该新发明创造的权益归合作各方共有；"⟩, .relatedProvision, "新发明创造的共有。"⟩,
       ⟨⟨⟨.registered "cn_04_028", "2015-08-29", 40, "1.3"⟩,
        "（三）对合作转化中产生的科技成果，各方都有实施该项科技成果的权利，转让该科技成果应经合作各方同意。"⟩, .relatedProvision, "合作产出的实施与转让。"⟩]
     conclusion := "应依法约定归属。未约定时按有无新发明创造分配相应权益。第三项以合作产生为准，实施与转让分开。"
     scopeNote := "先标明约定义务，再计算未约定时的补充规则。最后一项核拟转让时欠缺各方同意，不判断交易效力。"
     assumptions := ["按具体权益核对合同是否已有约定，约定不明不直接视为未约定。"]
     externalFacts := ["完成单位与其他单位合作转化、合同已约定该事项、有新发明创造、所查成果在合作中产生、各方均同意转让。"] },
   fun cooperation agreed invention produced unanimous =>
     let fallback := cooperation.and agreed.not
     let output := fallback.and produced
     ⟨cooperation, fallback.and invention.not, fallback.and invention, output, output, output.and unanimous.not⟩⟩

/-- 未约定触发补充规则，同时仍有依法约定归属的义务。 -/
theorem silence_does_not_waive_duty (i p u : FactStatus) :
    let r := defaults.expected .established .negated i p u
    r.mustSetOwnershipByContract = .established ∧ r.eachMayImplement = p := by
  exact ⟨rfl, FactStatus.established_and _⟩

theorem contract_priority (c i p u : FactStatus) :
    defaults.expected c .established i p u =
      ⟨c, .negated, .negated, .negated, .negated, .negated⟩ := by
  cases c <;> rfl

theorem allocation_split (i p u : FactStatus) :
    let r := defaults.expected .established .negated i p u
    r.originalToCompleter = i.not ∧ r.newJointlyOwned = i ∧
    ¬ (r.originalToCompleter = .established ∧ r.newJointlyOwned = .established) := by
  cases i <;> simp [defaults, FactStatus.and, FactStatus.not]

theorem consent_missing_iff (c a i p u : FactStatus) :
    (defaults.expected c a i p u).consentMissing = .established ↔
      ((c = .established ∧ a = .negated) ∧ p = .established) ∧ u = .negated := by
  simp only [defaults, FactStatus.and_eq_established_iff]
  cases a <;> cases u <;> simp [FactStatus.not]

/-- 即使没有新发明创造，合作中产生的科技成果仍可能适用第三项。 -/
theorem implementation_without_consent (i : FactStatus) :
    let r := defaults.expected .established .negated i .established .negated
    r.eachMayImplement = .established ∧ r.consentRequired = .established ∧
    r.consentMissing = .established := by
  exact ⟨rfl, rfl, rfl⟩

theorem uncertain_contract (i u : FactStatus) :
    let r := defaults.expected .established .undetermined i .established u
    r.eachMayImplement = .undetermined ∧ r.consentRequired = .undetermined ∧
    r.consentMissing ≠ .established := by
  cases u <;> simp [defaults, FactStatus.and, FactStatus.not]

/-- 前两项分别为应订保密协议、尚未订立。第三项为触犯本条行为禁令。
违约和违反权利人要求均须针对同一被查行为核定。 -/
@[legal_model] structure SecrecyDuties where
  mustAgree : FactStatus
  missingAgreement : FactStatus
  prohibited : FactStatus

@[legal_model] def secrecy :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      SecrecyDuties) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-08-29", 41, "1"⟩,
        "科技成果完成单位与其他单位合作进行科技成果转化的，合作各方应当就保守技术秘密达成协议；当事人不得违反协议或者违反权利人有关保守技术秘密的要求，披露、允许他人使用该技术。"⟩
     methods := [.literal]
     conclusion := "合作各方应订保密协议。披露或允许他人使用技术时，违反协议或权利人保密要求任一即足。"
     scopeNote := "限完成单位与其他单位合作转化的当事人。订约事实与违反权利人要求分开查明。"
     externalFacts := ["合作转化、已订保密协议、违反该协议、违反权利人保密要求、披露、允许他人使用。"] },
   fun cooperation concluded breach againstHolder disclosed allowedUse =>
     ⟨cooperation, cooperation.and concluded.not,
      cooperation.and (((concluded.and breach).or againstHolder).and (disclosed.or allowedUse))⟩⟩

theorem secrecy_agreement_pending (c s b h d a : FactStatus) :
    (secrecy.expected c s b h d a).missingAgreement = .established ↔
      c = .established ∧ s = .negated := by
  simp only [secrecy, FactStatus.and_eq_established_iff]
  cases s <;> simp [FactStatus.not]

theorem prohibition_iff (c s b h d a : FactStatus) :
    (secrecy.expected c s b h d a).prohibited = .established ↔
      c = .established ∧
      (((s = .established ∧ b = .established) ∨ h = .established) ∧
       (d = .established ∨ a = .established)) := by
  have either (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  simp only [secrecy, FactStatus.and_eq_established_iff, either]

/-- 未订约也可能违反权利人要求。仅知可自行实施，不能推断可让他人使用。 -/
theorem implementation_not_release (i u b : FactStatus) :
    (defaults.expected .established .negated i .established u).eachMayImplement = .established ∧
    secrecy.expected .established .negated b .established .negated .established =
      ⟨.established, .established, .established⟩ := by
  exact ⟨rfl, rfl⟩

theorem pending_holder_requirement (b : FactStatus) :
    (secrecy.expected .established .negated b .undetermined .established .negated).prohibited =
      .undetermined := by rfl

example : agreedConversion.expected ⟨.established, .established, .negated, .established⟩
    .established .established .established .established = .established := by decide

example : (defaults.expected .established .negated .negated .established .undetermined) =
    ⟨.established, .established, .negated, .established, .established, .undetermined⟩ := by rfl

-- 逐一锁定主引和分项位置，尤其避免把第19条两款或第40条三项错配。
example :
    ([serviceResult.reading.source, agreedConversion.reading.source, obstruction.reading.source,
      prohibitedTransfer.reading.source, defaults.reading.source, secrecy.reading.source] ++
      defaults.reading.supporting.map (·.source)).map
        (fun s => (s.provision.article, s.provision.paragraph)) =
    [(2, "1"), (19, "1"), (19, "2"), (42, "3"), (40, "1"), (41, "1"),
     (40, "1.1"), (40, "1.2"), (40, "1.3")] := by decide

/-! ## 逐条机器核验投影（第2、19、40、41、42条） -/

@[legal_model, legal_non_action] inductive ResultRightsNormClause where
  | art2p1ResultAndServiceResultDef
  | art2p2ConversionDef
  | art19p1LeadUnitPhrase
  | art19p1AgreedConversionRight
  | art19p1UnitSupportDuty
  | art19p2NoObstructionFull
  | art19p2NoObstructionClause
  | art40p1ContractOwnershipDuty
  | art40p1DefaultLeadClause
  | art40p1DefaultOwnershipIntro
  | art40p1Item1NoNewInvention
  | art40p1Item2NewInventionJoint
  | art40p1Item3ImplementAndTransferConsent
  | art41p1SecrecyAgreementDuty
  | art41p1NoUnauthorizedDisclosureOrUse
  | art42p1UnitSecrecySystem
  | art42p1EmployeeSecrecyDuty
  | art42p2SecrecyProtocolPermission
  | art42p2NoProtocolBreachOrCompetingConversion
  | art42p3NoUnauthorizedTransfer
  deriving DecidableEq, Repr

@[legal_model] def art2p1Model : LegalModel (List ResultRightsNormClause) :=
  serviceResult.reading.source.literalModel
    "界定本法所称科技成果与职务科技成果的含义。"
    "仅核对第2条第1款。"
    [.art2p1ResultAndServiceResultDef]

@[legal_model] def art2p1Mapping : LegalModel.EnumerationMapping art2p1Model :=
  art2p1Model.mapSingleExplicit "本法所称科技成果，是指通过科学研究与技术开发所产生的具有实用价值的成果。职务科技成果，是指执行研究开发机构、高等院校和企业等单位的工作任务，或者主要是利用上述单位的物质技术条件所完成的科技成果"
  [.art2p1ResultAndServiceResultDef]

@[norm_projection] def art2p1Projection : LegalModel.EnumerationProjection art2p1Model :=
  art2p1Mapping.statement .composition "本法"
    (decode := art2p1Mapping.decodeExact
      "界定科技成果和职务科技成果的含义"
      "本法所称科技成果，是指通过科学研究与技术开发所产生的具有实用价值的成果。职务科技成果，是指执行研究开发机构、高等院校和企业等单位的工作任务，或者主要是利用上述单位的物质技术条件所完成的科技成果")

@[legal_model] def art2p2Model : LegalModel (List ResultRightsNormClause) :=
  (serviceResult.reading.source.atPosition 2 "2"
    "本法所称科技成果转化，是指为提高生产力水平而对科技成果所进行的后续试验、开发、应用、推广直至形成新技术、新工艺、新材料、新产品，发展新产业等活动。").literalModel
    "界定本法所称科技成果转化的含义。"
    "仅核对第2条第2款。"
    [.art2p2ConversionDef]

@[legal_model] def art2p2Mapping : LegalModel.EnumerationMapping art2p2Model :=
  art2p2Model.mapSingleExplicit "本法所称科技成果转化，是指为提高生产力水平而对科技成果所进行的后续试验、开发、应用、推广直至形成新技术、新工艺、新材料、新产品，发展新产业等活动"
  [.art2p2ConversionDef]

@[norm_projection] def art2p2Projection : LegalModel.EnumerationProjection art2p2Model :=
  art2p2Mapping.statement .composition "本法"
    (decode := art2p2Mapping.decodeExact
      "界定科技成果转化的含义"
      "本法所称科技成果转化，是指为提高生产力水平而对科技成果所进行的后续试验、开发、应用、推广直至形成新技术、新工艺、新材料、新产品，发展新产业等活动")

@[legal_model] def art19p1LeadModel : LegalModel (List ResultRightsNormClause) :=
  agreedConversion.reading.source.literalModel
    "第19条第1款限定适用对象为国家设立的研究开发机构、高等院校所取得的职务科技成果。"
    "覆盖第19条第1款款首限定短语原文。"
    [.art19p1LeadUnitPhrase]

@[legal_model] def art19p1LeadMapping : LegalModel.EnumerationMapping art19p1LeadModel :=
  art19p1LeadModel.mapSingleExplicit "国家设立的研究开发机构、高等院校所取得的职务科技成果" [.art19p1LeadUnitPhrase]

@[legal_model] def art19p1PermModel : LegalModel (List ResultRightsNormClause) :=
  (serviceResult.reading.source.atPosition 19 "1"
    "完成人和参加人在不变更职务科技成果权属的前提下，可以根据与本单位的协议进行该项科技成果的转化，并享有协议规定的权益。").literalModel
    "完成人和参加人在不变更权属前提下可依与本单位协议转化职务科技成果并享有约定权益。"
    "仅核对第19条第1款第一句主体行为许可。"
    [.art19p1AgreedConversionRight]

@[legal_model] def art19p1PermMapping : LegalModel.EnumerationMapping art19p1PermModel :=
  art19p1PermModel.mapSingleExplicit "完成人和参加人在不变更职务科技成果权属的前提下，可以根据与本单位的协议进行该项科技成果的转化，并享有协议规定的权益"
  [.art19p1AgreedConversionRight]

@[norm_projection] def art19p1PermProjection : LegalModel.EnumerationProjection art19p1PermModel :=
  art19p1PermMapping.statement .permission "职务科技成果完成人和参加人"
    (decode := art19p1PermMapping.decodeExact
      "根据与本单位的协议进行该项科技成果的转化，并享有协议规定的权益"
      "完成人和参加人在不变更职务科技成果权属的前提下，可以根据与本单位的协议进行该项科技成果的转化，并享有协议规定的权益")
    (prerequisites := ["不变更职务科技成果权属"])

@[legal_model] def art19p1DutyModel : LegalModel (List ResultRightsNormClause) :=
  (serviceResult.reading.source.atPosition 19 "1"
    "该单位对上述科技成果转化活动应当予以支持。").literalModel
    "国家设立的研发机构、高等院校对完成人和参加人依约进行的转化活动应当予以支持。"
    "仅核对第19条第1款第二句支持义务。"
    [.art19p1UnitSupportDuty]

@[legal_model] def art19p1DutyMapping : LegalModel.EnumerationMapping art19p1DutyModel :=
  art19p1DutyModel.mapSingleExplicit "该单位对上述科技成果转化活动应当予以支持" [.art19p1UnitSupportDuty]

@[norm_projection] def art19p1DutyProjection : LegalModel.EnumerationProjection art19p1DutyModel :=
  art19p1DutyMapping.statement .duty "国家设立的研究开发机构、高等院校"
    (decode := art19p1DutyMapping.decodeExact
      "对职务科技成果完成人和参加人转化科技成果的活动予以支持"
      "该单位对上述科技成果转化活动应当予以支持")

@[legal_model] def art19p2FullModel : LegalModel (List ResultRightsNormClause) :=
  obstruction.reading.source.literalModel
    "科技成果完成人或者课题负责人不得阻碍转化或侵占职务科技成果及其技术资料和数据。"
    "仅核对第19条第2款完整引文记录。"
    [.art19p2NoObstructionFull]

@[legal_model] def art19p2FullMapping : LegalModel.EnumerationMapping art19p2FullModel :=
  art19p2FullModel.mapSingleExplicit "科技成果完成人或者课题负责人，不得阻碍职务科技成果的转化，不得将职务科技成果及其技术资料和数据占为己有，侵犯单位的合法权益"
  [.art19p2NoObstructionFull]

@[norm_projection] def art19p2FullProjection : LegalModel.EnumerationProjection art19p2FullModel :=
  art19p2FullMapping.statement .prohibition "科技成果完成人或者课题负责人"
    (decode := art19p2FullMapping.decodeExact
      "阻碍职务科技成果的转化，将职务科技成果及其技术资料和数据占为己有，侵犯单位的合法权益"
      "科技成果完成人或者课题负责人，不得阻碍职务科技成果的转化，不得将职务科技成果及其技术资料和数据占为己有，侵犯单位的合法权益")

@[legal_model] def art19p2ClauseModel : LegalModel (List ResultRightsNormClause) :=
  (serviceResult.reading.source.atPosition 19 "2"
    "不得阻碍职务科技成果的转化，不得将职务科技成果及其技术资料和数据占为己有，侵犯单位的合法权益。").literalModel
    "禁止阻碍职务科技成果转化或将职务科技成果及其技术资料和数据占为己有。"
    "仅核对第19条第2款无主体引文抽取记录。"
    [.art19p2NoObstructionClause]

@[legal_model] def art19p2ClauseMapping : LegalModel.EnumerationMapping art19p2ClauseModel :=
  art19p2ClauseModel.mapSingleExplicit "不得阻碍职务科技成果的转化，不得将职务科技成果及其技术资料和数据占为己有，侵犯单位的合法权益" [.art19p2NoObstructionClause]

@[norm_projection] def art19p2ClauseProjection : LegalModel.EnumerationProjection art19p2ClauseModel :=
  art19p2ClauseMapping.statement .prohibition "科技成果完成人或者课题负责人"
    (decode := art19p2ClauseMapping.decodeExact
      "阻碍职务科技成果的转化，将职务科技成果及其技术资料和数据占为己有，侵犯单位的合法权益"
      "不得阻碍职务科技成果的转化，不得将职务科技成果及其技术资料和数据占为己有，侵犯单位的合法权益")

@[legal_model] def art40p1DutyModel : LegalModel (List ResultRightsNormClause) :=
  (serviceResult.reading.source.atPosition 40 "1"
    "科技成果完成单位与其他单位合作进行科技成果转化的，应当依法由合同约定该科技成果有关权益的归属。").literalModel
    "科技成果完成单位与其他单位合作进行科技成果转化的，应当依法由合同约定权益归属。"
    "仅核对第40条第1款第一句约定义务。"
    [.art40p1ContractOwnershipDuty]

@[legal_model] def art40p1DutyMapping : LegalModel.EnumerationMapping art40p1DutyModel :=
  art40p1DutyModel.mapSingleExplicit "科技成果完成单位与其他单位合作进行科技成果转化的，应当依法由合同约定该科技成果有关权益的归属" [.art40p1ContractOwnershipDuty]

@[norm_projection] def art40p1DutyProjection : LegalModel.EnumerationProjection art40p1DutyModel :=
  art40p1DutyMapping.statement .duty "科技成果完成单位与其他单位"
    (decode := art40p1DutyMapping.decodeExact
      "依法由合同约定该科技成果有关权益的归属"
      "科技成果完成单位与其他单位合作进行科技成果转化的，应当依法由合同约定该科技成果有关权益的归属")
    (prerequisites := ["合作进行科技成果转化"])

@[legal_model] def art40p1DefaultLeadModel : LegalModel (List ResultRightsNormClause) :=
  defaults.reading.source.literalModel
    "合同未作约定的，按照第40条第1款所列原则办理。"
    "覆盖第40条第1款第二句统领短语原文。"
    [.art40p1DefaultLeadClause]

@[legal_model] def art40p1DefaultLeadMapping : LegalModel.EnumerationMapping art40p1DefaultLeadModel :=
  art40p1DefaultLeadModel.mapSingleExplicit "合同未作约定的，按照下列原则办理" [.art40p1DefaultLeadClause]

@[legal_model] def art40p1DefaultModel : LegalModel (List ResultRightsNormClause) :=
  LegalModel.literal
    (serviceResult.reading.source.atPosition 40 "1"
      "合同未作约定的，按照下列原则办理：\n（一）在合作转化中无新的发明创造的，该科技成果的权益，归该科技成果完成单位；\n（二）在合作转化中产生新的发明创造的，该新发明创造的权益归合作各方共有；\n（三）对合作转化中产生的科技成果，各方都有实施该项科技成果的权利，转让该科技成果应经合作各方同意。")
    "合同未作约定时按第40条第1款三项补充原则确定原成果、新发明及合作产出权益。"
    "逐项覆盖第40条第1款第二句及三项实质原文。"
    [.art40p1DefaultOwnershipIntro, .art40p1Item1NoNewInvention,
     .art40p1Item2NewInventionJoint, .art40p1Item3ImplementAndTransferConsent]
    (supporting := defaults.reading.supporting)

@[legal_model] def art40p1DefaultMapping : LegalModel.EnumerationMapping art40p1DefaultModel :=
  art40p1DefaultModel.mapAtoms [
    ("合同未作约定的，按照下列原则办理", .art40p1DefaultOwnershipIntro),
    ("在合作转化中无新的发明创造的，该科技成果的权益，归该科技成果完成单位", .art40p1Item1NoNewInvention),
    ("在合作转化中产生新的发明创造的，该新发明创造的权益归合作各方共有", .art40p1Item2NewInventionJoint),
    ("对合作转化中产生的科技成果，各方都有实施该项科技成果的权利，转让该科技成果应经合作各方同意", .art40p1Item3ImplementAndTransferConsent)]

theorem art40p1DefaultMapping_decode_pinned :
    art40p1DefaultMapping.decode "合同未作约定的，按照下列原则办理" = some [.art40p1DefaultOwnershipIntro] ∧
    art40p1DefaultMapping.decode "在合作转化中无新的发明创造的，该科技成果的权益，归该科技成果完成单位" = some [.art40p1Item1NoNewInvention] ∧
    art40p1DefaultMapping.decode "在合作转化中产生新的发明创造的，该新发明创造的权益归合作各方共有" = some [.art40p1Item2NewInventionJoint] ∧
    art40p1DefaultMapping.decode "对合作转化中产生的科技成果，各方都有实施该项科技成果的权利，转让该科技成果应经合作各方同意" = some [.art40p1Item3ImplementAndTransferConsent] := by
  simp [art40p1DefaultMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art40p1DefaultProjection : LegalModel.EnumerationProjection art40p1DefaultModel :=
  art40p1DefaultMapping.statement .composition "合作各方"
    (decode := fun text => do
      let [intro, body] := text.splitOn "：" | none
      let head ← match intro with
        | "合同未作约定时科技成果权益归属原则" => some ResultRightsNormClause.art40p1DefaultOwnershipIntro
        | _ => none
      let items ← (body.splitOn "；").mapM fun part => match part with
        | "无新发明创造的权益归完成单位" => some ResultRightsNormClause.art40p1Item1NoNewInvention
        | "产生新发明创造的权益归合作各方共有" => some ResultRightsNormClause.art40p1Item2NewInventionJoint
        | "各方都有实施权，转让需经合作各方同意" => some ResultRightsNormClause.art40p1Item3ImplementAndTransferConsent
        | _ => none
      guard (!items.isEmpty)
      return head :: items)
    (prerequisites := ["合同未作约定"])
    (variants := [
      (fun s => s.replace "无新发明创造的权益归完成单位；产生新发明创造的权益归合作各方共有"
        "产生新发明创造的权益归合作各方共有；无新发明创造的权益归完成单位", some true),
      (fun s => s.replace "；各方都有实施权，转让需经合作各方同意" "", some false),
      (fun s => s.replace "各方都有实施权，转让需经合作各方同意" "依法由合同约定该科技成果有关权益的归属", none)])
    (wrongStatements := [
      "合同未作约定时科技成果权益归属原则：无新发明创造的权益归完成单位；产生新发明创造的权益归合作各方共有"])
    (joinPrintedLines := true)

@[legal_model] def art41p1DutyModel : LegalModel (List ResultRightsNormClause) :=
  (serviceResult.reading.source.atPosition 41 "1"
    "科技成果完成单位与其他单位合作进行科技成果转化的，合作各方应当就保守技术秘密达成协议；").literalModel
    "合作进行科技成果转化的各方应当就保守技术秘密达成协议。"
    "仅核对第41条第1款前分句。"
    [.art41p1SecrecyAgreementDuty]

@[legal_model] def art41p1DutyMapping : LegalModel.EnumerationMapping art41p1DutyModel :=
  art41p1DutyModel.mapSingleExplicit "科技成果完成单位与其他单位合作进行科技成果转化的，合作各方应当就保守技术秘密达成协议" [.art41p1SecrecyAgreementDuty]

@[norm_projection] def art41p1DutyProjection : LegalModel.EnumerationProjection art41p1DutyModel :=
  art41p1DutyMapping.statement .duty "合作各方"
    (decode := art41p1DutyMapping.decodeExact
      "就保守技术秘密达成协议"
      "科技成果完成单位与其他单位合作进行科技成果转化的，合作各方应当就保守技术秘密达成协议")
    (prerequisites := ["科技成果完成单位与其他单位合作进行科技成果转化"])

@[legal_model] def art41p1BanModel : LegalModel (List ResultRightsNormClause) :=
  (serviceResult.reading.source.atPosition 41 "1"
    "当事人不得违反协议或者违反权利人有关保守技术秘密的要求，披露、允许他人使用该技术。").literalModel
    "当事人不得违反协议或权利人保密要求披露、允许他人使用该技术。"
    "仅核对第41条第1款后分句。"
    [.art41p1NoUnauthorizedDisclosureOrUse]

@[legal_model] def art41p1BanMapping : LegalModel.EnumerationMapping art41p1BanModel :=
  art41p1BanModel.mapSingleExplicit "当事人不得违反协议或者违反权利人有关保守技术秘密的要求，披露、允许他人使用该技术" [.art41p1NoUnauthorizedDisclosureOrUse]

@[norm_projection] def art41p1BanProjection : LegalModel.EnumerationProjection art41p1BanModel :=
  art41p1BanMapping.statement .prohibition "当事人"
    (decode := art41p1BanMapping.decodeExact
      "不得违反协议或者违反权利人有关保守技术秘密的要求，披露、允许他人使用该技术"
      "当事人不得违反协议或者违反权利人有关保守技术秘密的要求，披露、允许他人使用该技术")

@[legal_model] def art42p1UnitModel : LegalModel (List ResultRightsNormClause) :=
  (serviceResult.reading.source.atPosition 42 "1"
    "企业、事业单位应当建立健全技术秘密保护制度，保护本单位的技术秘密。").literalModel
    "企业、事业单位应当建立健全技术秘密保护制度以保护本单位技术秘密。"
    "仅核对第42条第1款前句。"
    [.art42p1UnitSecrecySystem]

@[legal_model] def art42p1UnitMapping : LegalModel.EnumerationMapping art42p1UnitModel :=
  art42p1UnitModel.mapSingleExplicit "企业、事业单位应当建立健全技术秘密保护制度，保护本单位的技术秘密" [.art42p1UnitSecrecySystem]

@[norm_projection] def art42p1UnitProjection : LegalModel.EnumerationProjection art42p1UnitModel :=
  art42p1UnitMapping.statement .duty "企业、事业单位"
    (decode := art42p1UnitMapping.decodeExact
      "建立健全技术秘密保护制度，保护本单位的技术秘密"
      "企业、事业单位应当建立健全技术秘密保护制度，保护本单位的技术秘密")

@[legal_model] def art42p1EmpModel : LegalModel (List ResultRightsNormClause) :=
  (serviceResult.reading.source.atPosition 42 "1"
    "职工应当遵守本单位的技术秘密保护制度。").literalModel
    "职工应当遵守本单位的技术秘密保护制度。"
    "仅核对第42条第1款后句。"
    [.art42p1EmployeeSecrecyDuty]

@[legal_model] def art42p1EmpMapping : LegalModel.EnumerationMapping art42p1EmpModel :=
  art42p1EmpModel.mapSingleExplicit "职工应当遵守本单位的技术秘密保护制度" [.art42p1EmployeeSecrecyDuty]

@[norm_projection] def art42p1EmpProjection : LegalModel.EnumerationProjection art42p1EmpModel :=
  art42p1EmpMapping.statement .duty "职工"
    (decode := art42p1EmpMapping.decodeExact
      "遵守本单位的技术秘密保护制度"
      "职工应当遵守本单位的技术秘密保护制度")

@[legal_model] def art42p2PermModel : LegalModel (List ResultRightsNormClause) :=
  (serviceResult.reading.source.atPosition 42 "2"
    "企业、事业单位可以与参加科技成果转化的有关人员签订在职期间或者离职、离休、退休后一定期限内保守本单位技术秘密的协议；").literalModel
    "企业、事业单位可与参与转化人员签订在职及离职后一定期限内保守技术秘密协议。"
    "仅核对第42条第2款前分句。"
    [.art42p2SecrecyProtocolPermission]

@[legal_model] def art42p2PermMapping : LegalModel.EnumerationMapping art42p2PermModel :=
  art42p2PermModel.mapSingleExplicit "企业、事业单位可以与参加科技成果转化的有关人员签订在职期间或者离职、离休、退休后一定期限内保守本单位技术秘密的协议"
  [.art42p2SecrecyProtocolPermission]

@[norm_projection] def art42p2PermProjection : LegalModel.EnumerationProjection art42p2PermModel :=
  art42p2PermMapping.statement .permission "企业、事业单位"
    (decode := art42p2PermMapping.decodeExact
      "与参加科技成果转化的有关人员签订在职期间或者离职、离休、退休后一定期限内保守本单位技术秘密的协议"
      "企业、事业单位可以与参加科技成果转化的有关人员签订在职期间或者离职、离休、退休后一定期限内保守本单位技术秘密的协议")

@[legal_model] def art42p2BanModel : LegalModel (List ResultRightsNormClause) :=
  (serviceResult.reading.source.atPosition 42 "2"
    "有关人员不得违反协议约定，泄露本单位的技术秘密和从事与原单位相同的科技成果转化活动。").literalModel
    "有关人员不得违反保密协议约定泄露技术秘密或从事与原单位相同的科技成果转化活动。"
    "仅核对第42条第2款后分句。"
    [.art42p2NoProtocolBreachOrCompetingConversion]

@[legal_model] def art42p2BanMapping : LegalModel.EnumerationMapping art42p2BanModel :=
  art42p2BanModel.mapSingleExplicit "有关人员不得违反协议约定，泄露本单位的技术秘密和从事与原单位相同的科技成果转化活动"
  [.art42p2NoProtocolBreachOrCompetingConversion]

@[norm_projection] def art42p2BanProjection : LegalModel.EnumerationProjection art42p2BanModel :=
  art42p2BanMapping.statement .prohibition "有关人员"
    (decode := art42p2BanMapping.decodeExact
      "不得违反协议约定，泄露本单位的技术秘密和从事与原单位相同的科技成果转化活动"
      "有关人员不得违反协议约定，泄露本单位的技术秘密和从事与原单位相同的科技成果转化活动")

@[legal_model] def art42p3Model : LegalModel (List ResultRightsNormClause) :=
  prohibitedTransfer.reading.source.literalModel
    "职工不得将职务科技成果擅自转让或者变相转让。"
    "仅核对第42条第3款。"
    [.art42p3NoUnauthorizedTransfer]

@[legal_model] def art42p3Mapping : LegalModel.EnumerationMapping art42p3Model :=
  art42p3Model.mapSingleExplicit "职工不得将职务科技成果擅自转让或者变相转让" [.art42p3NoUnauthorizedTransfer]

@[norm_projection] def art42p3Projection : LegalModel.EnumerationProjection art42p3Model :=
  art42p3Mapping.statement .prohibition "职工"
    (decode := art42p3Mapping.decodeExact
      "不得将职务科技成果擅自转让或者变相转让"
      "职工不得将职务科技成果擅自转让或者变相转让")

end CnLaw.Semantics.ResearchCollaboration.ResultRights
