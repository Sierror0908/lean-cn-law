import CnLaw.Semantics.Constitutional.StateCouncilOrg.OrganizationAndMeetings

/-!
# 《中华人民共和国国务院组织法》第 8 条的会议任务和决定事项公布

把逐款抽取与 OrganizationAndMeetings 中的判定器对照，区分任务分工、公布范围与按需召开。
-/

namespace CnLaw.Semantics.Constitutional.StateCouncilOrg.MeetingDuties

open CnLaw CnLaw.LegalModel CnLaw.Organization

/-- 同一种会议可分别出现在主要任务与决定事项公布范围内。 -/
@[legal_model, legal_non_action] inductive MeetingScope where
  | primaryTask (meeting : CouncilMeetingKind) (task : MeetingTaskKind)
  | publicationScope (meeting : CouncilMeetingKind)
  | asNeededMeeting (meeting : CouncilMeetingKind)
  deriving DecidableEq, Repr

@[legal_model] def plenaryScope : LegalModel (List MeetingScope) :=
  LegalModel.literal
    (stateCouncilOrgFamily.source .revised2024 8 "1"
      "国务院全体会议的主要任务是讨论决定政府工作报告、国民经济和社会发展规划等国务院工作中的重大事项，部署国务院的重要工作。")
    "第 8 条第 1 款明列国务院全体会议的三大任务维度：政府工作报告、国民经济和社会发展规划等重大事项以及部署重要工作。"
    "原文含“等”字保留开放性，此处精确绑定明列核心任务项。"
    [.primaryTask .plenaryMeeting .govWorkReport, .primaryTask .plenaryMeeting .economicSocialPlan, .primaryTask .plenaryMeeting .majorWorkDeployment]

@[legal_model] def plenaryScopeMapping : EnumerationMapping plenaryScope :=
  plenaryScope.mapAtoms
    [("国务院全体会议的主要任务是讨论决定政府工作报告", .primaryTask .plenaryMeeting .govWorkReport),
     ("国民经济和社会发展规划等国务院工作中的重大事项", .primaryTask .plenaryMeeting .economicSocialPlan),
     ("部署国务院的重要工作", .primaryTask .plenaryMeeting .majorWorkDeployment)]

@[legal_model] def executiveScope : LegalModel (List MeetingScope) :=
  LegalModel.literal
    (stateCouncilOrgFamily.source .revised2024 8 "2"
      "国务院常务会议的主要任务是讨论法律草案、审议行政法规草案，讨论、决定、通报国务院工作中的重要事项。")
    "第 8 条第 2 款明列国务院常务会议的三大任务维度：讨论法律草案、审议行政法规草案、讨论决定通报重要事项。"
    "精确区分全体会议（宏观报告规划与总体部署）与常务会议（立法草案审议与重要事项决定通报）的主要任务分工。"
    [.primaryTask .executiveMeeting .draftLawDiscussion, .primaryTask .executiveMeeting .draftAdminRegDeliberation, .primaryTask .executiveMeeting .importantMatterCirculateOrDecide]

@[legal_model] def executiveScopeMapping : EnumerationMapping executiveScope :=
  executiveScope.mapAtoms
    [("国务院常务会议的主要任务是讨论法律草案", .primaryTask .executiveMeeting .draftLawDiscussion),
     ("审议行政法规草案", .primaryTask .executiveMeeting .draftAdminRegDeliberation),
     ("讨论、决定、通报国务院工作中的重要事项", .primaryTask .executiveMeeting .importantMatterCirculateOrDecide)]

/-! ### 第 8 条逐款对照

第 1、2 款先按逗号分出后半句，再拆前半句的两项，保留“讨论、决定、通报”这一组动作。 -/

@[norm_projection] def art8p1PlenaryProjection : EnumerationProjection plenaryScope :=
  plenaryScopeMapping.statement .procedure "国务院全体会议"
    (decode := fun text => do
      let [major, deployment] := text.splitOn "，" | none
      let items ← plenaryScopeMapping.decodeWrappedParts "、"
        [("国务院全体会议的主要任务是", ""), ("", "")] major
      let work ← plenaryScopeMapping.decode deployment
      guard (work == [.primaryTask .plenaryMeeting .majorWorkDeployment])
      return items ++ work)
    (wrongActors := ["国务院常务会议"])
    (variants := [(fun t => t.replace "等国务院工作中的重大事项" "", none),
                  (fun t => t.replace "、国民经济和社会发展规划等国务院工作中的重大事项" "", none),
                  (fun _ => "讨论决定政府工作报告、部署国务院的重要工作，国民经济和社会发展规划等国务院工作中的重大事项",
                    none)])

@[norm_projection] def art8p2ExecutiveProjection : EnumerationProjection executiveScope :=
  executiveScopeMapping.statement .procedure "国务院常务会议"
    (decode := fun text => do
      let [drafts, matters] := text.splitOn "，" | none
      let items ← executiveScopeMapping.decodeWrappedParts "、"
        [("国务院常务会议的主要任务是", ""), ("", "")] drafts
      let work ← executiveScopeMapping.decode matters
      guard (work == [.primaryTask .executiveMeeting .importantMatterCirculateOrDecide])
      return items ++ work)
    (wrongActors := ["国务院全体会议"])
    (variants := [(fun t => t.replace "审议行政法规草案" "讨论行政法规草案", none),
                  (fun t => t.replace "、通报" "", none)])

/-- 第 3 款独立限定公布义务的会议范围，不能由第 4 款补入另两类会议。 -/
@[legal_model] def publicationScope : LegalModel (List MeetingScope) :=
  LegalModel.literal
    (stateCouncilOrgFamily.source .revised2024 8 "3"
      "国务院全体会议和国务院常务会议讨论决定的事项，除依法需要保密的外，应当及时公布。")
    "全体会议或常务会议讨论决定的事项应当及时公布，依法需要保密的除外。"
    "不以属于明列主要任务为前提。第 4 款的两类会议不在本款范围内。"
    [.publicationScope .plenaryMeeting, .publicationScope .executiveMeeting]

@[legal_model] def publicationScopeMapping : EnumerationMapping publicationScope :=
  publicationScope.mapSingleExplicit
    "国务院全体会议和国务院常务会议讨论决定的事项，除依法需要保密的外，应当及时公布"
    [.publicationScope .plenaryMeeting, .publicationScope .executiveMeeting]

@[norm_projection] def art8p3PublicationProjection : EnumerationProjection publicationScope :=
  publicationScopeMapping.statement .duty "国务院"
    (decode := publicationScopeMapping.decodeExact
      "及时公布国务院全体会议和国务院常务会议讨论决定的事项"
      "国务院全体会议和国务院常务会议讨论决定的事项，除依法需要保密的外，应当及时公布")
    (exceptions := ["依法需要保密的事项"])
    (wrongActors := ["国务院办公厅"])
    (variants := [(fun t => t.replace "及时公布" "公布", none),
                  (fun t => t.replace "和国务院常务会议" "", none),
                  (fun t => t.replace "国务院常务会议" "国务院专题会议", none)])

@[legal_model] def auxiliaryScope : LegalModel (List MeetingScope) :=
  LegalModel.literal
    (stateCouncilOrgFamily.source .revised2024 8 "4"
      "国务院根据需要召开总理办公会议和国务院专题会议。")
    "第 8 条第 4 款规定国务院可根据需要召开总理办公会议和国务院专题会议。"
    "两类会议不替代第 7 条关于重大问题必须经全体会议或常务会议讨论决定的强制程序。"
    [.asNeededMeeting .premierOfficeMeeting, .asNeededMeeting .specialMeeting]

@[legal_model] def auxiliaryScopeMapping :
    EnumerationMapping auxiliaryScope :=
  auxiliaryScope.mapSingleExplicit "国务院根据需要召开总理办公会议和国务院专题会议"
    [.asNeededMeeting .premierOfficeMeeting, .asNeededMeeting .specialMeeting]

@[norm_projection] def art8p4AuxiliaryProjection : EnumerationProjection auxiliaryScope :=
  auxiliaryScopeMapping.statement .permission "国务院"
    (decode := auxiliaryScopeMapping.decodeWrapped "国务院" "")
    (prerequisites := ["根据需要"])
    (wrongActors := ["国务院办公厅"])
    (variants := [(fun t => t.replace "根据需要" "", none),
                  (fun t => t.replace "总理办公会议" "国务院全体会议", none)])

/-- 防止把第 7 条同名会议误作第 8 条依据，或互换两款出处。 -/
example :
    [plenaryScope.provision, executiveScope.provision,
     publicationScope.provision, auxiliaryScope.provision] =
    ["1", "2", "3", "4"].map (fun paragraph =>
      ⟨.registered "cn_02_007", "2024-03-11", 8, paragraph⟩) := by decide

/-- 四款的任务、会议清单与原判定器一致。第 3 款不要求事项恰属于前两款明列的主要任务。 -/
theorem art8_projected_scopes (m : CouncilMeetingKind) (t : MeetingTaskKind)
    (dec sec : FactStatus) :
    ((art8PublicationBinding.expected m t dec sec).primaryTaskMatches = .established ↔
      (.primaryTask m t ∈ plenaryScope.expected) ∨
      (.primaryTask m t ∈ executiveScope.expected)) ∧
    ((art8PublicationBinding.expected m t dec sec).primaryTaskMatches = .undetermined ↔
      .asNeededMeeting m ∈ auxiliaryScope.expected) ∧
    (art8PublicationBinding.expected m t dec sec).mustPublishTimely =
      if .publicationScope m ∈ publicationScope.expected then dec.and sec.not else .negated := by
  cases m <;> cases t <;> cases dec <;> cases sec <;> decide

/-- 常务会议讨论决定的事项即使不属其明列任务，保密依据未明仍须待核。 -/
example :
    (art8PublicationBinding.expected .executiveMeeting .govWorkReport .established
      .undetermined).mustPublishTimely = .undetermined ∧
    (art8PublicationBinding.expected .executiveMeeting .govWorkReport .established
      .negated).mustPublishTimely = .established := by decide

end CnLaw.Semantics.Constitutional.StateCouncilOrg.MeetingDuties
