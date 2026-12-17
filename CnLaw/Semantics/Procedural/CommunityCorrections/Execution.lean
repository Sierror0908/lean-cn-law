import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国社区矫正法》交付、电子定位与撤销程序
2019年通过，2020-07-01施行。第20、21、27、29、46至48条。
https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html
依次读交付、外出与定位、撤销和逮捕。每次核对同一对象、同一事件。
日、小时输入是依法计入的经过量，月份输入是与三个月届满点的比较。
正值结论只确认所问条件。身份、事件或材料矛盾时相应事实传未定。
-/

namespace CnLaw.Semantics.CommunityCorrections.Execution
open CnLaw CnLaw.Organization

/-- 只比较已核定的同单位计数与给定上限，不决定起算规则。 -/
@[legal_auxiliary "通用可选自然数闭上界比较，缺值保留未定"]
def within (limit : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => if n ≤ limit then .established else .negated

/-- 通知、送达、同时抄送两方、异地转送义务是否触发，四项独立。 -/
@[legal_model] def documents :
    LegalModel (Option Nat → Option Nat → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 20 "1"
        "社区矫正决定机关应当自判决、裁定或者决定生效之日起五日内通知执行地社区矫正机构，并在十日内送达有关法律文书，同时抄送人民检察院和执行地公安机关。社区矫正决定地与执行地不在同一地方的，由执行地社区矫正机构将法律文书转送所在地的人民检察院、公安机关。"
     methods := [.literal]
     conclusion := "通知、送达同从生效起算。内包括本数。异地转送不替代决定机关同时抄送。"
     scopeNote := "只核已发生行为的时限，不给转送另定期限。"
     externalFacts := ["生效至通知和送达的各自计入日数、同时抄送检察院和执行地公安机关、两地是否不同。"] },
   fun notice service procurator police different =>
     (within 5 notice, within 10 service, procurator.and police, different)⟩

theorem document_limits (n d : Nat) (p a x : FactStatus) :
    documents.expected (some n) (some d) p a x =
      (if n < 6 then .established else .negated,
       if d < 11 then .established else .negated, p.and a, x) := by
  simp [documents, within, Nat.lt_succ_iff]

theorem missing_document_times (n d : Option Nat) (p a x : FactStatus) :
    (documents.expected none d p a x).1 = .undetermined ∧
    (documents.expected n none p a x).2.1 = .undetermined ∧
    ((documents.expected n d p a x).2.2.1 = .established ↔
      p = .established ∧ a = .established) := by
  exact ⟨rfl, rfl, FactStatus.and_eq_established_iff p a⟩

/-- 交付依据。前三类本人报到，后两组分别为法院决定和行政批准暂予监外执行。 -/
@[legal_model, legal_non_action] inductive Basis where
  | control | probation | parole | courtDecision | prisonApproval | policeApproval
  deriving DecidableEq, Repr

/-- 本人、看守所、执行取保候审或监视居住的公安机关、监狱。 -/
@[legal_model, legal_non_action] inductive Bearer where
  | person | detentionCentre | supervisingPolice | prison
  deriving DecidableEq, Repr

@[legal_model] def reportPairs : LegalModel (List (Basis × Bearer)) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 21 "1"
        "人民法院判处管制、宣告缓刑、裁定假释的社区矫正对象，应当自判决、裁定生效之日起十日内到执行地社区矫正机构报到。"
     methods := [.literal]
     conclusion := "判决或裁定生效后由本人报到。"
     scopeNote := "列举本款主体范围，个案由谁实际负责另核。" },
   [(.control, .person),
    (.probation, .person),
    (.parole, .person)]⟩

@[legal_model] def reportTerms : LegalModel.EnumerationMapping reportPairs where
  entries := [("判处管制", [(.control, .person)]),
              ("宣告缓刑", [(.probation, .person)]),
              ("裁定假释", [(.parole, .person)])]

@[legal_model] def decisionPairs : LegalModel (List (Basis × Bearer)) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 21 "2"
        "人民法院决定暂予监外执行的社区矫正对象，由看守所或者执行取保候审、监视居住的公安机关自收到决定之日起十日内将社区矫正对象移送社区矫正机构。"
     methods := [.literal]
     conclusion := "收到法院决定后由看守所或执行相应措施的公安机关移送。"
     scopeNote := "列举本款主体范围，个案由谁实际负责另核。" },
   [(.courtDecision, .detentionCentre),
    (.courtDecision, .supervisingPolice)]⟩

@[legal_model] def decisionTerms : LegalModel.EnumerationMapping decisionPairs where
  entries := [("看守所", [(.courtDecision, .detentionCentre)]),
              ("执行取保候审、监视居住的公安机关", [(.courtDecision, .supervisingPolice)])]

@[legal_model] def approvalPairs : LegalModel (List (Basis × Bearer)) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 21 "3"
        "监狱管理机关、公安机关批准暂予监外执行的社区矫正对象，由监狱或者看守所自收到批准决定之日起十日内将社区矫正对象移送社区矫正机构。"
     methods := [.literal]
     conclusion := "收到批准决定后由监狱或看守所移送。"
     scopeNote := "列举本款主体范围，个案由谁实际负责另核。" },
   [(.prisonApproval, .prison),
    (.prisonApproval, .detentionCentre),
    (.policeApproval, .prison),
    (.policeApproval, .detentionCentre)]⟩

@[legal_model] def approvalTerms : LegalModel.EnumerationMapping approvalPairs where
  entries := [("监狱管理机关", [(.prisonApproval, .prison), (.prisonApproval, .detentionCentre)]),
              ("公安机关", [(.policeApproval, .prison), (.policeApproval, .detentionCentre)])]

/-- 只引用公安机关的法定类别，批准者和实际移送者分开。 -/
@[legal_model, legal_organization_use] def approvalRefs : OrganizationReferences approvalTerms :=
  ⟨fun
    | (.policeApproval, _) => some (.organizationType OrganizationAuthority.publicSecurityType)
    | _ => none⟩

@[legal_model, legal_organization_use] def decisionRefs : OrganizationReferences decisionTerms :=
  ⟨fun
    | (_, .supervisingPolice) => some (.organizationType OrganizationAuthority.publicSecurityType)
    | _ => none⟩

-- 同一看守所移送时，依批准机关区分类别。法院决定时另核执行措施的公安机关。
example :
    approvalRefs.referent (.policeApproval, .detentionCentre) =
      some (.organizationType OrganizationAuthority.publicSecurityType) ∧
    approvalRefs.referent (.prisonApproval, .detentionCentre) = none ∧
    decisionRefs.referent (.courtDecision, .supervisingPolice) =
      some (.organizationType OrganizationAuthority.publicSecurityType) := by decide

/-- 按依据选择计时起点。主体不明或不在该款范围时仍可单查计数，主体适用待定。 -/
@[legal_model] def handover :
    LegalModel (Option Basis → Option Bearer → Option Nat → Option Nat → Option Nat →
      FactStatus × FactStatus) :=
  ⟨{ source := reportPairs.reading.source
     supporting := [⟨decisionPairs.reading.source, .relatedProvision, "收到决定起算。"⟩,
                    ⟨approvalPairs.reading.source, .relatedProvision, "收到批准决定起算。"⟩]
     methods := [.literal, .systematic]
     conclusion := "三款均含第十日，但分别取生效、收到决定、收到批准决定后的计入日数。"
     scopeNote := "分别返回主体有明文依据与所选计数合限，不判个案交付有效性。"
     externalFacts := ["依据、履行者及三个起点至实际报到或移送的日数，矛盾或未核传空。"] },
   fun basis actor effective decided approved =>
     match basis with
     | none => (.undetermined, .undetermined)
     | some b =>
       let (pairs, days) := match b with
         | .control | .probation | .parole => (reportPairs.expected, effective)
         | .courtDecision => (decisionPairs.expected, decided)
         | .prisonApproval | .policeApproval => (approvalPairs.expected, approved)
       (if actor.any (fun a => (b, a) ∈ pairs) then .established else .undetermined,
        within 10 days)⟩

theorem bearer_routes (b : Basis) (a : Bearer) (e d p : Option Nat) :
    (handover.expected (some b) (some a) e d p).1 =
      (match b with
       | .control | .probation | .parole => if a = .person then .established else .undetermined
       | .courtDecision => if a = .detentionCentre ∨ a = .supervisingPolice then
           .established else .undetermined
       | _ => if a = .prison ∨ a = .detentionCentre then .established else .undetermined) := by
  cases b <;> cases a <;> rfl

theorem handover_clock (b : Basis) (a : Option Bearer) (e d p : Option Nat) :
    (handover.expected (some b) a e d p).2 =
      (match (match b with
        | .control | .probation | .parole => e
        | .courtDecision => d
        | _ => p) with
       | none => .undetermined
       | some n => if n < 11 then .established else .negated) := by
  cases b <;> simp [handover, within, Nat.lt_succ_iff] <;> split <;> rfl

theorem unknown_handover (b : Basis) (a : Option Bearer) (e d p : Option Nat) :
    handover.expected none a e d p = (.undetermined, .undetermined) ∧
    (handover.expected (some b) none e d p).1 = .undetermined := by
  cases b <;> exact ⟨rfl, rfl⟩

/-- 同一次外出的事实。批准指已获外出批准，不是定位审批。 -/
@[legal_model] structure Travel where
  leaves : FactStatus
  goodReason : FactStatus
  approved : FactStatus

/-- 依次判断须报批、应批准、可酌情简化、离市县未获批准。 -/
@[legal_model] def travelDuties :
    LegalModel (Travel → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 27 "1"
        "社区矫正对象离开所居住的市、县或者迁居，应当报经社区矫正机构批准。社区矫正机构对于有正当理由的，应当批准；对于因正常工作和生活需要经常性跨市、县活动的，可以根据情况，简化批准程序和方式。"
     methods := [.literal]
     conclusion := "离市县或迁居均须报批。正当理由触发应批准，简化程序的可能性不免除报批。"
     scopeNote := "只查第一款，不推定已经批准或已变更执行地。"
     externalFacts := ["离市县、外出获批、迁居、正当理由、因正常工作生活需要经常跨市县的事实。"] },
   fun t relocation frequent =>
     let required := t.leaves.or relocation
     (required, required.and t.goodReason, t.leaves.and frequent, t.leaves.and t.approved.not)⟩

theorem simplification_keeps_duty (r a : FactStatus) :
    travelDuties.expected ⟨.established, r, a⟩ .negated .established =
      (.established, r, .established, a.not) ∧
    travelDuties.expected ⟨.negated, r, a⟩ .established .negated =
      (.established, r, .negated, .negated) := by
  cases r <;> cases a <;> exact ⟨rfl, rfl⟩

/-- 五项分别指违反禁止令、无正当理由擅离、拒报受警告、违规受治安处罚、拟提请情形。 -/
@[legal_model, legal_non_action] inductive Ground where
  | injunction | absence | warning | penalty | proposal
  deriving DecidableEq, Repr

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 29 "1"
        "社区矫正对象有下列情形之一的，经县级司法行政部门负责人批准，可以使用电子定位装置，加强监督管理："
     supporting := [⟨.inEdition ⟨"cn_04_072", "2020-07-01"⟩ 29 "1.1"
        "（一）违反人民法院禁止令的；", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_04_072", "2020-07-01"⟩ 29 "1.2"
        "（二）无正当理由，未经批准离开所居住的市、县的；", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_04_072", "2020-07-01"⟩ 29 "1.3"
        "（三）拒不按照规定报告自己的活动情况，被给予警告的；", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_04_072", "2020-07-01"⟩ 29 "1.4"
        "（四）违反监督管理规定，被给予治安管理处罚的；", .relatedProvision, "第4项。"⟩,
       ⟨.inEdition ⟨"cn_04_072", "2020-07-01"⟩ 29 "1.5"
        "（五）拟提请撤销缓刑、假释或者暂予监外执行收监执行的。", .relatedProvision, "第5项。"⟩]
     methods := [.literal]
     conclusion := "所列五项择一，批准要求适用于每一项。"
     scopeNote := "不扩大至一般违规。" },
   [.injunction, .absence, .warning, .penalty, .proposal]⟩

@[legal_model] def groundTerms : LegalModel.EnumerationMapping grounds where
  entries := [("违反人民法院禁止令的", [.injunction]),
              ("无正当理由，未经批准离开所居住的市、县的", [.absence]),
              ("拒不按照规定报告自己的活动情况，被给予警告的", [.warning]),
              ("违反监督管理规定，被给予治安管理处罚的", [.penalty]),
              ("拟提请撤销缓刑、假释或者暂予监外执行收监执行的", [.proposal])]

/-- 警告、治安处罚各与本项行为相联系。末项指拟提请撤销缓刑、假释或
暂予监外执行收监执行，不要求已提出建议。 -/
@[legal_model] structure Record where
  breachedOrder : FactStatus
  trip : Travel
  refusedReport : FactStatus
  warnedForIt : FactStatus
  violatedSupervision : FactStatus
  punishedForIt : FactStatus
  contemplated : FactStatus

@[legal_model] def groundCheck (f : Record) : Ground → FactStatus
  | .injunction => f.breachedOrder
  | .absence => (f.trip.leaves.and f.trip.goodReason.not).and f.trip.approved.not
  | .warning => f.refusedReport.and f.warnedForIt
  | .penalty => f.violatedSupervision.and f.punishedForIt
  | .proposal => f.contemplated

@[legal_model] def tracking : LegalModel (Record → FactStatus → FactStatus) :=
  ⟨{ source := grounds.reading.source
     supporting := grounds.reading.supporting ++
       [⟨travelDuties.reading.source, .relatedProvision, "应批准与已批准分开取证。"⟩]
     methods := [.literal, .systematic]
     conclusion := "至少一项成立并获县级司法行政部门负责人批准才具备使用许可条件。"
     scopeNote := "只查第一款许可，不推断必须使用。"
     externalFacts := ["五项事实与县级司法行政部门负责人批准。"] },
   fun f consent => consent.and ((grounds.expected.map (groundCheck f)).foldr FactStatus.or .negated)⟩

theorem absence_elements (f : Record) :
    groundCheck f .absence = .established ↔
      f.trip.leaves = .established ∧ f.trip.goodReason = .negated ∧
      f.trip.approved = .negated := by
  simp only [groundCheck, FactStatus.and_eq_established_iff, and_assoc]
  cases f.trip.goodReason <;> cases f.trip.approved <;> simp [FactStatus.not]

theorem tracking_iff (f : Record) (c : FactStatus) :
    tracking.expected f c = .established ↔ c = .established ∧
      (f.breachedOrder = .established ∨ groundCheck f .absence = .established ∨
       (f.refusedReport = .established ∧ f.warnedForIt = .established) ∨
       (f.violatedSupervision = .established ∧ f.punishedForIt = .established) ∨
       f.contemplated = .established) := by
  have alt (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  simp [tracking, grounds, groundCheck, alt, FactStatus.and_eq_established_iff]

example : tracking.expected
    ⟨.negated, ⟨.established, .undetermined, .negated⟩, .negated, .negated,
      .negated, .negated, .negated⟩ .established = .undetermined := by decide

/-- 每段终点与该段起算满三个月的比较。允许非整月期间。 -/
@[legal_model] def segment : Option Ordering → FactStatus
  | none => .undetermined
  | some .gt => .negated
  | _ => .established

/-- 一次延长。必要性指届满后评估结果，审批指该次延长批准。 -/
@[legal_model] structure Extension where
  expired : FactStatus
  assessedNecessary : FactStatus
  approved : FactStatus
  endpoint : Option Ordering

@[legal_model] def renewal (x : Extension) : FactStatus :=
  ((x.expired.and x.assessedNecessary).and x.approved).and (segment x.endpoint)

@[legal_model] def duration :
    LegalModel (Option Ordering → List Extension → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 29 "2"
        "前款规定的使用电子定位装置的期限不得超过三个月。对于不需要继续使用的，应当及时解除；对于期限届满后，经评估仍有必要继续使用的，经过批准，期限可以延长，每次不得超过三个月。"
     methods := [.literal]
     conclusion := "首次和每次延长分别含三个月本数。逐次核届满、评估必要与批准，另查当前应及时解除。"
     scopeNote := "仅核各段上限及延长条件。不从次数推导总授权，不评判解除是否及时。"
     externalFacts := ["各段与对应日历月上限的比较、各次评估与批准、当前是否仍需使用。"] },
   fun initial xs needed => ((segment initial).and (FactStatus.all (xs.map renewal)), needed.not)⟩

theorem duration_iff (i : Option Ordering) (xs : List Extension) (n : FactStatus) :
    (duration.expected i xs n).1 = .established ↔
      (i = some .lt ∨ i = some .eq) ∧ ∀ x ∈ xs,
        x.expired = .established ∧ x.assessedNecessary = .established ∧
        x.approved = .established ∧ (x.endpoint = some .lt ∨ x.endpoint = some .eq) := by
  have bound (o : Option Ordering) : segment o = .established ↔
      o = some .lt ∨ o = some .eq := by
    cases o with
    | none => decide
    | some c => cases c <;> decide
  simp [duration, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff,
    renewal, bound, and_assoc]

/-- 任意有限次恰满上限仍通过逐段检查，但当前不再需要时须及时解除。 -/
theorem repeated_extensions (k : Nat) :
    duration.expected (some .eq)
      (List.replicate k ⟨.established, .established, .established, some .eq⟩)
      .negated = (.established, .established) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    simp [duration, segment, FactStatus.all, renewal, FactStatus.established_and] at ih ⊢
    exact ih

theorem segment_boundaries (n : FactStatus) (o : Option Ordering) :
    duration.expected o [] n =
      duration.expected (some .eq) [⟨.established, .established, .established, o⟩] n ∧
    (duration.expected none [] n).1 = .undetermined ∧
    (duration.expected (some .gt) [] n).1 = .negated := by
  cases o with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some c => cases c <;> exact ⟨rfl, rfl, rfl⟩

/-- 按同一个撤销事由分流。新罪和漏罪均指第2款限定的情形。
第二个结果只表示该事由应由社区矫正机构提出建议。 -/
@[legal_model] def routes :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 46 "3"
        "对于有第二款规定以外的其他需要撤销缓刑、假释情形的，社区矫正机构应当向原审人民法院或者执行地人民法院提出撤销缓刑、假释建议，并将建议书抄送人民检察院。社区矫正机构提出撤销缓刑、假释建议时，应当说明理由，并提供有关证据材料。"
     supporting := [⟨.inEdition ⟨"cn_04_072", "2020-07-01"⟩ 46 "2"
        "对于在考验期限内犯新罪或者发现判决宣告以前还有其他罪没有判决的，应当由审理该案件的人民法院撤销缓刑、假释，并书面通知原审人民法院和执行地社区矫正机构。", .relatedProvision, "新罪、漏罪由审理该案的法院处理。"⟩]
     methods := [.literal, .systematic]
     conclusion := "新罪或漏罪归审案法院，其他需要撤销的事由进入机构建议程序。"
     scopeNote := "按事由分别检查，不排除同一人另有事由。刑法实体条件另核。"
     externalFacts := ["考验期内犯新罪、考验期内发现宣判前漏罪、是否有第2款以外需要撤销的事由。"] },
   fun newCrime discovered otherGround =>
     let judicial := newCrime.or discovered
     (judicial, judicial.not.and otherGround)⟩

theorem proposal_route (a b r : FactStatus) :
    ((routes.expected a b r).1 = .established ↔ a = .established ∨ b = .established) ∧
    ((routes.expected a b r).2 = .established ↔
      a = .negated ∧ b = .negated ∧ r = .established) := by
  cases a <;> cases b <;> cases r <;> decide

/-- 已走机构建议程序时，分开判断本法列明的法院范围与抄送、理由和证据。 -/
@[legal_model] def proposal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := routes.reading.source
     methods := [.literal]
     conclusion := "原审或执行地法院在本款范围内，抄送检察院、说明理由和提供证据均需核实。"
     scopeNote := "只核法条列名，不决定实际管辖或材料充分性。"
     externalFacts := ["受文法院是否为原审、执行地法院，是否抄送、说明理由并提供有关证据。"] },
   fun original localCourt copied reasons proof =>
     (original.or localCourt, (copied.and reasons).and proof)⟩

theorem proposal_steps (o l c r e : FactStatus) :
    proposal.expected o l c r e = (.established, .established) ↔
      (o = .established ∨ l = .established) ∧
      c = .established ∧ r = .established ∧ e = .established := by
  simp only [proposal, Prod.mk.injEq, FactStatus.and_eq_established_iff, and_assoc]
  cases o <;> cases l <;> simp [FactStatus.or]

/-- 已向法院提出撤销建议，核查该机构提请逮捕的同时性与风险依据。 -/
@[legal_model] def arrestRequest :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 47 "1"
        "被提请撤销缓刑、假释的社区矫正对象可能逃跑或者可能发生社会危险的，社区矫正机构可以在提出撤销缓刑、假释建议的同时，提请人民法院决定对其予以逮捕。"
     methods := [.literal]
     conclusion := "可能逃跑或可能发生社会危险有其一即可满足风险条件，提请须与建议同时。"
     scopeNote := "只核本款许可条件，不推定法院决定逮捕。"
     externalFacts := ["是否同时、逃跑可能、社会危险可能。"] },
   fun simultaneous flight danger => simultaneous.and (flight.or danger)⟩

theorem request_conditions (s f d : FactStatus) :
    arrestRequest.expected s f d = .established ↔
      s = .established ∧ (f = .established ∨ d = .established) := by
  cases s <;> cases f <;> cases d <;> decide

/-- 两项时限分别核定。未实际逮捕没有羁押计数。 -/
@[legal_model] def arrestLimits :
    LegalModel (Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 47 "2"
        "人民法院应当在四十八小时内作出是否逮捕的决定。决定逮捕的，由公安机关执行。逮捕后的羁押期限不得超过三十日。"
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "community-corrections-coordination"
          "关于进一步加强社区矫正工作衔接配合管理的意见", "2026-02-21", 17, "2"⟩,
          "人民法院应当在收到社区矫正机构提请逮捕的法律文书及有关证据材料后，四十八小时内作出是否逮捕的决定，并送达社区矫正机构，抄送执行地县级人民检察院。"⟩,
          .companionNorm, "适用两高两部2026年修订意见第17点时，据此核定小时起点。"⟩]
     conclusion := "法院决定用小时，公安机关实际逮捕后的羁押用日，两上限均含本数。"
     scopeNote := "不从决定时刻推算逮捕时刻。只核期限，不查执行权限。"
     externalFacts := ["法院收齐提请逮捕文书及有关证据后至决定的计入小时、逮捕后计入羁押日数。"] },
   fun h d => (within 48 h, within 30 d)⟩

@[legal_model] def ruling :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 48 "1"
        "人民法院应当在收到社区矫正机构撤销缓刑、假释建议书后三十日内作出裁定，将裁定书送达社区矫正机构和公安机关，并抄送人民检察院。"
     methods := [.literal]
     conclusion := "收到建议书后第三十日仍合限。向两方送达和抄送检察院另核。"
     scopeNote := "不把裁定时限直接套给送达或抄送。"
     externalFacts := ["收到建议书至裁定的计入日数、送达社区矫正机构、送达公安机关、抄送检察院。"] },
   fun d institution police procurator =>
     (within 30 d, (institution.and police).and procurator)⟩

theorem arrest_and_ruling_limits (h d r : Nat) (i p c : FactStatus) :
    arrestLimits.expected (some h) (some d) =
      (if h < 49 then .established else .negated,
       if d < 31 then .established else .negated) ∧
    (ruling.expected (some r) i p c).1 = (if r < 31 then .established else .negated) ∧
    ((ruling.expected (some r) i p c).2 = .established ↔
      i = .established ∧ p = .established ∧ c = .established) := by
  simp [arrestLimits, ruling, within, Nat.lt_succ_iff, FactStatus.and_eq_established_iff, and_assoc]

theorem unknown_limits (h d : Option Nat) (i p c : FactStatus) :
    (arrestLimits.expected none d).1 = .undetermined ∧
    (arrestLimits.expected h none).2 = .undetermined ∧
    (ruling.expected none i p c).1 = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 同一连续计日轴上的压力测试。存在羁押超限、裁定仍及时的共同观察日，
当且仅当实际逮捕比收建议书早。这里只比较计数，不推定倒序合法或确实发生。 -/
theorem custody_first_iff (arrest receipt : Nat) :
    (∃ day : Nat, arrest ≤ day ∧ receipt ≤ day ∧
      (arrestLimits.expected none (some (day - arrest))).2 = .negated ∧
      (ruling.expected (some (day - receipt)) .undetermined .undetermined
        .undetermined).1 = .established) ↔ arrest < receipt := by
  simp [arrestLimits, ruling, within]
  constructor
  · rintro ⟨day, h⟩
    omega
  · intro h
    exact ⟨receipt + 30, by omega⟩

/-- 收件在先时，裁定逾期不推出羁押超限。 -/
theorem ruling_first (receipt arrest : Nat) (h : receipt < arrest) :
    (ruling.expected (some (arrest + 30 - receipt)) .undetermined .undetermined
      .undetermined).1 = .negated ∧
    (arrestLimits.expected none (some (arrest + 30 - arrest))).2 = .established := by
  simp [ruling, arrestLimits, within]
  omega

/-- 假设已独立核定只有裁定末日顺延 shift 日。在顺延后的末日裁定，
其计入量扣去顺延量。逮捕在收件当日或之后且不晚于观察日时，
该日羁押超限当且仅当顺延量大于两起点间隔。非对顺延适用的认定。 -/
theorem shifted_deadline (receipt arrest shift : Nat) (order : receipt ≤ arrest)
    (started : arrest ≤ receipt + 30 + shift) :
    let day := receipt + 30 + shift
    (ruling.expected (some (day - receipt - shift)) .undetermined .undetermined
      .undetermined).1 = .established ∧
    ((arrestLimits.expected none (some (day - arrest))).2 = .negated ↔
      arrest - receipt < shift) := by
  simp [ruling, arrestLimits, within]
  omega

/-- 已逮捕对象，法院不予撤销时公安机关须立即释放。未裁明不能推断。 -/
@[legal_model] def releaseDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 48 "4"
        "人民法院裁定不予撤销缓刑、假释的，对被逮捕的社区矫正对象，公安机关应当立即予以释放。"
     methods := [.literal]
     conclusion := "不予撤销的裁定与已逮捕共同触发立即释放义务。"
     scopeNote := "未裁定时裁定方向未定。不否定其他释放依据。"
     externalFacts := ["是否裁定不予撤销、是否已被逮捕。"] },
   fun refusal arrested => refusal.and arrested⟩

theorem release_before_limit (d : Nat) (h : d < 30) :
    (arrestLimits.expected none (some d)).2 = .established ∧
    (∀ r a : FactStatus, releaseDuty.expected r a = .established ↔
      r = .established ∧ a = .established) := by
  exact ⟨by simp [arrestLimits, within, Nat.le_of_lt h], FactStatus.and_eq_established_iff⟩


-- 按专题范围独立核对绑定位置，防止规则计算未变而条款误移。
example :
    ([documents.reading.source, reportPairs.reading.source, decisionPairs.reading.source,
      approvalPairs.reading.source, travelDuties.reading.source, grounds.reading.source,
      duration.reading.source, routes.reading.source, arrestRequest.reading.source,
      arrestLimits.reading.source, ruling.reading.source, releaseDuty.reading.source] ++
      (grounds.reading.supporting ++ routes.reading.supporting ++
        arrestLimits.reading.supporting).map (·.source)).map
          (fun s => (s.provision.article, s.provision.paragraph)) =
    [(20,"1"), (21,"1"), (21,"2"), (21,"3"), (27,"1"), (29,"1"), (29,"2"),
     (46,"3"), (47,"1"), (47,"2"), (48,"1"), (48,"4"), (29,"1.1"), (29,"1.2"),
     (29,"1.3"), (29,"1.4"), (29,"1.5"), (46,"2"), (17,"2")] := by rfl

end CnLaw.Semantics.CommunityCorrections.Execution
