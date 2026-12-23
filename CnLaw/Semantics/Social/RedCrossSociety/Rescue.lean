import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国红十字会法》组织监督、救援与标志保护
2017-02-24 修订，2017-05-08 施行。第8、11至16、27条选段。
https://wjw.wuxi.gov.cn/doc/2023/02/03/3874847.shtml

先核两会对会员代表大会的责任，再区分救助对象、优先通行和履职保护。
最后核标志所指对象、使用限制与责任条件。每次针对同一事件和行为，
同一事实的证据缺失或冲突记为未定。否定仅针对所问要件。
-/

namespace CnLaw.Semantics.Social.RedCrossSociety.Rescue
open CnLaw CnLaw.Organization
open FactStatus (and_eq_established_iff established_and)

@[legal_auxiliary "三值析取成立的充要条件，供不同条款的选择要件复用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 各级红十字会中均须设立的两个机构。 -/
@[legal_model, legal_non_action] inductive Board where
  | council
  | supervisors
  deriving DecidableEq

@[legal_model] def boards : LegalModel (List Board) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-02-24", 8, "1"⟩,
        "各级红十字会设立理事会、监事会。"⟩
     methods := [.literal]
     conclusion := "理事会、监事会均须设立。"
     scopeNote := "仅列本款两会，不把执行委员会列作第三个由大会选举的机构。" },
   [.council, .supervisors]⟩

@[legal_model] def boardTerms : LegalModel.EnumerationMapping boards :=
  { entries := [("理事会", [.council]), ("监事会", [.supervisors])] }

/-- 每一机构分别核实，四项关系的相对方都是会员代表大会。 -/
@[legal_model] structure BoardRecord where
  electedByCongress : FactStatus
  accountableToCongress : FactStatus
  reportedToCongress : FactStatus
  supervisedByCongress : FactStatus

@[legal_model] def governance : LegalModel ((Board → BoardRecord) → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 8 "1"
        "理事会、监事会由会员代表大会选举产生，向会员代表大会负责并报告工作，接受其监督。"
     methods := [.literal]
     supporting := [⟨boards.reading.source, .relatedProvision, "须分别核对的两会。"⟩]
     conclusion := "两会各自满足大会选举、负责、报告和接受监督要求，方为全部符合。"
     scopeNote := "只核第一款第二句，不推算任期。"
     externalFacts := ["同一级两会的选举记录、负责关系、报告和接受监督情况。"] },
   fun records => FactStatus.all (boards.expected.map fun b =>
     let r := records b
     r.electedByCongress.and (r.accountableToCongress.and
       (r.reportedToCongress.and r.supervisedByCongress)))⟩

theorem governance_iff (f : Board → BoardRecord) :
    governance.expected f = .established ↔ ∀ b,
      (f b).electedByCongress = .established ∧ (f b).accountableToCongress = .established ∧
      (f b).reportedToCongress = .established ∧ (f b).supervisedByCongress = .established := by
  simp only [governance, FactStatus.all_eq_established_iff, List.forall_mem_map,
    and_eq_established_iff]
  constructor
  · intro h b
    exact h b (by cases b <;> decide)
  · exact fun h b _ => h b

/-- 理事会已报告不能补足监事会的报告。 -/
theorem supervisors_report (s : FactStatus) :
    governance.expected (fun b => ⟨.established, .established,
      if b = .supervisors then s else .established, .established⟩) = s := by
  cases s <;> rfl

/-- 两条共用的事件事实。“其他”只收经核实属于开放范围的突发事件。 -/
@[legal_model] structure Incident where
  war : FactStatus
  armedConflict : FactStatus
  naturalDisaster : FactStatus
  accidentDisaster : FactStatus
  publicHealth : FactStatus
  otherEmergency : FactStatus

@[legal_model] def emergency : LegalModel (Incident → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 11 "1.1"
        "在战争、武装冲突和自然灾害、事故灾难、公共卫生事件等突发事件中"
     methods := [.literal]
     conclusion := "任一列举情形或其他符合条件的突发事件均可触发。"
     scopeNote := "不要求多种灾情同时出现，不自行认定其他事件的性质。"
     externalFacts := ["战争、武装冲突、各类灾情及其他突发事件的认定。"] },
   fun e => (e.war.or e.armedConflict).or (e.naturalDisaster.or
     (e.accidentDisaster.or (e.publicHealth.or e.otherEmergency)))⟩

@[legal_model] def aid : LegalModel (Incident → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 11 "1.1"
        "在战争、武装冲突和自然灾害、事故灾难、公共卫生事件等突发事件中，对伤病人员和其他受害者提供紧急救援和人道救助；"
     methods := [.literal]
     conclusion := "事件范围内，伤病人员和其他受害者均属红十字会紧急救援和人道救助对象。"
     scopeNote := "仅核该项第二句，不判断救助是否充分。"
     externalFacts := ["事件性质和待救助人的伤病、其他受害情况。"] },
   fun e injured otherVictim => (emergency.expected e).and (injured.or otherVictim)⟩

theorem aid_iff (e : Incident) (i v : FactStatus) :
    aid.expected e i v = .established ↔
      ((e.war = .established ∨ e.armedConflict = .established) ∨
       e.naturalDisaster = .established ∨ e.accidentDisaster = .established ∨
       e.publicHealth = .established ∨ e.otherEmergency = .established) ∧
      (i = .established ∨ v = .established) := by
  simp only [aid, emergency, and_eq_established_iff, either]

/-- 通行对象的类别可重叠，各项均针对同一对象。 -/
@[legal_model] structure Passage where
  person : FactStatus
  supplies : FactStatus
  transport : FactStatus
  rescueMission : FactStatus
  reliefMission : FactStatus
  marked : FactStatus

@[legal_model] def priority : LegalModel (Incident → Passage → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 12 "1"
        "在战争、武装冲突和自然灾害、事故灾难、公共卫生事件等突发事件中，执行救援、救助任务并标有红十字标志的人员、物资和交通工具有优先通行的权利。"
     methods := [.literal, .systematic]
     supporting := [⟨emergency.reading.source, .relatedProvision, "与第十一条相同的事件范围。"⟩]
     conclusion := "三类对象中任一类须在相应事件中执行救援或救助任务，且标有红十字标志。"
     scopeNote := "仅核本条明示条件，不从标有标志推定使用合法或任务真实。"
     externalFacts := ["事件、对象类别、实际任务及标志事实。"] },
   fun e p => (emergency.expected e).and ((p.person.or (p.supplies.or p.transport)).and
     ((p.rescueMission.or p.reliefMission).and p.marked))⟩

theorem priority_iff (e : Incident) (p : Passage) :
    priority.expected e p = .established ↔ emergency.expected e = .established ∧
      (p.person = .established ∨ p.supplies = .established ∨ p.transport = .established) ∧
      (p.rescueMission = .established ∨ p.reliefMission = .established) ∧
      p.marked = .established := by
  simp only [priority, and_eq_established_iff, either]

theorem other_emergency (o : FactStatus) :
    let e : Incident := ⟨.negated, .negated, .negated, .negated, .negated, o⟩
    aid.expected e .negated .established = o ∧
    priority.expected e ⟨.negated, .established, .negated, .negated, .established, .established⟩ = o := by
  cases o <;> exact ⟨rfl, rfl⟩

/-- 同一被阻碍者的身份、履职合法性、职责类别和实际阻碍。 -/
@[legal_model] structure Interference where
  staff : FactStatus
  lawful : FactStatus
  rescue : FactStatus
  relief : FactStatus
  firstAid : FactStatus
  obstructed : FactStatus

@[legal_model] def obstruction : LegalModel (Interference → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 13 "1"
        "任何组织和个人不得阻碍红十字会工作人员依法履行救援、救助、救护职责。"
     methods := [.literal]
     conclusion := "任何组织或个人阻碍红十字会工作人员依法履行三类职责之一即触及禁令。"
     scopeNote := "不要求有优先通行权，不推定拒绝让行必定构成阻碍。"
     externalFacts := ["工作人员身份、依法履职、职责类别与阻碍事实。"] },
   fun f => f.staff.and (f.lawful.and ((f.rescue.or (f.relief.or f.firstAid)).and f.obstructed))⟩

theorem obstruction_iff (f : Interference) :
    obstruction.expected f = .established ↔ f.staff = .established ∧ f.lawful = .established ∧
      (f.rescue = .established ∨ f.relief = .established ∨ f.firstAid = .established) ∧
      f.obstructed = .established := by
  simp only [obstruction, and_eq_established_iff, either]

/-- 即使未标示而不能据第十二条优先通行，阻碍依法救援仍受禁止。 -/
theorem unmarked_rescuer (e : Incident) :
    priority.expected e ⟨.established, .negated, .negated, .established, .negated, .negated⟩ =
      .negated ∧ obstruction.expected
        ⟨.established, .established, .established, .negated, .negated, .established⟩ =
      .established := by
  change (emergency.expected e).and .negated = .negated ∧ _
  cases emergency.expected e <;> exact ⟨rfl, rfl⟩

/-- 对象在战争或武装冲突中应受尊重和保护的地位，区别于实际佩戴时间。 -/
@[legal_model] def protectiveObject :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 14 "3"
        "红十字标志的保护使用，是标示在战争、武装冲突中必须受到尊重和保护的人员和设备、设施。"
     methods := [.literal]
     conclusion := "人员、设备或设施还须具备在战争或武装冲突中必须受到尊重和保护的地位。"
     scopeNote := "只核保护使用的标示对象，不据此判定和平时期能否使用标志。"
     externalFacts := ["人员、设备、设施类别和战时或武装冲突中的受保护地位。"] },
   fun person equipment facility protectedStatus =>
     (person.or (equipment.or facility)).and protectedStatus⟩

@[legal_model] def indicativeObject : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 14 "4"
        "红十字标志的标明使用，是标示与红十字活动有关的人或者物。"
     methods := [.literal]
     conclusion := "无论人或物，均须核实与红十字活动有关。"
     scopeNote := "仅核标明对象，不能据此取得使用许可。"
     externalFacts := ["是否为人或物以及与红十字活动的关联。"] },
   fun person thing related => (person.or thing).and related⟩

theorem protective_iff (p e f s : FactStatus) :
    protectiveObject.expected p e f s = .established ↔
      (p = .established ∨ e = .established ∨ f = .established) ∧ s = .established := by
  simp only [protectiveObject, and_eq_established_iff, either]

theorem indicative_iff (p t r : FactStatus) :
    indicativeObject.expected p t r = .established ↔
      (p = .established ∨ t = .established) ∧ r = .established := by
  simp only [indicativeObject, and_eq_established_iff, either]

theorem related_equipment (s : FactStatus) :
    indicativeObject.expected .negated .established .established = .established ∧
    protectiveObject.expected .negated .established .negated s = s :=
  ⟨rfl, established_and s⟩

/-- 分列本条义务的触发与不符合要求的情形。主体未确认时不评价其使用。 -/
@[legal_model] def militaryUse : LegalModel (FactStatus → FactStatus → FactStatus →
    FactStatus × FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 15 "1"
        "国家武装力量的医疗卫生机构使用红十字标志，应当符合日内瓦公约及其附加议定书的有关规定。"
     methods := [.literal]
     conclusion := "特定机构使用时触发遵约要求，确认不符合才认定该项违反。"
     scopeNote := "首项只核主体与使用，第二项在主体不符或未明时未定。不代判条约。"
     externalFacts := ["国家武装力量医疗卫生机构身份、使用事实、有关公约及附加议定书的符合性。"] },
   fun institution used compliant => (institution.and used,
     if institution = .established then used.and compliant.not else .undetermined)⟩

theorem military_breach_iff (i u c : FactStatus) :
    (militaryUse.expected i u c).2 = .established ↔
      i = .established ∧ u = .established ∧ c = .negated := by
  cases i <;> cases u <;> cases c <;> decide

theorem military_scope (i u c : FactStatus) (h : i ≠ .established) :
    (militaryUse.expected i u c).2 = .undetermined := by
  simp only [militaryUse, ite_eq_right h]

example : militaryUse.expected .established .established .undetermined =
    (.established, .undetermined) := rfl

/-- 每一行为均就红十字标志或名称核实，牟利指利用该对象牟利。 -/
@[legal_model] structure Conduct where
  impersonation : FactStatus
  abuse : FactStatus
  alteration : FactStatus
  profiteering : FactStatus

@[legal_model] def prohibited : LegalModel (Conduct → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 16 "1"
        "禁止利用红十字标志和名称牟利，禁止以任何形式冒用、滥用、篡改红十字标志和名称。"
     methods := [.literal]
     conclusion := "标志和名称均受保护。利用其牟利与冒用、滥用、篡改各自足以触及禁令。"
     scopeNote := "按具体行为认定，不要求同时涉及标志与名称，不从优先通行条件缺失反推滥用。"
     externalFacts := ["对红十字标志或名称的冒用、滥用、篡改及利用其牟利。"] },
   fun c => (c.impersonation.or (c.abuse.or c.alteration)).or c.profiteering⟩

theorem prohibited_iff (c : Conduct) :
    prohibited.expected c = .established ↔
      (c.impersonation = .established ∨ c.abuse = .established ∨
       c.alteration = .established) ∨ c.profiteering = .established := by
  simp only [prohibited, either]

theorem no_profit_needed (profit : FactStatus) :
    prohibited.expected ⟨.negated, .negated, .established, profit⟩ = .established := rfl

/-- 只问第一款第一、二、五项是否至少命中一项，保留未核的其他行为。 -/
@[legal_model] def listed : LegalModel (Conduct → Interference → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 27 "1.5"
        "（五）阻碍红十字会工作人员依法履行救援、救助、救护职责的；"
     methods := [.systematic, .literal]
     supporting := [
       ⟨boards.reading.source.atPosition 27 "1.1"
         "（一）冒用、滥用、篡改红十字标志和名称的；", .relatedProvision, "标志或名称受侵害。"⟩,
       ⟨boards.reading.source.atPosition 27 "1.2"
         "（二）利用红十字标志和名称牟利的；", .relatedProvision, "利用其牟利。"⟩,
       ⟨prohibited.reading.source, .relatedProvision, "第一、二项对应的禁令。"⟩,
       ⟨obstruction.reading.source, .relatedProvision, "第五项对应的禁令。"⟩]
     conclusion := "前两项与第五项分别承接第十六条和第十三条，任一成立即命中所选范围。"
     scopeNote := "未核第三、四、六项。"
     externalFacts := ["同一行为人涉及标志或名称和阻碍履职的事实。"] },
   fun c f => (prohibited.expected c).or (obstruction.expected f)⟩

/-- 三种后果的附加条件按同一行为分别核实，不由损害推断违法犯罪。 -/
@[legal_model] structure Consequences where
  civil : FactStatus
  publicOrder : FactStatus
  criminal : FactStatus

@[legal_model] def grounds : LegalModel (FactStatus → Conduct → Interference →
    FactStatus → FactStatus → FactStatus → Consequences) :=
  ⟨{ source := boards.reading.source.atPosition 27 "1"
        "自然人、法人或者其他组织有下列情形之一，造成损害的，依法承担民事责任；构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任："
     methods := [.literal, .systematic]
     supporting := [⟨listed.reading.source, .relatedProvision, "与前两项择一的阻碍行为。"⟩]
     conclusion := "主体确属本款范围时，所选行为须分别结合造成损害、构成违反治安管理行为、构成犯罪判断。"
     scopeNote := "主体不明或不符时三项均未定。只筛查所选项的条件，不裁断竞合、处罚或最终赔偿。"
     externalFacts := ["自然人、法人或其他组织身份，所选行为造成损害、构成治安违法和犯罪的认定。"] },
   fun actor c f harm violation crime =>
     if actor = .established then
       let hit := listed.expected c f
       ⟨hit.and harm, hit.and violation, hit.and crime⟩
     else ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem outside_actor (a : FactStatus) (c : Conduct) (f : Interference)
    (d v k : FactStatus) (h : a ≠ .established) :
    grounds.expected a c f d v k = ⟨.undetermined, .undetermined, .undetermined⟩ := by
  simp only [grounds, ite_eq_right h]

theorem civil_iff (a : FactStatus) (c : Conduct) (f : Interference) (d v k : FactStatus) :
    (grounds.expected a c f d v k).civil = .established ↔ a = .established ∧
      (prohibited.expected c = .established ∨ obstruction.expected f = .established) ∧
      d = .established := by
  cases a <;> simp [grounds, listed, and_eq_established_iff, either]

theorem separate_grounds (c : Conduct) (f : Interference) (h : listed.expected c f = .established)
    (d v k : FactStatus) :
    grounds.expected .established c f d v k = ⟨d, v, k⟩ := by
  simp [grounds, h, established_and]

/-- 单独核第二款的处罚转致，不从转致推定已构成治安违法或犯罪。 -/
@[legal_model] def referral : LegalModel (FactStatus → Conduct → FactStatus) :=
  ⟨{ source := boards.reading.source.atPosition 27 "2"
        "红十字会及其工作人员有前款第一项、第二项所列行为的，按照前款规定处罚。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨boards.reading.source.atPosition 27 "1.1"
         "（一）冒用、滥用、篡改红十字标志和名称的；", .relatedProvision, "转致第一项。"⟩,
       ⟨boards.reading.source.atPosition 27 "1.2"
         "（二）利用红十字标志和名称牟利的；", .relatedProvision, "转致第二项。"⟩,
       ⟨prohibited.reading.source, .relatedProvision, "对应的两组禁令。"⟩]
     conclusion := "对红十字会及其工作人员，第二款转致只取前两项，未及第五项。"
     scopeNote := "第一参数核实是否为红十字会或其工作人员。不属该主体或身份未明时不作本款评价。"
     externalFacts := ["行为人身份，标志或名称相关行为。"] },
   fun insider c => if insider = .established then prohibited.expected c else .undetermined⟩

theorem referral_iff (a : FactStatus) (c : Conduct) :
    referral.expected a c = .established ↔ a = .established ∧
      ((c.impersonation = .established ∨ c.abuse = .established ∨
        c.alteration = .established) ∨ c.profiteering = .established) := by
  cases a <;> simp [referral, prohibited_iff]

/-- 仅有阻碍行为时，第一款可命中，第二款转致不适用。 -/
theorem obstruction_alone (f : Interference) (h : obstruction.expected f = .established) :
    let c : Conduct := ⟨.negated, .negated, .negated, .negated⟩
    listed.expected c f = .established ∧ referral.expected .established c = .negated := by
  simp [listed, h]
  exact ⟨rfl, rfl⟩

example : referral.expected .undetermined ⟨.negated, .negated, .negated, .established⟩ =
    .undetermined := rfl

-- 相邻条款的计算可能相同。独立核对主引位置及第二十七条两处转引，防止错引。
example :
    let position := fun s : LawSource.SourceText => (s.provision.article, s.provision.paragraph)
    [boards.reading, governance.reading, emergency.reading, aid.reading, priority.reading,
     obstruction.reading, protectiveObject.reading, indicativeObject.reading, militaryUse.reading,
     prohibited.reading, listed.reading, grounds.reading, referral.reading].map
        (fun r => position r.source) =
      [(8, "1"), (8, "1"), (11, "1.1"), (11, "1.1"), (12, "1"), (13, "1"),
       (14, "3"), (14, "4"), (15, "1"), (16, "1"), (27, "1.5"), (27, "1"), (27, "2")] ∧
    [listed.reading, referral.reading].map
        (fun r => (r.supporting.take 2).map (fun s => position s.source)) =
      [[(27, "1.1"), (27, "1.2")], [(27, "1.1"), (27, "1.2")]] := by
  exact ⟨rfl, rfl⟩

/-! ## 逐条原文—规则机器核验投影（第 8、11 至 16、27 条） -/

/-- 本模块《红十字会法》组织、职责、标志保护与法律责任各规范分句类别。 -/
@[legal_model, legal_non_action] inductive RedCrossRescueNormClause where
  | art8p1CouncilAndSupervisors
  | art8p2CouncilElectionAndExecution
  | art8p3ExecutiveCommitteeDefinition
  | art8p4SupervisorsElectionAndOversight
  | art11DutiesIntro
  | art12PriorityPassageRight
  | art13NoObstructionOfDuties
  | art14p1EmblemSpecification
  | art14p2EmblemFunctions
  | art14p3ProtectiveUseDefinition
  | art14p3ProtectiveUseRules
  | art14p4IndicativeUseDefinition
  | art14p4IndicativeUseRules
  | art15MilitaryMedicalUseCompliance
  | art16LegalProtectionRight
  | art16NoProfiteeringOrAbuse
  | art27p1ThirdPartyLiabilityIntro
  | art27p2InsiderLiabilityReferral
  deriving DecidableEq, Repr

/-- 第 11 条红十字会九项法定职责。 -/
@[legal_model, legal_non_action] inductive Art11DutyItem where
  | rescueAndRelief
  | firstAidTraining
  | bloodAndOrganDonation
  | volunteerAndYouth
  | internationalRelief
  | genevaPromotion
  | governmentEntrustment
  | genevaCompliance
  | otherHumanitarianAssist
  deriving DecidableEq, Repr

/-- 第 27 条第 1 款六项侵害红十字会标志、名誉、财产及履职的违法情形。 -/
@[legal_model, legal_non_action] inductive Art27LiabilityItem where
  | emblemAbuse
  | emblemProfiteering
  | falseInfoReputation
  | propertyInfringement
  | dutyObstruction
  | otherStatutoryCircumstances
  deriving DecidableEq, Repr

@[legal_source] def art8p1FullSource : LawSource.SourceText where
  provision := ⟨.registered "cn_06_009", "2017-02-24", .ordinary 8, "1"⟩
  quotation := "各级红十字会设立理事会、监事会。理事会、监事会由会员代表大会选举产生，向会员代表大会负责并报告工作，接受其监督。"

@[legal_model] def art8p1Clause : LegalModel (List RedCrossRescueNormClause) :=
  art8p1FullSource.literalModel
    "各级红十字会设立理事会、监事会，由会员代表大会选举产生并向其负责、报告工作、接受监督。"
    "仅核对第 8 条第 1 款的两会设立与治理关系义务。"
    [.art8p1CouncilAndSupervisors]

@[legal_model] def art8p1Mapping : LegalModel.EnumerationMapping art8p1Clause :=
  art8p1Clause.mapSingleExplicit
    "各级红十字会设立理事会、监事会。理事会、监事会由会员代表大会选举产生，向会员代表大会负责并报告工作，接受其监督"
    [.art8p1CouncilAndSupervisors]

@[norm_projection] def art8p1Projection : LegalModel.EnumerationProjection art8p1Clause :=
  art8p1Mapping.statement .duty "各级红十字会"
    (decode := art8p1Mapping.decodeExact
      "设立理事会、监事会。理事会、监事会由会员代表大会选举产生，向会员代表大会负责并报告工作，接受其监督"
      "各级红十字会设立理事会、监事会。理事会、监事会由会员代表大会选举产生，向会员代表大会负责并报告工作，接受其监督")

@[legal_source] def art8p2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_06_009", "2017-02-24", .ordinary 8, "2"⟩
  quotation := "理事会民主选举产生会长和副会长。理事会执行会员代表大会的决议。"

@[legal_model] def art8p2Clause : LegalModel (List RedCrossRescueNormClause) :=
  art8p2Source.literalModel
    "理事会民主选举产生会长和副会长，并执行会员代表大会的决议。"
    "仅核对第 8 条第 2 款的理事会选举与执行程序。"
    [.art8p2CouncilElectionAndExecution]

@[legal_model] def art8p2Mapping : LegalModel.EnumerationMapping art8p2Clause :=
  art8p2Clause.mapSingleExplicit "理事会民主选举产生会长和副会长。理事会执行会员代表大会的决议" [.art8p2CouncilElectionAndExecution]

@[norm_projection] def art8p2Projection : LegalModel.EnumerationProjection art8p2Clause :=
  art8p2Mapping.statement .procedure "理事会"
    (decode := art8p2Mapping.decodeExact
      "民主选举产生会长和副会长。理事会执行会员代表大会的决议"
      "理事会民主选举产生会长和副会长。理事会执行会员代表大会的决议")

@[legal_source] def art8p3Source : LawSource.SourceText where
  provision := ⟨.registered "cn_06_009", "2017-02-24", .ordinary 8, "3"⟩
  quotation := "执行委员会是理事会的常设执行机构，其人员组成由理事会决定，向理事会负责并报告工作。"

@[legal_model] def art8p3Clause : LegalModel (List RedCrossRescueNormClause) :=
  art8p3Source.literalModel
    "执行委员会是理事会的常设执行机构，人员组成由理事会决定并向理事会负责和报告工作。"
    "仅核对第 8 条第 3 款的执行委员会定位定义。"
    [.art8p3ExecutiveCommitteeDefinition]

@[legal_model] def art8p3Mapping : LegalModel.EnumerationMapping art8p3Clause :=
  art8p3Clause.mapSingleExplicit "执行委员会是理事会的常设执行机构，其人员组成由理事会决定，向理事会负责并报告工作" [.art8p3ExecutiveCommitteeDefinition]

@[norm_projection] def art8p3Projection : LegalModel.EnumerationProjection art8p3Clause :=
  art8p3Mapping.statement .composition "执行委员会"
    (decode := art8p3Mapping.decodeExact
      "是理事会的常设执行机构，其人员组成由理事会决定，向理事会负责并报告工作"
      "执行委员会是理事会的常设执行机构，其人员组成由理事会决定，向理事会负责并报告工作")

@[legal_source] def art8p4Source : LawSource.SourceText where
  provision := ⟨.registered "cn_06_009", "2017-02-24", .ordinary 8, "4"⟩
  quotation := "监事会民主推选产生监事长和副监事长。理事会、执行委员会工作受监事会监督。"

@[legal_model] def art8p4Clause : LegalModel (List RedCrossRescueNormClause) :=
  art8p4Source.literalModel
    "监事会民主推选产生监事长和副监事长，监督理事会、执行委员会工作。"
    "仅核对第 8 条第 4 款的监事会推选与监督程序。"
    [.art8p4SupervisorsElectionAndOversight]

@[legal_model] def art8p4Mapping : LegalModel.EnumerationMapping art8p4Clause :=
  art8p4Clause.mapSingleExplicit "监事会民主推选产生监事长和副监事长。理事会、执行委员会工作受监事会监督" [.art8p4SupervisorsElectionAndOversight]

@[norm_projection] def art8p4Projection : LegalModel.EnumerationProjection art8p4Clause :=
  art8p4Mapping.statement .procedure "监事会"
    (decode := art8p4Mapping.decodeExact
      "民主推选产生监事长和副监事长。理事会、执行委员会工作受监事会监督"
      "监事会民主推选产生监事长和副监事长。理事会、执行委员会工作受监事会监督")

@[legal_model] def art11IntroClause : LegalModel (List RedCrossRescueNormClause) :=
  (boards.reading.source.atPosition (.ordinary 11) "1" "红十字会履行下列职责：").literalModel
    "红十字会履行第 11 条列举的九项法定职责。"
    "仅核对第 11 条第 1 款的职责统领句。"
    [.art11DutiesIntro]

@[legal_model] def art11IntroMapping : LegalModel.EnumerationMapping art11IntroClause :=
  art11IntroClause.mapSingleExplicit "红十字会履行下列职责：" [.art11DutiesIntro]

@[norm_projection] def art11IntroProjection : LegalModel.EnumerationProjection art11IntroClause :=
  art11IntroMapping.statement .duty "红十字会"
    (decode := art11IntroMapping.decodeExact
      "履行下列职责：开展救援、救灾的相关工作，建立红十字应急救援体系；开展应急救护培训，普及应急救护、防灾避险和卫生健康知识，组织志愿者参与现场救护；参与、推动无偿献血、遗体和人体器官捐献工作，参与开展造血干细胞捐献的相关工作；组织开展红十字志愿服务、红十字青少年工作；参加国际人道主义救援工作；宣传国际红十字和红新月运动的基本原则和日内瓦公约及其附加议定书；依照国际红十字和红新月运动的基本原则，完成人民政府委托事宜；依照日内瓦公约及其附加议定书的有关规定开展工作；协助人民政府开展与其职责相关的其他人道主义服务活动"
      "红十字会履行下列职责：")

@[legal_model] def art11Items : LegalModel (List Art11DutyItem) :=
  (boards.reading.source.atPosition (.ordinary 11) "1"
    "（一）开展救援、救灾的相关工作，建立红十字应急救援体系。在战争、武装冲突和自然灾害、事故灾难、公共卫生事件等突发事件中，对伤病人员和其他受害者提供紧急救援和人道救助；\n（二）开展应急救护培训，普及应急救护、防灾避险和卫生健康知识，组织志愿者参与现场救护；\n（三）参与、推动无偿献血、遗体和人体器官捐献工作，参与开展造血干细胞捐献的相关工作；\n（四）组织开展红十字志愿服务、红十字青少年工作；\n（五）参加国际人道主义救援工作；\n（六）宣传国际红十字和红新月运动的基本原则和日内瓦公约及其附加议定书；\n（七）依照国际红十字和红新月运动的基本原则，完成人民政府委托事宜；\n（八）依照日内瓦公约及其附加议定书的有关规定开展工作；\n（九）协助人民政府开展与其职责相关的其他人道主义服务活动。").literalModel
    "第 11 条列举的九项红十字会职责。"
    "逐项覆盖第 11 条第 1 款九项列举原文。"
    [.rescueAndRelief, .firstAidTraining, .bloodAndOrganDonation, .volunteerAndYouth,
     .internationalRelief, .genevaPromotion, .governmentEntrustment, .genevaCompliance,
     .otherHumanitarianAssist]

@[legal_model] def art11ItemsMapping : LegalModel.EnumerationMapping art11Items :=
  art11Items.mapAtoms
    [("开展救援、救灾的相关工作，建立红十字应急救援体系。在战争、武装冲突和自然灾害、事故灾难、公共卫生事件等突发事件中，对伤病人员和其他受害者提供紧急救援和人道救助", .rescueAndRelief),
     ("开展应急救护培训，普及应急救护、防灾避险和卫生健康知识，组织志愿者参与现场救护", .firstAidTraining),
     ("参与、推动无偿献血、遗体和人体器官捐献工作，参与开展造血干细胞捐献的相关工作", .bloodAndOrganDonation),
     ("组织开展红十字志愿服务、红十字青少年工作", .volunteerAndYouth),
     ("参加国际人道主义救援工作", .internationalRelief),
     ("宣传国际红十字和红新月运动的基本原则和日内瓦公约及其附加议定书", .genevaPromotion),
     ("依照国际红十字和红新月运动的基本原则，完成人民政府委托事宜", .governmentEntrustment),
     ("依照日内瓦公约及其附加议定书的有关规定开展工作", .genevaCompliance),
     ("协助人民政府开展与其职责相关的其他人道主义服务活动", .otherHumanitarianAssist)]

@[legal_model] def art12Clause : LegalModel (List RedCrossRescueNormClause) :=
  priority.reading.source.literalModel
    "突发事件中执行救援、救助任务并标有红十字标志的人员、物资和交通工具有优先通行权。"
    "仅核对第 12 条第 1 款的优先通行权。"
    [.art12PriorityPassageRight]

@[legal_model] def art12Mapping : LegalModel.EnumerationMapping art12Clause :=
  art12Clause.mapSingleExplicit
    "在战争、武装冲突和自然灾害、事故灾难、公共卫生事件等突发事件中，执行救援、救助任务并标有红十字标志的人员、物资和交通工具有优先通行的权利"
    [.art12PriorityPassageRight]

@[norm_projection] def art12Projection : LegalModel.EnumerationProjection art12Clause :=
  art12Mapping.statement .right "执行救援、救助任务并标有红十字标志的人员、物资和交通工具"
    (decode := art12Mapping.decodeExact
      "有优先通行的权利"
      "在战争、武装冲突和自然灾害、事故灾难、公共卫生事件等突发事件中，执行救援、救助任务并标有红十字标志的人员、物资和交通工具有优先通行的权利")
    (prerequisites := ["在战争、武装冲突和自然灾害、事故灾难、公共卫生事件等突发事件中"])

@[legal_model] def art13Clause : LegalModel (List RedCrossRescueNormClause) :=
  obstruction.reading.source.literalModel
    "任何组织和个人不得阻碍红十字会工作人员依法履行救援、救助、救护职责。"
    "仅核对第 13 条第 1 款的不得阻碍履职禁令。"
    [.art13NoObstructionOfDuties]

@[legal_model] def art13Mapping : LegalModel.EnumerationMapping art13Clause :=
  art13Clause.mapSingleExplicit "任何组织和个人不得阻碍红十字会工作人员依法履行救援、救助、救护职责" [.art13NoObstructionOfDuties]

@[norm_projection] def art13Projection : LegalModel.EnumerationProjection art13Clause :=
  art13Mapping.statement .prohibition "任何组织和个人"
    (decode := art13Mapping.decodeExact
      "不得阻碍红十字会工作人员依法履行救援、救助、救护职责"
      "任何组织和个人不得阻碍红十字会工作人员依法履行救援、救助、救护职责")
    (prerequisites := ["红十字会工作人员依法履行救援、救助、救护职责"])

@[legal_source] def art14p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_06_009", "2017-02-24", .ordinary 14, "1"⟩
  quotation := "中国红十字会使用白底红十字标志。"

@[legal_model] def art14p1Clause : LegalModel (List RedCrossRescueNormClause) :=
  art14p1Source.literalModel
    "中国红十字会使用白底红十字标志。"
    "仅核对第 14 条第 1 款的标志式样规定。"
    [.art14p1EmblemSpecification]

@[legal_model] def art14p1Mapping : LegalModel.EnumerationMapping art14p1Clause :=
  art14p1Clause.mapSingleExplicit "中国红十字会使用白底红十字标志" [.art14p1EmblemSpecification]

@[norm_projection] def art14p1Projection : LegalModel.EnumerationProjection art14p1Clause :=
  art14p1Mapping.statement .other "中国红十字会"
    (decode := art14p1Mapping.decodeExact "使用白底红十字标志" "中国红十字会使用白底红十字标志")

@[legal_source] def art14p2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_06_009", "2017-02-24", .ordinary 14, "2"⟩
  quotation := "红十字标志具有保护作用和标明作用。"

@[legal_model] def art14p2Clause : LegalModel (List RedCrossRescueNormClause) :=
  art14p2Source.literalModel
    "红十字标志具有保护作用和标明作用。"
    "仅核对第 14 条第 2 款的标志双作用界定。"
    [.art14p2EmblemFunctions]

@[legal_model] def art14p2Mapping : LegalModel.EnumerationMapping art14p2Clause :=
  art14p2Clause.mapSingleExplicit "红十字标志具有保护作用和标明作用" [.art14p2EmblemFunctions]

@[norm_projection] def art14p2Projection : LegalModel.EnumerationProjection art14p2Clause :=
  art14p2Mapping.statement .composition "红十字标志"
    (decode := art14p2Mapping.decodeExact "具有保护作用和标明作用" "红十字标志具有保护作用和标明作用")

@[legal_model] def art14p3DefClause : LegalModel (List RedCrossRescueNormClause) :=
  protectiveObject.reading.source.literalModel
    "红十字标志的保护使用，是标示在战争、武装冲突中必须受到尊重和保护的人员和设备、设施。"
    "仅核对第 14 条第 3 款前句的保护使用定义。"
    [.art14p3ProtectiveUseDefinition]

@[legal_model] def art14p3DefMapping : LegalModel.EnumerationMapping art14p3DefClause :=
  art14p3DefClause.mapSingleExplicit "红十字标志的保护使用，是标示在战争、武装冲突中必须受到尊重和保护的人员和设备、设施" [.art14p3ProtectiveUseDefinition]

@[norm_projection] def art14p3DefProjection : LegalModel.EnumerationProjection art14p3DefClause :=
  art14p3DefMapping.statement .composition "红十字标志的保护使用"
    (decode := art14p3DefMapping.decodeExact
      "是标示在战争、武装冲突中必须受到尊重和保护的人员和设备、设施"
      "红十字标志的保护使用，是标示在战争、武装冲突中必须受到尊重和保护的人员和设备、设施")

@[legal_model] def art14p3RulesClause : LegalModel (List RedCrossRescueNormClause) :=
  (boards.reading.source.atPosition (.ordinary 14) "3"
    "其使用办法，依照日内瓦公约及其附加议定书的有关规定执行。").literalModel
    "红十字标志保护使用的办法依照日内瓦公约及其附加议定书的有关规定执行。"
    "仅核对第 14 条第 3 款后句的保护使用办法依据。"
    [.art14p3ProtectiveUseRules]

@[legal_model] def art14p3RulesMapping : LegalModel.EnumerationMapping art14p3RulesClause :=
  art14p3RulesClause.mapSingleExplicit "其使用办法，依照日内瓦公约及其附加议定书的有关规定执行" [.art14p3ProtectiveUseRules]

@[norm_projection] def art14p3RulesProjection : LegalModel.EnumerationProjection art14p3RulesClause :=
  art14p3RulesMapping.statement .procedure "红十字标志的保护使用"
    (decode := art14p3RulesMapping.decodeExact
      "使用办法依照日内瓦公约及其附加议定书的有关规定执行"
      "其使用办法，依照日内瓦公约及其附加议定书的有关规定执行")

@[legal_model] def art14p4DefClause : LegalModel (List RedCrossRescueNormClause) :=
  indicativeObject.reading.source.literalModel
    "红十字标志的标明使用，是标示与红十字活动有关的人或者物。"
    "仅核对第 14 条第 4 款前句的标明使用定义。"
    [.art14p4IndicativeUseDefinition]

@[legal_model] def art14p4DefMapping : LegalModel.EnumerationMapping art14p4DefClause :=
  art14p4DefClause.mapSingleExplicit "红十字标志的标明使用，是标示与红十字活动有关的人或者物" [.art14p4IndicativeUseDefinition]

@[norm_projection] def art14p4DefProjection : LegalModel.EnumerationProjection art14p4DefClause :=
  art14p4DefMapping.statement .composition "红十字标志的标明使用"
    (decode := art14p4DefMapping.decodeExact
      "是标示与红十字活动有关的人或者物"
      "红十字标志的标明使用，是标示与红十字活动有关的人或者物")

@[legal_model] def art14p4RulesClause : LegalModel (List RedCrossRescueNormClause) :=
  (boards.reading.source.atPosition (.ordinary 14) "4"
    "其使用办法，由国务院和中央军事委员会依据本法规定。").literalModel
    "红十字标志标明使用的办法由国务院和中央军事委员会依据本法规定。"
    "仅核对第 14 条第 4 款后句的标明使用办法制定依据。"
    [.art14p4IndicativeUseRules]

@[legal_model] def art14p4RulesMapping : LegalModel.EnumerationMapping art14p4RulesClause :=
  art14p4RulesClause.mapSingleExplicit "其使用办法，由国务院和中央军事委员会依据本法规定" [.art14p4IndicativeUseRules]

@[norm_projection] def art14p4RulesProjection : LegalModel.EnumerationProjection art14p4RulesClause :=
  art14p4RulesMapping.statement .procedure "国务院和中央军事委员会"
    (decode := art14p4RulesMapping.decodeExact
      "依据本法规定制定红十字标志标明使用的办法"
      "其使用办法，由国务院和中央军事委员会依据本法规定")

@[legal_model] def art15Clause : LegalModel (List RedCrossRescueNormClause) :=
  militaryUse.reading.source.literalModel
    "国家武装力量的医疗卫生机构使用红十字标志应当符合日内瓦公约及其附加议定书的有关规定。"
    "仅核对第 15 条第 1 款的武装力量医疗卫生机构用标义务。"
    [.art15MilitaryMedicalUseCompliance]

@[legal_model] def art15Mapping : LegalModel.EnumerationMapping art15Clause :=
  art15Clause.mapSingleExplicit "国家武装力量的医疗卫生机构使用红十字标志，应当符合日内瓦公约及其附加议定书的有关规定" [.art15MilitaryMedicalUseCompliance]

@[norm_projection] def art15Projection : LegalModel.EnumerationProjection art15Clause :=
  art15Mapping.statement .duty "国家武装力量的医疗卫生机构"
    (decode := art15Mapping.decodeExact
      "使用红十字标志应当符合日内瓦公约及其附加议定书的有关规定"
      "国家武装力量的医疗卫生机构使用红十字标志，应当符合日内瓦公约及其附加议定书的有关规定")
    (prerequisites := ["使用红十字标志"])

@[legal_model] def art16ProtectionClause : LegalModel (List RedCrossRescueNormClause) :=
  (boards.reading.source.atPosition (.ordinary 16) "1" "红十字标志和名称受法律保护。").literalModel
    "红十字标志和名称受法律保护。"
    "仅核对第 16 条第 1 款前句的法律保护条款。"
    [.art16LegalProtectionRight]

@[legal_model] def art16ProtectionMapping : LegalModel.EnumerationMapping art16ProtectionClause :=
  art16ProtectionClause.mapSingleExplicit "红十字标志和名称受法律保护" [.art16LegalProtectionRight]

@[norm_projection] def art16ProtectionProjection : LegalModel.EnumerationProjection art16ProtectionClause :=
  art16ProtectionMapping.statement .right "红十字标志和名称"
    (decode := art16ProtectionMapping.decodeExact "受法律保护" "红十字标志和名称受法律保护")

@[legal_model] def art16ProhibitionClause : LegalModel (List RedCrossRescueNormClause) :=
  prohibited.reading.source.literalModel
    "禁止利用红十字标志和名称牟利，禁止以任何形式冒用、滥用、篡改红十字标志和名称。"
    "仅核对第 16 条第 1 款后句的标志和名称禁令。"
    [.art16NoProfiteeringOrAbuse]

@[legal_model] def art16ProhibitionMapping : LegalModel.EnumerationMapping art16ProhibitionClause :=
  art16ProhibitionClause.mapSingleExplicit "禁止利用红十字标志和名称牟利，禁止以任何形式冒用、滥用、篡改红十字标志和名称" [.art16NoProfiteeringOrAbuse]

@[norm_projection] def art16ProhibitionProjection : LegalModel.EnumerationProjection art16ProhibitionClause :=
  art16ProhibitionMapping.statement .prohibition "任何组织和个人"
    (decode := art16ProhibitionMapping.decodeExact
      "禁止利用红十字标志和名称牟利"
      "禁止利用红十字标志和名称牟利，禁止以任何形式冒用、滥用、篡改红十字标志和名称")

@[legal_model] def art27p1IntroClause : LegalModel (List RedCrossRescueNormClause) :=
  grounds.reading.source.literalModel
    "自然人、法人或者其他组织有法定情形之一的，依法承担民事、治安管理处罚或刑事责任。"
    "仅核对第 27 条第 1 款的法律责任统领句。"
    [.art27p1ThirdPartyLiabilityIntro]

@[legal_model] def art27p1IntroMapping : LegalModel.EnumerationMapping art27p1IntroClause :=
  art27p1IntroClause.mapSingleExplicit
    "自然人、法人或者其他组织有下列情形之一，造成损害的，依法承担民事责任；构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任："
    [.art27p1ThirdPartyLiabilityIntro]

@[norm_projection] def art27p1IntroProjection : LegalModel.EnumerationProjection art27p1IntroClause :=
  art27p1IntroMapping.statement .penalty "自然人、法人或者其他组织"
    (decode := art27p1IntroMapping.decodeExact
      "造成损害的，依法承担民事责任；构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任"
      "自然人、法人或者其他组织有下列情形之一，造成损害的，依法承担民事责任；构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任：")
    (prerequisites := [
      "冒用、滥用、篡改红十字标志和名称的",
      "利用红十字标志和名称牟利的",
      "制造、发布、传播虚假信息，损害红十字会名誉的",
      "盗窃、损毁或者以其他方式侵害红十字会财产的",
      "阻碍红十字会工作人员依法履行救援、救助、救护职责的",
      "法律、法规规定的其他情形"])

@[legal_model] def art27p1Items : LegalModel (List Art27LiabilityItem) :=
  (boards.reading.source.atPosition (.ordinary 27) "1"
    "（一）冒用、滥用、篡改红十字标志和名称的；\n（二）利用红十字标志和名称牟利的；\n（三）制造、发布、传播虚假信息，损害红十字会名誉的；\n（四）盗窃、损毁或者以其他方式侵害红十字会财产的；\n（五）阻碍红十字会工作人员依法履行救援、救助、救护职责的；\n（六）法律、法规规定的其他情形。").literalModel
    "第 27 条第 1 款列举的六项违法情形。"
    "逐项覆盖第 27 条第 1 款六项列举原文。"
    [.emblemAbuse, .emblemProfiteering, .falseInfoReputation, .propertyInfringement,
     .dutyObstruction, .otherStatutoryCircumstances]

@[legal_model] def art27p1ItemsMapping : LegalModel.EnumerationMapping art27p1Items :=
  art27p1Items.mapAtoms
    [("冒用、滥用、篡改红十字标志和名称的", .emblemAbuse),
     ("利用红十字标志和名称牟利的", .emblemProfiteering),
     ("制造、发布、传播虚假信息，损害红十字会名誉的", .falseInfoReputation),
     ("盗窃、损毁或者以其他方式侵害红十字会财产的", .propertyInfringement),
     ("阻碍红十字会工作人员依法履行救援、救助、救护职责的", .dutyObstruction),
     ("法律、法规规定的其他情形", .otherStatutoryCircumstances)]

@[legal_model] def art27p2Clause : LegalModel (List RedCrossRescueNormClause) :=
  referral.reading.source.literalModel
    "红十字会及其工作人员有前款第一项、第二项所列行为的，按照前款规定处罚。"
    "仅核对第 27 条第 2 款的红十字会内部人员准用罚则。"
    [.art27p2InsiderLiabilityReferral]

@[legal_model] def art27p2Mapping : LegalModel.EnumerationMapping art27p2Clause :=
  art27p2Clause.mapSingleExplicit "红十字会及其工作人员有前款第一项、第二项所列行为的，按照前款规定处罚" [.art27p2InsiderLiabilityReferral]

@[norm_projection] def art27p2Projection : LegalModel.EnumerationProjection art27p2Clause :=
  art27p2Mapping.statement .penalty "红十字会及其工作人员"
    (decode := art27p2Mapping.decodeExact
      "按照前款规定处罚"
      "红十字会及其工作人员有前款第一项、第二项所列行为的，按照前款规定处罚")
    (prerequisites := ["有前款第一项、第二项所列行为的"])

end CnLaw.Semantics.Social.RedCrossSociety.Rescue
