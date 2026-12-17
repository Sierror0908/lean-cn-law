import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国海警法》船舶执法与海上临时警戒区
2021-01-22 通过并公布，2021-02-01 施行。
https://js.msa.gov.cn/art/2021/3/18/art_842_745.html

第18条分开检查对象、现场事由和条约约束，第24、41条转引同一现场规则。
第21条单查特定外国船舶。第25条分开划定、公告、协商和解除。第36条核查行政程序。
每次针对同一事件。FactStatus 表示成立、否定或未核定。仅判断所列要件，
否定不推导免责。主体或证据一致性未获确认时，个案结论留待核实。
-/

namespace CnLaw.Semantics.Administrative.CoastGuard.MaritimePowers
open CnLaw CnLaw.Organization

@[legal_auxiliary "共用的三值证据检查，仅在输入适用且一致时返回计算值"]
private def checked (valid result : FactStatus) : FactStatus :=
  if valid = .established then result else .undetermined

@[legal_auxiliary "三值析取的确证条件"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "提取三值证据检查通过的两个必要条件"]
private theorem verified (x y : FactStatus) :
    checked x y = .established ↔ x = .established ∧ y = .established := by
  cases x <;> cases y <;> decide

/-! ## 登临检查及两项转引 -/

/-- valid 指海警机构主体及本次材料一致性已核实。三种船舶状态可同时出现。 -/
@[legal_model] structure Boarding where
  valid : FactStatus
  securityTask : FactStatus
  inWaters : FactStatus
  sailing : FactStatus
  moored : FactStatus
  working : FactStatus

@[legal_model] def boarding : LegalModel (Boarding → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_073", "2021-02-01"⟩ 18 "1"
         "海警机构执行海上安全保卫任务，可以对在我国管辖海域航行、停泊、作业的船舶依法登临、检查。"
     methods := [.literal]
     conclusion := "任务、海域和至少一种船舶状态须同时成立。"
     scopeNote := "只查安全保卫任务下的登临检查依据，涉外条约另查。" },
   fun s => checked s.valid (s.securityTask.and (s.inWaters.and
     ((s.sailing.or s.moored).or s.working)))⟩

theorem boarding_iff (s : Boarding) :
    boarding.expected s = .established ↔
      s.valid = .established ∧ s.securityTask = .established ∧ s.inWaters = .established ∧
      ((s.sailing = .established ∨ s.moored = .established) ∨ s.working = .established) := by
  simp only [boarding, verified, FactStatus.and_eq_established_iff, either]

/-- 同一次登临检查。核实主体与事实一致性后，分查指令、拒不配合和现场逃跑。 -/
@[legal_model] structure Encounter where
  valid : FactStatus
  clearStopOrder : FactStatus
  refusal : FactStatus
  fledOnScene : FactStatus

/-- 指令义务履行情况、强制检查事由、必要拦截紧追事由分别输出。 -/
@[legal_model] structure Grounds where
  instruction : FactStatus
  compulsoryCheck : FactStatus
  interceptionOrPursuit : FactStatus

@[legal_model] def onScene : LegalModel (FactStatus → Encounter → Grounds) :=
  ⟨{ source := .inEdition ⟨"cn_04_073", "2021-02-01"⟩ 18 "2"
         "海警机构登临、检查船舶，应当通过明确的指令要求被检查船舶停船接受检查。被检查船舶应当按照指令停船接受检查，并提供必要的便利；拒不配合检查的，海警机构可以强制检查；现场逃跑的，海警机构有权采取必要的措施进行拦截、紧追。"
     methods := [.literal]
     conclusion := "明确指令是海警机构的义务。拒不配合与现场逃跑分别触发不同措施的事由。"
     scopeNote := "首参为本款适用性。仅查事由，不由此推定措施必要、程序合法或船方责任。" },
   fun applies e =>
     let assess := checked (applies.and e.valid)
     ⟨assess e.clearStopOrder, assess e.refusal, assess e.fledOnScene⟩⟩

theorem distinct_grounds (instruction : FactStatus) :
    onScene.expected .established ⟨.established, instruction, .established, .negated⟩ =
      ⟨instruction, .established, .negated⟩ ∧
    onScene.expected .established ⟨.established, instruction, .negated, .established⟩ =
      ⟨instruction, .negated, .established⟩ := by
  exact ⟨rfl, rfl⟩

@[legal_model] def treatyReview : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_073", "2021-02-01"⟩ 18 "4"
         "对外国船舶登临、检查、拦截、紧追，遵守我国缔结、参加的国际条约的有关规定。"
     methods := [.literal]
     conclusion := "涉外时单独核查条约遵守情况，船籍待核时保留判断。"
     scopeNote := "限海警机构实施本款所列措施。非外国船舶不对此作条约合规评价。"
     externalFacts := ["主体与材料一致性、外国船舶身份、适用条约及其遵守情况。"] },
   fun valid foreignVessel compliance => checked (valid.and foreignVessel) compliance⟩

theorem foreign_review (v f c : FactStatus) :
    treatyReview.expected v f c = .established ↔
      (v = .established ∧ f = .established) ∧ c = .established := by
  simp only [treatyReview, verified, FactStatus.and_eq_established_iff]

@[legal_model] def administrative : LegalModel (FactStatus → Encounter → Grounds) :=
  ⟨{ source := .inEdition ⟨"cn_04_073", "2021-02-01"⟩ 24 "1"
         "海警机构因开展行政执法需要登临、检查、拦截、紧追相关船舶的，依照本法第十八条规定执行。"
     methods := [.literal, .systematic]
     supporting := [⟨onScene.reading.source, .relatedProvision, "同版第18条第2款现场规则。"⟩]
     conclusion := "因行政执法需要对相关船舶采取所列措施时，沿用现场事由分流。"
     scopeNote := "首参核实该项需要。仅投影第18条第2款海警一侧，未另要求安全保卫任务。" },
   fun need e => onScene.expected need e⟩

@[legal_model] def criminal : LegalModel (FactStatus → Encounter → Grounds) :=
  ⟨{ source := .inEdition ⟨"cn_04_073", "2021-02-01"⟩ 41 "1"
         "海警机构因办理海上刑事案件需要登临、检查、拦截、紧追相关船舶的，依照本法第十八条规定执行。"
     methods := [.literal, .systematic]
     supporting := [⟨onScene.reading.source, .relatedProvision, "同版第18条第2款现场规则。"⟩]
     conclusion := "因办理海上刑事案件需要对相关船舶采取所列措施时，沿用现场事由分流。"
     scopeNote := "首参核实该项需要。仅投影第18条第2款海警一侧，未另要求安全保卫任务。" },
   fun need e => onScene.expected need e⟩

theorem administrative_check (need : FactStatus) (e : Encounter) :
    (administrative.expected need e).compulsoryCheck = .established ↔
      (need = .established ∧ e.valid = .established) ∧ e.refusal = .established := by
  simp only [administrative, onScene, verified, FactStatus.and_eq_established_iff]

theorem criminal_pursuit (need : FactStatus) (e : Encounter) :
    (criminal.expected need e).interceptionOrPursuit = .established ↔
      (need = .established ∧ e.valid = .established) ∧ e.fledOnScene = .established := by
  simp only [criminal, onScene, verified, FactStatus.and_eq_established_iff]

theorem no_verified_actor (need : FactStatus) (e : Encounter) (h : e.valid ≠ .established) :
    administrative.expected need e = ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    criminal.expected need e = ⟨.undetermined, .undetermined, .undetermined⟩ := by
  have hn : need.and e.valid ≠ .established := by
    simp [FactStatus.and_eq_established_iff, h]
  simp [administrative, criminal, onScene, checked, hn]

/-! ## 特定外国船舶 -/

/-- 军用、政府船舶两项均含外国属性。严重危害或威胁须由拒不离开造成。 -/
@[legal_model] structure Departure where
  valid : FactStatus
  foreignMilitary : FactStatus
  foreignGovernment : FactStatus
  nonCommercial : FactStatus
  inWaters : FactStatus
  violatesLawOrRegulation : FactStatus
  refusesToLeave : FactStatus
  causedSeriousHarmOrThreat : FactStatus

@[legal_model] def departure : LegalModel (Departure → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_073", "2021-02-01"⟩ 21 "1"
         "对外国军用船舶和用于非商业目的的外国政府船舶在我国管辖海域违反我国法律、法规的行为，海警机构有权采取必要的警戒和管制措施予以制止，责令其立即离开相关海域；对拒不离开并造成严重危害或者威胁的，海警机构有权采取强制驱离、强制拖离等措施。"
     methods := [.literal]
     conclusion := "非商业目的限定外国政府船舶。后段另须拒不离开并造成法定后果。"
     scopeNote := "分别查警戒管制及责令立即离开的基础事由、强制驱离或拖离等后续事由。未核实对象不作个案判断。"
     externalFacts := ["主体及证据一致性、用途、违法性、拒不离开及因果与后果评价。"] },
   fun d =>
     let vessel := d.foreignMilitary.or (d.foreignGovernment.and d.nonCommercial)
     let review := checked (d.valid.and vessel)
     let basis := d.inWaters.and d.violatesLawOrRegulation
     (review basis, review (basis.and (d.refusesToLeave.and d.causedSeriousHarmOrThreat)))⟩

theorem departure_iff (d : Departure) :
    (departure.expected d).1 = .established ↔
      (d.valid = .established ∧ (d.foreignMilitary = .established ∨
        d.foreignGovernment = .established ∧ d.nonCommercial = .established)) ∧
      d.inWaters = .established ∧ d.violatesLawOrRegulation = .established := by
  simp only [departure, verified, FactStatus.and_eq_established_iff, either]

theorem escalation_iff (d : Departure) :
    (departure.expected d).2 = .established ↔
      (departure.expected d).1 = .established ∧
      d.refusesToLeave = .established ∧ d.causedSeriousHarmOrThreat = .established := by
  simp only [departure, verified, FactStatus.and_eq_established_iff, and_assoc]

theorem government_purpose (use : FactStatus) :
    departure.expected ⟨.established, .negated, .established, use, .established,
      .established, .established, .negated⟩ =
      if use = .established then (.established, .negated) else (.undetermined, .undetermined) := by
  cases use <;> rfl

/-! ## 海上临时警戒区 -/

/-- 安全保卫、打击违法犯罪、突发事件、资源生态保护及另经核定的其他需要。 -/
@[legal_model, legal_non_action] inductive Reason where
  | security | enforcement | emergency | conservation | other
  deriving DecidableEq

@[legal_model] def reasons : LegalModel (List Reason) :=
  ⟨{ source := .inEdition ⟨"cn_04_073", "2021-02-01"⟩ 25 "1.1"
         "（一）执行海上安全保卫任务需要的；"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_073", "2021-02-01"⟩ 25 "1.2" "（二）打击海上违法犯罪活动需要的；", .relatedProvision, "同款并列事由。"⟩,
       ⟨.inEdition ⟨"cn_04_073", "2021-02-01"⟩ 25 "1.3" "（三）处置海上突发事件需要的；", .relatedProvision, "同款并列事由。"⟩,
       ⟨.inEdition ⟨"cn_04_073", "2021-02-01"⟩ 25 "1.4" "（四）保护海洋资源和生态环境需要的；", .relatedProvision, "同款并列事由。"⟩,
       ⟨.inEdition ⟨"cn_04_073", "2021-02-01"⟩ 25 "1.5" "（五）其他需要划定海上临时警戒区的情形。", .relatedProvision, "同款并列事由。"⟩]
     conclusion := "五项按择一关系列举，第五项保留其他需要。"
     scopeNote := "按各项原文归类，不能由前四项未成立推出第五项成立。" },
   [.security, .enforcement, .emergency, .conservation, .other]⟩

@[legal_model] def reasonTerms : LegalModel.EnumerationMapping reasons where
  entries := [("执行海上安全保卫任务需要的", [.security]),
              ("打击海上违法犯罪活动需要的", [.enforcement]),
              ("处置海上突发事件需要的", [.emergency]),
              ("保护海洋资源和生态环境需要的", [.conservation]),
              ("其他需要划定海上临时警戒区的情形", [.other])]

/-- 机构身份及材料一致性、与省级的层级比较、海域和各项需要。未知层级用 none。 -/
@[legal_model] structure Zone where
  valid : FactStatus
  relativeToProvince : Option Ordering
  inWaters : FactStatus
  need : Reason → FactStatus

@[legal_model] def designation : LegalModel (Zone → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_073", "2021-02-01"⟩ 25 "1"
         "有下列情形之一，省级海警局以上海警机构可以在我国管辖海域划定海上临时警戒区，限制或者禁止船舶、人员通行、停留："
     methods := [.literal, .systematic]
     supporting := [⟨reasons.reading.source, .relatedProvision, "同款五项见事由映射。"⟩]
     conclusion := "以上包含省级本级，须在管辖海域且至少一项需要成立。"
     scopeNote := "仅判划定权限条件，不推定实际划定、程序完成或延长。"
     externalFacts := ["海警机构身份与实际层级分别核实，不从机构名称推定层级。"] },
   fun z =>
     let level := match z.relativeToProvince with
       | none => FactStatus.undetermined
       | some .lt => .negated
       | some _ => .established
     let need := (z.need .security).or ((z.need .enforcement).or
       ((z.need .emergency).or ((z.need .conservation).or (z.need .other))))
     checked z.valid (level.and (z.inWaters.and need))⟩

theorem designation_iff (z : Zone) :
    designation.expected z = .established ↔
      z.valid = .established ∧
      (z.relativeToProvince = some .eq ∨ z.relativeToProvince = some .gt) ∧
      z.inWaters = .established ∧ ∃ r, z.need r = .established := by
  have h : (∃ r, z.need r = .established) ↔
      z.need .security = .established ∨ z.need .enforcement = .established ∨
      z.need .emergency = .established ∨ z.need .conservation = .established ∨
      z.need .other = .established := by
    constructor
    · rintro ⟨r, hr⟩
      cases r <;> simp [hr]
    · rintro (hs|hl|he|hc|ho)
      · exact ⟨.security, hs⟩
      · exact ⟨.enforcement, hl⟩
      · exact ⟨.emergency, he⟩
      · exact ⟨.conservation, hc⟩
      · exact ⟨.other, ho⟩
  cases hl : z.relativeToProvince with
  | none => simp [designation, verified, FactStatus.and_eq_established_iff, hl]
  | some o => cases o <;> simp [designation, verified, FactStatus.and_eq_established_iff, hl, either, h]

theorem unknown_level (z : Zone) (h : z.relativeToProvince = none) :
    designation.expected z = .undetermined ↔
      z.valid ≠ .established ∨
      (z.inWaters ≠ .negated ∧ ∃ r, z.need r ≠ .negated) := by
  have hn : (∃ r, z.need r ≠ .negated) ↔
      ¬ (z.need .security = .negated ∧ z.need .enforcement = .negated ∧
        z.need .emergency = .negated ∧ z.need .conservation = .negated ∧ z.need .other = .negated) := by
    rw [← Classical.not_not (a := ∃ r, z.need r ≠ .negated), not_exists]
    apply not_congr
    simp only [ne_eq, Classical.not_not]
    constructor
    · exact fun a => ⟨a _, a _, a _, a _, a _⟩
    · intro a r
      cases r <;> simp [a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2]
  have hu (x y : FactStatus) : FactStatus.undetermined.and (x.and y) = .undetermined ↔
      x ≠ .negated ∧ y ≠ .negated := by cases x <;> cases y <;> decide
  cases hv : z.valid <;>
    simp [designation, checked, hv, h, hu, FactStatus.or_eq_negated_iff, hn]

/-- 明确的三项内容及其公告分别查证，不将“等”解释为封闭清单。 -/
@[legal_model, legal_non_action] inductive Particular where
  | area | duration | measures
  deriving DecidableEq

@[legal_model] def particulars : LegalModel (List Particular) :=
  ⟨{ source := .inEdition ⟨"cn_04_073", "2021-02-01"⟩ 25 "2"
         "区域范围、警戒期限、管理措施"
     methods := [.literal]
     conclusion := "三项是明示内容。"
     scopeNote := "不穷尽其他事项。" },
   [.area, .duration, .measures]⟩

@[legal_model] def particularTerms : LegalModel.EnumerationMapping particulars where
  entries := [("区域范围", [.area]), ("警戒期限", [.duration]), ("管理措施", [.measures])]

@[legal_model] def notice : LegalModel (FactStatus → (Particular → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_073", "2021-02-01"⟩ 25 "2"
         "划定海上临时警戒区，应当明确海上临时警戒区的区域范围、警戒期限、管理措施等事项并予以公告。"
     methods := [.literal]
     conclusion := "明确三项且予公告才满足所查要求。"
     scopeNote := "限已划定的同一区域，首参为主体、适用性和材料一致性。" },
   fun valid stated published => checked valid
     ((stated .area).and ((stated .duration).and ((stated .measures).and published)))⟩

theorem notice_iff (v : FactStatus) (s : Particular → FactStatus) (p : FactStatus) :
    notice.expected v s p = .established ↔ v = .established ∧ s .area = .established ∧
      s .duration = .established ∧ s .measures = .established ∧ p = .established := by
  simp only [notice, verified, FactStatus.and_eq_established_iff]

/-- 分别核查两项附加程序的触发条件和实际履行，不把征求意见当作取得同意。 -/
@[legal_model] structure Consultation where
  valid : FactStatus
  trafficRisk : FactStatus
  soughtBeforeDesignation : FactStatus
  appliedForNotices : FactStatus
  militaryUse : FactStatus
  militaryFacilityRisk : FactStatus
  militaryConsent : FactStatus

@[legal_model] def omissions : LegalModel (Consultation → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_073", "2021-02-01"⟩ 25 "2"
         "其中，可能影响海上交通安全的，应当在划定前征求海事管理机构的意见，并按照相关规定向海事管理机构申请发布航行通告、航行警告；涉及军事用海或者可能影响海上军事设施安全和使用的，应当依法征得军队有关部门的同意。"
     methods := [.literal]
     conclusion := "交通风险触发事前征求意见及按规定申请发布。军事用海或设施风险另触发同意要求。"
     scopeNote := "分别输出海事和军事程序欠缺，否定只表示该项欠缺不成立。"
     externalFacts := ["主体与材料一致性、风险、事前征询、按规定申请发布航行通告与航行警告、依法取得同意。"] },
   fun c =>
     (checked c.valid (c.trafficRisk.and
       (c.soughtBeforeDesignation.and c.appliedForNotices).not),
      checked c.valid ((c.militaryUse.or c.militaryFacilityRisk).and c.militaryConsent.not))⟩

theorem omissions_iff (c : Consultation) :
    ((omissions.expected c).1 = .established ↔
      c.valid = .established ∧ c.trafficRisk = .established ∧
      (c.soughtBeforeDesignation = .negated ∨ c.appliedForNotices = .negated)) ∧
    ((omissions.expected c).2 = .established ↔
      c.valid = .established ∧ (c.militaryUse = .established ∨
      c.militaryFacilityRisk = .established) ∧ c.militaryConsent = .negated) := by
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  have ha (x y : FactStatus) : x.and y = .negated ↔ x = .negated ∨ y = .negated := by
    cases x <;> cases y <;> decide
  simp only [omissions, verified, FactStatus.and_eq_established_iff, either, hn, ha,
    iff_self, and_self]

theorem cumulative_duties (before applied consent : FactStatus) :
    omissions.expected ⟨.established, .established, before, applied,
      .negated, .established, consent⟩ = (.negated, .negated) ↔
      before = .established ∧ applied = .established ∧ consent = .established := by
  cases before <;> cases applied <;> cases consent <;> decide

@[legal_model] def releaseOmission : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_073", "2021-02-01"⟩ 25 "3"
         "对于不需要继续限制或者禁止船舶、人员通行、停留的，海警机构应当及时解除警戒，并予公告。"
     methods := [.literal]
     conclusion := "继续限制或禁止的需要消失时，及时解除和公告缺一即有欠缺。"
     scopeNote := "限既有警戒区。首参核实主体与材料一致性，次参为继续需要。未评判延期权限。" },
   fun valid continuing timely published =>
     checked valid (continuing.not.and (timely.and published).not)⟩

theorem release_iff (v c t p : FactStatus) :
    releaseOmission.expected v c t p = .established ↔
      v = .established ∧ c = .negated ∧ (t = .negated ∨ p = .negated) := by
  cases v <;> cases c <;> cases t <;> cases p <;> decide

/-! ## 行政执法调查或检查 -/

@[legal_model] def staffing : LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_073", "2021-02-01"⟩ 36 "2"
         "海警机构在进行行政执法调查或者检查时，执法人员不得少于两人，并应当主动出示执法证件表明身份。"
     methods := [.literal]
     conclusion := "行政执法调查和检查任一成立，都须至少两人并主动出示执法证件。"
     scopeNote := "首参查海警主体和证据一致性。只查本句要求，不判断当事人是否请求出示。"
     externalFacts := ["行政调查、行政检查、实际执法人数及主动出示证件分别核定。"] },
   fun valid investigation inspection count credentials =>
     let enough := match count with
       | none => FactStatus.undetermined
       | some n => .ofBool (decide (2 ≤ n))
     checked (valid.and (investigation.or inspection)) (enough.and credentials)⟩

theorem staffing_iff (v i j : FactStatus) (n : Nat) (c : FactStatus) :
    staffing.expected v i j (some n) c = .established ↔
      (v = .established ∧ (i = .established ∨ j = .established)) ∧
      2 ≤ n ∧ c = .established := by
  by_cases h : 2 ≤ n <;>
    simp [staffing, verified, FactStatus.and_eq_established_iff, either, h, FactStatus.ofBool]

theorem staffing_boundary (c : FactStatus) :
    let check := fun n => staffing.expected .established .negated .established (some n) c
    check 0 = .negated ∧ check 1 = .negated ∧ check 2 = c ∧ check 3 = c := by
  cases c <;> decide

theorem unknown_count (v i j c : FactStatus) :
    staffing.expected v i j none c = .negated ↔
      v = .established ∧ (i = .established ∨ j = .established) ∧ c = .negated := by
  cases v <;> cases i <;> cases j <;> cases c <;> decide

theorem unknown_count_pending (v i j c : FactStatus) :
    staffing.expected v i j none c ≠ .established := by
  cases v <;> cases i <;> cases j <;> cases c <;> decide

-- 检查相邻条文误引，特别是两条转引和同款五项的定位。只作法源回归，不计入覆盖。
example :
    let positions := [boarding.reading.source, onScene.reading.source, treatyReview.reading.source,
      departure.reading.source, administrative.reading.source, designation.reading.source,
      reasons.reading.source] ++ reasons.reading.supporting.map (·.source) ++
      [particulars.reading.source, notice.reading.source, omissions.reading.source,
       releaseOmission.reading.source, staffing.reading.source, criminal.reading.source]
    positions.map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(18,"1"), (18,"2"), (18,"4"), (21,"1"), (24,"1"), (25,"1"),
       (25,"1.1"), (25,"1.2"), (25,"1.3"), (25,"1.4"), (25,"1.5"),
       (25,"2"), (25,"2"), (25,"2"), (25,"3"), (36,"2"), (41,"1")] := by rfl

end CnLaw.Semantics.Administrative.CoastGuard.MaritimePowers
