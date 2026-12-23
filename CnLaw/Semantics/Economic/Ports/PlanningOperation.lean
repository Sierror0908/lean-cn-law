import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国港口法》总体规划、岸线、经营许可与港内安全
2018-12-29 第三次修正并施行。https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=66097
第11、13条先分审批权限，再核第23、24条许可条件及决定，最后核第35、37条作业限制。
逐案核对同一规划、项目、申请或作业。三值表示已证实、已否定、未核定。
只比较已依法计入的期间，不从日期推算。两部交通运输部规章各按所引版别另核适用。
-/
namespace CnLaw.Semantics.Ports.PlanningOperation
open CnLaw CnLaw.Organization

/-- 每项均为已经完成的程序事实。征求意见指在批准前完成，备案指向省级政府备案。 -/
@[legal_model] structure Plan where
  departmentsConsulted : FactStatus
  militaryConsulted : FactStatus
  jointTransportProvince : FactStatus
  transportConsulted : FactStatus
  provinceApproved : FactStatus
  cityOrCountyApproved : FactStatus
  filedWithProvince : FactStatus

@[legal_model] def major : LegalModel (Plan → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 11 "1"
        "地理位置重要、吞吐量较大、对经济发展影响较广的主要港口的总体规划，由国务院交通主管部门征求国务院有关部门和有关军事机关的意见后，会同有关省、自治区、直辖市人民政府批准，并公布实施。"
     methods := [.literal]
     conclusion := "国务院交通主管部门先征求国务院有关部门和有关军事机关意见，再会同有关省级政府批准。"
     scopeNote := "只核主要港口总体规划的批准步骤，不判名录或公布。"
     externalFacts := ["两类征求意见的先后条件及实际会同批准。"] },
   fun p => p.departmentsConsulted.and (p.militaryConsulted.and p.jointTransportProvince)⟩

@[legal_model] def important : LegalModel (Plan → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 11 "2"
        "重要港口的总体规划由省、自治区、直辖市人民政府征求国务院交通主管部门意见后批准，公布实施。"
     methods := [.literal]
     conclusion := "省级政府批准前须征求国务院交通主管部门意见。"
     scopeNote := "限重要港口的总体规划审批，不用确定港口类别时的征求意见代替。"
     externalFacts := ["本次规划征求意见和省级批准。"] },
   fun p => p.transportConsulted.and p.provinceApproved⟩

@[legal_model] def remaining : LegalModel (Plan → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 11 "3"
        "前两款规定以外的港口的总体规划，由港口所在地的市、县人民政府批准后公布实施，并报省、自治区、直辖市人民政府备案。"
     methods := [.literal]
     conclusion := "所在地市、县政府批准和报省级政府备案分别核实。"
     scopeNote := "仅前两款以外港口，不判公布或将备案当作批准的前提。"
     externalFacts := ["所在地批准和备案事实。"] },
   fun p => p.cityOrCountyApproved.and p.filedWithProvince⟩

/-- 前两项为主要、重要港口归类，第三项为市县港口行政管理部门编制。
输出依次为所选审批路径的核查结果、报送审批前本级政府审核同意义务。 -/
@[legal_model] def planning :
    LegalModel (FactStatus → FactStatus → FactStatus → Plan → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 11 "4"
        "市、县人民政府港口行政管理部门编制的属于本条第一款、第二款规定范围的港口的总体规划，在报送审批前应当经本级人民政府审核同意。"
     methods := [.literal, .systematic]
     supporting := [⟨major.reading.source, .relatedProvision, "主要港口会同批准。"⟩,
       ⟨important.reading.source, .relatedProvision, "重要港口省级批准。"⟩,
       ⟨remaining.reading.source, .relatedProvision, "其余港口另查备案。"⟩]
     conclusion := "前两类任一成立且由市县港口行政管理部门编制即须先审。归类重叠时不代选批准机关。"
     scopeNote := "先审义务与实际审批步骤分开，不推断规划效力。"
     externalFacts := ["主要名录、本地区重要港口认定、编制主体及各审批事实。"] },
   fun m i localDraft p =>
     let result := match m, i with
       | .established, .negated => major.expected p
       | .negated, .established => important.expected p
       | .negated, .negated => remaining.expected p
       | _, _ => .undetermined
     (result, (m.or i).and localDraft)⟩

theorem approval_routes (p : Plan) (d : FactStatus) :
    ((planning.expected .established .negated d p).1 = .established ↔
      p.departmentsConsulted = .established ∧ p.militaryConsulted = .established ∧
      p.jointTransportProvince = .established) ∧
    ((planning.expected .negated .established d p).1 = .established ↔
      p.transportConsulted = .established ∧ p.provinceApproved = .established) ∧
    ((planning.expected .negated .negated d p).1 = .established ↔
      p.cityOrCountyApproved = .established ∧ p.filedWithProvince = .established) := by
  simp [planning, major, important, remaining, FactStatus.and_eq_established_iff]

theorem prior_review (m i d : FactStatus) (p : Plan) :
    (planning.expected m i d p).2 = .established ↔
      (m = .established ∨ i = .established) ∧ d = .established := by
  cases m <;> cases i <;> cases d <;> simp [planning, FactStatus.or, FactStatus.and]

theorem overlapping_designations (p : Plan) :
    planning.expected .established .established .established p =
      (.undetermined, .established) := rfl

/-- 总体规划区内建港口设施并使用岸线。前两项分别指国务院、国务院经济综合宏观
调控部门批准建设。输出为另办深水会同审批、非深水港口行政管理部门审批的需要。 -/
@[legal_model] def shoreline :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 13 "1"
        "在港口总体规划区内建设港口设施，使用港口深水岸线的，由国务院交通主管部门会同国务院经济综合宏观调控部门批准；建设港口设施，使用非深水岸线的，由港口行政管理部门批准。但是，由国务院或者国务院经济综合宏观调控部门批准建设的项目使用港口岸线，不再另行办理使用港口岸线的审批手续。"
     methods := [.literal]
     conclusion := "任一指定机关批准建设即免另办。否则深水由国务院交通主管部门会同国务院经济综合宏观调控部门批准，非深水由港口行政管理部门批准。"
     scopeNote := "只核另办义务，不推定审批已完成或其他建设手续豁免。"
     externalFacts := ["两个机关各自的建设批复和按适用标准核定的深水属性。"] },
   fun council macroDept deep =>
     let separate := (council.or macroDept).not
     (separate.and deep, separate.and deep.not)⟩

theorem separate_routes (c m d : FactStatus) :
    ((shoreline.expected c m d).1 = .established ↔
      c = .negated ∧ m = .negated ∧ d = .established) ∧
    ((shoreline.expected c m d).2 = .established ↔
      c = .negated ∧ m = .negated ∧ d = .negated) := by
  cases c <;> cases m <;> cases d <;> decide

theorem exemption_iff (c m d : FactStatus) :
    shoreline.expected c m d = (.negated, .negated) ↔
      c = .established ∨ m = .established := by
  cases c <;> cases m <;> cases d <;> decide

/-- 有另办义务却缺少对应批准。深水项只认两部门会同批准，不以单方批复替代。 -/
@[legal_model] def missingApproval : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := shoreline.reading.source
     methods := [.literal]
     conclusion := "分别将两条审批路径与对应批复配对，免另办时两项均不欠缺。"
     scopeNote := "只核独立岸线审批是否欠缺，不评价项目是否合法。"
     externalFacts := ["前述建设批复和深水属性、两部门会同批准、港口行政管理部门批准。"] },
   fun c m d joint port =>
     let due := shoreline.expected c m d
     (due.1.and joint.not).or (due.2.and port.not)⟩

theorem approval_not_interchangeable (joint port : FactStatus) :
    missingApproval.expected .negated .negated .established joint port = joint.not ∧
    missingApproval.expected .negated .negated .negated joint port = port.not := by
  cases joint <;> cases port <;> decide

/-- 第23条的场所、四项业务适配条件和其他法定条件。 -/
@[legal_model, legal_non_action] inductive Requirement where
  | site | facilities | equipment | technicians | managers | other
  deriving DecidableEq

@[legal_model] def requirements : LegalModel (List Requirement) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 23 "1"
        "取得港口经营许可，应当有固定的经营场所，有与经营业务相适应的设施、设备、专业技术人员和管理人员，并应当具备法律、法规规定的其他条件。"
     methods := [.literal]
     conclusion := "场所须固定，设施、设备、两类人员各须与经营业务相适应。保留其他法定条件。"
     scopeNote := "其他条件按申请业务逐案汇总核定。" },
   [.site, .facilities, .equipment, .technicians, .managers, .other]⟩

@[legal_model] def requirementTerms : LegalModel.EnumerationMapping requirements where
  entries := [("固定的经营场所", [.site]), ("设施", [.facilities]), ("设备", [.equipment]),
    ("专业技术人员", [.technicians]), ("管理人员", [.managers]),
    ("法律、法规规定的其他条件", [.other])]

@[legal_model] def qualified : LegalModel ((Requirement → FactStatus) → FactStatus) :=
  ⟨{ source := requirements.reading.source
     methods := [.literal]
     conclusion := "并列各条件须共同满足。"
     scopeNote := "仅核必要条件，不推出已获许可。"
     externalFacts := ["每项的核定情况，未查清其余法定条件时保留未定。"] },
   fun f => FactStatus.all (requirements.expected.map f)⟩

theorem qualification_iff (f : Requirement → FactStatus) :
    qualified.expected f = .established ↔ ∀ r, f r = .established := by
  simp only [qualified, FactStatus.all_eq_established_iff]
  constructor
  · intro h r
    apply h
    exact List.mem_map.mpr ⟨r, by cases r <;> decide, rfl⟩
  · intro h x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact h r

example : qualified.expected (fun r => if r = .other then .undetermined else .established) =
    .undetermined := by decide

/-- 同一决定依法计入的日数。缺失表示起算、日历或除外期间尚未核实。 -/
@[legal_auxiliary "按已核计数比较闭上界，缺证不作零处理"] def withinLimit
    (limit : Nat) (elapsed : Option Nat) : FactStatus :=
  match elapsed with
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (n ≤ limit))

-- https://xxgk.mot.gov.cn/2020/gz/202112/t20211222_3632500.html
@[legal_model] def acceptanceTime : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "mot-port-operation-2020" "港口经营管理规定", "2021-02-01", 10, "1"⟩,
        "港口行政管理部门应当自受理申请之日起20个工作日内作出许可或者不许可的决定。"⟩
     methods := [.literal]
     conclusion := "受理起算，工作日上限含本数。"
     scopeNote := "限该规章适用的港口经营许可决定。"
     externalFacts := ["受理至决定依法计入的工作日数。"] }, withinLimit 20⟩

/-- 同一港口行政管理部门决定，分别核收件起计的日数、受理起计的工作日数。 -/
@[legal_model] def decisionTimes :
    LegalModel (Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 24 "1"
        "港口行政管理部门应当自收到本法第二十二条第一款规定的书面申请之日起三十日内依法作出许可或者不予许可的决定。"
     methods := [.literal, .systematic]
     supporting := [⟨acceptanceTime.reading.source, .companionNorm, "规章另以受理为起点。"⟩]
     conclusion := "收到指定书面申请起三十日内包含第三十日。并列核算规章期间，不合并起点。"
     scopeNote := "两项各自评价已经作出的决定，不确定个案适用优先关系或推定默许。"
     externalFacts := ["两种起点下各自依法计入的期间，不预设两计数单位可直接换算。"] },
   fun receipt accepted => (withinLimit 30 receipt, acceptanceTime.expected accepted)⟩

theorem deadlines (r a : Nat) :
    ((decisionTimes.expected (some r) (some a)).1 = .established ↔ r ≤ 30) ∧
    ((decisionTimes.expected (some r) (some a)).2 = .established ↔ a ≤ 20) := by
  by_cases hr : r ≤ 30 <;> by_cases ha : a ≤ 20 <;>
    simp [decisionTimes, acceptanceTime, withinLimit, FactStatus.ofBool, hr, ha]

theorem missing_times (t : Option Nat) :
    (decisionTimes.expected none t).1 = .undetermined ∧
    (decisionTimes.expected t none).2 = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 合成对照，日数取自外部，不声称具体案件已发生冲突。 -/
theorem different_results (r a : Nat) (hr : r ≤ 30) (ha : 20 < a) :
    decisionTimes.expected (some r) (some a) = (.established, .negated) := by
  simp [decisionTimes, acceptanceTime, withinLimit, hr, Nat.not_le.mpr ha, FactStatus.ofBool]

example : decisionTimes.expected (some 29) (some 19) = (.established, .established) ∧
    decisionTimes.expected (some 30) (some 21) = (.established, .negated) ∧
    decisionTimes.expected (some 31) (some 20) = (.negated, .established) := by decide

/-- 是否许可、颁证、书面通知申请人、告知理由。互斥决定的证据不一致时首项未定。 -/
@[legal_model] def followUp :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 24 "1"
        "予以许可的，颁发港口经营许可证；不予许可的，应当书面通知申请人并告知理由。"
     methods := [.literal]
     conclusion := "许可核颁证，不予许可核书面通知与告知理由两项。"
     scopeNote := "仅核本条后续手续。拒绝与同次发证抵触时待核，不评判决定实体正确性。"
     externalFacts := ["同一决定结论、是否颁证、通知形式和理由告知。"] },
   fun grant issued written reasons =>
     match grant, issued with
     | .established, _ => issued
     | .negated, .established => .undetermined
     | .negated, _ => written.and reasons
     | .undetermined, _ => .undetermined⟩

theorem refusal_steps (w r : FactStatus) :
    (followUp.expected .negated .negated w r = .established ↔
      w = .established ∧ r = .established) ∧
    followUp.expected .negated .established w r = .undetermined := by
  exact ⟨FactStatus.and_eq_established_iff w r, rfl⟩

example : followUp.expected .established .negated .established .established = .negated := by decide

/-- 港内危险货物装卸或过驳报告的五项内容。 -/
@[legal_model, legal_non_action] inductive Detail where
  | name | properties | packaging | time | place
  deriving DecidableEq

@[legal_model] def details : LegalModel (List Detail) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 35 "1"
        "在港口内进行危险货物的装卸、过驳作业，应当按照国务院交通主管部门的规定将危险货物的名称、特性、包装和作业的时间、地点报告港口行政管理部门。"
     methods := [.literal]
     conclusion := "装卸、过驳任一种作业都须报告货物三项信息及作业时间、地点。"
     scopeNote := "只列本法明示内容，不穷尽规章要求。" },
   [.name, .properties, .packaging, .time, .place]⟩

@[legal_model] def detailTerms : LegalModel.EnumerationMapping details where
  entries := [("名称", [.name]), ("特性", [.properties]), ("包装", [.packaging]),
    ("时间", [.time]), ("地点", [.place])]

@[legal_model] def report :
    LegalModel (FactStatus → FactStatus → (Detail → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := details.reading.source
     methods := [.literal]
     conclusion := "分别判断作业是否触发报告及五项是否均已报港口行政管理部门。"
     scopeNote := "作业种类只计港内危险货物作业，内容核查不代表已获批准。"
     externalFacts := ["是否装卸、是否过驳、各项是否已向指定机关报告。"] },
   fun handling transfer sent =>
     (handling.or transfer, FactStatus.all (details.expected.map sent))⟩

theorem reporting (h t : FactStatus) (f : Detail → FactStatus) :
    ((report.expected h t f).1 = .established ↔ h = .established ∨ t = .established) ∧
    ((report.expected h t f).2 = .established ↔ ∀ x, f x = .established) := by
  constructor
  · cases h <;> cases t <;> simp [report, FactStatus.or]
  simp only [report, FactStatus.all_eq_established_iff]
  constructor
  · intro hf x
    exact hf _ (List.mem_map.mpr ⟨x, by cases x <;> decide, rfl⟩)
  · intro hf x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact hf r

-- https://xxgk.mot.gov.cn/2020/gz/202308/t20230818_3892685.html
@[legal_model] def cargoTime : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "mot-port-dangerous-goods-2023" "港口危险货物安全管理规定",
        "2023-08-03", 46, "1"⟩,
        "所在地港口行政管理部门应当在接到报告后24小时内作出是否同意作业的决定，通知报告人，并及时将有关信息通报海事管理机构。"⟩
     methods := [.literal]
     conclusion := "接报至决定的24小时含端点，按秒精确比较。"
     scopeNote := "限普通逐次报告，未核作业前报告提前量、重新报告或定期申报。"
     assumptions := ["每小时3600秒，只接收准确整秒数，无法精确表示时留待核定。"]
     externalFacts := ["所在地主管部门接报至决定的秒数。"] }, withinLimit (24 * 3600)⟩

/-- 对已经接报并作出决定的所在地港口行政管理部门，分开核时限和两项通知。 -/
@[legal_model] def response :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 35 "1"
        "港口行政管理部门接到报告后，应当在国务院交通主管部门规定的时间内作出是否同意的决定，通知报告人，并通报海事管理机构。"
     methods := [.literal, .systematic]
     supporting := [⟨cargoTime.reading.source, .companionNorm, "第46条第1款提供决定期限。"⟩]
     conclusion := "是否同意均核决定时间，另核通知报告人和通报海事管理机构。"
     scopeNote := "不将决定时限直接加在两项通知上，不判断是否应同意。"
     externalFacts := ["接报到决定的计时以及两项送达事实。"] },
   fun seconds reporter maritime => (cargoTime.expected seconds, reporter.and maritime)⟩

theorem response_limit (s : Nat) (r m : FactStatus) :
    ((response.expected (some s) r m).1 = .established ↔ s ≤ 86400) ∧
    ((response.expected (some s) r m).2 = .established ↔ r = .established ∧ m = .established) := by
  by_cases h : s ≤ 86400 <;>
    simp [response, cargoTime, withinLimit, FactStatus.ofBool, h, FactStatus.and_eq_established_iff]

theorem unknown_duration (r m : FactStatus) :
    response.expected none r m = (.undetermined, r.and m) := rfl

example : response.expected (some 86399) .established .negated = (.established, .negated) ∧
    response.expected (some 86400) .established .established = (.established, .established) ∧
    response.expected (some 86401) .established .established = (.negated, .established) := by decide

/-- 第37条第2款。事实依次为港内可能危及港口安全的活动、确需、安全措施、港口批准。
输出为例外条件齐备、受本款限制且例外不成立。 -/
@[legal_model] def restricted :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 37 "2"
        "不得在港口进行可能危及港口安全的采掘、爆破等活动；因工程建设等确需进行的，必须采取相应的安全保护措施，并报经港口行政管理部门批准。"
     methods := [.literal]
     conclusion := "采掘、爆破等活动可能危及港口安全时，确需、相应保护措施和港口行政管理部门批准缺一不可。"
     scopeNote := "保留两处等字的开放范围。仅核本款限制，不外推到水域养殖等禁令。"
     externalFacts := ["活动地点及危险性、工程建设等确需事实、相应措施和指定机关批准。"] },
   fun risk necessary safeguards approved =>
     let exception := necessary.and (safeguards.and approved)
     (exception, risk.and exception.not)⟩

theorem exception_iff (risk n s a : FactStatus) :
    (restricted.expected risk n s a).1 = .established ↔
      n = .established ∧ s = .established ∧ a = .established := by
  simp [restricted, FactStatus.and_eq_established_iff]

theorem prohibition_iff (risk n s a : FactStatus) :
    (restricted.expected risk n s a).2 = .established ↔
      risk = .established ∧ (n = .negated ∨ s = .negated ∨ a = .negated) := by
  cases risk <;> cases n <;> cases s <;> cases a <;> decide

example : restricted.expected .established .established .undetermined .established =
    (.undetermined, .undetermined) := by decide

-- 同条分款及规章转引容易误绑。对照法源逐项固定条款位置，独立于计算结果。
example :
    [major.reading.source, important.reading.source, remaining.reading.source,
      planning.reading.source, shoreline.reading.source, qualified.reading.source,
      decisionTimes.reading.source, followUp.reading.source, report.reading.source,
      response.reading.source, restricted.reading.source, acceptanceTime.reading.source,
      cargoTime.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(11, "1"), (11, "2"), (11, "3"), (11, "4"), (13, "1"), (23, "1"), (24, "1"),
      (24, "1"), (35, "1"), (35, "1"), (37, "2"), (10, "1"), (46, "1")] := by decide


/-! ## 补齐第13条第2款、第37条第1/3款及第2款末句实体规则与 NormVerify 逐条对照投影 -/

/-- 第13条第2款：港口深水岸线的标准由国务院交通主管部门制定。 -/
@[legal_model] def deepWaterStandardAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 13 "2"
        "港口深水岸线的标准由国务院交通主管部门制定。"
     methods := [.literal]
     conclusion := "制定港口深水岸线标准的法定权限归属于国务院交通主管部门。"
     scopeNote := "仅核定标准制定权限，不设定具体水深阈值。"
     externalFacts := ["制定主体是否为国务院交通主管部门、制定对象是否为港口深水岸线标准。"] },
   fun ministryOfTransport isDeepWaterStd => ministryOfTransport.and isDeepWaterStd⟩

theorem deepWaterStandardAuthority_iff (m s : FactStatus) :
    deepWaterStandardAuthority.expected m s = .established ↔ m = .established ∧ s = .established :=
  FactStatus.and_eq_established_iff m s

/-- 第37条第1款与第3款：港口水域禁止养殖种植及倾倒泥土砂石、超标排放有毒有害物质。 -/
@[legal_model] def portWatersProhibitions :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 37 "1"
        "禁止在港口水域内从事养殖、种植活动。"
     supporting := [⟨LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 37 "3"
        "禁止向港口水域倾倒泥土、砂石以及违反有关环境保护的法律、法规的规定排放超过规定标准的有毒、有害物质。",
        .relatedProvision, "第37条第3款港口水域倾倒与超标排污禁令。"⟩]
     methods := [.literal, .systematic]
     conclusion := "在港口水域内从事养殖或种植触发第1款禁令；倾倒泥土砂石或违法超标排放有毒有害物质触发第3款禁令。"
     scopeNote := "两款禁令分列输出，不合并认定。"
     externalFacts := ["行为是否发生在港口水域内、养殖或种植事实、倾倒泥土砂石事实、违反环保法规超标排放有毒有害物质事实。"] },
   fun inPortWaters farmOrPlant dumping excessToxic =>
     (inPortWaters.and farmOrPlant, inPortWaters.and (dumping.or excessToxic))⟩

theorem portWatersProhibitions_iff (w f d t : FactStatus) :
    ((portWatersProhibitions.expected w f d t).1 = .established ↔ w = .established ∧ f = .established) ∧
    ((portWatersProhibitions.expected w f d t).2 = .established ↔
      w = .established ∧ (d = .established ∨ t = .established)) := by
  cases w <;> cases f <;> cases d <;> cases t <;> decide

/-- 第37条第2款末句：港口行政管理部门及时通报海事管理机构后，海事管理机构不再重复审批。 -/
@[legal_model] def maritimeNotificationNoRepeat : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 37 "2"
        "港口行政管理部门应当将审批情况及时通报海事管理机构，海事管理机构不再依照有关水上交通安全的法律、行政法规的规定进行审批。"
     methods := [.literal]
     conclusion := "港口行政管理部门作出批准后须及时通报海事管理机构，该事项不再由海事管理机构重复审批。"
     scopeNote := "仅核已由港口行政管理部门依法审批后的通报义务与免重复审批效果。"
     externalFacts := ["港口行政管理部门是否已完成第37条第2款审批、是否已及时通报海事管理机构。"] },
   fun portApproved notifiedTimely => portApproved.and notifiedTimely⟩

theorem maritimeNotificationNoRepeat_iff (p n : FactStatus) :
    maritimeNotificationNoRepeat.expected p n = .established ↔ p = .established ∧ n = .established :=
  FactStatus.and_eq_established_iff p n

/-- 港口法第11、13、23、24、35、37条逐句规范条目分类。 -/
@[legal_model, legal_non_action] inductive PortPlanningClause where
  | art11MajorPortPlan
  | art11ImportantPortPlan
  | art11OtherPortPlan
  | art11PriorLocalReview
  | art13ShorelineApproval
  | art13ShorelineExemption
  | art13DeepWaterStandard
  | art23PermitConditions
  | art24PermitDecisionAndFollowUp
  | art35ReportDetails
  | art35AuthorityResponse
  | art37AquacultureBan
  | art37BlastingProhibition
  | art37BlastingSafeguardApproval
  | art37MaritimeNotification
  | art37DumpingDischargeBan
  deriving DecidableEq, Repr

@[legal_model] def art11p1Clause : LegalModel (List PortPlanningClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 11 "1"
      "地理位置重要、吞吐量较大、对经济发展影响较广的主要港口的总体规划，由国务院交通主管部门征求国务院有关部门和有关军事机关的意见后，会同有关省、自治区、直辖市人民政府批准，并公布实施。主要港口名录由国务院交通主管部门征求国务院有关部门意见后确定并公布。")
    "第11条第1款：主要港口总体规划审批及主要港口名录确定公布程序。"
    "对照第11条第1款全文，审批步骤实体判断见 major。"
    [.art11MajorPortPlan]

@[legal_model] def art11p1Mapping : LegalModel.EnumerationMapping art11p1Clause :=
  art11p1Clause.mapSingleExplicit
    "地理位置重要、吞吐量较大、对经济发展影响较广的主要港口的总体规划，由国务院交通主管部门征求国务院有关部门和有关军事机关的意见后，会同有关省、自治区、直辖市人民政府批准，并公布实施。主要港口名录由国务院交通主管部门征求国务院有关部门意见后确定并公布"
    [.art11MajorPortPlan]

@[norm_projection] def art11p1Projection : LegalModel.EnumerationProjection art11p1Clause :=
  art11p1Mapping.statement .procedure "国务院交通主管部门会同有关省、自治区、直辖市人民政府"
    (decode := art11p1Mapping.decodeExact
      "对主要港口的总体规划，征求国务院有关部门和有关军事机关的意见后批准，并公布实施；主要港口名录由国务院交通主管部门征求国务院有关部门意见后确定并公布"
      "地理位置重要、吞吐量较大、对经济发展影响较广的主要港口的总体规划，由国务院交通主管部门征求国务院有关部门和有关军事机关的意见后，会同有关省、自治区、直辖市人民政府批准，并公布实施。主要港口名录由国务院交通主管部门征求国务院有关部门意见后确定并公布")
    (prerequisites := ["地理位置重要、吞吐量较大、对经济发展影响较广的主要港口"])
    (territorialScope := some "主要港口")

@[legal_model] def art11p2Clause : LegalModel (List PortPlanningClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 11 "2"
      "省、自治区、直辖市人民政府征求国务院交通主管部门的意见后确定本地区的重要港口。重要港口的总体规划由省、自治区、直辖市人民政府征求国务院交通主管部门意见后批准，公布实施。")
    "第11条第2款：省级政府征求国务院交通主管部门意见后确定重要港口并批准总体规划。"
    "对照第11条第2款全文，审批步骤实体判断见 important。"
    [.art11ImportantPortPlan]

@[legal_model] def art11p2Mapping : LegalModel.EnumerationMapping art11p2Clause :=
  art11p2Clause.mapSingleExplicit
    "省、自治区、直辖市人民政府征求国务院交通主管部门的意见后确定本地区的重要港口。重要港口的总体规划由省、自治区、直辖市人民政府征求国务院交通主管部门意见后批准，公布实施"
    [.art11ImportantPortPlan]

@[norm_projection] def art11p2Projection : LegalModel.EnumerationProjection art11p2Clause :=
  art11p2Mapping.statement .procedure "省、自治区、直辖市人民政府"
    (decode := art11p2Mapping.decodeExact
      "征求国务院交通主管部门的意见后确定本地区的重要港口；重要港口的总体规划由省、自治区、直辖市人民政府征求国务院交通主管部门意见后批准，公布实施"
      "省、自治区、直辖市人民政府征求国务院交通主管部门的意见后确定本地区的重要港口。重要港口的总体规划由省、自治区、直辖市人民政府征求国务院交通主管部门意见后批准，公布实施")
    (territorialScope := some "本地区的重要港口")

@[legal_model] def art11p3Clause : LegalModel (List PortPlanningClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 11 "3"
      "前两款规定以外的港口的总体规划，由港口所在地的市、县人民政府批准后公布实施，并报省、自治区、直辖市人民政府备案。")
    "第11条第3款：其余港口总体规划由所在地市、县政府批准公布并报省级政府备案。"
    "对照第11条第3款全文，实体判断见 remaining。"
    [.art11OtherPortPlan]

@[legal_model] def art11p3Mapping : LegalModel.EnumerationMapping art11p3Clause :=
  art11p3Clause.mapSingleExplicit
    "前两款规定以外的港口的总体规划，由港口所在地的市、县人民政府批准后公布实施，并报省、自治区、直辖市人民政府备案"
    [.art11OtherPortPlan]

@[norm_projection] def art11p3Projection : LegalModel.EnumerationProjection art11p3Clause :=
  art11p3Mapping.statement .procedure "港口所在地的市、县人民政府"
    (decode := art11p3Mapping.decodeExact
      "批准港口总体规划后公布实施，并报省、自治区、直辖市人民政府备案"
      "前两款规定以外的港口的总体规划，由港口所在地的市、县人民政府批准后公布实施，并报省、自治区、直辖市人民政府备案")
    (prerequisites := ["前两款规定以外的港口的总体规划"])

@[legal_model] def art11p4Clause : LegalModel (List PortPlanningClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 11 "4"
      "市、县人民政府港口行政管理部门编制的属于本条第一款、第二款规定范围的港口的总体规划，在报送审批前应当经本级人民政府审核同意。")
    "第11条第4款：市县港口部门编制主要或重要港口规划报批前须经本级政府审核同意。"
    "对照第11条第4款全文，实体判断见 planning。"
    [.art11PriorLocalReview]

@[legal_model] def art11p4Mapping : LegalModel.EnumerationMapping art11p4Clause :=
  art11p4Clause.mapSingleExplicit
    "市、县人民政府港口行政管理部门编制的属于本条第一款、第二款规定范围的港口的总体规划，在报送审批前应当经本级人民政府审核同意"
    [.art11PriorLocalReview]

@[norm_projection] def art11p4Projection : LegalModel.EnumerationProjection art11p4Clause :=
  art11p4Mapping.statement .procedure "市、县人民政府港口行政管理部门"
    (decode := art11p4Mapping.decodeWrapped "市、县人民政府港口行政管理部门")
    (proceduralTiming := some "报送审批前")

@[legal_model] def art13p1ApprovalClause : LegalModel (List PortPlanningClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 13 "1"
      "在港口总体规划区内建设港口设施，使用港口深水岸线的，由国务院交通主管部门会同国务院经济综合宏观调控部门批准；建设港口设施，使用非深水岸线的，由港口行政管理部门批准。")
    "第13条第1款前句：深水岸线由国务院交通与宏观调控部门会同批准，非深水岸线由港口行政管理部门批准。"
    "对照第13条第1款前句抽取记录，例外句段由下方映射独立覆盖。"
    [.art13ShorelineApproval]

@[legal_model] def art13p1ApprovalMapping : LegalModel.EnumerationMapping art13p1ApprovalClause :=
  art13p1ApprovalClause.mapSingleExplicit
    "在港口总体规划区内建设港口设施，使用港口深水岸线的，由国务院交通主管部门会同国务院经济综合宏观调控部门批准；建设港口设施，使用非深水岸线的，由港口行政管理部门批准"
    [.art13ShorelineApproval]

@[norm_projection] def art13p1ApprovalProjection : LegalModel.EnumerationProjection art13p1ApprovalClause :=
  art13p1ApprovalMapping.statement .procedure "建设单位"
    (decode := art13p1ApprovalMapping.decodeExact
      "使用港口深水岸线建设港口设施需经国务院交通主管部门会同国务院经济综合宏观调控部门批准；使用非深水岸线需经港口行政管理部门批准"
      "在港口总体规划区内建设港口设施，使用港口深水岸线的，由国务院交通主管部门会同国务院经济综合宏观调控部门批准；建设港口设施，使用非深水岸线的，由港口行政管理部门批准")
    (prerequisites := ["在港口总体规划区内建设港口设施并使用港口岸线"])
    (exceptions := ["由国务院或者国务院经济综合宏观调控部门批准建设的项目使用港口岸线，不再另行办理使用港口岸线的审批手续"])

@[legal_model] def art13p1ExemptionClause : LegalModel (List PortPlanningClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 13 "1"
      "但是，由国务院或者国务院经济综合宏观调控部门批准建设的项目使用港口岸线，不再另行办理使用港口岸线的审批手续。")
    "第13条第1款但书：国务院或国务院经济综合宏观调控部门批准建设项目免另办岸线审批。"
    "补足第13条第1款但书全文映射（抽取引句未含本句，已纳入 exc 字段），实体判断见 shoreline。"
    [.art13ShorelineExemption]

@[legal_model] def art13p1ExemptionMapping : LegalModel.EnumerationMapping art13p1ExemptionClause :=
  art13p1ExemptionClause.mapSingleExplicit
    "但是，由国务院或者国务院经济综合宏观调控部门批准建设的项目使用港口岸线，不再另行办理使用港口岸线的审批手续"
    [.art13ShorelineExemption]

@[legal_model] def art13p2Clause : LegalModel (List PortPlanningClause) :=
  deepWaterStandardAuthority.withExpected [.art13DeepWaterStandard]
    (conclusion := "第13条第2款：港口深水岸线的标准由国务院交通主管部门制定。")
    (scopeNote := "对照第13条第2款全文，实体判断见 deepWaterStandardAuthority。")

@[legal_model] def art13p2Mapping : LegalModel.EnumerationMapping art13p2Clause :=
  art13p2Clause.mapSingleExplicit "港口深水岸线的标准由国务院交通主管部门制定" [.art13DeepWaterStandard]

@[norm_projection] def art13p2Projection : LegalModel.EnumerationProjection art13p2Clause :=
  art13p2Mapping.statement .authority "国务院交通主管部门"
    (decode := art13p2Mapping.decodeExact
      "制定港口深水岸线的标准"
      "港口深水岸线的标准由国务院交通主管部门制定")

@[legal_model] def art23Clause : LegalModel (List PortPlanningClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 23 "1"
      "取得港口经营许可，应当有固定的经营场所，有与经营业务相适应的设施、设备、专业技术人员和管理人员，并应当具备法律、法规规定的其他条件。")
    "第23条：取得港口经营许可须具备固定场所、适配设施设备人员及其他法定条件。"
    "对照第23条全文，六项法定条件集合见 requirements，实体判断见 qualified。"
    [.art23PermitConditions]

@[legal_model] def art23Mapping : LegalModel.EnumerationMapping art23Clause :=
  art23Clause.mapSingleExplicit
    "取得港口经营许可，应当有固定的经营场所，有与经营业务相适应的设施、设备、专业技术人员和管理人员，并应当具备法律、法规规定的其他条件"
    [.art23PermitConditions]

@[norm_projection] def art23Projection : LegalModel.EnumerationProjection art23Clause :=
  art23Mapping.statement .duty "申请港口经营许可的单位或个人"
    (decode := art23Mapping.decodeWrapped "取得港口经营许可，")
    (prerequisites := ["取得港口经营许可"])

@[legal_model] def art24Clause : LegalModel (List PortPlanningClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 24 "1"
      "港口行政管理部门应当自收到本法第二十二条第一款规定的书面申请之日起三十日内依法作出许可或者不予许可的决定。予以许可的，颁发港口经营许可证；不予许可的，应当书面通知申请人并告知理由。")
    "第24条：三十日内作出许可决定，许可颁证、不予许可书面通知并告知理由。"
    "对照第24条全文，期限及后续手续实体判断见 decisionTimes 与 followUp。"
    [.art24PermitDecisionAndFollowUp]

@[legal_model] def art24Mapping : LegalModel.EnumerationMapping art24Clause :=
  art24Clause.mapSingleExplicit
    "港口行政管理部门应当自收到本法第二十二条第一款规定的书面申请之日起三十日内依法作出许可或者不予许可的决定。予以许可的，颁发港口经营许可证；不予许可的，应当书面通知申请人并告知理由"
    [.art24PermitDecisionAndFollowUp]

@[norm_projection] def art24Projection : LegalModel.EnumerationProjection art24Clause :=
  art24Mapping.statement .procedure "港口行政管理部门"
    (decode := art24Mapping.decodeExact
      "自收到本法第二十二条第一款规定的书面申请之日起三十日内依法作出许可或者不予许可的决定；予以许可的，颁发港口经营许可证；不予许可的，应当书面通知申请人并告知理由"
      "港口行政管理部门应当自收到本法第二十二条第一款规定的书面申请之日起三十日内依法作出许可或者不予许可的决定。予以许可的，颁发港口经营许可证；不予许可的，应当书面通知申请人并告知理由")
    (proceduralTiming := some "自收到本法第二十二条第一款规定的书面申请之日起三十日内")
    (quantityConstraint := some "三十日")

@[legal_model] def art35ReportClause : LegalModel (List PortPlanningClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 35 "1"
      "在港口内进行危险货物的装卸、过驳作业，应当按照国务院交通主管部门的规定将危险货物的名称、特性、包装和作业的时间、地点报告港口行政管理部门。")
    "第35条前句：港内危险货物装卸、过驳作业须报告五项法定信息。"
    "对照第35条前句，五项报告要素集合见 details，实体判断见 report。"
    [.art35ReportDetails]

@[legal_model] def art35ReportMapping : LegalModel.EnumerationMapping art35ReportClause :=
  art35ReportClause.mapSingleExplicit
    "在港口内进行危险货物的装卸、过驳作业，应当按照国务院交通主管部门的规定将危险货物的名称、特性、包装和作业的时间、地点报告港口行政管理部门"
    [.art35ReportDetails]

@[norm_projection] def art35ReportProjection : LegalModel.EnumerationProjection art35ReportClause :=
  art35ReportMapping.statement .duty "在港口内进行危险货物的装卸、过驳作业者"
    (decode := art35ReportMapping.decodeWrapped "在港口内进行危险货物的装卸、过驳作业，应当按照国务院交通主管部门的规定")
    (prerequisites := ["在港口内进行危险货物的装卸、过驳作业"])

@[legal_model] def art35ResponseClause : LegalModel (List PortPlanningClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 35 "1"
      "港口行政管理部门接到报告后，应当在国务院交通主管部门规定的时间内作出是否同意的决定，通知报告人，并通报海事管理机构。")
    "第35条后句：港口行政管理部门接报后在规定时间内决定、通知报告人并通报海事机构。"
    "对照第35条后句，实体判断见 response。"
    [.art35AuthorityResponse]

@[legal_model] def art35ResponseMapping : LegalModel.EnumerationMapping art35ResponseClause :=
  art35ResponseClause.mapSingleExplicit
    "港口行政管理部门接到报告后，应当在国务院交通主管部门规定的时间内作出是否同意的决定，通知报告人，并通报海事管理机构"
    [.art35AuthorityResponse]

@[norm_projection] def art35ResponseProjection : LegalModel.EnumerationProjection art35ResponseClause :=
  art35ResponseMapping.statement .duty "港口行政管理部门"
    (decode := art35ResponseMapping.decodeWrapped "港口行政管理部门接到报告后，应当")
    (prerequisites := ["接到报告后"])
    (proceduralTiming := some "国务院交通主管部门规定的时间内")

@[legal_model] def art37p1Clause : LegalModel (List PortPlanningClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 37 "1"
      "禁止在港口水域内从事养殖、种植活动。")
    "第37条第1款：禁止在港口水域内从事养殖、种植活动。"
    "对照第37条第1款全文，实体判断见 portWatersProhibitions。"
    [.art37AquacultureBan]

@[legal_model] def art37p1Mapping : LegalModel.EnumerationMapping art37p1Clause :=
  art37p1Clause.mapSingleExplicit "禁止在港口水域内从事养殖、种植活动" [.art37AquacultureBan]

@[norm_projection] def art37p1Projection : LegalModel.EnumerationProjection art37p1Clause :=
  art37p1Mapping.statement .prohibition "任何单位或个人"
    (decode := art37p1Mapping.decodeWrapped "禁止")
    (territorialScope := some "港口水域")

@[legal_model] def art37p2BanClause : LegalModel (List PortPlanningClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 37 "2"
      "不得在港口进行可能危及港口安全的采掘、爆破等活动；")
    "第37条第2款首句：不得在港口进行可能危及港口安全的采掘、爆破等活动。"
    "对照第37条第2款首句禁令，实体判断见 restricted。"
    [.art37BlastingProhibition]

@[legal_model] def art37p2BanMapping : LegalModel.EnumerationMapping art37p2BanClause :=
  art37p2BanClause.mapSingleExplicit "不得在港口进行可能危及港口安全的采掘、爆破等活动" [.art37BlastingProhibition]

@[norm_projection] def art37p2BanProjection : LegalModel.EnumerationProjection art37p2BanClause :=
  art37p2BanMapping.statement .prohibition "任何单位或个人"
    (decode := art37p2BanMapping.decodeWrapped "不得")
    (territorialScope := some "港口")

@[legal_model] def art37p2ExcClause : LegalModel (List PortPlanningClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 37 "2"
      "因工程建设等确需进行的，必须采取相应的安全保护措施，并报经港口行政管理部门批准。")
    "第37条第2款次句：因工程建设等确需进行的，必须采取安全措施并报经港口行政管理部门批准。"
    "对照第37条第2款次句例外义务，实体判断见 restricted。"
    [.art37BlastingSafeguardApproval]

@[legal_model] def art37p2ExcMapping : LegalModel.EnumerationMapping art37p2ExcClause :=
  art37p2ExcClause.mapSingleExplicit "因工程建设等确需进行的，必须采取相应的安全保护措施，并报经港口行政管理部门批准" [.art37BlastingSafeguardApproval]

@[norm_projection] def art37p2ExcProjection : LegalModel.EnumerationProjection art37p2ExcClause :=
  art37p2ExcMapping.statement .duty "因工程建设等确需进行活动的单位"
    (decode := art37p2ExcMapping.decodeWrapped "因工程建设等确需进行的，必须")
    (prerequisites := ["因工程建设等确需进行"])

@[legal_model] def art37p2NotifyClause : LegalModel (List PortPlanningClause) :=
  maritimeNotificationNoRepeat.withExpected [.art37MaritimeNotification]
    (conclusion := "第37条第2款末句：港口行政管理部门及时通报海事管理机构，后者不再重复审批。")
    (scopeNote := "对照第37条第2款末句全文，实体判断见 maritimeNotificationNoRepeat。")

@[legal_model] def art37p2NotifyMapping : LegalModel.EnumerationMapping art37p2NotifyClause :=
  art37p2NotifyClause.mapSingleExplicit
    "港口行政管理部门应当将审批情况及时通报海事管理机构，海事管理机构不再依照有关水上交通安全的法律、行政法规的规定进行审批"
    [.art37MaritimeNotification]

@[norm_projection] def art37p2NotifyProjection : LegalModel.EnumerationProjection art37p2NotifyClause :=
  art37p2NotifyMapping.statement .duty "港口行政管理部门"
    (decode := art37p2NotifyMapping.decodeWrapped
      "港口行政管理部门应当"
      "，海事管理机构不再依照有关水上交通安全的法律、行政法规的规定进行审批")
    (proceduralTiming := some "及时")

@[legal_model] def art37p3Clause : LegalModel (List PortPlanningClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 37 "3"
      "禁止向港口水域倾倒泥土、砂石以及违反有关环境保护的法律、法规的规定排放超过规定标准的有毒、有害物质。")
    "第37条第3款：禁止向港口水域倾倒泥土砂石及违法超标排放有毒有害物质。"
    "对照第37条第3款全文，实体判断见 portWatersProhibitions。"
    [.art37DumpingDischargeBan]

@[legal_model] def art37p3Mapping : LegalModel.EnumerationMapping art37p3Clause :=
  art37p3Clause.mapSingleExplicit "禁止向港口水域倾倒泥土、砂石以及违反有关环境保护的法律、法规的规定排放超过规定标准的有毒、有害物质" [.art37DumpingDischargeBan]

@[norm_projection] def art37p3Projection : LegalModel.EnumerationProjection art37p3Clause :=
  art37p3Mapping.statement .prohibition "任何单位或个人"
    (decode := art37p3Mapping.decodeWrapped "禁止")
    (territorialScope := some "港口水域")

end CnLaw.Semantics.Ports.PlanningOperation
