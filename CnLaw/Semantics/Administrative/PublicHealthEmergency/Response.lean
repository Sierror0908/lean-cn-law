import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国突发公共卫生事件应对法》应急响应与权益保障
2025-09-12 通过，2025-11-01 施行。国家市场监督管理总局刊载全文
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2026/art_e8dee9361eaa4d83a63f0c603dbf2df1.html

第36、38、39条启动与预案，第9、39、40条措施选择和公告，第46条保障，
第49条调整与解除，第8条信息删除，末尾用第2条检查特别规定。按同一事件逐环节核实，主体资格包含管辖。
三值结论只回答所列条件是否成立。缺证或证据冲突的事实填未定。立即、及时由外部核定。
-/

namespace CnLaw.Semantics.PublicHealthEmergency.Response
open CnLaw CnLaw.Organization

/-- 第36条第2款。区分风险消除后的预警解除和事件发生后的立即响应。
两项输入分别针对同一预警所指的同一风险、同一时点，矛盾记录不选边。 -/
@[legal_model] def warning :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 36, "2"⟩,
       "县级以上人民政府应当根据事态发展，适时调整预警措施；发生突发公共卫生事件的风险消除后，应当及时宣布解除预警，并解除已经采取的预警措施；发生突发公共卫生事件的，应当立即启动应急响应。"⟩
     methods := [.literal]
     conclusion := "风险消除触发宣布解除预警和解除预警措施，事件发生触发立即启动响应。"
     scopeNote := "限已发布预警的县级以上人民政府。依次输出两组义务的触发条件。"
     assumptions := ["同一风险既确认已消除又确认已实现时先查证，另次风险另算。"]
     externalFacts := ["主体资格、发生风险是否消除、事件是否发生。"] },
   fun government gone occurred =>
     if government ≠ .established ∨ (gone = .established ∧ occurred = .established)
     then (.undetermined, .undetermined) else (gone, occurred)⟩

theorem warning_routes (g r e : FactStatus) :
    (warning.expected g r e).2 = .established ↔
      g = .established ∧ r ≠ .established ∧ e = .established := by
  cases g <;> cases r <;> cases e <;> decide

example : warning.expected .established .established .established =
    (.undetermined, .undetermined) ∧
    warning.expected .established .established .negated = (.established, .negated) := by decide

/-- 第38条政府环节。越级是可选路径，单列其必要性条件。 -/
@[legal_model] structure Launch where
  government : FactStatus -- 接受本级部门报告的人民政府
  decision : FactStatus -- 立即决定启动
  publicNotice : FactStatus -- 向社会发布公告
  nextLevel : FactStatus -- 同时报告上一级政府
  peers : FactStatus -- 已履行可能受影响地区的同级政府通报要求
  necessary : FactStatus -- 越级上报的必要性

@[legal_model] def launch : LegalModel (Launch → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 38, "1"⟩,
       "人民政府应当立即决定启动应急响应、向社会发布公告，同时报告上一级人民政府，必要时可以越级上报，并通报可能受到影响地区的同级人民政府。"⟩
     methods := [.literal]
     conclusion := "决定、公告、同时报告和通报是并列要求，必要时可越级不取消上一级报告。"
     scopeNote := "第一项核对政府必办事项，第二项仅查越级许可条件。无上一级的情形另核。"
     externalFacts := ["本级受报政府身份和层级关系、各项履行及越级必要性。"] },
   fun f => if f.government = .established then
     (FactStatus.all [f.decision, f.publicNotice, f.nextLevel, f.peers], f.necessary)
     else (.undetermined, .undetermined)⟩

theorem launch_iff (f : Launch) :
    (launch.expected f).1 = .established ↔
      f.government = .established ∧ f.decision = .established ∧
      f.publicNotice = .established ∧ f.nextLevel = .established ∧ f.peers = .established := by
  by_cases h : f.government = .established <;>
    simp [launch, h, FactStatus.all, FactStatus.and_eq_established_iff]

theorem leapfrog_no_substitute (d a p : FactStatus) :
    launch.expected ⟨.established, d, a, .negated, p, .established⟩ =
      (.negated, .established) := by
  cases d <;> cases a <;> cases p <;> decide

/-- 启动后的预案执行。启动义务成立本身不能证明响应已启动。 -/
@[legal_model] def plan :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 39, "1"⟩,
       "县级以上人民政府启动应急响应，应当组织有关部门按照突发公共卫生事件应急预案进行处置。"⟩
     methods := [.literal]
     conclusion := "实际启动后，须组织有关部门，且处置须遵循应急预案。"
     scopeNote := "只检查已启动响应的县级以上人民政府，尚未启动时不评价履行。"
     externalFacts := ["县级以上政府资格、实际启动、组织有关部门和按预案处置。"] },
   fun g started organized followed =>
     if g.and started = .established then organized.and followed else .undetermined⟩

theorem plan_iff (g s o f : FactStatus) :
    plan.expected g s o f = .established ↔
      g = .established ∧ s = .established ∧ o = .established ∧ f = .established := by
  cases g <;> cases s <;> cases o <;> cases f <;> decide

theorem duty_before_launch (o f : FactStatus) :
    (warning.expected .established .negated .established).2 = .established ∧
    plan.expected .established .undetermined o f = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第9条。按一个拟选方案，分别核对基础要求与有多个方案时的选择要求。 -/
@[legal_model] structure Choice where
  authority : FactStatus -- 法定权限
  procedure : FactStatus -- 法定程序
  fit : FactStatus -- 与事件性质和可能危害的程度、范围等相适应
  alternatives : FactStatus -- 有多种措施可供选择
  protection : FactStatus -- 有利于最大程度保护单位和个人合法权益
  lessHarm : FactStatus -- 对他人权益损害较小
  lessImpact : FactStatus -- 对生产生活影响较小

@[legal_model] def selection : LegalModel (Choice → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 9, "1"⟩,
       "采取突发公共卫生事件应对措施，应当依照法定权限和程序，与突发公共卫生事件的性质和可能造成危害的程度、范围等相适应；有多种措施可供选择的，应当选择有利于最大程度保护单位和个人合法权益，且对他人权益损害和生产生活影响较小的措施，并根据情况变化及时调整。"⟩
     methods := [.literal]
     conclusion := "权限、程序和相适应始终要查。多个方案还须兼顾最大保护、较小损害与较小影响。"
     scopeNote := "仅检查选择时的要求，后续情况变化另查。未满足不推断措施效力。"
     externalFacts := ["可选方案及各项评价分别查明，不以损害较小推定相适应。"] },
   fun f => FactStatus.all [f.authority, f.procedure, f.fit,
     f.alternatives.not.or (FactStatus.all [f.protection, f.lessHarm, f.lessImpact])]⟩

theorem selection_iff (f : Choice) :
    selection.expected f = .established ↔
      f.authority = .established ∧ f.procedure = .established ∧ f.fit = .established ∧
      (f.alternatives = .negated ∨
        f.protection = .established ∧ f.lessHarm = .established ∧ f.lessImpact = .established) := by
  have cond (a b : FactStatus) :
      a.not.or b = .established ↔ a = .negated ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp [selection, FactStatus.all, FactStatus.and_eq_established_iff, cond]

theorem alternatives_unknown (p i : FactStatus) :
    selection.expected ⟨.established, .established, .established, .undetermined,
      p, .negated, i⟩ = .undetermined := by
  cases p <;> cases i <;> decide

/-- 第39条第1款第4、6项的措施。仅表示这两项，不封闭全条。 -/
@[legal_model, legal_action] inductive Measure where
  | screening | monitoring | observation | prophylaxis -- 排查、监测、医学观察、预防性服药
  | work | business | classes -- 停工、停业、停课
  deriving DecidableEq

@[legal_model] def health : LegalModel (List Measure) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 39, "1.4"⟩,
       "（四）实施人员排查、健康监测、医学观察、预防性服药；"⟩
     methods := [.literal]
     conclusion := "分别识别第四项中的四种措施。"
     scopeNote := "医学观察未在本项限定为仅适用于密切接触者。" },
   [.screening, .monitoring, .observation, .prophylaxis]⟩

@[legal_model] def healthMap : LegalModel.EnumerationMapping health :=
  { entries := [("实施人员排查", [.screening]), ("健康监测", [.monitoring]),
      ("医学观察", [.observation]), ("预防性服药", [.prophylaxis])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def suspensions : LegalModel (List Measure) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 39, "1.6"⟩,
       "（六）停工、停业、停课；"⟩
     methods := [.literal]
     conclusion := "第六项并列三类停止措施。"
     scopeNote := "仅表明措施类别，不由列名推定有权限。" },
   [.work, .business, .classes]⟩

@[legal_model] def suspensionMap : LegalModel.EnumerationMapping suspensions :=
  { entries := [("停工", [.work]), ("停业", [.business]), ("停课", [.classes])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 选择一项措施时，合查主体、处置范围、明列依据与第9条要求。 -/
@[legal_model] def measureCheck :
    LegalModel (FactStatus → FactStatus → Measure → Choice → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 39, "1"⟩,
       "县级以上人民政府处置突发公共卫生事件，可以在一定范围内采取下列一项或者多项应急处置措施："⟩
     methods := [.literal, .systematic]
     supporting := [⟨health.reading.source, .relatedProvision, "第四项措施。"⟩,
       ⟨suspensions.reading.source, .relatedProvision, "第六项措施。"⟩,
       ⟨selection.reading.source, .relatedProvision, "选择时的共同要求。"⟩]
     conclusion := "可以单选。即使列名，仍须在一定范围内并满足第九条。"
     scopeNote := "只核查处置中的县级以上政府拟选第四或第六项措施，不判断其他措施或特别法。"
     externalFacts := ["主体资格、处置范围及选择事实。"] },
   fun g withinScope m f =>
     if g = .established ∧ (m ∈ health.expected ∨ m ∈ suspensions.expected)
     then withinScope.and (selection.expected f) else .undetermined⟩

example (m : Measure) (f : Choice) (scope : FactStatus) :
    measureCheck.expected .negated scope m f = .undetermined := by
  simp [measureCheck]

theorem listed_not_enough (m : Measure) (a p h i : FactStatus) :
    measureCheck.expected .established .established m
      ⟨a, p, .negated, .negated, h, .established, i⟩ = .negated := by
  cases m <;> cases a <;> cases p <;> rfl

example : measureCheck.expected .established .established .observation
    ⟨.established, .established, .established, .negated,
      .undetermined, .undetermined, .undetermined⟩ = .established := by decide

/-- 第40条第2款。就采取措施的公告核对内容、范围、解释和期限。 -/
@[legal_model] structure Notice where
  issued : FactStatus -- 已公告
  content : FactStatus -- 具体内容明确
  extent : FactStatus -- 实施范围明确
  explained : FactStatus -- 已作必要解释说明
  determinable : FactStatus -- 当时可确定实施期限
  simultaneous : FactStatus -- 同时公告实施期限

@[legal_model] def notice : LegalModel (FactStatus → Notice → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 40, "2"⟩,
       "县级以上人民政府采取应急处置措施，应当发布公告，明确措施的具体内容和实施范围，并进行必要的解释说明；可以确定措施实施期限的，应当同时公告实施期限；解除措施的，应当发布公告。"⟩
     methods := [.literal]
     conclusion := "采取措施时的公告、内容、范围、解释均必查。可确定期限才要求同时公告期限。"
     scopeNote := "限已采取措施的县级以上政府。不含解除措施公告。"
     assumptions := ["否认公告却确认同时公告期限时保留未定。"]
     externalFacts := ["主体、公告事实、期限可确定性及是否同步公告期限。"] },
   fun g f => if g = .established ∧ ¬(f.issued = .negated ∧ f.simultaneous = .established) then
     FactStatus.all [f.issued, f.content, f.extent, f.explained,
       f.determinable.not.or f.simultaneous] else .undetermined⟩

example : notice.expected .established
    ⟨.negated, .established, .established, .established, .established, .established⟩ =
      .undetermined := by decide

theorem notice_iff (g : FactStatus) (f : Notice) :
    notice.expected g f = .established ↔
      g = .established ∧ f.issued = .established ∧ f.content = .established ∧
      f.extent = .established ∧ f.explained = .established ∧
      (f.determinable = .negated ∨ f.simultaneous = .established) := by
  have cond (a b : FactStatus) :
      a.not.or b = .established ↔ a = .negated ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp only [notice]
  split
  · rename_i h
    simp [h.1, FactStatus.all, FactStatus.and_eq_established_iff, cond]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun k => h ⟨k.1, fun bad => by have := bad.1; rw [k.2.1] at this; contradiction⟩

theorem missing_duration (d : FactStatus) :
    notice.expected .established
      ⟨.established, .established, .established, .established, d, .negated⟩ = d.not := by
  cases d <;> decide

/-- 第46条第1款。只检查基本生活必需品供应与基本医疗服务两项。 -/
@[legal_model] def basicCare :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 46, "1"⟩,
       "突发公共卫生事件应急处置期间，县级以上地方人民政府应当采取措施维持社会基本运行，保障食品、饮用水等基本生活必需品的供应，提供基本医疗服务"⟩
     methods := [.literal]
     conclusion := "应急处置期间，保障必需品供应与提供基本医疗服务都要履行。"
     scopeNote := "仅评价县级以上地方人民政府在处置期间的两项履行情况，特殊照顾另核。"
     externalFacts := ["政府层级及地方属性、是否处于处置期间、供应与医疗服务事实。"] },
   fun localGov during supplies care =>
     if localGov.and during = .established then supplies.and care else .undetermined⟩

theorem care_iff (g d s c : FactStatus) :
    basicCare.expected g d s c = .established ↔
      g = .established ∧ d = .established ∧ s = .established ∧ c = .established := by
  cases g <;> cases d <;> cases s <;> cases c <;> decide

@[legal_model] def wageMeasures : LegalModel (List Measure) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 46, "3"⟩,
       "停工、停业"⟩
     methods := [.literal]
     conclusion := "工资与生活费条款只点名停工、停业。"
     scopeNote := "不把第三十九条的停课补入。" },
   [.work, .business]⟩

@[legal_model] def wageMap : LegalModel.EnumerationMapping wageMeasures :=
  { entries := [("停工", [.work]), ("停业", [.business])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def actions : LegalModel (Measure → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := health.reading.source
     supporting := [⟨suspensions.reading.source, .relatedProvision, "停止类措施。"⟩,
       ⟨wageMeasures.reading.source, .relatedProvision, "其中两类涉及劳动保障。"⟩]
     methods := [.systematic]
     conclusion := "均属采取措施，第四项明示实施。具体对象和动作仍按各项区分。"
     scopeNote := "抽象动作不授予权限。" },
   fun m => if m ∈ health.expected then [.takeMeasure, .implement] else [.takeMeasure]⟩

example : actions.expected .observation = [.takeMeasure, .implement] ∧
    actions.expected .classes = [.takeMeasure] := by decide

/-- 对同一用人单位逐项核定当前是否处于政府依法采取该项措施的期间。 -/
@[legal_model] def pay :
    LegalModel (FactStatus → FactStatus → (Measure → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 46, "3"⟩,
       "突发公共卫生事件发生后，人民政府依法采取停工、停业措施期间，用人单位可以按照规定享受有关帮扶政策，并应当按照规定支付劳动者工资、发放生活费。"⟩
     methods := [.literal]
     conclusion := "事件发生后，依法停工或停业任一期间即可触发按规定支付工资、发放生活费的要求。"
     scopeNote := "只查触发条件。帮扶政策的享受不是支付前提，具体给付按相关规定另核。"
     assumptions := ["否认事件发生却确认对应停工或停业期间时保留未定。"]
     externalFacts := ["用人单位身份、事件已发生、各项政府措施的合法性和期间覆盖。"] },
   fun employer occurred active =>
     let current := wageMeasures.expected.foldr (fun m acc => (active m).or acc) .negated
     if employer ≠ .established ∨ (occurred = .negated ∧ current = .established)
     then .undetermined else occurred.and current⟩

example : pay.expected .established .negated (fun _ => .established) = .undetermined ∧
    pay.expected .established .established (fun m => if m = .work then .undetermined
      else .negated) = .undetermined := by decide

theorem pay_iff (e o : FactStatus) (active : Measure → FactStatus) :
    pay.expected e o active = .established ↔
      e = .established ∧ o = .established ∧
      (active .work = .established ∨ active .business = .established) := by
  simp only [pay, wageMeasures, List.foldr]
  cases e <;> cases o <;> cases active .work <;> cases active .business <;> decide

theorem classes_alone (other : Measure → FactStatus) :
    Measure.classes ∈ suspensions.expected ∧
    pay.expected .established .established (fun m => match m with
      | .classes => .established
      | .work | .business => .negated
      | _ => other m) = .negated := by
  exact ⟨by decide, rfl⟩

/-- 第49条。核查调整的依据及两类调整，不计算应定哪一级。 -/
@[legal_model] def adjustment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 49, "1"⟩,
       "县级以上人民政府应当及时组织专家对突发公共卫生事件事态发展进行分析研判，并根据研判结果调整应急响应的级别和应急处置措施"⟩
     methods := [.literal]
     conclusion := "政府须及时组织专家研判，响应级别和处置措施的调整都须依据研判结果。"
     scopeNote := "限县级以上人民政府，核对研判和调整要求的履行，不预设必须升降级。"
     externalFacts := ["政府资格、及时组织专家研判、级别及措施是否分别依研判结果处理。"] },
   fun g review level measures => if g = .established then
     FactStatus.all [review, level, measures] else .undetermined⟩

theorem adjustment_iff (g r l m : FactStatus) :
    adjustment.expected g r l m = .established ↔
      g = .established ∧ r = .established ∧ l = .established ∧ m = .established := by
  by_cases h : g = .established <;>
    simp [adjustment, h, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 有效控制后的解除响应宣布与停止执行，不含解除措施公告。 -/
@[legal_model] def release :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 49, "1"⟩,
       "县级以上人民政府应当及时组织专家对突发公共卫生事件事态发展进行分析研判，并根据研判结果调整应急响应的级别和应急处置措施；突发公共卫生事件得到有效控制后，应当及时宣布解除应急响应，停止执行依法采取的应急处置措施。"⟩
     methods := [.literal]
     conclusion := "有效控制后须及时宣布解除响应并停止执行依法采取的措施，二者缺一不可。"
     scopeNote := "只评价有效控制后的履行，未确认控制时不判断能否解除。"
     externalFacts := ["县级以上政府身份、有效控制、及时宣布、停止执行。"] },
   fun g controlled announced stopped =>
     if g.and controlled = .established then announced.and stopped else .undetermined⟩

theorem release_iff (g c a s : FactStatus) :
    release.expected g c a s = .established ↔
      g = .established ∧ c = .established ∧ a = .established ∧ s = .established := by
  cases g <;> cases c <;> cases a <;> cases s <;> decide

theorem outside_government (g r l m : FactStatus) (h : g ≠ .established) :
    adjustment.expected g r l m = .undetermined ∧
    release.expected g r l m = .undetermined ∧ plan.expected g r l m = .undetermined ∧
    basicCare.expected g r l m = .undetermined := by
  cases g <;> cases r <;> simp_all [adjustment, release, plan, basicCare, FactStatus.and]

/-- 第8条最后一句。应对结束与数据处理目的均须查明。 -/
@[legal_model] def deletion : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 8, "1"⟩,
       "突发公共卫生事件应对结束后，应当及时删除为应对突发公共卫生事件所处理的个人信息。"⟩
     methods := [.literal]
     conclusion := "应对结束且个人信息系为该应对而处理时，触发及时删除要求。"
     scopeNote := "仅查本句。其他删除依据、法定保存期限和实际删除另核。"
     externalFacts := ["应对是否结束、该个人信息的处理目的。"] },
   fun ended purpose => ended.and purpose⟩

theorem deletion_iff (e p : FactStatus) :
    deletion.expected e p = .established ↔ e = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff _ _

/-- 第49条履行已核实，第8条仍需应对结束的证据。 -/
theorem release_and_data (g c a s : FactStatus)
    (h : release.expected g c a s = .established) :
    c = .established ∧ ∀ ended : FactStatus,
      deletion.expected ended .established = ended := by
  refine ⟨((release_iff g c a s).mp h).2.1, ?_⟩
  intro ended
  cases ended <;> rfl

/-- 对特定问题，先查传染病防治法有无适用的专门规定。
第三个输入为本法对应条件的判断。须转查特别规定或优先关系未明时，不直接输出本法结论。 -/
@[legal_model] def ordinaryRoute :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 2, "2"⟩,
       "突发公共卫生事件的应对，适用本法；《中华人民共和国传染病防治法》对重大传染病疫情的应对作出专门规定的，适用其规定。"⟩
     methods := [.literal]
     conclusion := "重大传染病疫情与同一问题有专门规定须并存，才能据此转用专门规定。"
     scopeNote := "只对本法已有规定的问题筛查能否沿用本法判断，不计算特别法结果或两法均无规定的情形。"
     externalFacts := ["是否重大传染病疫情、传染病防治法是否就所问事项作出专门规定。"] },
   fun major special result =>
     if major.and special = .negated then result else .undetermined⟩

theorem ordinary_iff (m s r : FactStatus) :
    ordinaryRoute.expected m s r = .established ↔
      (m = .negated ∨ s = .negated) ∧ r = .established := by
  cases m <;> cases s <;> cases r <;> decide

/-- 即使停工事实已足以满足第46条文字条件，重大疫情中仍须先查特别规定。 -/
theorem special_pay (active : Measure → FactStatus) (h : active .work = .established) :
    let wage := pay.expected .established .established active
    ordinaryRoute.expected .established .negated wage = .established ∧
    ordinaryRoute.expected .established .undetermined wage = .undetermined ∧
    ordinaryRoute.expected .established .established wage = .undetermined := by
  have hw := (pay_iff .established .established active).mpr ⟨rfl, rfl, Or.inl h⟩
  dsimp only
  rw [hw]
  decide

-- 防止把相邻条文或同条不同项的定位误作本规则依据。
example :
    [ordinaryRoute.reading.source, deletion.reading.source, selection.reading.source,
     warning.reading.source, launch.reading.source, plan.reading.source,
     measureCheck.reading.source, health.reading.source, suspensions.reading.source,
     notice.reading.source, basicCare.reading.source, wageMeasures.reading.source,
     pay.reading.source, adjustment.reading.source, release.reading.source].map
       (fun s => (s.provision.article, s.provision.paragraph)) =
    [(2, "2"), (8, "1"), (9, "1"), (36, "2"), (38, "1"), (39, "1"),
     (39, "1"), (39, "1.4"), (39, "1.6"), (40, "2"), (46, "1"), (46, "3"),
     (46, "3"), (49, "1"), (49, "1")] := by rfl

/-! ### 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive ResponseClause where
  | art2Para1Definition
  | art2Para2LawApplication
  | art2Para3GradingStandard
  | art8Para1PersonalInfoDuty
  | art8Para1PersonalInfoBan
  | art9Para1Proportionality
  | art36Para1WarningMeasuresStem
  | art36Item1StartPlan
  | art36Item2MonitorAssess
  | art36Item3MedicalStandby
  | art36Item4PrepareSupplies
  | art36Item5PublicForecast
  | art36Item6EvacuateClose
  | art36Item7OtherPreventive
  | art36Para2AdjustLiftLaunch
  | art38Para1CdcRecommend
  | art38Para1HealthDeptReport
  | art38Para1GovLaunch
  | art39Para1PlanExecution
  | art39Para1DisposalMeasuresStem
  | art39Item1MedicalTreatment
  | art39Item2ControlRiskSource
  | art39Item3EvacuateVulnerable
  | art39Item4ScreeningObs
  | art39Item5RestrictGathering
  | art39Item6SuspendWorkBizSchool
  | art39Item7MobilizeTeams
  | art39Item8ActivateSitesSupplies
  | art39Item9OtherNecessary
  | art40Para1InfoRelease
  | art40Para1ClarifyFalseInfo
  | art40Para2MeasureNotice
  | art40Para2DurationNotice
  | art40Para2LiftNotice
  | art46Para1BasicCareAndSpecialGroups
  | art46Para2HotlineHelp
  | art46Para2AccessibleInfo
  | art46Para3EmployerSupport
  | art46Para3EmployerWageDuty
  | art49Para1ExpertAdjustment
  | art49Para1LiftResponse
  deriving DecidableEq

@[legal_model] def art2Para1Model : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 2 "1"
    "本法所称突发公共卫生事件，是指突然发生，造成或者可能造成公众生命安全和身体健康严重损害，需要采取应急处置措施予以应对的重大传染病疫情、群体性不明原因疾病、群体性中毒以及其他严重影响公众生命安全和身体健康的事件。").literalModel
    "界定突发公共卫生事件的法定概念。"
    "仅核对第 2 条第 1 款。"
    [.art2Para1Definition]
@[legal_model] def art2Para1Map : LegalModel.EnumerationMapping art2Para1Model :=
  art2Para1Model.mapSingleExplicit
    "本法所称突发公共卫生事件，是指突然发生，造成或者可能造成公众生命安全和身体健康严重损害，需要采取应急处置措施予以应对的重大传染病疫情、群体性不明原因疾病、群体性中毒以及其他严重影响公众生命安全和身体健康的事件"
    [.art2Para1Definition]
@[norm_projection] def art2Para1Projection : LegalModel.EnumerationProjection art2Para1Model :=
  art2Para1Map.statement .composition "突发公共卫生事件"
    (decode := art2Para1Map.decodeExact
      "是指突然发生，造成或者可能造成公众生命安全和身体健康严重损害，需要采取应急处置措施予以应对的重大传染病疫情、群体性不明原因疾病、群体性中毒以及其他严重影响公众生命安全和身体健康的事件"
      "本法所称突发公共卫生事件，是指突然发生，造成或者可能造成公众生命安全和身体健康严重损害，需要采取应急处置措施予以应对的重大传染病疫情、群体性不明原因疾病、群体性中毒以及其他严重影响公众生命安全和身体健康的事件")

@[legal_model] def art2Para2Model : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 2 "2"
    "突发公共卫生事件的应对，适用本法；《中华人民共和国传染病防治法》对重大传染病疫情的应对作出专门规定的，适用其规定。上述法律没有规定的，适用《中华人民共和国突发事件应对法》的规定。").literalModel
    "规定突发公共卫生事件应对与传染病防治法、突发事件应对法的法律适用衔接。"
    "仅核对第 2 条第 2 款全文。"
    [.art2Para2LawApplication]
@[legal_model] def art2Para2Map : LegalModel.EnumerationMapping art2Para2Model :=
  art2Para2Model.mapSingleExplicit
    "突发公共卫生事件的应对，适用本法；《中华人民共和国传染病防治法》对重大传染病疫情的应对作出专门规定的，适用其规定。上述法律没有规定的，适用《中华人民共和国突发事件应对法》的规定"
    [.art2Para2LawApplication]
@[norm_projection] def art2Para2Projection : LegalModel.EnumerationProjection art2Para2Model :=
  art2Para2Map.statement .effect "突发公共卫生事件的应对"
    (decode := art2Para2Map.decodeExact
      "适用本法；《中华人民共和国传染病防治法》对重大传染病疫情的应对作出专门规定的，适用其规定；上述法律没有规定的，适用《中华人民共和国突发事件应对法》的规定"
      "突发公共卫生事件的应对，适用本法；《中华人民共和国传染病防治法》对重大传染病疫情的应对作出专门规定的，适用其规定。上述法律没有规定的，适用《中华人民共和国突发事件应对法》的规定")

@[legal_model] def art2Para3Model : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 2 "3"
    "突发公共卫生事件的分级标准由国务院卫生健康主管部门会同国务院疾病预防控制等部门制定。").literalModel
    "国务院卫生健康主管部门会同国务院疾控等部门制定突发公共卫生事件分级标准。"
    "仅核对第 2 条第 3 款。"
    [.art2Para3GradingStandard]
@[legal_model] def art2Para3Map : LegalModel.EnumerationMapping art2Para3Model :=
  art2Para3Model.mapSingleExplicit "突发公共卫生事件的分级标准由国务院卫生健康主管部门会同国务院疾病预防控制等部门制定" [.art2Para3GradingStandard]
@[norm_projection] def art2Para3Projection : LegalModel.EnumerationProjection art2Para3Model :=
  art2Para3Map.statement .authority "国务院卫生健康主管部门会同国务院疾病预防控制等部门"
    (decode := art2Para3Map.decodeExact
      "制定突发公共卫生事件的分级标准"
      "突发公共卫生事件的分级标准由国务院卫生健康主管部门会同国务院疾病预防控制等部门制定")

@[legal_model] def art8Para1DutyModel : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 8 "1"
    "突发公共卫生事件应对中，收集、存储、使用、加工、传输、提供、公开、删除个人信息的，应当遵守《中华人民共和国个人信息保护法》等法律、行政法规的规定，遵循合法、正当、必要和诚信原则，采取必要措施确保个人信息安全，不得非法收集、使用、加工、传输他人个人信息，不得非法买卖、提供或者公开他人个人信息；涉及敏感个人信息的，应当采取严格的保护措施。突发公共卫生事件应对结束后，应当及时删除为应对突发公共卫生事件所处理的个人信息。").literalModel
    "应对中处理个人信息须遵守个人信息保护法、采取保护措施并在应对结束后及时删除。"
    "仅核对第 8 条第 1 款主规范。"
    [.art8Para1PersonalInfoDuty]
@[legal_model] def art8Para1DutyMap : LegalModel.EnumerationMapping art8Para1DutyModel :=
  art8Para1DutyModel.mapSingleExplicit
    "突发公共卫生事件应对中，收集、存储、使用、加工、传输、提供、公开、删除个人信息的，应当遵守《中华人民共和国个人信息保护法》等法律、行政法规的规定，遵循合法、正当、必要和诚信原则，采取必要措施确保个人信息安全，不得非法收集、使用、加工、传输他人个人信息，不得非法买卖、提供或者公开他人个人信息；涉及敏感个人信息的，应当采取严格的保护措施。突发公共卫生事件应对结束后，应当及时删除为应对突发公共卫生事件所处理的个人信息"
    [.art8Para1PersonalInfoDuty]
@[norm_projection] def art8Para1DutyProjection : LegalModel.EnumerationProjection art8Para1DutyModel :=
  art8Para1DutyMap.statement .duty "收集、存储、使用、加工、传输、提供、公开、删除个人信息的单位或个人"
    (decode := art8Para1DutyMap.decodeExact
      "遵守《中华人民共和国个人信息保护法》等法律、行政法规的规定，遵循合法、正当、必要和诚信原则，采取必要措施确保个人信息安全；涉及敏感个人信息的，应当采取严格的保护措施；突发公共卫生事件应对结束后，应当及时删除为应对突发公共卫生事件所处理的个人信息"
      "突发公共卫生事件应对中，收集、存储、使用、加工、传输、提供、公开、删除个人信息的，应当遵守《中华人民共和国个人信息保护法》等法律、行政法规的规定，遵循合法、正当、必要和诚信原则，采取必要措施确保个人信息安全，不得非法收集、使用、加工、传输他人个人信息，不得非法买卖、提供或者公开他人个人信息；涉及敏感个人信息的，应当采取严格的保护措施。突发公共卫生事件应对结束后，应当及时删除为应对突发公共卫生事件所处理的个人信息")
    (prerequisites := ["突发公共卫生事件应对中处理个人信息"])
    (proceduralTiming := some "突发公共卫生事件应对结束后")

@[legal_model] def art8Para1BanModel : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 8 "1"
    "不得非法收集、使用、加工、传输他人个人信息，不得非法买卖、提供或者公开他人个人信息").literalModel
    "禁止非法收集、使用、加工、传输、买卖、提供或公开他人个人信息。"
    "仅核对第 8 条第 1 款禁止性分句。"
    [.art8Para1PersonalInfoBan]
@[legal_model] def art8Para1BanMap : LegalModel.EnumerationMapping art8Para1BanModel :=
  art8Para1BanModel.mapSingleExplicit "不得非法收集、使用、加工、传输他人个人信息，不得非法买卖、提供或者公开他人个人信息" [.art8Para1PersonalInfoBan]
@[norm_projection] def art8Para1BanProjection : LegalModel.EnumerationProjection art8Para1BanModel :=
  art8Para1BanMap.statement .prohibition "任何组织或个人"
    (decode := art8Para1BanMap.decodeExact
      "不得非法收集、使用、加工、传输他人个人信息，不得非法买卖、提供或者公开他人个人信息"
      "不得非法收集、使用、加工、传输他人个人信息，不得非法买卖、提供或者公开他人个人信息")
    (prerequisites := ["突发公共卫生事件应对中处理个人信息"])

@[legal_model] def art9Para1Model : LegalModel (List ResponseClause) :=
  selection.reading.source.literalModel
    "采取突发公共卫生事件应对措施须遵守法定权限程序、相适应原则、最小侵害选择原则并及时调整。"
    "仅核对第 9 条第 1 款。"
    [.art9Para1Proportionality]
@[legal_model] def art9Para1Map : LegalModel.EnumerationMapping art9Para1Model :=
  art9Para1Model.mapSingleExplicit
    "采取突发公共卫生事件应对措施，应当依照法定权限和程序，与突发公共卫生事件的性质和可能造成危害的程度、范围等相适应；有多种措施可供选择的，应当选择有利于最大程度保护单位和个人合法权益，且对他人权益损害和生产生活影响较小的措施，并根据情况变化及时调整"
    [.art9Para1Proportionality]
@[norm_projection] def art9Para1Projection : LegalModel.EnumerationProjection art9Para1Model :=
  art9Para1Map.statement .duty "采取突发公共卫生事件应对措施的主体"
    (decode := art9Para1Map.decodeExact
      "依照法定权限和程序，与突发公共卫生事件的性质和可能造成危害的程度、范围等相适应；有多种措施可供选择的，应当选择有利于最大程度保护单位和个人合法权益，且对他人权益损害和生产生活影响较小的措施，并根据情况变化及时调整"
      "采取突发公共卫生事件应对措施，应当依照法定权限和程序，与突发公共卫生事件的性质和可能造成危害的程度、范围等相适应；有多种措施可供选择的，应当选择有利于最大程度保护单位和个人合法权益，且对他人权益损害和生产生活影响较小的措施，并根据情况变化及时调整")
    (prerequisites := ["采取突发公共卫生事件应对措施"])

@[legal_model] def art36Para1StemModel : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 36 "1"
    "县级以上人民政府发布预警，应当根据可能发生的突发公共卫生事件的性质、可能造成的危害，采取下列一项或者多项措施：").literalModel
    "县级以上人民政府发布预警可根据事件性质与可能危害采取列明预警措施。"
    "仅核对第 36 条第 1 款统领句。"
    [.art36Para1WarningMeasuresStem]
@[legal_model] def art36Para1StemMap : LegalModel.EnumerationMapping art36Para1StemModel :=
  art36Para1StemModel.mapSingleExplicit
    "县级以上人民政府发布预警，应当根据可能发生的突发公共卫生事件的性质、可能造成的危害，采取下列一项或者多项措施"
    [.art36Para1WarningMeasuresStem]
@[norm_projection] def art36Para1StemProjection : LegalModel.EnumerationProjection art36Para1StemModel :=
  art36Para1StemMap.statement .authority "县级以上人民政府"
    (decode := art36Para1StemMap.decodeExact
      "根据可能发生的突发公共卫生事件的性质、可能造成的危害，采取下列一项或者多项措施：（一）启动应急预案；（二）组织有关部门、疾病预防控制机构和专家对事态发展进行监测、分析，研判突发公共卫生事件发生的可能性、影响范围、危害和级别；（三）责令医疗卫生机构做好应对突发公共卫生事件的准备，责令卫生应急队伍进入待命状态；（四）准备临时应急处置场所，调集应急处置所需的设备、物资、交通工具；（五）向社会发布突发公共卫生事件预测信息以及避免或者减轻危害的建议，公布咨询或者求助电话等联络方式和渠道；（六）疏散、转移并妥善安置易受突发公共卫生事件危害的人员，关闭可能发生突发公共卫生事件的公共场所或者采取限制人员聚集的"
      "县级以上人民政府发布预警，应当根据可能发生的突发公共卫生事件的性质、可能造成的危害，采取下列一项或者多项措施")
    (prerequisites := ["发布预警"])

@[legal_model] def art36Para1ItemsModel : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 36 "1"
    "县级以上人民政府发布预警，应当根据可能发生的突发公共卫生事件的性质、可能造成的危害，采取下列一项或者多项措施：\n（一）启动应急预案；\n（二）组织有关部门、疾病预防控制机构和专家对事态发展进行监测、分析，研判突发公共卫生事件发生的可能性、影响范围、危害和级别；\n（三）责令医疗卫生机构做好应对突发公共卫生事件的准备，责令卫生应急队伍进入待命状态；\n（四）准备临时应急处置场所，调集应急处置所需的设备、物资、交通工具；\n（五）向社会发布突发公共卫生事件预测信息以及避免或者减轻危害的建议，公布咨询或者求助电话等联络方式和渠道；\n（六）疏散、转移并妥善安置易受突发公共卫生事件危害的人员，关闭可能发生突发公共卫生事件的公共场所或者采取限制人员聚集的措施；\n（七）法律、法规、规章规定的其他必要的防范性、保护性措施。").literalModel
    "第 36 条第 1 款七项列明预警期间可采取的防范性与保护性措施。"
    "核对第 36 条第 1 款全部七项全文。"
    [.art36Item1StartPlan, .art36Item2MonitorAssess, .art36Item3MedicalStandby,
     .art36Item4PrepareSupplies, .art36Item5PublicForecast, .art36Item6EvacuateClose,
     .art36Item7OtherPreventive]
@[legal_model] def art36Para1ItemsMap : LegalModel.EnumerationMapping art36Para1ItemsModel :=
  art36Para1ItemsModel.mapAtoms [
    ("（一）启动应急预案", .art36Item1StartPlan),
    ("（二）组织有关部门、疾病预防控制机构和专家对事态发展进行监测、分析，研判突发公共卫生事件发生的可能性、影响范围、危害和级别", .art36Item2MonitorAssess),
    ("（三）责令医疗卫生机构做好应对突发公共卫生事件的准备，责令卫生应急队伍进入待命状态", .art36Item3MedicalStandby),
    ("（四）准备临时应急处置场所，调集应急处置所需的设备、物资、交通工具", .art36Item4PrepareSupplies),
    ("（五）向社会发布突发公共卫生事件预测信息以及避免或者减轻危害的建议，公布咨询或者求助电话等联络方式和渠道", .art36Item5PublicForecast),
    ("（六）疏散、转移并妥善安置易受突发公共卫生事件危害的人员，关闭可能发生突发公共卫生事件的公共场所或者采取限制人员聚集的措施", .art36Item6EvacuateClose),
    ("（七）法律、法规、规章规定的其他必要的防范性、保护性措施", .art36Item7OtherPreventive)
  ]

@[legal_model] def art36Para2Model : LegalModel (List ResponseClause) :=
  warning.reading.source.literalModel
    "县级以上人民政府适时调整预警措施、风险消除后及时解除预警、事件发生后立即启动应急响应。"
    "仅核对第 36 条第 2 款。"
    [.art36Para2AdjustLiftLaunch]
@[legal_model] def art36Para2Map : LegalModel.EnumerationMapping art36Para2Model :=
  art36Para2Model.mapSingleExplicit
    "县级以上人民政府应当根据事态发展，适时调整预警措施；发生突发公共卫生事件的风险消除后，应当及时宣布解除预警，并解除已经采取的预警措施；发生突发公共卫生事件的，应当立即启动应急响应"
    [.art36Para2AdjustLiftLaunch]
@[norm_projection] def art36Para2Projection : LegalModel.EnumerationProjection art36Para2Model :=
  art36Para2Map.statement .duty "县级以上人民政府"
    (decode := art36Para2Map.decodeExact
      "根据事态发展，适时调整预警措施；发生突发公共卫生事件的风险消除后，应当及时宣布解除预警，并解除已经采取的预警措施；发生突发公共卫生事件的，应当立即启动应急响应"
      "县级以上人民政府应当根据事态发展，适时调整预警措施；发生突发公共卫生事件的风险消除后，应当及时宣布解除预警，并解除已经采取的预警措施；发生突发公共卫生事件的，应当立即启动应急响应")
    (proceduralTiming := some "适时；及时；立即")

@[legal_model] def art38Para1CdcModel : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 38 "1"
    "疾病预防控制机构发现发生突发公共卫生事件的，向同级卫生健康主管部门、疾病预防控制部门报告时应当同时提出启动应急响应的建议。").literalModel
    "疾控机构发现发生事件时向同级卫生健康与疾控部门报告并同时提出启动应急响应建议。"
    "仅核对第 38 条第 1 款第 1 句。"
    [.art38Para1CdcRecommend]
@[legal_model] def art38Para1CdcMap : LegalModel.EnumerationMapping art38Para1CdcModel :=
  art38Para1CdcModel.mapSingleExplicit
    "疾病预防控制机构发现发生突发公共卫生事件的，向同级卫生健康主管部门、疾病预防控制部门报告时应当同时提出启动应急响应的建议"
    [.art38Para1CdcRecommend]
@[norm_projection] def art38Para1CdcProjection : LegalModel.EnumerationProjection art38Para1CdcModel :=
  art38Para1CdcMap.statement .duty "疾病预防控制机构"
    (decode := art38Para1CdcMap.decodeExact
      "向同级卫生健康主管部门、疾病预防控制部门报告时应当同时提出启动应急响应的建议"
      "疾病预防控制机构发现发生突发公共卫生事件的，向同级卫生健康主管部门、疾病预防控制部门报告时应当同时提出启动应急响应的建议")
    (prerequisites := ["发现发生突发公共卫生事件"])

@[legal_model] def art38Para1DeptModel : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 38 "1"
    "卫生健康主管部门、疾病预防控制部门收到建议后，应当立即组织专家进行分析研判，并报告本级人民政府。").literalModel
    "卫生健康主管部门与疾控部门收到建议后立即组织专家研判并报告本级人民政府。"
    "仅核对第 38 条第 1 款第 2 句。"
    [.art38Para1HealthDeptReport]
@[legal_model] def art38Para1DeptMap : LegalModel.EnumerationMapping art38Para1DeptModel :=
  art38Para1DeptModel.mapSingleExplicit
    "卫生健康主管部门、疾病预防控制部门收到建议后，应当立即组织专家进行分析研判，并报告本级人民政府"
    [.art38Para1HealthDeptReport]
@[norm_projection] def art38Para1DeptProjection : LegalModel.EnumerationProjection art38Para1DeptModel :=
  art38Para1DeptMap.statement .duty "卫生健康主管部门、疾病预防控制部门"
    (decode := art38Para1DeptMap.decodeExact
      "收到建议后应当立即组织专家进行分析研判，并报告本级人民政府"
      "卫生健康主管部门、疾病预防控制部门收到建议后，应当立即组织专家进行分析研判，并报告本级人民政府")
    (prerequisites := ["收到疾病预防控制机构提出的启动应急响应建议"])
    (proceduralTiming := some "立即")

@[legal_model] def art38Para1GovModel : LegalModel (List ResponseClause) :=
  launch.reading.source.literalModel
    "人民政府收到报告后立即决定启动应急响应、发布公告、报告上一级政府并通报同级政府。"
    "仅核对第 38 条第 1 款第 3 句。"
    [.art38Para1GovLaunch]
@[legal_model] def art38Para1GovMap : LegalModel.EnumerationMapping art38Para1GovModel :=
  art38Para1GovModel.mapSingleExplicit
    "人民政府应当立即决定启动应急响应、向社会发布公告，同时报告上一级人民政府，必要时可以越级上报，并通报可能受到影响地区的同级人民政府"
    [.art38Para1GovLaunch]
@[norm_projection] def art38Para1GovProjection : LegalModel.EnumerationProjection art38Para1GovModel :=
  art38Para1GovMap.statement .duty "人民政府"
    (decode := art38Para1GovMap.decodeExact
      "立即决定启动应急响应、向社会发布公告，同时报告上一级人民政府，必要时可以越级上报，并通报可能受到影响地区的同级人民政府"
      "人民政府应当立即决定启动应急响应、向社会发布公告，同时报告上一级人民政府，必要时可以越级上报，并通报可能受到影响地区的同级人民政府")
    (prerequisites := ["收到卫生健康主管部门、疾病预防控制部门的报告"])
    (proceduralTiming := some "立即")

@[legal_model] def art39Para1PlanModel : LegalModel (List ResponseClause) :=
  plan.reading.source.literalModel
    "县级以上人民政府启动应急响应须组织有关部门按应急预案处置。"
    "仅核对第 39 条第 1 款第 1 句。"
    [.art39Para1PlanExecution]
@[legal_model] def art39Para1PlanMap : LegalModel.EnumerationMapping art39Para1PlanModel :=
  art39Para1PlanModel.mapSingleExplicit
    "县级以上人民政府启动应急响应，应当组织有关部门按照突发公共卫生事件应急预案进行处置"
    [.art39Para1PlanExecution]
@[norm_projection] def art39Para1PlanProjection : LegalModel.EnumerationProjection art39Para1PlanModel :=
  art39Para1PlanMap.statement .duty "县级以上人民政府"
    (decode := art39Para1PlanMap.decodeExact
      "组织有关部门按照突发公共卫生事件应急预案进行处置"
      "县级以上人民政府启动应急响应，应当组织有关部门按照突发公共卫生事件应急预案进行处置")
    (prerequisites := ["启动应急响应"])

@[legal_model] def art39Para1StemModel : LegalModel (List ResponseClause) :=
  measureCheck.reading.source.literalModel
    "县级以上人民政府处置突发公共卫生事件可在一定范围内采取一项或多项应急处置措施。"
    "仅核对第 39 条第 1 款第 2 句统领句。"
    [.art39Para1DisposalMeasuresStem]
@[legal_model] def art39Para1StemMap : LegalModel.EnumerationMapping art39Para1StemModel :=
  art39Para1StemModel.mapSingleExplicit
    "县级以上人民政府处置突发公共卫生事件，可以在一定范围内采取下列一项或者多项应急处置措施"
    [.art39Para1DisposalMeasuresStem]
@[norm_projection] def art39Para1StemProjection : LegalModel.EnumerationProjection art39Para1StemModel :=
  art39Para1StemMap.statement .authority "县级以上人民政府"
    (decode := art39Para1StemMap.decodeExact
      "在一定范围内采取一项或者多项应急处置措施（包括医疗救治、控制风险源、疏散转移人员、人员排查、限制聚集、停工停业停课、调集队伍、启用场所调用物资、其他必要措施）"
      "县级以上人民政府处置突发公共卫生事件，可以在一定范围内采取下列一项或者多项应急处置措施")
    (prerequisites := ["处置突发公共卫生事件"])
    (territorialScope := some "一定范围内")

@[legal_model] def art39Para1ItemsModel : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 39 "1"
    "县级以上人民政府启动应急响应，应当组织有关部门按照突发公共卫生事件应急预案进行处置。县级以上人民政府处置突发公共卫生事件，可以在一定范围内采取下列一项或者多项应急处置措施：\n（一）组织开展医疗救治；\n（二）控制风险源，封闭或者封存被污染的公共饮用水源、物品，封闭可能造成危害扩散的场所；\n（三）疏散、转移并妥善安置易受突发公共卫生事件危害的人员；\n（四）实施人员排查、健康监测、医学观察、预防性服药；\n（五）限制或者停止人员聚集的活动；\n（六）停工、停业、停课；\n（七）调集卫生应急队伍和其他参与突发公共卫生事件应急处置的人员；\n（八）启用临时应急处置场所，调用应急处置所需的设备、物资、交通工具；\n（九）为控制、减轻和消除突发公共卫生事件的危害需要依法采取的其他必要措施。").literalModel
    "第 39 条第 1 款九项列明县级以上人民政府可采取的应急处置措施。"
    "核对第 39 条第 1 款全部九项全文。"
    [.art39Item1MedicalTreatment, .art39Item2ControlRiskSource, .art39Item3EvacuateVulnerable,
     .art39Item4ScreeningObs, .art39Item5RestrictGathering, .art39Item6SuspendWorkBizSchool,
     .art39Item7MobilizeTeams, .art39Item8ActivateSitesSupplies, .art39Item9OtherNecessary]
@[legal_model] def art39Para1ItemsMap : LegalModel.EnumerationMapping art39Para1ItemsModel :=
  art39Para1ItemsModel.mapAtoms [
    ("（一）组织开展医疗救治", .art39Item1MedicalTreatment),
    ("（二）控制风险源，封闭或者封存被污染的公共饮用水源、物品，封闭可能造成危害扩散的场所", .art39Item2ControlRiskSource),
    ("（三）疏散、转移并妥善安置易受突发公共卫生事件危害的人员", .art39Item3EvacuateVulnerable),
    ("（四）实施人员排查、健康监测、医学观察、预防性服药", .art39Item4ScreeningObs),
    ("（五）限制或者停止人员聚集的活动", .art39Item5RestrictGathering),
    ("（六）停工、停业、停课", .art39Item6SuspendWorkBizSchool),
    ("（七）调集卫生应急队伍和其他参与突发公共卫生事件应急处置的人员", .art39Item7MobilizeTeams),
    ("（八）启用临时应急处置场所，调用应急处置所需的设备、物资、交通工具", .art39Item8ActivateSitesSupplies),
    ("（九）为控制、减轻和消除突发公共卫生事件的危害需要依法采取的其他必要措施", .art39Item9OtherNecessary)
  ]

@[legal_model] def art40Para1ReleaseModel : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 40 "1"
    "县级以上人民政府应当及时发布突发公共卫生事件事态发展、应急处置工作进展等信息。").literalModel
    "县级以上人民政府及时发布事态发展与应急处置工作进展等信息。"
    "仅核对第 40 条第 1 款第 1 句。"
    [.art40Para1InfoRelease]
@[legal_model] def art40Para1ReleaseMap : LegalModel.EnumerationMapping art40Para1ReleaseModel :=
  art40Para1ReleaseModel.mapSingleExplicit "县级以上人民政府应当及时发布突发公共卫生事件事态发展、应急处置工作进展等信息" [.art40Para1InfoRelease]
@[norm_projection] def art40Para1ReleaseProjection : LegalModel.EnumerationProjection art40Para1ReleaseModel :=
  art40Para1ReleaseMap.statement .duty "县级以上人民政府"
    (decode := art40Para1ReleaseMap.decodeExact
      "及时发布突发公共卫生事件事态发展、应急处置工作进展等信息"
      "县级以上人民政府应当及时发布突发公共卫生事件事态发展、应急处置工作进展等信息")
    (proceduralTiming := some "及时")

@[legal_model] def art40Para1ClarifyModel : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 40 "1"
    "发现影响或者可能影响社会稳定、扰乱社会和经济管理秩序的虚假或者不完整信息的，应当及时发布准确的信息予以澄清。").literalModel
    "发现影响社会稳定或秩序的虚假或不完整信息时须及时发布准确信息澄清。"
    "仅核对第 40 条第 1 款第 2 句。"
    [.art40Para1ClarifyFalseInfo]
@[legal_model] def art40Para1ClarifyMap : LegalModel.EnumerationMapping art40Para1ClarifyModel :=
  art40Para1ClarifyModel.mapSingleExplicit
    "发现影响或者可能影响社会稳定、扰乱社会和经济管理秩序的虚假或者不完整信息的，应当及时发布准确的信息予以澄清"
    [.art40Para1ClarifyFalseInfo]
@[norm_projection] def art40Para1ClarifyProjection : LegalModel.EnumerationProjection art40Para1ClarifyModel :=
  art40Para1ClarifyMap.statement .duty "县级以上人民政府"
    (decode := art40Para1ClarifyMap.decodeExact
      "及时发布准确的信息予以澄清"
      "发现影响或者可能影响社会稳定、扰乱社会和经济管理秩序的虚假或者不完整信息的，应当及时发布准确的信息予以澄清")
    (prerequisites := ["发现影响或者可能影响社会稳定、扰乱社会和经济管理秩序的虚假或者不完整信息"])
    (proceduralTiming := some "及时")

@[legal_model] def art40Para2MeasureModel : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 40 "2"
    "县级以上人民政府采取应急处置措施，应当发布公告，明确措施的具体内容和实施范围，并进行必要的解释说明；").literalModel
    "采取应急处置措施须发布公告明确具体内容实施范围并作必要解释说明。"
    "仅核对第 40 条第 2 款第 1 分句。"
    [.art40Para2MeasureNotice]
@[legal_model] def art40Para2MeasureMap : LegalModel.EnumerationMapping art40Para2MeasureModel :=
  art40Para2MeasureModel.mapSingleExplicit
    "县级以上人民政府采取应急处置措施，应当发布公告，明确措施的具体内容和实施范围，并进行必要的解释说明"
    [.art40Para2MeasureNotice]
@[norm_projection] def art40Para2MeasureProjection : LegalModel.EnumerationProjection art40Para2MeasureModel :=
  art40Para2MeasureMap.statement .duty "县级以上人民政府"
    (decode := art40Para2MeasureMap.decodeExact
      "发布公告，明确措施的具体内容和实施范围，并进行必要的解释说明"
      "县级以上人民政府采取应急处置措施，应当发布公告，明确措施的具体内容和实施范围，并进行必要的解释说明")
    (prerequisites := ["采取应急处置措施"])

@[legal_model] def art40Para2DurationModel : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 40 "2"
    "可以确定措施实施期限的，应当同时公告实施期限；").literalModel
    "可以确定措施实施期限的应当同时公告实施期限。"
    "仅核对第 40 条第 2 款第 2 分句。"
    [.art40Para2DurationNotice]
@[legal_model] def art40Para2DurationMap : LegalModel.EnumerationMapping art40Para2DurationModel :=
  art40Para2DurationModel.mapSingleExplicit "可以确定措施实施期限的，应当同时公告实施期限" [.art40Para2DurationNotice]
@[norm_projection] def art40Para2DurationProjection : LegalModel.EnumerationProjection art40Para2DurationModel :=
  art40Para2DurationMap.statement .duty "县级以上人民政府"
    (decode := art40Para2DurationMap.decodeExact
      "同时公告实施期限"
      "可以确定措施实施期限的，应当同时公告实施期限")
    (prerequisites := ["可以确定措施实施期限"])

@[legal_model] def art40Para2LiftModel : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 40 "2"
    "解除措施的，应当发布公告。").literalModel
    "解除应急处置措施的应当发布公告。"
    "仅核对第 40 条第 2 款第 3 分句。"
    [.art40Para2LiftNotice]
@[legal_model] def art40Para2LiftMap : LegalModel.EnumerationMapping art40Para2LiftModel :=
  art40Para2LiftModel.mapSingleExplicit "解除措施的，应当发布公告" [.art40Para2LiftNotice]
@[norm_projection] def art40Para2LiftProjection : LegalModel.EnumerationProjection art40Para2LiftModel :=
  art40Para2LiftMap.statement .duty "县级以上人民政府"
    (decode := art40Para2LiftMap.decodeExact
      "发布公告"
      "解除措施的，应当发布公告")
    (prerequisites := ["解除措施"])

@[legal_model] def art46Para1Model : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 46 "1"
    "突发公共卫生事件应急处置期间，县级以上地方人民政府应当采取措施维持社会基本运行，保障食品、饮用水等基本生活必需品的供应，提供基本医疗服务；对未成年人、老年人、残疾人、孕产期和哺乳期的妇女以及需要及时救治的伤病人员等群体给予特殊照顾和安排，并确保相关人员获得医疗救治。").literalModel
    "应急处置期间县级以上地方人民政府保障基本生活必需品供应、基本医疗服务及特殊群体照顾救治。"
    "仅核对第 46 条第 1 款全文。"
    [.art46Para1BasicCareAndSpecialGroups]
@[legal_model] def art46Para1Map : LegalModel.EnumerationMapping art46Para1Model :=
  art46Para1Model.mapSingleExplicit
    "突发公共卫生事件应急处置期间，县级以上地方人民政府应当采取措施维持社会基本运行，保障食品、饮用水等基本生活必需品的供应，提供基本医疗服务；对未成年人、老年人、残疾人、孕产期和哺乳期的妇女以及需要及时救治的伤病人员等群体给予特殊照顾和安排，并确保相关人员获得医疗救治"
    [.art46Para1BasicCareAndSpecialGroups]
@[norm_projection] def art46Para1Projection : LegalModel.EnumerationProjection art46Para1Model :=
  art46Para1Map.statement .duty "县级以上地方人民政府"
    (decode := art46Para1Map.decodeExact
      "采取措施维持社会基本运行，保障食品、饮用水等基本生活必需品的供应，提供基本医疗服务；对未成年人、老年人、残疾人、孕产期和哺乳期的妇女以及需要及时救治的伤病人员等群体给予特殊照顾和安排，并确保相关人员获得医疗救治"
      "突发公共卫生事件应急处置期间，县级以上地方人民政府应当采取措施维持社会基本运行，保障食品、饮用水等基本生活必需品的供应，提供基本医疗服务；对未成年人、老年人、残疾人、孕产期和哺乳期的妇女以及需要及时救治的伤病人员等群体给予特殊照顾和安排，并确保相关人员获得医疗救治")
    (prerequisites := ["突发公共卫生事件应急处置期间"])

@[legal_model] def art46Para2HelpModel : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 46 "2"
    "县级以上地方人民政府应当公布求助电话等渠道，畅通求助途径，及时向有需求的人员提供帮助。").literalModel
    "县级以上地方人民政府公布求助电话等渠道并及时向有需求人员提供帮助。"
    "仅核对第 46 条第 2 款第 1 句。"
    [.art46Para2HotlineHelp]
@[legal_model] def art46Para2HelpMap : LegalModel.EnumerationMapping art46Para2HelpModel :=
  art46Para2HelpModel.mapSingleExplicit "县级以上地方人民政府应当公布求助电话等渠道，畅通求助途径，及时向有需求的人员提供帮助" [.art46Para2HotlineHelp]
@[norm_projection] def art46Para2HelpProjection : LegalModel.EnumerationProjection art46Para2HelpModel :=
  art46Para2HelpMap.statement .duty "县级以上地方人民政府"
    (decode := art46Para2HelpMap.decodeExact
      "公布求助电话等渠道，畅通求助途径，及时向有需求的人员提供帮助"
      "县级以上地方人民政府应当公布求助电话等渠道，畅通求助途径，及时向有需求的人员提供帮助")
    (proceduralTiming := some "及时")

@[legal_model] def art46Para2AccessModel : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 46 "2"
    "县级以上地方人民政府发布信息时，条件具备的同步采取无障碍信息交流方式。").literalModel
    "县级以上地方人民政府发布信息时条件具备的同步采取无障碍信息交流方式。"
    "仅核对第 46 条第 2 款第 2 句。"
    [.art46Para2AccessibleInfo]
@[legal_model] def art46Para2AccessMap : LegalModel.EnumerationMapping art46Para2AccessModel :=
  art46Para2AccessModel.mapSingleExplicit "县级以上地方人民政府发布信息时，条件具备的同步采取无障碍信息交流方式" [.art46Para2AccessibleInfo]
@[norm_projection] def art46Para2AccessProjection : LegalModel.EnumerationProjection art46Para2AccessModel :=
  art46Para2AccessMap.statement .duty "县级以上地方人民政府"
    (decode := art46Para2AccessMap.decodeExact
      "同步采取无障碍信息交流方式"
      "县级以上地方人民政府发布信息时，条件具备的同步采取无障碍信息交流方式")
    (prerequisites := ["发布信息时", "条件具备"])

@[legal_model] def art46Para3SupportModel : LegalModel (List ResponseClause) :=
  pay.reading.source.literalModel
    "依法采取停工、停业措施期间用人单位可按规定享受有关帮扶政策。"
    "仅核对第 46 条第 3 款帮扶政策许可。"
    [.art46Para3EmployerSupport]
@[legal_model] def art46Para3SupportMap : LegalModel.EnumerationMapping art46Para3SupportModel :=
  art46Para3SupportModel.mapSingleExplicit
    "突发公共卫生事件发生后，人民政府依法采取停工、停业措施期间，用人单位可以按照规定享受有关帮扶政策，并应当按照规定支付劳动者工资、发放生活费"
    [.art46Para3EmployerSupport]
@[norm_projection] def art46Para3SupportProjection : LegalModel.EnumerationProjection art46Para3SupportModel :=
  art46Para3SupportMap.statement .permission "用人单位"
    (decode := art46Para3SupportMap.decodeExact
      "按照规定享受有关帮扶政策"
      "突发公共卫生事件发生后，人民政府依法采取停工、停业措施期间，用人单位可以按照规定享受有关帮扶政策，并应当按照规定支付劳动者工资、发放生活费")
    (prerequisites := ["突发公共卫生事件发生后", "人民政府依法采取停工、停业措施期间"])

@[legal_model] def art46Para3WageModel : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 46 "3"
    "并应当按照规定支付劳动者工资、发放生活费。").literalModel
    "依法采取停工、停业措施期间用人单位应当按规定支付劳动者工资、发放生活费。"
    "仅核对第 46 条第 3 款支付工资与生活费义务。"
    [.art46Para3EmployerWageDuty]
@[legal_model] def art46Para3WageMap : LegalModel.EnumerationMapping art46Para3WageModel :=
  art46Para3WageModel.mapSingleExplicit "并应当按照规定支付劳动者工资、发放生活费" [.art46Para3EmployerWageDuty]
@[norm_projection] def art46Para3WageProjection : LegalModel.EnumerationProjection art46Para3WageModel :=
  art46Para3WageMap.statement .duty "用人单位"
    (decode := art46Para3WageMap.decodeExact
      "按照规定支付劳动者工资、发放生活费"
      "并应当按照规定支付劳动者工资、发放生活费")
    (prerequisites := ["突发公共卫生事件发生后", "人民政府依法采取停工、停业措施期间"])

@[legal_model] def art49Para1AdjModel : LegalModel (List ResponseClause) :=
  adjustment.reading.source.literalModel
    "县级以上人民政府及时组织专家研判并根据研判结果调整响应级别和处置措施。"
    "仅核对第 49 条第 1 款第 1 分句。"
    [.art49Para1ExpertAdjustment]
@[legal_model] def art49Para1AdjMap : LegalModel.EnumerationMapping art49Para1AdjModel :=
  art49Para1AdjModel.mapSingleExplicit
    "县级以上人民政府应当及时组织专家对突发公共卫生事件事态发展进行分析研判，并根据研判结果调整应急响应的级别和应急处置措施"
    [.art49Para1ExpertAdjustment]
@[norm_projection] def art49Para1AdjProjection : LegalModel.EnumerationProjection art49Para1AdjModel :=
  art49Para1AdjMap.statement .duty "县级以上人民政府"
    (decode := art49Para1AdjMap.decodeExact
      "及时组织专家对突发公共卫生事件事态发展进行分析研判，并根据研判结果调整应急响应的级别和应急处置措施"
      "县级以上人民政府应当及时组织专家对突发公共卫生事件事态发展进行分析研判，并根据研判结果调整应急响应的级别和应急处置措施")
    (prerequisites := ["突发公共卫生事件发生期间"])
    (proceduralTiming := some "及时")

@[legal_model] def art49Para1LiftModel : LegalModel (List ResponseClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 49 "1"
    "突发公共卫生事件得到有效控制后，应当及时宣布解除应急响应，停止执行依法采取的应急处置措施。").literalModel
    "突发公共卫生事件得到有效控制后及时宣布解除应急响应并停止执行应急处置措施。"
    "仅核对第 49 条第 1 款第 2 分句。"
    [.art49Para1LiftResponse]
@[legal_model] def art49Para1LiftMap : LegalModel.EnumerationMapping art49Para1LiftModel :=
  art49Para1LiftModel.mapSingleExplicit "突发公共卫生事件得到有效控制后，应当及时宣布解除应急响应，停止执行依法采取的应急处置措施" [.art49Para1LiftResponse]
@[norm_projection] def art49Para1LiftProjection : LegalModel.EnumerationProjection art49Para1LiftModel :=
  art49Para1LiftMap.statement .duty "县级以上人民政府"
    (decode := art49Para1LiftMap.decodeExact
      "及时宣布解除应急响应，停止执行依法采取的应急处置措施"
      "突发公共卫生事件得到有效控制后，应当及时宣布解除应急响应，停止执行依法采取的应急处置措施")
    (prerequisites := ["突发公共卫生事件得到有效控制后"])
    (proceduralTiming := some "及时")

end CnLaw.Semantics.PublicHealthEmergency.Response
