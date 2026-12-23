import CnLaw.Semantics.Administrative.EmergencyResponse.FalseInformation
import CnLaw.Kernel.LegalModel.Builders

/-!
# 《中华人民共和国突发事件应对法》预警、响应与征用后果
2024-06-28 修订，2024-11-01 施行。复用同法版别，第2、60、63、64、66、67、72、73、12条。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202609/t20260904_4850732.html

按同一事件、同一事项核对。先查特别规定，再分开判断报告、预警期、实际发生和征用。
各项只给本条的触发条件，主体不明或不符时不作个案结论。
-/

namespace CnLaw.Semantics.EmergencyResponse.Measures
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的通用化简引理"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 按第2条区分自然灾害、事故灾难、公共卫生和社会安全事件。 -/
@[legal_model, legal_non_action] inductive Kind where
  | natural | accident | health | security
  deriving DecidableEq

@[legal_model] def kinds : LegalModel (List Kind) :=
  ⟨{ source := family.source .revised2024 2 "1"
         "自然灾害、事故灾难、公共卫生事件和社会安全事件"
     methods := [.literal]
     conclusion := "保留四类事件，以便区分预警适用范围。"
     scopeNote := "只列类别，突发性、危害和处置需要另核。" },
   [.natural, .accident, .health, .security]⟩

@[legal_model] def kindTerms : LegalModel.EnumerationMapping kinds :=
  { entries := [("自然灾害", [.natural]), ("事故灾难", [.accident]),
                ("公共卫生事件", [.health]), ("社会安全事件", [.security])] }

@[legal_model] def generalRule : LegalModel (Option Kind → FactStatus → FactStatus) :=
  ⟨{ source := family.source .revised2024 2 "3"
         "《中华人民共和国传染病防治法》等有关法律对突发公共卫生事件应对作出规定的，适用其规定。有关法律没有规定的，适用本法。"
     methods := [.literal]
     conclusion := "公共卫生事件逐事项查有关法律，有规定则依其规定，无规定才回到本法。"
     scopeNote := "只判断本款的适用分流，其他类别不受本款特别规定限制。"
     externalFacts := ["事件类别及有关法律是否对该事项作出规定。"] },
   fun kind covered => match kind with
   | none => .undetermined
   | some .health => covered.not
   | some _ => .established⟩

theorem health_priority (k : Kind) (c : FactStatus) :
    generalRule.expected (some k) c = .established ↔ k ≠ .health ∨ c = .negated := by
  cases k <;> cases c <;> decide

/-- 将外部核定的适用范围与主体资格作为判断前提，缺少依据时不推断免责。 -/
@[legal_model] def withinScope (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

@[legal_model] def report : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .revised2024 60 "3"
         "公民、法人或者其他组织发现发生突发事件，或者发现可能发生突发事件的异常情况，应当立即向所在地人民政府、有关主管部门或者指定的专业机构报告。"
     methods := [.literal]
     conclusion := "发现已经发生或发现可能发生的异常情况，任一项即触发立即报告。"
     scopeNote := "只核公民、法人或其他组织的报告触发，不判接报后的处置。"
     externalFacts := ["本款适用且主体适格、发现事件、发现异常。"] },
   fun scope found abnormal => withinScope scope (found.or abnormal)⟩

theorem report_iff (s f a : FactStatus) :
    report.expected s f a = .established ↔
      s = .established ∧ (f = .established ∨ a = .established) := by
  cases s <;> cases f <;> cases a <;> decide

@[legal_model] def transfer : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .revised2024 60 "3"
         "接到报告的单位应当按照规定立即核实处理，对于不属于其职责的，应当立即移送相关单位核实处理。"
     methods := [.literal]
     conclusion := "接报单位在职责外须立即移送相关单位核实处理。"
     scopeNote := "只判移送义务，未确定职责不推定应自行结案。"
     externalFacts := ["本款适用且该单位已接报、事项属于本单位职责。"] },
   fun recipient competent => withinScope recipient competent.not⟩

theorem transfer_boundary (c : FactStatus) :
    transfer.expected .established c = .established ↔ c = .negated := by
  cases c <;> decide

/-- 预警等级与颜色按原文顺序对应，独立于应急响应等级。 -/
@[legal_model, legal_non_action] inductive Level where
  | one | two | three | four
  deriving DecidableEq

@[legal_model, legal_non_action] inductive Color where
  | red | orange | yellow | blue
  deriving DecidableEq

@[legal_model] def signals : LegalModel (List (Level × Color)) :=
  ⟨{ source := family.source .revised2024 63 "2"
         "一级、二级、三级和四级，分别用红色、橙色、黄色和蓝色标示"
     methods := [.literal]
     conclusion := "分别标示确定逐对对应，依原列举顺序排列。"
     scopeNote := "不从颜色推算应急响应级别。" },
   [(.one, .red), (.two, .orange), (.three, .yellow), (.four, .blue)]⟩

@[legal_model] def signalTerms : LegalModel.EnumerationMapping signals :=
  { entries := [("一级、二级、三级和四级，分别用红色、橙色、黄色和蓝色标示",
      [(.one, .red), (.two, .orange), (.three, .yellow), (.four, .blue)])] }

@[legal_model] def warnable : LegalModel (List Kind) :=
  ⟨{ source := family.source .revised2024 63 "2"
         "可以预警的自然灾害、事故灾难和公共卫生事件"
     methods := [.literal]
     conclusion := "三类事件还须具备可以预警的条件。"
     scopeNote := "只列类别，不自动认定可以预警。" },
   [.natural, .accident, .health]⟩

@[legal_model] def warningTerms : LegalModel.EnumerationMapping warnable :=
  { entries := [("自然灾害", [.natural]), ("事故灾难", [.accident]), ("公共卫生事件", [.health])] }

@[legal_model] def grading : LegalModel (Option Kind → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .revised2024 63 "2"
         "可以预警的自然灾害、事故灾难和公共卫生事件的预警级别，按照突发事件发生的紧急程度、发展势态和可能造成的危害程度分为一级、二级、三级和四级，分别用红色、橙色、黄色和蓝色标示，一级为最高级别。"
     methods := [.literal, .systematic]
     supporting := [⟨generalRule.reading.source, .relatedProvision, "先查同一事项是否适用本法。"⟩]
     conclusion := "本法适用、类别在列且可以预警才进入四色分级。"
     scopeNote := "只判分级范围，不判断实际危险程度。"
     externalFacts := ["类别、有关法律有无规定、可预警性。"] },
   fun k covered predictable =>
     withinScope (generalRule.expected k covered)
       (match k with
        | none => .undetermined
        | some x => if x ∈ warnable.expected then predictable else .negated)⟩

theorem grading_scope (k : Kind) (c p : FactStatus) :
    grading.expected (some k) c p = .established ↔
      (k ≠ .health ∨ c = .negated) ∧ k ≠ .security ∧ p = .established := by
  cases k <;> cases c <;> cases p <;> decide

theorem signal_pairs (l : Level) (c : Color) :
    (l, c) ∈ signals.expected ↔
      c = (match l with
        | .one => .red | .two => .orange | .three => .yellow | .four => .blue) := by
  cases l <;> cases c <;> decide

@[legal_model] def issue : LegalModel (Option Kind → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .revised2024 64 "1"
         "可以预警的自然灾害、事故灾难或者公共卫生事件即将发生或者发生的可能性增大时，县级以上地方人民政府应当根据有关法律、行政法规和国务院规定的权限和程序，发布相应级别的警报，决定并宣布有关地区进入预警期，同时向上一级人民政府报告"
     methods := [.literal, .systematic]
     supporting := [⟨grading.reading.source, .relatedProvision, "分级范围。"⟩]
     conclusion := "即将发生或发生可能性增大均触发发布、决定并宣布进入预警期和同时上报。"
     scopeNote := "限县级以上地方人民政府依法定权限程序办理，不判断是否已经发布。"
     externalFacts := ["类别、特别规定、可预警性、主体权限、即将发生、可能性增大。"] },
   fun k c p authority imminent rising =>
     withinScope authority ((grading.expected k c p).and (imminent.or rising))⟩

theorem issue_iff (k : Option Kind) (c p a i r : FactStatus) :
    issue.expected k c p a i r = .established ↔
      a = .established ∧ grading.expected k c p = .established ∧
        (i = .established ∨ r = .established) := by
  change withinScope a _ = _ ↔ _
  cases a <;> simp [withinScope, FactStatus.and_eq_established_iff, either]

/-- 同一地区本轮预警。主体含适用范围和县级以上地方政府资格。
级别未核与警报是否发布分开，适用范围或证据相互冲突时主体项留待核定。 -/
@[legal_model] structure Warning where
  authority : FactStatus
  published : FactStatus
  declared : FactStatus
  level : Option Level

@[legal_model] def ordinary : LegalModel (Warning → FactStatus) :=
  ⟨{ source := family.source .revised2024 66 "1"
         "发布三级、四级警报，宣布进入预警期后，县级以上地方人民政府应当根据即将发生的突发事件的特点和可能造成的危害，采取下列措施："
     methods := [.literal]
     conclusion := "三级、四级均须先有发布和宣布两个事实。"
     scopeNote := "只判第66条直接触发，较高级别另由第67条引入。"
     externalFacts := ["适用主体、警报发布、预警期宣布、实际级别。"] },
   fun w => withinScope w.authority ((w.published.and w.declared).and
     (match w.level with
      | some .three | some .four => .established
      | some _ => .negated
      | none => .undetermined))⟩

@[legal_model] def heightened : LegalModel (Warning → FactStatus) :=
  ⟨{ source := family.source .revised2024 67 "1"
         "发布一级、二级警报，宣布进入预警期后，县级以上地方人民政府除采取本法第六十六条规定的措施外，还应当针对即将发生的突发事件的特点和可能造成的危害，采取下列一项或者多项措施："
     methods := [.literal, .systematic]
     supporting := [⟨ordinary.reading.source, .relatedProvision, "保留第66条措施。"⟩]
     conclusion := "一级、二级在原有措施外还须至少采取一项本条措施。"
     scopeNote := "判追加义务，不指定选哪一项。"
     externalFacts := ["适用主体、警报发布、预警期宣布、实际级别。"] },
   fun w => withinScope w.authority ((w.published.and w.declared).and
     (match w.level with
      | some .one | some .two => .established
      | some _ => .negated
      | none => .undetermined))⟩

@[legal_model] def basic : LegalModel (Warning → FactStatus) :=
  ⟨{ source := family.source .revised2024 67 "1"
         "发布一级、二级警报，宣布进入预警期后，县级以上地方人民政府除采取本法第六十六条规定的措施外"
     methods := [.literal, .systematic]
     supporting := [⟨ordinary.reading.source, .relatedProvision, "直接适用的基础措施。"⟩]
     conclusion := "两组级别穷尽四级，已知依法发布四级体系内的警报时，即使具体级别未核也应保留共同措施。"
     scopeNote := "限本法该四级预警体系，具体措施仍须结合事件特点和可能危害。"
     externalFacts := ["同一预警中的发布及宣布事实。"] },
   fun w => match w.level with
   | some _ => (ordinary.expected w).or (heightened.expected w)
   | none => withinScope w.authority (w.published.and w.declared)⟩

theorem basic_iff (w : Warning) :
    basic.expected w = .established ↔ w.authority = .established ∧
      w.published = .established ∧ w.declared = .established := by
  obtain ⟨a,p,d,l⟩ := w
  cases l with
  | none => cases a <;> cases p <;> cases d <;> decide
  | some l => cases l <;> cases a <;> cases p <;> cases d <;> decide

theorem additional_iff (w : Warning) :
    heightened.expected w = .established ↔ basic.expected w = .established ∧
      (w.level = some .one ∨ w.level = some .two) := by
  rw [basic_iff]
  obtain ⟨a,p,d,l⟩ := w
  cases l with
  | none => cases a <;> cases p <;> cases d <;> decide
  | some l => cases l <;> cases a <;> cases p <;> cases d <;> decide

theorem missing_level (a p d : FactStatus) :
    heightened.expected ⟨a,p,d,none⟩ = withinScope a ((p.and d).and .undetermined) ∧
    basic.expected ⟨a,p,d,none⟩ = withinScope a (p.and d) := by
  exact ⟨rfl, rfl⟩

@[legal_model] def monitoring : LegalModel (Warning → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .revised2024 66 "1.2"
         "（二）责令有关部门、专业机构、监测网点和负有特定职责的人员及时收集、报告有关信息，向社会公布反映突发事件信息的渠道，加强对突发事件发生、发展情况的监测、预报和预警工作；"
     methods := [.literal, .systematic]
     supporting := [⟨basic.reading.source, .relatedProvision, "较高级别继续适用。"⟩,
                    ⟨ordinary.reading.source, .relatedProvision, "基础措施前提。"⟩]
     conclusion := "对已触发的第二项，责令收集报告、公布渠道和加强监测预报预警工作均须落实。"
     scopeNote := "只核本项，三个输入分别代表相应完整分句的履行。"
     externalFacts := ["对全部所列主体下令、公布渠道、加强监测预报预警。"] },
   fun w orders channels watch =>
     withinScope (basic.expected w) ((orders.and channels).and watch)⟩

theorem monitoring_iff (w : Warning) (o c m : FactStatus) :
    monitoring.expected w o c m = .established ↔ basic.expected w = .established ∧
      (o = .established ∧ c = .established) ∧ m = .established := by
  change withinScope (basic.expected w) _ = _ ↔ _
  cases basic.expected w <;> simp [withinScope, FactStatus.and_eq_established_iff]

@[legal_model] def publicForecast : LegalModel (Warning → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .revised2024 66 "1.4"
         "（四）定时向社会发布与公众有关的突发事件预测信息和分析评估结果，并对相关信息的报道工作进行管理；"
     methods := [.literal, .systematic]
     supporting := [⟨basic.reading.source, .relatedProvision, "较高级别继续适用。"⟩,
                    ⟨ordinary.reading.source, .relatedProvision, "基础措施前提。"⟩]
     conclusion := "定时向社会发布预测信息和分析评估结果，还须管理相关报道。"
     scopeNote := "只核与公众有关的本项信息，不判断报道具体内容。"
     externalFacts := ["两类信息是否各自定时向社会发布、报道管理是否落实。"] },
   fun w forecast assessment management =>
     withinScope (basic.expected w) (forecast.and (assessment.and management))⟩

theorem publication_iff (w : Warning) (f a m : FactStatus) :
    publicForecast.expected w f a m = .established ↔ basic.expected w = .established ∧
      f = .established ∧ a = .established ∧ m = .established := by
  change withinScope (basic.expected w) _ = _ ↔ _
  cases basic.expected w <;> simp [withinScope, FactStatus.and_eq_established_iff]

@[legal_model] def additionalMinimum : LegalModel (Warning → Option Nat → FactStatus) :=
  ⟨{ source := family.source .revised2024 67 "1"
         "发布一级、二级警报，宣布进入预警期后，县级以上地方人民政府除采取本法第六十六条规定的措施外，还应当针对即将发生的突发事件的特点和可能造成的危害，采取下列一项或者多项措施："
     methods := [.literal]
     conclusion := "追加措施的数量下限含一，基础措施不计入。"
     scopeNote := "只在追加义务成立时核数量。逐次统计符合本条的措施，非项号。"
     externalFacts := ["按特点和可能危害核实的合格追加措施次数，未核定传空。"] },
   fun w count => withinScope (heightened.expected w)
     (match count with
      | none => .undetermined
      | some n => if 1 ≤ n then .established else .negated)⟩

theorem minimum_iff (w : Warning) (n : Nat) :
    additionalMinimum.expected w (some n) = .established ↔
      heightened.expected w = .established ∧ n ≠ 0 := by
  change withinScope (heightened.expected w) (if 1 ≤ n then .established else .negated) = _ ↔ _
  cases heightened.expected w <;> cases n <;> simp [withinScope]

theorem minimum_edges (w : Warning) (h : heightened.expected w = .established) :
    additionalMinimum.expected w (some 0) = .negated ∧
    additionalMinimum.expected w (some 1) = .established ∧
    additionalMinimum.expected w (some 2) = .established := by
  simp [additionalMinimum, h, withinScope]

theorem missing_count (w : Warning) :
    additionalMinimum.expected w none = .undetermined := by
  change withinScope (heightened.expected w) .undetermined = _
  cases heightened.expected w <;> rfl

/-- 事发后逐政府判断。领导与组织处置可以并存，特别规定按所查事项分别核实。 -/
@[legal_model] structure Response where
  kind : Option Kind
  covered : FactStatus
  occurred : FactStatus
  leads : FactStatus
  organizes : FactStatus

@[legal_model] def activate : LegalModel (Response → FactStatus) :=
  ⟨{ source := family.source .revised2024 72 "1"
         "突发事件发生后，履行统一领导职责或者组织处置突发事件的人民政府应当针对其性质、特点、危害程度和影响范围等，立即启动应急响应，组织有关部门，调动应急救援队伍和社会力量，依照法律、法规、规章和应急预案的规定，采取应急处置措施，并向上级人民政府报告"
     methods := [.literal, .systematic]
     supporting := [⟨generalRule.reading.source, .relatedProvision, "公共卫生事项先查有关法律。"⟩]
     conclusion := "事发后，统一领导与组织处置任一身份即可触发立即启动及报告义务。"
     scopeNote := "限所查人民政府，不要求先发布预警，不判是否实际启动。"
     externalFacts := ["事件类别、特别规定、已发生、统一领导和组织处置职责。"] },
   fun r => withinScope ((generalRule.expected r.kind r.covered).and (r.leads.or r.organizes))
     r.occurred⟩

theorem activation_iff (r : Response) :
    activate.expected r = .established ↔
      (generalRule.expected r.kind r.covered = .established ∧
        (r.leads = .established ∨ r.organizes = .established)) ∧ r.occurred = .established := by
  change withinScope _ _ = _ ↔ _
  simp [withinScope, FactStatus.and_eq_established_iff, either]
  split <;> simp_all

@[legal_model] def disposalKinds : LegalModel (List Kind) :=
  ⟨{ source := family.source .revised2024 73 "1"
         "自然灾害、事故灾难或者公共卫生事件"
     methods := [.literal]
     conclusion := "三类事件发生后适用本条的措施范围，无须可以预警。"
     scopeNote := "仅列类别。" },
   [.natural, .accident, .health]⟩

@[legal_model] def disposalTerms : LegalModel.EnumerationMapping disposalKinds :=
  { entries := [("自然灾害", [.natural]), ("事故灾难", [.accident]), ("公共卫生事件", [.health])] }

@[legal_model] def disposal : LegalModel (Response → FactStatus) :=
  ⟨{ source := family.source .revised2024 73 "1"
         "自然灾害、事故灾难或者公共卫生事件发生后，履行统一领导职责的人民政府应当采取下列一项或者多项应急处置措施："
     methods := [.literal, .systematic]
     supporting := [⟨generalRule.reading.source, .relatedProvision, "公共卫生事项先查有关法律。"⟩]
     conclusion := "统一领导的政府在三类事件发生后负有采取至少一项本条措施的义务。"
     scopeNote := "仅判断该义务的触发，不据此授权具体措施，不判断其他条款的处置义务。"
     externalFacts := ["同一事项适用、类别、已发生与统一领导职责。"] },
   fun r => withinScope ((generalRule.expected r.kind r.covered).and r.leads)
     (match r.kind with
      | none => .undetermined
      | some k => if k ∈ disposalKinds.expected then r.occurred else .negated)⟩

theorem disposal_iff (k : Kind) (c o l g : FactStatus) :
    disposal.expected ⟨some k,c,o,l,g⟩ = .established ↔
      (k ≠ .health ∨ c = .negated) ∧ l = .established ∧ k ≠ .security ∧ o = .established := by
  cases k <;> cases c <;> cases o <;> cases l <;> cases g <;> decide

/-- 单有组织处置职责足以启动响应，却不能替代第73条的统一领导身份。 -/
theorem organizer_only (c : FactStatus) :
    let r : Response := ⟨some .accident,c,.established,.negated,.established⟩
    activate.expected r = .established ∧ disposal.expected r = .undetermined := by
  cases c <;> decide

theorem missing_kind (c p l g o : FactStatus) :
    generalRule.expected none c = .undetermined ∧ grading.expected none c p = .undetermined ∧
    activate.expected ⟨none,c,o,l,g⟩ = .undetermined ∧
    disposal.expected ⟨none,c,o,l,g⟩ = .undetermined := by
  cases l <;> cases g <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- 同一财产。依次输出及时返还触发、公平合理补偿触发、征用后毁损灭失事由。
灭失后能否原物返还另核，第三项只记损失事由，不推算补偿份数。 -/
@[legal_model] def property : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := family.source .revised2024 12 "1"
         "被征用的财产在使用完毕或者突发事件应急处置工作结束后，应当及时返还。财产被征用或者征用后毁损、灭失的，应当给予公平、合理的补偿。"
     methods := [.literal]
     conclusion := "使用完毕或应急处置工作结束任一即触发返还。征用本身足以触发补偿，另查征用后毁损或灭失。"
     scopeNote := "限本条下已核实征用的财产，不判断征用权限、履行可能性、金额或重复给付。"
     externalFacts := ["本条征用事实、使用完毕、应急处置结束、征用后毁损、灭失。"] },
   fun taken finished ended damaged lost =>
     (withinScope taken (finished.or ended), withinScope taken .established,
      withinScope taken (damaged.or lost))⟩

theorem return_iff (t u e d l : FactStatus) :
    (property.expected t u e d l).1 = .established ↔
      t = .established ∧ (u = .established ∨ e = .established) := by
  cases t <;> cases u <;> cases e <;> simp [property, withinScope] <;> decide

example (u e : FactStatus) :
    (property.expected .established u e .negated .negated).2 = (.established, .negated) := by
  rfl

theorem loss_ground (u e d l : FactStatus) :
    (property.expected .established u e d l).2.1 = .established ∧
    ((property.expected .established u e d l).2.2 = .established ↔
      d = .established ∨ l = .established) := by
  cases d <;> cases l <;> simp [property, withinScope] <;> decide

example (u e d l : FactStatus) :
    property.expected .undetermined u e d l = (.undetermined, .undetermined, .undetermined) := by
  rfl

-- 未核定特别规定、仅发现异常、仅发布未宣布、升级后未追加的对照。
example : grading.expected (some .health) .undetermined .established = .undetermined := by decide
example : report.expected .established .negated .established = .established := by decide
example : basic.expected ⟨.established,.established,.negated,some .one⟩ = .negated := by decide
example : additionalMinimum.expected ⟨.established,.established,.established,some .two⟩
    (some 0) = .negated := by decide

-- 固定条款项定位，防止改动法源后仅计算结果仍能通过。
example :
    [kinds.reading, generalRule.reading, report.reading, transfer.reading,
     signals.reading, warnable.reading, grading.reading, issue.reading,
     ordinary.reading, heightened.reading, basic.reading, monitoring.reading,
     publicForecast.reading, additionalMinimum.reading, activate.reading,
     disposalKinds.reading, disposal.reading, property.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(2, "1"), (2, "3"), (60, "3"), (60, "3"), (63, "2"), (63, "2"), (63, "2"),
     (64, "1"), (66, "1"), (67, "1"), (67, "1"), (66, "1.2"), (66, "1.4"),
     (67, "1"), (72, "1"), (73, "1"), (73, "1"), (12, "1")] := by decide


/-! ## NormVerify 逐条原文—规则对照投影（第 2、12、60、63、64、66、67、72、73 条） -/

/-- 第 2、12、60、63、64、66、67、72、73 条逐条机器核验规范项。 -/
@[legal_model, legal_non_action] inductive EmergencyMeasuresNormClause where
  | art2p1r0
  | art2p2r0
  | art2p3r0
  | art12p1r0
  | art12p1r1
  | art60p1r0
  | art60p2r0
  | art60p3r0
  | art60p3r1
  | art63p1r0
  | art63p2r0
  | art63p3r0
  | art64p1r0
  | art64p2r0
  | art64p1TruncSeg0
  | art66p1IntroLead
  | art66p1Intro
  | art66p1i1r0
  | art66p1i2r1
  | art66p1i3r2
  | art66p1i4r3
  | art66p1i5r4
  | art67p1IntroLead
  | art67p1Intro
  | art67p1i1r0
  | art67p1i2r1
  | art67p1i3r2
  | art67p1i4r3
  | art67p1i5r4
  | art67p1i6r5
  | art67p1i7r6
  | art67p1i8r7
  | art72p1r0
  | art72p2r0
  | art72p3r0
  | art73p1r0
  | art73p1i1r1
  | art73p1i2r2
  | art73p1i3r3
  | art73p1i4r4
  | art73p1i5r5
  | art73p1i6r6
  | art73p1i7r7
  | art73p1i8r8
  | art73p1i9r9
  | art73p1i10r10
  | art73p1i11r11
  deriving DecidableEq

-- 第 2 条
@[legal_model] def nvart2p1r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 2 "1" "本法所称突发事件，是指突然发生，造成或者可能造成严重社会危害，需要采取应急处置措施予以应对的自然灾害、事故灾难、公共卫生事件和社会安全事件。").literalModel
    "第 2 条第 1 款/项规范（记录 0）。"
    "仅核对第 2 条第 1 款/项对应规范。"
    [.art2p1r0]

@[legal_model] def nvart2p1r0Mapping : LegalModel.EnumerationMapping nvart2p1r0Model :=
  nvart2p1r0Model.mapSingleExplicit "本法所称突发事件，是指突然发生，造成或者可能造成严重社会危害，需要采取应急处置措施予以应对的自然灾害、事故灾难、公共卫生事件和社会安全事件"
  [.art2p1r0]

@[norm_projection] def nvart2p1r0Projection : LegalModel.EnumerationProjection nvart2p1r0Model :=
  nvart2p1r0Mapping.statement .composition "突发事件"
    (decode := nvart2p1r0Mapping.decodeExact "突然发生，造成或者可能造成严重社会危害，需要采取应急处置措施予以应对的自然灾害、事故灾难、公共卫生事件和社会安全事件" "本法所称突发事件，是指突然发生，造成或者可能造成严重社会危害，需要采取应急处置措施予以应对的自然灾害、事故灾难、公共卫生事件和社会安全事件")

@[legal_model] def nvart2p2r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 2 "2" "突发事件的预防与应急准备、监测与预警、应急处置与救援、事后恢复与重建等应对活动，适用本法。").literalModel
    "第 2 条第 2 款/项规范（记录 0）。"
    "仅核对第 2 条第 2 款/项对应规范。"
    [.art2p2r0]

@[legal_model] def nvart2p2r0Mapping : LegalModel.EnumerationMapping nvart2p2r0Model :=
  nvart2p2r0Model.mapSingleExplicit "突发事件的预防与应急准备、监测与预警、应急处置与救援、事后恢复与重建等应对活动，适用本法" [.art2p2r0]

@[norm_projection] def nvart2p2r0Projection : LegalModel.EnumerationProjection nvart2p2r0Model :=
  nvart2p2r0Mapping.statement .purpose "本法"
    (territorialScope := some "突发事件的预防与应急准备、监测与预警、应急处置与救援、事后恢复与重建等应对活动")

@[legal_model] def nvart2p3r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 2 "3" "《中华人民共和国传染病防治法》等有关法律对突发公共卫生事件应对作出规定的，适用其规定。有关法律没有规定的，适用本法。").literalModel
    "第 2 条第 3 款/项规范（记录 0）。"
    "仅核对第 2 条第 3 款/项对应规范。"
    [.art2p3r0]

@[legal_model] def nvart2p3r0Mapping : LegalModel.EnumerationMapping nvart2p3r0Model :=
  nvart2p3r0Model.mapSingleExplicit "《中华人民共和国传染病防治法》等有关法律对突发公共卫生事件应对作出规定的，适用其规定。有关法律没有规定的，适用本法" [.art2p3r0]

@[norm_projection] def nvart2p3r0Projection : LegalModel.EnumerationProjection nvart2p3r0Model :=
  nvart2p3r0Mapping.statement .other "突发公共卫生事件应对"
    (decode := nvart2p3r0Mapping.decodeExact "《中华人民共和国传染病防治法》等有关法律对突发公共卫生事件应对作出规定的，适用其规定；有关法律没有规定的，适用本法" "《中华人民共和国传染病防治法》等有关法律对突发公共卫生事件应对作出规定的，适用其规定。有关法律没有规定的，适用本法")
    (prerequisites := ["《中华人民共和国传染病防治法》等有关法律对突发公共卫生事件应对作出规定"])
    (territorialScope := some "突发公共卫生事件应对")

-- 第 12 条
@[legal_model] def nvart12p1r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 12 "1" "县级以上人民政府及其部门为应对突发事件的紧急需要，可以征用单位和个人的设备、设施、场地、交通工具等财产。").literalModel
    "第 12 条第 1 款/项规范（记录 0）。"
    "仅核对第 12 条第 1 款/项对应规范。"
    [.art12p1r0]

@[legal_model] def nvart12p1r0Mapping : LegalModel.EnumerationMapping nvart12p1r0Model :=
  nvart12p1r0Model.mapSingleExplicit "县级以上人民政府及其部门为应对突发事件的紧急需要，可以征用单位和个人的设备、设施、场地、交通工具等财产" [.art12p1r0]

@[norm_projection] def nvart12p1r0Projection : LegalModel.EnumerationProjection nvart12p1r0Model :=
  nvart12p1r0Mapping.statement .authority "县级以上人民政府及其部门"
    (decode := nvart12p1r0Mapping.decodeExact "为应对突发事件的紧急需要，可以征用单位和个人的设备、设施、场地、交通工具等财产" "县级以上人民政府及其部门为应对突发事件的紧急需要，可以征用单位和个人的设备、设施、场地、交通工具等财产")
    (prerequisites := ["为应对突发事件的紧急需要"])

@[legal_model] def nvart12p1r1Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 12 "1" "被征用的财产在使用完毕或者突发事件应急处置工作结束后，应当及时返还。财产被征用或者征用后毁损、灭失的，应当给予公平、合理的补偿。").literalModel
    "第 12 条第 1 款/项规范（记录 1）。"
    "仅核对第 12 条第 1 款/项对应规范。"
    [.art12p1r1]

@[legal_model] def nvart12p1r1Mapping : LegalModel.EnumerationMapping nvart12p1r1Model :=
  nvart12p1r1Model.mapSingleExplicit "被征用的财产在使用完毕或者突发事件应急处置工作结束后，应当及时返还。财产被征用或者征用后毁损、灭失的，应当给予公平、合理的补偿" [.art12p1r1]

@[norm_projection] def nvart12p1r1Projection : LegalModel.EnumerationProjection nvart12p1r1Model :=
  nvart12p1r1Mapping.statement .duty "征用机关"
    (decode := nvart12p1r1Mapping.decodeExact "被征用的财产在使用完毕或者突发事件应急处置工作结束后，应当及时返还；财产被征用或者征用后毁损、灭失的，应当给予公平、合理的补偿" "被征用的财产在使用完毕或者突发事件应急处置工作结束后，应当及时返还。财产被征用或者征用后毁损、灭失的，应当给予公平、合理的补偿")
    (prerequisites := ["财产被征用或者征用后毁损、灭失"])
    (proceduralTiming := some "使用完毕或者突发事件应急处置工作结束后")

-- 第 60 条
@[legal_model] def nvart60p1r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 60 "1" "县级以上人民政府及其有关部门、专业机构应当通过多种途径收集突发事件信息。").literalModel
    "第 60 条第 1 款/项规范（记录 0）。"
    "仅核对第 60 条第 1 款/项对应规范。"
    [.art60p1r0]

@[legal_model] def nvart60p1r0Mapping : LegalModel.EnumerationMapping nvart60p1r0Model :=
  nvart60p1r0Model.mapSingleExplicit "县级以上人民政府及其有关部门、专业机构应当通过多种途径收集突发事件信息" [.art60p1r0]

@[norm_projection] def nvart60p1r0Projection : LegalModel.EnumerationProjection nvart60p1r0Model :=
  nvart60p1r0Mapping.statement .duty "县级以上人民政府及其有关部门、专业机构"
    (decode := nvart60p1r0Mapping.decodeExact "通过多种途径收集突发事件信息" "县级以上人民政府及其有关部门、专业机构应当通过多种途径收集突发事件信息")

@[legal_model] def nvart60p2r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 60 "2" "县级人民政府应当在居民委员会、村民委员会和有关单位建立专职或者兼职信息报告员制度。").literalModel
    "第 60 条第 2 款/项规范（记录 0）。"
    "仅核对第 60 条第 2 款/项对应规范。"
    [.art60p2r0]

@[legal_model] def nvart60p2r0Mapping : LegalModel.EnumerationMapping nvart60p2r0Model :=
  nvart60p2r0Model.mapSingleExplicit "县级人民政府应当在居民委员会、村民委员会和有关单位建立专职或者兼职信息报告员制度" [.art60p2r0]

@[norm_projection] def nvart60p2r0Projection : LegalModel.EnumerationProjection nvart60p2r0Model :=
  nvart60p2r0Mapping.statement .duty "县级人民政府"
    (decode := nvart60p2r0Mapping.decodeExact "在居民委员会、村民委员会和有关单位建立专职或者兼职信息报告员制度" "县级人民政府应当在居民委员会、村民委员会和有关单位建立专职或者兼职信息报告员制度")

@[legal_model] def nvart60p3r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 60 "3" "公民、法人或者其他组织发现发生突发事件，或者发现可能发生突发事件的异常情况，应当立即向所在地人民政府、有关主管部门或者指定的专业机构报告。").literalModel
    "第 60 条第 3 款/项规范（记录 0）。"
    "仅核对第 60 条第 3 款/项对应规范。"
    [.art60p3r0]

@[legal_model] def nvart60p3r0Mapping : LegalModel.EnumerationMapping nvart60p3r0Model :=
  nvart60p3r0Model.mapSingleExplicit "公民、法人或者其他组织发现发生突发事件，或者发现可能发生突发事件的异常情况，应当立即向所在地人民政府、有关主管部门或者指定的专业机构报告"
  [.art60p3r0]

@[norm_projection] def nvart60p3r0Projection : LegalModel.EnumerationProjection nvart60p3r0Model :=
  nvart60p3r0Mapping.statement .duty "公民、法人或者其他组织"
    (decode := nvart60p3r0Mapping.decodeExact "立即向所在地人民政府、有关主管部门或者指定的专业机构报告" "公民、法人或者其他组织发现发生突发事件，或者发现可能发生突发事件的异常情况，应当立即向所在地人民政府、有关主管部门或者指定的专业机构报告")
    (prerequisites := ["发现发生突发事件，或者发现可能发生突发事件的异常情况"])
    (proceduralTiming := some "立即")

@[legal_model] def nvart60p3r1Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 60 "3" "接到报告的单位应当按照规定立即核实处理，对于不属于其职责的，应当立即移送相关单位核实处理。").literalModel
    "第 60 条第 3 款/项规范（记录 1）。"
    "仅核对第 60 条第 3 款/项对应规范。"
    [.art60p3r1]

@[legal_model] def nvart60p3r1Mapping : LegalModel.EnumerationMapping nvart60p3r1Model :=
  nvart60p3r1Model.mapSingleExplicit "接到报告的单位应当按照规定立即核实处理，对于不属于其职责的，应当立即移送相关单位核实处理" [.art60p3r1]

@[norm_projection] def nvart60p3r1Projection : LegalModel.EnumerationProjection nvart60p3r1Model :=
  nvart60p3r1Mapping.statement .duty "接到报告的单位"
    (decode := nvart60p3r1Mapping.decodeExact "按照规定立即核实处理，对于不属于其职责的，应当立即移送相关单位核实处理" "接到报告的单位应当按照规定立即核实处理，对于不属于其职责的，应当立即移送相关单位核实处理")
    (proceduralTiming := some "立即")

-- 第 63 条
@[legal_model] def nvart63p1r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 63 "1" "国家建立健全突发事件预警制度。").literalModel
    "第 63 条第 1 款/项规范（记录 0）。"
    "仅核对第 63 条第 1 款/项对应规范。"
    [.art63p1r0]

@[legal_model] def nvart63p1r0Mapping : LegalModel.EnumerationMapping nvart63p1r0Model :=
  nvart63p1r0Model.mapSingleExplicit "国家建立健全突发事件预警制度" [.art63p1r0]

@[norm_projection] def nvart63p1r0Projection : LegalModel.EnumerationProjection nvart63p1r0Model :=
  nvart63p1r0Mapping.statement .other "国家"
    (decode := nvart63p1r0Mapping.decodeExact "建立健全突发事件预警制度" "国家建立健全突发事件预警制度")

@[legal_model] def nvart63p2r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 63 "2" "可以预警的自然灾害、事故灾难和公共卫生事件的预警级别，按照突发事件发生的紧急程度、发展势态和可能造成的危害程度分为一级、二级、三级和四级，分别用红色、橙色、黄色和蓝色标示，一级为最高级别。").literalModel
    "第 63 条第 2 款/项规范（记录 0）。"
    "仅核对第 63 条第 2 款/项对应规范。"
    [.art63p2r0]

@[legal_model] def nvart63p2r0Mapping : LegalModel.EnumerationMapping nvart63p2r0Model :=
  nvart63p2r0Model.mapSingleExplicit "可以预警的自然灾害、事故灾难和公共卫生事件的预警级别，按照突发事件发生的紧急程度、发展势态和可能造成的危害程度分为一级、二级、三级和四级，分别用红色、橙色、黄色和蓝色标示，一级为最高级别"
  [.art63p2r0]

@[norm_projection] def nvart63p2r0Projection : LegalModel.EnumerationProjection nvart63p2r0Model :=
  nvart63p2r0Mapping.statement .composition "可以预警的自然灾害、事故灾难和公共卫生事件"
    (decode := nvart63p2r0Mapping.decodeExact "预警级别分为一级、二级、三级和四级，分别用红色、橙色、黄色和蓝色标示，一级为最高级别" "可以预警的自然灾害、事故灾难和公共卫生事件的预警级别，按照突发事件发生的紧急程度、发展势态和可能造成的危害程度分为一级、二级、三级和四级，分别用红色、橙色、黄色和蓝色标示，一级为最高级别")
    (territorialScope := some "可以预警的自然灾害、事故灾难和公共卫生事件")
    (quantityConstraint := some "一级、二级、三级和四级")

@[legal_model] def nvart63p3r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 63 "3" "预警级别的划分标准由国务院或者国务院确定的部门制定。").literalModel
    "第 63 条第 3 款/项规范（记录 0）。"
    "仅核对第 63 条第 3 款/项对应规范。"
    [.art63p3r0]

@[legal_model] def nvart63p3r0Mapping : LegalModel.EnumerationMapping nvart63p3r0Model :=
  nvart63p3r0Model.mapSingleExplicit "预警级别的划分标准由国务院或者国务院确定的部门制定" [.art63p3r0]

@[norm_projection] def nvart63p3r0Projection : LegalModel.EnumerationProjection nvart63p3r0Model :=
  nvart63p3r0Mapping.statement .authority "国务院或者国务院确定的部门"
    (decode := nvart63p3r0Mapping.decodeExact "制定预警级别的划分标准" "预警级别的划分标准由国务院或者国务院确定的部门制定")

-- 第 64 条
@[legal_model] def nvart64p1r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 64 "1" "县级以上地方人民政府应当根据有关法律、行政法规和国务院规定的权限和程序，发布相应级别的警报，决定并宣布有关地区进入预警期，同时向上一级人民政府报告，必要时可以越级上报；具备条件的，应当进行网络直报或者自动速报；同时向当地驻军和可能受到危害的毗邻或者相关地区的人民政府通报。").literalModel
    "第 64 条第 1 款/项规范（记录 0）。"
    "仅核对第 64 条第 1 款/项对应规范。"
    [.art64p1r0]

@[legal_model] def nvart64p1r0Mapping : LegalModel.EnumerationMapping nvart64p1r0Model :=
  nvart64p1r0Model.mapSingleExplicit "县级以上地方人民政府应当根据有关法律、行政法规和国务院规定的权限和程序，发布相应级别的警报，决定并宣布有关地区进入预警期，同时向上一级人民政府报告，必要时可以越级上报；具备条件的，应当进行网络直报或者自动速报；同时向当地驻军和可能受到危害的毗邻或者相关地区的人民政府通报"
  [.art64p1r0]

@[norm_projection] def nvart64p1r0Projection : LegalModel.EnumerationProjection nvart64p1r0Model :=
  nvart64p1r0Mapping.statement .duty "县级以上地方人民政府"
    (decode := nvart64p1r0Mapping.decodeExact "根据权限和程序发布相应级别的警报，决定并宣布有关地区进入预警期，同时向上一级人民政府报告，必要时可以越级上报；具备条件的，应当进行网络直报或者自动速报；同时向当地驻军和可能受到危害的毗邻或者相关地区的人民政府通报" "县级以上地方人民政府应当根据有关法律、行政法规和国务院规定的权限和程序，发布相应级别的警报，决定并宣布有关地区进入预警期，同时向上一级人民政府报告，必要时可以越级上报；具备条件的，应当进行网络直报或者自动速报；同时向当地驻军和可能受到危害的毗邻或者相关地区的人民政府通报")
    (prerequisites := ["可以预警的自然灾害、事故灾难或者公共卫生事件即将发生或者发生的可能性增大时"])

@[legal_model] def nvart64p2r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 64 "2" "发布警报应当明确预警类别、级别、起始时间、可能影响的范围、警示事项、应当采取的措施、发布单位和发布时间等。").literalModel
    "第 64 条第 2 款/项规范（记录 0）。"
    "仅核对第 64 条第 2 款/项对应规范。"
    [.art64p2r0]

@[legal_model] def nvart64p2r0Mapping : LegalModel.EnumerationMapping nvart64p2r0Model :=
  nvart64p2r0Model.mapSingleExplicit "发布警报应当明确预警类别、级别、起始时间、可能影响的范围、警示事项、应当采取的措施、发布单位和发布时间等" [.art64p2r0]

@[norm_projection] def nvart64p2r0Projection : LegalModel.EnumerationProjection nvart64p2r0Model :=
  nvart64p2r0Mapping.statement .procedure "发布警报的单位"

@[legal_model] def nvart64p1TruncSeg0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 64 "1" "可以预警的自然灾害、事故灾难或者公共卫生事件即将发生或者发生的可能性增大时，").literalModel
    "第 64 条第 1 款上游抽取截断片段的本地完整映射。"
    "仅核对第 64 条第 1 款上游抽取截断正文。"
    [.art64p1TruncSeg0]

@[legal_model] def nvart64p1TruncSeg0Mapping : LegalModel.EnumerationMapping nvart64p1TruncSeg0Model :=
  nvart64p1TruncSeg0Model.mapSingleExplicit "可以预警的自然灾害、事故灾难或者公共卫生事件即将发生或者发生的可能性增大时" [.art64p1TruncSeg0]

-- 第 66 条
@[legal_model] def nvart66p1IntroLeadModel : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 66 "1" "发布三级、四级警报，宣布进入预警期后，").literalModel
    "第 66 条第 1 款统领句前提。"
    "仅核对第 66 条第 1 款统领句前提片段。"
    [.art66p1IntroLead]

@[legal_model] def nvart66p1IntroLeadMapping : LegalModel.EnumerationMapping nvart66p1IntroLeadModel :=
  nvart66p1IntroLeadModel.mapSingleExplicit "发布三级、四级警报，宣布进入预警期后" [.art66p1IntroLead]

@[legal_model] def nvart66p1IntroModel : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 66 "1" "县级以上地方人民政府应当根据即将发生的突发事件的特点和可能造成的危害，采取下列措施：").literalModel
    "第 66 条第 1 款统领句主体与规范类别。"
    "仅核对第 66 条第 1 款统领句。"
    [.art66p1Intro]

@[legal_model] def nvart66p1IntroMapping : LegalModel.EnumerationMapping nvart66p1IntroModel :=
  nvart66p1IntroModel.mapSingleExplicit "县级以上地方人民政府应当根据即将发生的突发事件的特点和可能造成的危害，采取下列措施：" [.art66p1Intro]

@[norm_projection] def nvart66p1IntroProjection : LegalModel.EnumerationProjection nvart66p1IntroModel :=
  nvart66p1IntroMapping.intro .duty "县级以上地方人民政府" "应当根据即将发生的突发事件的特点和可能造成的危害，采取下列措施："

@[legal_model] def nvart66p1i1r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 66 "1.1" "（一）启动应急预案；").literalModel
    "第 66 条第 1.1 款/项规范（记录 0）。"
    "仅核对第 66 条第 1.1 款/项对应规范。"
    [.art66p1i1r0]

@[legal_model] def nvart66p1i1r0Mapping : LegalModel.EnumerationMapping nvart66p1i1r0Model :=
  nvart66p1i1r0Model.mapSingleExplicit "启动应急预案" [.art66p1i1r0]

@[norm_projection] def nvart66p1i1r0Projection : LegalModel.EnumerationProjection nvart66p1i1r0Model :=
  nvart66p1i1r0Mapping.statement .duty "县级以上地方人民政府"
    (prerequisites := ["发布三级、四级警报，宣布进入预警期后"])

@[legal_model] def nvart66p1i2r1Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 66 "1.2" "（二）责令有关部门、专业机构、监测网点和负有特定职责的人员及时收集、报告有关信息，向社会公布反映突发事件信息的渠道，加强对突发事件发生、发展情况的监测、预报和预警工作；").literalModel
    "第 66 条第 1.2 款/项规范（记录 1）。"
    "仅核对第 66 条第 1.2 款/项对应规范。"
    [.art66p1i2r1]

@[legal_model] def nvart66p1i2r1Mapping : LegalModel.EnumerationMapping nvart66p1i2r1Model :=
  nvart66p1i2r1Model.mapSingleExplicit "责令有关部门、专业机构、监测网点和负有特定职责的人员及时收集、报告有关信息，向社会公布反映突发事件信息的渠道，加强对突发事件发生、发展情况的监测、预报和预警工作"
  [.art66p1i2r1]

@[norm_projection] def nvart66p1i2r1Projection : LegalModel.EnumerationProjection nvart66p1i2r1Model :=
  nvart66p1i2r1Mapping.statement .duty "县级以上地方人民政府"
    (prerequisites := ["发布三级、四级警报，宣布进入预警期后"])

@[legal_model] def nvart66p1i3r2Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 66 "1.3" "（三）组织有关部门和机构、专业技术人员、有关专家学者，随时对突发事件信息进行分析评估，预测发生突发事件可能性的大小、影响范围和强度以及可能发生的突发事件的级别；").literalModel
    "第 66 条第 1.3 款/项规范（记录 2）。"
    "仅核对第 66 条第 1.3 款/项对应规范。"
    [.art66p1i3r2]

@[legal_model] def nvart66p1i3r2Mapping : LegalModel.EnumerationMapping nvart66p1i3r2Model :=
  nvart66p1i3r2Model.mapSingleExplicit "组织有关部门和机构、专业技术人员、有关专家学者，随时对突发事件信息进行分析评估，预测发生突发事件可能性的大小、影响范围和强度以及可能发生的突发事件的级别"
  [.art66p1i3r2]

@[norm_projection] def nvart66p1i3r2Projection : LegalModel.EnumerationProjection nvart66p1i3r2Model :=
  nvart66p1i3r2Mapping.statement .duty "县级以上地方人民政府"
    (prerequisites := ["发布三级、四级警报，宣布进入预警期后"])

@[legal_model] def nvart66p1i4r3Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 66 "1.4" "（四）定时向社会发布与公众有关的突发事件预测信息和分析评估结果，并对相关信息的报道工作进行管理；").literalModel
    "第 66 条第 1.4 款/项规范（记录 3）。"
    "仅核对第 66 条第 1.4 款/项对应规范。"
    [.art66p1i4r3]

@[legal_model] def nvart66p1i4r3Mapping : LegalModel.EnumerationMapping nvart66p1i4r3Model :=
  nvart66p1i4r3Model.mapSingleExplicit "定时向社会发布与公众有关的突发事件预测信息和分析评估结果，并对相关信息的报道工作进行管理" [.art66p1i4r3]

@[norm_projection] def nvart66p1i4r3Projection : LegalModel.EnumerationProjection nvart66p1i4r3Model :=
  nvart66p1i4r3Mapping.statement .duty "县级以上地方人民政府"
    (prerequisites := ["发布三级、四级警报，宣布进入预警期后"])

@[legal_model] def nvart66p1i5r4Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 66 "1.5" "（五）及时按照有关规定向社会发布可能受到突发事件危害的警告，宣传避免、减轻危害的常识，公布咨询或者求助电话等联络方式和渠道。").literalModel
    "第 66 条第 1.5 款/项规范（记录 4）。"
    "仅核对第 66 条第 1.5 款/项对应规范。"
    [.art66p1i5r4]

@[legal_model] def nvart66p1i5r4Mapping : LegalModel.EnumerationMapping nvart66p1i5r4Model :=
  nvart66p1i5r4Model.mapSingleExplicit "及时按照有关规定向社会发布可能受到突发事件危害的警告，宣传避免、减轻危害的常识，公布咨询或者求助电话等联络方式和渠道" [.art66p1i5r4]

@[norm_projection] def nvart66p1i5r4Projection : LegalModel.EnumerationProjection nvart66p1i5r4Model :=
  nvart66p1i5r4Mapping.statement .duty "县级以上地方人民政府"
    (prerequisites := ["发布三级、四级警报，宣布进入预警期后"])

-- 第 67 条
@[legal_model] def nvart67p1IntroLeadModel : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 67 "1" "发布一级、二级警报，宣布进入预警期后，").literalModel
    "第 67 条第 1 款统领句前提。"
    "仅核对第 67 条第 1 款统领句前提片段。"
    [.art67p1IntroLead]

@[legal_model] def nvart67p1IntroLeadMapping : LegalModel.EnumerationMapping nvart67p1IntroLeadModel :=
  nvart67p1IntroLeadModel.mapSingleExplicit "发布一级、二级警报，宣布进入预警期后" [.art67p1IntroLead]

@[legal_model] def nvart67p1IntroModel : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 67 "1" "县级以上地方人民政府除采取本法第六十六条规定的措施外，还应当针对即将发生的突发事件的特点和可能造成的危害，采取下列一项或者多项措施：").literalModel
    "第 67 条第 1 款统领句主体与规范类别。"
    "仅核对第 67 条第 1 款统领句。"
    [.art67p1Intro]

@[legal_model] def nvart67p1IntroMapping : LegalModel.EnumerationMapping nvart67p1IntroModel :=
  nvart67p1IntroModel.mapSingleExplicit "县级以上地方人民政府除采取本法第六十六条规定的措施外，还应当针对即将发生的突发事件的特点和可能造成的危害，采取下列一项或者多项措施："
  [.art67p1Intro]

@[norm_projection] def nvart67p1IntroProjection : LegalModel.EnumerationProjection nvart67p1IntroModel :=
  nvart67p1IntroMapping.intro .duty "县级以上地方人民政府" "除采取本法第六十六条规定的措施外，还应当针对即将发生的突发事件的特点和可能造成的危害，采取下列一项或者多项措施："

@[legal_model] def nvart67p1i1r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 67 "1.1" "（一）责令应急救援队伍、负有特定职责的人员进入待命状态，并动员后备人员做好参加应急救援和处置工作的准备；").literalModel
    "第 67 条第 1.1 款/项规范（记录 0）。"
    "仅核对第 67 条第 1.1 款/项对应规范。"
    [.art67p1i1r0]

@[legal_model] def nvart67p1i1r0Mapping : LegalModel.EnumerationMapping nvart67p1i1r0Model :=
  nvart67p1i1r0Model.mapSingleExplicit "责令应急救援队伍、负有特定职责的人员进入待命状态，并动员后备人员做好参加应急救援和处置工作的准备" [.art67p1i1r0]

@[norm_projection] def nvart67p1i1r0Projection : LegalModel.EnumerationProjection nvart67p1i1r0Model :=
  nvart67p1i1r0Mapping.statement .duty "县级以上地方人民政府"
    (prerequisites := ["发布一级、二级警报，宣布进入预警期后"])

@[legal_model] def nvart67p1i2r1Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 67 "1.2" "（二）调集应急救援所需物资、设备、工具，准备应急设施和应急避难、封闭隔离、紧急医疗救治等场所，并确保其处于良好状态、随时可以投入正常使用；").literalModel
    "第 67 条第 1.2 款/项规范（记录 1）。"
    "仅核对第 67 条第 1.2 款/项对应规范。"
    [.art67p1i2r1]

@[legal_model] def nvart67p1i2r1Mapping : LegalModel.EnumerationMapping nvart67p1i2r1Model :=
  nvart67p1i2r1Model.mapSingleExplicit "调集应急救援所需物资、设备、工具，准备应急设施和应急避难、封闭隔离、紧急医疗救治等场所，并确保其处于良好状态、随时可以投入正常使用"
  [.art67p1i2r1]

@[norm_projection] def nvart67p1i2r1Projection : LegalModel.EnumerationProjection nvart67p1i2r1Model :=
  nvart67p1i2r1Mapping.statement .duty "县级以上地方人民政府"
    (prerequisites := ["发布一级、二级警报，宣布进入预警期后"])

@[legal_model] def nvart67p1i3r2Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 67 "1.3" "（三）加强对重点单位、重要部位和重要基础设施的安全保卫，维护社会治安秩序；").literalModel
    "第 67 条第 1.3 款/项规范（记录 2）。"
    "仅核对第 67 条第 1.3 款/项对应规范。"
    [.art67p1i3r2]

@[legal_model] def nvart67p1i3r2Mapping : LegalModel.EnumerationMapping nvart67p1i3r2Model :=
  nvart67p1i3r2Model.mapSingleExplicit "加强对重点单位、重要部位和重要基础设施的安全保卫，维护社会治安秩序" [.art67p1i3r2]

@[norm_projection] def nvart67p1i3r2Projection : LegalModel.EnumerationProjection nvart67p1i3r2Model :=
  nvart67p1i3r2Mapping.statement .duty "县级以上地方人民政府"
    (prerequisites := ["发布一级、二级警报，宣布进入预警期后"])

@[legal_model] def nvart67p1i4r3Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 67 "1.4" "（四）采取必要措施，确保交通、通信、供水、排水、供电、供气、供热、医疗卫生、广播电视、气象等公共设施的安全和正常运行；").literalModel
    "第 67 条第 1.4 款/项规范（记录 3）。"
    "仅核对第 67 条第 1.4 款/项对应规范。"
    [.art67p1i4r3]

@[legal_model] def nvart67p1i4r3Mapping : LegalModel.EnumerationMapping nvart67p1i4r3Model :=
  nvart67p1i4r3Model.mapSingleExplicit "采取必要措施，确保交通、通信、供水、排水、供电、供气、供热、医疗卫生、广播电视、气象等公共设施的安全和正常运行" [.art67p1i4r3]

@[norm_projection] def nvart67p1i4r3Projection : LegalModel.EnumerationProjection nvart67p1i4r3Model :=
  nvart67p1i4r3Mapping.statement .duty "县级以上地方人民政府"
    (prerequisites := ["发布一级、二级警报，宣布进入预警期后"])

@[legal_model] def nvart67p1i5r4Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 67 "1.5" "（五）及时向社会发布有关采取特定措施避免或者减轻危害的建议、劝告；").literalModel
    "第 67 条第 1.5 款/项规范（记录 4）。"
    "仅核对第 67 条第 1.5 款/项对应规范。"
    [.art67p1i5r4]

@[legal_model] def nvart67p1i5r4Mapping : LegalModel.EnumerationMapping nvart67p1i5r4Model :=
  nvart67p1i5r4Model.mapSingleExplicit "及时向社会发布有关采取特定措施避免或者减轻危害的建议、劝告" [.art67p1i5r4]

@[norm_projection] def nvart67p1i5r4Projection : LegalModel.EnumerationProjection nvart67p1i5r4Model :=
  nvart67p1i5r4Mapping.statement .duty "县级以上地方人民政府"
    (prerequisites := ["发布一级、二级警报，宣布进入预警期后"])

@[legal_model] def nvart67p1i6r5Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 67 "1.6" "（六）转移、疏散或者撤离易受突发事件危害的人员并予以妥善安置，转移重要财产；").literalModel
    "第 67 条第 1.6 款/项规范（记录 5）。"
    "仅核对第 67 条第 1.6 款/项对应规范。"
    [.art67p1i6r5]

@[legal_model] def nvart67p1i6r5Mapping : LegalModel.EnumerationMapping nvart67p1i6r5Model :=
  nvart67p1i6r5Model.mapSingleExplicit "转移、疏散或者撤离易受突发事件危害的人员并予以妥善安置，转移重要财产" [.art67p1i6r5]

@[norm_projection] def nvart67p1i6r5Projection : LegalModel.EnumerationProjection nvart67p1i6r5Model :=
  nvart67p1i6r5Mapping.statement .duty "县级以上地方人民政府"
    (prerequisites := ["发布一级、二级警报，宣布进入预警期后"])

@[legal_model] def nvart67p1i7r6Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 67 "1.7" "（七）关闭或者限制使用易受突发事件危害的场所，控制或者限制容易导致危害扩大的公共场所的活动；").literalModel
    "第 67 条第 1.7 款/项规范（记录 6）。"
    "仅核对第 67 条第 1.7 款/项对应规范。"
    [.art67p1i7r6]

@[legal_model] def nvart67p1i7r6Mapping : LegalModel.EnumerationMapping nvart67p1i7r6Model :=
  nvart67p1i7r6Model.mapSingleExplicit "关闭或者限制使用易受突发事件危害的场所，控制或者限制容易导致危害扩大的公共场所的活动" [.art67p1i7r6]

@[norm_projection] def nvart67p1i7r6Projection : LegalModel.EnumerationProjection nvart67p1i7r6Model :=
  nvart67p1i7r6Mapping.statement .duty "县级以上地方人民政府"
    (prerequisites := ["发布一级、二级警报，宣布进入预警期后"])

@[legal_model] def nvart67p1i8r7Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 67 "1.8" "（八）法律、法规、规章规定的其他必要的防范性、保护性措施。").literalModel
    "第 67 条第 1.8 款/项规范（记录 7）。"
    "仅核对第 67 条第 1.8 款/项对应规范。"
    [.art67p1i8r7]

@[legal_model] def nvart67p1i8r7Mapping : LegalModel.EnumerationMapping nvart67p1i8r7Model :=
  nvart67p1i8r7Model.mapSingleExplicit "法律、法规、规章规定的其他必要的防范性、保护性措施" [.art67p1i8r7]

@[norm_projection] def nvart67p1i8r7Projection : LegalModel.EnumerationProjection nvart67p1i8r7Model :=
  nvart67p1i8r7Mapping.statement .duty "县级以上地方人民政府"
    (decode := nvart67p1i8r7Mapping.decodeExact "采取法律、法规、规章规定的其他必要的防范性、保护性措施" "法律、法规、规章规定的其他必要的防范性、保护性措施")
    (prerequisites := ["发布一级、二级警报，宣布进入预警期后"])

-- 第 72 条
@[legal_model] def nvart72p1r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 72 "1" "突发事件发生后，履行统一领导职责或者组织处置突发事件的人民政府应当针对其性质、特点、危害程度和影响范围等，立即启动应急响应，组织有关部门，调动应急救援队伍和社会力量，依照法律、法规、规章和应急预案的规定，采取应急处置措施，并向上级人民政府报告；必要时，可以设立现场指挥部，负责现场应急处置与救援，统一指挥进入突发事件现场的单位和个人。").literalModel
    "第 72 条第 1 款/项规范（记录 0）。"
    "仅核对第 72 条第 1 款/项对应规范。"
    [.art72p1r0]

@[legal_model] def nvart72p1r0Mapping : LegalModel.EnumerationMapping nvart72p1r0Model :=
  nvart72p1r0Model.mapSingleExplicit "突发事件发生后，履行统一领导职责或者组织处置突发事件的人民政府应当针对其性质、特点、危害程度和影响范围等，立即启动应急响应，组织有关部门，调动应急救援队伍和社会力量，依照法律、法规、规章和应急预案的规定，采取应急处置措施，并向上级人民政府报告；必要时，可以设立现场指挥部，负责现场应急处置与救援，统一指挥进入突发事件现场的单位和个人"
  [.art72p1r0]

@[norm_projection] def nvart72p1r0Projection : LegalModel.EnumerationProjection nvart72p1r0Model :=
  nvart72p1r0Mapping.statement .duty "履行统一领导职责或者组织处置突发事件的人民政府"
    (decode := nvart72p1r0Mapping.decodeExact "立即启动应急响应，组织有关部门，调动应急救援队伍和社会力量，依照法律、法规、规章和应急预案的规定，采取应急处置措施，并向上级人民政府报告；必要时，可以设立现场指挥部，负责现场应急处置与救援，统一指挥进入突发事件现场的单位和个人" "突发事件发生后，履行统一领导职责或者组织处置突发事件的人民政府应当针对其性质、特点、危害程度和影响范围等，立即启动应急响应，组织有关部门，调动应急救援队伍和社会力量，依照法律、法规、规章和应急预案的规定，采取应急处置措施，并向上级人民政府报告；必要时，可以设立现场指挥部，负责现场应急处置与救援，统一指挥进入突发事件现场的单位和个人")
    (prerequisites := ["突发事件发生后"])
    (proceduralTiming := some "立即")

@[legal_model] def nvart72p2r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 72 "2" "启动应急响应，应当明确响应事项、级别、预计期限、应急处置措施等。").literalModel
    "第 72 条第 2 款/项规范（记录 0）。"
    "仅核对第 72 条第 2 款/项对应规范。"
    [.art72p2r0]

@[legal_model] def nvart72p2r0Mapping : LegalModel.EnumerationMapping nvart72p2r0Model :=
  nvart72p2r0Model.mapSingleExplicit "启动应急响应，应当明确响应事项、级别、预计期限、应急处置措施等" [.art72p2r0]

@[norm_projection] def nvart72p2r0Projection : LegalModel.EnumerationProjection nvart72p2r0Model :=
  nvart72p2r0Mapping.statement .procedure "启动应急响应的人民政府"
    (decode := nvart72p2r0Mapping.decodeExact "明确响应事项、级别、预计期限、应急处置措施等" "启动应急响应，应当明确响应事项、级别、预计期限、应急处置措施等")
    (prerequisites := ["启动应急响应"])

@[legal_model] def nvart72p3r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 72 "3" "履行统一领导职责或者组织处置突发事件的人民政府，应当建立协调机制，提供需求信息，引导志愿服务组织和志愿者等社会力量及时有序参与应急处置与救援工作。").literalModel
    "第 72 条第 3 款/项规范（记录 0）。"
    "仅核对第 72 条第 3 款/项对应规范。"
    [.art72p3r0]

@[legal_model] def nvart72p3r0Mapping : LegalModel.EnumerationMapping nvart72p3r0Model :=
  nvart72p3r0Model.mapSingleExplicit "履行统一领导职责或者组织处置突发事件的人民政府，应当建立协调机制，提供需求信息，引导志愿服务组织和志愿者等社会力量及时有序参与应急处置与救援工作"
  [.art72p3r0]

@[norm_projection] def nvart72p3r0Projection : LegalModel.EnumerationProjection nvart72p3r0Model :=
  nvart72p3r0Mapping.statement .duty "履行统一领导职责或者组织处置突发事件的人民政府"
    (decode := nvart72p3r0Mapping.decodeExact "建立协调机制，提供需求信息，引导志愿服务组织和志愿者等社会力量及时有序参与应急处置与救援工作" "履行统一领导职责或者组织处置突发事件的人民政府，应当建立协调机制，提供需求信息，引导志愿服务组织和志愿者等社会力量及时有序参与应急处置与救援工作")

-- 第 73 条
@[legal_model] def nvart73p1r0Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 73 "1" "自然灾害、事故灾难或者公共卫生事件发生后，履行统一领导职责的人民政府应当采取下列一项或者多项应急处置措施：").literalModel
    "第 73 条第 1 款/项规范（记录 0）。"
    "仅核对第 73 条第 1 款/项对应规范。"
    [.art73p1r0]

@[legal_model] def nvart73p1r0Mapping : LegalModel.EnumerationMapping nvart73p1r0Model :=
  nvart73p1r0Model.mapSingleExplicit "自然灾害、事故灾难或者公共卫生事件发生后，履行统一领导职责的人民政府应当采取下列一项或者多项应急处置措施" [.art73p1r0]

@[norm_projection] def nvart73p1r0Projection : LegalModel.EnumerationProjection nvart73p1r0Model :=
  nvart73p1r0Mapping.statement .duty "履行统一领导职责的人民政府"
    (decode := nvart73p1r0Mapping.decodeExact "采取一项或者多项应急处置措施" "自然灾害、事故灾难或者公共卫生事件发生后，履行统一领导职责的人民政府应当采取下列一项或者多项应急处置措施")
    (prerequisites := ["自然灾害、事故灾难或者公共卫生事件发生后"])

@[legal_model] def nvart73p1i1r1Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 73 "1.1" "（一）组织营救和救治受害人员，转移、疏散、撤离并妥善安置受到威胁的人员以及采取其他救助措施；").literalModel
    "第 73 条第 1.1 款/项规范（记录 1）。"
    "仅核对第 73 条第 1.1 款/项对应规范。"
    [.art73p1i1r1]

@[legal_model] def nvart73p1i1r1Mapping : LegalModel.EnumerationMapping nvart73p1i1r1Model :=
  nvart73p1i1r1Model.mapSingleExplicit "组织营救和救治受害人员，转移、疏散、撤离并妥善安置受到威胁的人员以及采取其他救助措施" [.art73p1i1r1]

@[norm_projection] def nvart73p1i1r1Projection : LegalModel.EnumerationProjection nvart73p1i1r1Model :=
  nvart73p1i1r1Mapping.statement .duty "履行统一领导职责的人民政府"
    (prerequisites := ["自然灾害、事故灾难或者公共卫生事件发生后"])

@[legal_model] def nvart73p1i2r2Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 73 "1.2" "（二）迅速控制危险源，标明危险区域，封锁危险场所，划定警戒区，实行交通管制、限制人员流动、封闭管理以及其他控制措施；").literalModel
    "第 73 条第 1.2 款/项规范（记录 2）。"
    "仅核对第 73 条第 1.2 款/项对应规范。"
    [.art73p1i2r2]

@[legal_model] def nvart73p1i2r2Mapping : LegalModel.EnumerationMapping nvart73p1i2r2Model :=
  nvart73p1i2r2Model.mapSingleExplicit "迅速控制危险源，标明危险区域，封锁危险场所，划定警戒区，实行交通管制、限制人员流动、封闭管理以及其他控制措施" [.art73p1i2r2]

@[norm_projection] def nvart73p1i2r2Projection : LegalModel.EnumerationProjection nvart73p1i2r2Model :=
  nvart73p1i2r2Mapping.statement .duty "履行统一领导职责的人民政府"
    (prerequisites := ["自然灾害、事故灾难或者公共卫生事件发生后"])

@[legal_model] def nvart73p1i3r3Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 73 "1.3" "（三）立即抢修被损坏的交通、通信、供水、排水、供电、供气、供热、医疗卫生、广播电视、气象等公共设施，向受到危害的人员提供避难场所和生活必需品，实施医疗救护和卫生防疫以及其他保障措施；").literalModel
    "第 73 条第 1.3 款/项规范（记录 3）。"
    "仅核对第 73 条第 1.3 款/项对应规范。"
    [.art73p1i3r3]

@[legal_model] def nvart73p1i3r3Mapping : LegalModel.EnumerationMapping nvart73p1i3r3Model :=
  nvart73p1i3r3Model.mapSingleExplicit "立即抢修被损坏的交通、通信、供水、排水、供电、供气、供热、医疗卫生、广播电视、气象等公共设施，向受到危害的人员提供避难场所和生活必需品，实施医疗救护和卫生防疫以及其他保障措施"
  [.art73p1i3r3]

@[norm_projection] def nvart73p1i3r3Projection : LegalModel.EnumerationProjection nvart73p1i3r3Model :=
  nvart73p1i3r3Mapping.statement .duty "履行统一领导职责的人民政府"
    (decode := nvart73p1i3r3Mapping.decodeExact "立即抢修被损坏的公共设施，向受到危害的人员提供避难场所和生活必需品，实施医疗救护和卫生防疫以及其他保障措施" "立即抢修被损坏的交通、通信、供水、排水、供电、供气、供热、医疗卫生、广播电视、气象等公共设施，向受到危害的人员提供避难场所和生活必需品，实施医疗救护和卫生防疫以及其他保障措施")
    (prerequisites := ["自然灾害、事故灾难或者公共卫生事件发生后"])

@[legal_model] def nvart73p1i4r4Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 73 "1.4" "（四）禁止或者限制使用有关设备、设施，关闭或者限制使用有关场所，中止人员密集的活动或者可能导致危害扩大的生产经营活动以及采取其他保护措施；").literalModel
    "第 73 条第 1.4 款/项规范（记录 4）。"
    "仅核对第 73 条第 1.4 款/项对应规范。"
    [.art73p1i4r4]

@[legal_model] def nvart73p1i4r4Mapping : LegalModel.EnumerationMapping nvart73p1i4r4Model :=
  nvart73p1i4r4Model.mapSingleExplicit "禁止或者限制使用有关设备、设施，关闭或者限制使用有关场所，中止人员密集的活动或者可能导致危害扩大的生产经营活动以及采取其他保护措施"
  [.art73p1i4r4]

@[norm_projection] def nvart73p1i4r4Projection : LegalModel.EnumerationProjection nvart73p1i4r4Model :=
  nvart73p1i4r4Mapping.statement .duty "履行统一领导职责的人民政府"
    (prerequisites := ["自然灾害、事故灾难或者公共卫生事件发生后"])

@[legal_model] def nvart73p1i5r5Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 73 "1.5" "（五）启用本级人民政府设置的财政预备费和储备的应急救援物资，必要时调用其他急需物资、设备、设施、工具；").literalModel
    "第 73 条第 1.5 款/项规范（记录 5）。"
    "仅核对第 73 条第 1.5 款/项对应规范。"
    [.art73p1i5r5]

@[legal_model] def nvart73p1i5r5Mapping : LegalModel.EnumerationMapping nvart73p1i5r5Model :=
  nvart73p1i5r5Model.mapSingleExplicit "启用本级人民政府设置的财政预备费和储备的应急救援物资，必要时调用其他急需物资、设备、设施、工具" [.art73p1i5r5]

@[norm_projection] def nvart73p1i5r5Projection : LegalModel.EnumerationProjection nvart73p1i5r5Model :=
  nvart73p1i5r5Mapping.statement .duty "履行统一领导职责的人民政府"
    (prerequisites := ["自然灾害、事故灾难或者公共卫生事件发生后"])

@[legal_model] def nvart73p1i6r6Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 73 "1.6" "（六）组织公民、法人和其他组织参加应急救援和处置工作，要求具有特定专长的人员提供服务；").literalModel
    "第 73 条第 1.6 款/项规范（记录 6）。"
    "仅核对第 73 条第 1.6 款/项对应规范。"
    [.art73p1i6r6]

@[legal_model] def nvart73p1i6r6Mapping : LegalModel.EnumerationMapping nvart73p1i6r6Model :=
  nvart73p1i6r6Model.mapSingleExplicit "组织公民、法人和其他组织参加应急救援和处置工作，要求具有特定专长的人员提供服务" [.art73p1i6r6]

@[norm_projection] def nvart73p1i6r6Projection : LegalModel.EnumerationProjection nvart73p1i6r6Model :=
  nvart73p1i6r6Mapping.statement .duty "履行统一领导职责的人民政府"
    (prerequisites := ["自然灾害、事故灾难或者公共卫生事件发生后"])

@[legal_model] def nvart73p1i7r7Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 73 "1.7" "（七）保障食品、饮用水、药品、燃料等基本生活必需品的供应；").literalModel
    "第 73 条第 1.7 款/项规范（记录 7）。"
    "仅核对第 73 条第 1.7 款/项对应规范。"
    [.art73p1i7r7]

@[legal_model] def nvart73p1i7r7Mapping : LegalModel.EnumerationMapping nvart73p1i7r7Model :=
  nvart73p1i7r7Model.mapSingleExplicit "保障食品、饮用水、药品、燃料等基本生活必需品的供应" [.art73p1i7r7]

@[norm_projection] def nvart73p1i7r7Projection : LegalModel.EnumerationProjection nvart73p1i7r7Model :=
  nvart73p1i7r7Mapping.statement .duty "履行统一领导职责的人民政府"
    (prerequisites := ["自然灾害、事故灾难或者公共卫生事件发生后"])

@[legal_model] def nvart73p1i8r8Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 73 "1.8" "（八）依法从严惩处囤积居奇、哄抬价格、牟取暴利、制假售假等扰乱市场秩序的行为，维护市场秩序；").literalModel
    "第 73 条第 1.8 款/项规范（记录 8）。"
    "仅核对第 73 条第 1.8 款/项对应规范。"
    [.art73p1i8r8]

@[legal_model] def nvart73p1i8r8Mapping : LegalModel.EnumerationMapping nvart73p1i8r8Model :=
  nvart73p1i8r8Model.mapSingleExplicit "依法从严惩处囤积居奇、哄抬价格、牟取暴利、制假售假等扰乱市场秩序的行为，维护市场秩序" [.art73p1i8r8]

@[norm_projection] def nvart73p1i8r8Projection : LegalModel.EnumerationProjection nvart73p1i8r8Model :=
  nvart73p1i8r8Mapping.statement .duty "履行统一领导职责的人民政府"
    (prerequisites := ["自然灾害、事故灾难或者公共卫生事件发生后"])

@[legal_model] def nvart73p1i9r9Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 73 "1.9" "（九）依法从严惩处哄抢财物、干扰破坏应急处置工作等扰乱社会秩序的行为，维护社会治安；").literalModel
    "第 73 条第 1.9 款/项规范（记录 9）。"
    "仅核对第 73 条第 1.9 款/项对应规范。"
    [.art73p1i9r9]

@[legal_model] def nvart73p1i9r9Mapping : LegalModel.EnumerationMapping nvart73p1i9r9Model :=
  nvart73p1i9r9Model.mapSingleExplicit "依法从严惩处哄抢财物、干扰破坏应急处置工作等扰乱社会秩序的行为，维护社会治安" [.art73p1i9r9]

@[norm_projection] def nvart73p1i9r9Projection : LegalModel.EnumerationProjection nvart73p1i9r9Model :=
  nvart73p1i9r9Mapping.statement .duty "履行统一领导职责的人民政府"
    (prerequisites := ["自然灾害、事故灾难或者公共卫生事件发生后"])

@[legal_model] def nvart73p1i10r10Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 73 "1.10" "（十）开展生态环境应急监测，保护集中式饮用水水源地等环境敏感目标，控制和处置污染物；").literalModel
    "第 73 条第 1.10 款/项规范（记录 10）。"
    "仅核对第 73 条第 1.10 款/项对应规范。"
    [.art73p1i10r10]

@[legal_model] def nvart73p1i10r10Mapping : LegalModel.EnumerationMapping nvart73p1i10r10Model :=
  nvart73p1i10r10Model.mapSingleExplicit "开展生态环境应急监测，保护集中式饮用水水源地等环境敏感目标，控制和处置污染物" [.art73p1i10r10]

@[norm_projection] def nvart73p1i10r10Projection : LegalModel.EnumerationProjection nvart73p1i10r10Model :=
  nvart73p1i10r10Mapping.statement .duty "履行统一领导职责的人民政府"
    (prerequisites := ["自然灾害、事故灾难或者公共卫生事件发生后"])

@[legal_model] def nvart73p1i11r11Model : LegalModel (List EmergencyMeasuresNormClause) :=
  (family.source .revised2024 73 "1.11" "（十一）采取防止发生次生、衍生事件的必要措施。").literalModel
    "第 73 条第 1.11 款/项规范（记录 11）。"
    "仅核对第 73 条第 1.11 款/项对应规范。"
    [.art73p1i11r11]

@[legal_model] def nvart73p1i11r11Mapping : LegalModel.EnumerationMapping nvart73p1i11r11Model :=
  nvart73p1i11r11Model.mapSingleExplicit "采取防止发生次生、衍生事件的必要措施" [.art73p1i11r11]

@[norm_projection] def nvart73p1i11r11Projection : LegalModel.EnumerationProjection nvart73p1i11r11Model :=
  nvart73p1i11r11Mapping.statement .duty "履行统一领导职责的人民政府"
    (prerequisites := ["自然灾害、事故灾难或者公共卫生事件发生后"])

end CnLaw.Semantics.EmergencyResponse.Measures
