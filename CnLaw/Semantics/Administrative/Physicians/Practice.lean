import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国医师法》（2021-08-20 通过，2022-03-01 施行）
https://wjw.beijing.gov.cn/zwgk_20040/zcwj2022/flfg/202304/t20230407_2992842.html

第9–11条分考试与直接取资格，第13、15、17–20条分注册、执业与重新执业。
每次查同一人、同一申请或同一活动。期间输入为依法核定的完整年数或工作日数，
不按固定天数折年。未知数量用 none，事实未核用 undetermined。
-/

namespace CnLaw.Semantics.Physicians.Practice
open CnLaw CnLaw.Organization

@[legal_auxiliary "把可缺失的自然数下界比较转成三值，门槛及单位由调用处指定"]
private def reaches (k : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => .ofBool (decide (k ≤ n))

@[legal_auxiliary "三值合取的确证条件"]
private theorem both (x y : FactStatus) :
    x.and y = .established ↔ x = .established ∧ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值析取的确证条件"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "布尔测试转三值时确证等价于真"]
private theorem yes (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

/-- 两种学历可同时持有。只计医疗卫生机构中由执业医师指导的医学专业工作实践，
另计取得执业助理医师执业证书后在医疗卫生机构中的执业年数（未取得计零）。 -/
@[legal_model] structure Education where
  bachelorOrHigher : FactStatus
  juniorCollege : FactStatus
  supervised : Option Nat
  afterAssistantCertificate : Option Nat

@[legal_model] def physicianExam : LegalModel (Education → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 9, "1"⟩,
        "具有下列条件之一的，可以参加执业医师资格考试："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_076", "2021-08-20", 9, "1.1"⟩,
        "（一）具有高等学校相关医学专业本科以上学历，在执业医师指导下，在医疗卫生机构中参加医学专业工作实践满一年；"⟩, .relatedProvision, "本科以上按指导实践计。"⟩,
       ⟨⟨⟨.registered "cn_04_076", "2021-08-20", 9, "1.2"⟩,
        "（二）具有高等学校相关医学专业专科学历，取得执业助理医师执业证书后，在医疗卫生机构中执业满二年。"⟩, .relatedProvision, "专科按取得执业证书后的执业计。"⟩]
     conclusion := "两项择一，各自的学历与年限必须同时具备。"
     scopeNote := "只判第9条途径，满含本数。"
     externalFacts := ["高等学校相关医学专业学历与分别核定的合格年数。"] },
   fun e => (e.bachelorOrHigher.and (reaches 1 e.supervised)).or
     (e.juniorCollege.and (reaches 2 e.afterAssistantCertificate))⟩

@[legal_model] def assistantExam : LegalModel (FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 10, "1"⟩,
        "具有高等学校相关医学专业专科以上学历，在执业医师指导下，在医疗卫生机构中参加医学专业工作实践满一年的，可以参加执业助理医师资格考试。"⟩
     methods := [.literal]
     conclusion := "专科以上包括专科和本科以上，均须指导实践满一年。"
     scopeNote := "不以已取得助理执业证书为条件，不处理第64条过渡途径。"
     externalFacts := ["相关医学专业学历和合格指导实践年数。"] },
   fun junior bachelor years => (junior.or bachelor).and (reaches 1 years)⟩

theorem distinct_clocks (n : Nat) (s : Option Nat) :
    (physicianExam.expected ⟨.negated, .established, s, some n⟩ = .established ↔ 1 < n) ∧
    physicianExam.expected ⟨.negated, .established, s, none⟩ = .undetermined := by
  simp [physicianExam, either, both, reaches, yes, Nat.succ_le_iff]
  rfl

theorem supervised_year (n : Nat) (a : Option Nat) :
    (assistantExam.expected .established .negated (some n) = .established ↔ n ≠ 0) ∧
    (physicianExam.expected ⟨.established, .negated, some n, a⟩ = .established ↔ n ≠ 0) ∧
    assistantExam.expected .negated .established none = .undetermined ∧
    physicianExam.expected ⟨.established, .negated, none, a⟩ = .undetermined := by
  cases n <;> simp [assistantExam, physicianExam, reaches, FactStatus.and, FactStatus.or, FactStatus.ofBool]

/-- 考核主体类别。第11条与第19条的委托范围分别列明。 -/
@[legal_model, legal_non_action] inductive Examiner where
  | tcmOrganization | institution | authority | association
  deriving DecidableEq

@[legal_model] def examDelegates : LegalModel (List Examiner) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 11, "1"⟩,
        "以师承方式学习中医满三年，或者经多年实践医术确有专长的，经县级以上人民政府卫生健康主管部门委托的中医药专业组织或者医疗卫生机构考核合格并推荐，可以参加中医医师资格考试。"⟩
     methods := [.literal]
     conclusion := "中医药专业组织、医疗卫生机构均须受县级以上人民政府卫生健康主管部门委托。"
     scopeNote := "仅本款报考所需考核与推荐。" },
   [.tcmOrganization, .institution]⟩

@[legal_model] def examTerms : LegalModel.EnumerationMapping examDelegates where
  entries := [("中医药专业组织", [.tcmOrganization]), ("医疗卫生机构", [.institution])]

/-- 按同一具体考核单位核对其类别、委托、合格及推荐。类别未核用 none。 -/
@[legal_model] def tcmExam :
    LegalModel (Option Nat → FactStatus → Option Examiner → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := examDelegates.reading.source
     methods := [.literal]
     conclusion := "师承三年或多年实践确有专长，任一途径均需受托考核合格并获推荐。"
     scopeNote := "只查本次报考依据，未将多年固定为三年。"
     externalFacts := ["学习中医整年数、多年实践且确有专长、主体类别、法定委托、考核合格、该主体推荐。"] },
   fun years skilled who mandate passed recommended =>
     let eligible := match who with
       | none => FactStatus.undetermined
       | some e => FactStatus.ofBool (examDelegates.expected.contains e)
     ((reaches 3 years).or skilled).and (eligible.and (mandate.and (passed.and recommended)))⟩

@[legal_model] def specialty :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 11, "2"⟩,
        "以师承方式学习中医或者经多年实践，医术确有专长的，由至少二名中医医师推荐，经省级人民政府中医药主管部门组织实践技能和效果考核合格后，即可取得中医医师资格及相应的资格证书。"⟩
     methods := [.literal]
     conclusion := "两种经历均须确有专长，至少二名中医医师推荐，再通过省级主管部门组织的考核。"
     scopeNote := "判本款明文的资格及证书条件，实际取得另核。配套办法的申请条件另查。"
     externalFacts := ["师承学习中医、多年实践、专长、不同中医医师推荐人数、其后省级中医药主管部门组织的实践技能和效果考核合格。"] },
   fun taught practiced skill count passed =>
     ((taught.or practiced).and skill).and ((reaches 2 count).and passed)⟩

theorem apprenticeship (n : Nat) (m p r : FactStatus) :
    (tcmExam.expected (some n) .negated (some .institution) m p r = .established ↔
      2 < n ∧ m = .established ∧ p = .established ∧ r = .established) ∧
    tcmExam.expected none .negated (some .institution) .established .established .established =
      .undetermined ∧
    tcmExam.expected (some n) .established none .established .established .established =
      .undetermined := by
  constructor
  · simp [tcmExam, both, either, reaches, yes, Nat.succ_le_iff]
    intro _ _ _ _; decide
  · constructor
    · rfl
    · cases h : reaches 3 (some n) <;> simp [tcmExam, h] <;> rfl

theorem recommendations (n : Nat) (s p : FactStatus) :
    (specialty.expected .established .negated s (some n) p = .established ↔
      s = .established ∧ 1 < n ∧ p = .established) ∧
    specialty.expected s .established .established none .established = .undetermined := by
  constructor
  · simp [specialty, both, either, reaches, yes, Nat.succ_le_iff]
  · cases s <;> decide

/-- 取得资格后可申请。实际注册领证另查，未完成时禁止执业。 -/
@[legal_model] def application :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 13, "2"⟩,
        "取得医师资格的，可以向所在地县级以上地方人民政府卫生健康主管部门申请注册。医疗卫生机构可以为本机构中的申请人集体办理注册手续。"⟩
     methods := [.systematic]
     supporting := [⟨⟨⟨.registered "cn_04_076", "2021-08-20", 13, "4"⟩,
        "未注册取得医师执业证书，不得从事医师执业活动。"⟩, .relatedProvision, "取得资格与完成注册领证是不同事实。"⟩]
     conclusion := "向所在地法定主管部门申请的资格条件与未注册领证的执业禁令分别判断。"
     scopeNote := "第二项只判本款禁止事由。确知无资格却报称依法完成注册领证时，留待核实。"
     externalFacts := ["已取得资格、已依法注册取得执业证书。"] },
   fun qualified licensed =>
     (qualified, if qualified = .negated ∧ licensed = .established then .undetermined
       else licensed.not)⟩

theorem qualification_before_practice (l : FactStatus) :
    (application.expected .established l = (.established, .established) ↔ l = .negated) ∧
    (application.expected .established .established).2 = .negated ∧
    (application.expected .negated .established).2 = .undetermined := by
  cases l <;> decide

/-- 已受理的注册申请。第一项为准予、录入并发证的义务，第二项只查准予时点。 -/
@[legal_model] def registration : LegalModel (FactStatus → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 13, "3"⟩,
        "除有本法规定不予注册的情形外，卫生健康主管部门应当自受理申请之日起二十个工作日内准予注册，将注册信息录入国家信息平台，并发给医师执业证书。"⟩
     methods := [.literal]
     conclusion := "无法定不予注册情形时应准予，二十个工作日内含第二十日。"
     scopeNote := "受理起算。时间项只核已作出的准予决定，不推定已经发证或可以执业。"
     externalFacts := ["有无法定不予注册情形、自受理至准予依法计入的工作日数。"] },
   fun barred days => (barred.not, match days with
     | none => .undetermined
     | some d => .ofBool (decide (d ≤ 20)))⟩

theorem grant_clock (b : FactStatus) (d : Nat) :
    ((registration.expected b (some d)).2 = .established ↔ d < 21) ∧
    registration.expected b none = (b.not, .undetermined) := by
  simp [registration, FactStatus.ofBool]
  split <;> simp_all <;> omega

/-- 仅对刑罚仍在执行的首次申请，成对输出不将执行中本身计作障碍、计作障碍
两种前提下的义务。其他事由含未届满的职业禁止，两边固定不变。 -/
@[legal_model] def pendingSentence : LegalModel (FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := registration.reading.source
     methods := [.systematic]
     supporting := [⟨⟨⟨.registered "cn_04_076", "2021-08-20", 16, "1.2"⟩,
        "（二）受刑事处罚，刑罚执行完毕不满二年或者被依法禁止从事医师职业的期限未满；"⟩, .relatedProvision, "执行完毕后的限制与职业禁止分开，执行中本身能否阻却登记待核。"⟩]
     conclusion := "比较第13条在两种不予注册前提下的后果，不采定其一。"
     scopeNote := "仅供复核执行期间首次申请，不重算刑罚执行完毕后的期间。"
     externalFacts := ["其余不予注册事由是否成立。"] },
   fun other => ((registration.expected other none).1,
     (registration.expected (other.or .established) none).1)⟩

/-- 两种解释都只用于研究。其余障碍待核时不把未证成义务等同于不予注册。 -/
@[legal_model] def readings :
    LegalModel (Interpretation.Candidate FactStatus × Interpretation.Candidate FactStatus) :=
  ⟨pendingSentence.reading,
   let basis : Interpretation.AuthorityBasis :=
     { kind := .statutoryText
       sourceTitle := "《中华人民共和国医师法》（2021年）第13条第3款、第16条第1款第2项"
       scopeNote := "仅比较刑罚执行期间首次申请，不表示存在有权解释。" }
   let literal : Interpretation.Candidate FactStatus :=
     { id := "completion-only", provisionId := "cn_04_076/13/3"
       methods := [.literal], basis := basis, status := .unverified
       applies := fun other => other ≠ .undetermined
       holds := fun other => (pendingSentence.expected other).1 = .established }
   let extended : Interpretation.Candidate FactStatus :=
     { literal with id := "including-execution", methods := [.systematic, .custom "当然解释"]
                    holds := fun other => (pendingSentence.expected other).2 = .established }
   (literal, extended)⟩

theorem first_application_diverges (other : FactStatus) :
    (readings.expected.1.applies other ∧ readings.expected.2.applies other ∧
     readings.expected.1.holds other ∧ ¬ readings.expected.2.holds other) ↔
      other = .negated := by
  change (other ≠ .undetermined ∧ other ≠ .undetermined ∧
    (pendingSentence.expected other).1 = .established ∧
    (pendingSentence.expected other).2 ≠ .established) ↔ _
  cases other <;> decide

/-- 定期执业机构按不同机构计数。第二项表示义务触发且两项要求均落实。 -/
@[legal_model] def recurring :
    LegalModel (Option Nat → Option Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 15, "1"⟩,
        "医师在二个以上医疗卫生机构定期执业的，应当以一个医疗卫生机构为主，并按照国家有关规定办理相关手续。国家鼓励医师定期定点到县级以下医疗卫生机构，包括乡镇卫生院、村卫生室、社区卫生服务中心等，提供医疗卫生服务，主执业机构应当支持并提供便利。"⟩
     methods := [.literal]
     conclusion := "定期执业至少两处，须以一处为主并按国家规定办理相关手续。"
     scopeNote := "所指定主机构只计定期执业集合内的机构，主机构数超过总数时落实情况待核。"
     externalFacts := ["定期执业机构数、指定为主的机构数、相关手续是否办理。"] },
   fun total main done =>
     let duty := reaches 2 total
     (duty, match total, main with
       | some t, some m => if m > t then .undetermined
         else duty.and ((FactStatus.ofBool (decide (m = 1))).and done)
       | _, _ => .undetermined)⟩

theorem main_institution (n m : Nat) (p : FactStatus) :
    ((recurring.expected (some n) (some m) p).2 = .established ↔
      1 < n ∧ m = 1 ∧ p = .established) ∧
    (recurring.expected none (some m) p).1 = .undetermined ∧
    (recurring.expected (some n) none p).2 = .undetermined := by
  simp [recurring, reaches]
  split
  · simp
    omega
  · simp [both, yes, Nat.succ_le_iff]

example : recurring.expected (some 2) (some 2) .established =
    (.established, .negated) := by decide

example : recurring.expected (some 2) (some 3) .established =
    (.established, .undetermined) := by decide

/-- 已注册医师，仅查第2、5项。命中时有注销注册、废止执业证书的要求。
中止按持续时间计，未中止计零。 -/
@[legal_model] def cancellation : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 17, "1"⟩,
        "医师注册后有下列情形之一的，注销注册，废止医师执业证书："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_076", "2021-08-20", 17, "1.2"⟩,
        "（二）受刑事处罚；"⟩, .relatedProvision, "处罚本身即为事由。"⟩,
       ⟨⟨⟨.registered "cn_04_076", "2021-08-20", 17, "1.5"⟩,
        "（五）中止医师执业活动满二年；"⟩, .relatedProvision, "中止达到二年即为事由。"⟩]
     conclusion := "注册后受刑事处罚与中止执业满二年择一，无需等待刑罚执行完毕。"
     scopeNote := "不判断注销手续已办结，也不排除其他四项。"
     externalFacts := ["注册后受刑事处罚、中止执业整年数。"] },
   fun punished years => punished.or (reaches 2 years)⟩

theorem punishment_alone (years : Option Nat) :
    cancellation.expected .established years = .established ∧
    cancellation.expected .negated none = .undetermined := by
  constructor <;> rfl

/-- 分别记录第18条第2款的活动类别，同一次活动可以符合多个类别。 -/
@[legal_model, legal_non_action] inductive Context where
  | training | furtherStudy | support | consultation | rescue | charity | publicCare | freeClinic
  | stateTask | governmentEvent | comparable
  | consortium
  deriving DecidableEq

@[legal_model] def group1 : LegalModel (List Context) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 18, "2.1"⟩,
        "（一）参加规范化培训、进修、对口支援、会诊、突发事件医疗救援、慈善或者其他公益性医疗、义诊；"⟩
     methods := [.literal]
     conclusion := "区分慈善与其他公益性医疗，义诊也独立列入。"
     scopeNote := "只限本项活动所涉变更。" },
   [.training, .furtherStudy, .support, .consultation, .rescue, .charity, .publicCare, .freeClinic]⟩

@[legal_model] def terms1 : LegalModel.EnumerationMapping group1 where
  entries := [("规范化培训", [.training]),
              ("进修", [.furtherStudy]),
              ("对口支援", [.support]),
              ("会诊", [.consultation]),
              ("突发事件医疗救援", [.rescue]),
              ("慈善", [.charity]),
              ("其他公益性医疗", [.publicCare]),
              ("义诊", [.freeClinic])]

@[legal_model] def group2 : LegalModel (List Context) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 18, "2.2"⟩,
        "（二）承担国家任务或者参加政府组织的重要活动等；"⟩
     methods := [.literal]
     conclusion := "保留等字所指的其他可比情形，需外部核定，不能自动扩张。"
     scopeNote := "只限本项活动所涉变更。" },
   [.stateTask, .governmentEvent, .comparable]⟩

@[legal_model] def terms2 : LegalModel.EnumerationMapping group2 where
  entries := [("国家任务", [.stateTask]),
              ("政府组织的重要活动", [.governmentEvent]),
              ("等", [.comparable])]

@[legal_model] def group3 : LegalModel (List Context) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 18, "2.3"⟩,
        "（三）在医疗联合体内的医疗机构中执业。"⟩
     methods := [.literal]
     conclusion := "须在联合体内的医疗机构执业，仅有成员身份不足。"
     scopeNote := "只限本项活动所涉变更。" },
   [.consortium]⟩

@[legal_model] def terms3 : LegalModel.EnumerationMapping group3 where
  entries := [("在医疗联合体内的医疗机构中执业", [.consortium])]

@[legal_model] def exceptionApplies : LegalModel ((Context → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 18, "2"⟩,
        "医师从事下列活动的，可以不办理相关变更注册手续："⟩
     methods := [.literal]
     supporting := [⟨group1.reading.source, .relatedProvision, "培训、医疗等第一项活动。"⟩,
       ⟨group2.reading.source, .relatedProvision, "国家任务等。"⟩,
       ⟨group3.reading.source, .relatedProvision, "医疗联合体内执业。"⟩]
     conclusion := "任一情形成立即可以不办相关变更，未核定的归类不算否定。"
     scopeNote := "不免除首次注册或其他执业手续。"
     externalFacts := ["同一医师的活动与相应变更之间的关联，按各类别分别核实。"] },
   fun facts => (group1.expected ++ group2.expected ++ group3.expected).foldr
     (fun c acc => (facts c).or acc) .negated⟩

@[legal_model] def changeRequired :
    LegalModel (FactStatus → (Context → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 18, "1"⟩,
        "医师变更执业地点、执业类别、执业范围等注册事项的，应当依照本法规定到准予注册的卫生健康主管部门办理变更注册手续。"⟩
     methods := [.systematic]
     supporting := [⟨exceptionApplies.reading.source, .relatedProvision, "相关变更的例外。"⟩]
     conclusion := "有注册事项变更且无第二款例外才要求到准予注册的部门办理。"
     scopeNote := "仅判本条义务，不禁止自愿办理。"
     externalFacts := ["地点、类别、范围等注册事项是否变更，以及是否属于各类活动。"] },
   fun changed facts => changed.and (exceptionApplies.expected facts).not⟩

theorem each_exception (c : Context) (other : FactStatus) :
    changeRequired.expected .established (fun k => if k = c then .established else other) =
      .negated := by
  cases c <;> cases other <;> decide

theorem unresolved_extension (x : FactStatus) :
    changeRequired.expected .established (fun k => if k = .comparable then x else .negated) =
      x.not := by
  cases x <;> decide

theorem separate_formalities (m : Option Nat) (done : FactStatus) :
    (recurring.expected (some 2) m done).1 = .established ∧
    changeRequired.expected .established
      (fun k => if k = .consortium then .established else .negated) = .negated := by
  constructor <;> rfl

@[legal_model] def returnExaminers : LegalModel (List Examiner) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 19, "1"⟩,
        "中止医师执业活动二年以上或者本法规定不予注册的情形消失，申请重新执业的，应当由县级以上人民政府卫生健康主管部门或者其委托的医疗卫生机构、行业组织考核合格，并依照本法规定重新注册。"⟩
     methods := [.literal]
     conclusion := "主管部门可直接考核，医疗卫生机构、行业组织须由其委托。"
     scopeNote := "仅指重新执业考核。" },
   [.authority, .institution, .association]⟩

@[legal_model] def returnTerms : LegalModel.EnumerationMapping returnExaminers where
  entries := [("县级以上人民政府卫生健康主管部门", [.authority]),
              ("医疗卫生机构", [.institution]), ("行业组织", [.association])]

/-- 重新执业申请。分别核考核主体与结果，避免把未受委托的合格意见计入。 -/
@[legal_model] structure ReturnSteps where
  authorityPass : FactStatus  -- 县级以上人民政府卫生健康主管部门考核合格
  institutionPass : FactStatus  -- 医疗卫生机构考核合格
  institutionMandate : FactStatus
  associationPass : FactStatus  -- 行业组织考核合格
  associationMandate : FactStatus
  registeredAgain : FactStatus  -- 依法重新注册

/-- 第一项为义务触发，第二项只查手续要件。 -/
@[legal_model] def reentry :
    LegalModel (Option Nat → FactStatus → FactStatus → ReturnSteps → FactStatus × FactStatus) :=
  ⟨{ source := returnExaminers.reading.source
     methods := [.literal]
     conclusion := "中止二年以上含二年，或不予注册情形消失，申请重新执业时均须经法定主体考核合格并依法重新注册。"
     scopeNote := "委托分别对应实际考核主体。手续要件单独核实，不推定有权获准注册。"
     externalFacts := ["中止整年数、不予注册情形消失、申请重新执业、各考核及对应委托、重新注册。"] },
   fun years cleared applies s =>
     let check : Examiner → FactStatus
       | .authority => s.authorityPass
       | .institution => s.institutionMandate.and s.institutionPass
       | .association => s.associationMandate.and s.associationPass
       | .tcmOrganization => .undetermined
     let passed := returnExaminers.expected.foldr (fun e acc => (check e).or acc) .negated
     (applies.and ((reaches 2 years).or cleared), passed.and s.registeredAgain)⟩

theorem shared_anniversary (n : Nat) (s : ReturnSteps) :
    (cancellation.expected .negated (some n) = .established ↔ 1 < n) ∧
    ((reentry.expected (some n) .negated .established s).1 = .established ↔ 1 < n) ∧
    (reentry.expected none .negated .established s).1 = .undetermined ∧
    (reentry.expected none .established .established s).1 = .established := by
  simp [cancellation, reentry, both, either, reaches, yes, Nat.succ_le_iff]
  rfl

theorem authorized_assessment (years : Option Nat) (c a : FactStatus) (s : ReturnSteps) :
    (reentry.expected years c a s).2 = .established ↔
      (s.authorityPass = .established ∨
        s.institutionMandate = .established ∧ s.institutionPass = .established ∨
        s.associationMandate = .established ∧ s.associationPass = .established) ∧
      s.registeredAgain = .established := by
  simp [reentry, returnExaminers, both, either]

/-- 个体行医的手续独立核查。只计依法适用于本案且已完成的手续。 -/
@[legal_model] def formalities : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 20, "1"⟩,
        "医师个体行医应当依法办理审批或者备案手续。"⟩
     methods := [.literal]
     conclusion := "依法完成适用的审批或备案即可满足本款手续要求。"
     scopeNote := "不允许任意改选程序，也不据此判定主体资格。"
     externalFacts := ["适用且已办妥的审批、备案。"] }, FactStatus.or⟩

/-- 按本次执业所据的资格判断。普通途径只对执业医师判年限，助理待定。
专长途径只判第11条第2款资格下的即时例外，不用其他执业年限补足范围外活动。 -/
@[legal_model] def privatePractice :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_076", "2021-08-20", 20, "2"⟩,
        "执业医师个体行医，须经注册后在医疗卫生机构中执业满五年；但是，依照本法第十一条第二款规定取得中医医师资格的人员，按照考核内容进行执业注册后，即可在注册的执业范围内个体行医。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨specialty.reading.source, .relatedProvision, "只认依第二款实际取得的资格。"⟩,
       ⟨⟨⟨.registered "cn_04_076", "2021-08-20", 2, "1"⟩,
        "本法所称医师，是指依法取得医师资格，经注册在医疗卫生机构中执业的专业医务人员，包括执业医师和执业助理医师。"⟩, .relatedProvision, "区分执业医师与执业助理医师。"⟩]
     conclusion := "一般执业医师核注册后机构执业五年。专长资格按考核内容注册后可在注册范围内即时个体行医。"
     scopeNote := "只判本款条件。普通途径身份未明、仅具助理身份或资格路径未明，均不据此给出准入结论。"
     externalFacts := ["本次是否执业医师（否指仅为助理）、注册后在医疗卫生机构执业整年数、所据资格是否依第11条第2款取得、是否按考核内容注册、是否在注册范围内。"] },
   fun full years special registered withinScope =>
     match full, special with
     | .negated, _ => .undetermined
     | _, .established => registered.and withinScope
     | .established, .negated => reaches 5 years
     | _, _ => .undetermined⟩

theorem five_years (n : Nat) (r w : FactStatus) :
    (privatePractice.expected .established (some n) .negated r w = .established ↔ 4 < n) ∧
    privatePractice.expected .established none .negated r w = .undetermined := by
  simp [privatePractice, reaches, yes, Nat.succ_le_iff]

theorem specialty_and_filing (years : Option Nat) (r w approval filing : FactStatus) :
    (privatePractice.expected .established years .established r w = .established ∧
     formalities.expected approval filing = .established) ↔
      (r = .established ∧ w = .established) ∧
      (approval = .established ∨ filing = .established) := by
  simp [privatePractice, formalities, both, either]

theorem assistant_unresolved (years : Option Nat) (q r w : FactStatus) :
    privatePractice.expected .negated years q r w = .undetermined ∧
    privatePractice.expected .undetermined years .negated r w = .undetermined := by
  constructor <;> rfl

-- 同一法内多次使用相同年限，另核主引与辅引条号，避免互换后数值测试仍通过。
example :
    [physicianExam.reading, assistantExam.reading, tcmExam.reading, specialty.reading,
     application.reading, registration.reading, pendingSentence.reading, recurring.reading,
     cancellation.reading, group1.reading, group2.reading, group3.reading,
     exceptionApplies.reading, changeRequired.reading, reentry.reading, formalities.reading,
     privatePractice.reading].map (fun r =>
       r.source.provision.article :: r.supporting.map (fun p => p.source.provision.article)) =
    [[9, 9, 9], [10], [11], [11], [13, 13], [13], [13, 16], [15], [17, 17, 17],
     [18], [18], [18], [18, 18, 18, 18], [18, 18], [19], [20], [20, 11, 2]] := by rfl

/-! ## NormVerify 逐条原文—规则机器对照投影（第9、10、11、13、15、17、18、19、20条） -/

/-- 第9条执业医师资格考试报考许可（含上游抽取省略两项子目引文之边界）。 -/
@[legal_model, legal_non_action] inductive Art9ExamPerm where
  | sitPhysicianQualificationExam
  deriving DecidableEq, Repr

@[legal_model] def art9Scope : LegalModel (List Art9ExamPerm) :=
  ⟨physicianExam.reading, [.sitPhysicianQualificationExam]⟩

@[legal_model] def art9Mapping : LegalModel.EnumerationMapping art9Scope :=
  art9Scope.mapSingle "具有下列条件之一的，可以参加执业医师资格考试"

@[norm_projection] def art9Projection : LegalModel.EnumerationProjection art9Scope :=
  art9Mapping.statement .permission "符合条件的人员"
    (decode := art9Mapping.decodeWrapped "具有下列条件之一的，可以")
    (prerequisites :=
      ["具有高等学校相关医学专业本科以上学历，在执业医师指导下，在医疗卫生机构中参加医学专业工作实践满一年",
       "具有高等学校相关医学专业专科学历，取得执业助理医师执业证书后，在医疗卫生机构中执业满二年"])
    (quantityConstraint := some "满一年；满二年")

/-- 第9条两项执业医师报考条件词项映射（补全上游抽取省略子项原文之完整映射）。 -/
@[legal_model, legal_non_action] inductive Art9ConditionItem where
  | bachelorOneYearPractice
  | juniorCollegeTwoYearsAfterCert
  deriving DecidableEq, Repr

@[legal_model] def art9ItemsScope : LegalModel (List Art9ConditionItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 9) "1"
    "具有下列条件之一的，可以参加执业医师资格考试：\n（一）具有高等学校相关医学专业本科以上学历，在执业医师指导下，在医疗卫生机构中参加医学专业工作实践满一年；\n（二）具有高等学校相关医学专业专科学历，取得执业助理医师执业证书后，在医疗卫生机构中执业满二年。").literalModel
    "明列第9条两项执业医师资格考试报考条件。"
    "与统领句投影共同覆盖第9条全部实质原文；受上游抽取省略子项限制保留部分覆盖边界。"
    [.bachelorOneYearPractice, .juniorCollegeTwoYearsAfterCert]

@[legal_model] def art9ItemsMapping : LegalModel.EnumerationMapping art9ItemsScope :=
  art9ItemsScope.mapAtoms
    [("具有高等学校相关医学专业本科以上学历，在执业医师指导下，在医疗卫生机构中参加医学专业工作实践满一年",
      .bachelorOneYearPractice),
     ("具有高等学校相关医学专业专科学历，取得执业助理医师执业证书后，在医疗卫生机构中执业满二年",
      .juniorCollegeTwoYearsAfterCert)]

/-- 第10条执业助理医师资格考试报考许可。 -/
@[legal_model, legal_non_action] inductive Art10ExamPerm where
  | sitAssistantPhysicianExam
  deriving DecidableEq, Repr

@[legal_model] def art10Scope : LegalModel (List Art10ExamPerm) :=
  ⟨assistantExam.reading, [.sitAssistantPhysicianExam]⟩

@[legal_model] def art10Mapping : LegalModel.EnumerationMapping art10Scope :=
  art10Scope.mapSingle
    "具有高等学校相关医学专业专科以上学历，在执业医师指导下，在医疗卫生机构中参加医学专业工作实践满一年的，可以参加执业助理医师资格考试"

@[norm_projection] def art10Projection : LegalModel.EnumerationProjection art10Scope :=
  art10Mapping.statement .permission "具有高等学校相关医学专业专科以上学历的人员"
    (decode := art10Mapping.decodeWrapped
      "具有高等学校相关医学专业专科以上学历，在执业医师指导下，在医疗卫生机构中参加医学专业工作实践满一年的，可以")
    (prerequisites := ["在执业医师指导下，在医疗卫生机构中参加医学专业工作实践满一年"])
    (quantityConstraint := some "满一年")

/-- 第11条第1款师承或专长人员参加中医医师资格考试许可。 -/
@[legal_model, legal_non_action] inductive Art11p1ExamPerm where
  | sitTcmQualificationExam
  deriving DecidableEq, Repr

@[legal_model] def art11p1Scope : LegalModel (List Art11p1ExamPerm) :=
  ⟨tcmExam.reading, [.sitTcmQualificationExam]⟩

@[legal_model] def art11p1Mapping : LegalModel.EnumerationMapping art11p1Scope :=
  art11p1Scope.mapSingle
    "以师承方式学习中医满三年，或者经多年实践医术确有专长的，经县级以上人民政府卫生健康主管部门委托的中医药专业组织或者医疗卫生机构考核合格并推荐，可以参加中医医师资格考试"

@[norm_projection] def art11p1Projection : LegalModel.EnumerationProjection art11p1Scope :=
  art11p1Mapping.statement .permission "以师承方式学习中医满三年或者经多年实践医术确有专长的人员"
    (decode := art11p1Mapping.decodeWrapped
      "以师承方式学习中医满三年，或者经多年实践医术确有专长的，经县级以上人民政府卫生健康主管部门委托的中医药专业组织或者医疗卫生机构考核合格并推荐，可以")
    (prerequisites := ["经县级以上人民政府卫生健康主管部门委托的中医药专业组织或者医疗卫生机构考核合格并推荐"])
    (quantityConstraint := some "满三年")

/-- 第11条第2款师承或专长经推荐考核直接取得中医医师资格及证书许可。 -/
@[legal_model, legal_non_action] inductive Art11p2DirectPerm where
  | directTcmQualification
  deriving DecidableEq, Repr

@[legal_model] def art11p2Scope : LegalModel (List Art11p2DirectPerm) :=
  ⟨specialty.reading, [.directTcmQualification]⟩

@[legal_model] def art11p2Mapping : LegalModel.EnumerationMapping art11p2Scope :=
  art11p2Scope.mapSingle
    "以师承方式学习中医或者经多年实践，医术确有专长的，由至少二名中医医师推荐，经省级人民政府中医药主管部门组织实践技能和效果考核合格后，即可取得中医医师资格及相应的资格证书"

@[norm_projection] def art11p2Projection : LegalModel.EnumerationProjection art11p2Scope :=
  art11p2Mapping.statement .permission "以师承方式学习中医或者经多年实践，医术确有专长的人员"
    (decode := art11p2Mapping.decodeWrapped
      "以师承方式学习中医或者经多年实践，医术确有专长的，由至少二名中医医师推荐，经省级人民政府中医药主管部门组织实践技能和效果考核合格后，即可")
    (prerequisites := ["由至少二名中医医师推荐", "经省级人民政府中医药主管部门组织实践技能和效果考核合格"])
    (quantityConstraint := some "至少二名中医医师推荐")

/-- 第11条第3款国务院中医药主管部门拟订办法报国务院卫生健康主管部门审核发布程序。 -/
@[legal_model, legal_non_action] inductive Art11p3MeasuresProc where
  | draftAndPublishTcmExamMeasures
  deriving DecidableEq, Repr

@[legal_model] def art11p3Scope : LegalModel (List Art11p3MeasuresProc) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 11) "3"
    "本条规定的相关考试、考核办法，由国务院中医药主管部门拟订，报国务院卫生健康主管部门审核、发布。").literalModel
    "相关考试、考核办法由国务院中医药主管部门拟订并报国务院卫生健康主管部门审核发布。"
    "对应第11条第3款。"
    [.draftAndPublishTcmExamMeasures]

@[legal_model] def art11p3Mapping : LegalModel.EnumerationMapping art11p3Scope :=
  art11p3Scope.mapSingle "本条规定的相关考试、考核办法，由国务院中医药主管部门拟订，报国务院卫生健康主管部门审核、发布"

@[norm_projection] def art11p3Projection : LegalModel.EnumerationProjection art11p3Scope :=
  art11p3Mapping.statement .procedure "国务院中医药主管部门"
    (decode := art11p3Mapping.decodeExact
      "拟订相关考试、考核办法，报国务院卫生健康主管部门审核、发布"
      "本条规定的相关考试、考核办法，由国务院中医药主管部门拟订，报国务院卫生健康主管部门审核、发布")

/-- 第13条第1款国家实行医师执业注册制度。 -/
@[legal_model, legal_non_action] inductive Art13p1SystemRule where
  | practiceRegistrationSystem
  deriving DecidableEq, Repr

@[legal_model] def art13p1Scope : LegalModel (List Art13p1SystemRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 13) "1"
    "国家实行医师执业注册制度。").literalModel
    "国家实行医师执业注册制度。"
    "对应第13条第1款。"
    [.practiceRegistrationSystem]

@[legal_model] def art13p1Mapping : LegalModel.EnumerationMapping art13p1Scope :=
  art13p1Scope.mapSingle "国家实行医师执业注册制度"

@[norm_projection] def art13p1Projection : LegalModel.EnumerationProjection art13p1Scope :=
  art13p1Mapping.statement .other "国家"
    (decode := art13p1Mapping.decodeWrapped "国家")

/-- 第13条第2款前句：取得医师资格的申请注册许可。 -/
@[legal_model, legal_non_action] inductive Art13p2ApplyPerm where
  | applyForPracticeRegistration
  deriving DecidableEq, Repr

@[legal_model] def art13p2ApplyScope : LegalModel (List Art13p2ApplyPerm) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 13) "2"
    "取得医师资格的，可以向所在地县级以上地方人民政府卫生健康主管部门申请注册。").literalModel
    "取得医师资格的可以向所在地县级以上地方人民政府卫生健康主管部门申请注册。"
    "对应第13条第2款第1句。"
    [.applyForPracticeRegistration]

@[legal_model] def art13p2ApplyMapping : LegalModel.EnumerationMapping art13p2ApplyScope :=
  art13p2ApplyScope.mapSingle "取得医师资格的，可以向所在地县级以上地方人民政府卫生健康主管部门申请注册"

@[norm_projection] def art13p2ApplyProjection :
    LegalModel.EnumerationProjection art13p2ApplyScope :=
  art13p2ApplyMapping.statement .permission "取得医师资格的人员"
    (decode := art13p2ApplyMapping.decodeWrapped "取得医师资格的，可以")
    (prerequisites := ["取得医师资格"])

/-- 第13条第2款后句：医疗卫生机构集体办理注册手续许可。 -/
@[legal_model, legal_non_action] inductive Art13p2GroupPerm where
  | collectiveRegistrationHandling
  deriving DecidableEq, Repr

@[legal_model] def art13p2GroupScope : LegalModel (List Art13p2GroupPerm) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 13) "2"
    "医疗卫生机构可以为本机构中的申请人集体办理注册手续。").literalModel
    "医疗卫生机构可以为本机构中的申请人集体办理注册手续。"
    "对应第13条第2款第2句。"
    [.collectiveRegistrationHandling]

@[legal_model] def art13p2GroupMapping : LegalModel.EnumerationMapping art13p2GroupScope :=
  art13p2GroupScope.mapSingle "医疗卫生机构可以为本机构中的申请人集体办理注册手续"

@[norm_projection] def art13p2GroupProjection :
    LegalModel.EnumerationProjection art13p2GroupScope :=
  art13p2GroupMapping.statement .permission "医疗卫生机构"
    (decode := art13p2GroupMapping.decodeWrapped "医疗卫生机构可以")

/-- 第13条第3款二十个工作日内准予注册、录入国家信息平台并发证义务。 -/
@[legal_model, legal_non_action] inductive Art13p3RegisterDuty where
  | approveRecordAndIssueCertificate
  deriving DecidableEq, Repr

@[legal_model] def art13p3Scope : LegalModel (List Art13p3RegisterDuty) :=
  ⟨registration.reading, [.approveRecordAndIssueCertificate]⟩

@[legal_model] def art13p3Mapping : LegalModel.EnumerationMapping art13p3Scope :=
  art13p3Scope.mapSingle
    "除有本法规定不予注册的情形外，卫生健康主管部门应当自受理申请之日起二十个工作日内准予注册，将注册信息录入国家信息平台，并发给医师执业证书"

@[norm_projection] def art13p3Projection : LegalModel.EnumerationProjection art13p3Scope :=
  art13p3Mapping.statement .duty "卫生健康主管部门"
    (decode := art13p3Mapping.decodeWrapped
      "除有本法规定不予注册的情形外，卫生健康主管部门应当自受理申请之日起二十个工作日内")
    (prerequisites := ["受理申请", "无本法规定不予注册的情形"])
    (exceptions := ["有本法规定不予注册的情形"])
    (proceduralTiming := some "自受理申请之日起二十个工作日内")
    (quantityConstraint := some "二十个工作日")

/-- 第13条第4款未注册取得医师执业证书不得从事医师执业活动禁令。 -/
@[legal_model, legal_non_action] inductive Art13p4PracticeBar where
  | noUnregisteredPractice
  deriving DecidableEq, Repr

@[legal_model] def art13p4Scope : LegalModel (List Art13p4PracticeBar) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 13) "4"
    "未注册取得医师执业证书，不得从事医师执业活动。").literalModel
    "未注册取得医师执业证书不得从事医师执业活动。"
    "对应第13条第4款。"
    [.noUnregisteredPractice]

@[legal_model] def art13p4Mapping : LegalModel.EnumerationMapping art13p4Scope :=
  art13p4Scope.mapSingle "未注册取得医师执业证书，不得从事医师执业活动"

@[norm_projection] def art13p4Projection : LegalModel.EnumerationProjection art13p4Scope :=
  art13p4Mapping.statement .prohibition "未注册取得医师执业证书的人员"
    (decode := art13p4Mapping.decodeWrapped "未注册取得医师执业证书，不得")
    (prerequisites := ["未注册取得医师执业证书"])

/-- 第13条第5款国务院卫生健康主管部门制定执业注册管理具体办法。 -/
@[legal_model, legal_non_action] inductive Art13p5Rulemaking where
  | formulateRegistrationRules
  deriving DecidableEq, Repr

@[legal_model] def art13p5Scope : LegalModel (List Art13p5Rulemaking) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 13) "5"
    "医师执业注册管理的具体办法，由国务院卫生健康主管部门制定。").literalModel
    "医师执业注册管理具体办法由国务院卫生健康主管部门制定。"
    "对应第13条第5款。"
    [.formulateRegistrationRules]

@[legal_model] def art13p5Mapping : LegalModel.EnumerationMapping art13p5Scope :=
  art13p5Scope.mapSingle "医师执业注册管理的具体办法，由国务院卫生健康主管部门制定"

@[norm_projection] def art13p5Projection : LegalModel.EnumerationProjection art13p5Scope :=
  art13p5Mapping.statement .other "国务院卫生健康主管部门"
    (decode := art13p5Mapping.decodeExact
      "制定医师执业注册管理的具体办法"
      "医师执业注册管理的具体办法，由国务院卫生健康主管部门制定")

/-- 第15条第1款第1句：多点定期执业以一处为主并办手续义务。 -/
@[legal_model, legal_non_action] inductive Art15p1MainInstDuty where
  | designateMainInstitutionAndFile
  deriving DecidableEq, Repr

@[legal_model] def art15p1MainScope : LegalModel (List Art15p1MainInstDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 15) "1"
    "医师在二个以上医疗卫生机构定期执业的，应当以一个医疗卫生机构为主，并按照国家有关规定办理相关手续。").literalModel
    "医师在二个以上医疗卫生机构定期执业的，应当以一个医疗卫生机构为主并按规定办理相关手续。"
    "对应第15条第1款第1句。"
    [.designateMainInstitutionAndFile]

@[legal_model] def art15p1MainMapping : LegalModel.EnumerationMapping art15p1MainScope :=
  art15p1MainScope.mapSingle
    "医师在二个以上医疗卫生机构定期执业的，应当以一个医疗卫生机构为主，并按照国家有关规定办理相关手续"

@[norm_projection] def art15p1MainProjection :
    LegalModel.EnumerationProjection art15p1MainScope :=
  art15p1MainMapping.statement .duty "在二个以上医疗卫生机构定期执业的医师"
    (decode := art15p1MainMapping.decodeWrapped "医师在二个以上医疗卫生机构定期执业的，应当")
    (prerequisites := ["在二个以上医疗卫生机构定期执业"])

/-- 第15条第1款第2句：国家鼓励定期定点到县级以下医疗卫生机构提供医疗卫生服务。 -/
@[legal_model, legal_non_action] inductive Art15p1EncourageRule where
  | encourageGrassrootsService
  deriving DecidableEq, Repr

@[legal_model] def art15p1EncourageScope : LegalModel (List Art15p1EncourageRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 15) "1"
    "国家鼓励医师定期定点到县级以下医疗卫生机构，包括乡镇卫生院、村卫生室、社区卫生服务中心等，提供医疗卫生服务，主执业机构应当支持并提供便利。").literalModel
    "国家鼓励医师定期定点到县级以下医疗卫生机构提供医疗卫生服务，主执业机构应当支持并提供便利。"
    "对应第15条第1款第2句整体抽取记录。"
    [.encourageGrassrootsService]

@[legal_model] def art15p1EncourageMapping : LegalModel.EnumerationMapping art15p1EncourageScope :=
  art15p1EncourageScope.mapSingle
    "国家鼓励医师定期定点到县级以下医疗卫生机构，包括乡镇卫生院、村卫生室、社区卫生服务中心等，提供医疗卫生服务，主执业机构应当支持并提供便利"

@[norm_projection] def art15p1EncourageProjection :
    LegalModel.EnumerationProjection art15p1EncourageScope :=
  art15p1EncourageMapping.statement .other "国家"
    (decode := art15p1EncourageMapping.decodeExact
      "鼓励医师定期定点到县级以下医疗卫生机构提供医疗卫生服务"
      "国家鼓励医师定期定点到县级以下医疗卫生机构，包括乡镇卫生院、村卫生室、社区卫生服务中心等，提供医疗卫生服务，主执业机构应当支持并提供便利")

/-- 第15条第1款第2句末段：主执业机构支持并提供便利义务。 -/
@[legal_model, legal_non_action] inductive Art15p1SupportDuty where
  | mainInstitutionSupportAndFacilitate
  deriving DecidableEq, Repr

@[legal_model] def art15p1SupportScope : LegalModel (List Art15p1SupportDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 15) "1"
    "主执业机构应当支持并提供便利。").literalModel
    "主执业机构应当对医师定期定点下沉基层服务予以支持并提供便利。"
    "对应第15条第1款末句抽取记录。"
    [.mainInstitutionSupportAndFacilitate]

@[legal_model] def art15p1SupportMapping : LegalModel.EnumerationMapping art15p1SupportScope :=
  art15p1SupportScope.mapSingle "主执业机构应当支持并提供便利"

@[norm_projection] def art15p1SupportProjection :
    LegalModel.EnumerationProjection art15p1SupportScope :=
  art15p1SupportMapping.statement .duty "主执业机构"
    (decode := art15p1SupportMapping.decodeWrapped "主执业机构应当")
    (prerequisites := ["医师定期定点到县级以下医疗卫生机构提供医疗卫生服务"])

/-- 第15条第2款加强监督管理保证医疗卫生服务质量义务。 -/
@[legal_model, legal_non_action] inductive Art15p2SuperviseDuty where
  | superviseAndEnsureServiceQuality
  deriving DecidableEq, Repr

@[legal_model] def art15p2Scope : LegalModel (List Art15p2SuperviseDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 15) "2"
    "卫生健康主管部门、医疗卫生机构应当加强对有关医师的监督管理，规范其执业行为，保证医疗卫生服务质量。").literalModel
    "卫生健康主管部门与医疗卫生机构应当加强监督管理并保证医疗卫生服务质量。"
    "对应第15条第2款。"
    [.superviseAndEnsureServiceQuality]

@[legal_model] def art15p2Mapping : LegalModel.EnumerationMapping art15p2Scope :=
  art15p2Scope.mapSingle
    "卫生健康主管部门、医疗卫生机构应当加强对有关医师的监督管理，规范其执业行为，保证医疗卫生服务质量"

@[norm_projection] def art15p2Projection : LegalModel.EnumerationProjection art15p2Scope :=
  art15p2Mapping.statement .duty "卫生健康主管部门、医疗卫生机构"
    (decode := art15p2Mapping.decodeWrapped "卫生健康主管部门、医疗卫生机构应当")

/-- 第17条第1款注销注册并废止医师执业证书事由（含上游抽取省略六项子目引文之边界）。 -/
@[legal_model, legal_non_action] inductive Art17p1CancelRule where
  | cancelRegistrationAndRevokeCert
  deriving DecidableEq, Repr

@[legal_model] def art17p1Scope : LegalModel (List Art17p1CancelRule) :=
  ⟨cancellation.reading, [.cancelRegistrationAndRevokeCert]⟩

@[legal_model] def art17p1Mapping : LegalModel.EnumerationMapping art17p1Scope :=
  art17p1Scope.mapSingle "医师注册后有下列情形之一的，注销注册，废止医师执业证书"

@[norm_projection] def art17p1Projection : LegalModel.EnumerationProjection art17p1Scope :=
  art17p1Mapping.statement .other "卫生健康主管部门"
    (decode := art17p1Mapping.decodeWrapped "医师注册后有下列情形之一的，")
    (prerequisites :=
      ["死亡", "受刑事处罚", "被吊销医师执业证书",
       "医师定期考核不合格，暂停执业活动期满，再次考核仍不合格",
       "中止医师执业活动满二年",
       "法律、行政法规规定不得从事医疗卫生服务或者应当办理注销手续的其他情形"])

/-- 第17条第1款六项法定注销注册事由词项映射（补全上游抽取省略子项原文之完整映射）。 -/
@[legal_model, legal_non_action] inductive Art17p1GroundItem where
  | death
  | criminalPunishment
  | certificateRevoked
  | failedReassessment
  | suspendedTwoYears
  | otherStatutoryGrounds
  deriving DecidableEq, Repr

@[legal_model] def art17p1ItemsScope : LegalModel (List Art17p1GroundItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 17) "1"
    "医师注册后有下列情形之一的，注销注册，废止医师执业证书：\n（一）死亡；\n（二）受刑事处罚；\n（三）被吊销医师执业证书；\n（四）医师定期考核不合格，暂停执业活动期满，再次考核仍不合格；\n（五）中止医师执业活动满二年；\n（六）法律、行政法规规定不得从事医疗卫生服务或者应当办理注销手续的其他情形。").literalModel
    "明列第17条第1款六项法定注销注册与废止执业证书事由。"
    "与统领句投影共同覆盖第17条第1款全部实质原文；受上游抽取省略子项限制保留部分覆盖边界。"
    [.death, .criminalPunishment, .certificateRevoked, .failedReassessment, .suspendedTwoYears, .otherStatutoryGrounds]

@[legal_model] def art17p1ItemsMapping : LegalModel.EnumerationMapping art17p1ItemsScope :=
  art17p1ItemsScope.mapAtoms
    [("死亡", .death),
     ("受刑事处罚", .criminalPunishment),
     ("被吊销医师执业证书", .certificateRevoked),
     ("医师定期考核不合格，暂停执业活动期满，再次考核仍不合格", .failedReassessment),
     ("中止医师执业活动满二年", .suspendedTwoYears),
     ("法律、行政法规规定不得从事医疗卫生服务或者应当办理注销手续的其他情形", .otherStatutoryGrounds)]

/-- 第17条第2款第1分句：所在医疗卫生机构三十日内报告义务。 -/
@[legal_model, legal_non_action] inductive Art17p2ReportDuty where
  | reportWithinThirtyDays
  deriving DecidableEq, Repr

@[legal_model] def art17p2ReportScope : LegalModel (List Art17p2ReportDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 17) "2"
    "有前款规定情形的，医师所在医疗卫生机构应当在三十日内报告准予注册的卫生健康主管部门；").literalModel
    "有前款情形的，医师所在医疗卫生机构应当在三十日内报告准予注册的卫生健康主管部门。"
    "对应第17条第2款第1分句。"
    [.reportWithinThirtyDays]

@[legal_model] def art17p2ReportMapping : LegalModel.EnumerationMapping art17p2ReportScope :=
  art17p2ReportScope.mapSingle
    "有前款规定情形的，医师所在医疗卫生机构应当在三十日内报告准予注册的卫生健康主管部门"

@[norm_projection] def art17p2ReportProjection :
    LegalModel.EnumerationProjection art17p2ReportScope :=
  art17p2ReportMapping.statement .duty "医师所在医疗卫生机构"
    (decode := art17p2ReportMapping.decodeWrapped "有前款规定情形的，医师所在医疗卫生机构应当在三十日内")
    (prerequisites := ["有前款规定情形"])
    (proceduralTiming := some "三十日内")
    (quantityConstraint := some "三十日")

/-- 第17条第2款第2分句：卫生健康主管部门依职权发现后及时通报义务。 -/
@[legal_model, legal_non_action] inductive Art17p2NotifyDuty where
  | timelyNotifyRegisteringAuthority
  deriving DecidableEq, Repr

@[legal_model] def art17p2NotifyScope : LegalModel (List Art17p2NotifyDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 17) "2"
    "卫生健康主管部门依职权发现医师有前款规定情形的，应当及时通报准予注册的卫生健康主管部门。").literalModel
    "卫生健康主管部门依职权发现前款情形的应当及时通报准予注册的卫生健康主管部门。"
    "对应第17条第2款第2分句。"
    [.timelyNotifyRegisteringAuthority]

@[legal_model] def art17p2NotifyMapping : LegalModel.EnumerationMapping art17p2NotifyScope :=
  art17p2NotifyScope.mapSingle
    "卫生健康主管部门依职权发现医师有前款规定情形的，应当及时通报准予注册的卫生健康主管部门"

@[norm_projection] def art17p2NotifyProjection :
    LegalModel.EnumerationProjection art17p2NotifyScope :=
  art17p2NotifyMapping.statement .duty "卫生健康主管部门"
    (decode := art17p2NotifyMapping.decodeWrapped "卫生健康主管部门依职权发现医师有前款规定情形的，应当")
    (prerequisites := ["依职权发现医师有前款规定情形"])
    (proceduralTiming := some "及时")

/-- 第17条第2款第3分句：准予注册的卫生健康主管部门及时注销注册并废止证书义务。 -/
@[legal_model, legal_non_action] inductive Art17p2CancelDuty where
  | timelyCancelRegistration
  deriving DecidableEq, Repr

@[legal_model] def art17p2CancelScope : LegalModel (List Art17p2CancelDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 17) "2"
    "准予注册的卫生健康主管部门应当及时注销注册，废止医师执业证书。").literalModel
    "准予注册的卫生健康主管部门应当及时注销注册并废止医师执业证书。"
    "对应第17条第2款第3分句。"
    [.timelyCancelRegistration]

@[legal_model] def art17p2CancelMapping : LegalModel.EnumerationMapping art17p2CancelScope :=
  art17p2CancelScope.mapSingle "准予注册的卫生健康主管部门应当及时注销注册，废止医师执业证书"

@[norm_projection] def art17p2CancelProjection :
    LegalModel.EnumerationProjection art17p2CancelScope :=
  art17p2CancelMapping.statement .duty "准予注册的卫生健康主管部门"
    (decode := art17p2CancelMapping.decodeWrapped "准予注册的卫生健康主管部门应当")
    (proceduralTiming := some "及时")

/-- 第18条第1款变更注册事项办理变更注册手续义务。 -/
@[legal_model, legal_non_action] inductive Art18p1ChangeDuty where
  | handleChangeRegistration
  deriving DecidableEq, Repr

@[legal_model] def art18p1Scope : LegalModel (List Art18p1ChangeDuty) :=
  ⟨changeRequired.reading, [.handleChangeRegistration]⟩

@[legal_model] def art18p1Mapping : LegalModel.EnumerationMapping art18p1Scope :=
  art18p1Scope.mapSingle
    "医师变更执业地点、执业类别、执业范围等注册事项的，应当依照本法规定到准予注册的卫生健康主管部门办理变更注册手续"

@[norm_projection] def art18p1Projection : LegalModel.EnumerationProjection art18p1Scope :=
  art18p1Mapping.statement .duty "医师"
    (decode := art18p1Mapping.decodeWrapped
      "医师变更执业地点、执业类别、执业范围等注册事项的，应当依照本法规定")
    (prerequisites := ["变更执业地点、执业类别、执业范围等注册事项"])

/-- 第18条第2款豁免办理相关变更注册手续（含上游抽取省略三项子目引文之边界）。 -/
@[legal_model, legal_non_action] inductive Art18p2ExemptRule where
  | exemptFromChangeRegistration
  deriving DecidableEq, Repr

@[legal_model] def art18p2Scope : LegalModel (List Art18p2ExemptRule) :=
  ⟨exceptionApplies.reading, [.exemptFromChangeRegistration]⟩

@[legal_model] def art18p2Mapping : LegalModel.EnumerationMapping art18p2Scope :=
  art18p2Scope.mapSingle "医师从事下列活动的，可以不办理相关变更注册手续"

@[norm_projection] def art18p2Projection : LegalModel.EnumerationProjection art18p2Scope :=
  art18p2Mapping.statement .exemption "医师"
    (decode := art18p2Mapping.decodeWrapped "医师从事下列活动的，可以")
    (prerequisites :=
      ["参加规范化培训、进修、对口支援、会诊、突发事件医疗救援、慈善或者其他公益性医疗、义诊",
       "承担国家任务或者参加政府组织的重要活动等",
       "在医疗联合体内的医疗机构中执业"])

/-- 第18条第2款三项完整分句词项映射（与既有 `terms1`/`terms2`/`terms3` 协同在整款路径 `"2"` 上全覆盖实质原文）。 -/
@[legal_model, legal_non_action] inductive Art18p2ClauseItem where
  | item1FullClause
  | item2FullClause
  | item3FullClause
  deriving DecidableEq, Repr

@[legal_model] def art18p2ClausesScope : LegalModel (List Art18p2ClauseItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 18) "2"
    "医师从事下列活动的，可以不办理相关变更注册手续：\n（一）参加规范化培训、进修、对口支援、会诊、突发事件医疗救援、慈善或者其他公益性医疗、义诊；\n（二）承担国家任务或者参加政府组织的重要活动等；\n（三）在医疗联合体内的医疗机构中执业。").literalModel
    "补齐第18条第2款三项完整分句原文词项映射。"
    "与既有 `terms1`/`terms2`/`terms3` 共同覆盖第18条第2款全部实质原文；受上游抽取省略子项限制保留部分覆盖边界。"
    [.item1FullClause, .item2FullClause, .item3FullClause]

@[legal_model] def art18p2ClausesMapping : LegalModel.EnumerationMapping art18p2ClausesScope :=
  art18p2ClausesScope.mapAtoms
    [("参加规范化培训、进修、对口支援、会诊、突发事件医疗救援、慈善或者其他公益性医疗、义诊", .item1FullClause),
     ("承担国家任务或者参加政府组织的重要活动等", .item2FullClause),
     ("在医疗联合体内的医疗机构中执业", .item3FullClause)]

/-- 第19条申请重新执业考核合格并重新注册程序。 -/
@[legal_model, legal_non_action] inductive Art19ReentryProc where
  | passAssessmentAndReregister
  deriving DecidableEq, Repr

@[legal_model] def art19Scope : LegalModel (List Art19ReentryProc) :=
  ⟨reentry.reading, [.passAssessmentAndReregister]⟩

@[legal_model] def art19Mapping : LegalModel.EnumerationMapping art19Scope :=
  art19Scope.mapSingle
    "中止医师执业活动二年以上或者本法规定不予注册的情形消失，申请重新执业的，应当由县级以上人民政府卫生健康主管部门或者其委托的医疗卫生机构、行业组织考核合格，并依照本法规定重新注册"

@[norm_projection] def art19Projection : LegalModel.EnumerationProjection art19Scope :=
  art19Mapping.statement .procedure "申请重新执业的医师"
    (decode := art19Mapping.decodeWrapped
      "中止医师执业活动二年以上或者本法规定不予注册的情形消失，申请重新执业的，应当")
    (prerequisites := ["中止医师执业活动二年以上或者本法规定不予注册的情形消失"])

/-- 第20条第1款个体行医办理审批或者备案手续义务。 -/
@[legal_model, legal_non_action] inductive Art20p1FormalitiesDuty where
  | completeApprovalOrFiling
  deriving DecidableEq, Repr

@[legal_model] def art20p1Scope : LegalModel (List Art20p1FormalitiesDuty) :=
  ⟨formalities.reading, [.completeApprovalOrFiling]⟩

@[legal_model] def art20p1Mapping : LegalModel.EnumerationMapping art20p1Scope :=
  art20p1Scope.mapSingle "医师个体行医应当依法办理审批或者备案手续"

@[norm_projection] def art20p1Projection : LegalModel.EnumerationProjection art20p1Scope :=
  art20p1Mapping.statement .duty "医师"
    (decode := art20p1Mapping.decodeWrapped "医师个体行医应当")
    (prerequisites := ["个体行医"])

/-- 第20条第2款前段：执业医师个体行医须注册后执业满五年义务。 -/
@[legal_model, legal_non_action] inductive Art20p2FiveYearDuty where
  | fiveYearInstitutionalPractice
  deriving DecidableEq, Repr

@[legal_model] def art20p2FiveYearScope : LegalModel (List Art20p2FiveYearDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 20) "2"
    "执业医师个体行医，须经注册后在医疗卫生机构中执业满五年；").literalModel
    "执业医师个体行医须经注册后在医疗卫生机构中执业满五年。"
    "对应第20条第2款前段。"
    [.fiveYearInstitutionalPractice]

@[legal_model] def art20p2FiveYearMapping : LegalModel.EnumerationMapping art20p2FiveYearScope :=
  art20p2FiveYearScope.mapSingle "执业医师个体行医，须经注册后在医疗卫生机构中执业满五年"

@[norm_projection] def art20p2FiveYearProjection :
    LegalModel.EnumerationProjection art20p2FiveYearScope :=
  art20p2FiveYearMapping.statement .duty "执业医师"
    (decode := art20p2FiveYearMapping.decodeExact
      "经注册后在医疗卫生机构中执业满五年方可个体行医"
      "执业医师个体行医，须经注册后在医疗卫生机构中执业满五年")
    (prerequisites := ["个体行医"])
    (exceptions := ["依照本法第十一条第二款规定取得中医医师资格的人员，按照考核内容进行执业注册后，即可在注册的执业范围内个体行医"])
    (proceduralTiming := some "满五年")
    (quantityConstraint := some "五年")

/-- 第20条第2款后段：第11条第2款专长中医医师注册后在范围内个体行医许可。 -/
@[legal_model, legal_non_action] inductive Art20p2TcmPrivatePerm where
  | tcmSpecialtyPrivatePractice
  deriving DecidableEq, Repr

@[legal_model] def art20p2TcmScope : LegalModel (List Art20p2TcmPrivatePerm) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 20) "2"
    "但是，依照本法第十一条第二款规定取得中医医师资格的人员，按照考核内容进行执业注册后，即可在注册的执业范围内个体行医。").literalModel
    "依照第11条第2款取得中医医师资格的人员按考核内容执业注册后可在注册范围内个体行医。"
    "对应第20条第2款但书。"
    [.tcmSpecialtyPrivatePractice]

@[legal_model] def art20p2TcmMapping : LegalModel.EnumerationMapping art20p2TcmScope :=
  art20p2TcmScope.mapSingle
    "但是，依照本法第十一条第二款规定取得中医医师资格的人员，按照考核内容进行执业注册后，即可在注册的执业范围内个体行医"

@[norm_projection] def art20p2TcmProjection :
    LegalModel.EnumerationProjection art20p2TcmScope :=
  art20p2TcmMapping.statement .permission "依照本法第十一条第二款规定取得中医医师资格的人员"
    (decode := art20p2TcmMapping.decodeWrapped
      "但是，依照本法第十一条第二款规定取得中医医师资格的人员，按照考核内容进行执业注册后，即可")
    (prerequisites := ["按照考核内容进行执业注册后"])

/-- 第20条第3款前段：县级以上地方卫生健康主管部门对个体行医医师监督检查义务。 -/
@[legal_model, legal_non_action] inductive Art20p3InspectDuty where
  | supervisePrivatePhysicians
  deriving DecidableEq, Repr

@[legal_model] def art20p3InspectScope : LegalModel (List Art20p3InspectDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 20) "3"
    "县级以上地方人民政府卫生健康主管部门对个体行医的医师，应当按照国家有关规定实施监督检查，").literalModel
    "县级以上地方人民政府卫生健康主管部门应当对个体行医医师实施监督检查。"
    "对应第20条第3款前段。"
    [.supervisePrivatePhysicians]

@[legal_model] def art20p3InspectMapping : LegalModel.EnumerationMapping art20p3InspectScope :=
  art20p3InspectScope.mapSingle
    "县级以上地方人民政府卫生健康主管部门对个体行医的医师，应当按照国家有关规定实施监督检查"

@[norm_projection] def art20p3InspectProjection :
    LegalModel.EnumerationProjection art20p3InspectScope :=
  art20p3InspectMapping.statement .duty "县级以上地方人民政府卫生健康主管部门"
    (decode := art20p3InspectMapping.decodeWrapped "县级以上地方人民政府卫生健康主管部门对个体行医的医师，应当")
    (prerequisites := ["对个体行医的医师"])

/-- 第20条第3款后段：发现法定注销情形及时注销注册并废止证书义务。 -/
@[legal_model, legal_non_action] inductive Art20p3CancelDuty where
  | timelyCancelPrivateRegistration
  deriving DecidableEq, Repr

@[legal_model] def art20p3CancelScope : LegalModel (List Art20p3CancelDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_076", "2021-08-20"⟩ (.ordinary 20) "3"
    "发现有本法规定注销注册的情形的，应当及时注销注册，废止医师执业证书。").literalModel
    "发现个体行医医师有法定注销注册情形的应当及时注销注册并废止执业证书。"
    "对应第20条第3款后段。"
    [.timelyCancelPrivateRegistration]

@[legal_model] def art20p3CancelMapping : LegalModel.EnumerationMapping art20p3CancelScope :=
  art20p3CancelScope.mapSingle "发现有本法规定注销注册的情形的，应当及时注销注册，废止医师执业证书"

@[norm_projection] def art20p3CancelProjection :
    LegalModel.EnumerationProjection art20p3CancelScope :=
  art20p3CancelMapping.statement .duty "县级以上地方人民政府卫生健康主管部门"
    (decode := art20p3CancelMapping.decodeWrapped "发现有本法规定注销注册的情形的，应当")
    (prerequisites := ["发现有本法规定注销注册的情形"])
    (proceduralTiming := some "及时")

end CnLaw.Semantics.Physicians.Practice
