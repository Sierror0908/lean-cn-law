import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国妇女权益保障法》中的保护义务与请求条件
2022-10-30 修订，2023-01-01 施行。
https://gzca.miit.gov.cn/zwgk/zcwj/zcfg/art/2022/art_47b4c78a8f52484587e1b198c52fa909.html

第21、24至26、29条核对本人决定、机构职责及申请保护的条件。
第56、64、67条核对集体权益和离婚程序。各函数限注明主体的同一事件，
事实未核或证据冲突用 undetermined。否定仅针对所问要件，不判免责。
-/

namespace CnLaw.Semantics.Social.WomenRightsProtection.Safeguards
open CnLaw CnLaw.Organization

@[legal_auxiliary "展开三值析取的成立条件，供多个要件证明使用"]
private theorem orYes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 第21条第3款明列的诊疗类别。 -/
@[legal_model, legal_non_action] inductive Care where
  | reproductiveSurgery | specialExam | specialTreatment
  deriving DecidableEq

@[legal_model] def careTypes : LegalModel (List Care) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2022-10-30", 21, "3"⟩,
        "生育手术、特殊检查或者特殊治疗"⟩
     methods := [.literal]
     conclusion := "三类诊疗任一即可进入本款审查。"
     scopeNote := "分类由医疗事实确定，不推及其他诊疗。" },
   [.reproductiveSurgery, .specialExam, .specialTreatment]⟩

@[legal_model] def careTerms : LegalModel.EnumerationMapping careTypes where
  entries := [("生育手术", [.reproductiveSurgery]), ("特殊检查", [.specialExam]),
    ("特殊治疗", [.specialTreatment])]

/-- 对医疗机构已施行的诊疗，分别判断本人同意缺失、意见冲突下应尊重本人意愿。 -/
@[legal_model] def autonomy :
    LegalModel (Option Care → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2022-10-30", 21, "3"⟩,
        "医疗机构施行生育手术、特殊检查或者特殊治疗时，应当征得妇女本人同意；在妇女与其家属或者关系人意见不一致时，应当尊重妇女本人意愿。"⟩
     methods := [.literal]
     conclusion := "取得本人同意不以有争议为前提。与家属或关系人任一方意见不一致即触发尊重本人意愿的要求。"
     scopeNote := "仅查本款，不裁断紧急救治或代理同意。无法归类返回未决。"
     externalFacts := ["诊疗类别、本人同意、与家属及与关系人意见不一致。"] },
   fun kind consent familyConflict otherConflict =>
     match kind with
     | some k => if k ∈ careTypes.expected then (consent.not, familyConflict.or otherConflict)
                 else (.undetermined, .undetermined)
     | none => (.undetermined, .undetermined)⟩

theorem consent_and_priority (k : Care) (c f r : FactStatus) :
    ((autonomy.expected (some k) c f r).1 = .established ↔ c = .negated) ∧
    ((autonomy.expected (some k) c f r).2 = .established ↔
      f = .established ∨ r = .established) := by
  cases k <;> cases c <;> exact ⟨by simp [autonomy, careTypes, FactStatus.not], orYes f r⟩

theorem unclassified_care (c f r : FactStatus) :
    autonomy.expected none c f r = (.undetermined, .undetermined) := rfl

/-- 学校的制度缺项、个案报告缺项、及时通知监护人的义务。 -/
@[legal_model] def school :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2022-10-30", 24, "2"⟩,
        "学校应当建立有效预防和科学处置性侵害、性骚扰的工作制度。对性侵害、性骚扰女学生的违法犯罪行为，学校不得隐瞒，应当及时通知受害未成年女学生的父母或者其他监护人，向公安机关、教育行政部门报告，并配合相关部门依法处理。"⟩
     methods := [.literal]
     conclusion := "建制不待个案。报告须及两部门，未成年限定通知父母或其他监护人。"
     scopeNote := "限学校。未评价隐瞒、配合处理或通知是否履行。"
     externalFacts := ["制度达标、针对女学生的性侵害或性骚扰违法犯罪行为、受害人未成年、两个报告事实。"] },
   fun system incident minor police education =>
     (system.not, incident.and (police.and education).not, incident.and minor)⟩

theorem dual_report (s m p e : FactStatus) :
    (school.expected s .established m p e).2.1 = .established ↔
      p = .negated ∨ e = .negated := by
  cases p <;> cases e <;> simp [school, FactStatus.and, FactStatus.not]

theorem minor_notice (i m p e : FactStatus) :
    (school.expected .negated i m p e).1 = .established ∧
    ((school.expected .negated i m p e).2.2 = .established ↔
      i = .established ∧ m = .established) :=
  ⟨rfl, FactStatus.and_eq_established_iff _ _⟩

/-- 第25条第2项核查负责主体，第7项在已有受害妇女的场景核查维权支持与疏导。 -/
@[legal_model] def employer :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2022-10-30", 25, "1.7"⟩,
        "（七）支持、协助受害妇女依法维权，必要时为受害妇女提供心理疏导；"⟩
     supporting := [
       ⟨⟨⟨.registered "cn_06_007", "2022-10-30", 25, "1"⟩,
         "用人单位应当采取下列措施预防和制止对妇女的性骚扰:"⟩,
         .relatedProvision, "本条各项义务主体及防治对象。"⟩,
       ⟨⟨⟨.registered "cn_06_007", "2022-10-30", 25, "1.2"⟩,
         "（二）明确负责机构或者人员；"⟩, .relatedProvision, "负责机构与人员择一即可。"⟩]
     methods := [.literal]
     conclusion := "分别查负责主体是否明确、维权支持协助是否缺失、必要的心理疏导是否缺失。必要性只限制疏导。"
     scopeNote := "仅查用人单位这两项，不推断其余措施或处分。"
     externalFacts := ["明确机构、明确人员、支持并协助依法维权、疏导必要性、已提供疏导。"] },
   fun office staff support necessary given =>
     (office.or staff, support.not, necessary.and given.not)⟩

theorem employer_measures (o s a n g : FactStatus) :
    ((employer.expected o s a n g).1 = .established ↔ o = .established ∨ s = .established) ∧
    ((employer.expected o s a n g).2.1 = .established ↔ a = .negated) ∧
    ((employer.expected o s a n g).2.2 = .established ↔ n = .established ∧ g = .negated) := by
  refine ⟨orYes o s, ?_, ?_⟩
  · cases a <;> simp [employer, FactStatus.and, FactStatus.not]
  · cases n <;> cases g <;> simp [employer, FactStatus.and, FactStatus.not]

/-- 住宿经营者的日常安全措施达标与应报而未及时向公安机关报告分别审查。 -/
@[legal_model] def lodging :
    LegalModel (FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2022-10-30", 26, "1"⟩,
        "住宿经营者应当及时准确登记住宿人员信息，健全住宿服务规章制度，加强安全保障措施；发现可能侵害妇女权益的违法犯罪行为，应当及时向公安机关报告。"⟩
     methods := [.literal]
     conclusion := "日常要求包括及时准确登记、健全规章和加强安保。发现法定风险即须及时报告，无须等待损害发生。"
     scopeNote := "限住宿经营者，不评价规章及安保措施的充分性。"
     externalFacts := ["登记及时、登记准确、健全住宿服务规章制度、加强安全保障措施、发现可能侵害妇女权益的违法犯罪行为、及时向公安机关报告。"] },
   fun timely accurate rules security found reported =>
     ((timely.and accurate).and (rules.and security), found.and reported.not)⟩

theorem lodging_checks (t a s b f r : FactStatus) :
    ((lodging.expected t a s b f r).1 = .established ↔
      (t = .established ∧ a = .established) ∧ (s = .established ∧ b = .established)) ∧
    ((lodging.expected t a s b f r).2 = .established ↔ f = .established ∧ r = .negated) := by
  constructor
  · simp only [lodging, FactStatus.and_eq_established_iff]
  · cases f <;> cases r <;> simp [lodging, FactStatus.and, FactStatus.not]

/-- 住宿经营者的日常义务（及时准确登记、健全规章、加强安保）独立于是否发现违法犯罪风险，
    未发现风险绝不免除日常登记、建制与安保义务。 -/
theorem lodging_daily_duty_independent_of_risk (t a s b f₁ f₂ r₁ r₂ : FactStatus) :
    (lodging.expected t a s b f₁ r₁).1 = (lodging.expected t a s b f₂ r₂).1 := rfl

/-- 分别核实实际侵害与现实危险所对应的第1款情境，避免将不同事件拼接。 -/
@[legal_model] def protection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2022-10-30", 29, "2"⟩,
        "妇女遭受上述侵害或者面临上述侵害现实危险的，可以向人民法院申请人身安全保护令。"⟩
     supporting := [⟨⟨⟨.registered "cn_06_007", "2022-10-30", 29, "1"⟩,
       "禁止以恋爱、交友为由或者在终止恋爱关系、离婚之后，纠缠、骚扰妇女，泄露、传播妇女隐私和个人信息。"⟩,
       .relatedProvision, "上述侵害要求所涉行为与相应事由或关系终止后的情境相符。"⟩]
     methods := [.literal]
     conclusion := "实际遭受和面临现实危险各自足以支持申请，各自须关联前款情境。"
     scopeNote := "仅查妇女依本条向法院申请的条件，不判签发。"
     externalFacts := ["实际行为的前款情境、遭受前款行为、危险所涉前款情境、面临前款行为的现实危险。"] },
   fun actualContext suffered riskContext danger =>
     (actualContext.and suffered).or (riskContext.and danger)⟩

theorem application_iff (a s r d : FactStatus) :
    protection.expected a s r d = .established ↔
      (a = .established ∧ s = .established) ∨ (r = .established ∧ d = .established) := by
  simp only [protection, orYes, FactStatus.and_eq_established_iff]

example : protection.expected .negated .established .established .negated = .negated := rfl
example : protection.expected .undetermined .negated .established .established = .established := rfl

/-- 决定援引的理由类别，不是对同一妇女当前婚姻状态的多重断言。 -/
@[legal_model, legal_non_action] inductive Ground where
  | unmarried | marriage | divorce | widowhood | noMale
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2022-10-30", 56, "1"⟩,
        "未婚、结婚、离婚、丧偶、户无男性"⟩
     methods := [.literal]
     conclusion := "五个明列理由均独立受限。"
     scopeNote := "等字涉及的其他理由另核。" },
   [.unmarried, .marriage, .divorce, .widowhood, .noMale]⟩

@[legal_model] def groundTerms : LegalModel.EnumerationMapping grounds where
  entries := [("未婚", [.unmarried]), ("结婚", [.marriage]), ("离婚", [.divorce]),
    ("丧偶", [.widowhood]), ("户无男性", [.noMale])]

/-- 逐项核查决定是否以某理由侵害妇女集体权益。其他理由由外部核定。 -/
@[legal_model] def collective :
    LegalModel (Option Ground → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2022-10-30", 56, "1"⟩,
        "村民自治章程、村规民约，村民会议、村民代表会议的决定以及其他涉及村民利益事项的决定，不得以妇女未婚、结婚、离婚、丧偶、户无男性等为由，侵害妇女在农村集体经济组织中的各项权益。"⟩
     methods := [.literal]
     conclusion := "以明列或经确认属于等字范围的理由侵害权益，触及本款禁止。"
     scopeNote := "限本款章程、民约及决定。逐一理由核查，不决定成员资格。"
     assumptions := ["有明确列举时不读取其他理由判断。未分类且范围不明时该判断取未决。"]
     externalFacts := ["所用理由、未列理由是否在等字范围、因该理由侵害妇女在农村集体经济组织中的权益。"] },
   fun ground otherCovered harm =>
     let covered := match ground with
       | some g => FactStatus.ofBool (decide (g ∈ grounds.expected))
       | none => otherCovered
     covered.and harm⟩

theorem listed_ground (g : Ground) (o h : FactStatus) :
    collective.expected (some g) o h = h := by cases g <;> cases h <;> rfl

theorem other_ground (o h : FactStatus) :
    (collective.expected none o h = .established ↔ o = .established ∧ h = .established) ∧
    collective.expected none .undetermined .established = .undetermined :=
  ⟨FactStatus.and_eq_established_iff _ _, rfl⟩

/-- 核定的保护月序，0 表示确认无相应既往事件，1 为首个保护月。
对应日归入届满的该月，次日进入下一月。未知用 none。 -/
@[legal_model] def windows : LegalModel (Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2022-10-30", 64, "1"⟩,
        "分娩后一年内或者终止妊娠后六个月内"⟩
     methods := [.literal]
     conclusion := "一年按十二个公历月，内含依法核定的最后一日。两类事件分别核算。"
     assumptions := ["月序按各自最近一次事件核定，末日仍计入当月。0 表示无该事件。"]
     scopeNote := "不输入日期，不自行处理起算当日、月末或顺延。"
     externalFacts := ["分娩后及终止妊娠后所处的法定月序。"] },
   fun birth termination =>
     let withinLimit := fun (m : Option Nat) (limit : Nat) =>
       match m with
       | none => FactStatus.undetermined
       | some n => FactStatus.ofBool (decide (0 < n ∧ n ≤ limit))
     (withinLimit birth 12, withinLimit termination 6)⟩

theorem months_iff (b t : Nat) :
    ((windows.expected (some b) (some t)).1 = .established ↔ 1 ≤ b ∧ b ≤ 12) ∧
    ((windows.expected (some b) (some t)).2 = .established ↔ 1 ≤ t ∧ t ≤ 6) := by
  have yes (x : Bool) : FactStatus.ofBool x = .established ↔ x = true := by cases x <;> decide
  simp [windows, yes, Nat.succ_le_iff]

/-- 两个期间末月前后各一月，另一事件的证据不限。 -/
theorem adjacent_months (m : Option Nat) :
    (windows.expected (some 11) m).1 = .established ∧
    (windows.expected (some 12) m).1 = .established ∧
    (windows.expected (some 13) m).1 = .negated ∧
    (windows.expected m (some 5)).2 = .established ∧
    (windows.expected m (some 6)).2 = .established ∧
    (windows.expected m (some 7)).2 = .negated := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem unknown_month (m : Option Nat) :
    (windows.expected none m).1 = .undetermined ∧
    (windows.expected m none).2 = .undetermined := ⟨rfl, rfl⟩

/-- 只问男方提出离婚是否受本条限制。女方提出与法院认定必要分别输入。 -/
@[legal_model] def bar :
    LegalModel (FactStatus → Option Nat → Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2022-10-30", 64, "1"⟩,
        "女方在怀孕期间、分娩后一年内或者终止妊娠后六个月内，男方不得提出离婚；但是，女方提出离婚或者人民法院认为确有必要受理男方离婚请求的除外。"⟩
     methods := [.literal]
     conclusion := "任一保护期间成立且两项例外均排除才确认限制。"
     scopeNote := "仅核本条限制，不判断是否应判离。不同妊娠所生保护期可以重叠。"
     externalFacts := ["怀孕、两个法定月序、女方提出、法院认为确有必要受理男方请求。"] },
   fun pregnant birth termination wife court =>
     let w := windows.expected birth termination
     (pregnant.or (w.1.or w.2)).and (wife.or court).not⟩

theorem bar_iff (p : FactStatus) (b t : Option Nat) (w c : FactStatus) :
    bar.expected p b t w c = .established ↔
      (p = .established ∨ (windows.expected b t).1 = .established ∨
       (windows.expected b t).2 = .established) ∧ w = .negated ∧ c = .negated := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [bar, FactStatus.and_eq_established_iff, orYes, neg, FactStatus.or_eq_negated_iff]

theorem exceptions (p : FactStatus) (b t : Option Nat) (x : FactStatus) :
    bar.expected p b t .established x = .negated ∧
    bar.expected p b t x .established = .negated ∧
    bar.expected .established b t .negated .undetermined = .undetermined := by
  generalize h : windows.expected b t = z
  unfold bar
  simp only [h]
  cases p <;> cases x <;> cases z.1 <;> cases z.2 <;> decide

example : bar.expected .negated (some 0) (some 0) .negated .negated = .negated := rfl
example : bar.expected .negated (some 12) (some 7) .negated .negated = .established := rfl
example : bar.expected .negated (some 13) (some 6) .negated .negated = .established := rfl

/-- 第一项为法院调查取证和有关部门、单位协助的共同触发条件，第二项为双方申报义务。 -/
@[legal_model] def property :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2022-10-30", 67, "1"⟩,
        "离婚诉讼期间，夫妻一方申请查询登记在对方名下财产状况且确因客观原因不能自行收集的，人民法院应当进行调查取证，有关部门和单位应当予以协助。"⟩
     supporting := [⟨⟨⟨.registered "cn_06_007", "2022-10-30", 67, "2"⟩,
       "离婚诉讼期间，夫妻双方均有向人民法院申报全部夫妻共同财产的义务。"⟩,
       .relatedProvision, "双方申报义务独立于查询申请。"⟩]
     methods := [.literal]
     conclusion := "依申请调查和协助须同时符合诉讼期间、查询对象及客观不能自行收集的要求。申报只取决于是否处于离婚诉讼期间。"
     scopeNote := "限夫妻一方申请查询的规则，不判断少分或不分。"
     externalFacts := ["离婚诉讼期间、一方申请查询、所查财产登记在对方名下、确因客观原因不能自行收集。"] },
   fun pending request registered unable =>
     (pending.and (request.and (registered.and unable)), pending)⟩

theorem inquiry_iff (p q r u : FactStatus) :
    (property.expected p q r u).1 = .established ↔
      p = .established ∧ q = .established ∧ r = .established ∧ u = .established := by
  simp only [property, FactStatus.and_eq_established_iff]

theorem disclosure_without_inquiry (r u : FactStatus) :
    property.expected .established .negated r u = (.negated, .established) := rfl

-- 法源定位回归。逐一检查主引和辅引，避免计算不变却错引相邻条款。
example :
    let readings := [careTypes.reading, autonomy.reading, school.reading, employer.reading,
      lodging.reading, protection.reading, grounds.reading, collective.reading,
      windows.reading, bar.reading, property.reading]
    let sources := readings.flatMap fun r => r.source :: r.supporting.map (·.source)
    sources.map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(21, "3"), (21, "3"), (24, "2"), (25, "1.7"), (25, "1"), (25, "1.2"),
       (26, "1"), (29, "2"), (29, "1"), (56, "1"), (56, "1"), (64, "1"),
       (64, "1"), (67, "1"), (67, "2")] := by decide

/-! ## 逐条原文—规则机器核验投影（第 21、24、25、26、29、56、64、67 条） -/

/-- 第 21、24、25、26、29、56、64、67 条规范分句与列举项。 -/
@[legal_model, legal_non_action] inductive SafeguardsClause where
  | art21Para1LifeHealthRight
  | art21Para1AbuseProhibition
  | art21Para2SexSelectionProhibition
  | art21Para3ConsentDuty
  | art21Para3RespectWishDuty
  | art24Para1EducationDuty
  | art24Para2SystemDuty
  | art24Para2NoConcealment
  | art24Para2NotifyReportDuty
  | art24Para3PrivacyDuty
  | art25Para1StemDuty
  | art25Item1Rules
  | art25Item2ResponsibleUnit
  | art25Item3Training
  | art25Item4Security
  | art25Item5ComplaintChannels
  | art25Item6InvestigationProcedure
  | art25Item7SupportAndCounseling
  | art25Item8OtherMeasures
  | art26LodgingDuty
  | art29Para1HarassmentProhibition
  | art29Para2ProtectionOrderRight
  | art56Para1CollectiveProhibition
  | art56Para2HusbandChildrenRight
  | art64DivorceBar
  | art67Para1CourtInquiry
  | art67Para2DeclarationDuty
  | art67Para2ConcealmentPenalty
  deriving DecidableEq, Repr

@[legal_model] def art21Para1RightModel : LegalModel (List SafeguardsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 21 "1" "妇女的生命权、身体权、健康权不受侵犯。").literalModel
    "妇女的生命权、身体权、健康权不受侵犯。"
    "仅核对第 21 条第 1 款前句。"
    [.art21Para1LifeHealthRight]
@[legal_model] def art21Para1RightMap : LegalModel.EnumerationMapping art21Para1RightModel :=
  art21Para1RightModel.mapSingleExplicit "妇女的生命权、身体权、健康权不受侵犯" [.art21Para1LifeHealthRight]
@[norm_projection] def art21Para1RightProjection : LegalModel.EnumerationProjection art21Para1RightModel :=
  art21Para1RightMap.statement .right "妇女"
    (decode := art21Para1RightMap.decodeExact
      "生命权、身体权、健康权不受侵犯"
      "妇女的生命权、身体权、健康权不受侵犯")

@[legal_model] def art21Para1ProhibModel : LegalModel (List SafeguardsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 21 "1" "禁止虐待、遗弃、残害、买卖以及其他侵害女性生命健康权益的行为。").literalModel
    "禁止虐待、遗弃、残害、买卖及其他侵害女性生命健康权益的行为。"
    "仅核对第 21 条第 1 款后句。"
    [.art21Para1AbuseProhibition]
@[legal_model] def art21Para1ProhibMap : LegalModel.EnumerationMapping art21Para1ProhibModel :=
  art21Para1ProhibModel.mapSingleExplicit "禁止虐待、遗弃、残害、买卖以及其他侵害女性生命健康权益的行为" [.art21Para1AbuseProhibition]
@[norm_projection] def art21Para1ProhibProjection : LegalModel.EnumerationProjection art21Para1ProhibModel :=
  art21Para1ProhibMap.statement .prohibition "任何组织和个人"
    (decode := art21Para1ProhibMap.decodeExact
      "虐待、遗弃、残害、买卖以及其他侵害女性生命健康权益的行为"
      "禁止虐待、遗弃、残害、买卖以及其他侵害女性生命健康权益的行为")

@[legal_model] def art21Para2Model : LegalModel (List SafeguardsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 21 "2" "禁止进行非医学需要的胎儿性别鉴定和选择性别的人工终止妊娠。").literalModel
    "禁止非医学需要的胎儿性别鉴定和选择性别的人工终止妊娠。"
    "仅核对第 21 条第 2 款。"
    [.art21Para2SexSelectionProhibition]
@[legal_model] def art21Para2Map : LegalModel.EnumerationMapping art21Para2Model :=
  art21Para2Model.mapSingleExplicit "禁止进行非医学需要的胎儿性别鉴定和选择性别的人工终止妊娠" [.art21Para2SexSelectionProhibition]
@[norm_projection] def art21Para2Projection : LegalModel.EnumerationProjection art21Para2Model :=
  art21Para2Map.statement .prohibition "任何组织和个人"
    (decode := art21Para2Map.decodeExact
      "进行非医学需要的胎儿性别鉴定和选择性别的人工终止妊娠"
      "禁止进行非医学需要的胎儿性别鉴定和选择性别的人工终止妊娠")

@[legal_model] def art21Para3ConsentModel : LegalModel (List SafeguardsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 21 "3" "医疗机构施行生育手术、特殊检查或者特殊治疗时，应当征得妇女本人同意").literalModel
    "医疗机构施行三类诊疗时须征得妇女本人同意。"
    "仅核对第 21 条第 3 款前句。"
    [.art21Para3ConsentDuty]
@[legal_model] def art21Para3ConsentMap : LegalModel.EnumerationMapping art21Para3ConsentModel :=
  art21Para3ConsentModel.mapSingleExplicit "医疗机构施行生育手术、特殊检查或者特殊治疗时，应当征得妇女本人同意" [.art21Para3ConsentDuty]
@[norm_projection] def art21Para3ConsentProjection : LegalModel.EnumerationProjection art21Para3ConsentModel :=
  art21Para3ConsentMap.statement .duty "医疗机构"
    (decode := art21Para3ConsentMap.decodeExact
      "施行生育手术、特殊检查或者特殊治疗时，应当征得妇女本人同意"
      "医疗机构施行生育手术、特殊检查或者特殊治疗时，应当征得妇女本人同意")
    (prerequisites := ["施行生育手术、特殊检查或者特殊治疗"])

@[legal_model] def art21Para3WishModel : LegalModel (List SafeguardsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 21 "3" "在妇女与其家属或者关系人意见不一致时，应当尊重妇女本人意愿。").literalModel
    "在妇女与其家属或者关系人意见不一致时须尊重妇女本人意愿。"
    "仅核对第 21 条第 3 款后句。"
    [.art21Para3RespectWishDuty]
@[legal_model] def art21Para3WishMap : LegalModel.EnumerationMapping art21Para3WishModel :=
  art21Para3WishModel.mapSingleExplicit "在妇女与其家属或者关系人意见不一致时，应当尊重妇女本人意愿" [.art21Para3RespectWishDuty]
@[norm_projection] def art21Para3WishProjection : LegalModel.EnumerationProjection art21Para3WishModel :=
  art21Para3WishMap.statement .duty "医疗机构"
    (decode := art21Para3WishMap.decode)
    (prerequisites := ["妇女与其家属或者关系人意见不一致"])

@[legal_model] def art24Para1Model : LegalModel (List SafeguardsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 24 "1"
    "学校应当根据女学生的年龄阶段，进行生理卫生、心理健康和自我保护教育，在教育、管理、设施等方面采取措施，提高其防范性侵害、性骚扰的自我保护意识和能力，保障女学生的人身安全和身心健康发展。").literalModel
    "学校须按年龄阶段开展保护教育并采取措施保障女学生安全健康。"
    "仅核对第 24 条第 1 款。"
    [.art24Para1EducationDuty]
@[legal_model] def art24Para1Map : LegalModel.EnumerationMapping art24Para1Model :=
  art24Para1Model.mapSingleExplicit
    "学校应当根据女学生的年龄阶段，进行生理卫生、心理健康和自我保护教育，在教育、管理、设施等方面采取措施，提高其防范性侵害、性骚扰的自我保护意识和能力，保障女学生的人身安全和身心健康发展"
    [.art24Para1EducationDuty]
@[norm_projection] def art24Para1Projection : LegalModel.EnumerationProjection art24Para1Model :=
  art24Para1Map.statement .duty "学校"
    (decode := art24Para1Map.decodeExact
      "根据女学生的年龄阶段，进行生理卫生、心理健康和自我保护教育，在教育、管理、设施等方面采取措施，提高其防范性侵害、性骚扰的自我保护意识和能力，保障女学生的人身安全和身心健康发展"
      "学校应当根据女学生的年龄阶段，进行生理卫生、心理健康和自我保护教育，在教育、管理、设施等方面采取措施，提高其防范性侵害、性骚扰的自我保护意识和能力，保障女学生的人身安全和身心健康发展")

@[legal_model] def art24Para2SystemModel : LegalModel (List SafeguardsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 24 "2" "学校应当建立有效预防和科学处置性侵害、性骚扰的工作制度。").literalModel
    "学校须建立预防和处置性侵害、性骚扰的工作制度。"
    "仅核对第 24 条第 2 款首句。"
    [.art24Para2SystemDuty]
@[legal_model] def art24Para2SystemMap : LegalModel.EnumerationMapping art24Para2SystemModel :=
  art24Para2SystemModel.mapSingleExplicit "学校应当建立有效预防和科学处置性侵害、性骚扰的工作制度" [.art24Para2SystemDuty]
@[norm_projection] def art24Para2SystemProjection : LegalModel.EnumerationProjection art24Para2SystemModel :=
  art24Para2SystemMap.statement .duty "学校"
    (decode := art24Para2SystemMap.decodeExact
      "建立有效预防和科学处置性侵害、性骚扰的工作制度"
      "学校应当建立有效预防和科学处置性侵害、性骚扰的工作制度")

@[legal_model] def art24Para2NoConcealModel : LegalModel (List SafeguardsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 24 "2" "对性侵害、性骚扰女学生的违法犯罪行为，学校不得隐瞒").literalModel
    "学校不得隐瞒侵害女学生的违法犯罪行为。"
    "仅核对第 24 条第 2 款次句前半。"
    [.art24Para2NoConcealment]
@[legal_model] def art24Para2NoConcealMap : LegalModel.EnumerationMapping art24Para2NoConcealModel :=
  art24Para2NoConcealModel.mapSingleExplicit "对性侵害、性骚扰女学生的违法犯罪行为，学校不得隐瞒" [.art24Para2NoConcealment]
@[norm_projection] def art24Para2NoConcealProjection : LegalModel.EnumerationProjection art24Para2NoConcealModel :=
  art24Para2NoConcealMap.statement .prohibition "学校"
    (decode := art24Para2NoConcealMap.decodeExact
      "隐瞒对性侵害、性骚扰女学生的违法犯罪行为"
      "对性侵害、性骚扰女学生的违法犯罪行为，学校不得隐瞒")

@[legal_model] def art24Para2NotifyModel : LegalModel (List SafeguardsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 24 "2"
    "应当及时通知受害未成年女学生的父母或者其他监护人，向公安机关、教育行政部门报告，并配合相关部门依法处理。").literalModel
    "学校须及时通知受害未成年女学生监护人、向两部门报告并配合处理。"
    "仅核对第 24 条第 2 款次句后半。"
    [.art24Para2NotifyReportDuty]
@[legal_model] def art24Para2NotifyMap : LegalModel.EnumerationMapping art24Para2NotifyModel :=
  art24Para2NotifyModel.mapSingleExplicit
    "应当及时通知受害未成年女学生的父母或者其他监护人，向公安机关、教育行政部门报告，并配合相关部门依法处理"
    [.art24Para2NotifyReportDuty]
@[norm_projection] def art24Para2NotifyProjection : LegalModel.EnumerationProjection art24Para2NotifyModel :=
  art24Para2NotifyMap.statement .duty "学校"
    (decode := art24Para2NotifyMap.decodeExact
      "及时通知受害未成年女学生的父母或者其他监护人，向公安机关、教育行政部门报告，并配合相关部门依法处理"
      "应当及时通知受害未成年女学生的父母或者其他监护人，向公安机关、教育行政部门报告，并配合相关部门依法处理")
    (proceduralTiming := some "及时")

@[legal_model] def art24Para3Model : LegalModel (List SafeguardsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 24 "3"
    "对遭受性侵害、性骚扰的女学生，学校、公安机关、教育行政部门等相关单位和人员应当保护其隐私和个人信息，并提供必要的保护措施。").literalModel
    "相关单位和人员须保护受害女学生隐私和个人信息并提供必要保护措施。"
    "仅核对第 24 条第 3 款。"
    [.art24Para3PrivacyDuty]
@[legal_model] def art24Para3Map : LegalModel.EnumerationMapping art24Para3Model :=
  art24Para3Model.mapSingleExplicit
    "对遭受性侵害、性骚扰的女学生，学校、公安机关、教育行政部门等相关单位和人员应当保护其隐私和个人信息，并提供必要的保护措施"
    [.art24Para3PrivacyDuty]
@[norm_projection] def art24Para3Projection : LegalModel.EnumerationProjection art24Para3Model :=
  art24Para3Map.statement .duty "学校、公安机关、教育行政部门等相关单位和人员"
    (decode := art24Para3Map.decodeExact
      "保护其隐私和个人信息，并提供必要的保护措施"
      "对遭受性侵害、性骚扰的女学生，学校、公安机关、教育行政部门等相关单位和人员应当保护其隐私和个人信息，并提供必要的保护措施")
    (prerequisites := ["对遭受性侵害、性骚扰的女学生"])

@[legal_model] def art25Para1StemModel : LegalModel (List SafeguardsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 25 "1" "用人单位应当采取下列措施预防和制止对妇女的性骚扰:").literalModel
    "用人单位须采取列举措施预防和制止对妇女的性骚扰。"
    "仅核对第 25 条统领句。"
    [.art25Para1StemDuty]
@[legal_model] def art25Para1StemMap : LegalModel.EnumerationMapping art25Para1StemModel :=
  art25Para1StemModel.mapSingleExplicit "用人单位应当采取下列措施预防和制止对妇女的性骚扰" [.art25Para1StemDuty]
@[norm_projection] def art25Para1StemProjection : LegalModel.EnumerationProjection art25Para1StemModel :=
  art25Para1StemMap.statement .duty "用人单位"
    (decode := art25Para1StemMap.decodeExact
      "采取下列措施预防和制止对妇女的性骚扰：制定禁止性骚扰的规章制度；明确负责机构或者人员；开展预防和制止性骚扰的教育培训活动；采取必要的安全保卫措施；设置投诉电话、信箱等，畅通投诉渠道；建立和完善调查处置程序，及时处置纠纷并保护当事人隐私和个人信息；支持、协助受害妇女依法维权，必要时为受害妇女提供心理疏导；其他合理的预防和制止性骚扰措施"
      "用人单位应当采取下列措施预防和制止对妇女的性骚扰")

@[legal_model] def art25ItemsModel : LegalModel (List SafeguardsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 25 "1"
    "用人单位应当采取下列措施预防和制止对妇女的性骚扰:\n（一）制定禁止性骚扰的规章制度；\n（二）明确负责机构或者人员；\n（三）开展预防和制止性骚扰的教育培训活动；\n（四）采取必要的安全保卫措施；\n（五）设置投诉电话、信箱等，畅通投诉渠道；\n（六）建立和完善调查处置程序，及时处置纠纷并保护当事人隐私和个人信息；\n（七）支持、协助受害妇女依法维权，必要时为受害妇女提供心理疏导；\n（八）其他合理的预防和制止性骚扰措施。").literalModel
    "第 25 条八项列明用人单位预防和制止对妇女的性骚扰措施。"
    "核对第 25 条全部八项全文。"
    [.art25Item1Rules, .art25Item2ResponsibleUnit, .art25Item3Training, .art25Item4Security,
     .art25Item5ComplaintChannels, .art25Item6InvestigationProcedure,
     .art25Item7SupportAndCounseling, .art25Item8OtherMeasures]
@[legal_model] def art25ItemsMap : LegalModel.EnumerationMapping art25ItemsModel :=
  art25ItemsModel.mapAtoms [
    ("（一）制定禁止性骚扰的规章制度", .art25Item1Rules),
    ("（二）明确负责机构或者人员", .art25Item2ResponsibleUnit),
    ("（三）开展预防和制止性骚扰的教育培训活动", .art25Item3Training),
    ("（四）采取必要的安全保卫措施", .art25Item4Security),
    ("（五）设置投诉电话、信箱等，畅通投诉渠道", .art25Item5ComplaintChannels),
    ("（六）建立和完善调查处置程序，及时处置纠纷并保护当事人隐私和个人信息", .art25Item6InvestigationProcedure),
    ("（七）支持、协助受害妇女依法维权，必要时为受害妇女提供心理疏导", .art25Item7SupportAndCounseling),
    ("（八）其他合理的预防和制止性骚扰措施", .art25Item8OtherMeasures)
  ]

/-- 第 26 条整句对照边界说明：上游全国抽取将分号前后并入单条记录并将“发现可能侵害妇女权益的违法犯罪行为”
    记为该单条记录的条件字段；按法条原文与 `lodging` / `lodging_checks` / `lodging_daily_duty_independent_of_risk`，
    该条件仅修饰分号后的及时向公安机关报告义务，不修饰分号前的日常登记、建制与安保义务。 -/
@[legal_model] def art26ClauseModel : LegalModel (List SafeguardsClause) :=
  lodging.reading.source.literalModel
    "住宿经营者须日常及时准确登记、健全规章、加强安保，并在发现可能侵害妇女权益的违法犯罪行为时及时向公安机关报告。"
    "仅核对第 26 条单条抽取对照；抽取条件仅修饰分号后的报告义务，日常登记、建制与安保义务依 `lodging` 独立判断。"
    [.art26LodgingDuty]
@[legal_model] def art26ClauseMap : LegalModel.EnumerationMapping art26ClauseModel :=
  art26ClauseModel.mapSingleExplicit
    "住宿经营者应当及时准确登记住宿人员信息，健全住宿服务规章制度，加强安全保障措施；发现可能侵害妇女权益的违法犯罪行为，应当及时向公安机关报告"
    [.art26LodgingDuty]
@[norm_projection] def art26ClauseProjection : LegalModel.EnumerationProjection art26ClauseModel :=
  art26ClauseMap.statement .duty "住宿经营者"
    (decode := art26ClauseMap.decodeExact
      "及时准确登记住宿人员信息，健全住宿服务规章制度，加强安全保障措施；发现可能侵害妇女权益的违法犯罪行为，及时向公安机关报告"
      "住宿经营者应当及时准确登记住宿人员信息，健全住宿服务规章制度，加强安全保障措施；发现可能侵害妇女权益的违法犯罪行为，应当及时向公安机关报告")
    (prerequisites := ["发现可能侵害妇女权益的违法犯罪行为"])

@[legal_model] def art29Para1Model : LegalModel (List SafeguardsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 29 "1"
    "禁止以恋爱、交友为由或者在终止恋爱关系、离婚之后，纠缠、骚扰妇女，泄露、传播妇女隐私和个人信息。").literalModel
    "禁止以恋爱交友为由或在关系终止后纠缠、骚扰妇女及泄露传播隐私和个人信息。"
    "仅核对第 29 条第 1 款。"
    [.art29Para1HarassmentProhibition]
@[legal_model] def art29Para1Map : LegalModel.EnumerationMapping art29Para1Model :=
  art29Para1Model.mapSingleExplicit
    "禁止以恋爱、交友为由或者在终止恋爱关系、离婚之后，纠缠、骚扰妇女，泄露、传播妇女隐私和个人信息"
    [.art29Para1HarassmentProhibition]
@[norm_projection] def art29Para1Projection : LegalModel.EnumerationProjection art29Para1Model :=
  art29Para1Map.statement .prohibition "任何组织和个人"
    (decode := art29Para1Map.decode)

@[legal_model] def art29Para2Model : LegalModel (List SafeguardsClause) :=
  protection.reading.source.literalModel
    "妇女遭受上述侵害或面临现实危险的可以向人民法院申请人身安全保护令。"
    "仅核对第 29 条第 2 款。"
    [.art29Para2ProtectionOrderRight]
@[legal_model] def art29Para2Map : LegalModel.EnumerationMapping art29Para2Model :=
  art29Para2Model.mapSingleExplicit "妇女遭受上述侵害或者面临上述侵害现实危险的，可以向人民法院申请人身安全保护令" [.art29Para2ProtectionOrderRight]
@[norm_projection] def art29Para2Projection : LegalModel.EnumerationProjection art29Para2Model :=
  art29Para2Map.statement .right "妇女"
    (decode := art29Para2Map.decodeExact
      "向人民法院申请人身安全保护令"
      "妇女遭受上述侵害或者面临上述侵害现实危险的，可以向人民法院申请人身安全保护令")
    (prerequisites := ["遭受上述侵害或者面临上述侵害现实危险"])

@[legal_model] def art56Para1Model : LegalModel (List SafeguardsClause) :=
  collective.reading.source.literalModel
    "村民自治章程、村规民约及相关决定不得以婚育户无男性等为由侵害妇女集体经济组织权益。"
    "仅核对第 56 条第 1 款。"
    [.art56Para1CollectiveProhibition]
@[legal_model] def art56Para1Map : LegalModel.EnumerationMapping art56Para1Model :=
  art56Para1Model.mapSingleExplicit
    "村民自治章程、村规民约，村民会议、村民代表会议的决定以及其他涉及村民利益事项的决定，不得以妇女未婚、结婚、离婚、丧偶、户无男性等为由，侵害妇女在农村集体经济组织中的各项权益"
    [.art56Para1CollectiveProhibition]
@[norm_projection] def art56Para1Projection : LegalModel.EnumerationProjection art56Para1Model :=
  art56Para1Map.statement .prohibition
    "村民自治章程、村规民约，村民会议、村民代表会议的决定以及其他涉及村民利益事项的决定"
    (decode := art56Para1Map.decodeExact
      "以妇女未婚、结婚、离婚、丧偶、户无男性等为由，侵害妇女在农村集体经济组织中的各项权益"
      "村民自治章程、村规民约，村民会议、村民代表会议的决定以及其他涉及村民利益事项的决定，不得以妇女未婚、结婚、离婚、丧偶、户无男性等为由，侵害妇女在农村集体经济组织中的各项权益")

@[legal_model] def art56Para2Model : LegalModel (List SafeguardsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 56 "2"
    "因结婚男方到女方住所落户的，男方和子女享有与所在地农村集体经济组织成员平等的权益。").literalModel
    "因结婚男方到女方住所落户的，男方和子女享有与所在地成员平等的权益。"
    "仅核对第 56 条第 2 款。"
    [.art56Para2HusbandChildrenRight]
@[legal_model] def art56Para2Map : LegalModel.EnumerationMapping art56Para2Model :=
  art56Para2Model.mapSingleExplicit
    "因结婚男方到女方住所落户的，男方和子女享有与所在地农村集体经济组织成员平等的权益"
    [.art56Para2HusbandChildrenRight]
@[norm_projection] def art56Para2Projection : LegalModel.EnumerationProjection art56Para2Model :=
  art56Para2Map.statement .right "因结婚男方到女方住所落户的男方和子女"
    (decode := art56Para2Map.decodeExact
      "享有与所在地农村集体经济组织成员平等的权益"
      "因结婚男方到女方住所落户的，男方和子女享有与所在地农村集体经济组织成员平等的权益")
    (prerequisites := ["因结婚男方到女方住所落户"])

@[legal_model] def art64ClauseModel : LegalModel (List SafeguardsClause) :=
  bar.reading.source.literalModel
    "女方在孕期、分娩后一年内或终止妊娠后六个月内男方不得提出离婚，但书情形除外。"
    "仅核对第 64 条全文。"
    [.art64DivorceBar]
@[legal_model] def art64ClauseMap : LegalModel.EnumerationMapping art64ClauseModel :=
  art64ClauseModel.mapSingleExplicit
    "女方在怀孕期间、分娩后一年内或者终止妊娠后六个月内，男方不得提出离婚；但是，女方提出离婚或者人民法院认为确有必要受理男方离婚请求的除外"
    [.art64DivorceBar]
@[norm_projection] def art64ClauseProjection : LegalModel.EnumerationProjection art64ClauseModel :=
  art64ClauseMap.statement .prohibition "男方"
    (decode := art64ClauseMap.decodeExact
      "提出离婚"
      "女方在怀孕期间、分娩后一年内或者终止妊娠后六个月内，男方不得提出离婚；但是，女方提出离婚或者人民法院认为确有必要受理男方离婚请求的除外")
    (prerequisites := ["女方在怀孕期间、分娩后一年内或者终止妊娠后六个月内"])
    (exceptions := ["女方提出离婚", "人民法院认为确有必要受理男方离婚请求"])
    (proceduralTiming := some "女方怀孕期间、分娩后一年内或终止妊娠后六个月内")

/-- 第 67 条第 1 款对照边界说明：上游全国抽取仅单列人民法院的调查取证动作而未单列有关单位协助主体，
    协助原文仍完整保留在引文映射内；本投影仅核对法院调查取证触发条件，不推定有关单位已履行协助义务。 -/
@[legal_model] def art67Para1Model : LegalModel (List SafeguardsClause) :=
  property.reading.source.literalModel
    "离婚诉讼期间符合条件申请查询对方名下财产状况的，法院须调查取证，有关单位须协助。"
    "仅核对第 67 条第 1 款法院调查取证投影与全句原文映射；有关单位协助义务单独存在于全文，不由此推定已履行。"
    [.art67Para1CourtInquiry]
@[legal_model] def art67Para1Map : LegalModel.EnumerationMapping art67Para1Model :=
  art67Para1Model.mapSingleExplicit
    "离婚诉讼期间，夫妻一方申请查询登记在对方名下财产状况且确因客观原因不能自行收集的，人民法院应当进行调查取证，有关部门和单位应当予以协助"
    [.art67Para1CourtInquiry]
@[norm_projection] def art67Para1Projection : LegalModel.EnumerationProjection art67Para1Model :=
  art67Para1Map.statement .duty "人民法院"
    (decode := art67Para1Map.decodeExact
      "进行调查取证"
      "离婚诉讼期间，夫妻一方申请查询登记在对方名下财产状况且确因客观原因不能自行收集的，人民法院应当进行调查取证，有关部门和单位应当予以协助")
    (prerequisites := ["离婚诉讼期间", "夫妻一方申请查询登记在对方名下财产状况", "确因客观原因不能自行收集"])
    (proceduralTiming := some "离婚诉讼期间")

@[legal_model] def art67Para2DeclModel : LegalModel (List SafeguardsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 67 "2" "离婚诉讼期间，夫妻双方均有向人民法院申报全部夫妻共同财产的义务。").literalModel
    "离婚诉讼期间夫妻双方均有向人民法院申报全部夫妻共同财产的义务。"
    "仅核对第 67 条第 2 款前句。"
    [.art67Para2DeclarationDuty]
@[legal_model] def art67Para2DeclMap : LegalModel.EnumerationMapping art67Para2DeclModel :=
  art67Para2DeclModel.mapSingleExplicit "离婚诉讼期间，夫妻双方均有向人民法院申报全部夫妻共同财产的义务" [.art67Para2DeclarationDuty]
@[norm_projection] def art67Para2DeclProjection : LegalModel.EnumerationProjection art67Para2DeclModel :=
  art67Para2DeclMap.statement .duty "夫妻双方"
    (decode := art67Para2DeclMap.decodeExact
      "向人民法院申报全部夫妻共同财产"
      "离婚诉讼期间，夫妻双方均有向人民法院申报全部夫妻共同财产的义务")
    (prerequisites := ["离婚诉讼期间"])
    (proceduralTiming := some "离婚诉讼期间")

@[legal_model] def art67Para2PenaltyModel : LegalModel (List SafeguardsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 67 "2"
    "一方隐藏、转移、变卖、损毁、挥霍夫妻共同财产，或者伪造夫妻共同债务企图侵占另一方财产的，在离婚分割夫妻共同财产时，对该方可以少分或者不分财产。").literalModel
    "恶意转移损毁共同财产或伪造共同债务的一方在离婚分割时可少分或不分。"
    "仅核对第 67 条第 2 款后句。"
    [.art67Para2ConcealmentPenalty]
@[legal_model] def art67Para2PenaltyMap : LegalModel.EnumerationMapping art67Para2PenaltyModel :=
  art67Para2PenaltyModel.mapSingleExplicit
    "一方隐藏、转移、变卖、损毁、挥霍夫妻共同财产，或者伪造夫妻共同债务企图侵占另一方财产的，在离婚分割夫妻共同财产时，对该方可以少分或者不分财产"
    [.art67Para2ConcealmentPenalty]
@[norm_projection] def art67Para2PenaltyProjection : LegalModel.EnumerationProjection art67Para2PenaltyModel :=
  art67Para2PenaltyMap.statement .penalty
    "隐藏、转移、变卖、损毁、挥霍夫妻共同财产或者伪造夫妻共同债务企图侵占另一方财产的一方"
    (decode := art67Para2PenaltyMap.decodeExact
      "在离婚分割夫妻共同财产时，可以少分或者不分财产"
      "一方隐藏、转移、变卖、损毁、挥霍夫妻共同财产，或者伪造夫妻共同债务企图侵占另一方财产的，在离婚分割夫妻共同财产时，对该方可以少分或者不分财产")
    (prerequisites := ["一方隐藏、转移、变卖、损毁、挥霍夫妻共同财产，或者伪造夫妻共同债务企图侵占另一方财产"])
    (proceduralTiming := some "离婚分割夫妻共同财产时")

end CnLaw.Semantics.Social.WomenRightsProtection.Safeguards
