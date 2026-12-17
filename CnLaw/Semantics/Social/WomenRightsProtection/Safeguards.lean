import CnLaw.Kernel.LegalModel.Attributes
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
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2023-01-01", 21, "3"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2023-01-01", 21, "3"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2023-01-01", 24, "2"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2023-01-01", 25, "1.7"⟩,
        "（七）支持、协助受害妇女依法维权，必要时为受害妇女提供心理疏导；"⟩
     supporting := [
       ⟨⟨⟨.registered "cn_06_007", "2023-01-01", 25, "1"⟩,
         "用人单位应当采取下列措施预防和制止对妇女的性骚扰:"⟩,
         .relatedProvision, "本条各项义务主体及防治对象。"⟩,
       ⟨⟨⟨.registered "cn_06_007", "2023-01-01", 25, "1.2"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2023-01-01", 26, "1"⟩,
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

/-- 分别核实实际侵害与现实危险所对应的第1款情境，避免将不同事件拼接。 -/
@[legal_model] def protection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2023-01-01", 29, "2"⟩,
        "妇女遭受上述侵害或者面临上述侵害现实危险的，可以向人民法院申请人身安全保护令。"⟩
     supporting := [⟨⟨⟨.registered "cn_06_007", "2023-01-01", 29, "1"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2023-01-01", 56, "1"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2023-01-01", 56, "1"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2023-01-01", 64, "1"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2023-01-01", 64, "1"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_06_007", "2023-01-01", 67, "1"⟩,
        "离婚诉讼期间，夫妻一方申请查询登记在对方名下财产状况且确因客观原因不能自行收集的，人民法院应当进行调查取证，有关部门和单位应当予以协助。"⟩
     supporting := [⟨⟨⟨.registered "cn_06_007", "2023-01-01", 67, "2"⟩,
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

end CnLaw.Semantics.Social.WomenRightsProtection.Safeguards
