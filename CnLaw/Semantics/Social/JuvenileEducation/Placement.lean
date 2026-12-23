import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Criminal.GeneralProvisions.Applicability
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国预防未成年人犯罪法》专门学校的送入、转回与救济
2020 年修订，2021-06-01 施行。第38、41、43至46、49条。
先按同一未成年人的事实核查各项条件，再区分申请、评估、决定与实际转回。
三值中否定只否定所问条件。身份存疑或矛盾的证据交外部核实。
-/

namespace CnLaw.Semantics.JuvenileEducation
open CnLaw CnLaw.Organization CnLaw.Semantics.CriminalApplicability

/-! 第38、41、44条。以项为分类单位，同一行为可符合多项。 -/

@[legal_model, legal_non_action] inductive HarmCategory where
  | disorder | controlledItems | violence | property | obsceneMedia | commercialSexOrPerformance | drugs | gambling | other
  deriving DecidableEq

@[legal_model] def categories : LegalModel (List HarmCategory) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2020-12-26", 38, "1"⟩,
        "本法所称严重不良行为，是指未成年人实施的有刑法规定、因不满法定刑事责任年龄不予刑事处罚的行为，以及严重危害社会的下列行为："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 38, "1.1"⟩,
        "（一）结伙斗殴，追逐、拦截他人，强拿硬要或者任意损毁、占用公私财物等寻衅滋事行为；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 38, "1.2"⟩,
        "（二）非法携带枪支、弹药或者弩、匕首等国家规定的管制器具；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 38, "1.3"⟩,
        "（三）殴打、辱骂、恐吓，或者故意伤害他人身体；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 38, "1.4"⟩,
        "（四）盗窃、哄抢、抢夺或者故意损毁公私财物；"⟩, .relatedProvision, "第4项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 38, "1.5"⟩,
        "（五）传播淫秽的读物、音像制品或者信息等；"⟩, .relatedProvision, "第5项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 38, "1.6"⟩,
        "（六）卖淫、嫖娼，或者进行淫秽表演；"⟩, .relatedProvision, "第6项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 38, "1.7"⟩,
        "（七）吸食、注射毒品，或者向他人提供毒品；"⟩, .relatedProvision, "第7项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 38, "1.8"⟩,
        "（八）参与赌博赌资较大；"⟩, .relatedProvision, "第8项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 38, "1.9"⟩,
        "（九）其他严重危害社会的行为。"⟩, .relatedProvision, "第9项。"⟩]
     conclusion := "逐项区分第38条的法定类别，可分别查证。"
     scopeNote := "各类别与共同的严重危害社会条件合并认定。第九项保留开放判断。" },
   [.disorder, .controlledItems, .violence, .property, .obsceneMedia, .commercialSexOrPerformance, .drugs, .gambling, .other]⟩

@[legal_model] def categoriesMapping : LegalModel.EnumerationMapping categories where
  entries := [
    ("结伙斗殴，追逐、拦截他人，强拿硬要或者任意损毁、占用公私财物等寻衅滋事行为", [.disorder]),
    ("非法携带枪支、弹药或者弩、匕首等国家规定的管制器具", [.controlledItems]),
    ("殴打、辱骂、恐吓，或者故意伤害他人身体", [.violence]),
    ("盗窃、哄抢、抢夺或者故意损毁公私财物", [.property]),
    ("传播淫秽的读物、音像制品或者信息等", [.obsceneMedia]),
    ("卖淫、嫖娼，或者进行淫秽表演", [.commercialSexOrPerformance]),
    ("吸食、注射毒品，或者向他人提供毒品", [.drugs]),
    ("参与赌博赌资较大", [.gambling]),
    ("其他严重危害社会的行为", [.other])]

@[legal_model, legal_non_action] inductive Measure where
  | admonition | redress | repentance | reporting | restrictions | counselling | service | observation | other
  deriving DecidableEq

@[legal_model] def measures : LegalModel (List Measure) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2020-12-26", 41, "1"⟩,
        "对有严重不良行为的未成年人，公安机关可以根据具体情况，采取以下矫治教育措施："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 41, "1.1"⟩,
        "（一）予以训诫；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 41, "1.2"⟩,
        "（二）责令赔礼道歉、赔偿损失；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 41, "1.3"⟩,
        "（三）责令具结悔过；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 41, "1.4"⟩,
        "（四）责令定期报告活动情况；"⟩, .relatedProvision, "第4项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 41, "1.5"⟩,
        "（五）责令遵守特定的行为规范，不得实施特定行为、接触特定人员或者进入特定场所；"⟩, .relatedProvision, "第5项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 41, "1.6"⟩,
        "（六）责令接受心理辅导、行为矫治；"⟩, .relatedProvision, "第6项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 41, "1.7"⟩,
        "（七）责令参加社会服务活动；"⟩, .relatedProvision, "第7项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 41, "1.8"⟩,
        "（八）责令接受社会观护，由社会组织、有关机构在适当场所对未成年人进行教育、监督和管束；"⟩, .relatedProvision, "第8项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 41, "1.9"⟩,
        "（九）其他适当的矫治教育措施。"⟩, .relatedProvision, "第9项。"⟩]
     conclusion := "逐项区分第41条的法定类别，可分别查证。"
     scopeNote := "类别指公安机关所选措施的种类。第八项包含实施主体与场所要求，第九项须另核适当性。" },
   [.admonition, .redress, .repentance, .reporting, .restrictions, .counselling, .service, .observation, .other]⟩

@[legal_model] def measuresMapping : LegalModel.EnumerationMapping measures where
  entries := [
    ("予以训诫", [.admonition]),
    ("责令赔礼道歉、赔偿损失", [.redress]),
    ("责令具结悔过", [.repentance]),
    ("责令定期报告活动情况", [.reporting]),
    ("责令遵守特定的行为规范，不得实施特定行为、接触特定人员或者进入特定场所", [.restrictions]),
    ("责令接受心理辅导、行为矫治", [.counselling]),
    ("责令参加社会服务活动", [.service]),
    ("责令接受社会观护，由社会组织、有关机构在适当场所对未成年人进行教育、监督和管束", [.observation]),
    ("其他适当的矫治教育措施", [.other])]

@[legal_model, legal_non_action] inductive Ground where
  | aggravated | repeated | refusal | other
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2020-12-26", 44, "1"⟩,
        "未成年人有下列情形之一的，经专门教育指导委员会评估同意，教育行政部门会同公安机关可以决定将其送入专门学校接受专门教育："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 44, "1.1"⟩,
        "（一）实施严重危害社会的行为，情节恶劣或者造成严重后果；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 44, "1.2"⟩,
        "（二）多次实施严重危害社会的行为；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 44, "1.3"⟩,
        "（三）拒不接受或者配合本法第四十一条规定的矫治教育措施；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 44, "1.4"⟩,
        "（四）法律、行政法规规定的其他情形。"⟩, .relatedProvision, "第4项。"⟩]
     conclusion := "逐项区分第44条的法定类别，可分别查证。"
     scopeNote := "第四项限法律、行政法规规定的情形。第三项须回查措施依据。" },
   [.aggravated, .repeated, .refusal, .other]⟩

@[legal_model] def groundsMapping : LegalModel.EnumerationMapping grounds where
  entries := [
    ("实施严重危害社会的行为，情节恶劣或者造成严重后果", [.aggravated]),
    ("多次实施严重危害社会的行为", [.repeated]),
    ("拒不接受或者配合本法第四十一条规定的矫治教育措施", [.refusal]),
    ("法律、行政法规规定的其他情形", [.other])]

/-! 第38条与第45条共用的年龄原因。刑法第17条沿用已有年龄规则。 -/

/-- 已核定的行为时周岁和完整案情。缺案情时，只有不依赖罪类的年龄段可确定。 -/
@[legal_model] def belowAge : LegalModel (Option Nat → Option AgeFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 17, "5"⟩,
        "因不满十六周岁不予刑事处罚的，责令其父母或者其他监护人加以管教；在必要的时候，依法进行专门矫治教育。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_08_001", "2024-03-01", 17, "1"⟩,
        "已满十六周岁的人犯罪，应当负刑事责任。"⟩, .relatedProvision, "第1款年龄段。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 17, "2"⟩,
        "已满十四周岁不满十六周岁的人，犯故意杀人、故意伤害致人重伤或者死亡、强奸、抢劫、贩卖毒品、放火、爆炸、投放危险物质罪的，应当负刑事责任。"⟩, .relatedProvision, "第2款年龄段。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 17, "3"⟩,
        "已满十二周岁不满十四周岁的人，犯故意杀人、故意伤害罪，致人死亡或者以特别残忍手段致人重伤造成严重残疾，情节恶劣，经最高人民检察院核准追诉的，应当负刑事责任。"⟩, .relatedProvision, "第3款年龄段。"⟩]
     conclusion := "已满含本数，不满不含本数。先核对应行为是否未达责任年龄。"
     scopeNote := "仅对刑法规定的行为核验年龄，不从年龄推断实际处理原因。"
     externalFacts := ["行为时周岁、行为分类、损害、情节及核准追诉事实。"] },
   fun years facts => match years, facts with
   | none, _ => .undetermined
   | some y, some f => .ofBool (!ageCondition y f)
   | some y, none =>
     if y < 12 then .established else if 16 ≤ y then .negated else .undetermined⟩

theorem incomplete_age (f : Option AgeFacts) (y : Nat) :
    belowAge.expected none f = .undetermined ∧
    (belowAge.expected (some y) none = .established ↔ y ≤ 11) ∧
    (belowAge.expected (some y) none = .undetermined ↔ 12 ≤ y ∧ y ≤ 15) ∧
    (belowAge.expected (some y) none = .negated ↔ 16 ≤ y) := by
  by_cases h : y < 12 <;> by_cases k : 16 ≤ y <;> simp [belowAge, h, k] <;> omega

/-- 年龄不足与实际因年龄不罚分别取证。肯定的处理原因与已知行为或年龄冲突时待核。 -/
@[legal_model] def ageGround :
    LegalModel (FactStatus → FactStatus → Option Nat → Option AgeFacts → FactStatus) :=
  ⟨{ source := categories.reading.source
     methods := [.systematic]
     supporting := [⟨belowAge.reading.source, .relatedProvision, "核验不罚的年龄原因。"⟩]
     conclusion := "刑法规定的行为与因年龄不罚须同时成立。"
     scopeNote := "年龄复查用于核对输入，不增加法定要件。"
     externalFacts := ["是否实施刑法规定的行为、是否确因年龄不罚及年龄复查材料。"] },
   fun act reason years facts =>
     let eligible := act.and (belowAge.expected years facts)
     if reason = .established ∧ eligible = .negated then .undetermined else eligible.and reason⟩

theorem age_conflict (y : Nat) (f : AgeFacts) (h : ageCondition y f = true) :
    ageGround.expected .established .established (some y) (some f) = .undetermined := by
  simp [ageGround, belowAge, h, FactStatus.ofBool, FactStatus.and]

theorem age_edges (f : AgeFacts) :
    let test := fun y => ageGround.expected .established .established (some y) (some f)
    test 11 = .established ∧
    (test 12 = .established ↔ exceptionalAtTwelve f = false) ∧
    test 13 = test 12 ∧
    (test 14 = .established ↔ listedAtFourteen f = false) ∧
    test 15 = test 14 ∧ test 16 = .undetermined ∧ test 17 = .undetermined := by
  cases h : exceptionalAtTwelve f <;> cases k : listedAtFourteen f <;>
    simp [ageGround, belowAge, ageCondition, h, k, FactStatus.ofBool, FactStatus.and]

/-- 仅在已核实法定主体时评价本条。 -/
@[legal_auxiliary "三值判断的定义域保护，未确认适用域时不作实体判断"]
def withinScope (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

@[legal_model] def serious :
    LegalModel (FactStatus → FactStatus → FactStatus → (HarmCategory → FactStatus) → FactStatus) :=
  ⟨{ source := categories.reading.source
     methods := [.literal]
     conclusion := "因年龄不罚分支独立。列举分支须有严重社会危害且至少一项成立。"
     scopeNote := "逐行为核验，类别输入仅查分项特有事实，严重危害统一在外层核查。"
     externalFacts := ["未成年人身份、年龄分支结论、严重危害社会及各项符合情况。"] },
   fun minor age harm matchesItem =>
     withinScope minor (age.or (harm.and
       ((categories.expected.map matchesItem).foldr FactStatus.or .negated)))⟩

theorem independent_grounds (items : HarmCategory → FactStatus) (h : FactStatus) :
    serious.expected .established .established h items = .established ∧
    serious.expected .established .negated .negated items = .negated ∧
    serious.expected .established .undetermined .negated items = .undetermined := by
  refine ⟨?_, rfl, rfl⟩
  cases h <;> rfl

example : serious.expected .established .negated .established
    (fun | .other => .undetermined | _ => .negated) = .undetermined := by rfl

example : serious.expected .established .negated .established
    (fun | .gambling => .established | _ => .negated) = .established := by rfl

/-- 对一个具体措施核查授权。selection 是该措施完整符合所选项的证据。 -/
@[legal_model] def policeMeasure :
    LegalModel (FactStatus → FactStatus → Measure → (Measure → FactStatus) → FactStatus) :=
  ⟨{ source := measures.reading.source
     methods := [.systematic]
     supporting := [⟨serious.reading.source, .relatedProvision, "严重不良行为的定义。"⟩]
     conclusion := "公安机关可根据具体情况选择符合该项的措施，其他措施仍须适当。"
     scopeNote := "只问授权，不推定实际采取或拒绝。"
     externalFacts := ["主体为公安机关、严重不良行为、个案中该项要求是否满足。"] },
   fun police status m selection => withinScope police (status.and (selection m))⟩

theorem open_measure (s : FactStatus) (e : Measure → FactStatus) :
    policeMeasure.expected .established s .other e = .established ↔
      s = .established ∧ e .other = .established := FactStatus.and_eq_established_iff _ _

theorem wrong_actor (p s : FactStatus) (m : Measure) (e : Measure → FactStatus)
    (h : p ≠ .established) : policeMeasure.expected p s m e = .undetermined := by
  simp [policeMeasure, withinScope, h]

/-! 送入。申请人与管教事实须对应，三条路径分别输入各自决定前的评估同意。 -/

@[legal_model, legal_non_action] inductive Applicant where
  | family | school
  deriving DecidableEq

@[legal_model] def applicants : LegalModel (List Applicant) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2020-12-26", 43, "1"⟩,
        "对有严重不良行为的未成年人，未成年人的父母或者其他监护人、所在学校无力管教或者管教无效的，可以向教育行政部门提出申请，经专门教育指导委员会评估同意后，由教育行政部门决定送入专门学校接受专门教育。"⟩
     methods := [.literal]
     conclusion := "按父母或者其他监护人、所在学校各自的管教与申请事实核验。"
     scopeNote := "不要求共同申请。" }, [.family, .school]⟩

@[legal_model] def applicantMapping : LegalModel.EnumerationMapping applicants where
  entries := [("父母或者其他监护人", [.family]), ("所在学校", [.school])]

@[legal_model] structure Application where
  unable : FactStatus
  ineffective : FactStatus
  filedWithEducation : FactStatus

@[legal_model] def byApplication :
    LegalModel (FactStatus → (Applicant → Application) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := applicants.reading.source
     methods := [.systematic]
     supporting := [⟨serious.reading.source, .relatedProvision, "适用对象。"⟩]
     conclusion := "任一方无力管教或管教无效并申请，经委员会评估同意后由教育行政部门决定。"
     scopeNote := "仅查送入程序条件，不推定已决定。"
     externalFacts := ["严重不良行为、各方申请及管教事实、先行评估同意、教育行政部门决定权限。"] },
   fun status files consent education =>
     let qualifies := fun a => ((files a).unable.or (files a).ineffective).and (files a).filedWithEducation
     status.and (((qualifies .family).or (qualifies .school)).and (consent.and education))⟩

theorem no_cross_application (c e : FactStatus) :
    byApplication.expected .established
      (fun | .family => ⟨.established, .negated, .negated⟩
           | .school => ⟨.negated, .negated, .established⟩) c e = .negated := by rfl

theorem school_alone (c e : FactStatus) :
    byApplication.expected .established
      (fun | .family => ⟨.undetermined, .undetermined, .undetermined⟩
           | .school => ⟨.negated, .established, .established⟩) c e = .established ↔
      c = .established ∧ e = .established := by cases c <;> cases e <;> decide

@[legal_model, legal_non_action] inductive Decider where
  | education | police
  deriving DecidableEq

@[legal_model] def jointBodies : LegalModel (List Decider) :=
  ⟨{ source := grounds.reading.source
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_06_013", "2020-12-26", 45, "1"⟩,
        "未成年人实施刑法规定的行为、因不满法定刑事责任年龄不予刑事处罚的，经专门教育指导委员会评估同意，教育行政部门会同公安机关可以决定对其进行专门矫治教育。"⟩, .relatedProvision, "专门矫治教育也须会同。"⟩]
     conclusion := "教育行政部门会同公安机关，两者均须参与同一决定。"
     scopeNote := "组织类别不能证明个案管辖或实际会同。" }, [.education, .police]⟩

@[legal_model] def bodyMapping : LegalModel.EnumerationMapping jointBodies where
  entries := [("教育行政部门", [.education]), ("公安机关", [.police])]

@[legal_model, legal_organization_use] def bodyRefs : OrganizationReferences bodyMapping :=
  ⟨fun
    | .education => none
    | .police => some (.organizationType OrganizationAuthority.publicSecurityType)⟩

/-- 每一项对应同一未成年人。拒不接受或配合须针对实际采取的第41条措施。 -/
@[legal_model] structure Circumstances where
  /-- 第一项所查特定行为。多次实施另按行为序列核定。 -/
  seriousHarm : FactStatus
  egregious : FactStatus
  severeResult : FactStatus
  repeatedSeriousHarm : FactStatus
  /-- 已向该人实际提出措施要求，区别于仅有采取措施的权限。 -/
  actualMeasure : FactStatus
  refusedAcceptance : FactStatus
  refusedCooperation : FactStatus
  otherByLawOrRegulation : FactStatus

@[legal_model] def groundStatus :
    LegalModel (Circumstances → FactStatus → Ground → FactStatus) :=
  ⟨{ source := grounds.reading.source
     methods := [.systematic]
     supporting := [⟨policeMeasure.reading.source, .relatedProvision, "拒绝对象须有本条依据。"⟩]
     conclusion := "第一项的两个加重条件共用严重危害前提。第三项要求措施有据、已采取且遭拒。"
     scopeNote := "措施依据取第41条判断。两种拒绝分别核查，不把配合本身视为事由。"
     externalFacts := ["每项的行为、情节、后果、措施实施与拒绝事实及其他法定依据。"] },
   fun g basis => fun
    | .aggravated => g.seriousHarm.and (g.egregious.or g.severeResult)
    | .repeated => g.repeatedSeriousHarm
    | .refusal => basis.and (g.actualMeasure.and (g.refusedAcceptance.or g.refusedCooperation))
    | .other => g.otherByLawOrRegulation⟩

@[legal_model] def jointSchool :
    LegalModel (FactStatus → Circumstances → FactStatus → FactStatus →
      (Decider → FactStatus) → FactStatus) :=
  ⟨{ source := grounds.reading.source
     methods := [.literal]
     conclusion := "四项有一项成立，须另经委员会评估同意及两机关会同，方可决定送入。"
     scopeNote := "不要求先走申请程序。"
     externalFacts := ["未成年人身份、各项事实、措施依据、先行评估同意、同一决定中的机关参与。"] },
   fun minor g basis consent bodies =>
     let anyGround := (grounds.expected.map (groundStatus.expected g basis)).foldr FactStatus.or .negated
     withinScope minor (anyGround.and (consent.and (.all (jointBodies.expected.map bodies))))⟩

/-- 仅拒不配合，其余事由均否。措施适当性可改变送入条件。 -/
theorem refusal_depends_on_measure (proofs : Measure → FactStatus) :
    let g : Circumstances := ⟨.negated, .negated, .negated, .negated,
      .established, .negated, .established, .negated⟩
    jointSchool.expected .established g
      (policeMeasure.expected .established .established .other proofs)
      .established (fun _ => .established) = proofs .other := by
  dsimp only
  generalize h : proofs .other = x
  unfold jointSchool policeMeasure
  simp only [withinScope, ↓reduceIte, h]
  cases x <;> rfl

/-- 分别输出第45条第1款所列条件、并核刑法必要性后的结果。 -/
@[legal_model] def correction :
    LegalModel (FactStatus → FactStatus → (Decider → FactStatus) → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2020-12-26", 45, "1"⟩,
        "未成年人实施刑法规定的行为、因不满法定刑事责任年龄不予刑事处罚的，经专门教育指导委员会评估同意，教育行政部门会同公安机关可以决定对其进行专门矫治教育。"⟩
     methods := [.systematic]
     supporting := [⟨ageGround.reading.source, .relatedProvision, "核验法定年龄原因。"⟩,
       ⟨belowAge.reading.source, .relatedProvision, "刑法另有必要性限定。"⟩]
     conclusion := "因年龄不罚、评估同意与会同决定分别核查。联读刑法时另查必要性。"
     scopeNote := "仅核第一款。必要性不由评估同意自动推出。"
     externalFacts := ["年龄原因分支、决定前委员会评估同意、机关会同及必要性。"] },
   fun age consent bodies necessary =>
     let localRule := age.and (consent.and (.all (jointBodies.expected.map bodies)))
     (localRule, localRule.and necessary)⟩

example : correction.expected .established .undetermined (fun _ => .established) .established =
    (.undetermined, .undetermined) := by rfl

theorem necessity_separate (f : AgeFacts) (n : FactStatus) :
    correction.expected (ageGround.expected .established .established (some 11) (some f))
      .established (fun _ => .established) n = (.established, n) := by cases n <;> rfl

theorem consent_required (files : Applicant → Application) (g : Circumstances)
    (s b a e n : FactStatus) (org : Decider → FactStatus) (c : FactStatus)
    (h : c ≠ .established) :
    byApplication.expected s files c e ≠ .established ∧
    jointSchool.expected .established g b c org ≠ .established ∧
    (correction.expected a c org n).1 ≠ .established := by
  simp only [byApplication, jointSchool, correction, withinScope, ↓reduceIte, ne_eq,
    FactStatus.and_eq_established_iff, h, false_and, and_false, not_false_eq_true, and_self]

theorem missing_police (g : Circumstances) (s a n : FactStatus) :
    let org : Decider → FactStatus := fun | .education => .established | .police => .negated
    jointSchool.expected .established g s .established org = .negated ∧
    correction.expected a .established org n = (.negated, .negated) := by
  dsimp only
  unfold jointSchool correction
  simp only [withinScope, ↓reduceIte]
  generalize (grounds.expected.map (groundStatus.expected g s)).foldr FactStatus.or .negated = v
  cases v <;> cases a <;> constructor <;> rfl

/-! 第46条。以已查明的实际送入路径定位原决定机关，不从可送入推定已送入。 -/
@[legal_model, legal_non_action] inductive Route where
  | application | joint | correctional
  deriving DecidableEq

@[legal_model] def routes : LegalModel (List Route) :=
  ⟨{ source := byApplication.reading.source
     methods := [.systematic]
     supporting := [⟨jointSchool.reading.source, .relatedProvision, "会同送入。"⟩,
       ⟨correction.reading.source, .relatedProvision, "专门矫治教育。"⟩]
     conclusion := "按原决定依据区分申请、会同送入专门教育和专门矫治教育。"
     scopeNote := "不对可同时满足的入校条件设优先顺序。" },
   [.application, .joint, .correctional]⟩

@[legal_model] def routeMapping : LegalModel.EnumerationMapping routes where
  entries := [("提出申请", [.application]), ("可以决定将其送入专门学校接受专门教育", [.joint]),
    ("专门矫治教育", [.correctional])]

/-- 原决定机关的同一性逐一查明，不能仅凭机关类别相同认定。 -/
@[legal_model] def original : LegalModel (Route → (Decider → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2020-12-26", 46, "1"⟩,
        "专门学校应当在每个学期适时提请专门教育指导委员会对接受专门教育的未成年学生的情况进行评估。对经评估适合转回普通学校就读的，专门教育指导委员会应当向原决定机关提出书面建议，由原决定机关决定是否将未成年学生转回普通学校就读。"⟩
     methods := [.systematic]
     supporting := [⟨byApplication.reading.source, .relatedProvision, "申请路径。"⟩,
       ⟨jointSchool.reading.source, .relatedProvision, "会同路径。"⟩,
       ⟨correction.reading.source, .relatedProvision, "矫治路径的原决定主体。"⟩]
     conclusion := "申请路径查原教育行政部门，会同路径还须原公安机关参与。"
     scopeNote := "只核主体，不预断专门矫治教育是否适用转回程序。"
     externalFacts := ["原决定依据、本次参与者是否为作出该决定的机关并依原分工参与。"] },
   fun route same => match route with
   | .application => same .education
   | .joint | .correctional => .all (jointBodies.expected.map same)⟩

theorem original_differs (same : Decider → FactStatus) (he : same .education = .established) :
    original.expected .application same = .established ∧
    original.expected .joint same = same .police ∧
    original.expected .correctional same = same .police := by
  simp [original, jointBodies, FactStatus.all, he, FactStatus.and_established, FactStatus.established_and]

/-- “专门教育”是否涵盖专门矫治教育。肯定、否定为两种候选读法，未定表示尚未采纳。 -/
@[legal_model] def termReview : LegalModel (Route → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := original.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_013", "2020-12-26", 6, "1"⟩,
        "国家加强专门学校建设，对有严重不良行为的未成年人进行专门教育。专门教育是国民教育体系的组成部分，是对有严重不良行为的未成年人进行教育和矫治的重要保护处分措施。"⟩, .relatedProvision, "保护处分功能支持广义候选。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 45, "2"⟩,
        "省级人民政府应当结合本地的实际情况，至少确定一所专门学校按照分校区、分班级等方式设置专门场所，对前款规定的未成年人进行专门矫治教育。"⟩, .relatedProvision, "专门矫治场所在专门学校内。"⟩,
       ⟨⟨⟨.registered "cn_06_013", "2020-12-26", 59, "2"⟩,
        "未成年人接受专门矫治教育、专门教育的记录，以及被行政处罚、采取刑事强制措施和不起诉的记录，适用前款规定。"⟩, .relatedProvision, "记录条款并列两类教育，支持区分。"⟩]
     conclusion := "每学期适时提请评估。第45条学生是否在本款范围内按候选读法分别计算。"
     scopeNote := "否定只表示按该读法不能直接援引本款，不否定其他退出机制。"
     externalFacts := ["本学期仍是接受相应教育的未成年学生。"] },
   fun route inclusive student => withinScope student (match route with
     | .correctional => inclusive
     | _ => .established)⟩

/-- 第一项为委员会提出书面建议的义务，第二项核查是否按顺序完成转回手续。 -/
@[legal_model] def procedure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := original.reading.source
     methods := [.literal]
     conclusion := "评估适合才触发书面建议义务。建议不能替代原决定机关的转回决定。"
     scopeNote := "仅核正常程序，不裁判瑕疵决定效力。"
     externalFacts := ["本款适用、评估适合、其后已向原决定机关书面建议、再后原机关决定转回。"] },
   fun scope suitable written decided =>
     let duty := scope.and suitable
     (duty, duty.and (written.and decided))⟩

/-- 第二款独立以原机关转回决定为触发事实。 -/
@[legal_model] def reception :
    LegalModel (Route → FactStatus → FactStatus → (Decider → FactStatus) →
      FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2020-12-26", 46, "2"⟩,
        "原决定机关决定将未成年学生转回普通学校的，其原所在学校不得拒绝接收；因特殊情况，不适宜转回原所在学校的，由教育行政部门安排转学。"⟩
     methods := [.systematic]
     supporting := [⟨original.reading.source, .relatedProvision, "同一转回程序及原决定机关。"⟩]
     conclusion := "原机关决定转回后，通常原学校不得拒收。特殊情况不宜回原校时由教育行政部门安排转学。"
     scopeNote := "两项输出分别为原校接收与安排转学。机关身份有误或未明时不判决定效力。"
     externalFacts := ["路径、适用读法、学生身份、原机关参与、转回决定和特殊情况不适宜回原校。"] },
   fun route inclusive student same decided special =>
     let validSubject := student.and (original.expected route same)
     let trigger := (termReview.expected route inclusive student).and decided
     (withinScope validSubject (trigger.and special.not), withinScope validSubject (trigger.and special))⟩

theorem wrong_return_body (inclusive decided special : FactStatus) :
    let educationOnly : Decider → FactStatus := fun | .education => .established | .police => .negated
    reception.expected .joint inclusive .established educationOnly decided special =
      (.undetermined, .undetermined) := by rfl

theorem recommendation_insufficient (written : FactStatus) :
    procedure.expected .established .established written .negated =
      (.established, .negated) := by cases written <;> rfl

theorem special_transfer (r : Route) (special : FactStatus) :
    reception.expected r .established .established (fun _ => .established) .established special =
      (special.not, special) := by cases r <;> cases special <;> rfl

theorem correctional_dispute (same : Decider → FactStatus)
    (he : same .education = .established) (hp : same .police = .established) :
    let result := fun reading =>
      reception.expected .correctional reading .established same .established .negated
    result .established = (.established, .negated) ∧
    result .negated = (.negated, .negated) ∧
    result .undetermined = (.undetermined, .negated) := by
  simp only [reception, (original_differs same he).2.2, hp]
  exact ⟨rfl, rfl, rfl⟩

/-! 第49条。对第四章行政决定不服的主体与对象。 -/
@[legal_model, legal_non_action] inductive Challenger where
  | minor | parent | guardian
  deriving DecidableEq

@[legal_model] def challengers : LegalModel (List Challenger) :=
  ⟨{ source := ⟨⟨.registered "cn_06_013", "2020-12-26", 49, "1"⟩,
        "未成年人及其父母或者其他监护人对本章规定的行政决定不服的，可以依法提起行政复议或者行政诉讼。"⟩
     methods := [.literal]
     conclusion := "分别查未成年人、其父母或者其他监护人身份。"
     scopeNote := "不处理诉讼代理。" }, [.minor, .parent, .guardian]⟩

@[legal_model] def challengerMapping : LegalModel.EnumerationMapping challengers where
  entries := [("未成年人", [.minor]), ("父母", [.parent]), ("其他监护人", [.guardian])]

@[legal_model] def relief :
    LegalModel ((Challenger → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := challengers.reading.source
     methods := [.literal]
     conclusion := "列明主体对第四章规定的行政决定不服，可依法申请行政复议或者提起行政诉讼。"
     scopeNote := "仅核共同入口，不判断个案受理、顺序或其他主体另有的救济。"
     externalFacts := ["身份、第四章依据、行政决定性质、不服。"] },
   fun identity chapter administrative objects =>
     withinScope ((challengers.expected.map identity).foldr FactStatus.or .negated)
       (chapter.and (administrative.and objects))⟩

theorem decision_required (id : Challenger → FactStatus) (h : id .minor = .established)
    (c a o : FactStatus) :
    relief.expected id c a o = .established ↔
      c = .established ∧ a = .established ∧ o = .established := by
  simp [relief, challengers, withinScope, h, FactStatus.or, FactStatus.and_eq_established_iff]

theorem chapter_limit (id : Challenger → FactStatus) (a o : FactStatus)
    (h : id .parent = .established ∨ id .guardian = .established) :
    relief.expected id .negated a o = .negated ∧
    relief.expected id .established .undetermined .established = .undetermined ∧
    relief.expected id .established .established .established = .established := by
  have h' : ((challengers.expected.map id).foldr FactStatus.or .negated) = .established := by
    simp only [challengers, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    rcases h with h | h <;> rw [h] <;> cases id .minor <;> cases id .parent <;> rfl
  simp only [relief, h']
  exact ⟨rfl, rfl, rfl⟩

example : relief.expected (fun _ => .negated) .established .established .established =
    .undetermined := by rfl

/-! 定位回归。防止条号漂移、项下依据移到另一条或丢失公安机关引用。 -/
example :
    [categories.reading, measures.reading, applicants.reading, grounds.reading,
      correction.reading, original.reading, reception.reading, challengers.reading,
      belowAge.reading].map (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(38,"1"), (41,"1"), (43,"1"), (44,"1"), (45,"1"), (46,"1"), (46,"2"), (49,"1"), (17,"5")] := by rfl

example :
    [categories.reading, measures.reading, grounds.reading, belowAge.reading,
      jointBodies.reading, termReview.reading].map
      (fun r => r.supporting.map (fun s => s.source.provision.article)) =
    [List.replicate 9 38, List.replicate 9 41, List.replicate 4 44,
      [17,17,17], [45], [6,45,59]] := by rfl

example : bodyRefs.referent .police =
    some (.organizationType OrganizationAuthority.publicSecurityType) := by rfl

/-! ### 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive PlacementClause where
  | art38Para1DefinitionStem
  | art38Item1Disorder
  | art38Item2ControlledItems
  | art38Item3Violence
  | art38Item4Property
  | art38Item5ObsceneMedia
  | art38Item6CommercialSex
  | art38Item7Drugs
  | art38Item8Gambling
  | art38Item9OtherHarm
  | art41Para1MeasuresStem
  | art41Item1Admonition
  | art41Item2Redress
  | art41Item3Repentance
  | art41Item4Reporting
  | art41Item5Restrictions
  | art41Item6Counselling
  | art41Item7SocialService
  | art41Item8Observation
  | art41Item9OtherMeasure
  | art43Para1ApplicationPlacement
  | art44Para1JointPlacementStem
  | art44Item1Aggravated
  | art44Item2Repeated
  | art44Item3Refusal
  | art44Item4OtherByLaw
  | art45Para1CorrectionDecision
  | art45Para2DesignatedSite
  | art45Para3ClosedManagement
  | art45Para3CorrectionDuty
  | art45Para3EducationDuty
  | art46Para1TermAssessment
  | art46Para1WrittenAdvice
  | art46Para1ReturnDecision
  | art46Para2NoRefusalReturn
  | art46Para2SpecialTransfer
  | art49Para1ReviewAndLitigation
  deriving DecidableEq

@[legal_model] def art38Para1StemModel : LegalModel (List PlacementClause) :=
  categories.reading.source.literalModel
    "界定严重不良行为的法定构成。"
    "仅核对第 38 条第 1 款统领句。"
    [.art38Para1DefinitionStem]
@[legal_model] def art38Para1StemMap : LegalModel.EnumerationMapping art38Para1StemModel :=
  art38Para1StemModel.mapSingleExplicit
    "本法所称严重不良行为，是指未成年人实施的有刑法规定、因不满法定刑事责任年龄不予刑事处罚的行为，以及严重危害社会的下列行为"
    [.art38Para1DefinitionStem]
@[norm_projection] def art38Para1StemProjection : LegalModel.EnumerationProjection art38Para1StemModel :=
  art38Para1StemMap.statement .composition "未成年人"
    (decode := art38Para1StemMap.decodeExact
      "严重不良行为是指未成年人实施的有刑法规定、因不满法定刑事责任年龄不予刑事处罚的行为，以及严重危害社会的下列行为"
      "本法所称严重不良行为，是指未成年人实施的有刑法规定、因不满法定刑事责任年龄不予刑事处罚的行为，以及严重危害社会的下列行为")

@[legal_model] def art38Para1ItemsModel : LegalModel (List PlacementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 38 "1"
    "本法所称严重不良行为，是指未成年人实施的有刑法规定、因不满法定刑事责任年龄不予刑事处罚的行为，以及严重危害社会的下列行为：\n（一）结伙斗殴，追逐、拦截他人，强拿硬要或者任意损毁、占用公私财物等寻衅滋事行为；\n（二）非法携带枪支、弹药或者弩、匕首等国家规定的管制器具；\n（三）殴打、辱骂、恐吓，或者故意伤害他人身体；\n（四）盗窃、哄抢、抢夺或者故意损毁公私财物；\n（五）传播淫秽的读物、音像制品或者信息等；\n（六）卖淫、嫖娼，或者进行淫秽表演；\n（七）吸食、注射毒品，或者向他人提供毒品；\n（八）参与赌博赌资较大；\n（九）其他严重危害社会的行为。").literalModel
    "第 38 条九项列明严重危害社会的严重不良行为。"
    "核对第 38 条全部九项全文。"
    [.art38Item1Disorder, .art38Item2ControlledItems, .art38Item3Violence,
     .art38Item4Property, .art38Item5ObsceneMedia, .art38Item6CommercialSex,
     .art38Item7Drugs, .art38Item8Gambling, .art38Item9OtherHarm]
@[legal_model] def art38Para1ItemsMap : LegalModel.EnumerationMapping art38Para1ItemsModel :=
  art38Para1ItemsModel.mapAtoms [
    ("（一）结伙斗殴，追逐、拦截他人，强拿硬要或者任意损毁、占用公私财物等寻衅滋事行为", .art38Item1Disorder),
    ("（二）非法携带枪支、弹药或者弩、匕首等国家规定的管制器具", .art38Item2ControlledItems),
    ("（三）殴打、辱骂、恐吓，或者故意伤害他人身体", .art38Item3Violence),
    ("（四）盗窃、哄抢、抢夺或者故意损毁公私财物", .art38Item4Property),
    ("（五）传播淫秽的读物、音像制品或者信息等", .art38Item5ObsceneMedia),
    ("（六）卖淫、嫖娼，或者进行淫秽表演", .art38Item6CommercialSex),
    ("（七）吸食、注射毒品，或者向他人提供毒品", .art38Item7Drugs),
    ("（八）参与赌博赌资较大", .art38Item8Gambling),
    ("（九）其他严重危害社会的行为", .art38Item9OtherHarm)
  ]

@[legal_model] def art41Para1StemModel : LegalModel (List PlacementClause) :=
  measures.reading.source.literalModel
    "公安机关对有严重不良行为的未成年人可根据具体情况采取矫治教育措施。"
    "仅核对第 41 条第 1 款统领句。"
    [.art41Para1MeasuresStem]
@[legal_model] def art41Para1StemMap : LegalModel.EnumerationMapping art41Para1StemModel :=
  art41Para1StemModel.mapSingleExplicit
    "对有严重不良行为的未成年人，公安机关可以根据具体情况，采取以下矫治教育措施"
    [.art41Para1MeasuresStem]
@[norm_projection] def art41Para1StemProjection : LegalModel.EnumerationProjection art41Para1StemModel :=
  art41Para1StemMap.statement .authority "公安机关"
    (decode := art41Para1StemMap.decodeExact
      "可以根据具体情况，对有严重不良行为的未成年人采取矫治教育措施"
      "对有严重不良行为的未成年人，公安机关可以根据具体情况，采取以下矫治教育措施")
    (prerequisites := ["未成年人有严重不良行为"])

@[legal_model] def art41Para1ItemsModel : LegalModel (List PlacementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 41 "1"
    "对有严重不良行为的未成年人，公安机关可以根据具体情况，采取以下矫治教育措施：\n（一）予以训诫；\n（二）责令赔礼道歉、赔偿损失；\n（三）责令具结悔过；\n（四）责令定期报告活动情况；\n（五）责令遵守特定的行为规范，不得实施特定行为、接触特定人员或者进入特定场所；\n（六）责令接受心理辅导、行为矫治；\n（七）责令参加社会服务活动；\n（八）责令接受社会观护，由社会组织、有关机构在适当场所对未成年人进行教育、监督和管束；\n（九）其他适当的矫治教育措施。").literalModel
    "第 41 条九项列明公安机关可采取的矫治教育措施。"
    "核对第 41 条全部九项全文。"
    [.art41Item1Admonition, .art41Item2Redress, .art41Item3Repentance,
     .art41Item4Reporting, .art41Item5Restrictions, .art41Item6Counselling,
     .art41Item7SocialService, .art41Item8Observation, .art41Item9OtherMeasure]
@[legal_model] def art41Para1ItemsMap : LegalModel.EnumerationMapping art41Para1ItemsModel :=
  art41Para1ItemsModel.mapAtoms [
    ("（一）予以训诫", .art41Item1Admonition),
    ("（二）责令赔礼道歉、赔偿损失", .art41Item2Redress),
    ("（三）责令具结悔过", .art41Item3Repentance),
    ("（四）责令定期报告活动情况", .art41Item4Reporting),
    ("（五）责令遵守特定的行为规范，不得实施特定行为、接触特定人员或者进入特定场所", .art41Item5Restrictions),
    ("（六）责令接受心理辅导、行为矫治", .art41Item6Counselling),
    ("（七）责令参加社会服务活动", .art41Item7SocialService),
    ("（八）责令接受社会观护，由社会组织、有关机构在适当场所对未成年人进行教育、监督和管束", .art41Item8Observation),
    ("（九）其他适当的矫治教育措施", .art41Item9OtherMeasure)
  ]

@[legal_model] def art43Para1Model : LegalModel (List PlacementClause) :=
  applicants.reading.source.literalModel
    "父母或其他监护人、所在学校无力管教或管教无效的可申请送入专门学校。"
    "仅核对第 43 条第 1 款。"
    [.art43Para1ApplicationPlacement]
@[legal_model] def art43Para1Map : LegalModel.EnumerationMapping art43Para1Model :=
  art43Para1Model.mapSingleExplicit
    "对有严重不良行为的未成年人，未成年人的父母或者其他监护人、所在学校无力管教或者管教无效的，可以向教育行政部门提出申请，经专门教育指导委员会评估同意后，由教育行政部门决定送入专门学校接受专门教育"
    [.art43Para1ApplicationPlacement]
@[norm_projection] def art43Para1Projection : LegalModel.EnumerationProjection art43Para1Model :=
  art43Para1Map.statement .permission "未成年人的父母或者其他监护人、所在学校"
    (decode := art43Para1Map.decodeExact
      "可以向教育行政部门提出申请，经专门教育指导委员会评估同意后，由教育行政部门决定送入专门学校接受专门教育"
      "对有严重不良行为的未成年人，未成年人的父母或者其他监护人、所在学校无力管教或者管教无效的，可以向教育行政部门提出申请，经专门教育指导委员会评估同意后，由教育行政部门决定送入专门学校接受专门教育")
    (prerequisites := ["未成年人有严重不良行为", "父母或者其他监护人、所在学校无力管教或者管教无效"])

@[legal_model] def art44Para1StemModel : LegalModel (List PlacementClause) :=
  grounds.reading.source.literalModel
    "具有法定四项情形之一且经评估同意的，教育行政部门会同公安机关可决定送入专门学校。"
    "仅核对第 44 条第 1 款统领句。"
    [.art44Para1JointPlacementStem]
@[legal_model] def art44Para1StemMap : LegalModel.EnumerationMapping art44Para1StemModel :=
  art44Para1StemModel.mapSingleExplicit
    "未成年人有下列情形之一的，经专门教育指导委员会评估同意，教育行政部门会同公安机关可以决定将其送入专门学校接受专门教育"
    [.art44Para1JointPlacementStem]
@[norm_projection] def art44Para1StemProjection : LegalModel.EnumerationProjection art44Para1StemModel :=
  art44Para1StemMap.statement .authority "教育行政部门会同公安机关"
    (decode := art44Para1StemMap.decodeExact
      "经专门教育指导委员会评估同意，可以决定将未成年人送入专门学校接受专门教育"
      "未成年人有下列情形之一的，经专门教育指导委员会评估同意，教育行政部门会同公安机关可以决定将其送入专门学校接受专门教育")
    (prerequisites := ["未成年人有严重不良行为且具有下列情形之一：实施严重危害社会的行为，情节恶劣或者造成严重后果；多次实施严重危害社会的行为；拒不接受或者配合本法第四十一条规定的矫治教育措施；法律、行政法规规定的其他情形", "经专门教育指导委员会评估同意"])

@[legal_model] def art44Para1ItemsModel : LegalModel (List PlacementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 44 "1"
    "未成年人有下列情形之一的，经专门教育指导委员会评估同意，教育行政部门会同公安机关可以决定将其送入专门学校接受专门教育：\n（一）实施严重危害社会的行为，情节恶劣或者造成严重后果；\n（二）多次实施严重危害社会的行为；\n（三）拒不接受或者配合本法第四十一条规定的矫治教育措施；\n（四）法律、行政法规规定的其他情形。").literalModel
    "第 44 条四项列明会同送入专门学校的法定情形。"
    "核对第 44 条全部四项全文。"
    [.art44Item1Aggravated, .art44Item2Repeated, .art44Item3Refusal, .art44Item4OtherByLaw]
@[legal_model] def art44Para1ItemsMap : LegalModel.EnumerationMapping art44Para1ItemsModel :=
  art44Para1ItemsModel.mapAtoms [
    ("（一）实施严重危害社会的行为，情节恶劣或者造成严重后果", .art44Item1Aggravated),
    ("（二）多次实施严重危害社会的行为", .art44Item2Repeated),
    ("（三）拒不接受或者配合本法第四十一条规定的矫治教育措施", .art44Item3Refusal),
    ("（四）法律、行政法规规定的其他情形", .art44Item4OtherByLaw)
  ]

@[legal_model] def art45Para1Model : LegalModel (List PlacementClause) :=
  correction.reading.source.literalModel
    "因不满法定刑事责任年龄不予刑事处罚的，经评估同意后会同决定进行专门矫治教育。"
    "仅核对第 45 条第 1 款。"
    [.art45Para1CorrectionDecision]
@[legal_model] def art45Para1Map : LegalModel.EnumerationMapping art45Para1Model :=
  art45Para1Model.mapSingleExplicit
    "未成年人实施刑法规定的行为、因不满法定刑事责任年龄不予刑事处罚的，经专门教育指导委员会评估同意，教育行政部门会同公安机关可以决定对其进行专门矫治教育"
    [.art45Para1CorrectionDecision]
@[norm_projection] def art45Para1Projection : LegalModel.EnumerationProjection art45Para1Model :=
  art45Para1Map.statement .authority "教育行政部门会同公安机关"
    (decode := art45Para1Map.decodeExact
      "经专门教育指导委员会评估同意，可以决定对未成年人进行专门矫治教育"
      "未成年人实施刑法规定的行为、因不满法定刑事责任年龄不予刑事处罚的，经专门教育指导委员会评估同意，教育行政部门会同公安机关可以决定对其进行专门矫治教育")
    (prerequisites := ["未成年人实施刑法规定的行为、因不满法定刑事责任年龄不予刑事处罚", "经专门教育指导委员会评估同意"])

@[legal_model] def art45Para2Model : LegalModel (List PlacementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 45 "2"
    "省级人民政府应当结合本地的实际情况，至少确定一所专门学校按照分校区、分班级等方式设置专门场所，对前款规定的未成年人进行专门矫治教育。").literalModel
    "省级人民政府至少确定一所专门学校设置专门场所开展专门矫治教育。"
    "仅核对第 45 条第 2 款。"
    [.art45Para2DesignatedSite]
@[legal_model] def art45Para2Map : LegalModel.EnumerationMapping art45Para2Model :=
  art45Para2Model.mapSingleExplicit
    "省级人民政府应当结合本地的实际情况，至少确定一所专门学校按照分校区、分班级等方式设置专门场所，对前款规定的未成年人进行专门矫治教育"
    [.art45Para2DesignatedSite]
@[norm_projection] def art45Para2Projection : LegalModel.EnumerationProjection art45Para2Model :=
  art45Para2Map.statement .duty "省级人民政府"
    (decode := art45Para2Map.decodeExact
      "应当结合本地的实际情况，至少确定一所专门学校按照分校区、分班级等方式设置专门场所，对前款规定的未成年人进行专门矫治教育"
      "省级人民政府应当结合本地的实际情况，至少确定一所专门学校按照分校区、分班级等方式设置专门场所，对前款规定的未成年人进行专门矫治教育")
    (quantityConstraint := some "至少一所专门学校")

@[legal_model] def art45Para3ClosedModel : LegalModel (List PlacementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 45 "3"
    "前款规定的专门场所实行闭环管理，").literalModel
    "专门矫治教育专门场所实行闭环管理。"
    "仅核对第 45 条第 3 款第 1 分句。"
    [.art45Para3ClosedManagement]
@[legal_model] def art45Para3ClosedMap : LegalModel.EnumerationMapping art45Para3ClosedModel :=
  art45Para3ClosedModel.mapSingleExplicit "前款规定的专门场所实行闭环管理" [.art45Para3ClosedManagement]
@[norm_projection] def art45Para3ClosedProjection : LegalModel.EnumerationProjection art45Para3ClosedModel :=
  art45Para3ClosedMap.statement .duty "专门场所"
    (decode := art45Para3ClosedMap.decodeExact
      "实行闭环管理"
      "前款规定的专门场所实行闭环管理")

@[legal_model] def art45Para3CorrectionModel : LegalModel (List PlacementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 45 "3"
    "公安机关、司法行政部门负责未成年人的矫治工作，").literalModel
    "公安机关、司法行政部门负责未成年人的矫治工作。"
    "仅核对第 45 条第 3 款第 2 分句。"
    [.art45Para3CorrectionDuty]
@[legal_model] def art45Para3CorrectionMap : LegalModel.EnumerationMapping art45Para3CorrectionModel :=
  art45Para3CorrectionModel.mapSingleExplicit "公安机关、司法行政部门负责未成年人的矫治工作" [.art45Para3CorrectionDuty]
@[norm_projection] def art45Para3CorrectionProjection : LegalModel.EnumerationProjection art45Para3CorrectionModel :=
  art45Para3CorrectionMap.statement .duty "公安机关、司法行政部门"
    (decode := art45Para3CorrectionMap.decodeExact
      "负责未成年人的矫治工作"
      "公安机关、司法行政部门负责未成年人的矫治工作")

@[legal_model] def art45Para3EduModel : LegalModel (List PlacementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 45 "3"
    "教育行政部门承担未成年人的教育工作。").literalModel
    "教育行政部门承担未成年人的教育工作。"
    "仅核对第 45 条第 3 款第 3 分句。"
    [.art45Para3EducationDuty]
@[legal_model] def art45Para3EduMap : LegalModel.EnumerationMapping art45Para3EduModel :=
  art45Para3EduModel.mapSingleExplicit "教育行政部门承担未成年人的教育工作" [.art45Para3EducationDuty]
@[norm_projection] def art45Para3EduProjection : LegalModel.EnumerationProjection art45Para3EduModel :=
  art45Para3EduMap.statement .duty "教育行政部门"
    (decode := art45Para3EduMap.decodeExact
      "承担未成年人的教育工作"
      "教育行政部门承担未成年人的教育工作")

@[legal_model] def art46Para1AssessModel : LegalModel (List PlacementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 46 "1"
    "专门学校应当在每个学期适时提请专门教育指导委员会对接受专门教育的未成年学生的情况进行评估。").literalModel
    "专门学校每学期适时提请专门教育指导委员会评估未成年学生情况。"
    "仅核对第 46 条第 1 款第 1 句。"
    [.art46Para1TermAssessment]
@[legal_model] def art46Para1AssessMap : LegalModel.EnumerationMapping art46Para1AssessModel :=
  art46Para1AssessModel.mapSingleExplicit
    "专门学校应当在每个学期适时提请专门教育指导委员会对接受专门教育的未成年学生的情况进行评估"
    [.art46Para1TermAssessment]
@[norm_projection] def art46Para1AssessProjection : LegalModel.EnumerationProjection art46Para1AssessModel :=
  art46Para1AssessMap.statement .duty "专门学校"
    (decode := art46Para1AssessMap.decodeExact
      "应当在每个学期适时提请专门教育指导委员会对接受专门教育的未成年学生的情况进行评估"
      "专门学校应当在每个学期适时提请专门教育指导委员会对接受专门教育的未成年学生的情况进行评估")
    (proceduralTiming := some "每个学期")

@[legal_model] def art46Para1AdviceModel : LegalModel (List PlacementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 46 "1"
    "对经评估适合转回普通学校就读的，专门教育指导委员会应当向原决定机关提出书面建议，").literalModel
    "评估适合转回普通学校的由专门教育指导委员会向原决定机关提出书面建议。"
    "仅核对第 46 条第 1 款第 2 分句。"
    [.art46Para1WrittenAdvice]
@[legal_model] def art46Para1AdviceMap : LegalModel.EnumerationMapping art46Para1AdviceModel :=
  art46Para1AdviceModel.mapSingleExplicit
    "对经评估适合转回普通学校就读的，专门教育指导委员会应当向原决定机关提出书面建议"
    [.art46Para1WrittenAdvice]
@[norm_projection] def art46Para1AdviceProjection : LegalModel.EnumerationProjection art46Para1AdviceModel :=
  art46Para1AdviceMap.statement .duty "专门教育指导委员会"
    (decode := art46Para1AdviceMap.decodeExact
      "对经评估适合转回普通学校就读的，应当向原决定机关提出书面建议"
      "对经评估适合转回普通学校就读的，专门教育指导委员会应当向原决定机关提出书面建议")
    (prerequisites := ["经评估适合转回普通学校就读"])

@[legal_model] def art46Para1DecideModel : LegalModel (List PlacementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 46 "1"
    "由原决定机关决定是否将未成年学生转回普通学校就读。").literalModel
    "原决定机关决定是否将未成年学生转回普通学校就读。"
    "仅核对第 46 条第 1 款第 3 分句。"
    [.art46Para1ReturnDecision]
@[legal_model] def art46Para1DecideMap : LegalModel.EnumerationMapping art46Para1DecideModel :=
  art46Para1DecideModel.mapSingleExplicit "由原决定机关决定是否将未成年学生转回普通学校就读" [.art46Para1ReturnDecision]
@[norm_projection] def art46Para1DecideProjection : LegalModel.EnumerationProjection art46Para1DecideModel :=
  art46Para1DecideMap.statement .authority "原决定机关"
    (decode := art46Para1DecideMap.decodeExact
      "决定是否将未成年学生转回普通学校就读"
      "由原决定机关决定是否将未成年学生转回普通学校就读")
    (prerequisites := ["专门教育指导委员会提出书面建议"])

@[legal_model] def art46Para2NoRefusalModel : LegalModel (List PlacementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 46 "2"
    "原决定机关决定将未成年学生转回普通学校的，其原所在学校不得拒绝接收；").literalModel
    "原决定机关决定转回普通学校的，原所在学校不得拒绝接收。"
    "仅核对第 46 条第 2 款第 1 分句。"
    [.art46Para2NoRefusalReturn]
@[legal_model] def art46Para2NoRefusalMap : LegalModel.EnumerationMapping art46Para2NoRefusalModel :=
  art46Para2NoRefusalModel.mapSingleExplicit "原决定机关决定将未成年学生转回普通学校的，其原所在学校不得拒绝接收" [.art46Para2NoRefusalReturn]
@[norm_projection] def art46Para2NoRefusalProjection : LegalModel.EnumerationProjection art46Para2NoRefusalModel :=
  art46Para2NoRefusalMap.statement .prohibition "原所在学校"
    (decode := art46Para2NoRefusalMap.decodeExact
      "不得拒绝接收转回普通学校的未成年学生"
      "原决定机关决定将未成年学生转回普通学校的，其原所在学校不得拒绝接收")
    (prerequisites := ["原决定机关决定将未成年学生转回普通学校"])

@[legal_model] def art46Para2TransferModel : LegalModel (List PlacementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_013", "2020-12-26"⟩ 46 "2"
    "因特殊情况，不适宜转回原所在学校的，由教育行政部门安排转学。").literalModel
    "因特殊情况不适宜转回原所在学校的由教育行政部门安排转学。"
    "仅核对第 46 条第 2 款第 2 分句。"
    [.art46Para2SpecialTransfer]
@[legal_model] def art46Para2TransferMap : LegalModel.EnumerationMapping art46Para2TransferModel :=
  art46Para2TransferModel.mapSingleExplicit "因特殊情况，不适宜转回原所在学校的，由教育行政部门安排转学" [.art46Para2SpecialTransfer]
@[norm_projection] def art46Para2TransferProjection : LegalModel.EnumerationProjection art46Para2TransferModel :=
  art46Para2TransferMap.statement .duty "教育行政部门"
    (decode := art46Para2TransferMap.decodeExact
      "因特殊情况，不适宜转回原所在学校的，由教育行政部门安排转学"
      "因特殊情况，不适宜转回原所在学校的，由教育行政部门安排转学")
    (prerequisites := ["因特殊情况，不适宜转回原所在学校"])

@[legal_model] def art49Para1Model : LegalModel (List PlacementClause) :=
  challengers.reading.source.literalModel
    "未成年人及其父母或其他监护人对第四章行政决定不服的可依法申请行政复议或提起行政诉讼。"
    "仅核对第 49 条第 1 款。"
    [.art49Para1ReviewAndLitigation]
@[legal_model] def art49Para1Map : LegalModel.EnumerationMapping art49Para1Model :=
  art49Para1Model.mapSingleExplicit
    "未成年人及其父母或者其他监护人对本章规定的行政决定不服的，可以依法提起行政复议或者行政诉讼"
    [.art49Para1ReviewAndLitigation]
@[norm_projection] def art49Para1Projection : LegalModel.EnumerationProjection art49Para1Model :=
  art49Para1Map.statement .right "未成年人及其父母或者其他监护人"
    (decode := art49Para1Map.decodeExact
      "对本章规定的行政决定不服的，可以依法提起行政复议或者行政诉讼"
      "未成年人及其父母或者其他监护人对本章规定的行政决定不服的，可以依法提起行政复议或者行政诉讼")
    (prerequisites := ["对本章规定的行政决定不服"])

end CnLaw.Semantics.JuvenileEducation
