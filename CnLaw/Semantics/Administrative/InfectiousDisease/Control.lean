import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.GeneralPrinciples.AdministrativeDivisions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国传染病防治法》分类、报告与控制权限
2025 年修订，2025-09-01 施行。https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2026/art_397cd55d710842979494a429d02fa2be.html

第3、4条分开目录与措施。第45、53、57条分别核对直报、预警和公布。
第58、63、66、67条区分个人措施、地方紧急措施、检疫和封锁，再看解除与劳动保障。
每次核同一事件的一项法律条件。三值中的否定只否定该条件，不推断免责。
身份、类别等输入须经核实，无法确认或证据冲突的事实用未定表示。
-/

namespace CnLaw.Semantics.InfectiousDisease.Control
open CnLaw CnLaw.Organization
open CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Constitution.LocalOrgans

/-- 第3条第5款的目录类别，与实际防控级别分开。 -/
@[legal_model, legal_non_action] inductive Category where
  | a | b | c
  deriving DecidableEq, Repr

@[legal_model] def catalogues : LegalModel (List Category) :=
  ⟨{ source := .inEdition ⟨"cn_04_015", "2025-09-01"⟩ 3 "5"
        "调整甲类传染病目录，由国务院卫生健康主管部门报经国务院批准后予以公布；调整乙类、丙类传染病目录，由国务院卫生健康主管部门批准、公布。"
     methods := [.literal]
     conclusion := "调整目录按甲、乙、丙三类分别核对批准机关。"
     scopeNote := "不涵盖省级管理决定。" }, [.a, .b, .c]⟩

@[legal_model] def catalogueTerms : LegalModel.EnumerationMapping catalogues :=
  { entries := [("甲类传染病目录", [.a]), ("乙类", [.b]), ("丙类传染病目录", [.c])] }

/-- 只核批准环节。两个输入分别是国务院、国务院卫生健康主管部门的批准证据。 -/
@[legal_model] def approval : LegalModel (Option Category → FactStatus → FactStatus → FactStatus) :=
  ⟨{ catalogues.reading with
     conclusion := "甲类须报经国务院批准，乙、丙类由国务院卫生健康主管部门批准。"
     scopeNote := "不据批准推定已公布。未核定目录时不选择机关。" },
   fun category council health => match category with
   | some .a => council
   | some .b | some .c => health
   | none => .undetermined⟩

theorem approval_split (c h : FactStatus) :
    approval.expected (some .a) c h = c ∧ approval.expected (some .b) c h = h ∧
    approval.expected (some .c) c h = h ∧ approval.expected none c h = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 已认定为乙类的疾病在第4条第2款中的位置。 -/
@[legal_model, legal_non_action] inductive BGroup where
  | sars | pulmonaryAnthrax | other
  deriving DecidableEq, Repr

@[legal_model] def bGroups : LegalModel (List BGroup) :=
  ⟨{ source := .inEdition ⟨"cn_04_015", "2025-09-01"⟩ 4 "2"
        "对乙类传染病中的传染性非典型肺炎、炭疽中的肺炭疽，采取本法规定的甲类传染病预防、控制措施。其他乙类传染病需要采取本法规定的甲类传染病预防、控制措施的，依照前款规定的程序批准、公布。"
     methods := [.literal]
     conclusion := "肺炭疽单列，不能把全部炭疽都列入直接适用组。"
     scopeNote := "其他乙类作为剩余类别。" }, [.sars, .pulmonaryAnthrax, .other]⟩

@[legal_model] def bTerms : LegalModel.EnumerationMapping bGroups :=
  { entries := [("传染性非典型肺炎", [.sars]), ("炭疽中的肺炭疽", [.pulmonaryAnthrax]),
      ("其他乙类传染病", [.other])] }

/-- 核对第4条初始适用依据，后续解除与地方预先措施另查。 -/
@[legal_model] def initialA :
    LegalModel (Option BGroup → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := bGroups.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_015", "2025-09-01"⟩ 4 "1"
        "突发原因不明的传染病需要采取本法规定的甲类传染病预防、控制措施的，国务院疾病预防控制部门及时提出建议，由国务院卫生健康主管部门报经国务院批准后予以公布。", .relatedProvision, "其他乙类援引的报批和公布程序。"⟩,
       ⟨.inEdition ⟨"cn_04_015", "2025-09-01"⟩ 4 "4"
        "依照本法规定采取甲类传染病预防、控制措施的传染病，适用本法有关甲类传染病的规定。", .relatedProvision, "依法采取甲类措施后适用甲类规定。"⟩]
     conclusion := "两种明列疾病直接适用，其他乙类须有需要且按前款程序批准、公布。"
     scopeNote := "不改变乙类目录归属，不判断解除后的现状。"
     externalFacts := ["乙类分组、必要性、履行建议和报批程序获国务院批准、主管部门在批准后公布。"] },
   fun group need approved published => match group with
   | some .sars | some .pulmonaryAnthrax => .established
   | some .other => (need.and approved).and published
   | none => .undetermined⟩

theorem b_exception (n a p : FactStatus) :
    initialA.expected (some .sars) n a p = .established ∧
    initialA.expected (some .pulmonaryAnthrax) n a p = .established ∧
    (initialA.expected (some .other) n a p = .established ↔
      (n = .established ∧ a = .established) ∧ p = .established) ∧
    initialA.expected none n a p = .undetermined := by
  simp [initialA, FactStatus.and_eq_established_iff]

/-- 第4条层面的解除程序，不代替个人医学判断。 -/
@[legal_model] def liftA :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_015", "2025-09-01"⟩ 4 "3"
        "需要解除依照本条规定采取的甲类传染病预防、控制措施的，国务院疾病预防控制部门及时提出建议，由国务院卫生健康主管部门报经国务院批准后予以公布。"
     methods := [.literal]
     conclusion := "需解除时，核国务院疾控部门及时建议、卫生健康主管部门报经国务院批准和随后公布。"
     scopeNote := "仅检查第4条措施的解除需要及程序要件，不从未完成推出个案必须继续隔离。" },
   fun need advice approved published => ((need.and advice).and approved).and published⟩

theorem lift_sequence (n s a p : FactStatus) :
    liftA.expected n s a p = .established ↔
      ((n = .established ∧ s = .established) ∧ a = .established) ∧ p = .established := by
  simp [liftA, FactStatus.and_eq_established_iff]

/-- 每次核对一个已完成的网络直报。两档触发事实可同时成立。 -/
@[legal_model] def directReport :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_015", "2025-09-01"⟩ 45 "2"
        "疾病预防控制机构、医疗机构和采供血机构及其执行职务的人员发现甲类传染病患者、病原携带者、疑似患者或者新发传染病、突发原因不明的传染病，以及其他传染病暴发、流行时，应当于两小时内进行网络直报；发现乙类传染病患者、疑似患者或者国务院疾病预防控制部门规定需要报告的乙类传染病病原携带者时，应当于二十四小时内进行网络直报；发现丙类传染病患者时，应当于二十四小时内进行网络直报。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_015", "2025-09-01"⟩ 4 "4"
        "依照本法规定采取甲类传染病预防、控制措施的传染病，适用本法有关甲类传染病的规定。", .relatedProvision, "甲类规定适用范围。"⟩]
     conclusion := "同一发现同时触发两档时，须同时满足，故取较短时限。"
     scopeNote := "无已确定时限时不判合时。仅核第2款，不推断未报责任。"
     assumptions := ["自发现至直报完成的精确整秒，内含本数，不截去小数。"]
     externalFacts := ["主体是否属于本款、两小时事由、二十四小时事由、已过秒数。"] },
   fun subject urgent ordinary elapsed => match subject, elapsed with
   | .established, some seconds =>
     let short := FactStatus.ofBool (decide (seconds ≤ 7200))
     let long := FactStatus.ofBool (decide (seconds ≤ 86400))
     match urgent, ordinary with
     | .established, _ => short
     | .negated, .established => long
     | .undetermined, .established => if short = long then short else .undetermined
     | _, _ => .undetermined
   | _, _ => .undetermined⟩

theorem report_limits (d : Nat) (ordinary : FactStatus) :
    (directReport.expected .established .established ordinary (some d) = .established ↔ d ≤ 7200) ∧
    (directReport.expected .established .negated .established (some d) = .established ↔ d ≤ 86400) := by
  by_cases h : d ≤ 7200 <;> by_cases k : d ≤ 86400 <;>
    simp [directReport, FactStatus.ofBool, h, k]

theorem report_edges (o : FactStatus) :
    directReport.expected .established .established o (some 0) = .established ∧
    directReport.expected .established .established o (some 7199) = .established ∧
    directReport.expected .established .established o (some 7200) = .established ∧
    directReport.expected .established .established o (some 7201) = .negated ∧
    directReport.expected .established .negated .established (some 86399) = .established ∧
    directReport.expected .established .negated .established (some 86400) = .established ∧
    directReport.expected .established .negated .established (some 86401) = .negated := by
  cases o <;> decide

theorem missing_time (s u o : FactStatus) :
    directReport.expected s u o none = .undetermined := by
  cases s <;> rfl

theorem report_unknown (u o : FactStatus) (d : Nat) (lo : 7200 < d) (hi : d ≤ 86400) :
    directReport.expected .negated u o (some d) = .undetermined ∧
    directReport.expected .established .undetermined .established (some d) = .undetermined := by
  simp [directReport, Nat.not_le.mpr lo, hi, FactStatus.ofBool]

/-- 第45条第2款的个案身份按发现时点确定。 -/
@[legal_model, legal_non_action] inductive Person where
  | patient | suspect | carrier
  deriving DecidableEq, Repr

@[legal_model] def persons : LegalModel (List Person) :=
  ⟨{ source := .inEdition ⟨"cn_04_015", "2025-09-01"⟩ 45 "2"
        "发现乙类传染病患者、疑似患者或者国务院疾病预防控制部门规定需要报告的乙类传染病病原携带者时，应当于二十四小时内进行网络直报"
     methods := [.literal]
     conclusion := "区分乙类患者、疑似患者与携带者，携带者是否指定须报另查。"
     scopeNote := "仅列身份，不据此认定携带者一律应报。" }, [.patient, .suspect, .carrier]⟩

@[legal_model] def personTerms : LegalModel.EnumerationMapping persons :=
  { entries := [("乙类传染病患者", [.patient]), ("疑似患者", [.suspect]),
      ("乙类传染病病原携带者", [.carrier])] }

/-- 对已核定甲乙丙类别的个案，计算两档触发条件。 -/
@[legal_model] def caseReport :
    LegalModel (Category → Person → FactStatus → FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ directReport.reading with
     conclusion := "甲类三种身份均入短档，乙类携带者另核指定，丙类通常档只列患者。另有短档事由时同时核对。"
     scopeNote := "限第2款适格主体和已核实类别、身份。类别或身份未核时可用直报模型分别传入未定的触发事实。"
     externalFacts := ["目录类别、个案身份、乙类携带者指定、发现时另适用甲类规定、新发或暴发流行等独立短档事由、秒数。"] },
   fun category person designated appliesA emergency =>
     let urgent := match category with
       | .a => FactStatus.established
       | _ => appliesA.or emergency
     let ordinary := match category, person with
       | .b, .carrier => designated
       | .b, _ | .c, .patient => FactStatus.established
       | _, _ => FactStatus.negated
     directReport.expected .established urgent ordinary⟩

theorem case_missing (k : Category) (who : Person) (d a e : FactStatus) :
    caseReport.expected k who d a e none = .undetermined := by
  rfl

theorem b_clock (d : Nat) (lo : 7200 < d) (hi : d ≤ 86400) (n a p : FactStatus) :
    caseReport.expected .b .patient .negated
      (initialA.expected (some .pulmonaryAnthrax) n a p) .negated (some d) = .negated ∧
    caseReport.expected .b .patient .negated .negated .negated (some d) = .established ∧
    caseReport.expected .b .carrier .undetermined .negated .negated (some d) = .undetermined ∧
    caseReport.expected .b .carrier .established .negated .negated (some d) = .established ∧
    caseReport.expected .c .suspect .negated .negated .negated (some d) = .undetermined ∧
    caseReport.expected .c .patient .negated .negated .negated (some d) = .established := by
  simp [caseReport, directReport, initialA, FactStatus.or, FactStatus.ofBool, Nat.not_le.mpr lo, hi]

example : caseReport.expected .c .patient .negated .negated .established (some 7201) =
    .negated := by decide

/-- 分别核对疾控机构建议、两部门立即报告及政府决定权限。 -/
@[legal_model] def warning :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_015", "2025-09-01"⟩ 53 "2"
        "疾病预防控制机构根据传染病监测信息和传染病疫情风险评估结果，向社会发布健康风险提示；发现可能发生突发公共卫生事件，经评估认为需要发布预警的，向同级疾病预防控制部门提出发布预警的建议。疾病预防控制部门收到建议后应当及时组织专家进行分析研判，需要发布预警的，由卫生健康主管部门、疾病预防控制部门立即向同级人民政府报告。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_04_015", "2025-09-01"⟩ 53 "3"
        "县级以上人民政府依照有关突发公共卫生事件应对的法律、行政法规和国务院规定的权限和程序，决定向社会发布预警。", .relatedProvision, "预警决定的层级和转引条件。"⟩]
     conclusion := "可能发生事件且评估需要才建议，收建议后经专家研判需要则两部门立即上报。政府决定另核层级与权限程序。"
     scopeNote := "不以健康风险提示或建议替代政府决定。末项只检验权限程序条件。"
     externalFacts := ["事件可能性、机构评估需要、疾控部门收到建议、组织专家研判后需要、县级以上政府、转引规范权限程序符合。"] },
   fun risk assessment received reviewed level procedure =>
     (risk.and assessment, received.and reviewed, level.and procedure)⟩

theorem warning_stages (r a s e g p : FactStatus) :
    ((warning.expected r a s e g p).1 = .established ↔ r = .established ∧ a = .established) ∧
    ((warning.expected r a s e g p).2.1 = .established ↔ s = .established ∧ e = .established) ∧
    ((warning.expected r a s e g p).2.2 = .established ↔ g = .established ∧ p = .established) := by
  simp [warning, FactStatus.and_eq_established_iff]

/-- 分别核对所查辖区的公布义务与全国层面的公布义务。 -/
@[legal_model] def disclosure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_015", "2025-09-01"⟩ 57 "3"
        "传染病暴发、流行时，县级以上地方人民政府疾病预防控制部门应当及时、准确地向社会公布本行政区域传染病名称、流行传播范围以及确诊病例、疑似病例、死亡病例数量等传染病疫情信息。传染病跨省级行政区域暴发、流行时，国务院疾病预防控制部门应当及时、准确地向社会公布上述信息。"
     methods := [.literal]
     conclusion := "暴发流行时涉事辖区的县级以上地方疾控部门及时准确公布，跨省另由国务院疾控部门及时准确公布。"
     scopeNote := "地域输入描述事件波及范围，不以跨省推定某一具体辖区受涉。"
     externalFacts := ["是否达到暴发或流行、波及所查辖区、波及多个省级行政区域。"] },
   fun outbreak affected cross => (outbreak.and affected, outbreak.and cross)⟩

theorem concurrent_disclosure (o a x : FactStatus) :
    ((disclosure.expected o a x).1 = .established ∧
     (disclosure.expected o a x).2 = .established) ↔
      o = .established ∧ a = .established ∧ x = .established := by
  simp only [disclosure, FactStatus.and_eq_established_iff]
  grind

example : disclosure.expected .established .established .undetermined =
    (.established, .undetermined) := by decide

/-- 第58条的两个独立对象条件。密切接触与本人疑似可能并存。 -/
@[legal_model] def personal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_015", "2025-09-01"⟩ 58 "1"
        "医疗机构、疾病预防控制机构发现甲类传染病时，应当立即采取下列措施，并向县级以上地方人民政府疾病预防控制部门报告："
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_04_015", "2025-09-01"⟩ 58 "1.2"
        "（二）对甲类传染病疑似患者，确诊前单独隔离治疗；", .relatedProvision, "确诊前单独隔离治疗。"⟩,
       ⟨.inEdition ⟨"cn_04_015", "2025-09-01"⟩ 58 "1.3"
        "（三）对甲类传染病患者、病原携带者、疑似患者的密切接触者，予以医学观察，并采取其他必要的预防措施。", .relatedProvision, "密切接触者医学观察并采取其他必要预防措施。"⟩,
       ⟨.inEdition ⟨"cn_04_015", "2025-09-01"⟩ 58 "2"
        "医疗机构、疾病预防控制机构对甲类传染病患者、病原携带者、疑似患者以及上述人员的密切接触者采取隔离治疗、医学观察措施，应当根据国家有关规定和医学检查结果科学合理确定具体人员范围和期限，并根据情况变化及时调整。采取隔离治疗、医学观察措施，不得超出规定的范围和期限。", .relatedProvision, "个案范围和期限均不得超出规定。"⟩]
     conclusion := "两项措施分别核对象，并各自受法定范围和期限约束。"
     scopeNote := "限医疗或疾控机构发现适用甲类规定的情形。仅核第2、3项持续实施条件，不决定解除手续。"
     externalFacts := ["确诊前疑似、法定密切接触、隔离治疗在核定范围期限内、医学观察在核定范围期限内。"] },
   fun suspected contact isolationLimit observationLimit =>
     (suspected.and isolationLimit, contact.and observationLimit)⟩

theorem separate_limits (s c i o : FactStatus) :
    ((personal.expected s c i o).1 = .established ↔ s = .established ∧ i = .established) ∧
    ((personal.expected s c i o).2 = .established ↔ c = .established ∧ o = .established) := by
  simp [personal, FactStatus.and_eq_established_iff]

/-- 实际采取即须同时报告，不能以必要性证据不足免掉报告。 -/
@[legal_model] def emergencyMeasures :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_015", "2025-09-01"⟩ 63 "2"
        "县级以上地方人民政府采取前款规定的紧急措施，应当同时向上一级人民政府报告。接到报告的上级人民政府认为采取的紧急措施不适当的，应当立即调整或者撤销。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_04_015", "2025-09-01"⟩ 63 "1"
        "传染病暴发、流行时，县级以上地方人民政府应当立即组织力量，按照传染病预防控制应急预案进行防治，控制传染源，切断传染病的传播途径；发生重大传染病疫情，经评估必要时，可以采取下列紧急措施：", .relatedProvision, "第一款紧急措施的实体条件。"⟩]
     conclusion := "地方采取紧急措施的实体条件、实际采取后的同时上报义务、上级收到报告认为不适当后的立即调整或撤销义务分别判断。"
     scopeNote := "限县级以上地方政府及上一级政府，事项已核属第一款。未采取却接报时，两项后续义务待核。"
     externalFacts := ["重大疫情、经评估必要、已采取、上级已接报、上级认为不适当。"] },
   fun major necessary taken received improper =>
     let followUp := match taken, received with
       | .negated, .established => (FactStatus.undetermined, FactStatus.undetermined)
       | _, _ => (taken, (taken.and received).and improper)
     (major.and necessary, followUp)⟩

theorem intervention (m n t r i : FactStatus) :
    ((emergencyMeasures.expected m n t r i).1 = .established ↔ m = .established ∧ n = .established) ∧
    ((emergencyMeasures.expected m n t r i).2.2 = .established ↔
      (t = .established ∧ r = .established) ∧ i = .established) := by
  cases t <;> cases r <;> simp [emergencyMeasures, FactStatus.and_eq_established_iff]

example : emergencyMeasures.expected .established .established .negated .established .established =
    (.established, .undetermined, .undetermined) := by decide

@[legal_model] def quarantine : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_015", "2025-09-01"⟩ 66 "1"
        "因甲类、乙类传染病发生重大传染病疫情时，县级以上地方人民政府报经上一级人民政府决定，可以对进入或者离开本行政区域受影响的相关区域的人员、物资和交通工具实施卫生检疫。"
     methods := [.literal]
     conclusion := "因甲乙类发生重大疫情且报经上一级政府决定，才满足本款检疫条件。"
     scopeNote := "限县级以上地方政府对进出本行政区域受影响相关区域的法定对象。"
     externalFacts := ["甲乙类原因、重大疫情、已报经上级决定同意。"] },
   fun cause major decision => (cause.and major).and decision⟩

theorem quarantine_conditions (c m d : FactStatus) :
    quarantine.expected c m d = .established ↔
      (c = .established ∧ m = .established) ∧ d = .established := by
  simp [quarantine, FactStatus.and_eq_established_iff]

theorem report_vs_decision (r i : FactStatus) :
    emergencyMeasures.expected .established .established .established r i =
      (.established, .established, r.and i) ∧
    quarantine.expected .established .established .negated = .negated ∧
    quarantine.expected .established .established .undetermined = .undetermined := by
  cases r <;> cases i <;> decide

/-- 地方政府类别仍须细化到管辖本区域的省级政府。 -/
@[legal_model] def authorities : LegalModel (List OrgRef) :=
  ⟨{ source := .inEdition ⟨"cn_04_015", "2025-09-01"⟩ 66 "2"
        "因甲类传染病发生重大传染病疫情时，省级人民政府可以决定对本行政区域受影响的相关区域实施封锁；封锁大、中城市或者跨省级行政区域的受影响的相关区域，以及因封锁导致中断干线交通或者封锁国境的，由国务院决定。"
     methods := [.literal]
     conclusion := "封锁决定分省级人民政府和国务院两条路径。"
     scopeNote := "地方类别不赋予其他层级封锁决定权。" },
   [.organizationType localGovernmentType, .organization stateCouncilOrgId]⟩

@[legal_model] def authorityTerms : LegalModel.EnumerationMapping authorities :=
  { entries := [("省级人民政府", [.organizationType localGovernmentType]),
      ("国务院", [.organization stateCouncilOrgId])] }

@[legal_model, legal_organization_use] def authorityRefs :
    OrganizationReferences authorityTerms := ⟨fun org => some org⟩

/-- 前项为省级决定条件，后项为国务院决定条件。 -/
@[legal_model] def blockade :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ authorities.reading with
     conclusion := "甲类导致重大疫情是共同前提。四种特别情形任一成立转国务院，全部排除才走省级路径。"
     externalFacts := ["适用甲类规定的病因、重大疫情、大中城市、跨省、导致干线交通中断、封锁国境。"] },
   fun classA major city cross trunk border =>
     let base := classA.and major
     let special := (city.or cross).or (trunk.or border)
     (base.and special.not, base.and special)⟩

theorem exclusive (a m c x t b : FactStatus) :
    ¬ (blockade.expected a m c x t b).1 = .established ∨
      ¬ (blockade.expected a m c x t b).2 = .established := by
  simp only [blockade, FactStatus.and_eq_established_iff]
  cases (c.or x).or (t.or b) <;> simp [FactStatus.not]

theorem reserved (c x t b : FactStatus) :
    ((blockade.expected .established .established c x t b).2 = .established ↔
      c = .established ∨ x = .established ∨ t = .established ∨ b = .established) ∧
    ((blockade.expected .established .established c x t b).1 = .established ↔
      c = .negated ∧ x = .negated ∧ t = .negated ∧ b = .negated) := by
  cases c <;> cases x <;> cases t <;> cases b <;> decide

example : blockade.expected .established .established .negated .negated .undetermined .negated =
    (.undetermined, .undetermined) := by decide

/-- 对同一项实际措施分别查原机关解除程序与劳动保障的触发。 -/
@[legal_model] def safeguards :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_015", "2025-09-01"⟩ 67 "3"
        "因采取本法第五十八条、第六十三条至第六十六条规定的措施导致劳动者不能工作的，用人单位应当保留其工作，按照规定支付其在此期间的工资、发放生活费。用人单位可以按照规定享受有关帮扶政策。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_015", "2025-09-01"⟩ 67 "1"
        "依照本法第六十三条至第六十六条规定采取传染病疫情防控措施时，决定采取措施的机关应当向社会发布公告，明确措施的具体内容、实施范围和实施期限，并进行必要的解释说明。相关疫情防控措施的解除，由原决定机关决定并宣布。", .relatedProvision, "原决定机关解除规则只转引第63至66条。"⟩]
     conclusion := "第63至66条措施须由原决定机关决定并宣布解除。劳动保障另含第58条措施，须因措施不能工作。"
     scopeNote := "首项只确认第1款所述解除程序齐备，范围外未定。末项指保留工作和按规定支付工资、发放生活费的保障，不计算给付。"
     externalFacts := ["第58条措施、第63至66条措施、原机关决定解除、原机关宣布、措施导致劳动者不能工作。"] },
   fun individual regional decided announced prevented =>
     (match regional with
      | .established => decided.and announced
      | _ => .undetermined,
      (individual.or regional).and prevented)⟩

theorem retention (i r d a p : FactStatus) :
    (safeguards.expected i r d a p).2 = .established ↔
      (i = .established ∨ r = .established) ∧ p = .established := by
  simp only [safeguards, FactStatus.and_eq_established_iff]
  cases i <;> cases r <;> simp [FactStatus.or]

theorem release_scope (d a : FactStatus) :
    safeguards.expected .established .negated d a .established = (.undetermined, .established) ∧
    ((safeguards.expected .negated .established d a .established).1 = .established ↔
      d = .established ∧ a = .established) := by
  cases d <;> cases a <;> decide

-- 回归核对主引与辅引顺序，防止修改条号后计算仍然通过。
example :
    let sources := [catalogues.reading, bGroups.reading, initialA.reading, liftA.reading,
      directReport.reading, persons.reading, warning.reading, disclosure.reading,
      personal.reading, emergencyMeasures.reading, quarantine.reading, authorities.reading,
      safeguards.reading]
    sources.map (fun r => (r.source.provision.article,
      r.supporting.map (fun s => s.source.provision.article))) =
      [(3, []), (4, []), (4, [4, 4]), (4, []), (45, [4]), (45, []), (53, [53]),
       (57, []), (58, [58, 58, 58]), (63, [63]), (66, []), (66, []), (67, [67])] := by
  decide

example : authorities.expected.map authorityRefs.referent =
    [some (.organizationType localGovernmentType), some (.organization stateCouncilOrgId)] := by
  decide

end CnLaw.Semantics.InfectiousDisease.Control
