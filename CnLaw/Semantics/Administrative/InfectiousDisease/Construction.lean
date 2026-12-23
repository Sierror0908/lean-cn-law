import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.FixedFines.Administrative

/-!
# 《中华人民共和国传染病防治法》自然疫源地大型建设项目
2025年4月30日第二次修订，依第115条自2025年9月1日起施行。
国家市场监督管理总局公布文本 https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2026/art_397cd55d710842979494a429d02fa2be.html

第37条按项目阶段核验义务，第109条分开核验违法、逾期和个人责任，
最后在事实已核定时与既有罚款模型对照。未核定事实保留待定。
-/
namespace CnLaw.Semantics.InfectiousDisease.Construction
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

@[legal_source] def projectText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_015", "2025-04-30", 37, "1"⟩
  quotation := "在国家确认的自然疫源地计划兴建水利、交通、旅游、能源等大型建设项目的，应当事先由省级以上疾病预防控制机构对施工环境进行卫生调查。建设单位应当根据疾病预防控制机构的意见，采取必要的传染病预防、控制措施。施工期间，建设单位应当设专人负责工地上的卫生防疫工作。施工期间和工程竣工后，疾病预防控制机构应当对可能发生的传染病进行监测。"

/-- 对同一计划兴建的项目，分别查询前置调查、按意见防控、现场专人和监测。
前两项表示项目须履行的要求，不表示查询当日还须重复履行。 -/
@[legal_model] structure Duties where
  priorSurvey : FactStatus
  implementControls : FactStatus
  siteOfficer : FactStatus
  monitoring : FactStatus
  deriving DecidableEq

@[legal_model] def duties (confirmed major during afterCompletion : FactStatus) : Duties :=
  let covered := confirmed.and major
  ⟨covered, covered, covered.and during, covered.and (during.or afterCompletion)⟩

@[legal_model] def dutiesBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → Duties) :=
  ⟨{ source := projectText, methods := [.literal]
     conclusion := "国家确认的自然疫源地内此类大型项目须事先由省级以上疾控机构调查施工环境，建设单位按疾控机构意见防控。建设单位施工期间设专人，疾控机构在施工期间和竣工后均须监测。"
     scopeNote := "调查的层级限定不移用于监测。防控要求不直接判定具体措施或意见是否已形成。"
     assumptions := ["同一计划兴建项目，施工期间和竣工后分别查询，不以未施工推定竣工。"]
     externalFacts := ["国家确认及项目位置、大型项目归类（保留等字范围）、施工与竣工状态。"] },
    duties⟩

theorem duties_iff (f m d a : FactStatus) :
    ((duties f m d a).priorSurvey = .established ↔ f = .established ∧ m = .established) ∧
    ((duties f m d a).implementControls = .established ↔ f = .established ∧ m = .established) ∧
    ((duties f m d a).siteOfficer = .established ↔
      (f = .established ∧ m = .established) ∧ d = .established) ∧
    ((duties f m d a).monitoring = .established ↔
      (f = .established ∧ m = .established) ∧ (d = .established ∨ a = .established)) := by
  cases d <;> cases a <;> simp [duties, FactStatus.and_eq_established_iff, FactStatus.or]

-- 回归：施工前、施工期间、竣工后及地域待定。
example :
    duties .established .established .negated .negated =
      ⟨.established, .established, .negated, .negated⟩ ∧
    duties .established .established .established .negated =
      ⟨.established, .established, .established, .established⟩ ∧
    duties .established .established .negated .established =
      ⟨.established, .established, .negated, .established⟩ ∧
    duties .undetermined .established .negated .established =
      ⟨.undetermined, .undetermined, .negated, .undetermined⟩ := by decide

/-- 仅核验承担调查者的机构性质和层级，不能据此推定已及时完成调查。 -/
@[legal_model, legal_non_action] inductive Level where
  | belowCounty | countyToBelowProvince | provinceOrHigher | unknown
  deriving DecidableEq

attribute [legal_auxiliary "低于县级在第37条和第109条的层级范围之外"] Level.belowCounty
attribute [legal_auxiliary "尚未核定机构或部门层级的事实状态，不表示法定层级"] Level.unknown

@[legal_model] def surveyor (isInstitute : FactStatus) : Level → FactStatus
  | .provinceOrHigher => isInstitute
  | .unknown => isInstitute.and .undetermined
  | _ => .negated

@[legal_model] def surveyorBinding : LegalModel (FactStatus → Level → FactStatus) :=
  ⟨{ source := projectText, methods := [.literal]
     conclusion := "省级本级及以上的疾病预防控制机构符合调查主体要求。"
     scopeNote := "只判断第37条施工环境卫生调查主体。"
     externalFacts := ["疾控机构身份及层级。"] }, surveyor⟩

/-- 主体身份已核定时，按本条判断筛出“省级以上”涵盖的层级。 -/
@[legal_model] def surveyorScope : LegalModel (List Level) :=
  ⟨surveyorBinding.reading,
    [Level.belowCounty, .countyToBelowProvince, .provinceOrHigher, .unknown].filter fun l =>
      surveyor .established l == .established⟩

@[legal_model] def surveyorScopeMapping : LegalModel.EnumerationMapping surveyorScope where
  entries := [("省级以上", [.provinceOrHigher])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

theorem surveyor_iff (i : FactStatus) (l : Level) :
    surveyor i l = .established ↔ i = .established ∧ l = .provinceOrHigher := by
  cases i <;> cases l <;> decide

@[legal_source] def enforcementText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_015", "2025-04-30", 109, "1"⟩
  quotation := "违反本法规定，在国家确认的自然疫源地兴建水利、交通、旅游、能源等大型建设项目，未经卫生调查进行施工，或者未按照疾病预防控制机构的意见采取必要的传染病预防、控制措施的，由县级以上人民政府疾病预防控制部门责令限期改正，给予警告，并处十万元以上五十万元以下罚款；逾期不改正的，处五十万元以上一百万元以下罚款，提请有关人民政府依据职责权限责令停建、拆除，对直接负责的主管人员和其他直接责任人员依法给予处分。"

@[legal_model] def enforcer (isDepartment : FactStatus) : Level → FactStatus
  | .belowCounty => .negated
  | .unknown => isDepartment.and .undetermined
  | _ => isDepartment

@[legal_model] def enforcerBinding : LegalModel (FactStatus → Level → FactStatus) :=
  ⟨{ source := enforcementText, methods := [.literal]
     conclusion := "县级以上人民政府疾病预防控制部门符合限期改正、警告与罚款的主体要求。"
     scopeNote := "不判定地域管辖，亦不赋予该部门直接责令停建、拆除的权限。"
     externalFacts := ["人民政府疾控部门身份及层级。"] }, enforcer⟩

/-- 主体身份已核定时，按本条判断筛出“县级以上”涵盖的层级。 -/
@[legal_model] def enforcerScope : LegalModel (List Level) :=
  ⟨enforcerBinding.reading,
    [Level.belowCounty, .countyToBelowProvince, .provinceOrHigher, .unknown].filter fun l =>
      enforcer .established l == .established⟩

@[legal_model] def enforcerScopeMapping : LegalModel.EnumerationMapping enforcerScope where
  entries := [("县级以上", [.countyToBelowProvince, .provinceOrHigher])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

theorem enforcer_iff (i : FactStatus) (l : Level) :
    enforcer i l = .established ↔ i = .established ∧
      (l = .countyToBelowProvince ∨ l = .provinceOrHigher) := by
  cases i <;> cases l <;> decide

-- 回归：层级端点、层级待定及主体身份否定。
example :
    enforcer .established .belowCounty = .negated ∧
    enforcer .established .countyToBelowProvince = .established ∧
    surveyor .established .countyToBelowProvince = .negated ∧
    surveyor .established .provinceOrHigher = .established ∧
    surveyor .established .unknown = .undetermined ∧
    enforcer .negated .provinceOrHigher = .negated := by decide

/-- 各阶段的法定后果分别查询。提请不等于政府已经作出决定。 -/
@[legal_model] structure Measures where
  correctionAndWarning : FactStatus
  referral : FactStatus
  discipline : FactStatus
  deriving DecidableEq

@[legal_model] def measures (confirmed major built surveyedBefore controlsOmitted
    expired correctedInTime responsible : FactStatus) : Measures :=
  let breach := (confirmed.and major).and ((built.and surveyedBefore.not).or controlsOmitted)
  let overdue := breach.and (expired.and correctedInTime.not)
  ⟨breach, overdue, overdue.and responsible⟩

@[legal_model] def measuresBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus → Measures) :=
  ⟨{ source := enforcementText, methods := [.literal, .systematic]
     supporting := [⟨projectText, .relatedProvision, "区分调查、防控义务与现场专人、监测义务。后两者未单列为第109条触发事由。"⟩]
     conclusion := "未经调查施工或未按意见采取必要措施，任一即触发限期改正和警告。逾期不改正则提请有关政府依职权责令停建、拆除，并对直接负责的主管人员和其他直接责任人员依法处分。"
     scopeNote := "按兴建项目查询。施工事实只限定未经调查一支。初始后果表示原违法触发的义务，不作重复处罚判断。"
     assumptions := ["逾期按责令改正期限已过且未在期限内改正判断，不设统一天数。"]
     externalFacts := ["国家确认、项目归类、是否施工、施工前卫生调查有无及未按意见采取必要措施的完整事实。",
       "期限是否已过、是否按期改正、被查询人是否属于两类直接责任人员之一。"] }, measures⟩

theorem breach_iff (f m b s c e t r : FactStatus) :
    (measures f m b s c e t r).correctionAndWarning = .established ↔
      (f = .established ∧ m = .established) ∧
      ((b = .established ∧ s = .negated) ∨ c = .established) := by
  simp only [measures, FactStatus.and_eq_established_iff]
  cases b <;> cases s <;> cases c <;>
    simp [FactStatus.not, FactStatus.or, FactStatus.and]

theorem escalation_iff (f m b s c e t r : FactStatus) :
    let outcome := measures f m b s c e t r
    (outcome.referral = .established ↔
      outcome.correctionAndWarning = .established ∧ e = .established ∧ t = .negated) ∧
    (outcome.discipline = .established ↔ outcome.referral = .established ∧ r = .established) := by
  cases t <;> simp [measures, FactStatus.and_eq_established_iff, FactStatus.not]

theorem timely_correction (f m b s c e r : FactStatus) :
    let outcome := measures f m b s c e .established r
    outcome.referral = .negated ∧ outcome.discipline = .negated := by
  simp only [measures]
  cases (f.and m).and ((b.and s.not).or c) <;> cases e <;> constructor <;> rfl

-- 回归：未施工、初始违法、逾期、事实待定及个人责任。
example :
    let query := measures .established .established
    query .negated .negated .negated .established .negated .established =
      ⟨.negated, .negated, .negated⟩ ∧
    query .established .negated .negated .negated .negated .established =
      ⟨.established, .negated, .negated⟩ ∧
    query .undetermined .undetermined .established .established .negated .negated =
      ⟨.established, .established, .negated⟩ ∧
    query .established .undetermined .negated .established .negated .established =
      ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    query .established .negated .negated .established .negated .established =
      ⟨.established, .established, .established⟩ := by decide

/-- 已核定事实下，原罚款模型进入任一档恰与初始违法成立等价。 -/
theorem fine_scope_iff (f m b s c stage : Bool) (e t r : FactStatus) :
    ConstructionHealth.route f m (b && !s) c stage ≠ .outside ↔
      (measures (.ofBool f) (.ofBool m) (.ofBool b) (.ofBool s) (.ofBool c) e t r).correctionAndWarning =
        .established := by
  rw [breach_iff]
  cases f <;> cases m <;> cases b <;> cases s <;> cases c <;> cases stage <;> decide

/-! ## 第109条与《实施办法》第67条的文本对照（待法学复核）
1991年10月4日国务院批准，1991年12月6日卫生部令第17号发布施行。
国家行政法规库 https://xzfg.moj.gov.cn/front/law/detail?LawID=1451
仅比较各自文义，不把两个不同位阶的文本当作可任选的处罚依据。 -/

@[legal_source] def implementingText : LawSource.SourceText where
  provision := ⟨.pending "moj-1451" "中华人民共和国传染病防治法实施办法",
    "1991-12-06", 67, "1"⟩
  quotation := "在自然疫源地和可能是自然疫源地的地区兴建大型建设项目未经卫生调查即进行施工的，由县级以上政府卫生行政部门责令限期改正，可以处二千元以上二万元以下的罚款。"

/-- 仅接收已核定事实。地类按《实施办法》分别核定，不沿用主法的国家确认标志。 -/
@[legal_model] def implementingRoute (focus possible major builtWithoutSurvey : Bool) : Route :=
  if (focus || possible) && major && builtWithoutSurvey then .band true 2000 20000
  else .outside

@[legal_model] def implementingBinding : LegalModel (Bool → Bool → Bool → Bool → Route) :=
  ⟨{ source := implementingText, methods := [.literal]
     supporting := [⟨enforcementText, .relatedProvision, "同一未经调查施工情形，另行核对法律规定的必处罚款。"⟩]
     conclusion := "两类地区均在列。大型项目未经调查施工时，县级以上政府卫生行政部门责令限期改正，罚款可省略，选择罚款时为二千至二万元。"
     scopeNote := "仅复算第67条罚款文本，未判断修法后的适用效力、机关职能承接或处罚竞合。"
     assumptions := ["档位以元表示，拟罚金额以分核验，零表示省略。"]
     externalFacts := ["两种地域认定、大型项目及未经调查施工均须先核定。"] }, implementingRoute⟩

theorem implementing_iff (f p m b : Bool) (n : Nat) :
    accepts (implementingRoute f p m b) n = true ↔
      ((f = true ∨ p = true) ∧ m = true) ∧ b = true ∧
      (n = 0 ∨ (200000 ≤ n ∧ n ≤ 2000000)) := by
  rw [implementingRoute, accepts_gate, accepts_band]
  simp [and_assoc]

/-- 同时符合两文本地域标准的大型项目，未经调查施工。初档没有共同可接受的提案。 -/
theorem no_common_initial_fine (n : Nat) :
    ¬ (accepts (ConstructionHealth.route true true true false false) n = true ∧
       accepts (implementingRoute true false true true) n = true) := by
  rw [ConstructionHealth.admissible_iff, implementing_iff]
  simp <;> omega

theorem initial_disagreement :
    Interpretation.DisagreeOn (fun n : Nat => 0 < n)
      (fun n => accepts (ConstructionHealth.route true true true false false) n = true)
      (fun n => accepts (implementingRoute true false true true) n = true) := by
  exact ⟨2000000, by decide, .inr (by decide)⟩

-- 回归：省略罚款、金额端点及可能是自然疫源地的地区。
example :
    let band := implementingRoute true false true true
    inspect band 0 = .discretionaryOmission ∧ inspect band 199999 = .below ∧
    inspect band 200000 = .within ∧ inspect band 2000000 = .within ∧
    inspect band 2000001 = .above ∧
    inspect (implementingRoute false true true true) 200000 = .within ∧
    ConstructionHealth.route false true true false false = .outside := by decide

/-! ## 逐条原文—规则机器核验投影（第37、109条） -/

/-- 第37、109条各款分句的规范核验标识。 -/
@[legal_model, legal_non_action] inductive ConstructionClause where
  | art37Para1PriorHealthSurvey
  | art37Para1ImplementControls
  | art37Para1SiteHealthOfficer
  | art37Para1DiseaseMonitoring
  | art109Para1ConstructionPenalty
  deriving DecidableEq, Repr

@[legal_model] def art37Para1Rec1Model : LegalModel (List ConstructionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_015", "2025-04-30"⟩ 37 "1"
    "在国家确认的自然疫源地计划兴建水利、交通、旅游、能源等大型建设项目的，应当事先由省级以上疾病预防控制机构对施工环境进行卫生调查。").literalModel
    "在国家确认的自然疫源地计划兴建大型建设项目的，应当事先由省级以上疾病预防控制机构对施工环境进行卫生调查。"
    "仅核对第37条第1款第1句。"
    [.art37Para1PriorHealthSurvey]
@[legal_model] def art37Para1Rec1Map : LegalModel.EnumerationMapping art37Para1Rec1Model :=
  art37Para1Rec1Model.mapSingleExplicit
    "在国家确认的自然疫源地计划兴建水利、交通、旅游、能源等大型建设项目的，应当事先由省级以上疾病预防控制机构对施工环境进行卫生调查"
    [.art37Para1PriorHealthSurvey]
@[norm_projection] def art37Para1Rec1Projection : LegalModel.EnumerationProjection art37Para1Rec1Model :=
  art37Para1Rec1Map.statement .duty "建设单位"
    (decode := art37Para1Rec1Map.decodeExact
      "事先由省级以上疾病预防控制机构对施工环境进行卫生调查"
      "在国家确认的自然疫源地计划兴建水利、交通、旅游、能源等大型建设项目的，应当事先由省级以上疾病预防控制机构对施工环境进行卫生调查")
    (prerequisites := ["在国家确认的自然疫源地计划兴建水利、交通、旅游、能源等大型建设项目"])
    (proceduralTiming := some "事先")

@[legal_model] def art37Para1Rec2Model : LegalModel (List ConstructionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_015", "2025-04-30"⟩ 37 "1"
    "建设单位应当根据疾病预防控制机构的意见，采取必要的传染病预防、控制措施。").literalModel
    "建设单位应当根据疾病预防控制机构的意见采取必要的传染病预防、控制措施。"
    "仅核对第37条第1款第2句。"
    [.art37Para1ImplementControls]
@[legal_model] def art37Para1Rec2Map : LegalModel.EnumerationMapping art37Para1Rec2Model :=
  art37Para1Rec2Model.mapSingleExplicit "建设单位应当根据疾病预防控制机构的意见，采取必要的传染病预防、控制措施" [.art37Para1ImplementControls]
@[norm_projection] def art37Para1Rec2Projection : LegalModel.EnumerationProjection art37Para1Rec2Model :=
  art37Para1Rec2Map.statement .duty "建设单位"
    (decode := art37Para1Rec2Map.decodeExact
      "根据疾病预防控制机构的意见，采取必要的传染病预防、控制措施"
      "建设单位应当根据疾病预防控制机构的意见，采取必要的传染病预防、控制措施")

@[legal_model] def art37Para1Rec3Model : LegalModel (List ConstructionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_015", "2025-04-30"⟩ 37 "1"
    "施工期间，建设单位应当设专人负责工地上的卫生防疫工作。").literalModel
    "施工期间建设单位应当设专人负责工地上的卫生防疫工作。"
    "仅核对第37条第1款第3句。"
    [.art37Para1SiteHealthOfficer]
@[legal_model] def art37Para1Rec3Map : LegalModel.EnumerationMapping art37Para1Rec3Model :=
  art37Para1Rec3Model.mapSingleExplicit "施工期间，建设单位应当设专人负责工地上的卫生防疫工作" [.art37Para1SiteHealthOfficer]
@[norm_projection] def art37Para1Rec3Projection : LegalModel.EnumerationProjection art37Para1Rec3Model :=
  art37Para1Rec3Map.statement .duty "建设单位"
    (decode := art37Para1Rec3Map.decodeExact
      "设专人负责工地上的卫生防疫工作"
      "施工期间，建设单位应当设专人负责工地上的卫生防疫工作")
    (proceduralTiming := some "施工期间")

@[legal_model] def art37Para1Rec4Model : LegalModel (List ConstructionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_015", "2025-04-30"⟩ 37 "1"
    "施工期间和工程竣工后，疾病预防控制机构应当对可能发生的传染病进行监测。").literalModel
    "施工期间和工程竣工后疾病预防控制机构应当对可能发生的传染病进行监测。"
    "仅核对第37条第1款第4句。"
    [.art37Para1DiseaseMonitoring]
@[legal_model] def art37Para1Rec4Map : LegalModel.EnumerationMapping art37Para1Rec4Model :=
  art37Para1Rec4Model.mapSingleExplicit "施工期间和工程竣工后，疾病预防控制机构应当对可能发生的传染病进行监测" [.art37Para1DiseaseMonitoring]
@[norm_projection] def art37Para1Rec4Projection : LegalModel.EnumerationProjection art37Para1Rec4Model :=
  art37Para1Rec4Map.statement .duty "疾病预防控制机构"
    (decode := art37Para1Rec4Map.decodeExact
      "对可能发生的传染病进行监测"
      "施工期间和工程竣工后，疾病预防控制机构应当对可能发生的传染病进行监测")
    (proceduralTiming := some "施工期间和工程竣工后")

@[legal_model] def art109ClauseModel : LegalModel (List ConstructionClause) :=
  enforcementText.literalModel
    "自然疫源地大型项目未经卫生调查施工或未按意见防控的，由县级以上疾控部门责令限期改正、警告并罚款，逾期不改正加罚并提请停建拆除、处分责任人员。"
    "仅核对第109条全文。"
    [.art109Para1ConstructionPenalty]
@[legal_model] def art109ClauseMap : LegalModel.EnumerationMapping art109ClauseModel :=
  art109ClauseModel.mapSingleExplicit
    "违反本法规定，在国家确认的自然疫源地兴建水利、交通、旅游、能源等大型建设项目，未经卫生调查进行施工，或者未按照疾病预防控制机构的意见采取必要的传染病预防、控制措施的，由县级以上人民政府疾病预防控制部门责令限期改正，给予警告，并处十万元以上五十万元以下罚款；逾期不改正的，处五十万元以上一百万元以下罚款，提请有关人民政府依据职责权限责令停建、拆除，对直接负责的主管人员和其他直接责任人员依法给予处分"
    [.art109Para1ConstructionPenalty]
@[norm_projection] def art109Projection : LegalModel.EnumerationProjection art109ClauseModel :=
  art109ClauseMap.statement .penalty "县级以上人民政府疾病预防控制部门"
    (decode := art109ClauseMap.decodeExact
      "责令限期改正，给予警告，并处十万元以上五十万元以下罚款；逾期不改正的，处五十万元以上一百万元以下罚款，提请有关人民政府依据职责权限责令停建、拆除，对直接负责的主管人员和其他直接责任人员依法给予处分"
      "违反本法规定，在国家确认的自然疫源地兴建水利、交通、旅游、能源等大型建设项目，未经卫生调查进行施工，或者未按照疾病预防控制机构的意见采取必要的传染病预防、控制措施的，由县级以上人民政府疾病预防控制部门责令限期改正，给予警告，并处十万元以上五十万元以下罚款；逾期不改正的，处五十万元以上一百万元以下罚款，提请有关人民政府依据职责权限责令停建、拆除，对直接负责的主管人员和其他直接责任人员依法给予处分")
    (prerequisites := ["在国家确认的自然疫源地兴建水利、交通、旅游、能源等大型建设项目，未经卫生调查进行施工，或者未按照疾病预防控制机构的意见采取必要的传染病预防、控制措施"])
    (proceduralTiming := some "逾期不改正的")
    (quantityConstraint := some "十万元以上五十万元以下罚款；逾期不改正的，五十万元以上一百万元以下罚款")

end CnLaw.Semantics.InfectiousDisease.Construction
