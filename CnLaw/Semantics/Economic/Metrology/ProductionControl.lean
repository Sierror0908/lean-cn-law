import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国计量法》标准使用、生产条件与产品责任
2018-10-26 第五次修正并施行。https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_5fde74a478f44491a30b1fefcca087d7.html
第8、12至15、17（第1款）、23、24条。逐单位、逐器具、逐次行为核对。
事实有冲突时该事实取未定。各责任判断只识别法定事由，不决定实际处罚。
-/

namespace CnLaw.Semantics.Economic.Metrology.ProductionControl
open CnLaw CnLaw.Organization
open FactStatus

@[legal_auxiliary "三值析取成立的证明规则"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值否定成立的证明规则"]
private theorem absent (x : FactStatus) : x.not = .established ↔ x = .negated := by
  cases x <;> decide

/-- 分别给出按需自建的依据、使用前考核要求、要求已满足。 -/
@[legal_model] structure StandardCheck where
  establish : FactStatus
  required : FactStatus
  satisfied : FactStatus

@[legal_model] def standard :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → StandardCheck) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 8 "1"
        "企业、事业单位根据需要，可以建立本单位使用的计量标准器具，其各项最高计量标准器具经有关人民政府计量行政部门主持考核合格后使用。"
     methods := [.literal]
     conclusion := "自建与最高标准使用分开。后者须有关部门主持且使用前已考核合格。"
     scopeNote := "本单位自用标准。暂时调整适用时不据一般条文要求考核，不判其他使用条件。"
     externalFacts := ["企业或事业单位身份、需要、该项是否最高、是否适用企业内部标准试点调整、有关政府计量行政部门主持、同次考核在使用前合格。"] },
   fun unit need highest pilot hosted priorPass =>
     if unit = .established then
       let duty := highest.and pilot.not
       ⟨need, duty, duty.and (hosted.and priorPass)⟩
     else ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem highest_use_iff (n h t a p : FactStatus) :
    (standard.expected .established n h t a p).satisfied = .established ↔
      (h = .established ∧ t = .negated) ∧ a = .established ∧ p = .established := by
  simp only [standard, ite_true, and_eq_established_iff, absent]

theorem establishment_and_pilot (a p : FactStatus) :
    (standard.expected .established .established .established .negated a p).establish =
      .established ∧
    (standard.expected .established .established .established .established a p).required =
      .negated ∧
    (standard.expected .established .established .established .undetermined a p).required =
      .undetermined ∧
    (standard.expected .established .established .negated .negated a p).required =
      .negated := by exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第12条相适应的三类条件，分别就本次制造或修理核实。 -/
@[legal_model, legal_non_action] inductive Resource where
  | facilities | staff | verificationEquipment
  deriving DecidableEq, Repr

@[legal_model] def resources : LegalModel (List Resource) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 12 "1" "设施、人员和检定仪器设备"
     methods := [.literal]
     conclusion := "设施、人员和检定仪器设备各为一项。"
     scopeNote := "不设人员数量或设施规格。" },
   [.facilities, .staff, .verificationEquipment]⟩

@[legal_model] def resourceTerms : LegalModel.EnumerationMapping resources :=
  { entries := [("设施", [.facilities]), ("人员", [.staff]), ("检定仪器设备", [.verificationEquipment])] }

/-- 制造与修理可以同时发生，分别查证。 -/
@[legal_model] structure Work where
  makes : FactStatus
  repairs : FactStatus

@[legal_model] def capacity :
    LegalModel (FactStatus → Work → (Resource → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 12 "1"
        "制造、修理计量器具的企业、事业单位，必须具有与所制造、修理的计量器具相适应的设施、人员和检定仪器设备。"
     methods := [.literal]
     conclusion := "企业或事业单位制造、修理任一成立，就该作业逐项查三类条件是否相适应。"
     scopeNote := "主体或作业未确认时不给出符合性结论。"
     externalFacts := ["企事业单位身份、作业事实、各项与器具的适配性。"] },
   fun unit w fit =>
     if unit.and (w.makes.or w.repairs) = .established then
       FactStatus.all (resources.expected.map fit)
     else .undetermined⟩

theorem capacity_iff (u : FactStatus) (w : Work) (f : Resource → FactStatus) :
    capacity.expected u w f = .established ↔
      (u = .established ∧ (w.makes = .established ∨ w.repairs = .established)) ∧
      f .facilities = .established ∧ f .staff = .established ∧
      f .verificationEquipment = .established := by
  simp [capacity, resources, FactStatus.all, and_eq_established_iff, either]
  split <;> simp_all [and_eq_established_iff]

theorem repair_needs_equipment (e : FactStatus) :
    capacity.expected .established ⟨.negated, .established⟩
      (fun r => if r = .verificationEquipment then e else .established) = e := by
  cases e <;> rfl

/-- 对拟投产的同一产品，分别查是否触发、投产前是否满足。 -/
@[legal_model] structure Sample where
  newProduct : FactStatus
  firstForUnit : FactStatus
  governmentMetrologyDepartment : FactStatus
  provincialOrHigher : FactStatus
  samplePerformancePassedBeforeStart : FactStatus

@[legal_model] def production :
    LegalModel (FactStatus → Sample → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 13 "1"
        "制造计量器具的企业、事业单位生产本单位未生产过的计量器具新产品，必须经省级以上人民政府计量行政部门对其样品的计量性能考核合格，方可投入生产。"
     methods := [.literal]
     conclusion := "本单位未生产过且属新产品才触发。省级以上包括省级，须由该层级政府计量行政部门考核样品计量性能并在投产前合格。"
     scopeNote := "仅核本条文字条件。型式批准目录、试验手续及个案适用另核。"
     externalFacts := ["制造计量器具的企事业单位身份、新产品性质、本单位生产史、同次考核的机关性质、层级和投产前结果。"] },
   fun maker s =>
     if maker = .established then
       let duty := s.newProduct.and s.firstForUnit
       (duty, duty.and (s.governmentMetrologyDepartment.and
         (s.provincialOrHigher.and s.samplePerformancePassedBeforeStart)))
     else (.undetermined, .undetermined)⟩

theorem prior_assessment_iff (s : Sample) :
    (production.expected .established s).2 = .established ↔
      (s.newProduct = .established ∧ s.firstForUnit = .established) ∧
      s.governmentMetrologyDepartment = .established ∧ s.provincialOrHigher = .established ∧
      s.samplePerformancePassedBeforeStart = .established := by
  simp only [production, ite_true, and_eq_established_iff]

theorem first_and_level (l p : FactStatus) :
    production.expected .established ⟨.established, .established, .established, l, p⟩ =
      (.established, l.and p) ∧
    production.expected .established ⟨.established, .negated, .established, l, p⟩ =
      (.negated, .negated) := by
  cases l <;> cases p <;> decide

/-- 对每一行为分别核实有无实施和该做法是否违反适用规定。 -/
@[legal_model] structure Activity where
  occurred : FactStatus
  contraryToRules : FactStatus

@[legal_model] def prohibited :
    LegalModel (FactStatus → Activity → Activity → Activity → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 14 "1"
        "任何单位和个人不得违反规定制造、销售和进口非法定计量单位的计量器具。"
     methods := [.literal]
     conclusion := "非法定单位与违反规定的制造、销售、进口行为之一须同时成立。"
     scopeNote := "任何单位和个人。逐行为核实相关规定及例外。"
     externalFacts := ["非法定计量单位、违规制造、违规销售、违规进口。"] },
   fun nonStatutory making selling importing =>
     let breach := fun (a : Activity) => a.occurred.and a.contraryToRules
     nonStatutory.and ((breach making).or ((breach selling).or (breach importing)))⟩

theorem prohibited_iff (n : FactStatus) (m s i : Activity) :
    prohibited.expected n m s i = .established ↔
      n = .established ∧
      ((m.occurred = .established ∧ m.contraryToRules = .established) ∨
       (s.occurred = .established ∧ s.contraryToRules = .established) ∨
       (i.occurred = .established ∧ i.contraryToRules = .established)) := by
  simp only [prohibited, and_eq_established_iff, either]

theorem import_rule_unresolved (r : FactStatus) :
    let inactive : Activity := ⟨.negated, .undetermined⟩
    prohibited.expected .established inactive inactive ⟨.established, r⟩ = r := by
  cases r <;> rfl

/-- 检定和性能保证的共同要求、合格产品出证要求、该要求下尚缺证。 -/
@[legal_model] structure QualityCheck where
  verifiedAndConforming : FactStatus
  certificateRequired : FactStatus
  missingCertificate : FactStatus

@[legal_model] def quality :
    LegalModel (FactStatus → Work → FactStatus → FactStatus → FactStatus →
      FactStatus → QualityCheck) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 15 "1"
        "制造、修理计量器具的企业、事业单位必须对制造、修理的计量器具进行检定，保证产品计量性能合格，并对合格产品出具产品合格证。"
     methods := [.literal]
     conclusion := "检定与保证计量性能合格并列，另对合格产品查是否已出证。"
     scopeNote := "产品是否合格独立核实，不能从有证倒推。产品认定合格却已知计量性能不合格时，出证问题待核。"
     externalFacts := ["企事业单位身份、制造或修理、已检定、计量性能合格、产品合格、已出具产品合格证。"] },
   fun unit w verified performance qualified issued =>
     if unit.and (w.makes.or w.repairs) = .established then
       if qualified = .established ∧ performance = .negated then
         ⟨verified.and performance, .undetermined, .undetermined⟩
       else ⟨verified.and performance, qualified, qualified.and issued.not⟩
     else ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem verification_iff (w : Work) (v p q i : FactStatus) :
    (quality.expected .established w v p q i).verifiedAndConforming = .established ↔
      (w.makes = .established ∨ w.repairs = .established) ∧
      v = .established ∧ p = .established := by
  simp only [quality, established_and]
  split <;> simp_all [either]
  split <;> simp_all [and_eq_established_iff]

theorem certificate_independent (v i : FactStatus) :
    quality.expected .established ⟨.negated, .established⟩ v .established .established i =
      ⟨v, .established, i.not⟩ := by
  cases v <;> cases i <;> rfl

theorem conflicting_quality (v i : FactStatus) :
    quality.expected .established ⟨.established, .negated⟩ v .negated .established i =
      ⟨.negated, .undetermined, .undetermined⟩ := by
  cases v <;> rfl

@[legal_model] def household :
    LegalModel (FactStatus → Work → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 17 "1"
        "个体工商户可以制造、修理简易的计量器具。"
     methods := [.literal]
     conclusion := "对个体工商户按制造或修理与简易性共同识别明文许可。"
     scopeNote := "只查第1款。非本款主体不作答，未命中不推断禁止。"
     externalFacts := ["个体工商户身份、拟从事的作业、器具是否简易。"] },
   fun trader w simple =>
     if trader = .established then (w.makes.or w.repairs).and simple else .undetermined⟩

theorem simple_work_iff (w : Work) (s : FactStatus) :
    household.expected .established w s = .established ↔
      (w.makes = .established ∨ w.repairs = .established) ∧ s = .established := by
  simp only [household, ite_true, and_eq_established_iff, either]

theorem outside_unit (w : Work) (f : Resource → FactStatus) (v p q i : FactStatus)
    (s : Sample) :
    capacity.expected .negated w f = .undetermined ∧
    quality.expected .negated w v p q i = ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    production.expected .negated s = (.undetermined, .undetermined) ∧
    household.expected .negated w q = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 同一主体对同一器具可先后实施多种行为。考核与单件合格分别取证。 -/
@[legal_model] structure Dealings where
  work : Work
  sold : FactStatus

@[legal_model] def stopNewProduct :
    LegalModel (Dealings → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 23 "1"
        "制造、销售未经考核合格的计量器具新产品的，责令停止制造、销售该种新产品，没收违法所得，可以并处罚款。"
     methods := [.literal]
     conclusion := "制造或销售未经考核合格的新产品，触发停止制造、销售该种新产品和没收违法所得的事由，罚款可并处。"
     scopeNote := "按所查行为发生时核对。未取得合格结论与证据未明分开，不要求销售者本人首次生产。"
     externalFacts := ["行为、新产品性质、该产品依法应经的考核是否已经合格。无适用考核或适用不明时取未定，不以未办理作否定。"] },
   fun d newProduct passed => (d.work.makes.or d.sold).and (newProduct.and passed.not)⟩

theorem stop_iff (d : Dealings) (n p : FactStatus) :
    stopNewProduct.expected d n p = .established ↔
      (d.work.makes = .established ∨ d.sold = .established) ∧
      n = .established ∧ p = .negated := by
  simp only [stopNewProduct, and_eq_established_iff, either, absent]

@[legal_model] def defectiveInstrument : LegalModel (Dealings → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 24 "1"
        "制造、修理、销售的计量器具不合格的，没收违法所得，可以并处罚款。"
     methods := [.literal]
     conclusion := "制造、修理、销售任一与器具不合格共同触发没收违法所得事由，可以并处罚款。"
     scopeNote := "不以未考核或缺证替代器具不合格，不判断处罚合并。"
     externalFacts := ["行为和该件器具是否合格。"] },
   fun d qualified => (d.work.makes.or (d.work.repairs.or d.sold)).and qualified.not⟩

theorem defective_iff (d : Dealings) (q : FactStatus) :
    defectiveInstrument.expected d q = .established ↔
      (d.work.makes = .established ∨ d.work.repairs = .established ∨ d.sold = .established) ∧
      q = .negated := by
  simp only [defectiveInstrument, and_eq_established_iff, either, absent]

/-- 对新产品销售，两个事由可分离也可重合，不能由此推出并罚。 -/
theorem sale_routes (p q : FactStatus) :
    let sale : Dealings := ⟨⟨.negated, .negated⟩, .established⟩
    stopNewProduct.expected sale .established p = p.not ∧
    defectiveInstrument.expected sale q = q.not := by
  cases p <;> cases q <;> decide

theorem repair_routes (n p : FactStatus) :
    let repair : Dealings := ⟨⟨.negated, .established⟩, .negated⟩
    stopNewProduct.expected repair n p = .negated ∧
    defectiveInstrument.expected repair .negated = .established := by
  exact ⟨rfl, rfl⟩

theorem missing_certificate_alone (v : FactStatus) :
    let w : Work := ⟨.established, .negated⟩
    (quality.expected .established w v .established .established .negated).missingCertificate =
      .established ∧ defectiveInstrument.expected ⟨w, .negated⟩ .established = .negated := by exact ⟨rfl, rfl⟩

example :
    let d : Dealings := ⟨⟨.negated, .negated⟩, .established⟩
    stopNewProduct.expected d .established .negated = .established ∧
    defectiveInstrument.expected d .negated = .established := by decide

-- 按条文顺序核对款号，避免改动法源定位而计算结果不变。
example :
    [standard.reading.source, resources.reading.source, capacity.reading.source,
     production.reading.source, prohibited.reading.source, quality.reading.source,
     household.reading.source, stopNewProduct.reading.source,
     defectiveInstrument.reading.source].map (fun s => s.provision) =
    ([8, 12, 12, 13, 14, 15, 17, 23, 24] : List ArticleId).map
      (fun a => LawSource.Provision.mk (.registered "cn_05_005") "2018-10-26" a "1") := by decide


/-! ## 补齐第17条第2款实体规则及第8、12—15、17、23、24条 NormVerify 逐条对照投影 -/

/-- 第17条第2款：个体工商户制造、修理计量器具的范围和管理办法由国务院计量行政部门制定。 -/
@[legal_model] def householdRulemaking : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 17 "2"
        "个体工商户制造、修理计量器具的范围和管理办法，由国务院计量行政部门制定。"
     methods := [.literal]
     conclusion := "制定个体工商户制造、修理计量器具范围和管理办法的主体须为国务院计量行政部门。"
     scopeNote := "仅核定法定制定机关与事项归属，不推定具体目录内容。"
     externalFacts := ["制定主体是否为国务院计量行政部门、规则事项是否属个体工商户制造修理计量器具范围或管理办法。"] },
   fun stateCouncilMetrologyDept coversScopeOrRules => stateCouncilMetrologyDept.and coversScopeOrRules⟩

theorem householdRulemaking_iff (d m : FactStatus) :
    householdRulemaking.expected d m = .established ↔ d = .established ∧ m = .established :=
  FactStatus.and_eq_established_iff d m

/-- 计量法第8、12—15、17、23、24条逐款规范条目分类。 -/
@[legal_model, legal_non_action] inductive ProductionControlClause where
  | art8UnitStandard
  | art12ResourceReadiness
  | art13NewProductSample
  | art14NonStatutoryBan
  | art15QualityVerification
  | art17HouseholdSimple
  | art17HouseholdRulemaking
  | art23UnassessedNewProductPenalty
  | art24DefectiveInstrumentPenalty
  deriving DecidableEq, Repr

@[legal_model] def art8Clause : LegalModel (List ProductionControlClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 8 "1"
      "企业、事业单位根据需要，可以建立本单位使用的计量标准器具，其各项最高计量标准器具经有关人民政府计量行政部门主持考核合格后使用。")
    "第8条：企事业单位按需建立本单位计量标准器具，最高标准须考核合格后使用。"
    "对照第8条全文，实体判断见 standard。"
    [.art8UnitStandard]

@[legal_model] def art8Mapping : LegalModel.EnumerationMapping art8Clause :=
  art8Clause.mapSingleExplicit
    "企业、事业单位根据需要，可以建立本单位使用的计量标准器具，其各项最高计量标准器具经有关人民政府计量行政部门主持考核合格后使用"
    [.art8UnitStandard]

@[norm_projection] def art8Projection : LegalModel.EnumerationProjection art8Clause :=
  art8Mapping.statement .permission "企业、事业单位"
    (decode := art8Mapping.decodeWrapped "企业、事业单位")
    (prerequisites := ["根据需要"])
    (territorialScope := some "本单位")
    (proceduralTiming := some "经有关人民政府计量行政部门主持考核合格后")

@[legal_model] def art12Clause : LegalModel (List ProductionControlClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 12 "1"
      "制造、修理计量器具的企业、事业单位，必须具有与所制造、修理的计量器具相适应的设施、人员和检定仪器设备。")
    "第12条：制造、修理计量器具的企事业单位须具备相适应的三类资源。"
    "直接复用 Resource 三类条件集合，与 capacity 规则一致。"
    [.art12ResourceReadiness]

@[legal_model] def art12Mapping : LegalModel.EnumerationMapping art12Clause :=
  art12Clause.mapSingleExplicit
    "制造、修理计量器具的企业、事业单位，必须具有与所制造、修理的计量器具相适应的设施、人员和检定仪器设备"
    [.art12ResourceReadiness]

@[norm_projection] def art12Projection : LegalModel.EnumerationProjection art12Clause :=
  art12Mapping.statement .duty "制造、修理计量器具的企业、事业单位"
    (decode := art12Mapping.decodeWrapped "制造、修理计量器具的企业、事业单位，")

@[legal_model] def art13Clause : LegalModel (List ProductionControlClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 13 "1"
      "制造计量器具的企业、事业单位生产本单位未生产过的计量器具新产品，必须经省级以上人民政府计量行政部门对其样品的计量性能考核合格，方可投入生产。")
    "第13条：首次生产计量器具新产品须经省级以上计量行政部门样品考核合格。"
    "对照第13条全文，实体判断见 production。"
    [.art13NewProductSample]

@[legal_model] def art13Mapping : LegalModel.EnumerationMapping art13Clause :=
  art13Clause.mapSingleExplicit
    "制造计量器具的企业、事业单位生产本单位未生产过的计量器具新产品，必须经省级以上人民政府计量行政部门对其样品的计量性能考核合格，方可投入生产"
    [.art13NewProductSample]

@[norm_projection] def art13Projection : LegalModel.EnumerationProjection art13Clause :=
  art13Mapping.statement .duty "制造计量器具的企业、事业单位"
    (decode := art13Mapping.decodeWrapped "制造计量器具的企业、事业单位")
    (prerequisites := ["生产本单位未生产过的计量器具新产品"])

@[legal_model] def art14Clause : LegalModel (List ProductionControlClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 14 "1"
      "任何单位和个人不得违反规定制造、销售和进口非法定计量单位的计量器具。")
    "第14条：禁止违反规定制造、销售和进口非法定计量单位的计量器具。"
    "对照第14条全文，实体判断见 prohibited。"
    [.art14NonStatutoryBan]

@[legal_model] def art14Mapping : LegalModel.EnumerationMapping art14Clause :=
  art14Clause.mapSingleExplicit "任何单位和个人不得违反规定制造、销售和进口非法定计量单位的计量器具" [.art14NonStatutoryBan]

@[norm_projection] def art14Projection : LegalModel.EnumerationProjection art14Clause :=
  art14Mapping.statement .prohibition "任何单位和个人"
    (decode := art14Mapping.decodeWrapped "任何单位和个人")

@[legal_model] def art15Clause : LegalModel (List ProductionControlClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 15 "1"
      "制造、修理计量器具的企业、事业单位必须对制造、修理的计量器具进行检定，保证产品计量性能合格，并对合格产品出具产品合格证。")
    "第15条：制造、修理计量器具须检定、保证性能合格并对合格品出具合格证。"
    "对照第15条全文，实体判断见 quality。"
    [.art15QualityVerification]

@[legal_model] def art15Mapping : LegalModel.EnumerationMapping art15Clause :=
  art15Clause.mapSingleExplicit
    "制造、修理计量器具的企业、事业单位必须对制造、修理的计量器具进行检定，保证产品计量性能合格，并对合格产品出具产品合格证"
    [.art15QualityVerification]

@[norm_projection] def art15Projection : LegalModel.EnumerationProjection art15Clause :=
  art15Mapping.statement .duty "制造、修理计量器具的企业、事业单位"
    (decode := art15Mapping.decodeWrapped "制造、修理计量器具的企业、事业单位")

@[legal_model] def art17p1Clause : LegalModel (List ProductionControlClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 17 "1"
      "个体工商户可以制造、修理简易的计量器具。")
    "第17条第1款：个体工商户可以制造、修理简易的计量器具。"
    "对照第17条第1款全文，实体判断见 household。"
    [.art17HouseholdSimple]

@[legal_model] def art17p1Mapping : LegalModel.EnumerationMapping art17p1Clause :=
  art17p1Clause.mapSingleExplicit "个体工商户可以制造、修理简易的计量器具" [.art17HouseholdSimple]

@[norm_projection] def art17p1Projection : LegalModel.EnumerationProjection art17p1Clause :=
  art17p1Mapping.statement .permission "个体工商户"
    (decode := art17p1Mapping.decodeWrapped "个体工商户")
    (territorialScope := some "简易的计量器具")

@[legal_model] def art17p2Clause : LegalModel (List ProductionControlClause) :=
  householdRulemaking.withExpected [.art17HouseholdRulemaking]
    (conclusion := "第17条第2款：国务院计量行政部门制定个体工商户制造、修理计量器具的范围和管理办法。")
    (scopeNote := "对照第17条第2款全文，实体判断见 householdRulemaking。")

@[legal_model] def art17p2Mapping : LegalModel.EnumerationMapping art17p2Clause :=
  art17p2Clause.mapSingleExplicit "个体工商户制造、修理计量器具的范围和管理办法，由国务院计量行政部门制定" [.art17HouseholdRulemaking]

@[norm_projection] def art17p2Projection : LegalModel.EnumerationProjection art17p2Clause :=
  art17p2Mapping.statement .authority "国务院计量行政部门"
    (decode := art17p2Mapping.decodeExact
      "制定个体工商户制造、修理计量器具的范围和管理办法"
      "个体工商户制造、修理计量器具的范围和管理办法，由国务院计量行政部门制定")

@[legal_model] def art23Clause : LegalModel (List ProductionControlClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 23 "1"
      "制造、销售未经考核合格的计量器具新产品的，责令停止制造、销售该种新产品，没收违法所得，可以并处罚款。")
    "第23条：制造、销售未经考核合格的新产品触发停产停售、没收违法所得及可并处罚款。"
    "对照第23条全文，实体判断见 stopNewProduct。"
    [.art23UnassessedNewProductPenalty]

@[legal_model] def art23Mapping : LegalModel.EnumerationMapping art23Clause :=
  art23Clause.mapSingleExplicit
    "制造、销售未经考核合格的计量器具新产品的，责令停止制造、销售该种新产品，没收违法所得，可以并处罚款"
    [.art23UnassessedNewProductPenalty]

@[norm_projection] def art23Projection : LegalModel.EnumerationProjection art23Clause :=
  art23Mapping.statement .penalty "制造、销售未经考核合格的计量器具新产品的单位或个人"
    (decode := art23Mapping.decodeWrapped "制造、销售未经考核合格的计量器具新产品的，")
    (prerequisites := ["制造、销售未经考核合格的计量器具新产品"])

@[legal_model] def art24Clause : LegalModel (List ProductionControlClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 24 "1"
      "制造、修理、销售的计量器具不合格的，没收违法所得，可以并处罚款。")
    "第24条：制造、修理、销售的计量器具不合格的，没收违法所得并可处罚款。"
    "对照第24条全文，实体判断见 defectiveInstrument。"
    [.art24DefectiveInstrumentPenalty]

@[legal_model] def art24Mapping : LegalModel.EnumerationMapping art24Clause :=
  art24Clause.mapSingleExplicit "制造、修理、销售的计量器具不合格的，没收违法所得，可以并处罚款" [.art24DefectiveInstrumentPenalty]

@[norm_projection] def art24Projection : LegalModel.EnumerationProjection art24Clause :=
  art24Mapping.statement .penalty "制造、修理、销售计量器具不合格的单位或个人"
    (decode := art24Mapping.decodeWrapped "制造、修理、销售的计量器具不合格的，")
    (prerequisites := ["制造、修理、销售的计量器具不合格"])

end CnLaw.Semantics.Economic.Metrology.ProductionControl
