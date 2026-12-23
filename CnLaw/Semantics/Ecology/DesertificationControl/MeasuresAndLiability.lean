import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.TimePeriod

/-!
# 中华人民共和国防沙治沙法（2018-10-26 修正）——治理措施、保障政策、监管责任与附则（第23、30至33、36、45至47条）

法源与版本：采用 2018 年 10 月 26 日修正施行文本（全国法律目录 `cn_07_012`）。
本模块补齐第四至七章尚未由既有模块覆盖的全部 9 条，并证明两项重要跨法与责任衔接结构：
- 第23条：地方政府组织采取人工造林种草、飞播、封沙育林育草、合理调配生态用水等措施恢复植被；
- 第30条：已沙化土地上 8 类重点沿线与周边区域实行单位治理责任制与治理责任书；
- 第31条：自愿前提下组织农村集体经济组织及其成员集中治理与资金劳力折股/补偿；
- 第32条：财政项目预算与 7 类重点项目设立防沙治沙子项目；
- 第33条：**防沙治沙投资两阶段税收优惠不对称规则（投资阶段强制「免征各种税收」 vs 取得一定收益后裁量「可以免征或者减征有关税收」）**及地方补助贴息减免；
- 第36条：国家重点科研示范推广项目及 6 大领域资金补助与税费优惠；
- 第45条：**防沙治沙监督管理人员滥用职权/玩忽职守/徇私舞弊之非罪字面空白与双候选解释分歧定理**（与第44条、水法第64条显式规定非罪行政处分形成鲜明对照）；
- 第46条：**第5条第2款「有关法律」闭合六法枚举及 `2026-08-15`《生态环境法典》第1242条废止《环境保护法》之跨法过时引用临界日期定理**（对应账本 `e1244cc168b9`）；
- 第47条：2018-10-26 修正文本留存原 `2002-01-01` 施行句之双时点边界区分。

共同口径：日期计算采用 `CnLaw.Kernel.TimePeriod.Ymd`，杜绝固定天数近似；候选解释均标 `.unverified`，交由法学复核。
-/

namespace CnLaw.Semantics.Ecology.DesertificationControl.MeasuresAndLiability
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值逻辑析取成立的通用等价式，不承载法条判断"]
private theorem or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立的通用等价式，不承载法条判断"]
private theorem not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第23、30、31条：植被恢复措施、八类区域单位治理责任制与农村集体自愿集中治理 -/

/-- 第23条明列的四项治理已沙化土地措施（末带「等」字为开放列举）。 -/
@[legal_model, legal_non_action] inductive RestorationMeasure where
  | manualAfforestationGrass
  | aerialSeeding
  | sandClosureProtection
  | ecologicalWaterAllocation
  deriving DecidableEq, Repr

@[legal_model] def art23Measures : LegalModel (List RestorationMeasure) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 23) "1"
        "沙化土地所在地区的地方各级人民政府，应当按照防沙治沙规划，组织有关部门、单位和个人，因地制宜地采取人工造林种草、飞机播种造林种草、封沙育林育草和合理调配生态用水等措施，恢复和增加植被，治理已经沙化的土地。"
     methods := [.literal]
     conclusion := "地方政府依规划组织采取人工造林种草、飞播、封沙育林育草、合理调配生态用水等措施治理已沙化土地。"
     scopeNote := "原文含「等措施」，未封闭其他因地制宜的植被恢复措施。"
     externalFacts := ["是否按照防沙治沙规划、四类明列措施及其他因地制宜措施实施情况。"] },
   [.manualAfforestationGrass, .aerialSeeding, .sandClosureProtection, .ecologicalWaterAllocation]⟩

@[legal_model] def art23MeasureTerms : LegalModel.EnumerationMapping art23Measures :=
  { entries := [("人工造林种草", [.manualAfforestationGrass]),
                ("飞机播种造林种草", [.aerialSeeding]),
                ("封沙育林育草", [.sandClosureProtection]),
                ("合理调配生态用水", [.ecologicalWaterAllocation])] }

@[legal_model] def art23RestorationDuty :
    LegalModel (FactStatus → FactStatus → (RestorationMeasure → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := art23Measures.reading.source
     methods := [.literal]
     conclusion := "在沙化土地所在地区须按照防沙治沙规划采取至少一项明列或相当植被恢复措施。"
     scopeNote := "仅核治理措施启动是否满足规划与措施双要件。"
     externalFacts := ["是否位于沙化土地地区、是否遵循防沙治沙规划、采取的具体治理措施。"] },
   fun inDesertifiedRegion followsPlan measureTaken otherMeasure =>
     let anyMeasure := (art23Measures.expected.map measureTaken).foldr FactStatus.or otherMeasure
     inDesertifiedRegion.not.or (followsPlan.and anyMeasure)⟩

theorem art23_restoration_iff (r p o : FactStatus) (m : RestorationMeasure → FactStatus) :
    art23RestorationDuty.expected r p m o = .established ↔
      r = .negated ∨
      (p = .established ∧
       (m .manualAfforestationGrass = .established ∨ m .aerialSeeding = .established ∨
        m .sandClosureProtection = .established ∨ m .ecologicalWaterAllocation = .established ∨
        o = .established)) := by
  simp only [art23RestorationDuty, art23Measures, List.map, List.foldr,
    or_est, not_est, FactStatus.and_eq_established_iff]

/-- 第30条明列实行单位治理责任制的八类空间区域。 -/
@[legal_model, legal_non_action] inductive UnitResponsibilityZone where
  | railwaySides
  | highwaySides
  | riverSides
  | canalSides
  | townSurroundings
  | villageSurroundings
  | factoryMineSurroundings
  | reservoirSurroundings
  deriving DecidableEq, Repr

@[legal_model] def art30Zones : LegalModel (List UnitResponsibilityZone) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 30) "1"
        "已经沙化的土地范围内的铁路、公路、河流和水渠两侧，城镇、村庄、厂矿和水库周围，实行单位治理责任制，由县级以上地方人民政府下达治理责任书，由责任单位负责组织造林种草或者采取其他治理措施。"
     methods := [.literal]
     conclusion := "已沙化土地范围内的铁路、公路、河流、水渠两侧及城镇、村庄、厂矿、水库周围八类区域实行单位治理责任制。"
     scopeNote := "须位于「已经沙化的土地范围内」，尚未沙化的普通土地不适用本条。"
     externalFacts := ["是否位于已沙化土地范围、所属八类空间区域、县级以上地方政府是否下达治理责任书。"] },
   [.railwaySides, .highwaySides, .riverSides, .canalSides,
    .townSurroundings, .villageSurroundings, .factoryMineSurroundings, .reservoirSurroundings]⟩

@[legal_model] def art30ZoneTerms : LegalModel.EnumerationMapping art30Zones :=
  { entries := [("铁路", [.railwaySides]), ("公路", [.highwaySides]),
                ("河流", [.riverSides]), ("水渠", [.canalSides]),
                ("城镇", [.townSurroundings]), ("村庄", [.villageSurroundings]),
                ("厂矿", [.factoryMineSurroundings]), ("水库", [.reservoirSurroundings])] }

@[legal_model] def art30UnitResponsibility :
    LegalModel (FactStatus → (UnitResponsibilityZone → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art30Zones.reading.source
     methods := [.literal]
     conclusion := "位于已沙化土地范围内且属八类区域之一即进入单位治理责任制；经县级以上地方政府下达治理责任书后触发责任单位组织治理义务。"
     scopeNote := "分别核定责任制适用范围与责任书下达后的履行义务。"
     externalFacts := ["已沙化土地属性、具体空间区域类别与县级以上政府下达治理责任书事实。"] },
   fun alreadyDesertified inZone letterIssued =>
     let anyZone := (art30Zones.expected.map inZone).foldr FactStatus.or .negated
     let inRegime := alreadyDesertified.and anyZone
     (inRegime, inRegime.and letterIssued)⟩

theorem art30_requires_desertified_land (z : UnitResponsibilityZone → FactStatus) (l : FactStatus) :
    art30UnitResponsibility.expected .negated z l = (.negated, .negated) := by
  simp [art30UnitResponsibility, FactStatus.and]

/-- 第30条双分量全称等式：对任意已沙化状态、八类区域与责任书下达状态锁定单位治理责任制范围与履行义务。 -/
theorem art30_unit_responsibility_eq (d : FactStatus)
    (z : UnitResponsibilityZone → FactStatus) (l : FactStatus) :
    let anyZone := (art30Zones.expected.map z).foldr FactStatus.or .negated
    let inRegime := d.and anyZone
    art30UnitResponsibility.expected d z l = (inRegime, inRegime.and l) := rfl

@[legal_model] def art31CollectiveCentralizedTreatment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 31) "1"
        "沙化土地所在地区的地方各级人民政府，可以组织当地农村集体经济组织及其成员在自愿的前提下，对已经沙化的土地进行集中治理。农村集体经济组织及其成员投入的资金和劳力，可以折算为治理项目的股份、资本金，也可以采取其他形式给予补偿。"
     methods := [.literal]
     conclusion := "地方政府组织农村集体经济组织及其成员对已沙化土地集中治理须以「自愿」为法定前提；投入的资金和劳力可折算为股份、资本金或其他补偿形式。"
     scopeNote := "组织集中治理及折股补偿均为裁量授权（可以），非强制摊派依据。"
     externalFacts := ["是否沙化土地地区、土地是否已沙化、是否以自愿为前提、是否投入资金或劳力。"] },
   fun inDesertifiedRegion alreadyDesertified voluntary investedFundsOrLabor =>
     let orgAuthorized := FactStatus.all [inDesertifiedRegion, alreadyDesertified, voluntary]
     (orgAuthorized, orgAuthorized.and investedFundsOrLabor)⟩

theorem art31_voluntary_prerequisite (r d i : FactStatus) :
    (art31CollectiveCentralizedTreatment.expected r d .negated i).1 = .negated := by
  cases r <;> cases d <;> rfl

/-- 第31条双分量全称等式：同时锁定自愿集中治理组织授权与折股/资本金补偿触发。 -/
theorem art31_collective_centralized_treatment_eq (r d v i : FactStatus) :
    let orgAuthorized := FactStatus.all [r, d, v]
    art31CollectiveCentralizedTreatment.expected r d v i =
      (orgAuthorized, orgAuthorized.and i) := rfl

/-! ## 第32、33、36条：财政预算子项目、两阶段税收优惠不对称与科研优惠 -/

/-- 第32条明列安排项目时应视情况设立防沙治沙子项目的七类领域。 -/
@[legal_model, legal_non_action] inductive Art32SubprojectSector where
  | povertyAlleviation
  | agriculture
  | waterConservancy
  | roads
  | minerals
  | energy
  | comprehensiveAgriDev
  deriving DecidableEq, Repr

@[legal_model] def art32Sectors : LegalModel (List Art32SubprojectSector) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 32) "1"
        "国务院和沙化土地所在地区的地方各级人民政府应当在本级财政预算中按照防沙治沙规划通过项目预算安排资金，用于本级人民政府确定的防沙治沙工程。在安排扶贫、农业、水利、道路、矿产、能源、农业综合开发等项目时，应当根据具体情况，设立若干防沙治沙子项目。"
     methods := [.literal]
     conclusion := "国务院与沙化土地所在地区地方各级政府应在本级财政通过项目预算安排防沙治沙工程资金，并在安排扶贫、农业、水利、道路、矿产、能源、农业综合开发等项目时视具体情况设立防沙治沙子项目。"
     scopeNote := "原文含「等项目」，属开放列举。"
     externalFacts := ["是否按规划列入本级项目预算、项目所属行业领域及具体情况需要。"] },
   [.povertyAlleviation, .agriculture, .waterConservancy, .roads,
    .minerals, .energy, .comprehensiveAgriDev]⟩

@[legal_model] def art32SectorTerms : LegalModel.EnumerationMapping art32Sectors :=
  { entries := [("扶贫", [.povertyAlleviation]), ("农业", [.agriculture]),
                ("水利", [.waterConservancy]), ("道路", [.roads]),
                ("矿产", [.minerals]), ("能源", [.energy]),
                ("农业综合开发", [.comprehensiveAgriDev])] }

@[legal_model] def art32BudgetAndSubprojects :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art32Sectors.reading.source
     methods := [.literal]
     conclusion := "本级财政按防沙治沙规划通过项目预算安排本级工程资金为必尽义务；安排相关重点领域项目且具体情况需要时须设立防沙治沙子项目。"
     scopeNote := "不替代预算法具体审批程序。"
     externalFacts := ["主体是否属国务院或沙化地区地方政府、预算安排情况、相关项目是否存在防沙治沙需求。"] },
   fun qualifiedGov budgetArrangedInPlan relevantSectorNeedsSubproject =>
     (qualifiedGov.not.or budgetArrangedInPlan,
      qualifiedGov.and relevantSectorNeedsSubproject)⟩

theorem art32_budget_iff (g b s : FactStatus) :
    ((art32BudgetAndSubprojects.expected g b s).1 = .established ↔ g = .negated ∨ b = .established) ∧
    ((art32BudgetAndSubprojects.expected g b s).2 = .established ↔ g = .established ∧ s = .established) := by
  simp [art32BudgetAndSubprojects, or_est, not_est, FactStatus.and_eq_established_iff]

/-- 第33条第3款投资防沙治沙的两阶段税务状态。 -/
@[legal_model, legal_non_action] inductive Art33TaxStage where
  | investmentPhase
  | postIncomePhase
  deriving DecidableEq, Repr

@[legal_model] def art33TaxStages : LegalModel (List Art33TaxStage) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 33) "3"
        "单位和个人投资进行防沙治沙的，在投资阶段免征各种税收；取得一定收益后，可以免征或者减征有关税收。"
     supporting := [
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 33) "1"
          "国务院和省、自治区、直辖市人民政府应当制定优惠政策，鼓励和支持单位和个人防沙治沙。",
        .relatedProvision, "第33条第1款中央与省级制定优惠政策义务。"⟩,
       ⟨.inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 33) "2"
          "县级以上地方人民政府应当按照国家有关规定，根据防沙治沙的面积和难易程度，给予从事防沙治沙活动的单位和个人资金补助、财政贴息以及税费减免等政策优惠。",
        .relatedProvision, "第33条第2款县级以上地方政府按面积和难易程度给予补助贴息减免。"⟩]
     methods := [.literal]
     conclusion := "单位和个人投资防沙治沙时，投资阶段依法享受强制性「免征各种税收」；取得一定收益后转为裁量性「可以免征或者减征有关税收」。"
     scopeNote := "明确区分强制免税与裁量免减两类法律效果，不将取得收益后的裁量优惠等同于投资阶段强制全免。"
     externalFacts := ["是否属投资防沙治沙的单位或个人、当前所处阶段及具体税种规定。"] },
   [.investmentPhase, .postIncomePhase]⟩

@[legal_model] def art33TaxStageTerms : LegalModel.EnumerationMapping art33TaxStages :=
  { entries := [("投资阶段", [.investmentPhase]), ("取得一定收益后", [.postIncomePhase])] }

/-- 返回 `(强制免征各种税收, 裁量可免征或减征有关税收)`。 -/
@[legal_model] def art33TaxPreference :
    LegalModel (FactStatus → Option Art33TaxStage → FactStatus × FactStatus) :=
  ⟨{ source := art33TaxStages.reading.source
     supporting := art33TaxStages.reading.supporting
     methods := [.literal]
     conclusion := "投资阶段触发强制免征各种税收；取得一定收益后不触发强制免税，而触发裁量性免征或减征有关税收。"
     scopeNote := "投资者所处阶段未明时两项均保持未定；非投资主体即便阶段未明，两项仍为否定。"
     externalFacts := ["是否投资进行防沙治沙及所处阶段。"] },
   fun investing stage =>
     match stage with
     | some .investmentPhase => (investing, .negated)
     | some .postIncomePhase => (.negated, investing)
     | none => (investing.and .undetermined, investing.and .undetermined)⟩

/-- 第33条第3款两阶段税收优惠法律效果分离定理：
投资阶段系强制免征，取得一定收益后转为裁量免减，两阶段效果严格互斥。 -/
theorem art33_mandatory_vs_discretionary_tax_split :
    art33TaxPreference.expected .established (some .investmentPhase) = (.established, .negated) ∧
    art33TaxPreference.expected .established (some .postIncomePhase) = (.negated, .established) ∧
    art33TaxPreference.expected .established none = (.undetermined, .undetermined) := by
  decide

/-- 第33条第3款全称等式：对任意投资状态与全部三类阶段输入锁定投资阶段强制免税、收益后裁量免减及阶段未明未定。 -/
theorem art33_tax_preference_eq (investing : FactStatus) :
    art33TaxPreference.expected investing (some .investmentPhase) = (investing, .negated) ∧
    art33TaxPreference.expected investing (some .postIncomePhase) = (.negated, investing) ∧
    art33TaxPreference.expected investing none =
      (investing.and .undetermined, investing.and .undetermined) :=
  ⟨rfl, rfl, rfl⟩

/-- 第36条明列给予资金补助、税费减免等政策优惠的六类科研与技术推广领域。 -/
@[legal_model, legal_non_action] inductive Art36ResearchDomain where
  | desertificationControl
  | desertEnergy
  | desertEconomicCrops
  | waterSavingIrrigation
  | grasslandDegradationPrevention
  | drylandFarming
  deriving DecidableEq, Repr

@[legal_model] def art36Domains : LegalModel (List Art36ResearchDomain) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 36) "1"
        "国家根据防沙治沙的需要，组织设立防沙治沙重点科研项目和示范、推广项目，并对防沙治沙、沙区能源、沙生经济作物、节水灌溉、防止草原退化、沙地旱作农业等方面的科学研究与技术推广给予资金补助、税费减免等政策优惠。"
     methods := [.literal]
     conclusion := "在防沙治沙、沙区能源、沙生经济作物、节水灌溉、防止草原退化、沙地旱作农业等方面开展科研与技术推广，落入国家资金补助与税费减免政策优惠范围。"
     scopeNote := "原文含「等方面」，留作开放兜底。"
     externalFacts := ["活动是否属科学研究或技术推广以及所属领域。"] },
   [.desertificationControl, .desertEnergy, .desertEconomicCrops,
    .waterSavingIrrigation, .grasslandDegradationPrevention, .drylandFarming]⟩

@[legal_model] def art36DomainTerms : LegalModel.EnumerationMapping art36Domains :=
  { entries := [("防沙治沙", [.desertificationControl]),
                ("沙区能源", [.desertEnergy]),
                ("沙生经济作物", [.desertEconomicCrops]),
                ("节水灌溉", [.waterSavingIrrigation]),
                ("防止草原退化", [.grasslandDegradationPrevention]),
                ("沙地旱作农业", [.drylandFarming])] }

@[legal_model] def art36ResearchIncentive :
    LegalModel (FactStatus → (Art36ResearchDomain → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := art36Domains.reading.source
     methods := [.literal]
     conclusion := "属科研或技术推广活动且落入六类明列领域之一或其他相当领域时，触发第36条政策优惠适用范围。"
     scopeNote := "具体补助金额与减免幅度由外部财税政策核定。"
     externalFacts := ["科研/技术推广属性及所涉具体领域。"] },
   fun isResearchOrPromo domain otherDomain =>
     let anyDomain := (art36Domains.expected.map domain).foldr FactStatus.or otherDomain
     isResearchOrPromo.and anyDomain⟩

theorem art36_research_incentive_iff (r o : FactStatus) (d : Art36ResearchDomain → FactStatus) :
    art36ResearchIncentive.expected r d o = .established ↔
      r = .established ∧
      (d .desertificationControl = .established ∨ d .desertEnergy = .established ∨
       d .desertEconomicCrops = .established ∨ d .waterSavingIrrigation = .established ∨
       d .grasslandDegradationPrevention = .established ∨ d .drylandFarming = .established ∨
       o = .established) := by
  simp only [art36ResearchIncentive, art36Domains, List.map, List.foldr,
    FactStatus.and_eq_established_iff, or_est]

/-! ## 第45条：监督管理人员渎职仅列刑事责任之非罪字面空白与双候选解释对照 -/

@[legal_model] structure Art45Facts where
  isSupervisionStaff : FactStatus
  abuseOfPower : FactStatus
  neglectOfDuty : FactStatus
  malpracticeForPersonalGain : FactStatus
  crimeEstablished : FactStatus
  /-- 其他法律（如公职人员政务处分法、公务员法）是否提供非罪处分依据，仅供候选解释对照。 -/
  externalDisciplinaryBasis : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art45ExpressRemedies where
  criminalLiability : FactStatus
  /-- 本条字面未列明「尚不构成犯罪的，依法给予处分」通道，negated 仅表本条未明文列明。 -/
  expressDisciplinarySanction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art45OversightLiability :
    LegalModel (Art45Facts → Art45ExpressRemedies) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 45) "1"
        "防沙治沙监督管理人员滥用职权、玩忽职守、徇私舞弊，构成犯罪的，依法追究刑事责任。"
     methods := [.literal, .systematic]
     conclusion := "防沙治沙监督管理人员实施滥用职权、玩忽职守或徇私舞弊构成犯罪的追究刑责；本条字面未规定尚不构成犯罪时的行政/政务处分渠道。"
     scopeNote := "对照同法第44条与《水法》第64条显式保留非罪处分分支，本条在非罪区间保持字面沉默，须经法学复核判断系立法有意留待公务员法/政务处分法补足抑或条文体例疏漏。"
     externalFacts := ["监督管理人员身份、三类渎职行为、犯罪构成与其他法律处分依据。"] },
   fun f =>
     let misconduct := f.isSupervisionStaff.and
       ((f.abuseOfPower.or f.neglectOfDuty).or f.malpracticeForPersonalGain)
     ⟨misconduct.and f.crimeEstablished, .negated⟩⟩

@[legal_model] def art45Candidate :
    LegalModel (Bool → Interpretation.Candidate Art45Facts) :=
  ⟨{ source := art45OversightLiability.reading.source
     methods := [.literal, .systematic]
     conclusion := "对照第45条仅按本条字面（仅刑责）与体系结合其他公职处分法律（非罪亦可处分）两项候选解释。"
     scopeNote := "均标记 unverified，交由法学复核，不预判定为立法缺陷；外部处分候选以具体人员身份及外部处分法条依据（如公职人员政务处分法、公务员法）由外部核定为前提。" },
   fun includeExternalLaw => {
     id := if includeExternalLaw then "desertification-art45-with-external-discipline"
           else "desertification-art45-literal-criminal-only"
     provisionId := "cn_07_012#art45"
     methods := if includeExternalLaw then [.systematic] else [.literal]
     basis := {
       kind := if includeExternalLaw then .doctrinalOpinion else .statutoryText
       sourceTitle := if includeExternalLaw then "其他公职人员处分法律补充适用假设"
                      else "《中华人民共和国防沙治沙法》第45条（2018-10-26修正文本）"
       scopeNote := "防沙治沙监督管理人员非罪渎职之责任衔接"
     }
     status := .unverified
     applies := fun f => f.isSupervisionStaff = .established ∧
       (f.abuseOfPower = .established ∨ f.neglectOfDuty = .established ∨
        f.malpracticeForPersonalGain = .established)
     holds := fun f =>
       (art45OversightLiability.expected f).criminalLiability = .established ∨
       (includeExternalLaw ∧ f.externalDisciplinaryBasis = .established) }⟩

/-- 第45条非罪渎职字面空白与双候选解释分歧定理：
监督管理人员玩忽职守但尚不构成犯罪时，第45条字面全部通道未触发；两候选解释在此情形下严格分歧。 -/
theorem art45_non_criminal_gap_and_candidate_disagreement :
    let f : Art45Facts :=
      ⟨.established, .negated, .established, .negated, .negated, .established⟩
    art45OversightLiability.expected f = ⟨.negated, .negated⟩ ∧
    (art45Candidate.expected false).isCurrent = false ∧
    (art45Candidate.expected true).isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun x : Art45Facts => x.isSupervisionStaff = .established ∧
        (x.abuseOfPower = .established ∨ x.neglectOfDuty = .established ∨
         x.malpracticeForPersonalGain = .established))
      (art45Candidate.expected false).holds
      (art45Candidate.expected true).holds := by
  let f : Art45Facts :=
    ⟨.established, .negated, .established, .negated, .negated, .established⟩
  refine ⟨rfl, rfl, rfl, ⟨f, ⟨rfl, Or.inr (Or.inl rfl)⟩, Or.inr ⟨?_, ?_⟩⟩⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · intro h
    rcases h with h1 | ⟨h2, _⟩
    · simp [art45OversightLiability, f, FactStatus.and, FactStatus.or] at h1
    · cases h2

/-- 第45条双分量全称等式：锁定第45条字面刑责触发与本条未明文列明非罪行政处分两项输出。 -/
theorem art45_oversight_liability_eq (f : Art45Facts) :
    let misconduct := f.isSupervisionStaff.and
      ((f.abuseOfPower.or f.neglectOfDuty).or f.malpracticeForPersonalGain)
    art45OversightLiability.expected f = ⟨misconduct.and f.crimeEstablished, .negated⟩ := rfl

/-! ## 第46、47条：第5条第2款闭合六法列举、2026-08-15《环境保护法》废止边界与原施行日留存 -/

/-- 第46条明文界定第5条第2款「有关法律」的六部法律。 -/
@[legal_model, legal_non_action] inductive Art46RelatedStatute where
  | forestLaw
  | grasslandLaw
  | soilAndWaterConservationLaw
  | landAdministrationLaw
  | environmentalProtectionLaw
  | meteorologyLaw
  deriving DecidableEq, Repr

@[legal_model] def art46RelatedLaws : LegalModel (List Art46RelatedStatute) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 46) "1"
        "本法第五条第二款中所称的有关法律，是指《中华人民共和国森林法》《中华人民共和国草原法》《中华人民共和国水土保持法》《中华人民共和国土地管理法》《中华人民共和国环境保护法》和《中华人民共和国气象法》。"
     methods := [.literal]
     conclusion := "第46条闭合列举森林法、草原法、水土保持法、土地管理法、环境保护法、气象法六部法律作为第5条第2款所称有关法律。"
     scopeNote := "自2026-08-15《生态环境法典》第1242条施行废止《环境保护法》起，列表第5项指向已废止法律（对应账本 e1244cc168b9）。"
     externalFacts := ["待核查的关联法律类别及公历查询日期。"] },
   [.forestLaw, .grasslandLaw, .soilAndWaterConservationLaw,
    .landAdministrationLaw, .environmentalProtectionLaw, .meteorologyLaw]⟩

@[legal_model] def art46RelatedLawTerms : LegalModel.EnumerationMapping art46RelatedLaws :=
  { entries := [("《中华人民共和国森林法》", [.forestLaw]),
                ("《中华人民共和国草原法》", [.grasslandLaw]),
                ("《中华人民共和国水土保持法》", [.soilAndWaterConservationLaw]),
                ("《中华人民共和国土地管理法》", [.landAdministrationLaw]),
                ("《中华人民共和国环境保护法》", [.environmentalProtectionLaw]),
                ("《中华人民共和国气象法》", [.meteorologyLaw])] }

/-- 《生态环境法典》第1242条废止《中华人民共和国环境保护法》的公历日期：`2026-08-15`。 -/
@[legal_auxiliary "生态环境法典第1242条废止环境保护法的公历日期常量"]
def envProtectionLawRepealDate : Ymd := ⟨2026, 8, 15⟩

/-- 检验第46条各援引法律在指定公历日期是否仍处于原单行法现行有效状态。 -/
@[legal_model] def art46CitedStatuteInForceOn :
    LegalModel (Art46RelatedStatute → Ymd → FactStatus) :=
  ⟨{ source := art46RelatedLaws.reading.source
     methods := [.literal, .systematic]
     conclusion := "除《中华人民共和国环境保护法》于2026-08-15被《生态环境法典》第1242条废止外，其余五部法律在有效公历日期下按本模型当前状态保持有效；非法日期返回未定。"
     scopeNote := "仅核查2026-08-15《生态环境法典》第1242条废止《环境保护法》这一次临界切换，不据此确定任意历史日期的有效性，亦不预断其余五法变动或新法典具体承接结果。"
     externalFacts := ["所查法律类别及合法公历查询日期。"] },
   fun law d =>
     if !d.valid then .undetermined
     else match law with
       | .environmentalProtectionLaw => FactStatus.ofBool (d.lt envProtectionLawRepealDate)
       | _ => .established⟩

/-- 第46条跨法过时引用临界日期定理（账本 `e1244cc168b9`）：
2026-08-14 当日六部援引法律均有效；自 2026-08-15 起《环境保护法》已废止，而其余五法仍有效。 -/
theorem art46_environmental_law_repeal_boundary :
    art46CitedStatuteInForceOn.expected .environmentalProtectionLaw ⟨2026, 8, 14⟩ = .established ∧
    art46CitedStatuteInForceOn.expected .environmentalProtectionLaw ⟨2026, 8, 15⟩ = .negated ∧
    art46CitedStatuteInForceOn.expected .forestLaw ⟨2026, 8, 15⟩ = .established ∧
    art46CitedStatuteInForceOn.expected .environmentalProtectionLaw ⟨2026, 2, 30⟩ = .undetermined := by
  decide

/-- 第46条全称等式：对六部援引法律及任意公历日期锁定非法日期未定与 2026-08-15 废止切换。 -/
theorem art46_cited_statute_in_force_eq (law : Art46RelatedStatute) (d : Ymd) :
    art46CitedStatuteInForceOn.expected law d =
      if !d.valid then .undetermined
      else match law with
        | .environmentalProtectionLaw => FactStatus.ofBool (d.lt envProtectionLawRepealDate)
        | _ => .established := rfl

/-- 第47条历史留存施行日边界：2018-10-26 修正文本仍留存原 2002-01-01 施行句，
显式区分原法施行日（2002-01-01）与 2018 年修正施行日（2018-10-26）。 -/
@[legal_model] def art47EffectiveDateBoundary : LegalModel (Ymd → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_012", "2018-10-26"⟩ (.ordinary 47) "1"
        "本法自2002年1月1日起施行。"
     methods := [.literal, .historical]
     conclusion := "分别检验查询公历日期是否不早于原法施行日（2002-01-01）与2018年修正施行日（2018-10-26）；非法日期返回未定。"
     scopeNote := "2018年修正文本保留原2002-01-01施行句，不以此推定2018年修正条款溯及2002年。"
     externalFacts := ["待核查公历日期与条款是否属2018年修正内容。"] },
   fun d =>
     if !d.valid then (.undetermined, .undetermined)
     else
       (FactStatus.ofBool (Ymd.le ⟨2002, 1, 1⟩ d),
        FactStatus.ofBool (Ymd.le ⟨2018, 10, 26⟩ d))⟩

theorem art47_retained_effective_date_split :
    art47EffectiveDateBoundary.expected ⟨2001, 12, 31⟩ = (.negated, .negated) ∧
    art47EffectiveDateBoundary.expected ⟨2002, 1, 1⟩ = (.established, .negated) ∧
    art47EffectiveDateBoundary.expected ⟨2018, 10, 25⟩ = (.established, .negated) ∧
    art47EffectiveDateBoundary.expected ⟨2018, 10, 26⟩ = (.established, .established) := by
  decide

/-- 第47条全称等式：对任意公历日期锁定非法日期未定以及原施行日（2002-01-01）与修正施行日（2018-10-26）双比较。 -/
theorem art47_effective_date_boundary_eq (d : Ymd) :
    art47EffectiveDateBoundary.expected d =
      if !d.valid then (.undetermined, .undetermined)
      else (FactStatus.ofBool (Ymd.le ⟨2002, 1, 1⟩ d),
            FactStatus.ofBool (Ymd.le ⟨2018, 10, 26⟩ d)) := rfl

/-! ## 匿名回归核验 -/

example :
    (art30UnitResponsibility.expected .established
      (fun z => if z = .railwaySides then .established else .negated) .established) =
      (.established, .established) ∧
    (art30UnitResponsibility.expected .established
      (fun z => if z = .railwaySides then .established else .negated) .negated) =
      (.established, .negated) := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art23_restoration_negated_iff (r p o : FactStatus) (m : RestorationMeasure → FactStatus) :
    art23RestorationDuty.expected r p m o = .negated ↔
      r = .established ∧
      (p = .negated ∨
        (m .manualAfforestationGrass = .negated ∧
         m .aerialSeeding = .negated ∧
         m .sandClosureProtection = .negated ∧
         m .ecologicalWaterAllocation = .negated ∧
         o = .negated)) := by
  simp [art23RestorationDuty, art23Measures, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem art32_budget_negated_iff (g b s : FactStatus) :
    ((art32BudgetAndSubprojects.expected g b s).1 = .negated ↔ g = .established ∧ b = .negated) ∧
    ((art32BudgetAndSubprojects.expected g b s).2 = .negated ↔ g = .negated ∨ s = .negated) := by
  simp [art32BudgetAndSubprojects, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art36_research_incentive_negated_iff (r o : FactStatus)
    (d : Art36ResearchDomain → FactStatus) :
    art36ResearchIncentive.expected r d o = .negated ↔
      r = .negated ∨
      (d .desertificationControl = .negated ∧
       d .desertEnergy = .negated ∧
       d .desertEconomicCrops = .negated ∧
       d .waterSavingIrrigation = .negated ∧
       d .grasslandDegradationPrevention = .negated ∧
       d .drylandFarming = .negated ∧
       o = .negated) := by
  simp [art36ResearchIncentive, art36Domains, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff]

end CnLaw.Semantics.Ecology.DesertificationControl.MeasuresAndLiability
