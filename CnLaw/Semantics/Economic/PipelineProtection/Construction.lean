import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国石油天然气管道保护法》施工与工程相遇
2010-06-25 通过，2010-10-01 施行。https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201806/t20180628_776543.html
第30–33、35–37、44–45条。距离均为整数厘米。先核作业类别和各自的测量基准，
再分别判断禁止、申请、通知与工程费用。一次检查一种已核定行为，复合作业逐项查，
任何单项否定均不构成开工许可。未知或相互矛盾的原始材料须按未核定输入。
-/

namespace CnLaw.Semantics.Economic.PipelineProtection.Construction
open CnLaw CnLaw.Organization

/-- 依下列逐项词表区分作业。canal 为同时属于修渠和新改扩建河渠的作业。 -/
@[legal_model, legal_action] inductive Work where
  | tree | shrub | vine | reed | bamboo
  | otherDeep | soil | quarry | fire | stack
  | discharge | mechanicalDig | pond | canal | otherCanal
  | yard | farm | greenhouse | pen | house
  | otherBuild | anchor | drag | sand | mud
  | underwater | mine | blast | cross | rail
  | road | waterway | power | cable | fibre
  | ground | lightning | seismic | dig | drill
  deriving DecidableEq

@[legal_model] def planting : LegalModel (List Work) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 30 "1.1"
        "种植乔木、灌木、藤类、芦苇、竹子或者其他根系深达管道埋设部位可能损坏管道防腐层的深根植物；"
     methods := [.literal]
     conclusion := "种植前五类或符合根系深度和潜在损害双重限定的其他植物。"
     scopeNote := "其他植物须另核根系和风险。" },
   [.tree, .shrub, .vine, .reed, .bamboo, .otherDeep]⟩

@[legal_model] def plantingMapping : LegalModel.EnumerationMapping planting where
  entries := [("乔木", [.tree]),
              ("灌木", [.shrub]),
              ("藤类", [.vine]),
              ("芦苇", [.reed]),
              ("竹子", [.bamboo]),
              ("其他根系深达管道埋设部位可能损坏管道防腐层的深根植物", [.otherDeep])]

@[legal_model] def surface : LegalModel (List Work) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 30 "1.2"
        "取土、采石、用火、堆放重物、排放腐蚀性物质、使用机械工具进行挖掘施工；"
     methods := [.literal]
     conclusion := "机械工具限定挖掘施工。"
     scopeNote := "是否另属工程挖掘须另核。" },
   [.soil, .quarry, .fire, .stack, .discharge, .mechanicalDig]⟩

@[legal_model] def surfaceMapping : LegalModel.EnumerationMapping surface where
  entries := [("取土", [.soil]),
              ("采石", [.quarry]),
              ("用火", [.fire]),
              ("堆放重物", [.stack]),
              ("排放腐蚀性物质", [.discharge]),
              ("使用机械工具进行挖掘施工", [.mechanicalDig])]

@[legal_model] def building : LegalModel (List Work) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 30 "1.3"
        "挖塘、修渠、修晒场、修建水产养殖场、建温室、建家畜棚圈、建房以及修建其他建筑物、构筑物。"
     methods := [.literal]
     conclusion := "修渠分为兼属第二项河渠工程和确定不属该项两类。"
     scopeNote := "第二项指第35条第一款第二项。兼属关系未核时两类分别试算，其他建筑物和构筑物保留开放归类。" },
   [.pond, .canal, .otherCanal, .yard, .farm, .greenhouse, .pen, .house, .otherBuild]⟩

@[legal_model] def buildingMapping : LegalModel.EnumerationMapping building where
  entries := [("挖塘", [.pond]),
              ("修渠", [.canal, .otherCanal]),
              ("修晒场", [.yard]),
              ("修建水产养殖场", [.farm]),
              ("建温室", [.greenhouse]),
              ("建家畜棚圈", [.pen]),
              ("建房", [.house]),
              ("修建其他建筑物、构筑物", [.otherBuild])]

@[legal_model] def riverWorks : LegalModel (List Work) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 32 "1"
        "在穿越河流的管道线路中心线两侧各五百米地域范围内，禁止抛锚、拖锚、挖砂、挖泥、采石、水下爆破。但是，在保障管道安全的条件下，为防洪和航道通畅而进行的养护疏浚作业除外。"
     methods := [.literal]
     conclusion := "水下限定爆破，采石另列。"
     scopeNote := "养护疏浚例外另核。" },
   [.anchor, .drag, .sand, .mud, .quarry, .underwater]⟩

@[legal_model] def riverWorksMapping : LegalModel.EnumerationMapping riverWorks where
  entries := [("抛锚", [.anchor]),
              ("拖锚", [.drag]),
              ("挖砂", [.sand]),
              ("挖泥", [.mud]),
              ("采石", [.quarry]),
              ("水下爆破", [.underwater])]

@[legal_model] def tunnelWorks : LegalModel (List Work) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 33 "1"
        "在管道专用隧道中心线两侧各一千米地域范围内，除本条第二款规定的情形外，禁止采石、采矿、爆破。"
     methods := [.literal]
     conclusion := "爆破包括水下爆破。"
     scopeNote := "是否在专用隧道保护区另核。" },
   [.quarry, .mine, .blast, .underwater]⟩

@[legal_model] def tunnelWorksMapping : LegalModel.EnumerationMapping tunnelWorks where
  entries := [("采石", [.quarry]),
              ("采矿", [.mine]),
              ("爆破", [.blast, .underwater])]

@[legal_model] def exceptionWorks : LegalModel (List Work) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 33 "2"
        "在前款规定的地域范围内，因修建铁路、公路、水利工程等公共工程，确需实施采石、爆破作业的，应当经管道所在地县级人民政府主管管道保护工作的部门批准，并采取必要的安全防护措施，方可实施。"
     methods := [.literal]
     conclusion := "例外仅列采石、爆破。"
     scopeNote := "采矿不随公共工程一同进入例外。" },
   [.quarry, .blast, .underwater]⟩

@[legal_model] def exceptionWorksMapping : LegalModel.EnumerationMapping exceptionWorks where
  entries := [("采石", [.quarry]),
              ("爆破", [.blast, .underwater])]

@[legal_model] def crossing : LegalModel (List Work) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 35 "1.1"
        "穿跨越管道的施工作业；"
     methods := [.literal]
     conclusion := "穿跨越管道本身即列入。"
     scopeNote := "与按距离判断的项目分别核实。" },
   [.cross]⟩

@[legal_model] def crossingMapping : LegalModel.EnumerationMapping crossing where
  entries := [("穿跨越管道的施工作业", [.cross])]

@[legal_model] def nearWorks : LegalModel (List Work) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 35 "1.2"
        "在管道线路中心线两侧各五米至五十米和本法第五十八条第一项所列管道附属设施周边一百米地域范围内，新建、改建、扩建铁路、公路、河渠，架设电力线路，埋设地下电缆、光缆，设置安全接地体、避雷接地体；"
     methods := [.literal]
     conclusion := "前三种建设方式均适用于铁路、公路、河渠。河渠工程分兼属修渠和其余两类。"
     scopeNote := "类别取决于实际工程内容。" },
   [.rail, .road, .canal, .waterway, .power, .cable, .fibre, .ground, .lightning]⟩

@[legal_model] def nearWorksMapping : LegalModel.EnumerationMapping nearWorks where
  entries := [("新建、改建、扩建铁路、公路、河渠", [.rail, .road, .canal, .waterway]),
              ("架设电力线路", [.power]),
              ("埋设地下电缆、光缆", [.cable, .fibre]),
              ("设置安全接地体、避雷接地体", [.ground, .lightning])]

@[legal_model] def wideWorks : LegalModel (List Work) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 35 "1.3"
        "在管道线路中心线两侧各二百米和本法第五十八条第一项所列管道附属设施周边五百米地域范围内，进行爆破、地震法勘探或者工程挖掘、工程钻探、采矿。"
     methods := [.literal]
     conclusion := "五类作业均按线路或设施范围判断。"
     scopeNote := "仅就施工作业判断申请义务。" },
   [.blast, .underwater, .seismic, .dig, .drill, .mine]⟩

@[legal_model] def wideWorksMapping : LegalModel.EnumerationMapping wideWorks where
  entries := [("爆破", [.blast, .underwater]),
              ("地震法勘探", [.seismic]),
              ("工程挖掘", [.dig]),
              ("工程钻探", [.drill]),
              ("采矿", [.mine])]

@[legal_model] def actionVocabulary : LegalModel (Work → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := planting.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨surface.reading.source, .relatedProvision, "第30条所列行为。"⟩,
       ⟨building.reading.source, .relatedProvision, "第30条所列行为。"⟩,
       ⟨riverWorks.reading.source, .relatedProvision, "第32条所列行为。"⟩,
       ⟨tunnelWorks.reading.source, .relatedProvision, "第33条所列行为。"⟩,
       ⟨exceptionWorks.reading.source, .relatedProvision, "第33条所列行为。"⟩,
       ⟨crossing.reading.source, .relatedProvision, "第35条所列行为。"⟩,
       ⟨nearWorks.reading.source, .relatedProvision, "第35条所列行为。"⟩,
       ⟨wideWorks.reading.source, .relatedProvision, "第35条所列行为。"⟩]
     conclusion := "各项均表示实施相应行为，共享词汇仅记录实施这一层含义。"
     scopeNote := "具体动作、对象和限制由各项词表保留。" },
   fun _ => [.conduct]⟩

@[legal_auxiliary "将已核类别与有限集合比对，缺少分类证据时保留未定"]
private def listed {α : Type} [DecidableEq α] (xs : List α) : Option α → FactStatus
  | none => .undetermined
  | some x => .ofBool (decide (x ∈ xs))

@[legal_auxiliary "把可判定的自然数比较提升到三值，未知测量不当作零"]
private def test (p : Nat → Bool) : Option Nat → FactStatus
  | none => .undetermined
  | some d => .ofBool (p d)

/-- 分别指定第30条上限和第35条第二项下限是否包含五米。只用于比较读法。 -/
@[legal_model] structure Endpoints where
  includeUpper : Bool
  includeLower : Bool

@[legal_model] def lineBan : LegalModel (Endpoints → Option Nat → Option Work → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 30 "1"
        "在管道线路中心线两侧各五米地域范围内，禁止下列危害管道安全的行为："
     methods := [.literal, .systematic]
     supporting := [⟨planting.reading.source, .relatedProvision, "种植。"⟩,
       ⟨surface.reading.source, .relatedProvision, "取土等行为。"⟩,
       ⟨building.reading.source, .relatedProvision, "修渠等建设。"⟩]
     conclusion := "对中心线两侧分别比较五米上限，再核是否落入任一禁止项。"
     scopeNote := "上限是否含本数由读法指定，不因另有申请义务消除禁止。" },
   fun r line w =>
     (test (fun d => decide (d < 500) || (r.includeUpper && decide (d = 500))) line).and
       (listed (planting.expected ++ surface.expected ++ building.expected) w)⟩

/-- 第31条两类场所，列名以外仍须核实是否同类。 -/
@[legal_model, legal_non_action] inductive Site where
  | estate | school | hospital | entertainment | station
  | mall | otherCrowded | substation | petrol | gas
  | oilTank | gasTank | otherHazardous
  deriving DecidableEq

@[legal_model] def crowded : LegalModel (List Site) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 31 "1.1"
        "居民小区、学校、医院、娱乐场所、车站、商场等人口密集的建筑物；"
     methods := [.literal]
     conclusion := "按人口密集建筑物理解开放范围。"
     scopeNote := "不另定人数门槛。" },
   [.estate, .school, .hospital, .entertainment, .station, .mall, .otherCrowded]⟩

@[legal_model] def crowdedMapping : LegalModel.EnumerationMapping crowded where
  entries := [("居民小区", [.estate]),
              ("学校", [.school]),
              ("医院", [.hospital]),
              ("娱乐场所", [.entertainment]),
              ("车站", [.station]),
              ("商场", [.mall]),
              ("等人口密集的建筑物", [.otherCrowded])]

@[legal_model] def hazardous : LegalModel (List Site) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 31 "1.2"
        "变电站、加油站、加气站、储油罐、储气罐等易燃易爆物品的生产、经营、存储场所。"
     methods := [.literal]
     conclusion := "保留列名及同类场所。"
     scopeNote := "其他场所的物品性质和用途待外部确认。" },
   [.substation, .petrol, .gas, .oilTank, .gasTank, .otherHazardous]⟩

@[legal_model] def hazardousMapping : LegalModel.EnumerationMapping hazardous where
  entries := [("变电站", [.substation]),
              ("加油站", [.petrol]),
              ("加气站", [.gas]),
              ("储油罐", [.oilTank]),
              ("储气罐", [.gasTank]),
              ("等易燃易爆物品的生产、经营、存储场所", [.otherHazardous])]

@[legal_model] def spacing : LegalModel (Option Site → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 31 "1"
        "在管道线路中心线两侧和本法第五十八条第一项所列管道附属设施周边修建下列建筑物、构筑物的，建筑物、构筑物与管道线路和管道附属设施的距离应当符合国家技术规范的强制性要求："
     methods := [.literal, .systematic]
     supporting := [⟨crowded.reading.source, .relatedProvision, "人口密集建筑。"⟩,
       ⟨hazardous.reading.source, .relatedProvision, "易燃易爆场所。"⟩,
       ⟨.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 31 "2"
        "前款规定的国家技术规范的强制性要求，应当按照保障管道及建筑物、构筑物安全和节约用地的原则确定。", .relatedProvision, "安全与节地是制定规范的原则，不能从本款推出固定米数。"⟩]
     conclusion := "就所查建筑分别核实是否在沿线或指定设施周边修建，以及应核距离是否符合强制要求。"
     scopeNote := "第二个输出为已触发且距离不合规。未列入本次分类的个案不得推定合规。"
     externalFacts := ["第58条第一项设施身份、适用的国家技术规范及全部应核距离。"] },
   fun site along around conforms =>
     let duty := (along.or around).and (listed (crowded.expected ++ hazardous.expected) site)
     (duty, duty.and conforms.not)⟩

@[legal_model] def standardPrinciples : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 31 "2"
        "前款规定的国家技术规范的强制性要求，应当按照保障管道及建筑物、构筑物安全和节约用地的原则确定。"
     methods := [.literal]
     conclusion := "确定强制要求须兼顾管道安全、建筑物构筑物安全和节地。"
     scopeNote := "只检查制定原则，不能据此推知具体工程合规。" },
   fun line buildings land => line.and (buildings.and land)⟩

theorem spacing_breach (site : Site) (a b c : FactStatus) :
    (spacing.expected (some site) a b c).2 = .established ↔
      (a = .established ∨ b = .established) ∧ c = .negated := by
  have h : listed (crowded.expected ++ hazardous.expected) (some site) = .established := by
    cases site <;> decide
  change ((a.or b).and (listed _ (some site))).and c.not = .established ↔ _
  rw [h]
  cases a <;> cases b <;> cases c <;> decide

@[legal_model] def riverBan : LegalModel (Option Nat → Option Work → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := riverWorks.reading.source
     methods := [.literal]
     conclusion := "穿河段五百米内列举行为原则禁止。例外须同时核实安全、养护疏浚性质及法定目的。"
     scopeNote := "仅判断本条。防洪和航道通畅作为完整目的输入，不替代对具体目的的解释。"
     externalFacts := ["穿河段中心线距离、行为及这一作业是否满足例外各要素。"] },
   fun river w safe maintenance purpose =>
     ((test (fun d => decide (d ≤ 50000)) river).and (listed riverWorks.expected w)).and
       (safe.and (maintenance.and purpose)).not⟩

theorem dredging_exception (d : Nat) (hd : d ≤ 50000) (s m p : FactStatus) :
    riverBan.expected (some d) (some .mud) s m p = .negated ↔
      s = .established ∧ m = .established ∧ p = .established := by
  have h : test (fun n => decide (n ≤ 50000)) (some d) = .established := by
    simp [test, hd, FactStatus.ofBool]
  change ((test _ _).and (listed _ _)).and _ = _ ↔ _
  rw [h]
  cases s <;> cases m <;> cases p <;> decide


/-- 公共工程种类，其他工程是否具有公共属性须另核。 -/
@[legal_model, legal_non_action] inductive PublicProject where
  | rail | road | water | other
  deriving DecidableEq

@[legal_model] def projects : LegalModel (List PublicProject) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 33 "2"
        "在前款规定的地域范围内，因修建铁路、公路、水利工程等公共工程，确需实施采石、爆破作业的，应当经管道所在地县级人民政府主管管道保护工作的部门批准，并采取必要的安全防护措施，方可实施。"
     methods := [.literal]
     conclusion := "列名三类并保留其他公共工程。"
     scopeNote := "仅涉及修建该工程所需的作业。" },
   [.rail, .road, .water, .other]⟩

@[legal_model] def projectsMapping : LegalModel.EnumerationMapping projects where
  entries := [("铁路", [.rail]),
              ("公路", [.road]),
              ("水利工程", [.water]),
              ("等公共工程", [.other])]

@[legal_model] def publicPurpose : LegalModel ((PublicProject → FactStatus) → FactStatus) :=
  ⟨{ source := projects.reading.source
     methods := [.literal]
     conclusion := "核实是否为修建任一公共工程。"
     scopeNote := "确有必要和批准手续另核。" },
   fun evidence => (projects.expected.map evidence).foldr FactStatus.or .negated⟩

/-- publicProject 取 publicPurpose 的结果。另核作业必要性及实施前的批准、防护。 -/
@[legal_model] structure TunnelFacts where
  publicProject : FactStatus
  necessary : FactStatus
  countyApproval : FactStatus
  safeguards : FactStatus

@[legal_model] def tunnel : LegalModel (Option Nat → Option Work → TunnelFacts → FactStatus × FactStatus) :=
  ⟨{ source := exceptionWorks.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨projects.reading.source, .relatedProvision, "修建公共工程目的。"⟩,
       ⟨tunnelWorks.reading.source, .relatedProvision, "第一款禁止范围。"⟩,
       ⟨.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 36 "1"
        "申请进行本法第三十三条第二款、第三十五条规定的施工作业，应当符合下列条件：", .relatedProvision, "申请时不能预设批准已经取得。"⟩]
     conclusion := "第一项输出是否属于须申请的公共工程作业，第二项输出实施时是否仍受禁止。批准和必要防护缺一不可。"
     scopeNote := "前者不预设批准，后者只处理专用隧道禁令。"
     externalFacts := ["公共工程包括铁路、公路、水利工程等，须核管道所在地县级主管部门批准。"] },
   fun distance w f =>
     let zone := test (fun d => decide (d ≤ 100000)) distance
     let candidate := (listed exceptionWorks.expected w).and (f.publicProject.and f.necessary)
     (zone.and candidate, (zone.and (listed tunnelWorks.expected w)).and
       (candidate.and (f.countyApproval.and f.safeguards)).not)⟩

theorem mining_no_exception (d : Nat) (f : TunnelFacts) :
    tunnel.expected (some d) (some .mine) f =
      (.negated, .ofBool (decide (d ≤ 100000))) := by
  change ((FactStatus.ofBool _).and .negated, ((FactStatus.ofBool _).and .established).and
    .established) = _
  dsimp only
  cases decide (d ≤ 100000) <;> rfl

theorem blast_exception (d : Nat) (hd : d ≤ 100000) (f : TunnelFacts) :
    (tunnel.expected (some d) (some .blast) f).2 = .negated ↔
      (f.publicProject = .established ∧ f.necessary = .established) ∧
      f.countyApproval = .established ∧ f.safeguards = .established := by
  have h : test (fun n => decide (n ≤ 100000)) (some d) = .established := by
    simp [test, hd, FactStatus.ofBool]
  have hn (x : FactStatus) : x.not = .negated ↔ x = .established := by cases x <;> decide
  change ((test _ _).and .established).and
    ((FactStatus.established.and (f.publicProject.and f.necessary)).and
      (f.countyApproval.and f.safeguards)).not = _ ↔ _
  rw [h]
  simp only [FactStatus.established_and, hn, FactStatus.and_eq_established_iff]

@[legal_model] def application : LegalModel (Endpoints → Option Nat → Option Nat → Option Work → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 35 "1"
        "进行下列施工作业，施工单位应当向管道所在地县级人民政府主管管道保护工作的部门提出申请："
     methods := [.literal, .systematic]
     supporting := [⟨crossing.reading.source, .relatedProvision, "无距离限制。"⟩,
       ⟨nearWorks.reading.source, .relatedProvision, "分别量至线路和设施。"⟩,
       ⟨wideWorks.reading.source, .relatedProvision, "爆破等另用较宽地域。"⟩]
     conclusion := "穿跨越直接触发。第二、三项分别以线路带和指定设施周边为两个地域，命中其一即可。"
     scopeNote := "施工单位向管道所在地县级主管部门申请。仅判申请义务，五米下限由读法指定。"
     externalFacts := ["设施距离只量至第58条第一项所列设施。"] },
   fun r line facility w =>
     let near := (test (fun d =>
       (decide (500 < d) || (r.includeLower && decide (d = 500))) && decide (d ≤ 5000)) line).or
         (test (fun d => decide (d ≤ 10000)) facility)
     let wide := (test (fun d => decide (d ≤ 20000)) line).or
         (test (fun d => decide (d ≤ 50000)) facility)
     (listed crossing.expected w).or (((listed nearWorks.expected w).and near).or
       ((listed wideWorks.expected w).and wide))⟩

/-- 两端均计入且设施在范围外时，重叠当且仅当恰为五米。 -/
theorem canal_overlap (d : Nat) :
    (lineBan.expected ⟨true, true⟩ (some d) (some .canal) = .established ∧
     application.expected ⟨true, true⟩ (some d) (some 10001) (some .canal) = .established) ↔
      d = 500 := by
  change ((FactStatus.ofBool (decide (d < 500) || (true && decide (d = 500)))).and .established =
    .established ∧ FactStatus.negated.or ((FactStatus.established.and
    ((FactStatus.ofBool ((decide (500 < d) || (true && decide (d = 500))) &&
      decide (d ≤ 5000))).or .negated)).or .negated) = .established) ↔ _
  have ho (x : FactStatus) : x.or .negated = x := by cases x <;> rfl
  have hl (x : FactStatus) : FactStatus.negated.or x = x := by cases x <;> rfl
  have hb (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp [FactStatus.and_established, FactStatus.established_and, ho, hl, hb]
  omega

theorem five_metre_readings (r : Endpoints) :
    (lineBan.expected r (some 499) (some .canal),
     application.expected r (some 499) (some 10001) (some .canal)) = (.established, .negated) ∧
    (lineBan.expected r (some 500) (some .canal),
     application.expected r (some 500) (some 10001) (some .canal)) =
        (.ofBool r.includeUpper, .ofBool r.includeLower) ∧
    (lineBan.expected r (some 501) (some .canal),
     application.expected r (some 501) (some 10001) (some .canal)) = (.negated, .established) := by
  rcases r with ⟨u,l⟩
  cases u <;> cases l <;> decide

/-- 固定另一测量点在范围外，核对每个上界的前一厘米、端点和后一厘米。 -/
theorem zone_edges (r : Endpoints) :
    (∀ d ∈ [4999, 5000, 5001], application.expected r (some d) (some 10001) (some .road) =
      .ofBool (decide (d ≠ 5001))) ∧
    (∀ d ∈ [9999, 10000, 10001], application.expected r (some 5001) (some d) (some .road) =
      .ofBool (decide (d ≠ 10001))) ∧
    (∀ d ∈ [19999, 20000, 20001], application.expected r (some d) (some 50001) (some .blast) =
      .ofBool (decide (d ≠ 20001))) ∧
    (∀ d ∈ [49999, 50000, 50001],
      application.expected r (some 20001) (some d) (some .blast) = .ofBool (decide (d ≠ 50001)) ∧
      riverBan.expected (some d) (some .underwater) .negated .undetermined .undetermined =
        .ofBool (decide (d ≠ 50001))) ∧
    (∀ d ∈ [99999, 100000, 100001],
      (tunnel.expected (some d) (some .mine) ⟨.negated,.negated,.negated,.negated⟩).2 =
        .ofBool (decide (d ≠ 100001))) := by
  rcases r with ⟨u,l⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  cases u <;> cases l <;> decide

/-- 线路在第三项界内时，即使隧道禁令仍在，也触发申请。 -/
theorem blast_concurrence (r : Endpoints) (d t : Nat) (hd : d ≤ 20000) (ht : t ≤ 100000)
    (facility : Option Nat) (f : TunnelFacts) (h : f.countyApproval = .negated) :
    application.expected r (some d) facility (some .blast) = .established ∧
    (tunnel.expected (some t) (some .blast) f).2 = .established := by
  have h₁ : test (fun n => decide (n ≤ 20000)) (some d) = .established := by
    simp [test, hd, FactStatus.ofBool]
  have h₂ : test (fun n => decide (n ≤ 100000)) (some t) = .established := by
    simp [test, ht, FactStatus.ofBool]
  constructor
  · change FactStatus.negated.or (FactStatus.negated.or
      (FactStatus.established.and ((test _ _).or _))) = _
    rw [h₁]
    rfl
  · have hn (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
    change ((test _ _).and .established).and
      ((_ : FactStatus).and (f.countyApproval.and f.safeguards)).not = _
    rw [h₂, h, FactStatus.and, hn]
    rfl

theorem missing_distances (r : Endpoints) (w : Option Work) (a b : Option Nat) :
    application.expected r a b (some .cross) = .established ∧
    application.expected r none none (some .blast) = .undetermined ∧
    application.expected r a b none = .undetermined ∧
    lineBan.expected r none w ≠ .established ∧
    riverBan.expected none w .undetermined .undetermined .undetermined ≠ .established ∧
    (tunnel.expected none w ⟨.undetermined,.undetermined,.undetermined,.undetermined⟩).2 ≠
      .established := by
  have h (x : FactStatus) : FactStatus.undetermined.and x ≠ .established := by cases x <;> decide
  have k (x y : FactStatus) : FactStatus.undetermined.or
      ((FactStatus.undetermined.and x).or (FactStatus.undetermined.and y)) = .undetermined := by
    cases x <;> cases y <;> decide
  exact ⟨rfl, rfl, k _ _, h _, fun e => h _ ((FactStatus.and_eq_established_iff _ _).mp e).1,
    fun e => h _ ((FactStatus.and_eq_established_iff _ _).mp e).1⟩

/-- 未知不能单独触发禁止；距离已经命中而例外证据缺失时也不能推出解禁。 -/
theorem missing_evidence (r : Endpoints) (f : TunnelFacts) (x : FactStatus) :
    lineBan.expected r (some 0) none = .undetermined ∧
    (spacing.expected none .established x x).1 = .undetermined ∧
    riverBan.expected (some 50000) (some .mud) .established .established .undetermined =
      .undetermined ∧
    riverBan.expected none (some .anchor) x .negated x = .undetermined ∧
    (tunnel.expected none (some .mine) f).2 = .undetermined ∧
    (tunnel.expected (some 0) none f).2 = .undetermined ∧
    application.expected r none (some 50001) (some .blast) = .undetermined ∧
    application.expected r (some 20001) none (some .blast) = .undetermined := by
  rcases r with ⟨u,l⟩
  have k (a b : FactStatus) :
      FactStatus.undetermined.and ((FactStatus.undetermined.and a).and b).not = .undetermined := by
    cases a <;> cases b <;> rfl
  refine ⟨rfl, rfl, rfl, ?_, rfl, ?_, rfl, rfl⟩
  · cases x <;> rfl
  · exact k (f.publicProject.and f.necessary) (f.countyApproval.and f.safeguards)

@[legal_model] def procedure : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 35 "2"
        "县级人民政府主管管道保护工作的部门接到申请后，应当组织施工单位与管道企业协商确定施工作业方案，并签订安全防护协议；协商不成的，主管管道保护工作的部门应当组织进行安全评审，作出是否批准作业的决定。"
     methods := [.literal]
     conclusion := "依次输出组织协商、协商成功后签约、协商不成后组织安全评审并作出是否批准决定的义务。"
     scopeNote := "按同一申请阶段判断。未收到申请却报告协商结果时保留未定。"
     externalFacts := ["已收到申请及所组织协商是否成功。尚无结果用未定，否定表示已协商不成。"] },
   fun received agreed =>
     match received, agreed with
     | .negated, .established | .negated, .negated => (.undetermined, .undetermined, .undetermined)
     | _, _ => (received, received.and agreed, received.and agreed.not)⟩

theorem failed_negotiation (received agreed : FactStatus) :
    (procedure.expected received agreed).2.2 = .established ↔
      received = .established ∧ agreed = .negated := by
  cases received <;> cases agreed <;> decide

/-- 申请的四项必要条件。方案须同时保障管道安全和公共安全。 -/
@[legal_model, legal_non_action] inductive Requirement where
  | plan | contingency | knowledge | resources
  deriving DecidableEq

@[legal_model] def plans : LegalModel (List Requirement) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 36 "1.1"
        "具有符合管道安全和公共安全要求的施工作业方案；"
     methods := [.literal]
     conclusion := "两种安全要求同时符合。"
     scopeNote := "据方案内容核实。" },
   [.plan]⟩

@[legal_model] def plansMapping : LegalModel.EnumerationMapping plans where
  entries := [("符合管道安全和公共安全要求的施工作业方案", [.plan])]

@[legal_model] def emergency : LegalModel (List Requirement) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 36 "1.2"
        "已制定事故应急预案；"
     methods := [.literal]
     conclusion := "预案须已制定。"
     scopeNote := "不以计划制定替代。" },
   [.contingency]⟩

@[legal_model] def emergencyMapping : LegalModel.EnumerationMapping emergency where
  entries := [("已制定事故应急预案", [.contingency])]

@[legal_model] def staff : LegalModel (List Requirement) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 36 "1.3"
        "施工作业人员具备管道保护知识；"
     methods := [.literal]
     conclusion := "核实施工人员知识。"
     scopeNote := "不增设证书。" },
   [.knowledge]⟩

@[legal_model] def staffMapping : LegalModel.EnumerationMapping staff where
  entries := [("施工作业人员具备管道保护知识", [.knowledge])]

@[legal_model] def equipment : LegalModel (List Requirement) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 36 "1.4"
        "具有保障安全施工作业的设备、设施。"
     methods := [.literal]
     conclusion := "核实安全施工所需设备设施。"
     scopeNote := "不自行设定最低数量。" },
   [.resources]⟩

@[legal_model] def equipmentMapping : LegalModel.EnumerationMapping equipment where
  entries := [("具有保障安全施工作业的设备、设施", [.resources])]

@[legal_model] def conditions : LegalModel ((Requirement → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 36 "1"
        "申请进行本法第三十三条第二款、第三十五条规定的施工作业，应当符合下列条件："
     methods := [.literal, .systematic]
     supporting := [⟨plans.reading.source, .relatedProvision, "方案。"⟩,
       ⟨emergency.reading.source, .relatedProvision, "预案。"⟩,
       ⟨staff.reading.source, .relatedProvision, "人员。"⟩,
       ⟨equipment.reading.source, .relatedProvision, "设备设施。"⟩]
     conclusion := "四项均具备方符合申请条件。"
     scopeNote := "限两条所指申请。满足条件不推出已批准。"
     externalFacts := ["分别核实四项，未知不作否定。"] },
   fun evidence => FactStatus.all
     ((plans.expected ++ emergency.expected ++ staff.expected ++ equipment.expected).map evidence)⟩

theorem all_required (f : Requirement → FactStatus) :
    conditions.expected f = .established ↔ ∀ r, f r = .established := by
  change FactStatus.all [f .plan, f .contingency, f .knowledge, f .resources] = _ ↔ _
  rw [FactStatus.all_eq_established_iff]
  constructor
  · intro h r
    apply h
    cases r <;> simp
  · intro h x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> apply h

@[legal_model] def notice : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 37 "1"
        "进行本法第三十三条第二款、第三十五条规定的施工作业，应当在开工七日前书面通知管道企业。管道企业应当指派专门人员到现场进行管道保护安全指导。"
     methods := [.literal]
     conclusion := "开工七日前按至少提前七日理解，书面通知管道企业与提前量须同时满足。"
     scopeNote := "核验单项履行。开工时或之后通知按零提前量，未知日数保留未定。"
     externalFacts := ["是否书面通知管道企业及经核定的提前日数，不输入日历日期。"] },
   fun written lead => written.and (test (fun d => decide (7 ≤ d)) lead)⟩

@[legal_model] def constructionDuties : LegalModel (FactStatus → FactStatus → (Requirement → FactStatus) → FactStatus → Option Nat → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := notice.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨tunnel.reading.source, .relatedProvision, "取第一输出，不以取得批准作为申请前提。"⟩,
       ⟨application.reading.source, .relatedProvision, "施工单位申请范围。"⟩,
       ⟨conditions.reading.source, .relatedProvision, "申请阶段。"⟩]
     conclusion := "对任一路径所涉作业，分别检查申请条件欠缺、开工通知不合要求、管道企业未指派专人现场指导。"
     scopeNote := "各输出均指相应阶段已到来时的缺项，不对未发生的阶段定责。"
     externalFacts := ["前两项分别取第33条第二款作业范围和第35条申请范围，另核实际通知与指派。"] },
   fun special general evidence written lead assigned =>
     let covered := special.or general
     (covered.and (conditions.expected evidence).not,
      covered.and (notice.expected written lead).not, covered.and assigned.not)⟩

theorem notice_limit (w : FactStatus) (d : Nat) :
    (notice.expected w (some d) = .established ↔ w = .established ∧ 7 ≤ d) ∧
    (notice.expected w none = .undetermined ↔ w ≠ .negated) := by
  by_cases h : 7 ≤ d <;> cases w <;> simp [notice, test, h, FactStatus.ofBool, FactStatus.and]

theorem notice_edges (other : FactStatus) (f : Requirement → FactStatus) (a : FactStatus) :
    (constructionDuties.expected .established other f .established (some 6) a).2.1 = .established ∧
    (constructionDuties.expected other .established f .established (some 7) a).2.1 = .negated ∧
    (constructionDuties.expected other .established f .established (some 8) a).2.1 = .negated ∧
    (constructionDuties.expected .established other f .established none a).2 =
      (.undetermined, a.not) := by
  cases other <;> cases a <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第35条第三项两处都超界，仍可由第33条第二款独立触发第37条。 -/
theorem tunnel_only_notice (r : Endpoints) (d b t : Nat)
    (hd : 20000 < d) (hb : 50000 < b) (ht : t ≤ 100000)
    (approval safeguards : FactStatus) (evidence : Requirement → FactStatus) :
    let special := (tunnel.expected (some t) (some .blast)
      ⟨.established, .established, approval, safeguards⟩).1
    let general := application.expected r (some d) (some b) (some .blast)
    special = .established ∧ general = .negated ∧
      (constructionDuties.expected special general evidence .established (some 6)
        .undetermined).2 = (.established, .undetermined) := by
  have h₁ : test (fun n => decide (n ≤ 20000)) (some d) = .negated := by
    simp [test, Nat.not_le.mpr hd, FactStatus.ofBool]
  have h₂ : test (fun n => decide (n ≤ 50000)) (some b) = .negated := by
    simp [test, Nat.not_le.mpr hb, FactStatus.ofBool]
  have h₃ : test (fun n => decide (n ≤ 100000)) (some t) = .established := by
    simp [test, ht, FactStatus.ofBool]
  dsimp only
  have hs : (tunnel.expected (some t) (some .blast)
      ⟨.established, .established, approval, safeguards⟩).1 = .established := by
    change (test _ _).and .established = _
    rw [h₃]
    rfl
  have hg : application.expected r (some d) (some b) (some .blast) = .negated := by
    change FactStatus.negated.or (FactStatus.negated.or
      (FactStatus.established.and ((test _ _).or (test _ _)))) = _
    rw [h₁, h₂]
    rfl
  rw [hs, hg]
  exact ⟨rfl, rfl, rfl⟩

/-- 两工程按管道工程在前、其他工程在后比较。lt 表示管道先，gt 表示其他工程先。
开工先后包括对方开工时一方已建成。eq 限确证同时，不能以日期记录精度不足替代。 -/
@[legal_model] structure Encounter where
  otherLawGoverns : FactStatus
  starts : Option Ordering
  approvals : Option Ordering

@[legal_model] def priority : LegalModel (Encounter → Option Ordering) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 44 "1"
        "管道建设工程与其他建设工程的相遇关系，依照法律的规定处理；法律没有规定的，由建设工程双方按照下列原则协商处理，并为对方提供必要的便利："
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 44 "1.1"
        "后开工的建设工程服从先开工或者已建成的建设工程；", .relatedProvision, "先开工或已建成优先。"⟩,
       ⟨.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 44 "1.2"
        "同时开工的建设工程，后批准的建设工程服从先批准的建设工程。", .relatedProvision, "同时开工才转用批准顺序。"⟩]
     conclusion := "没有法律规定时先比开工，同时才比批准。输出先后供协商，后者服从先者。"
     scopeNote := "双重同时保留相等，未核或另有法律规定时不输出本款排序。"
     externalFacts := ["适用法律与两个时点的可靠先后关系。"] },
   fun f =>
     match f.otherLawGoverns, f.starts with
     | .negated, some .eq => f.approvals
     | .negated, o => o
     | _, _ => none⟩


@[legal_model] def cooperation : LegalModel (Encounter → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := priority.reading.source
     methods := [.literal]
     conclusion := "没有法律规定时双方须协商并相互提供便利，即使顺序未定也可判断本项缺失。"
     scopeNote := "输出本款协商或提供必要便利的缺项。" },
   fun f negotiated pipeline other =>
     f.otherLawGoverns.not.and (negotiated.and (pipeline.and other)).not⟩

/-- 先方为相遇工程需要作出的调整。 -/
@[legal_model, legal_action] inductive Adjustment where
  | rebuild | relocate | protect
  deriving DecidableEq

@[legal_model] def changes : LegalModel (List Adjustment) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 44 "2"
        "依照前款规定，后开工或者后批准的建设工程，应当符合先开工、已建成或者先批准的建设工程的安全防护要求；需要先开工、已建成或者先批准的建设工程改建、搬迁或者增加防护设施的，后开工或者后批准的建设工程一方应当承担由此增加的费用。"
     methods := [.literal]
     conclusion := "任一种必要调整均可触发相应增费负担。"
     scopeNote := "限定先方因相遇而需要的调整。" },
   [.rebuild, .relocate, .protect]⟩

@[legal_model] def changesMapping : LegalModel.EnumerationMapping changes where
  entries := [("改建", [.rebuild]),
              ("搬迁", [.relocate]),
              ("增加防护设施", [.protect])]


@[legal_model] def adjustmentVocabulary : LegalModel (Adjustment → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := changes.reading.source
     methods := [.literal]
     conclusion := "改建搬迁改变既有工程，增加防护设施涉及采取防护措施。"
     scopeNote := "词汇投影不判断调整是否必要。" },
   fun
    | .rebuild | .relocate => [.change]
    | .protect => [.takeMeasure, .protect]⟩

@[legal_model] def laterDuties : LegalModel (Encounter → (Adjustment → FactStatus) → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := changes.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨priority.reading.source, .relatedProvision, "服从顺序决定本款后方。"⟩]
     conclusion := "按前款确定后方。依次输出管道方、其他方服从并满足安全防护要求的义务，再按同序输出承担增费的义务。"
     scopeNote := "无先后结论时不分派费用。仅处理因所列必要调整增加的费用。"
     externalFacts := ["先方三种调整的必要性。"] },
   fun f need =>
     let cost := (changes.expected.map need).foldr FactStatus.or .negated
     match priority.expected f with
     | some .lt => (.negated, .established, .negated, cost)
     | some .gt => (.established, .negated, cost, .negated)
     | _ => (.undetermined, .undetermined, .undetermined, .undetermined)⟩

@[legal_model] def jointSteps : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 44 "3"
        "管道建设工程与其他建设工程相遇的，建设工程双方应当协商确定施工作业方案并签订安全防护协议，指派专门人员现场监督、指导对方施工。"
     methods := [.literal]
     conclusion := "相遇双方须协商确定方案、签订安全防护协议并各自指派专人现场监督指导对方施工。"
     scopeNote := "输入前两项为共同手续，后两项为双方各自指派。独立于先后排序。" },
   fun plan signed pipeline other => (plan.and signed).and (pipeline.and other)⟩

theorem starts_control (approval : Option Ordering) (need : Adjustment → FactStatus)
    (h : need .relocate = .established) :
    laterDuties.expected ⟨.negated, some .lt, approval⟩ need =
      (.negated, .established, .negated, .established) ∧
    laterDuties.expected ⟨.negated, some .gt, approval⟩ need =
      (.established, .negated, .established, .negated) := by
  have hc : (changes.expected.map need).foldr FactStatus.or .negated = .established := by
    change (need .rebuild).or ((need .relocate).or _) = _
    rw [h]
    cases need .rebuild <;> rfl
  simp [laterDuties, hc, priority]

theorem concurrent_starts (a : Option Ordering) :
    priority.expected ⟨.negated, some .eq, a⟩ = a ∧
    priority.expected ⟨.negated, none, a⟩ = none ∧
    priority.expected ⟨.undetermined, some .lt, a⟩ = none ∧
    priority.expected ⟨.established, some .gt, a⟩ = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 给出双重同时的反例，并证明在两项先后均已查清时只有它不能区分先后。 -/
theorem double_tie (s a : Ordering) (need : Adjustment → FactStatus) (p : FactStatus) :
    (priority.expected ⟨.negated, some s, some a⟩ = some .eq ↔ s = .eq ∧ a = .eq) ∧
    laterDuties.expected ⟨.negated, some .eq, some .eq⟩ need =
      (.undetermined, .undetermined, .undetermined, .undetermined) ∧
    cooperation.expected ⟨.negated, some .eq, some .eq⟩ .established p .established = p.not ∧
    jointSteps.expected .established .established p .established = p := by
  refine ⟨?_, rfl, ?_⟩
  · cases s <;> cases a <;> decide
  · cases p <;> exact ⟨rfl, rfl⟩

/-- 区分管道企业与管道建设单位在两个方向的法定角色。 -/
@[legal_model, legal_non_action] inductive Party where
  | otherBuilder | operator | pipelineBuilder
  deriving DecidableEq

@[legal_model] def pipelinePasses : LegalModel (List Party) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 45 "1"
        "经依法批准的管道建设工程，需要通过正在建设的其他建设工程的，其他工程建设单位应当按照管道建设工程的需要，预留管道通道或者预建管道通过设施，管道企业应当承担由此增加的费用。"
     methods := [.literal]
     conclusion := "管道工程通过时，其他工程建设单位预留或预建，管道企业负担增费。"
     scopeNote := "按承担工程准备、承担费用的顺序列出。" },
   [.otherBuilder, .operator]⟩

@[legal_model] def pipelinePassesMapping : LegalModel.EnumerationMapping pipelinePasses where
  entries := [("其他工程建设单位", [.otherBuilder]),
              ("管道企业", [.operator])]

@[legal_model] def otherPasses : LegalModel (List Party) :=
  ⟨{ source := .inEdition ⟨"cn_05_043", "2010-06-25"⟩ 45 "2"
        "经依法批准的其他建设工程，需要通过正在建设的管道建设工程的，管道建设单位应当按照其他建设工程的需要，预留通道或者预建相关设施，其他工程建设单位应当承担由此增加的费用。"
     methods := [.literal]
     conclusion := "其他工程通过时，管道建设单位预留或预建，其他工程建设单位负担增费。"
     scopeNote := "按承担工程准备、承担费用的顺序列出。" },
   [.pipelineBuilder, .otherBuilder]⟩

@[legal_model] def otherPassesMapping : LegalModel.EnumerationMapping otherPasses where
  entries := [("管道建设单位", [.pipelineBuilder]),
              ("其他工程建设单位", [.otherBuilder])]

@[legal_model] def passage : LegalModel (Bool → FactStatus → FactStatus → FactStatus → FactStatus × Option (Party × Party)) :=
  ⟨{ source := pipelinePasses.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨otherPasses.reading.source, .relatedProvision, "反方向另定主体。"⟩]
     conclusion := "通过方依法获批、确需通过且对方正在建设时，依方向分别确定按需预留或预建者及负担由此增费者。"
     scopeNote := "首参真为管道通过，假为其他工程通过。第一输出是本条触发状态，第二输出依次为准备方和增费方。"
     externalFacts := ["每次核同一方向。未知方向分别试算，不合并两方的批准。"] },
   fun pipeline approved needs ongoing =>
     let trigger := approved.and (needs.and ongoing)
     let roles := if pipeline then pipelinePasses.expected else otherPasses.expected
     (trigger, match trigger, roles with
       | .established, [builder, payer] => some (builder, payer)
       | _, _ => none)⟩

theorem passage_roles (dir : Bool) (a n o : FactStatus) :
    (passage.expected dir a n o).2 =
      (if a = .established ∧ n = .established ∧ o = .established then
        some (if dir then (.otherBuilder, .operator) else (.pipelineBuilder, .otherBuilder))
       else none) ∧
    ((passage.expected dir a n o).1 = .undetermined ↔
      a ≠ .negated ∧ n ≠ .negated ∧ o ≠ .negated ∧
      (a = .undetermined ∨ n = .undetermined ∨ o = .undetermined)) := by
  cases dir <;> cases a <;> cases n <;> cases o <;> decide

-- 逐项对照原文位置，防止共用动作词表时把行为移到另一条、款、项。
example :
    [planting.provision, surface.provision, building.provision, riverWorks.provision,
     tunnelWorks.provision, exceptionWorks.provision, crossing.provision,
     nearWorks.provision, wideWorks.provision].map (fun p => (p.article, p.paragraph)) =
    [(30, "1.1"), (30, "1.2"), (30, "1.3"), (32, "1"), (33, "1"), (33, "2"),
     (35, "1.1"), (35, "1.2"), (35, "1.3")] := by rfl

-- 隧道内公共工程爆破，线路、设施均超出第35条第三项，仍要走第33条第二款。
example :
    let f : TunnelFacts := ⟨publicPurpose.expected (fun p => .ofBool (decide (p = .road))),
      .established, .negated, .established⟩
    let special := tunnel.expected (some 90000) (some .blast) f
    let general := application.expected ⟨true,true⟩ (some 90000) (some 50001) (some .blast)
    special = (.established, .established) ∧ general = .negated ∧
      constructionDuties.expected special.1 general (fun _ => .established) .negated none
        .undetermined = (.negated, .established, .undetermined) := by decide

example : procedure.expected .negated .established =
    (.undetermined, .undetermined, .undetermined) := by decide

example : procedure.expected .established .established =
    (.established, .established, .negated) := by decide

example : standardPrinciples.expected .established .established .negated = .negated := by decide

/-! ## 法条原文规范抽取对照投影（第 30–33、35–37、44–45 条） -/

@[legal_model, legal_non_action] inductive PipelineNormClause where
  | art30Intro | art30Item1 | art30Item2 | art30Item3
  | art31p1Distance | art31p2Principle
  | art32p1RiverBan
  | art33p1TunnelBan | art33p2PublicProject
  | art35p1Apply | art35p1Item2Full | art35p1Item3Full | art35p2Review
  | art36p1Conditions | art36p1Item1Full
  | art37p1Notice | art37p1Guidance
  | art44p1LawFirst | art44p1NegotiateIntro | art44p1Negotiate | art44p1Item1 | art44p1Item2 | art44p2LaterDuty | art44p3JointDuty
  | art45p1Reserve | art45p1Fee | art45p2Reserve | art45p2Fee
  deriving DecidableEq, Repr

@[legal_model] def art30IntroScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 30 "1" "在管道线路中心线两侧各五米地域范围内，禁止下列危害管道安全的行为：")
    "明确第30条五米保护带内禁止危害管道安全行为的统领范围。"
    "上游规范抽取记录仅分项录出（一）至（三），本项补齐统领句映射。" [.art30Intro]
@[legal_model] def art30IntroMapping :=
  art30IntroScope.mapSingleExplicit "在管道线路中心线两侧各五米地域范围内，禁止下列危害管道安全的行为：" [.art30Intro]

@[legal_model] def art30Item1Scope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 30 "1.1" "（一）种植乔木、灌木、藤类、芦苇、竹子或者其他根系深达管道埋设部位可能损坏管道防腐层的深根植物；")
    "禁止在管道中心线两侧各五米内种植深根植物。" "限第30条第（一）项。" [.art30Item1]
@[legal_model] def art30Item1Mapping :=
  art30Item1Scope.mapSingleExplicit "（一）种植乔木、灌木、藤类、芦苇、竹子或者其他根系深达管道埋设部位可能损坏管道防腐层的深根植物；" [.art30Item1]
@[norm_projection] def art30Item1Projection :=
  art30Item1Mapping.statement .prohibition "任何单位、个人"
    (decode := art30Item1Mapping.decodeExact
      "在管道线路中心线两侧各五米地域范围内种植乔木、灌木、藤类、芦苇、竹子或者其他根系深达管道埋设部位可能损坏管道防腐层的深根植物"
      "（一）种植乔木、灌木、藤类、芦苇、竹子或者其他根系深达管道埋设部位可能损坏管道防腐层的深根植物；")
    (territorialScope := some "管道线路中心线两侧各五米地域范围内")

@[legal_model] def art30Item2Scope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 30 "1.2" "（二）取土、采石、用火、堆放重物、排放腐蚀性物质、使用机械工具进行挖掘施工；")
    "禁止在管道中心线两侧各五米内取土、采石、用火等行为。" "限第30条第（二）项。" [.art30Item2]
@[legal_model] def art30Item2Mapping :=
  art30Item2Scope.mapSingleExplicit "（二）取土、采石、用火、堆放重物、排放腐蚀性物质、使用机械工具进行挖掘施工；" [.art30Item2]
@[norm_projection] def art30Item2Projection :=
  art30Item2Mapping.statement .prohibition "任何单位、个人"
    (decode := art30Item2Mapping.decodeExact
      "在管道线路中心线两侧各五米地域范围内取土、采石、用火、堆放重物、排放腐蚀性物质、使用机械工具进行挖掘施工"
      "（二）取土、采石、用火、堆放重物、排放腐蚀性物质、使用机械工具进行挖掘施工；")
    (territorialScope := some "管道线路中心线两侧各五米地域范围内")

@[legal_model] def art30Item3Scope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 30 "1.3" "（三）挖塘、修渠、修晒场、修建水产养殖场、建温室、建家畜棚圈、建房以及修建其他建筑物、构筑物。")
    "禁止在管道中心线两侧各五米内挖塘、修渠、建房等行为。" "限第30条第（三）项。" [.art30Item3]
@[legal_model] def art30Item3Mapping :=
  art30Item3Scope.mapSingleExplicit "（三）挖塘、修渠、修晒场、修建水产养殖场、建温室、建家畜棚圈、建房以及修建其他建筑物、构筑物。" [.art30Item3]
@[norm_projection] def art30Item3Projection :=
  art30Item3Mapping.statement .prohibition "任何单位、个人"
    (decode := art30Item3Mapping.decodeExact
      "在管道线路中心线两侧各五米地域范围内挖塘、修渠、修晒场、修建水产养殖场、建温室、建家畜棚圈、建房以及修建其他建筑物、构筑物"
      "（三）挖塘、修渠、修晒场、修建水产养殖场、建温室、建家畜棚圈、建房以及修建其他建筑物、构筑物。")
    (territorialScope := some "管道线路中心线两侧各五米地域范围内")

@[legal_model] def art31p1DistanceScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 31 "1" "在管道线路中心线两侧和本法第五十八条第一项所列管道附属设施周边修建下列建筑物、构筑物的，建筑物、构筑物与管道线路和管道附属设施的距离应当符合国家技术规范的强制性要求：")
    "在管道沿线及附属设施周边修建法定建筑物构筑物须满足强制距离要求。"
    "上游规范抽取记录在冒号处截断，第（一）（二）项已由 crowdedMapping 与 hazardousMapping 完整映射。"
    [.art31p1Distance]
@[legal_model] def art31p1DistanceMapping :=
  art31p1DistanceScope.mapSingleExplicit "在管道线路中心线两侧和本法第五十八条第一项所列管道附属设施周边修建下列建筑物、构筑物的，建筑物、构筑物与管道线路和管道附属设施的距离应当符合国家技术规范的强制性要求："
  [.art31p1Distance]
@[norm_projection] def art31p1DistanceProjection :=
  art31p1DistanceMapping.statement .duty "建设单位"
    (decode := art31p1DistanceMapping.decodeExact "建筑物、构筑物与管道线路和管道附属设施的距离应当符合国家技术规范的强制性要求" "在管道线路中心线两侧和本法第五十八条第一项所列管道附属设施周边修建下列建筑物、构筑物的，建筑物、构筑物与管道线路和管道附属设施的距离应当符合国家技术规范的强制性要求：")
    (prerequisites := ["在管道线路中心线两侧和本法第五十八条第一项所列管道附属设施周边修建建筑物、构筑物"])

@[legal_model] def art31p2PrincipleScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 31 "2" "前款规定的国家技术规范的强制性要求，应当按照保障管道及建筑物、构筑物安全和节约用地的原则确定。")
    "强制性距离技术规范按保障安全和节约用地原则确定。" "限第31条第2款。" [.art31p2Principle]
@[legal_model] def art31p2PrincipleMapping :=
  art31p2PrincipleScope.mapSingleExplicit "前款规定的国家技术规范的强制性要求，应当按照保障管道及建筑物、构筑物安全和节约用地的原则确定。" [.art31p2Principle]
@[norm_projection] def art31p2PrincipleProjection :=
  art31p2PrincipleMapping.statement .other "国家有关部门"
    (decode := art31p2PrincipleMapping.decodeExact
      "按照保障管道及建筑物、构筑物安全和节约用地的原则确定国家技术规范的强制性要求"
      "前款规定的国家技术规范的强制性要求，应当按照保障管道及建筑物、构筑物安全和节约用地的原则确定。")

@[legal_model] def art32p1RiverBanScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 32 "1" "在穿越河流的管道线路中心线两侧各五百米地域范围内，禁止抛锚、拖锚、挖砂、挖泥、采石、水下爆破。但是，在保障管道安全的条件下，为防洪和航道通畅而进行的养护疏浚作业除外。")
    "穿越河流管道中心线两侧各五百米内原则禁止抛锚挖砂等行为，但防洪通航养护疏浚除外。"
    "限第32条第1款。" [.art32p1RiverBan]
@[legal_model] def art32p1RiverBanMapping :=
  art32p1RiverBanScope.mapSingleExplicit "在穿越河流的管道线路中心线两侧各五百米地域范围内，禁止抛锚、拖锚、挖砂、挖泥、采石、水下爆破。但是，在保障管道安全的条件下，为防洪和航道通畅而进行的养护疏浚作业除外。"
  [.art32p1RiverBan]
@[norm_projection] def art32p1RiverBanProjection :=
  art32p1RiverBanMapping.statement .prohibition "任何单位、个人"
    (decode := art32p1RiverBanMapping.decodeExact
      "在穿越河流的管道线路中心线两侧各五百米地域范围内抛锚、拖锚、挖砂、挖泥、采石、水下爆破"
      "在穿越河流的管道线路中心线两侧各五百米地域范围内，禁止抛锚、拖锚、挖砂、挖泥、采石、水下爆破。但是，在保障管道安全的条件下，为防洪和航道通畅而进行的养护疏浚作业除外。")
    (exceptions := ["在保障管道安全的条件下，为防洪和航道通畅而进行的养护疏浚作业"])
    (territorialScope := some "穿越河流的管道线路中心线两侧各五百米地域范围内")

@[legal_model] def art33p1TunnelBanScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 33 "1" "在管道专用隧道中心线两侧各一千米地域范围内，除本条第二款规定的情形外，禁止采石、采矿、爆破。")
    "管道专用隧道中心线两侧各一千米内原则禁止采石、采矿、爆破。"
    "限第33条第1款。" [.art33p1TunnelBan]
@[legal_model] def art33p1TunnelBanMapping :=
  art33p1TunnelBanScope.mapSingleExplicit "在管道专用隧道中心线两侧各一千米地域范围内，除本条第二款规定的情形外，禁止采石、采矿、爆破。" [.art33p1TunnelBan]
@[norm_projection] def art33p1TunnelBanProjection :=
  art33p1TunnelBanMapping.statement .prohibition "任何单位、个人"
    (decode := art33p1TunnelBanMapping.decodeExact
      "在管道专用隧道中心线两侧各一千米地域范围内采石、采矿、爆破"
      "在管道专用隧道中心线两侧各一千米地域范围内，除本条第二款规定的情形外，禁止采石、采矿、爆破。")
    (exceptions := ["本条第二款规定的情形"])
    (territorialScope := some "管道专用隧道中心线两侧各一千米地域范围内")

@[legal_model] def art33p2PublicProjectScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 33 "2" "在前款规定的地域范围内，因修建铁路、公路、水利工程等公共工程，确需实施采石、爆破作业的，应当经管道所在地县级人民政府主管管道保护工作的部门批准，并采取必要的安全防护措施，方可实施。")
    "专用隧道保护带内因公共工程确需采石爆破的须经县级主管部门批准并采取安全防护。"
    "限第33条第2款。" [.art33p2PublicProject]
@[legal_model] def art33p2PublicProjectMapping :=
  art33p2PublicProjectScope.mapSingleExplicit "在前款规定的地域范围内，因修建铁路、公路、水利工程等公共工程，确需实施采石、爆破作业的，应当经管道所在地县级人民政府主管管道保护工作的部门批准，并采取必要的安全防护措施，方可实施。"
  [.art33p2PublicProject]
@[norm_projection] def art33p2PublicProjectProjection :=
  art33p2PublicProjectMapping.statement .procedure "施工单位"
    (decode := art33p2PublicProjectMapping.decodeExact
      "经管道所在地县级人民政府主管管道保护工作的部门批准，并采取必要的安全防护措施，方可实施采石、爆破作业"
      "在前款规定的地域范围内，因修建铁路、公路、水利工程等公共工程，确需实施采石、爆破作业的，应当经管道所在地县级人民政府主管管道保护工作的部门批准，并采取必要的安全防护措施，方可实施。")
    (prerequisites := ["因修建铁路、公路、水利工程等公共工程，确需实施采石、爆破作业"])
    (territorialScope := some "前款规定的地域范围内")

@[legal_model] def art35p1ApplyScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 35 "1" "进行下列施工作业，施工单位应当向管道所在地县级人民政府主管管道保护工作的部门提出申请：")
    "进行列举施工作业的施工单位须向县级主管部门提出申请。"
    "上游规范抽取记录在冒号处截断，第（一）至（三）项已由 crossingMapping、nearWorksMapping、wideWorksMapping 映射。"
    [.art35p1Apply]
@[legal_model] def art35p1ApplyMapping :=
  art35p1ApplyScope.mapSingleExplicit "进行下列施工作业，施工单位应当向管道所在地县级人民政府主管管道保护工作的部门提出申请：" [.art35p1Apply]
@[norm_projection] def art35p1ApplyProjection :=
  art35p1ApplyMapping.statement .procedure "施工单位"
    (decode := art35p1ApplyMapping.decodeExact "向管道所在地县级人民政府主管管道保护工作的部门提出申请" "进行下列施工作业，施工单位应当向管道所在地县级人民政府主管管道保护工作的部门提出申请：")
    (prerequisites := ["进行穿跨越管道的施工作业",
      "在管道线路中心线两侧各五米至五十米和本法第五十八条第一项所列管道附属设施周边一百米地域范围内，新建、改建、扩建铁路、公路、河渠，架设电力线路，埋设地下电缆、光缆，设置安全接地体、避雷接地体",
      "在管道线路中心线两侧各二百米和本法第五十八条第一项所列管道附属设施周边五百米地域范围内，进行爆破、地震法勘探或者工程挖掘、工程钻探、采矿"])

@[legal_model] def art35p1Item2FullScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 35 "1.2" "在管道线路中心线两侧各五米至五十米和本法第五十八条第一项所列管道附属设施周边一百米地域范围内，新建、改建、扩建铁路、公路、河渠，架设电力线路，埋设地下电缆、光缆，设置安全接地体、避雷接地体；")
    "补齐第35条第1款第（二）项地域范围前缀与全文映射。"
    "配合 nearWorksMapping 覆盖该项完整正文。" [.art35p1Item2Full]
@[legal_model] def art35p1Item2FullMapping :=
  art35p1Item2FullScope.mapSingleExplicit "在管道线路中心线两侧各五米至五十米和本法第五十八条第一项所列管道附属设施周边一百米地域范围内，新建、改建、扩建铁路、公路、河渠，架设电力线路，埋设地下电缆、光缆，设置安全接地体、避雷接地体；"
  [.art35p1Item2Full]

@[legal_model] def art35p1Item3FullScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 35 "1.3" "在管道线路中心线两侧各二百米和本法第五十八条第一项所列管道附属设施周边五百米地域范围内，进行爆破、地震法勘探或者工程挖掘、工程钻探、采矿。")
    "补齐第35条第1款第（三）项地域范围前缀与全文映射。"
    "配合 wideWorksMapping 覆盖该项完整正文。" [.art35p1Item3Full]
@[legal_model] def art35p1Item3FullMapping :=
  art35p1Item3FullScope.mapSingleExplicit "在管道线路中心线两侧各二百米和本法第五十八条第一项所列管道附属设施周边五百米地域范围内，进行爆破、地震法勘探或者工程挖掘、工程钻探、采矿。"
  [.art35p1Item3Full]

@[legal_model] def art35p2ReviewScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 35 "2" "县级人民政府主管管道保护工作的部门接到申请后，应当组织施工单位与管道企业协商确定施工作业方案，并签订安全防护协议；协商不成的，主管管道保护工作的部门应当组织进行安全评审，作出是否批准作业的决定。")
    "县级主管部门接申请后组织协商签约，协商不成组织安全评审并作批准决定。"
    "限第35条第2款。" [.art35p2Review]
@[legal_model] def art35p2ReviewMapping :=
  art35p2ReviewScope.mapSingleExplicit "县级人民政府主管管道保护工作的部门接到申请后，应当组织施工单位与管道企业协商确定施工作业方案，并签订安全防护协议；协商不成的，主管管道保护工作的部门应当组织进行安全评审，作出是否批准作业的决定。"
  [.art35p2Review]
@[norm_projection] def art35p2ReviewProjection :=
  art35p2ReviewMapping.statement .procedure "县级人民政府主管管道保护工作的部门"
    (decode := art35p2ReviewMapping.decodeExact
      "组织施工单位与管道企业协商确定施工作业方案，并签订安全防护协议；协商不成的，组织进行安全评审，作出是否批准作业的决定"
      "县级人民政府主管管道保护工作的部门接到申请后，应当组织施工单位与管道企业协商确定施工作业方案，并签订安全防护协议；协商不成的，主管管道保护工作的部门应当组织进行安全评审，作出是否批准作业的决定。")
    (prerequisites := ["接到申请"])

@[legal_model] def art36p1ConditionsScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 36 "1" "申请进行本法第三十三条第二款、第三十五条规定的施工作业，应当符合下列条件：")
    "申请特定施工作业须符合法定四项条件。"
    "上游规范抽取记录在冒号处截断，第（一）至（四）项已由 plansMapping、emergencyMapping、staffMapping、equipmentMapping 完整映射。"
    [.art36p1Conditions]
@[legal_model] def art36p1ConditionsMapping :=
  art36p1ConditionsScope.mapSingleExplicit "申请进行本法第三十三条第二款、第三十五条规定的施工作业，应当符合下列条件：" [.art36p1Conditions]
@[norm_projection] def art36p1ConditionsProjection :=
  art36p1ConditionsMapping.statement .duty "申请进行本法第三十三条第二款、第三十五条规定的施工作业的单位"
    (decode := art36p1ConditionsMapping.decodeExact
      "符合下列条件：具有符合管道安全和公共安全要求的施工作业方案；已制定事故应急预案；施工作业人员具备管道保护知识；具有保障安全施工作业的设备、设施"
      "申请进行本法第三十三条第二款、第三十五条规定的施工作业，应当符合下列条件：")
    (prerequisites := ["申请进行本法第三十三条第二款、第三十五条规定的施工作业"])

@[legal_model] def art36p1Item1FullScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 36 "1.1" "具有符合管道安全和公共安全要求的施工作业方案；")
    "补齐第36条第1款第（一）项全文映射。"
    "配合 plansMapping 覆盖该项完整正文。" [.art36p1Item1Full]
@[legal_model] def art36p1Item1FullMapping :=
  art36p1Item1FullScope.mapSingleExplicit "具有符合管道安全和公共安全要求的施工作业方案；" [.art36p1Item1Full]

@[legal_model] def art37p1NoticeScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 37 "1" "进行本法第三十三条第二款、第三十五条规定的施工作业，应当在开工七日前书面通知管道企业。")
    "特定施工作业须在开工七日前书面通知管道企业。" "限第37条第1款首句。" [.art37p1Notice]
@[legal_model] def art37p1NoticeMapping :=
  art37p1NoticeScope.mapSingleExplicit "进行本法第三十三条第二款、第三十五条规定的施工作业，应当在开工七日前书面通知管道企业。" [.art37p1Notice]
@[norm_projection] def art37p1NoticeProjection :=
  art37p1NoticeMapping.statement .duty "进行本法第三十三条第二款、第三十五条规定的施工作业的单位"
    (decode := art37p1NoticeMapping.decodeExact "在开工七日前书面通知管道企业" "进行本法第三十三条第二款、第三十五条规定的施工作业，应当在开工七日前书面通知管道企业。")
    (prerequisites := ["进行本法第三十三条第二款、第三十五条规定的施工作业"])
    (proceduralTiming := some "开工七日前") (quantityConstraint := some "七日")

@[legal_model] def art37p1GuidanceScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 37 "1" "管道企业应当指派专门人员到现场进行管道保护安全指导。")
    "管道企业须指派专门人员到现场安全指导。" "限第37条第1款末句。" [.art37p1Guidance]
@[legal_model] def art37p1GuidanceMapping :=
  art37p1GuidanceScope.mapSingleExplicit "管道企业应当指派专门人员到现场进行管道保护安全指导。" [.art37p1Guidance]
@[norm_projection] def art37p1GuidanceProjection :=
  art37p1GuidanceMapping.statement .duty "管道企业"
    (decode := art37p1GuidanceMapping.decodeExact "指派专门人员到现场进行管道保护安全指导" "管道企业应当指派专门人员到现场进行管道保护安全指导。")
    (prerequisites := ["进行本法第三十三条第二款、第三十五条规定的施工作业"])

@[legal_model] def art44p1LawFirstScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal priority.reading.source
    "管道工程与其他工程相遇关系先依法处理，法律无规定时按法定原则协商并提供便利。"
    "覆盖第44条第1款统领段两分句，确保与上游跳过首句的抽取记录衔接完整。"
    [.art44p1LawFirst, .art44p1NegotiateIntro]
@[legal_model] def art44p1LawFirstMapping :=
  art44p1LawFirstScope.mapAtoms
    [("管道建设工程与其他建设工程的相遇关系，依照法律的规定处理；", .art44p1LawFirst),
     ("法律没有规定的，由建设工程双方按照下列原则协商处理，并为对方提供必要的便利：", .art44p1NegotiateIntro)]

@[legal_model] def art44p1NegotiateScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 44 "1" "法律没有规定的，由建设工程双方按照下列原则协商处理，并为对方提供必要的便利：\n（一）后开工的建设工程服从先开工或者已建成的建设工程；\n（二）同时开工的建设工程，后批准的建设工程服从先批准的建设工程。")
    "法律没有规定时建设工程双方按开工与批准先后原则协商处理并提供便利。"
    "上游规范抽取记录跳过首句“依照法律的规定处理；”，本投影通过 joinPrintedLines 对照其余多行正文。"
    [.art44p1Negotiate, .art44p1Item1, .art44p1Item2]
@[legal_model] def art44p1NegotiateMapping :=
  art44p1NegotiateScope.mapAtoms
    [("法律没有规定的，由建设工程双方按照下列原则协商处理，并为对方提供必要的便利：", .art44p1Negotiate),
     ("（一）后开工的建设工程服从先开工或者已建成的建设工程；", .art44p1Item1),
     ("（二）同时开工的建设工程，后批准的建设工程服从先批准的建设工程。", .art44p1Item2)]

theorem art44p1NegotiateMapping_decode_pinned :
    art44p1NegotiateMapping.decode "法律没有规定的，由建设工程双方按照下列原则协商处理，并为对方提供必要的便利：" = some [.art44p1Negotiate] ∧
    art44p1NegotiateMapping.decode "（一）后开工的建设工程服从先开工或者已建成的建设工程；" = some [.art44p1Item1] ∧
    art44p1NegotiateMapping.decode "（二）同时开工的建设工程，后批准的建设工程服从先批准的建设工程。" = some [.art44p1Item2] := by
  simp [art44p1NegotiateMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms,
    LegalModel.EnumerationMapping.decode]

@[norm_projection] def art44p1NegotiateProjection :=
  art44p1NegotiateMapping.statement .procedure "建设工程双方"
    (decode := fun text => do
      guard (text == "按照下列原则协商处理，并为对方提供必要的便利：（一）后开工的建设工程服从先开工或者已建成的建设工程；（二）同时开工的建设工程，后批准的建设工程服从先批准的建设工程")
      let a ← art44p1NegotiateMapping.decode "法律没有规定的，由建设工程双方按照下列原则协商处理，并为对方提供必要的便利："
      let b ← art44p1NegotiateMapping.decode "（一）后开工的建设工程服从先开工或者已建成的建设工程；"
      let c ← art44p1NegotiateMapping.decode "（二）同时开工的建设工程，后批准的建设工程服从先批准的建设工程。"
      return a ++ b ++ c)
    (prerequisites := ["管道建设工程与其他建设工程的相遇关系，法律没有规定"])
    (joinPrintedLines := true)

@[legal_model] def art44p2LaterDutyScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 44 "2" "依照前款规定，后开工或者后批准的建设工程，应当符合先开工、已建成或者先批准的建设工程的安全防护要求；需要先开工、已建成或者先批准的建设工程改建、搬迁或者增加防护设施的，后开工或者后批准的建设工程一方应当承担由此增加的费用。")
    "后方工程须符合先方安全防护要求并承担先方改建搬迁增设防护设施的费用。"
    "限第44条第2款。" [.art44p2LaterDuty]
@[legal_model] def art44p2LaterDutyMapping :=
  art44p2LaterDutyScope.mapSingleExplicit "依照前款规定，后开工或者后批准的建设工程，应当符合先开工、已建成或者先批准的建设工程的安全防护要求；需要先开工、已建成或者先批准的建设工程改建、搬迁或者增加防护设施的，后开工或者后批准的建设工程一方应当承担由此增加的费用。"
  [.art44p2LaterDuty]
@[norm_projection] def art44p2LaterDutyProjection :=
  art44p2LaterDutyMapping.statement .duty "后开工或者后批准的建设工程一方"
    (decode := art44p2LaterDutyMapping.decodeExact
      "符合先开工、已建成或者先批准的建设工程的安全防护要求；需要先开工、已建成或者先批准的建设工程改建、搬迁或者增加防护设施的，承担由此增加的费用"
      "依照前款规定，后开工或者后批准的建设工程，应当符合先开工、已建成或者先批准的建设工程的安全防护要求；需要先开工、已建成或者先批准的建设工程改建、搬迁或者增加防护设施的，后开工或者后批准的建设工程一方应当承担由此增加的费用。")
    (prerequisites := ["依照前款规定，后开工或者后批准的建设工程"])

@[legal_model] def art44p3JointDutyScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 44 "3" "管道建设工程与其他建设工程相遇的，建设工程双方应当协商确定施工作业方案并签订安全防护协议，指派专门人员现场监督、指导对方施工。")
    "工程相遇双方须协商方案、签安全防护协议并派专人现场监督指导。"
    "限第44条第3款。" [.art44p3JointDuty]
@[legal_model] def art44p3JointDutyMapping :=
  art44p3JointDutyScope.mapSingleExplicit "管道建设工程与其他建设工程相遇的，建设工程双方应当协商确定施工作业方案并签订安全防护协议，指派专门人员现场监督、指导对方施工。"
  [.art44p3JointDuty]
@[norm_projection] def art44p3JointDutyProjection :=
  art44p3JointDutyMapping.statement .duty "建设工程双方"
    (decode := art44p3JointDutyMapping.decodeExact "协商确定施工作业方案并签订安全防护协议，指派专门人员现场监督、指导对方施工" "管道建设工程与其他建设工程相遇的，建设工程双方应当协商确定施工作业方案并签订安全防护协议，指派专门人员现场监督、指导对方施工。")
    (prerequisites := ["管道建设工程与其他建设工程相遇"])

@[legal_model] def art45p1ReserveScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 45 "1" "经依法批准的管道建设工程，需要通过正在建设的其他建设工程的，其他工程建设单位应当按照管道建设工程的需要，预留管道通道或者预建管道通过设施")
    "其他工程建设单位须按获批管道工程需要预留通道或预建通过设施。"
    "限第45条第1款预留义务分句。" [.art45p1Reserve]
@[legal_model] def art45p1ReserveMapping :=
  art45p1ReserveScope.mapSingleExplicit "经依法批准的管道建设工程，需要通过正在建设的其他建设工程的，其他工程建设单位应当按照管道建设工程的需要，预留管道通道或者预建管道通过设施"
  [.art45p1Reserve]
@[norm_projection] def art45p1ReserveProjection :=
  art45p1ReserveMapping.statement .duty "其他工程建设单位"
    (decode := art45p1ReserveMapping.decodeExact "按照管道建设工程的需要，预留管道通道或者预建管道通过设施" "经依法批准的管道建设工程，需要通过正在建设的其他建设工程的，其他工程建设单位应当按照管道建设工程的需要，预留管道通道或者预建管道通过设施")
    (prerequisites := ["经依法批准的管道建设工程需要通过正在建设的其他建设工程"])

@[legal_model] def art45p1FeeScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 45 "1" "管道企业应当承担由此增加的费用。")
    "管道企业承担其他工程预留或预建管道通过设施增加的费用。"
    "限第45条第1款费用分句。" [.art45p1Fee]
@[legal_model] def art45p1FeeMapping :=
  art45p1FeeScope.mapSingleExplicit "管道企业应当承担由此增加的费用。" [.art45p1Fee]
@[norm_projection] def art45p1FeeProjection :=
  art45p1FeeMapping.statement .duty "管道企业"
    (decode := art45p1FeeMapping.decodeExact "承担由此增加的费用" "管道企业应当承担由此增加的费用。")
    (prerequisites := ["其他工程建设单位按照管道建设工程的需要预留管道通道或者预建管道通过设施"])

@[legal_model] def art45p2ReserveScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 45 "2" "经依法批准的其他建设工程，需要通过正在建设的管道建设工程的，管道建设单位应当按照其他建设工程的需要，预留通道或者预建相关设施")
    "管道建设单位须按获批其他工程需要预留通道或预建相关设施。"
    "限第45条第2款预留义务分句。" [.art45p2Reserve]
@[legal_model] def art45p2ReserveMapping :=
  art45p2ReserveScope.mapSingleExplicit "经依法批准的其他建设工程，需要通过正在建设的管道建设工程的，管道建设单位应当按照其他建设工程的需要，预留通道或者预建相关设施"
  [.art45p2Reserve]
@[norm_projection] def art45p2ReserveProjection :=
  art45p2ReserveMapping.statement .duty "管道建设单位"
    (decode := art45p2ReserveMapping.decodeExact "按照其他建设工程的需要，预留通道或者预建相关设施" "经依法批准的其他建设工程，需要通过正在建设的管道建设工程的，管道建设单位应当按照其他建设工程的需要，预留通道或者预建相关设施")
    (prerequisites := ["经依法批准的其他建设工程需要通过正在建设的管道建设工程"])

@[legal_model] def art45p2FeeScope : LegalModel (List PipelineNormClause) :=
  LegalModel.literal (.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 45 "2" "其他工程建设单位应当承担由此增加的费用。")
    "其他工程建设单位承担管道工程预留或预建相关设施增加的费用。"
    "限第45条第2款费用分句。" [.art45p2Fee]
@[legal_model] def art45p2FeeMapping :=
  art45p2FeeScope.mapSingleExplicit "其他工程建设单位应当承担由此增加的费用。" [.art45p2Fee]
@[norm_projection] def art45p2FeeProjection :=
  art45p2FeeMapping.statement .duty "其他工程建设单位"
    (decode := art45p2FeeMapping.decodeExact "承担由此增加的费用" "其他工程建设单位应当承担由此增加的费用。")
    (prerequisites := ["管道建设单位按照其他建设工程的需要预留通道或者预建相关设施"])

end CnLaw.Semantics.Economic.PipelineProtection.Construction
