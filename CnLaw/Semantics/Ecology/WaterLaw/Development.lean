import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国水法（2016-07-02 修正）——水资源开发利用（第20至31条）

法源与版本：采用 2016 年 7 月 2 日修正施行文本（全国法律目录 `cn_07_007`）。
本模块覆盖第三章水资源开发利用全部 12 条：
- 第20、21条：兴利除害服从防洪总体安排、城乡居民生活用水优先及干旱半干旱地区生态用水；
- 第22–24条：跨流域调水科学论证与双流域统筹、地方综合开发与缺水地区限建、雨水微咸水海水鼓励利用；
- 第25条：农业灌排与易盐碱化渍害区降地下水位、农村集体自建水工程谁投资谁管理谁受益及水库修建审批；
- 第26、27条：水能梯级开发与水电站多目标兼顾、永久拦河闸坝过鱼过船过木设施/补救措施及通航预留；
- 第28、29条：引水截蓄排水不损害公共利益和他人合法权益、水工程开发性移民与同步安置规划；
- 第30、31条：维持合理流量与水位、违反规划致水害的治理责任及采矿地下工程疏干排水补救与补偿。

共同口径：采用 `FactStatus` 三值逻辑，未查明或存在冲突时保留 `.undetermined`。
-/

namespace CnLaw.Semantics.Ecology.WaterLaw.Development
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取成立的通用等价式，不承载法条判断"]
private theorem or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立的通用等价式，不承载法条判断"]
private theorem not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第20、21条：防洪服从与城乡居民生活用水优先 -/

@[legal_model] def art20DevelopmentPrinciple :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 20) "1"
        "开发、利用水资源，应当坚持兴利与除害相结合，兼顾上下游、左右岸和有关地区之间的利益，充分发挥水资源的综合效益，并服从防洪的总体安排。"
     methods := [.literal]
     conclusion := "水资源开发利用须同时满足兴利除害结合、兼顾上下游左右岸及有关地区利益、服从防洪总体安排三项要件。"
     scopeNote := "具体防洪安排依防洪法核定。"
     externalFacts := ["兴利除害结合情况、上下游左右岸利益兼顾情况、是否服从防洪总体安排。"] },
   fun benefitAndHarm balancedRegions obeysFloodControl =>
     FactStatus.all [benefitAndHarm, balancedRegions, obeysFloodControl]⟩

theorem art20_development_iff (b r f : FactStatus) :
    art20DevelopmentPrinciple.expected b r f = .established ↔
      b = .established ∧ r = .established ∧ f = .established := by
  simp [art20DevelopmentPrinciple, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第21条：城乡居民生活用水居首位；干旱和半干旱地区须充分考虑生态环境用水。 -/
@[legal_model] structure Art21PriorityFacts where
  domesticWaterMetFirst : FactStatus
  otherUsesBalanced : FactStatus
  isAridOrSemiArid : FactStatus
  ecologicalWaterConsidered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21WaterPriority : LegalModel (Art21PriorityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 21) "1"
        "开发、利用水资源，应当首先满足城乡居民生活用水，并兼顾农业、工业、生态环境用水以及航运等需要。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 21) "2"
                       "在干旱和半干旱地区开发、利用水资源，应当充分考虑生态环境用水需要。",
                     .relatedProvision, "第21条第2款对干旱和半干旱地区追加生态用水充分考虑义务。"⟩]
     conclusion := "首先满足城乡居民生活用水并兼顾农业工业生态航运等需要；处于干旱或半干旱地区时须另行充分考虑生态环境用水需要。"
     scopeNote := "不替代具体流域水量分配方案对各行业配额的量化约束。"
     externalFacts := ["城乡居民生活用水是否优先满足、其他用水兼顾情况、是否属干旱或半干旱地区及生态用水考虑情况。"] },
   fun f =>
     (f.domesticWaterMetFirst.and f.otherUsesBalanced).and
       (f.isAridOrSemiArid.not.or f.ecologicalWaterConsidered)⟩

theorem art21_priority_iff (f : Art21PriorityFacts) :
    art21WaterPriority.expected f = .established ↔
      f.domesticWaterMetFirst = .established ∧
      f.otherUsesBalanced = .established ∧
      (f.isAridOrSemiArid = .negated ∨ f.ecologicalWaterConsidered = .established) := by
  simp only [art21WaterPriority, FactStatus.and_eq_established_iff, or_est, not_est, and_assoc]

/-! ## 第22至24条：跨流域调水、缺水地区限制与非常规水源鼓励 -/

@[legal_model] def art22InterBasinTransfer :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 22) "1"
        "跨流域调水，应当进行全面规划和科学论证，统筹兼顾调出和调入流域的用水需要，防止对生态环境造成破坏。"
     methods := [.literal]
     conclusion := "跨流域调水须满足全面规划、科学论证、统筹兼顾调出与调入双流域用水需要、防止生态破坏四项要件。"
     scopeNote := "仅核定第22条实体合规要素，不替代项目立项及环评程序。"
     externalFacts := ["全面规划、科学论证、调出调入双流域统筹及生态防破坏措施。"] },
   fun planned demonstrated balancedBothBasins ecoProtected =>
     FactStatus.all [planned, demonstrated, balancedBothBasins, ecoProtected]⟩

theorem art22_transfer_iff (p d b e : FactStatus) :
    art22InterBasinTransfer.expected p d b e = .established ↔
      p = .established ∧ d = .established ∧ b = .established ∧ e = .established := by
  simp [art22InterBasinTransfer, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] structure Art23LocalLayoutFacts where
  fitsWaterAndFloodConditions : FactStatus
  scientificDemoDone : FactStatus
  isWaterScarceRegion : FactStatus
  limitsCityScaleAndHighWaterProjects : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23LayoutCompliance : LegalModel (Art23LocalLayoutFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 23) "2"
        "国民经济和社会发展规划以及城市总体规划的编制、重大建设项目的布局，应当与当地水资源条件和防洪要求相适应，并进行科学论证；在水资源不足的地区，应当对城市规模和建设耗水量大的工业、农业和服务业项目加以限制。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 23) "1"
                       "地方各级人民政府应当结合本地区水资源的实际情况，按照地表水与地下水统一调度开发、开源与节流相结合、节流优先和污水处理再利用的原则，合理组织开发、综合利用水资源。",
                     .relatedProvision, "第23条第1款规定地方政府水资源开发利用原则。"⟩]
     conclusion := "规划编制与重大项目布局须与当地水资源条件和防洪要求相适应并经科学论证；水资源不足地区还须限制城市规模与高耗水项目。"
     scopeNote := "水资源是否不足及高耗水项目范围由外部结合当地水资源评价核定。"
     externalFacts := ["规划或布局与水资源/防洪适应性、科学论证、是否水资源不足及限制措施执行情况。"] },
   fun f =>
     (f.fitsWaterAndFloodConditions.and f.scientificDemoDone).and
       (f.isWaterScarceRegion.not.or f.limitsCityScaleAndHighWaterProjects)⟩

theorem art23_layout_iff (f : Art23LocalLayoutFacts) :
    art23LayoutCompliance.expected f = .established ↔
      f.fitsWaterAndFloodConditions = .established ∧
      f.scientificDemoDone = .established ∧
      (f.isWaterScarceRegion = .negated ∨ f.limitsCityScaleAndHighWaterProjects = .established) := by
  simp only [art23LayoutCompliance, FactStatus.and_eq_established_iff, or_est, not_est, and_assoc]

/-- 第24条明列在缺水地区鼓励利用的三类非常规水源。 -/
@[legal_model, legal_non_action] inductive UnconventionalWater where
  | rainwater
  | brackishWater
  | seawater
  deriving DecidableEq, Repr

@[legal_model] def art24WaterSources : LegalModel (List UnconventionalWater) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 24) "1"
        "在水资源短缺的地区，国家鼓励对雨水和微咸水的收集、开发、利用和对海水的利用、淡化。"
     methods := [.literal]
     conclusion := "水资源短缺地区国家鼓励开发利用雨水、微咸水和海水（含海水淡化）。"
     scopeNote := "海水利用具体管理仍依第80条适用有关法律。"
     externalFacts := ["地区是否水资源短缺及具体非常规水源类别。"] },
   [.rainwater, .brackishWater, .seawater]⟩

@[legal_model] def art24WaterSourceTerms : LegalModel.EnumerationMapping art24WaterSources :=
  { entries := [("雨水", [.rainwater]), ("微咸水", [.brackishWater]), ("海水", [.seawater])] }

@[legal_model] def art24Encouraged :
    LegalModel (FactStatus → (UnconventionalWater → FactStatus) → FactStatus) :=
  ⟨{ source := art24WaterSources.reading.source
     methods := [.literal]
     conclusion := "位于水资源短缺地区且开展雨水、微咸水收集开发利用或海水利用淡化任一项的，落入国家鼓励范围。"
     scopeNote := "鼓励规范不免除取水、海域或环保等其他法定手续。"
     externalFacts := ["地区水资源短缺属性及所从事的非常规水源活动。"] },
   fun waterShortage activity =>
     waterShortage.and
       (((activity .rainwater).or (activity .brackishWater)).or (activity .seawater))⟩

theorem art24_encouraged_iff (s : FactStatus) (a : UnconventionalWater → FactStatus) :
    art24Encouraged.expected s a = .established ↔
      s = .established ∧
      (a .rainwater = .established ∨ a .brackishWater = .established ∨ a .seawater = .established) := by
  simp only [art24Encouraged, FactStatus.and_eq_established_iff, or_est, or_assoc]

/-! ## 第25条：灌排防渍、集体自建水工程与农村集体修建水库审批 -/

@[legal_model] structure Art25RuralWaterFacts where
  proneToSalinizationOrWaterlogging : FactStatus
  controlsGroundwaterLevel : FactStatus
  collectiveOrMemberLawfulInvestment : FactStatus
  onOwnOrContractedCollectiveLand : FactStatus
  buildingCollectiveReservoir : FactStatus
  approvedByCountyOrAboveWaterDept : FactStatus
  deriving DecidableEq, Repr

/-- 依次返回：(易盐碱渍害区地下水位管控合规, 谁投资谁管理谁受益适用, 修建水库审批合规)。 -/
@[legal_model] def art25RuralWater :
    LegalModel (Art25RuralWaterFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 25) "3"
        "农村集体经济组织修建水库应当经县级以上地方人民政府水行政主管部门批准。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 25) "1"
                       "地方各级人民政府应当加强对灌溉、排涝、水土保持工作的领导，促进农业生产发展；在容易发生盐碱化和渍害的地区，应当采取措施，控制和降低地下水的水位。",
                     .relatedProvision, "第25条第1款规定易发生盐碱化和渍害地区的地下水位管控义务。"⟩,
                    ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 25) "2"
                       "农村集体经济组织或者其成员依法在本集体经济组织所有的集体土地或者承包土地上投资兴建水工程设施的，按照谁投资建设谁管理和谁受益的原则，对水工程设施及其蓄水进行管理和合理使用。",
                     .relatedProvision, "第25条第2款规定集体土地自建水工程设施管理与受益原则。"⟩]
     conclusion := "易盐碱化渍害区须控制降低地下水位；集体或其成员依法在集体土地投资兴建水工程适用谁投资谁管理谁受益原则；农村集体修建水库须经县级以上地方水行政主管部门批准。"
     scopeNote := "第2款自建自管原则不免除第3款修建水库的事前审批义务。"
     externalFacts := ["易盐碱化渍害属性、投资合法性与土地属性、是否修建水库及审批状态。"] },
   fun f =>
     (f.proneToSalinizationOrWaterlogging.not.or f.controlsGroundwaterLevel,
      f.collectiveOrMemberLawfulInvestment.and f.onOwnOrContractedCollectiveLand,
      f.buildingCollectiveReservoir.not.or f.approvedByCountyOrAboveWaterDept)⟩

theorem art25_rural_water_spec (f : Art25RuralWaterFacts) :
    ((art25RuralWater.expected f).1 = .established ↔
      f.proneToSalinizationOrWaterlogging = .negated ∨ f.controlsGroundwaterLevel = .established) ∧
    ((art25RuralWater.expected f).2.1 = .established ↔
      f.collectiveOrMemberLawfulInvestment = .established ∧
      f.onOwnOrContractedCollectiveLand = .established) ∧
    ((art25RuralWater.expected f).2.2 = .established ↔
      f.buildingCollectiveReservoir = .negated ∨
      f.approvedByCountyOrAboveWaterDept = .established) := by
  simp [art25RuralWater, or_est, not_est, FactStatus.and_eq_established_iff]

/-! ## 第26、27条：水力发电与永久性拦河闸坝过鱼过船过木义务 -/

@[legal_model] def art26HydropowerDuties :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 26) "2"
        "建设水力发电站，应当保护生态环境，兼顾防洪、供水、灌溉、航运、竹木流放和渔业等方面的需要。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 26) "1"
                       "国家鼓励开发、利用水能资源。在水能丰富的河流，应当有计划地进行多目标梯级开发。",
                     .relatedProvision, "第26条第1款规定水能丰富河流有计划多目标梯级开发。"⟩]
     conclusion := "建设水力发电站须同时保护生态环境并兼顾防洪、供水、灌溉、航运、竹木流放和渔业等需要。"
     scopeNote := "仅核建设水电站的两项法定兼顾义务。"
     externalFacts := ["是否建设水电站、生态环境保护措施及多目标兼顾情况。"] },
   fun buildingStation protectsEcology balancesMultiUses =>
     buildingStation.not.or (protectsEcology.and balancesMultiUses)⟩

theorem art26_hydropower_iff (b e m : FactStatus) :
    art26HydropowerDuties.expected b e m = .established ↔
      b = .negated ∨ (e = .established ∧ m = .established) := by
  simp only [art26HydropowerDuties, or_est, not_est, FactStatus.and_eq_established_iff]

/-- 第27条第1款涉及的三类河流通行功能。 -/
@[legal_model, legal_non_action] inductive RiverPassageKind where
  | fishMigration
  | navigation
  | timberRafting
  deriving DecidableEq, Repr

@[legal_model] def art27PassageKinds : LegalModel (List RiverPassageKind) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 27) "1"
        "国家鼓励开发、利用水运资源。在水生生物洄游通道、通航或者竹木流放的河流上修建永久性拦河闸坝，建设单位应当同时修建过鱼、过船、过木设施，或者经国务院授权的部门批准采取其他补救措施，并妥善安排施工和蓄水期间的水生生物保护、航运和竹木流放，所需费用由建设单位承担。"
     methods := [.literal]
     conclusion := "在水生生物洄游通道、通航河流或竹木流放河流修建永久性拦河闸坝，须配建相应过鱼、过船、过木设施或经国务院授权部门批准采取其他补救措施，且须妥善安排施工与蓄水期间保护并承担费用。"
     scopeNote := "第2款另规定不通航河流建坝后可通航情形的过船设施或预留位置义务。"
     externalFacts := ["河流是否具洄游、通航或竹木流放属性，设施配建或经批准的替代补救，施工蓄水期安排及费用承担。"] },
   [.fishMigration, .navigation, .timberRafting]⟩

@[legal_model] def art27PassageKindTerms : LegalModel.EnumerationMapping art27PassageKinds :=
  { entries := [("水生生物洄游通道", [.fishMigration]),
                ("通航", [.navigation]),
                ("竹木流放", [.timberRafting])] }

@[legal_model] structure Art27DamFacts where
  permanentDam : FactStatus
  riverHasPassage : RiverPassageKind → FactStatus
  passageBuilt : RiverPassageKind → FactStatus
  approvedRemedy : FactStatus
  constructionAndImpoundmentArranged : FactStatus
  costsBorneByBuilder : FactStatus
  becomesNavigableAfterDam : FactStatus
  lockBuiltOrReserved : FactStatus

/-- 返回 `(第1款通行设施或补救合规, 第2款建坝后可通航预留合规)`。 -/
@[legal_model] def art27DamCompliance :
    LegalModel (Art27DamFacts → FactStatus × FactStatus) :=
  ⟨{ source := art27PassageKinds.reading.source
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 27) "2"
                       "在不通航的河流或者人工水道上修建闸坝后可以通航的，闸坝建设单位应当同时修建过船设施或者预留过船设施位置。",
                     .relatedProvision, "第27条第2款规定建坝后可通航时的过船设施修建或位置预留义务。"⟩]
     methods := [.literal]
     conclusion := "永久性拦河闸坝对应各类既有通行通道须分别配建相应设施或取得国务院授权部门批准的其他补救措施，并妥善安排施工蓄水期及承担费用；建坝后可通航的须同时修建过船设施或预留位置。"
     scopeNote := "未取得国务院授权部门批准的替代措施不能免除配建义务。"
     externalFacts := ["闸坝永久性、河流原通行属性、配建设施与补救批准、施工蓄水期安排、费用承担及建坝后通航可能性。"] },
   fun f =>
     let anyPassage := ((f.riverHasPassage .fishMigration).or (f.riverHasPassage .navigation)).or
       (f.riverHasPassage .timberRafting)
     let eachFacilityOk := FactStatus.all (art27PassageKinds.expected.map fun k =>
       (f.riverHasPassage k).not.or (f.passageBuilt k))
     let p1 := (f.permanentDam.and anyPassage).not.or
       (((eachFacilityOk.or f.approvedRemedy).and f.constructionAndImpoundmentArranged).and
         f.costsBorneByBuilder)
     let p2 := f.becomesNavigableAfterDam.not.or f.lockBuiltOrReserved
     (p1, p2)⟩

theorem art27_dam_requires_arrangement_even_with_approved_remedy :
    (art27DamCompliance.expected
      ⟨.established, fun _ => .established, fun _ => .negated,
       .established, .negated, .established, .negated, .negated⟩).1 = .negated := by
  decide

theorem art27_navigable_after_dam_iff (f : Art27DamFacts) :
    (art27DamCompliance.expected f).2 = .established ↔
      f.becomesNavigableAfterDam = .negated ∨ f.lockBuiltOrReserved = .established := by
  simp only [art27DamCompliance, or_est, not_est]

/-- 第27条双分量全称等式及获准补救合规正例：
锁定第1款永久性拦河闸坝通行设施/获准补救+施工蓄水安排+费用承担全部三态输入，以及第2款通航预留义务；
并证成获准补救、费用已负担且补齐施工蓄水期安排时首项为 `.established`。 -/
theorem art27_dam_compliance_eq (f : Art27DamFacts) :
    let anyPassage := ((f.riverHasPassage .fishMigration).or (f.riverHasPassage .navigation)).or
      (f.riverHasPassage .timberRafting)
    let eachFacilityOk := FactStatus.all (art27PassageKinds.expected.map fun k =>
      (f.riverHasPassage k).not.or (f.passageBuilt k))
    (art27DamCompliance.expected f).1 =
      ((f.permanentDam.and anyPassage).not.or
        (((eachFacilityOk.or f.approvedRemedy).and f.constructionAndImpoundmentArranged).and
          f.costsBorneByBuilder)) ∧
    (art27DamCompliance.expected f).2 =
      (f.becomesNavigableAfterDam.not.or f.lockBuiltOrReserved) ∧
    (art27DamCompliance.expected
      ⟨.established, fun _ => .established, fun _ => .negated,
       .established, .established, .established, .negated, .negated⟩).1 = .established := by
  exact ⟨rfl, rfl, by decide⟩

/-! ## 第28至31条：无害用水、移民安置、合理流量水位与违规/疏干责任 -/

@[legal_model] def art28NoHarmDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 28) "1"
        "任何单位和个人引水、截（蓄）水、排水，不得损害公共利益和他人的合法权益。"
     methods := [.literal]
     conclusion := "从事引水、截（蓄）水或排水活动损害公共利益或他人合法权益任一项的，即构成违反第28条禁止义务。"
     scopeNote := "民事责任衔接第76条。"
     externalFacts := ["是否从事引水截蓄水排水、是否损害公共利益、是否损害他人合法权益。"] },
   fun waterAction harmsPublic harmsOthers =>
     waterAction.and (harmsPublic.or harmsOthers)⟩

theorem art28_violation_iff (a p o : FactStatus) :
    art28NoHarmDuty.expected a p o = .established ↔
      a = .established ∧ (p = .established ∨ o = .established) := by
  simp only [art28NoHarmDuty, FactStatus.and_eq_established_iff, or_est]

@[legal_model] structure Art29ResettlementFacts where
  hasProjectResettlement : FactStatus
  synchronizedWithConstruction : FactStatus
  planDraftedPerCapacity : FactStatus
  planLawfullyApproved : FactStatus
  implementedByLocalGov : FactStatus
  fundsInInvestmentPlan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29ResettlementCompliance :
    LegalModel (Art29ResettlementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 29) "2"
        "移民安置应当与工程建设同步进行。建设单位应当根据安置地区的环境容量和可持续发展的原则，因地制宜，编制移民安置规划，经依法批准后，由有关地方人民政府组织实施。所需移民经费列入工程建设投资计划。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 29) "1"
                       "国家对水工程建设移民实行开发性移民的方针，按照前期补偿、补助与后期扶持相结合的原则，妥善安排移民的生产和生活，保护移民的合法权益。",
                     .relatedProvision, "第29条第1款规定开发性移民方针与前期补偿补助及后期扶持结合原则。"⟩]
     conclusion := "涉水工程建设移民须与工程建设同步，按环境容量与可持续发展原则编制安置规划并依法批准，由有关地方政府组织实施，且经费列入投资计划。"
     scopeNote := "具体补偿标准依大中型水利水电工程建设征地补偿和移民安置条例另核。"
     externalFacts := ["是否涉及水工程移民及同步实施、规划编制、依法批准、地方组织实施、经费列入计划五项事实。"] },
   fun f =>
     f.hasProjectResettlement.not.or
       (FactStatus.all [f.synchronizedWithConstruction, f.planDraftedPerCapacity,
         f.planLawfullyApproved, f.implementedByLocalGov, f.fundsInInvestmentPlan])⟩

theorem art29_resettlement_iff (f : Art29ResettlementFacts) :
    art29ResettlementCompliance.expected f = .established ↔
      f.hasProjectResettlement = .negated ∨
      (f.synchronizedWithConstruction = .established ∧
       f.planDraftedPerCapacity = .established ∧
       f.planLawfullyApproved = .established ∧
       f.implementedByLocalGov = .established ∧
       f.fundsInInvestmentPlan = .established) := by
  simp [art29ResettlementCompliance, or_est, not_est, FactStatus.all,
    FactStatus.and_eq_established_iff]

@[legal_model] def art30EcologicalFlowDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 30) "1"
        "县级以上人民政府水行政主管部门、流域管理机构以及其他有关部门在制定水资源开发、利用规划和调度水资源时，应当注意维持江河的合理流量和湖泊、水库以及地下水的合理水位，维护水体的自然净化能力。"
     methods := [.literal]
     conclusion := "法定机关制定水资源开发利用规划或调度水资源时，须同时维护江河合理流量、湖库及地下水合理水位与水体自然净化能力。"
     scopeNote := "合理流量与合理水位具体数值指标依流域方案与技术标准核定。"
     externalFacts := ["机关是否正在制定开发利用规划或调度水资源，以及流量、水位、自然净化能力维护状态。"] },
   fun planningOrDispatching riverFlow waterLevel naturalPurification =>
     planningOrDispatching.not.or (FactStatus.all [riverFlow, waterLevel, naturalPurification])⟩

theorem art30_flow_duty_iff (a f l p : FactStatus) :
    art30EcologicalFlowDuty.expected a f l p = .established ↔
      a = .negated ∨ (f = .established ∧ l = .established ∧ p = .established) := by
  simp [art30EcologicalFlowDuty, or_est, not_est, FactStatus.all,
    FactStatus.and_eq_established_iff]

/-- 第31条第1款违反规划致害结果列举。 -/
@[legal_model, legal_non_action] inductive Art31PlanHarm where
  | functionDegradation
  | groundwaterOverdraft
  | landSubsidence
  | waterPollution
  deriving DecidableEq, Repr

@[legal_model] def art31PlanHarms : LegalModel (List Art31PlanHarm) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 31) "1"
        "从事水资源开发、利用、节约、保护和防治水害等水事活动，应当遵守经批准的规划；因违反规划造成江河和湖泊水域使用功能降低、地下水超采、地面沉降、水体污染的，应当承担治理责任。"
     methods := [.literal]
     conclusion := "违反经批准规划造成水域使用功能降低、地下水超采、地面沉降、水体污染四类后果之一的，承担治理责任。"
     scopeNote := "第2款另规定采矿或建设地下工程疏干排水的补救与补偿责任。"
     externalFacts := ["是否违反经批准规划以及四类损害后果是否因该违反行为造成。"] },
   [.functionDegradation, .groundwaterOverdraft, .landSubsidence, .waterPollution]⟩

@[legal_model] def art31PlanHarmTerms : LegalModel.EnumerationMapping art31PlanHarms :=
  { entries := [("江河和湖泊水域使用功能降低", [.functionDegradation]),
                ("地下水超采", [.groundwaterOverdraft]),
                ("地面沉降", [.landSubsidence]),
                ("水体污染", [.waterPollution])] }

@[legal_model] structure Art31LiabilityFacts where
  violatedApprovedPlan : FactStatus
  planHarm : Art31PlanHarm → FactStatus
  miningOrUndergroundWorks : FactStatus
  dewateringHarm : FactStatus
  lossToOthersLifeOrProduction : FactStatus

/-- 返回 `(第1款违规治理责任, 第2款疏干排水补救义务, 第2款对他人损失补偿义务)`。 -/
@[legal_model] def art31RemediationAndCompensation :
    LegalModel (Art31LiabilityFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art31PlanHarms.reading.source
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 31) "2"
                       "开采矿藏或者建设地下工程，因疏干排水导致地下水水位下降、水源枯竭或者地面塌陷，采矿单位或者建设单位应当采取补救措施；对他人生活和生产造成损失的，依法给予补偿。",
                     .relatedProvision, "第31条第2款规定采矿或地下工程疏干排水致害的补救与损失补偿责任。"⟩]
     methods := [.literal]
     conclusion := "第1款要求违反规划并造成所列四类水生态损害之一即触发治理责任；第2款采矿或地下工程因疏干排水致水位下降、枯竭或塌陷的触发补救义务，造成他人生活生产损失的另触发依法补偿义务。"
     scopeNote := "第2款补救义务与补偿义务分开核定，不以存在他人损失作为采取补救措施的前提。"
     externalFacts := ["违反规划与四类后果因果关系、采矿/地下工程疏干致害及他人生活生产损失事实。"] },
   fun f =>
     let anyHarm := (art31PlanHarms.expected.map f.planHarm).foldr FactStatus.or .negated
     let p1 := f.violatedApprovedPlan.and anyHarm
     let p2Remedy := f.miningOrUndergroundWorks.and f.dewateringHarm
     let p2Comp := p2Remedy.and f.lossToOthersLifeOrProduction
     (p1, p2Remedy, p2Comp)⟩

theorem art31_liability_spec (f : Art31LiabilityFacts) :
    ((art31RemediationAndCompensation.expected f).1 = .established ↔
      f.violatedApprovedPlan = .established ∧
      (f.planHarm .functionDegradation = .established ∨
       f.planHarm .groundwaterOverdraft = .established ∨
       f.planHarm .landSubsidence = .established ∨
       f.planHarm .waterPollution = .established)) ∧
    ((art31RemediationAndCompensation.expected f).2.1 = .established ↔
      f.miningOrUndergroundWorks = .established ∧ f.dewateringHarm = .established) ∧
    ((art31RemediationAndCompensation.expected f).2.2 = .established ↔
      f.miningOrUndergroundWorks = .established ∧ f.dewateringHarm = .established ∧
      f.lossToOthersLifeOrProduction = .established) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [art31RemediationAndCompensation, art31PlanHarms, List.map, List.foldr,
      FactStatus.and_eq_established_iff, or_est]
  · simp only [art31RemediationAndCompensation, FactStatus.and_eq_established_iff]
  · simp only [art31RemediationAndCompensation, FactStatus.and_eq_established_iff, and_assoc]

/-! ## 匿名回归核验 -/

example :
    art21WaterPriority.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art21WaterPriority.expected ⟨.established, .established, .negated, .negated⟩ = .established := by
  decide

example :
    art28NoHarmDuty.expected .established .established .negated = .established ∧
    art28NoHarmDuty.expected .established .negated .negated = .negated := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art20_development_negated_iff (b r f : FactStatus) :
    art20DevelopmentPrinciple.expected b r f = .negated ↔
      b = .negated ∨ r = .negated ∨ f = .negated := by
  simp [art20DevelopmentPrinciple, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art21_priority_negated_iff (f : Art21PriorityFacts) :
    art21WaterPriority.expected f = .negated ↔
      f.domesticWaterMetFirst = .negated ∨
      f.otherUsesBalanced = .negated ∨
      (f.isAridOrSemiArid = .established ∧ f.ecologicalWaterConsidered = .negated) := by
  simp [art21WaterPriority, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, or_assoc]

theorem art22_transfer_negated_iff (p d b e : FactStatus) :
    art22InterBasinTransfer.expected p d b e = .negated ↔
      p = .negated ∨ d = .negated ∨ b = .negated ∨ e = .negated := by
  simp [art22InterBasinTransfer, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art23_layout_negated_iff (f : Art23LocalLayoutFacts) :
    art23LayoutCompliance.expected f = .negated ↔
      f.fitsWaterAndFloodConditions = .negated ∨
      f.scientificDemoDone = .negated ∨
      (f.isWaterScarceRegion = .established ∧ f.limitsCityScaleAndHighWaterProjects = .negated) := by
  simp [art23LayoutCompliance, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, or_assoc]

theorem art24_encouraged_negated_iff (s : FactStatus) (a : UnconventionalWater → FactStatus) :
    art24Encouraged.expected s a = .negated ↔
      s = .negated ∨
      (a .rainwater = .negated ∧ a .brackishWater = .negated ∧ a .seawater = .negated) := by
  simp [art24Encouraged, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, and_assoc]

theorem art25_rural_water_negated_iff (f : Art25RuralWaterFacts) :
    ((art25RuralWater.expected f).1 = .negated ↔
      f.proneToSalinizationOrWaterlogging = .established ∧ f.controlsGroundwaterLevel = .negated) ∧
    ((art25RuralWater.expected f).2.1 = .negated ↔
      f.collectiveOrMemberLawfulInvestment = .negated ∨
      f.onOwnOrContractedCollectiveLand = .negated) ∧
    ((art25RuralWater.expected f).2.2 = .negated ↔
      f.buildingCollectiveReservoir = .established ∧
      f.approvedByCountyOrAboveWaterDept = .negated) := by
  simp [art25RuralWater, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art26_hydropower_negated_iff (b e m : FactStatus) :
    art26HydropowerDuties.expected b e m = .negated ↔
      b = .established ∧ (e = .negated ∨ m = .negated) := by
  simp [art26HydropowerDuties, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art28_violation_negated_iff (a p o : FactStatus) :
    art28NoHarmDuty.expected a p o = .negated ↔
      a = .negated ∨ (p = .negated ∧ o = .negated) := by
  simp [art28NoHarmDuty, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art29_resettlement_negated_iff (f : Art29ResettlementFacts) :
    art29ResettlementCompliance.expected f = .negated ↔
      f.hasProjectResettlement = .established ∧
      (f.synchronizedWithConstruction = .negated ∨
       f.planDraftedPerCapacity = .negated ∨
       f.planLawfullyApproved = .negated ∨
       f.implementedByLocalGov = .negated ∨
       f.fundsInInvestmentPlan = .negated) := by
  simp [art29ResettlementCompliance, FactStatus.all, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem art30_flow_duty_negated_iff (a f l p : FactStatus) :
    art30EcologicalFlowDuty.expected a f l p = .negated ↔
      a = .established ∧ (f = .negated ∨ l = .negated ∨ p = .negated) := by
  simp [art30EcologicalFlowDuty, FactStatus.all, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem art30_flow_duty_tristate_iff (a f l p : FactStatus) :
    (art30EcologicalFlowDuty.expected a f l p = .established ↔
      a = .negated ∨ (f = .established ∧ l = .established ∧ p = .established)) ∧
    (art30EcologicalFlowDuty.expected a f l p = .negated ↔
      a = .established ∧ (f = .negated ∨ l = .negated ∨ p = .negated)) ∧
    (art30EcologicalFlowDuty.expected .established .established .established p = p) := by
  refine ⟨art30_flow_duty_iff a f l p, art30_flow_duty_negated_iff a f l p, ?_⟩
  cases p <;> decide

theorem art31_liability_negated_iff (f : Art31LiabilityFacts) :
    ((art31RemediationAndCompensation.expected f).1 = .negated ↔
      f.violatedApprovedPlan = .negated ∨
      (f.planHarm .functionDegradation = .negated ∧
       f.planHarm .groundwaterOverdraft = .negated ∧
       f.planHarm .landSubsidence = .negated ∧
       f.planHarm .waterPollution = .negated)) ∧
    ((art31RemediationAndCompensation.expected f).2.1 = .negated ↔
      f.miningOrUndergroundWorks = .negated ∨ f.dewateringHarm = .negated) ∧
    ((art31RemediationAndCompensation.expected f).2.2 = .negated ↔
      f.miningOrUndergroundWorks = .negated ∨ f.dewateringHarm = .negated ∨
      f.lossToOthersLifeOrProduction = .negated) := by
  simp [art31RemediationAndCompensation, art31PlanHarms, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, or_assoc]

end CnLaw.Semantics.Ecology.WaterLaw.Development
