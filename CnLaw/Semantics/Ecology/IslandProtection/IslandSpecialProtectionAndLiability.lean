import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.TemporalValidity
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Ecology.IslandProtection.IslandDefinitionsAndPlanning

/-!
# 中华人民共和国海岛保护法（2009-12-26 通过，2010-03-01 施行）· 无居民海岛利用限制、特殊保护、监督检查与法律责任

官方法源：生态环境部发布文本 https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019567.shtml
（与仓库固定镜像 `lexifina/china-law@8cfb75cf` `法律/海岛保护法` 逐字核对一致）。

## 建模范围与阅读导航
本模块覆盖《海岛保护法》剩余全部17条未覆盖条款（第32—34、36、38—44、46、49、51—52、54—55条），
与既有 `PlanningAndWorks.lean`、`UninhabitedIslands.lean`、`IslandDefinitionsAndPlanning.lean` 共同实现全法58条完整语义覆盖，
并按“反隐藏冲突铁律”证出三项纯内核条文边界/缺陷定理：
1. **第32—34条**：可利用无居民海岛建筑总量/高度/岸线距离三维度规划约束、废水达标处理排放与固废禁止弃置/倾倒禁令、临时性利用禁止建造永久性建筑物或设施；
2. **第36、38、39条与反隐藏缺口证明一（`f97d916ac935`）**：特殊用途海岛特别保护范围、国防用途海岛地形地貌保护与用途终止移交程序、海洋自然保护区/特别保护区设立权限；**严格证明破坏有居民海岛国防用途区域及其周边地形地貌（未改岸线、未毁军事设施）违反第38条第1款却不触发第45、48、52条任一本法罚则**；
3. **第40—43条、第54条与反隐藏缺口证明二（`1ba9bc295722`）**：有/无居民海岛与周边海域监管分工、执法亮证与配合义务、检查人员处分建议移送；**严格证明第42条第2款并列禁止“拒绝”与“阻碍”而第54条仅列“拒绝监督检查、弄虚作假、不提供资料”（0—2万元裁量罚款），形成文义读法与涵摄读法在单纯物理阻碍检查情形下的严格分歧**；
4. **第44、46、49、51—52、55条与反隐藏缺口证明三（第6条第3款海岛名称标志罚则空白）**：监管失职问责、第46条援引《海洋环境保护法》在2026-08-15废止节点前后的跨法效力边界、排污转致、领海基点标志治安处罚、军事与公益设施转致处罚，以及**损毁或擅自移动海岛名称标志违反第6条第3款却落空于第51、52条**之证明。

## 术语作用域与建模边界
- 罚款金额统一采用整数“分”（`Nat`，1元 = 100分），绝不近似。
- 对本法内罚则缺口（第38条有居民国防区域地形破坏、第42/54条阻碍检查、第6条第3款海岛名称标志）仅忠实证出《海岛保护法》自身文本结构，跨法衔接（《军事设施保护法》《治安管理处罚法》等）在 `scopeNote` 中明示交由法学复核定性，绝不夸大。
-/

namespace CnLaw.Semantics.Ecology.IslandProtection.IslandSpecialProtectionAndLiability
open CnLaw CnLaw.Organization CnLaw.TemporalValidity
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Ecology.IslandProtection.IslandDefinitionsAndPlanning

/-! ## 第一部分：无居民海岛开发利用建筑、废污与临时性利用限制（第32—34条） -/

/-- 第32条明列的三项建筑规划限制维度。 -/
@[legal_model, legal_non_action] inductive BuildingControlDimension where
  | totalVolume
  | height
  | coastlineDistance
  deriving DecidableEq, Repr

@[legal_model] def art32Dimensions : LegalModel (List BuildingControlDimension) :=
  ⟨{ source := .inEdition ⟨"cn_07_016", "2009-12-26"⟩ (.ordinary 32) "1"
        "经批准在可利用无居民海岛建造建筑物或者设施，应当按照可利用无居民海岛保护和利用规划限制建筑物、设施的建设总量、高度以及与海岸线的距离，使其与周围植被和景观相协调。"
     methods := [.literal]
     conclusion := "第32条要求按规划限制建设总量、高度和与海岸线的距离三项指标，并与周围植被和景观协调。"
     scopeNote := "前提为已获依法批准在可利用无居民海岛建造建筑物或设施。" },
   [.totalVolume, .height, .coastlineDistance]⟩

@[legal_model] def art32DimensionMapping : LegalModel.EnumerationMapping art32Dimensions where
  entries :=
    [("建设总量", [.totalVolume]),
     ("高度", [.height]),
     ("与海岸线的距离", [.coastlineDistance])]

@[legal_model] def art32Model :
    LegalModel (FactStatus → (BuildingControlDimension → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := art32Dimensions.reading.source
     methods := [.literal]
     conclusion := "仅当依法获批、三项规划指标均未超限且与周围植被和景观协调时，满足第32条建设合规要件。"
     scopeNote := "仅核第32条规划与景观要求，不替代施工质量或环评验收。"
     externalFacts := ["建造是否获批、三项规划指标合规情况及与植被景观协调情况。"] },
   fun approved dimOk landscapeHarmonious =>
     approved.and ((FactStatus.all (art32Dimensions.expected.map dimOk)).and landscapeHarmonious)⟩

theorem art32_building_control_iff (a l : FactStatus) (d : BuildingControlDimension → FactStatus) :
    art32Model.expected a d l = .established ↔
      a = .established ∧
      d .totalVolume = .established ∧ d .height = .established ∧ d .coastlineDistance = .established ∧
      l = .established := by
  change a.and ((FactStatus.all [d .totalVolume, d .height, d .coastlineDistance]).and l) = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true, and_assoc]

/-- 第33条：无居民海岛利用过程中的废水处理排放与固体废物无害化处置/禁弃禁倾。 -/
@[legal_model] structure Art33WasteFacts where
  wastewaterCompliant : FactStatus
  solidWasteHarmlesslyTreated : FactStatus
  abandonedOnIsland : FactStatus
  dumpedIntoSurroundingSea : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33Model : LegalModel (Art33WasteFacts → FactStatus × FactStatus) :=
  ⟨{ source := art32Dimensions.reading.source.atPosition (.ordinary 33) "1"
        "无居民海岛利用过程中产生的废水，应当按照规定进行处理和排放。"
     supporting :=
       [⟨art32Dimensions.reading.source.atPosition (.ordinary 33) "2"
          "无居民海岛利用过程中产生的固体废物，应当按照规定进行无害化处理、处置，禁止在无居民海岛弃置或者向其周边海域倾倒。",
          .relatedProvision, "第33条第2款固废无害化处置与禁止弃置/倾倒禁令。"⟩]
     methods := [.literal, .systematic]
     conclusion := "首项核第1款废水处理排放合规；次项核第2款固废无害化处理且未在岛上弃置、未向周边海域倾倒。"
     scopeNote := "仅核第33条行为合规，具体排污处罚转致见第49条。"
     externalFacts := ["废水处理排放是否达标、固废是否无害化处置、有无岛上弃置或向周边海域倾倒。"] },
   fun f =>
     (f.wastewaterCompliant,
      FactStatus.all [f.solidWasteHarmlesslyTreated, f.abandonedOnIsland.not, f.dumpedIntoSurroundingSea.not])⟩

theorem art33_solid_waste_iff (f : Art33WasteFacts) :
    (art33Model.expected f).2 = .established ↔
      f.solidWasteHarmlesslyTreated = .established ∧
      f.abandonedOnIsland = .negated ∧
      f.dumpedIntoSurroundingSea = .negated := by
  change FactStatus.all [f.solidWasteHarmlesslyTreated, f.abandonedOnIsland.not, f.dumpedIntoSurroundingSea.not] = .established ↔ _
  have h1 : f.abandonedOnIsland.not = .established ↔ f.abandonedOnIsland = .negated := by
    cases f.abandonedOnIsland <;> decide
  have h2 : f.dumpedIntoSurroundingSea.not = .established ↔ f.dumpedIntoSurroundingSea = .negated := by
    cases f.dumpedIntoSurroundingSea <;> decide
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true, h1, h2]

/-- 第34条：临时性利用无居民海岛禁止建造永久性建筑物或者设施。 -/
@[legal_model] def art34PermanentStructureBan : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art32Dimensions.reading.source.atPosition (.ordinary 34) "1"
        "临时性利用无居民海岛的，不得在所利用的海岛建造永久性建筑物或者设施。"
     methods := [.literal]
     conclusion := "属于临时性利用无居民海岛且在所利用海岛建造永久性建筑物或设施的，触发第34条禁令（对应第50条罚款）。"
     scopeNote := "临时性利用之法定定义见第57条第5项；临时可拆卸设施不落入本句“永久性”范围。"
     externalFacts := ["是否属临时性利用无居民海岛、所建是否为永久性建筑物或设施。"] },
   fun temporaryUse permanentStructure => temporaryUse.and permanentStructure⟩

theorem art34_ban_iff (t p : FactStatus) :
    art34PermanentStructureBan.expected t p = .established ↔ t = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff t p

/-! ## 第二部分：特殊用途海岛、国防用途海岛与第38条罚则缺口证明（第36、38、39条） -/

/-- 第36条明列的三类实行特别保护的特殊用途海岛。 -/
@[legal_model, legal_non_action] inductive SpecialPurposeIslandKind where
  | territorialBaseline
  | defenseUse
  | marineNatureReserve
  deriving DecidableEq, Repr

@[legal_model] def art36Kinds : LegalModel (List SpecialPurposeIslandKind) :=
  ⟨{ source := art32Dimensions.reading.source.atPosition (.ordinary 36) "1"
        "国家对领海基点所在海岛、国防用途海岛、海洋自然保护区内的海岛等具有特殊用途或者特殊保护价值的海岛，实行特别保护。"
     methods := [.literal]
     conclusion := "第36条明列领海基点所在海岛、国防用途海岛与海洋自然保护区内的海岛三类特别保护对象。"
     scopeNote := "“等具有特殊用途或者特殊保护价值的海岛”属开放范围，须由依法划定或批准核实。" },
   [.territorialBaseline, .defenseUse, .marineNatureReserve]⟩

@[legal_model] def art36KindMapping : LegalModel.EnumerationMapping art36Kinds where
  entries :=
    [("领海基点所在海岛", [.territorialBaseline]),
     ("国防用途海岛", [.defenseUse]),
     ("海洋自然保护区内的海岛", [.marineNatureReserve])]

@[legal_model] def art36Model : LegalModel (Option SpecialPurposeIslandKind → FactStatus → FactStatus) :=
  ⟨{ source := art36Kinds.reading.source
     methods := [.literal]
     conclusion := "属明列三类特殊用途海岛之一即适用特别保护；非明列情形则依外部核定的特殊用途或特殊保护价值决定。"
     scopeNote := "仅判定第36条特别保护范围入口，具体行为限制分别见第37、38、39条。"
     externalFacts := ["海岛是否属明列三类之一，或是否被依法认定具有其他特殊用途/特殊保护价值。"] },
   fun listed otherSpecialValue =>
     match listed with
     | some _ => .established
     | none => otherSpecialValue⟩

theorem art36_listed_protected (k : Option SpecialPurposeIslandKind) (other : FactStatus) :
    (∀ kind, art36Model.expected (some kind) other = .established) ∧
    art36Model.expected none other = other ∧
    (art36Model.expected k other = .established ↔ k.isSome = true ∨ other = .established) := by
  refine ⟨fun _ => rfl, rfl, ?_⟩
  cases k <;> cases other <;> simp [art36Model]

/-- 第38条国防用途地形保护两类客体及第2款移交程序。 -/
@[legal_model, legal_non_action] inductive DefenseTopographyTarget where
  | defenseUninhabitedIsland
  | inhabitedDefenseZoneOrSurroundings
  deriving DecidableEq, Repr

@[legal_model] def art38Targets : LegalModel (List DefenseTopographyTarget) :=
  ⟨{ source := art32Dimensions.reading.source.atPosition (.ordinary 38) "1"
        "禁止破坏国防用途无居民海岛的自然地形、地貌和有居民海岛国防用途区域及其周边的地形、地貌。"
     methods := [.literal]
     conclusion := "第38条第1款并列禁止破坏国防用途无居民海岛自然地形地貌，以及有居民海岛国防用途区域及其周边的地形地貌。"
     scopeNote := "仅限地形地貌破坏禁令范围，与军事设施本体破坏（第22、52条）并列而不相互替代。" },
   [.defenseUninhabitedIsland, .inhabitedDefenseZoneOrSurroundings]⟩

@[legal_model] def art38TargetMapping : LegalModel.EnumerationMapping art38Targets where
  entries :=
    [("国防用途无居民海岛的自然地形、地貌", [.defenseUninhabitedIsland]),
     ("有居民海岛国防用途区域及其周边的地形、地貌", [.inhabitedDefenseZoneOrSurroundings])]

/-- 第38条第1—2款完整行为与第五章第45、48、52条衔接事实：
显式区分第45条限定之改变海岸线（改变自然保护区内海岛海岸线或填海围海改变海岸线）与填海连岛、
第48条无居民海岛严重地形改变、第52条破坏危害军事设施与损毁擅移公益设施（助航导航、测量、气象观测、海洋监测、地震监测等）。 -/
@[legal_model] structure Art38DefenseCase where
  target : DefenseTopographyTarget
  topographyDamaged : FactStatus
  severeTopographyChange : FactStatus
  /-- 第45条：改变自然保护区内海岛的海岸线，或填海、围海改变海岛海岸线。 -/
  art45CoastlineAltered : FactStatus
  /-- 第45条：进行填海连岛。 -/
  reclamationConnectingIsland : FactStatus
  /-- 第52条：破坏、危害设置在海岛的军事设施。 -/
  endangersMilitaryFacility : FactStatus
  /-- 第52条：损毁、擅自移动设置在海岛的助航导航、测量、气象观测、海洋监测和地震监测等公益设施。 -/
  damagesOrMovesPublicWelfareFacility : FactStatus
  nonDefenseUseOnUninhabited : FactStatus
  defenseUseTerminated : FactStatus
  militaryApprovalForHandover : FactStatus
  handedOverWithEcoDataToProvince : FactStatus
  deriving DecidableEq, Repr

/-- 第38条第1款地形破坏禁令与第2款非国防用途禁令/移交义务判定。 -/
@[legal_model] def art38Evaluation (c : Art38DefenseCase) : FactStatus × FactStatus × FactStatus :=
  let topoBreach := c.topographyDamaged
  let nonDefenseBreach :=
    match c.target with
    | .defenseUninhabitedIsland => c.nonDefenseUseOnUninhabited
    | .inhabitedDefenseZoneOrSurroundings => .negated
  let handoverCompliant :=
    match c.target with
    | .defenseUninhabitedIsland =>
      c.defenseUseTerminated.not.or (c.militaryApprovalForHandover.and c.handedOverWithEcoDataToProvince)
    | .inhabitedDefenseZoneOrSurroundings => .established
  (topoBreach, nonDefenseBreach, handoverCompliant)

@[legal_model] def art38Model : LegalModel (Art38DefenseCase → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art38Targets.reading.source
     supporting :=
       [⟨art32Dimensions.reading.source.atPosition (.ordinary 38) "2"
          "禁止将国防用途无居民海岛用于与国防无关的目的。国防用途终止时，经军事机关批准后，应当将海岛及其有关生态保护的资料等一并移交该海岛所在省、自治区、直辖市人民政府。",
          .relatedProvision, "第38条第2款非国防用途禁令与终止移交义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第1款对国防用途无居民海岛及有居民海岛国防用途区域均禁止破坏地形地貌；第2款对国防用途无居民海岛另禁非国防用途并设终止后经军事机关批准向省级政府移交海岛及生态资料的义务。"
     scopeNote := "仅判第38条行为规范，本法第五章罚则衔接见下方反隐藏边界对照模型。"
     externalFacts := ["地形破坏事实、第45条岸线/填海连岛事实、第52条军事与公益设施受损事实、非国防用途及终止移交记录。"] },
   art38Evaluation⟩

/-- 对照第五章第45、48、52条是否覆盖某起第38条第1款地形地貌破坏行为：
- 第45条仅覆盖改变自然保护区海岸线、填海围海改岸线，或者进行填海连岛；
- 第48条仅覆盖严重改变“无居民海岛”自然地形地貌；
- 第52条覆盖破坏、危害军事设施，或者损毁、擅自移动助航导航、测量、气象观测、海洋监测和地震监测等公益设施。 -/
@[legal_model] def chapter5PenaltyCoversArt38Topo (c : Art38DefenseCase) : FactStatus :=
  let art45Hit := c.art45CoastlineAltered.or c.reclamationConnectingIsland
  let art48Hit :=
    match c.target with
    | .defenseUninhabitedIsland => c.severeTopographyChange
    | .inhabitedDefenseZoneOrSurroundings => .negated
  let art52Hit := c.endangersMilitaryFacility.or c.damagesOrMovesPublicWelfareFacility
  (art45Hit.or art48Hit).or art52Hit

@[legal_model] def art38Chapter5BridgeModel : LegalModel (Art38DefenseCase → FactStatus) :=
  ⟨{ source := art38Targets.reading.source
     supporting :=
       [⟨art32Dimensions.reading.source.atPosition (.ordinary 45) "1"
          "违反本法规定，改变自然保护区内海岛的海岸线，填海、围海改变海岛海岸线，或者进行填海连岛的，依照《中华人民共和国海域使用管理法》的规定处罚。",
          .relatedProvision, "第45条仅覆盖自然保护区岸线改变、填海围海改岸线或填海连岛。"⟩,
        ⟨art32Dimensions.reading.source.atPosition (.ordinary 48) "1"
          "违反本法规定，进行严重改变无居民海岛自然地形、地貌的活动的，由县级以上人民政府海洋主管部门责令停止违法行为，处以五万元以上五十万元以下的罚款。",
          .relatedProvision, "第48条将适用客体限定为无居民海岛且要求达到“严重改变”。"⟩,
        ⟨art32Dimensions.reading.source.atPosition (.ordinary 52) "1"
          "破坏、危害设置在海岛的军事设施，或者损毁、擅自移动设置在海岛的助航导航、测量、气象观测、海洋监测和地震监测等公益设施的，依照有关法律、行政法规的规定处罚。",
          .relatedProvision, "第52条同时覆盖军事设施（破坏、危害）及公益设施（损毁、擅自移动）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "破坏有居民海岛国防用途区域及其周边地形地貌，仅在未触及第45条岸线改变或填海连岛、未破坏危害军事设施且未损毁擅移公益设施（如测量设施）时，落空于第45、48、52条本法罚则；若同时损毁测量等公益设施或危害军事设施或填海连岛，则立即触发对应转致条款。国防用途无居民海岛非严重地形破坏同理。"
     scopeNote := "仅证纯地形破坏（排除第45条岸线/填海连岛及第52条军事与公益设施受损）在本法第五章下的罚则缺位，不排除《军事设施保护法》或刑法、治安管理处罚法等外部特别法追责，留待法学复核定性。" },
   chapter5PenaltyCoversArt38Topo⟩

/-- 反隐藏缺口及公益设施/填海连岛对照定理（对应全国审计线索 `f97d916ac935`）：
1. 有居民海岛国防用途区域纯挖毁山体改变地形地貌，未触第45条改岸或填海连岛、未危害军事设施且未损毁测量等公益设施时，
   触发第38条第1款禁令且第45、48、52条均未命中（`.negated`）；
2. 仅将同时损毁岛上依法设置的非军事测量等公益设施由 `.negated` 改为 `.established`，合并桥接入口立即转为 `.established`（与独立第52条一致）；
3. 全称锁定 `art38Chapter5BridgeModel` 全部输入组合。 -/
theorem art38_inhabited_defense_zone_topography_gap (sev nonDef term mil hand : FactStatus) :
    let pureTopo : Art38DefenseCase :=
      ⟨.inhabitedDefenseZoneOrSurroundings, .established, sev,
       .negated, .negated, .negated, .negated, nonDef, term, mil, hand⟩
    let withSurveyingFacility : Art38DefenseCase :=
      { pureTopo with damagesOrMovesPublicWelfareFacility := .established }
    let withReclamation : Art38DefenseCase :=
      { pureTopo with reclamationConnectingIsland := .established }
    (art38Model.expected pureTopo).1 = .established ∧
    art38Chapter5BridgeModel.expected pureTopo = .negated ∧
    art38Chapter5BridgeModel.expected withSurveyingFacility = .established ∧
    art38Chapter5BridgeModel.expected withReclamation = .established ∧
    (∀ c : Art38DefenseCase,
      art38Chapter5BridgeModel.expected c = .established ↔
        c.art45CoastlineAltered = .established ∨
        c.reclamationConnectingIsland = .established ∨
        (c.target = .defenseUninhabitedIsland ∧ c.severeTopographyChange = .established) ∨
        c.endangersMilitaryFacility = .established ∨
        c.damagesOrMovesPublicWelfareFacility = .established) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro c
  rcases c with ⟨tgt, topo, sev, coast, recl, milF, pubF, nonD, termF, milA, handF⟩
  cases tgt <;> cases sev <;> cases coast <;> cases recl <;> cases milF <;> cases pubF <;>
    simp [art38Chapter5BridgeModel, chapter5PenaltyCoversArt38Topo, FactStatus.or]

/-- 延伸边界及公益设施对照定理：国防用途无居民海岛上发生非严重地形破坏（未达第48条“严重改变”门槛，
未触第45条改岸或填海连岛，未危害军事设施且未损毁公益设施）落空于第45、48、52条；
仅增加损毁测量等公益设施即转为 `.established`。 -/
theorem art38_uninhabited_nonsevere_topography_gap (nonDef term mil hand : FactStatus) :
    let pureTopo : Art38DefenseCase :=
      ⟨.defenseUninhabitedIsland, .established, .negated,
       .negated, .negated, .negated, .negated, nonDef, term, mil, hand⟩
    let withSurveyingFacility : Art38DefenseCase :=
      { pureTopo with damagesOrMovesPublicWelfareFacility := .established }
    (art38Model.expected pureTopo).1 = .established ∧
    art38Chapter5BridgeModel.expected pureTopo = .negated ∧
    art38Chapter5BridgeModel.expected withSurveyingFacility = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第39条：批准设立海洋自然保护区或者海洋特别保护区的三类有权主体。 -/
@[legal_model, legal_non_action] inductive ReserveApprover where
  | stateCouncil
  | stateCouncilDept
  | coastalProvincialGov
  | subProvincialOrgan
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非第39条明列的市县级及以下机关，用于刻画批准设立权限边界"] ReserveApprover.subProvincialOrgan

@[legal_model] def art39Approvers : LegalModel (List ReserveApprover) :=
  ⟨{ source := art32Dimensions.reading.source.atPosition (.ordinary 39) "1"
        "国务院、国务院有关部门和沿海省、自治区、直辖市人民政府，根据海岛自然资源、自然景观以及历史、人文遗迹保护的需要，对具有特殊保护价值的海岛及其周边海域，依法批准设立海洋自然保护区或者海洋特别保护区。"
     methods := [.literal]
     conclusion := "第39条授权国务院、国务院有关部门及沿海省、自治区、直辖市人民政府依法批准设立海洋自然保护区或海洋特别保护区。"
     scopeNote := "仅核设立批准主体层级，具体评审设立程序另依自然保护区与海洋特别保护区专门规范。" },
   [.stateCouncil, .stateCouncilDept, .coastalProvincialGov]⟩

@[legal_model] def art39ApproverMapping : LegalModel.EnumerationMapping art39Approvers where
  entries :=
    [("国务院", [.stateCouncil]),
     ("国务院有关部门", [.stateCouncilDept]),
     ("沿海省、自治区、直辖市人民政府", [.coastalProvincialGov])]

@[legal_model, legal_organization_use] def art39ApproverRefs : OrganizationReferences art39ApproverMapping :=
  ⟨fun | .stateCouncil => some (.organization stateCouncilOrgId) | _ => none⟩

@[legal_model] def art39Model : LegalModel (ReserveApprover → FactStatus → FactStatus) :=
  ⟨{ source := art39Approvers.reading.source
     methods := [.literal]
     conclusion := "须由三类法定批准机关之一针对具有特殊保护价值的海岛及其周边海域作出设立批准。"
     scopeNote := "市县级机关无权直接批准设立。"
     externalFacts := ["海岛及其周边海域是否具有特殊保护价值及保护需要。"] },
   fun approver specialValue =>
     if art39Approvers.expected.contains approver then specialValue else .negated⟩

theorem art39_approver_iff (a : ReserveApprover) (v : FactStatus) :
    art39Model.expected a v = .established ↔
      (a = .stateCouncil ∨ a = .stateCouncilDept ∨ a = .coastalProvincialGov) ∧ v = .established := by
  cases a <;> cases v <;> decide

/-! ## 第三部分：监督检查分工、亮证义务及第42×54条“阻碍检查”缺口证明（第40—43、54条） -/

/-- 第40条：县级以上人民政府有关部门对有居民海岛保护和开发建设的监督检查。 -/
@[legal_model] def art40SupervisionModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art32Dimensions.reading.source.atPosition (.ordinary 40) "1"
        "县级以上人民政府有关部门应当依法对有居民海岛保护和开发、建设进行监督检查。"
     methods := [.literal]
     conclusion := "县级以上人民政府有关部门对有居民海岛保护与开发建设负有依法监督检查职责。"
     scopeNote := "限有居民海岛，无居民海岛监管主体见第41条。"
     externalFacts := ["是否属县级以上人民政府有关部门、检查对象是否属有居民海岛保护或开发建设。"] },
   fun countyPlusDept inhabitedTarget => countyPlusDept.and inhabitedTarget⟩

theorem art40_supervision_iff (d t : FactStatus) :
    art40SupervisionModel.expected d t = .established ↔ d = .established ∧ t = .established :=
  FactStatus.and_eq_established_iff d t

/-- 第41条：海洋主管部门及其海监机构对无居民海岛及海岛周边海域生态系统的监督检查分工。 -/
@[legal_model, legal_non_action] inductive Art41InspectorKind where
  | marineDepartment
  | marineSurveillanceAgency
  deriving DecidableEq, Repr

@[legal_model] def art41Inspectors : LegalModel (List Art41InspectorKind) :=
  ⟨{ source := art32Dimensions.reading.source.atPosition (.ordinary 41) "2"
        "海洋主管部门及其海监机构依法对海岛周边海域生态系统保护情况进行监督检查。"
     supporting :=
       [⟨art32Dimensions.reading.source.atPosition (.ordinary 41) "1"
          "海洋主管部门应当依法对无居民海岛保护和合理利用情况进行监督检查。",
          .relatedProvision, "第41条第1款海洋主管部门对无居民海岛监督检查。"⟩]
     methods := [.literal]
     conclusion := "第41条第2款明列海洋主管部门及其海监机构监督检查海岛周边海域生态系统保护；第1款规定海洋主管部门监督检查无居民海岛。"
     scopeNote := "机构改革后海监执法职责划转海警等情形须结合现行机构职能配置外核，本模型忠实反映2009年法条原文。" },
   [.marineDepartment, .marineSurveillanceAgency]⟩

@[legal_model] def art41InspectorMapping : LegalModel.EnumerationMapping art41Inspectors where
  entries :=
    [("海洋主管部门", [.marineDepartment]),
     ("海监机构", [.marineSurveillanceAgency])]

@[legal_model] def art41Model : LegalModel (Art41InspectorKind → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art41Inspectors.reading.source
     supporting := art41Inspectors.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "海洋主管部门可同时对无居民海岛与周边海域生态实施监督检查；海监机构在第41条文义下聚焦海岛周边海域生态系统保护。"
     scopeNote := "仅反映第41条两款分工文义。"
     externalFacts := ["检查对象是否属无居民海岛、是否属海岛周边海域生态系统。"] },
   fun insp uninhabitedIsland surroundingSea =>
     match insp with
     | .marineDepartment => uninhabitedIsland.or surroundingSea
     | .marineSurveillanceAgency => surroundingSea⟩

theorem art41_division_iff (u s : FactStatus) :
    (art41Model.expected .marineDepartment u s = .established ↔ u = .established ∨ s = .established) ∧
    (art41Model.expected .marineSurveillanceAgency u s = .established ↔ s = .established) := by
  constructor
  · cases u <;> cases s <;> decide
  · rfl

/-- 第42条第2款被检查方行为事实与第54条罚则对照。 -/
@[legal_model] structure InspectionResponse where
  inspectorShowedValidId : FactStatus
  refusedInspection : FactStatus
  obstructedInspection : FactStatus
  falsifiedInfo : FactStatus
  withheldDocuments : FactStatus
  deriving DecidableEq, Repr

/-- 第42条第2款：执法人员出示有效执法证件前提下，被检查方是否违反配合/如实反映/提供资料/不得拒绝或阻碍检查义务。 -/
@[legal_model] def art42DutyBreached (r : InspectionResponse) : FactStatus :=
  r.inspectorShowedValidId.and
    (((r.refusedInspection.or r.obstructedInspection).or r.falsifiedInfo).or r.withheldDocuments)

@[legal_model] def art42Model : LegalModel (InspectionResponse → FactStatus) :=
  ⟨{ source := art32Dimensions.reading.source.atPosition (.ordinary 42) "2"
        "检查人员在履行检查职责时，应当出示有效的执法证件。有关单位和个人对检查工作应当予以配合，如实反映情况，提供有关文件和资料等；不得拒绝或者阻碍检查工作。"
     supporting :=
       [⟨art32Dimensions.reading.source.atPosition (.ordinary 42) "1"
          "海洋主管部门依法履行监督检查职责，有权要求被检查单位和个人就海岛利用的有关问题作出说明，提供海岛利用的有关文件和资料；有权进入被检查单位和个人所利用的海岛实施现场检查。",
          .relatedProvision, "第42条第1款现场检查与调取资料权限。"⟩]
     methods := [.literal, .systematic]
     conclusion := "检查人员出示有效执法证件后，被检查方拒绝、阻碍检查、不如实反映情况或不提供资料任一成立即违反第42条第2款义务。"
     scopeNote := "未出示有效执法证件时，相对人拒绝配合之违法性不依本模型推定成立。"
     externalFacts := ["检查人员是否出示有效执法证件，以及被检查方有无拒绝、阻碍、弄虚作假或不提供资料行为。"] },
   art42DutyBreached⟩

/-- 第54条明列的三项可处罚违法情形（不含“阻碍”）。 -/
@[legal_model, legal_non_action] inductive Art54ListedGround where
  | refuseInspection
  | falsifyDuringInspection
  | withholdDocuments
  deriving DecidableEq, Repr

@[legal_model] def art54Grounds : LegalModel (List Art54ListedGround) :=
  ⟨{ source := art32Dimensions.reading.source.atPosition (.ordinary 54) "1"
        "违反本法规定，拒绝海洋主管部门监督检查，在接受监督检查时弄虚作假，或者不提供有关文件和资料的，由县级以上人民政府海洋主管部门责令改正，可以处二万元以下的罚款。"
     methods := [.literal]
     conclusion := "第54条仅列举拒绝监督检查、弄虚作假、不提供有关文件和资料三项可罚行为，未明列第42条第2款中的“阻碍检查”。"
     scopeNote := "仅反映第54条字面列举，与第42条之对照及竞争解释见下方模型。" },
   [.refuseInspection, .falsifyDuringInspection, .withholdDocuments]⟩

@[legal_model] def art54GroundMapping : LegalModel.EnumerationMapping art54Grounds where
  entries :=
    [("拒绝海洋主管部门监督检查", [.refuseInspection]),
     ("在接受监督检查时弄虚作假", [.falsifyDuringInspection]),
     ("不提供有关文件和资料", [.withholdDocuments])]

/-- 第54条字面触发（严格文义读法）：仅覆盖拒绝、弄虚作假、不提供资料，不包含单纯物理“阻碍”。 -/
@[legal_model] def art54LiteralTrigger (r : InspectionResponse) : FactStatus :=
  r.inspectorShowedValidId.and ((r.refusedInspection.or r.falsifiedInfo).or r.withheldDocuments)

/-- 第54条扩张涵摄读法（竞争解释）：实务将“阻碍检查工作”涵摄进“拒绝监督检查”。 -/
@[legal_model] def art54SubsumptiveTrigger (r : InspectionResponse) : FactStatus :=
  art42DutyBreached r

/-- 第54条罚款合法区间（单位：整数分，1元 = 100分）：“可以处二万元以下的罚款”允许 0 分至 2,000,000 分。 -/
@[legal_model] def art54FineAdmissibleFen (fineFen : Nat) : Bool :=
  decide (fineFen ≤ 2_000_000)

@[legal_model] def art54LiteralModel : LegalModel (InspectionResponse → Nat → FactStatus × Bool) :=
  ⟨{ source := art54Grounds.reading.source
     supporting := [⟨art42Model.reading.source, .relatedProvision, "对照第42条第2款“拒绝或者阻碍”并列义务。"⟩]
     methods := [.literal]
     conclusion := "按第54条严格文义，仅拒绝、弄虚作假、不提供资料三项触发责令改正与0至2000000分裁量罚款；单纯阻碍检查未落入本条明文。"
     scopeNote := "未否定阻碍依法执行职务可另按行为发生时点核对《治安管理处罚法》（2025-06-27修订、自2026-01-01施行的现行文本见第61条第1款第2项及第144条；2025-12-31及以前历史案件对照旧版第50条），但不预断个案受罚；两种读法分歧交由法学复核。"
     assumptions := ["金额以整数分（Nat）表示，“可以处二万元以下”包含0分与2000000分。"] },
   fun r fineFen => (art54LiteralTrigger r, art54FineAdmissibleFen fineFen)⟩

@[legal_model] def art54SubsumptiveModel : LegalModel (InspectionResponse → FactStatus) :=
  ⟨{ source := art54Grounds.reading.source
     supporting := [⟨art42Model.reading.source, .relatedProvision, "体系解释下将阻碍检查视为以行为拒绝监督检查。"⟩]
     methods := [.systematic, .purposive]
     conclusion := "体系/目的解释候选：将第42条第2款“阻碍检查工作”涵摄为第54条“拒绝海洋主管部门监督检查”之表现形式。"
     scopeNote := "属竞争解释候选，尚未获有权解释确认；与行政处罚法定原则之张力交由法学复核。" },
   art54SubsumptiveTrigger⟩

/-- 反隐藏缺口与多解释分歧定理（对应全国审计线索 `1ba9bc295722`）：
企业用车辆堵住码头阻碍执法人员登岛检查（出示证件、未口头拒绝、未弄虚作假、未拒交资料），
1. 明确违反第42条第2款；
2. 在第54条严格文义下不触发第54条罚款（`negated`）；
3. 严格文义读法与涵摄读法在此具体场景下严格分歧（`Interpretation.DisagreeOn`）。 -/
theorem art42_art54_obstruction_gap_and_divergence :
    let blockade : InspectionResponse :=
      ⟨.established, .negated, .established, .negated, .negated⟩
    art42Model.expected blockade = .established ∧
    (art54LiteralModel.expected blockade 1_000_000).1 = .negated ∧
    art54SubsumptiveModel.expected blockade = .established ∧
    Interpretation.DisagreeOn (fun _ : InspectionResponse => True)
      (fun r => (art54LiteralModel.expected r 1_000_000).1 = .established)
      (fun r => art54SubsumptiveModel.expected r = .established) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  refine ⟨⟨.established, .negated, .established, .negated, .negated⟩, trivial, Or.inr ⟨rfl, by decide⟩⟩

theorem art54_fine_boundary_iff (n : Nat) :
    (art54LiteralModel.expected ⟨.established, .established, .negated, .negated, .negated⟩ n).2 = true ↔
      n ≤ 2_000_000 := by
  simp [art54LiteralModel, art54FineAdmissibleFen]

/-- 第43条：检查人员发现国家机关工作人员违法应予处分时的处分建议移送机关。 -/
@[legal_model, legal_non_action] inductive DisciplineSuggestionTarget where
  | appointingOrRemovingOrgan
  | supervisoryOrgan
  deriving DecidableEq, Repr

@[legal_model] def art43Targets : LegalModel (List DisciplineSuggestionTarget) :=
  ⟨{ source := art32Dimensions.reading.source.atPosition (.ordinary 43) "1"
        "检查人员必须忠于职守、秉公执法、清正廉洁、文明服务，并依法接受监督。在依法查处违反本法规定的行为时，发现国家机关工作人员有违法行为应当给予处分的，应当向其任免机关或者监察机关提出处分建议。"
     methods := [.literal]
     conclusion := "第43条明列任免机关与监察机关两类接收处分建议的机关。"
     scopeNote := "监察法实施后监察机关指各级监察委员会，本模型保留原条文“监察机关”称谓并关联宪法监察机关类别。" },
   [.appointingOrRemovingOrgan, .supervisoryOrgan]⟩

@[legal_model] def art43TargetMapping : LegalModel.EnumerationMapping art43Targets where
  entries :=
    [("任免机关", [.appointingOrRemovingOrgan]),
     ("监察机关", [.supervisoryOrgan])]

@[legal_model, legal_organization_use] def art43TargetRefs : OrganizationReferences art43TargetMapping :=
  ⟨fun | .supervisoryOrgan => some (.organizationType supervisionType) | .appointingOrRemovingOrgan => none⟩

@[legal_model] def art43ReferralModel :
    LegalModel (FactStatus → FactStatus → DisciplineSuggestionTarget → FactStatus) :=
  ⟨{ source := art43Targets.reading.source
     methods := [.literal]
     conclusion := "查处违法时发现国家机关工作人员存在应予处分之违法行为，向任免机关或监察机关提出处分建议均符合第43条义务。"
     scopeNote := "对象限于国家机关工作人员。"
     externalFacts := ["违法者是否为国家机关工作人员、是否达到应当给予处分的违法情形。"] },
   fun isStateFunctionary warrantsDiscipline _ => isStateFunctionary.and warrantsDiscipline⟩

theorem art43_referral_iff (s w : FactStatus) (t : DisciplineSuggestionTarget) :
    art43ReferralModel.expected s w t = .established ↔ s = .established ∧ w = .established :=
  FactStatus.and_eq_established_iff s w

/-! ## 第四部分：监管失职、跨法转致与第6条名称标志罚则空白（第44、46、49、51—52、55条） -/

/-- 第44条：监管部门不查处或不履职的责令改正与处分触发。 -/
@[legal_model] def art44OfficialDefaultModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art32Dimensions.reading.source.atPosition (.ordinary 44) "1"
        "海洋主管部门或者其他对海岛保护负有监督管理职责的部门，发现违法行为或者接到对违法行为的举报后不依法予以查处，或者有其他未依照本法规定履行职责的行为的，由本级人民政府或者上一级人民政府有关主管部门责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "发现违法未查处、接举报未查处或其他未依法履职任一成立，即触发由本级政府或上级主管部门责令改正及处分责任。"
     scopeNote := "仅判第44条责任触发条件，不细化具体处分档次。"
     externalFacts := ["发现违法不查处、接举报不查处、其他未依法履职三项事实。"] },
   fun ignoredObserved ignoredReport otherNonPerformance =>
     (ignoredObserved.or ignoredReport).or otherNonPerformance⟩

theorem art44_default_iff (o r n : FactStatus) :
    art44OfficialDefaultModel.expected o r n = .established ↔
      o = .established ∨ r = .established ∨ n = .established := by
  change (o.or r).or n = .established ↔ _
  cases o <;> cases r <;> cases n <;> decide

/-- 第46条：采挖破坏珊瑚/珊瑚礁或砍伐周边海域红树林转致《海洋环境保护法》——兼刻2026-08-15废止时间边界。 -/
@[legal_model] structure Art46RedirectStatus where
  offenseTriggered : FactStatus
  citedStatuteStillInForce : Bool
  deriving DecidableEq, Repr

@[legal_model] def art46CoralMangroveModel :
    LegalModel (FactStatus → FactStatus → Day → Art46RedirectStatus) :=
  ⟨{ source := art32Dimensions.reading.source.atPosition (.ordinary 46) "1"
        "违反本法规定，采挖、破坏珊瑚、珊瑚礁，或者砍伐海岛周边海域红树林的，依照《中华人民共和国海洋环境保护法》的规定处罚。"
     methods := [.literal, .systematic]
     conclusion := "采挖破坏珊瑚/珊瑚礁或砍伐周边海域红树林任一成立即触发第46条转致；所援引《海洋环境保护法》于2026-08-15随《生态环境法典》第1242条施行而废止，自该日起形成跨法过时引用。"
     scopeNote := "2026-08-15前转致目标法有效；2026-08-15及以后实务须承接《生态环境法典》相应罚则，本模型如实标记时间分界（对应全国扫描 c5b66ad2497d）。"
     assumptions := ["日期采用 YYYYMMDD 整数；20260815 为《生态环境法典》第1242条废止《海洋环境保护法》之生效日。"]
     externalFacts := ["是否存在采挖破坏珊瑚/珊瑚礁或砍伐周边海域红树林之违法行为及行为适用日期。"] },
   fun coralDamaged mangroveFelled queryDay =>
     ⟨coralDamaged.or mangroveFelled, decide (queryDay < 20260815)⟩⟩

theorem art46_coral_mangrove_and_repeal_boundary (c m : FactStatus) (d : Day) :
    ((art46CoralMangroveModel.expected c m d).offenseTriggered = .established ↔
      c = .established ∨ m = .established) ∧
    ((art46CoralMangroveModel.expected c m d).citedStatuteStillInForce = true ↔ d < 20260815) := by
  constructor
  · change c.or m = .established ↔ _
    cases c <;> cases m <;> decide
  · simp [art46CoralMangroveModel]

/-- 第49条：在海岛及其周边海域违法排放污染物的跨法处罚转致。 -/
@[legal_model] def art49PollutionModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art32Dimensions.reading.source.atPosition (.ordinary 49) "1"
        "在海岛及其周边海域违法排放污染物的，依照有关环境保护法律的规定处罚。"
     methods := [.literal]
     conclusion := "发生在海岛或其周边海域的违法排放污染物行为，转致有关环境保护法律处罚。"
     scopeNote := "仅覆盖“违法排放污染物”，第35条旅游岛周边海域生产性养殖不当然落入本条。"
     externalFacts := ["行为是否位于海岛或其周边海域、是否构成违法排放污染物。"] },
   fun inIslandOrSea unlawfulDischarge => inIslandOrSea.and unlawfulDischarge⟩

theorem art49_pollution_iff (loc d : FactStatus) :
    art49PollutionModel.expected loc d = .established ↔ loc = .established ∧ d = .established :=
  FactStatus.and_eq_established_iff loc d

/-- 第51、52条与第6条第3款对照：三类受保护标志与设施对象。 -/
@[legal_model, legal_non_action] inductive ProtectedSignOrFacility where
  | islandNameSignArt6
  | territorialBaselineMarkerArt51
  | militaryOrPublicFacilityArt52
  deriving DecidableEq, Repr

@[legal_model] def signAndFacilityKinds : LegalModel (List ProtectedSignOrFacility) :=
  ⟨{ source := art32Dimensions.reading.source.atPosition (.ordinary 51) "1"
        "损毁或者擅自移动领海基点标志的，依法给予治安管理处罚。"
     supporting :=
       [⟨art32Dimensions.reading.source.atPosition (.ordinary 6) "3"
          "禁止损毁或者擅自移动海岛名称标志。",
          .relatedProvision, "第6条第3款海岛名称标志禁令。"⟩,
        ⟨art32Dimensions.reading.source.atPosition (.ordinary 52) "1"
          "破坏、危害设置在海岛的军事设施，或者损毁、擅自移动设置在海岛的助航导航、测量、气象观测、海洋监测和地震监测等公益设施的，依照有关法律、行政法规的规定处罚。",
          .relatedProvision, "第52条军事设施与五类公益设施罚则转致。"⟩]
     methods := [.literal, .systematic]
     conclusion := "海岛名称标志（第6条第3款）、领海基点标志（第51条）与军事/五类公益设施（第52条）分属三类受保护对象。"
     scopeNote := "用于精确对照第五章第51、52条罚则对三类对象的覆盖边界。" },
   [.islandNameSignArt6, .territorialBaselineMarkerArt51, .militaryOrPublicFacilityArt52]⟩

@[legal_model] def signFacilityMapping : LegalModel.EnumerationMapping signAndFacilityKinds where
  entries :=
    [("海岛名称标志", [.islandNameSignArt6]),
     ("领海基点标志", [.territorialBaselineMarkerArt51]),
     ("军事设施", [.militaryOrPublicFacilityArt52])]

/-- 第51条：仅对损毁或擅自移动领海基点标志设定治安管理处罚转致。 -/
@[legal_model] def art51Model : LegalModel (ProtectedSignOrFacility → FactStatus → FactStatus) :=
  ⟨{ source := signAndFacilityKinds.reading.source
     methods := [.literal]
     conclusion := "仅领海基点标志被损毁或擅自移动时触发第51条治安管理处罚转致。"
     scopeNote := "不包含海岛名称标志。"
     externalFacts := ["是否实施损毁或擅自移动行为。"] },
   fun obj act =>
     match obj with
     | .territorialBaselineMarkerArt51 => act
     | .islandNameSignArt6 | .militaryOrPublicFacilityArt52 => .negated⟩

/-- 第52条：仅对破坏危害军事设施或损毁擅自移动五类公益设施设定相关法律、行政法规处罚转致。 -/
@[legal_model] def art52Model : LegalModel (ProtectedSignOrFacility → FactStatus → FactStatus) :=
  ⟨{ source := art32Dimensions.reading.source.atPosition (.ordinary 52) "1"
        "破坏、危害设置在海岛的军事设施，或者损毁、擅自移动设置在海岛的助航导航、测量、气象观测、海洋监测和地震监测等公益设施的，依照有关法律、行政法规的规定处罚。"
     methods := [.literal]
     conclusion := "仅军事设施或五类公益设施受损/被擅自移动时触发第52条转致。"
     scopeNote := "不包含海岛名称标志。"
     externalFacts := ["是否实施破坏、危害、损毁或擅自移动行为。"] },
   fun obj act =>
     match obj with
     | .militaryOrPublicFacilityArt52 => act
     | .islandNameSignArt6 | .territorialBaselineMarkerArt51 => .negated⟩

theorem art51_baseline_marker_iff (obj : ProtectedSignOrFacility) (act : FactStatus) :
    art51Model.expected obj act = .established ↔
      obj = .territorialBaselineMarkerArt51 ∧ act = .established := by
  cases obj <;> cases act <;> decide

theorem art52_military_public_facility_iff (obj : ProtectedSignOrFacility) (act : FactStatus) :
    art52Model.expected obj act = .established ↔
      obj = .militaryOrPublicFacilityArt52 ∧ act = .established := by
  cases obj <;> cases act <;> decide

/-- 新发现反隐藏不对称定理：损毁或擅自移动海岛名称标志明确违反第6条第3款禁令，
但在《海岛保护法》第五章第51条与第52条下均无对应罚则转致（外部治安管理处罚法或地名管理条例衔接交法学复核）。 -/
theorem art6_name_sign_chapter5_gap (f : IslandNameSignFacts)
    (h : f.damagedSign = .established ∨ f.movedSignUnauthorized = .established) :
    (art6Model.expected f).signBanViolated = .established ∧
    art51Model.expected .islandNameSignArt6 .established = .negated ∧
    art52Model.expected .islandNameSignArt6 .established = .negated := by
  exact ⟨(art6_sign_ban_iff f).mpr h, rfl, rfl⟩

/-- 第55条：刑事责任（第1款）与生态破坏民事责任（第2款）双轨衔接。 -/
@[legal_model] def art55Model : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art32Dimensions.reading.source.atPosition (.ordinary 55) "1"
        "违反本法规定，构成犯罪的，依法追究刑事责任。"
     supporting :=
       [⟨art32Dimensions.reading.source.atPosition (.ordinary 55) "2"
          "造成海岛及其周边海域生态系统破坏的，依法承担民事责任。",
          .relatedProvision, "第55条第2款生态破坏民事责任。"⟩]
     methods := [.literal]
     conclusion := "违反本法且构成犯罪追究刑事责任；造成海岛及其周边海域生态系统破坏则依法承担民事责任，二者相互独立。"
     scopeNote := "不以行政处罚或犯罪成立为民事生态修复/赔偿责任的前置条件。"
     externalFacts := ["是否违反本法、是否构成犯罪、是否造成海岛及其周边海域生态系统破坏。"] },
   fun violatedLaw constitutesCrime causedEcoDestruction =>
     (violatedLaw.and constitutesCrime, causedEcoDestruction)⟩

theorem art55_criminal_and_civil_iff (v cr ec : FactStatus) :
    ((art55Model.expected v cr ec).1 = .established ↔ v = .established ∧ cr = .established) ∧
    ((art55Model.expected v cr ec).2 = .established ↔ ec = .established) :=
  ⟨FactStatus.and_eq_established_iff v cr, Iff.rfl⟩

/-! ## 匿名边界与临界值回归 -/

example :
    (art54LiteralModel.expected ⟨.established, .established, .negated, .negated, .negated⟩ 0).2 = true ∧
    (art54LiteralModel.expected ⟨.established, .established, .negated, .negated, .negated⟩ 2_000_000).2 = true ∧
    (art54LiteralModel.expected ⟨.established, .established, .negated, .negated, .negated⟩ 2_000_001).2 = false ∧
    (art46CoralMangroveModel.expected .established .negated 20260814).citedStatuteStillInForce = true ∧
    (art46CoralMangroveModel.expected .established .negated 20260815).citedStatuteStillInForce = false := by
  decide

end CnLaw.Semantics.Ecology.IslandProtection.IslandSpecialProtectionAndLiability
