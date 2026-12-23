import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Social.MinorsProtectionLaw.GeneralProvisions
import CnLaw.Semantics.Social.MinorsProtectionLaw.FamilyProtection
import CnLaw.Semantics.Social.MinorsProtectionLaw.SchoolProtection
import CnLaw.Semantics.Social.MinorsProtectionLaw.SocialProtection
import CnLaw.Semantics.Social.MinorsProtectionLaw.NetworkProtection
import CnLaw.Semantics.Social.MinorsProtectionLaw.GovernmentProtection
import CnLaw.Semantics.Social.MinorsProtectionLaw.JudicialProtection
import CnLaw.Semantics.Social.MinorsProtectionLaw.LegalLiability

/-!
# 《中华人民共和国未成年人保护法》反例证明、算术断崖、衔接缺口与多解释分歧

本模块依据 `AGENTS.md` 第一条第 2–3 款（证据分层、三类规范现象诚实区分与反隐藏冲突铁律），
基于前序各章纯内核 `@[legal_model]` 规则，严格证明本法 2024-04-26 现行文本中发现的八组
边界现象与结构张力（所有未经人工法学复核确认的新线索均标记为待复核候选）：

1. **第 121 条与第 127 条 100 万元违法所得 10 倍算术断崖与比例倒挂**：
   违法所得增加 `1 分`（`999,999.99 元` → `1,000,000.00 元`），法定罚款下限与上限同时跳涨
   **整整 10 倍**（下限 `+900,000 元`，上限 `+9,000,000 元`）；且在 `(100,000 元, 1,000,000 元)`
   区间内法定最低罚款低于违法所得本身（最低罚款与违法所得倒挂）。
2. **第 119 条学校罚则漏列第 40 条（性侵害/性骚扰不得隐瞒报告）的衔接不对称**：
   学生欺凌（第 39 条）直接进入第 119 条责令改正，而性侵害/性骚扰隐瞒（第 40 条）未列入第 119 条，
   经第 11 条第 2 款转入第 117 条时须额外以“造成严重后果”为处分前提。
3. **第 117 条强制报告处分与第 122 条住宿报告罚款的执法工具不对称**：
   同属法定侵害发现报告义务，住宿经营者违背第 57 条适用第 122 条 1 万–10 万元罚款与停业吊销，
   而民办密切接触单位（第 130 条第 1 项）违背第 11 条第 2 款仅在第 117 条面对无罚款、无吊销的“处分”。
4. **第 127 条漏列第 69、78 条及配套行政法规《未成年人网络保护条例》填补对照**：
   本法第 127 条仅列举第 72–77、80 条，漏列第 69 条与第 78 条；经核查 2024-01-01 施行的
   《未成年人网络保护条例》第 51 条与第 53 条已在行政法规层级补齐罚则依据。
5. **第 17 条第 7 项与第 58 条游艺娱乐场所法定节假日例外的多解释分歧（`Interpretation.DisagreeOn`）**：
   国家法定节假日允许未成年人使用游艺娱乐场所电子游戏设备（第 58 条），与监护人不得放任进入
   “营业性娱乐场所”（第 17 条第 7 项）之间在文义解释与体系限缩解释下存在可证明分歧。
6. **2024-04-26 单条修正导致的第 9 条与第 81 条第 1 款机构措辞锚点漂移**。
7. **第 121、123、125、126 条档位端点重叠及“可以并处 / 并处”强制与裁量不对称**。
8. **全法四级年龄阈值阶梯（8 / 14 / 16 / 18 周岁）一致性证明**。
-/

namespace CnLaw.Semantics.Social.MinorsProtectionLaw.DefectAnalysis

open CnLaw CnLaw.Organization CnLaw.Interpretation
open CnLaw.Semantics.Social.MinorsProtectionLaw
open CnLaw.Semantics.Social.MinorsProtectionLaw.GeneralProvisions
open CnLaw.Semantics.Social.MinorsProtectionLaw.FamilyProtection
open CnLaw.Semantics.Social.MinorsProtectionLaw.SchoolProtection
open CnLaw.Semantics.Social.MinorsProtectionLaw.SocialProtection
open CnLaw.Semantics.Social.MinorsProtectionLaw.NetworkProtection
open CnLaw.Semantics.Social.MinorsProtectionLaw.GovernmentProtection
open CnLaw.Semantics.Social.MinorsProtectionLaw.JudicialProtection
open CnLaw.Semantics.Social.MinorsProtectionLaw.LegalLiability

/-! ## 发现一：第 121 条与第 127 条 100 万元违法所得 1 分钱 10 倍算术断崖 -/

/-- 第 121 条重档在违法所得 `999,999.99 元`（`99_999_999 分`）与 `1,000,000.00 元`
（`100_000_000 分`）之间仅差 1 分，法定罚款下限从 `100,000 元` 骤跃 10 倍至 `1,000,000 元`，
法定罚款上限从 `1,000,000 元` 骤跃 10 倍至 `10,000,000 元`。 -/
theorem art121_million_yuan_tenfold_cliff :
    ∃ lo hi : PenaltyBand,
      art121HarmfulPublicationPenalty.expected .established .established .negated 99999999 = some lo ∧
      art121HarmfulPublicationPenalty.expected .established .established .negated 100000000 = some hi ∧
      hi.fineMinFen = 10 * lo.fineMinFen ∧
      hi.fineMaxFen = 10 * lo.fineMaxFen ∧
      lo.fineMinFen < 99999999 ∧
      hi.fineMinFen = 100000000 := by
  refine ⟨⟨true, true, true, 10000000, 100000000, true, true, false, 0, 0⟩,
          ⟨true, true, true, 100000000, 1000000000, true, true, false, 0, 0⟩,
          rfl, rfl, rfl, rfl, by decide, rfl⟩

/-- 第 127 条网络保护罚则在初犯即触发完全相同的 100 万元 10 倍断崖：
违法所得增加 1 分（`99_999_999 → 100_000_000 分`），单位罚款下限与上限均跳涨 10 倍，
且在 `(10_000_000, 100_000_000)` 分区间内法定最低罚款严格小于违法所得。 -/
theorem art127_million_yuan_tenfold_cliff :
    let onlyArt75 : Art127CoveredArticle → FactStatus :=
      fun a => if a = .art75 then .established else .negated
    ∃ lo hi : PenaltyBand,
      art127NetworkViolationPenalty.expected onlyArt75 .negated .negated 99999999 = some lo ∧
      art127NetworkViolationPenalty.expected onlyArt75 .negated .negated 100000000 = some hi ∧
      hi.fineMinFen = 10 * lo.fineMinFen ∧
      hi.fineMaxFen = 10 * lo.fineMaxFen ∧
      lo.fineMinFen < 99999999 ∧
      hi.fineMinFen = 100000000 := by
  refine ⟨⟨true, true, true, 10000000, 100000000, true, false, false, 1000000, 10000000⟩,
          ⟨true, true, true, 100000000, 1000000000, true, false, false, 1000000, 10000000⟩,
          rfl, rfl, rfl, rfl, by decide, rfl⟩

/-- 全称刻画第 121 与 127 条最低罚款与违法所得倒挂区间：凡违法所得落在
`100,000.01 元 .. 999,999.99 元`（`10_000_001 .. 99_999_999 分`）内，法定最低罚款均严格低于违法所得。 -/
theorem art121_minimum_fine_below_illegal_gain (g : Nat)
    (hlo : 10000000 < g) (hhi : g < 100000000) :
    ∃ b : PenaltyBand,
      art121HarmfulPublicationPenalty.expected .established .established .negated g = some b ∧
      b.fineMinFen < g := by
  have hnot : ¬ (g ≥ 100000000) := by omega
  refine ⟨⟨true, true, true, 10000000, 100000000, true, true, false, 0, 0⟩, ?_, hlo⟩
  simp [art121HarmfulPublicationPenalty, FactStatus.or, hnot]

/-! ## 发现二：第 119 条学校罚则漏列第 40 条（性侵害隐瞒）的衔接不对称 -/

/-- 反例场景：学校隐瞒一起性侵害事件（违反第 40 条第 1 款）但尚未造成第 117 条要求的“严重后果”。
此时：（1）第 40 条违禁明确成立；（2）若未同时违反第 27、28、39 条，第 119 条返回 `none`
（无法触发责令改正），且第 117 条因尚未造成严重后果亦返回 `none`；
而相较之下，违反第 39 条（学生欺凌）即使未造成严重后果亦直接触发第 119 条责令改正。 -/
theorem art119_omits_art40_sexual_assault_linkage_asymmetry :
    let art40Case : SexualHarmPreventionInput :=
      ⟨.established, .established, .established, .established,
       .established, .negated, .negated⟩
    let noArt119Trigger : Art119CoveredArticle → FactStatus := fun _ => .negated
    let onlyArt39Trigger : Art119CoveredArticle → FactStatus :=
      fun a => if a = .art39 then .established else .negated
    (sexualAssaultPreventionAndReport.expected art40Case).2 = .established ∧
    art119SchoolViolationSanction.expected noArt119Trigger .negated .negated = none ∧
    art117MandatoryReportSanction.expected .established .negated = none ∧
    (art119SchoolViolationSanction.expected onlyArt39Trigger .negated .negated).isSome = true := by
  decide

/-! ## 发现三：第 117 条强制报告处分与第 122 条住宿报告罚款的执法工具不对称 -/

/-- 同属未履行法定侵害报告义务且造成严重后果：
- 住宿经营者违反第 57 条进入第 122 条：强制并处 `10,000–100,000 元` 罚款并可停业整顿或吊销证照；
- 民办密切接触单位违反第 11 条第 2 款进入第 117 条：法定罚款上限为 `0` 且无停业吊销证照措施，仅有依赖单位体制的“处分”。 -/
theorem art117_vs_art122_reporting_enforcement_asymmetry :
    ∃ b117 b122 : PenaltyBand,
      art117MandatoryReportSanction.expected .established .established = some b117 ∧
      art122VenueAlertAndLodgingPenalty.expected .established .negated .established = some b122 ∧
      b117.fineMaxFen = 0 ∧
      b117.suspendOrRevokeBusiness = false ∧
      b122.fineMinFen = 1000000 ∧
      b122.fineMaxFen = 10000000 ∧
      b122.suspendOrRevokeBusiness = true := by
  refine ⟨⟨false, false, false, 0, 0, false, false, true, 0, 0⟩,
          ⟨true, true, false, 1000000, 10000000, true, true, false, 0, 0⟩,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 发现四：第 127 条漏列第 69、78 条及配套《未成年人网络保护条例》填补对照 -/

/-- 配套行政法规《未成年人网络保护条例》第 53 条（自 2024-01-01 施行）对本法第 69 条第 2 款与第 78 条的罚则补齐模型。 -/
@[legal_model] def companionRegulationArt53Fill :
    LegalModel (FactStatus → FactStatus → FactStatus → Option PenaltyBand) :=
  ⟨{ source := ⟨⟨.pending "reg_minor_online_protection_2023" "未成年人网络保护条例",
                  "2024-01-01", ArticleId.ordinary 53, "1"⟩,
       "违反本条例第七条、第十九条第三款、第三十八条第二款规定的，由网信、新闻出版、电影、教育、电信、公安、民政、文化和旅游、市场监督管理、广播电视等部门依据各自职责责令改正；拒不改正或者情节严重的，处5万元以上50万元以下罚款，对直接负责的主管人员和其他直接责任人员处1万元以上10万元以下罚款。"⟩
     supporting := [
       ⟨protectiveSoftwareMandate.reading.source, .relatedProvision, "对应《未成年人保护法》第 69 条第 2 款智能终端保护软件或显著告知义务。"⟩,
       ⟨complaintReportingChannel.reading.source, .relatedProvision, "对应《未成年人保护法》第 78 条投诉举报渠道义务。"⟩]
     methods := [.systematic]
     conclusion := "《未成年人保护法》第 127 条未列举第 69、78 条，但国务院《未成年人网络保护条例》第 53 条已就对应义务补设责令改正及拒不改正或情节严重处 5 万–50 万元单位罚款与 1 万–10 万元个人罚款。"
     scopeNote := "说明下位行政法规已在 2024-01-01 后回应本法第 69、78 条的罚则空白，故本项应诚实定性为已由配套行政法规部分回应的解释/衔接空白，而不夸大为未填补的现行法律真空；加重要件为 `.undetermined` 且未被另一加重项确证覆盖时返回 `none`，不坍缩为一档。"
     externalFacts := ["是否违反对应第 69 条第 2 款或第 78 条义务、是否拒不改正或情节严重。"] },
   fun breachedArt69or78 refusedToRectify seriousCircumstance =>
     if breachedArt69or78 != .established then none
     else match refusedToRectify.or seriousCircumstance with
       | .established =>
         some ⟨true, false, false, 5000000, 50000000, true, false, false, 1000000, 10000000⟩
       | .negated =>
         some ⟨true, false, false, 0, 0, false, false, false, 0, 0⟩
       | .undetermined => none⟩

/-- 证明：单纯违反第 78 条（未建投诉举报渠道）在本法第 127 条下无直接命中（返回 `none`），
但在配套《未成年人网络保护条例》第 53 条下可触发责令改正及重档 5 万–50 万元罚款，且加重档事实未明时返回 `none` 不坍缩为一档。 -/
theorem art127_omits_art78_filled_by_2024_regulation :
    let noArt127Trigger : Art127CoveredArticle → FactStatus := fun _ => .negated
    complaintReportingChannel.expected .established .negated .established .established = .negated ∧
    art127NetworkViolationPenalty.expected noArt127Trigger .established .negated 0 = none ∧
    companionRegulationArt53Fill.expected .established .established .negated =
      some ⟨true, false, false, 5000000, 50000000, true, false, false, 1000000, 10000000⟩ ∧
    companionRegulationArt53Fill.expected .established .undetermined .negated = none := by
  decide

/-! ## 发现五：第 17 条第 7 项与第 58 条游艺娱乐场所法定节假日例外的多解释分歧 -/

/-- 游艺娱乐场所国家法定节假日准入与监护人放任禁令的竞争解释场景输入。 -/
@[legal_model] structure ArcadeHolidayScenario where
  isMinor : Bool
  venue : Art58VenueKind
  isNationalStatutoryHoliday : Bool
  guardianAllowedEntry : Bool

/-- 第 17 条第 7 项与第 58 条游艺娱乐场所法定节假日例外的竞争候选解释对。 -/
@[legal_model] structure ArcadeHolidayReadingPair where
  literal : Candidate ArcadeHolidayScenario
  systematic : Candidate ArcadeHolidayScenario

/-- 将第 17 条第 7 项文义解释（凡“营业性娱乐场所”均禁放任进入，含游艺娱乐场所）与
结合第 58 条的体系限缩解释（国家法定节假日游艺娱乐场所电子游戏设备不在禁止之列）并列建模。 -/
@[legal_model] def art17VsArt58HolidayCandidates :
    LegalModel ArcadeHolidayReadingPair :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 17) "1.7"
       "（七）放任未成年人进入营业性娱乐场所、酒吧、互联网上网服务营业场所等不适宜未成年人活动的场所；"
     supporting := [
       ⟨art58VenueKinds.reading.source, .relatedProvision,
        "第 58 条首句禁止周边设“营业性娱乐场所”，次句仅禁止进入“营业性歌舞娱乐场所”并对“游艺娱乐场所设置的电子游戏设备”明文规定“除国家法定节假日外”。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第 17 条第 7 项未区分歌舞娱乐与游艺娱乐，亦未写明第 58 条的国家法定节假日例外，导致在法定节假日允许未成年人进入游艺娱乐场所游玩电子游戏设备时，文义读法与体系限缩读法得出相反结论。"
     scopeNote := "两分支均属可接受的开放候选解释（`admissibleOpen`），不自行越权择一，留待法学复核定性。"
     externalFacts := ["未成年人身份、场所确属游艺娱乐场所电子游戏区、当日系国家法定节假日及监护人允许进入事实。"] },
   { literal :=
       { id := "art17_7_literal_all_commercial_entertainment"
         provisionId := "cn_06_005#art17.1.7"
         methods := [.literal]
         basis := ⟨.statutoryText, "中华人民共和国未成年人保护法", "第17条第7项", some 20210601, none,
                   "严格按第 17 条第 7 项字面，营业性娱乐场所（含游艺娱乐场所）无节假日例外。"⟩
         status := .admissibleOpen
         applies := fun s => s.isMinor = true
         holds := fun s => s.guardianAllowedEntry = true }
     systematic :=
       { id := "art17_7_systematic_harmonized_with_art58"
         provisionId := "cn_06_005#art17.1.7+art58"
         methods := [.systematic]
         basis := ⟨.statutoryText, "中华人民共和国未成年人保护法", "第17条第7项、第58条", some 20210601, none,
                   "结合第 58 条将监护人放任进入禁令与经营者禁入范围保持体系一致，国家法定节假日游艺娱乐场所电子游戏设备除外。"⟩
         status := .admissibleOpen
         applies := fun s => s.isMinor = true
         holds := fun s =>
           s.guardianAllowedEntry = true ∧
           unsuitableVenueAccessProhibited.expected s.venue
             (FactStatus.ofBool s.isMinor)
             (FactStatus.ofBool s.isNationalStatutoryHoliday) = .established } }⟩

/-- 严格证明：在国家法定节假日允许未成年人进入游艺娱乐场所游玩电子游戏设备的具体场景下，
第 58 条允许经营者提供服务，而第 17 条第 7 项的文义候选解释与体系限缩候选解释满足
`CnLaw.Interpretation.DisagreeOn`。 -/
theorem art17_item7_vs_art58_arcade_holiday_divergence :
    let literal := art17VsArt58HolidayCandidates.expected.literal.holds
    let systematic := art17VsArt58HolidayCandidates.expected.systematic.holds
    DisagreeOn (fun s => s.isMinor = true) literal systematic ∧
    unsuitableVenueAccessProhibited.expected .arcadeElectronicGames .established .established = .negated := by
  constructor
  · refine ⟨⟨true, .arcadeElectronicGames, true, true⟩, rfl, Or.inl ⟨rfl, ?_⟩⟩
    intro h
    have hcontra := h.2
    simp [unsuitableVenueAccessProhibited, checked, FactStatus.ofBool, FactStatus.not] at hcontra
  · decide

/-! ## 发现六：2024-04-26 单条修正导致的第 9 条与第 81 条第 1 款机构措辞锚点漂移 -/

/-- 证明 2024 年 4 月 26 日修正后：第 9 条已将协调统筹职责赋予“负责妇女儿童工作的机构”，
而第 81 条第 1 款仍以“承担未成年人保护协调机制具体工作的职能部门”为履职主体前提；
当个案仅确证前者而后者措辞锚点未明（`.undetermined`）时，第 9 条可输出确定结论，第 81 条第 1 款则陷入未决。 -/
theorem art9_vs_art81_amendment_anchor_drift :
    let art9In : CoordinationOrganInput :=
      ⟨.established, .established, .established, .established, .established, .established⟩
    let art81In : GovtWorkstationInput :=
      ⟨.undetermined, .established, .established, .established, .established⟩
    (womenChildrenOrganCoordination.expected art9In).1 = .established ∧
    (governmentInstitutionsAndWorkstations.expected art81In).1 = .undetermined := by
  decide

/-! ## 发现七：第 121、123、125、126 条端点重叠与强制/裁量不对称 -/

/-- 证明第 123、125、126 条三项结构特征：
1. 端点重叠：`50,000 元`（第 123、126 条）与 `100,000 元`（第 125 条）同时落入一档上限与二档下限；
2. 初犯力度倒挂：违反第 62 条入职查询义务（第 126 条一档）为强制“并处”（`fineMandatory = true`），
   而违反第 61 条招用童工禁令（第 125 条一档）却为裁量“可以并处”（`fineMandatory = false`）；
3. 重档力度差异：违反第 58–60 条烟酒刀具及不适宜场所（第 123 条二档）为裁量“可以并处”，
   而第 125、126 条二档均为强制“并处”。 -/
theorem art123_125_126_boundary_overlap_and_discretion_asymmetry :
    ∃ b123_1 b123_2 b125_1 b125_2 b126_1 b126_2 : PenaltyBand,
      art123UnsuitableVenueTobaccoKnifePenalty.expected .established .negated .negated = some b123_1 ∧
      art123UnsuitableVenueTobaccoKnifePenalty.expected .established .established .negated = some b123_2 ∧
      art125ChildLaborPenalty.expected .established .negated .negated = some b125_1 ∧
      art125ChildLaborPenalty.expected .established .established .negated = some b125_2 ∧
      art126CloseContactQueryPenalty.expected .established .negated .negated = some b126_1 ∧
      art126CloseContactQueryPenalty.expected .established .established .negated = some b126_2 ∧
      b123_1.fineMaxFen = b123_2.fineMinFen ∧
      b125_1.fineMaxFen = b125_2.fineMinFen ∧
      b126_1.fineMaxFen = b126_2.fineMinFen ∧
      b126_1.fineMandatory = true ∧
      b125_1.fineMandatory = false ∧
      b123_2.fineMandatory = false ∧
      b125_2.fineMandatory = true := by
  refine ⟨⟨true, true, true, 0, 5000000, false, false, false, 0, 0⟩,
          ⟨true, true, true, 5000000, 50000000, false, true, false, 0, 0⟩,
          ⟨true, true, true, 0, 10000000, false, false, false, 0, 0⟩,
          ⟨true, true, true, 10000000, 100000000, true, true, false, 0, 0⟩,
          ⟨true, true, false, 0, 5000000, true, false, false, 0, 0⟩,
          ⟨true, true, false, 5000000, 50000000, true, true, true, 0, 0⟩,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 发现八：全法四级年龄阈值阶梯（8 / 14 / 16 / 18 周岁）精确切换验证 -/

/-- 全法四条核心周岁分界线精确切换一致性：
- `7 → 8`：第 63 条监护人代拆通信例外消失 + 第 107 条离婚抚养尊重真实意愿触发；
- `13 → 14`：第 72 条网络个人信息监护人强制同意要件解除；
- `15 → 16`：第 76 条网络直播发布者账号由绝对禁止转为实名认证加监护人同意可注；
- `17 → 18`：第 2 条与第 131 条未成年人身份退出。 -/
theorem age_threshold_staircase_consistency :
    (correspondencePrivacyAndExceptions.expected ⟨some 7, .negated, .established, .established, .negated, .negated⟩).2 = .negated ∧
    (correspondencePrivacyAndExceptions.expected ⟨some 8, .negated, .established, .established, .negated, .negated⟩).2 = .established ∧
    (inheritanceAndDivorceCustodyAge8.expected .negated .established (some 7)).2 = .negated ∧
    (inheritanceAndDivorceCustodyAge8.expected .negated .established (some 8)).2 = .established ∧
    (minorPersonalInfoProtection.expected ⟨some 13, .established, .negated, .negated, .negated, .negated⟩).1 = .negated ∧
    (minorPersonalInfoProtection.expected ⟨some 14, .established, .negated, .negated, .negated, .negated⟩).1 = .established ∧
    livestreamPublisherAgeTier.expected (some 15) .established .established = .negated ∧
    livestreamPublisherAgeTier.expected (some 16) .established .established = .established ∧
    isCitizenMinor.expected (some 17) .established = .established ∧
    isCitizenMinor.expected (some 18) .established = .negated := by
  decide

end CnLaw.Semantics.Social.MinorsProtectionLaw.DefectAnalysis
