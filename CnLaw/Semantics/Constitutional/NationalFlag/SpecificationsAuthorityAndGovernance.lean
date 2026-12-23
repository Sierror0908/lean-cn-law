import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国国旗法》制法规格、特别使用、权责分工、教育监管与施行（第1–4、8–12、21–22、24条）

2020 年 10 月 17 日第十三届全国人民代表大会常务委员会第二十二次会议第二次修正，修正决定自
2021 年 1 月 1 日起施行（全国目录 `cn_02_018`，官方文本锚点
`lexifina/china-law@8cfb75cfc5/法律/国旗法`；注：固定镜像在第 22 条第 2 款文本作“制附：作”，与政府公开文本
“制作”存在文本差异，本模型按政府公开文本采用“制作”，不对镜像文本差异的具体成因作额外推定）。

## 已建模条款与阅读导航
1. **第1条（立法目的与宪法依据）**：`purposeModel` 核对宪法依据与五项立法目的。
2. **第2条（五星红旗与 1949 年《国旗制法说明》依据）**：`flagIdentityAndMakingModel` 核对五星红旗身份与法定制作依据。
3. **第3条（五种通用尺度、特殊情况等比缩放及旗杆环境适应性）**：`flagSizeAndProportionModel` 以精确整数算术核验五种通用尺度与 `长:高 = 3:2` 严格比例（零浮点近似），并结合第3条第2款核对旗杆比例及三项适应性。
4. **第4条（象征标志与每个公民和组织的尊重爱护义务）**：`respectDutyModel` 核对尊重与爱护双项义务。
5. **第8条（重大活动与大型展览会许可升挂）**：`art8PermittedDisplayModel` 核对五类活动许可升挂（非强制义务）。
6. **第9条（公民与组织适宜场合使用、网络使用国旗图案双要件及官方标准版本平台）**：`art9UsageModel` 区分线下倡导使用与网络使用须同时遵守网络管理规定且不得损害国旗尊严。
7. **第10条（外交活动及驻外外交代表机构办法由外交部规定）**：`art10DiplomaticRuleModel`。
8. **第11条（解放军与武警部队升挂使用办法由中央军事委员会规定）**：`art11MilitaryRuleModel`。
9. **第12条（三类船舶升挂国旗办法的三主管部门分工）**：`art12VesselRuleModel` 精确区分交通、公安、应急管理三类国务院主管部门对民用/外籍船舶、边防治安船舶及国家综合性消防救援队伍船舶的专属规则制定权。
10. **第21条（爱国主义教育、中小学教学与新闻媒体宣传引导）**：`art21EducationMediaModel`。
11. **第22条（四轨监督管理体制）**：`art22SupervisionModel` 刻画国务院办公厅与地方各级政府统筹协调、市场监管部门管制作销售、县级政府确定部门管本行政区域升挂使用收回以及外交/交通/军委有关部门各自管辖范围监管。
12. **第24条与附《国旗制法说明》（一）（三）**：`art24CommencementModel` 刻画第24条第1款原施行日（1990-10-01）与 2020 年二次修正施行日（2021-01-01）；`standardFlagSizes`（规范出处为附《国旗制法说明》（三），由第3条第1款转致，仓内按末条归档段位 `24/7`）与 `art24StarGeometryModel`（规范出处为附《国旗制法说明》（一），由第2条第2款转致，仓内按末条归档段位 `24/4`）分别独立锚定至各自原文段位并关联对应转致条款，与第24条第1款施行日正文严格分离。

## 共用计算口径与模型边界
- 全部事实采用三态 `CnLaw.Organization.FactStatus`，尺寸与比例采用精确整数乘法（无浮点、无取整容差），日期采用 `CnLaw.TimePeriod.Ymd`。
- 第 5、15–20、23 条已由 `CnLaw.Semantics.Constitutional.NationalFlag.Display` 建模，第 6、7、13、14 条已由 `CnLaw.Semantics.Constitutional.NationalFlag.School` 建模，本模块不重复登记。
-/

namespace CnLaw.Semantics.Constitutional.NationalFlag.SpecificationsAuthorityAndGovernance

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.TimePeriod
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.StateInstitutions (peoplesLiberationArmyId)
open CnLaw.Semantics.Constitution.LocalOrgans (localGovernmentType)

@[legal_auxiliary "三态列表析取聚合助手，空列表无肯定证据"]
private def anyOf {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

@[legal_auxiliary "三态析取肯定充要引理"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定肯定充要引理"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三态合取否定充要引理"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定之否定充要引理"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三态空列表全合取不为否定引理"]
private theorem all_nil_negated : (FactStatus.all [] = .negated) ↔ False := by decide

@[legal_auxiliary "三态非空全合取否定充要引理"]
private theorem all_cons_negated (x : FactStatus) (xs : List FactStatus) :
    FactStatus.all (x :: xs) = .negated ↔ x = .negated ∨ FactStatus.all xs = .negated := by
  simp only [FactStatus.all, and_negated_iff]

@[legal_auxiliary "三态列表析取否定全称引理"]
private theorem anyOf_negated_iff {α : Type} (xs : List α) (f : α → FactStatus) :
    anyOf xs f = .negated ↔ ∀ x ∈ xs, f x = .negated := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    change (f x).or (anyOf xs f) = .negated ↔ _
    simp [FactStatus.or_eq_negated_iff, ih]

@[legal_auxiliary "三态列表析取肯定存在性引理"]
private theorem anyOf_established_iff {α : Type} (xs : List α) (f : α → FactStatus) :
    anyOf xs f = .established ↔ ∃ x ∈ xs, f x = .established := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    change (f x).or (anyOf xs f) = .established ↔ _
    simp [or_established_iff, ih]

/-! ## 第1条：立法目的与宪法依据 -/

@[legal_model] structure FlagPurposeFacts where
  constitutionalBasis : FactStatus
  upholdFlagDignity : FactStatus
  regulateFlagUse : FactStatus
  enhanceNationalAwareness : FactStatus
  promotePatriotism : FactStatus
  practiceCoreSocialistValues : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def purposeModel : LegalModel (FlagPurposeFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 1) "1"
    "为了维护国旗的尊严，规范国旗的使用，增强公民的国家观念，弘扬爱国主义精神，培育和践行社会主义核心价值观，根据宪法，制定本法。").literalModel
    "本法根据宪法制定，旨在维护国旗尊严、规范使用、增强国家观念、弘扬爱国主义及培育践行社会主义核心价值观。"
    "仅刻画第1条立法目的与宪法依据框架。"
    (fun f => FactStatus.all
      [f.constitutionalBasis, f.upholdFlagDignity, f.regulateFlagUse,
       f.enhanceNationalAwareness, f.promotePatriotism, f.practiceCoreSocialistValues])

theorem art1_purpose_iff (f : FlagPurposeFacts) :
    (purposeModel.expected f = .established ↔
      f.constitutionalBasis = .established ∧
      f.upholdFlagDignity = .established ∧
      f.regulateFlagUse = .established ∧
      f.enhanceNationalAwareness = .established ∧
      f.promotePatriotism = .established ∧
      f.practiceCoreSocialistValues = .established) ∧
    (purposeModel.expected f = .negated ↔
      f.constitutionalBasis = .negated ∨
      f.upholdFlagDignity = .negated ∨
      f.regulateFlagUse = .negated ∨
      f.enhanceNationalAwareness = .negated ∨
      f.promotePatriotism = .negated ∨
      f.practiceCoreSocialistValues = .negated) := by
  constructor
  · simp only [purposeModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [purposeModel, LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false]

/-! ## 第2条：五星红旗与 1949 年《国旗制法说明》制作依据 -/

@[legal_model] structure FlagMakingFacts where
  isFiveStarredRedFlag : FactStatus
  follows1949MakingInstructions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def flagIdentityAndMakingModel : LegalModel (FlagMakingFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 2) "1" "中华人民共和国国旗是五星红旗。").literalModel
    "中华人民共和国国旗为五星红旗，且须按照 1949 年中国人民政治协商会议第一届全体会议主席团公布的国旗制法说明制作。"
    "具体长高比例、五种通用尺度与五星位置画法由第2条第2款与第3条第1款分别转致的附《国旗制法说明》（一）（三）细化（仓内按末条归档于第24条段位 4、7，非第24条第1款施行日正文）。"
    (fun f => f.isFiveStarredRedFlag.and f.follows1949MakingInstructions)
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 2) "2"
      "中华人民共和国国旗按照中国人民政治协商会议第一届全体会议主席团公布的国旗制法说明制作。")
      "第二款确立 1949 年国旗制法说明为法定制作标准。"])

theorem art2_making_iff (f : FlagMakingFacts) :
    (flagIdentityAndMakingModel.expected f = .established ↔
      f.isFiveStarredRedFlag = .established ∧
      f.follows1949MakingInstructions = .established) ∧
    (flagIdentityAndMakingModel.expected f = .negated ↔
      f.isFiveStarredRedFlag = .negated ∨
      f.follows1949MakingInstructions = .negated) := by
  simp only [flagIdentityAndMakingModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff, and_self]

/-! ## 第3条与附《国旗制法说明》（三）：五种通用尺度、3:2 精确比例与旗杆环境适应性 -/

/-- 附《国旗制法说明》（三）明列的五种国旗通用尺度（甲至戊，单位：公分/厘米；由第3条第1款转致，仓内存储段位为 `24/7`）。 -/
@[legal_model, legal_non_action] inductive StandardFlagSize where
  | sizeJia   -- 长288公分，高192公分
  | sizeYi    -- 长240公分，高160公分
  | sizeBing  -- 长192公分，高128公分
  | sizeDing  -- 长144公分，高96公分
  | sizeWu    -- 长96公分，高64公分
  deriving DecidableEq, Repr

/-- 附《国旗制法说明》（三）五种国旗通用尺度清单（规范出处：附《国旗制法说明》（三），由第3条第1款明文转致；
仓内语料将附文归档于末条段位 `(.ordinary 24) "7"`，严格区别于第24条第1款施行日 `(.ordinary 24) "1"`）。 -/
@[legal_model] def standardFlagSizes : LegalModel (List StandardFlagSize) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 24) "7"
    "（三）国旗之通用尺度定为如下五种，各界酌情选用：甲、长288公分，高192公分。乙、长240公分，高160公分。丙、长192公分，高128公分。丁、长144公分，高96公分。戊、长96公分，高64公分。").literalModel
    "附《国旗制法说明》（三）明列甲、乙、丙、丁、戊五种通用尺度，长高比均为严格的 3:2。"
    "规范出处为附《国旗制法说明》（三）并由第3条第1款转致；条款键 `24/7` 为仓内随末条归档附文的存储段位，非第24条第1款施行日正文。特殊情况等比缩放另受第3条约束。"
    [.sizeJia, .sizeYi, .sizeBing, .sizeDing, .sizeWu]
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 3) "1"
        "国旗的通用尺度为国旗制法说明中所列明的五种尺度。特殊情况使用其他尺度的国旗，应当按照通用尺度成比例适当放大或者缩小。")
        "第3条第1款明文转致附《国旗制法说明》（三）列明的五种通用尺度。"])

@[legal_model] def standardFlagSizesMap : EnumerationMapping standardFlagSizes :=
  standardFlagSizes.mapAtoms
    [("甲、长288公分，高192公分", .sizeJia),
     ("乙、长240公分，高160公分", .sizeYi),
     ("丙、长192公分，高128公分", .sizeBing),
     ("丁、长144公分，高96公分", .sizeDing),
     ("戊、长96公分，高64公分", .sizeWu)]

@[legal_auxiliary "返回五种通用尺度的法定标称（长公分，高公分）"]
def StandardFlagSize.dimsCm : StandardFlagSize → Nat × Nat
  | .sizeJia  => (288, 192)
  | .sizeYi   => (240, 160)
  | .sizeBing => (192, 128)
  | .sizeDing => (144, 96)
  | .sizeWu   => (96, 64)

/-- 精确验证五种法定通用尺度各自精确等于《国旗制法说明》（三）列明的公分数值并满足 `2 * 长 = 3 * 高`（严格 3:2 比例）。 -/
theorem art24_all_standard_sizes_exact_three_to_two (s : StandardFlagSize) :
    s ∈ standardFlagSizes.expected ∧
    2 * s.dimsCm.1 = 3 * s.dimsCm.2 ∧ 0 < s.dimsCm.2 ∧
    StandardFlagSize.sizeJia.dimsCm = (288, 192) ∧
    StandardFlagSize.sizeYi.dimsCm = (240, 160) ∧
    StandardFlagSize.sizeBing.dimsCm = (192, 128) ∧
    StandardFlagSize.sizeDing.dimsCm = (144, 96) ∧
    StandardFlagSize.sizeWu.dimsCm = (96, 64) := by
  cases s <;> decide

/-- 判定给定标称尺寸（公分正整数 `(length, height)`）是否命中五种标准公分尺度；缺失或零边返回未定。 -/
@[legal_model] def isStandardSizeCm : Option (Nat × Nat) → FactStatus
  | none => .undetermined
  | some (l, h) =>
    if l = 0 ∨ h = 0 then .undetermined
    else FactStatus.ofBool ((standardFlagSizes.expected.map StandardFlagSize.dimsCm).contains (l, h))

/-- 判定给定标称尺寸（同单位正整数 `(length, height)`）是否满足严格 `3:2` 比例（`2 * l = 3 * h`）。 -/
@[legal_model] def isExactThreeToTwo : Option (Nat × Nat) → FactStatus
  | none => .undetermined
  | some (l, h) =>
    if l = 0 ∨ h = 0 then .undetermined
    else FactStatus.ofBool (decide (2 * l = 3 * h))

/-- 第3条国旗尺度、特殊缩放及旗杆环境适应性核查输入。 -/
@[legal_model] structure Art3FlagSizeFacts where
  /-- 标称（长，高）公分整数读数；缺失或含零值保留未定。 -/
  dimsCm : Option (Nat × Nat)
  /-- 是否存在第3条第一款规定的“特殊情况”。 -/
  specialSituation : FactStatus
  /-- 特殊尺度缩放是否“适当”（外部裁量事实）。 -/
  scalingAppropriate : FactStatus
  /-- 第3条第二款：国旗、旗杆尺度比例是否适当。 -/
  flagAndPoleProportionAppropriate : FactStatus
  /-- 第3条第二款：与使用目的相适应。 -/
  fitsPurpose : FactStatus
  /-- 第3条第二款：与周围建筑相适应。 -/
  fitsSurroundingBuildings : FactStatus
  /-- 第3条第二款：与周边环境相适应。 -/
  fitsSurroundingEnvironment : FactStatus
  deriving DecidableEq, Repr

/-- 第3条：依次输出（国旗尺度及等比缩放是否符合第1款，旗杆比例与环境适应性是否符合第2款）。 -/
@[legal_model] def flagSizeAndProportionModel :
    LegalModel (Art3FlagSizeFacts → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 3) "1"
    "国旗的通用尺度为国旗制法说明中所列明的五种尺度。特殊情况使用其他尺度的国旗，应当按照通用尺度成比例适当放大或者缩小。").literalModel
    "采用五种通用尺度之一直接符合第1款尺度要求；使用非通用尺度时须同时具备特殊情况、严格 3:2 等比例缩放以及缩放适当三项要件；第2款另要求国旗与旗杆比例适当并与使用目的、周围建筑、周边环境相适应。"
    "采用精确整数交叉相乘 `2 * l = 3 * h` 检验等比缩放，不设浮点容差；不合规格实物国旗的禁挂事由另见第19条。"
    (fun f =>
      let std := isStandardSizeCm f.dimsCm
      let specialOk :=
        FactStatus.all [std.not, f.specialSituation, isExactThreeToTwo f.dimsCm, f.scalingAppropriate]
      let p1Ok := std.or specialOk
      let p2Ok :=
        FactStatus.all
          [f.flagAndPoleProportionAppropriate, f.fitsPurpose,
           f.fitsSurroundingBuildings, f.fitsSurroundingEnvironment]
      (p1Ok, p2Ok))
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 3) "2" "国旗、旗杆的尺度比例应当适当，并与使用目的、周围建筑、周边环境相适应。")
        "第二款规定国旗与旗杆尺度比例及三项环境适应性要求。",
       standardFlagSizes.asRelatedSupport "规范出处为附《国旗制法说明》（三）（由第3条第1款转致；仓内随末条归档的存储段位为 `24/7`，非第24条第1款施行日正文）。"])
    (assumptions := ["标称尺寸为正整数公分读数；缺失或任一边为零返回 `.undetermined`。"])
    (externalFacts := ["标称尺寸、是否存在特殊情况、缩放与旗杆比例适当性及用途/建筑/环境适应性。"])

/-- 第3条精确边界：标准戊号 96×64 无需特殊情况即合规；120×80 在特殊情况且适当时合规；
120×79 与 120×81 破坏 3:2 比例直接否定；缺失或零边保留未定。 -/
theorem art3_flag_size_and_ratio_boundaries :
    let base (d : Option (Nat × Nat)) (sp : FactStatus) : Art3FlagSizeFacts :=
      ⟨d, sp, .established, .established, .established, .established, .established⟩
    (flagSizeAndProportionModel.expected (base (some (96, 64)) .negated)).1 = .established ∧
    (flagSizeAndProportionModel.expected (base (some (120, 80)) .established)).1 = .established ∧
    (flagSizeAndProportionModel.expected (base (some (120, 80)) .negated)).1 = .negated ∧
    (flagSizeAndProportionModel.expected (base (some (120, 79)) .established)).1 = .negated ∧
    (flagSizeAndProportionModel.expected (base (some (120, 81)) .established)).1 = .negated ∧
    (flagSizeAndProportionModel.expected (base none .established)).1 = .undetermined ∧
    (flagSizeAndProportionModel.expected (base (some (0, 64)) .established)).1 = .undetermined := by
  decide

/-- 第3条及《国旗制法说明》（三）原始读数全称定理：
对任意可选自然数公分对 `dims : Option (Nat × Nat)`，从原始数值直接证明：
1. 缺失或任一边为零时，通用尺度判定与 3:2 等比判定均恒返回 `.undetermined`；
2. 两边均为正整数 `(l, h)` 时：
   - 通用尺度判定为 `.established` 当且仅当 `(l, h)` 精确属于法定五对 `(288,192)、(240,160)、(192,128)、(144,96)、(96,64)` 之一，否则精确为 `.negated`（绝不返回 `.undetermined`）；
   - 等比判定为 `.established` 当且仅当 `2 * l = 3 * h`，否则精确为 `.negated`（绝不返回 `.undetermined`）。 -/
theorem art3_raw_dimensions_spec (dims : Option (Nat × Nat)) :
    (dims = none → isStandardSizeCm dims = .undetermined ∧ isExactThreeToTwo dims = .undetermined) ∧
    (∀ l h : Nat, dims = some (l, h) → (l = 0 ∨ h = 0) →
      isStandardSizeCm dims = .undetermined ∧ isExactThreeToTwo dims = .undetermined) ∧
    (∀ l h : Nat, dims = some (l, h) → 0 < l → 0 < h →
      (isStandardSizeCm dims = .established ↔
        (l, h) = (288, 192) ∨ (l, h) = (240, 160) ∨ (l, h) = (192, 128) ∨
        (l, h) = (144, 96) ∨ (l, h) = (96, 64)) ∧
      (isStandardSizeCm dims = .negated ↔
        ¬ ((l, h) = (288, 192) ∨ (l, h) = (240, 160) ∨ (l, h) = (192, 128) ∨
           (l, h) = (144, 96) ∨ (l, h) = (96, 64))) ∧
      (isExactThreeToTwo dims = .established ↔ 2 * l = 3 * h) ∧
      (isExactThreeToTwo dims = .negated ↔ 2 * l ≠ 3 * h)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · intro l h hd hzero; subst hd
    simp [isStandardSizeCm, isExactThreeToTwo, hzero]
  · intro l h hd hl hh; subst hd
    have hnz : ¬ (l = 0 ∨ h = 0) := by omega
    have hmem :
        ((standardFlagSizes.expected.map StandardFlagSize.dimsCm).contains (l, h) = true) ↔
        ((l, h) = (288, 192) ∨ (l, h) = (240, 160) ∨ (l, h) = (192, 128) ∨
         (l, h) = (144, 96) ∨ (l, h) = (96, 64)) := by
      simp only [standardFlagSizes, LegalModel.literal, LawSource.SourceText.literalModel,
        StandardFlagSize.dimsCm, List.map, List.contains_eq_mem, List.mem_cons, List.not_mem_nil,
        or_false, decide_eq_true_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [isStandardSizeCm, hnz, ↓reduceIte]
      cases hb : (standardFlagSizes.expected.map StandardFlagSize.dimsCm).contains (l, h)
      · have hnot : ¬ ((l, h) = (288, 192) ∨ (l, h) = (240, 160) ∨ (l, h) = (192, 128) ∨
            (l, h) = (144, 96) ∨ (l, h) = (96, 64)) := fun h => by
          have := hmem.mpr h; rw [hb] at this; cases this
        exact ⟨fun hc => by contradiction, fun hy => absurd hy hnot⟩
      · exact ⟨fun _ => hmem.mp hb, fun _ => rfl⟩
    · simp only [isStandardSizeCm, hnz, ↓reduceIte]
      cases hb : (standardFlagSizes.expected.map StandardFlagSize.dimsCm).contains (l, h)
      · have hnot : ¬ ((l, h) = (288, 192) ∨ (l, h) = (240, 160) ∨ (l, h) = (192, 128) ∨
            (l, h) = (144, 96) ∨ (l, h) = (96, 64)) := fun h => by
          have := hmem.mpr h; rw [hb] at this; cases this
        exact ⟨fun _ => hnot, fun _ => rfl⟩
      · exact ⟨fun hc => by contradiction, fun hnot => absurd (hmem.mp hb) hnot⟩
    · by_cases heq : 2 * l = 3 * h
      · simp [isExactThreeToTwo, hnz, heq, FactStatus.ofBool]
      · simp [isExactThreeToTwo, hnz, heq, FactStatus.ofBool]
    · by_cases heq : 2 * l = 3 * h
      · simp [isExactThreeToTwo, hnz, heq, FactStatus.ofBool]
      · simp [isExactThreeToTwo, hnz, heq, FactStatus.ofBool]

/-- 第3条全称三态双输出刻画（直接基于原始可选公分对 `f.dimsCm`）：
1. 直接从原始公分数值证明第1款成立当且仅当为法定五对通用尺度之一，或为非通用正整数尺度且同时满足特殊情况、`2 * l = 3 * h` 与缩放适当；
2. 证明第1款否定当且仅当为非通用正整数尺度且特殊情况否定、比例 `2 * l ≠ 3 * h` 或缩放适当否定；
3. 缺失或任一边为零时第1款严格保持 `.undetermined`；
4. 独立刻画第2款（旗杆比例及三项环境适应性）的成立与否定充要条件，保留第二项对国旗尺度的完全独立性。 -/
theorem art3_flag_size_and_proportion_iff (f : Art3FlagSizeFacts) :
    ((flagSizeAndProportionModel.expected f).1 = .established ↔
      ∃ l h : Nat, f.dimsCm = some (l, h) ∧ 0 < l ∧ 0 < h ∧
        (((l, h) = (288, 192) ∨ (l, h) = (240, 160) ∨ (l, h) = (192, 128) ∨
          (l, h) = (144, 96) ∨ (l, h) = (96, 64)) ∨
         (¬ ((l, h) = (288, 192) ∨ (l, h) = (240, 160) ∨ (l, h) = (192, 128) ∨
             (l, h) = (144, 96) ∨ (l, h) = (96, 64)) ∧
          f.specialSituation = .established ∧
          2 * l = 3 * h ∧
          f.scalingAppropriate = .established))) ∧
    ((flagSizeAndProportionModel.expected f).1 = .negated ↔
      ∃ l h : Nat, f.dimsCm = some (l, h) ∧ 0 < l ∧ 0 < h ∧
        ¬ ((l, h) = (288, 192) ∨ (l, h) = (240, 160) ∨ (l, h) = (192, 128) ∨
           (l, h) = (144, 96) ∨ (l, h) = (96, 64)) ∧
        (f.specialSituation = .negated ∨
         2 * l ≠ 3 * h ∨
         f.scalingAppropriate = .negated)) ∧
    ((f.dimsCm = none ∨ (∃ l h : Nat, f.dimsCm = some (l, h) ∧ (l = 0 ∨ h = 0))) →
      (flagSizeAndProportionModel.expected f).1 = .undetermined) ∧
    ((flagSizeAndProportionModel.expected f).2 = .established ↔
      f.flagAndPoleProportionAppropriate = .established ∧
      f.fitsPurpose = .established ∧
      f.fitsSurroundingBuildings = .established ∧
      f.fitsSurroundingEnvironment = .established) ∧
    ((flagSizeAndProportionModel.expected f).2 = .negated ↔
      f.flagAndPoleProportionAppropriate = .negated ∨
      f.fitsPurpose = .negated ∨
      f.fitsSurroundingBuildings = .negated ∨
      f.fitsSurroundingEnvironment = .negated) := by
  rcases f with ⟨dims, sp, sc, fp, p, b, e⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases dims with
    | none =>
      have hnone := (art3_raw_dimensions_spec none).1 rfl
      simp only [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
        hnone.1, hnone.2, FactStatus.or, FactStatus.all, FactStatus.and, FactStatus.not]
      cases sp <;> cases sc <;> simp
    | some pair =>
      rcases pair with ⟨l, h⟩
      by_cases hzero : l = 0 ∨ h = 0
      · have hz := (art3_raw_dimensions_spec (some (l, h))).2.1 l h rfl hzero
        simp only [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
          hz.1, hz.2, FactStatus.or, FactStatus.all, FactStatus.and, FactStatus.not]
        constructor
        · intro hc; cases sp <;> cases sc <;> simp at hc
        · rintro ⟨l', h', hEq, hl', hh', _⟩
          cases hEq; omega
      · have hl : 0 < l := by omega
        have hh : 0 < h := by omega
        have hp := (art3_raw_dimensions_spec (some (l, h))).2.2 l h rfl hl hh
        simp only [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
          or_established_iff, FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq, not_established_iff]
        rw [hp.1, hp.2.1, hp.2.2.1]
        constructor
        · intro hcond
          exact ⟨l, h, rfl, hl, hh, hcond⟩
        · rintro ⟨l', h', hEq, _, _, hcond⟩
          cases hEq; exact hcond
  · cases dims with
    | none =>
      have hnone := (art3_raw_dimensions_spec none).1 rfl
      simp only [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
        hnone.1, hnone.2, FactStatus.or, FactStatus.all, FactStatus.and, FactStatus.not]
      cases sp <;> cases sc <;> simp
    | some pair =>
      rcases pair with ⟨l, h⟩
      by_cases hzero : l = 0 ∨ h = 0
      · have hz := (art3_raw_dimensions_spec (some (l, h))).2.1 l h rfl hzero
        simp only [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
          hz.1, hz.2, FactStatus.or, FactStatus.all, FactStatus.and, FactStatus.not]
        constructor
        · intro hc; cases sp <;> cases sc <;> simp at hc
        · rintro ⟨l', h', hEq, hl', hh', _⟩
          cases hEq; omega
      · have hl : 0 < l := by omega
        have hh : 0 < h := by omega
        have hp := (art3_raw_dimensions_spec (some (l, h))).2.2 l h rfl hl hh
        simp only [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
          FactStatus.or_eq_negated_iff, all_cons_negated, all_nil_negated, or_false, not_negated_iff]
        have hstep :
            (isStandardSizeCm (some (l, h)) = .negated ∧
              (isStandardSizeCm (some (l, h)) = .established ∨
               sp = .negated ∨
               isExactThreeToTwo (some (l, h)) = .negated ∨
               sc = .negated)) ↔
            (isStandardSizeCm (some (l, h)) = .negated ∧
              (sp = .negated ∨
               isExactThreeToTwo (some (l, h)) = .negated ∨
               sc = .negated)) := by
          cases isStandardSizeCm (some (l, h)) <;> simp
        rw [hstep, hp.2.1, hp.2.2.2]
        constructor
        · intro hcond
          exact ⟨l, h, rfl, hl, hh, hcond⟩
        · rintro ⟨l', h', hEq, _, _, hcond⟩
          cases hEq; exact hcond
  · intro hmiss
    rcases hmiss with hnone | ⟨l, h, hd, hzero⟩
    · subst hnone
      have h1 := (art3_raw_dimensions_spec none).1 rfl
      simp only [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
        h1.1, h1.2, FactStatus.or, FactStatus.all, FactStatus.and, FactStatus.not]
      cases sp <;> cases sc <;> rfl
    · subst hd
      have h1 := (art3_raw_dimensions_spec (some (l, h))).2.1 l h rfl hzero
      simp only [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
        h1.1, h1.2, FactStatus.or, FactStatus.all, FactStatus.and, FactStatus.not]
      cases sp <;> cases sc <;> rfl
  · simp [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff]
  · simp [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false]

/-! ## 第4条：象征地位与每个公民和组织的尊重爱护义务 -/

@[legal_model, legal_non_action] inductive FlagObligorKind where
  | citizen
  | organization
  deriving DecidableEq, Repr

@[legal_model] def flagObligors : LegalModel (List FlagObligorKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 4) "2" "每个公民和组织，都应当尊重和爱护国旗。").literalModel
    "每个公民和组织均负有尊重和爱护国旗的法定义务。"
    "结合第一款国旗作为中华人民共和国象征和标志的宪法地位。"
    [.citizen, .organization]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 4) "1" "中华人民共和国国旗是中华人民共和国的象征和标志。")
      "第一款确立国旗的象征与标志地位。"])

@[legal_model] def flagObligorsMap : EnumerationMapping flagObligors :=
  flagObligors.mapAtoms [("每个公民", .citizen), ("组织", .organization)]

@[legal_model] structure FlagRespectFacts where
  obligor : FlagObligorKind → FactStatus
  respectsFlag : FactStatus
  cherishesFlag : FactStatus

@[legal_model] def respectDutyModel : LegalModel (FlagRespectFacts → FactStatus) :=
  flagObligors.withExpected
    (fun f =>
      FactStatus.all
        [anyOf flagObligors.expected f.obligor, f.respectsFlag, f.cherishesFlag])
    (conclusion := "公民或组织须同时尊重并爱护国旗。")
    (scopeNote := "仅评价一般性尊重爱护义务，不直接推定第23条故意侮辱责任。")

theorem art4_respect_duty_iff (f : FlagRespectFacts) :
    (respectDutyModel.expected f = .established ↔
      (f.obligor .citizen = .established ∨ f.obligor .organization = .established) ∧
      f.respectsFlag = .established ∧
      f.cherishesFlag = .established) ∧
    (respectDutyModel.expected f = .negated ↔
      (f.obligor .citizen = .negated ∧ f.obligor .organization = .negated) ∨
      f.respectsFlag = .negated ∨
      f.cherishesFlag = .negated) := by
  constructor
  · simp [respectDutyModel, LegalModel.withExpected, flagObligors,
      LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, anyOf_established_iff]
  · simp [respectDutyModel, LegalModel.withExpected, flagObligors,
      LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false, anyOf_negated_iff]

/-! ## 第8条：重大活动与大型展览会许可升挂国旗 -/

@[legal_model, legal_non_action] inductive Art8EventKind where
  | majorCelebration
  | memorialActivity
  | largeCulturalActivity
  | largeSportsActivity
  | largeExhibition
  deriving DecidableEq, Repr

@[legal_model] def art8Events : LegalModel (List Art8EventKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 8) "1" "举行重大庆祝、纪念活动，大型文化、体育活动，大型展览会，可以升挂国旗。").literalModel
    "五类重大或大型活动许可升挂国旗。"
    "本条采用“可以升挂国旗”的许可性表述，不创设类似第5至7条的强制升挂义务（注：爱国主义教育法第30条另设相关义务，本条仅忠实刻画国旗法第8条）。"
    [.majorCelebration, .memorialActivity, .largeCulturalActivity,
     .largeSportsActivity, .largeExhibition]

@[legal_model] def art8EventsMap : EnumerationMapping art8Events :=
  art8Events.mapAtoms
    [("重大庆祝", .majorCelebration),
     ("纪念活动", .memorialActivity),
     ("大型文化", .largeCulturalActivity),
     ("体育活动", .largeSportsActivity),
     ("大型展览会", .largeExhibition)]

@[legal_model] def art8PermittedDisplayModel :
    LegalModel ((Art8EventKind → FactStatus) → FactStatus) :=
  art8Events.withExpected
    (fun e => anyOf art8Events.expected e)
    (conclusion := "五类活动任一成立即获得第8条升挂国旗许可。")
    (scopeNote := "仅判断许可成立与否，实际升挂仍须遵守第17至20条使用规范。")

theorem art8_permitted_display_iff (e : Art8EventKind → FactStatus) :
    (art8PermittedDisplayModel.expected e = .established ↔
      ∃ k ∈ art8Events.expected, e k = .established) ∧
    (art8PermittedDisplayModel.expected e = .negated ↔
      ∀ k ∈ art8Events.expected, e k = .negated) := by
  simp [art8PermittedDisplayModel, LegalModel.withExpected, anyOf_established_iff, anyOf_negated_iff]

/-! ## 第9条：适宜场合倡导使用、网络使用国旗图案合规及标准版本平台 -/

@[legal_model, legal_non_action] inductive OnlineFlagPortal where
  | npcWebsite
  | govWebsite
  deriving DecidableEq, Repr

@[legal_model] def onlineFlagPortals : LegalModel (List OnlineFlagPortal) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 9) "3" "网络使用的国旗图案标准版本在中国人大网和中国政府网上发布。").literalModel
    "网络使用的国旗图案标准版本由中国人大网和中国政府网发布。"
    "限第9条第三款明列发布平台。"
    [.npcWebsite, .govWebsite]

@[legal_model] def onlineFlagPortalsMap : EnumerationMapping onlineFlagPortals :=
  onlineFlagPortals.mapAtoms
    [("中国人大网", .npcWebsite), ("中国政府网", .govWebsite)]

@[legal_model] structure Art9UsageFacts where
  isCitizenOrOrganization : FactStatus
  isSuitableOccasion : FactStatus
  expressesPatriotism : FactStatus
  usedOnline : FactStatus
  compliesWithNetworkManagementRules : FactStatus
  damagesFlagDignity : FactStatus
  deriving DecidableEq, Repr

/-- 第9条：依次输出（线下/一般适宜场合是否属国家倡导范围，网络使用国旗图案是否合规）。 -/
@[legal_model] def art9UsageModel : LegalModel (Art9UsageFacts → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 9) "2" "公民和组织在网络中使用国旗图案，应当遵守相关网络管理规定，不得损害国旗尊严。").literalModel
    "一般适宜场合表达爱国情感属国家倡导范围；在网络中使用国旗图案则须同时遵守相关网络管理规定且不得损害国旗尊严。"
    "网络使用须另行核查第20条禁止商业用途及第23条侮辱国旗责任。"
    (fun f =>
      let advocated :=
        FactStatus.all [f.isCitizenOrOrganization, f.isSuitableOccasion, f.expressesPatriotism]
      let onlineCompliant :=
        FactStatus.all
          [f.isCitizenOrOrganization, f.usedOnline,
           f.compliesWithNetworkManagementRules, f.damagesFlagDignity.not]
      (advocated, onlineCompliant))
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 9) "1" "国家倡导公民和组织在适宜的场合使用国旗及其图案，表达爱国情感。")
        "第一款确立适宜场合使用国旗及其图案的倡导性规范。",
       onlineFlagPortals.asRelatedSupport "第三款规定网络使用国旗图案标准版本发布平台。"])

theorem art9_usage_iff (f : Art9UsageFacts) :
    ((art9UsageModel.expected f).1 = .established ↔
      f.isCitizenOrOrganization = .established ∧
      f.isSuitableOccasion = .established ∧
      f.expressesPatriotism = .established) ∧
    ((art9UsageModel.expected f).1 = .negated ↔
      f.isCitizenOrOrganization = .negated ∨
      f.isSuitableOccasion = .negated ∨
      f.expressesPatriotism = .negated) ∧
    ((art9UsageModel.expected f).2 = .established ↔
      f.isCitizenOrOrganization = .established ∧
      f.usedOnline = .established ∧
      f.compliesWithNetworkManagementRules = .established ∧
      f.damagesFlagDignity = .negated) ∧
    ((art9UsageModel.expected f).2 = .negated ↔
      f.isCitizenOrOrganization = .negated ∨
      f.usedOnline = .negated ∨
      f.compliesWithNetworkManagementRules = .negated ∨
      f.damagesFlagDignity = .established) := by
  simp [art9UsageModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all_eq_established_iff, all_cons_negated, all_nil_negated, or_false, not_established_iff, not_negated_iff]

/-! ## 第10条、第11条与第12条：外交、军队及三类船舶升挂国旗办法的专属规则制定权 -/

/-- 第10条：外交活动及驻外外交代表机构升挂使用国旗办法核查输入。 -/
@[legal_model] structure Art10DiplomaticRuleFacts where
  isDiplomaticActivityOrMission : FactStatus
  prescribedByForeignMinistry : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10DiplomaticRuleModel :
    LegalModel (Art10DiplomaticRuleFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 10) "1"
    "外交活动以及国家驻外使馆领馆和其他外交代表机构升挂、使用国旗的办法，由外交部规定。").literalModel
    "外交活动及国家驻外使馆领馆和其他外交代表机构升挂、使用国旗的办法专由外交部规定。"
    "不同于国徽法第11条（须报国务院批准），国旗法第10条原文未要求另报国务院批准。"
    (fun f => f.isDiplomaticActivityOrMission.and f.prescribedByForeignMinistry)

theorem art10_diplomatic_rule_iff (f : Art10DiplomaticRuleFacts) :
    (art10DiplomaticRuleModel.expected f = .established ↔
      f.isDiplomaticActivityOrMission = .established ∧
      f.prescribedByForeignMinistry = .established) ∧
    (art10DiplomaticRuleModel.expected f = .negated ↔
      f.isDiplomaticActivityOrMission = .negated ∨
      f.prescribedByForeignMinistry = .negated) := by
  simp only [art10DiplomaticRuleModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff, and_self]

/-- 第11条明列的两支武装力量主体。 -/
@[legal_model, legal_non_action] inductive Art11ArmedForceKind where
  | peoplesLiberationArmy
  | peoplesArmedPoliceForce
  deriving DecidableEq, Repr

@[legal_model] def art11ArmedForces : LegalModel (List Art11ArmedForceKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 11) "1"
    "中国人民解放军和中国人民武装警察部队升挂、使用国旗的办法，由中央军事委员会规定。").literalModel
    "中国人民解放军和中国人民武装警察部队升挂、使用国旗的办法均由中央军事委员会规定。"
    "限第11条明列两类武装力量主体。"
    [.peoplesLiberationArmy, .peoplesArmedPoliceForce]

@[legal_model] def art11ArmedForcesMap : EnumerationMapping art11ArmedForces :=
  art11ArmedForces.mapAtoms
    [("中国人民解放军", .peoplesLiberationArmy),
     ("中国人民武装警察部队", .peoplesArmedPoliceForce)]

@[legal_model, legal_organization_use] def art11ArmedForcesRefs :
    OrganizationReferences art11ArmedForcesMap :=
  art11ArmedForcesMap.orgRefs fun
    | .peoplesLiberationArmy => some (.organization peoplesLiberationArmyId)
    | .peoplesArmedPoliceForce => none

@[legal_model] def art11RuleMaker : LegalModel (List OrgId) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 11) "1" "中央军事委员会").literalModel
    "第11条规则制定机关为中央军事委员会。"
    "限军队及武警部队升挂使用国旗办法。"
    [centralMilitaryCommissionOrgId]

@[legal_model] def art11RuleMakerMap : EnumerationMapping art11RuleMaker :=
  art11RuleMaker.mapSingle "中央军事委员会"

@[legal_model, legal_organization_use] def art11RuleMakerRefs :
    OrganizationReferences art11RuleMakerMap :=
  art11RuleMakerMap.uniformOrgId centralMilitaryCommissionOrgId

@[legal_model] structure Art11MilitaryRuleFacts where
  force : Art11ArmedForceKind → FactStatus
  ruleMaker : OrgId

@[legal_model] def art11MilitaryRuleModel : LegalModel (Art11MilitaryRuleFacts → FactStatus) :=
  art11ArmedForces.withExpected
    (fun f =>
      let makerOk := FactStatus.ofBool (art11RuleMaker.expected.contains f.ruleMaker)
      (anyOf art11ArmedForces.expected f.force).and makerOk)
    (conclusion := "中国人民解放军或中国人民武装警察部队升挂、使用国旗的办法须由中央军事委员会规定。")
    (scopeNote := "非中央军事委员会机关不具第11条规则制定权。")

theorem art11_military_rule_iff (f : Art11MilitaryRuleFacts) :
    (art11MilitaryRuleModel.expected f = .established ↔
      (f.force .peoplesLiberationArmy = .established ∨
        f.force .peoplesArmedPoliceForce = .established) ∧
      f.ruleMaker = centralMilitaryCommissionOrgId) ∧
    (art11MilitaryRuleModel.expected f = .negated ↔
      (f.force .peoplesLiberationArmy = .negated ∧
        f.force .peoplesArmedPoliceForce = .negated) ∨
      f.ruleMaker ≠ centralMilitaryCommissionOrgId) := by
  constructor
  · simp only [art11MilitaryRuleModel, LegalModel.withExpected, art11ArmedForces, art11RuleMaker,
      LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.and_eq_established_iff, anyOf_established_iff, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp]
    cases h : decide (f.ruleMaker = centralMilitaryCommissionOrgId) <;>
      simp_all [FactStatus.ofBool]
  · simp only [art11MilitaryRuleModel, LegalModel.withExpected, art11ArmedForces, art11RuleMaker,
      LawSource.SourceText.literalModel, LegalModel.literal,
      and_negated_iff, anyOf_negated_iff, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq]
    cases h : decide (f.ruleMaker = centralMilitaryCommissionOrgId) <;>
      simp_all [FactStatus.ofBool]

/-- 第12条三款规定的三类船舶类别。 -/
@[legal_model, legal_non_action] inductive Art12VesselCategory where
  | civilOrForeignInTerritorialWaters
  | borderControlOrPublicOrderTaskVessel
  | nationalFireRescueVessel
  deriving DecidableEq, Repr

@[legal_model] def art12VesselCategories : LegalModel (List Art12VesselCategory) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 12) "1" "民用船舶和进入中国领水的外国船舶升挂国旗的办法，由国务院交通主管部门规定。").literalModel
    "第12条三款将船舶升挂国旗办法按船舶性质三分：民用及进入中国领水的外国船舶、执行边防检查/边境管理/治安任务船舶、国家综合性消防救援队伍船舶。"
    "三类船舶分别归属国务院交通、公安、应急管理三个不同主管部门制定办法。"
    [.civilOrForeignInTerritorialWaters, .borderControlOrPublicOrderTaskVessel,
     .nationalFireRescueVessel]
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 12) "2" "执行出入境边防检查、边境管理、治安任务的船舶升挂国旗的办法，由国务院公安部门规定。")
        "第二款归国务院公安部门规定。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 12) "3" "国家综合性消防救援队伍的船舶升挂国旗的办法，由国务院应急管理部门规定。")
        "第三款归国务院应急管理部门规定。"])

@[legal_model] def art12VesselCategoriesMap : EnumerationMapping art12VesselCategories :=
  art12VesselCategories.mapAtoms
    [("民用船舶和进入中国领水的外国船舶", .civilOrForeignInTerritorialWaters),
     ("执行出入境边防检查、边境管理、治安任务的船舶", .borderControlOrPublicOrderTaskVessel),
     ("国家综合性消防救援队伍的船舶", .nationalFireRescueVessel)]

/-- 第12条三款规定的三个国务院主管部门。 -/
@[legal_model, legal_non_action] inductive Art12VesselAuthority where
  | transportDepartment
  | publicSecurityDepartment
  | emergencyManagementDepartment
  deriving DecidableEq, Repr

@[legal_model] def art12VesselAuthorities : LegalModel (List Art12VesselAuthority) :=
  art12VesselCategories.withExpected
    [.transportDepartment, .publicSecurityDepartment, .emergencyManagementDepartment]
    (conclusion := "三类船舶办法分别由国务院交通主管部门、国务院公安部门和国务院应急管理部门规定。")
    (scopeNote := "仅限第12条明列三类船舶及对应国务院主管部门。")

@[legal_model] def art12VesselAuthoritiesMap : EnumerationMapping art12VesselAuthorities :=
  art12VesselAuthorities.mapAtoms
    [("国务院交通主管部门", .transportDepartment),
     ("国务院公安部门", .publicSecurityDepartment),
     ("国务院应急管理部门", .emergencyManagementDepartment)]

@[legal_model] def art12VesselRuleModel :
    LegalModel (Art12VesselCategory → Art12VesselAuthority → FactStatus) :=
  art12VesselCategories.withExpected
    (fun cat auth =>
      FactStatus.ofBool <| match cat, auth with
        | .civilOrForeignInTerritorialWaters, .transportDepartment => true
        | .borderControlOrPublicOrderTaskVessel, .publicSecurityDepartment => true
        | .nationalFireRescueVessel, .emergencyManagementDepartment => true
        | _, _ => false)
    (conclusion := "三类船舶与三类国务院主管部门之间呈严格一一对应，互不越权。")
    (scopeNote := "海军及其他军用船舶依第11条归中央军委规定，不落入第12条。")

theorem art12_vessel_authority_bijection (c : Art12VesselCategory) (a : Art12VesselAuthority) :
    (art12VesselRuleModel.expected c a = .established ↔
      (c = .civilOrForeignInTerritorialWaters ∧ a = .transportDepartment) ∨
      (c = .borderControlOrPublicOrderTaskVessel ∧ a = .publicSecurityDepartment) ∨
      (c = .nationalFireRescueVessel ∧ a = .emergencyManagementDepartment)) ∧
    (art12VesselRuleModel.expected c a = .negated ↔
      ¬ ((c = .civilOrForeignInTerritorialWaters ∧ a = .transportDepartment) ∨
         (c = .borderControlOrPublicOrderTaskVessel ∧ a = .publicSecurityDepartment) ∨
         (c = .nationalFireRescueVessel ∧ a = .emergencyManagementDepartment))) := by
  cases c <;> cases a <;> decide

/-! ## 第21条：爱国主义教育、中小学教学与新闻媒体宣传引导 -/

@[legal_model] structure Art21EducationMediaFacts where
  isPrimarySecondarySchool : FactStatus
  teachesHistoryAndSpirit : FactStatus
  teachesDisplayRulesAndCeremonyEtiquette : FactStatus
  isNewsMedia : FactStatus
  publicizesFlagKnowledge : FactStatus
  guidesProperUse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21EducationMediaModel :
    LegalModel (Art21EducationMediaFacts → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 21) "2"
    "中小学应当教育学生了解国旗的历史和精神内涵、遵守国旗升挂使用规范和升旗仪式礼仪。").literalModel
    "中小学须教育学生了解国旗历史与精神内涵并遵守升挂使用规范和升旗仪式礼仪；新闻媒体须积极宣传国旗知识并引导公民和组织正确使用国旗及其图案。"
    "结合第一款“国旗应当作为爱国主义教育的重要内容”；学校每日升挂与每周升旗仪式见 NationalFlag.School。"
    (fun f =>
      let schoolOk :=
        FactStatus.all
          [f.isPrimarySecondarySchool, f.teachesHistoryAndSpirit,
           f.teachesDisplayRulesAndCeremonyEtiquette]
      let mediaOk :=
        FactStatus.all [f.isNewsMedia, f.publicizesFlagKnowledge, f.guidesProperUse]
      (schoolOk, mediaOk))
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 21) "1" "国旗应当作为爱国主义教育的重要内容。") "第一款总括定位。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 21) "3" "新闻媒体应当积极宣传国旗知识，引导公民和组织正确使用国旗及其图案。")
        "第三款规定新闻媒体双项宣传引导义务。"])

theorem art21_education_media_iff (f : Art21EducationMediaFacts) :
    ((art21EducationMediaModel.expected f).1 = .established ↔
      f.isPrimarySecondarySchool = .established ∧
      f.teachesHistoryAndSpirit = .established ∧
      f.teachesDisplayRulesAndCeremonyEtiquette = .established) ∧
    ((art21EducationMediaModel.expected f).1 = .negated ↔
      f.isPrimarySecondarySchool = .negated ∨
      f.teachesHistoryAndSpirit = .negated ∨
      f.teachesDisplayRulesAndCeremonyEtiquette = .negated) ∧
    ((art21EducationMediaModel.expected f).2 = .established ↔
      f.isNewsMedia = .established ∧
      f.publicizesFlagKnowledge = .established ∧
      f.guidesProperUse = .established) ∧
    ((art21EducationMediaModel.expected f).2 = .negated ↔
      f.isNewsMedia = .negated ∨
      f.publicizesFlagKnowledge = .negated ∨
      f.guidesProperUse = .negated) := by
  simp [art21EducationMediaModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all_eq_established_iff, all_cons_negated, all_nil_negated, or_false]

/-! ## 第22条：四轨监督管理体制 -/

@[legal_model, legal_non_action] inductive FlagSupervisionTask where
  | nationalCoordination
  | localAdminRegionCoordination
  | productionAndSaleSupervision
  | localDisplayUseRecoverySupervision
  | specialJurisdictionDisplayUseRecovery
  deriving DecidableEq, Repr

@[legal_model] def flagSupervisionTasks : LegalModel (List FlagSupervisionTask) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 22) "1"
    "国务院办公厅统筹协调全国范围内国旗管理有关工作。地方各级人民政府统筹协调本行政区域内国旗管理有关工作。").literalModel
    "第22条四款构建全国统筹、地方统筹、制作销售监管、本行政区域升挂使用收回监管及外交/交通/军委特别管辖范围升挂使用收回监管五项监管职责。"
    "注：固定镜像 `lexifina/china-law@8cfb75cfc5`（`法律/国旗法/第022条.md`）第22条第2款文本作“制附：作”，与政府公开文本“制作”存在文本差异；本模型按政府公开文本采用“制作”，不对镜像文本差异的具体成因作额外推定。"
    [.nationalCoordination, .localAdminRegionCoordination,
     .productionAndSaleSupervision, .localDisplayUseRecoverySupervision,
     .specialJurisdictionDisplayUseRecovery]
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 22) "2" "各级人民政府市场监督管理部门对国旗的制作和销售实施监督管理。")
        "第二款指定市场监督管理部门监管制作和销售（正本为“制作”）。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 22) "3" "县级人民政府确定的部门对本行政区域内国旗的升挂、使用和收回实施监督管理。")
        "第三款指定县级人民政府确定的部门监管本行政区域内升挂、使用和收回。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 22) "4" "外交部、国务院交通主管部门、中央军事委员会有关部门对各自管辖范围内国旗的升挂、使用和收回实施监督管理。")
        "第四款指定外交、交通、军委有关部门分别监管各自管辖范围内升挂、使用和收回。"])

@[legal_model] def flagSupervisionTasksMap : EnumerationMapping flagSupervisionTasks :=
  flagSupervisionTasks.mapAtoms
    [("统筹协调全国范围内国旗管理有关工作", .nationalCoordination),
     ("统筹协调本行政区域内国旗管理有关工作", .localAdminRegionCoordination),
     ("对国旗的制作和销售实施监督管理", .productionAndSaleSupervision),
     ("对本行政区域内国旗的升挂、使用和收回实施监督管理", .localDisplayUseRecoverySupervision),
     ("对各自管辖范围内国旗的升挂、使用和收回实施监督管理", .specialJurisdictionDisplayUseRecovery)]

@[legal_model, legal_non_action] inductive FlagSupervisorKind where
  | stateCouncilGeneralOffice
  | localPeopleGovernment
  | marketRegulationDept
  | countyGovDesignatedDept
  | specialSectorDept
  deriving DecidableEq, Repr

@[legal_model] def flagSupervisors : LegalModel (List FlagSupervisorKind) :=
  flagSupervisionTasks.withExpected
    [.stateCouncilGeneralOffice, .localPeopleGovernment,
     .marketRegulationDept, .countyGovDesignatedDept, .specialSectorDept]
    (conclusion := "五类监管主体分别对应第22条四款规定的五项监管职责。")
    (scopeNote := "特别管辖部门含外交部、国务院交通主管部门及中央军事委员会有关部门，须各按自身管辖范围履职。")

@[legal_model] def flagSupervisorsMap : EnumerationMapping flagSupervisors :=
  flagSupervisors.mapAtoms
    [("国务院办公厅", .stateCouncilGeneralOffice),
     ("地方各级人民政府", .localPeopleGovernment),
     ("各级人民政府市场监督管理部门", .marketRegulationDept),
     ("县级人民政府确定的部门", .countyGovDesignatedDept),
     ("外交部、国务院交通主管部门、中央军事委员会有关部门", .specialSectorDept)]

@[legal_model, legal_organization_use] def flagSupervisorsRefs :
    OrganizationReferences flagSupervisorsMap :=
  flagSupervisorsMap.orgRefs fun
    | .localPeopleGovernment => some (.organizationType localGovernmentType)
    | _ => none

@[legal_model] def art22SupervisionModel :
    LegalModel (FlagSupervisorKind → FlagSupervisionTask → FactStatus → FactStatus) :=
  flagSupervisionTasks.withExpected
    (fun sup task withinJurisdiction =>
      let matchesTask := match sup, task with
        | .stateCouncilGeneralOffice, .nationalCoordination => true
        | .localPeopleGovernment, .localAdminRegionCoordination => true
        | .marketRegulationDept, .productionAndSaleSupervision => true
        | .countyGovDesignatedDept, .localDisplayUseRecoverySupervision => true
        | .specialSectorDept, .specialJurisdictionDisplayUseRecovery => true
        | _, _ => false
      (FactStatus.ofBool matchesTask).and withinJurisdiction)
    (conclusion := "五类监管主体与五项监管职责严格对应，且须在各自行政区域或法定管辖范围内行使职权。")
    (scopeNote := "对比国徽法第17条，国旗法第22条第4款额外增设外交、交通与军委有关部门的特别管辖轨道。")

theorem art22_supervision_division_iff (sup : FlagSupervisorKind)
    (task : FlagSupervisionTask) (inScope : FactStatus) :
    (art22SupervisionModel.expected sup task inScope = .established ↔
      ((sup = .stateCouncilGeneralOffice ∧ task = .nationalCoordination) ∨
       (sup = .localPeopleGovernment ∧ task = .localAdminRegionCoordination) ∨
       (sup = .marketRegulationDept ∧ task = .productionAndSaleSupervision) ∨
       (sup = .countyGovDesignatedDept ∧ task = .localDisplayUseRecoverySupervision) ∨
       (sup = .specialSectorDept ∧ task = .specialJurisdictionDisplayUseRecovery)) ∧
      inScope = .established) ∧
    (art22SupervisionModel.expected sup task inScope = .negated ↔
      ¬ ((sup = .stateCouncilGeneralOffice ∧ task = .nationalCoordination) ∨
         (sup = .localPeopleGovernment ∧ task = .localAdminRegionCoordination) ∨
         (sup = .marketRegulationDept ∧ task = .productionAndSaleSupervision) ∨
         (sup = .countyGovDesignatedDept ∧ task = .localDisplayUseRecoverySupervision) ∨
         (sup = .specialSectorDept ∧ task = .specialJurisdictionDisplayUseRecovery)) ∨
      inScope = .negated) := by
  cases sup <;> cases task <;> cases inScope <;> decide

/-! ## 第24条第1款施行日边界与附《国旗制法说明》（一）五星直径比例校验 -/

/-- 第24条保留的原法施行日（1990 年 10 月 1 日）。 -/
@[legal_model] def originalCommencementDate : Ymd := ⟨1990, 10, 1⟩

/-- 2020-10-17 第二次修正决定的施行日（2021 年 1 月 1 日）。 -/
@[legal_model] def secondAmendmentEffectiveDate : Ymd := ⟨2021, 1, 1⟩

/-- 第24条时间边界：依次输出（原国旗法施行日已到达，2020 年第二次修正版已施行）。 -/
@[legal_model] def art24CommencementModel : LegalModel (Ymd → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 24) "1" "本法自1990年10月1日起施行。").literalModel
    "第24条保留原始施行日 1990 年 10 月 1 日，而 2020 年 10 月 17 日第二次修正决定（新增网络使用国旗图案、应急管理部门船舶及四轨监督管理等规则）自 2021 年 1 月 1 日起施行。"
    "精确区分两处时间边界，防止将 2020 年新增条款误溯及至 2021 年之前；非法公历日期返回未定。"
    (fun d =>
      if !d.valid then (.undetermined, .undetermined)
      else (FactStatus.ofBool (originalCommencementDate.le d),
            FactStatus.ofBool (secondAmendmentEffectiveDate.le d)))
    (methods := [.literal, .historical])
    (assumptions := ["采用 `CnLaw.TimePeriod.Ymd` 公历日期校验，非法日期返回 `.undetermined`。"])

theorem art24_dual_commencement_boundaries :
    art24CommencementModel.expected ⟨1990, 9, 30⟩ = (.negated, .negated) ∧
    art24CommencementModel.expected ⟨1990, 10, 1⟩ = (.established, .negated) ∧
    art24CommencementModel.expected ⟨2020, 12, 31⟩ = (.established, .negated) ∧
    art24CommencementModel.expected ⟨2021, 1, 1⟩ = (.established, .established) ∧
    art24CommencementModel.expected ⟨2021, 2, 29⟩ = (.undetermined, .undetermined) := by
  decide

/-- 第24条时间边界全称三态刻画：对任意公历日期 `d`，同时完整刻画原法施行、二次修正施行的成立、否定及非法日期未定保护。 -/
theorem art24_commencement_iff (d : Ymd) :
    ((art24CommencementModel.expected d).1 = .established ↔
      d.valid = true ∧ originalCommencementDate.le d = true) ∧
    ((art24CommencementModel.expected d).1 = .negated ↔
      d.valid = true ∧ originalCommencementDate.le d = false) ∧
    ((art24CommencementModel.expected d).2 = .established ↔
      d.valid = true ∧ secondAmendmentEffectiveDate.le d = true) ∧
    ((art24CommencementModel.expected d).2 = .negated ↔
      d.valid = true ∧ secondAmendmentEffectiveDate.le d = false) ∧
    (d.valid = false → art24CommencementModel.expected d = (.undetermined, .undetermined)) := by
  simp only [art24CommencementModel, LawSource.SourceText.literalModel, LegalModel.literal]
  cases hv : d.valid <;> cases h1 : originalCommencementDate.le d <;>
    cases h2 : secondAmendmentEffectiveDate.le d <;> simp [FactStatus.ofBool]

/-- 附《国旗制法说明》（一）大、小五角星外接圆直径精确比例核验（规范出处：附《国旗制法说明》（一），
由第2条第2款明文转致；仓内语料将附文归档于末条段位 `(.ordinary 24) "4"`，严格区别于第24条第1款施行日 `(.ordinary 24) "1"`）：
大星外接圆直径 = 旗高 × 3/10（`10 * dLarge = 3 * h`），小星外接圆直径 = 旗高 × 1/10（`10 * dSmall = h`）。 -/
@[legal_model] def art24StarGeometryModel :
    LegalModel (Option (Nat × Nat × Nat) → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 24) "4"
    "一星较大，其外接圆直径为旗高十分之三，居左；四星较小，其外接圆直径为旗高十分之一，环拱于大星之右。").literalModel
    "以同单位正整数三元组 `(旗高, 大星外接圆直径, 小星外接圆直径)` 精确核验 `10 * 大星 = 3 * 旗高` 且 `10 * 小星 = 旗高`。"
    "规范出处为附《国旗制法说明》（一）并由第2条第2款转致；条款键 `24/4` 为仓内随末条归档附文的存储段位，非第24条第1款施行日正文。缺失或含零读数失败关闭为未定，无浮点误差。"
    (fun reading =>
      match reading with
      | none => .undetermined
      | some (h, dLarge, dSmall) =>
        if h = 0 ∨ dLarge = 0 ∨ dSmall = 0 then .undetermined
        else FactStatus.ofBool (decide (10 * dLarge = 3 * h ∧ 10 * dSmall = h)))
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2021-01-01"⟩ (.ordinary 2) "2"
        "中华人民共和国国旗按照中国人民政治协商会议第一届全体会议主席团公布的国旗制法说明制作。")
        "第2条第2款明文转致 1949 年附《国旗制法说明》（一）关于五星外接圆直径与旗高比例的制作规定。"])

theorem art24_star_geometry_boundaries :
    art24StarGeometryModel.expected (some (1920, 576, 192)) = .established ∧
    art24StarGeometryModel.expected (some (1920, 575, 192)) = .negated ∧
    art24StarGeometryModel.expected (some (1920, 576, 193)) = .negated ∧
    art24StarGeometryModel.expected none = .undetermined ∧
    art24StarGeometryModel.expected (some (0, 0, 0)) = .undetermined := by
  decide

/-- 附《国旗制法说明》（一）五星外接圆直径比例全称三态刻画（由第2条第2款转致；仓内存储段位 `24/4`；覆盖成立、否定与缺失/零读数未定）。 -/
theorem art24_star_geometry_iff (reading : Option (Nat × Nat × Nat)) :
    (art24StarGeometryModel.expected reading = .established ↔
      ∃ h dL dS, reading = some (h, dL, dS) ∧ 0 < h ∧ 0 < dL ∧ 0 < dS ∧
        10 * dL = 3 * h ∧ 10 * dS = h) ∧
    (art24StarGeometryModel.expected reading = .negated ↔
      ∃ h dL dS, reading = some (h, dL, dS) ∧ 0 < h ∧ 0 < dL ∧ 0 < dS ∧
        ¬ (10 * dL = 3 * h ∧ 10 * dS = h)) ∧
    (art24StarGeometryModel.expected reading = .undetermined ↔
      reading = none ∨ ∃ h dL dS, reading = some (h, dL, dS) ∧ (h = 0 ∨ dL = 0 ∨ dS = 0)) := by
  cases reading with
  | none =>
    simp [art24StarGeometryModel, LawSource.SourceText.literalModel, LegalModel.literal]
  | some p =>
    rcases p with ⟨h, dL, dS⟩
    simp only [art24StarGeometryModel, LawSource.SourceText.literalModel, LegalModel.literal,
      Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_or]
    by_cases hz : h = 0 ∨ dL = 0 ∨ dS = 0
    · simp only [hz, ↓reduceIte, reduceCtorEq, false_iff, true_iff]
      refine ⟨?_, ?_, ⟨h, dL, dS, ⟨rfl, rfl, rfl⟩, hz⟩⟩
      · rintro ⟨h', dL', dS', ⟨rfl, rfl, rfl⟩, hh, hl, hs, _, _⟩; omega
      · rintro ⟨h', dL', dS', ⟨rfl, rfl, rfl⟩, hh, hl, hs, _⟩; omega
    · simp only [hz, ↓reduceIte]
      cases hdec : decide (10 * dL = 3 * h ∧ 10 * dS = h)
      · simp only [FactStatus.ofBool, decide_eq_false_iff_not] at hdec ⊢
        simp only [reduceCtorEq, false_iff, true_iff, not_exists, not_and]
        refine ⟨?_, ⟨h, dL, dS, ⟨rfl, rfl, rfl⟩, by omega, by omega, by omega, fun h1 h2 => hdec ⟨h1, h2⟩⟩, ?_⟩
        · rintro h' dL' dS' ⟨rfl, rfl, rfl⟩ _ _ _ h1 h2; exact hdec ⟨h1, h2⟩
        · rintro h' dL' dS' ⟨rfl, rfl, rfl⟩ hz'; exact hz hz'
      · simp only [FactStatus.ofBool, decide_eq_true_eq] at hdec ⊢
        simp only [true_iff, reduceCtorEq, false_iff, not_exists, not_and]
        refine ⟨⟨h, dL, dS, ⟨rfl, rfl, rfl⟩, by omega, by omega, by omega, hdec.1, hdec.2⟩, ?_, ?_⟩
        · rintro h' dL' dS' ⟨rfl, rfl, rfl⟩ _ _ _ hne; exact hne hdec.1 hdec.2
        · rintro h' dL' dS' ⟨rfl, rfl, rfl⟩ hz'; exact hz hz'

/-! ## 合成边界回归示例 -/

example :
    (art9UsageModel.expected ⟨.established, .established, .established, .established, .established, .negated⟩) =
      (.established, .established) ∧
    (art9UsageModel.expected ⟨.established, .established, .established, .established, .established, .established⟩) =
      (.established, .negated) ∧
    art12VesselRuleModel.expected .nationalFireRescueVessel .emergencyManagementDepartment = .established ∧
    art12VesselRuleModel.expected .nationalFireRescueVessel .transportDepartment = .negated ∧
    (standardFlagSizes.provision == art24CommencementModel.provision) = false ∧
    (art24StarGeometryModel.provision == art24CommencementModel.provision) = false ∧
    standardFlagSizes.provision.paragraph = "7" ∧
    art24StarGeometryModel.provision.paragraph = "4" ∧
    art24CommencementModel.provision.paragraph = "1" ∧
    flagSizeAndProportionModel.supporting.map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(.ordinary 3, "2"), (.ordinary 24, "7")] := by
  decide

end CnLaw.Semantics.Constitutional.NationalFlag.SpecificationsAuthorityAndGovernance
