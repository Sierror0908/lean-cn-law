import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.FoodSafety.GeneralAndRiskStandards
import CnLaw.Semantics.Administrative.FoodSafety.ProductionAndProcessControl
import CnLaw.Semantics.Administrative.FoodSafety.LabelSales
import CnLaw.Semantics.Administrative.FoodSafety.InspectionReports

/-!
# 《中华人民共和国食品安全法》食用农产品市场销售、标签说明书广告与特殊食品（第64–83条）

2025 年 9 月 12 日修正，自 2025 年 12 月 1 日起施行（全国目录 `cn_04_052`；第 81、82 条完整纳入 2025 年修正新增的“婴幼儿配方液态乳”注册与监管要求）。

## 已建模条款与阅读导航
1. **食用农产品市场销售衔接（第64–66条）**：
   - 第64条：食用农产品批发市场自建或委托合格机构抽样检验，发现不达标责令立即停止销售并报告；
   - 第65条：食用农产品销售者进货查验记录与精确公历6个自然月保存期（`retainedAtLeastMonths`）；
   - 第66条：入市销售食用农产品使用保鲜剂、防腐剂及包装材料须符合食品安全国家标准。
2. **第四章第三节 标签、说明书和广告（第67–73条）**：
   - 第67条：预包装食品九项法定标签事项、婴幼儿及特定人群主辅食品主要营养成分附加标明与国标另有规定优先规则；
   - 第68–70条：散装食品销售标示、转基因食品显著标示、食品添加剂标签说明书（精准转致第67条第1款第1–6、8、9项并载明使用范围用量方法及“食品添加剂”字样）；
   - 第71–73条：禁止虚假与疾病预防治疗宣称、清楚显著标注、货签不符不得上市、依警示标志销售，以及第73条第2款“监管/检验/行业协会绝对禁止推荐”与“消费者组织仅禁收费或牟利推荐”的非对称禁令。
3. **第四章第四节 特殊食品（第74–83条）**：
   - 第74–75条：三类特殊食品严格监管、保健功能科学依据与无急/亚急/慢性危害、保健食品原料目录专用于保健食品；
   - 第76–77条：保健食品“国务院注册 / 国务院备案（首次进口维生素矿物质等） / 省级备案（其他）”三轨分流及进口准许上市前提、注册与备案材料审评及目录纳入；
   - 第78–80条：保健食品标签“本品不能代替药物”声明与功能成分一致、保健食品广告衔接第73条第1款与省级批准、特医食品国务院注册与适用药品广告法；
   - 第81–83条：婴幼儿配方食品全过程控制与逐批检验、省级备案、**2025年修正新增“婴幼儿配方液态乳”**与婴幼儿配方乳粉并列实行国务院配方注册及禁分装/禁同企同配方多品牌、注册人备案人真实性责任与商业秘密保护及按注册备案工艺生产、特殊食品GMP自查与向县级报告。
-/

namespace CnLaw.Semantics.Administrative.FoodSafety.LabelsAdsAndSpecialFoods

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.TimePeriod
open CnLaw.Semantics.Administrative.FoodSafety.GeneralAndRiskStandards
open CnLaw.Semantics.Administrative.FoodSafety.ProductionAndProcessControl

/-! ## 食用农产品市场销售（第64–66条） -/

/-- 第64条食用农产品批发市场抽样检验与处置核查输入。 -/
@[legal_model] structure Art64WholesaleMarketTestFacts where
  hasOwnLabEquipmentAndStaff : FactStatus
  entrustedQualifiedTestingAgency : FactStatus
  conductedSamplingInspection : FactStatus
  foundSubstandardProduct : FactStatus
  orderedImmediateStopSale : FactStatus
  reportedToFoodSafetyAdmin : FactStatus
  deriving DecidableEq, Repr

/-- 第64条：批发市场配备自检或委托合格机构抽检；发现不达标须要求立即停止销售并报告食安监管部门。 -/
@[legal_model] def art64WholesaleMarketTestModel :
    LegalModel (Art64WholesaleMarketTestFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 64) "1"
    "食用农产品批发市场应当配备检验设备和检验人员或者委托符合本法规定的食品检验机构，对进入该批发市场销售的食用农产品进行抽样检验；发现不符合食品安全标准的，应当要求销售者立即停止销售，并向食品安全监督管理部门报告。").literalModel
    "食用农产品批发市场须自配检验设备人员或委托合规机构开展抽检；检出不达标时须责令销售者立即停止销售并报告食安监管部门。"
    "自检与委托合格机构满足其一即可；未发现不达标时不触发停售报告义务。"
    (fun f => FactStatus.all
      [f.hasOwnLabEquipmentAndStaff.or f.entrustedQualifiedTestingAgency,
       f.conductedSamplingInspection,
       f.foundSubstandardProduct.not.or
         (f.orderedImmediateStopSale.and f.reportedToFoodSafetyAdmin)])

theorem art64_wholesale_market_test_iff (f : Art64WholesaleMarketTestFacts) :
    (art64WholesaleMarketTestModel.expected f = .established ↔
      (f.hasOwnLabEquipmentAndStaff = .established ∨
       f.entrustedQualifiedTestingAgency = .established) ∧
      f.conductedSamplingInspection = .established ∧
      (f.foundSubstandardProduct = .negated ∨
       (f.orderedImmediateStopSale = .established ∧
        f.reportedToFoodSafetyAdmin = .established))) ∧
    (art64WholesaleMarketTestModel.expected f = .negated ↔
      (f.hasOwnLabEquipmentAndStaff = .negated ∧
       f.entrustedQualifiedTestingAgency = .negated) ∨
      f.conductedSamplingInspection = .negated ∨
      (f.foundSubstandardProduct = .established ∧
       (f.orderedImmediateStopSale = .negated ∨
        f.reportedToFoodSafetyAdmin = .negated))) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  simp [art64WholesaleMarketTestModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第65条食用农产品销售者进货查验记录核查输入（精确6个自然月保存期）。 -/
@[legal_model] structure Art65EdibleAgriRecordFacts where
  recordedNameQtyDateAndSupplierInfo : FactStatus
  savedRelatedVouchers : FactStatus
  purchaseDate : Ymd
  retainedUntilDate : Ymd
  deriving DecidableEq, Repr

/-- 第65条：食用农产品销售者如实记录名称、数量、进货日期及供货者信息并保存凭证，保存期限不得少于6个自然月。 -/
@[legal_model] def art65EdibleAgriRecordModel : LegalModel (Art65EdibleAgriRecordFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 65) "1"
    "食用农产品销售者应当建立食用农产品进货查验记录制度，如实记录食用农产品的名称、数量、进货日期以及供货者名称、地址、联系方式等内容，并保存相关凭证。记录和凭证保存期限不得少于六个月。").literalModel
    "食用农产品销售者须如实记录进货信息、保存凭证且按精确公历满6个自然月以上保存。"
    "6个自然月保存期采用 `TimePeriod.Ymd.addMonthsClamped?` 计算，杜绝固定180天近似。"
    (fun f => FactStatus.all
      [f.recordedNameQtyDateAndSupplierInfo, f.savedRelatedVouchers,
       retainedAtLeastMonths f.purchaseDate f.retainedUntilDate 6])

theorem art65_edible_agri_record_iff (f : Art65EdibleAgriRecordFacts) :
    (art65EdibleAgriRecordModel.expected f = .established ↔
      f.recordedNameQtyDateAndSupplierInfo = .established ∧
      f.savedRelatedVouchers = .established ∧
      f.purchaseDate.valid = true ∧ f.retainedUntilDate.valid = true ∧
      f.retainedUntilDate.lt f.purchaseDate = false ∧
      ∃ d, f.purchaseDate.addMonthsClamped? 6 = some d ∧ d.le f.retainedUntilDate = true) ∧
    (art65EdibleAgriRecordModel.expected f = .negated ↔
      f.recordedNameQtyDateAndSupplierInfo = .negated ∨
      f.savedRelatedVouchers = .negated ∨
      (f.purchaseDate.valid = true ∧ f.retainedUntilDate.valid = true ∧
       (f.retainedUntilDate.lt f.purchaseDate = true ∨
        (f.retainedUntilDate.lt f.purchaseDate = false ∧
         ∃ d, f.purchaseDate.addMonthsClamped? 6 = some d ∧ d.le f.retainedUntilDate = false)))) := by
  rcases f with ⟨a, b, pd, rd⟩
  constructor
  · simp only [art65EdibleAgriRecordModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.and_eq_established_iff, retainedAtLeastMonths]
    cases hv1 : pd.valid <;> cases hv2 : rd.valid <;> cases hlt : rd.lt pd
    all_goals try simp
    cases hm : pd.addMonthsClamped? 6 <;> simp [fs_ofBool_established_iff]
  · simp only [art65EdibleAgriRecordModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, fs_and_negated_iff, retainedAtLeastMonths]
    cases hv1 : pd.valid <;> cases hv2 : rd.valid <;> cases hlt : rd.lt pd
    all_goals try simp
    cases hm : pd.addMonthsClamped? 6 <;> simp [fs_ofBool_negated_iff]

/-- 第66条食用农产品保鲜防腐及包装材料核查输入。 -/
@[legal_model] structure Art66AgriPreservativeFacts where
  usesAdditivesOrPackagingInMarketChain : FactStatus
  meetsNationalFoodSafetyStandards : FactStatus
  deriving DecidableEq, Repr

/-- 第66条：入市销售食用农产品使用保鲜剂、防腐剂及包装材料等食品相关产品须符合食品安全国家标准。 -/
@[legal_model] def art66AgriPreservativeModel : LegalModel (Art66AgriPreservativeFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 66) "1"
    "进入市场销售的食用农产品在包装、保鲜、贮存、运输中使用保鲜剂、防腐剂等食品添加剂和包装材料等食品相关产品，应当符合食品安全国家标准。").literalModel
    "入市食用农产品在包装、保鲜、贮存、运输中使用保鲜剂、防腐剂或包装材料等食品相关产品时，须符合食品安全国家标准。"
    "未使用相关添加剂或包装材料时不触发不合规。"
    (fun f => f.usesAdditivesOrPackagingInMarketChain.not.or f.meetsNationalFoodSafetyStandards)

theorem art66_agri_preservative_iff (f : Art66AgriPreservativeFacts) :
    (art66AgriPreservativeModel.expected f = .established ↔
      f.usesAdditivesOrPackagingInMarketChain = .negated ∨
      f.meetsNationalFoodSafetyStandards = .established) ∧
    (art66AgriPreservativeModel.expected f = .negated ↔
      f.usesAdditivesOrPackagingInMarketChain = .established ∧
      f.meetsNationalFoodSafetyStandards = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art66AgriPreservativeModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fs_or_established_iff, fs_not_established_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-! ## 第四章第三节 标签、说明书和广告（第67–73条） -/

/-- 第67条预包装食品标签核查输入。 -/
@[legal_model] structure Art67PrepackagedLabelFacts where
  hasLabelOnPackage : FactStatus
  item1NameSpecNetContentProdDate : FactStatus
  item2IngredientsList : FactStatus
  item3ProducerNameAddrContact : FactStatus
  item4ShelfLife : FactStatus
  item5ProductStandardCode : FactStatus
  item6StorageConditions : FactStatus
  item7AdditivesGenericNames : FactStatus
  item8ProductionLicenseNo : FactStatus
  item9OtherMandatoryItems : FactStatus
  isInfantOrSpecialGroupFood : FactStatus
  listsMainNutrientsAndContent : FactStatus
  nationalStandardHasSpecialRule : FactStatus
  compliesWithSpecialNationalStandardRule : FactStatus
  deriving DecidableEq, Repr

/-- 第67条：预包装食品标签须标明法定九项（国标另有规定从其规定），专供婴幼儿及特定人群主辅食品另须标明主要营养成分及含量。 -/
@[legal_model] def art67PrepackagedLabelModel :
    LegalModel (Art67PrepackagedLabelFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 67) "1"
    "预包装食品的包装上应当有标签。标签应当标明下列事项：\n\n（一）名称、规格、净含量、生产日期；\n\n（二）成分或者配料表；\n\n（三）生产者的名称、地址、联系方式；\n\n（四）保质期；\n\n（五）产品标准代号；\n\n（六）贮存条件；\n\n（七）所使用的食品添加剂在国家标准中的通用名称；\n\n（八）生产许可证编号；\n\n（九）法律、法规或者食品安全标准规定应当标明的其他事项。").literalModel
    "预包装食品须有标签；若食品安全国家标准对标注事项另有特别规定则从其规定，否则须齐全标明第1款九项；专供婴幼儿和特定人群主辅食品另须标明主要营养成分及其含量。"
    "第3款特别国标优先规则与第1款一般九项清晰分轨，第2款特定人群营养成分并列叠加。"
    (fun f =>
      let generalItems := FactStatus.all
        [f.item1NameSpecNetContentProdDate, f.item2IngredientsList,
         f.item3ProducerNameAddrContact, f.item4ShelfLife, f.item5ProductStandardCode,
         f.item6StorageConditions, f.item7AdditivesGenericNames, f.item8ProductionLicenseNo,
         f.item9OtherMandatoryItems]
      let baseItems :=
        match f.nationalStandardHasSpecialRule with
        | .established => f.compliesWithSpecialNationalStandardRule
        | .negated => generalItems
        | .undetermined => .undetermined
      FactStatus.all
        [f.hasLabelOnPackage, baseItems,
         f.isInfantOrSpecialGroupFood.not.or f.listsMainNutrientsAndContent])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 67) "2"
        "专供婴幼儿和其他特定人群的主辅食品，其标签还应当标明主要营养成分及其含量。")
        "第67条第2款规定婴幼儿及特定人群主辅食品主要营养成分标示。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 67) "3"
        "食品安全国家标准对标签标注事项另有规定的，从其规定。")
        "第67条第3款规定食品安全国家标准特别规定优先。"])

theorem art67_prepackaged_label_iff (f : Art67PrepackagedLabelFacts) :
    (art67PrepackagedLabelModel.expected f = .established ↔
      f.hasLabelOnPackage = .established ∧
      ((f.nationalStandardHasSpecialRule = .established ∧
        f.compliesWithSpecialNationalStandardRule = .established) ∨
       (f.nationalStandardHasSpecialRule = .negated ∧
        f.item1NameSpecNetContentProdDate = .established ∧ f.item2IngredientsList = .established ∧
        f.item3ProducerNameAddrContact = .established ∧ f.item4ShelfLife = .established ∧
        f.item5ProductStandardCode = .established ∧ f.item6StorageConditions = .established ∧
        f.item7AdditivesGenericNames = .established ∧ f.item8ProductionLicenseNo = .established ∧
        f.item9OtherMandatoryItems = .established)) ∧
      (f.isInfantOrSpecialGroupFood = .negated ∨ f.listsMainNutrientsAndContent = .established)) ∧
    (art67PrepackagedLabelModel.expected f = .negated ↔
      f.hasLabelOnPackage = .negated ∨
      (f.nationalStandardHasSpecialRule = .established ∧
       f.compliesWithSpecialNationalStandardRule = .negated) ∨
      (f.nationalStandardHasSpecialRule = .negated ∧
       (f.item1NameSpecNetContentProdDate = .negated ∨ f.item2IngredientsList = .negated ∨
        f.item3ProducerNameAddrContact = .negated ∨ f.item4ShelfLife = .negated ∨
        f.item5ProductStandardCode = .negated ∨ f.item6StorageConditions = .negated ∨
        f.item7AdditivesGenericNames = .negated ∨ f.item8ProductionLicenseNo = .negated ∨
        f.item9OtherMandatoryItems = .negated)) ∨
      (f.isInfantOrSpecialGroupFood = .established ∧ f.listsMainNutrientsAndContent = .negated)) := by
  rcases f with ⟨hl, i1, i2, i3, i4, i5, i6, i7, i8, i9, sp, nut, hasSp, spOk⟩
  cases hasSp <;>
    simp [art67PrepackagedLabelModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
      fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第68条散装食品销售标示核查输入。 -/
@[legal_model] structure Art68BulkSaleLabelFacts where
  sellsBulkFood : FactStatus
  labeledFoodName : FactStatus
  labeledProdDateOrBatch : FactStatus
  labeledShelfLife : FactStatus
  labeledOperatorNameAddrContact : FactStatus
  deriving DecidableEq, Repr

/-- 第68条：食品经营者销售散装食品须在容器、外包装上标明名称、生产日期/批号、保质期及生产经营者名称地址联系方式。 -/
@[legal_model] def art68BulkSaleLabelModel : LegalModel (Art68BulkSaleLabelFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 68) "1"
    "食品经营者销售散装食品，应当在散装食品的容器、外包装上标明食品的名称、生产日期或者生产批号、保质期以及生产经营者名称、地址、联系方式等内容。").literalModel
    "销售散装食品须在容器或外包装完整标明名称、生产日期或批号、保质期以及生产经营者名称地址联系方式四类内容。"
    "非散装食品销售不触发本条标示义务。"
    (fun f => f.sellsBulkFood.not.or (FactStatus.all
      [f.labeledFoodName, f.labeledProdDateOrBatch,
       f.labeledShelfLife, f.labeledOperatorNameAddrContact]))

theorem art68_bulk_sale_label_iff (f : Art68BulkSaleLabelFacts) :
    (art68BulkSaleLabelModel.expected f = .established ↔
      f.sellsBulkFood = .negated ∨
      (f.labeledFoodName = .established ∧ f.labeledProdDateOrBatch = .established ∧
       f.labeledShelfLife = .established ∧ f.labeledOperatorNameAddrContact = .established)) ∧
    (art68BulkSaleLabelModel.expected f = .negated ↔
      f.sellsBulkFood = .established ∧
      (f.labeledFoodName = .negated ∨ f.labeledProdDateOrBatch = .negated ∨
       f.labeledShelfLife = .negated ∨ f.labeledOperatorNameAddrContact = .negated)) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art68BulkSaleLabelModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第69条转基因食品标示核查输入。 -/
@[legal_model] structure Art69GmoLabelFacts where
  isGmoFood : FactStatus
  conspicuouslyMarkedPerRules : FactStatus
  deriving DecidableEq, Repr

/-- 第69条：生产经营转基因食品应当按照规定显著标示。 -/
@[legal_model] def art69GmoLabelModel : LegalModel (Art69GmoLabelFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 69) "1" "生产经营转基因食品应当按照规定显著标示。").literalModel
    "生产经营转基因食品须按规定显著标示；非转基因食品不触发本条强制标示义务。"
    "标示方式与范围依配套转基因管理规定作为外部合规事实。"
    (fun f => f.isGmoFood.not.or f.conspicuouslyMarkedPerRules)

theorem art69_gmo_label_iff (f : Art69GmoLabelFacts) :
    (art69GmoLabelModel.expected f = .established ↔
      f.isGmoFood = .negated ∨ f.conspicuouslyMarkedPerRules = .established) ∧
    (art69GmoLabelModel.expected f = .negated ↔
      f.isGmoFood = .established ∧ f.conspicuouslyMarkedPerRules = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art69GmoLabelModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fs_or_established_iff, fs_not_established_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第70条食品添加剂标签说明书与包装核查输入（精准衔接第67条第1款第1–6、8、9项）。 -/
@[legal_model] structure Art70AdditiveLabelFacts where
  hasLabelManualAndPackage : FactStatus
  art67Items1To6And8And9Present : FactStatus
  statesUsageScopeDosageMethod : FactStatus
  labelStatesFoodAdditiveWording : FactStatus
  deriving DecidableEq, Repr

/-- 第70条：食品添加剂须有标签、说明书和包装，载明第67条第1款第1–6、8、9项、使用范围用量使用方法，并在标签上载明“食品添加剂”字样。 -/
@[legal_model] def art70AdditiveLabelModel : LegalModel (Art70AdditiveLabelFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 70) "1"
    "食品添加剂应当有标签、说明书和包装。标签、说明书应当载明本法第六十七条第一款第一项至第六项、第八项、第九项规定的事项，以及食品添加剂的使用范围、用量、使用方法，并在标签上载明“食品添加剂”字样。").literalModel
    "食品添加剂须齐备标签、说明书和包装，载明第67条第1款除第7项外的八项内容及使用范围、用量、使用方法，且标签上必须标明“食品添加剂”字样。"
    "准确对应条文排除第67条第1款第7项而保留第1–6、8、9项的法定结构。"
    (fun f => FactStatus.all
      [f.hasLabelManualAndPackage, f.art67Items1To6And8And9Present,
       f.statesUsageScopeDosageMethod, f.labelStatesFoodAdditiveWording])
    (supporting :=
      [.related art67PrepackagedLabelModel.reading.source "第70条明文转致第67条第1款第1–6、8、9项。"])

theorem art70_additive_label_iff (f : Art70AdditiveLabelFacts) :
    (art70AdditiveLabelModel.expected f = .established ↔
      f.hasLabelManualAndPackage = .established ∧
      f.art67Items1To6And8And9Present = .established ∧
      f.statesUsageScopeDosageMethod = .established ∧
      f.labelStatesFoodAdditiveWording = .established) ∧
    (art70AdditiveLabelModel.expected f = .negated ↔
      f.hasLabelManualAndPackage = .negated ∨
      f.art67Items1To6And8And9Present = .negated ∨
      f.statesUsageScopeDosageMethod = .negated ∨
      f.labelStatesFoodAdditiveWording = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art70AdditiveLabelModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第71条标签说明书真实性、显著性与货签一致核查输入。 -/
@[legal_model] structure Art71LabelTruthfulnessFacts where
  containsFalseContent : FactStatus
  claimsDiseasePreventionOrTreatment : FactStatus
  clearAndDatesConspicuous : FactStatus
  productMatchesLabelAndManual : FactStatus
  deriving DecidableEq, Repr

/-- 第71条双输出：`(标签说明书内容与显著性合规, 允许上市销售——货签不符不得上市)`。 -/
@[legal_model] structure Art71LabelTruthfulnessResult where
  labelContentValid : FactStatus
  marketSalePermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第71条：标签说明书不得含虚假内容或涉及疾病预防治疗功能、须清楚显著标注生产日期保质期，货签不符不得上市销售。 -/
@[legal_model] def art71LabelTruthfulnessModel :
    LegalModel (Art71LabelTruthfulnessFacts → Art71LabelTruthfulnessResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 71) "1"
    "食品和食品添加剂的标签、说明书，不得含有虚假内容，不得涉及疾病预防、治疗功能。生产经营者对其提供的标签、说明书的内容负责。").literalModel
    "食品和食品添加剂标签说明书严禁虚假内容或疾病预防治疗功能宣称，须清楚明显且显著标注生产日期保质期；内容不符的禁止上市销售。"
    "标签合规与上市准入分项输出。"
    (fun f =>
      let contentOk := FactStatus.all
        [f.containsFalseContent.not, f.claimsDiseasePreventionOrTreatment.not,
         f.clearAndDatesConspicuous]
      { labelContentValid := contentOk
        marketSalePermitted := contentOk.and f.productMatchesLabelAndManual })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 71) "2"
        "食品和食品添加剂的标签、说明书应当清楚、明显，生产日期、保质期等事项应当显著标注，容易辨识。")
        "第71条第2款规定清楚明显及生产日期保质期显著标注。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 71) "3"
        "食品和食品添加剂与其标签、说明书的内容不符的，不得上市销售。")
        "第71条第3款规定货签不符不得上市销售。"])

theorem art71_label_truthfulness_iff (f : Art71LabelTruthfulnessFacts) :
    ((art71LabelTruthfulnessModel.expected f).labelContentValid = .established ↔
      f.containsFalseContent = .negated ∧
      f.claimsDiseasePreventionOrTreatment = .negated ∧
      f.clearAndDatesConspicuous = .established) ∧
    ((art71LabelTruthfulnessModel.expected f).labelContentValid = .negated ↔
      f.containsFalseContent = .established ∨
      f.claimsDiseasePreventionOrTreatment = .established ∨
      f.clearAndDatesConspicuous = .negated) ∧
    ((art71LabelTruthfulnessModel.expected f).marketSalePermitted = .established ↔
      f.containsFalseContent = .negated ∧
      f.claimsDiseasePreventionOrTreatment = .negated ∧
      f.clearAndDatesConspicuous = .established ∧
      f.productMatchesLabelAndManual = .established) ∧
    ((art71LabelTruthfulnessModel.expected f).marketSalePermitted = .negated ↔
      f.containsFalseContent = .established ∨
      f.claimsDiseasePreventionOrTreatment = .established ∨
      f.clearAndDatesConspicuous = .negated ∨
      f.productMatchesLabelAndManual = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art71LabelTruthfulnessModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_not_established_iff,
    fs_and_negated_iff, fs_not_negated_iff, and_assoc, or_assoc]

/-- 第72条依标签警示要求销售核查输入。 -/
@[legal_model] structure Art72WarningSaleFacts where
  labelHasWarningOrPrecaution : FactStatus
  soldPerWarningRequirements : FactStatus
  deriving DecidableEq, Repr

/-- 第72条：食品经营者应当按照食品标签标示的警示标志、警示说明或者注意事项的要求销售食品。 -/
@[legal_model] def art72WarningSaleModel : LegalModel (Art72WarningSaleFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 72) "1"
    "食品经营者应当按照食品标签标示的警示标志、警示说明或者注意事项的要求销售食品。").literalModel
    "食品标签载有警示标志、警示说明或注意事项时，经营者须严格按其要求销售。"
    "无相关警示标示时不触发额外约束。"
    (fun f => f.labelHasWarningOrPrecaution.not.or f.soldPerWarningRequirements)

theorem art72_warning_sale_iff (f : Art72WarningSaleFacts) :
    (art72WarningSaleModel.expected f = .established ↔
      f.labelHasWarningOrPrecaution = .negated ∨ f.soldPerWarningRequirements = .established) ∧
    (art72WarningSaleModel.expected f = .negated ↔
      f.labelHasWarningOrPrecaution = .established ∧ f.soldPerWarningRequirements = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art72WarningSaleModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fs_or_established_iff, fs_not_established_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第73条第2款非对称食品推荐主体类别。 -/
@[legal_model, legal_non_action] inductive RecommenderCategory where
  | regulatorOrOtherDept
  | foodTestingAgency
  | foodIndustryAssociation
  | consumerOrganization
  deriving DecidableEq, Repr

/-- 第73条食品广告真实合法与非对称推荐禁令核查输入。 -/
@[legal_model] structure Art73FoodAdvertisingFacts where
  adTruthfulAndLawful : FactStatus
  adContainsFalseContent : FactStatus
  adClaimsDiseasePreventionOrTreatment : FactStatus
  recommender : RecommenderCategory
  recommendsFoodToConsumers : FactStatus
  chargesFeeOrSeeksProfit : FactStatus
  deriving DecidableEq, Repr

/-- 第73条双输出：`(第1款食品广告内容合规, 第2款推荐行为合规——部门/检验机构/协会绝对禁止，消费者组织仅禁收费牟利)`。 -/
@[legal_model] structure Art73FoodAdvertisingResult where
  adContentCompliant : FactStatus
  recommendationCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第73条：食品广告真实合法不得虚假或涉疾病预防治疗；监管部门、检验机构、行业协会绝对禁止推荐食品，消费者组织不得收费或牟利推荐。 -/
@[legal_model] def art73FoodAdvertisingModel :
    LegalModel (Art73FoodAdvertisingFacts → Art73FoodAdvertisingResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 73) "2"
    "县级以上人民政府食品安全监督管理部门和其他有关部门以及食品检验机构、食品行业协会不得以广告或者其他形式向消费者推荐食品。消费者组织不得以收取费用或者其他牟取利益的方式向消费者推荐食品。").literalModel
    "食品广告须真实合法、无虚假内容且不涉及疾病预防治疗功能（亦被第79条保健食品广告直接引用）；第2款区分绝对禁荐主体（监管部门、检验机构、行业协会）与仅禁收费牟利推荐的消费者组织。"
    "精确刻画第73条第2款两句非对称主体禁令，避免将消费者组织无偿公益推荐误判为违法。"
    (fun f =>
      let recOk : FactStatus :=
        match f.recommender with
        | .consumerOrganization =>
          (f.recommendsFoodToConsumers.and f.chargesFeeOrSeeksProfit).not
        | _ => f.recommendsFoodToConsumers.not
      { adContentCompliant := FactStatus.all
          [f.adTruthfulAndLawful, f.adContainsFalseContent.not,
           f.adClaimsDiseasePreventionOrTreatment.not]
        recommendationCompliant := recOk })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 73) "1"
        "食品广告的内容应当真实合法，不得含有虚假内容，不得涉及疾病预防、治疗功能。食品生产经营者对食品广告内容的真实性、合法性负责。")
        "第73条第1款规定食品广告内容真实合法与禁止虚假及疾病宣称。"])

theorem art73_food_advertising_iff (f : Art73FoodAdvertisingFacts) :
    ((art73FoodAdvertisingModel.expected f).adContentCompliant = .established ↔
      f.adTruthfulAndLawful = .established ∧
      f.adContainsFalseContent = .negated ∧
      f.adClaimsDiseasePreventionOrTreatment = .negated) ∧
    ((art73FoodAdvertisingModel.expected f).adContentCompliant = .negated ↔
      f.adTruthfulAndLawful = .negated ∨
      f.adContainsFalseContent = .established ∨
      f.adClaimsDiseasePreventionOrTreatment = .established) ∧
    ((art73FoodAdvertisingModel.expected f).recommendationCompliant = .established ↔
      (f.recommender = .consumerOrganization ∧
       (f.recommendsFoodToConsumers = .negated ∨ f.chargesFeeOrSeeksProfit = .negated)) ∨
      (f.recommender ≠ .consumerOrganization ∧ f.recommendsFoodToConsumers = .negated)) ∧
    ((art73FoodAdvertisingModel.expected f).recommendationCompliant = .negated ↔
      (f.recommender = .consumerOrganization ∧
       f.recommendsFoodToConsumers = .established ∧ f.chargesFeeOrSeeksProfit = .established) ∨
      (f.recommender ≠ .consumerOrganization ∧ f.recommendsFoodToConsumers = .established)) := by
  rcases f with ⟨a, b, c, r, rec, fee⟩
  cases r <;>
    simp [art73FoodAdvertisingModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.and_eq_established_iff, fs_not_established_iff,
      fs_and_negated_iff, fs_not_negated_iff]

@[legal_model] def art73RecommenderCategoryListModel : LegalModel (List RecommenderCategory) :=
  art73FoodAdvertisingModel.withExpected
    [.regulatorOrOtherDept, .foodTestingAgency,
     .foodIndustryAssociation, .consumerOrganization]

@[legal_model] def art73RecommenderCategoryMapping : EnumerationMapping art73RecommenderCategoryListModel :=
  art73RecommenderCategoryListModel.mapAtoms
    [("县级以上人民政府食品安全监督管理部门和其他有关部门", .regulatorOrOtherDept),
     ("食品检验机构", .foodTestingAgency),
     ("食品行业协会", .foodIndustryAssociation),
     ("消费者组织", .consumerOrganization)]

/-! ## 第四章第四节 特殊食品（第74–83条） -/

/-- 第74条三类特殊食品范围核查输入。 -/
@[legal_model] structure Art74SpecialFoodScopeFacts where
  isHealthFood : FactStatus
  isFsmpMedicalFormula : FactStatus
  isInfantFormulaFood : FactStatus
  isOtherStatutorySpecialFood : FactStatus
  deriving DecidableEq, Repr

/-- 第74条：国家对保健食品、特殊医学用途配方食品和婴幼儿配方食品等特殊食品实行严格监督管理。 -/
@[legal_model] def art74SpecialFoodScopeModel :
    LegalModel (Art74SpecialFoodScopeFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 74) "1"
    "国家对保健食品、特殊医学用途配方食品和婴幼儿配方食品等特殊食品实行严格监督管理。").literalModel
    "属于保健食品、特殊医学用途配方食品、婴幼儿配方食品或其他法定特殊食品之一的，纳入特殊食品严格监管范围。"
    "四项情形任一成立即触发特殊食品严格监管。"
    (fun f => fsAny
      [f.isHealthFood, f.isFsmpMedicalFormula, f.isInfantFormulaFood, f.isOtherStatutorySpecialFood])

theorem art74_special_food_scope_iff (f : Art74SpecialFoodScopeFacts) :
    (art74SpecialFoodScopeModel.expected f = .established ↔
      f.isHealthFood = .established ∨ f.isFsmpMedicalFormula = .established ∨
      f.isInfantFormulaFood = .established ∨ f.isOtherStatutorySpecialFood = .established) ∧
    (art74SpecialFoodScopeModel.expected f = .negated ↔
      f.isHealthFood = .negated ∧ f.isFsmpMedicalFormula = .negated ∧
      f.isInfantFormulaFood = .negated ∧ f.isOtherStatutorySpecialFood = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art74SpecialFoodScopeModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fsAny, fs_or_established_iff, FactStatus.or_eq_negated_iff]

/-- 第75条保健食品功能依据、无危害与目录原料专用核查输入。 -/
@[legal_model] structure Art75HealthFoodBasisFacts where
  claimHasScientificBasis : FactStatus
  causesAcuteSubacuteOrChronicHarm : FactStatus
  usesCatalogExclusiveRawMaterial : FactStatus
  productIsHealthFood : FactStatus
  deriving DecidableEq, Repr

/-- 第75条双输出：`(保健功能声称科学且无危害, 目录原料专用合规——列入目录原料不得用于普通食品)`。 -/
@[legal_model] structure Art75HealthFoodBasisResult where
  functionClaimSafe : FactStatus
  catalogRawMaterialUsageValid : FactStatus
  deriving DecidableEq, Repr

/-- 第75条：保健食品声称保健功能须有科学依据且无急/亚急/慢性危害；列入保健食品原料目录的原料只能用于保健食品生产，不得用于其他食品生产。 -/
@[legal_model] def art75HealthFoodBasisModel :
    LegalModel (Art75HealthFoodBasisFacts → Art75HealthFoodBasisResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 75) "3"
    "保健食品原料目录应当包括原料名称、用量及其对应的功效；列入保健食品原料目录的原料只能用于保健食品生产，不得用于其他食品生产。").literalModel
    "保健食品功能声称须具备科学依据且不对人体产生急、亚急或慢性危害；列入保健食品原料目录的原料专用于保健食品生产，严禁用于其他食品生产。"
    "两项规则分别验证功能安全与原料专用边界。"
    (fun f =>
      { functionClaimSafe := f.claimHasScientificBasis.and f.causesAcuteSubacuteOrChronicHarm.not
        catalogRawMaterialUsageValid :=
          f.usesCatalogExclusiveRawMaterial.not.or f.productIsHealthFood })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 75) "1"
        "保健食品声称保健功能，应当具有科学依据，不得对人体产生急性、亚急性或者慢性危害。")
        "第75条第1款规定科学依据与无急/亚急/慢性危害。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 75) "2"
        "保健食品原料目录和允许保健食品声称的保健功能目录，由国务院食品安全监督管理部门会同国务院卫生行政部门、国家中医药管理部门制定、调整并公布。")
        "第75条第2款规定两目录三部门联合制定公布。"])

theorem art75_health_food_basis_iff (f : Art75HealthFoodBasisFacts) :
    ((art75HealthFoodBasisModel.expected f).functionClaimSafe = .established ↔
      f.claimHasScientificBasis = .established ∧ f.causesAcuteSubacuteOrChronicHarm = .negated) ∧
    ((art75HealthFoodBasisModel.expected f).functionClaimSafe = .negated ↔
      f.claimHasScientificBasis = .negated ∨ f.causesAcuteSubacuteOrChronicHarm = .established) ∧
    ((art75HealthFoodBasisModel.expected f).catalogRawMaterialUsageValid = .established ↔
      f.usesCatalogExclusiveRawMaterial = .negated ∨ f.productIsHealthFood = .established) ∧
    ((art75HealthFoodBasisModel.expected f).catalogRawMaterialUsageValid = .negated ↔
      f.usesCatalogExclusiveRawMaterial = .established ∧ f.productIsHealthFood = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art75HealthFoodBasisModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第76条保健食品注册与两级备案三轨分流核查输入。 -/
@[legal_model] structure Art76HealthFoodTrackFacts where
  usesOutsideCatalogRawMaterial : FactStatus
  isFirstTimeImport : FactStatus
  isVitaminOrMineralSupplement : FactStatus
  isImportedHealthFood : FactStatus
  approvedInExportingCountry : FactStatus
  deriving DecidableEq, Repr

/-- 第76条四输出：`(须国务院注册, 须国务院备案, 须省级备案, 进口保健食品出口国准许上市合规)`。 -/
@[legal_model] structure Art76HealthFoodTrackResult where
  requiresCentralRegistration : FactStatus
  requiresCentralFiling : FactStatus
  requiresProvincialFiling : FactStatus
  importOriginApprovalValid : FactStatus
  deriving DecidableEq, Repr

/-- 第76条：使用目录外原料或首次进口（非维生素矿物质补充剂）须国务院注册；首次进口属补充维生素矿物质等营养物质须国务院备案；其余报省级备案；进口须获出口国主管部门准许上市。 -/
@[legal_model] def art76HealthFoodTrackModel :
    LegalModel (Art76HealthFoodTrackFacts → Art76HealthFoodTrackResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 76) "1"
    "使用保健食品原料目录以外原料的保健食品和首次进口的保健食品应当经国务院食品安全监督管理部门注册。但是，首次进口的保健食品中属于补充维生素、矿物质等营养物质的，应当报国务院食品安全监督管理部门备案。其他保健食品应当报省、自治区、直辖市人民政府食品安全监督管理部门备案。").literalModel
    "保健食品严格三轨分流：目录外原料或非营养素补充剂首次进口走国务院注册；目录内原料的首次进口维生素矿物质补充剂走国务院备案；其余（目录内非首次进口）走省级备案；凡进口保健食品另须已获出口国主管部门准许上市。"
    "三轨在确定事实下互斥完备。"
    (fun f =>
      let reg := f.usesOutsideCatalogRawMaterial.or
        (f.isFirstTimeImport.and f.isVitaminOrMineralSupplement.not)
      let centralFile := FactStatus.all
        [f.usesOutsideCatalogRawMaterial.not, f.isFirstTimeImport, f.isVitaminOrMineralSupplement]
      let provFile := f.usesOutsideCatalogRawMaterial.not.and f.isFirstTimeImport.not
      { requiresCentralRegistration := reg
        requiresCentralFiling := centralFile
        requiresProvincialFiling := provFile
        importOriginApprovalValid := f.isImportedHealthFood.not.or f.approvedInExportingCountry })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 76) "2" "进口的保健食品应当是出口国（地区）主管部门准许上市销售的产品。")
        "第76条第2款规定进口保健食品出口国准许上市前置条件。"])

theorem art76_health_food_track_iff (f : Art76HealthFoodTrackFacts) :
    ((art76HealthFoodTrackModel.expected f).requiresCentralRegistration = .established ↔
      f.usesOutsideCatalogRawMaterial = .established ∨
      (f.isFirstTimeImport = .established ∧ f.isVitaminOrMineralSupplement = .negated)) ∧
    ((art76HealthFoodTrackModel.expected f).requiresCentralRegistration = .negated ↔
      f.usesOutsideCatalogRawMaterial = .negated ∧
      (f.isFirstTimeImport = .negated ∨ f.isVitaminOrMineralSupplement = .established)) ∧
    ((art76HealthFoodTrackModel.expected f).requiresCentralFiling = .established ↔
      f.usesOutsideCatalogRawMaterial = .negated ∧
      f.isFirstTimeImport = .established ∧
      f.isVitaminOrMineralSupplement = .established) ∧
    ((art76HealthFoodTrackModel.expected f).requiresCentralFiling = .negated ↔
      f.usesOutsideCatalogRawMaterial = .established ∨
      f.isFirstTimeImport = .negated ∨
      f.isVitaminOrMineralSupplement = .negated) ∧
    ((art76HealthFoodTrackModel.expected f).requiresProvincialFiling = .established ↔
      f.usesOutsideCatalogRawMaterial = .negated ∧ f.isFirstTimeImport = .negated) ∧
    ((art76HealthFoodTrackModel.expected f).requiresProvincialFiling = .negated ↔
      f.usesOutsideCatalogRawMaterial = .established ∨ f.isFirstTimeImport = .established) ∧
    ((art76HealthFoodTrackModel.expected f).importOriginApprovalValid = .established ↔
      f.isImportedHealthFood = .negated ∨ f.approvedInExportingCountry = .established) ∧
    ((art76HealthFoodTrackModel.expected f).importOriginApprovalValid = .negated ↔
      f.isImportedHealthFood = .established ∧ f.approvedInExportingCountry = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art76HealthFoodTrackModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第77条保健食品注册审评与备案材料核查输入。 -/
@[legal_model] structure Art77HealthFoodDossierFacts where
  isRegistrationTrack : FactStatus
  submittedRegistrationDossierAndSamples : FactStatus
  meetsSafetyAndFunctionClaim : FactStatus
  grantedRegistration : FactStatus
  refusedWithWrittenReasons : FactStatus
  usedOutsideCatalogRawMaterial : FactStatus
  addedRawMaterialToCatalogTimely : FactStatus
  submittedFilingDossier : FactStatus
  deriving DecidableEq, Repr

/-- 第77条：注册轨须提交研发配方工艺安全功能评价材料及样品，审评符合准予注册（涉目录外原料及时纳入目录），不符合书面说明理由；备案轨须提交备案材料。 -/
@[legal_model] def art77HealthFoodDossierModel :
    LegalModel (Art77HealthFoodDossierFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 77) "1"
    "依法应当注册的保健食品，注册时应当提交保健食品的研发报告、产品配方、生产工艺、安全性和保健功能评价、标签、说明书等材料及样品，并提供相关证明文件。国务院食品安全监督管理部门经组织技术审评，对符合安全和功能声称要求的，准予注册；对不符合要求的，不予注册并书面说明理由。对使用保健食品原料目录以外原料的保健食品作出准予注册决定的，应当及时将该原料纳入保健食品原料目录。").literalModel
    "保健食品注册与备案按轨核查材料完整性与审评程序；准予使用目录外原料注册的须及时将该原料纳入保健食品原料目录。"
    "注册轨与备案轨由 `isRegistrationTrack` 明确分流。"
    (fun f =>
      match f.isRegistrationTrack with
      | .established =>
        let decOk : FactStatus :=
          match f.meetsSafetyAndFunctionClaim with
          | .established =>
            f.grantedRegistration.and
              (f.usedOutsideCatalogRawMaterial.not.or f.addedRawMaterialToCatalogTimely)
          | .negated => f.refusedWithWrittenReasons
          | .undetermined => .undetermined
        f.submittedRegistrationDossierAndSamples.and decOk
      | .negated => f.submittedFilingDossier
      | .undetermined => .undetermined)
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 77) "2"
        "依法应当备案的保健食品，备案时应当提交产品配方、生产工艺、标签、说明书以及表明产品安全性和保健功能的材料。")
        "第77条第2款规定保健食品备案材料要求。"])

theorem art77_health_food_dossier_iff (f : Art77HealthFoodDossierFacts) :
    (art77HealthFoodDossierModel.expected f = .established ↔
      (f.isRegistrationTrack = .established ∧
       f.submittedRegistrationDossierAndSamples = .established ∧
       ((f.meetsSafetyAndFunctionClaim = .established ∧ f.grantedRegistration = .established ∧
         (f.usedOutsideCatalogRawMaterial = .negated ∨
          f.addedRawMaterialToCatalogTimely = .established)) ∨
        (f.meetsSafetyAndFunctionClaim = .negated ∧ f.refusedWithWrittenReasons = .established))) ∨
      (f.isRegistrationTrack = .negated ∧ f.submittedFilingDossier = .established)) ∧
    (art77HealthFoodDossierModel.expected f = .negated ↔
      (f.isRegistrationTrack = .established ∧
       (f.submittedRegistrationDossierAndSamples = .negated ∨
        (f.meetsSafetyAndFunctionClaim = .established ∧
         (f.grantedRegistration = .negated ∨
          (f.usedOutsideCatalogRawMaterial = .established ∧
           f.addedRawMaterialToCatalogTimely = .negated))) ∨
        (f.meetsSafetyAndFunctionClaim = .negated ∧ f.refusedWithWrittenReasons = .negated))) ∨
      (f.isRegistrationTrack = .negated ∧ f.submittedFilingDossier = .negated)) := by
  rcases f with ⟨reg, sub, meets, gr, ref, out, add, fil⟩
  cases reg <;> cases meets <;>
    simp [art77HealthFoodDossierModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
      fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第78条保健食品标签说明书强制声明与一致性核查输入。 -/
@[legal_model] structure Art78HealthFoodLabelFacts where
  claimsDiseasePreventionOrTreatment : FactStatus
  contentTruthfulAndMatchesRegOrFiling : FactStatus
  listsTargetUnsuitableAndKeyIngredients : FactStatus
  declaresCannotReplaceMedicine : FactStatus
  actualFunctionAndIngredientsMatchLabel : FactStatus
  deriving DecidableEq, Repr

/-- 第78条：保健食品标签说明书不得涉疾病预防治疗，须真实且与注册备案一致、载明适宜不适宜人群与功效成分、声明“本品不能代替药物”，且功能成分与标签一致。 -/
@[legal_model] def art78HealthFoodLabelModel : LegalModel (Art78HealthFoodLabelFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 78) "1"
    "保健食品的标签、说明书不得涉及疾病预防、治疗功能，内容应当真实，与注册或者备案的内容相一致，载明适宜人群、不适宜人群、功效成分或者标志性成分及其含量等，并声明“本品不能代替药物”。保健食品的功能和成分应当与标签、说明书相一致。").literalModel
    "保健食品标签说明书须不涉疾病宣称、真实且与注册备案一致、载明人群与功效成分、明示“本品不能代替药物”，且实际功能与成分须与标签一致。"
    "五项强制标签要求缺一不可。"
    (fun f => FactStatus.all
      [f.claimsDiseasePreventionOrTreatment.not, f.contentTruthfulAndMatchesRegOrFiling,
       f.listsTargetUnsuitableAndKeyIngredients, f.declaresCannotReplaceMedicine,
       f.actualFunctionAndIngredientsMatchLabel])

theorem art78_health_food_label_iff (f : Art78HealthFoodLabelFacts) :
    (art78HealthFoodLabelModel.expected f = .established ↔
      f.claimsDiseasePreventionOrTreatment = .negated ∧
      f.contentTruthfulAndMatchesRegOrFiling = .established ∧
      f.listsTargetUnsuitableAndKeyIngredients = .established ∧
      f.declaresCannotReplaceMedicine = .established ∧
      f.actualFunctionAndIngredientsMatchLabel = .established) ∧
    (art78HealthFoodLabelModel.expected f = .negated ↔
      f.claimsDiseasePreventionOrTreatment = .established ∨
      f.contentTruthfulAndMatchesRegOrFiling = .negated ∨
      f.listsTargetUnsuitableAndKeyIngredients = .negated ∨
      f.declaresCannotReplaceMedicine = .negated ∨
      f.actualFunctionAndIngredientsMatchLabel = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art78HealthFoodLabelModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_not_established_iff,
    fs_and_negated_iff, fs_not_negated_iff]

/-- 第79条保健食品广告审查批准核查输入（直接衔接第73条第1款）。 -/
@[legal_model] structure Art79HealthFoodAdFacts where
  art73AdFacts : Art73FoodAdvertisingFacts
  declaresCannotReplaceMedicine : FactStatus
  approvedByProducerProvincialFoodSafetyAdmin : FactStatus
  provincialCatalogAndContentPublished : FactStatus
  deriving DecidableEq, Repr

/-- 第79条双输出：`(保健食品广告内容与省级批准合规, 省级批准目录与内容公开更新合规)`。 -/
@[legal_model] structure Art79HealthFoodAdResult where
  adCompliant : FactStatus
  provincialPublicationValid : FactStatus
  deriving DecidableEq, Repr

/-- 第79条：保健食品广告除须符合第73条第1款外，还须声明“本品不能代替药物”并经生产企业所在地省级食安监管部门审查批准。 -/
@[legal_model] def art79HealthFoodAdModel :
    LegalModel (Art79HealthFoodAdFacts → Art79HealthFoodAdResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 79) "1"
    "保健食品广告除应当符合本法第七十三条第一款的规定外，还应当声明“本品不能代替药物”；其内容应当经生产企业所在地省、自治区、直辖市人民政府食品安全监督管理部门审查批准，取得保健食品广告批准文件。省、自治区、直辖市人民政府食品安全监督管理部门应当公布并及时更新已经批准的保健食品广告目录以及批准的广告内容。").literalModel
    "保健食品广告直接调用第73条第1款一般广告合规条件，并叠加“本品不能代替药物”强制声明与生产企业所在地省级食安监管部门广告批准文件要求。"
    "广告主体合规与省级监管公开义务分项刻画。"
    (fun f =>
      { adCompliant := FactStatus.all
          [(art73FoodAdvertisingModel.expected f.art73AdFacts).adContentCompliant,
           f.declaresCannotReplaceMedicine,
           f.approvedByProducerProvincialFoodSafetyAdmin]
        provincialPublicationValid := f.provincialCatalogAndContentPublished })
    (supporting :=
      [.related art73FoodAdvertisingModel.reading.source "第79条明文转致第73条第1款广告一般规范。"])

theorem art79_health_food_ad_iff (f : Art79HealthFoodAdFacts) :
    ((art79HealthFoodAdModel.expected f).adCompliant = .established ↔
      (art73FoodAdvertisingModel.expected f.art73AdFacts).adContentCompliant = .established ∧
      f.declaresCannotReplaceMedicine = .established ∧
      f.approvedByProducerProvincialFoodSafetyAdmin = .established) ∧
    ((art79HealthFoodAdModel.expected f).adCompliant = .negated ↔
      (art73FoodAdvertisingModel.expected f.art73AdFacts).adContentCompliant = .negated ∨
      f.declaresCannotReplaceMedicine = .negated ∨
      f.approvedByProducerProvincialFoodSafetyAdmin = .negated) ∧
    ((art79HealthFoodAdModel.expected f).provincialPublicationValid = .established ↔
      f.provincialCatalogAndContentPublished = .established) ∧
    ((art79HealthFoodAdModel.expected f).provincialPublicationValid = .negated ↔
      f.provincialCatalogAndContentPublished = .negated) := by
  rcases f with ⟨a73, d, p, pub⟩
  simp [art79HealthFoodAdModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第80条特殊医学用途配方食品注册与广告核查输入。 -/
@[legal_model] structure Art80FsmpFacts where
  registeredWithCentralFoodSafetyAdmin : FactStatus
  submittedFormulaProcessSafetyNutritionClinicalDossier : FactStatus
  publishesAd : FactStatus
  compliesWithDrugAdLaws : FactStatus
  deriving DecidableEq, Repr

/-- 第80条：特医食品须经国务院食安监管部门注册并提交安全性、营养充足性及临床效果材料；广告适用药品广告管理规定。 -/
@[legal_model] def art80FsmpModel : LegalModel (Art80FsmpFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 80) "1"
    "特殊医学用途配方食品应当经国务院食品安全监督管理部门注册。注册时，应当提交产品配方、生产工艺、标签、说明书以及表明产品安全性、营养充足性和特殊医学用途临床效果的材料。").literalModel
    "特医食品须提交完整安全营养临床材料并经国务院食安监管部门注册；发布广告时须适用广告法及其他法律行政法规关于药品广告管理的规定。"
    "未发布广告时不触发第2款药品广告管理规则。"
    (fun f => FactStatus.all
      [f.registeredWithCentralFoodSafetyAdmin,
       f.submittedFormulaProcessSafetyNutritionClinicalDossier,
       f.publishesAd.not.or f.compliesWithDrugAdLaws])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 80) "2"
        "特殊医学用途配方食品广告适用《中华人民共和国广告法》和其他法律、行政法规关于药品广告管理的规定。")
        "第80条第2款规定特医食品广告适用药品广告管理规定。"])

theorem art80_fsmp_iff (f : Art80FsmpFacts) :
    (art80FsmpModel.expected f = .established ↔
      f.registeredWithCentralFoodSafetyAdmin = .established ∧
      f.submittedFormulaProcessSafetyNutritionClinicalDossier = .established ∧
      (f.publishesAd = .negated ∨ f.compliesWithDrugAdLaws = .established)) ∧
    (art80FsmpModel.expected f = .negated ↔
      f.registeredWithCentralFoodSafetyAdmin = .negated ∨
      f.submittedFormulaProcessSafetyNutritionClinicalDossier = .negated ∨
      (f.publishesAd = .established ∧ f.compliesWithDrugAdLaws = .negated)) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art80FsmpModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第81条婴幼儿配方食品品类（含2025年修正新增的婴幼儿配方液态乳）。 -/
@[legal_model, legal_non_action] inductive InfantFormulaKind where
  | infantFormulaMilkPowder
  | infantFormulaLiquidMilk
  | otherInfantFormulaFood
  deriving DecidableEq, Repr

/-- 第81条婴幼儿配方食品生产控制、配方注册与双禁令核查输入（含2025年修正液态乳规则）。 -/
@[legal_model] structure Art81InfantFormulaFacts where
  kind : InfantFormulaKind
  fullProcessControlAndBatchTest : FactStatus
  rawMaterialsAndNutritionCompliant : FactStatus
  filedMaterialsFormulaLabelWithProvince : FactStatus
  formulaRegisteredWithCentralAdmin : FactStatus
  producedByRepackaging : FactStatus
  sameEnterpriseSameFormulaDifferentBrands : FactStatus
  deriving DecidableEq, Repr

/-- 第81条双输出：`(全过程控制与省级备案合规, 乳粉及2025年新增液态乳国务院配方注册及禁分装/禁同配方多品牌合规)`。 -/
@[legal_model] structure Art81InfantFormulaResult where
  generalProductionAndFilingValid : FactStatus
  powderAndLiquidMilkStrictRulesValid : FactStatus
  deriving DecidableEq, Repr

/-- 第81条（2025年修正）：全过程质量控制、逐批检验与省级备案；婴幼儿配方乳粉及新增的婴幼儿配方液态乳须国务院配方注册，且严禁分装生产与同一企业同配方多品牌。 -/
@[legal_model] def art81InfantFormulaModel :
    LegalModel (Art81InfantFormulaFacts → Art81InfantFormulaResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 81) "4"
    "婴幼儿配方乳粉、婴幼儿配方液态乳的产品配方应当经国务院食品安全监督管理部门注册。注册时，应当提交配方研发报告和其他表明配方科学性、安全性的材料。").literalModel
    "全部婴幼儿配方食品均须全过程质量控制、逐批检验、原料营养达标并向省级食安监管部门备案；婴幼儿配方乳粉及2025年修正新增的婴幼儿配方液态乳另须国务院配方注册，且绝对禁止分装生产及同一企业同配方生产不同品牌。"
    "精确刻画2025年9月12日修正案将“婴幼儿配方液态乳”纳入第4款注册与第5款双禁令的现行法口径。"
    (fun f =>
      let strictTrack : FactStatus :=
        match f.kind with
        | .infantFormulaMilkPowder | .infantFormulaLiquidMilk =>
          FactStatus.all
            [f.formulaRegisteredWithCentralAdmin,
             f.producedByRepackaging.not,
             f.sameEnterpriseSameFormulaDifferentBrands.not]
        | .otherInfantFormulaFood => .established
      { generalProductionAndFilingValid := FactStatus.all
          [f.fullProcessControlAndBatchTest, f.rawMaterialsAndNutritionCompliant,
           f.filedMaterialsFormulaLabelWithProvince]
        powderAndLiquidMilkStrictRulesValid := strictTrack })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 81) "1"
        "婴幼儿配方食品生产企业应当实施从原料进厂到成品出厂的全过程质量控制，对出厂的婴幼儿配方食品实施逐批检验，保证食品安全。")
        "第81条第1款规定全过程质量控制与逐批检验。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 81) "2"
        "生产婴幼儿配方食品使用的生鲜乳、辅料等食品原料、食品添加剂等，应当符合法律、行政法规的规定和食品安全国家标准，保证婴幼儿生长发育所需的营养成分。")
        "第81条第2款规定原料与营养成分要求。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 81) "3"
        "婴幼儿配方食品生产企业应当将食品原料、食品添加剂、产品配方及标签等事项向省、自治区、直辖市人民政府食品安全监督管理部门备案。")
        "第81条第3款规定省级备案义务。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 81) "5"
        "不得以分装方式生产婴幼儿配方乳粉、婴幼儿配方液态乳，同一企业不得用同一配方生产不同品牌的婴幼儿配方乳粉、婴幼儿配方液态乳。")
        "第81条第5款（2025年修正）规定乳粉与液态乳禁分装及禁同企同配方多品牌。"])

theorem art81_infant_formula_iff (f : Art81InfantFormulaFacts) :
    ((art81InfantFormulaModel.expected f).generalProductionAndFilingValid = .established ↔
      f.fullProcessControlAndBatchTest = .established ∧
      f.rawMaterialsAndNutritionCompliant = .established ∧
      f.filedMaterialsFormulaLabelWithProvince = .established) ∧
    ((art81InfantFormulaModel.expected f).generalProductionAndFilingValid = .negated ↔
      f.fullProcessControlAndBatchTest = .negated ∨
      f.rawMaterialsAndNutritionCompliant = .negated ∨
      f.filedMaterialsFormulaLabelWithProvince = .negated) ∧
    ((art81InfantFormulaModel.expected f).powderAndLiquidMilkStrictRulesValid = .established ↔
      f.kind = .otherInfantFormulaFood ∨
      ((f.kind = .infantFormulaMilkPowder ∨ f.kind = .infantFormulaLiquidMilk) ∧
       f.formulaRegisteredWithCentralAdmin = .established ∧
       f.producedByRepackaging = .negated ∧
       f.sameEnterpriseSameFormulaDifferentBrands = .negated)) ∧
    ((art81InfantFormulaModel.expected f).powderAndLiquidMilkStrictRulesValid = .negated ↔
      (f.kind = .infantFormulaMilkPowder ∨ f.kind = .infantFormulaLiquidMilk) ∧
      (f.formulaRegisteredWithCentralAdmin = .negated ∨
       f.producedByRepackaging = .established ∨
       f.sameEnterpriseSameFormulaDifferentBrands = .established)) := by
  rcases f with ⟨k, a, b, c, reg, rep, same⟩
  cases k <;>
    simp [art81InfantFormulaModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.and_eq_established_iff, fs_not_established_iff,
      fs_and_negated_iff, fs_not_negated_iff]

@[legal_model] def art81InfantFormulaKindListModel : LegalModel (List InfantFormulaKind) :=
  art81InfantFormulaModel.withExpected
    [.infantFormulaMilkPowder, .infantFormulaLiquidMilk, .otherInfantFormulaFood]

@[legal_model] def art81InfantFormulaKindMapping : EnumerationMapping art81InfantFormulaKindListModel :=
  art81InfantFormulaKindListModel.mapAtoms
    [("婴幼儿配方乳粉", .infantFormulaMilkPowder),
     ("婴幼儿配方液态乳", .infantFormulaLiquidMilk),
     ("婴幼儿配方食品", .otherInfantFormulaFood)]

/-- 第82条四类特殊食品注册人备案人责任与目录公开核查输入（含2025年修正液态乳）。 -/
@[legal_model] structure Art82SpecialFoodRegistrantFacts where
  submittedMaterialsTruthful : FactStatus
  provincialOrAbovePublishedDirectory : FactStatus
  protectedEnterpriseTradeSecrets : FactStatus
  producedPerRegisteredOrFiledFormulaAndProcess : FactStatus
  deriving DecidableEq, Repr

/-- 第82条（2025年修正）：保健食品、特医食品、婴幼儿配方乳粉及婴幼儿配方液态乳注册人/备案人须对材料真实性负责并按注册备案配方工艺生产，省级以上监管部门须及时公布目录并保守商业秘密。 -/
@[legal_model] def art82SpecialFoodRegistrantModel :
    LegalModel (Art82SpecialFoodRegistrantFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 82) "1"
    "保健食品、特殊医学用途配方食品、婴幼儿配方乳粉、婴幼儿配方液态乳的注册人或者备案人应当对其提交材料的真实性负责。").literalModel
    "四类特殊食品（含2025年新增婴幼儿配方液态乳）须同时落实提交材料真实、省级以上目录公开、企业商业秘密保密及严格按注册备案配方工艺组织生产四项要件。"
    "完整覆盖第82条2025年修正后三款规范。"
    (fun f => FactStatus.all
      [f.submittedMaterialsTruthful, f.provincialOrAbovePublishedDirectory,
       f.protectedEnterpriseTradeSecrets, f.producedPerRegisteredOrFiledFormulaAndProcess])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 82) "2"
        "省级以上人民政府食品安全监督管理部门应当及时公布注册或者备案的保健食品、特殊医学用途配方食品、婴幼儿配方乳粉、婴幼儿配方液态乳目录，并对注册或者备案中获知的企业商业秘密予以保密。")
        "第82条第2款（2025年修正）规定目录公布与商业秘密保密。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 82) "3"
        "保健食品、特殊医学用途配方食品、婴幼儿配方乳粉、婴幼儿配方液态乳生产企业应当按照注册或者备案的产品配方、生产工艺等技术要求组织生产。")
        "第82条第3款（2025年修正）规定按注册备案配方工艺生产。"])

theorem art82_special_food_registrant_iff (f : Art82SpecialFoodRegistrantFacts) :
    (art82SpecialFoodRegistrantModel.expected f = .established ↔
      f.submittedMaterialsTruthful = .established ∧
      f.provincialOrAbovePublishedDirectory = .established ∧
      f.protectedEnterpriseTradeSecrets = .established ∧
      f.producedPerRegisteredOrFiledFormulaAndProcess = .established) ∧
    (art82SpecialFoodRegistrantModel.expected f = .negated ↔
      f.submittedMaterialsTruthful = .negated ∨
      f.provincialOrAbovePublishedDirectory = .negated ∨
      f.protectedEnterpriseTradeSecrets = .negated ∨
      f.producedPerRegisteredOrFiledFormulaAndProcess = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art82SpecialFoodRegistrantModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第83条特殊食品GMP体系与自查报告核查输入。 -/
@[legal_model] structure Art83SpecialFoodGmpFacts where
  establishedGmpQualitySystem : FactStatus
  regularlySelfCheckedAndEffective : FactStatus
  submittedSelfCheckReportToCountyAdmin : FactStatus
  deriving DecidableEq, Repr

/-- 第83条：特殊食品及特定人群主辅食品生产企业按GMP建立质量管理体系、定期自查保证有效运行并向县级食安监管部门提交自查报告。 -/
@[legal_model] def art83SpecialFoodGmpModel : LegalModel (Art83SpecialFoodGmpFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 83) "1"
    "生产保健食品，特殊医学用途配方食品、婴幼儿配方食品和其他专供特定人群的主辅食品的企业，应当按照良好生产规范的要求建立与所生产食品相适应的生产质量管理体系，定期对该体系的运行情况进行自查，保证其有效运行，并向所在地县级人民政府食品安全监督管理部门提交自查报告。").literalModel
    "生产特殊食品及其他特定人群主辅食品的企业须按GMP建立质量管理体系、定期自查确保有效运行，并向所在地县级食安监管部门提交自查报告。"
    "区别于第48条对一般企业的GMP鼓励，本条对特殊食品企业设定强制性GMP及县级报告义务。"
    (fun f => FactStatus.all
      [f.establishedGmpQualitySystem, f.regularlySelfCheckedAndEffective,
       f.submittedSelfCheckReportToCountyAdmin])

theorem art83_special_food_gmp_iff (f : Art83SpecialFoodGmpFacts) :
    (art83SpecialFoodGmpModel.expected f = .established ↔
      f.establishedGmpQualitySystem = .established ∧
      f.regularlySelfCheckedAndEffective = .established ∧
      f.submittedSelfCheckReportToCountyAdmin = .established) ∧
    (art83SpecialFoodGmpModel.expected f = .negated ↔
      f.establishedGmpQualitySystem = .negated ∨
      f.regularlySelfCheckedAndEffective = .negated ∨
      f.submittedSelfCheckReportToCountyAdmin = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art83SpecialFoodGmpModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

end CnLaw.Semantics.Administrative.FoodSafety.LabelsAdsAndSpecialFoods
