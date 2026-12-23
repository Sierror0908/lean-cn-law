import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Administrative.FoodSafety.GeneralAndRiskStandards
import CnLaw.Semantics.Administrative.FoodSafety.CateringChecks

/-!
# 《中华人民共和国食品安全法》食品生产经营一般规定与过程控制（第33–34、36–40、42–62条）

2025 年 9 月 12 日修正，自 2025 年 12 月 1 日起施行（全国目录 `cn_04_052`）。
本模块严格避开主分支既有第 35、63 条及开放 PR 占用的第 41 条，独立覆盖其余 28 条实质规则：

1. **第四章第一节 一般规定（第33–34、36–40、42–43条）**：
   - 第33条：食品生产经营十一项基本条件与非食品生产经营者贮存运输装卸适用第6项双轨规则；
   - 第34条：十三项绝对禁止生产经营行为（并被第55条第2款直接衔接）；
   - 第36条：小作坊与食品摊贩合规底线及省级具体管理办法；
   - 第37条：“三新”产品安全性评估与60日审查许可/书面说理（附“自收到申请之日起六十日内”起算日双候选解释与分歧域证明）；
   - 第38条：禁添药品但允许按传统既是食品又是中药材目录物质例外；
   - 第39–40条：食品添加剂生产许可、技术必要性与风险评估双前提及依国标使用；
   - 第42–43条：全程追溯体系与协作机制、规模化连锁配送与食安责任保险鼓励。
2. **第四章第二节 生产经营过程控制（第44–62条）**：
   - 第44–48条：企业食安制度与管理人员考核免收费抽考、从业人员健康禁忌与年度健康证明、生产四项过程控制、自查整改与潜在事故风险停产报告二级响应、GMP/HACCP 认证免费跟踪调查及撤销公告；
   - 第49条：食用农产品农业投入品安全间隔期/休药期及蔬菜瓜果茶叶中草药禁剧毒高毒农药；
   - 第50–53条：进货查验、无合格证食品原料依标检验、精确公历 `TimePeriod.Ymd` 保存期限（保质期满后6个自然月或无明确保质期2个自然年，附起算日双候选解释与分歧域证明）、出厂检验记录、统一配送总部查验例外及批发销售记录；
   - 第54–62条：贮存清库与散装标示、餐饮原料控制（直接调用第34条第6项）、餐饮设施及委托合格集中消毒单位、集中用餐食堂与当餐加工供餐单位、集中消毒单位逐批检验及独立包装标示、食品添加剂出厂与进货查验记录（直接衔接第50条保存期限）、市场开办者及网络食品交易第三方平台实名登记/查证/制止报告/严重违法停服二级响应。
-/

namespace CnLaw.Semantics.Administrative.FoodSafety.ProductionAndProcessControl

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.Administrative.FoodSafety.GeneralAndRiskStandards

/-- 精确公历自然月保存期核验（排除起算日对应日口径）：记录须保存至起算日期满 `months` 个自然月之日（含）或之后。 -/
@[legal_auxiliary "精确自然月保存期限核验助手（排除起算日口径，无效日期失败关闭为未决，倒置日期判定否定）"]
def retainedAtLeastMonths (baseDate retainedUntil : Ymd) (months : Nat) : FactStatus :=
  if !baseDate.valid || !retainedUntil.valid then .undetermined
  else if retainedUntil.lt baseDate then .negated
  else
    match baseDate.addMonthsClamped? months with
    | none => .undetermined
    | some minEnd => FactStatus.ofBool (minEnd.le retainedUntil)

/-- 精确公历自然月保存期核验（计入起算日字面口径，供候选解释对照）。 -/
@[legal_auxiliary "精确自然月保存期限核验助手（计入起算日口径，供候选解释对照）"]
def retainedAtLeastMonthsInclusive (baseDate retainedUntil : Ymd) (months : Nat) : FactStatus :=
  if !baseDate.valid || !retainedUntil.valid then .undetermined
  else if retainedUntil.lt baseDate then .negated
  else
    match baseDate.addMonthsInclusive? months with
    | none => .undetermined
    | some minEnd => FactStatus.ofBool (minEnd.le retainedUntil)

/-- 精确公历自然年保存期核验（排除起算日对应日口径）：记录须保存至起算日期满 `years` 个自然年之日（含）或之后。 -/
@[legal_auxiliary "精确自然年保存期限核验助手（排除起算日口径，无效日期失败关闭为未决，倒置日期判定否定）"]
def retainedAtLeastYears (baseDate retainedUntil : Ymd) (years : Nat) : FactStatus :=
  if !baseDate.valid || !retainedUntil.valid then .undetermined
  else if retainedUntil.lt baseDate then .negated
  else
    match baseDate.addYearsClamped? years with
    | none => .undetermined
    | some minEnd => FactStatus.ofBool (minEnd.le retainedUntil)

/-- 第50条第2款共用记录保存期核验输入（被第50、51、53、59、60、98条共用）。 -/
@[legal_model] structure Art50RetentionFacts where
  hasDefiniteShelfLife : FactStatus
  shelfLifeExpiryDate : Ymd
  purchaseOrSaleDate : Ymd
  retainedUntilDate : Ymd
  deriving DecidableEq, Repr

/-- 第50条第2款共用记录保存期计算：有明确保质期的不得少于保质期满后6个自然月；无明确保质期的不得少于2个自然年。 -/
@[legal_auxiliary "第50条第2款记录保存期共用计算函数（被第50/51/53/59/60/98条复用）"]
def art50RetentionCompliant (r : Art50RetentionFacts) : FactStatus :=
  match r.hasDefiniteShelfLife with
  | .established => retainedAtLeastMonths r.shelfLifeExpiryDate r.retainedUntilDate 6
  | .negated => retainedAtLeastYears r.purchaseOrSaleDate r.retainedUntilDate 2
  | .undetermined => .undetermined

/-! ## 第四章第一节 一般规定（第33–34、36–40、42–43条） -/

/-- 第33条食品生产经营基本条件核查输入。 -/
@[legal_model] structure Art33OperationConditionsFacts where
  isFoodProducerOrOperator : FactStatus
  isNonOperatorStorageTransport : FactStatus
  meetsFoodSafetyStandards : FactStatus
  item1PremisesCleanAndDistanced : FactStatus
  item2EquipmentAndPestWasteFacilities : FactStatus
  item3StaffAndSafetyRules : FactStatus
  item4LayoutPreventsCrossContamination : FactStatus
  item5TablewareSanitizedAndUtensilsClean : FactStatus
  item6SafeCleanTempHumidityNoToxicCoLoad : FactStatus
  item7NonToxicCleanDirectPackaging : FactStatus
  item8PersonalHygieneAndUnpackedTools : FactStatus
  item9DrinkingWaterStandard : FactStatus
  item10SafeDetergentsAndDisinfectants : FactStatus
  item11OtherStatutoryRequirements : FactStatus
  deriving DecidableEq, Repr

/-- 第33条双输出：`(食品生产经营者全项达标, 非食品生产经营者贮存运输装卸第6项达标)`。 -/
@[legal_model] structure Art33OperationConditionsResult where
  operatorCompliant : FactStatus
  nonOperatorStorageTransportCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第33条：食品生产经营者须符合食品安全标准及法定十一项条件；非食品生产经营者从事食品贮存、运输和装卸须符合第6项。 -/
@[legal_model] def art33OperationConditionsModel :
    LegalModel (Art33OperationConditionsFacts → Art33OperationConditionsResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 33) "1"
    "食品生产经营应当符合食品安全标准，并符合下列要求：\n\n（一）具有与生产经营的食品品种、数量相适应的食品原料处理和食品加工、包装、贮存等场所，保持该场所环境整洁，并与有毒、有害场所以及其他污染源保持规定的距离；\n\n（二）具有与生产经营的食品品种、数量相适应的生产经营设备或者设施，有相应的消毒、更衣、盥洗、采光、照明、通风、防腐、防尘、防蝇、防鼠、防虫、洗涤以及处理废水、存放垃圾和废弃物的设备或者设施；\n\n（三）有专职或者兼职的食品安全专业技术人员、食品安全管理人员和保证食品安全的规章制度；\n\n（四）具有合理的设备布局和工艺流程，防止待加工食品与直接入口食品、原料与成品交叉污染，避免食品接触有毒物、不洁物；\n\n（五）餐具、饮具和盛放直接入口食品的容器，使用前应当洗净、消毒，炊具、用具用后应当洗净，保持清洁；\n\n（六）贮存、运输和装卸食品的容器、工具和设备应当安全、无害，保持清洁，防止食品污染，并符合保证食品安全所需的温度、湿度等特殊要求，不得将食品与有毒、有害物品一同贮存、运输；\n\n（七）直接入口的食品应当使用无毒、清洁的包装材料、餐具、饮具和容器；\n\n（八）食品生产经营人员应当保持个人卫生，生产经营食品时，应当将手洗净，穿戴清洁的工作衣、帽等；销售无包装的直接入口食品时，应当使用无毒、清洁的容器、售货工具和设备；\n\n（九）用水应当符合国家规定的生活饮用水卫生标准；\n\n（十）使用的洗涤剂、消毒剂应当对人体安全、无害；\n\n（十一）法律、法规规定的其他要求。").literalModel
    "食品生产经营者须同时符合食品安全标准与全部十一项卫生条件；非食品生产经营者从事食品贮存、运输和装卸的，须独立满足第1款第6项要求。"
    "两款义务按主体身份分轨独立判定。"
    (fun f =>
      { operatorCompliant := FactStatus.all
          [f.isFoodProducerOrOperator, f.meetsFoodSafetyStandards,
           f.item1PremisesCleanAndDistanced, f.item2EquipmentAndPestWasteFacilities,
           f.item3StaffAndSafetyRules, f.item4LayoutPreventsCrossContamination,
           f.item5TablewareSanitizedAndUtensilsClean, f.item6SafeCleanTempHumidityNoToxicCoLoad,
           f.item7NonToxicCleanDirectPackaging, f.item8PersonalHygieneAndUnpackedTools,
           f.item9DrinkingWaterStandard, f.item10SafeDetergentsAndDisinfectants,
           f.item11OtherStatutoryRequirements]
        nonOperatorStorageTransportCompliant :=
          f.isNonOperatorStorageTransport.and f.item6SafeCleanTempHumidityNoToxicCoLoad })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 33) "2"
        "非食品生产经营者从事食品贮存、运输和装卸的，应当符合前款第六项的规定。")
        "第33条第2款将第1款第6项延伸适用于非食品生产经营者。"])

theorem art33_operation_conditions_iff (f : Art33OperationConditionsFacts) :
    ((art33OperationConditionsModel.expected f).operatorCompliant = .established ↔
      f.isFoodProducerOrOperator = .established ∧ f.meetsFoodSafetyStandards = .established ∧
      f.item1PremisesCleanAndDistanced = .established ∧ f.item2EquipmentAndPestWasteFacilities = .established ∧
      f.item3StaffAndSafetyRules = .established ∧ f.item4LayoutPreventsCrossContamination = .established ∧
      f.item5TablewareSanitizedAndUtensilsClean = .established ∧
      f.item6SafeCleanTempHumidityNoToxicCoLoad = .established ∧
      f.item7NonToxicCleanDirectPackaging = .established ∧ f.item8PersonalHygieneAndUnpackedTools = .established ∧
      f.item9DrinkingWaterStandard = .established ∧ f.item10SafeDetergentsAndDisinfectants = .established ∧
      f.item11OtherStatutoryRequirements = .established) ∧
    ((art33OperationConditionsModel.expected f).operatorCompliant = .negated ↔
      f.isFoodProducerOrOperator = .negated ∨ f.meetsFoodSafetyStandards = .negated ∨
      f.item1PremisesCleanAndDistanced = .negated ∨ f.item2EquipmentAndPestWasteFacilities = .negated ∨
      f.item3StaffAndSafetyRules = .negated ∨ f.item4LayoutPreventsCrossContamination = .negated ∨
      f.item5TablewareSanitizedAndUtensilsClean = .negated ∨
      f.item6SafeCleanTempHumidityNoToxicCoLoad = .negated ∨
      f.item7NonToxicCleanDirectPackaging = .negated ∨ f.item8PersonalHygieneAndUnpackedTools = .negated ∨
      f.item9DrinkingWaterStandard = .negated ∨ f.item10SafeDetergentsAndDisinfectants = .negated ∨
      f.item11OtherStatutoryRequirements = .negated) ∧
    ((art33OperationConditionsModel.expected f).nonOperatorStorageTransportCompliant = .established ↔
      f.isNonOperatorStorageTransport = .established ∧
      f.item6SafeCleanTempHumidityNoToxicCoLoad = .established) ∧
    ((art33OperationConditionsModel.expected f).nonOperatorStorageTransportCompliant = .negated ↔
      f.isNonOperatorStorageTransport = .negated ∨
      f.item6SafeCleanTempHumidityNoToxicCoLoad = .negated) := by
  rcases f with ⟨a, b, c, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩
  simp [art33OperationConditionsModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第34条十三项禁止生产经营行为核查输入。 -/
@[legal_model] structure Art34ProhibitedFoodsFacts where
  item1NonFoodOrIllegalChemOrRecycled : FactStatus
  item2ExceedsContaminantStandardLimits : FactStatus
  item3ExpiredRawMaterialsOrAdditives : FactStatus
  item4OverScopeOrOverLimitAdditives : FactStatus
  item5SubstandardInfantSpecialNutrition : FactStatus
  item6SpoiledRancidMoldyDirtyAdulteratedAbnormal : FactStatus
  item7DeadDiseasedPoisonedUnknownMeat : FactStatus
  item8UnquarantinedOrFailedMeatAndProducts : FactStatus
  item9ContaminatedByPackagingOrTransport : FactStatus
  item10FalseDatesOrExpiredProduct : FactStatus
  item11UnlabeledPrepackagedFoodOrAdditive : FactStatus
  item12StateExpresslyBannedForDiseaseControl : FactStatus
  item13OtherNonCompliantWithLawOrStandard : FactStatus
  deriving DecidableEq, Repr

/-- 第34条：十三项禁止生产经营行为具备其一即属绝对禁止。 -/
@[legal_model] def art34ProhibitedFoodsModel : LegalModel (Art34ProhibitedFoodsFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 34) "1"
    "禁止生产经营下列食品、食品添加剂、食品相关产品：\n\n（一）用非食品原料生产的食品或者添加食品添加剂以外的化学物质和其他可能危害人体健康物质的食品，或者用回收食品作为原料生产的食品；\n\n（二）致病性微生物，农药残留、兽药残留、生物毒素、重金属等污染物质以及其他危害人体健康的物质含量超过食品安全标准限量的食品、食品添加剂、食品相关产品；\n\n（三）用超过保质期的食品原料、食品添加剂生产的食品、食品添加剂；\n\n（四）超范围、超限量使用食品添加剂的食品；\n\n（五）营养成分不符合食品安全标准的专供婴幼儿和其他特定人群的主辅食品；\n\n（六）腐败变质、油脂酸败、霉变生虫、污秽不洁、混有异物、掺假掺杂或者感官性状异常的食品、食品添加剂；\n\n（七）病死、毒死或者死因不明的禽、畜、兽、水产动物肉类及其制品；\n\n（八）未按规定进行检疫或者检疫不合格的肉类，或者未经检验或者检验不合格的肉类制品；\n\n（九）被包装材料、容器、运输工具等污染的食品、食品添加剂；\n\n（十）标注虚假生产日期、保质期或者超过保质期的食品、食品添加剂；\n\n（十一）无标签的预包装食品、食品添加剂；\n\n（十二）国家为防病等特殊需要明令禁止生产经营的食品；\n\n（十三）其他不符合法律、法规或者食品安全标准的食品、食品添加剂、食品相关产品。").literalModel
    "十三项法定禁止情形满足任意一项即判定禁止生产经营；仅在十三项全部核定否定时方可排除本条禁令。"
    "第6项亦被第55条第2款餐饮待加工查验规则直接引用。"
    (fun f => fsAny
      [f.item1NonFoodOrIllegalChemOrRecycled, f.item2ExceedsContaminantStandardLimits,
       f.item3ExpiredRawMaterialsOrAdditives, f.item4OverScopeOrOverLimitAdditives,
       f.item5SubstandardInfantSpecialNutrition, f.item6SpoiledRancidMoldyDirtyAdulteratedAbnormal,
       f.item7DeadDiseasedPoisonedUnknownMeat, f.item8UnquarantinedOrFailedMeatAndProducts,
       f.item9ContaminatedByPackagingOrTransport, f.item10FalseDatesOrExpiredProduct,
       f.item11UnlabeledPrepackagedFoodOrAdditive, f.item12StateExpresslyBannedForDiseaseControl,
       f.item13OtherNonCompliantWithLawOrStandard])

theorem art34_prohibited_foods_iff (f : Art34ProhibitedFoodsFacts) :
    (art34ProhibitedFoodsModel.expected f = .established ↔
      f.item1NonFoodOrIllegalChemOrRecycled = .established ∨
      f.item2ExceedsContaminantStandardLimits = .established ∨
      f.item3ExpiredRawMaterialsOrAdditives = .established ∨
      f.item4OverScopeOrOverLimitAdditives = .established ∨
      f.item5SubstandardInfantSpecialNutrition = .established ∨
      f.item6SpoiledRancidMoldyDirtyAdulteratedAbnormal = .established ∨
      f.item7DeadDiseasedPoisonedUnknownMeat = .established ∨
      f.item8UnquarantinedOrFailedMeatAndProducts = .established ∨
      f.item9ContaminatedByPackagingOrTransport = .established ∨
      f.item10FalseDatesOrExpiredProduct = .established ∨
      f.item11UnlabeledPrepackagedFoodOrAdditive = .established ∨
      f.item12StateExpresslyBannedForDiseaseControl = .established ∨
      f.item13OtherNonCompliantWithLawOrStandard = .established) ∧
    (art34ProhibitedFoodsModel.expected f = .negated ↔
      f.item1NonFoodOrIllegalChemOrRecycled = .negated ∧
      f.item2ExceedsContaminantStandardLimits = .negated ∧
      f.item3ExpiredRawMaterialsOrAdditives = .negated ∧
      f.item4OverScopeOrOverLimitAdditives = .negated ∧
      f.item5SubstandardInfantSpecialNutrition = .negated ∧
      f.item6SpoiledRancidMoldyDirtyAdulteratedAbnormal = .negated ∧
      f.item7DeadDiseasedPoisonedUnknownMeat = .negated ∧
      f.item8UnquarantinedOrFailedMeatAndProducts = .negated ∧
      f.item9ContaminatedByPackagingOrTransport = .negated ∧
      f.item10FalseDatesOrExpiredProduct = .negated ∧
      f.item11UnlabeledPrepackagedFoodOrAdditive = .negated ∧
      f.item12StateExpresslyBannedForDiseaseControl = .negated ∧
      f.item13OtherNonCompliantWithLawOrStandard = .negated) := by
  rcases f with ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13⟩
  simp [art34ProhibitedFoodsModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fsAny, fs_or_established_iff, FactStatus.or_eq_negated_iff]

/-- 第36条小作坊与食品摊贩管理核查输入。 -/
@[legal_model] structure Art36SmallWorkshopVendorFacts where
  isSmallWorkshopOrVendor : FactStatus
  meetsScaleAdaptedSafetyRequirements : FactStatus
  foodHygienicNonToxicHarmless : FactStatus
  compliesWithProvincialRules : FactStatus
  deriving DecidableEq, Repr

/-- 第36条：小作坊与食品摊贩须满足规模相适应安全要求、保证卫生无毒无害并遵守省级管理办法。 -/
@[legal_model] def art36SmallWorkshopVendorModel :
    LegalModel (Art36SmallWorkshopVendorFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 36) "1"
    "食品生产加工小作坊和食品摊贩等从事食品生产经营活动，应当符合本法规定的与其生产经营规模、条件相适应的食品安全要求，保证所生产经营的食品卫生、无毒、无害，食品安全监督管理部门应当对其加强监督管理。").literalModel
    "小作坊和食品摊贩须符合与其规模条件相适应的食品安全要求、保证食品卫生无毒无害，并遵守省、自治区、直辖市制定的具体管理办法。"
    "省级具体管理办法内容作为外部法源合规事实传入。"
    (fun f => FactStatus.all
      [f.isSmallWorkshopOrVendor, f.meetsScaleAdaptedSafetyRequirements,
       f.foodHygienicNonToxicHarmless, f.compliesWithProvincialRules])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 36) "2"
        "县级以上地方人民政府应当对食品生产加工小作坊、食品摊贩等进行综合治理，加强服务和统一规划，改善其生产经营环境，鼓励和支持其改进生产经营条件，进入集中交易市场、店铺等固定场所经营，或者在指定的临时经营区域、时段经营。")
        "第36条第2款规定地方政府综合治理与统一规划。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 36) "3"
        "食品生产加工小作坊和食品摊贩等的具体管理办法由省、自治区、直辖市制定。")
        "第36条第3款授权省级制定具体管理办法。"])

theorem art36_small_workshop_vendor_iff (f : Art36SmallWorkshopVendorFacts) :
    (art36SmallWorkshopVendorModel.expected f = .established ↔
      f.isSmallWorkshopOrVendor = .established ∧
      f.meetsScaleAdaptedSafetyRequirements = .established ∧
      f.foodHygienicNonToxicHarmless = .established ∧
      f.compliesWithProvincialRules = .established) ∧
    (art36SmallWorkshopVendorModel.expected f = .negated ↔
      f.isSmallWorkshopOrVendor = .negated ∨
      f.meetsScaleAdaptedSafetyRequirements = .negated ∨
      f.foodHygienicNonToxicHarmless = .negated ∨
      f.compliesWithProvincialRules = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art36SmallWorkshopVendorModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第37条“三新”产品安全性评估审查核查输入（显式区分申请人提交与国务院卫生行政部门收件起算）。 -/
@[legal_model] structure Art37NovelProductReviewFacts where
  usesNewFoodRawMaterial : FactStatus
  producesNewAdditiveVariety : FactStatus
  producesNewFoodRelatedProduct : FactStatus
  submittedSafetyEvalToNHC : FactStatus
  applicationReceivedByNHC : FactStatus
  reviewElapsedDays : Option Nat
  meetsFoodSafetyRequirements : FactStatus
  grantedAndPublishedPermit : FactStatus
  refusedWithWrittenReasons : FactStatus
  deriving DecidableEq, Repr

/-- 第37条五输出：
1. `requiresNovelReview`：触发三新安全性评估申报义务；
2. `applicantSubmissionCompliant`：申请人向国务院卫生行政部门提交安全性评估材料义务合规（未触发豁免，触发且未提交为否）；
3. `agencyReviewClockStarted`：国务院卫生行政部门60日审查期限是否已因收到申请而起算（未触发或未收件均为否）；
4. `agencyWithin60Days`：机关60日审查时限未违背（仅在收件起算后按60日检验；未收件起算时不归责机关超期，已收件而经过日数缺失保持待核）；
5. `decisionProcedureValid`：整体申报—收件—许可公布/不予许可书面说理流程合规（供第93条涉三新进口复用）。 -/
@[legal_model] structure Art37NovelProductReviewResult where
  requiresNovelReview : FactStatus
  applicantSubmissionCompliant : FactStatus
  agencyReviewClockStarted : FactStatus
  agencyWithin60Days : FactStatus
  decisionProcedureValid : FactStatus
  deriving DecidableEq, Repr

/-- 第37条：利用新食品原料或生产添加剂新品种、食品相关产品新品种须报国务院卫生行政部门评估；自收到申请之日起60日内组织审查，符合则准予许可并公布，不符合则不予许可并书面说明理由。 -/
@[legal_model] def art37NovelProductReviewModel :
    LegalModel (Art37NovelProductReviewFacts → Art37NovelProductReviewResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 37) "1"
    "利用新的食品原料生产食品，或者生产食品添加剂新品种、食品相关产品新品种，应当向国务院卫生行政部门提交相关产品的安全性评估材料。国务院卫生行政部门应当自收到申请之日起六十日内组织审查；对符合食品安全要求的，准予许可并公布；对不符合食品安全要求的，不予许可并书面说明理由。").literalModel
    "涉新食品原料、添加剂新品种或食品相关产品新品种三类情形之一即须向国务院卫生行政部门提交安全性评估材料；国务院卫生行政部门自收到申请之日起60日内组织审查（主模型排除起算日取 ≤60，另附含起算日 ≤59 候选解释对照），符合的准予许可并公布，不符合的不予许可并书面说明理由。"
    "显式分离申请人提交义务（`applicantSubmissionCompliant`）、行政机关收件起算状态（`agencyReviewClockStarted`）与机关60日审查时限合规（`agencyWithin60Days`）：未提交或已交未收件时审查期限尚未起算（`agencyReviewClockStarted = .negated`），不得将未起算归责为机关违反60日审查时限；已收件而审查经过日数缺失（`none`）时失败关闭为 `.undetermined`；第60日临界点通过独立候选解释显式对照。"
    (fun f =>
      let triggered := fsAny
        [f.usesNewFoodRawMaterial, f.producesNewAdditiveVariety, f.producesNewFoodRelatedProduct]
      let clockStarted := triggered.and f.applicationReceivedByNHC
      let daysOk : FactStatus :=
        match f.reviewElapsedDays with
        | none => .undetermined
        | some d => FactStatus.ofBool (decide (d ≤ 60))
      let decOk : FactStatus :=
        match f.meetsFoodSafetyRequirements with
        | .established => f.grantedAndPublishedPermit
        | .negated => f.refusedWithWrittenReasons
        | .undetermined => .undetermined
      { requiresNovelReview := triggered
        applicantSubmissionCompliant := triggered.not.or f.submittedSafetyEvalToNHC
        agencyReviewClockStarted := clockStarted
        agencyWithin60Days := clockStarted.not.or daysOk
        decisionProcedureValid :=
          triggered.not.or (f.submittedSafetyEvalToNHC.and (f.applicationReceivedByNHC.and decOk)) })

theorem art37_novel_product_review_iff (f : Art37NovelProductReviewFacts) :
    ((art37NovelProductReviewModel.expected f).requiresNovelReview = .established ↔
      f.usesNewFoodRawMaterial = .established ∨ f.producesNewAdditiveVariety = .established ∨
      f.producesNewFoodRelatedProduct = .established) ∧
    ((art37NovelProductReviewModel.expected f).requiresNovelReview = .negated ↔
      f.usesNewFoodRawMaterial = .negated ∧ f.producesNewAdditiveVariety = .negated ∧
      f.producesNewFoodRelatedProduct = .negated) ∧
    ((art37NovelProductReviewModel.expected f).applicantSubmissionCompliant = .established ↔
      (f.usesNewFoodRawMaterial = .negated ∧ f.producesNewAdditiveVariety = .negated ∧
       f.producesNewFoodRelatedProduct = .negated) ∨
      f.submittedSafetyEvalToNHC = .established) ∧
    ((art37NovelProductReviewModel.expected f).applicantSubmissionCompliant = .negated ↔
      (f.usesNewFoodRawMaterial = .established ∨ f.producesNewAdditiveVariety = .established ∨
       f.producesNewFoodRelatedProduct = .established) ∧
      f.submittedSafetyEvalToNHC = .negated) ∧
    ((art37NovelProductReviewModel.expected f).agencyReviewClockStarted = .established ↔
      (f.usesNewFoodRawMaterial = .established ∨ f.producesNewAdditiveVariety = .established ∨
       f.producesNewFoodRelatedProduct = .established) ∧
      f.applicationReceivedByNHC = .established) ∧
    ((art37NovelProductReviewModel.expected f).agencyReviewClockStarted = .negated ↔
      (f.usesNewFoodRawMaterial = .negated ∧ f.producesNewAdditiveVariety = .negated ∧
       f.producesNewFoodRelatedProduct = .negated) ∨
      f.applicationReceivedByNHC = .negated) ∧
    ((art37NovelProductReviewModel.expected f).agencyWithin60Days = .established ↔
      (f.usesNewFoodRawMaterial = .negated ∧ f.producesNewAdditiveVariety = .negated ∧
       f.producesNewFoodRelatedProduct = .negated) ∨
      f.applicationReceivedByNHC = .negated ∨
      ∃ d, f.reviewElapsedDays = some d ∧ d ≤ 60) ∧
    ((art37NovelProductReviewModel.expected f).agencyWithin60Days = .negated ↔
      (f.usesNewFoodRawMaterial = .established ∨ f.producesNewAdditiveVariety = .established ∨
       f.producesNewFoodRelatedProduct = .established) ∧
      f.applicationReceivedByNHC = .established ∧
      ∃ d, f.reviewElapsedDays = some d ∧ ¬ d ≤ 60) ∧
    ((art37NovelProductReviewModel.expected f).decisionProcedureValid = .established ↔
      (f.usesNewFoodRawMaterial = .negated ∧ f.producesNewAdditiveVariety = .negated ∧
       f.producesNewFoodRelatedProduct = .negated) ∨
      (f.submittedSafetyEvalToNHC = .established ∧ f.applicationReceivedByNHC = .established ∧
       ((f.meetsFoodSafetyRequirements = .established ∧ f.grantedAndPublishedPermit = .established) ∨
        (f.meetsFoodSafetyRequirements = .negated ∧ f.refusedWithWrittenReasons = .established)))) ∧
    ((art37NovelProductReviewModel.expected f).decisionProcedureValid = .negated ↔
      (f.usesNewFoodRawMaterial = .established ∨ f.producesNewAdditiveVariety = .established ∨
       f.producesNewFoodRelatedProduct = .established) ∧
      (f.submittedSafetyEvalToNHC = .negated ∨ f.applicationReceivedByNHC = .negated ∨
       (f.meetsFoodSafetyRequirements = .established ∧ f.grantedAndPublishedPermit = .negated) ∨
       (f.meetsFoodSafetyRequirements = .negated ∧ f.refusedWithWrittenReasons = .negated))) := by
  rcases f with ⟨u1, u2, u3, sub, rec, days, meets, gr, ref⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [art37NovelProductReviewModel, LawSource.SourceText.literalModel, LegalModel.literal,
      fsAny, fs_or_established_iff]
  · simp [art37NovelProductReviewModel, LawSource.SourceText.literalModel, LegalModel.literal,
      fsAny, FactStatus.or_eq_negated_iff]
  · simp [art37NovelProductReviewModel, LawSource.SourceText.literalModel, LegalModel.literal,
      fsAny, fs_or_established_iff, fs_not_established_iff, FactStatus.or_eq_negated_iff]
  · simp [art37NovelProductReviewModel, LawSource.SourceText.literalModel, LegalModel.literal,
      fsAny, fs_or_established_iff, fs_not_negated_iff, FactStatus.or_eq_negated_iff]
  · simp [art37NovelProductReviewModel, LawSource.SourceText.literalModel, LegalModel.literal,
      fsAny, fs_or_established_iff, FactStatus.and_eq_established_iff]
  · simp [art37NovelProductReviewModel, LawSource.SourceText.literalModel, LegalModel.literal,
      fsAny, FactStatus.or_eq_negated_iff, fs_and_negated_iff]
  · cases days with
    | none =>
      simp [art37NovelProductReviewModel, LawSource.SourceText.literalModel, LegalModel.literal,
        fsAny, fs_or_established_iff, fs_not_established_iff, FactStatus.or_eq_negated_iff,
        fs_and_negated_iff]
    | some d =>
      simp [art37NovelProductReviewModel, LawSource.SourceText.literalModel, LegalModel.literal,
        fsAny, fs_or_established_iff, fs_not_established_iff, FactStatus.or_eq_negated_iff,
        fs_and_negated_iff, fs_ofBool_established_iff, or_assoc]
  · cases days with
    | none =>
      simp [art37NovelProductReviewModel, LawSource.SourceText.literalModel, LegalModel.literal,
        fsAny, fs_or_established_iff, fs_not_negated_iff, FactStatus.or_eq_negated_iff,
        FactStatus.and_eq_established_iff]
    | some d =>
      simp [art37NovelProductReviewModel, LawSource.SourceText.literalModel, LegalModel.literal,
        fsAny, fs_or_established_iff, fs_not_negated_iff, FactStatus.or_eq_negated_iff,
        FactStatus.and_eq_established_iff, fs_ofBool_negated_iff, and_assoc]
  · cases meets <;>
      simp [art37NovelProductReviewModel, LawSource.SourceText.literalModel, LegalModel.literal,
        fsAny, fs_or_established_iff, fs_not_established_iff, FactStatus.or_eq_negated_iff,
        FactStatus.and_eq_established_iff]
  · cases meets <;>
      simp [art37NovelProductReviewModel, LawSource.SourceText.literalModel, LegalModel.literal,
        fsAny, fs_or_established_iff, fs_not_negated_iff, FactStatus.or_eq_negated_iff,
        fs_and_negated_iff]

/-- 第37条申请人提交义务、机关收件起算与60日审查时限分离边界见证：
以生产食品添加剂新品种为例，逐案区分：
1. 尚未提交且未收件（日数缺失）：申请人提交义务否定、机关审查期限未起算、机关60日时限未违背（不归责机关超期）；
2. 已提交但机关尚未收件（日数缺失）：申请人提交义务成立、机关审查期限未起算、机关60日时限未违背；
3. 已提交且机关已收件、经过日数缺失：机关审查期限已起算、60日时限审慎待核（`.undetermined`）；
4. 已提交且机关已收件、第60日组织审查：期限已起算且在60日时限内（`.established`）；
5. 已提交且机关已收件、第61日才组织审查：期限已起算且明确超期（`.negated`）。 -/
theorem art37_submission_receipt_deadline_boundaries :
    let mk (sub rec : FactStatus) (days : Option Nat) : Art37NovelProductReviewResult :=
      art37NovelProductReviewModel.expected
        { usesNewFoodRawMaterial := .negated
          producesNewAdditiveVariety := .established
          producesNewFoodRelatedProduct := .negated
          submittedSafetyEvalToNHC := sub
          applicationReceivedByNHC := rec
          reviewElapsedDays := days
          meetsFoodSafetyRequirements := .undetermined
          grantedAndPublishedPermit := .undetermined
          refusedWithWrittenReasons := .undetermined }
    -- 1. 未交、未收件、日数缺失
    (mk .negated .negated none).requiresNovelReview = .established ∧
    (mk .negated .negated none).applicantSubmissionCompliant = .negated ∧
    (mk .negated .negated none).agencyReviewClockStarted = .negated ∧
    (mk .negated .negated none).agencyWithin60Days = .established ∧
    (mk .negated .negated none).decisionProcedureValid = .negated ∧
    -- 2. 已交、未收件、日数缺失
    (mk .established .negated none).applicantSubmissionCompliant = .established ∧
    (mk .established .negated none).agencyReviewClockStarted = .negated ∧
    (mk .established .negated none).agencyWithin60Days = .established ∧
    (mk .established .negated none).decisionProcedureValid = .negated ∧
    -- 3. 已交、已收件、经过日数待核
    (mk .established .established none).applicantSubmissionCompliant = .established ∧
    (mk .established .established none).agencyReviewClockStarted = .established ∧
    (mk .established .established none).agencyWithin60Days = .undetermined ∧
    -- 4. 已交、已收件、60日内审查
    (mk .established .established (some 60)).agencyReviewClockStarted = .established ∧
    (mk .established .established (some 60)).agencyWithin60Days = .established ∧
    -- 5. 已交、已收件、第61日超期审查
    (mk .established .established (some 61)).agencyReviewClockStarted = .established ∧
    (mk .established .established (some 61)).agencyWithin60Days = .negated := by
  decide

/-- 第37条“自收到申请之日起六十日内”起算日候选解释一：参照行政程序法期间通则排除起算日（`elapsedDays ≤ 60`）。 -/
@[legal_model] def art37StartDayExcludedCandidate : Candidate Nat where
  id := "food_safety_art37_60days_start_excluded"
  provisionId := "cn_04_052#art37"
  methods := [.systematic]
  basis := { kind := .statutoryText, sourceTitle := "食品安全法第37条参照期间排除起算日通则", effectiveDate := some 20251201 }
  status := .unverified
  applies := fun _ => True
  holds := fun elapsedDays => elapsedDays ≤ 60

/-- 第37条“自收到申请之日起六十日内”起算日候选解释二：含收到当日字面读法（`elapsedDays + 1 ≤ 60`，即 `elapsedDays ≤ 59`）。 -/
@[legal_model] def art37StartDayIncludedCandidate : Candidate Nat where
  id := "food_safety_art37_60days_start_included"
  provisionId := "cn_04_052#art37"
  methods := [.literal]
  basis := { kind := .statutoryText, sourceTitle := "食品安全法第37条“自收到申请之日起”含起算日字面读法", effectiveDate := some 20251201 }
  status := .unverified
  applies := fun _ => True
  holds := fun elapsedDays => elapsedDays + 1 ≤ 60

@[legal_model] def art37StartDayCandidatesModel : LegalModel (Candidate Nat × Candidate Nat) :=
  art37NovelProductReviewModel.withExpected (art37StartDayExcludedCandidate, art37StartDayIncludedCandidate)

theorem art37_start_day_disagree_domain_iff (d : Nat) :
    (art37StartDayExcludedCandidate.holds d ∧ ¬ art37StartDayIncludedCandidate.holds d) ↔ d = 60 := by
  simp only [art37StartDayExcludedCandidate, art37StartDayIncludedCandidate]
  omega

theorem art37_start_day_disagreeOn :
    DisagreeOn (fun _ : Nat => True)
      art37StartDayExcludedCandidate.holds art37StartDayIncludedCandidate.holds := by
  refine ⟨60, trivial, Or.inl ?_⟩
  simp only [art37StartDayExcludedCandidate, art37StartDayIncludedCandidate]
  omega

/-- 第38条禁添药品与药食同源例外核查输入。 -/
@[legal_model] structure Art38MedicineHomologyFacts where
  addsMedicine : FactStatus
  isInTraditionalFoodAndTcmCatalog : FactStatus
  deriving DecidableEq, Repr

/-- 第38条：生产经营的食品中不得添加药品，但可添加国务院卫生行政部门会同食安监管部门公布目录中的药食同源物质。 -/
@[legal_model] def art38MedicineHomologyModel :
    LegalModel (Art38MedicineHomologyFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 38) "1"
    "生产经营的食品中不得添加药品，但是可以添加按照传统既是食品又是中药材的物质。按照传统既是食品又是中药材的物质目录由国务院卫生行政部门会同国务院食品安全监督管理部门制定、公布。").literalModel
    "食品中未添加药品或所添物质列入国家药食同源目录时合法；添加非目录药品时直接违反本条禁令。"
    "是否属于药食同源目录物质为唯一法定例外。"
    (fun f => f.addsMedicine.not.or f.isInTraditionalFoodAndTcmCatalog)

theorem art38_medicine_homology_iff (f : Art38MedicineHomologyFacts) :
    (art38MedicineHomologyModel.expected f = .established ↔
      f.addsMedicine = .negated ∨ f.isInTraditionalFoodAndTcmCatalog = .established) ∧
    (art38MedicineHomologyModel.expected f = .negated ↔
      f.addsMedicine = .established ∧ f.isInTraditionalFoodAndTcmCatalog = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art38MedicineHomologyModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fs_or_established_iff, fs_not_established_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第39条食品添加剂生产许可核查输入。 -/
@[legal_model] structure Art39AdditiveLicenseFacts where
  engagesInAdditiveProduction : FactStatus
  hasAdaptedPremisesEquipmentStaffRules : FactStatus
  obtainedAdditiveProductionLicense : FactStatus
  compliesWithLawsAndNationalStandards : FactStatus
  deriving DecidableEq, Repr

/-- 第39条：食品添加剂生产实行许可制度并须符合法律法规和食品安全国家标准。 -/
@[legal_model] def art39AdditiveLicenseModel : LegalModel (Art39AdditiveLicenseFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 39) "1"
    "国家对食品添加剂生产实行许可制度。从事食品添加剂生产，应当具有与所生产食品添加剂品种相适应的场所、生产设备或者设施、专业技术人员和管理制度，并依照本法第三十五条第二款规定的程序，取得食品添加剂生产许可。").literalModel
    "从事食品添加剂生产须同时具备相适应场所设备人员制度、取得生产许可，并符合法律法规与食品安全国家标准。"
    "不从事食品添加剂生产时不触发本条许可门槛。"
    (fun f => f.engagesInAdditiveProduction.not.or (FactStatus.all
      [f.hasAdaptedPremisesEquipmentStaffRules, f.obtainedAdditiveProductionLicense,
       f.compliesWithLawsAndNationalStandards]))
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 39) "2" "生产食品添加剂应当符合法律、法规和食品安全国家标准。")
        "第39条第2款规定食品添加剂生产依标合规要求。"])

theorem art39_additive_license_iff (f : Art39AdditiveLicenseFacts) :
    (art39AdditiveLicenseModel.expected f = .established ↔
      f.engagesInAdditiveProduction = .negated ∨
      (f.hasAdaptedPremisesEquipmentStaffRules = .established ∧
       f.obtainedAdditiveProductionLicense = .established ∧
       f.compliesWithLawsAndNationalStandards = .established)) ∧
    (art39AdditiveLicenseModel.expected f = .negated ↔
      f.engagesInAdditiveProduction = .established ∧
      (f.hasAdaptedPremisesEquipmentStaffRules = .negated ∨
       f.obtainedAdditiveProductionLicense = .negated ∨
       f.compliesWithLawsAndNationalStandards = .negated)) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art39AdditiveLicenseModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第40条食品添加剂准入与使用核查输入。 -/
@[legal_model] structure Art40AdditiveUsageFacts where
  technicallyNecessary : FactStatus
  riskAssessmentProvedSafeReliable : FactStatus
  usedPerNationalStandard : FactStatus
  deriving DecidableEq, Repr

/-- 第40条双输出：`(可列入允许使用范围, 生产经营者依国标使用合规)`。 -/
@[legal_model] structure Art40AdditiveUsageResult where
  listingEligible : FactStatus
  operatorUsageValid : FactStatus
  deriving DecidableEq, Repr

/-- 第40条：食品添加剂须技术上确有必要且经风险评估证明安全可靠方可列入允许使用范围；生产经营者须按食品安全国家标准使用。 -/
@[legal_model] def art40AdditiveUsageModel :
    LegalModel (Art40AdditiveUsageFacts → Art40AdditiveUsageResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 40) "1"
    "食品添加剂应当在技术上确有必要且经过风险评估证明安全可靠，方可列入允许使用的范围；有关食品安全国家标准应当根据技术必要性和食品安全风险评估结果及时修订。").literalModel
    "添加剂列入允许使用范围须同时满足技术确有必要与风险评估安全可靠双重门槛；生产经营者须严格按食品安全国家标准使用。"
    "准入标准与使用合规分别输出。"
    (fun f =>
      { listingEligible := f.technicallyNecessary.and f.riskAssessmentProvedSafeReliable
        operatorUsageValid := f.usedPerNationalStandard })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 40) "2" "食品生产经营者应当按照食品安全国家标准使用食品添加剂。")
        "第40条第2款规定按食品安全国家标准使用食品添加剂。"])

theorem art40_additive_usage_iff (f : Art40AdditiveUsageFacts) :
    ((art40AdditiveUsageModel.expected f).listingEligible = .established ↔
      f.technicallyNecessary = .established ∧ f.riskAssessmentProvedSafeReliable = .established) ∧
    ((art40AdditiveUsageModel.expected f).listingEligible = .negated ↔
      f.technicallyNecessary = .negated ∨ f.riskAssessmentProvedSafeReliable = .negated) ∧
    ((art40AdditiveUsageModel.expected f).operatorUsageValid = .established ↔
      f.usedPerNationalStandard = .established) ∧
    ((art40AdditiveUsageModel.expected f).operatorUsageValid = .negated ↔
      f.usedPerNationalStandard = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art40AdditiveUsageModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第42条全程追溯制度核查输入。 -/
@[legal_model] structure Art42TraceabilityFacts where
  operatorBuiltTraceabilitySystem : FactStatus
  ensuresFoodTraceable : FactStatus
  centralCoordMechanismEstablished : FactStatus
  deriving DecidableEq, Repr

/-- 第42条：食品生产经营者建立追溯体系保证可追溯，国务院食安监管会同农业等部门建立全程追溯协作机制。 -/
@[legal_model] def art42TraceabilityModel : LegalModel (Art42TraceabilityFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 42) "2"
    "食品生产经营者应当依照本法的规定，建立食品安全追溯体系，保证食品可追溯。国家鼓励食品生产经营者采用信息化手段采集、留存生产经营信息，建立食品安全追溯体系。").literalModel
    "生产经营者须依法建立追溯体系并保证食品可追溯，且中央食安与农业等部门建立全程追溯协作机制。"
    "信息化手段属鼓励项，不作为强制违法前提。"
    (fun f => FactStatus.all
      [f.operatorBuiltTraceabilitySystem, f.ensuresFoodTraceable, f.centralCoordMechanismEstablished])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 42) "1" "国家建立食品安全全程追溯制度。")
        "第42条第1款确立国家全程追溯制度。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 42) "3"
        "国务院食品安全监督管理部门会同国务院农业行政等有关部门建立食品安全全程追溯协作机制。")
        "第42条第3款规定中央全程追溯协作机制。"])

theorem art42_traceability_iff (f : Art42TraceabilityFacts) :
    (art42TraceabilityModel.expected f = .established ↔
      f.operatorBuiltTraceabilitySystem = .established ∧
      f.ensuresFoodTraceable = .established ∧
      f.centralCoordMechanismEstablished = .established) ∧
    (art42TraceabilityModel.expected f = .negated ↔
      f.operatorBuiltTraceabilitySystem = .negated ∨
      f.ensuresFoodTraceable = .negated ∨
      f.centralCoordMechanismEstablished = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art42TraceabilityModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第43条规模化连锁与食品安全责任保险鼓励核查输入。 -/
@[legal_model] structure Art43ScaleInsuranceFacts where
  localGovtEncouragesScaleAndChain : FactStatus
  stateEncouragesLiabilityInsurance : FactStatus
  deriving DecidableEq, Repr

/-- 第43条：地方各级政府采取措施鼓励规模化生产连锁经营配送，国家鼓励企业参加食品安全责任保险。 -/
@[legal_model] def art43ScaleInsuranceModel : LegalModel (Art43ScaleInsuranceFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 43) "1"
    "地方各级人民政府应当采取措施鼓励食品规模化生产和连锁经营、配送。").literalModel
    "地方政府鼓励规模化与连锁配送及国家鼓励企业参保食安责任险均属政策引导规范（不强制参保）。"
    "两款政策鼓励措施并列核查。"
    (fun f => f.localGovtEncouragesScaleAndChain.and f.stateEncouragesLiabilityInsurance)
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 43) "2" "国家鼓励食品生产经营企业参加食品安全责任保险。")
        "第43条第2款鼓励参加食品安全责任保险。"])

theorem art43_scale_insurance_iff (f : Art43ScaleInsuranceFacts) :
    (art43ScaleInsuranceModel.expected f = .established ↔
      f.localGovtEncouragesScaleAndChain = .established ∧
      f.stateEncouragesLiabilityInsurance = .established) ∧
    (art43ScaleInsuranceModel.expected f = .negated ↔
      f.localGovtEncouragesScaleAndChain = .negated ∨
      f.stateEncouragesLiabilityInsurance = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art43ScaleInsuranceModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-! ## 第四章第二节 生产经营过程控制（第44–62条） -/

/-- 第44条企业食安管理制度与管理人员考核核查输入。 -/
@[legal_model] structure Art44EnterpriseManagementFacts where
  establishedSystemTrainingAndTesting : FactStatus
  principalOfficerTakesFullResponsibility : FactStatus
  assignedAndTrainedSafetyManagers : FactStatus
  managerPassedCompetenceExam : FactStatus
  regulatorRandomlyTestedAndPublished : FactStatus
  regulatorChargedExamFee : FactStatus
  deriving DecidableEq, Repr

/-- 第44条三输出：`(企业制度及主要负责人履职合规, 食安管理人员上岗适格, 监管随机抽查考核合规——严禁收费)`。 -/
@[legal_model] structure Art44EnterpriseManagementResult where
  enterpriseGovernanceValid : FactStatus
  managerEligibleToTakePost : FactStatus
  regulatorSpotExamValid : FactStatus
  deriving DecidableEq, Repr

/-- 第44条：企业建立制度并由主要负责人全面负责，管理人员考核不具备能力不得上岗，监管部门随机抽考公布且不得收费。 -/
@[legal_model] def art44EnterpriseManagementModel :
    LegalModel (Art44EnterpriseManagementFacts → Art44EnterpriseManagementResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 44) "3"
    "食品生产经营企业应当配备食品安全管理人员，加强对其培训和考核。经考核不具备食品安全管理能力的，不得上岗。食品安全监督管理部门应当对企业食品安全管理人员随机进行监督抽查考核并公布考核情况。监督抽查考核不得收取费用。").literalModel
    "企业须健全制度培训检验并由主要负责人全面负责；食安管理人员经考核具备能力方可上岗；监管部门随机监督抽查考核并公布情况且严禁收取费用。"
    "考核不合格者禁止上岗；监管抽考收费直接违法。"
    (fun f =>
      { enterpriseGovernanceValid := FactStatus.all
          [f.establishedSystemTrainingAndTesting, f.principalOfficerTakesFullResponsibility,
           f.assignedAndTrainedSafetyManagers]
        managerEligibleToTakePost := f.managerPassedCompetenceExam
        regulatorSpotExamValid :=
          f.regulatorRandomlyTestedAndPublished.and f.regulatorChargedExamFee.not })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 44) "1"
        "食品生产经营企业应当建立健全食品安全管理制度，对职工进行食品安全知识培训，加强食品检验工作，依法从事生产经营活动。")
        "第44条第1款规定企业基本管理与培训检验义务。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 44) "2"
        "食品生产经营企业的主要负责人应当落实企业食品安全管理制度，对本企业的食品安全工作全面负责。")
        "第44条第2款确立主要负责人全面负责制。"])

theorem art44_enterprise_management_iff (f : Art44EnterpriseManagementFacts) :
    ((art44EnterpriseManagementModel.expected f).enterpriseGovernanceValid = .established ↔
      f.establishedSystemTrainingAndTesting = .established ∧
      f.principalOfficerTakesFullResponsibility = .established ∧
      f.assignedAndTrainedSafetyManagers = .established) ∧
    ((art44EnterpriseManagementModel.expected f).enterpriseGovernanceValid = .negated ↔
      f.establishedSystemTrainingAndTesting = .negated ∨
      f.principalOfficerTakesFullResponsibility = .negated ∨
      f.assignedAndTrainedSafetyManagers = .negated) ∧
    ((art44EnterpriseManagementModel.expected f).managerEligibleToTakePost = .established ↔
      f.managerPassedCompetenceExam = .established) ∧
    ((art44EnterpriseManagementModel.expected f).managerEligibleToTakePost = .negated ↔
      f.managerPassedCompetenceExam = .negated) ∧
    ((art44EnterpriseManagementModel.expected f).regulatorSpotExamValid = .established ↔
      f.regulatorRandomlyTestedAndPublished = .established ∧
      f.regulatorChargedExamFee = .negated) ∧
    ((art44EnterpriseManagementModel.expected f).regulatorSpotExamValid = .negated ↔
      f.regulatorRandomlyTestedAndPublished = .negated ∨
      f.regulatorChargedExamFee = .established) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  simp [art44EnterpriseManagementModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_not_established_iff,
    fs_and_negated_iff, fs_not_negated_iff]

/-- 第45条从业人员健康管理核查输入。 -/
@[legal_model] structure Art45HealthManagementFacts where
  hasHealthManagementSystem : FactStatus
  worksInDirectConsumptionContact : FactStatus
  hasDisqualifyingFoodSafetyDisease : FactStatus
  completedAnnualHealthCheckup : FactStatus
  holdsValidHealthCertificate : FactStatus
  deriving DecidableEq, Repr

/-- 第45条：患有国务院卫生行政部门规定的有碍食品安全疾病的人员不得从事接触直接入口食品工作；该岗位人员须每年体检并取得健康证明方可上岗。 -/
@[legal_model] def art45HealthManagementModel :
    LegalModel (Art45HealthManagementFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 45) "2"
    "从事接触直接入口食品工作的食品生产经营人员应当每年进行健康检查，取得健康证明后方可上岗工作。").literalModel
    "生产经营者须建立健康管理制度；接触直接入口食品岗位人员须同时满足未患有碍食品安全疾病、完成年度健康检查并持有健康证明三项要件方可上岗。"
    "非接触直接入口食品岗位不触发第2款年度健康证明与第1款第2句禁忌。"
    (fun f => f.hasHealthManagementSystem.and
      (f.worksInDirectConsumptionContact.not.or (FactStatus.all
        [f.hasDisqualifyingFoodSafetyDisease.not, f.completedAnnualHealthCheckup,
         f.holdsValidHealthCertificate])))
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 45) "1"
        "食品生产经营者应当建立并执行从业人员健康管理制度。患有国务院卫生行政部门规定的有碍食品安全疾病的人员，不得从事接触直接入口食品的工作。")
        "第45条第1款规定健康管理制度及有碍食品安全疾病岗位禁入。"])

theorem art45_health_management_iff (f : Art45HealthManagementFacts) :
    (art45HealthManagementModel.expected f = .established ↔
      f.hasHealthManagementSystem = .established ∧
      (f.worksInDirectConsumptionContact = .negated ∨
       (f.hasDisqualifyingFoodSafetyDisease = .negated ∧
        f.completedAnnualHealthCheckup = .established ∧
        f.holdsValidHealthCertificate = .established))) ∧
    (art45HealthManagementModel.expected f = .negated ↔
      f.hasHealthManagementSystem = .negated ∨
      (f.worksInDirectConsumptionContact = .established ∧
       (f.hasDisqualifyingFoodSafetyDisease = .established ∨
        f.completedAnnualHealthCheckup = .negated ∨
        f.holdsValidHealthCertificate = .negated))) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art45HealthManagementModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第46条食品生产企业四项过程控制核查输入。 -/
@[legal_model] structure Art46ProductionControlFacts where
  rawMaterialControl : FactStatus
  keyProcessControl : FactStatus
  inspectionControl : FactStatus
  transportAndDeliveryControl : FactStatus
  deriving DecidableEq, Repr

/-- 第46条：食品生产企业应当就原料、生产关键环节、检验、运输和交付四项制定并实施控制要求。 -/
@[legal_model] def art46ProductionControlModel :
    LegalModel (Art46ProductionControlFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 46) "1"
    "食品生产企业应当就下列事项制定并实施控制要求，保证所生产的食品符合食品安全标准：\n\n（一）原料采购、原料验收、投料等原料控制；\n\n（二）生产工序、设备、贮存、包装等生产关键环节控制；\n\n（三）原料检验、半成品检验、成品出厂检验等检验控制；\n\n（四）运输和交付控制。").literalModel
    "食品生产企业须完整覆盖原料控制、生产关键环节控制、三段检验控制及运输交付控制四项过程控制要求。"
    "四项过程控制缺一不可。"
    (fun f => FactStatus.all
      [f.rawMaterialControl, f.keyProcessControl, f.inspectionControl, f.transportAndDeliveryControl])

theorem art46_production_control_iff (f : Art46ProductionControlFacts) :
    (art46ProductionControlModel.expected f = .established ↔
      f.rawMaterialControl = .established ∧ f.keyProcessControl = .established ∧
      f.inspectionControl = .established ∧ f.transportAndDeliveryControl = .established) ∧
    (art46ProductionControlModel.expected f = .negated ↔
      f.rawMaterialControl = .negated ∨ f.keyProcessControl = .negated ∨
      f.inspectionControl = .negated ∨ f.transportAndDeliveryControl = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art46ProductionControlModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第47条食品安全自查与二级响应核查输入。 -/
@[legal_model] structure Art47SelfInspectionFacts where
  hasRegularSelfInspection : FactStatus
  conditionsNoLongerMeetSafety : FactStatus
  tookImmediateRectification : FactStatus
  hasPotentialAccidentRisk : FactStatus
  immediatelyStoppedActivities : FactStatus
  reportedToCountyFoodSafetyAdmin : FactStatus
  deriving DecidableEq, Repr

/-- 第47条三输出：`(定期自查达标, 条件变化立即整改合规, 具潜在事故风险立即停产停业并向县级报告合规)`。 -/
@[legal_model] structure Art47SelfInspectionResult where
  regularSelfCheckValid : FactStatus
  rectificationValid : FactStatus
  potentialAccidentResponseValid : FactStatus
  deriving DecidableEq, Repr

/-- 第47条：建立定期自查制度；条件变化不再达标立即整改；有发生食品安全事故潜在风险的立即停止生产经营并向县级食安监管部门报告。 -/
@[legal_model] def art47SelfInspectionModel :
    LegalModel (Art47SelfInspectionFacts → Art47SelfInspectionResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 47) "1"
    "食品生产经营者应当建立食品安全自查制度，定期对食品安全状况进行检查评价。生产经营条件发生变化，不再符合食品安全要求的，食品生产经营者应当立即采取整改措施；有发生食品安全事故潜在风险的，应当立即停止食品生产经营活动，并向所在地县级人民政府食品安全监督管理部门报告。").literalModel
    "自查处置呈二级递增：日常须定期检查评价；条件变化不再达标须立即整改；存在发生食安事故潜在风险时须进一步立即停止生产经营并向县级食安监管部门报告。"
    "两级触发条件独立判定，未达对应风险等级时不强加过度义务。"
    (fun f =>
      { regularSelfCheckValid := f.hasRegularSelfInspection
        rectificationValid := f.conditionsNoLongerMeetSafety.not.or f.tookImmediateRectification
        potentialAccidentResponseValid :=
          f.hasPotentialAccidentRisk.not.or
            (f.immediatelyStoppedActivities.and f.reportedToCountyFoodSafetyAdmin) })

theorem art47_self_inspection_iff (f : Art47SelfInspectionFacts) :
    ((art47SelfInspectionModel.expected f).regularSelfCheckValid = .established ↔
      f.hasRegularSelfInspection = .established) ∧
    ((art47SelfInspectionModel.expected f).regularSelfCheckValid = .negated ↔
      f.hasRegularSelfInspection = .negated) ∧
    ((art47SelfInspectionModel.expected f).rectificationValid = .established ↔
      f.conditionsNoLongerMeetSafety = .negated ∨ f.tookImmediateRectification = .established) ∧
    ((art47SelfInspectionModel.expected f).rectificationValid = .negated ↔
      f.conditionsNoLongerMeetSafety = .established ∧ f.tookImmediateRectification = .negated) ∧
    ((art47SelfInspectionModel.expected f).potentialAccidentResponseValid = .established ↔
      f.hasPotentialAccidentRisk = .negated ∨
      (f.immediatelyStoppedActivities = .established ∧
       f.reportedToCountyFoodSafetyAdmin = .established)) ∧
    ((art47SelfInspectionModel.expected f).potentialAccidentResponseValid = .negated ↔
      f.hasPotentialAccidentRisk = .established ∧
      (f.immediatelyStoppedActivities = .negated ∨
       f.reportedToCountyFoodSafetyAdmin = .negated)) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  simp [art47SelfInspectionModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第48条GMP/HACCP认证免费跟踪调查与撤销公告核查输入。 -/
@[legal_model] structure Art48GmpHaccpCertFacts where
  enterpriseCertifiedGmpOrHaccp : FactStatus
  conductedFollowUpInvestigation : FactStatus
  chargedFeeForFollowUp : FactStatus
  noLongerMeetsCertRequirements : FactStatus
  revokedCertNotifiedAndPublished : FactStatus
  deriving DecidableEq, Repr

/-- 第48条：认证机构对获证企业须免费实施跟踪调查；不再符合认证要求的须撤销认证、及时通报县级以上监管部门并向社会公布。 -/
@[legal_model] def art48GmpHaccpCertModel : LegalModel (Art48GmpHaccpCertFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 48) "2"
    "对通过良好生产规范、危害分析与关键控制点体系认证的食品生产经营企业，认证机构应当依法实施跟踪调查；对不再符合认证要求的企业，应当依法撤销认证，及时向县级以上人民政府食品安全监督管理部门通报，并向社会公布。认证机构实施跟踪调查不得收取费用。").literalModel
    "对通过GMP或HACCP认证的企业，认证机构须依法开展免费跟踪调查；若企业不再达标，须撤销认证、通报县级以上监管部门并向社会公布。"
    "跟踪调查收费直接构成第2款末句违法。"
    (fun f => f.enterpriseCertifiedGmpOrHaccp.not.or (FactStatus.all
      [f.conductedFollowUpInvestigation, f.chargedFeeForFollowUp.not,
       f.noLongerMeetsCertRequirements.not.or f.revokedCertNotifiedAndPublished]))
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 48) "1"
        "国家鼓励食品生产经营企业符合良好生产规范要求，实施危害分析与关键控制点体系，提高食品安全管理水平。")
        "第48条第1款鼓励实施GMP与HACCP体系。"])

theorem art48_gmp_haccp_cert_iff (f : Art48GmpHaccpCertFacts) :
    (art48GmpHaccpCertModel.expected f = .established ↔
      f.enterpriseCertifiedGmpOrHaccp = .negated ∨
      (f.conductedFollowUpInvestigation = .established ∧
       f.chargedFeeForFollowUp = .negated ∧
       (f.noLongerMeetsCertRequirements = .negated ∨
        f.revokedCertNotifiedAndPublished = .established))) ∧
    (art48GmpHaccpCertModel.expected f = .negated ↔
      f.enterpriseCertifiedGmpOrHaccp = .established ∧
      (f.conductedFollowUpInvestigation = .negated ∨
       f.chargedFeeForFollowUp = .established ∨
       (f.noLongerMeetsCertRequirements = .established ∧
        f.revokedCertNotifiedAndPublished = .negated))) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art48GmpHaccpCertModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第49条农业投入品安全使用核查输入。 -/
@[legal_model] structure Art49AgriInputsFacts where
  usedPerStandardAndRules : FactStatus
  observedSafeIntervalOrWithdrawalPeriod : FactStatus
  usedStateBannedAgriInput : FactStatus
  cropIsVegFruitTeaOrTcmHerb : FactStatus
  usedExtremelyOrHighlyToxicPesticide : FactStatus
  isEnterpriseOrFarmerCoop : FactStatus
  keptAgriInputUsageRecords : FactStatus
  deriving DecidableEq, Repr

/-- 第49条：严格执行安全间隔期/休药期、禁用明令禁止投入品、蔬菜瓜果茶叶中草药禁剧毒高毒农药、企业及合作社建立使用记录。 -/
@[legal_model] def art49AgriInputsModel : LegalModel (Art49AgriInputsFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 49) "1"
    "食用农产品生产者应当按照食品安全标准和国家有关规定使用农药、肥料、兽药、饲料和饲料添加剂等农业投入品，严格执行农业投入品使用安全间隔期或者休药期的规定，不得使用国家明令禁止的农业投入品。禁止将剧毒、高毒农药用于蔬菜、瓜果、茶叶和中草药材等国家规定的农作物。").literalModel
    "食用农产品生产者须依标使用投入品、遵守安全间隔期/休药期、禁用明令禁止投入品、严禁对蔬菜瓜果茶叶中草药材等施用剧毒高毒农药；属生产企业或农民专业合作经济组织的还须建立投入品使用记录制度。"
    "散户不强制适用第2款企业/合作社记录义务。"
    (fun f => FactStatus.all
      [f.usedPerStandardAndRules, f.observedSafeIntervalOrWithdrawalPeriod,
       f.usedStateBannedAgriInput.not,
       (f.cropIsVegFruitTeaOrTcmHerb.and f.usedExtremelyOrHighlyToxicPesticide).not,
       f.isEnterpriseOrFarmerCoop.not.or f.keptAgriInputUsageRecords])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 49) "2"
        "食用农产品的生产企业和农民专业合作经济组织应当建立农业投入品使用记录制度。")
        "第49条第2款规定企业与农民专业合作经济组织投入品使用记录制度。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 49) "3"
        "县级以上人民政府农业行政部门应当加强对农业投入品使用的监督管理和指导，建立健全农业投入品安全使用制度。")
        "第49条第3款规定农业行政部门监管指导职责。"])

theorem art49_agri_inputs_iff (f : Art49AgriInputsFacts) :
    (art49AgriInputsModel.expected f = .established ↔
      f.usedPerStandardAndRules = .established ∧
      f.observedSafeIntervalOrWithdrawalPeriod = .established ∧
      f.usedStateBannedAgriInput = .negated ∧
      (f.cropIsVegFruitTeaOrTcmHerb = .negated ∨ f.usedExtremelyOrHighlyToxicPesticide = .negated) ∧
      (f.isEnterpriseOrFarmerCoop = .negated ∨ f.keptAgriInputUsageRecords = .established)) ∧
    (art49AgriInputsModel.expected f = .negated ↔
      f.usedPerStandardAndRules = .negated ∨
      f.observedSafeIntervalOrWithdrawalPeriod = .negated ∨
      f.usedStateBannedAgriInput = .established ∨
      (f.cropIsVegFruitTeaOrTcmHerb = .established ∧
       f.usedExtremelyOrHighlyToxicPesticide = .established) ∨
      (f.isEnterpriseOrFarmerCoop = .established ∧ f.keptAgriInputUsageRecords = .negated)) := by
  rcases f with ⟨a, b, c, d, e, g, h⟩
  simp [art49AgriInputsModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第50条食品生产者进货查验与精确公历记录保存核查输入。 -/
@[legal_model] structure Art50IncomingCheckFacts where
  checkedSupplierLicense : FactStatus
  supplierProvidedCertificate : FactStatus
  isFoodRawMaterial : FactStatus
  inspectedPerFoodSafetyStandard : FactStatus
  itemMeetsFoodSafetyStandard : FactStatus
  isProductionEnterprise : FactStatus
  recordedAllRequiredFieldsAndVouchers : FactStatus
  retention : Art50RetentionFacts
  deriving DecidableEq, Repr

/-- 第50条双输出：`(采购查验与安全准入合规, 生产企业进货查验记录与保质期满后6个月/无明确期2年保存合规)`。 -/
@[legal_model] structure Art50IncomingCheckResult where
  procurementCheckValid : FactStatus
  enterpriseRecordRetentionValid : FactStatus
  deriving DecidableEq, Repr

/-- 第50条：查验供货者许可证和合格证明（无法提供合格证明的食品原料须依国标检验），不得采购使用不达标原料/添加剂/相关产品；生产企业如实记录并保存不少于保质期满后6个自然月或无明确保质期2个自然年。 -/
@[legal_model] def art50IncomingCheckModel :
    LegalModel (Art50IncomingCheckFacts → Art50IncomingCheckResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 50) "2"
    "食品生产企业应当建立食品原料、食品添加剂、食品相关产品进货查验记录制度，如实记录食品原料、食品添加剂、食品相关产品的名称、规格、数量、生产日期或者生产批号、保质期、进货日期以及供货者名称、地址、联系方式等内容，并保存相关凭证。记录和凭证保存期限不得少于产品保质期满后六个月；没有明确保质期的，保存期限不得少于二年。").literalModel
    "食品生产者采购须查验许可证与合格证明（无合格证且属食品原料时须依食品安全标准检验），且严禁采购使用不达标物料；生产企业进货查验记录与凭证保存采用精确公历月/年计算（保质期满后6个自然月；无明确保质期2个自然年）。"
    "无法提供合格证明的食品添加剂与食品相关产品不可用自检替代合格证明；自然月/年保存期采用 `TimePeriod.Ymd.addMonthsClamped?` 与 `addYearsClamped?`。"
    (fun f =>
      let certOrRawTest :=
        f.supplierProvidedCertificate.or (f.isFoodRawMaterial.and f.inspectedPerFoodSafetyStandard)
      { procurementCheckValid := FactStatus.all
          [f.checkedSupplierLicense, certOrRawTest, f.itemMeetsFoodSafetyStandard]
        enterpriseRecordRetentionValid := f.isProductionEnterprise.not.or
          (f.recordedAllRequiredFieldsAndVouchers.and (art50RetentionCompliant f.retention)) })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 50) "1"
        "食品生产者采购食品原料、食品添加剂、食品相关产品，应当查验供货者的许可证和产品合格证明；对无法提供合格证明的食品原料，应当按照食品安全标准进行检验；不得采购或者使用不符合食品安全标准的食品原料、食品添加剂、食品相关产品。")
        "第50条第1款规定进货查验、无证原料依标检验及禁用不达标物料。"])

theorem art50_incoming_check_iff (f : Art50IncomingCheckFacts) :
    ((art50IncomingCheckModel.expected f).procurementCheckValid = .established ↔
      f.checkedSupplierLicense = .established ∧
      (f.supplierProvidedCertificate = .established ∨
       (f.isFoodRawMaterial = .established ∧ f.inspectedPerFoodSafetyStandard = .established)) ∧
      f.itemMeetsFoodSafetyStandard = .established) ∧
    ((art50IncomingCheckModel.expected f).procurementCheckValid = .negated ↔
      f.checkedSupplierLicense = .negated ∨
      (f.supplierProvidedCertificate = .negated ∧
       (f.isFoodRawMaterial = .negated ∨ f.inspectedPerFoodSafetyStandard = .negated)) ∨
      f.itemMeetsFoodSafetyStandard = .negated) ∧
    ((art50IncomingCheckModel.expected f).enterpriseRecordRetentionValid = .established ↔
      f.isProductionEnterprise = .negated ∨
      (f.recordedAllRequiredFieldsAndVouchers = .established ∧
       art50RetentionCompliant f.retention = .established)) ∧
    ((art50IncomingCheckModel.expected f).enterpriseRecordRetentionValid = .negated ↔
      f.isProductionEnterprise = .established ∧
      (f.recordedAllRequiredFieldsAndVouchers = .negated ∨
       art50RetentionCompliant f.retention = .negated)) := by
  rcases f with ⟨a, b, c, d, e, g, h, ret⟩
  simp [art50IncomingCheckModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第50条保存期精确公历充要刻画引理（有保质期6个自然月 vs 无保质期2个自然年）。 -/
theorem art50_retention_calendar_iff (r : Art50RetentionFacts) :
    (art50RetentionCompliant r = .established ↔
      (r.hasDefiniteShelfLife = .established ∧
       r.shelfLifeExpiryDate.valid = true ∧ r.retainedUntilDate.valid = true ∧
       r.retainedUntilDate.lt r.shelfLifeExpiryDate = false ∧
       ∃ d, r.shelfLifeExpiryDate.addMonthsClamped? 6 = some d ∧ d.le r.retainedUntilDate = true) ∨
      (r.hasDefiniteShelfLife = .negated ∧
       r.purchaseOrSaleDate.valid = true ∧ r.retainedUntilDate.valid = true ∧
       r.retainedUntilDate.lt r.purchaseOrSaleDate = false ∧
       ∃ d, r.purchaseOrSaleDate.addYearsClamped? 2 = some d ∧ d.le r.retainedUntilDate = true)) ∧
    (art50RetentionCompliant r = .negated ↔
      (r.hasDefiniteShelfLife = .established ∧
       r.shelfLifeExpiryDate.valid = true ∧ r.retainedUntilDate.valid = true ∧
       (r.retainedUntilDate.lt r.shelfLifeExpiryDate = true ∨
        (r.retainedUntilDate.lt r.shelfLifeExpiryDate = false ∧
         ∃ d, r.shelfLifeExpiryDate.addMonthsClamped? 6 = some d ∧ d.le r.retainedUntilDate = false))) ∨
      (r.hasDefiniteShelfLife = .negated ∧
       r.purchaseOrSaleDate.valid = true ∧ r.retainedUntilDate.valid = true ∧
       (r.retainedUntilDate.lt r.purchaseOrSaleDate = true ∨
        (r.retainedUntilDate.lt r.purchaseOrSaleDate = false ∧
         ∃ d, r.purchaseOrSaleDate.addYearsClamped? 2 = some d ∧ d.le r.retainedUntilDate = false)))) := by
  rcases r with ⟨hasSL, expD, purD, retD⟩
  constructor
  · cases hasSL with
    | undetermined => simp [art50RetentionCompliant]
    | established =>
      simp only [art50RetentionCompliant, retainedAtLeastMonths]
      cases hv1 : expD.valid <;> cases hv2 : retD.valid <;> cases hlt : retD.lt expD
      all_goals try simp
      cases hm : expD.addMonthsClamped? 6 <;> simp [fs_ofBool_established_iff]
    | negated =>
      simp only [art50RetentionCompliant, retainedAtLeastYears]
      cases hv1 : purD.valid <;> cases hv2 : retD.valid <;> cases hlt : retD.lt purD
      all_goals try simp
      cases hy : purD.addYearsClamped? 2 <;> simp [fs_ofBool_established_iff]
  · cases hasSL with
    | undetermined => simp [art50RetentionCompliant]
    | established =>
      simp only [art50RetentionCompliant, retainedAtLeastMonths]
      cases hv1 : expD.valid <;> cases hv2 : retD.valid <;> cases hlt : retD.lt expD
      all_goals try simp
      cases hm : expD.addMonthsClamped? 6 <;> simp [fs_ofBool_negated_iff]
    | negated =>
      simp only [art50RetentionCompliant, retainedAtLeastYears]
      cases hv1 : purD.valid <;> cases hv2 : retD.valid <;> cases hlt : retD.lt purD
      all_goals try simp
      cases hy : purD.addYearsClamped? 2 <;> simp [fs_ofBool_negated_iff]

/-- 第50条“保质期满后六个月”候选解释一：排除保质期届满当日对应日口径（`Ymd.addMonthsClamped? 6`）。 -/
@[legal_model] def art50RetentionExcludedCandidate : Candidate (Ymd × Ymd) where
  id := "food_safety_art50_6months_start_excluded"
  provisionId := "cn_04_052#art50"
  methods := [.systematic]
  basis := { kind := .statutoryText, sourceTitle := "食品安全法第50条第2款排除起算日对应日口径", effectiveDate := some 20251201 }
  status := .unverified
  applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.2.lt p.1 = false
  holds := fun p => retainedAtLeastMonths p.1 p.2 6 = .established

/-- 第50条“保质期满后六个月”候选解释二：计入起算日口径（`Ymd.addMonthsInclusive? 6`）。 -/
@[legal_model] def art50RetentionIncludedCandidate : Candidate (Ymd × Ymd) where
  id := "food_safety_art50_6months_start_included"
  provisionId := "cn_04_052#art50"
  methods := [.literal]
  basis := { kind := .statutoryText, sourceTitle := "食品安全法第50条第2款含起算日口径", effectiveDate := some 20251201 }
  status := .unverified
  applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.2.lt p.1 = false
  holds := fun p => retainedAtLeastMonthsInclusive p.1 p.2 6 = .established

@[legal_model] def art50RetentionCandidatesModel : LegalModel (Candidate (Ymd × Ymd) × Candidate (Ymd × Ymd)) :=
  art50IncomingCheckModel.withExpected (art50RetentionExcludedCandidate, art50RetentionIncludedCandidate)

theorem art50_retention_disagree_domain_iff (expD retD : Ymd)
    (he : expD.valid = true) (hr : retD.valid = true) (hlt : retD.lt expD = false) :
    (art50RetentionIncludedCandidate.holds (expD, retD) ∧
     ¬ art50RetentionExcludedCandidate.holds (expD, retD)) ↔
      (∃ dIn dEx, expD.addMonthsInclusive? 6 = some dIn ∧ expD.addMonthsClamped? 6 = some dEx ∧
        dIn.le retD = true ∧ dEx.le retD = false) := by
  have hExNe : expD.addMonthsClamped? 6 ≠ none := by
    unfold Ymd.addMonthsClamped?
    simp [he]
  simp only [art50RetentionIncludedCandidate, art50RetentionExcludedCandidate,
    retainedAtLeastMonthsInclusive, retainedAtLeastMonths, he, hr, hlt]
  cases hIn : expD.addMonthsInclusive? 6 <;> cases hEx : expD.addMonthsClamped? 6
  · exact absurd hEx hExNe
  · simp [fs_ofBool_established_iff]
  · exact absurd hEx hExNe
  · simp [fs_ofBool_established_iff]

theorem art50_retention_disagreeOn :
    DisagreeOn (fun p : Ymd × Ymd => p.1.valid = true ∧ p.2.valid = true ∧ p.2.lt p.1 = false)
      art50RetentionExcludedCandidate.holds art50RetentionIncludedCandidate.holds := by
  refine ⟨({ year := 2026, month := 1, day := 15 }, { year := 2026, month := 7, day := 14 }), ?_, ?_⟩
  · decide
  · right
    simp only [art50RetentionExcludedCandidate, art50RetentionIncludedCandidate]
    constructor <;> decide

/-- 第51条食品出厂检验记录核查输入（直接衔接第50条保存期）。 -/
@[legal_model] structure Art51OutgoingRecordFacts where
  checkedCertAndSafetyStatus : FactStatus
  recordedAllRequiredFieldsAndVouchers : FactStatus
  retention : Art50RetentionFacts
  deriving DecidableEq, Repr

/-- 第51条：食品生产企业查验出厂检验合格证和安全状况、如实记录并依第50条第2款期限保存凭证。 -/
@[legal_model] def art51OutgoingRecordModel : LegalModel (Art51OutgoingRecordFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 51) "1"
    "食品生产企业应当建立食品出厂检验记录制度，查验出厂食品的检验合格证和安全状况，如实记录食品的名称、规格、数量、生产日期或者生产批号、保质期、检验合格证号、销售日期以及购货者名称、地址、联系方式等内容，并保存相关凭证。记录和凭证保存期限应当符合本法第五十条第二款的规定。").literalModel
    "食品生产企业须查验出厂食品合格证和安全状况、完整记录并直接遵循第50条第2款保质期满后6个月/无明确期2年保存期限。"
    "保存期限直接复用 `art50RetentionCompliant`。"
    (fun f => FactStatus.all
      [f.checkedCertAndSafetyStatus, f.recordedAllRequiredFieldsAndVouchers,
       art50RetentionCompliant f.retention])
    (supporting :=
      [.related art50IncomingCheckModel.reading.source "第51条明文转致第50条第2款保存期限。"])

theorem art51_outgoing_record_iff (f : Art51OutgoingRecordFacts) :
    (art51OutgoingRecordModel.expected f = .established ↔
      f.checkedCertAndSafetyStatus = .established ∧
      f.recordedAllRequiredFieldsAndVouchers = .established ∧
      art50RetentionCompliant f.retention = .established) ∧
    (art51OutgoingRecordModel.expected f = .negated ↔
      f.checkedCertAndSafetyStatus = .negated ∨
      f.recordedAllRequiredFieldsAndVouchers = .negated ∨
      art50RetentionCompliant f.retention = .negated) := by
  rcases f with ⟨a, b, r⟩
  simp [art51OutgoingRecordModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第52条出厂前依标检验核查输入。 -/
@[legal_model] structure Art52ReleaseInspectionFacts where
  inspectedPerFoodSafetyStandard : FactStatus
  inspectionPassed : FactStatus
  deriving DecidableEq, Repr

/-- 第52条：食品、食品添加剂、食品相关产品生产者须依食品安全标准检验合格后方可出厂或销售。 -/
@[legal_model] def art52ReleaseInspectionModel :
    LegalModel (Art52ReleaseInspectionFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 52) "1"
    "食品、食品添加剂、食品相关产品的生产者，应当按照食品安全标准对所生产的食品、食品添加剂、食品相关产品进行检验，检验合格后方可出厂或者销售。").literalModel
    "未按食品安全标准检验或检验不合格的，禁止出厂或销售。"
    "须同时具备依标检验与检验合格两项事实。"
    (fun f => f.inspectedPerFoodSafetyStandard.and f.inspectionPassed)

theorem art52_release_inspection_iff (f : Art52ReleaseInspectionFacts) :
    (art52ReleaseInspectionModel.expected f = .established ↔
      f.inspectedPerFoodSafetyStandard = .established ∧ f.inspectionPassed = .established) ∧
    (art52ReleaseInspectionModel.expected f = .negated ↔
      f.inspectedPerFoodSafetyStandard = .negated ∨ f.inspectionPassed = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art52ReleaseInspectionModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第53条食品经营者进货查验、统一配送总部查验例外及批发销售记录核查输入。 -/
@[legal_model] structure Art53OperatorRecordsFacts where
  checkedLicenseAndCertLocally : FactStatus
  usesUnifiedDistribution : FactStatus
  hqUnifiedCheckAndRecord : FactStatus
  isFoodOperatingEnterprise : FactStatus
  keptIncomingRecordsLocally : FactStatus
  incomingRetention : Art50RetentionFacts
  engagesInWholesale : FactStatus
  keptWholesaleSalesRecords : FactStatus
  wholesaleRetention : Art50RetentionFacts
  deriving DecidableEq, Repr

/-- 第53条三输出：`(采购查验合规, 经营企业进货记录及保存合规, 批发企业销售记录及保存合规)`。 -/
@[legal_model] structure Art53OperatorRecordsResult where
  procurementCheckValid : FactStatus
  incomingRecordValid : FactStatus
  wholesaleRecordValid : FactStatus
  deriving DecidableEq, Repr

/-- 第53条：采购查验供货者许可证和合格证明；统一配送企业可由总部统一查验并记录；批发企业另须建立销售记录并依第50条第2款保存。 -/
@[legal_model] def art53OperatorRecordsModel :
    LegalModel (Art53OperatorRecordsFacts → Art53OperatorRecordsResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 53) "3"
    "实行统一配送经营方式的食品经营企业，可以由企业总部统一查验供货者的许可证和食品合格证明文件，进行食品进货查验记录。").literalModel
    "食品经营者采购须查验许可证与合格证明（统一配送企业可由总部统一查验与记录）；食品经营企业须建立进货记录、批发企业还须建立批发销售记录，均直接遵循第50条第2款保存期限。"
    "第3款总部统一查验记录仅在实行统一配送经营方式时替代门店单点查验记录。"
    (fun f =>
      let hqSubstitute := f.usesUnifiedDistribution.and f.hqUnifiedCheckAndRecord
      { procurementCheckValid := f.checkedLicenseAndCertLocally.or hqSubstitute
        incomingRecordValid := f.isFoodOperatingEnterprise.not.or
          ((f.keptIncomingRecordsLocally.or hqSubstitute).and
            (art50RetentionCompliant f.incomingRetention))
        wholesaleRecordValid := f.engagesInWholesale.not.or
          (f.keptWholesaleSalesRecords.and (art50RetentionCompliant f.wholesaleRetention)) })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 53) "1"
        "食品经营者采购食品，应当查验供货者的许可证和食品出厂检验合格证或者其他合格证明（以下称合格证明文件）。")
        "第53条第1款规定采购查验义务。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 53) "2"
        "食品经营企业应当建立食品进货查验记录制度，如实记录食品的名称、规格、数量、生产日期或者生产批号、保质期、进货日期以及供货者名称、地址、联系方式等内容，并保存相关凭证。记录和凭证保存期限应当符合本法第五十条第二款的规定。")
        "第53条第2款规定进货查验记录及第50条第2款保存期。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 53) "4"
        "从事食品批发业务的经营企业应当建立食品销售记录制度，如实记录批发食品的名称、规格、数量、生产日期或者生产批号、保质期、销售日期以及购货者名称、地址、联系方式等内容，并保存相关凭证。记录和凭证保存期限应当符合本法第五十条第二款的规定。")
        "第53条第4款规定批发企业销售记录及第50条第2款保存期。"])

theorem art53_operator_records_iff (f : Art53OperatorRecordsFacts) :
    ((art53OperatorRecordsModel.expected f).procurementCheckValid = .established ↔
      f.checkedLicenseAndCertLocally = .established ∨
      (f.usesUnifiedDistribution = .established ∧ f.hqUnifiedCheckAndRecord = .established)) ∧
    ((art53OperatorRecordsModel.expected f).procurementCheckValid = .negated ↔
      f.checkedLicenseAndCertLocally = .negated ∧
      (f.usesUnifiedDistribution = .negated ∨ f.hqUnifiedCheckAndRecord = .negated)) ∧
    ((art53OperatorRecordsModel.expected f).incomingRecordValid = .established ↔
      f.isFoodOperatingEnterprise = .negated ∨
      ((f.keptIncomingRecordsLocally = .established ∨
        (f.usesUnifiedDistribution = .established ∧ f.hqUnifiedCheckAndRecord = .established)) ∧
       art50RetentionCompliant f.incomingRetention = .established)) ∧
    ((art53OperatorRecordsModel.expected f).incomingRecordValid = .negated ↔
      f.isFoodOperatingEnterprise = .established ∧
      ((f.keptIncomingRecordsLocally = .negated ∧
        (f.usesUnifiedDistribution = .negated ∨ f.hqUnifiedCheckAndRecord = .negated)) ∨
       art50RetentionCompliant f.incomingRetention = .negated)) ∧
    ((art53OperatorRecordsModel.expected f).wholesaleRecordValid = .established ↔
      f.engagesInWholesale = .negated ∨
      (f.keptWholesaleSalesRecords = .established ∧
       art50RetentionCompliant f.wholesaleRetention = .established)) ∧
    ((art53OperatorRecordsModel.expected f).wholesaleRecordValid = .negated ↔
      f.engagesInWholesale = .established ∧
      (f.keptWholesaleSalesRecords = .negated ∨
       art50RetentionCompliant f.wholesaleRetention = .negated)) := by
  rcases f with ⟨a, b, c, d, e, r1, g, h, r2⟩
  simp [art53OperatorRecordsModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第54条食品贮存清库与散装贮存标示核查输入。 -/
@[legal_model] structure Art54StorageFacts where
  storedPerSafetyRequirements : FactStatus
  regularlyCheckedInventory : FactStatus
  timelyClearedSpoiledOrExpired : FactStatus
  storesBulkFood : FactStatus
  labeledBulkNameDateShelfProducerContact : FactStatus
  deriving DecidableEq, Repr

/-- 第54条：按安全要求贮存、定期查库并及时清理变质过期食品；贮存散装食品须在贮存位置标明名称、日期/批号、保质期、生产者名称及联系方式。 -/
@[legal_model] def art54StorageModel : LegalModel (Art54StorageFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 54) "1"
    "食品经营者应当按照保证食品安全的要求贮存食品，定期检查库存食品，及时清理变质或者超过保质期的食品。").literalModel
    "食品经营者贮存食品须同时做到安全贮存、定期查库、及时清理变质过期食品；若贮存散装食品，还须在贮存位置完整标示法定信息。"
    "未贮存散装食品时不触发第2款散装标示义务。"
    (fun f => FactStatus.all
      [f.storedPerSafetyRequirements, f.regularlyCheckedInventory,
       f.timelyClearedSpoiledOrExpired,
       f.storesBulkFood.not.or f.labeledBulkNameDateShelfProducerContact])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 54) "2"
        "食品经营者贮存散装食品，应当在贮存位置标明食品的名称、生产日期或者生产批号、保质期、生产者名称及联系方式等内容。")
        "第54条第2款规定散装食品贮存位置标示内容。"])

theorem art54_storage_iff (f : Art54StorageFacts) :
    (art54StorageModel.expected f = .established ↔
      f.storedPerSafetyRequirements = .established ∧
      f.regularlyCheckedInventory = .established ∧
      f.timelyClearedSpoiledOrExpired = .established ∧
      (f.storesBulkFood = .negated ∨ f.labeledBulkNameDateShelfProducerContact = .established)) ∧
    (art54StorageModel.expected f = .negated ↔
      f.storedPerSafetyRequirements = .negated ∨
      f.regularlyCheckedInventory = .negated ∨
      f.timelyClearedSpoiledOrExpired = .negated ∨
      (f.storesBulkFood = .established ∧ f.labeledBulkNameDateShelfProducerContact = .negated)) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art54StorageModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第55条餐饮服务原料控制与待加工查验核查输入（直接衔接第34条第6项）。 -/
@[legal_model] structure Art55CateringRawMaterialFacts where
  implementedRawMaterialControl : FactStatus
  procuredOnlyCompliantMaterials : FactStatus
  inspectedMaterialsBeforeProcessing : FactStatus
  art34Item6ConditionPresent : FactStatus
  processedOrUsedSuchMaterial : FactStatus
  deriving DecidableEq, Repr

/-- 第55条：餐饮服务提供者不得采购不达标原料，加工前须查验，发现第34条第6项腐败变质等情形的不得加工或使用。 -/
@[legal_model] def art55CateringRawMaterialModel :
    LegalModel (Art55CateringRawMaterialFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 55) "2"
    "餐饮服务提供者在加工过程中应当检查待加工的食品及原料，发现有本法第三十四条第六项规定情形的，不得加工或者使用。").literalModel
    "餐饮服务提供者须落实原料控制、严禁采购不达标原料、加工前查验待加工食品及原料，且发现第34条第6项情形时绝对禁止加工或使用。"
    "公开加工过程与原料来源系第1款第2句倡导项，不作为强制违法要件。"
    (fun f => FactStatus.all
      [f.implementedRawMaterialControl, f.procuredOnlyCompliantMaterials,
       f.inspectedMaterialsBeforeProcessing,
       (f.art34Item6ConditionPresent.and f.processedOrUsedSuchMaterial).not])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 55) "1"
        "餐饮服务提供者应当制定并实施原料控制要求，不得采购不符合食品安全标准的食品原料。倡导餐饮服务提供者公开加工过程，公示食品原料及其来源等信息。")
        "第55条第1款规定餐饮原料控制与禁止采购不达标原料。",
       .related art34ProhibitedFoodsModel.reading.source
        "第55条第2款明文转致第34条第6项腐败变质等情形。"])

theorem art55_catering_raw_material_iff (f : Art55CateringRawMaterialFacts) :
    (art55CateringRawMaterialModel.expected f = .established ↔
      f.implementedRawMaterialControl = .established ∧
      f.procuredOnlyCompliantMaterials = .established ∧
      f.inspectedMaterialsBeforeProcessing = .established ∧
      (f.art34Item6ConditionPresent = .negated ∨ f.processedOrUsedSuchMaterial = .negated)) ∧
    (art55CateringRawMaterialModel.expected f = .negated ↔
      f.implementedRawMaterialControl = .negated ∨
      f.procuredOnlyCompliantMaterials = .negated ∨
      f.inspectedMaterialsBeforeProcessing = .negated ∨
      (f.art34Item6ConditionPresent = .established ∧ f.processedOrUsedSuchMaterial = .established)) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art55CateringRawMaterialModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff,
    fs_not_established_iff, fs_and_negated_iff, fs_not_negated_iff]

/-- 第56条餐饮设施维护与餐具清洗消毒核查输入。 -/
@[legal_model] structure Art56CateringFacilityFacts where
  regularlyMaintainedEquipment : FactStatus
  regularlyCleanedCalibratedColdWarmUnits : FactStatus
  usedUnwashedUnsanitizedTableware : FactStatus
  entrustedCentralizedDisinfection : FactStatus
  entrustedUnitMeetsLawConditions : FactStatus
  deriving DecidableEq, Repr

/-- 第56条：定期维护清洗校验设施设备，不得使用未经清洗消毒的餐具饮具，委托集中消毒须选合规服务单位。 -/
@[legal_model] def art56CateringFacilityModel :
    LegalModel (Art56CateringFacilityFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 56) "2"
    "餐饮服务提供者应当按照要求对餐具、饮具进行清洗消毒，不得使用未经清洗消毒的餐具、饮具；餐饮服务提供者委托清洗消毒餐具、饮具的，应当委托符合本法规定条件的餐具、饮具集中消毒服务单位。").literalModel
    "餐饮服务提供者须定期维护设施设备、定期清洗校验保温与冷藏冷冻设施、严禁使用未经清洗消毒的餐具饮具；委托外部集中消毒的须委托符合本法条件的集中消毒服务单位。"
    "自行清洗消毒而不委托外部单位时不触发受托单位资质门槛。"
    (fun f => FactStatus.all
      [f.regularlyMaintainedEquipment, f.regularlyCleanedCalibratedColdWarmUnits,
       f.usedUnwashedUnsanitizedTableware.not,
       f.entrustedCentralizedDisinfection.not.or f.entrustedUnitMeetsLawConditions])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 56) "1"
        "餐饮服务提供者应当定期维护食品加工、贮存、陈列等设施、设备；定期清洗、校验保温设施及冷藏、冷冻设施。")
        "第56条第1款规定餐饮设施设备维护与温控设施校验。"])

theorem art56_catering_facility_iff (f : Art56CateringFacilityFacts) :
    (art56CateringFacilityModel.expected f = .established ↔
      f.regularlyMaintainedEquipment = .established ∧
      f.regularlyCleanedCalibratedColdWarmUnits = .established ∧
      f.usedUnwashedUnsanitizedTableware = .negated ∧
      (f.entrustedCentralizedDisinfection = .negated ∨
       f.entrustedUnitMeetsLawConditions = .established)) ∧
    (art56CateringFacilityModel.expected f = .negated ↔
      f.regularlyMaintainedEquipment = .negated ∨
      f.regularlyCleanedCalibratedColdWarmUnits = .negated ∨
      f.usedUnwashedUnsanitizedTableware = .established ∨
      (f.entrustedCentralizedDisinfection = .established ∧
       f.entrustedUnitMeetsLawConditions = .negated)) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art56CateringFacilityModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第57条集中用餐单位食堂与供餐单位核查输入。 -/
@[legal_model] structure Art57InstitutionalDiningFacts where
  canteenCompliesWithLawAndStandard : FactStatus
  ordersFromMealSupplier : FactStatus
  supplierHoldsFoodLicense : FactStatus
  canteenInspectedOrderedMeals : FactStatus
  supplierPreparedSameMealFreshly : FactStatus
  competentAuthorityManagesAndEducates : FactStatus
  deriving DecidableEq, Repr

/-- 第57条：集中用餐单位食堂依标合规，订餐须选持证供餐企业并查验、供餐单位当餐加工，主管部门加强教育管理。 -/
@[legal_model] def art57InstitutionalDiningModel :
    LegalModel (Art57InstitutionalDiningFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 57) "1"
    "学校、托幼机构、养老机构、建筑工地等集中用餐单位的食堂应当严格遵守法律、法规和食品安全标准；从供餐单位订餐的，应当从取得食品生产经营许可的企业订购，并按照要求对订购的食品进行查验。供餐单位应当严格遵守法律、法规和食品安全标准，当餐加工，确保食品安全。").literalModel
    "学校、托幼、养老、工地等集中用餐单位食堂须严格依标经营，对外订餐须向持证企业订购并查验、供餐单位须当餐加工，且主管部门须加强日常管理与隐患消除。"
    "自办食堂不对外订餐时不触发供餐企业持证与当餐加工要件。"
    (fun f => FactStatus.all
      [f.canteenCompliesWithLawAndStandard,
       f.ordersFromMealSupplier.not.or (FactStatus.all
         [f.supplierHoldsFoodLicense, f.canteenInspectedOrderedMeals, f.supplierPreparedSameMealFreshly]),
       f.competentAuthorityManagesAndEducates])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 57) "2"
        "学校、托幼机构、养老机构、建筑工地等集中用餐单位的主管部门应当加强对集中用餐单位的食品安全教育和日常管理，降低食品安全风险，及时消除食品安全隐患。")
        "第57条第2款规定集中用餐单位主管部门管理职责。"])

theorem art57_institutional_dining_iff (f : Art57InstitutionalDiningFacts) :
    (art57InstitutionalDiningModel.expected f = .established ↔
      f.canteenCompliesWithLawAndStandard = .established ∧
      (f.ordersFromMealSupplier = .negated ∨
       (f.supplierHoldsFoodLicense = .established ∧
        f.canteenInspectedOrderedMeals = .established ∧
        f.supplierPreparedSameMealFreshly = .established)) ∧
      f.competentAuthorityManagesAndEducates = .established) ∧
    (art57InstitutionalDiningModel.expected f = .negated ↔
      f.canteenCompliesWithLawAndStandard = .negated ∨
      (f.ordersFromMealSupplier = .established ∧
       (f.supplierHoldsFoodLicense = .negated ∨
        f.canteenInspectedOrderedMeals = .negated ∨
        f.supplierPreparedSameMealFreshly = .negated)) ∨
      f.competentAuthorityManagesAndEducates = .negated) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  simp [art57InstitutionalDiningModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第58条餐具饮具集中消毒服务单位核查输入。 -/
@[legal_model] structure Art58DisinfectionUnitFacts where
  hasPremisesAndEquipment : FactStatus
  waterDetergentDisinfectantCompliant : FactStatus
  batchTestedAndPassedBeforeRelease : FactStatus
  attachedDisinfectionCertificate : FactStatus
  labeledIndividualPackWithRequiredInfo : FactStatus
  deriving DecidableEq, Repr

/-- 第58条：集中消毒单位具备场所设备及合规用水药剂、逐批检验合格出厂并随附合格证、独立包装标示名称地址联系方式消毒日期使用期限。 -/
@[legal_model] def art58DisinfectionUnitModel :
    LegalModel (Art58DisinfectionUnitFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 58) "2"
    "餐具、饮具集中消毒服务单位应当对消毒餐具、饮具进行逐批检验，检验合格后方可出厂，并应当随附消毒合格证明。消毒后的餐具、饮具应当在独立包装上标注单位名称、地址、联系方式、消毒日期以及使用期限等内容。").literalModel
    "餐具饮具集中消毒服务单位须同时满足场所设备合规、用水及洗涤消毒剂合标、逐批检验合格出厂、随附消毒合格证明及独立包装完整标注五项要求。"
    "五项全生命周期合规要件缺一不可。"
    (fun f => FactStatus.all
      [f.hasPremisesAndEquipment, f.waterDetergentDisinfectantCompliant,
       f.batchTestedAndPassedBeforeRelease, f.attachedDisinfectionCertificate,
       f.labeledIndividualPackWithRequiredInfo])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 58) "1"
        "餐具、饮具集中消毒服务单位应当具备相应的作业场所、清洗消毒设备或者设施，用水和使用的洗涤剂、消毒剂应当符合相关食品安全国家标准和其他国家标准、卫生规范。")
        "第58条第1款规定作业场所设备与用水、洗涤消毒剂标准。"])

theorem art58_disinfection_unit_iff (f : Art58DisinfectionUnitFacts) :
    (art58DisinfectionUnitModel.expected f = .established ↔
      f.hasPremisesAndEquipment = .established ∧
      f.waterDetergentDisinfectantCompliant = .established ∧
      f.batchTestedAndPassedBeforeRelease = .established ∧
      f.attachedDisinfectionCertificate = .established ∧
      f.labeledIndividualPackWithRequiredInfo = .established) ∧
    (art58DisinfectionUnitModel.expected f = .negated ↔
      f.hasPremisesAndEquipment = .negated ∨
      f.waterDetergentDisinfectantCompliant = .negated ∨
      f.batchTestedAndPassedBeforeRelease = .negated ∨
      f.attachedDisinfectionCertificate = .negated ∨
      f.labeledIndividualPackWithRequiredInfo = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art58DisinfectionUnitModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第59条食品添加剂出厂检验记录核查输入（直接衔接第50条保存期）。 -/
@[legal_model] structure Art59AdditiveOutgoingRecordFacts where
  checkedCertAndSafetyStatus : FactStatus
  recordedAllRequiredFieldsAndVouchers : FactStatus
  retention : Art50RetentionFacts
  deriving DecidableEq, Repr

/-- 第59条：食品添加剂生产者建立出厂检验记录制度并依第50条第2款保存凭证。 -/
@[legal_model] def art59AdditiveOutgoingRecordModel :
    LegalModel (Art59AdditiveOutgoingRecordFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 59) "1"
    "食品添加剂生产者应当建立食品添加剂出厂检验记录制度，查验出厂产品的检验合格证和安全状况，如实记录食品添加剂的名称、规格、数量、生产日期或者生产批号、保质期、检验合格证号、销售日期以及购货者名称、地址、联系方式等相关内容，并保存相关凭证。记录和凭证保存期限应当符合本法第五十条第二款的规定。").literalModel
    "食品添加剂生产者须查验出厂产品合格证和安全状况、如实记录并按第50条第2款精确公历期限保存记录和凭证。"
    "保存期限直接复用 `art50RetentionCompliant`。"
    (fun f => FactStatus.all
      [f.checkedCertAndSafetyStatus, f.recordedAllRequiredFieldsAndVouchers,
       art50RetentionCompliant f.retention])
    (supporting :=
      [.related art50IncomingCheckModel.reading.source "第59条明文转致第50条第2款保存期限。"])

theorem art59_additive_outgoing_record_iff (f : Art59AdditiveOutgoingRecordFacts) :
    (art59AdditiveOutgoingRecordModel.expected f = .established ↔
      f.checkedCertAndSafetyStatus = .established ∧
      f.recordedAllRequiredFieldsAndVouchers = .established ∧
      art50RetentionCompliant f.retention = .established) ∧
    (art59AdditiveOutgoingRecordModel.expected f = .negated ↔
      f.checkedCertAndSafetyStatus = .negated ∨
      f.recordedAllRequiredFieldsAndVouchers = .negated ∨
      art50RetentionCompliant f.retention = .negated) := by
  rcases f with ⟨a, b, r⟩
  simp [art59AdditiveOutgoingRecordModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第60条食品添加剂进货查验记录核查输入（直接衔接第50条保存期）。 -/
@[legal_model] structure Art60AdditiveIncomingRecordFacts where
  checkedSupplierLicenseAndCert : FactStatus
  recordedAllRequiredFieldsAndVouchers : FactStatus
  retention : Art50RetentionFacts
  deriving DecidableEq, Repr

/-- 第60条：食品添加剂经营者采购查验许可证和合格证明文件、如实记录并依第50条第2款保存凭证。 -/
@[legal_model] def art60AdditiveIncomingRecordModel :
    LegalModel (Art60AdditiveIncomingRecordFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 60) "1"
    "食品添加剂经营者采购食品添加剂，应当依法查验供货者的许可证和产品合格证明文件，如实记录食品添加剂的名称、规格、数量、生产日期或者生产批号、保质期、进货日期以及供货者名称、地址、联系方式等内容，并保存相关凭证。记录和凭证保存期限应当符合本法第五十条第二款的规定。").literalModel
    "食品添加剂经营者采购须查验供货者许可证和产品合格证明、如实记录并依第50条第2款精确公历期限保存记录和凭证。"
    "保存期限直接复用 `art50RetentionCompliant`。"
    (fun f => FactStatus.all
      [f.checkedSupplierLicenseAndCert, f.recordedAllRequiredFieldsAndVouchers,
       art50RetentionCompliant f.retention])
    (supporting :=
      [.related art50IncomingCheckModel.reading.source "第60条明文转致第50条第2款保存期限。"])

theorem art60_additive_incoming_record_iff (f : Art60AdditiveIncomingRecordFacts) :
    (art60AdditiveIncomingRecordModel.expected f = .established ↔
      f.checkedSupplierLicenseAndCert = .established ∧
      f.recordedAllRequiredFieldsAndVouchers = .established ∧
      art50RetentionCompliant f.retention = .established) ∧
    (art60AdditiveIncomingRecordModel.expected f = .negated ↔
      f.checkedSupplierLicenseAndCert = .negated ∨
      f.recordedAllRequiredFieldsAndVouchers = .negated ∨
      art50RetentionCompliant f.retention = .negated) := by
  rcases f with ⟨a, b, r⟩
  simp [art60AdditiveIncomingRecordModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第61条集中交易市场开办者、柜台出租者与展销会举办者管理义务核查输入。 -/
@[legal_model] structure Art61MarketOrganizerFacts where
  reviewedMerchantLicense : FactStatus
  definedMerchantSafetyResponsibility : FactStatus
  regularlyInspectedEnvironmentAndConditions : FactStatus
  discoveredMerchantViolation : FactStatus
  timelyStoppedAndImmediatelyReportedCounty : FactStatus
  deriving DecidableEq, Repr

/-- 第61条：审查入场许可证、明确责任、定期检查，发现违法行为及时制止并立即报告所在地县级食安监管部门。 -/
@[legal_model] def art61MarketOrganizerModel : LegalModel (Art61MarketOrganizerFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 61) "1"
    "集中交易市场的开办者、柜台出租者和展销会举办者，应当依法审查入场食品经营者的许可证，明确其食品安全管理责任，定期对其经营环境和条件进行检查，发现其有违反本法规定行为的，应当及时制止并立即报告所在地县级人民政府食品安全监督管理部门。").literalModel
    "集中交易市场开办者、柜台出租者与展销会举办者须审查入场许可证、明确安全责任并定期检查；发现违法行为的须及时制止并立即向县级食安监管部门报告。"
    "未发现入场经营者违法时不触发制止报告义务。"
    (fun f => FactStatus.all
      [f.reviewedMerchantLicense, f.definedMerchantSafetyResponsibility,
       f.regularlyInspectedEnvironmentAndConditions,
       f.discoveredMerchantViolation.not.or f.timelyStoppedAndImmediatelyReportedCounty])

theorem art61_market_organizer_iff (f : Art61MarketOrganizerFacts) :
    (art61MarketOrganizerModel.expected f = .established ↔
      f.reviewedMerchantLicense = .established ∧
      f.definedMerchantSafetyResponsibility = .established ∧
      f.regularlyInspectedEnvironmentAndConditions = .established ∧
      (f.discoveredMerchantViolation = .negated ∨
       f.timelyStoppedAndImmediatelyReportedCounty = .established)) ∧
    (art61MarketOrganizerModel.expected f = .negated ↔
      f.reviewedMerchantLicense = .negated ∨
      f.definedMerchantSafetyResponsibility = .negated ∨
      f.regularlyInspectedEnvironmentAndConditions = .negated ∨
      (f.discoveredMerchantViolation = .established ∧
       f.timelyStoppedAndImmediatelyReportedCounty = .negated)) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art61MarketOrganizerModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第62条网络食品交易第三方平台提供者义务与二级处置核查输入。 -/
@[legal_model] structure Art62OnlinePlatformFacts where
  realNameRegisteredMerchant : FactStatus
  definedMerchantSafetyResponsibility : FactStatus
  licenseRequiredByLaw : FactStatus
  reviewedMerchantLicense : FactStatus
  discoveredViolation : FactStatus
  timelyStoppedAndImmediatelyReportedCounty : FactStatus
  discoveredSeriousViolation : FactStatus
  immediatelyStoppedPlatformService : FactStatus
  deriving DecidableEq, Repr

/-- 第62条三输出：`(入网准入实名与查证合规, 一般违法制止与报告合规, 严重违法立即停止平台服务合规)`。 -/
@[legal_model] structure Art62OnlinePlatformResult where
  onboardingCompliance : FactStatus
  violationReportCompliance : FactStatus
  seriousViolationStopServiceCompliance : FactStatus
  deriving DecidableEq, Repr

/-- 第62条：入网实名登记、明确责任、依法须持证的审查许可证；发现违法及时制止并立即报告县级部门；发现严重违法行为立即停止提供平台服务。 -/
@[legal_model] def art62OnlinePlatformModel :
    LegalModel (Art62OnlinePlatformFacts → Art62OnlinePlatformResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 62) "2"
    "网络食品交易第三方平台提供者发现入网食品经营者有违反本法规定行为的，应当及时制止并立即报告所在地县级人民政府食品安全监督管理部门；发现严重违法行为的，应当立即停止提供网络交易平台服务。").literalModel
    "网络食品交易第三方平台须完成实名登记、责任明确与法定情形下的许可证审查；发现违法须及时制止并立即报告县级监管部门，发现严重违法须立即停止提供网络交易平台服务。"
    "对依法免许可（如仅销售食用农产品）的入网经营者免除许可证审查但不免实名登记；严重违法停服与一般制止报告分轨判定。"
    (fun f =>
      { onboardingCompliance := FactStatus.all
          [f.realNameRegisteredMerchant, f.definedMerchantSafetyResponsibility,
           f.licenseRequiredByLaw.not.or f.reviewedMerchantLicense]
        violationReportCompliance :=
          f.discoveredViolation.not.or f.timelyStoppedAndImmediatelyReportedCounty
        seriousViolationStopServiceCompliance :=
          f.discoveredSeriousViolation.not.or f.immediatelyStoppedPlatformService })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 62) "1"
        "网络食品交易第三方平台提供者应当对入网食品经营者进行实名登记，明确其食品安全管理责任；依法应当取得许可证的，还应当审查其许可证。")
        "第62条第1款规定入网实名登记、责任明确与依法查证义务。"])

theorem art62_online_platform_iff (f : Art62OnlinePlatformFacts) :
    ((art62OnlinePlatformModel.expected f).onboardingCompliance = .established ↔
      f.realNameRegisteredMerchant = .established ∧
      f.definedMerchantSafetyResponsibility = .established ∧
      (f.licenseRequiredByLaw = .negated ∨ f.reviewedMerchantLicense = .established)) ∧
    ((art62OnlinePlatformModel.expected f).onboardingCompliance = .negated ↔
      f.realNameRegisteredMerchant = .negated ∨
      f.definedMerchantSafetyResponsibility = .negated ∨
      (f.licenseRequiredByLaw = .established ∧ f.reviewedMerchantLicense = .negated)) ∧
    ((art62OnlinePlatformModel.expected f).violationReportCompliance = .established ↔
      f.discoveredViolation = .negated ∨
      f.timelyStoppedAndImmediatelyReportedCounty = .established) ∧
    ((art62OnlinePlatformModel.expected f).violationReportCompliance = .negated ↔
      f.discoveredViolation = .established ∧
      f.timelyStoppedAndImmediatelyReportedCounty = .negated) ∧
    ((art62OnlinePlatformModel.expected f).seriousViolationStopServiceCompliance = .established ↔
      f.discoveredSeriousViolation = .negated ∨
      f.immediatelyStoppedPlatformService = .established) ∧
    ((art62OnlinePlatformModel.expected f).seriousViolationStopServiceCompliance = .negated ↔
      f.discoveredSeriousViolation = .established ∧
      f.immediatelyStoppedPlatformService = .negated) := by
  rcases f with ⟨a, b, c, d, e, g, h, i⟩
  simp [art62OnlinePlatformModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

end CnLaw.Semantics.Administrative.FoodSafety.ProductionAndProcessControl
