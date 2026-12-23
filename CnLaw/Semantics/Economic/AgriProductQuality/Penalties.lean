import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国农产品质量安全法》违法生产经营分级罚则、农户例外与跨法衔接

- 正式法名：《中华人民共和国农产品质量安全法》（全国法律目录编号 `cn_05_038`）
- 版本与生效日期：2022年9月2日第十三届全国人民代表大会常务委员会第三十六次会议修订通过（中华人民共和国主席令第一二〇号），自2023年1月1日起施行
- 官方法源：中国人大网 <http://www.npc.gov.cn/npc/c2/c30834/202209/t20220902_319195.html>（与仓库固定镜像 `lexifina/china-law@8cfb75cf` 逐字核对一致）

## 已建模条款与阅读导航
1. **第77条（跨法管辖分流）**：食用农产品进入批发、零售市场或者生产加工企业后，且《食品安全法》对其违法行为和法律责任有规定的，转由市场监督管理部门依照《食品安全法》处罚；事实未核定时保持待核。
2. **第36条第1款（禁止销售的六类农产品）**：六项明列情形及任一成立即触及不得销售禁令的三值判定。
3. **第70条第1款、第71条、第72条（三档行政处罚、农户例外与货值1万元分界）**：
   - 一般生产经营者以货值金额 10,000 元（`1_000_000` 分）为界区分定额与倍数罚款；
   - 农户适用独立定额减档罚款，不区分货值金额；
   - 显性刻画第70条第1款与第71条原文“尚不构成犯罪的”前提、第70条第1款情节严重时的吊销许可证（以有许可证为前提）与 5—15 日行政拘留；
   - 严格证明货值 9,999.99 元（`999_999` 分）与 10,000.00 元（`1_000_000` 分）一分之差在三档罚款下限处的法定阶跃（第72条下限由 5,000 元骤升至 50,000 元，达 10 倍），以及农户上限严格低于一般主体下限的法定结构。
4. **第70条第2款（明知提供场所或其他条件）**：三值“明知”边界、10万—20万元定额罚款（无货值分界与农户减档）及消费者受损连带责任触发条件。
5. **第36条第1款第（四）项单纯销售行为的解释分歧（反隐藏冲突）**：第72条第（二）项原文仅写明“使用”，未写明“销售”；在第36条第1款第（四）项单纯销售、产品另经认定不达标、归农业农村部门且已排除犯罪的共同域内，并列建模“文义归入第71条第（三）项兜底”与“体系对齐第72条第（二）项”两种候选解释并证明二者的严格罚则分歧，留交法学复核。

## 共用计算口径与模型边界
- 金额统一采用整数“分”（`Nat`，1 元 = 100 分），杜绝浮点近似；“以上”“以下”按中国立法惯例含本数，“不足”不含本数。
- 事实状态统一采用 `CnLaw.Organization.FactStatus`（`established` / `negated` / `undetermined`），未查明事实绝不静默塌缩为肯定或否定。
- 本模块不判断粮食收购储存运输（第80条）、具体部门执法分工、个案从轻减轻免罚裁量、数违法行为竞合或《食品安全法》内部罚则计算。
-/

namespace CnLaw.Semantics.AgriProductQuality.Penalties
open CnLaw CnLaw.Organization CnLaw.Interpretation

/-! ## 一、第77条与第70—72条：跨法管辖分流 -/

@[legal_source] def art77 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_038", "2022-09-02", 77, "1"⟩
  quotation := "《中华人民共和国食品安全法》对食用农产品进入批发、零售市场或者生产加工企业后的违法行为和法律责任有规定的，由县级以上地方人民政府市场监督管理部门依照其规定进行处罚。"

@[legal_source] def art70p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_038", "2022-09-02", 70, "1"⟩
  quotation := "违反本法规定，农产品生产经营者有下列行为之一，尚不构成犯罪的，由县级以上地方人民政府农业农村主管部门责令停止生产经营、追回已经销售的农产品，对违法生产经营的农产品进行无害化处理或者予以监督销毁，没收违法所得，并可以没收用于违法生产经营的工具、设备、原料等物品；违法生产经营的农产品货值金额不足一万元的，并处十万元以上十五万元以下罚款，货值金额一万元以上的，并处货值金额十五倍以上三十倍以下罚款；对农户，并处一千元以上一万元以下罚款；情节严重的，有许可证的吊销许可证，并可以由公安机关对其直接负责的主管人员和其他直接责任人员处五日以上十五日以下拘留：\n（一）在农产品生产经营过程中使用国家禁止使用的农业投入品或者其他有毒有害物质；\n（二）销售含有国家禁止使用的农药、兽药或者其他化合物的农产品；\n（三）销售病死、毒死或者死因不明的动物及其产品。"

@[legal_source] def art71 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_038", "2022-09-02", 71, "1"⟩
  quotation := "违反本法规定，农产品生产经营者有下列行为之一，尚不构成犯罪的，由县级以上地方人民政府农业农村主管部门责令停止生产经营、追回已经销售的农产品，对违法生产经营的农产品进行无害化处理或者予以监督销毁，没收违法所得，并可以没收用于违法生产经营的工具、设备、原料等物品；违法生产经营的农产品货值金额不足一万元的，并处五万元以上十万元以下罚款，货值金额一万元以上的，并处货值金额十倍以上二十倍以下罚款；对农户，并处五百元以上五千元以下罚款：\n（一）销售农药、兽药等化学物质残留或者含有的重金属等有毒有害物质不符合农产品质量安全标准的农产品；\n（二）销售含有的致病性寄生虫、微生物或者生物毒素不符合农产品质量安全标准的农产品；\n（三）销售其他不符合农产品质量安全标准的农产品。"

@[legal_source] def art72 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_038", "2022-09-02", 72, "1"⟩
  quotation := "违反本法规定，农产品生产经营者有下列行为之一的，由县级以上地方人民政府农业农村主管部门责令停止生产经营、追回已经销售的农产品，对违法生产经营的农产品进行无害化处理或者予以监督销毁，没收违法所得，并可以没收用于违法生产经营的工具、设备、原料等物品；违法生产经营的农产品货值金额不足一万元的，并处五千元以上五万元以下罚款，货值金额一万元以上的，并处货值金额五倍以上十倍以下罚款；对农户，并处三百元以上三千元以下罚款：\n（一）在农产品生产场所以及生产活动中使用的设施、设备、消毒剂、洗涤剂等不符合国家有关质量安全规定；\n（二）未按照国家有关强制性标准或者其他农产品质量安全规定使用保鲜剂、防腐剂、添加剂、包装材料等，或者使用的保鲜剂、防腐剂、添加剂、包装材料等不符合国家有关强制性标准或者其他质量安全规定；\n（三）将农产品与有毒有害物质一同储存、运输。"

@[legal_source] def art78 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_038", "2022-09-02", 78, "1"⟩
  quotation := "违反本法规定，构成犯罪的，依法追究刑事责任。"

/-- 处罚管辖分流轨道：市场监督管理部门依《食品安全法》处罚、农业农村主管部门依本法处罚，以及前提未核定时的待核状态。 -/
@[legal_model, legal_non_action] inductive EnforcementTrack where
  | marketRegulatorFoodSafety
  | agricultureRuralLaw
  | pending
  deriving DecidableEq, Repr

attribute [legal_auxiliary "三值认识状态下事实未核定时的待核轨道，非法条明列执法机关"] EnforcementTrack.pending

/-- 第77条与第70—72条明列的两条行政处罚管辖轨道。 -/
@[legal_model] def enforcementTracks : List EnforcementTrack :=
  [.marketRegulatorFoodSafety, .agricultureRuralLaw]

@[legal_model] def enforcementTracksModel : LegalModel (List EnforcementTrack) :=
  ⟨{ source := art77
     methods := [.literal, .systematic]
     conclusion := "食用农产品进入市场或加工企业后且《食品安全法》有规定时归市场监督管理部门处罚，其余适用本法农业农村主管部门处罚轨道。"
     scopeNote := "仅限行政处罚管辖轨道区分，不涵盖公安机关治安拘留、刑事侦查或第80条粮食专门管理。"
     supporting := [⟨art70p1, .relatedProvision, "同版第70条第1款明列县级以上地方人民政府农业农村主管部门。"⟩] },
   enforcementTracks⟩

@[legal_model] def enforcementTracksMapping : LegalModel.EnumerationMapping enforcementTracksModel :=
  { entries := [
      ("市场监督管理部门依照其规定进行处罚", [.marketRegulatorFoodSafety]),
      ("县级以上地方人民政府农业农村主管部门", [.agricultureRuralLaw])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第77条处罚管辖分流判定。
`edibleMarketStage`：系食用农产品且已进入批发、零售市场或者生产加工企业；
`foodSafetyCovered`：《食品安全法》对该违法行为和法律责任有规定。
两者均成立时转市场监管部门；任一被否定时留归农业农村主管部门；其余情形保持待核。 -/
@[legal_model] def routeEnforcement (edibleMarketStage foodSafetyCovered : FactStatus) :
    EnforcementTrack :=
  match edibleMarketStage.and foodSafetyCovered with
  | .established => .marketRegulatorFoodSafety
  | .negated => .agricultureRuralLaw
  | .undetermined => .pending

@[legal_model] def art77RoutingModel : LegalModel (FactStatus → FactStatus → EnforcementTrack) :=
  ⟨{ source := art77
     methods := [.literal, .systematic]
     conclusion := "仅当系食用农产品进入批发/零售市场或生产加工企业后、且《食品安全法》对其违法行为和法律责任有规定两个条件同时成立时，转由市场监督管理部门依《食品安全法》处罚。"
     scopeNote := "不替代《食品安全法》第123—126条具体罚则判断，亦不涵盖第80条粮食收购储存运输环节。"
     supporting := [⟨art70p1, .relatedProvision, "未触发第77条转致时，由县级以上地方人民政府农业农村主管部门依本法查处。"⟩]
     externalFacts := [
       "涉案产品是否属于食用农产品且已进入批发、零售市场或生产加工企业。",
       "《食品安全法》对该具体违法行为及法律责任是否已有规定。"] },
   routeEnforcement⟩

/-- 当且仅当“进入市场或加工企业后的食用农产品”与“《食品安全法》有规定”均已核定成立时，分流至市场监管部门。 -/
theorem art77_market_track_iff (stage covered : FactStatus) :
    art77RoutingModel.expected stage covered = .marketRegulatorFoodSafety ↔
      stage = .established ∧ covered = .established := by
  change routeEnforcement stage covered = _ ↔ _
  unfold routeEnforcement
  cases stage <;> cases covered <;> decide

/-- 任一前提经核定不成立（非食用农产品、尚处产地/收购环节或《食品安全法》未作规定），适用农业农村主管部门处罚轨道。 -/
theorem art77_agri_track_iff (stage covered : FactStatus) :
    art77RoutingModel.expected stage covered = .agricultureRuralLaw ↔
      stage = .negated ∨ covered = .negated := by
  change routeEnforcement stage covered = _ ↔ _
  unfold routeEnforcement
  cases stage <;> cases covered <;> decide

/-- 两个前提均未被否定但至少一项未核定时，严禁静默落入任一部门，保持待核。 -/
theorem art77_pending_iff (stage covered : FactStatus) :
    art77RoutingModel.expected stage covered = .pending ↔
      (stage = .undetermined ∧ covered ≠ .negated) ∨
      (covered = .undetermined ∧ stage ≠ .negated) := by
  change routeEnforcement stage covered = _ ↔ _
  unfold routeEnforcement
  cases stage <;> cases covered <;> decide

/-! ## 二、第36条第1款：禁止销售的六类农产品 -/

@[legal_source] def art36p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_038", "2022-09-02", 36, "1"⟩
  quotation := "有下列情形之一的农产品，不得销售：\n（一）含有国家禁止使用的农药、兽药或者其他化合物；\n（二）农药、兽药等化学物质残留或者含有的重金属等有毒有害物质不符合农产品质量安全标准；\n（三）含有的致病性寄生虫、微生物或者生物毒素不符合农产品质量安全标准；\n（四）未按照国家有关强制性标准以及其他农产品质量安全规定使用保鲜剂、防腐剂、添加剂、包装材料等，或者使用的保鲜剂、防腐剂、添加剂、包装材料等不符合国家有关强制性标准以及其他质量安全规定；\n（五）病死、毒死或者死因不明的动物及其产品；\n（六）其他不符合农产品质量安全标准的情形。"

/-- 第36条第1款明列的六类不得销售农产品情形。 -/
@[legal_model, legal_non_action] inductive ProhibitedSaleGround where
  | bannedChemical
  | excessResidueOrHeavyMetal
  | pathogenOrToxin
  | preservativeAdditivePackaging
  | deadOrUnknownCauseAnimal
  | otherNonCompliantStandard
  deriving DecidableEq, Repr

/-- 第36条第1款全部六项禁止销售情形列表。 -/
@[legal_model] def prohibitedSaleGrounds : List ProhibitedSaleGround :=
  [ .bannedChemical,
    .excessResidueOrHeavyMetal,
    .pathogenOrToxin,
    .preservativeAdditivePackaging,
    .deadOrUnknownCauseAnimal,
    .otherNonCompliantStandard ]

@[legal_model] def prohibitedSaleGroundsModel : LegalModel (List ProhibitedSaleGround) :=
  ⟨{ source := art36p1
     methods := [.literal]
     conclusion := "第36条第1款明列六项禁止销售情形，其中第（六）项为其他不符合农产品质量安全标准的兜底项。"
     scopeNote := "仅刻画第36条第1款禁止销售范围，不判断第36条第2款的具体处置方式。"
     externalFacts := ["各项检验检测结果或标准符合性需经外部核定。"] },
   prohibitedSaleGrounds⟩

@[legal_model] def prohibitedSaleGroundsMapping :
    LegalModel.EnumerationMapping prohibitedSaleGroundsModel :=
  { entries := [
      ("含有国家禁止使用的农药、兽药或者其他化合物", [.bannedChemical]),
      ("重金属等有毒有害物质不符合农产品质量安全标准", [.excessResidueOrHeavyMetal]),
      ("致病性寄生虫、微生物或者生物毒素", [.pathogenOrToxin]),
      ("保鲜剂、防腐剂、添加剂、包装材料等", [.preservativeAdditivePackaging]),
      ("病死、毒死或者死因不明的动物及其产品", [.deadOrUnknownCauseAnimal]),
      ("其他不符合农产品质量安全标准的情形", [.otherNonCompliantStandard])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第36条第1款禁止销售判定：六项情形中任一项成立即不得销售；全部六项被否定时方排除本款禁令；否则保持待核。 -/
@[legal_model] def saleProhibited (hasGround : ProhibitedSaleGround → FactStatus) : FactStatus :=
  ((((hasGround .bannedChemical).or (hasGround .excessResidueOrHeavyMetal)).or
    ((hasGround .pathogenOrToxin).or (hasGround .preservativeAdditivePackaging))).or
    ((hasGround .deadOrUnknownCauseAnimal).or (hasGround .otherNonCompliantStandard)))

@[legal_model] def art36SaleBanModel :
    LegalModel ((ProhibitedSaleGround → FactStatus) → FactStatus) :=
  ⟨{ source := art36p1
     methods := [.literal]
     conclusion := "六类情形采用强 Kleene 析取：只要任一情形经核定成立即触发不得销售禁令，即便其余情形未查明。"
     scopeNote := "排除第36条第1款禁令不等于已满足检疫、包装标识或承诺达标合格证等其他上市条件。"
     externalFacts := ["六项法定情形的检验或查验事实状态。"] },
   saleProhibited⟩

/-- 第36条第1款触发禁售的充要条件：至少存在一项法定禁止销售情形已核定成立。 -/
theorem art36_sale_prohibited_iff (hasGround : ProhibitedSaleGround → FactStatus) :
    art36SaleBanModel.expected hasGround = .established ↔
      ∃ g : ProhibitedSaleGround, hasGround g = .established := by
  change saleProhibited hasGround = .established ↔ _
  unfold saleProhibited
  constructor
  · intro h
    cases h1 : hasGround .bannedChemical <;>
    cases h2 : hasGround .excessResidueOrHeavyMetal <;>
    cases h3 : hasGround .pathogenOrToxin <;>
    cases h4 : hasGround .preservativeAdditivePackaging <;>
    cases h5 : hasGround .deadOrUnknownCauseAnimal <;>
    cases h6 : hasGround .otherNonCompliantStandard
    all_goals simp [h1, h2, h3, h4, h5, h6, FactStatus.or] at h
    all_goals
      first
      | exact ⟨.bannedChemical, h1⟩
      | exact ⟨.excessResidueOrHeavyMetal, h2⟩
      | exact ⟨.pathogenOrToxin, h3⟩
      | exact ⟨.preservativeAdditivePackaging, h4⟩
      | exact ⟨.deadOrUnknownCauseAnimal, h5⟩
      | exact ⟨.otherNonCompliantStandard, h6⟩
  · rintro ⟨g, hg⟩
    cases g <;>
      cases h1 : hasGround .bannedChemical <;>
      cases h2 : hasGround .excessResidueOrHeavyMetal <;>
      cases h3 : hasGround .pathogenOrToxin <;>
      cases h4 : hasGround .preservativeAdditivePackaging <;>
      cases h5 : hasGround .deadOrUnknownCauseAnimal <;>
      cases h6 : hasGround .otherNonCompliantStandard <;>
      simp_all [FactStatus.or]

/-- 仅当全部六项情形均被核定否定时，才可排除第36条第1款禁售；任意一项未查明（且无已成立项）即保持待核。 -/
theorem art36_sale_cleared_iff (hasGround : ProhibitedSaleGround → FactStatus) :
    art36SaleBanModel.expected hasGround = .negated ↔
      ∀ g : ProhibitedSaleGround, hasGround g = .negated := by
  change saleProhibited hasGround = .negated ↔ _
  unfold saleProhibited
  constructor
  · intro h g
    cases h1 : hasGround .bannedChemical <;>
    cases h2 : hasGround .excessResidueOrHeavyMetal <;>
    cases h3 : hasGround .pathogenOrToxin <;>
    cases h4 : hasGround .preservativeAdditivePackaging <;>
    cases h5 : hasGround .deadOrUnknownCauseAnimal <;>
    cases h6 : hasGround .otherNonCompliantStandard
    all_goals simp [h1, h2, h3, h4, h5, h6, FactStatus.or] at h
    cases g <;> assumption
  · intro hall
    simp [hall .bannedChemical, hall .excessResidueOrHeavyMetal,
      hall .pathogenOrToxin, hall .preservativeAdditivePackaging,
      hall .deadOrUnknownCauseAnimal, hall .otherNonCompliantStandard, FactStatus.or]

/-! ## 三、第70条第1款、第71条、第72条：主体区分、三档违法行为与罚款阶梯 -/

/-- 第70—72条区分的两类主体：一般农产品生产经营者（适用货值1万元分界及倍数罚款）与农户（适用固定减档罚款）。
作用域严格限定于《农产品质量安全法》第70—72条，不跨法推定“农户”与其他法律中“农民”“家庭农场”的外延相同。 -/
@[legal_model, legal_non_action] inductive OperatorKind where
  | generalOperator
  | ruralHousehold
  deriving DecidableEq, Repr

@[legal_model] def operatorKinds : List OperatorKind :=
  [.generalOperator, .ruralHousehold]

@[legal_model] def operatorKindsModel : LegalModel (List OperatorKind) :=
  ⟨{ source := art70p1
     methods := [.literal, .systematic]
     conclusion := "第70条第1款、第71条、第72条均将处罚主体区分为一般农产品生产经营者与农户，对农户单设定额减档罚款。"
     scopeNote := "仅区分本法第70—72条内的两类主体，不界定家庭农场、合作社成员等实务认定边界。"
     supporting := [
       ⟨art71, .relatedProvision, "同版第71条同样区分农产品生产经营者与农户。"⟩,
       ⟨art72, .relatedProvision, "同版第72条同样区分农产品生产经营者与农户。"⟩]
     externalFacts := ["涉案主体是否属于法定意义上的“农户”。"] },
   operatorKinds⟩

@[legal_model] def operatorKindsMapping : LegalModel.EnumerationMapping operatorKindsModel :=
  { entries := [
      ("农产品生产经营者", [.generalOperator]),
      ("对农户", [.ruralHousehold])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第70条第1款（3项）、第71条（3项）、第72条（3项）明列的九项法定违法行为。 -/
@[legal_model, legal_non_action] inductive ViolationItem where
  | art70UseBannedInput
  | art70SellBannedChemical
  | art70SellDeadAnimal
  | art71SellResidueOrHeavyMetal
  | art71SellPathogenOrToxin
  | art71SellOtherNonCompliant
  | art72NonCompliantFacilityOrCleaner
  | art72NonCompliantPreservativeOrPackaging
  | art72CoStoreOrTransportWithToxins
  deriving DecidableEq, Repr

@[legal_model] def art70Items : List ViolationItem :=
  [.art70UseBannedInput, .art70SellBannedChemical, .art70SellDeadAnimal]

@[legal_model] def art70ItemsModel : LegalModel (List ViolationItem) :=
  ⟨{ source := art70p1
     methods := [.literal]
     conclusion := "第70条第1款明列三项最重档违法生产经营行为。"
     scopeNote := "仅列举第70条第1款三项，不含第70条第2款明知提供场所或条件行为。" },
   art70Items⟩

@[legal_model] def art70ItemsMapping : LegalModel.EnumerationMapping art70ItemsModel :=
  { entries := [
      ("使用国家禁止使用的农业投入品或者其他有毒有害物质", [.art70UseBannedInput]),
      ("销售含有国家禁止使用的农药、兽药或者其他化合物的农产品", [.art70SellBannedChemical]),
      ("销售病死、毒死或者死因不明的动物及其产品", [.art70SellDeadAnimal])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art71Items : List ViolationItem :=
  [.art71SellResidueOrHeavyMetal, .art71SellPathogenOrToxin, .art71SellOtherNonCompliant]

@[legal_model] def art71ItemsModel : LegalModel (List ViolationItem) :=
  ⟨{ source := art71
     methods := [.literal]
     conclusion := "第71条明列三项销售不符合农产品质量安全标准农产品的违法行为。"
     scopeNote := "第（三）项为兜底项；与第72条第（二）项的衔接分歧见下文专项对照。" },
   art71Items⟩

@[legal_model] def art71ItemsMapping : LegalModel.EnumerationMapping art71ItemsModel :=
  { entries := [
      ("销售农药、兽药等化学物质残留", [.art71SellResidueOrHeavyMetal]),
      ("销售含有的致病性寄生虫、微生物或者生物毒素", [.art71SellPathogenOrToxin]),
      ("销售其他不符合农产品质量安全标准的农产品", [.art71SellOtherNonCompliant])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art72Items : List ViolationItem :=
  [.art72NonCompliantFacilityOrCleaner, .art72NonCompliantPreservativeOrPackaging, .art72CoStoreOrTransportWithToxins]

@[legal_model] def art72ItemsModel : LegalModel (List ViolationItem) :=
  ⟨{ source := art72
     methods := [.literal]
     conclusion := "第72条明列三项生产设施/投入辅助物、保鲜防腐添加剂包装材料使用及混储混运违法行为。"
     scopeNote := "第（二）项字面规范对象为使用行为，未明文写入单纯销售行为。" },
   art72Items⟩

@[legal_model] def art72ItemsMapping : LegalModel.EnumerationMapping art72ItemsModel :=
  { entries := [
      ("设施、设备、消毒剂、洗涤剂等不符合国家有关质量安全规定", [.art72NonCompliantFacilityOrCleaner]),
      ("使用保鲜剂、防腐剂、添加剂、包装材料等", [.art72NonCompliantPreservativeOrPackaging]),
      ("将农产品与有毒有害物质一同储存、运输", [.art72CoStoreOrTransportWithToxins])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 三档法定行政处罚阶梯，分别对应第70条第1款、第71条、第72条。 -/
@[legal_model, legal_non_action] inductive PenaltyTier where
  | tier70
  | tier71
  | tier72
  deriving DecidableEq, Repr

@[legal_model] def penaltyTiers : List PenaltyTier :=
  [.tier70, .tier71, .tier72]

@[legal_model] def penaltyTiersModel : LegalModel (List PenaltyTier) :=
  ⟨{ source := art70p1
     methods := [.literal, .systematic]
     conclusion := "第70条第1款、第71条与第72条构成由重到轻的三档行政罚款阶梯。"
     scopeNote := "仅对应本法第70条第1款、第71条、第72条三档；不含第73—76条其他罚则。"
     supporting := [
       ⟨art71, .relatedProvision, "同版第71条中档罚款。"⟩,
       ⟨art72, .relatedProvision, "同版第72条轻档罚款。"⟩] },
   penaltyTiers⟩

@[legal_model] def penaltyTiersMapping : LegalModel.EnumerationMapping penaltyTiersModel :=
  { entries := [
      ("并处十万元以上十五万元以下罚款", [.tier70]),
      ("并处五万元以上十万元以下罚款", [.tier71]),
      ("并处五千元以上五万元以下罚款", [.tier72])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 将九项法定违法行为映射到其所属法定处罚档次。 -/
@[legal_model] def tierOfViolation : ViolationItem → PenaltyTier
  | .art70UseBannedInput
  | .art70SellBannedChemical
  | .art70SellDeadAnimal => .tier70
  | .art71SellResidueOrHeavyMetal
  | .art71SellPathogenOrToxin
  | .art71SellOtherNonCompliant => .tier71
  | .art72NonCompliantFacilityOrCleaner
  | .art72NonCompliantPreservativeOrPackaging
  | .art72CoStoreOrTransportWithToxins => .tier72

/-- 处罚适用状态：触发对应档次行政处罚、依第77条转市场监管、构成犯罪依第78条转刑事、未构成违法，或前提未定保持待核。 -/
@[legal_model, legal_non_action] inductive PenaltyOutcome where
  | applies (tier : PenaltyTier)
  | routedToFoodSafety
  | criminalLiability
  | noViolation
  | pending
  deriving DecidableEq, Repr

attribute [legal_auxiliary "违法事实被否定时不触发罚则的状态，非法条明列处罚结果"] PenaltyOutcome.noViolation
attribute [legal_auxiliary "三值认识状态下管辖、违法或涉罪前提未核定时的待核结果，非法条明列处罚结果"] PenaltyOutcome.pending

@[legal_model] def penaltyOutcomes : List PenaltyOutcome :=
  [.applies .tier70, .applies .tier71, .applies .tier72, .routedToFoodSafety, .criminalLiability]

@[legal_model] def penaltyOutcomesModel : LegalModel (List PenaltyOutcome) :=
  ⟨{ source := art70p1
     methods := [.literal, .systematic]
     conclusion := "具体违法行为可对应本法三档行政处罚、第77条市场监管转致或第78条刑事追责。"
     scopeNote := "仅枚举本专题涉及的五类法定处置路径；不穷尽《行政处罚法》一般免罚或减轻路径。"
     supporting := [
       ⟨art71, .relatedProvision, "同版第71条中档处罚。"⟩,
       ⟨art72, .relatedProvision, "同版第72条轻档处罚。"⟩,
       ⟨art77, .relatedProvision, "同版第77条转市场监管部门依《食品安全法》处罚。"⟩,
       ⟨art78, .relatedProvision, "同版第78条构成犯罪依法追究刑事责任。"⟩] },
   penaltyOutcomes⟩

@[legal_model] def penaltyOutcomesMapping : LegalModel.EnumerationMapping penaltyOutcomesModel :=
  { entries := [
      ("并处十万元以上十五万元以下罚款", [.applies .tier70]),
      ("并处五万元以上十万元以下罚款", [.applies .tier71]),
      ("并处五千元以上五万元以下罚款", [.applies .tier72]),
      ("市场监督管理部门依照其规定进行处罚", [.routedToFoodSafety]),
      ("依法追究刑事责任", [.criminalLiability])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第70条第1款、第71条、第72条与第77、78条联动的处罚入口判定。
- 先检查是否构成涉案违法行为（`violationProven`），再检查第77条管辖分流；
- 对第70条第1款与第71条，忠实按条文原文“尚不构成犯罪的”要求 `constitutesCrime = .negated` 方可进入行政处罚，未核定涉罪时保持待核；
- 对第72条，条文自身未写“尚不构成犯罪的”，仅在已核定构成犯罪时依第78条转刑事责任；未核定涉罪但未触发犯罪认定时仍按第72条原文进入 `.applies .tier72`（两类条文的文本差异如实保留，交由法学复核）。 -/
@[legal_model] def assessPenalty (item : ViolationItem)
    (edibleMarketStage foodSafetyCovered violationProven constitutesCrime : FactStatus) :
    PenaltyOutcome :=
  match violationProven with
  | .negated => .noViolation
  | .undetermined => .pending
  | .established =>
    match routeEnforcement edibleMarketStage foodSafetyCovered with
    | .marketRegulatorFoodSafety => .routedToFoodSafety
    | .pending => .pending
    | .agricultureRuralLaw =>
      let tier := tierOfViolation item
      match tier with
      | .tier70 | .tier71 =>
        match constitutesCrime with
        | .established => .criminalLiability
        | .negated => .applies tier
        | .undetermined => .pending
      | .tier72 =>
        match constitutesCrime with
        | .established => .criminalLiability
        | .negated | .undetermined => .applies .tier72

@[legal_model] def assessPenaltyModel :
    LegalModel (ViolationItem → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := art70p1
     methods := [.literal, .systematic]
     conclusion := "综合第77条跨法分流、第70/71/72条对应档次及第70/71条原文“尚不构成犯罪的”与第78条刑事衔接规则。"
     scopeNote := "不替代公安机关立案审查或《行政处罚法》第27条行刑衔接程序裁量；第72条原文缺少“尚不构成犯罪的”字样被如实保留。"
     supporting := [
       ⟨art71, .relatedProvision, "同版第71条含“尚不构成犯罪的”前提。"⟩,
       ⟨art72, .relatedProvision, "同版第72条原文未写“尚不构成犯罪的”。"⟩,
       ⟨art77, .relatedProvision, "同版第77条食用农产品市场阶段转致《食品安全法》。"⟩,
       ⟨art78, .relatedProvision, "同版第78条构成犯罪依法追究刑事责任。"⟩]
     externalFacts := [
       "涉案行为是否构成对应条款列举的违法事实。",
       "是否属于食用农产品进入市场或加工企业后且《食品安全法》有规定的情形。",
       "涉案行为是否构成犯罪。"] },
   assessPenalty⟩

/-- 第70条第1款触发行政处罚的充要条件：违法事实成立、归农业农村管辖且已核定尚不构成犯罪。 -/
theorem art70_applies_iff (item : ViolationItem) (h70 : tierOfViolation item = .tier70)
    (stage covered proven crime : FactStatus) :
    assessPenaltyModel.expected item stage covered proven crime = .applies .tier70 ↔
      proven = .established ∧ (stage = .negated ∨ covered = .negated) ∧ crime = .negated := by
  change assessPenalty item stage covered proven crime = _ ↔ _
  unfold assessPenalty routeEnforcement
  rw [h70]
  cases proven <;> cases stage <;> cases covered <;> cases crime <;> decide

/-- 第71条触发行政处罚的充要条件：违法事实成立、归农业农村管辖且已核定尚不构成犯罪。 -/
theorem art71_applies_iff (item : ViolationItem) (h71 : tierOfViolation item = .tier71)
    (stage covered proven crime : FactStatus) :
    assessPenaltyModel.expected item stage covered proven crime = .applies .tier71 ↔
      proven = .established ∧ (stage = .negated ∨ covered = .negated) ∧ crime = .negated := by
  change assessPenalty item stage covered proven crime = _ ↔ _
  unfold assessPenalty routeEnforcement
  rw [h71]
  cases proven <;> cases stage <;> cases covered <;> cases crime <;> decide

/-- 第72条触发行政处罚的充要条件：违法事实成立、归农业农村管辖且未被认定构成犯罪（如实反映第72条原文无“尚不构成犯罪的”前置句）。 -/
theorem art72_applies_iff (item : ViolationItem) (h72 : tierOfViolation item = .tier72)
    (stage covered proven crime : FactStatus) :
    assessPenaltyModel.expected item stage covered proven crime = .applies .tier72 ↔
      proven = .established ∧ (stage = .negated ∨ covered = .negated) ∧ crime ≠ .established := by
  change assessPenalty item stage covered proven crime = _ ↔ _
  unfold assessPenalty routeEnforcement
  rw [h72]
  cases proven <;> cases stage <;> cases covered <;> cases crime <;> decide

/-- 货值金额 10,000 元分界线（整数分：`1_000_000` 分）。 -/
@[legal_model] def goodsValueThresholdFen : Nat := 1000000

/-- 计算三档罚款的法定闭区间 `[下限分, 上限分]`（金额单位：整数分）。
- 一般生产经营者：`goodsValueFen < 1_000_000`（不足一万元）适用定额区间；`1_000_000 ≤ goodsValueFen`（一万元以上）适用倍数区间；
- 农户：直接适用固定减档区间，不随货值金额变化。 -/
@[legal_model] def fineBounds (tier : PenaltyTier) (op : OperatorKind) (goodsValueFen : Nat) :
    Nat × Nat :=
  match tier, op with
  | .tier70, .generalOperator =>
    if goodsValueFen < goodsValueThresholdFen then (10000000, 15000000)
    else (15 * goodsValueFen, 30 * goodsValueFen)
  | .tier70, .ruralHousehold => (100000, 1000000)
  | .tier71, .generalOperator =>
    if goodsValueFen < goodsValueThresholdFen then (5000000, 10000000)
    else (10 * goodsValueFen, 20 * goodsValueFen)
  | .tier71, .ruralHousehold => (50000, 500000)
  | .tier72, .generalOperator =>
    if goodsValueFen < goodsValueThresholdFen then (500000, 5000000)
    else (5 * goodsValueFen, 10 * goodsValueFen)
  | .tier72, .ruralHousehold => (30000, 300000)

/-- 拟处罚款金额（整数分）是否落入该档次与主体类别对应的法定闭区间（两端均含本数）。 -/
@[legal_model] def fineAdmissible (tier : PenaltyTier) (op : OperatorKind)
    (goodsValueFen fineFen : Nat) : Bool :=
  let (lo, hi) := fineBounds tier op goodsValueFen
  decide (lo ≤ fineFen ∧ fineFen ≤ hi)

@[legal_model] def fineBoundsModel : LegalModel (PenaltyTier → OperatorKind → Nat → Nat × Nat) :=
  ⟨{ source := art70p1
     methods := [.literal, .systematic]
     conclusion := "一般主体按货值1万元（1,000,000分）分档：不足一万元适用定额区间，一万元以上适用货值倍数区间；农户适用固定减档区间，不挂钩货值。"
     scopeNote := "仅核算第70条第1款、第71条、第72条法定罚款区间，不包含没收违法所得、工具设备或一般从轻减轻裁量。"
     supporting := [
       ⟨art71, .relatedProvision, "同版第71条：5万—10万 / 10—20倍 / 农户500—5,000元。"⟩,
       ⟨art72, .relatedProvision, "同版第72条：5千—5万 / 5—10倍 / 农户300—3,000元。"⟩]
     assumptions := [
       "金额以整数分（1元=100分）表示；“不足”为严格小于（<），“以上”“以下”均含本数（≤）。"]
     externalFacts := [
       "违法生产经营农产品的货值金额及主体类别已由执法机关核定。"] },
   fineBounds⟩

@[legal_model] def fineAdmissibleModel : LegalModel (PenaltyTier → OperatorKind → Nat → Nat → Bool) :=
  ⟨{ source := art70p1
     methods := [.literal, .systematic]
     conclusion := "判定拟处罚款是否满足法定闭区间下限与上限约束。"
     scopeNote := "金额落入法定区间仅表示符合本法罚款幅度，不自动等同于个案过罚相当。"
     supporting := [
       ⟨art71, .relatedProvision, "同版第71条罚款幅度。"⟩,
       ⟨art72, .relatedProvision, "同版第72条罚款幅度。"⟩]
     assumptions := ["货值金额与拟罚款金额均以非负整数分输入。"]
     externalFacts := ["货值金额、主体类别与拟罚款金额。"] },
   fineAdmissible⟩

/-- 第70条第1款一般主体罚款合法区间充要刻画。 -/
theorem art70_general_fine_iff (v f : Nat) :
    fineAdmissibleModel.expected .tier70 .generalOperator v f = true ↔
      (v < 1000000 ∧ 10000000 ≤ f ∧ f ≤ 15000000) ∨
      (1000000 ≤ v ∧ 15 * v ≤ f ∧ f ≤ 30 * v) := by
  change fineAdmissible .tier70 .generalOperator v f = true ↔ _
  by_cases hv : v < 1000000 <;>
    simp [fineAdmissible, fineBounds, goodsValueThresholdFen, hv] <;> omega

/-- 第71条一般主体罚款合法区间充要刻画。 -/
theorem art71_general_fine_iff (v f : Nat) :
    fineAdmissibleModel.expected .tier71 .generalOperator v f = true ↔
      (v < 1000000 ∧ 5000000 ≤ f ∧ f ≤ 10000000) ∨
      (1000000 ≤ v ∧ 10 * v ≤ f ∧ f ≤ 20 * v) := by
  change fineAdmissible .tier71 .generalOperator v f = true ↔ _
  by_cases hv : v < 1000000 <;>
    simp [fineAdmissible, fineBounds, goodsValueThresholdFen, hv] <;> omega

/-- 第72条一般主体罚款合法区间充要刻画。 -/
theorem art72_general_fine_iff (v f : Nat) :
    fineAdmissibleModel.expected .tier72 .generalOperator v f = true ↔
      (v < 1000000 ∧ 500000 ≤ f ∧ f ≤ 5000000) ∨
      (1000000 ≤ v ∧ 5 * v ≤ f ∧ f ≤ 10 * v) := by
  change fineAdmissible .tier72 .generalOperator v f = true ↔ _
  by_cases hv : v < 1000000 <;>
    simp [fineAdmissible, fineBounds, goodsValueThresholdFen, hv] <;> omega

/-- 农户减档罚款不依赖货值金额 `v`，三档分别为 1,000–10,000 元、500–5,000 元、300–3,000 元。 -/
theorem ruralHousehold_fine_value_invariant (tier : PenaltyTier) (v₁ v₂ f : Nat) :
    fineAdmissibleModel.expected tier .ruralHousehold v₁ f =
      fineAdmissibleModel.expected tier .ruralHousehold v₂ f := by
  cases tier <;> rfl

/-- 三档对农户的法定罚款闭区间充要刻画（单位：整数分，不区分货值金额）。 -/
theorem ruralHousehold_fine_iff (tier : PenaltyTier) (v f : Nat) :
    fineAdmissibleModel.expected tier .ruralHousehold v f = true ↔
      (tier = .tier70 ∧ 100000 ≤ f ∧ f ≤ 1000000) ∨
      (tier = .tier71 ∧ 50000 ≤ f ∧ f ≤ 500000) ∨
      (tier = .tier72 ∧ 30000 ≤ f ∧ f ≤ 300000) := by
  change fineAdmissible tier .ruralHousehold v f = true ↔ _
  cases tier <;> simp [fineAdmissible, fineBounds] <;> exact decide_eq_true_iff

/-- 货值 10,000 元临界阶跃（9,999.99 元 vs 10,000.00 元，仅差 1 分）：
- 第70条下限由 10 万元跃升至 15 万元（+5 万元，1.5 倍）；
- 第71条下限由 5 万元跃升至 10 万元（+5 万元，2 倍）；
- 第72条下限由 5 千元跃升至 5 万元（+4.5 万元，10 倍！）。
每档在临界两侧仅在单一端点（15 万元 / 10 万元 / 5 万元）相交，低于该端点的全部合法低档罚款在货值增加 1 分后均立即非法。 -/
theorem threshold_one_fen_cliff :
    (fineBoundsModel.expected .tier70 .generalOperator 999999 = (10000000, 15000000) ∧
     fineBoundsModel.expected .tier70 .generalOperator 1000000 = (15000000, 30000000)) ∧
    (fineBoundsModel.expected .tier71 .generalOperator 999999 = (5000000, 10000000) ∧
     fineBoundsModel.expected .tier71 .generalOperator 1000000 = (10000000, 20000000)) ∧
    (fineBoundsModel.expected .tier72 .generalOperator 999999 = (500000, 5000000) ∧
     fineBoundsModel.expected .tier72 .generalOperator 1000000 = (5000000, 10000000)) := by
  decide

/-- 任一档次、任一货值金额下，农户法定罚款上限严格低于一般生产经营者的法定罚款下限（两主体区间完全不相交）。 -/
theorem ruralHousehold_max_lt_general_min (tier : PenaltyTier) (v : Nat) :
    (fineBoundsModel.expected tier .ruralHousehold v).2 <
      (fineBoundsModel.expected tier .generalOperator v).1 := by
  change (fineBounds tier .ruralHousehold v).2 < (fineBounds tier .generalOperator v).1
  by_cases hv : v < 1000000 <;>
    cases tier <;>
    simp [fineBounds, goodsValueThresholdFen, hv] <;> omega

/-- 三档之间对任一主体与任一货值金额均严格满足“第72条 < 第71条 < 第70条第1款”的下限与上限单调递增关系。 -/
theorem tier_strict_ordering (op : OperatorKind) (v : Nat) :
    (fineBoundsModel.expected .tier72 op v).1 < (fineBoundsModel.expected .tier71 op v).1 ∧
    (fineBoundsModel.expected .tier71 op v).1 < (fineBoundsModel.expected .tier70 op v).1 ∧
    (fineBoundsModel.expected .tier72 op v).2 < (fineBoundsModel.expected .tier71 op v).2 ∧
    (fineBoundsModel.expected .tier71 op v).2 < (fineBoundsModel.expected .tier70 op v).2 := by
  change (fineBounds .tier72 op v).1 < (fineBounds .tier71 op v).1 ∧
    (fineBounds .tier71 op v).1 < (fineBounds .tier70 op v).1 ∧
    (fineBounds .tier72 op v).2 < (fineBounds .tier71 op v).2 ∧
    (fineBounds .tier71 op v).2 < (fineBounds .tier70 op v).2
  by_cases hv : v < 1000000 <;>
    cases op <;>
    simp [fineBounds, goodsValueThresholdFen, hv] <;> omega

/-! ### 第70条第1款情节严重的附加措施：吊销许可证与 5—15 日行政拘留 -/

/-- 第70条第1款“情节严重的，有许可证的吊销许可证”：仅适用于第70条第1款且已触发行政处罚、情节严重并持有许可证。 -/
@[legal_model] def licenseRevocationDue (tier : PenaltyTier) (severe hasLicense : FactStatus) :
    FactStatus :=
  match tier with
  | .tier70 => severe.and hasLicense
  | .tier71 | .tier72 => .negated

@[legal_model] def art70LicenseRevocationModel :
    LegalModel (PenaltyTier → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art70p1
     methods := [.literal, .systematic]
     conclusion := "吊销许可证仅见于第70条第1款，且以情节严重和涉案主体持有许可证为双重前提；第71条与第72条未规定吊销许可证。"
     scopeNote := "须在第70条第1款处罚路径已成立的前提下使用；未规定“情节严重”的具体认定标准。"
     supporting := [
       ⟨art71, .relatedProvision, "同版第71条未设吊销许可证条款。"⟩,
       ⟨art72, .relatedProvision, "同版第72条未设吊销许可证条款。"⟩]
     externalFacts := ["是否构成情节严重、涉案主体是否持有相关许可证。"] },
   licenseRevocationDue⟩

/-- 第70条第1款“情节严重的……并可以由公安机关对其直接负责的主管人员和其他直接责任人员处五日以上十五日以下拘留”。 -/
@[legal_model] def detentionDaysAdmissible (tier : PenaltyTier) (severe : FactStatus) (days : Nat) :
    Bool :=
  match tier, severe with
  | .tier70, .established => decide (5 ≤ days ∧ days ≤ 15)
  | _, _ => false

@[legal_model] def art70DetentionModel : LegalModel (PenaltyTier → FactStatus → Nat → Bool) :=
  ⟨{ source := art70p1
     methods := [.literal, .systematic]
     conclusion := "公安机关对直接负责的主管人员和其他直接责任人员可处5日至15日（均含本数）行政拘留，仅适用于第70条第1款情节严重情形。"
     scopeNote := "条文用语为“可以”，本模型仅核验法定拘留日数闭区间，不替代公安机关裁量或判断是否属于直接责任人员。"
     supporting := [
       ⟨art71, .relatedProvision, "同版第71条未设行政拘留条款。"⟩,
       ⟨art72, .relatedProvision, "同版第72条未设行政拘留条款。"⟩]
     externalFacts := ["是否构成情节严重、拟拘留对象是否属于直接负责的主管人员或其他直接责任人员。"] },
   detentionDaysAdmissible⟩

theorem art70_license_revocation_iff (tier : PenaltyTier) (severe hasLicense : FactStatus) :
    art70LicenseRevocationModel.expected tier severe hasLicense = .established ↔
      tier = .tier70 ∧ severe = .established ∧ hasLicense = .established := by
  change licenseRevocationDue tier severe hasLicense = _ ↔ _
  cases tier <;> cases severe <;> cases hasLicense <;> decide

theorem art70_detention_days_iff (tier : PenaltyTier) (severe : FactStatus) (days : Nat) :
    art70DetentionModel.expected tier severe days = true ↔
      tier = .tier70 ∧ severe = .established ∧ 5 ≤ days ∧ days ≤ 15 := by
  change detentionDaysAdmissible tier severe days = true ↔ _
  cases tier <;> cases severe <;> simp [detentionDaysAdmissible]

/-! ## 四、第70条第2款：明知提供生产经营场所或者其他条件 -/

@[legal_source] def art70p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_038", "2022-09-02", 70, "2"⟩
  quotation := "明知农产品生产经营者从事前款规定的违法行为，仍为其提供生产经营场所或者其他条件的，由县级以上地方人民政府农业农村主管部门责令停止违法行为，没收违法所得，并处十万元以上二十万元以下罚款；使消费者的合法权益受到损害的，应当与农产品生产经营者承担连带责任。"

/-- 第70条第2款提供场所或其他条件主体的责任状态。 -/
@[legal_model, legal_non_action] inductive FacilitatorOutcome where
  | liable
  | routedToFoodSafety
  | excluded
  | pending
  deriving DecidableEq, Repr

attribute [legal_auxiliary "构成要件被否定时不触发第70条第2款责任的排除状态，非法条明列结果"] FacilitatorOutcome.excluded
attribute [legal_auxiliary "三值认识状态下明知或提供条件等前提未核定时的待核状态，非法条明列结果"] FacilitatorOutcome.pending

@[legal_model] def facilitatorOutcomes : List FacilitatorOutcome :=
  [.liable, .routedToFoodSafety]

@[legal_model] def facilitatorOutcomesModel : LegalModel (List FacilitatorOutcome) :=
  ⟨{ source := art70p2
     methods := [.literal, .systematic]
     conclusion := "明知而提供场所或其他条件的，由农业农村主管部门责令停止违法行为、没收违法所得并处10万至20万元罚款；如符合第77条情形则转市场监管部门依《食品安全法》处罚。"
     scopeNote := "仅枚举本款触发与第77条转致两类法定结果，不涵盖刑事共犯追责。"
     supporting := [⟨art77, .relatedProvision, "同版第77条食用农产品市场阶段转致《食品安全法》。"⟩] },
   facilitatorOutcomes⟩

@[legal_model] def facilitatorOutcomesMapping :
    LegalModel.EnumerationMapping facilitatorOutcomesModel :=
  { entries := [
      ("并处十万元以上二十万元以下罚款", [.liable]),
      ("市场监督管理部门依照其规定进行处罚", [.routedToFoodSafety])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第70条第2款行政处罚入口：需同时具备前款违法行为、行为人明知、仍提供场所或其他条件，且未依第77条转致《食品安全法》。 -/
@[legal_model] def assessFacilitator
    (edibleMarketStage foodSafetyCovered underlyingArt70 knew providedConditions : FactStatus) :
    FacilitatorOutcome :=
  let core := (underlyingArt70.and knew).and providedConditions
  match core with
  | .negated => .excluded
  | .undetermined => .pending
  | .established =>
    match routeEnforcement edibleMarketStage foodSafetyCovered with
    | .marketRegulatorFoodSafety => .routedToFoodSafety
    | .pending => .pending
    | .agricultureRuralLaw => .liable

@[legal_model] def art70p2FacilitatorModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FacilitatorOutcome) :=
  ⟨{ source := art70p2
     methods := [.literal, .systematic]
     conclusion := "前款违法行为、明知、提供场所或其他条件三项合取成立且归农业农村主管部门管辖时触发第70条第2款行政处罚。"
     scopeNote := "本款未设置农户减档，亦不区分货值金额；不判断构成犯罪时的刑事责任。"
     supporting := [
       ⟨art70p1, .relatedProvision, "同版第70条第1款界定“前款规定的违法行为”。"⟩,
       ⟨art77, .relatedProvision, "同版第77条市场阶段衔接。"⟩]
     externalFacts := [
       "被协助者是否从事第70条第1款违法行为。",
       "提供者是否“明知”以及是否提供了生产经营场所或其他条件。",
       "是否触发第77条转致《食品安全法》。"] },
   assessFacilitator⟩

/-- 第70条第2款定额罚款区间核验：10万元以上20万元以下（`[10_000_000, 20_000_000]` 分，含两端）。 -/
@[legal_model] def facilitatorFineAdmissible (fineFen : Nat) : Bool :=
  decide (10000000 ≤ fineFen ∧ fineFen ≤ 20000000)

@[legal_model] def art70p2FineModel : LegalModel (Nat → Bool) :=
  ⟨{ source := art70p2
     methods := [.literal]
     conclusion := "并处十万元以上二十万元以下罚款，两端均含本数，无货值分界与农户例外。"
     scopeNote := "仅核算第70条第2款行政罚款幅度，不含没收违法所得。"
     externalFacts := ["拟处罚款金额（整数分）。"] },
   facilitatorFineAdmissible⟩

/-- 第70条第2款民事连带责任：提供场所或条件构成前段违法行为，且使消费者合法权益受到损害时触发。 -/
@[legal_model] def facilitatorJointLiability
    (underlyingArt70 knew providedConditions consumerHarmed : FactStatus) : FactStatus :=
  ((underlyingArt70.and knew).and providedConditions).and consumerHarmed

@[legal_model] def art70p2JointLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art70p2
     methods := [.literal]
     conclusion := "明知提供场所或其他条件且使消费者合法权益受损时，与农产品生产经营者承担连带责任。"
     scopeNote := "民事连带责任不受行政处罚管辖机关划分限制，但不替代具体损害赔偿数额及因果关系举证。"
     externalFacts := ["前款违法行为、明知、提供条件以及消费者合法权益受损事实。"] },
   facilitatorJointLiability⟩

theorem art70p2_liable_iff (stage covered underlying knew provided : FactStatus) :
    art70p2FacilitatorModel.expected stage covered underlying knew provided = .liable ↔
      underlying = .established ∧ knew = .established ∧ provided = .established ∧
      (stage = .negated ∨ covered = .negated) := by
  change assessFacilitator stage covered underlying knew provided = .liable ↔ _
  unfold assessFacilitator routeEnforcement
  cases underlying <;> cases knew <;> cases provided <;> cases stage <;> cases covered <;> decide

/-- 第70条第2款“明知”三值边界：未查明明知时保持待核，否定明知时排除，核定明知时成立。 -/
theorem art70p2_knowledge_boundary (stage covered : FactStatus)
    (hTrack : routeEnforcement stage covered = .agricultureRuralLaw) :
    art70p2FacilitatorModel.expected stage covered .established .undetermined .established = .pending ∧
    art70p2FacilitatorModel.expected stage covered .established .negated .established = .excluded ∧
    art70p2FacilitatorModel.expected stage covered .established .established .established = .liable := by
  change assessFacilitator stage covered .established .undetermined .established = .pending ∧
    assessFacilitator stage covered .established .negated .established = .excluded ∧
    assessFacilitator stage covered .established .established .established = .liable
  unfold assessFacilitator
  rw [hTrack]
  decide

theorem art70p2_fine_iff (f : Nat) :
    art70p2FineModel.expected f = true ↔ 10000000 ≤ f ∧ f ≤ 20000000 := by
  exact decide_eq_true_iff

theorem art70p2_joint_liability_iff (u k p h : FactStatus) :
    art70p2JointLiabilityModel.expected u k p h = .established ↔
      u = .established ∧ k = .established ∧ p = .established ∧ h = .established := by
  change facilitatorJointLiability u k p h = .established ↔ _
  unfold facilitatorJointLiability
  cases u <;> cases k <;> cases p <;> cases h <;> decide

/-! ## 五、第36条第1款第（四）项单纯销售行为的解释分歧（反隐藏冲突）

第36条第1款第（四）项明文禁止“销售”违规使用保鲜剂、防腐剂、添加剂、包装材料等的农产品；
但第72条第（二）项原文仅针对“使用”行为设定 5千–5万 / 5–10倍（农户 300–3,000 元）罚款，未写明“销售”。
若收购商或经销商未自行使用上述保鲜剂、防腐剂、添加剂或包装材料，而仅单纯销售该农产品，
仅当产品本身另经认定符合第71条第（三）项的不达标情形、归农业农村部门且已排除犯罪时，比较两种开放候选解释。仅违反包装使用的其他规定不能推定产品不达标。
- **解释 A（严格文义）**：第72条第（二）项不覆盖单纯销售，落入第71条第（三）项“销售其他不符合农产品质量安全标准的农产品”（5万–10万 / 10–20倍 / 农户 500–5,000 元）；
- **解释 B（体系对应）**：依第36条第1款第（四）项与第72条第（二）项的对应结构，对其适用第72条罚款档次（5千–5万 / 5–10倍 / 农户 300–3,000 元）。

按反隐藏冲突铁律，本模块不擅自选边，而是并列建模两种候选解释并严格证明二者在罚则上的实质分歧（解释 A 将使单纯销售者的罚款下限严格高于第72条第（二）项的直接违规使用者），留交法学复核定性。 -/

/-- 第36条第1款第（四）项单纯销售（非使用者）情形下的罚款核验输入。 -/
@[legal_model] structure PureSellerArt36Item4Case where
  op : OperatorKind
  goodsValueFen : Nat
  fineFen : Nat
  /-- 已销售第36条第1款第（四）项产品且销售者未自行使用涉案材料。 -/
  pureSale : FactStatus
  /-- 产品本身不符合第71条第（三）项所指标准，须独立认定。 -/
  productNoncompliant : FactStatus
  edibleMarketStage : FactStatus
  foodSafetyCovered : FactStatus
  constitutesCrime : FactStatus
  deriving DecidableEq, Repr

/-- 两读法的共同比较域。已知否定优先，否则缺项待核。域外不裁断第72条的独立适用。 -/
@[legal_model] def art36Item4ComparisonStatus (c : PureSellerArt36Item4Case) : FactStatus :=
  c.pureSale.and (c.productNoncompliant.and
    ((c.edibleMarketStage.and c.foodSafetyCovered).not.and c.constitutesCrime.not))

/-- 候选解释 A（文义兜底）：单纯销售第36条第1款第（四）项农产品落入第71条第（三）项。 -/
@[legal_model] def art36Item4LiteralCandidate : Candidate PureSellerArt36Item4Case where
  id := "cn_05_038_art36p1_i4_seller_literal_art71p3"
  provisionId := "cn_05_038#art71"
  methods := [.literal]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "《农产品质量安全法》第36条第1款第（四）项、第71条第（三）项与第72条第（二）项文义对照"
    effectiveDate := some 20230101
    scopeNote := "仅比较第36条第1款第（四）项单纯销售、产品另经认定不达标、依第77条归农业农村部门且已排除犯罪的情形。"
  }
  status := .admissibleOpen
  applies := fun c => art36Item4ComparisonStatus c = .established
  holds := fun c => art36Item4ComparisonStatus c = .established ∧
    fineAdmissible .tier71 c.op c.goodsValueFen c.fineFen = true

/-- 候选解释 B（体系对应）：单纯销售第36条第1款第（四）项农产品对应适用第72条第（二）项档次。 -/
@[legal_model] def art36Item4SystematicCandidate : Candidate PureSellerArt36Item4Case where
  id := "cn_05_038_art36p1_i4_seller_systematic_art72p2"
  provisionId := "cn_05_038#art72"
  methods := [.systematic, .purposive]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "《农产品质量安全法》第36条第1款第（四）项与第72条第（二）项体系对应解释"
    effectiveDate := some 20230101
    scopeNote := "仅比较第36条第1款第（四）项单纯销售、产品另经认定不达标、依第77条归农业农村部门且已排除犯罪的情形。"
  }
  status := .admissibleOpen
  applies := fun c => art36Item4ComparisonStatus c = .established
  holds := fun c => art36Item4ComparisonStatus c = .established ∧
    fineAdmissible .tier72 c.op c.goodsValueFen c.fineFen = true

@[legal_model] def art36Item4LiteralModel : LegalModel (Candidate PureSellerArt36Item4Case) :=
  ⟨{ source := art71
     methods := [.literal]
     conclusion := "在共同比较域内，按第72条第（二）项仅写明“使用”的字面范围，单纯销售第36条第1款第（四）项农产品将落入第71条第（三）项兜底罚款档。"
     scopeNote := "属于待法学复核的开放候选解释，非有权解释定论。"
     supporting := [
       ⟨art36p1, .relatedProvision, "同版第36条第1款第（四）项禁止销售该类农产品。"⟩,
       ⟨art72, .relatedProvision, "同版第72条第（二）项未出现“销售”二字。"⟩] },
   art36Item4LiteralCandidate⟩

@[legal_model] def art36Item4SystematicModel : LegalModel (Candidate PureSellerArt36Item4Case) :=
  ⟨{ source := art72
     methods := [.systematic, .purposive]
     conclusion := "在共同比较域内，按第36条第1款第（四）项与第72条第（二）项的体系对应关系，单纯销售该类农产品适用第72条罚款档。"
     scopeNote := "属于待法学复核的开放候选解释，非有权解释定论。"
     supporting := [
       ⟨art36p1, .relatedProvision, "同版第36条第1款第（四）项禁止销售该类农产品。"⟩,
       ⟨art71, .relatedProvision, "同版第71条第（三）项兜底条款。"⟩] },
   art36Item4SystematicCandidate⟩

/-- 共同域恰为单纯销售成立且以产品不达标事实代入第71条第（三）项时行政处罚入口成立。 -/
theorem art36_item4_comparison_iff (c : PureSellerArt36Item4Case) :
    art36Item4ComparisonStatus c = .established ↔
      c.pureSale = .established ∧
      assessPenaltyModel.expected .art71SellOtherNonCompliant c.edibleMarketStage
        c.foodSafetyCovered c.productNoncompliant c.constitutesCrime = .applies .tier71 := by
  rw [art71_applies_iff _ rfl]
  simp only [art36Item4ComparisonStatus, FactStatus.and_eq_established_iff]
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  have ha (x y : FactStatus) : x.and y = .negated ↔ x = .negated ∨ y = .negated := by
    cases x <;> cases y <;> decide
  simp only [hn, ha]

/-- 一般主体货值 5,000 元、拟罚 10,000 元，同一事实在共同域内仅符合解释 B。 -/
theorem art36_item4_seller_readings_disagree :
    DisagreeOn (fun c => art36Item4LiteralModel.expected.applies c ∧
        art36Item4SystematicModel.expected.applies c)
      art36Item4LiteralModel.expected.holds
      art36Item4SystematicModel.expected.holds := by
  refine ⟨⟨.generalOperator, 500000, 1000000, .established, .established,
    .negated, .undetermined, .negated⟩, ⟨rfl, rfl⟩, Or.inr ⟨⟨rfl, rfl⟩, ?_⟩⟩
  exact fun h => Bool.false_ne_true h.2

/-- 共同域内任意主体、任意货值，第72条下限均符合解释 B 且低于解释 A 下限。 -/
theorem art36_item4_literal_rejects_art72_min (c : PureSellerArt36Item4Case)
    (hc : art36Item4ComparisonStatus c = .established) :
    let atMin := { c with fineFen := (fineBoundsModel.expected .tier72 c.op c.goodsValueFen).1 }
    art36Item4SystematicModel.expected.holds atMin ∧
    ¬ art36Item4LiteralModel.expected.holds atMin := by
  intro atMin
  let op := c.op
  let v := c.goodsValueFen
  suffices h : fineAdmissible .tier72 op v (fineBounds .tier72 op v).1 = true ∧
      ¬ (fineAdmissible .tier71 op v (fineBounds .tier72 op v).1 = true) from
    ⟨⟨hc, h.1⟩, fun hA => h.2 hA.2⟩
  generalize op = kind
  by_cases hv : v < 1000000 <;>
    cases kind <;>
    simp [fineAdmissible, fineBounds, goodsValueThresholdFen, hv] <;> omega

-- 5万元同时落在两档金额区间。构成犯罪时两候选均排除，原入口转刑事。
example :
    let c : PureSellerArt36Item4Case := ⟨.generalOperator, 500000, 5000000,
      .established, .established, .negated, .undetermined, .established⟩
    fineAdmissible .tier71 c.op c.goodsValueFen c.fineFen = true ∧
    assessPenalty .art71SellOtherNonCompliant c.edibleMarketStage c.foodSafetyCovered
      c.productNoncompliant c.constitutesCrime = .criminalLiability ∧
    (¬ art36Item4LiteralCandidate.applies c) ∧ (¬ art36Item4SystematicCandidate.applies c) ∧
    (¬ art36Item4LiteralCandidate.holds c) ∧ (¬ art36Item4SystematicCandidate.holds c) := by
  unfold art36Item4LiteralCandidate art36Item4SystematicCandidate
  dsimp only
  decide

-- 包装使用违反其他规定，产品是否不达标须另核。任一必要条件已否定时优先排除。
example :
    let c : PureSellerArt36Item4Case := ⟨.generalOperator, 500000, 5000000,
      .established, .established, .established, .negated, .negated⟩
    art36Item4ComparisonStatus { c with productNoncompliant := .negated } = .negated ∧
    art36Item4ComparisonStatus { c with productNoncompliant := .undetermined } = .undetermined ∧
    art36Item4ComparisonStatus { c with constitutesCrime := .undetermined } = .undetermined ∧
    art36Item4ComparisonStatus { c with foodSafetyCovered := .established } = .negated ∧
    art36Item4ComparisonStatus { c with foodSafetyCovered := .undetermined } = .undetermined ∧
    art36Item4ComparisonStatus { c with pureSale := .negated, constitutesCrime := .undetermined }
      = .negated := by decide

/-! ## 六、模型临界值与边界回归样例（匿名 example） -/

-- 第77条分流三值边界：同时成立转市场监管，任一否定归农业农村，一成一定保持待核。
example :
    routeEnforcement .established .established = .marketRegulatorFoodSafety ∧
    routeEnforcement .established .negated = .agricultureRuralLaw ∧
    routeEnforcement .negated .established = .agricultureRuralLaw ∧
    routeEnforcement .established .undetermined = .pending ∧
    routeEnforcement .undetermined .established = .pending := by decide

-- 第36条第1款：任一项成立即禁售（即使其余未核定）；五项否定一项未核定时保持待核；全部否定方排除。
example :
    saleProhibited (fun | .deadOrUnknownCauseAnimal => .established | _ => .undetermined) = .established ∧
    saleProhibited (fun | .otherNonCompliantStandard => .undetermined | _ => .negated) = .undetermined ∧
    saleProhibited (fun _ => .negated) = .negated := by decide

-- 第70、71、72条临界端点与 9,999.99 元 vs 10,000.00 元（差1分）阶跃回归。
example :
    fineAdmissible .tier70 .generalOperator 999999 9999999 = false ∧
    fineAdmissible .tier70 .generalOperator 999999 10000000 = true ∧
    fineAdmissible .tier70 .generalOperator 999999 15000000 = true ∧
    fineAdmissible .tier70 .generalOperator 999999 15000001 = false ∧
    fineAdmissible .tier70 .generalOperator 1000000 14999999 = false ∧
    fineAdmissible .tier70 .generalOperator 1000000 15000000 = true ∧
    fineAdmissible .tier70 .generalOperator 1000000 30000000 = true ∧
    fineAdmissible .tier70 .generalOperator 1000000 30000001 = false ∧
    fineAdmissible .tier71 .generalOperator 999999 4999999 = false ∧
    fineAdmissible .tier71 .generalOperator 999999 5000000 = true ∧
    fineAdmissible .tier71 .generalOperator 1000000 9999999 = false ∧
    fineAdmissible .tier71 .generalOperator 1000000 10000000 = true ∧
    fineAdmissible .tier71 .generalOperator 1000000 20000000 = true ∧
    fineAdmissible .tier71 .generalOperator 1000000 20000001 = false ∧
    fineAdmissible .tier72 .generalOperator 999999 499999 = false ∧
    fineAdmissible .tier72 .generalOperator 999999 500000 = true ∧
    fineAdmissible .tier72 .generalOperator 999999 4999999 = true ∧
    fineAdmissible .tier72 .generalOperator 1000000 4999999 = false ∧
    fineAdmissible .tier72 .generalOperator 1000000 5000000 = true ∧
    fineAdmissible .tier72 .generalOperator 1000000 10000000 = true ∧
    fineAdmissible .tier72 .generalOperator 1000000 10000001 = false := by decide

-- 农户定额区间端点（货值 0 分与 100 万元均适用相同定额减档）。
example :
    fineAdmissible .tier70 .ruralHousehold 0 99999 = false ∧
    fineAdmissible .tier70 .ruralHousehold 0 100000 = true ∧
    fineAdmissible .tier70 .ruralHousehold 100000000 1000000 = true ∧
    fineAdmissible .tier70 .ruralHousehold 100000000 1000001 = false ∧
    fineAdmissible .tier71 .ruralHousehold 0 49999 = false ∧
    fineAdmissible .tier71 .ruralHousehold 0 50000 = true ∧
    fineAdmissible .tier71 .ruralHousehold 100000000 500000 = true ∧
    fineAdmissible .tier71 .ruralHousehold 100000000 500001 = false ∧
    fineAdmissible .tier72 .ruralHousehold 0 29999 = false ∧
    fineAdmissible .tier72 .ruralHousehold 0 30000 = true ∧
    fineAdmissible .tier72 .ruralHousehold 100000000 300000 = true ∧
    fineAdmissible .tier72 .ruralHousehold 100000000 300001 = false := by decide

-- 第70条第1款拘留日数端点（4/5/15/16日）及第71/72条不触发拘留与吊销。
example :
    detentionDaysAdmissible .tier70 .established 4 = false ∧
    detentionDaysAdmissible .tier70 .established 5 = true ∧
    detentionDaysAdmissible .tier70 .established 15 = true ∧
    detentionDaysAdmissible .tier70 .established 16 = false ∧
    detentionDaysAdmissible .tier70 .undetermined 5 = false ∧
    detentionDaysAdmissible .tier71 .established 5 = false ∧
    detentionDaysAdmissible .tier72 .established 5 = false ∧
    licenseRevocationDue .tier70 .established .negated = .negated ∧
    licenseRevocationDue .tier70 .established .undetermined = .undetermined ∧
    licenseRevocationDue .tier70 .established .established = .established := by decide

-- 第70条第2款定额罚款端点（99,999.99元 / 100,000.00元 / 200,000.00元 / 200,000.01元）。
example :
    facilitatorFineAdmissible 9999999 = false ∧
    facilitatorFineAdmissible 10000000 = true ∧
    facilitatorFineAdmissible 20000000 = true ∧
    facilitatorFineAdmissible 20000001 = false := by decide

-- 第70条与第72条涉罪未核定时的原文差异对照：第70/71条因原文含“尚不构成犯罪的”保持待核，第72条不含该句。
example :
    assessPenalty .art70UseBannedInput .negated .negated .established .undetermined = .pending ∧
    assessPenalty .art71SellResidueOrHeavyMetal .negated .negated .established .undetermined = .pending ∧
    assessPenalty .art72CoStoreOrTransportWithToxins .negated .negated .established .undetermined = .applies .tier72 ∧
    assessPenalty .art72CoStoreOrTransportWithToxins .negated .negated .established .established = .criminalLiability := by decide

/-! ## 七、NormVerify 逐条原文—规则机器对照投影（第36、70、71、72、77、78条） -/

@[legal_model, legal_non_action] inductive AgriPenaltyRuleClause where
  | art36p1ProhibitedSaleLead
  | art36p2DisposeProhibitedProducts
  | art70p1TailRevokeAndDetain
  | art70p2FacilitatorFine
  | art70p2ConsumerJointLiability
  | art78CriminalLiability
  deriving DecidableEq, Repr

@[legal_model] def art36p1LeadScope : LegalModel (List AgriPenaltyRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 36) "1"
    "有下列情形之一的农产品，不得销售：").literalModel
    "有下列情形之一的农产品，不得销售。" "对应第36条第1款统领句禁止销售规范。" [.art36p1ProhibitedSaleLead]

@[legal_model] def art36p1LeadMap : LegalModel.EnumerationMapping art36p1LeadScope :=
  art36p1LeadScope.mapSingleExplicit "有下列情形之一的农产品，不得销售" [.art36p1ProhibitedSaleLead]

@[norm_projection] def art36p1LeadProj : LegalModel.EnumerationProjection art36p1LeadScope :=
  art36p1LeadMap.statement .prohibition "任何单位和个人"
    (decode := art36p1LeadMap.decodeExact
      "有下列情形之一的农产品，不得销售：（一）含有国家禁止使用的农药、兽药或者其他化合物；（二）农药、兽药等化学物质残留或者含有的重金属等有毒有害物质不符合农产品质量安全标准；（三）含有的致病性寄生虫、微生物或者生物毒素不符合农产品质量安全标准；（四）未按照国家有关强制性标准以及其他农产品质量安全规定使用保鲜剂、防腐剂、添加剂、包装材料等，或者使用的保鲜剂、防腐剂、添加剂、包装材料等不符合国家有关强制性标准以及其他质量安全规定；（五）病死、毒死或者死因不明的动物及其产品；（六）其他不符合农产品质量安全标准的情形"
      "有下列情形之一的农产品，不得销售")

@[legal_model] def art36Item1Scope : LegalModel (List ProhibitedSaleGround) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 36) "1.1"
    "（一）含有国家禁止使用的农药、兽药或者其他化合物；").literalModel
    "第36条第1款第（一）项。" "对应第36条第1款第（一）项。" [.bannedChemical]
@[legal_model] def art36Item1Map : LegalModel.EnumerationMapping art36Item1Scope :=
  art36Item1Scope.mapSingleExplicit "含有国家禁止使用的农药、兽药或者其他化合物" [.bannedChemical]

@[legal_model] def art36Item2Scope : LegalModel (List ProhibitedSaleGround) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 36) "1.2"
    "（二）农药、兽药等化学物质残留或者含有的重金属等有毒有害物质不符合农产品质量安全标准；").literalModel
    "第36条第1款第（二）项。" "对应第36条第1款第（二）项。" [.excessResidueOrHeavyMetal]
@[legal_model] def art36Item2Map : LegalModel.EnumerationMapping art36Item2Scope :=
  art36Item2Scope.mapSingleExplicit "农药、兽药等化学物质残留或者含有的重金属等有毒有害物质不符合农产品质量安全标准" [.excessResidueOrHeavyMetal]

@[legal_model] def art36Item3Scope : LegalModel (List ProhibitedSaleGround) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 36) "1.3"
    "（三）含有的致病性寄生虫、微生物或者生物毒素不符合农产品质量安全标准；").literalModel
    "第36条第1款第（三）项。" "对应第36条第1款第（三）项。" [.pathogenOrToxin]
@[legal_model] def art36Item3Map : LegalModel.EnumerationMapping art36Item3Scope :=
  art36Item3Scope.mapSingleExplicit "含有的致病性寄生虫、微生物或者生物毒素不符合农产品质量安全标准" [.pathogenOrToxin]

@[legal_model] def art36Item4Scope : LegalModel (List ProhibitedSaleGround) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 36) "1.4"
    "（四）未按照国家有关强制性标准以及其他农产品质量安全规定使用保鲜剂、防腐剂、添加剂、包装材料等，或者使用的保鲜剂、防腐剂、添加剂、包装材料等不符合国家有关强制性标准以及其他质量安全规定；").literalModel
    "第36条第1款第（四）项。" "对应第36条第1款第（四）项。" [.preservativeAdditivePackaging]
@[legal_model] def art36Item4Map : LegalModel.EnumerationMapping art36Item4Scope :=
  art36Item4Scope.mapSingleExplicit "未按照国家有关强制性标准以及其他农产品质量安全规定使用保鲜剂、防腐剂、添加剂、包装材料等，或者使用的保鲜剂、防腐剂、添加剂、包装材料等不符合国家有关强制性标准以及其他质量安全规定"
  [.preservativeAdditivePackaging]

@[legal_model] def art36Item5Scope : LegalModel (List ProhibitedSaleGround) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 36) "1.5"
    "（五）病死、毒死或者死因不明的动物及其产品；").literalModel
    "第36条第1款第（五）项。" "对应第36条第1款第（五）项。" [.deadOrUnknownCauseAnimal]
@[legal_model] def art36Item5Map : LegalModel.EnumerationMapping art36Item5Scope :=
  art36Item5Scope.mapSingleExplicit "病死、毒死或者死因不明的动物及其产品" [.deadOrUnknownCauseAnimal]

@[legal_model] def art36Item6Scope : LegalModel (List ProhibitedSaleGround) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 36) "1.6"
    "（六）其他不符合农产品质量安全标准的情形。").literalModel
    "第36条第1款第（六）项。" "对应第36条第1款第（六）项。" [.otherNonCompliantStandard]
@[legal_model] def art36Item6Map : LegalModel.EnumerationMapping art36Item6Scope :=
  art36Item6Scope.mapSingleExplicit "其他不符合农产品质量安全标准的情形" [.otherNonCompliantStandard]

@[legal_model] def art36p2Scope : LegalModel (List AgriPenaltyRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 36) "2"
    "对前款规定不得销售的农产品，应当依照法律、法规的规定进行处置。").literalModel
    "对前款规定不得销售的农产品依法处置义务。" "对应第36条第2款。" [.art36p2DisposeProhibitedProducts]

@[legal_model] def art36p2Map : LegalModel.EnumerationMapping art36p2Scope :=
  art36p2Scope.mapSingleExplicit "对前款规定不得销售的农产品，应当依照法律、法规的规定进行处置" [.art36p2DisposeProhibitedProducts]

@[norm_projection] def art36p2Proj : LegalModel.EnumerationProjection art36p2Scope :=
  art36p2Map.statement .duty "有关单位和个人"

@[legal_model] def art70p1LeadScope : LegalModel (List OperatorKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 70) "1"
    "违反本法规定，农产品生产经营者有下列行为之一，尚不构成犯罪的，由县级以上地方人民政府农业农村主管部门责令停止生产经营、追回已经销售的农产品，对违法生产经营的农产品进行无害化处理或者予以监督销毁，没收违法所得，并可以没收用于违法生产经营的工具、设备、原料等物品；违法生产经营的农产品货值金额不足一万元的，并处十万元以上十五万元以下罚款，货值金额一万元以上的，并处货值金额十五倍以上三十倍以下罚款；对农户，并处一千元以上一万元以下罚款；情节严重").literalModel
    "第70条第1款最重档行政处罚主句（对应上游抽取层220字截断前缀）。"
    "对应第70条第1款主句，尾句吊销与拘留由 art70p1TailMap 补齐映射。"
    [.generalOperator, .ruralHousehold]

@[legal_model] def art70p1LeadMap : LegalModel.EnumerationMapping art70p1LeadScope :=
  art70p1LeadScope.mapAtoms
    [("违反本法规定，农产品生产经营者有下列行为之一，尚不构成犯罪的，由县级以上地方人民政府农业农村主管部门责令停止生产经营、追回已经销售的农产品，对违法生产经营的农产品进行无害化处理或者予以监督销毁，没收违法所得，并可以没收用于违法生产经营的工具、设备、原料等物品；违法生产经营的农产品货值金额不足一万元的，并处十万元以上十五万元以下罚款，货值金额一万元以上的，并处货值金额十五倍以上三十倍以下罚款", .generalOperator),
     ("对农户，并处一千元以上一万元以下罚款；情节严重", .ruralHousehold)]

theorem art70p1LeadMap_decode_pinned :
    art70p1LeadMap.decode "违反本法规定，农产品生产经营者有下列行为之一，尚不构成犯罪的，由县级以上地方人民政府农业农村主管部门责令停止生产经营、追回已经销售的农产品，对违法生产经营的农产品进行无害化处理或者予以监督销毁，没收违法所得，并可以没收用于违法生产经营的工具、设备、原料等物品；违法生产经营的农产品货值金额不足一万元的，并处十万元以上十五万元以下罚款，货值金额一万元以上的，并处货值金额十五倍以上三十倍以下罚款" = some [.generalOperator] ∧
    art70p1LeadMap.decode "对农户，并处一千元以上一万元以下罚款；情节严重" = some [.ruralHousehold] := by
  simp [art70p1LeadMap, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art70p1LeadProj : LegalModel.EnumerationProjection art70p1LeadScope :=
  art70p1LeadMap.statement .penalty "县级以上地方人民政府农业农村主管部门"
    (decode := fun text => do
      guard (text == "责令停止生产经营、追回已经销售的农产品，对违法生产经营的农产品进行无害化处理或者予以监督销毁，没收违法所得，并可以没收用于违法生产经营的工具、设备、原料等物品；并处罚款；情节严重的，有许可证的吊销许可证，并可以由公安机关对其直接负责的主管人员和其他直接责任人员处拘留")
      return art70p1LeadScope.expected)
    (prerequisites := ["农产品生产经营者有列举行为之一，尚不构成犯罪"])
    (quantityConstraint := some "货值金额不足一万元的，并处十万元以上十五万元以下罚款；货值金额一万元以上的，并处货值金额十五倍以上三十倍以下罚款；对农户，并处一千元以上一万元以下罚款；拘留五日以上十五日以下")

@[legal_model] def art70p1TailScope : LegalModel (List AgriPenaltyRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 70) "1"
    "的，有许可证的吊销许可证，并可以由公安机关对其直接负责的主管人员和其他直接责任人员处五日以上十五日以下拘留：").literalModel
    "第70条第1款情节严重时吊销许可证与五日至十五日行政拘留尾句。"
    "补全第70条第1款超出220字上游截断边界的法定文本映射。"
    [.art70p1TailRevokeAndDetain]

@[legal_model] def art70p1TailMap : LegalModel.EnumerationMapping art70p1TailScope :=
  art70p1TailScope.mapSingleExplicit "的，有许可证的吊销许可证，并可以由公安机关对其直接负责的主管人员和其他直接责任人员处五日以上十五日以下拘留"
  [.art70p1TailRevokeAndDetain]

@[legal_model] def art70Item1Scope : LegalModel (List ViolationItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 70) "1.1"
    "（一）在农产品生产经营过程中使用国家禁止使用的农业投入品或者其他有毒有害物质；").literalModel
    "第70条第1款第（一）项。" "对应第70条第1款第（一）项。" [.art70UseBannedInput]
@[legal_model] def art70Item1Map : LegalModel.EnumerationMapping art70Item1Scope :=
  art70Item1Scope.mapSingleExplicit "在农产品生产经营过程中使用国家禁止使用的农业投入品或者其他有毒有害物质" [.art70UseBannedInput]

@[legal_model] def art70Item2Scope : LegalModel (List ViolationItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 70) "1.2"
    "（二）销售含有国家禁止使用的农药、兽药或者其他化合物的农产品；").literalModel
    "第70条第1款第（二）项。" "对应第70条第1款第（二）项。" [.art70SellBannedChemical]
@[legal_model] def art70Item2Map : LegalModel.EnumerationMapping art70Item2Scope :=
  art70Item2Scope.mapSingleExplicit "销售含有国家禁止使用的农药、兽药或者其他化合物的农产品" [.art70SellBannedChemical]

@[legal_model] def art70Item3Scope : LegalModel (List ViolationItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 70) "1.3"
    "（三）销售病死、毒死或者死因不明的动物及其产品。").literalModel
    "第70条第1款第（三）项。" "对应第70条第1款第（三）项。" [.art70SellDeadAnimal]
@[legal_model] def art70Item3Map : LegalModel.EnumerationMapping art70Item3Scope :=
  art70Item3Scope.mapSingleExplicit "销售病死、毒死或者死因不明的动物及其产品" [.art70SellDeadAnimal]

@[legal_model] def art70p2FineScope : LegalModel (List AgriPenaltyRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 70) "2"
    "明知农产品生产经营者从事前款规定的违法行为，仍为其提供生产经营场所或者其他条件的，由县级以上地方人民政府农业农村主管部门责令停止违法行为，没收违法所得，并处十万元以上二十万元以下罚款；").literalModel
    "明知提供场所或其他条件之行政处罚。" "对应第70条第2款前句。" [.art70p2FacilitatorFine]

@[legal_model] def art70p2FineMap : LegalModel.EnumerationMapping art70p2FineScope :=
  art70p2FineScope.mapSingleExplicit
    "明知农产品生产经营者从事前款规定的违法行为，仍为其提供生产经营场所或者其他条件的，由县级以上地方人民政府农业农村主管部门责令停止违法行为，没收违法所得，并处十万元以上二十万元以下罚款"
    [.art70p2FacilitatorFine]

@[norm_projection] def art70p2FineProj : LegalModel.EnumerationProjection art70p2FineScope :=
  art70p2FineMap.statement .penalty "县级以上地方人民政府农业农村主管部门"
    (decode := art70p2FineMap.decodeExact
      "责令停止违法行为，没收违法所得，并处罚款"
      "明知农产品生产经营者从事前款规定的违法行为，仍为其提供生产经营场所或者其他条件的，由县级以上地方人民政府农业农村主管部门责令停止违法行为，没收违法所得，并处十万元以上二十万元以下罚款")
    (prerequisites := ["明知农产品生产经营者从事前款规定的违法行为，仍为其提供生产经营场所或者其他条件"])
    (quantityConstraint := some "十万元以上二十万元以下罚款")

@[legal_model] def art70p2JointScope : LegalModel (List AgriPenaltyRuleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 70) "2"
    "使消费者的合法权益受到损害的，应当与农产品生产经营者承担连带责任。").literalModel
    "使消费者合法权益受损承担连带责任。" "对应第70条第2款后句。" [.art70p2ConsumerJointLiability]

@[legal_model] def art70p2JointMap : LegalModel.EnumerationMapping art70p2JointScope :=
  art70p2JointScope.mapSingleExplicit "使消费者的合法权益受到损害的，应当与农产品生产经营者承担连带责任" [.art70p2ConsumerJointLiability]

@[norm_projection] def art70p2JointProj : LegalModel.EnumerationProjection art70p2JointScope :=
  art70p2JointMap.statement .penalty "为农产品生产经营者提供生产经营场所或者其他条件的单位或个人"
    (decode := art70p2JointMap.decodeWrapped "使消费者的合法权益受到损害的，应当")
    (prerequisites := ["使消费者的合法权益受到损害"])

@[legal_model] def art71LeadScope : LegalModel (List OperatorKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 71) "1"
    "违反本法规定，农产品生产经营者有下列行为之一，尚不构成犯罪的，由县级以上地方人民政府农业农村主管部门责令停止生产经营、追回已经销售的农产品，对违法生产经营的农产品进行无害化处理或者予以监督销毁，没收违法所得，并可以没收用于违法生产经营的工具、设备、原料等物品；违法生产经营的农产品货值金额不足一万元的，并处五万元以上十万元以下罚款，货值金额一万元以上的，并处货值金额十倍以上二十倍以下罚款；对农户，并处五百元以上五千元以下罚款：").literalModel
    "第71条行政处罚主句。" "对应第71条统领句。" [.generalOperator, .ruralHousehold]

@[legal_model] def art71LeadMap : LegalModel.EnumerationMapping art71LeadScope :=
  art71LeadScope.mapAtoms
    [("违反本法规定，农产品生产经营者有下列行为之一，尚不构成犯罪的，由县级以上地方人民政府农业农村主管部门责令停止生产经营、追回已经销售的农产品，对违法生产经营的农产品进行无害化处理或者予以监督销毁，没收违法所得，并可以没收用于违法生产经营的工具、设备、原料等物品；违法生产经营的农产品货值金额不足一万元的，并处五万元以上十万元以下罚款，货值金额一万元以上的，并处货值金额十倍以上二十倍以下罚款", .generalOperator),
     ("对农户，并处五百元以上五千元以下罚款", .ruralHousehold)]

theorem art71LeadMap_decode_pinned :
    art71LeadMap.decode "违反本法规定，农产品生产经营者有下列行为之一，尚不构成犯罪的，由县级以上地方人民政府农业农村主管部门责令停止生产经营、追回已经销售的农产品，对违法生产经营的农产品进行无害化处理或者予以监督销毁，没收违法所得，并可以没收用于违法生产经营的工具、设备、原料等物品；违法生产经营的农产品货值金额不足一万元的，并处五万元以上十万元以下罚款，货值金额一万元以上的，并处货值金额十倍以上二十倍以下罚款" = some [.generalOperator] ∧
    art71LeadMap.decode "对农户，并处五百元以上五千元以下罚款" = some [.ruralHousehold] := by
  simp [art71LeadMap, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art71LeadProj : LegalModel.EnumerationProjection art71LeadScope :=
  art71LeadMap.statement .penalty "县级以上地方人民政府农业农村主管部门"
    (decode := fun text => do
      guard (text == "责令停止生产经营、追回已经销售的农产品，对违法生产经营的农产品进行无害化处理或者予以监督销毁，没收违法所得，并可以没收用于违法生产经营的工具、设备、原料等物品；并处罚款")
      return art71LeadScope.expected)
    (prerequisites := ["农产品生产经营者有列举行为之一，尚不构成犯罪"])
    (quantityConstraint := some "货值金额不足一万元的，并处五万元以上十万元以下罚款；货值金额一万元以上的，并处货值金额十倍以上二十倍以下罚款；对农户，并处五百元以上五千元以下罚款")

@[legal_model] def art71Item1Scope : LegalModel (List ViolationItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 71) "1.1"
    "（一）销售农药、兽药等化学物质残留或者含有的重金属等有毒有害物质不符合农产品质量安全标准的农产品；").literalModel
    "第71条第（一）项。" "对应第71条第（一）项。" [.art71SellResidueOrHeavyMetal]
@[legal_model] def art71Item1Map : LegalModel.EnumerationMapping art71Item1Scope :=
  art71Item1Scope.mapSingleExplicit "销售农药、兽药等化学物质残留或者含有的重金属等有毒有害物质不符合农产品质量安全标准的农产品" [.art71SellResidueOrHeavyMetal]

@[legal_model] def art71Item2Scope : LegalModel (List ViolationItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 71) "1.2"
    "（二）销售含有的致病性寄生虫、微生物或者生物毒素不符合农产品质量安全标准的农产品；").literalModel
    "第71条第（二）项。" "对应第71条第（二）项。" [.art71SellPathogenOrToxin]
@[legal_model] def art71Item2Map : LegalModel.EnumerationMapping art71Item2Scope :=
  art71Item2Scope.mapSingleExplicit "销售含有的致病性寄生虫、微生物或者生物毒素不符合农产品质量安全标准的农产品" [.art71SellPathogenOrToxin]

@[legal_model] def art71Item3Scope : LegalModel (List ViolationItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 71) "1.3"
    "（三）销售其他不符合农产品质量安全标准的农产品。").literalModel
    "第71条第（三）项。" "对应第71条第（三）项。" [.art71SellOtherNonCompliant]
@[legal_model] def art71Item3Map : LegalModel.EnumerationMapping art71Item3Scope :=
  art71Item3Scope.mapSingleExplicit "销售其他不符合农产品质量安全标准的农产品" [.art71SellOtherNonCompliant]

@[legal_model] def art72LeadScope : LegalModel (List OperatorKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 72) "1"
    "违反本法规定，农产品生产经营者有下列行为之一的，由县级以上地方人民政府农业农村主管部门责令停止生产经营、追回已经销售的农产品，对违法生产经营的农产品进行无害化处理或者予以监督销毁，没收违法所得，并可以没收用于违法生产经营的工具、设备、原料等物品；违法生产经营的农产品货值金额不足一万元的，并处五千元以上五万元以下罚款，货值金额一万元以上的，并处货值金额五倍以上十倍以下罚款；对农户，并处三百元以上三千元以下罚款：").literalModel
    "第72条行政处罚主句。" "对应第72条统领句。" [.generalOperator, .ruralHousehold]

@[legal_model] def art72LeadMap : LegalModel.EnumerationMapping art72LeadScope :=
  art72LeadScope.mapAtoms
    [("违反本法规定，农产品生产经营者有下列行为之一的，由县级以上地方人民政府农业农村主管部门责令停止生产经营、追回已经销售的农产品，对违法生产经营的农产品进行无害化处理或者予以监督销毁，没收违法所得，并可以没收用于违法生产经营的工具、设备、原料等物品；违法生产经营的农产品货值金额不足一万元的，并处五千元以上五万元以下罚款，货值金额一万元以上的，并处货值金额五倍以上十倍以下罚款", .generalOperator),
     ("对农户，并处三百元以上三千元以下罚款", .ruralHousehold)]

theorem art72LeadMap_decode_pinned :
    art72LeadMap.decode "违反本法规定，农产品生产经营者有下列行为之一的，由县级以上地方人民政府农业农村主管部门责令停止生产经营、追回已经销售的农产品，对违法生产经营的农产品进行无害化处理或者予以监督销毁，没收违法所得，并可以没收用于违法生产经营的工具、设备、原料等物品；违法生产经营的农产品货值金额不足一万元的，并处五千元以上五万元以下罚款，货值金额一万元以上的，并处货值金额五倍以上十倍以下罚款" = some [.generalOperator] ∧
    art72LeadMap.decode "对农户，并处三百元以上三千元以下罚款" = some [.ruralHousehold] := by
  simp [art72LeadMap, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art72LeadProj : LegalModel.EnumerationProjection art72LeadScope :=
  art72LeadMap.statement .penalty "县级以上地方人民政府农业农村主管部门"
    (decode := fun text => do
      guard (text == "责令停止生产经营、追回已经销售的农产品，对违法生产经营的农产品进行无害化处理或者予以监督销毁，没收违法所得，并可以没收用于违法生产经营的工具、设备、原料等物品；并处罚款")
      return art72LeadScope.expected)
    (prerequisites := ["农产品生产经营者违反本法规定，有本条所列行为之一"])
    (quantityConstraint := some "货值金额不足一万元的，并处五千元以上五万元以下罚款；货值金额一万元以上的，并处货值金额五倍以上十倍以下罚款；对农户，并处三百元以上三千元以下罚款")

@[legal_model] def art72Item1Scope : LegalModel (List ViolationItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 72) "1.1"
    "（一）在农产品生产场所以及生产活动中使用的设施、设备、消毒剂、洗涤剂等不符合国家有关质量安全规定；").literalModel
    "第72条第（一）项。" "对应第72条第（一）项。" [.art72NonCompliantFacilityOrCleaner]
@[legal_model] def art72Item1Map : LegalModel.EnumerationMapping art72Item1Scope :=
  art72Item1Scope.mapSingleExplicit "在农产品生产场所以及生产活动中使用的设施、设备、消毒剂、洗涤剂等不符合国家有关质量安全规定"
  [.art72NonCompliantFacilityOrCleaner]
@[norm_projection] def art72Item1Proj : LegalModel.EnumerationProjection art72Item1Scope :=
  art72Item1Map.statement .prohibition "农产品生产经营者"

@[legal_model] def art72Item2Scope : LegalModel (List ViolationItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 72) "1.2"
    "（二）未按照国家有关强制性标准或者其他农产品质量安全规定使用保鲜剂、防腐剂、添加剂、包装材料等，或者使用的保鲜剂、防腐剂、添加剂、包装材料等不符合国家有关强制性标准或者其他质量安全规定；").literalModel
    "第72条第（二）项。" "对应第72条第（二）项。" [.art72NonCompliantPreservativeOrPackaging]
@[legal_model] def art72Item2Map : LegalModel.EnumerationMapping art72Item2Scope :=
  art72Item2Scope.mapSingleExplicit "未按照国家有关强制性标准或者其他农产品质量安全规定使用保鲜剂、防腐剂、添加剂、包装材料等，或者使用的保鲜剂、防腐剂、添加剂、包装材料等不符合国家有关强制性标准或者其他质量安全规定"
  [.art72NonCompliantPreservativeOrPackaging]
@[norm_projection] def art72Item2Proj : LegalModel.EnumerationProjection art72Item2Scope :=
  art72Item2Map.statement .prohibition "农产品生产经营者"

@[legal_model] def art72Item3Scope : LegalModel (List ViolationItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_038", "2022-09-02"⟩ (.ordinary 72) "1.3"
    "（三）将农产品与有毒有害物质一同储存、运输。").literalModel
    "第72条第（三）项。" "对应第72条第（三）项。" [.art72CoStoreOrTransportWithToxins]
@[legal_model] def art72Item3Map : LegalModel.EnumerationMapping art72Item3Scope :=
  art72Item3Scope.mapSingleExplicit "将农产品与有毒有害物质一同储存、运输" [.art72CoStoreOrTransportWithToxins]
@[norm_projection] def art72Item3Proj : LegalModel.EnumerationProjection art72Item3Scope :=
  art72Item3Map.statement .prohibition "农产品生产经营者"

@[legal_model] def art77ClauseScope : LegalModel (List EnforcementTrack) :=
  art77.literalModel
    "食用农产品进入市场或加工企业后由市场监督管理部门依《食品安全法》处罚程序。"
    "对应第77条跨法管辖分流程序。"
    [.marketRegulatorFoodSafety]

@[legal_model] def art77ClauseMap : LegalModel.EnumerationMapping art77ClauseScope :=
  art77ClauseScope.mapSingleExplicit
    "《中华人民共和国食品安全法》对食用农产品进入批发、零售市场或者生产加工企业后的违法行为和法律责任有规定的，由县级以上地方人民政府市场监督管理部门依照其规定进行处罚"
    [.marketRegulatorFoodSafety]

@[norm_projection] def art77ClauseProj : LegalModel.EnumerationProjection art77ClauseScope :=
  art77ClauseMap.statement .procedure "县级以上地方人民政府市场监督管理部门"
    (decode := art77ClauseMap.decodeExact
      "依照《中华人民共和国食品安全法》的规定进行处罚"
      "《中华人民共和国食品安全法》对食用农产品进入批发、零售市场或者生产加工企业后的违法行为和法律责任有规定的，由县级以上地方人民政府市场监督管理部门依照其规定进行处罚")
    (prerequisites := ["《中华人民共和国食品安全法》对食用农产品进入批发、零售市场或者生产加工企业后的违法行为和法律责任有规定"])

@[legal_model] def art78ClauseScope : LegalModel (List AgriPenaltyRuleClause) :=
  art78.literalModel
    "违反本法规定构成犯罪依法追究刑事责任。"
    "对应第78条刑事责任转致。"
    [.art78CriminalLiability]

@[legal_model] def art78ClauseMap : LegalModel.EnumerationMapping art78ClauseScope :=
  art78ClauseScope.mapSingleExplicit "违反本法规定，构成犯罪的，依法追究刑事责任" [.art78CriminalLiability]

@[norm_projection] def art78ClauseProj : LegalModel.EnumerationProjection art78ClauseScope :=
  art78ClauseMap.statement .penalty "司法机关"
    (decode := art78ClauseMap.decodeWrapped "违反本法规定，构成犯罪的，")
    (prerequisites := ["违反本法规定，构成犯罪"])

end CnLaw.Semantics.AgriProductQuality.Penalties
