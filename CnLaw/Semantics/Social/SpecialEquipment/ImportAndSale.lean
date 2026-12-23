import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 特种设备安全法进口许可、中文标识及提前告知
《中华人民共和国特种设备安全法》2013-06-29通过，2014-01-01施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html
-/

namespace CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值否定须有排除原事实的证据"]
private theorem absent (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取有一支成立即成立"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 出厂随附资料与设备显著位置的标识分别核对。 -/
@[legal_model] structure FactoryCheck where
  technicalFile : FactStatus
  display : FactStatus

@[legal_model] def factory :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactoryCheck) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 21, "1"⟩,
        "特种设备出厂时，应当随附安全技术规范要求的设计文件、产品质量合格证明、安装及使用维护保养说明、监督检验证明等相关技术资料和文件，并在特种设备显著位置设置产品铭牌、安全警示标志及其说明。"⟩
     methods := [.literal]
     conclusion := "按安全技术规范随附资料文件，另核产品铭牌、安全警示标志及其说明均在显著位置。"
     scopeNote := "限出厂时点。随附资料按适用规范认定，保留法条中“等”的开放性。"
     externalFacts := ["设计文件、合格证明、安装及使用维护保养说明、监督检验证明等是否按要求随附。",
       "产品铭牌、安全警示标志及其说明是否各自设在显著位置。"] },
   fun file plate sign explanation => ⟨file, plate.and (sign.and explanation)⟩⟩

theorem display_iff (f p s e : FactStatus) :
    (factory.expected f p s e).display = .established ↔
      p = .established ∧ s = .established ∧ e = .established := by
  simp only [factory, FactStatus.and_eq_established_iff]

theorem incomplete_display :
    (factory.expected .established .established .established .negated).technicalFile =
      .established ∧
    (factory.expected .established .established .established .negated).display =
      .negated := ⟨rfl, rfl⟩

@[legal_model] structure SaleCheck where
  product : FactStatus
  missingSystem : FactStatus

@[legal_model] def sale :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → SaleCheck) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 27, "1"⟩,
        "特种设备销售单位销售的特种设备，应当符合安全技术规范及相关标准的要求，其设计文件、产品质量合格证明、安装及使用维护保养说明、监督检验证明等相关技术资料和文件应当齐全。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_022", "2013-06-29", 27, "2"⟩,
        "特种设备销售单位应当建立特种设备检查验收和销售记录制度。"⟩, .relatedProvision, "销售单位应建立检查验收和销售记录制度。"⟩]
     conclusion := "销售时核设备是否符合安全技术规范和相关标准及文件是否齐全。另核制度缺失。"
     scopeNote := "限特种设备销售单位。前两款检查不能代替第三款销售禁令的审查。"
     externalFacts := ["设备是否符合安全技术规范、是否符合相关标准、销售时资料文件是否齐全。",
       "销售单位是否建立检查验收和销售记录制度。"] },
   fun safety standards complete hasSystem =>
     ⟨safety.and (standards.and complete), hasSystem.not⟩⟩

theorem product_iff (s t c h : FactStatus) :
    (sale.expected s t c h).product = .established ↔
      s = .established ∧ t = .established ∧ c = .established := by
  simp only [sale, FactStatus.and_eq_established_iff]

theorem system_separate (h : FactStatus) :
    (sale.expected .established .established .established h).product = .established ∧
    ((sale.expected .established .established .established h).missingSystem = .established ↔
      h = .negated) := ⟨rfl, absent h⟩

@[legal_model] def importConditions :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 30, "1"⟩,
        "进口的特种设备应当符合我国安全技术规范的要求，并经检验合格；需要取得我国特种设备生产许可的，应当取得许可。"⟩
     methods := [.literal]
     conclusion := "符合我国安全技术规范且经检验合格，同时满足不需我国生产许可或已取得许可。"
     scopeNote := "仅核第一款。许可需要性单独认定，不以未查到要求作为不需许可的依据。"
     externalFacts := ["是否符合我国安全技术规范、是否已经检验合格、是否需要及是否已取得我国生产许可。"] },
   fun safety inspected needLicense licensed =>
     safety.and (inspected.and (needLicense.not.or licensed))⟩

theorem import_conditions_iff (s i n l : FactStatus) :
    importConditions.expected s i n l = .established ↔
      s = .established ∧ i = .established ∧ (n = .negated ∨ l = .established) := by
  simp only [importConditions, FactStatus.and_eq_established_iff, either, absent]

theorem missing_license (n : FactStatus) :
    importConditions.expected .established .established n .negated = n.not := by
  cases n <;> rfl

theorem inspection_independent (n l : FactStatus) :
    importConditions.expected .established .negated n l = .negated := rfl

@[legal_model] structure Language where
  instructions : FactStatus
  nameplate : FactStatus
  warning : FactStatus
  explanation : FactStatus

@[legal_model] def importedFiles :
    LegalModel (FactStatus → Language → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 30, "2"⟩,
        "进口特种设备随附的技术资料和文件应当符合本法第二十一条的规定，其安装及使用维护保养说明、产品铭牌、安全警示标志及其说明应当采用中文。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨factory.reading.source, .relatedProvision, "随附技术资料和文件的法定标准。"⟩]
     conclusion := "随附资料文件须符合第21条，安装及使用维护保养说明、铭牌、安全警示标志及其说明均须采用中文。"
     scopeNote := "文件是否满足第21条按进口时点核验。不把明列项目的中文要求扩及所有设计文件。"
     externalFacts := ["进口随附资料是否符合第21条、四类明列内容是否分别采用中文。"] },
   fun file l => file.and
     (l.instructions.and (l.nameplate.and (l.warning.and l.explanation)))⟩

theorem files_iff (f : FactStatus) (l : Language) :
    importedFiles.expected f l = .established ↔
      f = .established ∧ l.instructions = .established ∧ l.nameplate = .established ∧
      l.warning = .established ∧ l.explanation = .established := by
  simp only [importedFiles, FactStatus.and_eq_established_iff]

theorem warning_translation :
    importConditions.expected .established .established .negated .negated = .established ∧
    importedFiles.expected .established
      ⟨.established, .established, .established, .negated⟩ = .negated := ⟨rfl, rfl⟩

@[legal_model] def notice :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 31, "1"⟩,
        "进口特种设备，应当向进口地负责特种设备安全监督管理的部门履行提前告知义务。"⟩
     methods := [.literal]
     conclusion := "须向进口地负责特种设备安全监督管理的部门提前告知。"
     scopeNote := "限一次实际进口，提前告知和对象正确同时核验，不另加固定提前天数。"
     externalFacts := ["该次告知是否在进口前作出、对象是否为进口地法定主管部门。没有告知时提前事实填否。"] },
   fun beforeImport properRecipient => beforeImport.and properRecipient⟩

theorem notice_iff (b r : FactStatus) :
    notice.expected b r = .established ↔ b = .established ∧ r = .established :=
  FactStatus.and_eq_established_iff b r

theorem notice_defects (r : FactStatus) :
    notice.expected .negated r = .negated ∧
    notice.expected .established .negated = .negated := ⟨rfl, rfl⟩

/-- 同一销售单位自行进口，分别核制度缺失与进口告知缺失两个独立事由。 -/
@[legal_model] def correction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 82, "2"⟩,
        "违反本法规定，特种设备销售单位未建立检查验收和销售记录制度，或者进口特种设备未履行提前告知义务的，责令改正，处一万元以上十万元以下罚款。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_022", "2013-06-29", 27, "2"⟩,
        "特种设备销售单位应当建立特种设备检查验收和销售记录制度。"⟩, .relatedProvision, "销售单位的制度义务。"⟩,
       ⟨notice.reading.source, .relatedProvision, "进口提前告知义务。"⟩]
     conclusion := "销售单位自行进口时，未建立规定制度或未履行进口提前告知义务任一成立，触发责令改正和罚款。"
     scopeNote := "只核第二款共同场景下的处罚事由，不判罚款具体数额、是否并罚或其他主体。"
     externalFacts := ["同一销售单位是否建立规定制度、是否在进口前告知、是否告知进口地法定主管部门。"] },
   fun hasSystem beforeImport properRecipient =>
     hasSystem.not.or (notice.expected beforeImport properRecipient).not⟩

theorem correction_iff (h b r : FactStatus) :
    correction.expected h b r = .established ↔
      h = .negated ∨ b = .negated ∨ r = .negated := by
  have failed (x y : FactStatus) : x.and y = .negated ↔ x = .negated ∨ y = .negated := by
    cases x <;> cases y <;> decide
  simp only [correction, notice, either, absent, failed]

theorem grounds_separate :
    correction.expected .negated .established .established = .established ∧
    correction.expected .established .established .negated = .established ∧
    correction.expected .established .established .undetermined = .undetermined ∧
    correction.expected .established .established .established = .negated :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 逐条原文—规则机器核验投影（第 21、27、30、31、82 条） -/

/-- 第 21、27、30、31、82 条规范分句与违法行为列举项。 -/
@[legal_model, legal_non_action] inductive ImportSaleClause where
  | art21FactoryDocsAndSigns
  | art27Para1SaleStandard
  | art27Para2SaleRecordSystem
  | art27Para3ProhibitedSales
  | art30Para1ImportStandardsAndLicense
  | art30Para2ImportChineseDocs
  | art30Para3ImportExportInspectionLaw
  | art31AdvanceNotice
  | art82Para1BusinessPenaltyStem
  | art82Para1Item1UnlicensedOrUninspected
  | art82Para1Item2ObsoleteScrappedOrUnmaintained
  | art82Para2RecordOrNoticePenalty
  | art82Para3ProducerPenalty
  deriving DecidableEq, Repr

@[legal_model] def art21ClauseModel : LegalModel (List ImportSaleClause) :=
  factory.reading.source.literalModel
    "特种设备出厂时须随附法定技术资料并在显著位置设置铭牌与安全警示标志及其说明。"
    "仅核对第 21 条全文。"
    [.art21FactoryDocsAndSigns]
@[legal_model] def art21ClauseMap : LegalModel.EnumerationMapping art21ClauseModel :=
  art21ClauseModel.mapSingleExplicit
    "特种设备出厂时，应当随附安全技术规范要求的设计文件、产品质量合格证明、安装及使用维护保养说明、监督检验证明等相关技术资料和文件，并在特种设备显著位置设置产品铭牌、安全警示标志及其说明"
    [.art21FactoryDocsAndSigns]
@[norm_projection] def art21ClauseProjection : LegalModel.EnumerationProjection art21ClauseModel :=
  art21ClauseMap.statement .duty "特种设备生产单位"
    (decode := art21ClauseMap.decodeExact
      "出厂时随附安全技术规范要求的设计文件、产品质量合格证明、安装及使用维护保养说明、监督检验证明等相关技术资料和文件，并在特种设备显著位置设置产品铭牌、安全警示标志及其说明"
      "特种设备出厂时，应当随附安全技术规范要求的设计文件、产品质量合格证明、安装及使用维护保养说明、监督检验证明等相关技术资料和文件，并在特种设备显著位置设置产品铭牌、安全警示标志及其说明")
    (prerequisites := ["特种设备出厂时"])
    (proceduralTiming := some "出厂时")

@[legal_model] def art27Para1Model : LegalModel (List ImportSaleClause) :=
  sale.reading.source.literalModel
    "特种设备销售单位销售的特种设备须符合安全技术规范及相关标准且资料齐全。"
    "仅核对第 27 条第 1 款。"
    [.art27Para1SaleStandard]
@[legal_model] def art27Para1Map : LegalModel.EnumerationMapping art27Para1Model :=
  art27Para1Model.mapSingleExplicit
    "特种设备销售单位销售的特种设备，应当符合安全技术规范及相关标准的要求，其设计文件、产品质量合格证明、安装及使用维护保养说明、监督检验证明等相关技术资料和文件应当齐全"
    [.art27Para1SaleStandard]
@[norm_projection] def art27Para1Projection : LegalModel.EnumerationProjection art27Para1Model :=
  art27Para1Map.statement .duty "特种设备销售单位"
    (decode := art27Para1Map.decodeExact
      "销售的特种设备应当符合安全技术规范及相关标准的要求，相关技术资料和文件应当齐全"
      "特种设备销售单位销售的特种设备，应当符合安全技术规范及相关标准的要求，其设计文件、产品质量合格证明、安装及使用维护保养说明、监督检验证明等相关技术资料和文件应当齐全")

@[legal_model] def art27Para2Model : LegalModel (List ImportSaleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_022", "2013-06-29"⟩ 27 "2" "特种设备销售单位应当建立特种设备检查验收和销售记录制度。").literalModel
    "特种设备销售单位须建立检查验收和销售记录制度。"
    "仅核对第 27 条第 2 款。"
    [.art27Para2SaleRecordSystem]
@[legal_model] def art27Para2Map : LegalModel.EnumerationMapping art27Para2Model :=
  art27Para2Model.mapSingleExplicit "特种设备销售单位应当建立特种设备检查验收和销售记录制度" [.art27Para2SaleRecordSystem]
@[norm_projection] def art27Para2Projection : LegalModel.EnumerationProjection art27Para2Model :=
  art27Para2Map.statement .duty "特种设备销售单位"
    (decode := art27Para2Map.decodeExact
      "建立特种设备检查验收和销售记录制度"
      "特种设备销售单位应当建立特种设备检查验收和销售记录制度")

@[legal_model] def art27Para3Model : LegalModel (List ImportSaleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_022", "2013-06-29"⟩ 27 "3"
    "禁止销售未取得许可生产的特种设备，未经检验和检验不合格的特种设备，或者国家明令淘汰和已经报废的特种设备。").literalModel
    "禁止销售未取得许可生产、未经检验或检验不合格、国家明令淘汰和已报废特种设备。"
    "仅核对第 27 条第 3 款。"
    [.art27Para3ProhibitedSales]
@[legal_model] def art27Para3Map : LegalModel.EnumerationMapping art27Para3Model :=
  art27Para3Model.mapSingleExplicit
    "禁止销售未取得许可生产的特种设备，未经检验和检验不合格的特种设备，或者国家明令淘汰和已经报废的特种设备"
    [.art27Para3ProhibitedSales]
@[norm_projection] def art27Para3Projection : LegalModel.EnumerationProjection art27Para3Model :=
  art27Para3Map.statement .prohibition "特种设备销售单位"
    (decode := art27Para3Map.decode)

@[legal_model] def art30Para1Model : LegalModel (List ImportSaleClause) :=
  importConditions.reading.source.literalModel
    "进口特种设备须符合我国安全技术规范并检验合格，需要生产许可的须取得许可。"
    "仅核对第 30 条第 1 款。"
    [.art30Para1ImportStandardsAndLicense]
@[legal_model] def art30Para1Map : LegalModel.EnumerationMapping art30Para1Model :=
  art30Para1Model.mapSingleExplicit
    "进口的特种设备应当符合我国安全技术规范的要求，并经检验合格；需要取得我国特种设备生产许可的，应当取得许可"
    [.art30Para1ImportStandardsAndLicense]
@[norm_projection] def art30Para1Projection : LegalModel.EnumerationProjection art30Para1Model :=
  art30Para1Map.statement .duty "进口特种设备单位"
    (decode := art30Para1Map.decode)

@[legal_model] def art30Para2Model : LegalModel (List ImportSaleClause) :=
  importedFiles.reading.source.literalModel
    "进口特种设备随附资料须符合第 21 条且明列说明、铭牌及警示标志须采用中文。"
    "仅核对第 30 条第 2 款。"
    [.art30Para2ImportChineseDocs]
@[legal_model] def art30Para2Map : LegalModel.EnumerationMapping art30Para2Model :=
  art30Para2Model.mapSingleExplicit
    "进口特种设备随附的技术资料和文件应当符合本法第二十一条的规定，其安装及使用维护保养说明、产品铭牌、安全警示标志及其说明应当采用中文"
    [.art30Para2ImportChineseDocs]
@[norm_projection] def art30Para2Projection : LegalModel.EnumerationProjection art30Para2Model :=
  art30Para2Map.statement .duty "进口特种设备单位"
    (decode := art30Para2Map.decode)

@[legal_model] def art30Para3Model : LegalModel (List ImportSaleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_022", "2013-06-29"⟩ 30 "3"
    "特种设备的进出口检验，应当遵守有关进出口商品检验的法律、行政法规。").literalModel
    "特种设备进出口检验须遵守有关进出口商品检验的法律、行政法规。"
    "仅核对第 30 条第 3 款。"
    [.art30Para3ImportExportInspectionLaw]
@[legal_model] def art30Para3Map : LegalModel.EnumerationMapping art30Para3Model :=
  art30Para3Model.mapSingleExplicit "特种设备的进出口检验，应当遵守有关进出口商品检验的法律、行政法规" [.art30Para3ImportExportInspectionLaw]
@[norm_projection] def art30Para3Projection : LegalModel.EnumerationProjection art30Para3Model :=
  art30Para3Map.statement .duty "特种设备进出口检验机构"
    (decode := art30Para3Map.decodeExact
      "特种设备的进出口检验应当遵守有关进出口商品检验的法律、行政法规"
      "特种设备的进出口检验，应当遵守有关进出口商品检验的法律、行政法规")

@[legal_model] def art31ClauseModel : LegalModel (List ImportSaleClause) :=
  notice.reading.source.literalModel
    "进口特种设备须向进口地负责特种设备安全监督管理的部门履行提前告知义务。"
    "仅核对第 31 条全文。"
    [.art31AdvanceNotice]
@[legal_model] def art31ClauseMap : LegalModel.EnumerationMapping art31ClauseModel :=
  art31ClauseModel.mapSingleExplicit "进口特种设备，应当向进口地负责特种设备安全监督管理的部门履行提前告知义务" [.art31AdvanceNotice]
@[norm_projection] def art31ClauseProjection : LegalModel.EnumerationProjection art31ClauseModel :=
  art31ClauseMap.statement .duty "进口特种设备单位"
    (decode := art31ClauseMap.decodeExact
      "向进口地负责特种设备安全监督管理的部门履行提前告知义务"
      "进口特种设备，应当向进口地负责特种设备安全监督管理的部门履行提前告知义务")
    (proceduralTiming := some "提前")

@[legal_model] def art82Para1StemModel : LegalModel (List ImportSaleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_022", "2013-06-29"⟩ 82 "1"
    "违反本法规定，特种设备经营单位有下列行为之一的，责令停止经营，没收违法经营的特种设备，处三万元以上三十万元以下罚款；有违法所得的，没收违法所得：").literalModel
    "第 82 条第 1 款统领句规定特种设备经营单位违法经营的责令停止经营、没收与罚款。"
    "仅核对第 82 条第 1 款统领句。"
    [.art82Para1BusinessPenaltyStem]
@[legal_model] def art82Para1StemMap : LegalModel.EnumerationMapping art82Para1StemModel :=
  art82Para1StemModel.mapSingleExplicit
    "违反本法规定，特种设备经营单位有下列行为之一的，责令停止经营，没收违法经营的特种设备，处三万元以上三十万元以下罚款；有违法所得的，没收违法所得"
    [.art82Para1BusinessPenaltyStem]
@[norm_projection] def art82Para1StemProjection : LegalModel.EnumerationProjection art82Para1StemModel :=
  art82Para1StemMap.statement .penalty "特种设备经营单位"
    (decode := art82Para1StemMap.decodeExact
      "责令停止经营，没收违法经营的特种设备，处三万元以上三十万元以下罚款；有违法所得的，没收违法所得"
      "违反本法规定，特种设备经营单位有下列行为之一的，责令停止经营，没收违法经营的特种设备，处三万元以上三十万元以下罚款；有违法所得的，没收违法所得")
    (prerequisites := ["违反本法规定，有列举行为之一：销售、出租未取得许可生产，未经检验或者检验不合格的特种设备；销售、出租国家明令淘汰、已经报废的特种设备，或者未按照安全技术规范的要求进行维护保养的特种设备"])
    (quantityConstraint := some "三万元以上三十万元以下罚款")

@[legal_model] def art82Para1ItemsModel : LegalModel (List ImportSaleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_022", "2013-06-29"⟩ 82 "1"
    "违反本法规定，特种设备经营单位有下列行为之一的，责令停止经营，没收违法经营的特种设备，处三万元以上三十万元以下罚款；有违法所得的，没收违法所得：\n（一）销售、出租未取得许可生产，未经检验或者检验不合格的特种设备的；\n（二）销售、出租国家明令淘汰、已经报废的特种设备，或者未按照安全技术规范的要求进行维护保养的特种设备的。").literalModel
    "第 82 条第 1 款两项列明违法销售、出租特种设备的情形。"
    "核对第 82 条第 1 款两项违法行为全文。"
    [.art82Para1Item1UnlicensedOrUninspected, .art82Para1Item2ObsoleteScrappedOrUnmaintained]
@[legal_model] def art82Para1ItemsMap : LegalModel.EnumerationMapping art82Para1ItemsModel :=
  art82Para1ItemsModel.mapAtoms [
    ("（一）销售、出租未取得许可生产，未经检验或者检验不合格的特种设备的", .art82Para1Item1UnlicensedOrUninspected),
    ("（二）销售、出租国家明令淘汰、已经报废的特种设备，或者未按照安全技术规范的要求进行维护保养的特种设备的", .art82Para1Item2ObsoleteScrappedOrUnmaintained)
  ]

@[legal_model] def art82Para2Model : LegalModel (List ImportSaleClause) :=
  correction.reading.source.literalModel
    "未建立检查验收和销售记录制度或进口未履行提前告知义务的责令改正并处罚款。"
    "仅核对第 82 条第 2 款。"
    [.art82Para2RecordOrNoticePenalty]
@[legal_model] def art82Para2Map : LegalModel.EnumerationMapping art82Para2Model :=
  art82Para2Model.mapSingleExplicit
    "违反本法规定，特种设备销售单位未建立检查验收和销售记录制度，或者进口特种设备未履行提前告知义务的，责令改正，处一万元以上十万元以下罚款"
    [.art82Para2RecordOrNoticePenalty]
@[norm_projection] def art82Para2Projection : LegalModel.EnumerationProjection art82Para2Model :=
  art82Para2Map.statement .penalty "特种设备销售单位"
    (decode := art82Para2Map.decodeExact
      "责令改正，处一万元以上十万元以下罚款"
      "违反本法规定，特种设备销售单位未建立检查验收和销售记录制度，或者进口特种设备未履行提前告知义务的，责令改正，处一万元以上十万元以下罚款")
    (prerequisites := ["违反本法规定，未建立检查验收和销售记录制度，或者进口特种设备未履行提前告知义务"])
    (quantityConstraint := some "一万元以上十万元以下罚款")

@[legal_model] def art82Para3Model : LegalModel (List ImportSaleClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_022", "2013-06-29"⟩ 82 "3"
    "特种设备生产单位销售、交付未经检验或者检验不合格的特种设备的，依照本条第一款规定处罚；情节严重的，吊销生产许可证。").literalModel
    "生产单位销售、交付未经检验或检验不合格特种设备的依第 1 款处罚，情节严重吊销许可证。"
    "仅核对第 82 条第 3 款；“情节严重的”仅关乎吊销生产许可证，并非依第 1 款处罚的基础前提，亦非时间条件。"
    [.art82Para3ProducerPenalty]
@[legal_model] def art82Para3Map : LegalModel.EnumerationMapping art82Para3Model :=
  art82Para3Model.mapSingleExplicit
    "特种设备生产单位销售、交付未经检验或者检验不合格的特种设备的，依照本条第一款规定处罚；情节严重的，吊销生产许可证"
    [.art82Para3ProducerPenalty]
/-- 对齐上游全国抽取快照（`CnLawNational.N.Social.S022.i_129`）的 `when` 字段：
该记录将“情节严重的”记入 `when`，故投影在 `proceduralTiming` 槽位原样承接该字符串；
在法定语义上，“情节严重的”仅关乎分号后的吊销生产许可证，并非时间条件，亦非依第 1 款基础处罚的前提。 -/
@[norm_projection] def art82Para3Projection : LegalModel.EnumerationProjection art82Para3Model :=
  art82Para3Map.statement .penalty "特种设备生产单位"
    (decode := art82Para3Map.decodeExact
      "依照本条第一款规定处罚；情节严重的，吊销生产许可证"
      "特种设备生产单位销售、交付未经检验或者检验不合格的特种设备的，依照本条第一款规定处罚；情节严重的，吊销生产许可证")
    (prerequisites := ["销售、交付未经检验或者检验不合格的特种设备"])
    -- 仅对齐上游快照 i_129 的 when 字段；该严重性要件仅关乎吊销生产许可证，并非时间条件
    (proceduralTiming := some "情节严重的")

/-- 独立锚定第 82 条第 2、3 款两条投影的逐条解码结果，确保仅互换 `art82Para2RecordOrNoticePenalty`
与 `art82Para3ProducerPenalty` 时在映射与解码处均被拒绝。 -/
theorem art82_para2_para3_decode_pinned :
    art82Para2Projection.decode "责令改正，处一万元以上十万元以下罚款" =
      some [.art82Para2RecordOrNoticePenalty] ∧
    art82Para3Projection.decode "依照本条第一款规定处罚；情节严重的，吊销生产许可证" =
      some [.art82Para3ProducerPenalty] ∧
    art82Para2Projection.decode "依照本条第一款规定处罚；情节严重的，吊销生产许可证" = none ∧
    art82Para3Projection.decode "责令改正，处一万元以上十万元以下罚款" = none := by
  simp [art82Para2Projection, art82Para3Projection, art82Para2Map, art82Para3Map,
    LegalModel.EnumerationMapping.statement, LegalModel.EnumerationProjection.statement,
    LegalModel.EnumerationMapping.decodeExact, LegalModel.EnumerationMapping.decode,
    LegalModel.mapSingleExplicit, LegalModel.EnumerationMapping.singleExplicit, guard]

end CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale
