import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
# 《中华人民共和国政府采购法》（2014年8月31日修正）第一章至第二章 NormVerify 语义模型

本模块覆盖《中华人民共和国政府采购法》（`cn_05_032`，版别 `2014-08-31`）第一、二章共 20 个条文：
第 2、4、5、6、7、8、10、11、12、15、16、17、18、19、20、21、22、23、24、25 条。

所有类型均限定于政府采购法本法语境，逐款、逐项精确绑定官方成文原文与结构化规范对照投影。
-/

namespace CnLaw.Semantics.Economic.GovernmentProcurement.NormVerifyCh1To2

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-! ## 第一章 总则（第 2、4、5、6、7、8、10、11、12 条） -/

/-- 第一章总则规范条目类型（政府采购法 2014 版作用域）。 -/
@[legal_model, legal_non_action] inductive GeneralProvisionClause where
  | territorialApplication
  | governmentProcurementDef
  | catalogueThresholdAuthority
  | procurementDef
  | goodsDef
  | worksDef
  | servicesDef
  | worksBiddingLawLink
  | marketAccessProhibition
  | budgetExecutionDuty
  | centralizedDecentralizedCombine
  | centralizedScopeByCatalogue
  | centralizedCatalogueAuthority
  | catalogueMandatoryCentralized
  | thresholdStandardAuthority
  | domesticProcurementDuty
  | domesticExUnavailable
  | domesticExOverseasUse
  | domesticExOtherLaw
  | domesticDefinitionRule
  | publicDisclosureDuty
  | recusalDuty
  | recusalApplicationRight
  | relatedPersonnelDef
  deriving DecidableEq, Repr

/-! ### 第 2 条 -/

@[legal_model] def art2Para1 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 2) "1"
    "在中华人民共和国境内进行的政府采购适用本法。").literalModel
    "明确本法在中华人民共和国境内进行的政府采购中的空间适用范围。"
    "仅限定本法空间适用规则，不推定具体交易是否构成政府采购。"
    [.territorialApplication]

@[legal_model] def art2Para1Map : EnumerationMapping art2Para1 :=
  art2Para1.mapSingleExplicit "在中华人民共和国境内进行的政府采购适用本法" [.territorialApplication]

@[norm_projection] def art2Para1Proj : EnumerationProjection art2Para1 :=
  art2Para1Map.statement .purpose "本法"
    (prerequisites := ["在中华人民共和国境内进行政府采购"])
    (territorialScope := some "中华人民共和国境内")

@[legal_model] def art2Para2 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 2) "2"
    "本法所称政府采购，是指各级国家机关、事业单位和团体组织，使用财政性资金采购依法制定的集中采购目录以内的或者采购限额标准以上的货物、工程和服务的行为。").literalModel
    "界定本法所称政府采购的主体、资金来源、目录与限额标准以及采购对象。"
    "仅限政府采购法第二条第二款法定定义，不涵盖法定范围外采购行为。"
    [.governmentProcurementDef]

@[legal_model] def art2Para2Map : EnumerationMapping art2Para2 :=
  art2Para2.mapSingleExplicit "本法所称政府采购，是指各级国家机关、事业单位和团体组织，使用财政性资金采购依法制定的集中采购目录以内的或者采购限额标准以上的货物、工程和服务的行为"
  [.governmentProcurementDef]

@[norm_projection] def art2Para2Proj : EnumerationProjection art2Para2 :=
  art2Para2Map.statement .composition "各级国家机关、事业单位和团体组织"
    (decode := art2Para2Map.decodeExact
      "政府采购是指使用财政性资金采购依法制定的集中采购目录以内的或者采购限额标准以上的货物、工程和服务的行为"
      "本法所称政府采购，是指各级国家机关、事业单位和团体组织，使用财政性资金采购依法制定的集中采购目录以内的或者采购限额标准以上的货物、工程和服务的行为")

@[legal_model] def art2Para3 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 2) "3"
    "政府集中采购目录和采购限额标准依照本法规定的权限制定。").literalModel
    "规定政府集中采购目录和采购限额标准须依照本法规定的权限制定。"
    "具体权限分配依本法第七条、第八条另行确定。"
    [.catalogueThresholdAuthority]

@[legal_model] def art2Para3Map : EnumerationMapping art2Para3 :=
  art2Para3.mapSingleExplicit "政府集中采购目录和采购限额标准依照本法规定的权限制定" [.catalogueThresholdAuthority]

@[norm_projection] def art2Para3Proj : EnumerationProjection art2Para3 :=
  art2Para3Map.statement .procedure "有关部门"
    (decode := art2Para3Map.decodeExact
      "依照本法规定的权限制定政府集中采购目录和采购限额标准"
      "政府集中采购目录和采购限额标准依照本法规定的权限制定")

@[legal_model] def art2Para4 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 2) "4"
    "本法所称采购，是指以合同方式有偿取得货物、工程和服务的行为，包括购买、租赁、委托、雇用等。").literalModel
    "界定本法所称采购为以合同方式有偿取得货物、工程和服务的行为及其列举形态。"
    "仅限本法语境下的采购定义，不包含无偿取得行为。"
    [.procurementDef]

@[legal_model] def art2Para4Map : EnumerationMapping art2Para4 :=
  art2Para4.mapSingleExplicit "本法所称采购，是指以合同方式有偿取得货物、工程和服务的行为，包括购买、租赁、委托、雇用等" [.procurementDef]

@[norm_projection] def art2Para4Proj : EnumerationProjection art2Para4 :=
  art2Para4Map.statement .composition "本法"
    (decode := art2Para4Map.decodeExact
      "采购是指以合同方式有偿取得货物、工程和服务的行为，包括购买、租赁、委托、雇用等"
      "本法所称采购，是指以合同方式有偿取得货物、工程和服务的行为，包括购买、租赁、委托、雇用等")

@[legal_model] def art2Para5 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 2) "5"
    "本法所称货物，是指各种形态和种类的物品，包括原材料、燃料、设备、产品等。").literalModel
    "界定本法所称货物为各种形态和种类的物品并作开放列举。"
    "仅限本法语境下的货物概念。"
    [.goodsDef]

@[legal_model] def art2Para5Map : EnumerationMapping art2Para5 :=
  art2Para5.mapSingleExplicit "本法所称货物，是指各种形态和种类的物品，包括原材料、燃料、设备、产品等" [.goodsDef]

@[norm_projection] def art2Para5Proj : EnumerationProjection art2Para5 :=
  art2Para5Map.statement .composition "本法"
    (decode := art2Para5Map.decodeExact
      "货物是指各种形态和种类的物品，包括原材料、燃料、设备、产品等"
      "本法所称货物，是指各种形态和种类的物品，包括原材料、燃料、设备、产品等")

@[legal_model] def art2Para6 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 2) "6"
    "本法所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建、装修、拆除、修缮等。").literalModel
    "界定本法所称工程为建设工程并列举常见作业形态。"
    "仅限本法语境下的工程概念。"
    [.worksDef]

@[legal_model] def art2Para6Map : EnumerationMapping art2Para6 :=
  art2Para6.mapSingleExplicit "本法所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建、装修、拆除、修缮等" [.worksDef]

@[norm_projection] def art2Para6Proj : EnumerationProjection art2Para6 :=
  art2Para6Map.statement .composition "本法"
    (decode := art2Para6Map.decodeExact
      "工程是指建设工程，包括建筑物和构筑物的新建、改建、扩建、装修、拆除、修缮等"
      "本法所称工程，是指建设工程，包括建筑物和构筑物的新建、改建、扩建、装修、拆除、修缮等")

@[legal_model] def art2Para7 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 2) "7"
    "本法所称服务，是指除货物和工程以外的其他政府采购对象。").literalModel
    "以排除方式界定本法所称服务为除货物和工程以外的其他政府采购对象。"
    "仅限本法语境下的服务兜底定义。"
    [.servicesDef]

@[legal_model] def art2Para7Map : EnumerationMapping art2Para7 :=
  art2Para7.mapSingleExplicit "本法所称服务，是指除货物和工程以外的其他政府采购对象" [.servicesDef]

@[norm_projection] def art2Para7Proj : EnumerationProjection art2Para7 :=
  art2Para7Map.statement .composition "本法"
    (decode := art2Para7Map.decodeExact
      "服务是指除货物和工程以外的其他政府采购对象"
      "本法所称服务，是指除货物和工程以外的其他政府采购对象")
    (exceptions := ["货物和工程"])

/-! ### 第 4 条 -/

@[legal_model] def art4Para1 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 4) "1"
    "政府采购工程进行招标投标的，适用招标投标法。").literalModel
    "规定政府采购工程进行招标投标时转致适用招标投标法。"
    "仅适用于进行招标投标的政府采购工程，不涵摄非招标采购方式。"
    [.worksBiddingLawLink]

@[legal_model] def art4Para1Map : EnumerationMapping art4Para1 :=
  art4Para1.mapSingleExplicit "政府采购工程进行招标投标的，适用招标投标法" [.worksBiddingLawLink]

@[norm_projection] def art4Para1Proj : EnumerationProjection art4Para1 :=
  art4Para1Map.statement .other "政府采购工程"
    (decode := art4Para1Map.decodeWrapped "政府采购工程" "")
    (prerequisites := ["政府采购工程进行招标投标"])
    (territorialScope := some "招标投标法")

/-! ### 第 5 条 -/

@[legal_model] def art5Para1 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 5) "1"
    "任何单位和个人不得采用任何方式，阻挠和限制供应商自由进入本地区和本行业的政府采购市场。").literalModel
    "禁止任何单位和个人以任何方式阻挠和限制供应商自由进入本地区和本行业政府采购市场。"
    "确立政府采购市场自由准入的普遍禁止义务。"
    [.marketAccessProhibition]

@[legal_model] def art5Para1Map : EnumerationMapping art5Para1 :=
  art5Para1.mapSingleExplicit "任何单位和个人不得采用任何方式，阻挠和限制供应商自由进入本地区和本行业的政府采购市场" [.marketAccessProhibition]

@[norm_projection] def art5Para1Proj : EnumerationProjection art5Para1 :=
  art5Para1Map.statement .prohibition "任何单位和个人"
    (decode := art5Para1Map.decodeExact
      "不得采用任何方式阻挠和限制供应商自由进入本地区和本行业的政府采购市场"
      "任何单位和个人不得采用任何方式，阻挠和限制供应商自由进入本地区和本行业的政府采购市场")

/-! ### 第 6 条 -/

@[legal_model] def art6Para1 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 6) "1"
    "政府采购应当严格按照批准的预算执行。").literalModel
    "确立政府采购严格按照批准的预算执行的强制性义务。"
    "不预先推定具体项目的预算审批事实。"
    [.budgetExecutionDuty]

@[legal_model] def art6Para1Map : EnumerationMapping art6Para1 :=
  art6Para1.mapSingleExplicit "政府采购应当严格按照批准的预算执行" [.budgetExecutionDuty]

@[norm_projection] def art6Para1Proj : EnumerationProjection art6Para1 :=
  art6Para1Map.statement .duty "政府采购"
    (decode := art6Para1Map.decodeWrapped "政府采购应当" "")

/-! ### 第 7 条 -/

@[legal_model] def art7Para1Combine : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 7) "1"
    "政府采购实行集中采购和分散采购相结合。").literalModel
    "规定政府采购实行集中采购和分散采购相结合的基本模式。"
    "仅对应第七条第一款前句。"
    [.centralizedDecentralizedCombine]

@[legal_model] def art7Para1CombineMap : EnumerationMapping art7Para1Combine :=
  art7Para1Combine.mapSingleExplicit "政府采购实行集中采购和分散采购相结合" [.centralizedDecentralizedCombine]

@[norm_projection] def art7Para1CombineProj : EnumerationProjection art7Para1Combine :=
  art7Para1CombineMap.statement .other "政府采购"
    (decode := art7Para1CombineMap.decodeWrapped "政府采购" "")

@[legal_model] def art7Para1Scope : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 7) "1"
    "集中采购的范围由省级以上人民政府公布的集中采购目录确定。").literalModel
    "规定集中采购的范围由省级以上人民政府公布的集中采购目录确定。"
    "仅对应第七条第一款后句。"
    [.centralizedScopeByCatalogue]

@[legal_model] def art7Para1ScopeMap : EnumerationMapping art7Para1Scope :=
  art7Para1Scope.mapSingleExplicit "集中采购的范围由省级以上人民政府公布的集中采购目录确定" [.centralizedScopeByCatalogue]

@[norm_projection] def art7Para1ScopeProj : EnumerationProjection art7Para1Scope :=
  art7Para1ScopeMap.statement .authority "省级以上人民政府"
    (decode := art7Para1ScopeMap.decodeExact
      "公布集中采购目录以确定集中采购范围"
      "集中采购的范围由省级以上人民政府公布的集中采购目录确定")

@[legal_model] def art7Para2 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 7) "2"
    "属于中央预算的政府采购项目，其集中采购目录由国务院确定并公布；属于地方预算的政府采购项目，其集中采购目录由省、自治区、直辖市人民政府或者其授权的机构确定并公布。").literalModel
    "按中央预算与地方预算划分集中采购目录的确定和公布主体权限。"
    "具体授权机构身份须依省级人民政府授权文件另行核实。"
    [.centralizedCatalogueAuthority]

@[legal_model] def art7Para2Map : EnumerationMapping art7Para2 :=
  art7Para2.mapSingleExplicit "属于中央预算的政府采购项目，其集中采购目录由国务院确定并公布；属于地方预算的政府采购项目，其集中采购目录由省、自治区、直辖市人民政府或者其授权的机构确定并公布"
  [.centralizedCatalogueAuthority]

@[norm_projection] def art7Para2Proj : EnumerationProjection art7Para2 :=
  art7Para2Map.statement .authority "国务院；省、自治区、直辖市人民政府或者其授权的机构"
    (decode := art7Para2Map.decodeExact
      "确定并公布集中采购目录"
      "属于中央预算的政府采购项目，其集中采购目录由国务院确定并公布；属于地方预算的政府采购项目，其集中采购目录由省、自治区、直辖市人民政府或者其授权的机构确定并公布")
    (prerequisites := ["属于中央预算的政府采购项目由国务院确定并公布；属于地方预算的政府采购项目由省、自治区、直辖市人民政府或者其授权的机构确定并公布"])

@[legal_model] def art7Para3 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 7) "3"
    "纳入集中采购目录的政府采购项目，应当实行集中采购。").literalModel
    "规定纳入集中采购目录的政府采购项目应当实行集中采购。"
    "具体委托与部门集中、单位自采分流规则见本法第十八条。"
    [.catalogueMandatoryCentralized]

@[legal_model] def art7Para3Map : EnumerationMapping art7Para3 :=
  art7Para3.mapSingleExplicit "纳入集中采购目录的政府采购项目，应当实行集中采购" [.catalogueMandatoryCentralized]

@[norm_projection] def art7Para3Proj : EnumerationProjection art7Para3 :=
  art7Para3Map.statement .duty "纳入集中采购目录的政府采购项目"
    (decode := art7Para3Map.decodeWrapped "纳入集中采购目录的政府采购项目，" "")

/-! ### 第 8 条 -/

@[legal_model] def art8Para1 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 8) "1"
    "政府采购限额标准，属于中央预算的政府采购项目，由国务院确定并公布；属于地方预算的政府采购项目，由省、自治区、直辖市人民政府或者其授权的机构确定并公布。").literalModel
    "按中央预算与地方预算划分政府采购限额标准的确定和公布主体权限。"
    "具体限额数额须查对对应层级现行公布文件。"
    [.thresholdStandardAuthority]

@[legal_model] def art8Para1Map : EnumerationMapping art8Para1 :=
  art8Para1.mapSingleExplicit "政府采购限额标准，属于中央预算的政府采购项目，由国务院确定并公布；属于地方预算的政府采购项目，由省、自治区、直辖市人民政府或者其授权的机构确定并公布"
  [.thresholdStandardAuthority]

@[norm_projection] def art8Para1Proj : EnumerationProjection art8Para1 :=
  art8Para1Map.statement .authority "国务院；省、自治区、直辖市人民政府或者其授权的机构"
    (decode := art8Para1Map.decodeExact
      "确定并公布政府采购限额标准"
      "政府采购限额标准，属于中央预算的政府采购项目，由国务院确定并公布；属于地方预算的政府采购项目，由省、自治区、直辖市人民政府或者其授权的机构确定并公布")
    (prerequisites := ["属于中央预算的政府采购项目由国务院确定并公布；属于地方预算的政府采购项目由省、自治区、直辖市人民政府或者其授权的机构确定并公布"])

/-! ### 第 10 条 -/

@[legal_model] def art10Para1 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 10) "1"
    "政府采购应当采购本国货物、工程和服务。但有下列情形之一的除外：").literalModel
    "规定政府采购原则上应当采购本国货物、工程和服务并引出三项法定例外。"
    "上游抽取快照将三项例外收入 `exc` 字段且未单列各项引句，三项例外文本在本模块分项独立建模。"
    [.domesticProcurementDuty]

@[legal_model] def art10Para1Map : EnumerationMapping art10Para1 :=
  art10Para1.mapSingleExplicit "政府采购应当采购本国货物、工程和服务。但有下列情形之一的除外：" [.domesticProcurementDuty]

@[norm_projection] def art10Para1Proj : EnumerationProjection art10Para1 :=
  art10Para1Map.statement .duty "政府采购"
    (decode := art10Para1Map.decodeWrapped "政府采购" "。但有下列情形之一的除外：")
    (exceptions := [
      "需要采购的货物、工程或者服务在中国境内无法获取或者无法以合理的商业条件获取的",
      "为在中国境外使用而进行采购的",
      "其他法律、行政法规另有规定的"])

@[legal_model] def art10Para1Item1 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 10) "1.1"
    "（一）需要采购的货物、工程或者服务在中国境内无法获取或者无法以合理的商业条件获取的；").literalModel
    "列明境内无法获取或无法以合理商业条件获取作为采购本国货物、工程和服务的例外情形之一。"
    "属于第十条第一款第一项，上游抽取仅记录于母款 `exc` 列表。"
    [.domesticExUnavailable]

@[legal_model] def art10Para1Item1Map : EnumerationMapping art10Para1Item1 :=
  art10Para1Item1.mapSingleExplicit "需要采购的货物、工程或者服务在中国境内无法获取或者无法以合理的商业条件获取的" [.domesticExUnavailable]

@[legal_model] def art10Para1Item2 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 10) "1.2"
    "（二）为在中国境外使用而进行采购的；").literalModel
    "列明为在中国境外使用而进行采购作为采购本国货物、工程和服务的例外情形之二。"
    "属于第十条第一款第二项，上游抽取仅记录于母款 `exc` 列表。"
    [.domesticExOverseasUse]

@[legal_model] def art10Para1Item2Map : EnumerationMapping art10Para1Item2 :=
  art10Para1Item2.mapSingleExplicit "为在中国境外使用而进行采购的" [.domesticExOverseasUse]

@[legal_model] def art10Para1Item3 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 10) "1.3"
    "（三）其他法律、行政法规另有规定的。").literalModel
    "列明其他法律、行政法规另有规定作为采购本国货物、工程和服务的例外情形之三。"
    "属于第十条第一款第三项，上游抽取仅记录于母款 `exc` 列表。"
    [.domesticExOtherLaw]

@[legal_model] def art10Para1Item3Map : EnumerationMapping art10Para1Item3 :=
  art10Para1Item3.mapSingleExplicit "其他法律、行政法规另有规定的" [.domesticExOtherLaw]

@[legal_model] def art10Para2 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 10) "2"
    "前款所称本国货物、工程和服务的界定，依照国务院有关规定执行。").literalModel
    "规定本国货物、工程和服务的界定标准依照国务院有关规定执行。"
    "具体判定标准依国务院配套规定另核。"
    [.domesticDefinitionRule]

@[legal_model] def art10Para2Map : EnumerationMapping art10Para2 :=
  art10Para2.mapSingleExplicit "前款所称本国货物、工程和服务的界定，依照国务院有关规定执行" [.domesticDefinitionRule]

@[norm_projection] def art10Para2Proj : EnumerationProjection art10Para2 :=
  art10Para2Map.statement .composition "本国货物、工程和服务"
    (decode := art10Para2Map.decodeExact
      "界定依照国务院有关规定执行"
      "前款所称本国货物、工程和服务的界定，依照国务院有关规定执行")

/-! ### 第 11 条 -/

@[legal_model] def art11Para1 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 11) "1"
    "政府采购的信息应当在政府采购监督管理部门指定的媒体上及时向社会公开发布，但涉及商业秘密的除外。").literalModel
    "规定政府采购信息在指定媒体及时公开的义务及涉及商业秘密的除外情形。"
    "是否构成商业秘密须依相关法律与个案事实认定。"
    [.publicDisclosureDuty]

@[legal_model] def art11Para1Map : EnumerationMapping art11Para1 :=
  art11Para1.mapSingleExplicit "政府采购的信息应当在政府采购监督管理部门指定的媒体上及时向社会公开发布，但涉及商业秘密的除外" [.publicDisclosureDuty]

@[norm_projection] def art11Para1Proj : EnumerationProjection art11Para1 :=
  art11Para1Map.statement .duty "政府采购的信息"
    (decode := art11Para1Map.decodeWrapped "政府采购的信息" "，但涉及商业秘密的除外")
    (exceptions := ["涉及商业秘密的"])

/-! ### 第 12 条 -/

@[legal_model] def art12Para1Duty : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 12) "1"
    "在政府采购活动中，采购人员及相关人员与供应商有利害关系的，必须回避。").literalModel
    "规定政府采购活动中采购人员及相关人员与供应商有利害关系时必须回避。"
    "仅对应第十二条第一款前句。"
    [.recusalDuty]

@[legal_model] def art12Para1DutyMap : EnumerationMapping art12Para1Duty :=
  art12Para1Duty.mapSingleExplicit "在政府采购活动中，采购人员及相关人员与供应商有利害关系的，必须回避" [.recusalDuty]

@[norm_projection] def art12Para1DutyProj : EnumerationProjection art12Para1Duty :=
  art12Para1DutyMap.statement .duty "采购人员及相关人员"
    (decode := art12Para1DutyMap.decodeExact
      "与供应商有利害关系的必须回避"
      "在政府采购活动中，采购人员及相关人员与供应商有利害关系的，必须回避")
    (prerequisites := ["在政府采购活动中", "与供应商有利害关系"])

@[legal_model] def art12Para1Right : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 12) "1"
    "供应商认为采购人员及相关人员与其他供应商有利害关系的，可以申请其回避。").literalModel
    "赋予供应商认为采购人员及相关人员与其他供应商有利害关系时申请回避的权利。"
    "仅对应第十二条第一款后句。"
    [.recusalApplicationRight]

@[legal_model] def art12Para1RightMap : EnumerationMapping art12Para1Right :=
  art12Para1Right.mapSingleExplicit "供应商认为采购人员及相关人员与其他供应商有利害关系的，可以申请其回避" [.recusalApplicationRight]

@[norm_projection] def art12Para1RightProj : EnumerationProjection art12Para1Right :=
  art12Para1RightMap.statement .right "供应商"
    (decode := art12Para1RightMap.decodeWrapped "供应商" "")
    (prerequisites := ["供应商认为采购人员及相关人员与其他供应商有利害关系"])

@[legal_model] def art12Para2 : LegalModel (List GeneralProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 12) "2"
    "前款所称相关人员，包括招标采购中评标委员会的组成人员，竞争性谈判采购中谈判小组的组成人员，询价采购中询价小组的组成人员等。").literalModel
    "以开放列举方式界定回避条款所称相关人员的范围。"
    "仅限第十二条第二款语境下的相关人员界定。"
    [.relatedPersonnelDef]

@[legal_model] def art12Para2Map : EnumerationMapping art12Para2 :=
  art12Para2.mapSingleExplicit "前款所称相关人员，包括招标采购中评标委员会的组成人员，竞争性谈判采购中谈判小组的组成人员，询价采购中询价小组的组成人员等" [.relatedPersonnelDef]

@[norm_projection] def art12Para2Proj : EnumerationProjection art12Para2 :=
  art12Para2Map.statement .composition "相关人员"
    (decode := art12Para2Map.decodeWrapped "前款所称相关人员，" "")

/-! ## 第二章 政府采购当事人（第 15、16、17、18、19、20、21、22、23、24、25 条） -/

/-- 第二章政府采购当事人规范条目类型（政府采购法 2014 版作用域）。 -/
@[legal_model, legal_non_action] inductive PartyProvisionClause where
  | purchaserDef
  | centralizedAgencyStatusAndSetup
  | centralizedAgencyNatureAndMandate
  | centralizedAgencyPerformanceDuty
  | catalogueMustDelegateCentralized
  | nonCatalogueSelfOrDelegate
  | generalCatalogueDelegateDuty
  | departmentSpecialCentralizedDuty
  | unitSpecialSelfProcurementPerm
  | externalAgencyDelegationPerm
  | freeChoiceOfAgencyRight
  | noDesignatedAgencyProhibition
  | agencyAgreementDuty
  | supplierDef
  | supplierQualificationIntro
  | supplierQualCivilLiability
  | supplierQualCreditAndAccounting
  | supplierQualEquipmentAndTech
  | supplierQualTaxAndSocialSecurity
  | supplierQualNoMajorViolationThreeYears
  | supplierQualOtherStatutory
  | specialConditionsPerm
  | noDiscriminatoryConditionsProhibition
  | qualificationReviewPerm
  | consortiumFormationPerm
  | consortiumQualAndAgreementDuty
  | consortiumContractJointLiabilityDuty
  | partyCollusionProhibition
  | partyExcludeCompetitionProhibition
  | supplierBriberyProhibition
  | agencyBriberyProhibition
  deriving DecidableEq, Repr

/-! ### 第 15 条 -/

@[legal_model] def art15Para1 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 15) "1"
    "采购人是指依法进行政府采购的国家机关、事业单位、团体组织。").literalModel
    "界定本法所称采购人为依法进行政府采购的国家机关、事业单位、团体组织。"
    "仅限政府采购法第十五条法定主体范围。"
    [.purchaserDef]

@[legal_model] def art15Para1Map : EnumerationMapping art15Para1 :=
  art15Para1.mapSingleExplicit "采购人是指依法进行政府采购的国家机关、事业单位、团体组织" [.purchaserDef]

@[norm_projection] def art15Para1Proj : EnumerationProjection art15Para1 :=
  art15Para1Map.statement .composition "采购人"
    (decode := art15Para1Map.decodeWrapped "采购人是" "")

/-! ### 第 16 条 -/

@[legal_model] def art16Para1 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 16) "1"
    "集中采购机构为采购代理机构。设区的市、自治州以上人民政府根据本级政府采购项目组织集中采购的需要设立集中采购机构。").literalModel
    "规定集中采购机构的采购代理机构定位以及设区的市、自治州以上人民政府的设立权限。"
    "具体设立须结合本级政府采购项目组织集中采购的需要另核。"
    [.centralizedAgencyStatusAndSetup]

@[legal_model] def art16Para1Map : EnumerationMapping art16Para1 :=
  art16Para1.mapSingleExplicit "集中采购机构为采购代理机构。设区的市、自治州以上人民政府根据本级政府采购项目组织集中采购的需要设立集中采购机构"
  [.centralizedAgencyStatusAndSetup]

@[norm_projection] def art16Para1Proj : EnumerationProjection art16Para1 :=
  art16Para1Map.statement .composition "集中采购机构"
    (decode := art16Para1Map.decodeExact
      "为采购代理机构；设区的市、自治州以上人民政府根据本级政府采购项目组织集中采购的需要设立集中采购机构"
      "集中采购机构为采购代理机构。设区的市、自治州以上人民政府根据本级政府采购项目组织集中采购的需要设立集中采购机构")

@[legal_model] def art16Para2 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 16) "2"
    "集中采购机构是非营利事业法人，根据采购人的委托办理采购事宜。").literalModel
    "界定集中采购机构的非营利事业法人属性及其受采购人委托办理采购事宜的职责来源。"
    "仅限第十六条第二款法定属性与委托基础。"
    [.centralizedAgencyNatureAndMandate]

@[legal_model] def art16Para2Map : EnumerationMapping art16Para2 :=
  art16Para2.mapSingleExplicit "集中采购机构是非营利事业法人，根据采购人的委托办理采购事宜" [.centralizedAgencyNatureAndMandate]

@[norm_projection] def art16Para2Proj : EnumerationProjection art16Para2 :=
  art16Para2Map.statement .composition "集中采购机构"
    (decode := art16Para2Map.decodeWrapped "集中采购机构" "")

/-! ### 第 17 条 -/

@[legal_model] def art17Para1 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 17) "1"
    "集中采购机构进行政府采购活动，应当符合采购价格低于市场平均价格、采购效率更高、采购质量优良和服务良好的要求。").literalModel
    "规定集中采购机构进行政府采购活动在价格、效率、质量与服务四方面的法定绩效要求。"
    "具体衡量指标与考核事实须结合个案另核。"
    [.centralizedAgencyPerformanceDuty]

@[legal_model] def art17Para1Map : EnumerationMapping art17Para1 :=
  art17Para1.mapSingleExplicit "集中采购机构进行政府采购活动，应当符合采购价格低于市场平均价格、采购效率更高、采购质量优良和服务良好的要求"
  [.centralizedAgencyPerformanceDuty]

@[norm_projection] def art17Para1Proj : EnumerationProjection art17Para1 :=
  art17Para1Map.statement .duty "集中采购机构"
    (decode := art17Para1Map.decodeExact
      "进行政府采购活动应当符合采购价格低于市场平均价格、采购效率更高、采购质量优良和服务良好的要求"
      "集中采购机构进行政府采购活动，应当符合采购价格低于市场平均价格、采购效率更高、采购质量优良和服务良好的要求")

/-! ### 第 18 条 -/

@[legal_model] def art18Para1Mandatory : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 18) "1"
    "采购人采购纳入集中采购目录的政府采购项目，必须委托集中采购机构代理采购；").literalModel
    "规定采购人采购纳入集中采购目录的项目必须委托集中采购机构代理采购。"
    "仅对应第十八条第一款前分句，特殊要求项目见第二款。"
    [.catalogueMustDelegateCentralized]

@[legal_model] def art18Para1MandatoryMap : EnumerationMapping art18Para1Mandatory :=
  art18Para1Mandatory.mapSingleExplicit "采购人采购纳入集中采购目录的政府采购项目，必须委托集中采购机构代理采购" [.catalogueMustDelegateCentralized]

@[norm_projection] def art18Para1MandatoryProj : EnumerationProjection art18Para1Mandatory :=
  art18Para1MandatoryMap.statement .duty "采购人"
    (decode := art18Para1MandatoryMap.decodeWrapped "采购人" "")
    (prerequisites := ["采购项目纳入集中采购目录"])

@[legal_model] def art18Para1Optional : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 18) "1"
    "采购未纳入集中采购目录的政府采购项目，可以自行采购，也可以委托集中采购机构在委托的范围内代理采购。").literalModel
    "允许采购人对未纳入集中采购目录的项目自行采购或委托集中采购机构在委托范围内代理采购。"
    "仅对应第十八条第一款后分句。"
    [.nonCatalogueSelfOrDelegate]

@[legal_model] def art18Para1OptionalMap : EnumerationMapping art18Para1Optional :=
  art18Para1Optional.mapSingleExplicit "采购未纳入集中采购目录的政府采购项目，可以自行采购，也可以委托集中采购机构在委托的范围内代理采购"
  [.nonCatalogueSelfOrDelegate]

@[norm_projection] def art18Para1OptionalProj : EnumerationProjection art18Para1Optional :=
  art18Para1OptionalMap.statement .permission "采购人"
    (prerequisites := ["采购项目未纳入集中采购目录"])

@[legal_model] def art18Para2General : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 18) "2"
    "纳入集中采购目录属于通用的政府采购项目的，应当委托集中采购机构代理采购；").literalModel
    "规定纳入集中采购目录的通用政府采购项目应当委托集中采购机构代理采购。"
    "仅对应第十八条第二款第一分句。"
    [.generalCatalogueDelegateDuty]

@[legal_model] def art18Para2GeneralMap : EnumerationMapping art18Para2General :=
  art18Para2General.mapSingleExplicit "纳入集中采购目录属于通用的政府采购项目的，应当委托集中采购机构代理采购" [.generalCatalogueDelegateDuty]

@[norm_projection] def art18Para2GeneralProj : EnumerationProjection art18Para2General :=
  art18Para2GeneralMap.statement .duty "采购人"
    (prerequisites := ["项目纳入集中采购目录且属于通用政府采购项目"])

@[legal_model] def art18Para2Department : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 18) "2"
    "属于本部门、本系统有特殊要求的项目，应当实行部门集中采购；").literalModel
    "规定属于本部门、本系统有特殊要求的集中采购目录项目应当实行部门集中采购。"
    "仅对应第十八条第二款第二分句。"
    [.departmentSpecialCentralizedDuty]

@[legal_model] def art18Para2DepartmentMap : EnumerationMapping art18Para2Department :=
  art18Para2Department.mapSingleExplicit "属于本部门、本系统有特殊要求的项目，应当实行部门集中采购" [.departmentSpecialCentralizedDuty]

@[norm_projection] def art18Para2DepartmentProj : EnumerationProjection art18Para2Department :=
  art18Para2DepartmentMap.statement .duty "采购人"
    (prerequisites := ["项目属于本部门、本系统有特殊要求"])

@[legal_model] def art18Para2Unit : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 18) "2"
    "属于本单位有特殊要求的项目，经省级以上人民政府批准，可以自行采购。").literalModel
    "规定属于本单位有特殊要求的集中采购目录项目经省级以上人民政府批准后可以自行采购。"
    "仅对应第十八条第二款第三分句，批准事实须另核。"
    [.unitSpecialSelfProcurementPerm]

@[legal_model] def art18Para2UnitMap : EnumerationMapping art18Para2Unit :=
  art18Para2Unit.mapSingleExplicit "属于本单位有特殊要求的项目，经省级以上人民政府批准，可以自行采购" [.unitSpecialSelfProcurementPerm]

@[norm_projection] def art18Para2UnitProj : EnumerationProjection art18Para2Unit :=
  art18Para2UnitMap.statement .permission "采购人"
    (prerequisites := ["项目属于本单位有特殊要求", "经省级以上人民政府批准"])

/-! ### 第 19 条 -/

@[legal_model] def art19Para1 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 19) "1"
    "采购人可以委托集中采购机构以外的采购代理机构，在委托的范围内办理政府采购事宜。").literalModel
    "允许采购人委托集中采购机构以外的采购代理机构在委托范围内办理政府采购事宜。"
    "仅限第十九条第一款委托许可，不免除第十八条强制集中采购义务。"
    [.externalAgencyDelegationPerm]

@[legal_model] def art19Para1Map : EnumerationMapping art19Para1 :=
  art19Para1.mapSingleExplicit "采购人可以委托集中采购机构以外的采购代理机构，在委托的范围内办理政府采购事宜" [.externalAgencyDelegationPerm]

@[norm_projection] def art19Para1Proj : EnumerationProjection art19Para1 :=
  art19Para1Map.statement .permission "采购人"
    (decode := art19Para1Map.decodeWrapped "采购人" "")

@[legal_model] def art19Para2Right : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 19) "2"
    "采购人有权自行选择采购代理机构，").literalModel
    "确立采购人自行选择采购代理机构的法定权利。"
    "仅对应第十九条第二款前分句。"
    [.freeChoiceOfAgencyRight]

@[legal_model] def art19Para2RightMap : EnumerationMapping art19Para2Right :=
  art19Para2Right.mapSingleExplicit "采购人有权自行选择采购代理机构" [.freeChoiceOfAgencyRight]

@[norm_projection] def art19Para2RightProj : EnumerationProjection art19Para2Right :=
  art19Para2RightMap.statement .right "采购人"
    (decode := art19Para2RightMap.decodeWrapped "采购人" "")

@[legal_model] def art19Para2Prohibition : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 19) "2"
    "任何单位和个人不得以任何方式为采购人指定采购代理机构。").literalModel
    "禁止任何单位和个人以任何方式为采购人指定采购代理机构。"
    "仅对应第十九条第二款后分句。"
    [.noDesignatedAgencyProhibition]

@[legal_model] def art19Para2ProhibitionMap : EnumerationMapping art19Para2Prohibition :=
  art19Para2Prohibition.mapSingleExplicit "任何单位和个人不得以任何方式为采购人指定采购代理机构" [.noDesignatedAgencyProhibition]

@[norm_projection] def art19Para2ProhibitionProj : EnumerationProjection art19Para2Prohibition :=
  art19Para2ProhibitionMap.statement .prohibition "任何单位和个人"
    (decode := art19Para2ProhibitionMap.decodeWrapped "任何单位和个人" "")

/-! ### 第 20 条 -/

@[legal_model] def art20Para1 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 20) "1"
    "采购人依法委托采购代理机构办理采购事宜的，应当由采购人与采购代理机构签订委托代理协议，依法确定委托代理的事项，约定双方的权利义务。").literalModel
    "规定采购人依法委托采购代理机构时应当签订委托代理协议并明确代理事项和权利义务。"
    "具体协议内容与效力须结合合同文本另核。"
    [.agencyAgreementDuty]

@[legal_model] def art20Para1Map : EnumerationMapping art20Para1 :=
  art20Para1.mapSingleExplicit "采购人依法委托采购代理机构办理采购事宜的，应当由采购人与采购代理机构签订委托代理协议，依法确定委托代理的事项，约定双方的权利义务"
  [.agencyAgreementDuty]

@[norm_projection] def art20Para1Proj : EnumerationProjection art20Para1 :=
  art20Para1Map.statement .duty "采购人"
    (decode := art20Para1Map.decodeWrapped "采购人" "")
    (prerequisites := ["采购人依法委托采购代理机构办理采购事宜"])

/-! ### 第 21 条 -/

@[legal_model] def art21Para1 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 21) "1"
    "供应商是指向采购人提供货物、工程或者服务的法人、其他组织或者自然人。").literalModel
    "界定本法所称供应商为向采购人提供货物、工程或者服务的法人、其他组织或者自然人。"
    "仅限政府采购法第二十一条法定供应商定义。"
    [.supplierDef]

@[legal_model] def art21Para1Map : EnumerationMapping art21Para1 :=
  art21Para1.mapSingleExplicit "供应商是指向采购人提供货物、工程或者服务的法人、其他组织或者自然人" [.supplierDef]

@[norm_projection] def art21Para1Proj : EnumerationProjection art21Para1 :=
  art21Para1Map.statement .composition "供应商"
    (decode := art21Para1Map.decodeWrapped "供应商是" "")

/-! ### 第 22 条 -/

@[legal_model] def art22Para1 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 22) "1"
    "供应商参加政府采购活动应当具备下列条件：").literalModel
    "规定供应商参加政府采购活动应当具备六项法定基本条件。"
    "上游抽取快照将六项条件合写于 `what` 字段且未在 `quote` 覆盖各分项，六项条件原文在本模块分项独立建模。"
    [.supplierQualificationIntro]

@[legal_model] def art22Para1Map : EnumerationMapping art22Para1 :=
  art22Para1.mapSingleExplicit "供应商参加政府采购活动应当具备下列条件：" [.supplierQualificationIntro]

@[norm_projection] def art22Para1Proj : EnumerationProjection art22Para1 :=
  art22Para1Map.statement .duty "供应商"
    (decode := art22Para1Map.decodeExact
      "参加政府采购活动应当具备下列条件：（一）具有独立承担民事责任的能力；（二）具有良好的商业信誉和健全的财务会计制度；（三）具有履行合同所必需的设备和专业技术能力；（四）有依法缴纳税收和社会保障资金的良好记录；（五）参加政府采购活动前三年内，在经营活动中没有重大违法记录；（六）法律、行政法规规定的其他条件。"
      "供应商参加政府采购活动应当具备下列条件：")
    (prerequisites := ["参加政府采购活动"])

@[legal_model] def art22Para1Item1 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 22) "1.1"
    "（一）具有独立承担民事责任的能力；").literalModel
    "供应商基本资格条件第一项：具有独立承担民事责任的能力。"
    "属于第二十二条第一款第一项，上游抽取未单列本项 `quote`。"
    [.supplierQualCivilLiability]

@[legal_model] def art22Para1Item1Map : EnumerationMapping art22Para1Item1 :=
  art22Para1Item1.mapSingleExplicit "具有独立承担民事责任的能力" [.supplierQualCivilLiability]

@[legal_model] def art22Para1Item2 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 22) "1.2"
    "（二）具有良好的商业信誉和健全的财务会计制度；").literalModel
    "供应商基本资格条件第二项：具有良好的商业信誉和健全的财务会计制度。"
    "属于第二十二条第一款第二项，上游抽取未单列本项 `quote`。"
    [.supplierQualCreditAndAccounting]

@[legal_model] def art22Para1Item2Map : EnumerationMapping art22Para1Item2 :=
  art22Para1Item2.mapSingleExplicit "具有良好的商业信誉和健全的财务会计制度" [.supplierQualCreditAndAccounting]

@[legal_model] def art22Para1Item3 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 22) "1.3"
    "（三）具有履行合同所必需的设备和专业技术能力；").literalModel
    "供应商基本资格条件第三项：具有履行合同所必需的设备和专业技术能力。"
    "属于第二十二条第一款第三项，上游抽取未单列本项 `quote`。"
    [.supplierQualEquipmentAndTech]

@[legal_model] def art22Para1Item3Map : EnumerationMapping art22Para1Item3 :=
  art22Para1Item3.mapSingleExplicit "具有履行合同所必需的设备和专业技术能力" [.supplierQualEquipmentAndTech]

@[legal_model] def art22Para1Item4 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 22) "1.4"
    "（四）有依法缴纳税收和社会保障资金的良好记录；").literalModel
    "供应商基本资格条件第四项：有依法缴纳税收和社会保障资金的良好记录。"
    "属于第二十二条第一款第四项，上游抽取未单列本项 `quote`。"
    [.supplierQualTaxAndSocialSecurity]

@[legal_model] def art22Para1Item4Map : EnumerationMapping art22Para1Item4 :=
  art22Para1Item4.mapSingleExplicit "有依法缴纳税收和社会保障资金的良好记录" [.supplierQualTaxAndSocialSecurity]

@[legal_model] def art22Para1Item5 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 22) "1.5"
    "（五）参加政府采购活动前三年内，在经营活动中没有重大违法记录；").literalModel
    "供应商基本资格条件第五项：参加政府采购活动前三年内在经营活动中没有重大违法记录。"
    "属于第二十二条第一款第五项，上游抽取未单列本项 `quote`。"
    [.supplierQualNoMajorViolationThreeYears]

@[legal_model] def art22Para1Item5Map : EnumerationMapping art22Para1Item5 :=
  art22Para1Item5.mapSingleExplicit "参加政府采购活动前三年内，在经营活动中没有重大违法记录" [.supplierQualNoMajorViolationThreeYears]

@[legal_model] def art22Para1Item6 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 22) "1.6"
    "（六）法律、行政法规规定的其他条件。").literalModel
    "供应商基本资格条件第六项：法律、行政法规规定的其他条件。"
    "属于第二十二条第一款第六项，上游抽取未单列本项 `quote`。"
    [.supplierQualOtherStatutory]

@[legal_model] def art22Para1Item6Map : EnumerationMapping art22Para1Item6 :=
  art22Para1Item6.mapSingleExplicit "法律、行政法规规定的其他条件" [.supplierQualOtherStatutory]

@[legal_model] def art22Para2Perm : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 22) "2"
    "采购人可以根据采购项目的特殊要求，规定供应商的特定条件，").literalModel
    "允许采购人根据采购项目特殊要求规定供应商的特定条件。"
    "仅对应第二十二条第二款前分句，须受后分句非歧视限制。"
    [.specialConditionsPerm]

@[legal_model] def art22Para2PermMap : EnumerationMapping art22Para2Perm :=
  art22Para2Perm.mapSingleExplicit "采购人可以根据采购项目的特殊要求，规定供应商的特定条件" [.specialConditionsPerm]

@[norm_projection] def art22Para2PermProj : EnumerationProjection art22Para2Perm :=
  art22Para2PermMap.statement .permission "采购人"
    (decode := art22Para2PermMap.decodeWrapped "采购人" "")
    (prerequisites := ["采购项目有特殊要求"])

@[legal_model] def art22Para2Prohibition : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 22) "2"
    "但不得以不合理的条件对供应商实行差别待遇或者歧视待遇。").literalModel
    "禁止采购人以不合理条件对供应商实行差别待遇或者歧视待遇。"
    "仅对应第二十二条第二款后分句。"
    [.noDiscriminatoryConditionsProhibition]

@[legal_model] def art22Para2ProhibitionMap : EnumerationMapping art22Para2Prohibition :=
  art22Para2Prohibition.mapSingleExplicit "但不得以不合理的条件对供应商实行差别待遇或者歧视待遇" [.noDiscriminatoryConditionsProhibition]

@[norm_projection] def art22Para2ProhibitionProj : EnumerationProjection art22Para2Prohibition :=
  art22Para2ProhibitionMap.statement .prohibition "采购人"
    (decode := art22Para2ProhibitionMap.decodeWrapped "但" "")

/-! ### 第 23 条 -/

@[legal_model] def art23Para1 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 23) "1"
    "采购人可以要求参加政府采购的供应商提供有关资质证明文件和业绩情况，并根据本法规定的供应商条件和采购项目对供应商的特定要求，对供应商的资格进行审查。").literalModel
    "允许采购人要求供应商提供资质证明与业绩情况并依法进行资格审查。"
    "具体资格审查结论须结合实际证明材料另核。"
    [.qualificationReviewPerm]

@[legal_model] def art23Para1Map : EnumerationMapping art23Para1 :=
  art23Para1.mapSingleExplicit "采购人可以要求参加政府采购的供应商提供有关资质证明文件和业绩情况，并根据本法规定的供应商条件和采购项目对供应商的特定要求，对供应商的资格进行审查"
  [.qualificationReviewPerm]

@[norm_projection] def art23Para1Proj : EnumerationProjection art23Para1 :=
  art23Para1Map.statement .permission "采购人"
    (decode := art23Para1Map.decodeWrapped "采购人" "")

/-! ### 第 24 条 -/

@[legal_model] def art24Para1 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 24) "1"
    "两个以上的自然人、法人或者其他组织可以组成一个联合体，以一个供应商的身份共同参加政府采购。").literalModel
    "允许两个以上自然人、法人或者其他组织组成联合体以一个供应商身份共同参加政府采购。"
    "联合体各方资格与连带责任要求见本条第二款。"
    [.consortiumFormationPerm]

@[legal_model] def art24Para1Map : EnumerationMapping art24Para1 :=
  art24Para1.mapSingleExplicit "两个以上的自然人、法人或者其他组织可以组成一个联合体，以一个供应商的身份共同参加政府采购" [.consortiumFormationPerm]

@[norm_projection] def art24Para1Proj : EnumerationProjection art24Para1 :=
  art24Para1Map.statement .permission "两个以上的自然人、法人或者其他组织"
    (decode := art24Para1Map.decodeWrapped "两个以上的自然人、法人或者其他组织" "")

@[legal_model] def art24Para2Qual : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 24) "2"
    "以联合体形式进行政府采购的，参加联合体的供应商均应当具备本法第二十二条规定的条件，并应当向采购人提交联合协议，载明联合体各方承担的工作和义务。").literalModel
    "规定联合体各成员均须具备第二十二条条件并向采购人提交载明工作和义务的联合协议。"
    "仅对应第二十四条第二款前句。"
    [.consortiumQualAndAgreementDuty]

@[legal_model] def art24Para2QualMap : EnumerationMapping art24Para2Qual :=
  art24Para2Qual.mapSingleExplicit "以联合体形式进行政府采购的，参加联合体的供应商均应当具备本法第二十二条规定的条件，并应当向采购人提交联合协议，载明联合体各方承担的工作和义务"
  [.consortiumQualAndAgreementDuty]

@[norm_projection] def art24Para2QualProj : EnumerationProjection art24Para2Qual :=
  art24Para2QualMap.statement .duty "参加联合体的供应商"
    (decode := art24Para2QualMap.decodeWrapped "以联合体形式进行政府采购的，参加联合体的供应商" "")
    (prerequisites := ["以联合体形式进行政府采购"])

@[legal_model] def art24Para2Contract : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 24) "2"
    "联合体各方应当共同与采购人签订采购合同，就采购合同约定的事项对采购人承担连带责任。").literalModel
    "规定联合体各方共同与采购人签订采购合同并就合同约定事项承担连带责任。"
    "仅对应第二十四条第二款后句。"
    [.consortiumContractJointLiabilityDuty]

@[legal_model] def art24Para2ContractMap : EnumerationMapping art24Para2Contract :=
  art24Para2Contract.mapSingleExplicit "联合体各方应当共同与采购人签订采购合同，就采购合同约定的事项对采购人承担连带责任"
  [.consortiumContractJointLiabilityDuty]

@[norm_projection] def art24Para2ContractProj : EnumerationProjection art24Para2Contract :=
  art24Para2ContractMap.statement .duty "联合体各方"
    (decode := art24Para2ContractMap.decodeWrapped "联合体各方" "")
    (prerequisites := ["以联合体形式进行政府采购"])

/-! ### 第 25 条 -/

@[legal_model] def art25Para1Collusion : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 25) "1"
    "政府采购当事人不得相互串通损害国家利益、社会公共利益和其他当事人的合法权益；").literalModel
    "禁止政府采购当事人相互串通损害国家利益、社会公共利益和其他当事人合法权益。"
    "仅对应第二十五条第一款前分句。"
    [.partyCollusionProhibition]

@[legal_model] def art25Para1CollusionMap : EnumerationMapping art25Para1Collusion :=
  art25Para1Collusion.mapSingleExplicit "政府采购当事人不得相互串通损害国家利益、社会公共利益和其他当事人的合法权益" [.partyCollusionProhibition]

@[norm_projection] def art25Para1CollusionProj : EnumerationProjection art25Para1Collusion :=
  art25Para1CollusionMap.statement .prohibition "政府采购当事人"
    (decode := art25Para1CollusionMap.decodeWrapped "政府采购当事人不得" "")

@[legal_model] def art25Para1Exclude : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 25) "1"
    "不得以任何手段排斥其他供应商参与竞争。").literalModel
    "禁止政府采购当事人以任何手段排斥其他供应商参与竞争。"
    "仅对应第二十五条第一款后分句。"
    [.partyExcludeCompetitionProhibition]

@[legal_model] def art25Para1ExcludeMap : EnumerationMapping art25Para1Exclude :=
  art25Para1Exclude.mapSingleExplicit "不得以任何手段排斥其他供应商参与竞争" [.partyExcludeCompetitionProhibition]

@[norm_projection] def art25Para1ExcludeProj : EnumerationProjection art25Para1Exclude :=
  art25Para1ExcludeMap.statement .prohibition "政府采购当事人"
    (decode := art25Para1ExcludeMap.decodeWrapped "不得" "")

@[legal_model] def art25Para2 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 25) "2"
    "供应商不得以向采购人、采购代理机构、评标委员会的组成人员、竞争性谈判小组的组成人员、询价小组的组成人员行贿或者采取其他不正当手段谋取中标或者成交。").literalModel
    "禁止供应商向采购人、代理机构或评审小组成员行贿或者采取其他不正当手段谋取中标或者成交。"
    "具体法律责任适用本法第七十七条等规定。"
    [.supplierBriberyProhibition]

@[legal_model] def art25Para2Map : EnumerationMapping art25Para2 :=
  art25Para2.mapSingleExplicit "供应商不得以向采购人、采购代理机构、评标委员会的组成人员、竞争性谈判小组的组成人员、询价小组的组成人员行贿或者采取其他不正当手段谋取中标或者成交"
  [.supplierBriberyProhibition]

@[norm_projection] def art25Para2Proj : EnumerationProjection art25Para2 :=
  art25Para2Map.statement .prohibition "供应商"
    (decode := art25Para2Map.decodeWrapped "供应商不得以" "")

@[legal_model] def art25Para3 : LegalModel (List PartyProvisionClause) :=
  (SourceText.inEdition ⟨"cn_05_032", "2014-08-31"⟩ (.ordinary 25) "3"
    "采购代理机构不得以向采购人行贿或者采取其他不正当手段谋取非法利益。").literalModel
    "禁止采购代理机构向采购人行贿或者采取其他不正当手段谋取非法利益。"
    "具体法律责任适用本法相关罚则。"
    [.agencyBriberyProhibition]

@[legal_model] def art25Para3Map : EnumerationMapping art25Para3 :=
  art25Para3.mapSingleExplicit "采购代理机构不得以向采购人行贿或者采取其他不正当手段谋取非法利益" [.agencyBriberyProhibition]

@[norm_projection] def art25Para3Proj : EnumerationProjection art25Para3 :=
  art25Para3Map.statement .prohibition "采购代理机构"
    (decode := art25Para3Map.decodeWrapped "采购代理机构不得以" "")

end CnLaw.Semantics.Economic.GovernmentProcurement.NormVerifyCh1To2
