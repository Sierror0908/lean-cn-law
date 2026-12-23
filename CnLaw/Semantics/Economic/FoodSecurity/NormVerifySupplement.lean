import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
# 中华人民共和国粮食安全保障法（cn_05_065，版别 `2023-12-29`）逐条原文词项映射补充

本模块为《中华人民共和国粮食安全保障法》第 34,38,40,44,47,48,49 条提供逐款精确原文 `LegalModel` 与 `EnumerationMapping` 绑定，
覆盖官方成文全部实质字符，满足 `NormVerify` 整条原文映射核验要求。
-/

namespace CnLaw.Semantics.Economic.FoodSecurity.NormVerifySupplement

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 《中华人民共和国粮食安全保障法》逐款原文词项构造子（限定于 `cn_05_065` 版别 `2023-12-29` 作用域）。 -/
@[legal_model, legal_non_action] inductive FoodSecuritySupplementClause where
  | art34P1
  | art38P1
  | art40P1
  | art40P2
  | art44P1
  | art44P2
  | art47P1
  | art47P2
  | art48P1
  | art48P2
  | art49P1
  deriving DecidableEq, Repr

@[legal_model] def art34P1Scope : LegalModel (List FoodSecuritySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ (.ordinary 34) "1"
    "县级以上人民政府应当将政府粮食储备情况列为年度国有资产报告内容，向本级人民代表大会常务委员会报告。").literalModel
    "逐字绑定《中华人民共和国粮食安全保障法》第 34 条第 1 款官方成文规范内容。"
    "限《中华人民共和国粮食安全保障法》第 34 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art34P1]

@[legal_model] def art34P1Mapping : EnumerationMapping art34P1Scope :=
  art34P1Scope.mapSingleExplicit "县级以上人民政府应当将政府粮食储备情况列为年度国有资产报告内容，向本级人民代表大会常务委员会报告。" [.art34P1]

@[legal_model] def art38P1Scope : LegalModel (List FoodSecuritySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ (.ordinary 38) "1"
    "为了保障市场供应、保护粮食生产者利益，必要时国务院可以根据粮食安全形势和财政状况，决定对重点粮食品种在粮食主产区实行政策性收储。").literalModel
    "逐字绑定《中华人民共和国粮食安全保障法》第 38 条第 1 款官方成文规范内容。"
    "限《中华人民共和国粮食安全保障法》第 38 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art38P1]

@[legal_model] def art38P1Mapping : EnumerationMapping art38P1Scope :=
  art38P1Scope.mapSingleExplicit "为了保障市场供应、保护粮食生产者利益，必要时国务院可以根据粮食安全形势和财政状况，决定对重点粮食品种在粮食主产区实行政策性收储。" [.art38P1]

@[legal_model] def art40P1Scope : LegalModel (List FoodSecuritySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ (.ordinary 40) "1"
    "粮食供求关系和价格显著变化或者有可能显著变化时，县级以上人民政府及其有关部门可以按照权限采取下列措施调控粮食市场：\n（一）发布粮食市场信息；\n（二）实行政策性粮食收储和销售；\n（三）要求执行特定情况下的粮食库存量；\n（四）组织投放储备粮食；\n（五）引导粮食加工转化或者限制粮食深加工用粮数量；\n（六）其他必要措施。").literalModel
    "逐字绑定《中华人民共和国粮食安全保障法》第 40 条第 1 款官方成文规范内容。"
    "限《中华人民共和国粮食安全保障法》第 40 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art40P1]

@[legal_model] def art40P1Mapping : EnumerationMapping art40P1Scope :=
  art40P1Scope.mapSingleExplicit "粮食供求关系和价格显著变化或者有可能显著变化时，县级以上人民政府及其有关部门可以按照权限采取下列措施调控粮食市场：\n（一）发布粮食市场信息；\n（二）实行政策性粮食收储和销售；\n（三）要求执行特定情况下的粮食库存量；\n（四）组织投放储备粮食；\n（五）引导粮食加工转化或者限制粮食深加工用粮数量；\n（六）其他必要措施。" [.art40P1]

@[legal_model] def art40P2Scope : LegalModel (List FoodSecuritySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ (.ordinary 40) "2"
    "必要时，国务院和省、自治区、直辖市人民政府可以依照《中华人民共和国价格法》的规定采取相应措施。").literalModel
    "逐字绑定《中华人民共和国粮食安全保障法》第 40 条第 2 款官方成文规范内容。"
    "限《中华人民共和国粮食安全保障法》第 40 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art40P2]

@[legal_model] def art40P2Mapping : EnumerationMapping art40P2Scope :=
  art40P2Scope.mapSingleExplicit "必要时，国务院和省、自治区、直辖市人民政府可以依照《中华人民共和国价格法》的规定采取相应措施。" [.art40P2]

@[legal_model] def art44P1Scope : LegalModel (List FoodSecuritySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ (.ordinary 44) "1"
    "县级以上地方人民政府应当根据本行政区域人口和经济社会发展水平，科学布局粮食加工业，确保本行政区域的粮食加工能力特别是应急状态下的粮食加工能力。").literalModel
    "逐字绑定《中华人民共和国粮食安全保障法》第 44 条第 1 款官方成文规范内容。"
    "限《中华人民共和国粮食安全保障法》第 44 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art44P1]

@[legal_model] def art44P1Mapping : EnumerationMapping art44P1Scope :=
  art44P1Scope.mapSingleExplicit "县级以上地方人民政府应当根据本行政区域人口和经济社会发展水平，科学布局粮食加工业，确保本行政区域的粮食加工能力特别是应急状态下的粮食加工能力。" [.art44P1]

@[legal_model] def art44P2Scope : LegalModel (List FoodSecuritySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ (.ordinary 44) "2"
    "县级以上地方人民政府应当在粮食生产功能区和重要农产品生产保护区科学规划布局粮食加工能力，合理安排粮食就地就近转化。").literalModel
    "逐字绑定《中华人民共和国粮食安全保障法》第 44 条第 2 款官方成文规范内容。"
    "限《中华人民共和国粮食安全保障法》第 44 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art44P2]

@[legal_model] def art44P2Mapping : EnumerationMapping art44P2Scope :=
  art44P2Scope.mapSingleExplicit "县级以上地方人民政府应当在粮食生产功能区和重要农产品生产保护区科学规划布局粮食加工能力，合理安排粮食就地就近转化。" [.art44P2]

@[legal_model] def art47P1Scope : LegalModel (List FoodSecuritySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ (.ordinary 47) "1"
    "国家建立统一领导、分级负责、属地管理为主的粮食应急管理体制。").literalModel
    "逐字绑定《中华人民共和国粮食安全保障法》第 47 条第 1 款官方成文规范内容。"
    "限《中华人民共和国粮食安全保障法》第 47 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art47P1]

@[legal_model] def art47P1Mapping : EnumerationMapping art47P1Scope :=
  art47P1Scope.mapSingleExplicit "国家建立统一领导、分级负责、属地管理为主的粮食应急管理体制。" [.art47P1]

@[legal_model] def art47P2Scope : LegalModel (List FoodSecuritySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ (.ordinary 47) "2"
    "县级以上人民政府应当加强粮食应急体系建设，健全布局合理、运转高效协调的粮食应急储存、运输、加工、供应网络，必要时建立粮食紧急疏运机制，确保具备与应急需求相适应的粮食应急能力，定期开展应急演练和培训。").literalModel
    "逐字绑定《中华人民共和国粮食安全保障法》第 47 条第 2 款官方成文规范内容。"
    "限《中华人民共和国粮食安全保障法》第 47 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art47P2]

@[legal_model] def art47P2Mapping : EnumerationMapping art47P2Scope :=
  art47P2Scope.mapSingleExplicit "县级以上人民政府应当加强粮食应急体系建设，健全布局合理、运转高效协调的粮食应急储存、运输、加工、供应网络，必要时建立粮食紧急疏运机制，确保具备与应急需求相适应的粮食应急能力，定期开展应急演练和培训。" [.art47P2]

@[legal_model] def art48P1Scope : LegalModel (List FoodSecuritySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ (.ordinary 48) "1"
    "国务院发展改革、粮食和储备主管部门会同有关部门制定全国的粮食应急预案，报请国务院批准。省、自治区、直辖市人民政府应当根据本行政区域的实际情况，制定本行政区域的粮食应急预案。").literalModel
    "逐字绑定《中华人民共和国粮食安全保障法》第 48 条第 1 款官方成文规范内容。"
    "限《中华人民共和国粮食安全保障法》第 48 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art48P1]

@[legal_model] def art48P1Mapping : EnumerationMapping art48P1Scope :=
  art48P1Scope.mapSingleExplicit "国务院发展改革、粮食和储备主管部门会同有关部门制定全国的粮食应急预案，报请国务院批准。省、自治区、直辖市人民政府应当根据本行政区域的实际情况，制定本行政区域的粮食应急预案。" [.art48P1]

@[legal_model] def art48P2Scope : LegalModel (List FoodSecuritySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ (.ordinary 48) "2"
    "设区的市级、县级人民政府粮食应急预案的制定，由省、自治区、直辖市人民政府决定。").literalModel
    "逐字绑定《中华人民共和国粮食安全保障法》第 48 条第 2 款官方成文规范内容。"
    "限《中华人民共和国粮食安全保障法》第 48 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art48P2]

@[legal_model] def art48P2Mapping : EnumerationMapping art48P2Scope :=
  art48P2Scope.mapSingleExplicit "设区的市级、县级人民政府粮食应急预案的制定，由省、自治区、直辖市人民政府决定。" [.art48P2]

@[legal_model] def art49P1Scope : LegalModel (List FoodSecuritySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_065", "2023-12-29"⟩ (.ordinary 49) "1"
    "国家建立粮食市场异常波动报告制度。发生突发事件，引起粮食市场供求关系和价格异常波动时，县级以上地方人民政府发展改革、农业农村、粮食和储备、市场监督管理等主管部门应当及时将粮食市场有关情况向本级人民政府和上一级人民政府主管部门报告。").literalModel
    "逐字绑定《中华人民共和国粮食安全保障法》第 49 条第 1 款官方成文规范内容。"
    "限《中华人民共和国粮食安全保障法》第 49 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art49P1]

@[legal_model] def art49P1Mapping : EnumerationMapping art49P1Scope :=
  art49P1Scope.mapSingleExplicit "国家建立粮食市场异常波动报告制度。发生突发事件，引起粮食市场供求关系和价格异常波动时，县级以上地方人民政府发展改革、农业农村、粮食和储备、市场监督管理等主管部门应当及时将粮食市场有关情况向本级人民政府和上一级人民政府主管部门报告。" [.art49P1]

end CnLaw.Semantics.Economic.FoodSecurity.NormVerifySupplement
