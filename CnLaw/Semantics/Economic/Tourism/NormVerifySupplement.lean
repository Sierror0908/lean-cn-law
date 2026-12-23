import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Economic.Tourism.ScenicEntry

/-!
# 中华人民共和国旅游法（cn_05_045，版别 `2018-10-26`）逐条原文词项映射补充

本模块沿用 `ScenicEntry.family` 登记的集中版别家族，为《中华人民共和国旅游法》第 9,11,12,13,15,16,18,19,20,21,22,25,29,30,31,32,33,34,36,37,38,39,40,41,52,57,59,60,61,62,75,77,78,79,80,81,82,87,88,91,92,93,94 条提供逐款精确原文 `LegalModel` 与 `EnumerationMapping` 绑定，
覆盖官方成文全部实质字符，满足 `NormVerify` 整条原文映射核验要求。
-/

namespace CnLaw.Semantics.Economic.Tourism.NormVerifySupplement

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 《中华人民共和国旅游法》逐款原文词项构造子（限定于 `cn_05_045` 版别 `2018-10-26` 作用域）。 -/
@[legal_model, legal_non_action] inductive TourismSupplementClause where
  | art9P1
  | art9P2
  | art9P3
  | art11P1
  | art12P1
  | art12P2
  | art13P1
  | art15P1
  | art15P2
  | art15P3
  | art16P1
  | art16P2
  | art18P1
  | art18P2
  | art19P1
  | art20P1
  | art21P1
  | art22P1
  | art25P1
  | art25P2
  | art29P1
  | art29P2
  | art30P1
  | art31P1
  | art32P1
  | art33P1
  | art34P1
  | art36P1
  | art37P1
  | art38P1
  | art38P2
  | art38P3
  | art39P1
  | art40P1
  | art41P1
  | art41P2
  | art52P1
  | art57P1
  | art59P1
  | art60P1
  | art60P2
  | art60P3
  | art61P1
  | art62P1
  | art62P2
  | art75P1
  | art77P1
  | art77P2
  | art78P1
  | art78P2
  | art79P1
  | art79P2
  | art79P3
  | art80P1
  | art81P1
  | art82P1
  | art82P2
  | art82P3
  | art87P1
  | art88P1
  | art91P1
  | art92P1
  | art93P1
  | art94P1
  deriving DecidableEq, Repr

@[legal_model] def art9P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 9) "1"
    "旅游者有权自主选择旅游产品和服务，有权拒绝旅游经营者的强制交易行为。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 9 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 9 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art9P1]

@[legal_model] def art9P1Mapping : EnumerationMapping art9P1Scope :=
  art9P1Scope.mapSingleExplicit "旅游者有权自主选择旅游产品和服务，有权拒绝旅游经营者的强制交易行为。" [.art9P1]

@[legal_model] def art9P2Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 9) "2"
    "旅游者有权知悉其购买的旅游产品和服务的真实情况。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 9 条第 2 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 9 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art9P2]

@[legal_model] def art9P2Mapping : EnumerationMapping art9P2Scope :=
  art9P2Scope.mapSingleExplicit "旅游者有权知悉其购买的旅游产品和服务的真实情况。" [.art9P2]

@[legal_model] def art9P3Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 9) "3"
    "旅游者有权要求旅游经营者按照约定提供产品和服务。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 9 条第 3 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 9 条第 3 款原文映射，不替代个案事实认定或实体裁量。"
    [.art9P3]

@[legal_model] def art9P3Mapping : EnumerationMapping art9P3Scope :=
  art9P3Scope.mapSingleExplicit "旅游者有权要求旅游经营者按照约定提供产品和服务。" [.art9P3]

@[legal_model] def art11P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 11) "1"
    "残疾人、老年人、未成年人等旅游者在旅游活动中依照法律、法规和有关规定享受便利和优惠。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 11 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 11 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art11P1]

@[legal_model] def art11P1Mapping : EnumerationMapping art11P1Scope :=
  art11P1Scope.mapSingleExplicit "残疾人、老年人、未成年人等旅游者在旅游活动中依照法律、法规和有关规定享受便利和优惠。" [.art11P1]

@[legal_model] def art12P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 12) "1"
    "旅游者在人身、财产安全遇有危险时，有请求救助和保护的权利。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 12 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 12 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art12P1]

@[legal_model] def art12P1Mapping : EnumerationMapping art12P1Scope :=
  art12P1Scope.mapSingleExplicit "旅游者在人身、财产安全遇有危险时，有请求救助和保护的权利。" [.art12P1]

@[legal_model] def art12P2Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 12) "2"
    "旅游者人身、财产受到侵害的，有依法获得赔偿的权利。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 12 条第 2 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 12 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art12P2]

@[legal_model] def art12P2Mapping : EnumerationMapping art12P2Scope :=
  art12P2Scope.mapSingleExplicit "旅游者人身、财产受到侵害的，有依法获得赔偿的权利。" [.art12P2]

@[legal_model] def art13P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 13) "1"
    "旅游者在旅游活动中应当遵守社会公共秩序和社会公德，尊重当地的风俗习惯、文化传统和宗教信仰，爱护旅游资源，保护生态环境，遵守旅游文明行为规范。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 13 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 13 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art13P1]

@[legal_model] def art13P1Mapping : EnumerationMapping art13P1Scope :=
  art13P1Scope.mapSingleExplicit "旅游者在旅游活动中应当遵守社会公共秩序和社会公德，尊重当地的风俗习惯、文化传统和宗教信仰，爱护旅游资源，保护生态环境，遵守旅游文明行为规范。" [.art13P1]

@[legal_model] def art15P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 15) "1"
    "旅游者购买、接受旅游服务时，应当向旅游经营者如实告知与旅游活动相关的个人健康信息，遵守旅游活动中的安全警示规定。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 15 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 15 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art15P1]

@[legal_model] def art15P1Mapping : EnumerationMapping art15P1Scope :=
  art15P1Scope.mapSingleExplicit "旅游者购买、接受旅游服务时，应当向旅游经营者如实告知与旅游活动相关的个人健康信息，遵守旅游活动中的安全警示规定。" [.art15P1]

@[legal_model] def art15P2Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 15) "2"
    "旅游者对国家应对重大突发事件暂时限制旅游活动的措施以及有关部门、机构或者旅游经营者采取的安全防范和应急处置措施，应当予以配合。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 15 条第 2 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 15 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art15P2]

@[legal_model] def art15P2Mapping : EnumerationMapping art15P2Scope :=
  art15P2Scope.mapSingleExplicit "旅游者对国家应对重大突发事件暂时限制旅游活动的措施以及有关部门、机构或者旅游经营者采取的安全防范和应急处置措施，应当予以配合。" [.art15P2]

@[legal_model] def art15P3Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 15) "3"
    "旅游者违反安全警示规定，或者对国家应对重大突发事件暂时限制旅游活动的措施、安全防范和应急处置措施不予配合的，依法承担相应责任。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 15 条第 3 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 15 条第 3 款原文映射，不替代个案事实认定或实体裁量。"
    [.art15P3]

@[legal_model] def art15P3Mapping : EnumerationMapping art15P3Scope :=
  art15P3Scope.mapSingleExplicit "旅游者违反安全警示规定，或者对国家应对重大突发事件暂时限制旅游活动的措施、安全防范和应急处置措施不予配合的，依法承担相应责任。" [.art15P3]

@[legal_model] def art16P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 16) "1"
    "出境旅游者不得在境外非法滞留，随团出境的旅游者不得擅自分团、脱团。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 16 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 16 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art16P1]

@[legal_model] def art16P1Mapping : EnumerationMapping art16P1Scope :=
  art16P1Scope.mapSingleExplicit "出境旅游者不得在境外非法滞留，随团出境的旅游者不得擅自分团、脱团。" [.art16P1]

@[legal_model] def art16P2Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 16) "2"
    "入境旅游者不得在境内非法滞留，随团入境的旅游者不得擅自分团、脱团。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 16 条第 2 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 16 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art16P2]

@[legal_model] def art16P2Mapping : EnumerationMapping art16P2Scope :=
  art16P2Scope.mapSingleExplicit "入境旅游者不得在境内非法滞留，随团入境的旅游者不得擅自分团、脱团。" [.art16P2]

@[legal_model] def art18P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 18) "1"
    "旅游发展规划应当包括旅游业发展的总体要求和发展目标，旅游资源保护和利用的要求和措施，以及旅游产品开发、旅游服务质量提升、旅游文化建设、旅游形象推广、旅游基础设施和公共服务设施建设的要求和促进措施等内容。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 18 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 18 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art18P1]

@[legal_model] def art18P1Mapping : EnumerationMapping art18P1Scope :=
  art18P1Scope.mapSingleExplicit "旅游发展规划应当包括旅游业发展的总体要求和发展目标，旅游资源保护和利用的要求和措施，以及旅游产品开发、旅游服务质量提升、旅游文化建设、旅游形象推广、旅游基础设施和公共服务设施建设的要求和促进措施等内容。" [.art18P1]

@[legal_model] def art18P2Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 18) "2"
    "根据旅游发展规划，县级以上地方人民政府可以编制重点旅游资源开发利用的专项规划，对特定区域内的旅游项目、设施和服务功能配套提出专门要求。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 18 条第 2 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 18 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art18P2]

@[legal_model] def art18P2Mapping : EnumerationMapping art18P2Scope :=
  art18P2Scope.mapSingleExplicit "根据旅游发展规划，县级以上地方人民政府可以编制重点旅游资源开发利用的专项规划，对特定区域内的旅游项目、设施和服务功能配套提出专门要求。" [.art18P2]

@[legal_model] def art19P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 19) "1"
    "旅游发展规划应当与土地利用总体规划、城乡规划、环境保护规划以及其他自然资源和文物等人文资源的保护和利用规划相衔接。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 19 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 19 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art19P1]

@[legal_model] def art19P1Mapping : EnumerationMapping art19P1Scope :=
  art19P1Scope.mapSingleExplicit "旅游发展规划应当与土地利用总体规划、城乡规划、环境保护规划以及其他自然资源和文物等人文资源的保护和利用规划相衔接。" [.art19P1]

@[legal_model] def art20P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 20) "1"
    "各级人民政府编制土地利用总体规划、城乡规划，应当充分考虑相关旅游项目、设施的空间布局和建设用地要求。规划和建设交通、通信、供水、供电、环保等基础设施和公共服务设施，应当兼顾旅游业发展的需要。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 20 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 20 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art20P1]

@[legal_model] def art20P1Mapping : EnumerationMapping art20P1Scope :=
  art20P1Scope.mapSingleExplicit "各级人民政府编制土地利用总体规划、城乡规划，应当充分考虑相关旅游项目、设施的空间布局和建设用地要求。规划和建设交通、通信、供水、供电、环保等基础设施和公共服务设施，应当兼顾旅游业发展的需要。" [.art20P1]

@[legal_model] def art21P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 21) "1"
    "对自然资源和文物等人文资源进行旅游利用，必须严格遵守有关法律、法规的规定，符合资源、生态保护和文物安全的要求，尊重和维护当地传统文化和习俗，维护资源的区域整体性、文化代表性和地域特殊性，并考虑军事设施保护的需要。有关主管部门应当加强对资源保护和旅游利用状况的监督检查。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 21 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 21 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art21P1]

@[legal_model] def art21P1Mapping : EnumerationMapping art21P1Scope :=
  art21P1Scope.mapSingleExplicit "对自然资源和文物等人文资源进行旅游利用，必须严格遵守有关法律、法规的规定，符合资源、生态保护和文物安全的要求，尊重和维护当地传统文化和习俗，维护资源的区域整体性、文化代表性和地域特殊性，并考虑军事设施保护的需要。有关主管部门应当加强对资源保护和旅游利用状况的监督检查。" [.art21P1]

@[legal_model] def art22P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 22) "1"
    "各级人民政府应当组织对本级政府编制的旅游发展规划的执行情况进行评估，并向社会公布。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 22 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 22 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art22P1]

@[legal_model] def art22P1Mapping : EnumerationMapping art22P1Scope :=
  art22P1Scope.mapSingleExplicit "各级人民政府应当组织对本级政府编制的旅游发展规划的执行情况进行评估，并向社会公布。" [.art22P1]

@[legal_model] def art25P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 25) "1"
    "国家制定并实施旅游形象推广战略。国务院旅游主管部门统筹组织国家旅游形象的境外推广工作，建立旅游形象推广机构和网络，开展旅游国际合作与交流。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 25 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 25 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art25P1]

@[legal_model] def art25P1Mapping : EnumerationMapping art25P1Scope :=
  art25P1Scope.mapSingleExplicit "国家制定并实施旅游形象推广战略。国务院旅游主管部门统筹组织国家旅游形象的境外推广工作，建立旅游形象推广机构和网络，开展旅游国际合作与交流。" [.art25P1]

@[legal_model] def art25P2Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 25) "2"
    "县级以上地方人民政府统筹组织本地的旅游形象推广工作。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 25 条第 2 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 25 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art25P2]

@[legal_model] def art25P2Mapping : EnumerationMapping art25P2Scope :=
  art25P2Scope.mapSingleExplicit "县级以上地方人民政府统筹组织本地的旅游形象推广工作。" [.art25P2]

@[legal_model] def art29P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 29) "1"
    "旅行社可以经营下列业务：\n（一）境内旅游；\n（二）出境旅游；\n（三）边境旅游；\n（四）入境旅游；\n（五）其他旅游业务。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 29 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 29 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art29P1]

@[legal_model] def art29P1Mapping : EnumerationMapping art29P1Scope :=
  art29P1Scope.mapSingleExplicit "旅行社可以经营下列业务：\n（一）境内旅游；\n（二）出境旅游；\n（三）边境旅游；\n（四）入境旅游；\n（五）其他旅游业务。" [.art29P1]

@[legal_model] def art29P2Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 29) "2"
    "旅行社经营前款第二项和第三项业务，应当取得相应的业务经营许可，具体条件由国务院规定。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 29 条第 2 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 29 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art29P2]

@[legal_model] def art29P2Mapping : EnumerationMapping art29P2Scope :=
  art29P2Scope.mapSingleExplicit "旅行社经营前款第二项和第三项业务，应当取得相应的业务经营许可，具体条件由国务院规定。" [.art29P2]

@[legal_model] def art30P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 30) "1"
    "旅行社不得出租、出借旅行社业务经营许可证，或者以其他形式非法转让旅行社业务经营许可。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 30 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 30 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art30P1]

@[legal_model] def art30P1Mapping : EnumerationMapping art30P1Scope :=
  art30P1Scope.mapSingleExplicit "旅行社不得出租、出借旅行社业务经营许可证，或者以其他形式非法转让旅行社业务经营许可。" [.art30P1]

@[legal_model] def art31P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 31) "1"
    "旅行社应当按照规定交纳旅游服务质量保证金，用于旅游者权益损害赔偿和垫付旅游者人身安全遇有危险时紧急救助的费用。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 31 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 31 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art31P1]

@[legal_model] def art31P1Mapping : EnumerationMapping art31P1Scope :=
  art31P1Scope.mapSingleExplicit "旅行社应当按照规定交纳旅游服务质量保证金，用于旅游者权益损害赔偿和垫付旅游者人身安全遇有危险时紧急救助的费用。" [.art31P1]

@[legal_model] def art32P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 32) "1"
    "旅行社为招徕、组织旅游者发布信息，必须真实、准确，不得进行虚假宣传，误导旅游者。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 32 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 32 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art32P1]

@[legal_model] def art32P1Mapping : EnumerationMapping art32P1Scope :=
  art32P1Scope.mapSingleExplicit "旅行社为招徕、组织旅游者发布信息，必须真实、准确，不得进行虚假宣传，误导旅游者。" [.art32P1]

@[legal_model] def art33P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 33) "1"
    "旅行社及其从业人员组织、接待旅游者，不得安排参观或者参与违反我国法律、法规和社会公德的项目或者活动。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 33 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 33 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art33P1]

@[legal_model] def art33P1Mapping : EnumerationMapping art33P1Scope :=
  art33P1Scope.mapSingleExplicit "旅行社及其从业人员组织、接待旅游者，不得安排参观或者参与违反我国法律、法规和社会公德的项目或者活动。" [.art33P1]

@[legal_model] def art34P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 34) "1"
    "旅行社组织旅游活动应当向合格的供应商订购产品和服务。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 34 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 34 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art34P1]

@[legal_model] def art34P1Mapping : EnumerationMapping art34P1Scope :=
  art34P1Scope.mapSingleExplicit "旅行社组织旅游活动应当向合格的供应商订购产品和服务。" [.art34P1]

@[legal_model] def art36P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 36) "1"
    "旅行社组织团队出境旅游或者组织、接待团队入境旅游，应当按照规定安排领队或者导游全程陪同。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 36 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 36 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art36P1]

@[legal_model] def art36P1Mapping : EnumerationMapping art36P1Scope :=
  art36P1Scope.mapSingleExplicit "旅行社组织团队出境旅游或者组织、接待团队入境旅游，应当按照规定安排领队或者导游全程陪同。" [.art36P1]

@[legal_model] def art37P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 37) "1"
    "参加导游资格考试成绩合格，与旅行社订立劳动合同或者在相关旅游行业组织注册的人员，可以申请取得导游证。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 37 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 37 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art37P1]

@[legal_model] def art37P1Mapping : EnumerationMapping art37P1Scope :=
  art37P1Scope.mapSingleExplicit "参加导游资格考试成绩合格，与旅行社订立劳动合同或者在相关旅游行业组织注册的人员，可以申请取得导游证。" [.art37P1]

@[legal_model] def art38P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 38) "1"
    "旅行社应当与其聘用的导游依法订立劳动合同，支付劳动报酬，缴纳社会保险费用。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 38 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 38 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art38P1]

@[legal_model] def art38P1Mapping : EnumerationMapping art38P1Scope :=
  art38P1Scope.mapSingleExplicit "旅行社应当与其聘用的导游依法订立劳动合同，支付劳动报酬，缴纳社会保险费用。" [.art38P1]

@[legal_model] def art38P2Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 38) "2"
    "旅行社临时聘用导游为旅游者提供服务的，应当全额向导游支付本法第六十条第三款规定的导游服务费用。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 38 条第 2 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 38 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art38P2]

@[legal_model] def art38P2Mapping : EnumerationMapping art38P2Scope :=
  art38P2Scope.mapSingleExplicit "旅行社临时聘用导游为旅游者提供服务的，应当全额向导游支付本法第六十条第三款规定的导游服务费用。" [.art38P2]

@[legal_model] def art38P3Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 38) "3"
    "旅行社安排导游为团队旅游提供服务的，不得要求导游垫付或者向导游收取任何费用。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 38 条第 3 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 38 条第 3 款原文映射，不替代个案事实认定或实体裁量。"
    [.art38P3]

@[legal_model] def art38P3Mapping : EnumerationMapping art38P3Scope :=
  art38P3Scope.mapSingleExplicit "旅行社安排导游为团队旅游提供服务的，不得要求导游垫付或者向导游收取任何费用。" [.art38P3]

@[legal_model] def art39P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 39) "1"
    "从事领队业务，应当取得导游证，具有相应的学历、语言能力和旅游从业经历，并与委派其从事领队业务的取得出境旅游业务经营许可的旅行社订立劳动合同。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 39 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 39 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art39P1]

@[legal_model] def art39P1Mapping : EnumerationMapping art39P1Scope :=
  art39P1Scope.mapSingleExplicit "从事领队业务，应当取得导游证，具有相应的学历、语言能力和旅游从业经历，并与委派其从事领队业务的取得出境旅游业务经营许可的旅行社订立劳动合同。" [.art39P1]

@[legal_model] def art40P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 40) "1"
    "导游和领队为旅游者提供服务必须接受旅行社委派，不得私自承揽导游和领队业务。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 40 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 40 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art40P1]

@[legal_model] def art40P1Mapping : EnumerationMapping art40P1Scope :=
  art40P1Scope.mapSingleExplicit "导游和领队为旅游者提供服务必须接受旅行社委派，不得私自承揽导游和领队业务。" [.art40P1]

@[legal_model] def art41P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 41) "1"
    "导游和领队从事业务活动，应当佩戴导游证，遵守职业道德，尊重旅游者的风俗习惯和宗教信仰，应当向旅游者告知和解释旅游文明行为规范，引导旅游者健康、文明旅游，劝阻旅游者违反社会公德的行为。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 41 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 41 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art41P1]

@[legal_model] def art41P1Mapping : EnumerationMapping art41P1Scope :=
  art41P1Scope.mapSingleExplicit "导游和领队从事业务活动，应当佩戴导游证，遵守职业道德，尊重旅游者的风俗习惯和宗教信仰，应当向旅游者告知和解释旅游文明行为规范，引导旅游者健康、文明旅游，劝阻旅游者违反社会公德的行为。" [.art41P1]

@[legal_model] def art41P2Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 41) "2"
    "导游和领队应当严格执行旅游行程安排，不得擅自变更旅游行程或者中止服务活动，不得向旅游者索取小费，不得诱导、欺骗、强迫或者变相强迫旅游者购物或者参加另行付费旅游项目。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 41 条第 2 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 41 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art41P2]

@[legal_model] def art41P2Mapping : EnumerationMapping art41P2Scope :=
  art41P2Scope.mapSingleExplicit "导游和领队应当严格执行旅游行程安排，不得擅自变更旅游行程或者中止服务活动，不得向旅游者索取小费，不得诱导、欺骗、强迫或者变相强迫旅游者购物或者参加另行付费旅游项目。" [.art41P2]

@[legal_model] def art52P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 52) "1"
    "旅游经营者对其在经营活动中知悉的旅游者个人信息，应当予以保密。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 52 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 52 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art52P1]

@[legal_model] def art52P1Mapping : EnumerationMapping art52P1Scope :=
  art52P1Scope.mapSingleExplicit "旅游经营者对其在经营活动中知悉的旅游者个人信息，应当予以保密。" [.art52P1]

@[legal_model] def art57P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 57) "1"
    "旅行社组织和安排旅游活动，应当与旅游者订立合同。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 57 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 57 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art57P1]

@[legal_model] def art57P1Mapping : EnumerationMapping art57P1Scope :=
  art57P1Scope.mapSingleExplicit "旅行社组织和安排旅游活动，应当与旅游者订立合同。" [.art57P1]

@[legal_model] def art59P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 59) "1"
    "旅行社应当在旅游行程开始前向旅游者提供旅游行程单。旅游行程单是包价旅游合同的组成部分。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 59 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 59 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art59P1]

@[legal_model] def art59P1Mapping : EnumerationMapping art59P1Scope :=
  art59P1Scope.mapSingleExplicit "旅行社应当在旅游行程开始前向旅游者提供旅游行程单。旅游行程单是包价旅游合同的组成部分。" [.art59P1]

@[legal_model] def art60P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 60) "1"
    "旅行社委托其他旅行社代理销售包价旅游产品并与旅游者订立包价旅游合同的，应当在包价旅游合同中载明委托社和代理社的基本信息。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 60 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 60 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art60P1]

@[legal_model] def art60P1Mapping : EnumerationMapping art60P1Scope :=
  art60P1Scope.mapSingleExplicit "旅行社委托其他旅行社代理销售包价旅游产品并与旅游者订立包价旅游合同的，应当在包价旅游合同中载明委托社和代理社的基本信息。" [.art60P1]

@[legal_model] def art60P2Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 60) "2"
    "旅行社依照本法规定将包价旅游合同中的接待业务委托给地接社履行的，应当在包价旅游合同中载明地接社的基本信息。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 60 条第 2 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 60 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art60P2]

@[legal_model] def art60P2Mapping : EnumerationMapping art60P2Scope :=
  art60P2Scope.mapSingleExplicit "旅行社依照本法规定将包价旅游合同中的接待业务委托给地接社履行的，应当在包价旅游合同中载明地接社的基本信息。" [.art60P2]

@[legal_model] def art60P3Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 60) "3"
    "安排导游为旅游者提供服务的，应当在包价旅游合同中载明导游服务费用。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 60 条第 3 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 60 条第 3 款原文映射，不替代个案事实认定或实体裁量。"
    [.art60P3]

@[legal_model] def art60P3Mapping : EnumerationMapping art60P3Scope :=
  art60P3Scope.mapSingleExplicit "安排导游为旅游者提供服务的，应当在包价旅游合同中载明导游服务费用。" [.art60P3]

@[legal_model] def art61P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 61) "1"
    "旅行社应当提示参加团队旅游的旅游者按照规定投保人身意外伤害保险。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 61 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 61 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art61P1]

@[legal_model] def art61P1Mapping : EnumerationMapping art61P1Scope :=
  art61P1Scope.mapSingleExplicit "旅行社应当提示参加团队旅游的旅游者按照规定投保人身意外伤害保险。" [.art61P1]

@[legal_model] def art62P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 62) "1"
    "订立包价旅游合同时，旅行社应当向旅游者告知下列事项：\n（一）旅游者不适合参加旅游活动的情形；\n（二）旅游活动中的安全注意事项；\n（三）旅行社依法可以减免责任的信息；\n（四）旅游者应当注意的旅游目的地相关法律、法规和风俗习惯、宗教禁忌，依照中国法律不宜参加的活动等；\n（五）法律、法规规定的其他应当告知的事项。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 62 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 62 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art62P1]

@[legal_model] def art62P1Mapping : EnumerationMapping art62P1Scope :=
  art62P1Scope.mapSingleExplicit "订立包价旅游合同时，旅行社应当向旅游者告知下列事项：\n（一）旅游者不适合参加旅游活动的情形；\n（二）旅游活动中的安全注意事项；\n（三）旅行社依法可以减免责任的信息；\n（四）旅游者应当注意的旅游目的地相关法律、法规和风俗习惯、宗教禁忌，依照中国法律不宜参加的活动等；\n（五）法律、法规规定的其他应当告知的事项。" [.art62P1]

@[legal_model] def art62P2Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 62) "2"
    "在包价旅游合同履行中，遇有前款规定事项的，旅行社也应当告知旅游者。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 62 条第 2 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 62 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art62P2]

@[legal_model] def art62P2Mapping : EnumerationMapping art62P2Scope :=
  art62P2Scope.mapSingleExplicit "在包价旅游合同履行中，遇有前款规定事项的，旅行社也应当告知旅游者。" [.art62P2]

@[legal_model] def art75P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 75) "1"
    "住宿经营者应当按照旅游服务合同的约定为团队旅游者提供住宿服务。住宿经营者未能按照旅游服务合同提供服务的，应当为旅游者提供不低于原定标准的住宿服务，因此增加的费用由住宿经营者承担；但由于不可抗力、政府因公共利益需要采取措施造成不能提供服务的，住宿经营者应当协助安排旅游者住宿。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 75 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 75 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art75P1]

@[legal_model] def art75P1Mapping : EnumerationMapping art75P1Scope :=
  art75P1Scope.mapSingleExplicit "住宿经营者应当按照旅游服务合同的约定为团队旅游者提供住宿服务。住宿经营者未能按照旅游服务合同提供服务的，应当为旅游者提供不低于原定标准的住宿服务，因此增加的费用由住宿经营者承担；但由于不可抗力、政府因公共利益需要采取措施造成不能提供服务的，住宿经营者应当协助安排旅游者住宿。" [.art75P1]

@[legal_model] def art77P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 77) "1"
    "国家建立旅游目的地安全风险提示制度。旅游目的地安全风险提示的级别划分和实施程序，由国务院旅游主管部门会同有关部门制定。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 77 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 77 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art77P1]

@[legal_model] def art77P1Mapping : EnumerationMapping art77P1Scope :=
  art77P1Scope.mapSingleExplicit "国家建立旅游目的地安全风险提示制度。旅游目的地安全风险提示的级别划分和实施程序，由国务院旅游主管部门会同有关部门制定。" [.art77P1]

@[legal_model] def art77P2Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 77) "2"
    "县级以上人民政府及其有关部门应当将旅游安全作为突发事件监测和评估的重要内容。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 77 条第 2 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 77 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art77P2]

@[legal_model] def art77P2Mapping : EnumerationMapping art77P2Scope :=
  art77P2Scope.mapSingleExplicit "县级以上人民政府及其有关部门应当将旅游安全作为突发事件监测和评估的重要内容。" [.art77P2]

@[legal_model] def art78P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 78) "1"
    "县级以上人民政府应当依法将旅游应急管理纳入政府应急管理体系，制定应急预案，建立旅游突发事件应对机制。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 78 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 78 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art78P1]

@[legal_model] def art78P1Mapping : EnumerationMapping art78P1Scope :=
  art78P1Scope.mapSingleExplicit "县级以上人民政府应当依法将旅游应急管理纳入政府应急管理体系，制定应急预案，建立旅游突发事件应对机制。" [.art78P1]

@[legal_model] def art78P2Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 78) "2"
    "突发事件发生后，当地人民政府及其有关部门和机构应当采取措施开展救援，并协助旅游者返回出发地或者旅游者指定的合理地点。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 78 条第 2 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 78 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art78P2]

@[legal_model] def art78P2Mapping : EnumerationMapping art78P2Scope :=
  art78P2Scope.mapSingleExplicit "突发事件发生后，当地人民政府及其有关部门和机构应当采取措施开展救援，并协助旅游者返回出发地或者旅游者指定的合理地点。" [.art78P2]

@[legal_model] def art79P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 79) "1"
    "旅游经营者应当严格执行安全生产管理和消防安全管理的法律、法规和国家标准、行业标准，具备相应的安全生产条件，制定旅游者安全保护制度和应急预案。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 79 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 79 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art79P1]

@[legal_model] def art79P1Mapping : EnumerationMapping art79P1Scope :=
  art79P1Scope.mapSingleExplicit "旅游经营者应当严格执行安全生产管理和消防安全管理的法律、法规和国家标准、行业标准，具备相应的安全生产条件，制定旅游者安全保护制度和应急预案。" [.art79P1]

@[legal_model] def art79P2Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 79) "2"
    "旅游经营者应当对直接为旅游者提供服务的从业人员开展经常性应急救助技能培训，对提供的产品和服务进行安全检验、监测和评估，采取必要措施防止危害发生。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 79 条第 2 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 79 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art79P2]

@[legal_model] def art79P2Mapping : EnumerationMapping art79P2Scope :=
  art79P2Scope.mapSingleExplicit "旅游经营者应当对直接为旅游者提供服务的从业人员开展经常性应急救助技能培训，对提供的产品和服务进行安全检验、监测和评估，采取必要措施防止危害发生。" [.art79P2]

@[legal_model] def art79P3Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 79) "3"
    "旅游经营者组织、接待老年人、未成年人、残疾人等旅游者，应当采取相应的安全保障措施。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 79 条第 3 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 79 条第 3 款原文映射，不替代个案事实认定或实体裁量。"
    [.art79P3]

@[legal_model] def art79P3Mapping : EnumerationMapping art79P3Scope :=
  art79P3Scope.mapSingleExplicit "旅游经营者组织、接待老年人、未成年人、残疾人等旅游者，应当采取相应的安全保障措施。" [.art79P3]

@[legal_model] def art80P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 80) "1"
    "旅游经营者应当就旅游活动中的下列事项，以明示的方式事先向旅游者作出说明或者警示：\n（一）正确使用相关设施、设备的方法；\n（二）必要的安全防范和应急措施；\n（三）未向旅游者开放的经营、服务场所和设施、设备；\n（四）不适宜参加相关活动的群体；\n（五）可能危及旅游者人身、财产安全的其他情形。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 80 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 80 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art80P1]

@[legal_model] def art80P1Mapping : EnumerationMapping art80P1Scope :=
  art80P1Scope.mapSingleExplicit "旅游经营者应当就旅游活动中的下列事项，以明示的方式事先向旅游者作出说明或者警示：\n（一）正确使用相关设施、设备的方法；\n（二）必要的安全防范和应急措施；\n（三）未向旅游者开放的经营、服务场所和设施、设备；\n（四）不适宜参加相关活动的群体；\n（五）可能危及旅游者人身、财产安全的其他情形。" [.art80P1]

@[legal_model] def art81P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 81) "1"
    "突发事件或者旅游安全事故发生后，旅游经营者应当立即采取必要的救助和处置措施，依法履行报告义务，并对旅游者作出妥善安排。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 81 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 81 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art81P1]

@[legal_model] def art81P1Mapping : EnumerationMapping art81P1Scope :=
  art81P1Scope.mapSingleExplicit "突发事件或者旅游安全事故发生后，旅游经营者应当立即采取必要的救助和处置措施，依法履行报告义务，并对旅游者作出妥善安排。" [.art81P1]

@[legal_model] def art82P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 82) "1"
    "旅游者在人身、财产安全遇有危险时，有权请求旅游经营者、当地政府和相关机构进行及时救助。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 82 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 82 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art82P1]

@[legal_model] def art82P1Mapping : EnumerationMapping art82P1Scope :=
  art82P1Scope.mapSingleExplicit "旅游者在人身、财产安全遇有危险时，有权请求旅游经营者、当地政府和相关机构进行及时救助。" [.art82P1]

@[legal_model] def art82P2Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 82) "2"
    "中国出境旅游者在境外陷于困境时，有权请求我国驻当地机构在其职责范围内给予协助和保护。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 82 条第 2 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 82 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art82P2]

@[legal_model] def art82P2Mapping : EnumerationMapping art82P2Scope :=
  art82P2Scope.mapSingleExplicit "中国出境旅游者在境外陷于困境时，有权请求我国驻当地机构在其职责范围内给予协助和保护。" [.art82P2]

@[legal_model] def art82P3Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 82) "3"
    "旅游者接受相关组织或者机构的救助后，应当支付应由个人承担的费用。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 82 条第 3 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 82 条第 3 款原文映射，不替代个案事实认定或实体裁量。"
    [.art82P3]

@[legal_model] def art82P3Mapping : EnumerationMapping art82P3Scope :=
  art82P3Scope.mapSingleExplicit "旅游者接受相关组织或者机构的救助后，应当支付应由个人承担的费用。" [.art82P3]

@[legal_model] def art87P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 87) "1"
    "对依法实施的监督检查，有关单位和个人应当配合，如实说明情况并提供文件、资料，不得拒绝、阻碍和隐瞒。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 87 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 87 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art87P1]

@[legal_model] def art87P1Mapping : EnumerationMapping art87P1Scope :=
  art87P1Scope.mapSingleExplicit "对依法实施的监督检查，有关单位和个人应当配合，如实说明情况并提供文件、资料，不得拒绝、阻碍和隐瞒。" [.art87P1]

@[legal_model] def art88P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 88) "1"
    "县级以上人民政府旅游主管部门和有关部门，在履行监督检查职责中或者在处理举报、投诉时，发现违反本法规定行为的，应当依法及时作出处理；对不属于本部门职责范围的事项，应当及时书面通知并移交有关部门查处。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 88 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 88 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art88P1]

@[legal_model] def art88P1Mapping : EnumerationMapping art88P1Scope :=
  art88P1Scope.mapSingleExplicit "县级以上人民政府旅游主管部门和有关部门，在履行监督检查职责中或者在处理举报、投诉时，发现违反本法规定行为的，应当依法及时作出处理；对不属于本部门职责范围的事项，应当及时书面通知并移交有关部门查处。" [.art88P1]

@[legal_model] def art91P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 91) "1"
    "县级以上人民政府应当指定或者设立统一的旅游投诉受理机构。受理机构接到投诉，应当及时进行处理或者移交有关部门处理，并告知投诉者。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 91 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 91 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art91P1]

@[legal_model] def art91P1Mapping : EnumerationMapping art91P1Scope :=
  art91P1Scope.mapSingleExplicit "县级以上人民政府应当指定或者设立统一的旅游投诉受理机构。受理机构接到投诉，应当及时进行处理或者移交有关部门处理，并告知投诉者。" [.art91P1]

@[legal_model] def art92P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 92) "1"
    "旅游者与旅游经营者发生纠纷，可以通过下列途径解决：\n（一）双方协商；\n（二）向消费者协会、旅游投诉受理机构或者有关调解组织申请调解；\n（三）根据与旅游经营者达成的仲裁协议提请仲裁机构仲裁；\n（四）向人民法院提起诉讼。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 92 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 92 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art92P1]

@[legal_model] def art92P1Mapping : EnumerationMapping art92P1Scope :=
  art92P1Scope.mapSingleExplicit "旅游者与旅游经营者发生纠纷，可以通过下列途径解决：\n（一）双方协商；\n（二）向消费者协会、旅游投诉受理机构或者有关调解组织申请调解；\n（三）根据与旅游经营者达成的仲裁协议提请仲裁机构仲裁；\n（四）向人民法院提起诉讼。" [.art92P1]

@[legal_model] def art93P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 93) "1"
    "消费者协会、旅游投诉受理机构和有关调解组织在双方自愿的基础上，依法对旅游者与旅游经营者之间的纠纷进行调解。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 93 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 93 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art93P1]

@[legal_model] def art93P1Mapping : EnumerationMapping art93P1Scope :=
  art93P1Scope.mapSingleExplicit "消费者协会、旅游投诉受理机构和有关调解组织在双方自愿的基础上，依法对旅游者与旅游经营者之间的纠纷进行调解。" [.art93P1]

@[legal_model] def art94P1Scope : LegalModel (List TourismSupplementClause) :=
  (CnLaw.Semantics.ScenicEntry.family.source .v2018 (.ordinary 94) "1"
    "旅游者与旅游经营者发生纠纷，旅游者一方人数众多并有共同请求的，可以推选代表人参加协商、调解、仲裁、诉讼活动。").literalModel
    "逐字绑定《中华人民共和国旅游法》第 94 条第 1 款官方成文规范内容。"
    "限《中华人民共和国旅游法》第 94 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art94P1]

@[legal_model] def art94P1Mapping : EnumerationMapping art94P1Scope :=
  art94P1Scope.mapSingleExplicit "旅游者与旅游经营者发生纠纷，旅游者一方人数众多并有共同请求的，可以推选代表人参加协商、调解、仲裁、诉讼活动。" [.art94P1]

end CnLaw.Semantics.Economic.Tourism.NormVerifySupplement
