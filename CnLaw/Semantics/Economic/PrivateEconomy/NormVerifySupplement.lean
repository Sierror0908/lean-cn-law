import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
# 中华人民共和国民营经济促进法（cn_05_068，版别 `2025-04-30`）逐条原文词项映射补充

本模块为《中华人民共和国民营经济促进法》第 50,51,52,54,60,72 条提供逐款精确原文 `LegalModel` 与 `EnumerationMapping` 绑定，
覆盖官方成文全部实质字符，满足 `NormVerify` 整条原文映射核验要求。
-/

namespace CnLaw.Semantics.Economic.PrivateEconomy.NormVerifySupplement

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 《中华人民共和国民营经济促进法》逐款原文词项构造子（限定于 `cn_05_068` 版别 `2025-04-30` 作用域）。 -/
@[legal_model, legal_non_action] inductive PrivateEconomySupplementClause where
  | art50P1
  | art51P1
  | art52P1
  | art52P2
  | art54P1
  | art54P2
  | art60P1
  | art72P1
  | art72P2
  deriving DecidableEq, Repr

@[legal_model] def art50P1Scope : LegalModel (List PrivateEconomySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_068", "2025-04-30"⟩ (.ordinary 50) "1"
    "行政机关坚持依法行政。行政机关开展执法活动应当避免或者尽量减少对民营经济组织正常生产经营活动的影响，并对其合理、合法诉求及时响应、处置。").literalModel
    "逐字绑定《中华人民共和国民营经济促进法》第 50 条第 1 款官方成文规范内容。"
    "限《中华人民共和国民营经济促进法》第 50 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art50P1]

@[legal_model] def art50P1Mapping : EnumerationMapping art50P1Scope :=
  art50P1Scope.mapSingleExplicit "行政机关坚持依法行政。行政机关开展执法活动应当避免或者尽量减少对民营经济组织正常生产经营活动的影响，并对其合理、合法诉求及时响应、处置。" [.art50P1]

@[legal_model] def art51P1Scope : LegalModel (List PrivateEconomySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_068", "2025-04-30"⟩ (.ordinary 51) "1"
    "对民营经济组织及其经营者违法行为的行政处罚应当按照与其他经济组织及其经营者同等原则实施。对违法行为依法需要实施行政处罚或者采取其他措施的，应当与违法行为的事实、性质、情节以及社会危害程度相当。违法行为具有《中华人民共和国行政处罚法》规定的从轻、减轻或者不予处罚情形的，依照其规定从轻、减轻或者不予处罚。").literalModel
    "逐字绑定《中华人民共和国民营经济促进法》第 51 条第 1 款官方成文规范内容。"
    "限《中华人民共和国民营经济促进法》第 51 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art51P1]

@[legal_model] def art51P1Mapping : EnumerationMapping art51P1Scope :=
  art51P1Scope.mapSingleExplicit "对民营经济组织及其经营者违法行为的行政处罚应当按照与其他经济组织及其经营者同等原则实施。对违法行为依法需要实施行政处罚或者采取其他措施的，应当与违法行为的事实、性质、情节以及社会危害程度相当。违法行为具有《中华人民共和国行政处罚法》规定的从轻、减轻或者不予处罚情形的，依照其规定从轻、减轻或者不予处罚。" [.art51P1]

@[legal_model] def art52P1Scope : LegalModel (List PrivateEconomySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_068", "2025-04-30"⟩ (.ordinary 52) "1"
    "各级人民政府及其有关部门推动监管信息共享互认，根据民营经济组织的信用状况实施分级分类监管，提升监管效能。").literalModel
    "逐字绑定《中华人民共和国民营经济促进法》第 52 条第 1 款官方成文规范内容。"
    "限《中华人民共和国民营经济促进法》第 52 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art52P1]

@[legal_model] def art52P1Mapping : EnumerationMapping art52P1Scope :=
  art52P1Scope.mapSingleExplicit "各级人民政府及其有关部门推动监管信息共享互认，根据民营经济组织的信用状况实施分级分类监管，提升监管效能。" [.art52P1]

@[legal_model] def art52P2Scope : LegalModel (List PrivateEconomySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_068", "2025-04-30"⟩ (.ordinary 52) "2"
    "除直接涉及公共安全和人民群众生命健康等特殊行业、重点领域依法依规实行全覆盖的重点监管外，市场监管领域相关部门的行政检查应当通过随机抽取检查对象、随机选派执法检查人员的方式进行，抽查事项及查处结果及时向社会公开。针对同一检查对象的多个检查事项，应当尽可能合并或者纳入跨部门联合检查范围。").literalModel
    "逐字绑定《中华人民共和国民营经济促进法》第 52 条第 2 款官方成文规范内容。"
    "限《中华人民共和国民营经济促进法》第 52 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art52P2]

@[legal_model] def art52P2Mapping : EnumerationMapping art52P2Scope :=
  art52P2Scope.mapSingleExplicit "除直接涉及公共安全和人民群众生命健康等特殊行业、重点领域依法依规实行全覆盖的重点监管外，市场监管领域相关部门的行政检查应当通过随机抽取检查对象、随机选派执法检查人员的方式进行，抽查事项及查处结果及时向社会公开。针对同一检查对象的多个检查事项，应当尽可能合并或者纳入跨部门联合检查范围。" [.art52P2]

@[legal_model] def art54P1Scope : LegalModel (List PrivateEconomySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_068", "2025-04-30"⟩ (.ordinary 54) "1"
    "健全失信惩戒和信用修复制度。实施失信惩戒，应当依照法律、法规和有关规定，并根据失信行为的事实、性质、轻重程度等采取适度的惩戒措施。").literalModel
    "逐字绑定《中华人民共和国民营经济促进法》第 54 条第 1 款官方成文规范内容。"
    "限《中华人民共和国民营经济促进法》第 54 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art54P1]

@[legal_model] def art54P1Mapping : EnumerationMapping art54P1Scope :=
  art54P1Scope.mapSingleExplicit "健全失信惩戒和信用修复制度。实施失信惩戒，应当依照法律、法规和有关规定，并根据失信行为的事实、性质、轻重程度等采取适度的惩戒措施。" [.art54P1]

@[legal_model] def art54P2Scope : LegalModel (List PrivateEconomySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_068", "2025-04-30"⟩ (.ordinary 54) "2"
    "民营经济组织及其经营者纠正失信行为、消除不良影响、符合信用修复条件的，可以提出信用修复申请。有关国家机关应当依法及时解除惩戒措施，移除或者终止失信信息公示，并在相关公共信用信息平台实现协同修复。").literalModel
    "逐字绑定《中华人民共和国民营经济促进法》第 54 条第 2 款官方成文规范内容。"
    "限《中华人民共和国民营经济促进法》第 54 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art54P2]

@[legal_model] def art54P2Mapping : EnumerationMapping art54P2Scope :=
  art54P2Scope.mapSingleExplicit "民营经济组织及其经营者纠正失信行为、消除不良影响、符合信用修复条件的，可以提出信用修复申请。有关国家机关应当依法及时解除惩戒措施，移除或者终止失信信息公示，并在相关公共信用信息平台实现协同修复。" [.art54P2]

@[legal_model] def art60P1Scope : LegalModel (List PrivateEconomySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_068", "2025-04-30"⟩ (.ordinary 60) "1"
    "国家机关及其工作人员依法开展调查或者要求协助调查，应当避免或者尽量减少对正常生产经营活动产生影响。实施限制人身自由的强制措施，应当严格依照法定权限、条件和程序进行。").literalModel
    "逐字绑定《中华人民共和国民营经济促进法》第 60 条第 1 款官方成文规范内容。"
    "限《中华人民共和国民营经济促进法》第 60 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art60P1]

@[legal_model] def art60P1Mapping : EnumerationMapping art60P1Scope :=
  art60P1Scope.mapSingleExplicit "国家机关及其工作人员依法开展调查或者要求协助调查，应当避免或者尽量减少对正常生产经营活动产生影响。实施限制人身自由的强制措施，应当严格依照法定权限、条件和程序进行。" [.art60P1]

@[legal_model] def art72P1Scope : LegalModel (List PrivateEconomySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_068", "2025-04-30"⟩ (.ordinary 72) "1"
    "违反法律规定实施征收、征用或者查封、扣押、冻结等措施的，由有权机关责令改正，造成损失的，依法予以赔偿；造成不良后果或者影响的，对负有责任的领导人员和直接责任人员依法给予处分。").literalModel
    "逐字绑定《中华人民共和国民营经济促进法》第 72 条第 1 款官方成文规范内容。"
    "限《中华人民共和国民营经济促进法》第 72 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art72P1]

@[legal_model] def art72P1Mapping : EnumerationMapping art72P1Scope :=
  art72P1Scope.mapSingleExplicit "违反法律规定实施征收、征用或者查封、扣押、冻结等措施的，由有权机关责令改正，造成损失的，依法予以赔偿；造成不良后果或者影响的，对负有责任的领导人员和直接责任人员依法给予处分。" [.art72P1]

@[legal_model] def art72P2Scope : LegalModel (List PrivateEconomySupplementClause) :=
  (SourceText.inEdition ⟨"cn_05_068", "2025-04-30"⟩ (.ordinary 72) "2"
    "违反法律规定实施异地执法的，由有权机关责令改正，造成不良后果或者影响的，对负有责任的领导人员和直接责任人员依法给予处分。").literalModel
    "逐字绑定《中华人民共和国民营经济促进法》第 72 条第 2 款官方成文规范内容。"
    "限《中华人民共和国民营经济促进法》第 72 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art72P2]

@[legal_model] def art72P2Mapping : EnumerationMapping art72P2Scope :=
  art72P2Scope.mapSingleExplicit "违反法律规定实施异地执法的，由有权机关责令改正，造成不良后果或者影响的，对负有责任的领导人员和直接责任人员依法给予处分。" [.art72P2]

end CnLaw.Semantics.Economic.PrivateEconomy.NormVerifySupplement
