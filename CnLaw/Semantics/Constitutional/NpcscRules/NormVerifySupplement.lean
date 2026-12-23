import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitutional.NpcscRules.Proceedings

/-!
# 中华人民共和国全国人民代表大会常务委员会议事规则（cn_02_012，版别 `2022-06-24`）逐条原文词项映射补充

本模块沿用 `NpcscRules.family` 登记的集中版别家族，为《中华人民共和国全国人民代表大会常务委员会议事规则》第 19,30,35,40,41,42 条提供逐款精确原文 `LegalModel` 与 `EnumerationMapping` 绑定，
覆盖官方成文全部实质字符，满足 `NormVerify` 整条原文映射核验要求。
-/

namespace CnLaw.Semantics.Constitutional.NpcscRules.NormVerifySupplement

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 《中华人民共和国全国人民代表大会常务委员会议事规则》逐款原文词项构造子（限定于 `cn_02_012` 版别 `2022-06-24` 作用域）。 -/
@[legal_model, legal_non_action] inductive NpcscRulesSupplementClause where
  | art19P1
  | art19P2
  | art19P3
  | art30P1
  | art35P1
  | art35P2
  | art35P3
  | art40P1
  | art41P1
  | art42P1
  | art42P2
  | art42P3
  deriving DecidableEq, Repr

@[legal_model] def art19P1Scope : LegalModel (List NpcscRulesSupplementClause) :=
  (CnLaw.Semantics.NpcscRules.family.source .amended2022 (.ordinary 19) "1"
    "提请常务委员会会议审议的议案，应当在会议召开十日前提交常务委员会。").literalModel
    "逐字绑定《中华人民共和国全国人民代表大会常务委员会议事规则》第 19 条第 1 款官方成文规范内容。"
    "限《中华人民共和国全国人民代表大会常务委员会议事规则》第 19 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art19P1]

@[legal_model] def art19P1Mapping : EnumerationMapping art19P1Scope :=
  art19P1Scope.mapSingleExplicit "提请常务委员会会议审议的议案，应当在会议召开十日前提交常务委员会。" [.art19P1]

@[legal_model] def art19P2Scope : LegalModel (List NpcscRulesSupplementClause) :=
  (CnLaw.Semantics.NpcscRules.family.source .amended2022 (.ordinary 19) "2"
    "临时召集的常务委员会会议不适用前款规定。").literalModel
    "逐字绑定《中华人民共和国全国人民代表大会常务委员会议事规则》第 19 条第 2 款官方成文规范内容。"
    "限《中华人民共和国全国人民代表大会常务委员会议事规则》第 19 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art19P2]

@[legal_model] def art19P2Mapping : EnumerationMapping art19P2Scope :=
  art19P2Scope.mapSingleExplicit "临时召集的常务委员会会议不适用前款规定。" [.art19P2]

@[legal_model] def art19P3Scope : LegalModel (List NpcscRulesSupplementClause) :=
  (CnLaw.Semantics.NpcscRules.family.source .amended2022 (.ordinary 19) "3"
    "向常务委员会提出议案，应当同时提出议案文本和说明。").literalModel
    "逐字绑定《中华人民共和国全国人民代表大会常务委员会议事规则》第 19 条第 3 款官方成文规范内容。"
    "限《中华人民共和国全国人民代表大会常务委员会议事规则》第 19 条第 3 款原文映射，不替代个案事实认定或实体裁量。"
    [.art19P3]

@[legal_model] def art19P3Mapping : EnumerationMapping art19P3Scope :=
  art19P3Scope.mapSingleExplicit "向常务委员会提出议案，应当同时提出议案文本和说明。" [.art19P3]

@[legal_model] def art30P1Scope : LegalModel (List NpcscRulesSupplementClause) :=
  (CnLaw.Semantics.NpcscRules.family.source .amended2022 (.ordinary 30) "1"
    "列入常务委员会会议议程的议案，在交付表决前，提案人要求撤回的，经委员长会议同意，对该议案的审议即行终止。").literalModel
    "逐字绑定《中华人民共和国全国人民代表大会常务委员会议事规则》第 30 条第 1 款官方成文规范内容。"
    "限《中华人民共和国全国人民代表大会常务委员会议事规则》第 30 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art30P1]

@[legal_model] def art30P1Mapping : EnumerationMapping art30P1Scope :=
  art30P1Scope.mapSingleExplicit "列入常务委员会会议议程的议案，在交付表决前，提案人要求撤回的，经委员长会议同意，对该议案的审议即行终止。" [.art30P1]

@[legal_model] def art35P1Scope : LegalModel (List NpcscRulesSupplementClause) :=
  (CnLaw.Semantics.NpcscRules.family.source .amended2022 (.ordinary 35) "1"
    "常务委员会组成人员对各项报告的审议意见交由有关机关研究处理。有关机关应当将研究处理情况向常务委员会提出书面报告。").literalModel
    "逐字绑定《中华人民共和国全国人民代表大会常务委员会议事规则》第 35 条第 1 款官方成文规范内容。"
    "限《中华人民共和国全国人民代表大会常务委员会议事规则》第 35 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art35P1]

@[legal_model] def art35P1Mapping : EnumerationMapping art35P1Scope :=
  art35P1Scope.mapSingleExplicit "常务委员会组成人员对各项报告的审议意见交由有关机关研究处理。有关机关应当将研究处理情况向常务委员会提出书面报告。" [.art35P1]

@[legal_model] def art35P2Scope : LegalModel (List NpcscRulesSupplementClause) :=
  (CnLaw.Semantics.NpcscRules.family.source .amended2022 (.ordinary 35) "2"
    "常务委员会认为必要的时候，可以对有关报告作出决议。有关机关应当在决议规定的期限内，将执行决议的情况向常务委员会报告。").literalModel
    "逐字绑定《中华人民共和国全国人民代表大会常务委员会议事规则》第 35 条第 2 款官方成文规范内容。"
    "限《中华人民共和国全国人民代表大会常务委员会议事规则》第 35 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art35P2]

@[legal_model] def art35P2Mapping : EnumerationMapping art35P2Scope :=
  art35P2Scope.mapSingleExplicit "常务委员会认为必要的时候，可以对有关报告作出决议。有关机关应当在决议规定的期限内，将执行决议的情况向常务委员会报告。" [.art35P2]

@[legal_model] def art35P3Scope : LegalModel (List NpcscRulesSupplementClause) :=
  (CnLaw.Semantics.NpcscRules.family.source .amended2022 (.ordinary 35) "3"
    "委员长会议可以根据工作报告中的建议、常务委员会组成人员的审议意见，提出有关法律问题或者重大问题的决定的议案，提请常务委员会审议，必要时由常务委员会提请全国人民代表大会审议。").literalModel
    "逐字绑定《中华人民共和国全国人民代表大会常务委员会议事规则》第 35 条第 3 款官方成文规范内容。"
    "限《中华人民共和国全国人民代表大会常务委员会议事规则》第 35 条第 3 款原文映射，不替代个案事实认定或实体裁量。"
    [.art35P3]

@[legal_model] def art35P3Mapping : EnumerationMapping art35P3Scope :=
  art35P3Scope.mapSingleExplicit "委员长会议可以根据工作报告中的建议、常务委员会组成人员的审议意见，提出有关法律问题或者重大问题的决定的议案，提请常务委员会审议，必要时由常务委员会提请全国人民代表大会审议。" [.art35P3]

@[legal_model] def art40P1Scope : LegalModel (List NpcscRulesSupplementClause) :=
  (CnLaw.Semantics.NpcscRules.family.source .amended2022 (.ordinary 40) "1"
    "质询案必须写明质询对象、质询的问题和内容。").literalModel
    "逐字绑定《中华人民共和国全国人民代表大会常务委员会议事规则》第 40 条第 1 款官方成文规范内容。"
    "限《中华人民共和国全国人民代表大会常务委员会议事规则》第 40 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art40P1]

@[legal_model] def art40P1Mapping : EnumerationMapping art40P1Scope :=
  art40P1Scope.mapSingleExplicit "质询案必须写明质询对象、质询的问题和内容。" [.art40P1]

@[legal_model] def art41P1Scope : LegalModel (List NpcscRulesSupplementClause) :=
  (CnLaw.Semantics.NpcscRules.family.source .amended2022 (.ordinary 41) "1"
    "质询案由委员长会议决定交由有关的专门委员会审议或者提请常务委员会会议审议。").literalModel
    "逐字绑定《中华人民共和国全国人民代表大会常务委员会议事规则》第 41 条第 1 款官方成文规范内容。"
    "限《中华人民共和国全国人民代表大会常务委员会议事规则》第 41 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art41P1]

@[legal_model] def art41P1Mapping : EnumerationMapping art41P1Scope :=
  art41P1Scope.mapSingleExplicit "质询案由委员长会议决定交由有关的专门委员会审议或者提请常务委员会会议审议。" [.art41P1]

@[legal_model] def art42P1Scope : LegalModel (List NpcscRulesSupplementClause) :=
  (CnLaw.Semantics.NpcscRules.family.source .amended2022 (.ordinary 42) "1"
    "质询案由委员长会议决定，由受质询机关的负责人在常务委员会会议上或者有关的专门委员会会议上口头答复，或者由受质询机关书面答复。在专门委员会会议上答复的，专门委员会应当向常务委员会或者委员长会议提出报告。").literalModel
    "逐字绑定《中华人民共和国全国人民代表大会常务委员会议事规则》第 42 条第 1 款官方成文规范内容。"
    "限《中华人民共和国全国人民代表大会常务委员会议事规则》第 42 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art42P1]

@[legal_model] def art42P1Mapping : EnumerationMapping art42P1Scope :=
  art42P1Scope.mapSingleExplicit "质询案由委员长会议决定，由受质询机关的负责人在常务委员会会议上或者有关的专门委员会会议上口头答复，或者由受质询机关书面答复。在专门委员会会议上答复的，专门委员会应当向常务委员会或者委员长会议提出报告。" [.art42P1]

@[legal_model] def art42P2Scope : LegalModel (List NpcscRulesSupplementClause) :=
  (CnLaw.Semantics.NpcscRules.family.source .amended2022 (.ordinary 42) "2"
    "质询案以书面答复的，应当由被质询机关负责人签署，并印发常务委员会组成人员和有关的专门委员会。").literalModel
    "逐字绑定《中华人民共和国全国人民代表大会常务委员会议事规则》第 42 条第 2 款官方成文规范内容。"
    "限《中华人民共和国全国人民代表大会常务委员会议事规则》第 42 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art42P2]

@[legal_model] def art42P2Mapping : EnumerationMapping art42P2Scope :=
  art42P2Scope.mapSingleExplicit "质询案以书面答复的，应当由被质询机关负责人签署，并印发常务委员会组成人员和有关的专门委员会。" [.art42P2]

@[legal_model] def art42P3Scope : LegalModel (List NpcscRulesSupplementClause) :=
  (CnLaw.Semantics.NpcscRules.family.source .amended2022 (.ordinary 42) "3"
    "专门委员会审议质询案的时候，提质询案的常务委员会组成人员可以出席会议，发表意见。").literalModel
    "逐字绑定《中华人民共和国全国人民代表大会常务委员会议事规则》第 42 条第 3 款官方成文规范内容。"
    "限《中华人民共和国全国人民代表大会常务委员会议事规则》第 42 条第 3 款原文映射，不替代个案事实认定或实体裁量。"
    [.art42P3]

@[legal_model] def art42P3Mapping : EnumerationMapping art42P3Scope :=
  art42P3Scope.mapSingleExplicit "专门委员会审议质询案的时候，提质询案的常务委员会组成人员可以出席会议，发表意见。" [.art42P3]

end CnLaw.Semantics.Constitutional.NpcscRules.NormVerifySupplement
