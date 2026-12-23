import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Social.EmploymentPromotion.EqualRecruitment

/-!
# 中华人民共和国就业促进法（cn_06_019，版别 `2015-04-24`）逐条原文词项映射补充

本模块为《中华人民共和国就业促进法》第 26,28,30,48,49,50,51 条提供逐款精确原文 `LegalModel` 与 `EnumerationMapping` 绑定，
覆盖官方成文全部实质字符，满足 `NormVerify` 整条原文映射核验要求。
-/

namespace CnLaw.Semantics.Social.EmploymentPromotion.NormVerifySupplement

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 《中华人民共和国就业促进法》逐款原文词项构造子（限定于 `cn_06_019` 版别 `2015-04-24` 作用域）。 -/
@[legal_model, legal_non_action] inductive EmploymentPromotionSupplementClause where
  | art26P1
  | art28P1
  | art28P2
  | art30P1
  | art48P1
  | art49P1
  | art50P1
  | art51P1
  deriving DecidableEq, Repr

@[legal_model] def art26P1Scope : LegalModel (List EmploymentPromotionSupplementClause) :=
  (CnLaw.Semantics.EqualRecruitment.family.source .v2015 (.ordinary 26) "1"
    "用人单位招用人员、职业中介机构从事职业中介活动，应当向劳动者提供平等的就业机会和公平的就业条件，不得实施就业歧视。").literalModel
    "逐字绑定《中华人民共和国就业促进法》第 26 条第 1 款官方成文规范内容。"
    "限《中华人民共和国就业促进法》第 26 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art26P1]

@[legal_model] def art26P1Mapping : EnumerationMapping art26P1Scope :=
  art26P1Scope.mapSingleExplicit "用人单位招用人员、职业中介机构从事职业中介活动，应当向劳动者提供平等的就业机会和公平的就业条件，不得实施就业歧视。" [.art26P1]

@[legal_model] def art28P1Scope : LegalModel (List EmploymentPromotionSupplementClause) :=
  (CnLaw.Semantics.EqualRecruitment.family.source .v2015 (.ordinary 28) "1"
    "各民族劳动者享有平等的劳动权利。").literalModel
    "逐字绑定《中华人民共和国就业促进法》第 28 条第 1 款官方成文规范内容。"
    "限《中华人民共和国就业促进法》第 28 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art28P1]

@[legal_model] def art28P1Mapping : EnumerationMapping art28P1Scope :=
  art28P1Scope.mapSingleExplicit "各民族劳动者享有平等的劳动权利。" [.art28P1]

@[legal_model] def art28P2Scope : LegalModel (List EmploymentPromotionSupplementClause) :=
  (CnLaw.Semantics.EqualRecruitment.family.source .v2015 (.ordinary 28) "2"
    "用人单位招用人员，应当依法对少数民族劳动者给予适当照顾。").literalModel
    "逐字绑定《中华人民共和国就业促进法》第 28 条第 2 款官方成文规范内容。"
    "限《中华人民共和国就业促进法》第 28 条第 2 款原文映射，不替代个案事实认定或实体裁量。"
    [.art28P2]

@[legal_model] def art28P2Mapping : EnumerationMapping art28P2Scope :=
  art28P2Scope.mapSingleExplicit "用人单位招用人员，应当依法对少数民族劳动者给予适当照顾。" [.art28P2]

@[legal_model] def art30P1Scope : LegalModel (List EmploymentPromotionSupplementClause) :=
  (CnLaw.Semantics.EqualRecruitment.family.source .v2015 (.ordinary 30) "1"
    "用人单位招用人员，不得以是传染病病原携带者为由拒绝录用。但是，经医学鉴定传染病病原携带者在治愈前或者排除传染嫌疑前，不得从事法律、行政法规和国务院卫生行政部门规定禁止从事的易使传染病扩散的工作。").literalModel
    "逐字绑定《中华人民共和国就业促进法》第 30 条第 1 款官方成文规范内容。"
    "限《中华人民共和国就业促进法》第 30 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art30P1]

@[legal_model] def art30P1Mapping : EnumerationMapping art30P1Scope :=
  art30P1Scope.mapSingleExplicit "用人单位招用人员，不得以是传染病病原携带者为由拒绝录用。但是，经医学鉴定传染病病原携带者在治愈前或者排除传染嫌疑前，不得从事法律、行政法规和国务院卫生行政部门规定禁止从事的易使传染病扩散的工作。" [.art30P1]

@[legal_model] def art48P1Scope : LegalModel (List EmploymentPromotionSupplementClause) :=
  (CnLaw.Semantics.EqualRecruitment.family.source .v2015 (.ordinary 48) "1"
    "国家采取措施建立健全劳动预备制度，县级以上地方人民政府对有就业要求的初高中毕业生实行一定期限的职业教育和培训，使其取得相应的职业资格或者掌握一定的职业技能。").literalModel
    "逐字绑定《中华人民共和国就业促进法》第 48 条第 1 款官方成文规范内容。"
    "限《中华人民共和国就业促进法》第 48 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art48P1]

@[legal_model] def art48P1Mapping : EnumerationMapping art48P1Scope :=
  art48P1Scope.mapSingleExplicit "国家采取措施建立健全劳动预备制度，县级以上地方人民政府对有就业要求的初高中毕业生实行一定期限的职业教育和培训，使其取得相应的职业资格或者掌握一定的职业技能。" [.art48P1]

@[legal_model] def art49P1Scope : LegalModel (List EmploymentPromotionSupplementClause) :=
  (CnLaw.Semantics.EqualRecruitment.family.source .v2015 (.ordinary 49) "1"
    "地方各级人民政府鼓励和支持开展就业培训，帮助失业人员提高职业技能，增强其就业能力和创业能力。失业人员参加就业培训的，按照有关规定享受政府培训补贴。").literalModel
    "逐字绑定《中华人民共和国就业促进法》第 49 条第 1 款官方成文规范内容。"
    "限《中华人民共和国就业促进法》第 49 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art49P1]

@[legal_model] def art49P1Mapping : EnumerationMapping art49P1Scope :=
  art49P1Scope.mapSingleExplicit "地方各级人民政府鼓励和支持开展就业培训，帮助失业人员提高职业技能，增强其就业能力和创业能力。失业人员参加就业培训的，按照有关规定享受政府培训补贴。" [.art49P1]

@[legal_model] def art50P1Scope : LegalModel (List EmploymentPromotionSupplementClause) :=
  (CnLaw.Semantics.EqualRecruitment.family.source .v2015 (.ordinary 50) "1"
    "地方各级人民政府采取有效措施，组织和引导进城就业的农村劳动者参加技能培训，鼓励各类培训机构为进城就业的农村劳动者提供技能培训，增强其就业能力和创业能力。").literalModel
    "逐字绑定《中华人民共和国就业促进法》第 50 条第 1 款官方成文规范内容。"
    "限《中华人民共和国就业促进法》第 50 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art50P1]

@[legal_model] def art50P1Mapping : EnumerationMapping art50P1Scope :=
  art50P1Scope.mapSingleExplicit "地方各级人民政府采取有效措施，组织和引导进城就业的农村劳动者参加技能培训，鼓励各类培训机构为进城就业的农村劳动者提供技能培训，增强其就业能力和创业能力。" [.art50P1]

@[legal_model] def art51P1Scope : LegalModel (List EmploymentPromotionSupplementClause) :=
  (CnLaw.Semantics.EqualRecruitment.family.source .v2015 (.ordinary 51) "1"
    "国家对从事涉及公共安全、人身健康、生命财产安全等特殊工种的劳动者，实行职业资格证书制度，具体办法由国务院规定。").literalModel
    "逐字绑定《中华人民共和国就业促进法》第 51 条第 1 款官方成文规范内容。"
    "限《中华人民共和国就业促进法》第 51 条第 1 款原文映射，不替代个案事实认定或实体裁量。"
    [.art51P1]

@[legal_model] def art51P1Mapping : EnumerationMapping art51P1Scope :=
  art51P1Scope.mapSingleExplicit "国家对从事涉及公共安全、人身健康、生命财产安全等特殊工种的劳动者，实行职业资格证书制度，具体办法由国务院规定。" [.art51P1]

end CnLaw.Semantics.Social.EmploymentPromotion.NormVerifySupplement
