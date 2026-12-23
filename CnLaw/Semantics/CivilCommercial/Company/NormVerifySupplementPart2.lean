import CnLaw.Kernel.LawSource
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
# 《中华人民共和国公司法》（2023 年修订）第 2 部分逐条原文—规则机器核验（NormVerify）完整原文映射

本模块为《中华人民共和国公司法》（`cn_03_007`，版别 `2023-12-29`，2024 年 7 月 1 日施行）本专题覆盖的 130 条条文
提供按款逐字对齐仓内固定原文（`corpus/company_law.md`）的 `EnumerationMapping` 映射，配合各章实质规则模型通过
`build_norm_verify.py --required-base --require-complete-base` 全文覆盖门禁。
-/

namespace CnLaw.Semantics.CivilCommercial.Company.NormVerifySupplementPart2

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 第 2 部分逐款完整原文映射承载项（非动作类型）。 -/
@[legal_model, legal_non_action] inductive NormVerifyPart2Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvP2Art134P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 134) "1" "本法所称上市公司，是指其股票在证券交易所上市交易的股份有限公司。")
    "公司法第 134 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 134 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art134P1Mapping : LegalModel.EnumerationMapping nvP2Art134P1Scope :=
  nvP2Art134P1Scope.mapSingleExplicit "本法所称上市公司，是指其股票在证券交易所上市交易的股份有限公司。" [.clause]

@[legal_model] def nvP2Art135P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 135) "1" "上市公司在一年内购买、出售重大资产或者向他人提供担保的金额超过公司资产总额百分之三十的，应当由股东会作出决议，并经出席会议的股东所持表决权的三分之二以上通过。")
    "公司法第 135 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 135 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art135P1Mapping : LegalModel.EnumerationMapping nvP2Art135P1Scope :=
  nvP2Art135P1Scope.mapSingleExplicit "上市公司在一年内购买、出售重大资产或者向他人提供担保的金额超过公司资产总额百分之三十的，应当由股东会作出决议，并经出席会议的股东所持表决权的三分之二以上通过。" [.clause]

@[legal_model] def nvP2Art136P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 136) "1" "上市公司设独立董事，具体管理办法由国务院证券监督管理机构规定。")
    "公司法第 136 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 136 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art136P1Mapping : LegalModel.EnumerationMapping nvP2Art136P1Scope :=
  nvP2Art136P1Scope.mapSingleExplicit "上市公司设独立董事，具体管理办法由国务院证券监督管理机构规定。" [.clause]

@[legal_model] def nvP2Art136P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 136) "2" "上市公司的公司章程除载明本法第九十五条规定的事项外，还应当依照法律、行政法规的规定载明董事会专门委员会的组成、职权以及董事、监事、高级管理人员薪酬考核机制等事项。")
    "公司法第 136 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 136 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art136P2Mapping : LegalModel.EnumerationMapping nvP2Art136P2Scope :=
  nvP2Art136P2Scope.mapSingleExplicit "上市公司的公司章程除载明本法第九十五条规定的事项外，还应当依照法律、行政法规的规定载明董事会专门委员会的组成、职权以及董事、监事、高级管理人员薪酬考核机制等事项。" [.clause]

@[legal_model] def nvP2Art137P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 137) "1" "上市公司在董事会中设置审计委员会的，董事会对下列事项作出决议前应当经审计委员会全体成员过半数通过：\n（一）聘用、解聘承办公司审计业务的会计师事务所；\n（二）聘任、解聘财务负责人；\n（三）披露财务会计报告；\n（四）国务院证券监督管理机构规定的其他事项。")
    "公司法第 137 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 137 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art137P1Mapping : LegalModel.EnumerationMapping nvP2Art137P1Scope :=
  nvP2Art137P1Scope.mapSingleExplicit "上市公司在董事会中设置审计委员会的，董事会对下列事项作出决议前应当经审计委员会全体成员过半数通过：\n（一）聘用、解聘承办公司审计业务的会计师事务所；\n（二）聘任、解聘财务负责人；\n（三）披露财务会计报告；\n（四）国务院证券监督管理机构规定的其他事项。" [.clause]

@[legal_model] def nvP2Art138P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 138) "1" "上市公司设董事会秘书，负责公司股东会和董事会会议的筹备、文件保管以及公司股东资料的管理，办理信息披露事务等事宜。")
    "公司法第 138 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 138 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art138P1Mapping : LegalModel.EnumerationMapping nvP2Art138P1Scope :=
  nvP2Art138P1Scope.mapSingleExplicit "上市公司设董事会秘书，负责公司股东会和董事会会议的筹备、文件保管以及公司股东资料的管理，办理信息披露事务等事宜。" [.clause]

@[legal_model] def nvP2Art139P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 139) "1" "上市公司董事与董事会会议决议事项所涉及的企业或者个人有关联关系的，该董事应当及时向董事会书面报告。有关联关系的董事不得对该项决议行使表决权，也不得代理其他董事行使表决权。该董事会会议由过半数的无关联关系董事出席即可举行，董事会会议所作决议须经无关联关系董事过半数通过。出席董事会会议的无关联关系董事人数不足三人的，应当将该事项提交上市公司股东会审议。")
    "公司法第 139 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 139 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art139P1Mapping : LegalModel.EnumerationMapping nvP2Art139P1Scope :=
  nvP2Art139P1Scope.mapSingleExplicit "上市公司董事与董事会会议决议事项所涉及的企业或者个人有关联关系的，该董事应当及时向董事会书面报告。有关联关系的董事不得对该项决议行使表决权，也不得代理其他董事行使表决权。该董事会会议由过半数的无关联关系董事出席即可举行，董事会会议所作决议须经无关联关系董事过半数通过。出席董事会会议的无关联关系董事人数不足三人的，应当将该事项提交上市公司股东会审议。" [.clause]

@[legal_model] def nvP2Art140P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 140) "1" "上市公司应当依法披露股东、实际控制人的信息，相关信息应当真实、准确、完整。")
    "公司法第 140 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 140 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art140P1Mapping : LegalModel.EnumerationMapping nvP2Art140P1Scope :=
  nvP2Art140P1Scope.mapSingleExplicit "上市公司应当依法披露股东、实际控制人的信息，相关信息应当真实、准确、完整。" [.clause]

@[legal_model] def nvP2Art140P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 140) "2" "禁止违反法律、行政法规的规定代持上市公司股票。")
    "公司法第 140 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 140 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art140P2Mapping : LegalModel.EnumerationMapping nvP2Art140P2Scope :=
  nvP2Art140P2Scope.mapSingleExplicit "禁止违反法律、行政法规的规定代持上市公司股票。" [.clause]

@[legal_model] def nvP2Art141P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 141) "1" "上市公司控股子公司不得取得该上市公司的股份。")
    "公司法第 141 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 141 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art141P1Mapping : LegalModel.EnumerationMapping nvP2Art141P1Scope :=
  nvP2Art141P1Scope.mapSingleExplicit "上市公司控股子公司不得取得该上市公司的股份。" [.clause]

@[legal_model] def nvP2Art141P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 141) "2" "上市公司控股子公司因公司合并、质权行使等原因持有上市公司股份的，不得行使所持股份对应的表决权，并应当及时处分相关上市公司股份。")
    "公司法第 141 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 141 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art141P2Mapping : LegalModel.EnumerationMapping nvP2Art141P2Scope :=
  nvP2Art141P2Scope.mapSingleExplicit "上市公司控股子公司因公司合并、质权行使等原因持有上市公司股份的，不得行使所持股份对应的表决权，并应当及时处分相关上市公司股份。" [.clause]

@[legal_model] def nvP2Art142P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 142) "1" "公司的资本划分为股份。公司的全部股份，根据公司章程的规定择一采用面额股或者无面额股。采用面额股的，每一股的金额相等。")
    "公司法第 142 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 142 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art142P1Mapping : LegalModel.EnumerationMapping nvP2Art142P1Scope :=
  nvP2Art142P1Scope.mapSingleExplicit "公司的资本划分为股份。公司的全部股份，根据公司章程的规定择一采用面额股或者无面额股。采用面额股的，每一股的金额相等。" [.clause]

@[legal_model] def nvP2Art142P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 142) "2" "公司可以根据公司章程的规定将已发行的面额股全部转换为无面额股或者将无面额股全部转换为面额股。")
    "公司法第 142 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 142 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art142P2Mapping : LegalModel.EnumerationMapping nvP2Art142P2Scope :=
  nvP2Art142P2Scope.mapSingleExplicit "公司可以根据公司章程的规定将已发行的面额股全部转换为无面额股或者将无面额股全部转换为面额股。" [.clause]

@[legal_model] def nvP2Art142P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 142) "3" "采用无面额股的，应当将发行股份所得股款的二分之一以上计入注册资本。")
    "公司法第 142 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 142 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art142P3Mapping : LegalModel.EnumerationMapping nvP2Art142P3Scope :=
  nvP2Art142P3Scope.mapSingleExplicit "采用无面额股的，应当将发行股份所得股款的二分之一以上计入注册资本。" [.clause]

@[legal_model] def nvP2Art143P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 143) "1" "股份的发行，实行公平、公正的原则，同类别的每一股份应当具有同等权利。")
    "公司法第 143 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 143 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art143P1Mapping : LegalModel.EnumerationMapping nvP2Art143P1Scope :=
  nvP2Art143P1Scope.mapSingleExplicit "股份的发行，实行公平、公正的原则，同类别的每一股份应当具有同等权利。" [.clause]

@[legal_model] def nvP2Art143P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 143) "2" "同次发行的同类别股份，每股的发行条件和价格应当相同；认购人所认购的股份，每股应当支付相同价额。")
    "公司法第 143 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 143 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art143P2Mapping : LegalModel.EnumerationMapping nvP2Art143P2Scope :=
  nvP2Art143P2Scope.mapSingleExplicit "同次发行的同类别股份，每股的发行条件和价格应当相同；认购人所认购的股份，每股应当支付相同价额。" [.clause]

@[legal_model] def nvP2Art144P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 144) "1" "公司可以按照公司章程的规定发行下列与普通股权利不同的类别股：\n（一）优先或者劣后分配利润或者剩余财产的股份；\n（二）每一股的表决权数多于或者少于普通股的股份；\n（三）转让须经公司同意等转让受限的股份；\n（四）国务院规定的其他类别股。")
    "公司法第 144 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 144 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art144P1Mapping : LegalModel.EnumerationMapping nvP2Art144P1Scope :=
  nvP2Art144P1Scope.mapSingleExplicit "公司可以按照公司章程的规定发行下列与普通股权利不同的类别股：\n（一）优先或者劣后分配利润或者剩余财产的股份；\n（二）每一股的表决权数多于或者少于普通股的股份；\n（三）转让须经公司同意等转让受限的股份；\n（四）国务院规定的其他类别股。" [.clause]

@[legal_model] def nvP2Art144P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 144) "2" "公开发行股份的公司不得发行前款第二项、第三项规定的类别股；公开发行前已发行的除外。")
    "公司法第 144 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 144 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art144P2Mapping : LegalModel.EnumerationMapping nvP2Art144P2Scope :=
  nvP2Art144P2Scope.mapSingleExplicit "公开发行股份的公司不得发行前款第二项、第三项规定的类别股；公开发行前已发行的除外。" [.clause]

@[legal_model] def nvP2Art144P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 144) "3" "公司发行本条第一款第二项规定的类别股的，对于监事或者审计委员会成员的选举和更换，类别股与普通股每一股的表决权数相同。")
    "公司法第 144 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 144 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art144P3Mapping : LegalModel.EnumerationMapping nvP2Art144P3Scope :=
  nvP2Art144P3Scope.mapSingleExplicit "公司发行本条第一款第二项规定的类别股的，对于监事或者审计委员会成员的选举和更换，类别股与普通股每一股的表决权数相同。" [.clause]

@[legal_model] def nvP2Art145P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 145) "1" "发行类别股的公司，应当在公司章程中载明以下事项：\n（一）类别股分配利润或者剩余财产的顺序；\n（二）类别股的表决权数；\n（三）类别股的转让限制；\n（四）保护中小股东权益的措施；\n（五）股东会认为需要规定的其他事项。")
    "公司法第 145 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 145 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art145P1Mapping : LegalModel.EnumerationMapping nvP2Art145P1Scope :=
  nvP2Art145P1Scope.mapSingleExplicit "发行类别股的公司，应当在公司章程中载明以下事项：\n（一）类别股分配利润或者剩余财产的顺序；\n（二）类别股的表决权数；\n（三）类别股的转让限制；\n（四）保护中小股东权益的措施；\n（五）股东会认为需要规定的其他事项。" [.clause]

@[legal_model] def nvP2Art147P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 147) "1" "公司的股份采取股票的形式。股票是公司签发的证明股东所持股份的凭证。")
    "公司法第 147 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 147 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art147P1Mapping : LegalModel.EnumerationMapping nvP2Art147P1Scope :=
  nvP2Art147P1Scope.mapSingleExplicit "公司的股份采取股票的形式。股票是公司签发的证明股东所持股份的凭证。" [.clause]

@[legal_model] def nvP2Art147P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 147) "2" "公司发行的股票，应当为记名股票。")
    "公司法第 147 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 147 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art147P2Mapping : LegalModel.EnumerationMapping nvP2Art147P2Scope :=
  nvP2Art147P2Scope.mapSingleExplicit "公司发行的股票，应当为记名股票。" [.clause]

@[legal_model] def nvP2Art148P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 148) "1" "面额股股票的发行价格可以按票面金额，也可以超过票面金额，但不得低于票面金额。")
    "公司法第 148 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 148 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art148P1Mapping : LegalModel.EnumerationMapping nvP2Art148P1Scope :=
  nvP2Art148P1Scope.mapSingleExplicit "面额股股票的发行价格可以按票面金额，也可以超过票面金额，但不得低于票面金额。" [.clause]

@[legal_model] def nvP2Art149P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 149) "1" "股票采用纸面形式或者国务院证券监督管理机构规定的其他形式。")
    "公司法第 149 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 149 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art149P1Mapping : LegalModel.EnumerationMapping nvP2Art149P1Scope :=
  nvP2Art149P1Scope.mapSingleExplicit "股票采用纸面形式或者国务院证券监督管理机构规定的其他形式。" [.clause]

@[legal_model] def nvP2Art149P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 149) "2" "股票采用纸面形式的，应当载明下列主要事项：\n（一）公司名称；\n（二）公司成立日期或者股票发行的时间；\n（三）股票种类、票面金额及代表的股份数，发行无面额股的，股票代表的股份数。")
    "公司法第 149 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 149 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art149P2Mapping : LegalModel.EnumerationMapping nvP2Art149P2Scope :=
  nvP2Art149P2Scope.mapSingleExplicit "股票采用纸面形式的，应当载明下列主要事项：\n（一）公司名称；\n（二）公司成立日期或者股票发行的时间；\n（三）股票种类、票面金额及代表的股份数，发行无面额股的，股票代表的股份数。" [.clause]

@[legal_model] def nvP2Art149P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 149) "3" "股票采用纸面形式的，还应当载明股票的编号，由法定代表人签名，公司盖章。")
    "公司法第 149 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 149 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art149P3Mapping : LegalModel.EnumerationMapping nvP2Art149P3Scope :=
  nvP2Art149P3Scope.mapSingleExplicit "股票采用纸面形式的，还应当载明股票的编号，由法定代表人签名，公司盖章。" [.clause]

@[legal_model] def nvP2Art149P4Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 149) "4" "发起人股票采用纸面形式的，应当标明发起人股票字样。")
    "公司法第 149 条第 4 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 149 条第 4 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art149P4Mapping : LegalModel.EnumerationMapping nvP2Art149P4Scope :=
  nvP2Art149P4Scope.mapSingleExplicit "发起人股票采用纸面形式的，应当标明发起人股票字样。" [.clause]

@[legal_model] def nvP2Art150P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 150) "1" "股份有限公司成立后，即向股东正式交付股票。公司成立前不得向股东交付股票。")
    "公司法第 150 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 150 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art150P1Mapping : LegalModel.EnumerationMapping nvP2Art150P1Scope :=
  nvP2Art150P1Scope.mapSingleExplicit "股份有限公司成立后，即向股东正式交付股票。公司成立前不得向股东交付股票。" [.clause]

@[legal_model] def nvP2Art151P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 151) "1" "公司发行新股，股东会应当对下列事项作出决议：\n（一）新股种类及数额；\n（二）新股发行价格；\n（三）新股发行的起止日期；\n（四）向原有股东发行新股的种类及数额；\n（五）发行无面额股的，新股发行所得股款计入注册资本的金额。")
    "公司法第 151 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 151 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art151P1Mapping : LegalModel.EnumerationMapping nvP2Art151P1Scope :=
  nvP2Art151P1Scope.mapSingleExplicit "公司发行新股，股东会应当对下列事项作出决议：\n（一）新股种类及数额；\n（二）新股发行价格；\n（三）新股发行的起止日期；\n（四）向原有股东发行新股的种类及数额；\n（五）发行无面额股的，新股发行所得股款计入注册资本的金额。" [.clause]

@[legal_model] def nvP2Art151P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 151) "2" "公司发行新股，可以根据公司经营情况和财务状况，确定其作价方案。")
    "公司法第 151 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 151 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art151P2Mapping : LegalModel.EnumerationMapping nvP2Art151P2Scope :=
  nvP2Art151P2Scope.mapSingleExplicit "公司发行新股，可以根据公司经营情况和财务状况，确定其作价方案。" [.clause]

@[legal_model] def nvP2Art152P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 152) "1" "公司章程或者股东会可以授权董事会在三年内决定发行不超过已发行股份百分之五十的股份。但以非货币财产作价出资的应当经股东会决议。")
    "公司法第 152 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 152 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art152P1Mapping : LegalModel.EnumerationMapping nvP2Art152P1Scope :=
  nvP2Art152P1Scope.mapSingleExplicit "公司章程或者股东会可以授权董事会在三年内决定发行不超过已发行股份百分之五十的股份。但以非货币财产作价出资的应当经股东会决议。" [.clause]

@[legal_model] def nvP2Art152P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 152) "2" "董事会依照前款规定决定发行股份导致公司注册资本、已发行股份数发生变化的，对公司章程该项记载事项的修改不需再由股东会表决。")
    "公司法第 152 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 152 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art152P2Mapping : LegalModel.EnumerationMapping nvP2Art152P2Scope :=
  nvP2Art152P2Scope.mapSingleExplicit "董事会依照前款规定决定发行股份导致公司注册资本、已发行股份数发生变化的，对公司章程该项记载事项的修改不需再由股东会表决。" [.clause]

@[legal_model] def nvP2Art153P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 153) "1" "公司章程或者股东会授权董事会决定发行新股的，董事会决议应当经全体董事三分之二以上通过。")
    "公司法第 153 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 153 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art153P1Mapping : LegalModel.EnumerationMapping nvP2Art153P1Scope :=
  nvP2Art153P1Scope.mapSingleExplicit "公司章程或者股东会授权董事会决定发行新股的，董事会决议应当经全体董事三分之二以上通过。" [.clause]

@[legal_model] def nvP2Art154P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 154) "1" "公司向社会公开募集股份，应当经国务院证券监督管理机构注册，公告招股说明书。")
    "公司法第 154 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 154 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art154P1Mapping : LegalModel.EnumerationMapping nvP2Art154P1Scope :=
  nvP2Art154P1Scope.mapSingleExplicit "公司向社会公开募集股份，应当经国务院证券监督管理机构注册，公告招股说明书。" [.clause]

@[legal_model] def nvP2Art154P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 154) "2" "招股说明书应当附有公司章程，并载明下列事项：\n（一）发行的股份总数；\n（二）面额股的票面金额和发行价格或者无面额股的发行价格；\n（三）募集资金的用途；\n（四）认股人的权利和义务；\n（五）股份种类及其权利和义务；\n（六）本次募股的起止日期及逾期未募足时认股人可以撤回所认股份的说明。")
    "公司法第 154 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 154 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art154P2Mapping : LegalModel.EnumerationMapping nvP2Art154P2Scope :=
  nvP2Art154P2Scope.mapSingleExplicit "招股说明书应当附有公司章程，并载明下列事项：\n（一）发行的股份总数；\n（二）面额股的票面金额和发行价格或者无面额股的发行价格；\n（三）募集资金的用途；\n（四）认股人的权利和义务；\n（五）股份种类及其权利和义务；\n（六）本次募股的起止日期及逾期未募足时认股人可以撤回所认股份的说明。" [.clause]

@[legal_model] def nvP2Art154P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 154) "3" "公司设立时发行股份的，还应当载明发起人认购的股份数。")
    "公司法第 154 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 154 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art154P3Mapping : LegalModel.EnumerationMapping nvP2Art154P3Scope :=
  nvP2Art154P3Scope.mapSingleExplicit "公司设立时发行股份的，还应当载明发起人认购的股份数。" [.clause]

@[legal_model] def nvP2Art155P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 155) "1" "公司向社会公开募集股份，应当由依法设立的证券公司承销，签订承销协议。")
    "公司法第 155 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 155 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art155P1Mapping : LegalModel.EnumerationMapping nvP2Art155P1Scope :=
  nvP2Art155P1Scope.mapSingleExplicit "公司向社会公开募集股份，应当由依法设立的证券公司承销，签订承销协议。" [.clause]

@[legal_model] def nvP2Art156P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 156) "1" "公司向社会公开募集股份，应当同银行签订代收股款协议。")
    "公司法第 156 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 156 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art156P1Mapping : LegalModel.EnumerationMapping nvP2Art156P1Scope :=
  nvP2Art156P1Scope.mapSingleExplicit "公司向社会公开募集股份，应当同银行签订代收股款协议。" [.clause]

@[legal_model] def nvP2Art156P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 156) "2" "代收股款的银行应当按照协议代收和保存股款，向缴纳股款的认股人出具收款单据，并负有向有关部门出具收款证明的义务。")
    "公司法第 156 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 156 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art156P2Mapping : LegalModel.EnumerationMapping nvP2Art156P2Scope :=
  nvP2Art156P2Scope.mapSingleExplicit "代收股款的银行应当按照协议代收和保存股款，向缴纳股款的认股人出具收款单据，并负有向有关部门出具收款证明的义务。" [.clause]

@[legal_model] def nvP2Art156P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 156) "3" "公司发行股份募足股款后，应予公告。")
    "公司法第 156 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 156 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art156P3Mapping : LegalModel.EnumerationMapping nvP2Art156P3Scope :=
  nvP2Art156P3Scope.mapSingleExplicit "公司发行股份募足股款后，应予公告。" [.clause]

@[legal_model] def nvP2Art157P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 157) "1" "股份有限公司的股东持有的股份可以向其他股东转让，也可以向股东以外的人转让；公司章程对股份转让有限制的，其转让按照公司章程的规定进行。")
    "公司法第 157 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 157 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art157P1Mapping : LegalModel.EnumerationMapping nvP2Art157P1Scope :=
  nvP2Art157P1Scope.mapSingleExplicit "股份有限公司的股东持有的股份可以向其他股东转让，也可以向股东以外的人转让；公司章程对股份转让有限制的，其转让按照公司章程的规定进行。" [.clause]

@[legal_model] def nvP2Art158P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 158) "1" "股东转让其股份，应当在依法设立的证券交易场所进行或者按照国务院规定的其他方式进行。")
    "公司法第 158 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 158 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art158P1Mapping : LegalModel.EnumerationMapping nvP2Art158P1Scope :=
  nvP2Art158P1Scope.mapSingleExplicit "股东转让其股份，应当在依法设立的证券交易场所进行或者按照国务院规定的其他方式进行。" [.clause]

@[legal_model] def nvP2Art159P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 159) "1" "股票的转让，由股东以背书方式或者法律、行政法规规定的其他方式进行；转让后由公司将受让人的姓名或者名称及住所记载于股东名册。")
    "公司法第 159 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 159 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art159P1Mapping : LegalModel.EnumerationMapping nvP2Art159P1Scope :=
  nvP2Art159P1Scope.mapSingleExplicit "股票的转让，由股东以背书方式或者法律、行政法规规定的其他方式进行；转让后由公司将受让人的姓名或者名称及住所记载于股东名册。" [.clause]

@[legal_model] def nvP2Art159P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 159) "2" "股东会会议召开前二十日内或者公司决定分配股利的基准日前五日内，不得变更股东名册。法律、行政法规或者国务院证券监督管理机构对上市公司股东名册变更另有规定的，从其规定。")
    "公司法第 159 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 159 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art159P2Mapping : LegalModel.EnumerationMapping nvP2Art159P2Scope :=
  nvP2Art159P2Scope.mapSingleExplicit "股东会会议召开前二十日内或者公司决定分配股利的基准日前五日内，不得变更股东名册。法律、行政法规或者国务院证券监督管理机构对上市公司股东名册变更另有规定的，从其规定。" [.clause]

@[legal_model] def nvP2Art160P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 160) "1" "公司公开发行股份前已发行的股份，自公司股票在证券交易所上市交易之日起一年内不得转让。法律、行政法规或者国务院证券监督管理机构对上市公司的股东、实际控制人转让其所持有的本公司股份另有规定的，从其规定。")
    "公司法第 160 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 160 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art160P1Mapping : LegalModel.EnumerationMapping nvP2Art160P1Scope :=
  nvP2Art160P1Scope.mapSingleExplicit "公司公开发行股份前已发行的股份，自公司股票在证券交易所上市交易之日起一年内不得转让。法律、行政法规或者国务院证券监督管理机构对上市公司的股东、实际控制人转让其所持有的本公司股份另有规定的，从其规定。" [.clause]

@[legal_model] def nvP2Art160P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 160) "2" "公司董事、监事、高级管理人员应当向公司申报所持有的本公司的股份及其变动情况，在就任时确定的任职期间每年转让的股份不得超过其所持有本公司股份总数的百分之二十五；所持本公司股份自公司股票上市交易之日起一年内不得转让。上述人员离职后半年内，不得转让其所持有的本公司股份。公司章程可以对公司董事、监事、高级管理人员转让其所持有的本公司股份作出其他限制性规定。")
    "公司法第 160 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 160 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art160P2Mapping : LegalModel.EnumerationMapping nvP2Art160P2Scope :=
  nvP2Art160P2Scope.mapSingleExplicit "公司董事、监事、高级管理人员应当向公司申报所持有的本公司的股份及其变动情况，在就任时确定的任职期间每年转让的股份不得超过其所持有本公司股份总数的百分之二十五；所持本公司股份自公司股票上市交易之日起一年内不得转让。上述人员离职后半年内，不得转让其所持有的本公司股份。公司章程可以对公司董事、监事、高级管理人员转让其所持有的本公司股份作出其他限制性规定。" [.clause]

@[legal_model] def nvP2Art160P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 160) "3" "股份在法律、行政法规规定的限制转让期限内出质的，质权人不得在限制转让期限内行使质权。")
    "公司法第 160 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 160 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art160P3Mapping : LegalModel.EnumerationMapping nvP2Art160P3Scope :=
  nvP2Art160P3Scope.mapSingleExplicit "股份在法律、行政法规规定的限制转让期限内出质的，质权人不得在限制转让期限内行使质权。" [.clause]

@[legal_model] def nvP2Art161P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 161) "1" "有下列情形之一的，对股东会该项决议投反对票的股东可以请求公司按照合理的价格收购其股份，公开发行股份的公司除外：\n（一）公司连续五年不向股东分配利润，而公司该五年连续盈利，并且符合本法规定的分配利润条件；\n（二）公司转让主要财产；\n（三）公司章程规定的营业期限届满或者章程规定的其他解散事由出现，股东会通过决议修改章程使公司存续。")
    "公司法第 161 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 161 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art161P1Mapping : LegalModel.EnumerationMapping nvP2Art161P1Scope :=
  nvP2Art161P1Scope.mapSingleExplicit "有下列情形之一的，对股东会该项决议投反对票的股东可以请求公司按照合理的价格收购其股份，公开发行股份的公司除外：\n（一）公司连续五年不向股东分配利润，而公司该五年连续盈利，并且符合本法规定的分配利润条件；\n（二）公司转让主要财产；\n（三）公司章程规定的营业期限届满或者章程规定的其他解散事由出现，股东会通过决议修改章程使公司存续。" [.clause]

@[legal_model] def nvP2Art161P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 161) "2" "自股东会决议作出之日起六十日内，股东与公司不能达成股份收购协议的，股东可以自股东会决议作出之日起九十日内向人民法院提起诉讼。")
    "公司法第 161 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 161 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art161P2Mapping : LegalModel.EnumerationMapping nvP2Art161P2Scope :=
  nvP2Art161P2Scope.mapSingleExplicit "自股东会决议作出之日起六十日内，股东与公司不能达成股份收购协议的，股东可以自股东会决议作出之日起九十日内向人民法院提起诉讼。" [.clause]

@[legal_model] def nvP2Art161P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 161) "3" "公司因本条第一款规定的情形收购的本公司股份，应当在六个月内依法转让或者注销。")
    "公司法第 161 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 161 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art161P3Mapping : LegalModel.EnumerationMapping nvP2Art161P3Scope :=
  nvP2Art161P3Scope.mapSingleExplicit "公司因本条第一款规定的情形收购的本公司股份，应当在六个月内依法转让或者注销。" [.clause]

@[legal_model] def nvP2Art163P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 163) "1" "公司不得为他人取得本公司或者其母公司的股份提供赠与、借款、担保以及其他财务资助，公司实施员工持股计划的除外。")
    "公司法第 163 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 163 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art163P1Mapping : LegalModel.EnumerationMapping nvP2Art163P1Scope :=
  nvP2Art163P1Scope.mapSingleExplicit "公司不得为他人取得本公司或者其母公司的股份提供赠与、借款、担保以及其他财务资助，公司实施员工持股计划的除外。" [.clause]

@[legal_model] def nvP2Art163P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 163) "2" "为公司利益，经股东会决议，或者董事会按照公司章程或者股东会的授权作出决议，公司可以为他人取得本公司或者其母公司的股份提供财务资助，但财务资助的累计总额不得超过已发行股本总额的百分之十。董事会作出决议应当经全体董事的三分之二以上通过。")
    "公司法第 163 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 163 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art163P2Mapping : LegalModel.EnumerationMapping nvP2Art163P2Scope :=
  nvP2Art163P2Scope.mapSingleExplicit "为公司利益，经股东会决议，或者董事会按照公司章程或者股东会的授权作出决议，公司可以为他人取得本公司或者其母公司的股份提供财务资助，但财务资助的累计总额不得超过已发行股本总额的百分之十。董事会作出决议应当经全体董事的三分之二以上通过。" [.clause]

@[legal_model] def nvP2Art163P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 163) "3" "违反前两款规定，给公司造成损失的，负有责任的董事、监事、高级管理人员应当承担赔偿责任。")
    "公司法第 163 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 163 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art163P3Mapping : LegalModel.EnumerationMapping nvP2Art163P3Scope :=
  nvP2Art163P3Scope.mapSingleExplicit "违反前两款规定，给公司造成损失的，负有责任的董事、监事、高级管理人员应当承担赔偿责任。" [.clause]

@[legal_model] def nvP2Art164P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 164) "1" "股票被盗、遗失或者灭失，股东可以依照《中华人民共和国民事诉讼法》规定的公示催告程序，请求人民法院宣告该股票失效。人民法院宣告该股票失效后，股东可以向公司申请补发股票。")
    "公司法第 164 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 164 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art164P1Mapping : LegalModel.EnumerationMapping nvP2Art164P1Scope :=
  nvP2Art164P1Scope.mapSingleExplicit "股票被盗、遗失或者灭失，股东可以依照《中华人民共和国民事诉讼法》规定的公示催告程序，请求人民法院宣告该股票失效。人民法院宣告该股票失效后，股东可以向公司申请补发股票。" [.clause]

@[legal_model] def nvP2Art165P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 165) "1" "上市公司的股票，依照有关法律、行政法规及证券交易所交易规则上市交易。")
    "公司法第 165 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 165 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art165P1Mapping : LegalModel.EnumerationMapping nvP2Art165P1Scope :=
  nvP2Art165P1Scope.mapSingleExplicit "上市公司的股票，依照有关法律、行政法规及证券交易所交易规则上市交易。" [.clause]

@[legal_model] def nvP2Art166P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 166) "1" "上市公司应当依照法律、行政法规的规定披露相关信息。")
    "公司法第 166 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 166 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art166P1Mapping : LegalModel.EnumerationMapping nvP2Art166P1Scope :=
  nvP2Art166P1Scope.mapSingleExplicit "上市公司应当依照法律、行政法规的规定披露相关信息。" [.clause]

@[legal_model] def nvP2Art167P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 167) "1" "自然人股东死亡后，其合法继承人可以继承股东资格；但是，股份转让受限的股份有限公司的章程另有规定的除外。")
    "公司法第 167 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 167 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art167P1Mapping : LegalModel.EnumerationMapping nvP2Art167P1Scope :=
  nvP2Art167P1Scope.mapSingleExplicit "自然人股东死亡后，其合法继承人可以继承股东资格；但是，股份转让受限的股份有限公司的章程另有规定的除外。" [.clause]

@[legal_model] def nvP2Art168P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 168) "1" "国家出资公司的组织机构，适用本章规定；本章没有规定的，适用本法其他规定。")
    "公司法第 168 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 168 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art168P1Mapping : LegalModel.EnumerationMapping nvP2Art168P1Scope :=
  nvP2Art168P1Scope.mapSingleExplicit "国家出资公司的组织机构，适用本章规定；本章没有规定的，适用本法其他规定。" [.clause]

@[legal_model] def nvP2Art168P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 168) "2" "本法所称国家出资公司，是指国家出资的国有独资公司、国有资本控股公司，包括国家出资的有限责任公司、股份有限公司。")
    "公司法第 168 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 168 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art168P2Mapping : LegalModel.EnumerationMapping nvP2Art168P2Scope :=
  nvP2Art168P2Scope.mapSingleExplicit "本法所称国家出资公司，是指国家出资的国有独资公司、国有资本控股公司，包括国家出资的有限责任公司、股份有限公司。" [.clause]

@[legal_model] def nvP2Art169P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 169) "1" "国家出资公司，由国务院或者地方人民政府分别代表国家依法履行出资人职责，享有出资人权益。国务院或者地方人民政府可以授权国有资产监督管理机构或者其他部门、机构代表本级人民政府对国家出资公司履行出资人职责。")
    "公司法第 169 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 169 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art169P1Mapping : LegalModel.EnumerationMapping nvP2Art169P1Scope :=
  nvP2Art169P1Scope.mapSingleExplicit "国家出资公司，由国务院或者地方人民政府分别代表国家依法履行出资人职责，享有出资人权益。国务院或者地方人民政府可以授权国有资产监督管理机构或者其他部门、机构代表本级人民政府对国家出资公司履行出资人职责。" [.clause]

@[legal_model] def nvP2Art169P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 169) "2" "代表本级人民政府履行出资人职责的机构、部门，以下统称为履行出资人职责的机构。")
    "公司法第 169 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 169 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art169P2Mapping : LegalModel.EnumerationMapping nvP2Art169P2Scope :=
  nvP2Art169P2Scope.mapSingleExplicit "代表本级人民政府履行出资人职责的机构、部门，以下统称为履行出资人职责的机构。" [.clause]

@[legal_model] def nvP2Art170P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 170) "1" "国家出资公司中中国共产党的组织，按照中国共产党章程的规定发挥领导作用，研究讨论公司重大经营管理事项，支持公司的组织机构依法行使职权。")
    "公司法第 170 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 170 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art170P1Mapping : LegalModel.EnumerationMapping nvP2Art170P1Scope :=
  nvP2Art170P1Scope.mapSingleExplicit "国家出资公司中中国共产党的组织，按照中国共产党章程的规定发挥领导作用，研究讨论公司重大经营管理事项，支持公司的组织机构依法行使职权。" [.clause]

@[legal_model] def nvP2Art171P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 171) "1" "国有独资公司章程由履行出资人职责的机构制定。")
    "公司法第 171 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 171 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art171P1Mapping : LegalModel.EnumerationMapping nvP2Art171P1Scope :=
  nvP2Art171P1Scope.mapSingleExplicit "国有独资公司章程由履行出资人职责的机构制定。" [.clause]

@[legal_model] def nvP2Art172P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 172) "1" "国有独资公司不设股东会，由履行出资人职责的机构行使股东会职权。履行出资人职责的机构可以授权公司董事会行使股东会的部分职权，但公司章程的制定和修改，公司的合并、分立、解散、申请破产，增加或者减少注册资本，分配利润，应当由履行出资人职责的机构决定。")
    "公司法第 172 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 172 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art172P1Mapping : LegalModel.EnumerationMapping nvP2Art172P1Scope :=
  nvP2Art172P1Scope.mapSingleExplicit "国有独资公司不设股东会，由履行出资人职责的机构行使股东会职权。履行出资人职责的机构可以授权公司董事会行使股东会的部分职权，但公司章程的制定和修改，公司的合并、分立、解散、申请破产，增加或者减少注册资本，分配利润，应当由履行出资人职责的机构决定。" [.clause]

@[legal_model] def nvP2Art173P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 173) "1" "国有独资公司的董事会依照本法规定行使职权。")
    "公司法第 173 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 173 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art173P1Mapping : LegalModel.EnumerationMapping nvP2Art173P1Scope :=
  nvP2Art173P1Scope.mapSingleExplicit "国有独资公司的董事会依照本法规定行使职权。" [.clause]

@[legal_model] def nvP2Art173P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 173) "2" "国有独资公司的董事会成员中，应当过半数为外部董事，并应当有公司职工代表。")
    "公司法第 173 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 173 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art173P2Mapping : LegalModel.EnumerationMapping nvP2Art173P2Scope :=
  nvP2Art173P2Scope.mapSingleExplicit "国有独资公司的董事会成员中，应当过半数为外部董事，并应当有公司职工代表。" [.clause]

@[legal_model] def nvP2Art173P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 173) "3" "董事会成员由履行出资人职责的机构委派；但是，董事会成员中的职工代表由公司职工代表大会选举产生。")
    "公司法第 173 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 173 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art173P3Mapping : LegalModel.EnumerationMapping nvP2Art173P3Scope :=
  nvP2Art173P3Scope.mapSingleExplicit "董事会成员由履行出资人职责的机构委派；但是，董事会成员中的职工代表由公司职工代表大会选举产生。" [.clause]

@[legal_model] def nvP2Art173P4Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 173) "4" "董事会设董事长一人，可以设副董事长。董事长、副董事长由履行出资人职责的机构从董事会成员中指定。")
    "公司法第 173 条第 4 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 173 条第 4 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art173P4Mapping : LegalModel.EnumerationMapping nvP2Art173P4Scope :=
  nvP2Art173P4Scope.mapSingleExplicit "董事会设董事长一人，可以设副董事长。董事长、副董事长由履行出资人职责的机构从董事会成员中指定。" [.clause]

@[legal_model] def nvP2Art174P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 174) "1" "国有独资公司的经理由董事会聘任或者解聘。")
    "公司法第 174 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 174 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art174P1Mapping : LegalModel.EnumerationMapping nvP2Art174P1Scope :=
  nvP2Art174P1Scope.mapSingleExplicit "国有独资公司的经理由董事会聘任或者解聘。" [.clause]

@[legal_model] def nvP2Art174P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 174) "2" "经履行出资人职责的机构同意，董事会成员可以兼任经理。")
    "公司法第 174 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 174 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art174P2Mapping : LegalModel.EnumerationMapping nvP2Art174P2Scope :=
  nvP2Art174P2Scope.mapSingleExplicit "经履行出资人职责的机构同意，董事会成员可以兼任经理。" [.clause]

@[legal_model] def nvP2Art175P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 175) "1" "国有独资公司的董事、高级管理人员，未经履行出资人职责的机构同意，不得在其他有限责任公司、股份有限公司或者其他经济组织兼职。")
    "公司法第 175 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 175 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art175P1Mapping : LegalModel.EnumerationMapping nvP2Art175P1Scope :=
  nvP2Art175P1Scope.mapSingleExplicit "国有独资公司的董事、高级管理人员，未经履行出资人职责的机构同意，不得在其他有限责任公司、股份有限公司或者其他经济组织兼职。" [.clause]

@[legal_model] def nvP2Art176P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 176) "1" "国有独资公司在董事会中设置由董事组成的审计委员会行使本法规定的监事会职权的，不设监事会或者监事。")
    "公司法第 176 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 176 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art176P1Mapping : LegalModel.EnumerationMapping nvP2Art176P1Scope :=
  nvP2Art176P1Scope.mapSingleExplicit "国有独资公司在董事会中设置由董事组成的审计委员会行使本法规定的监事会职权的，不设监事会或者监事。" [.clause]

@[legal_model] def nvP2Art177P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 177) "1" "国家出资公司应当依法建立健全内部监督管理和风险控制制度，加强内部合规管理。")
    "公司法第 177 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 177 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art177P1Mapping : LegalModel.EnumerationMapping nvP2Art177P1Scope :=
  nvP2Art177P1Scope.mapSingleExplicit "国家出资公司应当依法建立健全内部监督管理和风险控制制度，加强内部合规管理。" [.clause]

@[legal_model] def nvP2Art178P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 178) "1" "有下列情形之一的，不得担任公司的董事、监事、高级管理人员：\n（一）无民事行为能力或者限制民事行为能力；\n（二）因贪污、贿赂、侵占财产、挪用财产或者破坏社会主义市场经济秩序，被判处刑罚，或者因犯罪被剥夺政治权利，执行期满未逾五年，被宣告缓刑的，自缓刑考验期满之日起未逾二年；\n（三）担任破产清算的公司、企业的董事或者厂长、经理，对该公司、企业的破产负有个人责任的，自该公司、企业破产清算完结之日起未逾三年；\n（四）担任因违法被吊销营业执照、责令关闭的公司、企业的法定代表人，并负有个人责任的，自该公司、企业被吊销营业执照、责令关闭之日起未逾三年；\n（五）个人因所负数额较大债务到期未清偿被人民法院列为失信被执行人。")
    "公司法第 178 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 178 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art178P1Mapping : LegalModel.EnumerationMapping nvP2Art178P1Scope :=
  nvP2Art178P1Scope.mapSingleExplicit "有下列情形之一的，不得担任公司的董事、监事、高级管理人员：\n（一）无民事行为能力或者限制民事行为能力；\n（二）因贪污、贿赂、侵占财产、挪用财产或者破坏社会主义市场经济秩序，被判处刑罚，或者因犯罪被剥夺政治权利，执行期满未逾五年，被宣告缓刑的，自缓刑考验期满之日起未逾二年；\n（三）担任破产清算的公司、企业的董事或者厂长、经理，对该公司、企业的破产负有个人责任的，自该公司、企业破产清算完结之日起未逾三年；\n（四）担任因违法被吊销营业执照、责令关闭的公司、企业的法定代表人，并负有个人责任的，自该公司、企业被吊销营业执照、责令关闭之日起未逾三年；\n（五）个人因所负数额较大债务到期未清偿被人民法院列为失信被执行人。" [.clause]

@[legal_model] def nvP2Art178P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 178) "2" "违反前款规定选举、委派董事、监事或者聘任高级管理人员的，该选举、委派或者聘任无效。")
    "公司法第 178 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 178 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art178P2Mapping : LegalModel.EnumerationMapping nvP2Art178P2Scope :=
  nvP2Art178P2Scope.mapSingleExplicit "违反前款规定选举、委派董事、监事或者聘任高级管理人员的，该选举、委派或者聘任无效。" [.clause]

@[legal_model] def nvP2Art178P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 178) "3" "董事、监事、高级管理人员在任职期间出现本条第一款所列情形的，公司应当解除其职务。")
    "公司法第 178 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 178 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art178P3Mapping : LegalModel.EnumerationMapping nvP2Art178P3Scope :=
  nvP2Art178P3Scope.mapSingleExplicit "董事、监事、高级管理人员在任职期间出现本条第一款所列情形的，公司应当解除其职务。" [.clause]

@[legal_model] def nvP2Art179P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 179) "1" "董事、监事、高级管理人员应当遵守法律、行政法规和公司章程。")
    "公司法第 179 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 179 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art179P1Mapping : LegalModel.EnumerationMapping nvP2Art179P1Scope :=
  nvP2Art179P1Scope.mapSingleExplicit "董事、监事、高级管理人员应当遵守法律、行政法规和公司章程。" [.clause]

@[legal_model] def nvP2Art180P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 180) "1" "董事、监事、高级管理人员对公司负有忠实义务，应当采取措施避免自身利益与公司利益冲突，不得利用职权牟取不正当利益。")
    "公司法第 180 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 180 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art180P1Mapping : LegalModel.EnumerationMapping nvP2Art180P1Scope :=
  nvP2Art180P1Scope.mapSingleExplicit "董事、监事、高级管理人员对公司负有忠实义务，应当采取措施避免自身利益与公司利益冲突，不得利用职权牟取不正当利益。" [.clause]

@[legal_model] def nvP2Art180P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 180) "2" "董事、监事、高级管理人员对公司负有勤勉义务，执行职务应当为公司的最大利益尽到管理者通常应有的合理注意。")
    "公司法第 180 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 180 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art180P2Mapping : LegalModel.EnumerationMapping nvP2Art180P2Scope :=
  nvP2Art180P2Scope.mapSingleExplicit "董事、监事、高级管理人员对公司负有勤勉义务，执行职务应当为公司的最大利益尽到管理者通常应有的合理注意。" [.clause]

@[legal_model] def nvP2Art180P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 180) "3" "公司的控股股东、实际控制人不担任公司董事但实际执行公司事务的，适用前两款规定。")
    "公司法第 180 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 180 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art180P3Mapping : LegalModel.EnumerationMapping nvP2Art180P3Scope :=
  nvP2Art180P3Scope.mapSingleExplicit "公司的控股股东、实际控制人不担任公司董事但实际执行公司事务的，适用前两款规定。" [.clause]

@[legal_model] def nvP2Art181P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 181) "1" "董事、监事、高级管理人员不得有下列行为：\n（一）侵占公司财产、挪用公司资金；\n（二）将公司资金以其个人名义或者以其他个人名义开立账户存储；\n（三）利用职权贿赂或者收受其他非法收入；\n（四）接受他人与公司交易的佣金归为己有；\n（五）擅自披露公司秘密；\n（六）违反对公司忠实义务的其他行为。")
    "公司法第 181 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 181 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art181P1Mapping : LegalModel.EnumerationMapping nvP2Art181P1Scope :=
  nvP2Art181P1Scope.mapSingleExplicit "董事、监事、高级管理人员不得有下列行为：\n（一）侵占公司财产、挪用公司资金；\n（二）将公司资金以其个人名义或者以其他个人名义开立账户存储；\n（三）利用职权贿赂或者收受其他非法收入；\n（四）接受他人与公司交易的佣金归为己有；\n（五）擅自披露公司秘密；\n（六）违反对公司忠实义务的其他行为。" [.clause]

@[legal_model] def nvP2Art182P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 182) "1" "董事、监事、高级管理人员，直接或者间接与本公司订立合同或者进行交易，应当就与订立合同或者进行交易有关的事项向董事会或者股东会报告，并按照公司章程的规定经董事会或者股东会决议通过。")
    "公司法第 182 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 182 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art182P1Mapping : LegalModel.EnumerationMapping nvP2Art182P1Scope :=
  nvP2Art182P1Scope.mapSingleExplicit "董事、监事、高级管理人员，直接或者间接与本公司订立合同或者进行交易，应当就与订立合同或者进行交易有关的事项向董事会或者股东会报告，并按照公司章程的规定经董事会或者股东会决议通过。" [.clause]

@[legal_model] def nvP2Art182P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 182) "2" "董事、监事、高级管理人员的近亲属，董事、监事、高级管理人员或者其近亲属直接或者间接控制的企业，以及与董事、监事、高级管理人员有其他关联关系的关联人，与公司订立合同或者进行交易，适用前款规定。")
    "公司法第 182 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 182 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art182P2Mapping : LegalModel.EnumerationMapping nvP2Art182P2Scope :=
  nvP2Art182P2Scope.mapSingleExplicit "董事、监事、高级管理人员的近亲属，董事、监事、高级管理人员或者其近亲属直接或者间接控制的企业，以及与董事、监事、高级管理人员有其他关联关系的关联人，与公司订立合同或者进行交易，适用前款规定。" [.clause]

@[legal_model] def nvP2Art183P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 183) "1" "董事、监事、高级管理人员，不得利用职务便利为自己或者他人谋取属于公司的商业机会。但是，有下列情形之一的除外：\n（一）向董事会或者股东会报告，并按照公司章程的规定经董事会或者股东会决议通过；\n（二）根据法律、行政法规或者公司章程的规定，公司不能利用该商业机会。")
    "公司法第 183 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 183 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art183P1Mapping : LegalModel.EnumerationMapping nvP2Art183P1Scope :=
  nvP2Art183P1Scope.mapSingleExplicit "董事、监事、高级管理人员，不得利用职务便利为自己或者他人谋取属于公司的商业机会。但是，有下列情形之一的除外：\n（一）向董事会或者股东会报告，并按照公司章程的规定经董事会或者股东会决议通过；\n（二）根据法律、行政法规或者公司章程的规定，公司不能利用该商业机会。" [.clause]

@[legal_model] def nvP2Art184P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 184) "1" "董事、监事、高级管理人员未向董事会或者股东会报告，并按照公司章程的规定经董事会或者股东会决议通过，不得自营或者为他人经营与其任职公司同类的业务。")
    "公司法第 184 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 184 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art184P1Mapping : LegalModel.EnumerationMapping nvP2Art184P1Scope :=
  nvP2Art184P1Scope.mapSingleExplicit "董事、监事、高级管理人员未向董事会或者股东会报告，并按照公司章程的规定经董事会或者股东会决议通过，不得自营或者为他人经营与其任职公司同类的业务。" [.clause]

@[legal_model] def nvP2Art185P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 185) "1" "董事会对本法第一百八十二条至第一百八十四条规定的事项决议时，关联董事不得参与表决，其表决权不计入表决权总数。出席董事会会议的无关联关系董事人数不足三人的，应当将该事项提交股东会审议。")
    "公司法第 185 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 185 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art185P1Mapping : LegalModel.EnumerationMapping nvP2Art185P1Scope :=
  nvP2Art185P1Scope.mapSingleExplicit "董事会对本法第一百八十二条至第一百八十四条规定的事项决议时，关联董事不得参与表决，其表决权不计入表决权总数。出席董事会会议的无关联关系董事人数不足三人的，应当将该事项提交股东会审议。" [.clause]

@[legal_model] def nvP2Art186P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 186) "1" "董事、监事、高级管理人员违反本法第一百八十一条至第一百八十四条规定所得的收入应当归公司所有。")
    "公司法第 186 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 186 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art186P1Mapping : LegalModel.EnumerationMapping nvP2Art186P1Scope :=
  nvP2Art186P1Scope.mapSingleExplicit "董事、监事、高级管理人员违反本法第一百八十一条至第一百八十四条规定所得的收入应当归公司所有。" [.clause]

@[legal_model] def nvP2Art187P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 187) "1" "股东会要求董事、监事、高级管理人员列席会议的，董事、监事、高级管理人员应当列席并接受股东的质询。")
    "公司法第 187 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 187 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art187P1Mapping : LegalModel.EnumerationMapping nvP2Art187P1Scope :=
  nvP2Art187P1Scope.mapSingleExplicit "股东会要求董事、监事、高级管理人员列席会议的，董事、监事、高级管理人员应当列席并接受股东的质询。" [.clause]

@[legal_model] def nvP2Art188P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 188) "1" "董事、监事、高级管理人员执行职务违反法律、行政法规或者公司章程的规定，给公司造成损失的，应当承担赔偿责任。")
    "公司法第 188 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 188 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art188P1Mapping : LegalModel.EnumerationMapping nvP2Art188P1Scope :=
  nvP2Art188P1Scope.mapSingleExplicit "董事、监事、高级管理人员执行职务违反法律、行政法规或者公司章程的规定，给公司造成损失的，应当承担赔偿责任。" [.clause]

@[legal_model] def nvP2Art189P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 189) "1" "董事、高级管理人员有前条规定的情形的，有限责任公司的股东、股份有限公司连续一百八十日以上单独或者合计持有公司百分之一以上股份的股东，可以书面请求监事会向人民法院提起诉讼；监事有前条规定的情形的，前述股东可以书面请求董事会向人民法院提起诉讼。")
    "公司法第 189 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 189 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art189P1Mapping : LegalModel.EnumerationMapping nvP2Art189P1Scope :=
  nvP2Art189P1Scope.mapSingleExplicit "董事、高级管理人员有前条规定的情形的，有限责任公司的股东、股份有限公司连续一百八十日以上单独或者合计持有公司百分之一以上股份的股东，可以书面请求监事会向人民法院提起诉讼；监事有前条规定的情形的，前述股东可以书面请求董事会向人民法院提起诉讼。" [.clause]

@[legal_model] def nvP2Art189P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 189) "2" "监事会或者董事会收到前款规定的股东书面请求后拒绝提起诉讼，或者自收到请求之日起三十日内未提起诉讼，或者情况紧急、不立即提起诉讼将会使公司利益受到难以弥补的损害的，前款规定的股东有权为公司利益以自己的名义直接向人民法院提起诉讼。")
    "公司法第 189 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 189 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art189P2Mapping : LegalModel.EnumerationMapping nvP2Art189P2Scope :=
  nvP2Art189P2Scope.mapSingleExplicit "监事会或者董事会收到前款规定的股东书面请求后拒绝提起诉讼，或者自收到请求之日起三十日内未提起诉讼，或者情况紧急、不立即提起诉讼将会使公司利益受到难以弥补的损害的，前款规定的股东有权为公司利益以自己的名义直接向人民法院提起诉讼。" [.clause]

@[legal_model] def nvP2Art189P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 189) "3" "他人侵犯公司合法权益，给公司造成损失的，本条第一款规定的股东可以依照前两款的规定向人民法院提起诉讼。")
    "公司法第 189 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 189 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art189P3Mapping : LegalModel.EnumerationMapping nvP2Art189P3Scope :=
  nvP2Art189P3Scope.mapSingleExplicit "他人侵犯公司合法权益，给公司造成损失的，本条第一款规定的股东可以依照前两款的规定向人民法院提起诉讼。" [.clause]

@[legal_model] def nvP2Art189P4Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 189) "4" "公司全资子公司的董事、监事、高级管理人员有前条规定情形，或者他人侵犯公司全资子公司合法权益造成损失的，有限责任公司的股东、股份有限公司连续一百八十日以上单独或者合计持有公司百分之一以上股份的股东，可以依照前三款规定书面请求全资子公司的监事会、董事会向人民法院提起诉讼或者以自己的名义直接向人民法院提起诉讼。")
    "公司法第 189 条第 4 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 189 条第 4 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art189P4Mapping : LegalModel.EnumerationMapping nvP2Art189P4Scope :=
  nvP2Art189P4Scope.mapSingleExplicit "公司全资子公司的董事、监事、高级管理人员有前条规定情形，或者他人侵犯公司全资子公司合法权益造成损失的，有限责任公司的股东、股份有限公司连续一百八十日以上单独或者合计持有公司百分之一以上股份的股东，可以依照前三款规定书面请求全资子公司的监事会、董事会向人民法院提起诉讼或者以自己的名义直接向人民法院提起诉讼。" [.clause]

@[legal_model] def nvP2Art190P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 190) "1" "董事、高级管理人员违反法律、行政法规或者公司章程的规定，损害股东利益的，股东可以向人民法院提起诉讼。")
    "公司法第 190 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 190 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art190P1Mapping : LegalModel.EnumerationMapping nvP2Art190P1Scope :=
  nvP2Art190P1Scope.mapSingleExplicit "董事、高级管理人员违反法律、行政法规或者公司章程的规定，损害股东利益的，股东可以向人民法院提起诉讼。" [.clause]

@[legal_model] def nvP2Art191P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 191) "1" "董事、高级管理人员执行职务，给他人造成损害的，公司应当承担赔偿责任；董事、高级管理人员存在故意或者重大过失的，也应当承担赔偿责任。")
    "公司法第 191 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 191 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art191P1Mapping : LegalModel.EnumerationMapping nvP2Art191P1Scope :=
  nvP2Art191P1Scope.mapSingleExplicit "董事、高级管理人员执行职务，给他人造成损害的，公司应当承担赔偿责任；董事、高级管理人员存在故意或者重大过失的，也应当承担赔偿责任。" [.clause]

@[legal_model] def nvP2Art192P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 192) "1" "公司的控股股东、实际控制人指示董事、高级管理人员从事损害公司或者股东利益的行为的，与该董事、高级管理人员承担连带责任。")
    "公司法第 192 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 192 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art192P1Mapping : LegalModel.EnumerationMapping nvP2Art192P1Scope :=
  nvP2Art192P1Scope.mapSingleExplicit "公司的控股股东、实际控制人指示董事、高级管理人员从事损害公司或者股东利益的行为的，与该董事、高级管理人员承担连带责任。" [.clause]

@[legal_model] def nvP2Art193P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 193) "1" "公司可以在董事任职期间为董事因执行公司职务承担的赔偿责任投保责任保险。")
    "公司法第 193 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 193 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art193P1Mapping : LegalModel.EnumerationMapping nvP2Art193P1Scope :=
  nvP2Art193P1Scope.mapSingleExplicit "公司可以在董事任职期间为董事因执行公司职务承担的赔偿责任投保责任保险。" [.clause]

@[legal_model] def nvP2Art193P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 193) "2" "公司为董事投保责任保险或者续保后，董事会应当向股东会报告责任保险的投保金额、承保范围及保险费率等内容。")
    "公司法第 193 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 193 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art193P2Mapping : LegalModel.EnumerationMapping nvP2Art193P2Scope :=
  nvP2Art193P2Scope.mapSingleExplicit "公司为董事投保责任保险或者续保后，董事会应当向股东会报告责任保险的投保金额、承保范围及保险费率等内容。" [.clause]

@[legal_model] def nvP2Art194P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 194) "1" "本法所称公司债券，是指公司发行的约定按期还本付息的有价证券。")
    "公司法第 194 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 194 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art194P1Mapping : LegalModel.EnumerationMapping nvP2Art194P1Scope :=
  nvP2Art194P1Scope.mapSingleExplicit "本法所称公司债券，是指公司发行的约定按期还本付息的有价证券。" [.clause]

@[legal_model] def nvP2Art194P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 194) "2" "公司债券可以公开发行，也可以非公开发行。")
    "公司法第 194 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 194 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art194P2Mapping : LegalModel.EnumerationMapping nvP2Art194P2Scope :=
  nvP2Art194P2Scope.mapSingleExplicit "公司债券可以公开发行，也可以非公开发行。" [.clause]

@[legal_model] def nvP2Art194P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 194) "3" "公司债券的发行和交易应当符合《中华人民共和国证券法》等法律、行政法规的规定。")
    "公司法第 194 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 194 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art194P3Mapping : LegalModel.EnumerationMapping nvP2Art194P3Scope :=
  nvP2Art194P3Scope.mapSingleExplicit "公司债券的发行和交易应当符合《中华人民共和国证券法》等法律、行政法规的规定。" [.clause]

@[legal_model] def nvP2Art195P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 195) "1" "公开发行公司债券，应当经国务院证券监督管理机构注册，公告公司债券募集办法。")
    "公司法第 195 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 195 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art195P1Mapping : LegalModel.EnumerationMapping nvP2Art195P1Scope :=
  nvP2Art195P1Scope.mapSingleExplicit "公开发行公司债券，应当经国务院证券监督管理机构注册，公告公司债券募集办法。" [.clause]

@[legal_model] def nvP2Art195P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 195) "2" "公司债券募集办法应当载明下列主要事项：\n（一）公司名称；\n（二）债券募集资金的用途；\n（三）债券总额和债券的票面金额；\n（四）债券利率的确定方式；\n（五）还本付息的期限和方式；\n（六）债券担保情况；\n（七）债券的发行价格、发行的起止日期；\n（八）公司净资产额；\n（九）已发行的尚未到期的公司债券总额；\n（十）公司债券的承销机构。")
    "公司法第 195 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 195 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art195P2Mapping : LegalModel.EnumerationMapping nvP2Art195P2Scope :=
  nvP2Art195P2Scope.mapSingleExplicit "公司债券募集办法应当载明下列主要事项：\n（一）公司名称；\n（二）债券募集资金的用途；\n（三）债券总额和债券的票面金额；\n（四）债券利率的确定方式；\n（五）还本付息的期限和方式；\n（六）债券担保情况；\n（七）债券的发行价格、发行的起止日期；\n（八）公司净资产额；\n（九）已发行的尚未到期的公司债券总额；\n（十）公司债券的承销机构。" [.clause]

@[legal_model] def nvP2Art196P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 196) "1" "公司以纸面形式发行公司债券的，应当在债券上载明公司名称、债券票面金额、利率、偿还期限等事项，并由法定代表人签名，公司盖章。")
    "公司法第 196 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 196 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art196P1Mapping : LegalModel.EnumerationMapping nvP2Art196P1Scope :=
  nvP2Art196P1Scope.mapSingleExplicit "公司以纸面形式发行公司债券的，应当在债券上载明公司名称、债券票面金额、利率、偿还期限等事项，并由法定代表人签名，公司盖章。" [.clause]

@[legal_model] def nvP2Art197P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 197) "1" "公司债券应当为记名债券。")
    "公司法第 197 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 197 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art197P1Mapping : LegalModel.EnumerationMapping nvP2Art197P1Scope :=
  nvP2Art197P1Scope.mapSingleExplicit "公司债券应当为记名债券。" [.clause]

@[legal_model] def nvP2Art198P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 198) "1" "公司发行公司债券应当置备公司债券持有人名册。")
    "公司法第 198 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 198 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art198P1Mapping : LegalModel.EnumerationMapping nvP2Art198P1Scope :=
  nvP2Art198P1Scope.mapSingleExplicit "公司发行公司债券应当置备公司债券持有人名册。" [.clause]

@[legal_model] def nvP2Art198P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 198) "2" "发行公司债券的，应当在公司债券持有人名册上载明下列事项：\n（一）债券持有人的姓名或者名称及住所；\n（二）债券持有人取得债券的日期及债券的编号；\n（三）债券总额，债券的票面金额、利率、还本付息的期限和方式；\n（四）债券的发行日期。")
    "公司法第 198 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 198 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art198P2Mapping : LegalModel.EnumerationMapping nvP2Art198P2Scope :=
  nvP2Art198P2Scope.mapSingleExplicit "发行公司债券的，应当在公司债券持有人名册上载明下列事项：\n（一）债券持有人的姓名或者名称及住所；\n（二）债券持有人取得债券的日期及债券的编号；\n（三）债券总额，债券的票面金额、利率、还本付息的期限和方式；\n（四）债券的发行日期。" [.clause]

@[legal_model] def nvP2Art199P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 199) "1" "公司债券的登记结算机构应当建立债券登记、存管、付息、兑付等相关制度。")
    "公司法第 199 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 199 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art199P1Mapping : LegalModel.EnumerationMapping nvP2Art199P1Scope :=
  nvP2Art199P1Scope.mapSingleExplicit "公司债券的登记结算机构应当建立债券登记、存管、付息、兑付等相关制度。" [.clause]

@[legal_model] def nvP2Art200P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 200) "1" "公司债券可以转让，转让价格由转让人与受让人约定。")
    "公司法第 200 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 200 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art200P1Mapping : LegalModel.EnumerationMapping nvP2Art200P1Scope :=
  nvP2Art200P1Scope.mapSingleExplicit "公司债券可以转让，转让价格由转让人与受让人约定。" [.clause]

@[legal_model] def nvP2Art200P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 200) "2" "公司债券的转让应当符合法律、行政法规的规定。")
    "公司法第 200 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 200 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art200P2Mapping : LegalModel.EnumerationMapping nvP2Art200P2Scope :=
  nvP2Art200P2Scope.mapSingleExplicit "公司债券的转让应当符合法律、行政法规的规定。" [.clause]

@[legal_model] def nvP2Art201P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 201) "1" "公司债券由债券持有人以背书方式或者法律、行政法规规定的其他方式转让；转让后由公司将受让人的姓名或者名称及住所记载于公司债券持有人名册。")
    "公司法第 201 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 201 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art201P1Mapping : LegalModel.EnumerationMapping nvP2Art201P1Scope :=
  nvP2Art201P1Scope.mapSingleExplicit "公司债券由债券持有人以背书方式或者法律、行政法规规定的其他方式转让；转让后由公司将受让人的姓名或者名称及住所记载于公司债券持有人名册。" [.clause]

@[legal_model] def nvP2Art202P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 202) "1" "股份有限公司经股东会决议，或者经公司章程、股东会授权由董事会决议，可以发行可转换为股票的公司债券，并规定具体的转换办法。上市公司发行可转换为股票的公司债券，应当经国务院证券监督管理机构注册。")
    "公司法第 202 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 202 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art202P1Mapping : LegalModel.EnumerationMapping nvP2Art202P1Scope :=
  nvP2Art202P1Scope.mapSingleExplicit "股份有限公司经股东会决议，或者经公司章程、股东会授权由董事会决议，可以发行可转换为股票的公司债券，并规定具体的转换办法。上市公司发行可转换为股票的公司债券，应当经国务院证券监督管理机构注册。" [.clause]

@[legal_model] def nvP2Art202P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 202) "2" "发行可转换为股票的公司债券，应当在债券上标明可转换公司债券字样，并在公司债券持有人名册上载明可转换公司债券的数额。")
    "公司法第 202 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 202 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art202P2Mapping : LegalModel.EnumerationMapping nvP2Art202P2Scope :=
  nvP2Art202P2Scope.mapSingleExplicit "发行可转换为股票的公司债券，应当在债券上标明可转换公司债券字样，并在公司债券持有人名册上载明可转换公司债券的数额。" [.clause]

@[legal_model] def nvP2Art203P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 203) "1" "发行可转换为股票的公司债券的，公司应当按照其转换办法向债券持有人换发股票，但债券持有人对转换股票或者不转换股票有选择权。法律、行政法规另有规定的除外。")
    "公司法第 203 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 203 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art203P1Mapping : LegalModel.EnumerationMapping nvP2Art203P1Scope :=
  nvP2Art203P1Scope.mapSingleExplicit "发行可转换为股票的公司债券的，公司应当按照其转换办法向债券持有人换发股票，但债券持有人对转换股票或者不转换股票有选择权。法律、行政法规另有规定的除外。" [.clause]

@[legal_model] def nvP2Art204P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 204) "1" "公开发行公司债券的，应当为同期债券持有人设立债券持有人会议，并在债券募集办法中对债券持有人会议的召集程序、会议规则和其他重要事项作出规定。债券持有人会议可以对与债券持有人有利害关系的事项作出决议。")
    "公司法第 204 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 204 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art204P1Mapping : LegalModel.EnumerationMapping nvP2Art204P1Scope :=
  nvP2Art204P1Scope.mapSingleExplicit "公开发行公司债券的，应当为同期债券持有人设立债券持有人会议，并在债券募集办法中对债券持有人会议的召集程序、会议规则和其他重要事项作出规定。债券持有人会议可以对与债券持有人有利害关系的事项作出决议。" [.clause]

@[legal_model] def nvP2Art204P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 204) "2" "除公司债券募集办法另有约定外，债券持有人会议决议对同期全体债券持有人发生效力。")
    "公司法第 204 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 204 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art204P2Mapping : LegalModel.EnumerationMapping nvP2Art204P2Scope :=
  nvP2Art204P2Scope.mapSingleExplicit "除公司债券募集办法另有约定外，债券持有人会议决议对同期全体债券持有人发生效力。" [.clause]

@[legal_model] def nvP2Art205P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 205) "1" "公开发行公司债券的，发行人应当为债券持有人聘请债券受托管理人，由其为债券持有人办理受领清偿、债权保全、与债券相关的诉讼以及参与债务人破产程序等事项。")
    "公司法第 205 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 205 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art205P1Mapping : LegalModel.EnumerationMapping nvP2Art205P1Scope :=
  nvP2Art205P1Scope.mapSingleExplicit "公开发行公司债券的，发行人应当为债券持有人聘请债券受托管理人，由其为债券持有人办理受领清偿、债权保全、与债券相关的诉讼以及参与债务人破产程序等事项。" [.clause]

@[legal_model] def nvP2Art206P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 206) "1" "债券受托管理人应当勤勉尽责，公正履行受托管理职责，不得损害债券持有人利益。")
    "公司法第 206 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 206 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art206P1Mapping : LegalModel.EnumerationMapping nvP2Art206P1Scope :=
  nvP2Art206P1Scope.mapSingleExplicit "债券受托管理人应当勤勉尽责，公正履行受托管理职责，不得损害债券持有人利益。" [.clause]

@[legal_model] def nvP2Art206P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 206) "2" "受托管理人与债券持有人存在利益冲突可能损害债券持有人利益的，债券持有人会议可以决议变更债券受托管理人。")
    "公司法第 206 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 206 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art206P2Mapping : LegalModel.EnumerationMapping nvP2Art206P2Scope :=
  nvP2Art206P2Scope.mapSingleExplicit "受托管理人与债券持有人存在利益冲突可能损害债券持有人利益的，债券持有人会议可以决议变更债券受托管理人。" [.clause]

@[legal_model] def nvP2Art206P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 206) "3" "债券受托管理人违反法律、行政法规或者债券持有人会议决议，损害债券持有人利益的，应当承担赔偿责任。")
    "公司法第 206 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 206 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art206P3Mapping : LegalModel.EnumerationMapping nvP2Art206P3Scope :=
  nvP2Art206P3Scope.mapSingleExplicit "债券受托管理人违反法律、行政法规或者债券持有人会议决议，损害债券持有人利益的，应当承担赔偿责任。" [.clause]

@[legal_model] def nvP2Art207P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 207) "1" "公司应当依照法律、行政法规和国务院财政部门的规定建立本公司的财务、会计制度。")
    "公司法第 207 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 207 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art207P1Mapping : LegalModel.EnumerationMapping nvP2Art207P1Scope :=
  nvP2Art207P1Scope.mapSingleExplicit "公司应当依照法律、行政法规和国务院财政部门的规定建立本公司的财务、会计制度。" [.clause]

@[legal_model] def nvP2Art208P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 208) "1" "公司应当在每一会计年度终了时编制财务会计报告，并依法经会计师事务所审计。")
    "公司法第 208 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 208 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art208P1Mapping : LegalModel.EnumerationMapping nvP2Art208P1Scope :=
  nvP2Art208P1Scope.mapSingleExplicit "公司应当在每一会计年度终了时编制财务会计报告，并依法经会计师事务所审计。" [.clause]

@[legal_model] def nvP2Art208P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 208) "2" "财务会计报告应当依照法律、行政法规和国务院财政部门的规定制作。")
    "公司法第 208 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 208 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art208P2Mapping : LegalModel.EnumerationMapping nvP2Art208P2Scope :=
  nvP2Art208P2Scope.mapSingleExplicit "财务会计报告应当依照法律、行政法规和国务院财政部门的规定制作。" [.clause]

@[legal_model] def nvP2Art209P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 209) "1" "有限责任公司应当按照公司章程规定的期限将财务会计报告送交各股东。")
    "公司法第 209 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 209 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art209P1Mapping : LegalModel.EnumerationMapping nvP2Art209P1Scope :=
  nvP2Art209P1Scope.mapSingleExplicit "有限责任公司应当按照公司章程规定的期限将财务会计报告送交各股东。" [.clause]

@[legal_model] def nvP2Art209P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 209) "2" "股份有限公司的财务会计报告应当在召开股东会年会的二十日前置备于本公司，供股东查阅；公开发行股份的股份有限公司应当公告其财务会计报告。")
    "公司法第 209 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 209 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art209P2Mapping : LegalModel.EnumerationMapping nvP2Art209P2Scope :=
  nvP2Art209P2Scope.mapSingleExplicit "股份有限公司的财务会计报告应当在召开股东会年会的二十日前置备于本公司，供股东查阅；公开发行股份的股份有限公司应当公告其财务会计报告。" [.clause]

@[legal_model] def nvP2Art210P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 210) "1" "公司分配当年税后利润时，应当提取利润的百分之十列入公司法定公积金。公司法定公积金累计额为公司注册资本的百分之五十以上的，可以不再提取。")
    "公司法第 210 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 210 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art210P1Mapping : LegalModel.EnumerationMapping nvP2Art210P1Scope :=
  nvP2Art210P1Scope.mapSingleExplicit "公司分配当年税后利润时，应当提取利润的百分之十列入公司法定公积金。公司法定公积金累计额为公司注册资本的百分之五十以上的，可以不再提取。" [.clause]

@[legal_model] def nvP2Art210P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 210) "2" "公司的法定公积金不足以弥补以前年度亏损的，在依照前款规定提取法定公积金之前，应当先用当年利润弥补亏损。")
    "公司法第 210 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 210 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art210P2Mapping : LegalModel.EnumerationMapping nvP2Art210P2Scope :=
  nvP2Art210P2Scope.mapSingleExplicit "公司的法定公积金不足以弥补以前年度亏损的，在依照前款规定提取法定公积金之前，应当先用当年利润弥补亏损。" [.clause]

@[legal_model] def nvP2Art210P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 210) "3" "公司从税后利润中提取法定公积金后，经股东会决议，还可以从税后利润中提取任意公积金。")
    "公司法第 210 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 210 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art210P3Mapping : LegalModel.EnumerationMapping nvP2Art210P3Scope :=
  nvP2Art210P3Scope.mapSingleExplicit "公司从税后利润中提取法定公积金后，经股东会决议，还可以从税后利润中提取任意公积金。" [.clause]

@[legal_model] def nvP2Art210P4Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 210) "4" "公司弥补亏损和提取公积金后所余税后利润，有限责任公司按照股东实缴的出资比例分配利润，全体股东约定不按照出资比例分配利润的除外；股份有限公司按照股东所持有的股份比例分配利润，公司章程另有规定的除外。")
    "公司法第 210 条第 4 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 210 条第 4 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art210P4Mapping : LegalModel.EnumerationMapping nvP2Art210P4Scope :=
  nvP2Art210P4Scope.mapSingleExplicit "公司弥补亏损和提取公积金后所余税后利润，有限责任公司按照股东实缴的出资比例分配利润，全体股东约定不按照出资比例分配利润的除外；股份有限公司按照股东所持有的股份比例分配利润，公司章程另有规定的除外。" [.clause]

@[legal_model] def nvP2Art210P5Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 210) "5" "公司持有的本公司股份不得分配利润。")
    "公司法第 210 条第 5 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 210 条第 5 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art210P5Mapping : LegalModel.EnumerationMapping nvP2Art210P5Scope :=
  nvP2Art210P5Scope.mapSingleExplicit "公司持有的本公司股份不得分配利润。" [.clause]

@[legal_model] def nvP2Art211P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 211) "1" "公司违反本法规定向股东分配利润的，股东应当将违反规定分配的利润退还公司；给公司造成损失的，股东及负有责任的董事、监事、高级管理人员应当承担赔偿责任。")
    "公司法第 211 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 211 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art211P1Mapping : LegalModel.EnumerationMapping nvP2Art211P1Scope :=
  nvP2Art211P1Scope.mapSingleExplicit "公司违反本法规定向股东分配利润的，股东应当将违反规定分配的利润退还公司；给公司造成损失的，股东及负有责任的董事、监事、高级管理人员应当承担赔偿责任。" [.clause]

@[legal_model] def nvP2Art212P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 212) "1" "股东会作出分配利润的决议的，董事会应当在股东会决议作出之日起六个月内进行分配。")
    "公司法第 212 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 212 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art212P1Mapping : LegalModel.EnumerationMapping nvP2Art212P1Scope :=
  nvP2Art212P1Scope.mapSingleExplicit "股东会作出分配利润的决议的，董事会应当在股东会决议作出之日起六个月内进行分配。" [.clause]

@[legal_model] def nvP2Art213P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 213) "1" "公司以超过股票票面金额的发行价格发行股份所得的溢价款、发行无面额股所得股款未计入注册资本的金额以及国务院财政部门规定列入资本公积金的其他项目，应当列为公司资本公积金。")
    "公司法第 213 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 213 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art213P1Mapping : LegalModel.EnumerationMapping nvP2Art213P1Scope :=
  nvP2Art213P1Scope.mapSingleExplicit "公司以超过股票票面金额的发行价格发行股份所得的溢价款、发行无面额股所得股款未计入注册资本的金额以及国务院财政部门规定列入资本公积金的其他项目，应当列为公司资本公积金。" [.clause]

@[legal_model] def nvP2Art214P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 214) "1" "公司的公积金用于弥补公司的亏损、扩大公司生产经营或者转为增加公司注册资本。")
    "公司法第 214 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 214 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art214P1Mapping : LegalModel.EnumerationMapping nvP2Art214P1Scope :=
  nvP2Art214P1Scope.mapSingleExplicit "公司的公积金用于弥补公司的亏损、扩大公司生产经营或者转为增加公司注册资本。" [.clause]

@[legal_model] def nvP2Art214P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 214) "2" "公积金弥补公司亏损，应当先使用任意公积金和法定公积金；仍不能弥补的，可以按照规定使用资本公积金。")
    "公司法第 214 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 214 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art214P2Mapping : LegalModel.EnumerationMapping nvP2Art214P2Scope :=
  nvP2Art214P2Scope.mapSingleExplicit "公积金弥补公司亏损，应当先使用任意公积金和法定公积金；仍不能弥补的，可以按照规定使用资本公积金。" [.clause]

@[legal_model] def nvP2Art214P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 214) "3" "法定公积金转为增加注册资本时，所留存的该项公积金不得少于转增前公司注册资本的百分之二十五。")
    "公司法第 214 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 214 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art214P3Mapping : LegalModel.EnumerationMapping nvP2Art214P3Scope :=
  nvP2Art214P3Scope.mapSingleExplicit "法定公积金转为增加注册资本时，所留存的该项公积金不得少于转增前公司注册资本的百分之二十五。" [.clause]

@[legal_model] def nvP2Art215P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 215) "1" "公司聘用、解聘承办公司审计业务的会计师事务所，按照公司章程的规定，由股东会、董事会或者监事会决定。")
    "公司法第 215 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 215 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art215P1Mapping : LegalModel.EnumerationMapping nvP2Art215P1Scope :=
  nvP2Art215P1Scope.mapSingleExplicit "公司聘用、解聘承办公司审计业务的会计师事务所，按照公司章程的规定，由股东会、董事会或者监事会决定。" [.clause]

@[legal_model] def nvP2Art215P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 215) "2" "公司股东会、董事会或者监事会就解聘会计师事务所进行表决时，应当允许会计师事务所陈述意见。")
    "公司法第 215 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 215 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art215P2Mapping : LegalModel.EnumerationMapping nvP2Art215P2Scope :=
  nvP2Art215P2Scope.mapSingleExplicit "公司股东会、董事会或者监事会就解聘会计师事务所进行表决时，应当允许会计师事务所陈述意见。" [.clause]

@[legal_model] def nvP2Art216P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 216) "1" "公司应当向聘用的会计师事务所提供真实、完整的会计凭证、会计账簿、财务会计报告及其他会计资料，不得拒绝、隐匿、谎报。")
    "公司法第 216 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 216 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art216P1Mapping : LegalModel.EnumerationMapping nvP2Art216P1Scope :=
  nvP2Art216P1Scope.mapSingleExplicit "公司应当向聘用的会计师事务所提供真实、完整的会计凭证、会计账簿、财务会计报告及其他会计资料，不得拒绝、隐匿、谎报。" [.clause]

@[legal_model] def nvP2Art217P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 217) "1" "公司除法定的会计账簿外，不得另立会计账簿。")
    "公司法第 217 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 217 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art217P1Mapping : LegalModel.EnumerationMapping nvP2Art217P1Scope :=
  nvP2Art217P1Scope.mapSingleExplicit "公司除法定的会计账簿外，不得另立会计账簿。" [.clause]

@[legal_model] def nvP2Art217P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 217) "2" "对公司资金，不得以任何个人名义开立账户存储。")
    "公司法第 217 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 217 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art217P2Mapping : LegalModel.EnumerationMapping nvP2Art217P2Scope :=
  nvP2Art217P2Scope.mapSingleExplicit "对公司资金，不得以任何个人名义开立账户存储。" [.clause]

@[legal_model] def nvP2Art218P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 218) "1" "公司合并可以采取吸收合并或者新设合并。")
    "公司法第 218 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 218 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art218P1Mapping : LegalModel.EnumerationMapping nvP2Art218P1Scope :=
  nvP2Art218P1Scope.mapSingleExplicit "公司合并可以采取吸收合并或者新设合并。" [.clause]

@[legal_model] def nvP2Art218P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 218) "2" "一个公司吸收其他公司为吸收合并，被吸收的公司解散。两个以上公司合并设立一个新的公司为新设合并，合并各方解散。")
    "公司法第 218 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 218 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art218P2Mapping : LegalModel.EnumerationMapping nvP2Art218P2Scope :=
  nvP2Art218P2Scope.mapSingleExplicit "一个公司吸收其他公司为吸收合并，被吸收的公司解散。两个以上公司合并设立一个新的公司为新设合并，合并各方解散。" [.clause]

@[legal_model] def nvP2Art219P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 219) "1" "公司与其持股百分之九十以上的公司合并，被合并的公司不需经股东会决议，但应当通知其他股东，其他股东有权请求公司按照合理的价格收购其股权或者股份。")
    "公司法第 219 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 219 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art219P1Mapping : LegalModel.EnumerationMapping nvP2Art219P1Scope :=
  nvP2Art219P1Scope.mapSingleExplicit "公司与其持股百分之九十以上的公司合并，被合并的公司不需经股东会决议，但应当通知其他股东，其他股东有权请求公司按照合理的价格收购其股权或者股份。" [.clause]

@[legal_model] def nvP2Art219P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 219) "2" "公司合并支付的价款不超过本公司净资产百分之十的，可以不经股东会决议；但是，公司章程另有规定的除外。")
    "公司法第 219 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 219 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art219P2Mapping : LegalModel.EnumerationMapping nvP2Art219P2Scope :=
  nvP2Art219P2Scope.mapSingleExplicit "公司合并支付的价款不超过本公司净资产百分之十的，可以不经股东会决议；但是，公司章程另有规定的除外。" [.clause]

@[legal_model] def nvP2Art219P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 219) "3" "公司依照前两款规定合并不经股东会决议的，应当经董事会决议。")
    "公司法第 219 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 219 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art219P3Mapping : LegalModel.EnumerationMapping nvP2Art219P3Scope :=
  nvP2Art219P3Scope.mapSingleExplicit "公司依照前两款规定合并不经股东会决议的，应当经董事会决议。" [.clause]

@[legal_model] def nvP2Art220P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 220) "1" "公司合并，应当由合并各方签订合并协议，并编制资产负债表及财产清单。公司应当自作出合并决议之日起十日内通知债权人，并于三十日内在报纸上或者国家企业信用信息公示系统公告。债权人自接到通知之日起三十日内，未接到通知的自公告之日起四十五日内，可以要求公司清偿债务或者提供相应的担保。")
    "公司法第 220 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 220 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art220P1Mapping : LegalModel.EnumerationMapping nvP2Art220P1Scope :=
  nvP2Art220P1Scope.mapSingleExplicit "公司合并，应当由合并各方签订合并协议，并编制资产负债表及财产清单。公司应当自作出合并决议之日起十日内通知债权人，并于三十日内在报纸上或者国家企业信用信息公示系统公告。债权人自接到通知之日起三十日内，未接到通知的自公告之日起四十五日内，可以要求公司清偿债务或者提供相应的担保。" [.clause]

@[legal_model] def nvP2Art221P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 221) "1" "公司合并时，合并各方的债权、债务，应当由合并后存续的公司或者新设的公司承继。")
    "公司法第 221 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 221 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art221P1Mapping : LegalModel.EnumerationMapping nvP2Art221P1Scope :=
  nvP2Art221P1Scope.mapSingleExplicit "公司合并时，合并各方的债权、债务，应当由合并后存续的公司或者新设的公司承继。" [.clause]

@[legal_model] def nvP2Art222P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 222) "1" "公司分立，其财产作相应的分割。")
    "公司法第 222 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 222 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art222P1Mapping : LegalModel.EnumerationMapping nvP2Art222P1Scope :=
  nvP2Art222P1Scope.mapSingleExplicit "公司分立，其财产作相应的分割。" [.clause]

@[legal_model] def nvP2Art222P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 222) "2" "公司分立，应当编制资产负债表及财产清单。公司应当自作出分立决议之日起十日内通知债权人，并于三十日内在报纸上或者国家企业信用信息公示系统公告。")
    "公司法第 222 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 222 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art222P2Mapping : LegalModel.EnumerationMapping nvP2Art222P2Scope :=
  nvP2Art222P2Scope.mapSingleExplicit "公司分立，应当编制资产负债表及财产清单。公司应当自作出分立决议之日起十日内通知债权人，并于三十日内在报纸上或者国家企业信用信息公示系统公告。" [.clause]

@[legal_model] def nvP2Art223P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 223) "1" "公司分立前的债务由分立后的公司承担连带责任。但是，公司在分立前与债权人就债务清偿达成的书面协议另有约定的除外。")
    "公司法第 223 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 223 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art223P1Mapping : LegalModel.EnumerationMapping nvP2Art223P1Scope :=
  nvP2Art223P1Scope.mapSingleExplicit "公司分立前的债务由分立后的公司承担连带责任。但是，公司在分立前与债权人就债务清偿达成的书面协议另有约定的除外。" [.clause]

@[legal_model] def nvP2Art225P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 225) "1" "公司依照本法第二百一十四条第二款的规定弥补亏损后，仍有亏损的，可以减少注册资本弥补亏损。减少注册资本弥补亏损的，公司不得向股东分配，也不得免除股东缴纳出资或者股款的义务。")
    "公司法第 225 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 225 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art225P1Mapping : LegalModel.EnumerationMapping nvP2Art225P1Scope :=
  nvP2Art225P1Scope.mapSingleExplicit "公司依照本法第二百一十四条第二款的规定弥补亏损后，仍有亏损的，可以减少注册资本弥补亏损。减少注册资本弥补亏损的，公司不得向股东分配，也不得免除股东缴纳出资或者股款的义务。" [.clause]

@[legal_model] def nvP2Art225P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 225) "2" "依照前款规定减少注册资本的，不适用前条第二款的规定，但应当自股东会作出减少注册资本决议之日起三十日内在报纸上或者国家企业信用信息公示系统公告。")
    "公司法第 225 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 225 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art225P2Mapping : LegalModel.EnumerationMapping nvP2Art225P2Scope :=
  nvP2Art225P2Scope.mapSingleExplicit "依照前款规定减少注册资本的，不适用前条第二款的规定，但应当自股东会作出减少注册资本决议之日起三十日内在报纸上或者国家企业信用信息公示系统公告。" [.clause]

@[legal_model] def nvP2Art225P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 225) "3" "公司依照前两款的规定减少注册资本后，在法定公积金和任意公积金累计额达到公司注册资本百分之五十前，不得分配利润。")
    "公司法第 225 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 225 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art225P3Mapping : LegalModel.EnumerationMapping nvP2Art225P3Scope :=
  nvP2Art225P3Scope.mapSingleExplicit "公司依照前两款的规定减少注册资本后，在法定公积金和任意公积金累计额达到公司注册资本百分之五十前，不得分配利润。" [.clause]

@[legal_model] def nvP2Art226P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 226) "1" "违反本法规定减少注册资本的，股东应当退还其收到的资金，减免股东出资的应当恢复原状；给公司造成损失的，股东及负有责任的董事、监事、高级管理人员应当承担赔偿责任。")
    "公司法第 226 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 226 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art226P1Mapping : LegalModel.EnumerationMapping nvP2Art226P1Scope :=
  nvP2Art226P1Scope.mapSingleExplicit "违反本法规定减少注册资本的，股东应当退还其收到的资金，减免股东出资的应当恢复原状；给公司造成损失的，股东及负有责任的董事、监事、高级管理人员应当承担赔偿责任。" [.clause]

@[legal_model] def nvP2Art227P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 227) "1" "有限责任公司增加注册资本时，股东在同等条件下有权优先按照实缴的出资比例认缴出资。但是，全体股东约定不按照出资比例优先认缴出资的除外。")
    "公司法第 227 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 227 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art227P1Mapping : LegalModel.EnumerationMapping nvP2Art227P1Scope :=
  nvP2Art227P1Scope.mapSingleExplicit "有限责任公司增加注册资本时，股东在同等条件下有权优先按照实缴的出资比例认缴出资。但是，全体股东约定不按照出资比例优先认缴出资的除外。" [.clause]

@[legal_model] def nvP2Art227P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 227) "2" "股份有限公司为增加注册资本发行新股时，股东不享有优先认购权，公司章程另有规定或者股东会决议决定股东享有优先认购权的除外。")
    "公司法第 227 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 227 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art227P2Mapping : LegalModel.EnumerationMapping nvP2Art227P2Scope :=
  nvP2Art227P2Scope.mapSingleExplicit "股份有限公司为增加注册资本发行新股时，股东不享有优先认购权，公司章程另有规定或者股东会决议决定股东享有优先认购权的除外。" [.clause]

@[legal_model] def nvP2Art228P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 228) "1" "有限责任公司增加注册资本时，股东认缴新增资本的出资，依照本法设立有限责任公司缴纳出资的有关规定执行。")
    "公司法第 228 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 228 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art228P1Mapping : LegalModel.EnumerationMapping nvP2Art228P1Scope :=
  nvP2Art228P1Scope.mapSingleExplicit "有限责任公司增加注册资本时，股东认缴新增资本的出资，依照本法设立有限责任公司缴纳出资的有关规定执行。" [.clause]

@[legal_model] def nvP2Art228P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 228) "2" "股份有限公司为增加注册资本发行新股时，股东认购新股，依照本法设立股份有限公司缴纳股款的有关规定执行。")
    "公司法第 228 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 228 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art228P2Mapping : LegalModel.EnumerationMapping nvP2Art228P2Scope :=
  nvP2Art228P2Scope.mapSingleExplicit "股份有限公司为增加注册资本发行新股时，股东认购新股，依照本法设立股份有限公司缴纳股款的有关规定执行。" [.clause]

@[legal_model] def nvP2Art229P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 229) "1" "公司因下列原因解散：\n（一）公司章程规定的营业期限届满或者公司章程规定的其他解散事由出现；\n（二）股东会决议解散；\n（三）因公司合并或者分立需要解散；\n（四）依法被吊销营业执照、责令关闭或者被撤销；\n（五）人民法院依照本法第二百三十一条的规定予以解散。")
    "公司法第 229 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 229 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art229P1Mapping : LegalModel.EnumerationMapping nvP2Art229P1Scope :=
  nvP2Art229P1Scope.mapSingleExplicit "公司因下列原因解散：\n（一）公司章程规定的营业期限届满或者公司章程规定的其他解散事由出现；\n（二）股东会决议解散；\n（三）因公司合并或者分立需要解散；\n（四）依法被吊销营业执照、责令关闭或者被撤销；\n（五）人民法院依照本法第二百三十一条的规定予以解散。" [.clause]

@[legal_model] def nvP2Art229P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 229) "2" "公司出现前款规定的解散事由，应当在十日内将解散事由通过国家企业信用信息公示系统予以公示。")
    "公司法第 229 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 229 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art229P2Mapping : LegalModel.EnumerationMapping nvP2Art229P2Scope :=
  nvP2Art229P2Scope.mapSingleExplicit "公司出现前款规定的解散事由，应当在十日内将解散事由通过国家企业信用信息公示系统予以公示。" [.clause]

@[legal_model] def nvP2Art230P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 230) "1" "公司有前条第一款第一项、第二项情形，且尚未向股东分配财产的，可以通过修改公司章程或者经股东会决议而存续。")
    "公司法第 230 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 230 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art230P1Mapping : LegalModel.EnumerationMapping nvP2Art230P1Scope :=
  nvP2Art230P1Scope.mapSingleExplicit "公司有前条第一款第一项、第二项情形，且尚未向股东分配财产的，可以通过修改公司章程或者经股东会决议而存续。" [.clause]

@[legal_model] def nvP2Art230P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 230) "2" "依照前款规定修改公司章程或者经股东会决议，有限责任公司须经持有三分之二以上表决权的股东通过，股份有限公司须经出席股东会会议的股东所持表决权的三分之二以上通过。")
    "公司法第 230 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 230 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art230P2Mapping : LegalModel.EnumerationMapping nvP2Art230P2Scope :=
  nvP2Art230P2Scope.mapSingleExplicit "依照前款规定修改公司章程或者经股东会决议，有限责任公司须经持有三分之二以上表决权的股东通过，股份有限公司须经出席股东会会议的股东所持表决权的三分之二以上通过。" [.clause]

@[legal_model] def nvP2Art231P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 231) "1" "公司经营管理发生严重困难，继续存续会使股东利益受到重大损失，通过其他途径不能解决的，持有公司百分之十以上表决权的股东，可以请求人民法院解散公司。")
    "公司法第 231 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 231 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art231P1Mapping : LegalModel.EnumerationMapping nvP2Art231P1Scope :=
  nvP2Art231P1Scope.mapSingleExplicit "公司经营管理发生严重困难，继续存续会使股东利益受到重大损失，通过其他途径不能解决的，持有公司百分之十以上表决权的股东，可以请求人民法院解散公司。" [.clause]

@[legal_model] def nvP2Art232P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 232) "1" "公司因本法第二百二十九条第一款第一项、第二项、第四项、第五项规定而解散的，应当清算。董事为公司清算义务人，应当在解散事由出现之日起十五日内组成清算组进行清算。")
    "公司法第 232 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 232 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art232P1Mapping : LegalModel.EnumerationMapping nvP2Art232P1Scope :=
  nvP2Art232P1Scope.mapSingleExplicit "公司因本法第二百二十九条第一款第一项、第二项、第四项、第五项规定而解散的，应当清算。董事为公司清算义务人，应当在解散事由出现之日起十五日内组成清算组进行清算。" [.clause]

@[legal_model] def nvP2Art232P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 232) "2" "清算组由董事组成，但是公司章程另有规定或者股东会决议另选他人的除外。")
    "公司法第 232 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 232 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art232P2Mapping : LegalModel.EnumerationMapping nvP2Art232P2Scope :=
  nvP2Art232P2Scope.mapSingleExplicit "清算组由董事组成，但是公司章程另有规定或者股东会决议另选他人的除外。" [.clause]

@[legal_model] def nvP2Art232P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 232) "3" "清算义务人未及时履行清算义务，给公司或者债权人造成损失的，应当承担赔偿责任。")
    "公司法第 232 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 232 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art232P3Mapping : LegalModel.EnumerationMapping nvP2Art232P3Scope :=
  nvP2Art232P3Scope.mapSingleExplicit "清算义务人未及时履行清算义务，给公司或者债权人造成损失的，应当承担赔偿责任。" [.clause]

@[legal_model] def nvP2Art233P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 233) "1" "公司依照前条第一款的规定应当清算，逾期不成立清算组进行清算或者成立清算组后不清算的，利害关系人可以申请人民法院指定有关人员组成清算组进行清算。人民法院应当受理该申请，并及时组织清算组进行清算。")
    "公司法第 233 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 233 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art233P1Mapping : LegalModel.EnumerationMapping nvP2Art233P1Scope :=
  nvP2Art233P1Scope.mapSingleExplicit "公司依照前条第一款的规定应当清算，逾期不成立清算组进行清算或者成立清算组后不清算的，利害关系人可以申请人民法院指定有关人员组成清算组进行清算。人民法院应当受理该申请，并及时组织清算组进行清算。" [.clause]

@[legal_model] def nvP2Art233P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 233) "2" "公司因本法第二百二十九条第一款第四项的规定而解散的，作出吊销营业执照、责令关闭或者撤销决定的部门或者公司登记机关，可以申请人民法院指定有关人员组成清算组进行清算。")
    "公司法第 233 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 233 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art233P2Mapping : LegalModel.EnumerationMapping nvP2Art233P2Scope :=
  nvP2Art233P2Scope.mapSingleExplicit "公司因本法第二百二十九条第一款第四项的规定而解散的，作出吊销营业执照、责令关闭或者撤销决定的部门或者公司登记机关，可以申请人民法院指定有关人员组成清算组进行清算。" [.clause]

@[legal_model] def nvP2Art234P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 234) "1" "清算组在清算期间行使下列职权：\n（一）清理公司财产，分别编制资产负债表和财产清单；\n（二）通知、公告债权人；\n（三）处理与清算有关的公司未了结的业务；\n（四）清缴所欠税款以及清算过程中产生的税款；\n（五）清理债权、债务；\n（六）分配公司清偿债务后的剩余财产；\n（七）代表公司参与民事诉讼活动。")
    "公司法第 234 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 234 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art234P1Mapping : LegalModel.EnumerationMapping nvP2Art234P1Scope :=
  nvP2Art234P1Scope.mapSingleExplicit "清算组在清算期间行使下列职权：\n（一）清理公司财产，分别编制资产负债表和财产清单；\n（二）通知、公告债权人；\n（三）处理与清算有关的公司未了结的业务；\n（四）清缴所欠税款以及清算过程中产生的税款；\n（五）清理债权、债务；\n（六）分配公司清偿债务后的剩余财产；\n（七）代表公司参与民事诉讼活动。" [.clause]

@[legal_model] def nvP2Art235P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 235) "1" "清算组应当自成立之日起十日内通知债权人，并于六十日内在报纸上或者国家企业信用信息公示系统公告。债权人应当自接到通知之日起三十日内，未接到通知的自公告之日起四十五日内，向清算组申报其债权。")
    "公司法第 235 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 235 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art235P1Mapping : LegalModel.EnumerationMapping nvP2Art235P1Scope :=
  nvP2Art235P1Scope.mapSingleExplicit "清算组应当自成立之日起十日内通知债权人，并于六十日内在报纸上或者国家企业信用信息公示系统公告。债权人应当自接到通知之日起三十日内，未接到通知的自公告之日起四十五日内，向清算组申报其债权。" [.clause]

@[legal_model] def nvP2Art235P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 235) "2" "债权人申报债权，应当说明债权的有关事项，并提供证明材料。清算组应当对债权进行登记。")
    "公司法第 235 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 235 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art235P2Mapping : LegalModel.EnumerationMapping nvP2Art235P2Scope :=
  nvP2Art235P2Scope.mapSingleExplicit "债权人申报债权，应当说明债权的有关事项，并提供证明材料。清算组应当对债权进行登记。" [.clause]

@[legal_model] def nvP2Art235P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 235) "3" "在申报债权期间，清算组不得对债权人进行清偿。")
    "公司法第 235 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 235 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art235P3Mapping : LegalModel.EnumerationMapping nvP2Art235P3Scope :=
  nvP2Art235P3Scope.mapSingleExplicit "在申报债权期间，清算组不得对债权人进行清偿。" [.clause]

@[legal_model] def nvP2Art236P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 236) "1" "清算组在清理公司财产、编制资产负债表和财产清单后，应当制订清算方案，并报股东会或者人民法院确认。")
    "公司法第 236 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 236 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art236P1Mapping : LegalModel.EnumerationMapping nvP2Art236P1Scope :=
  nvP2Art236P1Scope.mapSingleExplicit "清算组在清理公司财产、编制资产负债表和财产清单后，应当制订清算方案，并报股东会或者人民法院确认。" [.clause]

@[legal_model] def nvP2Art236P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 236) "2" "公司财产在分别支付清算费用、职工的工资、社会保险费用和法定补偿金，缴纳所欠税款，清偿公司债务后的剩余财产，有限责任公司按照股东的出资比例分配，股份有限公司按照股东持有的股份比例分配。")
    "公司法第 236 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 236 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art236P2Mapping : LegalModel.EnumerationMapping nvP2Art236P2Scope :=
  nvP2Art236P2Scope.mapSingleExplicit "公司财产在分别支付清算费用、职工的工资、社会保险费用和法定补偿金，缴纳所欠税款，清偿公司债务后的剩余财产，有限责任公司按照股东的出资比例分配，股份有限公司按照股东持有的股份比例分配。" [.clause]

@[legal_model] def nvP2Art236P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 236) "3" "清算期间，公司存续，但不得开展与清算无关的经营活动。公司财产在未依照前款规定清偿前，不得分配给股东。")
    "公司法第 236 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 236 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art236P3Mapping : LegalModel.EnumerationMapping nvP2Art236P3Scope :=
  nvP2Art236P3Scope.mapSingleExplicit "清算期间，公司存续，但不得开展与清算无关的经营活动。公司财产在未依照前款规定清偿前，不得分配给股东。" [.clause]

@[legal_model] def nvP2Art237P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 237) "1" "清算组在清理公司财产、编制资产负债表和财产清单后，发现公司财产不足清偿债务的，应当依法向人民法院申请破产清算。")
    "公司法第 237 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 237 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art237P1Mapping : LegalModel.EnumerationMapping nvP2Art237P1Scope :=
  nvP2Art237P1Scope.mapSingleExplicit "清算组在清理公司财产、编制资产负债表和财产清单后，发现公司财产不足清偿债务的，应当依法向人民法院申请破产清算。" [.clause]

@[legal_model] def nvP2Art237P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 237) "2" "人民法院受理破产申请后，清算组应当将清算事务移交给人民法院指定的破产管理人。")
    "公司法第 237 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 237 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art237P2Mapping : LegalModel.EnumerationMapping nvP2Art237P2Scope :=
  nvP2Art237P2Scope.mapSingleExplicit "人民法院受理破产申请后，清算组应当将清算事务移交给人民法院指定的破产管理人。" [.clause]

@[legal_model] def nvP2Art238P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 238) "1" "清算组成员履行清算职责，负有忠实义务和勤勉义务。")
    "公司法第 238 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 238 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art238P1Mapping : LegalModel.EnumerationMapping nvP2Art238P1Scope :=
  nvP2Art238P1Scope.mapSingleExplicit "清算组成员履行清算职责，负有忠实义务和勤勉义务。" [.clause]

@[legal_model] def nvP2Art238P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 238) "2" "清算组成员怠于履行清算职责，给公司造成损失的，应当承担赔偿责任；因故意或者重大过失给债权人造成损失的，应当承担赔偿责任。")
    "公司法第 238 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 238 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art238P2Mapping : LegalModel.EnumerationMapping nvP2Art238P2Scope :=
  nvP2Art238P2Scope.mapSingleExplicit "清算组成员怠于履行清算职责，给公司造成损失的，应当承担赔偿责任；因故意或者重大过失给债权人造成损失的，应当承担赔偿责任。" [.clause]

@[legal_model] def nvP2Art239P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 239) "1" "公司清算结束后，清算组应当制作清算报告，报股东会或者人民法院确认，并报送公司登记机关，申请注销公司登记。")
    "公司法第 239 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 239 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art239P1Mapping : LegalModel.EnumerationMapping nvP2Art239P1Scope :=
  nvP2Art239P1Scope.mapSingleExplicit "公司清算结束后，清算组应当制作清算报告，报股东会或者人民法院确认，并报送公司登记机关，申请注销公司登记。" [.clause]

@[legal_model] def nvP2Art240P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 240) "1" "公司在存续期间未产生债务，或者已清偿全部债务的，经全体股东承诺，可以按照规定通过简易程序注销公司登记。")
    "公司法第 240 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 240 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art240P1Mapping : LegalModel.EnumerationMapping nvP2Art240P1Scope :=
  nvP2Art240P1Scope.mapSingleExplicit "公司在存续期间未产生债务，或者已清偿全部债务的，经全体股东承诺，可以按照规定通过简易程序注销公司登记。" [.clause]

@[legal_model] def nvP2Art240P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 240) "2" "通过简易程序注销公司登记，应当通过国家企业信用信息公示系统予以公告，公告期限不少于二十日。公告期限届满后，未有异议的，公司可以在二十日内向公司登记机关申请注销公司登记。")
    "公司法第 240 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 240 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art240P2Mapping : LegalModel.EnumerationMapping nvP2Art240P2Scope :=
  nvP2Art240P2Scope.mapSingleExplicit "通过简易程序注销公司登记，应当通过国家企业信用信息公示系统予以公告，公告期限不少于二十日。公告期限届满后，未有异议的，公司可以在二十日内向公司登记机关申请注销公司登记。" [.clause]

@[legal_model] def nvP2Art240P3Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 240) "3" "公司通过简易程序注销公司登记，股东对本条第一款规定的内容承诺不实的，应当对注销登记前的债务承担连带责任。")
    "公司法第 240 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 240 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art240P3Mapping : LegalModel.EnumerationMapping nvP2Art240P3Scope :=
  nvP2Art240P3Scope.mapSingleExplicit "公司通过简易程序注销公司登记，股东对本条第一款规定的内容承诺不实的，应当对注销登记前的债务承担连带责任。" [.clause]

@[legal_model] def nvP2Art241P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 241) "1" "公司被吊销营业执照、责令关闭或者被撤销，满三年未向公司登记机关申请注销公司登记的，公司登记机关可以通过国家企业信用信息公示系统予以公告，公告期限不少于六十日。公告期限届满后，未有异议的，公司登记机关可以注销公司登记。")
    "公司法第 241 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 241 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art241P1Mapping : LegalModel.EnumerationMapping nvP2Art241P1Scope :=
  nvP2Art241P1Scope.mapSingleExplicit "公司被吊销营业执照、责令关闭或者被撤销，满三年未向公司登记机关申请注销公司登记的，公司登记机关可以通过国家企业信用信息公示系统予以公告，公告期限不少于六十日。公告期限届满后，未有异议的，公司登记机关可以注销公司登记。" [.clause]

@[legal_model] def nvP2Art241P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 241) "2" "依照前款规定注销公司登记的，原公司股东、清算义务人的责任不受影响。")
    "公司法第 241 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 241 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art241P2Mapping : LegalModel.EnumerationMapping nvP2Art241P2Scope :=
  nvP2Art241P2Scope.mapSingleExplicit "依照前款规定注销公司登记的，原公司股东、清算义务人的责任不受影响。" [.clause]

@[legal_model] def nvP2Art242P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 242) "1" "公司被依法宣告破产的，依照有关企业破产的法律实施破产清算。")
    "公司法第 242 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 242 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art242P1Mapping : LegalModel.EnumerationMapping nvP2Art242P1Scope :=
  nvP2Art242P1Scope.mapSingleExplicit "公司被依法宣告破产的，依照有关企业破产的法律实施破产清算。" [.clause]

@[legal_model] def nvP2Art243P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 243) "1" "本法所称外国公司，是指依照外国法律在中华人民共和国境外设立的公司。")
    "公司法第 243 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 243 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art243P1Mapping : LegalModel.EnumerationMapping nvP2Art243P1Scope :=
  nvP2Art243P1Scope.mapSingleExplicit "本法所称外国公司，是指依照外国法律在中华人民共和国境外设立的公司。" [.clause]

@[legal_model] def nvP2Art244P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 244) "1" "外国公司在中华人民共和国境内设立分支机构，应当向中国主管机关提出申请，并提交其公司章程、所属国的公司登记证书等有关文件，经批准后，向公司登记机关依法办理登记，领取营业执照。")
    "公司法第 244 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 244 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art244P1Mapping : LegalModel.EnumerationMapping nvP2Art244P1Scope :=
  nvP2Art244P1Scope.mapSingleExplicit "外国公司在中华人民共和国境内设立分支机构，应当向中国主管机关提出申请，并提交其公司章程、所属国的公司登记证书等有关文件，经批准后，向公司登记机关依法办理登记，领取营业执照。" [.clause]

@[legal_model] def nvP2Art244P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 244) "2" "外国公司分支机构的审批办法由国务院另行规定。")
    "公司法第 244 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 244 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art244P2Mapping : LegalModel.EnumerationMapping nvP2Art244P2Scope :=
  nvP2Art244P2Scope.mapSingleExplicit "外国公司分支机构的审批办法由国务院另行规定。" [.clause]

@[legal_model] def nvP2Art245P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 245) "1" "外国公司在中华人民共和国境内设立分支机构，应当在中华人民共和国境内指定负责该分支机构的代表人或者代理人，并向该分支机构拨付与其所从事的经营活动相适应的资金。")
    "公司法第 245 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 245 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art245P1Mapping : LegalModel.EnumerationMapping nvP2Art245P1Scope :=
  nvP2Art245P1Scope.mapSingleExplicit "外国公司在中华人民共和国境内设立分支机构，应当在中华人民共和国境内指定负责该分支机构的代表人或者代理人，并向该分支机构拨付与其所从事的经营活动相适应的资金。" [.clause]

@[legal_model] def nvP2Art245P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 245) "2" "对外国公司分支机构的经营资金需要规定最低限额的，由国务院另行规定。")
    "公司法第 245 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 245 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art245P2Mapping : LegalModel.EnumerationMapping nvP2Art245P2Scope :=
  nvP2Art245P2Scope.mapSingleExplicit "对外国公司分支机构的经营资金需要规定最低限额的，由国务院另行规定。" [.clause]

@[legal_model] def nvP2Art246P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 246) "1" "外国公司的分支机构应当在其名称中标明该外国公司的国籍及责任形式。")
    "公司法第 246 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 246 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art246P1Mapping : LegalModel.EnumerationMapping nvP2Art246P1Scope :=
  nvP2Art246P1Scope.mapSingleExplicit "外国公司的分支机构应当在其名称中标明该外国公司的国籍及责任形式。" [.clause]

@[legal_model] def nvP2Art246P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 246) "2" "外国公司的分支机构应当在本机构中置备该外国公司章程。")
    "公司法第 246 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 246 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art246P2Mapping : LegalModel.EnumerationMapping nvP2Art246P2Scope :=
  nvP2Art246P2Scope.mapSingleExplicit "外国公司的分支机构应当在本机构中置备该外国公司章程。" [.clause]

@[legal_model] def nvP2Art247P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 247) "1" "外国公司在中华人民共和国境内设立的分支机构不具有中国法人资格。")
    "公司法第 247 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 247 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art247P1Mapping : LegalModel.EnumerationMapping nvP2Art247P1Scope :=
  nvP2Art247P1Scope.mapSingleExplicit "外国公司在中华人民共和国境内设立的分支机构不具有中国法人资格。" [.clause]

@[legal_model] def nvP2Art247P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 247) "2" "外国公司对其分支机构在中华人民共和国境内进行经营活动承担民事责任。")
    "公司法第 247 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 247 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art247P2Mapping : LegalModel.EnumerationMapping nvP2Art247P2Scope :=
  nvP2Art247P2Scope.mapSingleExplicit "外国公司对其分支机构在中华人民共和国境内进行经营活动承担民事责任。" [.clause]

@[legal_model] def nvP2Art248P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 248) "1" "经批准设立的外国公司分支机构，在中华人民共和国境内从事业务活动，应当遵守中国的法律，不得损害中国的社会公共利益，其合法权益受中国法律保护。")
    "公司法第 248 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 248 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art248P1Mapping : LegalModel.EnumerationMapping nvP2Art248P1Scope :=
  nvP2Art248P1Scope.mapSingleExplicit "经批准设立的外国公司分支机构，在中华人民共和国境内从事业务活动，应当遵守中国的法律，不得损害中国的社会公共利益，其合法权益受中国法律保护。" [.clause]

@[legal_model] def nvP2Art249P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 249) "1" "外国公司撤销其在中华人民共和国境内的分支机构时，应当依法清偿债务，依照本法有关公司清算程序的规定进行清算。未清偿债务之前，不得将其分支机构的财产转移至中华人民共和国境外。")
    "公司法第 249 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 249 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art249P1Mapping : LegalModel.EnumerationMapping nvP2Art249P1Scope :=
  nvP2Art249P1Scope.mapSingleExplicit "外国公司撤销其在中华人民共和国境内的分支机构时，应当依法清偿债务，依照本法有关公司清算程序的规定进行清算。未清偿债务之前，不得将其分支机构的财产转移至中华人民共和国境外。" [.clause]

@[legal_model] def nvP2Art250P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 250) "1" "违反本法规定，虚报注册资本、提交虚假材料或者采取其他欺诈手段隐瞒重要事实取得公司登记的，由公司登记机关责令改正，对虚报注册资本的公司，处以虚报注册资本金额百分之五以上百分之十五以下的罚款；对提交虚假材料或者采取其他欺诈手段隐瞒重要事实的公司，处以五万元以上二百万元以下的罚款；情节严重的，吊销营业执照；对直接负责的主管人员和其他直接责任人员处以三万元以上三十万元以下的罚款。")
    "公司法第 250 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 250 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art250P1Mapping : LegalModel.EnumerationMapping nvP2Art250P1Scope :=
  nvP2Art250P1Scope.mapSingleExplicit "违反本法规定，虚报注册资本、提交虚假材料或者采取其他欺诈手段隐瞒重要事实取得公司登记的，由公司登记机关责令改正，对虚报注册资本的公司，处以虚报注册资本金额百分之五以上百分之十五以下的罚款；对提交虚假材料或者采取其他欺诈手段隐瞒重要事实的公司，处以五万元以上二百万元以下的罚款；情节严重的，吊销营业执照；对直接负责的主管人员和其他直接责任人员处以三万元以上三十万元以下的罚款。" [.clause]

@[legal_model] def nvP2Art251P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 251) "1" "公司未依照本法第四十条规定公示有关信息或者不如实公示有关信息的，由公司登记机关责令改正，可以处以一万元以上五万元以下的罚款。情节严重的，处以五万元以上二十万元以下的罚款；对直接负责的主管人员和其他直接责任人员处以一万元以上十万元以下的罚款。")
    "公司法第 251 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 251 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art251P1Mapping : LegalModel.EnumerationMapping nvP2Art251P1Scope :=
  nvP2Art251P1Scope.mapSingleExplicit "公司未依照本法第四十条规定公示有关信息或者不如实公示有关信息的，由公司登记机关责令改正，可以处以一万元以上五万元以下的罚款。情节严重的，处以五万元以上二十万元以下的罚款；对直接负责的主管人员和其他直接责任人员处以一万元以上十万元以下的罚款。" [.clause]

@[legal_model] def nvP2Art252P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 252) "1" "公司的发起人、股东虚假出资，未交付或者未按期交付作为出资的货币或者非货币财产的，由公司登记机关责令改正，可以处以五万元以上二十万元以下的罚款；情节严重的，处以虚假出资或者未出资金额百分之五以上百分之十五以下的罚款；对直接负责的主管人员和其他直接责任人员处以一万元以上十万元以下的罚款。")
    "公司法第 252 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 252 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art252P1Mapping : LegalModel.EnumerationMapping nvP2Art252P1Scope :=
  nvP2Art252P1Scope.mapSingleExplicit "公司的发起人、股东虚假出资，未交付或者未按期交付作为出资的货币或者非货币财产的，由公司登记机关责令改正，可以处以五万元以上二十万元以下的罚款；情节严重的，处以虚假出资或者未出资金额百分之五以上百分之十五以下的罚款；对直接负责的主管人员和其他直接责任人员处以一万元以上十万元以下的罚款。" [.clause]

@[legal_model] def nvP2Art253P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 253) "1" "公司的发起人、股东在公司成立后，抽逃其出资的，由公司登记机关责令改正，处以所抽逃出资金额百分之五以上百分之十五以下的罚款；对直接负责的主管人员和其他直接责任人员处以三万元以上三十万元以下的罚款。")
    "公司法第 253 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 253 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art253P1Mapping : LegalModel.EnumerationMapping nvP2Art253P1Scope :=
  nvP2Art253P1Scope.mapSingleExplicit "公司的发起人、股东在公司成立后，抽逃其出资的，由公司登记机关责令改正，处以所抽逃出资金额百分之五以上百分之十五以下的罚款；对直接负责的主管人员和其他直接责任人员处以三万元以上三十万元以下的罚款。" [.clause]

@[legal_model] def nvP2Art254P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 254) "1" "有下列行为之一的，由县级以上人民政府财政部门依照《中华人民共和国会计法》等法律、行政法规的规定处罚：\n（一）在法定的会计账簿以外另立会计账簿；\n（二）提供存在虚假记载或者隐瞒重要事实的财务会计报告。")
    "公司法第 254 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 254 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art254P1Mapping : LegalModel.EnumerationMapping nvP2Art254P1Scope :=
  nvP2Art254P1Scope.mapSingleExplicit "有下列行为之一的，由县级以上人民政府财政部门依照《中华人民共和国会计法》等法律、行政法规的规定处罚：\n（一）在法定的会计账簿以外另立会计账簿；\n（二）提供存在虚假记载或者隐瞒重要事实的财务会计报告。" [.clause]

@[legal_model] def nvP2Art255P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 255) "1" "公司在合并、分立、减少注册资本或者进行清算时，不依照本法规定通知或者公告债权人的，由公司登记机关责令改正，对公司处以一万元以上十万元以下的罚款。")
    "公司法第 255 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 255 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art255P1Mapping : LegalModel.EnumerationMapping nvP2Art255P1Scope :=
  nvP2Art255P1Scope.mapSingleExplicit "公司在合并、分立、减少注册资本或者进行清算时，不依照本法规定通知或者公告债权人的，由公司登记机关责令改正，对公司处以一万元以上十万元以下的罚款。" [.clause]

@[legal_model] def nvP2Art256P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 256) "1" "公司在进行清算时，隐匿财产，对资产负债表或者财产清单作虚假记载，或者在未清偿债务前分配公司财产的，由公司登记机关责令改正，对公司处以隐匿财产或者未清偿债务前分配公司财产金额百分之五以上百分之十以下的罚款；对直接负责的主管人员和其他直接责任人员处以一万元以上十万元以下的罚款。")
    "公司法第 256 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 256 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art256P1Mapping : LegalModel.EnumerationMapping nvP2Art256P1Scope :=
  nvP2Art256P1Scope.mapSingleExplicit "公司在进行清算时，隐匿财产，对资产负债表或者财产清单作虚假记载，或者在未清偿债务前分配公司财产的，由公司登记机关责令改正，对公司处以隐匿财产或者未清偿债务前分配公司财产金额百分之五以上百分之十以下的罚款；对直接负责的主管人员和其他直接责任人员处以一万元以上十万元以下的罚款。" [.clause]

@[legal_model] def nvP2Art257P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 257) "1" "承担资产评估、验资或者验证的机构提供虚假材料或者提供有重大遗漏的报告的，由有关部门依照《中华人民共和国资产评估法》、《中华人民共和国注册会计师法》等法律、行政法规的规定处罚。")
    "公司法第 257 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 257 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art257P1Mapping : LegalModel.EnumerationMapping nvP2Art257P1Scope :=
  nvP2Art257P1Scope.mapSingleExplicit "承担资产评估、验资或者验证的机构提供虚假材料或者提供有重大遗漏的报告的，由有关部门依照《中华人民共和国资产评估法》、《中华人民共和国注册会计师法》等法律、行政法规的规定处罚。" [.clause]

@[legal_model] def nvP2Art257P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 257) "2" "承担资产评估、验资或者验证的机构因其出具的评估结果、验资或者验证证明不实，给公司债权人造成损失的，除能够证明自己没有过错的外，在其评估或者证明不实的金额范围内承担赔偿责任。")
    "公司法第 257 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 257 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art257P2Mapping : LegalModel.EnumerationMapping nvP2Art257P2Scope :=
  nvP2Art257P2Scope.mapSingleExplicit "承担资产评估、验资或者验证的机构因其出具的评估结果、验资或者验证证明不实，给公司债权人造成损失的，除能够证明自己没有过错的外，在其评估或者证明不实的金额范围内承担赔偿责任。" [.clause]

@[legal_model] def nvP2Art258P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 258) "1" "公司登记机关违反法律、行政法规规定未履行职责或者履行职责不当的，对负有责任的领导人员和直接责任人员依法给予政务处分。")
    "公司法第 258 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 258 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art258P1Mapping : LegalModel.EnumerationMapping nvP2Art258P1Scope :=
  nvP2Art258P1Scope.mapSingleExplicit "公司登记机关违反法律、行政法规规定未履行职责或者履行职责不当的，对负有责任的领导人员和直接责任人员依法给予政务处分。" [.clause]

@[legal_model] def nvP2Art259P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 259) "1" "未依法登记为有限责任公司或者股份有限公司，而冒用有限责任公司或者股份有限公司名义的，或者未依法登记为有限责任公司或者股份有限公司的分公司，而冒用有限责任公司或者股份有限公司的分公司名义的，由公司登记机关责令改正或者予以取缔，可以并处十万元以下的罚款。")
    "公司法第 259 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 259 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art259P1Mapping : LegalModel.EnumerationMapping nvP2Art259P1Scope :=
  nvP2Art259P1Scope.mapSingleExplicit "未依法登记为有限责任公司或者股份有限公司，而冒用有限责任公司或者股份有限公司名义的，或者未依法登记为有限责任公司或者股份有限公司的分公司，而冒用有限责任公司或者股份有限公司的分公司名义的，由公司登记机关责令改正或者予以取缔，可以并处十万元以下的罚款。" [.clause]

@[legal_model] def nvP2Art260P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 260) "1" "公司成立后无正当理由超过六个月未开业的，或者开业后自行停业连续六个月以上的，公司登记机关可以吊销营业执照，但公司依法办理歇业的除外。")
    "公司法第 260 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 260 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art260P1Mapping : LegalModel.EnumerationMapping nvP2Art260P1Scope :=
  nvP2Art260P1Scope.mapSingleExplicit "公司成立后无正当理由超过六个月未开业的，或者开业后自行停业连续六个月以上的，公司登记机关可以吊销营业执照，但公司依法办理歇业的除外。" [.clause]

@[legal_model] def nvP2Art260P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 260) "2" "公司登记事项发生变更时，未依照本法规定办理有关变更登记的，由公司登记机关责令限期登记；逾期不登记的，处以一万元以上十万元以下的罚款。")
    "公司法第 260 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 260 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art260P2Mapping : LegalModel.EnumerationMapping nvP2Art260P2Scope :=
  nvP2Art260P2Scope.mapSingleExplicit "公司登记事项发生变更时，未依照本法规定办理有关变更登记的，由公司登记机关责令限期登记；逾期不登记的，处以一万元以上十万元以下的罚款。" [.clause]

@[legal_model] def nvP2Art261P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 261) "1" "外国公司违反本法规定，擅自在中华人民共和国境内设立分支机构的，由公司登记机关责令改正或者关闭，可以并处五万元以上二十万元以下的罚款。")
    "公司法第 261 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 261 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art261P1Mapping : LegalModel.EnumerationMapping nvP2Art261P1Scope :=
  nvP2Art261P1Scope.mapSingleExplicit "外国公司违反本法规定，擅自在中华人民共和国境内设立分支机构的，由公司登记机关责令改正或者关闭，可以并处五万元以上二十万元以下的罚款。" [.clause]

@[legal_model] def nvP2Art262P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 262) "1" "利用公司名义从事危害国家安全、社会公共利益的严重违法行为的，吊销营业执照。")
    "公司法第 262 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 262 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art262P1Mapping : LegalModel.EnumerationMapping nvP2Art262P1Scope :=
  nvP2Art262P1Scope.mapSingleExplicit "利用公司名义从事危害国家安全、社会公共利益的严重违法行为的，吊销营业执照。" [.clause]

@[legal_model] def nvP2Art263P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 263) "1" "公司违反本法规定，应当承担民事赔偿责任和缴纳罚款、罚金的，其财产不足以支付时，先承担民事赔偿责任。")
    "公司法第 263 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 263 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art263P1Mapping : LegalModel.EnumerationMapping nvP2Art263P1Scope :=
  nvP2Art263P1Scope.mapSingleExplicit "公司违反本法规定，应当承担民事赔偿责任和缴纳罚款、罚金的，其财产不足以支付时，先承担民事赔偿责任。" [.clause]

@[legal_model] def nvP2Art264P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 264) "1" "违反本法规定，构成犯罪的，依法追究刑事责任。")
    "公司法第 264 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 264 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art264P1Mapping : LegalModel.EnumerationMapping nvP2Art264P1Scope :=
  nvP2Art264P1Scope.mapSingleExplicit "违反本法规定，构成犯罪的，依法追究刑事责任。" [.clause]

@[legal_model] def nvP2Art265P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 265) "1" "本法下列用语的含义：\n（一）高级管理人员，是指公司的经理、副经理、财务负责人，上市公司董事会秘书和公司章程规定的其他人员。\n（二）控股股东，是指其出资额占有限责任公司资本总额超过百分之五十或者其持有的股份占股份有限公司股本总额超过百分之五十的股东；出资额或者持有股份的比例虽然低于百分之五十，但依其出资额或者持有的股份所享有的表决权已足以对股东会的决议产生重大影响的股东。\n（三）实际控制人，是指通过投资关系、协议或者其他安排，能够实际支配公司行为的人。\n（四）关联关系，是指公司控股股东、实际控制人、董事、监事、高级管理人员与其直接或者间接控制的企业之间的关系，以及可能导致公司利益转移的其他关系。但是，国家控股的企业之间不仅因为同受国家控股而具有关联关系。")
    "公司法第 265 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 265 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art265P1Mapping : LegalModel.EnumerationMapping nvP2Art265P1Scope :=
  nvP2Art265P1Scope.mapSingleExplicit "本法下列用语的含义：\n（一）高级管理人员，是指公司的经理、副经理、财务负责人，上市公司董事会秘书和公司章程规定的其他人员。\n（二）控股股东，是指其出资额占有限责任公司资本总额超过百分之五十或者其持有的股份占股份有限公司股本总额超过百分之五十的股东；出资额或者持有股份的比例虽然低于百分之五十，但依其出资额或者持有的股份所享有的表决权已足以对股东会的决议产生重大影响的股东。\n（三）实际控制人，是指通过投资关系、协议或者其他安排，能够实际支配公司行为的人。\n（四）关联关系，是指公司控股股东、实际控制人、董事、监事、高级管理人员与其直接或者间接控制的企业之间的关系，以及可能导致公司利益转移的其他关系。但是，国家控股的企业之间不仅因为同受国家控股而具有关联关系。" [.clause]

@[legal_model] def nvP2Art266P1Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 266) "1" "本法自2024年7月1日起施行。")
    "公司法第 266 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 266 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art266P1Mapping : LegalModel.EnumerationMapping nvP2Art266P1Scope :=
  nvP2Art266P1Scope.mapSingleExplicit "本法自2024年7月1日起施行。" [.clause]

@[legal_model] def nvP2Art266P2Scope : LegalModel (List NormVerifyPart2Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 266) "2" "本法施行前已登记设立的公司，出资期限超过本法规定的期限的，除法律、行政法规或者国务院另有规定外，应当逐步调整至本法规定的期限以内；对于出资期限、出资额明显异常的，公司登记机关可以依法要求其及时调整。具体实施办法由国务院规定。")
    "公司法第 266 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 266 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP2Art266P2Mapping : LegalModel.EnumerationMapping nvP2Art266P2Scope :=
  nvP2Art266P2Scope.mapSingleExplicit "本法施行前已登记设立的公司，出资期限超过本法规定的期限的，除法律、行政法规或者国务院另有规定外，应当逐步调整至本法规定的期限以内；对于出资期限、出资额明显异常的，公司登记机关可以依法要求其及时调整。具体实施办法由国务院规定。" [.clause]

/-- 抽样验证首款逐字映射解码在 O(1) 内归约为 `some [.clause]` 且空串失败关闭为 `none`。 -/
theorem nvP2_first_clause_decode_sound :
    nvP2Art134P1Mapping.decode "本法所称上市公司，是指其股票在证券交易所上市交易的股份有限公司。" = some [.clause] ∧
    nvP2Art134P1Mapping.decode "" = none := by
  simp [nvP2Art134P1Mapping, LegalModel.mapSingleExplicit, LegalModel.EnumerationMapping.singleExplicit,
    LegalModel.EnumerationMapping.decode]

end CnLaw.Semantics.CivilCommercial.Company.NormVerifySupplementPart2
