import CnLaw.Kernel.LawSource
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
# 《中华人民共和国公司法》（2023 年修订）第 1 部分逐条原文—规则机器核验（NormVerify）完整原文映射

本模块为《中华人民共和国公司法》（`cn_03_007`，版别 `2023-12-29`，2024 年 7 月 1 日施行）本专题覆盖的 132 条条文
提供按款逐字对齐仓内固定原文（`corpus/company_law.md`）的 `EnumerationMapping` 映射，配合各章实质规则模型通过
`build_norm_verify.py --required-base --require-complete-base` 全文覆盖门禁。
-/

namespace CnLaw.Semantics.CivilCommercial.Company.NormVerifySupplementPart1

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 第 1 部分逐款完整原文映射承载项（非动作类型）。 -/
@[legal_model, legal_non_action] inductive NormVerifyPart1Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvP1Art1P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 1) "1" "为了规范公司的组织和行为，保护公司、股东、职工和债权人的合法权益，完善中国特色现代企业制度，弘扬企业家精神，维护社会经济秩序，促进社会主义市场经济的发展，根据宪法，制定本法。")
    "公司法第 1 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 1 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art1P1Mapping : LegalModel.EnumerationMapping nvP1Art1P1Scope :=
  nvP1Art1P1Scope.mapSingleExplicit "为了规范公司的组织和行为，保护公司、股东、职工和债权人的合法权益，完善中国特色现代企业制度，弘扬企业家精神，维护社会经济秩序，促进社会主义市场经济的发展，根据宪法，制定本法。" [.clause]

@[legal_model] def nvP1Art2P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 2) "1" "本法所称公司，是指依照本法在中华人民共和国境内设立的有限责任公司和股份有限公司。")
    "公司法第 2 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 2 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art2P1Mapping : LegalModel.EnumerationMapping nvP1Art2P1Scope :=
  nvP1Art2P1Scope.mapSingleExplicit "本法所称公司，是指依照本法在中华人民共和国境内设立的有限责任公司和股份有限公司。" [.clause]

@[legal_model] def nvP1Art3P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 3) "1" "公司是企业法人，有独立的法人财产，享有法人财产权。公司以其全部财产对公司的债务承担责任。")
    "公司法第 3 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 3 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art3P1Mapping : LegalModel.EnumerationMapping nvP1Art3P1Scope :=
  nvP1Art3P1Scope.mapSingleExplicit "公司是企业法人，有独立的法人财产，享有法人财产权。公司以其全部财产对公司的债务承担责任。" [.clause]

@[legal_model] def nvP1Art3P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 3) "2" "公司的合法权益受法律保护，不受侵犯。")
    "公司法第 3 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 3 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art3P2Mapping : LegalModel.EnumerationMapping nvP1Art3P2Scope :=
  nvP1Art3P2Scope.mapSingleExplicit "公司的合法权益受法律保护，不受侵犯。" [.clause]

@[legal_model] def nvP1Art4P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 4) "1" "有限责任公司的股东以其认缴的出资额为限对公司承担责任；股份有限公司的股东以其认购的股份为限对公司承担责任。")
    "公司法第 4 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 4 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art4P1Mapping : LegalModel.EnumerationMapping nvP1Art4P1Scope :=
  nvP1Art4P1Scope.mapSingleExplicit "有限责任公司的股东以其认缴的出资额为限对公司承担责任；股份有限公司的股东以其认购的股份为限对公司承担责任。" [.clause]

@[legal_model] def nvP1Art4P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 4) "2" "公司股东对公司依法享有资产收益、参与重大决策和选择管理者等权利。")
    "公司法第 4 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 4 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art4P2Mapping : LegalModel.EnumerationMapping nvP1Art4P2Scope :=
  nvP1Art4P2Scope.mapSingleExplicit "公司股东对公司依法享有资产收益、参与重大决策和选择管理者等权利。" [.clause]

@[legal_model] def nvP1Art5P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 5) "1" "设立公司应当依法制定公司章程。公司章程对公司、股东、董事、监事、高级管理人员具有约束力。")
    "公司法第 5 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 5 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art5P1Mapping : LegalModel.EnumerationMapping nvP1Art5P1Scope :=
  nvP1Art5P1Scope.mapSingleExplicit "设立公司应当依法制定公司章程。公司章程对公司、股东、董事、监事、高级管理人员具有约束力。" [.clause]

@[legal_model] def nvP1Art6P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 6) "1" "公司应当有自己的名称。公司名称应当符合国家有关规定。")
    "公司法第 6 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 6 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art6P1Mapping : LegalModel.EnumerationMapping nvP1Art6P1Scope :=
  nvP1Art6P1Scope.mapSingleExplicit "公司应当有自己的名称。公司名称应当符合国家有关规定。" [.clause]

@[legal_model] def nvP1Art6P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 6) "2" "公司的名称权受法律保护。")
    "公司法第 6 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 6 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art6P2Mapping : LegalModel.EnumerationMapping nvP1Art6P2Scope :=
  nvP1Art6P2Scope.mapSingleExplicit "公司的名称权受法律保护。" [.clause]

@[legal_model] def nvP1Art7P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 7) "1" "依照本法设立的有限责任公司，应当在公司名称中标明有限责任公司或者有限公司字样。")
    "公司法第 7 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 7 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art7P1Mapping : LegalModel.EnumerationMapping nvP1Art7P1Scope :=
  nvP1Art7P1Scope.mapSingleExplicit "依照本法设立的有限责任公司，应当在公司名称中标明有限责任公司或者有限公司字样。" [.clause]

@[legal_model] def nvP1Art7P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 7) "2" "依照本法设立的股份有限公司，应当在公司名称中标明股份有限公司或者股份公司字样。")
    "公司法第 7 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 7 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art7P2Mapping : LegalModel.EnumerationMapping nvP1Art7P2Scope :=
  nvP1Art7P2Scope.mapSingleExplicit "依照本法设立的股份有限公司，应当在公司名称中标明股份有限公司或者股份公司字样。" [.clause]

@[legal_model] def nvP1Art8P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 8) "1" "公司以其主要办事机构所在地为住所。")
    "公司法第 8 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 8 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art8P1Mapping : LegalModel.EnumerationMapping nvP1Art8P1Scope :=
  nvP1Art8P1Scope.mapSingleExplicit "公司以其主要办事机构所在地为住所。" [.clause]

@[legal_model] def nvP1Art9P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 9) "1" "公司的经营范围由公司章程规定。公司可以修改公司章程，变更经营范围。")
    "公司法第 9 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 9 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art9P1Mapping : LegalModel.EnumerationMapping nvP1Art9P1Scope :=
  nvP1Art9P1Scope.mapSingleExplicit "公司的经营范围由公司章程规定。公司可以修改公司章程，变更经营范围。" [.clause]

@[legal_model] def nvP1Art9P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 9) "2" "公司的经营范围中属于法律、行政法规规定须经批准的项目，应当依法经过批准。")
    "公司法第 9 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 9 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art9P2Mapping : LegalModel.EnumerationMapping nvP1Art9P2Scope :=
  nvP1Art9P2Scope.mapSingleExplicit "公司的经营范围中属于法律、行政法规规定须经批准的项目，应当依法经过批准。" [.clause]

@[legal_model] def nvP1Art10P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 10) "1" "公司的法定代表人按照公司章程的规定，由代表公司执行公司事务的董事或者经理担任。")
    "公司法第 10 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 10 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art10P1Mapping : LegalModel.EnumerationMapping nvP1Art10P1Scope :=
  nvP1Art10P1Scope.mapSingleExplicit "公司的法定代表人按照公司章程的规定，由代表公司执行公司事务的董事或者经理担任。" [.clause]

@[legal_model] def nvP1Art10P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 10) "2" "担任法定代表人的董事或者经理辞任的，视为同时辞去法定代表人。")
    "公司法第 10 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 10 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art10P2Mapping : LegalModel.EnumerationMapping nvP1Art10P2Scope :=
  nvP1Art10P2Scope.mapSingleExplicit "担任法定代表人的董事或者经理辞任的，视为同时辞去法定代表人。" [.clause]

@[legal_model] def nvP1Art10P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 10) "3" "法定代表人辞任的，公司应当在法定代表人辞任之日起三十日内确定新的法定代表人。")
    "公司法第 10 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 10 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art10P3Mapping : LegalModel.EnumerationMapping nvP1Art10P3Scope :=
  nvP1Art10P3Scope.mapSingleExplicit "法定代表人辞任的，公司应当在法定代表人辞任之日起三十日内确定新的法定代表人。" [.clause]

@[legal_model] def nvP1Art11P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 11) "1" "法定代表人以公司名义从事的民事活动，其法律后果由公司承受。")
    "公司法第 11 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 11 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art11P1Mapping : LegalModel.EnumerationMapping nvP1Art11P1Scope :=
  nvP1Art11P1Scope.mapSingleExplicit "法定代表人以公司名义从事的民事活动，其法律后果由公司承受。" [.clause]

@[legal_model] def nvP1Art11P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 11) "2" "公司章程或者股东会对法定代表人职权的限制，不得对抗善意相对人。")
    "公司法第 11 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 11 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art11P2Mapping : LegalModel.EnumerationMapping nvP1Art11P2Scope :=
  nvP1Art11P2Scope.mapSingleExplicit "公司章程或者股东会对法定代表人职权的限制，不得对抗善意相对人。" [.clause]

@[legal_model] def nvP1Art11P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 11) "3" "法定代表人因执行职务造成他人损害的，由公司承担民事责任。公司承担民事责任后，依照法律或者公司章程的规定，可以向有过错的法定代表人追偿。")
    "公司法第 11 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 11 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art11P3Mapping : LegalModel.EnumerationMapping nvP1Art11P3Scope :=
  nvP1Art11P3Scope.mapSingleExplicit "法定代表人因执行职务造成他人损害的，由公司承担民事责任。公司承担民事责任后，依照法律或者公司章程的规定，可以向有过错的法定代表人追偿。" [.clause]

@[legal_model] def nvP1Art12P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 12) "1" "有限责任公司变更为股份有限公司，应当符合本法规定的股份有限公司的条件。股份有限公司变更为有限责任公司，应当符合本法规定的有限责任公司的条件。")
    "公司法第 12 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 12 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art12P1Mapping : LegalModel.EnumerationMapping nvP1Art12P1Scope :=
  nvP1Art12P1Scope.mapSingleExplicit "有限责任公司变更为股份有限公司，应当符合本法规定的股份有限公司的条件。股份有限公司变更为有限责任公司，应当符合本法规定的有限责任公司的条件。" [.clause]

@[legal_model] def nvP1Art12P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 12) "2" "有限责任公司变更为股份有限公司的，或者股份有限公司变更为有限责任公司的，公司变更前的债权、债务由变更后的公司承继。")
    "公司法第 12 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 12 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art12P2Mapping : LegalModel.EnumerationMapping nvP1Art12P2Scope :=
  nvP1Art12P2Scope.mapSingleExplicit "有限责任公司变更为股份有限公司的，或者股份有限公司变更为有限责任公司的，公司变更前的债权、债务由变更后的公司承继。" [.clause]

@[legal_model] def nvP1Art13P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 13) "1" "公司可以设立子公司。子公司具有法人资格，依法独立承担民事责任。")
    "公司法第 13 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 13 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art13P1Mapping : LegalModel.EnumerationMapping nvP1Art13P1Scope :=
  nvP1Art13P1Scope.mapSingleExplicit "公司可以设立子公司。子公司具有法人资格，依法独立承担民事责任。" [.clause]

@[legal_model] def nvP1Art13P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 13) "2" "公司可以设立分公司。分公司不具有法人资格，其民事责任由公司承担。")
    "公司法第 13 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 13 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art13P2Mapping : LegalModel.EnumerationMapping nvP1Art13P2Scope :=
  nvP1Art13P2Scope.mapSingleExplicit "公司可以设立分公司。分公司不具有法人资格，其民事责任由公司承担。" [.clause]

@[legal_model] def nvP1Art14P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 14) "1" "公司可以向其他企业投资。")
    "公司法第 14 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 14 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art14P1Mapping : LegalModel.EnumerationMapping nvP1Art14P1Scope :=
  nvP1Art14P1Scope.mapSingleExplicit "公司可以向其他企业投资。" [.clause]

@[legal_model] def nvP1Art14P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 14) "2" "法律规定公司不得成为对所投资企业的债务承担连带责任的出资人的，从其规定。")
    "公司法第 14 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 14 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art14P2Mapping : LegalModel.EnumerationMapping nvP1Art14P2Scope :=
  nvP1Art14P2Scope.mapSingleExplicit "法律规定公司不得成为对所投资企业的债务承担连带责任的出资人的，从其规定。" [.clause]

@[legal_model] def nvP1Art15P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 15) "1" "公司向其他企业投资或者为他人提供担保，按照公司章程的规定，由董事会或者股东会决议；公司章程对投资或者担保的总额及单项投资或者担保的数额有限额规定的，不得超过规定的限额。")
    "公司法第 15 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 15 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art15P1Mapping : LegalModel.EnumerationMapping nvP1Art15P1Scope :=
  nvP1Art15P1Scope.mapSingleExplicit "公司向其他企业投资或者为他人提供担保，按照公司章程的规定，由董事会或者股东会决议；公司章程对投资或者担保的总额及单项投资或者担保的数额有限额规定的，不得超过规定的限额。" [.clause]

@[legal_model] def nvP1Art15P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 15) "2" "公司为公司股东或者实际控制人提供担保的，应当经股东会决议。")
    "公司法第 15 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 15 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art15P2Mapping : LegalModel.EnumerationMapping nvP1Art15P2Scope :=
  nvP1Art15P2Scope.mapSingleExplicit "公司为公司股东或者实际控制人提供担保的，应当经股东会决议。" [.clause]

@[legal_model] def nvP1Art15P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 15) "3" "前款规定的股东或者受前款规定的实际控制人支配的股东，不得参加前款规定事项的表决。该项表决由出席会议的其他股东所持表决权的过半数通过。")
    "公司法第 15 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 15 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art15P3Mapping : LegalModel.EnumerationMapping nvP1Art15P3Scope :=
  nvP1Art15P3Scope.mapSingleExplicit "前款规定的股东或者受前款规定的实际控制人支配的股东，不得参加前款规定事项的表决。该项表决由出席会议的其他股东所持表决权的过半数通过。" [.clause]

@[legal_model] def nvP1Art16P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 16) "1" "公司应当保护职工的合法权益，依法与职工签订劳动合同，参加社会保险，加强劳动保护，实现安全生产。")
    "公司法第 16 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 16 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art16P1Mapping : LegalModel.EnumerationMapping nvP1Art16P1Scope :=
  nvP1Art16P1Scope.mapSingleExplicit "公司应当保护职工的合法权益，依法与职工签订劳动合同，参加社会保险，加强劳动保护，实现安全生产。" [.clause]

@[legal_model] def nvP1Art16P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 16) "2" "公司应当采用多种形式，加强公司职工的职业教育和岗位培训，提高职工素质。")
    "公司法第 16 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 16 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art16P2Mapping : LegalModel.EnumerationMapping nvP1Art16P2Scope :=
  nvP1Art16P2Scope.mapSingleExplicit "公司应当采用多种形式，加强公司职工的职业教育和岗位培训，提高职工素质。" [.clause]

@[legal_model] def nvP1Art17P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 17) "1" "公司职工依照《中华人民共和国工会法》组织工会，开展工会活动，维护职工合法权益。公司应当为本公司工会提供必要的活动条件。公司工会代表职工就职工的劳动报酬、工作时间、休息休假、劳动安全卫生和保险福利等事项依法与公司签订集体合同。")
    "公司法第 17 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 17 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art17P1Mapping : LegalModel.EnumerationMapping nvP1Art17P1Scope :=
  nvP1Art17P1Scope.mapSingleExplicit "公司职工依照《中华人民共和国工会法》组织工会，开展工会活动，维护职工合法权益。公司应当为本公司工会提供必要的活动条件。公司工会代表职工就职工的劳动报酬、工作时间、休息休假、劳动安全卫生和保险福利等事项依法与公司签订集体合同。" [.clause]

@[legal_model] def nvP1Art17P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 17) "2" "公司依照宪法和有关法律的规定，建立健全以职工代表大会为基本形式的民主管理制度，通过职工代表大会或者其他形式，实行民主管理。")
    "公司法第 17 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 17 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art17P2Mapping : LegalModel.EnumerationMapping nvP1Art17P2Scope :=
  nvP1Art17P2Scope.mapSingleExplicit "公司依照宪法和有关法律的规定，建立健全以职工代表大会为基本形式的民主管理制度，通过职工代表大会或者其他形式，实行民主管理。" [.clause]

@[legal_model] def nvP1Art17P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 17) "3" "公司研究决定改制、解散、申请破产以及经营方面的重大问题、制定重要的规章制度时，应当听取公司工会的意见，并通过职工代表大会或者其他形式听取职工的意见和建议。")
    "公司法第 17 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 17 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art17P3Mapping : LegalModel.EnumerationMapping nvP1Art17P3Scope :=
  nvP1Art17P3Scope.mapSingleExplicit "公司研究决定改制、解散、申请破产以及经营方面的重大问题、制定重要的规章制度时，应当听取公司工会的意见，并通过职工代表大会或者其他形式听取职工的意见和建议。" [.clause]

@[legal_model] def nvP1Art18P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 18) "1" "在公司中，根据中国共产党章程的规定，设立中国共产党的组织，开展党的活动。公司应当为党组织的活动提供必要条件。")
    "公司法第 18 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 18 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art18P1Mapping : LegalModel.EnumerationMapping nvP1Art18P1Scope :=
  nvP1Art18P1Scope.mapSingleExplicit "在公司中，根据中国共产党章程的规定，设立中国共产党的组织，开展党的活动。公司应当为党组织的活动提供必要条件。" [.clause]

@[legal_model] def nvP1Art19P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 19) "1" "公司从事经营活动，应当遵守法律法规，遵守社会公德、商业道德，诚实守信，接受政府和社会公众的监督。")
    "公司法第 19 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 19 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art19P1Mapping : LegalModel.EnumerationMapping nvP1Art19P1Scope :=
  nvP1Art19P1Scope.mapSingleExplicit "公司从事经营活动，应当遵守法律法规，遵守社会公德、商业道德，诚实守信，接受政府和社会公众的监督。" [.clause]

@[legal_model] def nvP1Art20P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 20) "1" "公司从事经营活动，应当充分考虑公司职工、消费者等利益相关者的利益以及生态环境保护等社会公共利益，承担社会责任。")
    "公司法第 20 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 20 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art20P1Mapping : LegalModel.EnumerationMapping nvP1Art20P1Scope :=
  nvP1Art20P1Scope.mapSingleExplicit "公司从事经营活动，应当充分考虑公司职工、消费者等利益相关者的利益以及生态环境保护等社会公共利益，承担社会责任。" [.clause]

@[legal_model] def nvP1Art20P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 20) "2" "国家鼓励公司参与社会公益活动，公布社会责任报告。")
    "公司法第 20 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 20 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art20P2Mapping : LegalModel.EnumerationMapping nvP1Art20P2Scope :=
  nvP1Art20P2Scope.mapSingleExplicit "国家鼓励公司参与社会公益活动，公布社会责任报告。" [.clause]

@[legal_model] def nvP1Art21P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 21) "1" "公司股东应当遵守法律、行政法规和公司章程，依法行使股东权利，不得滥用股东权利损害公司或者其他股东的利益。")
    "公司法第 21 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 21 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art21P1Mapping : LegalModel.EnumerationMapping nvP1Art21P1Scope :=
  nvP1Art21P1Scope.mapSingleExplicit "公司股东应当遵守法律、行政法规和公司章程，依法行使股东权利，不得滥用股东权利损害公司或者其他股东的利益。" [.clause]

@[legal_model] def nvP1Art21P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 21) "2" "公司股东滥用股东权利给公司或者其他股东造成损失的，应当承担赔偿责任。")
    "公司法第 21 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 21 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art21P2Mapping : LegalModel.EnumerationMapping nvP1Art21P2Scope :=
  nvP1Art21P2Scope.mapSingleExplicit "公司股东滥用股东权利给公司或者其他股东造成损失的，应当承担赔偿责任。" [.clause]

@[legal_model] def nvP1Art22P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 22) "1" "公司的控股股东、实际控制人、董事、监事、高级管理人员不得利用关联关系损害公司利益。")
    "公司法第 22 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 22 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art22P1Mapping : LegalModel.EnumerationMapping nvP1Art22P1Scope :=
  nvP1Art22P1Scope.mapSingleExplicit "公司的控股股东、实际控制人、董事、监事、高级管理人员不得利用关联关系损害公司利益。" [.clause]

@[legal_model] def nvP1Art22P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 22) "2" "违反前款规定，给公司造成损失的，应当承担赔偿责任。")
    "公司法第 22 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 22 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art22P2Mapping : LegalModel.EnumerationMapping nvP1Art22P2Scope :=
  nvP1Art22P2Scope.mapSingleExplicit "违反前款规定，给公司造成损失的，应当承担赔偿责任。" [.clause]

@[legal_model] def nvP1Art23P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 23) "1" "公司股东滥用公司法人独立地位和股东有限责任，逃避债务，严重损害公司债权人利益的，应当对公司债务承担连带责任。")
    "公司法第 23 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 23 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art23P1Mapping : LegalModel.EnumerationMapping nvP1Art23P1Scope :=
  nvP1Art23P1Scope.mapSingleExplicit "公司股东滥用公司法人独立地位和股东有限责任，逃避债务，严重损害公司债权人利益的，应当对公司债务承担连带责任。" [.clause]

@[legal_model] def nvP1Art23P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 23) "2" "股东利用其控制的两个以上公司实施前款规定行为的，各公司应当对任一公司的债务承担连带责任。")
    "公司法第 23 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 23 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art23P2Mapping : LegalModel.EnumerationMapping nvP1Art23P2Scope :=
  nvP1Art23P2Scope.mapSingleExplicit "股东利用其控制的两个以上公司实施前款规定行为的，各公司应当对任一公司的债务承担连带责任。" [.clause]

@[legal_model] def nvP1Art23P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 23) "3" "只有一个股东的公司，股东不能证明公司财产独立于股东自己的财产的，应当对公司债务承担连带责任。")
    "公司法第 23 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 23 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art23P3Mapping : LegalModel.EnumerationMapping nvP1Art23P3Scope :=
  nvP1Art23P3Scope.mapSingleExplicit "只有一个股东的公司，股东不能证明公司财产独立于股东自己的财产的，应当对公司债务承担连带责任。" [.clause]

@[legal_model] def nvP1Art24P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 24) "1" "公司股东会、董事会、监事会召开会议和表决可以采用电子通信方式，公司章程另有规定的除外。")
    "公司法第 24 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 24 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art24P1Mapping : LegalModel.EnumerationMapping nvP1Art24P1Scope :=
  nvP1Art24P1Scope.mapSingleExplicit "公司股东会、董事会、监事会召开会议和表决可以采用电子通信方式，公司章程另有规定的除外。" [.clause]

@[legal_model] def nvP1Art25P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 25) "1" "公司股东会、董事会的决议内容违反法律、行政法规的无效。")
    "公司法第 25 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 25 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art25P1Mapping : LegalModel.EnumerationMapping nvP1Art25P1Scope :=
  nvP1Art25P1Scope.mapSingleExplicit "公司股东会、董事会的决议内容违反法律、行政法规的无效。" [.clause]

@[legal_model] def nvP1Art26P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 26) "1" "公司股东会、董事会的会议召集程序、表决方式违反法律、行政法规或者公司章程，或者决议内容违反公司章程的，股东自决议作出之日起六十日内，可以请求人民法院撤销。但是，股东会、董事会的会议召集程序或者表决方式仅有轻微瑕疵，对决议未产生实质影响的除外。")
    "公司法第 26 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 26 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art26P1Mapping : LegalModel.EnumerationMapping nvP1Art26P1Scope :=
  nvP1Art26P1Scope.mapSingleExplicit "公司股东会、董事会的会议召集程序、表决方式违反法律、行政法规或者公司章程，或者决议内容违反公司章程的，股东自决议作出之日起六十日内，可以请求人民法院撤销。但是，股东会、董事会的会议召集程序或者表决方式仅有轻微瑕疵，对决议未产生实质影响的除外。" [.clause]

@[legal_model] def nvP1Art26P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 26) "2" "未被通知参加股东会会议的股东自知道或者应当知道股东会决议作出之日起六十日内，可以请求人民法院撤销；自决议作出之日起一年内没有行使撤销权的，撤销权消灭。")
    "公司法第 26 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 26 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art26P2Mapping : LegalModel.EnumerationMapping nvP1Art26P2Scope :=
  nvP1Art26P2Scope.mapSingleExplicit "未被通知参加股东会会议的股东自知道或者应当知道股东会决议作出之日起六十日内，可以请求人民法院撤销；自决议作出之日起一年内没有行使撤销权的，撤销权消灭。" [.clause]

@[legal_model] def nvP1Art27P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 27) "1" "有下列情形之一的，公司股东会、董事会的决议不成立：\n（一）未召开股东会、董事会会议作出决议；\n（二）股东会、董事会会议未对决议事项进行表决；\n（三）出席会议的人数或者所持表决权数未达到本法或者公司章程规定的人数或者所持表决权数；\n（四）同意决议事项的人数或者所持表决权数未达到本法或者公司章程规定的人数或者所持表决权数。")
    "公司法第 27 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 27 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art27P1Mapping : LegalModel.EnumerationMapping nvP1Art27P1Scope :=
  nvP1Art27P1Scope.mapSingleExplicit "有下列情形之一的，公司股东会、董事会的决议不成立：\n（一）未召开股东会、董事会会议作出决议；\n（二）股东会、董事会会议未对决议事项进行表决；\n（三）出席会议的人数或者所持表决权数未达到本法或者公司章程规定的人数或者所持表决权数；\n（四）同意决议事项的人数或者所持表决权数未达到本法或者公司章程规定的人数或者所持表决权数。" [.clause]

@[legal_model] def nvP1Art28P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 28) "1" "公司股东会、董事会决议被人民法院宣告无效、撤销或者确认不成立的，公司应当向公司登记机关申请撤销根据该决议已办理的登记。")
    "公司法第 28 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 28 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art28P1Mapping : LegalModel.EnumerationMapping nvP1Art28P1Scope :=
  nvP1Art28P1Scope.mapSingleExplicit "公司股东会、董事会决议被人民法院宣告无效、撤销或者确认不成立的，公司应当向公司登记机关申请撤销根据该决议已办理的登记。" [.clause]

@[legal_model] def nvP1Art28P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 28) "2" "股东会、董事会决议被人民法院宣告无效、撤销或者确认不成立的，公司根据该决议与善意相对人形成的民事法律关系不受影响。")
    "公司法第 28 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 28 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art28P2Mapping : LegalModel.EnumerationMapping nvP1Art28P2Scope :=
  nvP1Art28P2Scope.mapSingleExplicit "股东会、董事会决议被人民法院宣告无效、撤销或者确认不成立的，公司根据该决议与善意相对人形成的民事法律关系不受影响。" [.clause]

@[legal_model] def nvP1Art29P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 29) "1" "设立公司，应当依法向公司登记机关申请设立登记。")
    "公司法第 29 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 29 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art29P1Mapping : LegalModel.EnumerationMapping nvP1Art29P1Scope :=
  nvP1Art29P1Scope.mapSingleExplicit "设立公司，应当依法向公司登记机关申请设立登记。" [.clause]

@[legal_model] def nvP1Art29P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 29) "2" "法律、行政法规规定设立公司必须报经批准的，应当在公司登记前依法办理批准手续。")
    "公司法第 29 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 29 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art29P2Mapping : LegalModel.EnumerationMapping nvP1Art29P2Scope :=
  nvP1Art29P2Scope.mapSingleExplicit "法律、行政法规规定设立公司必须报经批准的，应当在公司登记前依法办理批准手续。" [.clause]

@[legal_model] def nvP1Art30P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 30) "1" "申请设立公司，应当提交设立登记申请书、公司章程等文件，提交的相关材料应当真实、合法和有效。")
    "公司法第 30 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 30 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art30P1Mapping : LegalModel.EnumerationMapping nvP1Art30P1Scope :=
  nvP1Art30P1Scope.mapSingleExplicit "申请设立公司，应当提交设立登记申请书、公司章程等文件，提交的相关材料应当真实、合法和有效。" [.clause]

@[legal_model] def nvP1Art30P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 30) "2" "申请材料不齐全或者不符合法定形式的，公司登记机关应当一次性告知需要补正的材料。")
    "公司法第 30 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 30 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art30P2Mapping : LegalModel.EnumerationMapping nvP1Art30P2Scope :=
  nvP1Art30P2Scope.mapSingleExplicit "申请材料不齐全或者不符合法定形式的，公司登记机关应当一次性告知需要补正的材料。" [.clause]

@[legal_model] def nvP1Art31P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 31) "1" "申请设立公司，符合本法规定的设立条件的，由公司登记机关分别登记为有限责任公司或者股份有限公司；不符合本法规定的设立条件的，不得登记为有限责任公司或者股份有限公司。")
    "公司法第 31 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 31 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art31P1Mapping : LegalModel.EnumerationMapping nvP1Art31P1Scope :=
  nvP1Art31P1Scope.mapSingleExplicit "申请设立公司，符合本法规定的设立条件的，由公司登记机关分别登记为有限责任公司或者股份有限公司；不符合本法规定的设立条件的，不得登记为有限责任公司或者股份有限公司。" [.clause]

@[legal_model] def nvP1Art32P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 32) "1" "公司登记事项包括：\n（一）名称；\n（二）住所；\n（三）注册资本；\n（四）经营范围；\n（五）法定代表人的姓名；\n（六）有限责任公司股东、股份有限公司发起人的姓名或者名称。")
    "公司法第 32 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 32 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art32P1Mapping : LegalModel.EnumerationMapping nvP1Art32P1Scope :=
  nvP1Art32P1Scope.mapSingleExplicit "公司登记事项包括：\n（一）名称；\n（二）住所；\n（三）注册资本；\n（四）经营范围；\n（五）法定代表人的姓名；\n（六）有限责任公司股东、股份有限公司发起人的姓名或者名称。" [.clause]

@[legal_model] def nvP1Art32P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 32) "2" "公司登记机关应当将前款规定的公司登记事项通过国家企业信用信息公示系统向社会公示。")
    "公司法第 32 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 32 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art32P2Mapping : LegalModel.EnumerationMapping nvP1Art32P2Scope :=
  nvP1Art32P2Scope.mapSingleExplicit "公司登记机关应当将前款规定的公司登记事项通过国家企业信用信息公示系统向社会公示。" [.clause]

@[legal_model] def nvP1Art33P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 33) "1" "依法设立的公司，由公司登记机关发给公司营业执照。公司营业执照签发日期为公司成立日期。")
    "公司法第 33 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 33 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art33P1Mapping : LegalModel.EnumerationMapping nvP1Art33P1Scope :=
  nvP1Art33P1Scope.mapSingleExplicit "依法设立的公司，由公司登记机关发给公司营业执照。公司营业执照签发日期为公司成立日期。" [.clause]

@[legal_model] def nvP1Art33P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 33) "2" "公司营业执照应当载明公司的名称、住所、注册资本、经营范围、法定代表人姓名等事项。")
    "公司法第 33 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 33 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art33P2Mapping : LegalModel.EnumerationMapping nvP1Art33P2Scope :=
  nvP1Art33P2Scope.mapSingleExplicit "公司营业执照应当载明公司的名称、住所、注册资本、经营范围、法定代表人姓名等事项。" [.clause]

@[legal_model] def nvP1Art33P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 33) "3" "公司登记机关可以发给电子营业执照。电子营业执照与纸质营业执照具有同等法律效力。")
    "公司法第 33 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 33 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art33P3Mapping : LegalModel.EnumerationMapping nvP1Art33P3Scope :=
  nvP1Art33P3Scope.mapSingleExplicit "公司登记机关可以发给电子营业执照。电子营业执照与纸质营业执照具有同等法律效力。" [.clause]

@[legal_model] def nvP1Art34P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 34) "1" "公司登记事项发生变更的，应当依法办理变更登记。")
    "公司法第 34 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 34 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art34P1Mapping : LegalModel.EnumerationMapping nvP1Art34P1Scope :=
  nvP1Art34P1Scope.mapSingleExplicit "公司登记事项发生变更的，应当依法办理变更登记。" [.clause]

@[legal_model] def nvP1Art34P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 34) "2" "公司登记事项未经登记或者未经变更登记，不得对抗善意相对人。")
    "公司法第 34 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 34 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art34P2Mapping : LegalModel.EnumerationMapping nvP1Art34P2Scope :=
  nvP1Art34P2Scope.mapSingleExplicit "公司登记事项未经登记或者未经变更登记，不得对抗善意相对人。" [.clause]

@[legal_model] def nvP1Art35P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 35) "1" "公司申请变更登记，应当向公司登记机关提交公司法定代表人签署的变更登记申请书、依法作出的变更决议或者决定等文件。")
    "公司法第 35 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 35 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art35P1Mapping : LegalModel.EnumerationMapping nvP1Art35P1Scope :=
  nvP1Art35P1Scope.mapSingleExplicit "公司申请变更登记，应当向公司登记机关提交公司法定代表人签署的变更登记申请书、依法作出的变更决议或者决定等文件。" [.clause]

@[legal_model] def nvP1Art35P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 35) "2" "公司变更登记事项涉及修改公司章程的，应当提交修改后的公司章程。")
    "公司法第 35 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 35 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art35P2Mapping : LegalModel.EnumerationMapping nvP1Art35P2Scope :=
  nvP1Art35P2Scope.mapSingleExplicit "公司变更登记事项涉及修改公司章程的，应当提交修改后的公司章程。" [.clause]

@[legal_model] def nvP1Art35P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 35) "3" "公司变更法定代表人的，变更登记申请书由变更后的法定代表人签署。")
    "公司法第 35 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 35 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art35P3Mapping : LegalModel.EnumerationMapping nvP1Art35P3Scope :=
  nvP1Art35P3Scope.mapSingleExplicit "公司变更法定代表人的，变更登记申请书由变更后的法定代表人签署。" [.clause]

@[legal_model] def nvP1Art36P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 36) "1" "公司营业执照记载的事项发生变更的，公司办理变更登记后，由公司登记机关换发营业执照。")
    "公司法第 36 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 36 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art36P1Mapping : LegalModel.EnumerationMapping nvP1Art36P1Scope :=
  nvP1Art36P1Scope.mapSingleExplicit "公司营业执照记载的事项发生变更的，公司办理变更登记后，由公司登记机关换发营业执照。" [.clause]

@[legal_model] def nvP1Art37P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 37) "1" "公司因解散、被宣告破产或者其他法定事由需要终止的，应当依法向公司登记机关申请注销登记，由公司登记机关公告公司终止。")
    "公司法第 37 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 37 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art37P1Mapping : LegalModel.EnumerationMapping nvP1Art37P1Scope :=
  nvP1Art37P1Scope.mapSingleExplicit "公司因解散、被宣告破产或者其他法定事由需要终止的，应当依法向公司登记机关申请注销登记，由公司登记机关公告公司终止。" [.clause]

@[legal_model] def nvP1Art38P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 38) "1" "公司设立分公司，应当向公司登记机关申请登记，领取营业执照。")
    "公司法第 38 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 38 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art38P1Mapping : LegalModel.EnumerationMapping nvP1Art38P1Scope :=
  nvP1Art38P1Scope.mapSingleExplicit "公司设立分公司，应当向公司登记机关申请登记，领取营业执照。" [.clause]

@[legal_model] def nvP1Art39P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 39) "1" "虚报注册资本、提交虚假材料或者采取其他欺诈手段隐瞒重要事实取得公司设立登记的，公司登记机关应当依照法律、行政法规的规定予以撤销。")
    "公司法第 39 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 39 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art39P1Mapping : LegalModel.EnumerationMapping nvP1Art39P1Scope :=
  nvP1Art39P1Scope.mapSingleExplicit "虚报注册资本、提交虚假材料或者采取其他欺诈手段隐瞒重要事实取得公司设立登记的，公司登记机关应当依照法律、行政法规的规定予以撤销。" [.clause]

@[legal_model] def nvP1Art40P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 40) "1" "公司应当按照规定通过国家企业信用信息公示系统公示下列事项：\n（一）有限责任公司股东认缴和实缴的出资额、出资方式和出资日期，股份有限公司发起人认购的股份数；\n（二）有限责任公司股东、股份有限公司发起人的股权、股份变更信息；\n（三）行政许可取得、变更、注销等信息；\n（四）法律、行政法规规定的其他信息。")
    "公司法第 40 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 40 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art40P1Mapping : LegalModel.EnumerationMapping nvP1Art40P1Scope :=
  nvP1Art40P1Scope.mapSingleExplicit "公司应当按照规定通过国家企业信用信息公示系统公示下列事项：\n（一）有限责任公司股东认缴和实缴的出资额、出资方式和出资日期，股份有限公司发起人认购的股份数；\n（二）有限责任公司股东、股份有限公司发起人的股权、股份变更信息；\n（三）行政许可取得、变更、注销等信息；\n（四）法律、行政法规规定的其他信息。" [.clause]

@[legal_model] def nvP1Art40P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 40) "2" "公司应当确保前款公示信息真实、准确、完整。")
    "公司法第 40 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 40 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art40P2Mapping : LegalModel.EnumerationMapping nvP1Art40P2Scope :=
  nvP1Art40P2Scope.mapSingleExplicit "公司应当确保前款公示信息真实、准确、完整。" [.clause]

@[legal_model] def nvP1Art41P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 41) "1" "公司登记机关应当优化公司登记办理流程，提高公司登记效率，加强信息化建设，推行网上办理等便捷方式，提升公司登记便利化水平。")
    "公司法第 41 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 41 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art41P1Mapping : LegalModel.EnumerationMapping nvP1Art41P1Scope :=
  nvP1Art41P1Scope.mapSingleExplicit "公司登记机关应当优化公司登记办理流程，提高公司登记效率，加强信息化建设，推行网上办理等便捷方式，提升公司登记便利化水平。" [.clause]

@[legal_model] def nvP1Art41P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 41) "2" "国务院市场监督管理部门根据本法和有关法律、行政法规的规定，制定公司登记注册的具体办法。")
    "公司法第 41 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 41 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art41P2Mapping : LegalModel.EnumerationMapping nvP1Art41P2Scope :=
  nvP1Art41P2Scope.mapSingleExplicit "国务院市场监督管理部门根据本法和有关法律、行政法规的规定，制定公司登记注册的具体办法。" [.clause]

@[legal_model] def nvP1Art42P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 42) "1" "有限责任公司由一个以上五十个以下股东出资设立。")
    "公司法第 42 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 42 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art42P1Mapping : LegalModel.EnumerationMapping nvP1Art42P1Scope :=
  nvP1Art42P1Scope.mapSingleExplicit "有限责任公司由一个以上五十个以下股东出资设立。" [.clause]

@[legal_model] def nvP1Art43P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 43) "1" "有限责任公司设立时的股东可以签订设立协议，明确各自在公司设立过程中的权利和义务。")
    "公司法第 43 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 43 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art43P1Mapping : LegalModel.EnumerationMapping nvP1Art43P1Scope :=
  nvP1Art43P1Scope.mapSingleExplicit "有限责任公司设立时的股东可以签订设立协议，明确各自在公司设立过程中的权利和义务。" [.clause]

@[legal_model] def nvP1Art44P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 44) "1" "有限责任公司设立时的股东为设立公司从事的民事活动，其法律后果由公司承受。")
    "公司法第 44 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 44 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art44P1Mapping : LegalModel.EnumerationMapping nvP1Art44P1Scope :=
  nvP1Art44P1Scope.mapSingleExplicit "有限责任公司设立时的股东为设立公司从事的民事活动，其法律后果由公司承受。" [.clause]

@[legal_model] def nvP1Art44P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 44) "2" "公司未成立的，其法律后果由公司设立时的股东承受；设立时的股东为二人以上的，享有连带债权，承担连带债务。")
    "公司法第 44 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 44 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art44P2Mapping : LegalModel.EnumerationMapping nvP1Art44P2Scope :=
  nvP1Art44P2Scope.mapSingleExplicit "公司未成立的，其法律后果由公司设立时的股东承受；设立时的股东为二人以上的，享有连带债权，承担连带债务。" [.clause]

@[legal_model] def nvP1Art44P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 44) "3" "设立时的股东为设立公司以自己的名义从事民事活动产生的民事责任，第三人有权选择请求公司或者公司设立时的股东承担。")
    "公司法第 44 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 44 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art44P3Mapping : LegalModel.EnumerationMapping nvP1Art44P3Scope :=
  nvP1Art44P3Scope.mapSingleExplicit "设立时的股东为设立公司以自己的名义从事民事活动产生的民事责任，第三人有权选择请求公司或者公司设立时的股东承担。" [.clause]

@[legal_model] def nvP1Art44P4Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 44) "4" "设立时的股东因履行公司设立职责造成他人损害的，公司或者无过错的股东承担赔偿责任后，可以向有过错的股东追偿。")
    "公司法第 44 条第 4 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 44 条第 4 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art44P4Mapping : LegalModel.EnumerationMapping nvP1Art44P4Scope :=
  nvP1Art44P4Scope.mapSingleExplicit "设立时的股东因履行公司设立职责造成他人损害的，公司或者无过错的股东承担赔偿责任后，可以向有过错的股东追偿。" [.clause]

@[legal_model] def nvP1Art45P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 45) "1" "设立有限责任公司，应当由股东共同制定公司章程。")
    "公司法第 45 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 45 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art45P1Mapping : LegalModel.EnumerationMapping nvP1Art45P1Scope :=
  nvP1Art45P1Scope.mapSingleExplicit "设立有限责任公司，应当由股东共同制定公司章程。" [.clause]

@[legal_model] def nvP1Art46P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 46) "1" "有限责任公司章程应当载明下列事项：\n（一）公司名称和住所；\n（二）公司经营范围；\n（三）公司注册资本；\n（四）股东的姓名或者名称；\n（五）股东的出资额、出资方式和出资日期；\n（六）公司的机构及其产生办法、职权、议事规则；\n（七）公司法定代表人的产生、变更办法；\n（八）股东会认为需要规定的其他事项。")
    "公司法第 46 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 46 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art46P1Mapping : LegalModel.EnumerationMapping nvP1Art46P1Scope :=
  nvP1Art46P1Scope.mapSingleExplicit "有限责任公司章程应当载明下列事项：\n（一）公司名称和住所；\n（二）公司经营范围；\n（三）公司注册资本；\n（四）股东的姓名或者名称；\n（五）股东的出资额、出资方式和出资日期；\n（六）公司的机构及其产生办法、职权、议事规则；\n（七）公司法定代表人的产生、变更办法；\n（八）股东会认为需要规定的其他事项。" [.clause]

@[legal_model] def nvP1Art46P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 46) "2" "股东应当在公司章程上签名或者盖章。")
    "公司法第 46 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 46 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art46P2Mapping : LegalModel.EnumerationMapping nvP1Art46P2Scope :=
  nvP1Art46P2Scope.mapSingleExplicit "股东应当在公司章程上签名或者盖章。" [.clause]

@[legal_model] def nvP1Art47P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 47) "1" "有限责任公司的注册资本为在公司登记机关登记的全体股东认缴的出资额。全体股东认缴的出资额由股东按照公司章程的规定自公司成立之日起五年内缴足。")
    "公司法第 47 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 47 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art47P1Mapping : LegalModel.EnumerationMapping nvP1Art47P1Scope :=
  nvP1Art47P1Scope.mapSingleExplicit "有限责任公司的注册资本为在公司登记机关登记的全体股东认缴的出资额。全体股东认缴的出资额由股东按照公司章程的规定自公司成立之日起五年内缴足。" [.clause]

@[legal_model] def nvP1Art47P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 47) "2" "法律、行政法规以及国务院决定对有限责任公司注册资本实缴、注册资本最低限额、股东出资期限另有规定的，从其规定。")
    "公司法第 47 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 47 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art47P2Mapping : LegalModel.EnumerationMapping nvP1Art47P2Scope :=
  nvP1Art47P2Scope.mapSingleExplicit "法律、行政法规以及国务院决定对有限责任公司注册资本实缴、注册资本最低限额、股东出资期限另有规定的，从其规定。" [.clause]

@[legal_model] def nvP1Art48P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 48) "1" "股东可以用货币出资，也可以用实物、知识产权、土地使用权、股权、债权等可以用货币估价并可以依法转让的非货币财产作价出资；但是，法律、行政法规规定不得作为出资的财产除外。")
    "公司法第 48 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 48 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art48P1Mapping : LegalModel.EnumerationMapping nvP1Art48P1Scope :=
  nvP1Art48P1Scope.mapSingleExplicit "股东可以用货币出资，也可以用实物、知识产权、土地使用权、股权、债权等可以用货币估价并可以依法转让的非货币财产作价出资；但是，法律、行政法规规定不得作为出资的财产除外。" [.clause]

@[legal_model] def nvP1Art48P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 48) "2" "对作为出资的非货币财产应当评估作价，核实财产，不得高估或者低估作价。法律、行政法规对评估作价有规定的，从其规定。")
    "公司法第 48 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 48 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art48P2Mapping : LegalModel.EnumerationMapping nvP1Art48P2Scope :=
  nvP1Art48P2Scope.mapSingleExplicit "对作为出资的非货币财产应当评估作价，核实财产，不得高估或者低估作价。法律、行政法规对评估作价有规定的，从其规定。" [.clause]

@[legal_model] def nvP1Art49P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 49) "1" "股东应当按期足额缴纳公司章程规定的各自所认缴的出资额。")
    "公司法第 49 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 49 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art49P1Mapping : LegalModel.EnumerationMapping nvP1Art49P1Scope :=
  nvP1Art49P1Scope.mapSingleExplicit "股东应当按期足额缴纳公司章程规定的各自所认缴的出资额。" [.clause]

@[legal_model] def nvP1Art49P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 49) "2" "股东以货币出资的，应当将货币出资足额存入有限责任公司在银行开设的账户；以非货币财产出资的，应当依法办理其财产权的转移手续。")
    "公司法第 49 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 49 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art49P2Mapping : LegalModel.EnumerationMapping nvP1Art49P2Scope :=
  nvP1Art49P2Scope.mapSingleExplicit "股东以货币出资的，应当将货币出资足额存入有限责任公司在银行开设的账户；以非货币财产出资的，应当依法办理其财产权的转移手续。" [.clause]

@[legal_model] def nvP1Art49P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 49) "3" "股东未按期足额缴纳出资的，除应当向公司足额缴纳外，还应当对给公司造成的损失承担赔偿责任。")
    "公司法第 49 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 49 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art49P3Mapping : LegalModel.EnumerationMapping nvP1Art49P3Scope :=
  nvP1Art49P3Scope.mapSingleExplicit "股东未按期足额缴纳出资的，除应当向公司足额缴纳外，还应当对给公司造成的损失承担赔偿责任。" [.clause]

@[legal_model] def nvP1Art50P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 50) "1" "有限责任公司设立时，股东未按照公司章程规定实际缴纳出资，或者实际出资的非货币财产的实际价额显著低于所认缴的出资额的，设立时的其他股东与该股东在出资不足的范围内承担连带责任。")
    "公司法第 50 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 50 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art50P1Mapping : LegalModel.EnumerationMapping nvP1Art50P1Scope :=
  nvP1Art50P1Scope.mapSingleExplicit "有限责任公司设立时，股东未按照公司章程规定实际缴纳出资，或者实际出资的非货币财产的实际价额显著低于所认缴的出资额的，设立时的其他股东与该股东在出资不足的范围内承担连带责任。" [.clause]

@[legal_model] def nvP1Art51P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 51) "1" "有限责任公司成立后，董事会应当对股东的出资情况进行核查，发现股东未按期足额缴纳公司章程规定的出资的，应当由公司向该股东发出书面催缴书，催缴出资。")
    "公司法第 51 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 51 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art51P1Mapping : LegalModel.EnumerationMapping nvP1Art51P1Scope :=
  nvP1Art51P1Scope.mapSingleExplicit "有限责任公司成立后，董事会应当对股东的出资情况进行核查，发现股东未按期足额缴纳公司章程规定的出资的，应当由公司向该股东发出书面催缴书，催缴出资。" [.clause]

@[legal_model] def nvP1Art51P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 51) "2" "未及时履行前款规定的义务，给公司造成损失的，负有责任的董事应当承担赔偿责任。")
    "公司法第 51 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 51 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art51P2Mapping : LegalModel.EnumerationMapping nvP1Art51P2Scope :=
  nvP1Art51P2Scope.mapSingleExplicit "未及时履行前款规定的义务，给公司造成损失的，负有责任的董事应当承担赔偿责任。" [.clause]

@[legal_model] def nvP1Art52P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 52) "1" "股东未按照公司章程规定的出资日期缴纳出资，公司依照前条第一款规定发出书面催缴书催缴出资的，可以载明缴纳出资的宽限期；宽限期自公司发出催缴书之日起，不得少于六十日。宽限期届满，股东仍未履行出资义务的，公司经董事会决议可以向该股东发出失权通知，通知应当以书面形式发出。自通知发出之日起，该股东丧失其未缴纳出资的股权。")
    "公司法第 52 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 52 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art52P1Mapping : LegalModel.EnumerationMapping nvP1Art52P1Scope :=
  nvP1Art52P1Scope.mapSingleExplicit "股东未按照公司章程规定的出资日期缴纳出资，公司依照前条第一款规定发出书面催缴书催缴出资的，可以载明缴纳出资的宽限期；宽限期自公司发出催缴书之日起，不得少于六十日。宽限期届满，股东仍未履行出资义务的，公司经董事会决议可以向该股东发出失权通知，通知应当以书面形式发出。自通知发出之日起，该股东丧失其未缴纳出资的股权。" [.clause]

@[legal_model] def nvP1Art52P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 52) "2" "依照前款规定丧失的股权应当依法转让，或者相应减少注册资本并注销该股权；六个月内未转让或者注销的，由公司其他股东按照其出资比例足额缴纳相应出资。")
    "公司法第 52 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 52 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art52P2Mapping : LegalModel.EnumerationMapping nvP1Art52P2Scope :=
  nvP1Art52P2Scope.mapSingleExplicit "依照前款规定丧失的股权应当依法转让，或者相应减少注册资本并注销该股权；六个月内未转让或者注销的，由公司其他股东按照其出资比例足额缴纳相应出资。" [.clause]

@[legal_model] def nvP1Art52P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 52) "3" "股东对失权有异议的，应当自接到失权通知之日起三十日内，向人民法院提起诉讼。")
    "公司法第 52 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 52 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art52P3Mapping : LegalModel.EnumerationMapping nvP1Art52P3Scope :=
  nvP1Art52P3Scope.mapSingleExplicit "股东对失权有异议的，应当自接到失权通知之日起三十日内，向人民法院提起诉讼。" [.clause]

@[legal_model] def nvP1Art53P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 53) "1" "公司成立后，股东不得抽逃出资。")
    "公司法第 53 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 53 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art53P1Mapping : LegalModel.EnumerationMapping nvP1Art53P1Scope :=
  nvP1Art53P1Scope.mapSingleExplicit "公司成立后，股东不得抽逃出资。" [.clause]

@[legal_model] def nvP1Art53P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 53) "2" "违反前款规定的，股东应当返还抽逃的出资；给公司造成损失的，负有责任的董事、监事、高级管理人员应当与该股东承担连带赔偿责任。")
    "公司法第 53 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 53 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art53P2Mapping : LegalModel.EnumerationMapping nvP1Art53P2Scope :=
  nvP1Art53P2Scope.mapSingleExplicit "违反前款规定的，股东应当返还抽逃的出资；给公司造成损失的，负有责任的董事、监事、高级管理人员应当与该股东承担连带赔偿责任。" [.clause]

@[legal_model] def nvP1Art54P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 54) "1" "公司不能清偿到期债务的，公司或者已到期债权的债权人有权要求已认缴出资但未届出资期限的股东提前缴纳出资。")
    "公司法第 54 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 54 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art54P1Mapping : LegalModel.EnumerationMapping nvP1Art54P1Scope :=
  nvP1Art54P1Scope.mapSingleExplicit "公司不能清偿到期债务的，公司或者已到期债权的债权人有权要求已认缴出资但未届出资期限的股东提前缴纳出资。" [.clause]

@[legal_model] def nvP1Art55P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 55) "1" "有限责任公司成立后，应当向股东签发出资证明书，记载下列事项：\n（一）公司名称；\n（二）公司成立日期；\n（三）公司注册资本；\n（四）股东的姓名或者名称、认缴和实缴的出资额、出资方式和出资日期；\n（五）出资证明书的编号和核发日期。")
    "公司法第 55 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 55 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art55P1Mapping : LegalModel.EnumerationMapping nvP1Art55P1Scope :=
  nvP1Art55P1Scope.mapSingleExplicit "有限责任公司成立后，应当向股东签发出资证明书，记载下列事项：\n（一）公司名称；\n（二）公司成立日期；\n（三）公司注册资本；\n（四）股东的姓名或者名称、认缴和实缴的出资额、出资方式和出资日期；\n（五）出资证明书的编号和核发日期。" [.clause]

@[legal_model] def nvP1Art55P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 55) "2" "出资证明书由法定代表人签名，并由公司盖章。")
    "公司法第 55 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 55 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art55P2Mapping : LegalModel.EnumerationMapping nvP1Art55P2Scope :=
  nvP1Art55P2Scope.mapSingleExplicit "出资证明书由法定代表人签名，并由公司盖章。" [.clause]

@[legal_model] def nvP1Art56P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 56) "1" "有限责任公司应当置备股东名册，记载下列事项：\n（一）股东的姓名或者名称及住所；\n（二）股东认缴和实缴的出资额、出资方式和出资日期；\n（三）出资证明书编号；\n（四）取得和丧失股东资格的日期。")
    "公司法第 56 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 56 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art56P1Mapping : LegalModel.EnumerationMapping nvP1Art56P1Scope :=
  nvP1Art56P1Scope.mapSingleExplicit "有限责任公司应当置备股东名册，记载下列事项：\n（一）股东的姓名或者名称及住所；\n（二）股东认缴和实缴的出资额、出资方式和出资日期；\n（三）出资证明书编号；\n（四）取得和丧失股东资格的日期。" [.clause]

@[legal_model] def nvP1Art56P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 56) "2" "记载于股东名册的股东，可以依股东名册主张行使股东权利。")
    "公司法第 56 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 56 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art56P2Mapping : LegalModel.EnumerationMapping nvP1Art56P2Scope :=
  nvP1Art56P2Scope.mapSingleExplicit "记载于股东名册的股东，可以依股东名册主张行使股东权利。" [.clause]

@[legal_model] def nvP1Art57P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 57) "1" "股东有权查阅、复制公司章程、股东名册、股东会会议记录、董事会会议决议、监事会会议决议和财务会计报告。")
    "公司法第 57 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 57 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art57P1Mapping : LegalModel.EnumerationMapping nvP1Art57P1Scope :=
  nvP1Art57P1Scope.mapSingleExplicit "股东有权查阅、复制公司章程、股东名册、股东会会议记录、董事会会议决议、监事会会议决议和财务会计报告。" [.clause]

@[legal_model] def nvP1Art57P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 57) "2" "股东可以要求查阅公司会计账簿、会计凭证。股东要求查阅公司会计账簿、会计凭证的，应当向公司提出书面请求，说明目的。公司有合理根据认为股东查阅会计账簿、会计凭证有不正当目的，可能损害公司合法利益的，可以拒绝提供查阅，并应当自股东提出书面请求之日起十五日内书面答复股东并说明理由。公司拒绝提供查阅的，股东可以向人民法院提起诉讼。")
    "公司法第 57 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 57 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art57P2Mapping : LegalModel.EnumerationMapping nvP1Art57P2Scope :=
  nvP1Art57P2Scope.mapSingleExplicit "股东可以要求查阅公司会计账簿、会计凭证。股东要求查阅公司会计账簿、会计凭证的，应当向公司提出书面请求，说明目的。公司有合理根据认为股东查阅会计账簿、会计凭证有不正当目的，可能损害公司合法利益的，可以拒绝提供查阅，并应当自股东提出书面请求之日起十五日内书面答复股东并说明理由。公司拒绝提供查阅的，股东可以向人民法院提起诉讼。" [.clause]

@[legal_model] def nvP1Art57P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 57) "3" "股东查阅前款规定的材料，可以委托会计师事务所、律师事务所等中介机构进行。")
    "公司法第 57 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 57 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art57P3Mapping : LegalModel.EnumerationMapping nvP1Art57P3Scope :=
  nvP1Art57P3Scope.mapSingleExplicit "股东查阅前款规定的材料，可以委托会计师事务所、律师事务所等中介机构进行。" [.clause]

@[legal_model] def nvP1Art57P4Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 57) "4" "股东及其委托的会计师事务所、律师事务所等中介机构查阅、复制有关材料，应当遵守有关保护国家秘密、商业秘密、个人隐私、个人信息等法律、行政法规的规定。")
    "公司法第 57 条第 4 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 57 条第 4 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art57P4Mapping : LegalModel.EnumerationMapping nvP1Art57P4Scope :=
  nvP1Art57P4Scope.mapSingleExplicit "股东及其委托的会计师事务所、律师事务所等中介机构查阅、复制有关材料，应当遵守有关保护国家秘密、商业秘密、个人隐私、个人信息等法律、行政法规的规定。" [.clause]

@[legal_model] def nvP1Art57P5Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 57) "5" "股东要求查阅、复制公司全资子公司相关材料的，适用前四款的规定。")
    "公司法第 57 条第 5 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 57 条第 5 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art57P5Mapping : LegalModel.EnumerationMapping nvP1Art57P5Scope :=
  nvP1Art57P5Scope.mapSingleExplicit "股东要求查阅、复制公司全资子公司相关材料的，适用前四款的规定。" [.clause]

@[legal_model] def nvP1Art58P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 58) "1" "有限责任公司股东会由全体股东组成。股东会是公司的权力机构，依照本法行使职权。")
    "公司法第 58 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 58 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art58P1Mapping : LegalModel.EnumerationMapping nvP1Art58P1Scope :=
  nvP1Art58P1Scope.mapSingleExplicit "有限责任公司股东会由全体股东组成。股东会是公司的权力机构，依照本法行使职权。" [.clause]

@[legal_model] def nvP1Art59P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 59) "1" "股东会行使下列职权：\n（一）选举和更换董事、监事，决定有关董事、监事的报酬事项；\n（二）审议批准董事会的报告；\n（三）审议批准监事会的报告；\n（四）审议批准公司的利润分配方案和弥补亏损方案；\n（五）对公司增加或者减少注册资本作出决议；\n（六）对发行公司债券作出决议；\n（七）对公司合并、分立、解散、清算或者变更公司形式作出决议；\n（八）修改公司章程；\n（九）公司章程规定的其他职权。")
    "公司法第 59 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 59 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art59P1Mapping : LegalModel.EnumerationMapping nvP1Art59P1Scope :=
  nvP1Art59P1Scope.mapSingleExplicit "股东会行使下列职权：\n（一）选举和更换董事、监事，决定有关董事、监事的报酬事项；\n（二）审议批准董事会的报告；\n（三）审议批准监事会的报告；\n（四）审议批准公司的利润分配方案和弥补亏损方案；\n（五）对公司增加或者减少注册资本作出决议；\n（六）对发行公司债券作出决议；\n（七）对公司合并、分立、解散、清算或者变更公司形式作出决议；\n（八）修改公司章程；\n（九）公司章程规定的其他职权。" [.clause]

@[legal_model] def nvP1Art59P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 59) "2" "股东会可以授权董事会对发行公司债券作出决议。")
    "公司法第 59 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 59 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art59P2Mapping : LegalModel.EnumerationMapping nvP1Art59P2Scope :=
  nvP1Art59P2Scope.mapSingleExplicit "股东会可以授权董事会对发行公司债券作出决议。" [.clause]

@[legal_model] def nvP1Art59P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 59) "3" "对本条第一款所列事项股东以书面形式一致表示同意的，可以不召开股东会会议，直接作出决定，并由全体股东在决定文件上签名或者盖章。")
    "公司法第 59 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 59 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art59P3Mapping : LegalModel.EnumerationMapping nvP1Art59P3Scope :=
  nvP1Art59P3Scope.mapSingleExplicit "对本条第一款所列事项股东以书面形式一致表示同意的，可以不召开股东会会议，直接作出决定，并由全体股东在决定文件上签名或者盖章。" [.clause]

@[legal_model] def nvP1Art60P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 60) "1" "只有一个股东的有限责任公司不设股东会。股东作出前条第一款所列事项的决定时，应当采用书面形式，并由股东签名或者盖章后置备于公司。")
    "公司法第 60 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 60 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art60P1Mapping : LegalModel.EnumerationMapping nvP1Art60P1Scope :=
  nvP1Art60P1Scope.mapSingleExplicit "只有一个股东的有限责任公司不设股东会。股东作出前条第一款所列事项的决定时，应当采用书面形式，并由股东签名或者盖章后置备于公司。" [.clause]

@[legal_model] def nvP1Art61P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 61) "1" "首次股东会会议由出资最多的股东召集和主持，依照本法规定行使职权。")
    "公司法第 61 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 61 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art61P1Mapping : LegalModel.EnumerationMapping nvP1Art61P1Scope :=
  nvP1Art61P1Scope.mapSingleExplicit "首次股东会会议由出资最多的股东召集和主持，依照本法规定行使职权。" [.clause]

@[legal_model] def nvP1Art62P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 62) "1" "股东会会议分为定期会议和临时会议。")
    "公司法第 62 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 62 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art62P1Mapping : LegalModel.EnumerationMapping nvP1Art62P1Scope :=
  nvP1Art62P1Scope.mapSingleExplicit "股东会会议分为定期会议和临时会议。" [.clause]

@[legal_model] def nvP1Art62P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 62) "2" "定期会议应当按照公司章程的规定按时召开。代表十分之一以上表决权的股东、三分之一以上的董事或者监事会提议召开临时会议的，应当召开临时会议。")
    "公司法第 62 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 62 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art62P2Mapping : LegalModel.EnumerationMapping nvP1Art62P2Scope :=
  nvP1Art62P2Scope.mapSingleExplicit "定期会议应当按照公司章程的规定按时召开。代表十分之一以上表决权的股东、三分之一以上的董事或者监事会提议召开临时会议的，应当召开临时会议。" [.clause]

@[legal_model] def nvP1Art63P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 63) "1" "股东会会议由董事会召集，董事长主持；董事长不能履行职务或者不履行职务的，由副董事长主持；副董事长不能履行职务或者不履行职务的，由过半数的董事共同推举一名董事主持。")
    "公司法第 63 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 63 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art63P1Mapping : LegalModel.EnumerationMapping nvP1Art63P1Scope :=
  nvP1Art63P1Scope.mapSingleExplicit "股东会会议由董事会召集，董事长主持；董事长不能履行职务或者不履行职务的，由副董事长主持；副董事长不能履行职务或者不履行职务的，由过半数的董事共同推举一名董事主持。" [.clause]

@[legal_model] def nvP1Art63P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 63) "2" "董事会不能履行或者不履行召集股东会会议职责的，由监事会召集和主持；监事会不召集和主持的，代表十分之一以上表决权的股东可以自行召集和主持。")
    "公司法第 63 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 63 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art63P2Mapping : LegalModel.EnumerationMapping nvP1Art63P2Scope :=
  nvP1Art63P2Scope.mapSingleExplicit "董事会不能履行或者不履行召集股东会会议职责的，由监事会召集和主持；监事会不召集和主持的，代表十分之一以上表决权的股东可以自行召集和主持。" [.clause]

@[legal_model] def nvP1Art64P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 64) "1" "召开股东会会议，应当于会议召开十五日前通知全体股东；但是，公司章程另有规定或者全体股东另有约定的除外。")
    "公司法第 64 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 64 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art64P1Mapping : LegalModel.EnumerationMapping nvP1Art64P1Scope :=
  nvP1Art64P1Scope.mapSingleExplicit "召开股东会会议，应当于会议召开十五日前通知全体股东；但是，公司章程另有规定或者全体股东另有约定的除外。" [.clause]

@[legal_model] def nvP1Art64P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 64) "2" "股东会应当对所议事项的决定作成会议记录，出席会议的股东应当在会议记录上签名或者盖章。")
    "公司法第 64 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 64 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art64P2Mapping : LegalModel.EnumerationMapping nvP1Art64P2Scope :=
  nvP1Art64P2Scope.mapSingleExplicit "股东会应当对所议事项的决定作成会议记录，出席会议的股东应当在会议记录上签名或者盖章。" [.clause]

@[legal_model] def nvP1Art65P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 65) "1" "股东会会议由股东按照出资比例行使表决权；但是，公司章程另有规定的除外。")
    "公司法第 65 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 65 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art65P1Mapping : LegalModel.EnumerationMapping nvP1Art65P1Scope :=
  nvP1Art65P1Scope.mapSingleExplicit "股东会会议由股东按照出资比例行使表决权；但是，公司章程另有规定的除外。" [.clause]

@[legal_model] def nvP1Art66P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 66) "1" "股东会的议事方式和表决程序，除本法有规定的外，由公司章程规定。")
    "公司法第 66 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 66 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art66P1Mapping : LegalModel.EnumerationMapping nvP1Art66P1Scope :=
  nvP1Art66P1Scope.mapSingleExplicit "股东会的议事方式和表决程序，除本法有规定的外，由公司章程规定。" [.clause]

@[legal_model] def nvP1Art66P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 66) "2" "股东会作出决议，应当经代表过半数表决权的股东通过。")
    "公司法第 66 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 66 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art66P2Mapping : LegalModel.EnumerationMapping nvP1Art66P2Scope :=
  nvP1Art66P2Scope.mapSingleExplicit "股东会作出决议，应当经代表过半数表决权的股东通过。" [.clause]

@[legal_model] def nvP1Art66P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 66) "3" "股东会作出修改公司章程、增加或者减少注册资本的决议，以及公司合并、分立、解散或者变更公司形式的决议，应当经代表三分之二以上表决权的股东通过。")
    "公司法第 66 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 66 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art66P3Mapping : LegalModel.EnumerationMapping nvP1Art66P3Scope :=
  nvP1Art66P3Scope.mapSingleExplicit "股东会作出修改公司章程、增加或者减少注册资本的决议，以及公司合并、分立、解散或者变更公司形式的决议，应当经代表三分之二以上表决权的股东通过。" [.clause]

@[legal_model] def nvP1Art67P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 67) "1" "有限责任公司设董事会，本法第七十五条另有规定的除外。")
    "公司法第 67 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 67 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art67P1Mapping : LegalModel.EnumerationMapping nvP1Art67P1Scope :=
  nvP1Art67P1Scope.mapSingleExplicit "有限责任公司设董事会，本法第七十五条另有规定的除外。" [.clause]

@[legal_model] def nvP1Art67P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 67) "2" "董事会行使下列职权：\n（一）召集股东会会议，并向股东会报告工作；\n（二）执行股东会的决议；\n（三）决定公司的经营计划和投资方案；\n（四）制订公司的利润分配方案和弥补亏损方案；\n（五）制订公司增加或者减少注册资本以及发行公司债券的方案；\n（六）制订公司合并、分立、解散或者变更公司形式的方案；\n（七）决定公司内部管理机构的设置；\n（八）决定聘任或者解聘公司经理及其报酬事项，并根据经理的提名决定聘任或者解聘公司副经理、财务负责人及其报酬事项；\n（九）制定公司的基本管理制度；\n（十）公司章程规定或者股东会授予的其他职权。")
    "公司法第 67 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 67 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art67P2Mapping : LegalModel.EnumerationMapping nvP1Art67P2Scope :=
  nvP1Art67P2Scope.mapSingleExplicit "董事会行使下列职权：\n（一）召集股东会会议，并向股东会报告工作；\n（二）执行股东会的决议；\n（三）决定公司的经营计划和投资方案；\n（四）制订公司的利润分配方案和弥补亏损方案；\n（五）制订公司增加或者减少注册资本以及发行公司债券的方案；\n（六）制订公司合并、分立、解散或者变更公司形式的方案；\n（七）决定公司内部管理机构的设置；\n（八）决定聘任或者解聘公司经理及其报酬事项，并根据经理的提名决定聘任或者解聘公司副经理、财务负责人及其报酬事项；\n（九）制定公司的基本管理制度；\n（十）公司章程规定或者股东会授予的其他职权。" [.clause]

@[legal_model] def nvP1Art67P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 67) "3" "公司章程对董事会职权的限制不得对抗善意相对人。")
    "公司法第 67 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 67 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art67P3Mapping : LegalModel.EnumerationMapping nvP1Art67P3Scope :=
  nvP1Art67P3Scope.mapSingleExplicit "公司章程对董事会职权的限制不得对抗善意相对人。" [.clause]

@[legal_model] def nvP1Art68P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 68) "1" "有限责任公司董事会成员为三人以上，其成员中可以有公司职工代表。职工人数三百人以上的有限责任公司，除依法设监事会并有公司职工代表的外，其董事会成员中应当有公司职工代表。董事会中的职工代表由公司职工通过职工代表大会、职工大会或者其他形式民主选举产生。")
    "公司法第 68 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 68 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art68P1Mapping : LegalModel.EnumerationMapping nvP1Art68P1Scope :=
  nvP1Art68P1Scope.mapSingleExplicit "有限责任公司董事会成员为三人以上，其成员中可以有公司职工代表。职工人数三百人以上的有限责任公司，除依法设监事会并有公司职工代表的外，其董事会成员中应当有公司职工代表。董事会中的职工代表由公司职工通过职工代表大会、职工大会或者其他形式民主选举产生。" [.clause]

@[legal_model] def nvP1Art68P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 68) "2" "董事会设董事长一人，可以设副董事长。董事长、副董事长的产生办法由公司章程规定。")
    "公司法第 68 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 68 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art68P2Mapping : LegalModel.EnumerationMapping nvP1Art68P2Scope :=
  nvP1Art68P2Scope.mapSingleExplicit "董事会设董事长一人，可以设副董事长。董事长、副董事长的产生办法由公司章程规定。" [.clause]

@[legal_model] def nvP1Art69P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 69) "1" "有限责任公司可以按照公司章程的规定在董事会中设置由董事组成的审计委员会，行使本法规定的监事会的职权，不设监事会或者监事。公司董事会成员中的职工代表可以成为审计委员会成员。")
    "公司法第 69 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 69 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art69P1Mapping : LegalModel.EnumerationMapping nvP1Art69P1Scope :=
  nvP1Art69P1Scope.mapSingleExplicit "有限责任公司可以按照公司章程的规定在董事会中设置由董事组成的审计委员会，行使本法规定的监事会的职权，不设监事会或者监事。公司董事会成员中的职工代表可以成为审计委员会成员。" [.clause]

@[legal_model] def nvP1Art70P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 70) "1" "董事任期由公司章程规定，但每届任期不得超过三年。董事任期届满，连选可以连任。")
    "公司法第 70 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 70 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art70P1Mapping : LegalModel.EnumerationMapping nvP1Art70P1Scope :=
  nvP1Art70P1Scope.mapSingleExplicit "董事任期由公司章程规定，但每届任期不得超过三年。董事任期届满，连选可以连任。" [.clause]

@[legal_model] def nvP1Art70P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 70) "2" "董事任期届满未及时改选，或者董事在任期内辞任导致董事会成员低于法定人数的，在改选出的董事就任前，原董事仍应当依照法律、行政法规和公司章程的规定，履行董事职务。")
    "公司法第 70 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 70 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art70P2Mapping : LegalModel.EnumerationMapping nvP1Art70P2Scope :=
  nvP1Art70P2Scope.mapSingleExplicit "董事任期届满未及时改选，或者董事在任期内辞任导致董事会成员低于法定人数的，在改选出的董事就任前，原董事仍应当依照法律、行政法规和公司章程的规定，履行董事职务。" [.clause]

@[legal_model] def nvP1Art70P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 70) "3" "董事辞任的，应当以书面形式通知公司，公司收到通知之日辞任生效，但存在前款规定情形的，董事应当继续履行职务。")
    "公司法第 70 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 70 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art70P3Mapping : LegalModel.EnumerationMapping nvP1Art70P3Scope :=
  nvP1Art70P3Scope.mapSingleExplicit "董事辞任的，应当以书面形式通知公司，公司收到通知之日辞任生效，但存在前款规定情形的，董事应当继续履行职务。" [.clause]

@[legal_model] def nvP1Art71P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 71) "1" "股东会可以决议解任董事，决议作出之日解任生效。")
    "公司法第 71 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 71 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art71P1Mapping : LegalModel.EnumerationMapping nvP1Art71P1Scope :=
  nvP1Art71P1Scope.mapSingleExplicit "股东会可以决议解任董事，决议作出之日解任生效。" [.clause]

@[legal_model] def nvP1Art71P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 71) "2" "无正当理由，在任期届满前解任董事的，该董事可以要求公司予以赔偿。")
    "公司法第 71 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 71 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art71P2Mapping : LegalModel.EnumerationMapping nvP1Art71P2Scope :=
  nvP1Art71P2Scope.mapSingleExplicit "无正当理由，在任期届满前解任董事的，该董事可以要求公司予以赔偿。" [.clause]

@[legal_model] def nvP1Art72P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 72) "1" "董事会会议由董事长召集和主持；董事长不能履行职务或者不履行职务的，由副董事长召集和主持；副董事长不能履行职务或者不履行职务的，由过半数的董事共同推举一名董事召集和主持。")
    "公司法第 72 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 72 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art72P1Mapping : LegalModel.EnumerationMapping nvP1Art72P1Scope :=
  nvP1Art72P1Scope.mapSingleExplicit "董事会会议由董事长召集和主持；董事长不能履行职务或者不履行职务的，由副董事长召集和主持；副董事长不能履行职务或者不履行职务的，由过半数的董事共同推举一名董事召集和主持。" [.clause]

@[legal_model] def nvP1Art73P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 73) "1" "董事会的议事方式和表决程序，除本法有规定的外，由公司章程规定。")
    "公司法第 73 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 73 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art73P1Mapping : LegalModel.EnumerationMapping nvP1Art73P1Scope :=
  nvP1Art73P1Scope.mapSingleExplicit "董事会的议事方式和表决程序，除本法有规定的外，由公司章程规定。" [.clause]

@[legal_model] def nvP1Art73P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 73) "2" "董事会会议应当有过半数的董事出席方可举行。董事会作出决议，应当经全体董事的过半数通过。")
    "公司法第 73 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 73 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art73P2Mapping : LegalModel.EnumerationMapping nvP1Art73P2Scope :=
  nvP1Art73P2Scope.mapSingleExplicit "董事会会议应当有过半数的董事出席方可举行。董事会作出决议，应当经全体董事的过半数通过。" [.clause]

@[legal_model] def nvP1Art73P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 73) "3" "董事会决议的表决，应当一人一票。")
    "公司法第 73 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 73 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art73P3Mapping : LegalModel.EnumerationMapping nvP1Art73P3Scope :=
  nvP1Art73P3Scope.mapSingleExplicit "董事会决议的表决，应当一人一票。" [.clause]

@[legal_model] def nvP1Art73P4Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 73) "4" "董事会应当对所议事项的决定作成会议记录，出席会议的董事应当在会议记录上签名。")
    "公司法第 73 条第 4 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 73 条第 4 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art73P4Mapping : LegalModel.EnumerationMapping nvP1Art73P4Scope :=
  nvP1Art73P4Scope.mapSingleExplicit "董事会应当对所议事项的决定作成会议记录，出席会议的董事应当在会议记录上签名。" [.clause]

@[legal_model] def nvP1Art74P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 74) "1" "有限责任公司可以设经理，由董事会决定聘任或者解聘。")
    "公司法第 74 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 74 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art74P1Mapping : LegalModel.EnumerationMapping nvP1Art74P1Scope :=
  nvP1Art74P1Scope.mapSingleExplicit "有限责任公司可以设经理，由董事会决定聘任或者解聘。" [.clause]

@[legal_model] def nvP1Art74P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 74) "2" "经理对董事会负责，根据公司章程的规定或者董事会的授权行使职权。经理列席董事会会议。")
    "公司法第 74 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 74 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art74P2Mapping : LegalModel.EnumerationMapping nvP1Art74P2Scope :=
  nvP1Art74P2Scope.mapSingleExplicit "经理对董事会负责，根据公司章程的规定或者董事会的授权行使职权。经理列席董事会会议。" [.clause]

@[legal_model] def nvP1Art75P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 75) "1" "规模较小或者股东人数较少的有限责任公司，可以不设董事会，设一名董事，行使本法规定的董事会的职权。该董事可以兼任公司经理。")
    "公司法第 75 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 75 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art75P1Mapping : LegalModel.EnumerationMapping nvP1Art75P1Scope :=
  nvP1Art75P1Scope.mapSingleExplicit "规模较小或者股东人数较少的有限责任公司，可以不设董事会，设一名董事，行使本法规定的董事会的职权。该董事可以兼任公司经理。" [.clause]

@[legal_model] def nvP1Art76P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 76) "1" "有限责任公司设监事会，本法第六十九条、第八十三条另有规定的除外。")
    "公司法第 76 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 76 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art76P1Mapping : LegalModel.EnumerationMapping nvP1Art76P1Scope :=
  nvP1Art76P1Scope.mapSingleExplicit "有限责任公司设监事会，本法第六十九条、第八十三条另有规定的除外。" [.clause]

@[legal_model] def nvP1Art76P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 76) "2" "监事会成员为三人以上。监事会成员应当包括股东代表和适当比例的公司职工代表，其中职工代表的比例不得低于三分之一，具体比例由公司章程规定。监事会中的职工代表由公司职工通过职工代表大会、职工大会或者其他形式民主选举产生。")
    "公司法第 76 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 76 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art76P2Mapping : LegalModel.EnumerationMapping nvP1Art76P2Scope :=
  nvP1Art76P2Scope.mapSingleExplicit "监事会成员为三人以上。监事会成员应当包括股东代表和适当比例的公司职工代表，其中职工代表的比例不得低于三分之一，具体比例由公司章程规定。监事会中的职工代表由公司职工通过职工代表大会、职工大会或者其他形式民主选举产生。" [.clause]

@[legal_model] def nvP1Art76P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 76) "3" "监事会设主席一人，由全体监事过半数选举产生。监事会主席召集和主持监事会会议；监事会主席不能履行职务或者不履行职务的，由过半数的监事共同推举一名监事召集和主持监事会会议。")
    "公司法第 76 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 76 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art76P3Mapping : LegalModel.EnumerationMapping nvP1Art76P3Scope :=
  nvP1Art76P3Scope.mapSingleExplicit "监事会设主席一人，由全体监事过半数选举产生。监事会主席召集和主持监事会会议；监事会主席不能履行职务或者不履行职务的，由过半数的监事共同推举一名监事召集和主持监事会会议。" [.clause]

@[legal_model] def nvP1Art76P4Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 76) "4" "董事、高级管理人员不得兼任监事。")
    "公司法第 76 条第 4 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 76 条第 4 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art76P4Mapping : LegalModel.EnumerationMapping nvP1Art76P4Scope :=
  nvP1Art76P4Scope.mapSingleExplicit "董事、高级管理人员不得兼任监事。" [.clause]

@[legal_model] def nvP1Art77P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 77) "1" "监事的任期每届为三年。监事任期届满，连选可以连任。")
    "公司法第 77 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 77 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art77P1Mapping : LegalModel.EnumerationMapping nvP1Art77P1Scope :=
  nvP1Art77P1Scope.mapSingleExplicit "监事的任期每届为三年。监事任期届满，连选可以连任。" [.clause]

@[legal_model] def nvP1Art77P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 77) "2" "监事任期届满未及时改选，或者监事在任期内辞任导致监事会成员低于法定人数的，在改选出的监事就任前，原监事仍应当依照法律、行政法规和公司章程的规定，履行监事职务。")
    "公司法第 77 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 77 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art77P2Mapping : LegalModel.EnumerationMapping nvP1Art77P2Scope :=
  nvP1Art77P2Scope.mapSingleExplicit "监事任期届满未及时改选，或者监事在任期内辞任导致监事会成员低于法定人数的，在改选出的监事就任前，原监事仍应当依照法律、行政法规和公司章程的规定，履行监事职务。" [.clause]

@[legal_model] def nvP1Art78P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 78) "1" "监事会行使下列职权：\n（一）检查公司财务；\n（二）对董事、高级管理人员执行职务的行为进行监督，对违反法律、行政法规、公司章程或者股东会决议的董事、高级管理人员提出解任的建议；\n（三）当董事、高级管理人员的行为损害公司的利益时，要求董事、高级管理人员予以纠正；\n（四）提议召开临时股东会会议，在董事会不履行本法规定的召集和主持股东会会议职责时召集和主持股东会会议；\n（五）向股东会会议提出提案；\n（六）依照本法第一百八十九条的规定，对董事、高级管理人员提起诉讼；\n（七）公司章程规定的其他职权。")
    "公司法第 78 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 78 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art78P1Mapping : LegalModel.EnumerationMapping nvP1Art78P1Scope :=
  nvP1Art78P1Scope.mapSingleExplicit "监事会行使下列职权：\n（一）检查公司财务；\n（二）对董事、高级管理人员执行职务的行为进行监督，对违反法律、行政法规、公司章程或者股东会决议的董事、高级管理人员提出解任的建议；\n（三）当董事、高级管理人员的行为损害公司的利益时，要求董事、高级管理人员予以纠正；\n（四）提议召开临时股东会会议，在董事会不履行本法规定的召集和主持股东会会议职责时召集和主持股东会会议；\n（五）向股东会会议提出提案；\n（六）依照本法第一百八十九条的规定，对董事、高级管理人员提起诉讼；\n（七）公司章程规定的其他职权。" [.clause]

@[legal_model] def nvP1Art79P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 79) "1" "监事可以列席董事会会议，并对董事会决议事项提出质询或者建议。")
    "公司法第 79 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 79 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art79P1Mapping : LegalModel.EnumerationMapping nvP1Art79P1Scope :=
  nvP1Art79P1Scope.mapSingleExplicit "监事可以列席董事会会议，并对董事会决议事项提出质询或者建议。" [.clause]

@[legal_model] def nvP1Art79P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 79) "2" "监事会发现公司经营情况异常，可以进行调查；必要时，可以聘请会计师事务所等协助其工作，费用由公司承担。")
    "公司法第 79 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 79 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art79P2Mapping : LegalModel.EnumerationMapping nvP1Art79P2Scope :=
  nvP1Art79P2Scope.mapSingleExplicit "监事会发现公司经营情况异常，可以进行调查；必要时，可以聘请会计师事务所等协助其工作，费用由公司承担。" [.clause]

@[legal_model] def nvP1Art80P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 80) "1" "监事会可以要求董事、高级管理人员提交执行职务的报告。")
    "公司法第 80 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 80 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art80P1Mapping : LegalModel.EnumerationMapping nvP1Art80P1Scope :=
  nvP1Art80P1Scope.mapSingleExplicit "监事会可以要求董事、高级管理人员提交执行职务的报告。" [.clause]

@[legal_model] def nvP1Art80P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 80) "2" "董事、高级管理人员应当如实向监事会提供有关情况和资料，不得妨碍监事会或者监事行使职权。")
    "公司法第 80 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 80 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art80P2Mapping : LegalModel.EnumerationMapping nvP1Art80P2Scope :=
  nvP1Art80P2Scope.mapSingleExplicit "董事、高级管理人员应当如实向监事会提供有关情况和资料，不得妨碍监事会或者监事行使职权。" [.clause]

@[legal_model] def nvP1Art81P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 81) "1" "监事会每年度至少召开一次会议，监事可以提议召开临时监事会会议。")
    "公司法第 81 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 81 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art81P1Mapping : LegalModel.EnumerationMapping nvP1Art81P1Scope :=
  nvP1Art81P1Scope.mapSingleExplicit "监事会每年度至少召开一次会议，监事可以提议召开临时监事会会议。" [.clause]

@[legal_model] def nvP1Art81P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 81) "2" "监事会的议事方式和表决程序，除本法有规定的外，由公司章程规定。")
    "公司法第 81 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 81 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art81P2Mapping : LegalModel.EnumerationMapping nvP1Art81P2Scope :=
  nvP1Art81P2Scope.mapSingleExplicit "监事会的议事方式和表决程序，除本法有规定的外，由公司章程规定。" [.clause]

@[legal_model] def nvP1Art81P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 81) "3" "监事会决议应当经全体监事的过半数通过。")
    "公司法第 81 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 81 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art81P3Mapping : LegalModel.EnumerationMapping nvP1Art81P3Scope :=
  nvP1Art81P3Scope.mapSingleExplicit "监事会决议应当经全体监事的过半数通过。" [.clause]

@[legal_model] def nvP1Art81P4Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 81) "4" "监事会决议的表决，应当一人一票。")
    "公司法第 81 条第 4 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 81 条第 4 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art81P4Mapping : LegalModel.EnumerationMapping nvP1Art81P4Scope :=
  nvP1Art81P4Scope.mapSingleExplicit "监事会决议的表决，应当一人一票。" [.clause]

@[legal_model] def nvP1Art81P5Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 81) "5" "监事会应当对所议事项的决定作成会议记录，出席会议的监事应当在会议记录上签名。")
    "公司法第 81 条第 5 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 81 条第 5 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art81P5Mapping : LegalModel.EnumerationMapping nvP1Art81P5Scope :=
  nvP1Art81P5Scope.mapSingleExplicit "监事会应当对所议事项的决定作成会议记录，出席会议的监事应当在会议记录上签名。" [.clause]

@[legal_model] def nvP1Art82P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 82) "1" "监事会行使职权所必需的费用，由公司承担。")
    "公司法第 82 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 82 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art82P1Mapping : LegalModel.EnumerationMapping nvP1Art82P1Scope :=
  nvP1Art82P1Scope.mapSingleExplicit "监事会行使职权所必需的费用，由公司承担。" [.clause]

@[legal_model] def nvP1Art83P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 83) "1" "规模较小或者股东人数较少的有限责任公司，可以不设监事会，设一名监事，行使本法规定的监事会的职权；经全体股东一致同意，也可以不设监事。")
    "公司法第 83 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 83 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art83P1Mapping : LegalModel.EnumerationMapping nvP1Art83P1Scope :=
  nvP1Art83P1Scope.mapSingleExplicit "规模较小或者股东人数较少的有限责任公司，可以不设监事会，设一名监事，行使本法规定的监事会的职权；经全体股东一致同意，也可以不设监事。" [.clause]

@[legal_model] def nvP1Art84P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 84) "1" "有限责任公司的股东之间可以相互转让其全部或者部分股权。")
    "公司法第 84 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 84 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art84P1Mapping : LegalModel.EnumerationMapping nvP1Art84P1Scope :=
  nvP1Art84P1Scope.mapSingleExplicit "有限责任公司的股东之间可以相互转让其全部或者部分股权。" [.clause]

@[legal_model] def nvP1Art84P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 84) "2" "股东向股东以外的人转让股权的，应当将股权转让的数量、价格、支付方式和期限等事项书面通知其他股东，其他股东在同等条件下有优先购买权。股东自接到书面通知之日起三十日内未答复的，视为放弃优先购买权。两个以上股东行使优先购买权的，协商确定各自的购买比例；协商不成的，按照转让时各自的出资比例行使优先购买权。")
    "公司法第 84 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 84 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art84P2Mapping : LegalModel.EnumerationMapping nvP1Art84P2Scope :=
  nvP1Art84P2Scope.mapSingleExplicit "股东向股东以外的人转让股权的，应当将股权转让的数量、价格、支付方式和期限等事项书面通知其他股东，其他股东在同等条件下有优先购买权。股东自接到书面通知之日起三十日内未答复的，视为放弃优先购买权。两个以上股东行使优先购买权的，协商确定各自的购买比例；协商不成的，按照转让时各自的出资比例行使优先购买权。" [.clause]

@[legal_model] def nvP1Art84P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 84) "3" "公司章程对股权转让另有规定的，从其规定。")
    "公司法第 84 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 84 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art84P3Mapping : LegalModel.EnumerationMapping nvP1Art84P3Scope :=
  nvP1Art84P3Scope.mapSingleExplicit "公司章程对股权转让另有规定的，从其规定。" [.clause]

@[legal_model] def nvP1Art85P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 85) "1" "人民法院依照法律规定的强制执行程序转让股东的股权时，应当通知公司及全体股东，其他股东在同等条件下有优先购买权。其他股东自人民法院通知之日起满二十日不行使优先购买权的，视为放弃优先购买权。")
    "公司法第 85 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 85 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art85P1Mapping : LegalModel.EnumerationMapping nvP1Art85P1Scope :=
  nvP1Art85P1Scope.mapSingleExplicit "人民法院依照法律规定的强制执行程序转让股东的股权时，应当通知公司及全体股东，其他股东在同等条件下有优先购买权。其他股东自人民法院通知之日起满二十日不行使优先购买权的，视为放弃优先购买权。" [.clause]

@[legal_model] def nvP1Art86P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 86) "1" "股东转让股权的，应当书面通知公司，请求变更股东名册；需要办理变更登记的，并请求公司向公司登记机关办理变更登记。公司拒绝或者在合理期限内不予答复的，转让人、受让人可以依法向人民法院提起诉讼。")
    "公司法第 86 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 86 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art86P1Mapping : LegalModel.EnumerationMapping nvP1Art86P1Scope :=
  nvP1Art86P1Scope.mapSingleExplicit "股东转让股权的，应当书面通知公司，请求变更股东名册；需要办理变更登记的，并请求公司向公司登记机关办理变更登记。公司拒绝或者在合理期限内不予答复的，转让人、受让人可以依法向人民法院提起诉讼。" [.clause]

@[legal_model] def nvP1Art86P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 86) "2" "股权转让的，受让人自记载于股东名册时起可以向公司主张行使股东权利。")
    "公司法第 86 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 86 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art86P2Mapping : LegalModel.EnumerationMapping nvP1Art86P2Scope :=
  nvP1Art86P2Scope.mapSingleExplicit "股权转让的，受让人自记载于股东名册时起可以向公司主张行使股东权利。" [.clause]

@[legal_model] def nvP1Art87P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 87) "1" "依照本法转让股权后，公司应当及时注销原股东的出资证明书，向新股东签发出资证明书，并相应修改公司章程和股东名册中有关股东及其出资额的记载。对公司章程的该项修改不需再由股东会表决。")
    "公司法第 87 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 87 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art87P1Mapping : LegalModel.EnumerationMapping nvP1Art87P1Scope :=
  nvP1Art87P1Scope.mapSingleExplicit "依照本法转让股权后，公司应当及时注销原股东的出资证明书，向新股东签发出资证明书，并相应修改公司章程和股东名册中有关股东及其出资额的记载。对公司章程的该项修改不需再由股东会表决。" [.clause]

@[legal_model] def nvP1Art88P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 88) "1" "股东转让已认缴出资但未届出资期限的股权的，由受让人承担缴纳该出资的义务；受让人未按期足额缴纳出资的，转让人对受让人未按期缴纳的出资承担补充责任。")
    "公司法第 88 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 88 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art88P1Mapping : LegalModel.EnumerationMapping nvP1Art88P1Scope :=
  nvP1Art88P1Scope.mapSingleExplicit "股东转让已认缴出资但未届出资期限的股权的，由受让人承担缴纳该出资的义务；受让人未按期足额缴纳出资的，转让人对受让人未按期缴纳的出资承担补充责任。" [.clause]

@[legal_model] def nvP1Art88P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 88) "2" "未按照公司章程规定的出资日期缴纳出资或者作为出资的非货币财产的实际价额显著低于所认缴的出资额的股东转让股权的，转让人与受让人在出资不足的范围内承担连带责任；受让人不知道且不应当知道存在上述情形的，由转让人承担责任。")
    "公司法第 88 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 88 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art88P2Mapping : LegalModel.EnumerationMapping nvP1Art88P2Scope :=
  nvP1Art88P2Scope.mapSingleExplicit "未按照公司章程规定的出资日期缴纳出资或者作为出资的非货币财产的实际价额显著低于所认缴的出资额的股东转让股权的，转让人与受让人在出资不足的范围内承担连带责任；受让人不知道且不应当知道存在上述情形的，由转让人承担责任。" [.clause]

@[legal_model] def nvP1Art89P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 89) "1" "有下列情形之一的，对股东会该项决议投反对票的股东可以请求公司按照合理的价格收购其股权：\n（一）公司连续五年不向股东分配利润，而公司该五年连续盈利，并且符合本法规定的分配利润条件；\n（二）公司合并、分立、转让主要财产；\n（三）公司章程规定的营业期限届满或者章程规定的其他解散事由出现，股东会通过决议修改章程使公司存续。")
    "公司法第 89 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 89 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art89P1Mapping : LegalModel.EnumerationMapping nvP1Art89P1Scope :=
  nvP1Art89P1Scope.mapSingleExplicit "有下列情形之一的，对股东会该项决议投反对票的股东可以请求公司按照合理的价格收购其股权：\n（一）公司连续五年不向股东分配利润，而公司该五年连续盈利，并且符合本法规定的分配利润条件；\n（二）公司合并、分立、转让主要财产；\n（三）公司章程规定的营业期限届满或者章程规定的其他解散事由出现，股东会通过决议修改章程使公司存续。" [.clause]

@[legal_model] def nvP1Art89P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 89) "2" "自股东会决议作出之日起六十日内，股东与公司不能达成股权收购协议的，股东可以自股东会决议作出之日起九十日内向人民法院提起诉讼。")
    "公司法第 89 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 89 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art89P2Mapping : LegalModel.EnumerationMapping nvP1Art89P2Scope :=
  nvP1Art89P2Scope.mapSingleExplicit "自股东会决议作出之日起六十日内，股东与公司不能达成股权收购协议的，股东可以自股东会决议作出之日起九十日内向人民法院提起诉讼。" [.clause]

@[legal_model] def nvP1Art89P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 89) "3" "公司的控股股东滥用股东权利，严重损害公司或者其他股东利益的，其他股东有权请求公司按照合理的价格收购其股权。")
    "公司法第 89 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 89 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art89P3Mapping : LegalModel.EnumerationMapping nvP1Art89P3Scope :=
  nvP1Art89P3Scope.mapSingleExplicit "公司的控股股东滥用股东权利，严重损害公司或者其他股东利益的，其他股东有权请求公司按照合理的价格收购其股权。" [.clause]

@[legal_model] def nvP1Art89P4Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 89) "4" "公司因本条第一款、第三款规定的情形收购的本公司股权，应当在六个月内依法转让或者注销。")
    "公司法第 89 条第 4 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 89 条第 4 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art89P4Mapping : LegalModel.EnumerationMapping nvP1Art89P4Scope :=
  nvP1Art89P4Scope.mapSingleExplicit "公司因本条第一款、第三款规定的情形收购的本公司股权，应当在六个月内依法转让或者注销。" [.clause]

@[legal_model] def nvP1Art90P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 90) "1" "自然人股东死亡后，其合法继承人可以继承股东资格；但是，公司章程另有规定的除外。")
    "公司法第 90 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 90 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art90P1Mapping : LegalModel.EnumerationMapping nvP1Art90P1Scope :=
  nvP1Art90P1Scope.mapSingleExplicit "自然人股东死亡后，其合法继承人可以继承股东资格；但是，公司章程另有规定的除外。" [.clause]

@[legal_model] def nvP1Art91P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 91) "1" "设立股份有限公司，可以采取发起设立或者募集设立的方式。")
    "公司法第 91 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 91 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art91P1Mapping : LegalModel.EnumerationMapping nvP1Art91P1Scope :=
  nvP1Art91P1Scope.mapSingleExplicit "设立股份有限公司，可以采取发起设立或者募集设立的方式。" [.clause]

@[legal_model] def nvP1Art91P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 91) "2" "发起设立，是指由发起人认购设立公司时应发行的全部股份而设立公司。")
    "公司法第 91 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 91 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art91P2Mapping : LegalModel.EnumerationMapping nvP1Art91P2Scope :=
  nvP1Art91P2Scope.mapSingleExplicit "发起设立，是指由发起人认购设立公司时应发行的全部股份而设立公司。" [.clause]

@[legal_model] def nvP1Art91P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 91) "3" "募集设立，是指由发起人认购设立公司时应发行股份的一部分，其余股份向特定对象募集或者向社会公开募集而设立公司。")
    "公司法第 91 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 91 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art91P3Mapping : LegalModel.EnumerationMapping nvP1Art91P3Scope :=
  nvP1Art91P3Scope.mapSingleExplicit "募集设立，是指由发起人认购设立公司时应发行股份的一部分，其余股份向特定对象募集或者向社会公开募集而设立公司。" [.clause]

@[legal_model] def nvP1Art92P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 92) "1" "设立股份有限公司，应当有一人以上二百人以下为发起人，其中应当有半数以上的发起人在中华人民共和国境内有住所。")
    "公司法第 92 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 92 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art92P1Mapping : LegalModel.EnumerationMapping nvP1Art92P1Scope :=
  nvP1Art92P1Scope.mapSingleExplicit "设立股份有限公司，应当有一人以上二百人以下为发起人，其中应当有半数以上的发起人在中华人民共和国境内有住所。" [.clause]

@[legal_model] def nvP1Art93P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 93) "1" "股份有限公司发起人承担公司筹办事务。")
    "公司法第 93 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 93 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art93P1Mapping : LegalModel.EnumerationMapping nvP1Art93P1Scope :=
  nvP1Art93P1Scope.mapSingleExplicit "股份有限公司发起人承担公司筹办事务。" [.clause]

@[legal_model] def nvP1Art93P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 93) "2" "发起人应当签订发起人协议，明确各自在公司设立过程中的权利和义务。")
    "公司法第 93 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 93 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art93P2Mapping : LegalModel.EnumerationMapping nvP1Art93P2Scope :=
  nvP1Art93P2Scope.mapSingleExplicit "发起人应当签订发起人协议，明确各自在公司设立过程中的权利和义务。" [.clause]

@[legal_model] def nvP1Art94P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 94) "1" "设立股份有限公司，应当由发起人共同制订公司章程。")
    "公司法第 94 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 94 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art94P1Mapping : LegalModel.EnumerationMapping nvP1Art94P1Scope :=
  nvP1Art94P1Scope.mapSingleExplicit "设立股份有限公司，应当由发起人共同制订公司章程。" [.clause]

@[legal_model] def nvP1Art95P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 95) "1" "股份有限公司章程应当载明下列事项：\n（一）公司名称和住所；\n（二）公司经营范围；\n（三）公司设立方式；\n（四）公司注册资本、已发行的股份数和设立时发行的股份数，面额股的每股金额；\n（五）发行类别股的，每一类别股的股份数及其权利和义务；\n（六）发起人的姓名或者名称、认购的股份数、出资方式；\n（七）董事会的组成、职权和议事规则；\n（八）公司法定代表人的产生、变更办法；\n（九）监事会的组成、职权和议事规则；\n（十）公司利润分配办法；\n（十一）公司的解散事由与清算办法；\n（十二）公司的通知和公告办法；\n（十三）股东会认为需要规定的其他事项。")
    "公司法第 95 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 95 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art95P1Mapping : LegalModel.EnumerationMapping nvP1Art95P1Scope :=
  nvP1Art95P1Scope.mapSingleExplicit "股份有限公司章程应当载明下列事项：\n（一）公司名称和住所；\n（二）公司经营范围；\n（三）公司设立方式；\n（四）公司注册资本、已发行的股份数和设立时发行的股份数，面额股的每股金额；\n（五）发行类别股的，每一类别股的股份数及其权利和义务；\n（六）发起人的姓名或者名称、认购的股份数、出资方式；\n（七）董事会的组成、职权和议事规则；\n（八）公司法定代表人的产生、变更办法；\n（九）监事会的组成、职权和议事规则；\n（十）公司利润分配办法；\n（十一）公司的解散事由与清算办法；\n（十二）公司的通知和公告办法；\n（十三）股东会认为需要规定的其他事项。" [.clause]

@[legal_model] def nvP1Art96P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 96) "1" "股份有限公司的注册资本为在公司登记机关登记的已发行股份的股本总额。在发起人认购的股份缴足前，不得向他人募集股份。")
    "公司法第 96 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 96 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art96P1Mapping : LegalModel.EnumerationMapping nvP1Art96P1Scope :=
  nvP1Art96P1Scope.mapSingleExplicit "股份有限公司的注册资本为在公司登记机关登记的已发行股份的股本总额。在发起人认购的股份缴足前，不得向他人募集股份。" [.clause]

@[legal_model] def nvP1Art96P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 96) "2" "法律、行政法规以及国务院决定对股份有限公司注册资本最低限额另有规定的，从其规定。")
    "公司法第 96 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 96 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art96P2Mapping : LegalModel.EnumerationMapping nvP1Art96P2Scope :=
  nvP1Art96P2Scope.mapSingleExplicit "法律、行政法规以及国务院决定对股份有限公司注册资本最低限额另有规定的，从其规定。" [.clause]

@[legal_model] def nvP1Art97P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 97) "1" "以发起设立方式设立股份有限公司的，发起人应当认足公司章程规定的公司设立时应发行的股份。")
    "公司法第 97 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 97 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art97P1Mapping : LegalModel.EnumerationMapping nvP1Art97P1Scope :=
  nvP1Art97P1Scope.mapSingleExplicit "以发起设立方式设立股份有限公司的，发起人应当认足公司章程规定的公司设立时应发行的股份。" [.clause]

@[legal_model] def nvP1Art97P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 97) "2" "以募集设立方式设立股份有限公司的，发起人认购的股份不得少于公司章程规定的公司设立时应发行股份总数的百分之三十五；但是，法律、行政法规另有规定的，从其规定。")
    "公司法第 97 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 97 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art97P2Mapping : LegalModel.EnumerationMapping nvP1Art97P2Scope :=
  nvP1Art97P2Scope.mapSingleExplicit "以募集设立方式设立股份有限公司的，发起人认购的股份不得少于公司章程规定的公司设立时应发行股份总数的百分之三十五；但是，法律、行政法规另有规定的，从其规定。" [.clause]

@[legal_model] def nvP1Art98P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 98) "1" "发起人应当在公司成立前按照其认购的股份全额缴纳股款。")
    "公司法第 98 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 98 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art98P1Mapping : LegalModel.EnumerationMapping nvP1Art98P1Scope :=
  nvP1Art98P1Scope.mapSingleExplicit "发起人应当在公司成立前按照其认购的股份全额缴纳股款。" [.clause]

@[legal_model] def nvP1Art98P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 98) "2" "发起人的出资，适用本法第四十八条、第四十九条第二款关于有限责任公司股东出资的规定。")
    "公司法第 98 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 98 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art98P2Mapping : LegalModel.EnumerationMapping nvP1Art98P2Scope :=
  nvP1Art98P2Scope.mapSingleExplicit "发起人的出资，适用本法第四十八条、第四十九条第二款关于有限责任公司股东出资的规定。" [.clause]

@[legal_model] def nvP1Art99P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 99) "1" "发起人不按照其认购的股份缴纳股款，或者作为出资的非货币财产的实际价额显著低于所认购的股份的，其他发起人与该发起人在出资不足的范围内承担连带责任。")
    "公司法第 99 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 99 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art99P1Mapping : LegalModel.EnumerationMapping nvP1Art99P1Scope :=
  nvP1Art99P1Scope.mapSingleExplicit "发起人不按照其认购的股份缴纳股款，或者作为出资的非货币财产的实际价额显著低于所认购的股份的，其他发起人与该发起人在出资不足的范围内承担连带责任。" [.clause]

@[legal_model] def nvP1Art100P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 100) "1" "发起人向社会公开募集股份，应当公告招股说明书，并制作认股书。认股书应当载明本法第一百五十四条第二款、第三款所列事项，由认股人填写认购的股份数、金额、住所，并签名或者盖章。认股人应当按照所认购股份足额缴纳股款。")
    "公司法第 100 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 100 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art100P1Mapping : LegalModel.EnumerationMapping nvP1Art100P1Scope :=
  nvP1Art100P1Scope.mapSingleExplicit "发起人向社会公开募集股份，应当公告招股说明书，并制作认股书。认股书应当载明本法第一百五十四条第二款、第三款所列事项，由认股人填写认购的股份数、金额、住所，并签名或者盖章。认股人应当按照所认购股份足额缴纳股款。" [.clause]

@[legal_model] def nvP1Art101P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 101) "1" "向社会公开募集股份的股款缴足后，应当经依法设立的验资机构验资并出具证明。")
    "公司法第 101 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 101 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art101P1Mapping : LegalModel.EnumerationMapping nvP1Art101P1Scope :=
  nvP1Art101P1Scope.mapSingleExplicit "向社会公开募集股份的股款缴足后，应当经依法设立的验资机构验资并出具证明。" [.clause]

@[legal_model] def nvP1Art102P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 102) "1" "股份有限公司应当制作股东名册并置备于公司。股东名册应当记载下列事项：\n（一）股东的姓名或者名称及住所；\n（二）各股东所认购的股份种类及股份数；\n（三）发行纸面形式的股票的，股票的编号；\n（四）各股东取得股份的日期。")
    "公司法第 102 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 102 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art102P1Mapping : LegalModel.EnumerationMapping nvP1Art102P1Scope :=
  nvP1Art102P1Scope.mapSingleExplicit "股份有限公司应当制作股东名册并置备于公司。股东名册应当记载下列事项：\n（一）股东的姓名或者名称及住所；\n（二）各股东所认购的股份种类及股份数；\n（三）发行纸面形式的股票的，股票的编号；\n（四）各股东取得股份的日期。" [.clause]

@[legal_model] def nvP1Art103P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 103) "1" "募集设立股份有限公司的发起人应当自公司设立时应发行股份的股款缴足之日起三十日内召开公司成立大会。发起人应当在成立大会召开十五日前将会议日期通知各认股人或者予以公告。成立大会应当有持有表决权过半数的认股人出席，方可举行。")
    "公司法第 103 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 103 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art103P1Mapping : LegalModel.EnumerationMapping nvP1Art103P1Scope :=
  nvP1Art103P1Scope.mapSingleExplicit "募集设立股份有限公司的发起人应当自公司设立时应发行股份的股款缴足之日起三十日内召开公司成立大会。发起人应当在成立大会召开十五日前将会议日期通知各认股人或者予以公告。成立大会应当有持有表决权过半数的认股人出席，方可举行。" [.clause]

@[legal_model] def nvP1Art103P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 103) "2" "以发起设立方式设立股份有限公司成立大会的召开和表决程序由公司章程或者发起人协议规定。")
    "公司法第 103 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 103 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art103P2Mapping : LegalModel.EnumerationMapping nvP1Art103P2Scope :=
  nvP1Art103P2Scope.mapSingleExplicit "以发起设立方式设立股份有限公司成立大会的召开和表决程序由公司章程或者发起人协议规定。" [.clause]

@[legal_model] def nvP1Art104P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 104) "1" "公司成立大会行使下列职权：\n（一）审议发起人关于公司筹办情况的报告；\n（二）通过公司章程；\n（三）选举董事、监事；\n（四）对公司的设立费用进行审核；\n（五）对发起人非货币财产出资的作价进行审核；\n（六）发生不可抗力或者经营条件发生重大变化直接影响公司设立的，可以作出不设立公司的决议。")
    "公司法第 104 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 104 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art104P1Mapping : LegalModel.EnumerationMapping nvP1Art104P1Scope :=
  nvP1Art104P1Scope.mapSingleExplicit "公司成立大会行使下列职权：\n（一）审议发起人关于公司筹办情况的报告；\n（二）通过公司章程；\n（三）选举董事、监事；\n（四）对公司的设立费用进行审核；\n（五）对发起人非货币财产出资的作价进行审核；\n（六）发生不可抗力或者经营条件发生重大变化直接影响公司设立的，可以作出不设立公司的决议。" [.clause]

@[legal_model] def nvP1Art104P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 104) "2" "成立大会对前款所列事项作出决议，应当经出席会议的认股人所持表决权过半数通过。")
    "公司法第 104 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 104 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art104P2Mapping : LegalModel.EnumerationMapping nvP1Art104P2Scope :=
  nvP1Art104P2Scope.mapSingleExplicit "成立大会对前款所列事项作出决议，应当经出席会议的认股人所持表决权过半数通过。" [.clause]

@[legal_model] def nvP1Art105P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 105) "1" "公司设立时应发行的股份未募足，或者发行股份的股款缴足后，发起人在三十日内未召开成立大会的，认股人可以按照所缴股款并加算银行同期存款利息，要求发起人返还。")
    "公司法第 105 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 105 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art105P1Mapping : LegalModel.EnumerationMapping nvP1Art105P1Scope :=
  nvP1Art105P1Scope.mapSingleExplicit "公司设立时应发行的股份未募足，或者发行股份的股款缴足后，发起人在三十日内未召开成立大会的，认股人可以按照所缴股款并加算银行同期存款利息，要求发起人返还。" [.clause]

@[legal_model] def nvP1Art105P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 105) "2" "发起人、认股人缴纳股款或者交付非货币财产出资后，除未按期募足股份、发起人未按期召开成立大会或者成立大会决议不设立公司的情形外，不得抽回其股本。")
    "公司法第 105 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 105 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art105P2Mapping : LegalModel.EnumerationMapping nvP1Art105P2Scope :=
  nvP1Art105P2Scope.mapSingleExplicit "发起人、认股人缴纳股款或者交付非货币财产出资后，除未按期募足股份、发起人未按期召开成立大会或者成立大会决议不设立公司的情形外，不得抽回其股本。" [.clause]

@[legal_model] def nvP1Art106P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 106) "1" "董事会应当授权代表，于公司成立大会结束后三十日内向公司登记机关申请设立登记。")
    "公司法第 106 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 106 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art106P1Mapping : LegalModel.EnumerationMapping nvP1Art106P1Scope :=
  nvP1Art106P1Scope.mapSingleExplicit "董事会应当授权代表，于公司成立大会结束后三十日内向公司登记机关申请设立登记。" [.clause]

@[legal_model] def nvP1Art107P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 107) "1" "本法第四十四条、第四十九条第三款、第五十一条、第五十二条、第五十三条的规定，适用于股份有限公司。")
    "公司法第 107 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 107 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art107P1Mapping : LegalModel.EnumerationMapping nvP1Art107P1Scope :=
  nvP1Art107P1Scope.mapSingleExplicit "本法第四十四条、第四十九条第三款、第五十一条、第五十二条、第五十三条的规定，适用于股份有限公司。" [.clause]

@[legal_model] def nvP1Art108P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 108) "1" "有限责任公司变更为股份有限公司时，折合的实收股本总额不得高于公司净资产额。有限责任公司变更为股份有限公司，为增加注册资本公开发行股份时，应当依法办理。")
    "公司法第 108 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 108 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art108P1Mapping : LegalModel.EnumerationMapping nvP1Art108P1Scope :=
  nvP1Art108P1Scope.mapSingleExplicit "有限责任公司变更为股份有限公司时，折合的实收股本总额不得高于公司净资产额。有限责任公司变更为股份有限公司，为增加注册资本公开发行股份时，应当依法办理。" [.clause]

@[legal_model] def nvP1Art109P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 109) "1" "股份有限公司应当将公司章程、股东名册、股东会会议记录、董事会会议记录、监事会会议记录、财务会计报告、债券持有人名册置备于本公司。")
    "公司法第 109 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 109 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art109P1Mapping : LegalModel.EnumerationMapping nvP1Art109P1Scope :=
  nvP1Art109P1Scope.mapSingleExplicit "股份有限公司应当将公司章程、股东名册、股东会会议记录、董事会会议记录、监事会会议记录、财务会计报告、债券持有人名册置备于本公司。" [.clause]

@[legal_model] def nvP1Art110P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 110) "1" "股东有权查阅、复制公司章程、股东名册、股东会会议记录、董事会会议决议、监事会会议决议、财务会计报告，对公司的经营提出建议或者质询。")
    "公司法第 110 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 110 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art110P1Mapping : LegalModel.EnumerationMapping nvP1Art110P1Scope :=
  nvP1Art110P1Scope.mapSingleExplicit "股东有权查阅、复制公司章程、股东名册、股东会会议记录、董事会会议决议、监事会会议决议、财务会计报告，对公司的经营提出建议或者质询。" [.clause]

@[legal_model] def nvP1Art110P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 110) "2" "连续一百八十日以上单独或者合计持有公司百分之三以上股份的股东要求查阅公司的会计账簿、会计凭证的，适用本法第五十七条第二款、第三款、第四款的规定。公司章程对持股比例有较低规定的，从其规定。")
    "公司法第 110 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 110 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art110P2Mapping : LegalModel.EnumerationMapping nvP1Art110P2Scope :=
  nvP1Art110P2Scope.mapSingleExplicit "连续一百八十日以上单独或者合计持有公司百分之三以上股份的股东要求查阅公司的会计账簿、会计凭证的，适用本法第五十七条第二款、第三款、第四款的规定。公司章程对持股比例有较低规定的，从其规定。" [.clause]

@[legal_model] def nvP1Art110P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 110) "3" "股东要求查阅、复制公司全资子公司相关材料的，适用前两款的规定。")
    "公司法第 110 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 110 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art110P3Mapping : LegalModel.EnumerationMapping nvP1Art110P3Scope :=
  nvP1Art110P3Scope.mapSingleExplicit "股东要求查阅、复制公司全资子公司相关材料的，适用前两款的规定。" [.clause]

@[legal_model] def nvP1Art110P4Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 110) "4" "上市公司股东查阅、复制相关材料的，应当遵守《中华人民共和国证券法》等法律、行政法规的规定。")
    "公司法第 110 条第 4 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 110 条第 4 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art110P4Mapping : LegalModel.EnumerationMapping nvP1Art110P4Scope :=
  nvP1Art110P4Scope.mapSingleExplicit "上市公司股东查阅、复制相关材料的，应当遵守《中华人民共和国证券法》等法律、行政法规的规定。" [.clause]

@[legal_model] def nvP1Art111P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 111) "1" "股份有限公司股东会由全体股东组成。股东会是公司的权力机构，依照本法行使职权。")
    "公司法第 111 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 111 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art111P1Mapping : LegalModel.EnumerationMapping nvP1Art111P1Scope :=
  nvP1Art111P1Scope.mapSingleExplicit "股份有限公司股东会由全体股东组成。股东会是公司的权力机构，依照本法行使职权。" [.clause]

@[legal_model] def nvP1Art112P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 112) "1" "本法第五十九条第一款、第二款关于有限责任公司股东会职权的规定，适用于股份有限公司股东会。")
    "公司法第 112 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 112 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art112P1Mapping : LegalModel.EnumerationMapping nvP1Art112P1Scope :=
  nvP1Art112P1Scope.mapSingleExplicit "本法第五十九条第一款、第二款关于有限责任公司股东会职权的规定，适用于股份有限公司股东会。" [.clause]

@[legal_model] def nvP1Art112P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 112) "2" "本法第六十条关于只有一个股东的有限责任公司不设股东会的规定，适用于只有一个股东的股份有限公司。")
    "公司法第 112 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 112 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art112P2Mapping : LegalModel.EnumerationMapping nvP1Art112P2Scope :=
  nvP1Art112P2Scope.mapSingleExplicit "本法第六十条关于只有一个股东的有限责任公司不设股东会的规定，适用于只有一个股东的股份有限公司。" [.clause]

@[legal_model] def nvP1Art113P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 113) "1" "股东会应当每年召开一次年会。有下列情形之一的，应当在两个月内召开临时股东会会议：\n（一）董事人数不足本法规定人数或者公司章程所定人数的三分之二时；\n（二）公司未弥补的亏损达股本总额三分之一时；\n（三）单独或者合计持有公司百分之十以上股份的股东请求时；\n（四）董事会认为必要时；\n（五）监事会提议召开时；\n（六）公司章程规定的其他情形。")
    "公司法第 113 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 113 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art113P1Mapping : LegalModel.EnumerationMapping nvP1Art113P1Scope :=
  nvP1Art113P1Scope.mapSingleExplicit "股东会应当每年召开一次年会。有下列情形之一的，应当在两个月内召开临时股东会会议：\n（一）董事人数不足本法规定人数或者公司章程所定人数的三分之二时；\n（二）公司未弥补的亏损达股本总额三分之一时；\n（三）单独或者合计持有公司百分之十以上股份的股东请求时；\n（四）董事会认为必要时；\n（五）监事会提议召开时；\n（六）公司章程规定的其他情形。" [.clause]

@[legal_model] def nvP1Art114P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 114) "1" "股东会会议由董事会召集，董事长主持；董事长不能履行职务或者不履行职务的，由副董事长主持；副董事长不能履行职务或者不履行职务的，由过半数的董事共同推举一名董事主持。")
    "公司法第 114 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 114 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art114P1Mapping : LegalModel.EnumerationMapping nvP1Art114P1Scope :=
  nvP1Art114P1Scope.mapSingleExplicit "股东会会议由董事会召集，董事长主持；董事长不能履行职务或者不履行职务的，由副董事长主持；副董事长不能履行职务或者不履行职务的，由过半数的董事共同推举一名董事主持。" [.clause]

@[legal_model] def nvP1Art114P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 114) "2" "董事会不能履行或者不履行召集股东会会议职责的，监事会应当及时召集和主持；监事会不召集和主持的，连续九十日以上单独或者合计持有公司百分之十以上股份的股东可以自行召集和主持。")
    "公司法第 114 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 114 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art114P2Mapping : LegalModel.EnumerationMapping nvP1Art114P2Scope :=
  nvP1Art114P2Scope.mapSingleExplicit "董事会不能履行或者不履行召集股东会会议职责的，监事会应当及时召集和主持；监事会不召集和主持的，连续九十日以上单独或者合计持有公司百分之十以上股份的股东可以自行召集和主持。" [.clause]

@[legal_model] def nvP1Art114P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 114) "3" "单独或者合计持有公司百分之十以上股份的股东请求召开临时股东会会议的，董事会、监事会应当在收到请求之日起十日内作出是否召开临时股东会会议的决定，并书面答复股东。")
    "公司法第 114 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 114 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art114P3Mapping : LegalModel.EnumerationMapping nvP1Art114P3Scope :=
  nvP1Art114P3Scope.mapSingleExplicit "单独或者合计持有公司百分之十以上股份的股东请求召开临时股东会会议的，董事会、监事会应当在收到请求之日起十日内作出是否召开临时股东会会议的决定，并书面答复股东。" [.clause]

@[legal_model] def nvP1Art115P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 115) "1" "召开股东会会议，应当将会议召开的时间、地点和审议的事项于会议召开二十日前通知各股东；临时股东会会议应当于会议召开十五日前通知各股东。")
    "公司法第 115 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 115 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art115P1Mapping : LegalModel.EnumerationMapping nvP1Art115P1Scope :=
  nvP1Art115P1Scope.mapSingleExplicit "召开股东会会议，应当将会议召开的时间、地点和审议的事项于会议召开二十日前通知各股东；临时股东会会议应当于会议召开十五日前通知各股东。" [.clause]

@[legal_model] def nvP1Art115P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 115) "2" "单独或者合计持有公司百分之一以上股份的股东，可以在股东会会议召开十日前提出临时提案并书面提交董事会。临时提案应当有明确议题和具体决议事项。董事会应当在收到提案后二日内通知其他股东，并将该临时提案提交股东会审议；但临时提案违反法律、行政法规或者公司章程的规定，或者不属于股东会职权范围的除外。公司不得提高提出临时提案股东的持股比例。")
    "公司法第 115 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 115 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art115P2Mapping : LegalModel.EnumerationMapping nvP1Art115P2Scope :=
  nvP1Art115P2Scope.mapSingleExplicit "单独或者合计持有公司百分之一以上股份的股东，可以在股东会会议召开十日前提出临时提案并书面提交董事会。临时提案应当有明确议题和具体决议事项。董事会应当在收到提案后二日内通知其他股东，并将该临时提案提交股东会审议；但临时提案违反法律、行政法规或者公司章程的规定，或者不属于股东会职权范围的除外。公司不得提高提出临时提案股东的持股比例。" [.clause]

@[legal_model] def nvP1Art115P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 115) "3" "公开发行股份的公司，应当以公告方式作出前两款规定的通知。")
    "公司法第 115 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 115 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art115P3Mapping : LegalModel.EnumerationMapping nvP1Art115P3Scope :=
  nvP1Art115P3Scope.mapSingleExplicit "公开发行股份的公司，应当以公告方式作出前两款规定的通知。" [.clause]

@[legal_model] def nvP1Art115P4Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 115) "4" "股东会不得对通知中未列明的事项作出决议。")
    "公司法第 115 条第 4 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 115 条第 4 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art115P4Mapping : LegalModel.EnumerationMapping nvP1Art115P4Scope :=
  nvP1Art115P4Scope.mapSingleExplicit "股东会不得对通知中未列明的事项作出决议。" [.clause]

@[legal_model] def nvP1Art117P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 117) "1" "股东会选举董事、监事，可以按照公司章程的规定或者股东会的决议，实行累积投票制。")
    "公司法第 117 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 117 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art117P1Mapping : LegalModel.EnumerationMapping nvP1Art117P1Scope :=
  nvP1Art117P1Scope.mapSingleExplicit "股东会选举董事、监事，可以按照公司章程的规定或者股东会的决议，实行累积投票制。" [.clause]

@[legal_model] def nvP1Art117P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 117) "2" "本法所称累积投票制，是指股东会选举董事或者监事时，每一股份拥有与应选董事或者监事人数相同的表决权，股东拥有的表决权可以集中使用。")
    "公司法第 117 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 117 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art117P2Mapping : LegalModel.EnumerationMapping nvP1Art117P2Scope :=
  nvP1Art117P2Scope.mapSingleExplicit "本法所称累积投票制，是指股东会选举董事或者监事时，每一股份拥有与应选董事或者监事人数相同的表决权，股东拥有的表决权可以集中使用。" [.clause]

@[legal_model] def nvP1Art118P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 118) "1" "股东委托代理人出席股东会会议的，应当明确代理人代理的事项、权限和期限；代理人应当向公司提交股东授权委托书，并在授权范围内行使表决权。")
    "公司法第 118 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 118 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art118P1Mapping : LegalModel.EnumerationMapping nvP1Art118P1Scope :=
  nvP1Art118P1Scope.mapSingleExplicit "股东委托代理人出席股东会会议的，应当明确代理人代理的事项、权限和期限；代理人应当向公司提交股东授权委托书，并在授权范围内行使表决权。" [.clause]

@[legal_model] def nvP1Art119P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 119) "1" "股东会应当对所议事项的决定作成会议记录，主持人、出席会议的董事应当在会议记录上签名。会议记录应当与出席股东的签名册及代理出席的委托书一并保存。")
    "公司法第 119 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 119 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art119P1Mapping : LegalModel.EnumerationMapping nvP1Art119P1Scope :=
  nvP1Art119P1Scope.mapSingleExplicit "股东会应当对所议事项的决定作成会议记录，主持人、出席会议的董事应当在会议记录上签名。会议记录应当与出席股东的签名册及代理出席的委托书一并保存。" [.clause]

@[legal_model] def nvP1Art120P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 120) "1" "股份有限公司设董事会，本法第一百二十八条另有规定的除外。")
    "公司法第 120 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 120 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art120P1Mapping : LegalModel.EnumerationMapping nvP1Art120P1Scope :=
  nvP1Art120P1Scope.mapSingleExplicit "股份有限公司设董事会，本法第一百二十八条另有规定的除外。" [.clause]

@[legal_model] def nvP1Art120P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 120) "2" "本法第六十七条、第六十八条第一款、第七十条、第七十一条的规定，适用于股份有限公司。")
    "公司法第 120 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 120 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art120P2Mapping : LegalModel.EnumerationMapping nvP1Art120P2Scope :=
  nvP1Art120P2Scope.mapSingleExplicit "本法第六十七条、第六十八条第一款、第七十条、第七十一条的规定，适用于股份有限公司。" [.clause]

@[legal_model] def nvP1Art121P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 121) "1" "股份有限公司可以按照公司章程的规定在董事会中设置由董事组成的审计委员会，行使本法规定的监事会的职权，不设监事会或者监事。")
    "公司法第 121 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 121 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art121P1Mapping : LegalModel.EnumerationMapping nvP1Art121P1Scope :=
  nvP1Art121P1Scope.mapSingleExplicit "股份有限公司可以按照公司章程的规定在董事会中设置由董事组成的审计委员会，行使本法规定的监事会的职权，不设监事会或者监事。" [.clause]

@[legal_model] def nvP1Art121P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 121) "2" "审计委员会成员为三名以上，过半数成员不得在公司担任除董事以外的其他职务，且不得与公司存在任何可能影响其独立客观判断的关系。公司董事会成员中的职工代表可以成为审计委员会成员。")
    "公司法第 121 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 121 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art121P2Mapping : LegalModel.EnumerationMapping nvP1Art121P2Scope :=
  nvP1Art121P2Scope.mapSingleExplicit "审计委员会成员为三名以上，过半数成员不得在公司担任除董事以外的其他职务，且不得与公司存在任何可能影响其独立客观判断的关系。公司董事会成员中的职工代表可以成为审计委员会成员。" [.clause]

@[legal_model] def nvP1Art121P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 121) "3" "审计委员会作出决议，应当经审计委员会成员的过半数通过。")
    "公司法第 121 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 121 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art121P3Mapping : LegalModel.EnumerationMapping nvP1Art121P3Scope :=
  nvP1Art121P3Scope.mapSingleExplicit "审计委员会作出决议，应当经审计委员会成员的过半数通过。" [.clause]

@[legal_model] def nvP1Art121P4Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 121) "4" "审计委员会决议的表决，应当一人一票。")
    "公司法第 121 条第 4 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 121 条第 4 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art121P4Mapping : LegalModel.EnumerationMapping nvP1Art121P4Scope :=
  nvP1Art121P4Scope.mapSingleExplicit "审计委员会决议的表决，应当一人一票。" [.clause]

@[legal_model] def nvP1Art121P5Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 121) "5" "审计委员会的议事方式和表决程序，除本法有规定的外，由公司章程规定。")
    "公司法第 121 条第 5 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 121 条第 5 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art121P5Mapping : LegalModel.EnumerationMapping nvP1Art121P5Scope :=
  nvP1Art121P5Scope.mapSingleExplicit "审计委员会的议事方式和表决程序，除本法有规定的外，由公司章程规定。" [.clause]

@[legal_model] def nvP1Art121P6Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 121) "6" "公司可以按照公司章程的规定在董事会中设置其他委员会。")
    "公司法第 121 条第 6 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 121 条第 6 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art121P6Mapping : LegalModel.EnumerationMapping nvP1Art121P6Scope :=
  nvP1Art121P6Scope.mapSingleExplicit "公司可以按照公司章程的规定在董事会中设置其他委员会。" [.clause]

@[legal_model] def nvP1Art122P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 122) "1" "董事会设董事长一人，可以设副董事长。董事长和副董事长由董事会以全体董事的过半数选举产生。")
    "公司法第 122 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 122 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art122P1Mapping : LegalModel.EnumerationMapping nvP1Art122P1Scope :=
  nvP1Art122P1Scope.mapSingleExplicit "董事会设董事长一人，可以设副董事长。董事长和副董事长由董事会以全体董事的过半数选举产生。" [.clause]

@[legal_model] def nvP1Art122P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 122) "2" "董事长召集和主持董事会会议，检查董事会决议的实施情况。副董事长协助董事长工作，董事长不能履行职务或者不履行职务的，由副董事长履行职务；副董事长不能履行职务或者不履行职务的，由过半数的董事共同推举一名董事履行职务。")
    "公司法第 122 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 122 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art122P2Mapping : LegalModel.EnumerationMapping nvP1Art122P2Scope :=
  nvP1Art122P2Scope.mapSingleExplicit "董事长召集和主持董事会会议，检查董事会决议的实施情况。副董事长协助董事长工作，董事长不能履行职务或者不履行职务的，由副董事长履行职务；副董事长不能履行职务或者不履行职务的，由过半数的董事共同推举一名董事履行职务。" [.clause]

@[legal_model] def nvP1Art123P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 123) "1" "董事会每年度至少召开两次会议，每次会议应当于会议召开十日前通知全体董事和监事。")
    "公司法第 123 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 123 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art123P1Mapping : LegalModel.EnumerationMapping nvP1Art123P1Scope :=
  nvP1Art123P1Scope.mapSingleExplicit "董事会每年度至少召开两次会议，每次会议应当于会议召开十日前通知全体董事和监事。" [.clause]

@[legal_model] def nvP1Art123P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 123) "2" "代表十分之一以上表决权的股东、三分之一以上董事或者监事会，可以提议召开临时董事会会议。董事长应当自接到提议后十日内，召集和主持董事会会议。")
    "公司法第 123 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 123 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art123P2Mapping : LegalModel.EnumerationMapping nvP1Art123P2Scope :=
  nvP1Art123P2Scope.mapSingleExplicit "代表十分之一以上表决权的股东、三分之一以上董事或者监事会，可以提议召开临时董事会会议。董事长应当自接到提议后十日内，召集和主持董事会会议。" [.clause]

@[legal_model] def nvP1Art123P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 123) "3" "董事会召开临时会议，可以另定召集董事会的通知方式和通知时限。")
    "公司法第 123 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 123 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art123P3Mapping : LegalModel.EnumerationMapping nvP1Art123P3Scope :=
  nvP1Art123P3Scope.mapSingleExplicit "董事会召开临时会议，可以另定召集董事会的通知方式和通知时限。" [.clause]

@[legal_model] def nvP1Art124P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 124) "1" "董事会会议应当有过半数的董事出席方可举行。董事会作出决议，应当经全体董事的过半数通过。")
    "公司法第 124 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 124 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art124P1Mapping : LegalModel.EnumerationMapping nvP1Art124P1Scope :=
  nvP1Art124P1Scope.mapSingleExplicit "董事会会议应当有过半数的董事出席方可举行。董事会作出决议，应当经全体董事的过半数通过。" [.clause]

@[legal_model] def nvP1Art124P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 124) "2" "董事会决议的表决，应当一人一票。")
    "公司法第 124 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 124 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art124P2Mapping : LegalModel.EnumerationMapping nvP1Art124P2Scope :=
  nvP1Art124P2Scope.mapSingleExplicit "董事会决议的表决，应当一人一票。" [.clause]

@[legal_model] def nvP1Art124P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 124) "3" "董事会应当对所议事项的决定作成会议记录，出席会议的董事应当在会议记录上签名。")
    "公司法第 124 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 124 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art124P3Mapping : LegalModel.EnumerationMapping nvP1Art124P3Scope :=
  nvP1Art124P3Scope.mapSingleExplicit "董事会应当对所议事项的决定作成会议记录，出席会议的董事应当在会议记录上签名。" [.clause]

@[legal_model] def nvP1Art125P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 125) "1" "董事会会议，应当由董事本人出席；董事因故不能出席，可以书面委托其他董事代为出席，委托书应当载明授权范围。")
    "公司法第 125 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 125 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art125P1Mapping : LegalModel.EnumerationMapping nvP1Art125P1Scope :=
  nvP1Art125P1Scope.mapSingleExplicit "董事会会议，应当由董事本人出席；董事因故不能出席，可以书面委托其他董事代为出席，委托书应当载明授权范围。" [.clause]

@[legal_model] def nvP1Art125P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 125) "2" "董事应当对董事会的决议承担责任。董事会的决议违反法律、行政法规或者公司章程、股东会决议，给公司造成严重损失的，参与决议的董事对公司负赔偿责任；经证明在表决时曾表明异议并记载于会议记录的，该董事可以免除责任。")
    "公司法第 125 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 125 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art125P2Mapping : LegalModel.EnumerationMapping nvP1Art125P2Scope :=
  nvP1Art125P2Scope.mapSingleExplicit "董事应当对董事会的决议承担责任。董事会的决议违反法律、行政法规或者公司章程、股东会决议，给公司造成严重损失的，参与决议的董事对公司负赔偿责任；经证明在表决时曾表明异议并记载于会议记录的，该董事可以免除责任。" [.clause]

@[legal_model] def nvP1Art126P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 126) "1" "股份有限公司设经理，由董事会决定聘任或者解聘。")
    "公司法第 126 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 126 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art126P1Mapping : LegalModel.EnumerationMapping nvP1Art126P1Scope :=
  nvP1Art126P1Scope.mapSingleExplicit "股份有限公司设经理，由董事会决定聘任或者解聘。" [.clause]

@[legal_model] def nvP1Art126P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 126) "2" "经理对董事会负责，根据公司章程的规定或者董事会的授权行使职权。经理列席董事会会议。")
    "公司法第 126 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 126 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art126P2Mapping : LegalModel.EnumerationMapping nvP1Art126P2Scope :=
  nvP1Art126P2Scope.mapSingleExplicit "经理对董事会负责，根据公司章程的规定或者董事会的授权行使职权。经理列席董事会会议。" [.clause]

@[legal_model] def nvP1Art127P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 127) "1" "公司董事会可以决定由董事会成员兼任经理。")
    "公司法第 127 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 127 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art127P1Mapping : LegalModel.EnumerationMapping nvP1Art127P1Scope :=
  nvP1Art127P1Scope.mapSingleExplicit "公司董事会可以决定由董事会成员兼任经理。" [.clause]

@[legal_model] def nvP1Art128P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 128) "1" "规模较小或者股东人数较少的股份有限公司，可以不设董事会，设一名董事，行使本法规定的董事会的职权。该董事可以兼任公司经理。")
    "公司法第 128 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 128 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art128P1Mapping : LegalModel.EnumerationMapping nvP1Art128P1Scope :=
  nvP1Art128P1Scope.mapSingleExplicit "规模较小或者股东人数较少的股份有限公司，可以不设董事会，设一名董事，行使本法规定的董事会的职权。该董事可以兼任公司经理。" [.clause]

@[legal_model] def nvP1Art129P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 129) "1" "公司应当定期向股东披露董事、监事、高级管理人员从公司获得报酬的情况。")
    "公司法第 129 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 129 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art129P1Mapping : LegalModel.EnumerationMapping nvP1Art129P1Scope :=
  nvP1Art129P1Scope.mapSingleExplicit "公司应当定期向股东披露董事、监事、高级管理人员从公司获得报酬的情况。" [.clause]

@[legal_model] def nvP1Art130P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 130) "1" "股份有限公司设监事会，本法第一百二十一条第一款、第一百三十三条另有规定的除外。")
    "公司法第 130 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 130 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art130P1Mapping : LegalModel.EnumerationMapping nvP1Art130P1Scope :=
  nvP1Art130P1Scope.mapSingleExplicit "股份有限公司设监事会，本法第一百二十一条第一款、第一百三十三条另有规定的除外。" [.clause]

@[legal_model] def nvP1Art130P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 130) "2" "监事会成员为三人以上。监事会成员应当包括股东代表和适当比例的公司职工代表，其中职工代表的比例不得低于三分之一，具体比例由公司章程规定。监事会中的职工代表由公司职工通过职工代表大会、职工大会或者其他形式民主选举产生。")
    "公司法第 130 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 130 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art130P2Mapping : LegalModel.EnumerationMapping nvP1Art130P2Scope :=
  nvP1Art130P2Scope.mapSingleExplicit "监事会成员为三人以上。监事会成员应当包括股东代表和适当比例的公司职工代表，其中职工代表的比例不得低于三分之一，具体比例由公司章程规定。监事会中的职工代表由公司职工通过职工代表大会、职工大会或者其他形式民主选举产生。" [.clause]

@[legal_model] def nvP1Art130P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 130) "3" "监事会设主席一人，可以设副主席。监事会主席和副主席由全体监事过半数选举产生。监事会主席召集和主持监事会会议；监事会主席不能履行职务或者不履行职务的，由监事会副主席召集和主持监事会会议；监事会副主席不能履行职务或者不履行职务的，由过半数的监事共同推举一名监事召集和主持监事会会议。")
    "公司法第 130 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 130 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art130P3Mapping : LegalModel.EnumerationMapping nvP1Art130P3Scope :=
  nvP1Art130P3Scope.mapSingleExplicit "监事会设主席一人，可以设副主席。监事会主席和副主席由全体监事过半数选举产生。监事会主席召集和主持监事会会议；监事会主席不能履行职务或者不履行职务的，由监事会副主席召集和主持监事会会议；监事会副主席不能履行职务或者不履行职务的，由过半数的监事共同推举一名监事召集和主持监事会会议。" [.clause]

@[legal_model] def nvP1Art130P4Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 130) "4" "董事、高级管理人员不得兼任监事。")
    "公司法第 130 条第 4 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 130 条第 4 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art130P4Mapping : LegalModel.EnumerationMapping nvP1Art130P4Scope :=
  nvP1Art130P4Scope.mapSingleExplicit "董事、高级管理人员不得兼任监事。" [.clause]

@[legal_model] def nvP1Art130P5Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 130) "5" "本法第七十七条关于有限责任公司监事任期的规定，适用于股份有限公司监事。")
    "公司法第 130 条第 5 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 130 条第 5 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art130P5Mapping : LegalModel.EnumerationMapping nvP1Art130P5Scope :=
  nvP1Art130P5Scope.mapSingleExplicit "本法第七十七条关于有限责任公司监事任期的规定，适用于股份有限公司监事。" [.clause]

@[legal_model] def nvP1Art131P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 131) "1" "本法第七十八条至第八十条的规定，适用于股份有限公司监事会。")
    "公司法第 131 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 131 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art131P1Mapping : LegalModel.EnumerationMapping nvP1Art131P1Scope :=
  nvP1Art131P1Scope.mapSingleExplicit "本法第七十八条至第八十条的规定，适用于股份有限公司监事会。" [.clause]

@[legal_model] def nvP1Art131P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 131) "2" "监事会行使职权所必需的费用，由公司承担。")
    "公司法第 131 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 131 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art131P2Mapping : LegalModel.EnumerationMapping nvP1Art131P2Scope :=
  nvP1Art131P2Scope.mapSingleExplicit "监事会行使职权所必需的费用，由公司承担。" [.clause]

@[legal_model] def nvP1Art132P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 132) "1" "监事会每六个月至少召开一次会议。监事可以提议召开临时监事会会议。")
    "公司法第 132 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 132 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art132P1Mapping : LegalModel.EnumerationMapping nvP1Art132P1Scope :=
  nvP1Art132P1Scope.mapSingleExplicit "监事会每六个月至少召开一次会议。监事可以提议召开临时监事会会议。" [.clause]

@[legal_model] def nvP1Art132P2Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 132) "2" "监事会的议事方式和表决程序，除本法有规定的外，由公司章程规定。")
    "公司法第 132 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 132 条第 2 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art132P2Mapping : LegalModel.EnumerationMapping nvP1Art132P2Scope :=
  nvP1Art132P2Scope.mapSingleExplicit "监事会的议事方式和表决程序，除本法有规定的外，由公司章程规定。" [.clause]

@[legal_model] def nvP1Art132P3Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 132) "3" "监事会决议应当经全体监事的过半数通过。")
    "公司法第 132 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 132 条第 3 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art132P3Mapping : LegalModel.EnumerationMapping nvP1Art132P3Scope :=
  nvP1Art132P3Scope.mapSingleExplicit "监事会决议应当经全体监事的过半数通过。" [.clause]

@[legal_model] def nvP1Art132P4Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 132) "4" "监事会决议的表决，应当一人一票。")
    "公司法第 132 条第 4 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 132 条第 4 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art132P4Mapping : LegalModel.EnumerationMapping nvP1Art132P4Scope :=
  nvP1Art132P4Scope.mapSingleExplicit "监事会决议的表决，应当一人一票。" [.clause]

@[legal_model] def nvP1Art132P5Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 132) "5" "监事会应当对所议事项的决定作成会议记录，出席会议的监事应当在会议记录上签名。")
    "公司法第 132 条第 5 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 132 条第 5 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art132P5Mapping : LegalModel.EnumerationMapping nvP1Art132P5Scope :=
  nvP1Art132P5Scope.mapSingleExplicit "监事会应当对所议事项的决定作成会议记录，出席会议的监事应当在会议记录上签名。" [.clause]

@[legal_model] def nvP1Art133P1Scope : LegalModel (List NormVerifyPart1Clause) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 133) "1" "规模较小或者股东人数较少的股份有限公司，可以不设监事会，设一名监事，行使本法规定的监事会的职权。")
    "公司法第 133 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对公司法第 133 条第 1 款法定原文与模型法源的逐字字符覆盖，业务规则由对应章节模型刻画。"
    [.clause]

@[legal_model] def nvP1Art133P1Mapping : LegalModel.EnumerationMapping nvP1Art133P1Scope :=
  nvP1Art133P1Scope.mapSingleExplicit "规模较小或者股东人数较少的股份有限公司，可以不设监事会，设一名监事，行使本法规定的监事会的职权。" [.clause]

/-- 抽样验证首款逐字映射解码在 O(1) 内归约为 `some [.clause]` 且空串失败关闭为 `none`。 -/
theorem nvP1_first_clause_decode_sound :
    nvP1Art1P1Mapping.decode "为了规范公司的组织和行为，保护公司、股东、职工和债权人的合法权益，完善中国特色现代企业制度，弘扬企业家精神，维护社会经济秩序，促进社会主义市场经济的发展，根据宪法，制定本法。" = some [.clause] ∧
    nvP1Art1P1Mapping.decode "" = none := by
  simp [nvP1Art1P1Mapping, LegalModel.mapSingleExplicit, LegalModel.EnumerationMapping.singleExplicit,
    LegalModel.EnumerationMapping.decode]

end CnLaw.Semantics.CivilCommercial.Company.NormVerifySupplementPart1
