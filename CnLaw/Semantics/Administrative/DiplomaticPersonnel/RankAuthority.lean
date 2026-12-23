import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
# 中华人民共和国驻外外交人员法（2009-10-31 通过并公布，2010-01-01 施行）
第三章第13、14条按职务查基本对应衔级，第17条按已核定的衔级和阶段查批准、授予程序。
第11、12条用于界定输入。基本对应不决定实际授衔，也不判断第16条的职务决定权。
法源 https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/201802/t20180214_9276668.shtml
-/

namespace CnLaw.Semantics.DiplomaticPersonnel
open CnLaw

/-- 第12条第2款列举的外交衔级，依原文顺序。 -/
@[legal_model, legal_non_action] inductive Rank where
  | ambassador | minister | counsellor | first | second | third | attache
  deriving DecidableEq, Repr

@[legal_source] def ranks : LawSource.SourceText where
  provision := ⟨.registered "cn_04_054", "2009-10-31", .ordinary 12, "2"⟩
  quotation := "外交衔级设七级：大使衔、公使衔、参赞衔、一等秘书衔、二等秘书衔、三等秘书衔、随员衔。"

@[legal_source] def selection : LawSource.SourceText where
  provision := ⟨.registered "cn_04_054", "2009-10-31", .ordinary 12, "3"⟩
  quotation := "驻外外交人员的外交衔级，根据其在驻外外交机构中担任的职务、公务员职务级别和外交工作需要确定。"

/-- 第11条第2款的十种外交职务。特命全权大使职务与大使衔分属不同类型。 -/
@[legal_model, legal_non_action] inductive DiplomaticPost where
  | plenipotentiary | representative | deputyRepresentative | minister | ministerCounsellor
  | counsellor | first | second | third | attache
  deriving DecidableEq, Repr

/-- 第13条逐项列出基本对应范围。顺序不表示优先。 -/
@[legal_model] def diplomaticRanks : DiplomaticPost → List Rank
  | .plenipotentiary => [.ambassador]
  | .representative | .deputyRepresentative => [.ambassador, .minister, .counsellor]
  | .minister | .ministerCounsellor => [.minister]
  | .counsellor => [.counsellor]
  | .first => [.first]
  | .second => [.second]
  | .third => [.third]
  | .attache => [.attache]

@[legal_source] def diplomaticPosts : LawSource.SourceText where
  provision := ⟨.registered "cn_04_054", "2009-10-31", .ordinary 11, "2"⟩
  quotation := "外交职务分为：特命全权大使、代表、副代表、公使、公使衔参赞、参赞、一等秘书、二等秘书、三等秘书、随员。"

@[legal_source] def art13 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_054", "2009-10-31", .ordinary 13, "1"⟩
  quotation := "外交职务与外交衔级的基本对应关系为：\n（一）特命全权大使：大使衔；\n（二）代表、副代表：大使衔、公使衔、参赞衔；\n（三）公使、公使衔参赞：公使衔；\n（四）参赞：参赞衔；\n（五）一等秘书：一等秘书衔；\n（六）二等秘书：二等秘书衔；\n（七）三等秘书：三等秘书衔；\n（八）随员：随员衔。"

@[legal_model] def diplomaticBinding : LegalModel (DiplomaticPost → List Rank) :=
  ⟨{ source := art13, methods := [.literal]
     supporting := [⟨diplomaticPosts, .relatedProvision, "外交职务全集"⟩,
       ⟨ranks, .relatedProvision, "衔级全集"⟩, ⟨selection, .relatedProvision, "个案另需考虑级别和工作需要"⟩]
     conclusion := "同项并列职务共用该项全部衔级，代表和副代表各对应三衔。"
     scopeNote := "限基本对应，不推定任一衔级已经授予。"
     assumptions := ["列表按条文顺序表示集合。"]
     externalFacts := ["已核定的驻外外交人员外交职务。"] }, diplomaticRanks⟩

/-- 反查大使衔恰有三种外交职务；其中仅特命全权大使只对应此衔。 -/
theorem diplomaticAmbassador_iff (p : DiplomaticPost) :
    (.ambassador ∈ diplomaticRanks p ↔
      p = .plenipotentiary ∨ p = .representative ∨ p = .deputyRepresentative) ∧
    (diplomaticRanks p = [.ambassador] ↔ p = .plenipotentiary) := by
  cases p <;> decide

/-- 第11条第3款的五种领事职务。 -/
@[legal_model, legal_non_action] inductive ConsularPost where
  | consulGeneral | deputyConsulGeneral | consul | viceConsul | consularAttache
  deriving DecidableEq, Repr

@[legal_model] def consularRanks : ConsularPost → List Rank
  | .consulGeneral => [.ambassador, .minister, .counsellor]
  | .deputyConsulGeneral => [.counsellor]
  | .consul => [.counsellor, .first, .second]
  | .viceConsul => [.third, .attache]
  | .consularAttache => [.attache]

@[legal_source] def consularPosts : LawSource.SourceText where
  provision := ⟨.registered "cn_04_054", "2009-10-31", .ordinary 11, "3"⟩
  quotation := "领事职务分为：总领事、副总领事、领事、副领事、领事随员。"

@[legal_source] def art14 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_054", "2009-10-31", .ordinary 14, "1"⟩
  quotation := "领事职务与外交衔级的基本对应关系为：\n（一）总领事：大使衔、公使衔、参赞衔；\n（二）副总领事：参赞衔；\n（三）领事：参赞衔、一等秘书衔、二等秘书衔；\n（四）副领事：三等秘书衔、随员衔；\n（五）领事随员：随员衔。"

@[legal_model] def consularBinding : LegalModel (ConsularPost → List Rank) :=
  ⟨{ source := art14, methods := [.literal]
     supporting := [⟨consularPosts, .relatedProvision, "领事职务全集"⟩,
       ⟨ranks, .relatedProvision, "同一外交衔级制度"⟩, ⟨selection, .relatedProvision, "基本对应的适用边界"⟩]
     conclusion := "逐项保留全部并列衔级，副领事可对应两衔，领事随员仅对应随员衔。"
     scopeNote := "不据对应表直接选定个人衔级。"
     assumptions := ["列表次序不代表选择顺位。"]
     externalFacts := ["已核定的驻外外交人员领事职务。"] }, consularRanks⟩

/-- 副领事与领事随员共享随员衔，只有副领事还对应三等秘书衔。 -/
theorem consularJunior_iff (p : ConsularPost) :
    (.attache ∈ consularRanks p ↔ p = .viceConsul ∨ p = .consularAttache) ∧
    (.third ∈ consularRanks p ↔ p = .viceConsul) := by
  cases p <;> decide

/-- 第17条明列的两个办理阶段。 -/
@[legal_model, legal_non_action] inductive Stage where
  | dispatch | abroad
  deriving DecidableEq, Repr

/-- 每一分支表示完整程序。第二项保留两个备选批准主体与独立的授予主体。 -/
@[legal_model, legal_non_action] inductive Procedure where
  /-- 国务院总理批准授予。 -/
  | premier
  /-- 外交部或其他派出部门批准，外交部部长授予。 -/
  | ministryOrOtherSenderThenMinister
  /-- 派出部门批准和授予，本项未要求驻外外交机构意见。 -/
  | sender
  /-- 派出部门根据驻外外交机构意见批准和授予。 -/
  | senderOnMissionOpinion
  /-- 驻外外交机构批准和授予。 -/
  | mission
  deriving DecidableEq, Repr

@[legal_model] def procedure : Rank → Stage → Procedure
  | .ambassador, _ => .premier
  | .minister, _ | .counsellor, _ => .ministryOrOtherSenderThenMinister
  | .first, .dispatch | .second, .dispatch => .sender
  | .first, .abroad | .second, .abroad => .senderOnMissionOpinion
  | .third, .dispatch | .attache, .dispatch => .sender
  | .third, .abroad | .attache, .abroad => .mission

@[legal_source] def art17 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_054", "2009-10-31", .ordinary 17, "1"⟩
  quotation := "外交衔级按照下列权限批准和授予：\n（一）大使衔，由国务院总理批准授予；\n（二）公使衔、参赞衔，由外交部或者其他派出部门批准，外交部部长授予；\n（三）一等秘书衔、二等秘书衔，派遣时由派出部门批准和授予，驻外工作期间由派出部门根据驻外外交机构的意见批准和授予；\n（四）三等秘书衔、随员衔，派遣时由派出部门批准和授予，驻外工作期间由驻外外交机构批准和授予。"

@[legal_model] def procedureBinding : LegalModel (Rank → Stage → Procedure) :=
  ⟨{ source := art17, methods := [.literal]
     supporting := [⟨ranks, .relatedProvision, "按衔级而非职务分配权限"⟩]
     conclusion := "前两项不分阶段。驻外期间第三项增加意见依据，第四项同时变更批准和授予主体。"
     scopeNote := "仅判断条内程序，不推定意见内容、手续完成或晋升资格。"
     assumptions := ["每种程序保留完整法定主体组合，不代选具体派出部门。"]
     externalFacts := ["已核定的拟授衔级和办理阶段。"] }, procedure⟩

/-- 反向刻画驻外机构直接办理与提供意见的不同范围。 -/
theorem missionRoles_iff (r : Rank) (s : Stage) :
    (procedure r s = .mission ↔ s = .abroad ∧ (r = .third ∨ r = .attache)) ∧
    (procedure r s = .senderOnMissionOpinion ↔ s = .abroad ∧ (r = .first ∨ r = .second)) := by
  cases r <;> cases s <;> decide

/-- 派遣时由派出部门径行批准和授予的四衔，恰为驻外期间程序发生变化的四衔。 -/
theorem stageChange_iff (r : Rank) :
    (procedure r .dispatch ≠ procedure r .abroad ↔
      r = .first ∨ r = .second ∨ r = .third ∨ r = .attache) ∧
    (procedure r .dispatch = .sender ↔ procedure r .dispatch ≠ procedure r .abroad) := by
  cases r <;> decide

/-- 前两项的权限不随派遣与驻外阶段变化。 -/
theorem seniorAuthority_iff (r : Rank) (s : Stage) :
    (procedure r s = .premier ↔ r = .ambassador) ∧
    (procedure r s = .ministryOrOtherSenderThenMinister ↔ r = .minister ∨ r = .counsellor) := by
  cases r <;> cases s <;> decide

/-- 在基本对应范围内，驻外机构直接批准授予恰好覆盖副领事和领事随员。 -/
theorem consularMission_iff (p : ConsularPost) (r : Rank) (h : r ∈ consularRanks p) :
    procedure r .abroad = .mission ↔ p = .viceConsul ∨ p = .consularAttache := by
  cases p <;> cases r <;> simp_all [consularRanks, procedure]

/-- 驻外期间，外交职务基本对应的衔级中，只有一、二等秘书须按第三项取得意见依据。 -/
theorem diplomaticOpinion_iff (p : DiplomaticPost) (r : Rank) (h : r ∈ diplomaticRanks p) :
    procedure r .abroad = .senderOnMissionOpinion ↔ p = .first ∨ p = .second := by
  cases p <;> cases r <;> simp_all [diplomaticRanks, procedure]

-- 合成回归：相邻两衔在派遣时相同，驻外后分流。
example : procedure .second .dispatch = .sender ∧ procedure .third .dispatch = .sender ∧
    procedure .second .abroad ≠ .mission ∧ procedure .third .abroad = .mission := by decide

example : .counsellor ∈ consularRanks .consul ∧ .second ∈ consularRanks .consul ∧
    procedure .counsellor .abroad ≠ procedure .second .abroad := by decide

example : .minister ∈ diplomaticRanks .ministerCounsellor ∧
    .counsellor ∉ diplomaticRanks .ministerCounsellor := by decide

section NormVerifyProjections

@[legal_model] def rankScopeModel : LegalModel (List Rank) :=
  art13.literalModel "第13条所列七级外交衔级。" "仅映射七级外交衔级构造子。"
    [.ambassador, .minister, .counsellor, .first, .second, .third, .attache]
@[legal_model] def rankScopeMap : LegalModel.EnumerationMapping rankScopeModel :=
  rankScopeModel.mapAtoms [
    ("大使衔", .ambassador), ("公使衔", .minister), ("参赞衔", .counsellor),
    ("一等秘书衔", .first), ("二等秘书衔", .second), ("三等秘书衔", .third), ("随员衔", .attache)
  ]

@[legal_model] def diplomaticPostScopeModel : LegalModel (List DiplomaticPost) :=
  art13.literalModel "第13条明列十种外交职务。" "仅映射十种外交职务构造子。"
    [.plenipotentiary, .representative, .deputyRepresentative, .minister, .ministerCounsellor,
     .counsellor, .first, .second, .third, .attache]
@[legal_model] def diplomaticPostScopeMap : LegalModel.EnumerationMapping diplomaticPostScopeModel :=
  diplomaticPostScopeModel.mapAtoms [
    ("特命全权大使", .plenipotentiary), ("代表", .representative), ("副代表", .deputyRepresentative),
    ("公使", .minister), ("公使衔参赞", .ministerCounsellor), ("参赞", .counsellor),
    ("一等秘书", .first), ("二等秘书", .second), ("三等秘书", .third), ("随员", .attache)
  ]

@[legal_model] def consularPostScopeModel : LegalModel (List ConsularPost) :=
  art14.literalModel "第14条明列五种领事职务。" "仅映射五种领事职务构造子。"
    [.consulGeneral, .deputyConsulGeneral, .consul, .viceConsul, .consularAttache]
@[legal_model] def consularPostScopeMap : LegalModel.EnumerationMapping consularPostScopeModel :=
  consularPostScopeModel.mapAtoms [
    ("总领事", .consulGeneral), ("副总领事", .deputyConsulGeneral), ("领事", .consul),
    ("副领事", .viceConsul), ("领事随员", .consularAttache)
  ]

@[legal_model] def stageScopeModel : LegalModel (List Stage) :=
  art17.literalModel "第17条明列派遣时与驻外工作期间两个办理阶段。" "仅映射两个办理阶段构造子。"
    [.dispatch, .abroad]
@[legal_model] def stageScopeMap : LegalModel.EnumerationMapping stageScopeModel :=
  stageScopeModel.mapAtoms [("派遣时", .dispatch), ("驻外工作期间", .abroad)]

@[legal_model] def procedureScopeModel : LegalModel (List Procedure) :=
  art17.literalModel "第17条明列五种外交衔级批准与授予权限程序。" "仅映射五种批准授予程序构造子。"
    [.premier, .ministryOrOtherSenderThenMinister, .sender, .senderOnMissionOpinion, .mission]
@[legal_model] def procedureScopeMap : LegalModel.EnumerationMapping procedureScopeModel :=
  procedureScopeModel.mapAtoms [
    ("由国务院总理批准授予", .premier),
    ("由外交部或者其他派出部门批准，外交部部长授予", .ministryOrOtherSenderThenMinister),
    ("由派出部门批准和授予", .sender),
    ("由派出部门根据驻外外交机构的意见批准和授予", .senderOnMissionOpinion),
    ("由驻外外交机构批准和授予", .mission)
  ]

@[legal_model, legal_non_action] inductive RankAuthorityNormClause where
  | nvArt13P1R1
  | nvArt14P1R1
  | nvArt17P1R1
  | nvArt17P1R2
  | nvArt17P1R3
  | nvArt17P1R4
  | nvArt17P1R5
  | nvArt17P1R6
  | nvArt13Map13i1
  | nvArt13Map13i2
  | nvArt13Map13i3
  | nvArt13Map13i4
  | nvArt13Map13i5
  | nvArt13Map13i6
  | nvArt13Map13i7
  | nvArt13Map13i8
  | nvArt14Map14i1
  | nvArt14Map14i2
  | nvArt14Map14i3
  | nvArt14Map14i4
  | nvArt14Map14i5
  | nvArt17Map17stem
  deriving DecidableEq

@[legal_model] def nvArt13P1R1Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 13 "1"
    "外交职务与外交衔级的基本对应关系为：").literalModel
    "第13条（1）条文规范语义映射。"
    "仅承接第13条（1）对应条文原文。"
    [.nvArt13P1R1]
@[legal_model] def nvArt13P1R1Map : LegalModel.EnumerationMapping nvArt13P1R1Model :=
  nvArt13P1R1Model.mapSingleExplicit "外交职务与外交衔级的基本对应关系为" [.nvArt13P1R1]
@[norm_projection] def nvArt13P1R1Projection : LegalModel.EnumerationProjection nvArt13P1R1Model :=
  nvArt13P1R1Map.statement .composition "外交职务与外交衔级"
    (decode := nvArt13P1R1Map.decodeExact "基本对应关系为：特命全权大使：大使衔；代表、副代表：大使衔、公使衔、参赞衔；公使、公使衔参赞：公使衔；参赞：参赞衔；一等秘书：一等秘书衔；二等秘书：二等秘书衔；三等秘书：三等秘书衔；随员：随员衔" "外交职务与外交衔级的基本对应关系为")

@[legal_model] def nvArt14P1R1Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 14 "1"
    "领事职务与外交衔级的基本对应关系为：").literalModel
    "第14条（1）条文规范语义映射。"
    "仅承接第14条（1）对应条文原文。"
    [.nvArt14P1R1]
@[legal_model] def nvArt14P1R1Map : LegalModel.EnumerationMapping nvArt14P1R1Model :=
  nvArt14P1R1Model.mapSingleExplicit "领事职务与外交衔级的基本对应关系为" [.nvArt14P1R1]
@[norm_projection] def nvArt14P1R1Projection : LegalModel.EnumerationProjection nvArt14P1R1Model :=
  nvArt14P1R1Map.statement .composition "领事职务与外交衔级"
    (decode := nvArt14P1R1Map.decodeExact "基本对应关系为：总领事：大使衔、公使衔、参赞衔；副总领事：参赞衔；领事：参赞衔、一等秘书衔、二等秘书衔；副领事：三等秘书衔、随员衔；领事随员：随员衔" "领事职务与外交衔级的基本对应关系为")

@[legal_model] def nvArt17P1R1Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 17 "1"
    "大使衔，由国务院总理批准授予；").literalModel
    "第17条（1.1）条文规范语义映射。"
    "仅承接第17条（1.1）对应条文原文。"
    [.nvArt17P1R1]
@[legal_model] def nvArt17P1R1Map : LegalModel.EnumerationMapping nvArt17P1R1Model :=
  nvArt17P1R1Model.mapSingleExplicit "大使衔，由国务院总理批准授予" [.nvArt17P1R1]
@[norm_projection] def nvArt17P1R1Projection : LegalModel.EnumerationProjection nvArt17P1R1Model :=
  nvArt17P1R1Map.statement .authority "国务院总理"
    (decode := nvArt17P1R1Map.decodeExact "批准授予大使衔" "大使衔，由国务院总理批准授予")

@[legal_model] def nvArt17P1R2Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 17 "1"
    "公使衔、参赞衔，由外交部或者其他派出部门批准，外交部部长授予；").literalModel
    "第17条（1.2）条文规范语义映射。"
    "仅承接第17条（1.2）对应条文原文。"
    [.nvArt17P1R2]
@[legal_model] def nvArt17P1R2Map : LegalModel.EnumerationMapping nvArt17P1R2Model :=
  nvArt17P1R2Model.mapSingleExplicit "公使衔、参赞衔，由外交部或者其他派出部门批准，外交部部长授予" [.nvArt17P1R2]
@[norm_projection] def nvArt17P1R2Projection : LegalModel.EnumerationProjection nvArt17P1R2Model :=
  nvArt17P1R2Map.statement .authority "外交部或者其他派出部门批准，外交部部长授予"
    (decode := nvArt17P1R2Map.decodeExact "批准公使衔、参赞衔，并由外交部部长授予" "公使衔、参赞衔，由外交部或者其他派出部门批准，外交部部长授予")

@[legal_model] def nvArt17P1R3Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 17 "1"
    "一等秘书衔、二等秘书衔，派遣时由派出部门批准和授予，").literalModel
    "第17条（1.3）条文规范语义映射。"
    "仅承接第17条（1.3）对应条文原文。"
    [.nvArt17P1R3]
@[legal_model] def nvArt17P1R3Map : LegalModel.EnumerationMapping nvArt17P1R3Model :=
  nvArt17P1R3Model.mapSingleExplicit "一等秘书衔、二等秘书衔，派遣时由派出部门批准和授予" [.nvArt17P1R3]
@[norm_projection] def nvArt17P1R3Projection : LegalModel.EnumerationProjection nvArt17P1R3Model :=
  nvArt17P1R3Map.statement .authority "派出部门"
    (decode := nvArt17P1R3Map.decodeExact "批准和授予一等秘书衔、二等秘书衔" "一等秘书衔、二等秘书衔，派遣时由派出部门批准和授予")
    (prerequisites := ["派遣时"])
    (proceduralTiming := some "派遣时")

@[legal_model] def nvArt17P1R4Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 17 "1"
    "驻外工作期间由派出部门根据驻外外交机构的意见批准和授予；").literalModel
    "第17条（1.3）条文规范语义映射。"
    "仅承接第17条（1.3）对应条文原文。"
    [.nvArt17P1R4]
@[legal_model] def nvArt17P1R4Map : LegalModel.EnumerationMapping nvArt17P1R4Model :=
  nvArt17P1R4Model.mapSingleExplicit "驻外工作期间由派出部门根据驻外外交机构的意见批准和授予" [.nvArt17P1R4]
@[norm_projection] def nvArt17P1R4Projection : LegalModel.EnumerationProjection nvArt17P1R4Model :=
  nvArt17P1R4Map.statement .authority "派出部门"
    (decode := nvArt17P1R4Map.decodeExact "根据驻外外交机构的意见批准和授予一等秘书衔、二等秘书衔" "驻外工作期间由派出部门根据驻外外交机构的意见批准和授予")
    (prerequisites := ["驻外工作期间"])
    (proceduralTiming := some "驻外工作期间")

@[legal_model] def nvArt17P1R5Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 17 "1"
    "三等秘书衔、随员衔，派遣时由派出部门批准和授予，").literalModel
    "第17条（1.4）条文规范语义映射。"
    "仅承接第17条（1.4）对应条文原文。"
    [.nvArt17P1R5]
@[legal_model] def nvArt17P1R5Map : LegalModel.EnumerationMapping nvArt17P1R5Model :=
  nvArt17P1R5Model.mapSingleExplicit "三等秘书衔、随员衔，派遣时由派出部门批准和授予" [.nvArt17P1R5]
@[norm_projection] def nvArt17P1R5Projection : LegalModel.EnumerationProjection nvArt17P1R5Model :=
  nvArt17P1R5Map.statement .authority "派出部门"
    (decode := nvArt17P1R5Map.decodeExact "批准和授予三等秘书衔、随员衔" "三等秘书衔、随员衔，派遣时由派出部门批准和授予")
    (prerequisites := ["派遣时"])
    (proceduralTiming := some "派遣时")

@[legal_model] def nvArt17P1R6Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 17 "1"
    "驻外工作期间由驻外外交机构批准和授予。").literalModel
    "第17条（1.4）条文规范语义映射。"
    "仅承接第17条（1.4）对应条文原文。"
    [.nvArt17P1R6]
@[legal_model] def nvArt17P1R6Map : LegalModel.EnumerationMapping nvArt17P1R6Model :=
  nvArt17P1R6Model.mapSingleExplicit "驻外工作期间由驻外外交机构批准和授予" [.nvArt17P1R6]
@[norm_projection] def nvArt17P1R6Projection : LegalModel.EnumerationProjection nvArt17P1R6Model :=
  nvArt17P1R6Map.statement .authority "驻外外交机构"
    (decode := nvArt17P1R6Map.decodeExact "批准和授予三等秘书衔、随员衔" "驻外工作期间由驻外外交机构批准和授予")
    (prerequisites := ["驻外工作期间"])
    (proceduralTiming := some "驻外工作期间")

@[legal_model] def nvArt13Map13i1Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 13 "1.1"
    "（一）特命全权大使：大使衔；").literalModel
    "第13条（1.1）条文规范语义映射。"
    "仅承接第13条（1.1）对应条文原文。"
    [.nvArt13Map13i1]
@[legal_model] def nvArt13Map13i1Map : LegalModel.EnumerationMapping nvArt13Map13i1Model :=
  nvArt13Map13i1Model.mapSingleExplicit "特命全权大使：大使衔" [.nvArt13Map13i1]

@[legal_model] def nvArt13Map13i2Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 13 "1.2"
    "（二）代表、副代表：大使衔、公使衔、参赞衔；").literalModel
    "第13条（1.2）条文规范语义映射。"
    "仅承接第13条（1.2）对应条文原文。"
    [.nvArt13Map13i2]
@[legal_model] def nvArt13Map13i2Map : LegalModel.EnumerationMapping nvArt13Map13i2Model :=
  nvArt13Map13i2Model.mapSingleExplicit "代表、副代表：大使衔、公使衔、参赞衔" [.nvArt13Map13i2]

@[legal_model] def nvArt13Map13i3Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 13 "1.3"
    "（三）公使、公使衔参赞：公使衔；").literalModel
    "第13条（1.3）条文规范语义映射。"
    "仅承接第13条（1.3）对应条文原文。"
    [.nvArt13Map13i3]
@[legal_model] def nvArt13Map13i3Map : LegalModel.EnumerationMapping nvArt13Map13i3Model :=
  nvArt13Map13i3Model.mapSingleExplicit "公使、公使衔参赞：公使衔" [.nvArt13Map13i3]

@[legal_model] def nvArt13Map13i4Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 13 "1.4"
    "（四）参赞：参赞衔；").literalModel
    "第13条（1.4）条文规范语义映射。"
    "仅承接第13条（1.4）对应条文原文。"
    [.nvArt13Map13i4]
@[legal_model] def nvArt13Map13i4Map : LegalModel.EnumerationMapping nvArt13Map13i4Model :=
  nvArt13Map13i4Model.mapSingleExplicit "参赞：参赞衔" [.nvArt13Map13i4]

@[legal_model] def nvArt13Map13i5Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 13 "1.5"
    "（五）一等秘书：一等秘书衔；").literalModel
    "第13条（1.5）条文规范语义映射。"
    "仅承接第13条（1.5）对应条文原文。"
    [.nvArt13Map13i5]
@[legal_model] def nvArt13Map13i5Map : LegalModel.EnumerationMapping nvArt13Map13i5Model :=
  nvArt13Map13i5Model.mapSingleExplicit "一等秘书：一等秘书衔" [.nvArt13Map13i5]

@[legal_model] def nvArt13Map13i6Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 13 "1.6"
    "（六）二等秘书：二等秘书衔；").literalModel
    "第13条（1.6）条文规范语义映射。"
    "仅承接第13条（1.6）对应条文原文。"
    [.nvArt13Map13i6]
@[legal_model] def nvArt13Map13i6Map : LegalModel.EnumerationMapping nvArt13Map13i6Model :=
  nvArt13Map13i6Model.mapSingleExplicit "二等秘书：二等秘书衔" [.nvArt13Map13i6]

@[legal_model] def nvArt13Map13i7Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 13 "1.7"
    "（七）三等秘书：三等秘书衔；").literalModel
    "第13条（1.7）条文规范语义映射。"
    "仅承接第13条（1.7）对应条文原文。"
    [.nvArt13Map13i7]
@[legal_model] def nvArt13Map13i7Map : LegalModel.EnumerationMapping nvArt13Map13i7Model :=
  nvArt13Map13i7Model.mapSingleExplicit "三等秘书：三等秘书衔" [.nvArt13Map13i7]

@[legal_model] def nvArt13Map13i8Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 13 "1.8"
    "（八）随员：随员衔。").literalModel
    "第13条（1.8）条文规范语义映射。"
    "仅承接第13条（1.8）对应条文原文。"
    [.nvArt13Map13i8]
@[legal_model] def nvArt13Map13i8Map : LegalModel.EnumerationMapping nvArt13Map13i8Model :=
  nvArt13Map13i8Model.mapSingleExplicit "随员：随员衔" [.nvArt13Map13i8]

@[legal_model] def nvArt14Map14i1Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 14 "1.1"
    "（一）总领事：大使衔、公使衔、参赞衔；").literalModel
    "第14条（1.1）条文规范语义映射。"
    "仅承接第14条（1.1）对应条文原文。"
    [.nvArt14Map14i1]
@[legal_model] def nvArt14Map14i1Map : LegalModel.EnumerationMapping nvArt14Map14i1Model :=
  nvArt14Map14i1Model.mapSingleExplicit "总领事：大使衔、公使衔、参赞衔" [.nvArt14Map14i1]

@[legal_model] def nvArt14Map14i2Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 14 "1.2"
    "（二）副总领事：参赞衔；").literalModel
    "第14条（1.2）条文规范语义映射。"
    "仅承接第14条（1.2）对应条文原文。"
    [.nvArt14Map14i2]
@[legal_model] def nvArt14Map14i2Map : LegalModel.EnumerationMapping nvArt14Map14i2Model :=
  nvArt14Map14i2Model.mapSingleExplicit "副总领事：参赞衔" [.nvArt14Map14i2]

@[legal_model] def nvArt14Map14i3Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 14 "1.3"
    "（三）领事：参赞衔、一等秘书衔、二等秘书衔；").literalModel
    "第14条（1.3）条文规范语义映射。"
    "仅承接第14条（1.3）对应条文原文。"
    [.nvArt14Map14i3]
@[legal_model] def nvArt14Map14i3Map : LegalModel.EnumerationMapping nvArt14Map14i3Model :=
  nvArt14Map14i3Model.mapSingleExplicit "领事：参赞衔、一等秘书衔、二等秘书衔" [.nvArt14Map14i3]

@[legal_model] def nvArt14Map14i4Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 14 "1.4"
    "（四）副领事：三等秘书衔、随员衔；").literalModel
    "第14条（1.4）条文规范语义映射。"
    "仅承接第14条（1.4）对应条文原文。"
    [.nvArt14Map14i4]
@[legal_model] def nvArt14Map14i4Map : LegalModel.EnumerationMapping nvArt14Map14i4Model :=
  nvArt14Map14i4Model.mapSingleExplicit "副领事：三等秘书衔、随员衔" [.nvArt14Map14i4]

@[legal_model] def nvArt14Map14i5Model : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 14 "1.5"
    "（五）领事随员：随员衔。").literalModel
    "第14条（1.5）条文规范语义映射。"
    "仅承接第14条（1.5）对应条文原文。"
    [.nvArt14Map14i5]
@[legal_model] def nvArt14Map14i5Map : LegalModel.EnumerationMapping nvArt14Map14i5Model :=
  nvArt14Map14i5Model.mapSingleExplicit "领事随员：随员衔" [.nvArt14Map14i5]

@[legal_model] def nvArt17Map17stemModel : LegalModel (List RankAuthorityNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_054", "2009-10-31"⟩ 17 "1"
    "外交衔级按照下列权限批准和授予：").literalModel
    "第17条（1）条文规范语义映射。"
    "仅承接第17条（1）对应条文原文。"
    [.nvArt17Map17stem]
@[legal_model] def nvArt17Map17stemMap : LegalModel.EnumerationMapping nvArt17Map17stemModel :=
  nvArt17Map17stemModel.mapSingleExplicit "外交衔级按照下列权限批准和授予" [.nvArt17Map17stem]

end NormVerifyProjections

end CnLaw.Semantics.DiplomaticPersonnel
