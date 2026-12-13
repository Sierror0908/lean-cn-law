import CnLaw.Kernel.LegalModel.Attributes

/-!
# 中华人民共和国驻外外交人员法（2009-10-31 通过并公布，2010-01-01 施行）
第三章第13、14条按职务查基本对应衔级，第17条按已核定的衔级和阶段查批准、授予程序。
第11、12条用于界定输入。基本对应不决定实际授衔，也不判断第16条的职务决定权。
法源 https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/201802/t20180214_9276668.shtml
-/

namespace CnLaw.Semantics.DiplomaticPersonnel
open CnLaw

/-- 第12条第2款列举的外交衔级，依原文顺序。 -/
@[legal_model] inductive Rank where
  | ambassador | minister | counsellor | first | second | third | attache
  deriving DecidableEq, Repr

@[legal_source] def ranks : LawSource.SourceText where
  provision := ⟨.registered "cn_04_054", "2009-10-31", ⟨12, 0⟩, "2"⟩
  quotation := "外交衔级设七级：大使衔、公使衔、参赞衔、一等秘书衔、二等秘书衔、三等秘书衔、随员衔。"

@[legal_source] def selection : LawSource.SourceText where
  provision := ⟨.registered "cn_04_054", "2009-10-31", ⟨12, 0⟩, "3"⟩
  quotation := "驻外外交人员的外交衔级，根据其在驻外外交机构中担任的职务、公务员职务级别和外交工作需要确定。"

/-- 第11条第2款的十种外交职务。特命全权大使职务与大使衔分属不同类型。 -/
@[legal_model] inductive DiplomaticPost where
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
  provision := ⟨.registered "cn_04_054", "2009-10-31", ⟨11, 0⟩, "2"⟩
  quotation := "外交职务分为：特命全权大使、代表、副代表、公使、公使衔参赞、参赞、一等秘书、二等秘书、三等秘书、随员。"

@[legal_source] def art13 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_054", "2009-10-31", ⟨13, 0⟩, "1"⟩
  quotation := "外交职务与外交衔级的基本对应关系为：（一）特命全权大使：大使衔；（二）代表、副代表：大使衔、公使衔、参赞衔；（三）公使、公使衔参赞：公使衔；（四）参赞：参赞衔；（五）一等秘书：一等秘书衔；（六）二等秘书：二等秘书衔；（七）三等秘书：三等秘书衔；（八）随员：随员衔。"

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
@[legal_model] inductive ConsularPost where
  | consulGeneral | deputyConsulGeneral | consul | viceConsul | consularAttache
  deriving DecidableEq, Repr

@[legal_model] def consularRanks : ConsularPost → List Rank
  | .consulGeneral => [.ambassador, .minister, .counsellor]
  | .deputyConsulGeneral => [.counsellor]
  | .consul => [.counsellor, .first, .second]
  | .viceConsul => [.third, .attache]
  | .consularAttache => [.attache]

@[legal_source] def consularPosts : LawSource.SourceText where
  provision := ⟨.registered "cn_04_054", "2009-10-31", ⟨11, 0⟩, "3"⟩
  quotation := "领事职务分为：总领事、副总领事、领事、副领事、领事随员。"

@[legal_source] def art14 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_054", "2009-10-31", ⟨14, 0⟩, "1"⟩
  quotation := "领事职务与外交衔级的基本对应关系为：（一）总领事：大使衔、公使衔、参赞衔；（二）副总领事：参赞衔；（三）领事：参赞衔、一等秘书衔、二等秘书衔；（四）副领事：三等秘书衔、随员衔；（五）领事随员：随员衔。"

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
@[legal_model] inductive Stage where
  | dispatch | abroad
  deriving DecidableEq, Repr

/-- 每一分支表示完整程序。第二项保留两个备选批准主体与独立的授予主体。 -/
@[legal_model] inductive Procedure where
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
  provision := ⟨.registered "cn_04_054", "2009-10-31", ⟨17, 0⟩, "1"⟩
  quotation := "外交衔级按照下列权限批准和授予：（一）大使衔，由国务院总理批准授予；（二）公使衔、参赞衔，由外交部或者其他派出部门批准，外交部部长授予；（三）一等秘书衔、二等秘书衔，派遣时由派出部门批准和授予，驻外工作期间由派出部门根据驻外外交机构的意见批准和授予；（四）三等秘书衔、随员衔，派遣时由派出部门批准和授予，驻外工作期间由驻外外交机构批准和授予。"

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

end CnLaw.Semantics.DiplomaticPersonnel
