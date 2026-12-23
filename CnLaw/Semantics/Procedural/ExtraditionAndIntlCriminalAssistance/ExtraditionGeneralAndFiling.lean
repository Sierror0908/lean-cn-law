import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国引渡法》总则与引渡请求的提出（第 1 至 6、10 至 15 条）

法源：《中华人民共和国引渡法》，2000 年 12 月 28 日公布并施行（`cn_09_006`，`2000-12-28` 版）。
对应全国骨架 `CnLawNational.S.Procedural.S006` 的 `s_1` 至 `s_6`、`s_10` 至 `s_15`。

本文件覆盖第一章总则（第 1 至 6 条）与第二章第二节引渡请求的提出（第 10 至 15 条），
重点建模：
- 立法宗旨与本法适用范围（第 1、2 条）；
- 平等互惠原则与不得损害主权、安全和社会公共利益的绝对实体禁限（第 3 条）；
- 外交途径联系、外交部默认联系机关及引渡条约特别规定的优先覆盖（第 4 条）；
- 三类引渡强制措施明列范围（第 5 条）及法定三项术语定义（第 6 条）；
- 向外交部提出引渡请求、请求书四项法定载明事项、分目的附送材料双轨要求、
  正式签署盖章与译本语言核验（第 10 至 13 条）；
- 特定性原则（不追诉未准予犯罪、不再引渡第三国）及其三项法定例外（含三十日离境宽限期两种计日候选口径及其边界分歧）
  与撤销/放弃/错误请求的损害赔偿保证（第 14 条）；
- 无引渡条约情形下的互惠承诺触发边界（第 15 条）。

未建模范围：第 7 至 9 条引渡条件与拒绝事由（见既有 `Extradition.RequestAssessment`），
以及审查、强制措施执行、移交与对外请求等条款（见同目录其余模块及既有专题）。
全部模型采用三值事实状态 `FactStatus`，未核定事实保持 `undetermined`，不以缺证推定否定或成立。
-/

namespace CnLaw.Semantics.Procedural.ExtraditionAndIntlCriminalAssistance.ExtraditionGeneralAndFiling

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的纯逻辑刻画"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的纯逻辑刻画"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第 1、2 条：立法宗旨与适用范围 -/

/-- 第 1 条列明的四项立法宗旨。 -/
@[legal_model, legal_non_action] inductive LegislativeAim where
  | normalExtradition
  | internationalCrimeCooperation
  | protectLawfulRights
  | safeguardNationalAndSocialOrder
  deriving DecidableEq, Repr

@[legal_model] def legislativeAims : LegalModel (List LegislativeAim) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 1 "1"
       "为了保障引渡的正常进行，加强惩罚犯罪方面的国际合作，保护个人和组织的合法权益，维护国家利益和社会秩序，制定本法。"
     methods := [.literal]
     conclusion := "第1条明示保障引渡正常进行、加强惩治犯罪国际合作、保护个人和组织合法权益、维护国家利益和社会秩序四项目标。"
     scopeNote := "立法目的条款不单独创设具体批准或拒绝义务，用于界定全法规范指向。" },
   [.normalExtradition, .internationalCrimeCooperation, .protectLawfulRights,
    .safeguardNationalAndSocialOrder]⟩

@[legal_model] def legislativeAimsMapping : LegalModel.EnumerationMapping legislativeAims where
  entries := [
    ("保障引渡的正常进行", [.normalExtradition]),
    ("加强惩罚犯罪方面的国际合作", [.internationalCrimeCooperation]),
    ("保护个人和组织的合法权益", [.protectLawfulRights]),
    ("维护国家利益和社会秩序", [.safeguardNationalAndSocialOrder])]

/-- 第 1 条规范目的核验：判断某一引渡制度目标是否属于本法明列立法宗旨。 -/
@[legal_model] def aimRecognized : LegalModel (LegislativeAim → FactStatus) :=
  ⟨{ legislativeAims.reading with
     conclusion := "第1条所列四项目标均属本法明示立法目的。" },
   fun aim => FactStatus.ofBool (legislativeAims.expected.contains aim)⟩

theorem art1_all_aims_recognized (aim : LegislativeAim) :
    aimRecognized.expected aim = .established := by
  cases aim <;> decide

/-- 第 2 条：中华人民共和国和外国之间的引渡适用本法。 -/
@[legal_model] structure ExtraditionScopeFacts where
  involvesPrc : FactStatus
  involvesForeignState : FactStatus
  isExtraditionActivity : FactStatus

@[legal_model] def governedByExtraditionLaw : LegalModel (ExtraditionScopeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 2 "1"
       "中华人民共和国和外国之间的引渡，依照本法进行。"
     methods := [.literal]
     conclusion := "仅当涉及中华人民共和国与外国之间的引渡时，直接落入本法适用范围。"
     scopeNote := "不涵盖国内区际司法协助或外国之间无涉中国领域的引渡（过境另依第七节判断）。"
     externalFacts := ["是否涉及中华人民共和国、是否涉及外国、是否属于引渡活动。"] },
   fun f => FactStatus.all [f.involvesPrc, f.involvesForeignState, f.isExtraditionActivity]⟩

theorem art2_scope_iff (f : ExtraditionScopeFacts) :
    governedByExtraditionLaw.expected f = .established ↔
      f.involvesPrc = .established ∧
      f.involvesForeignState = .established ∧
      f.isExtraditionActivity = .established := by
  simp [governedByExtraditionLaw, FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 第 3 条：平等互惠原则与国家利益底线 -/

/-- 第 3 条审查事实：是否基于平等互惠，以及是否损害主权、安全或社会公共利益。 -/
@[legal_model] structure CooperationPrincipleFacts where
  equalityAndReciprocity : FactStatus
  harmsSovereignty : FactStatus
  harmsSecurity : FactStatus
  harmsSocialPublicInterest : FactStatus

/-- 第 3 条两款分项输出：`(基础符合, 触及绝对禁限)`。
任一损害成立即触及第 2 款绝对禁限，平等互惠不能抵销主权安全公共利益底线。 -/
@[legal_model] def cooperationPrinciples :
    LegalModel (CooperationPrincipleFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 3 "2"
       "引渡合作，不得损害中华人民共和国的主权、安全和社会公共利益。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 3 "1"
         "中华人民共和国和外国在平等互惠的基础上进行引渡合作。", .relatedProvision,
         "第1款确立平等互惠的合作基础。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第3条第1款要求在平等互惠基础上合作，第2款对损害主权、安全或社会公共利益设绝对禁限；任一项损害成立即触发禁止。"
     scopeNote := "两款分别输出；具备平等互惠基础不能排除第2款损害禁限。"
     externalFacts := ["合作是否具备平等互惠基础，以及是否损害中国主权、安全或社会公共利益。"] },
   fun f =>
     let prohibited := f.harmsSovereignty.or (f.harmsSecurity.or f.harmsSocialPublicInterest)
     (f.equalityAndReciprocity.and prohibited.not, prohibited)⟩

theorem art3_principles_iff (f : CooperationPrincipleFacts) :
    ((cooperationPrinciples.expected f).1 = .established ↔
      f.equalityAndReciprocity = .established ∧
      f.harmsSovereignty = .negated ∧
      f.harmsSecurity = .negated ∧
      f.harmsSocialPublicInterest = .negated) ∧
    ((cooperationPrinciples.expected f).2 = .established ↔
      f.harmsSovereignty = .established ∨
      f.harmsSecurity = .established ∨
      f.harmsSocialPublicInterest = .established) := by
  simp [cooperationPrinciples, FactStatus.and_eq_established_iff, not_eq_established_iff,
    FactStatus.or_eq_negated_iff, or_eq_established_iff]

/-! ## 第 4 条：外交途径、外交部默认联系机关与条约特别规定 -/

@[legal_model, legal_non_action] inductive LiaisonRoute where
  | ministryOfForeignAffairsDiplomatic
  | treatyDesignatedOrgan
  deriving DecidableEq, Repr

@[legal_model] def liaisonRoutes : LegalModel (List LiaisonRoute) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 4 "1"
       "中华人民共和国和外国之间的引渡，通过外交途径联系。中华人民共和国外交部为指定的进行引渡的联系机关。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 4 "2"
         "引渡条约对联系机关有特别规定的，依照条约规定。", .relatedProvision,
         "第2款规定条约对联系机关的特别规定优先。"⟩]
     methods := [.literal]
     conclusion := "默认通过外交途径并以外交部为联系机关，条约有特别规定的依条约指定机关联系。"
     scopeNote := "仅确定引渡联系机关路径，不替代具体请求的实体审查。" },
   [.ministryOfForeignAffairsDiplomatic, .treatyDesignatedOrgan]⟩

@[legal_model] def liaisonRoutesMapping : LegalModel.EnumerationMapping liaisonRoutes where
  entries := [
    ("中华人民共和国外交部为指定的进行引渡的联系机关", [.ministryOfForeignAffairsDiplomatic]),
    ("引渡条约对联系机关有特别规定的，依照条约规定", [.treatyDesignatedOrgan])]

/-- 第 4 条联系机关路径选择：条约特别规定存在时优先依条约；无特别规定时适用外交部外交途径；
条约是否有特别规定未查明时保持未决。 -/
@[legal_model] def selectLiaisonRoute :
    LegalModel (FactStatus → Option LiaisonRoute) :=
  ⟨{ liaisonRoutes.reading with
     conclusion := "条约对联系机关有特别规定时返回条约指定机关，确认无特别规定时返回外交部外交途径，未核定时返回 none。"
     externalFacts := ["适用的引渡条约是否对联系机关作出特别规定。"] },
   fun treatyHasSpecialOrgan =>
     match treatyHasSpecialOrgan with
     | .established => some .treatyDesignatedOrgan
     | .negated => some .ministryOfForeignAffairsDiplomatic
     | .undetermined => none⟩

theorem art4_liaison_route_iff (treatyHasSpecialOrgan : FactStatus) :
    (selectLiaisonRoute.expected treatyHasSpecialOrgan = some .treatyDesignatedOrgan ↔
      treatyHasSpecialOrgan = .established) ∧
    (selectLiaisonRoute.expected treatyHasSpecialOrgan = some .ministryOfForeignAffairsDiplomatic ↔
      treatyHasSpecialOrgan = .negated) ∧
    (selectLiaisonRoute.expected treatyHasSpecialOrgan = none ↔
      treatyHasSpecialOrgan = .undetermined) := by
  cases treatyHasSpecialOrgan <;> decide

/-! ## 第 5 条：三类引渡强制措施 -/

@[legal_model, legal_non_action] inductive ExtraditionCoerciveMeasure where
  | detention
  | arrest
  | residentialSurveillance
  deriving DecidableEq, Repr

@[legal_model] def coerciveMeasures : LegalModel (List ExtraditionCoerciveMeasure) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 5 "1"
       "办理引渡案件，可以根据情况，对被请求引渡人采取引渡拘留、引渡逮捕或者引渡监视居住的强制措施。"
     methods := [.literal]
     conclusion := "引渡强制措施法定列举引渡拘留、引渡逮捕、引渡监视居住三种。"
     scopeNote := "仅列明强制措施种类，各措施的决定机关、适用前提与解除程序分见第四节。" },
   [.detention, .arrest, .residentialSurveillance]⟩

@[legal_model] def coerciveMeasuresMapping : LegalModel.EnumerationMapping coerciveMeasures where
  entries := [
    ("引渡拘留", [.detention]),
    ("引渡逮捕", [.arrest]),
    ("引渡监视居住", [.residentialSurveillance])]

@[legal_model] def coerciveMeasurePermitted :
    LegalModel (FactStatus → ExtraditionCoerciveMeasure → FactStatus) :=
  ⟨{ coerciveMeasures.reading with
     conclusion := "处于办理引渡案件语境且措施属法定三类之一时，进入第5条许可范围。"
     externalFacts := ["是否正在办理针对该人的引渡案件。"] },
   fun handlingCase m =>
     handlingCase.and (FactStatus.ofBool (coerciveMeasures.expected.contains m))⟩

theorem art5_coercive_measures_iff (handlingCase : FactStatus) (m : ExtraditionCoerciveMeasure) :
    coerciveMeasurePermitted.expected handlingCase m = .established ↔
      handlingCase = .established := by
  cases m <;> simp [coerciveMeasurePermitted, coerciveMeasures, FactStatus.and_eq_established_iff,
    FactStatus.ofBool]

/-! ## 第 6 条：用语含义 -/

@[legal_model, legal_non_action] inductive StatutoryTerm where
  | personSought
  | extraditedPerson
  | extraditionTreaty
  deriving DecidableEq, Repr

@[legal_model] def statutoryTerms : LegalModel (List StatutoryTerm) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 6 "1"
       "本法下列用语的含义是："
     supporting := [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 6 "1.1"
         "（一）“被请求引渡人”是指请求国向被请求国请求准予引渡的人；", .relatedProvision,
         "界定被请求引渡人。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 6 "1.2"
         "（二）“被引渡人”是指从被请求国引渡到请求国的人；", .relatedProvision,
         "界定被引渡人。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 6 "1.3"
         "（三）“引渡条约”是指中华人民共和国与外国缔结或者共同参加的引渡条约或者载有引渡条款的其他条约。", .relatedProvision,
         "界定引渡条约包含双边、多边及载有引渡条款的其他条约。"⟩]
     methods := [.literal]
     conclusion := "第6条区分被请求引渡人（尚未移交完毕的被请求对象）与被引渡人（已从被请求国引渡至请求国的人），并将引渡条约外延覆盖缔结或共同参加的引渡条约及载有引渡条款的其他条约。"
     scopeNote := "专用于本法内部术语界定，遵循法律术语相对性，不跨法扩张。" },
   [.personSought, .extraditedPerson, .extraditionTreaty]⟩

@[legal_model] def statutoryTermsMapping : LegalModel.EnumerationMapping statutoryTerms where
  entries := [
    ("请求国向被请求国请求准予引渡的人", [.personSought]),
    ("从被请求国引渡到请求国的人", [.extraditedPerson]),
    ("中华人民共和国与外国缔结或者共同参加的引渡条约或者载有引渡条款的其他条约", [.extraditionTreaty])]

/-- 第 6 条第（三）项引渡条约资格核验：缔结或共同参加（任一成立）且为专门引渡条约或载有引渡条款的其他条约（任一成立）。 -/
@[legal_model] structure TreatyQualificationFacts where
  concludedByPrcAndForeign : FactStatus
  jointlyAccededByPrcAndForeign : FactStatus
  dedicatedExtraditionTreaty : FactStatus
  otherTreatyWithExtraditionClause : FactStatus

@[legal_model] def qualifiesAsExtraditionTreaty :
    LegalModel (TreatyQualificationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 6 "1.3"
       "（三）“引渡条约”是指中华人民共和国与外国缔结或者共同参加的引渡条约或者载有引渡条款的其他条约。"
     supporting := [⟨statutoryTerms.reading.source, .relatedProvision, "第6条导语。"⟩]
     methods := [.literal]
     conclusion := "双边缔结或共同参加其一成立，且属于专门引渡条约或载有引渡条款的其他条约其一成立，即构成本法所称引渡条约。"
     scopeNote := "仅核条约归属，不判断条约是否已生效或个案是否落入条约范围。"
     externalFacts := ["缔结或共同参加关系，以及条约类型或是否载有引渡条款。"] },
   fun f =>
     (f.concludedByPrcAndForeign.or f.jointlyAccededByPrcAndForeign).and
       (f.dedicatedExtraditionTreaty.or f.otherTreatyWithExtraditionClause)⟩

theorem art6_treaty_qualification_iff (f : TreatyQualificationFacts) :
    qualifiesAsExtraditionTreaty.expected f = .established ↔
      (f.concludedByPrcAndForeign = .established ∨ f.jointlyAccededByPrcAndForeign = .established) ∧
      (f.dedicatedExtraditionTreaty = .established ∨ f.otherTreatyWithExtraditionClause = .established) := by
  simp [qualifiesAsExtraditionTreaty, FactStatus.and_eq_established_iff, or_eq_established_iff]

/-! ## 第 10、11、12、13 条：向中华人民共和国提出引渡请求的受理机关、请求书、附送材料与形式要件 -/

/-- 第 10 条：请求国的引渡请求应当向中华人民共和国外交部提出。 -/
@[legal_model] def submittedToMfa : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 10 "1"
       "请求国的引渡请求应当向中华人民共和国外交部提出。"
     methods := [.literal]
     conclusion := "请求国提出引渡请求的法定受领机关为中华人民共和国外交部。"
     scopeNote := "未向外交部提出不满足本条受领要求；条约另有特别规定时需结合第4条第2款核查。"
     externalFacts := ["请求国是否已向中华人民共和国外交部提出引渡请求。"] },
   fun addressedToMfa => addressedToMfa⟩

theorem art10_submitted_to_mfa_iff (a : FactStatus) :
    submittedToMfa.expected a = .established ↔ a = .established := by
  rfl

/-- 第 11 条请求书必须载明的四项内容。 -/
@[legal_model, legal_non_action] inductive RequestLetterItem where
  | requestingOrganName
  | personIdentityAndLocation
  | crimeFacts
  | legalProvisionsOnConvictionSentencingLimitation
  deriving DecidableEq, Repr

@[legal_model] def requestLetterItems : LegalModel (List RequestLetterItem) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 11 "1"
       "请求国请求引渡应当出具请求书，请求书应当载明："
     supporting := [
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 11 "1.1"
         "（一）请求机关的名称；", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 11 "1.2"
         "（二）被请求引渡人的姓名、性别、年龄、国籍、身份证件的种类及号码、职业、外表特征、住所地和居住地以及其他有助于辨别其身份和查找该人的情况；", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 11 "1.3"
         "（三）犯罪事实，包括犯罪的时间、地点、行为、结果等；", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 11 "1.4"
         "（四）对犯罪的定罪量刑以及追诉时效方面的法律规定。", .relatedProvision, "第4项。"⟩]
     methods := [.literal]
     conclusion := "请求国出具请求书时四项载明事项缺一不可。"
     scopeNote := "各项详尽程度由外交部依第16、18条审查核定。" },
   [.requestingOrganName, .personIdentityAndLocation, .crimeFacts,
    .legalProvisionsOnConvictionSentencingLimitation]⟩

@[legal_model] def requestLetterItemsMapping : LegalModel.EnumerationMapping requestLetterItems where
  entries := [
    ("请求机关的名称", [.requestingOrganName]),
    ("有助于辨别其身份和查找该人的情况", [.personIdentityAndLocation]),
    ("犯罪事实，包括犯罪的时间、地点、行为、结果等", [.crimeFacts]),
    ("对犯罪的定罪量刑以及追诉时效方面的法律规定", [.legalProvisionsOnConvictionSentencingLimitation])]

@[legal_model] structure RequestLetterFacts where
  writtenRequestIssued : FactStatus
  hasItem : RequestLetterItem → FactStatus

@[legal_model] def requestLetterComplete : LegalModel (RequestLetterFacts → FactStatus) :=
  ⟨{ requestLetterItems.reading with
     conclusion := "须出具书面请求书并完整载明全部四项法定内容。"
     externalFacts := ["是否出具请求书及四项法定内容是否齐备。"] },
   fun f =>
     f.writtenRequestIssued.and (FactStatus.all (requestLetterItems.expected.map f.hasItem))⟩

theorem art11_request_letter_iff (f : RequestLetterFacts) :
    requestLetterComplete.expected f = .established ↔
      f.writtenRequestIssued = .established ∧ ∀ i : RequestLetterItem, f.hasItem i = .established := by
  simp only [requestLetterComplete, FactStatus.and_eq_established_iff,
    FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · rintro ⟨hw, hall⟩
    refine ⟨hw, fun i => hall (f.hasItem i) ⟨i, ?_, rfl⟩⟩
    cases i <;> decide
  · rintro ⟨hw, hall⟩
    refine ⟨hw, ?_⟩
    rintro _ ⟨i, _, rfl⟩
    exact hall i

/-- 第 12 条引渡请求目的分支：提起刑事诉讼 vs 执行刑罚。 -/
@[legal_model, legal_non_action] inductive RequestPurpose where
  | prosecution
  | sentenceEnforcement
  deriving DecidableEq, Repr

@[legal_model] def requestPurposes : LegalModel (List RequestPurpose) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 12 "1.1"
       "（一）为了提起刑事诉讼而请求引渡的，应当附有逮捕证或者其他具有同等效力的文件的副本；为了执行刑罚而请求引渡的，应当附有发生法律效力的判决书或者裁定书的副本，对于已经执行部分刑罚的，还应当附有已经执行刑期的证明；"
     methods := [.literal]
     conclusion := "第12条第1款第1项按提起刑事诉讼与执行刑罚两种目的区分必备文书副本。"
     scopeNote := "执行刑罚且已部分执行的，须额外附送已执行刑期证明。" },
   [.prosecution, .sentenceEnforcement]⟩

@[legal_model] def requestPurposesMapping : LegalModel.EnumerationMapping requestPurposes where
  entries := [
    ("为了提起刑事诉讼而请求引渡", [.prosecution]),
    ("为了执行刑罚而请求引渡", [.sentenceEnforcement])]

@[legal_model] structure AccompanyingMaterialsFacts where
  purpose : Option RequestPurpose
  arrestWarrantOrEquivalentCopy : FactStatus
  effectiveJudgmentOrRulingCopy : FactStatus
  partiallyServed : FactStatus
  servedTermCertificate : FactStatus
  necessaryCrimeEvidence : FactStatus
  possessesIdMaterials : FactStatus
  providedIdMaterials : FactStatus

/-- 第 12 条附送材料合规判定：
- 提起刑事诉讼：须附逮捕证或同等效力文件副本；
- 执行刑罚：须附生效判决书或裁定书副本；若已部分执行，还须附已执行刑期证明；
- 均须附必要犯罪证据或证据材料；
- 第 2 款：请求国掌握照片、指纹等可供确认身份材料的，应当提供。 -/
@[legal_model] def accompanyingMaterialsComplete :
    LegalModel (AccompanyingMaterialsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 12 "1"
       "请求国请求引渡，应当在出具请求书的同时，提供以下材料："
     supporting := [
       ⟨requestPurposes.reading.source, .relatedProvision, "第1款第1项分目的文书副本。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 12 "1.2"
         "（二）必要的犯罪证据或者证据材料。", .relatedProvision, "第1款第2项必要犯罪证据。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 12 "2"
         "请求国掌握被请求引渡人照片、指纹以及其他可供确认被请求引渡人的材料的，应当提供。", .relatedProvision,
         "第2款掌握身份确认材料时的提供义务。"⟩]
     methods := [.literal]
     conclusion := "请求国须依诉讼或执行目的附齐对应法律文书副本及必要犯罪证据；执行刑罚且已执行部分刑罚时还须附已执行刑期证明；掌握照片、指纹等身份确认材料时负有提供义务。"
     scopeNote := "未核定请求目的、是否已部分执行或是否掌握身份材料时保持未决。"
     externalFacts := ["请求目的、文书副本、是否已部分执行及证明、必要证据、是否掌握并已提供身份材料。"] },
   fun f =>
     let item1 := match f.purpose with
       | none => .undetermined
       | some .prosecution => f.arrestWarrantOrEquivalentCopy
       | some .sentenceEnforcement =>
         let partialCheck := match f.partiallyServed with
           | .established => f.servedTermCertificate
           | .negated => .established
           | .undetermined => .undetermined
         f.effectiveJudgmentOrRulingCopy.and partialCheck
     let idCheck := match f.possessesIdMaterials with
       | .established => f.providedIdMaterials
       | .negated => .established
       | .undetermined => .undetermined
     FactStatus.all [item1, f.necessaryCrimeEvidence, idCheck]⟩

theorem art12_prosecution_materials_iff (f : AccompanyingMaterialsFacts)
    (hp : f.purpose = some .prosecution) (hid : f.possessesIdMaterials = .negated) :
    accompanyingMaterialsComplete.expected f = .established ↔
      f.arrestWarrantOrEquivalentCopy = .established ∧ f.necessaryCrimeEvidence = .established := by
  simp [accompanyingMaterialsComplete, hp, hid, FactStatus.all, FactStatus.and_eq_established_iff]

theorem art12_partial_enforcement_requires_certificate (f : AccompanyingMaterialsFacts)
    (hp : f.purpose = some .sentenceEnforcement) (hpart : f.partiallyServed = .established)
    (hid : f.possessesIdMaterials = .established) :
    accompanyingMaterialsComplete.expected f = .established ↔
      f.effectiveJudgmentOrRulingCopy = .established ∧
      f.servedTermCertificate = .established ∧
      f.necessaryCrimeEvidence = .established ∧
      f.providedIdMaterials = .established := by
  simp [accompanyingMaterialsComplete, hp, hpart, hid, FactStatus.all,
    FactStatus.and_eq_established_iff, and_assoc]

theorem art12_accompanying_materials_complete_iff (f : AccompanyingMaterialsFacts) :
    accompanyingMaterialsComplete.expected f = .established ↔
      ((f.purpose = some .prosecution ∧ f.arrestWarrantOrEquivalentCopy = .established) ∨
       (f.purpose = some .sentenceEnforcement ∧
        f.effectiveJudgmentOrRulingCopy = .established ∧
        (f.partiallyServed = .negated ∨
         (f.partiallyServed = .established ∧ f.servedTermCertificate = .established)))) ∧
      f.necessaryCrimeEvidence = .established ∧
      (f.possessesIdMaterials = .negated ∨
       (f.possessesIdMaterials = .established ∧ f.providedIdMaterials = .established)) := by
  cases hp : f.purpose with
  | none =>
    simp [accompanyingMaterialsComplete, hp, FactStatus.all, FactStatus.and_eq_established_iff]
  | some p =>
    cases p with
    | prosecution =>
      cases hid : f.possessesIdMaterials <;>
        simp [accompanyingMaterialsComplete, hp, hid, FactStatus.all,
          FactStatus.and_eq_established_iff]
    | sentenceEnforcement =>
      cases hpart : f.partiallyServed <;> cases hid : f.possessesIdMaterials <;>
        simp [accompanyingMaterialsComplete, hp, hpart, hid, FactStatus.all,
          FactStatus.and_eq_established_iff, and_assoc]

/-- 第 13 条形式要件：请求国主管机关正式签署或盖章 + 中文译本或外交部同意使用的其他文字译本。 -/
@[legal_model] structure FormalAuthenticationFacts where
  signedByCompetentOrgan : FactStatus
  sealedByCompetentOrgan : FactStatus
  hasChineseTranslation : FactStatus
  hasMfaApprovedOtherTranslation : FactStatus

@[legal_model] def formalAuthenticationValid :
    LegalModel (FormalAuthenticationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 13 "1"
       "请求国根据本节提交的引渡请求书或者其他有关文件，应当由请求国的主管机关正式签署或者盖章，并应当附有中文译本或者经中华人民共和国外交部同意使用的其他文字的译本。"
     methods := [.literal]
     conclusion := "签署与盖章满足其一即可，中文译本与外交部同意的其他文字译本满足其一即可，两项要求须同时具备。"
     scopeNote := "仅核本条形式与文字要件，不判定译文内容准确性。"
     externalFacts := ["主管机关是否正式签署或盖章，是否附中文译本或外交部同意使用的其他文字译本。"] },
   fun f =>
     (f.signedByCompetentOrgan.or f.sealedByCompetentOrgan).and
       (f.hasChineseTranslation.or f.hasMfaApprovedOtherTranslation)⟩

theorem art13_formal_authentication_iff (f : FormalAuthenticationFacts) :
    formalAuthenticationValid.expected f = .established ↔
      (f.signedByCompetentOrgan = .established ∨ f.sealedByCompetentOrgan = .established) ∧
      (f.hasChineseTranslation = .established ∨ f.hasMfaApprovedOtherTranslation = .established) := by
  simp [formalAuthenticationValid, FactStatus.and_eq_established_iff, or_eq_established_iff]

/-! ## 第 14、15 条：特定性保证（含三十日离境例外）、损害赔偿保证与无条约互惠承诺 -/

@[legal_model, legal_non_action] inductive SpecialtyException where
  | prcConsent
  | stayedOver30DaysAfterRelease
  | voluntaryReturnAfterLeaving
  deriving DecidableEq, Repr

@[legal_model] def specialtyExceptions : LegalModel (List SpecialtyException) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 14 "1.1"
       "（一）请求国不对被引渡人在引渡前实施的其他未准予引渡的犯罪追究刑事责任，也不将该人再引渡给第三国。但经中华人民共和国同意，或者被引渡人在其引渡罪行诉讼终结、服刑期满或者提前释放之日起三十日内没有离开请求国，或者离开后又自愿返回的除外；"
     methods := [.literal]
     conclusion := "特定性原则原则上禁止追诉引渡前未准予犯罪及向第三国再引渡，仅在三类法定例外之一成立时解除。"
     scopeNote := "三十日自诉讼终结、服刑期满或者提前释放之日起算；起算当日是否计入的两种计日候选口径及其边界分歧详见 specialtyProtectionActive 与 art14DayCountCandidates。" },
   [.prcConsent, .stayedOver30DaysAfterRelease, .voluntaryReturnAfterLeaving]⟩

@[legal_model] def specialtyExceptionsMapping :
    LegalModel.EnumerationMapping specialtyExceptions where
  entries := [
    ("经中华人民共和国同意", [.prcConsent]),
    ("三十日内没有离开请求国", [.stayedOver30DaysAfterRelease]),
    ("离开后又自愿返回", [.voluntaryReturnAfterLeaving])]

/-- 第 14 条第（一）项特定性原则适用事实。
`daysWithoutLeaving` 为自引渡罪行诉讼终结、服刑期满或者提前释放之日（记为第 0 日）起至核查日止，
被引渡人持续未离开请求国的相对整日差 `d = 核查日 - 事件日`（自然数；`d = 0` 表示事件当日，
`d = 30` 表示事件后第 30 个相对日）。 -/
@[legal_model] structure SpecialtyFacts where
  isPreExtraditionUngrantedOrReextradition : FactStatus
  prcConsented : FactStatus
  eventCompleted : FactStatus
  daysWithoutLeaving : Option Nat
  voluntarilyReturned : FactStatus

/-- 第 14 条第（一）项特定性保护状态的两种计日候选口径输出：
- `includeStartDay`：计入首日（`d = 0` 计作第 1 日；等价于满 30 个完整日即届满），
  `d ≤ 29` 仍在三十日宽限期内，`30 ≤ d`（即 `29 < d`）触发滞留例外并解除特定性保护；
- `excludeStartDay`：不含首日的相对日序口径（`d = 0` 不计入），
  `d ≤ 30` 仍在三十日宽限期内，`30 < d`（即 `31 ≤ d`）触发滞留例外并解除特定性保护。 -/
@[legal_model] structure Art14SpecialtyReadings where
  includeStartDay : FactStatus
  excludeStartDay : FactStatus
  deriving DecidableEq, Repr

/-- 第 14 条第（一）项特定性原则保护状态判定（并列两种计日候选口径）。
在任一口径下，返回 `established` 表示受特定性原则保护（不得追诉未准予犯罪或再引渡第三国），
任一法定例外成立时保护解除（`negated`）；因《引渡法》未明文规定起算当日是否计入，
本模型同时输出计入首日（`includeStartDay`）与不含首日相对日序（`excludeStartDay`）两种读法，
不自行判定法定计日。 -/
@[legal_model] def specialtyProtectionActive :
    LegalModel (SpecialtyFacts → Art14SpecialtyReadings) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 14 "1"
       "请求国请求引渡，应当作出如下保证："
     supporting := [
       ⟨specialtyExceptions.reading.source, .relatedProvision, "第14条第1项特定性保证及三项例外。"⟩,
       ⟨.inEdition ⟨"cn_09_006", "2000-12-28"⟩ 14 "1.2"
         "（二）请求国提出请求后撤销、放弃引渡请求，或者提出引渡请求错误的，由请求国承担因请求引渡对被请求引渡人造成损害的责任。", .relatedProvision,
         "第14条第2项损害赔偿责任保证。"⟩]
     methods := [.literal, .systematic]
     conclusion := "对引渡前未准予犯罪或再引渡第三国，除经中国同意、诉讼终结/服刑期满/提前释放后在三十日离境宽限期外未离开或离开后自愿返回外，特定性限制持续有效；针对三十日起算当日是否计入，并列计入首日（30 ≤ d 触发例外并解除保护）与不含首日相对日序（30 < d 触发例外并解除保护）两种口径。"
     scopeNote := "d 为相对整日差（d = 核查日 - 事件日）：includeStartDay 以 d ≤ 29 为期内、30 ≤ d（29 < d）触发滞留例外并解除保护；excludeStartDay 以 d ≤ 30 为期内、30 < d（31 ≤ d）触发滞留例外并解除保护。本函数不判定法定计日或节假日顺延。"
     assumptions := ["相对整日差 d = 核查日 - 事件日；起算当日是否计入的两项计日候选均保持 unverified 并列登记，不推定法定计日规则。"]
     externalFacts := ["是否属引渡前未准予犯罪或再引渡、中国是否同意、事件是否终结、相对未离境整日差 d 及是否自愿返回。"] },
   fun f =>
     let eval (exceeded : Nat → Bool) : FactStatus :=
       let stayedBeyond30 := match f.eventCompleted, f.daysWithoutLeaving with
         | .established, some d => FactStatus.ofBool (exceeded d)
         | .negated, _ => .negated
         | _, _ => .undetermined
       let lifted := f.prcConsented.or (stayedBeyond30.or f.voluntarilyReturned)
       f.isPreExtraditionUngrantedOrReextradition.and lifted.not
     { includeStartDay := eval (fun d => decide (29 < d))
       excludeStartDay := eval (fun d => decide (30 < d)) }⟩

@[legal_model] def art14IncludeStartDayCandidate :
    Interpretation.Candidate SpecialtyFacts where
  id := "extradition.art14.stay30.include-start-day"
  provisionId := "cn_09_006:2000-12-28:14.1.1"
  methods := [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国引渡法》第14条第1项（计入首日/满30日即触发滞留例外口径）"
    effectiveDate := some 20001228
    scopeNote := "候选解释：将触发事件当日（d = 0）计入三十日（等价于满 30 个完整日未离开即届满），d ≤ 29 仍在宽限期内、30 ≤ d 解除特定性保护；法定计日口径待法学复核。" }
  status := .unverified
  applies := fun f =>
    f.isPreExtraditionUngrantedOrReextradition = .established ∧
    f.eventCompleted = .established ∧
    f.daysWithoutLeaving.isSome = true
  holds := fun f => (specialtyProtectionActive.expected f).includeStartDay = .established

@[legal_model] def art14ExcludeStartDayCandidate :
    Interpretation.Candidate SpecialtyFacts where
  id := "extradition.art14.stay30.exclude-start-day"
  provisionId := "cn_09_006:2000-12-28:14.1.1"
  methods := [.systematic]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "《中华人民共和国引渡法》第14条第1项（不含首日之相对日序口径）"
    effectiveDate := some 20001228
    scopeNote := "候选解释：参照不含首日的相对日序计期（d = 0 不计入），d ≤ 30 仍在宽限期内、30 < d（即 31 ≤ d）方解除特定性保护；法定计日口径待法学复核。" }
  status := .unverified
  applies := fun f =>
    f.isPreExtraditionUngrantedOrReextradition = .established ∧
    f.eventCompleted = .established ∧
    f.daysWithoutLeaving.isSome = true
  holds := fun f => (specialtyProtectionActive.expected f).excludeStartDay = .established

@[legal_model] structure Art14DayCountCandidateSet where
  candidates : List (Interpretation.Candidate SpecialtyFacts)

@[legal_model] def art14DayCountCandidates : LegalModel Art14DayCountCandidateSet :=
  ⟨{ source := specialtyExceptions.reading.source
     supporting := [
       ⟨specialtyProtectionActive.reading.source, .relatedProvision,
         "第14条引导语要求请求国作出特定性保证。"⟩]
     methods := [.literal, .systematic]
     conclusion := "《引渡法》未明文规定第14条第（一）项三十日离境宽限期是否计入起算当日，并列计入首日（30 ≤ d 解除保护）与不含首日相对日序（30 < d 解除保护）两项未核验候选读法，二者在 d = 30 处直接分歧。"
     scopeNote := "两项候选解释均保持 unverified，不判定法定计日或节假日顺延，交法学复核裁断。"
     externalFacts := ["是否属引渡前未准予犯罪或再引渡、中国是否同意、事件是否终结、相对未离境整日差 d 及是否自愿返回。"] },
   ⟨[art14IncludeStartDayCandidate, art14ExcludeStartDayCandidate]⟩⟩

/-- 第 14 条请求国应作出的两项强制保证齐备核验。 -/
@[legal_model] def art14AssurancesComplete :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := specialtyProtectionActive.reading.source
     supporting := specialtyProtectionActive.reading.supporting
     methods := [.literal]
     conclusion := "请求国须同时作出第14条第（一）项特定性保证与第（二）项损害赔偿责任保证。"
     scopeNote := "仅核验请求国是否齐备两项法定保证，不替代特定性例外或损害赔偿实体认定。"
     externalFacts := ["请求国是否作出第14条第（一）项特定性保证及第（二）项损害赔偿责任保证。"] },
   fun specialtyAssurance damageLiabilityAssurance =>
     specialtyAssurance.and damageLiabilityAssurance⟩

theorem art14_assurances_iff (s d : FactStatus) :
    art14AssurancesComplete.expected s d = .established ↔
      s = .established ∧ d = .established := by
  simp [art14AssurancesComplete, FactStatus.and_eq_established_iff]

/-- 证成第 14 条第（一）项三十日离境宽限期两种计日候选口径的精确边界与 `d = 30` 处分歧：
1. 计入首日口径（`includeStartDay`）：`d = 29` 保护存续、`d = 30` 保护解除，对任意 `d` 当且仅当 `d ≤ 29` 存续；
2. 不含首日相对日序口径（`excludeStartDay`）：`d = 30` 保护存续、`d = 31` 保护解除，对任意 `d` 当且仅当 `d ≤ 30` 存续；
3. 两项候选解释均保持 `isCurrent = false`（`unverified`），并在 `d = 30` 处构成非空真 `Interpretation.DisagreeOn`。 -/
theorem art14_specialty_30day_boundary (d : Nat) :
    let mk := fun days =>
      ({ isPreExtraditionUngrantedOrReextradition := .established
         prcConsented := .negated
         eventCompleted := .established
         daysWithoutLeaving := some days
         voluntarilyReturned := .negated } : SpecialtyFacts)
    (specialtyProtectionActive.expected (mk 29)).includeStartDay = .established ∧
    (specialtyProtectionActive.expected (mk 30)).includeStartDay = .negated ∧
    ((specialtyProtectionActive.expected (mk d)).includeStartDay = .established ↔ d ≤ 29) ∧
    (specialtyProtectionActive.expected (mk 30)).excludeStartDay = .established ∧
    (specialtyProtectionActive.expected (mk 31)).excludeStartDay = .negated ∧
    ((specialtyProtectionActive.expected (mk d)).excludeStartDay = .established ↔ d ≤ 30) ∧
    art14IncludeStartDayCandidate.isCurrent = false ∧
    art14ExcludeStartDayCandidate.isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun f : SpecialtyFacts =>
        f.isPreExtraditionUngrantedOrReextradition = .established ∧
        f.eventCompleted = .established ∧
        f.daysWithoutLeaving.isSome = true)
      art14IncludeStartDayCandidate.holds
      art14ExcludeStartDayCandidate.holds := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, ?_, rfl, rfl, ?_⟩
  · by_cases h : 29 < d
    · have hle : ¬ d ≤ 29 := by omega
      simp [specialtyProtectionActive, h, hle, FactStatus.ofBool, FactStatus.or, FactStatus.not,
        FactStatus.and]
    · have hle : d ≤ 29 := by omega
      simp [specialtyProtectionActive, h, hle, FactStatus.ofBool, FactStatus.or, FactStatus.not,
        FactStatus.and]
  · by_cases h : 30 < d
    · have hle : ¬ d ≤ 30 := by omega
      simp [specialtyProtectionActive, h, hle, FactStatus.ofBool, FactStatus.or, FactStatus.not,
        FactStatus.and]
    · have hle : d ≤ 30 := by omega
      simp [specialtyProtectionActive, h, hle, FactStatus.ofBool, FactStatus.or, FactStatus.not,
        FactStatus.and]
  · refine ⟨⟨.established, .negated, .established, some 30, .negated⟩, ⟨rfl, rfl, rfl⟩,
      Or.inr ⟨rfl, ?_⟩⟩
    simp [art14IncludeStartDayCandidate, specialtyProtectionActive, FactStatus.ofBool,
      FactStatus.or, FactStatus.not, FactStatus.and]

theorem art14_specialty_protection_complete_iff (f : SpecialtyFacts) :
    ((specialtyProtectionActive.expected f).includeStartDay = .established ↔
      f.isPreExtraditionUngrantedOrReextradition = .established ∧
      f.prcConsented = .negated ∧
      (f.eventCompleted = .negated ∨
       (f.eventCompleted = .established ∧ ∃ d, f.daysWithoutLeaving = some d ∧ d ≤ 29)) ∧
      f.voluntarilyReturned = .negated) ∧
    ((specialtyProtectionActive.expected f).excludeStartDay = .established ↔
      f.isPreExtraditionUngrantedOrReextradition = .established ∧
      f.prcConsented = .negated ∧
      (f.eventCompleted = .negated ∨
       (f.eventCompleted = .established ∧ ∃ d, f.daysWithoutLeaving = some d ∧ d ≤ 30)) ∧
      f.voluntarilyReturned = .negated) := by
  constructor
  · cases he : f.eventCompleted with
    | negated =>
      simp [specialtyProtectionActive, he, FactStatus.and_eq_established_iff,
        not_eq_established_iff, FactStatus.or_eq_negated_iff]
    | undetermined =>
      simp [specialtyProtectionActive, he, FactStatus.and_eq_established_iff,
        not_eq_established_iff, FactStatus.or_eq_negated_iff]
    | established =>
      cases hd : f.daysWithoutLeaving with
      | none =>
        simp [specialtyProtectionActive, he, hd, FactStatus.and_eq_established_iff,
          not_eq_established_iff, FactStatus.or_eq_negated_iff]
      | some d =>
        by_cases h : 29 < d
        · have hle : ¬ d ≤ 29 := by omega
          simp [specialtyProtectionActive, he, hd, h, hle, FactStatus.ofBool,
            FactStatus.and_eq_established_iff, not_eq_established_iff, FactStatus.or_eq_negated_iff]
        · have hle : d ≤ 29 := by omega
          simp [specialtyProtectionActive, he, hd, h, hle, FactStatus.ofBool,
            FactStatus.and_eq_established_iff, not_eq_established_iff, FactStatus.or_eq_negated_iff]
  · cases he : f.eventCompleted with
    | negated =>
      simp [specialtyProtectionActive, he, FactStatus.and_eq_established_iff,
        not_eq_established_iff, FactStatus.or_eq_negated_iff]
    | undetermined =>
      simp [specialtyProtectionActive, he, FactStatus.and_eq_established_iff,
        not_eq_established_iff, FactStatus.or_eq_negated_iff]
    | established =>
      cases hd : f.daysWithoutLeaving with
      | none =>
        simp [specialtyProtectionActive, he, hd, FactStatus.and_eq_established_iff,
          not_eq_established_iff, FactStatus.or_eq_negated_iff]
      | some d =>
        by_cases h : 30 < d
        · have hle : ¬ d ≤ 30 := by omega
          simp [specialtyProtectionActive, he, hd, h, hle, FactStatus.ofBool,
            FactStatus.and_eq_established_iff, not_eq_established_iff, FactStatus.or_eq_negated_iff]
        · have hle : d ≤ 30 := by omega
          simp [specialtyProtectionActive, he, hd, h, hle, FactStatus.ofBool,
            FactStatus.and_eq_established_iff, not_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第 15 条：在没有引渡条约的情况下，请求国应当作出互惠的承诺。 -/
@[legal_model] def reciprocityPromiseCompliance :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_006", "2000-12-28"⟩ 15 "1"
       "在没有引渡条约的情况下，请求国应当作出互惠的承诺。"
     methods := [.literal]
     conclusion := "确认存在引渡条约时无须本条互惠承诺；确认无引渡条约时须作出互惠承诺；条约状态未查明时保持未决。"
     scopeNote := "仅核第15条互惠承诺义务是否满足，不替代条约项下的其他文件要求。"
     externalFacts := ["中请两国是否存在有效引渡条约、请求国是否作出互惠承诺。"] },
   fun hasExtraditionTreaty reciprocityPromised =>
     match hasExtraditionTreaty with
     | .established => .established
     | .negated => reciprocityPromised
     | .undetermined => .undetermined⟩

theorem art15_reciprocity_iff (treaty promised : FactStatus) :
    reciprocityPromiseCompliance.expected treaty promised = .established ↔
      treaty = .established ∨ (treaty = .negated ∧ promised = .established) := by
  cases treaty <;> cases promised <;> decide

-- 回归检验：覆盖关键边界与未决保真。
example :
    selectLiaisonRoute.expected .established = some .treatyDesignatedOrgan ∧
    selectLiaisonRoute.expected .negated = some .ministryOfForeignAffairsDiplomatic ∧
    selectLiaisonRoute.expected .undetermined = none ∧
    reciprocityPromiseCompliance.expected .negated .negated = .negated ∧
    reciprocityPromiseCompliance.expected .established .negated = .established := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art2_scope_negated_iff (f : ExtraditionScopeFacts) :
    governedByExtraditionLaw.expected f = .negated ↔
      f.involvesPrc = .negated ∨
      f.involvesForeignState = .negated ∨
      f.isExtraditionActivity = .negated := by
  simp [governedByExtraditionLaw, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art3_principles_negated_iff (f : CooperationPrincipleFacts) :
    ((cooperationPrinciples.expected f).1 = .negated ↔
      f.equalityAndReciprocity = .negated ∨
      f.harmsSovereignty = .established ∨
      f.harmsSecurity = .established ∨
      f.harmsSocialPublicInterest = .established) ∧
    ((cooperationPrinciples.expected f).2 = .negated ↔
      f.harmsSovereignty = .negated ∧
      f.harmsSecurity = .negated ∧
      f.harmsSocialPublicInterest = .negated) := by
  simp [cooperationPrinciples, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art5_coercive_measures_negated_iff (handlingCase : FactStatus) (m : ExtraditionCoerciveMeasure) :
    coerciveMeasurePermitted.expected handlingCase m = .negated ↔
      handlingCase = .negated := by
  cases m <;> cases handlingCase <;> decide

theorem art5_coercive_measures_tristate_eq (handlingCase : FactStatus) (m : ExtraditionCoerciveMeasure) :
    coerciveMeasurePermitted.expected handlingCase m = handlingCase := by
  cases m <;> cases handlingCase <;> rfl

theorem art6_treaty_qualification_negated_iff (f : TreatyQualificationFacts) :
    qualifiesAsExtraditionTreaty.expected f = .negated ↔
      (f.concludedByPrcAndForeign = .negated ∧ f.jointlyAccededByPrcAndForeign = .negated) ∨
      (f.dedicatedExtraditionTreaty = .negated ∧ f.otherTreatyWithExtraditionClause = .negated) := by
  simp [qualifiesAsExtraditionTreaty, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art10_submitted_to_mfa_negated_iff (a : FactStatus) :
    submittedToMfa.expected a = .negated ↔ a = .negated := by
  rfl

theorem art11_request_letter_negated_iff (f : RequestLetterFacts) :
    requestLetterComplete.expected f = .negated ↔
      f.writtenRequestIssued = .negated ∨
      ∃ i : RequestLetterItem, f.hasItem i = .negated := by
  simp only [requestLetterComplete, requestLetterItems, List.map, FactStatus.all,
    FactStatus.and_eq_negated_iff, reduceCtorEq, or_false]
  constructor
  · intro h
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨.requestingOrganName, h⟩
    · exact Or.inr ⟨.personIdentityAndLocation, h⟩
    · exact Or.inr ⟨.crimeFacts, h⟩
    · exact Or.inr ⟨.legalProvisionsOnConvictionSentencingLimitation, h⟩
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inl h
    · cases i <;> simp [hi]

theorem art12_accompanying_materials_negated_iff (f : AccompanyingMaterialsFacts) :
    accompanyingMaterialsComplete.expected f = .negated ↔
      (f.purpose = some .prosecution ∧ f.arrestWarrantOrEquivalentCopy = .negated) ∨
      (f.purpose = some .sentenceEnforcement ∧
        (f.effectiveJudgmentOrRulingCopy = .negated ∨
         (f.partiallyServed = .established ∧ f.servedTermCertificate = .negated))) ∨
      f.necessaryCrimeEvidence = .negated ∨
      (f.possessesIdMaterials = .established ∧ f.providedIdMaterials = .negated) := by
  rcases f with ⟨purpose, warrant, judgment, part, cert, evid, hasId, provId⟩
  cases purpose with
  | none =>
    cases hasId <;>
      simp [accompanyingMaterialsComplete, FactStatus.all, FactStatus.and_eq_negated_iff]
  | some p =>
    cases p <;> cases part <;> cases hasId <;>
      simp [accompanyingMaterialsComplete, FactStatus.all, FactStatus.and_eq_negated_iff, or_assoc]

theorem art13_formal_authentication_negated_iff (f : FormalAuthenticationFacts) :
    formalAuthenticationValid.expected f = .negated ↔
      (f.signedByCompetentOrgan = .negated ∧ f.sealedByCompetentOrgan = .negated) ∨
      (f.hasChineseTranslation = .negated ∧ f.hasMfaApprovedOtherTranslation = .negated) := by
  simp [formalAuthenticationValid, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art14_assurances_negated_iff (s d : FactStatus) :
    art14AssurancesComplete.expected s d = .negated ↔
      s = .negated ∨ d = .negated := by
  simp [art14AssurancesComplete, FactStatus.and_eq_negated_iff]

theorem art14_specialty_protection_negated_iff (f : SpecialtyFacts) :
    ((specialtyProtectionActive.expected f).includeStartDay = .negated ↔
      f.isPreExtraditionUngrantedOrReextradition = .negated ∨
      f.prcConsented = .established ∨
      (f.eventCompleted = .established ∧ ∃ d, f.daysWithoutLeaving = some d ∧ 29 < d) ∨
      f.voluntarilyReturned = .established) ∧
    ((specialtyProtectionActive.expected f).excludeStartDay = .negated ↔
      f.isPreExtraditionUngrantedOrReextradition = .negated ∨
      f.prcConsented = .established ∨
      (f.eventCompleted = .established ∧ ∃ d, f.daysWithoutLeaving = some d ∧ 30 < d) ∨
      f.voluntarilyReturned = .established) := by
  rcases f with ⟨pre, cons, ev, days, ret⟩
  cases ev <;> cases days with
  | none =>
    simp [specialtyProtectionActive, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
      FactStatus.or_eq_established_iff]
  | some d =>
    simp [specialtyProtectionActive, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
      FactStatus.or_eq_established_iff, FactStatus.ofBool_eq_established_iff]

theorem art15_reciprocity_negated_iff (treaty promised : FactStatus) :
    reciprocityPromiseCompliance.expected treaty promised = .negated ↔
      treaty = .negated ∧ promised = .negated := by
  cases treaty <;> cases promised <;> decide

end CnLaw.Semantics.Procedural.ExtraditionAndIntlCriminalAssistance.ExtraditionGeneralAndFiling
