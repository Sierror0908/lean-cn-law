import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 可靠电子签名、失密应对与认证损失

《中华人民共和国电子签名法》2019年4月23日第二次修正并施行。
第13至15、20、27、28条。工业和信息化部公布文本
https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_4ed0e4a46946479c90a9e0f2c76a11ef.html

限已核实本法相关规定适用的民事活动。核对特定签名及制作数据，每次只问一个请求人
就一项损失的一条请求路径。否定该路径不能推出文书无效或其他责任均不存在。
-/
namespace CnLaw.Semantics.ElectronicSignature.Reliability
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的真值表，独立于签名事实"]
private theorem eitherEstablished (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定与输入为否的对应关系"]
private theorem negative (a : FactStatus) : a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 第13条第1款。第4项分查内容和形式，两者均须能发现签署后任何改动。 -/
@[legal_model] def statutory (exclusive soleControl signatureChange
    contentChange formChange : FactStatus) : FactStatus :=
  exclusive.and (soleControl.and (signatureChange.and (contentChange.and formChange)))

@[legal_model] def statutoryRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_019", "2019-04-23", 13, "1"⟩
                quotation := "电子签名同时符合下列条件的，视为可靠的电子签名：\n（一）电子签名制作数据用于电子签名时，属于电子签名人专有；\n（二）签署时电子签名制作数据仅由电子签名人控制；\n（三）签署后对电子签名的任何改动能够被发现；\n（四）签署后对数据电文内容和形式的任何改动能够被发现。" }
    methods := [.literal]
    conclusion := "同时满足四项才命中本款视为可靠路径。第四项分查内容与形式。"
    scopeNote := "只查技术及控制条件，不从改动未发生推定具备检测能力。"
    externalFacts := ["使用时专有、签署时仅由签名人控制、签署后签名本身及电文内容与形式的任意改动可被发现。"] }
  statutory

theorem statutory_iff (x c s d f : FactStatus) :
    statutory x c s d f = .established ↔ x = .established ∧ c = .established ∧
      s = .established ∧ d = .established ∧ f = .established := by
  simp only [statutory, FactStatus.and_eq_established_iff]

theorem form_matters (f : FactStatus) :
    statutory .established .established .established .established f = f := by
  cases f <;> decide

/-- 第13条第2款。另查按约定选择使用的路径。 -/
@[legal_model] def agreedUse (agreedCriteria criteriaMet : FactStatus) : FactStatus :=
  agreedCriteria.and criteriaMet

@[legal_model] def agreementRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_019", "2019-04-23", 13, "2"⟩
                quotation := "当事人也可以选择使用符合其约定的可靠条件的电子签名。" }
    methods := [.literal]
    conclusion := "有适用的约定可靠条件且该电子签名符合约定时，可依本款选择使用。"
    scopeNote := "不把仅约定使用电子签名视为已经约定可靠条件，不裁断本款与第14条衔接的全部情形。"
    externalFacts := ["适用的可靠条件约定及本签名对约定的满足情况。"] }
  agreedUse

theorem agreed_use_iff (a m : FactStatus) :
    agreedUse a m = .established ↔ a = .established ∧ m = .established :=
  FactStatus.and_eq_established_iff a m

/-- 第14条。一般的等效前提由外部核定。可由第13条第1款证成可靠，
也可由外部另行确认可靠。仅符合约定本身不在这里自动解决后一问题。 -/
@[legal_model] def equivalence (x c s d f otherReliabilityBasis : FactStatus) : FactStatus :=
  (statutory x c s d f).or otherReliabilityBasis

@[legal_model] def equivalenceRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_019", "2019-04-23", 14, "1"⟩
                quotation := "可靠的电子签名与手写签名或者盖章具有同等的法律效力。" }
    methods := [.literal, .systematic]
    supporting := [⟨statutoryRule.reading.source, .relatedProvision, "第13条第1款提供可靠性的法定认定途径。"⟩,
      ⟨agreementRule.reading.source, .relatedProvision, "按约定选择使用与能否据此等效分开核实。"⟩]
    conclusion := "命中法定可靠路径或有其他已确认的可靠性依据，可得与手写签名或者盖章同等的法律效力。"
    scopeNote := "在第14条适用范围内，不确认电子文书内容的效力。"
    externalFacts := ["其他可靠依据是否足够，特别是仅满足约定时对当事人及第三人的作用范围。有争议则待核。"] }
  equivalence

theorem equivalence_iff (x c s d f r : FactStatus) :
    equivalence x c s d f r = .established ↔
      statutory x c s d f = .established ∨ r = .established :=
  eitherEstablished _ _

theorem statutory_suffices (r : FactStatus) :
    equivalence .established .established .established .established .established r =
      .established := by cases r <;> decide

theorem agreement_and_pending_basis :
    agreedUse .established .established = .established ∧
    equivalence .established .established .established .established .negated .undetermined =
      .undetermined := by decide

/-- 第15条第二句。两种知悉事实择一，分查及时告知有关各方、终止使用的履行缺口。 -/
@[legal_model] def responseGaps (knownLoss knownPossibleLoss timelyNotice stopped : FactStatus) :
    FactStatus × FactStatus :=
  let aware := knownLoss.or knownPossibleLoss
  (aware.and timelyNotice.not, aware.and stopped.not)

@[legal_model] def responseRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_019", "2019-04-23", 15, "1"⟩
                quotation := "电子签名人应当妥善保管电子签名制作数据。电子签名人知悉电子签名制作数据已经失密或者可能已经失密时，应当及时告知有关各方，并终止使用该电子签名制作数据。" }
    methods := [.literal]
    conclusion := "知悉可能已经失密即触发两项义务。履行其中一项不消除另一项的缺口。"
    scopeNote := "限第二句，妥善保管义务独立。只核对未履行，不从任一缺口推断赔偿。"
    externalFacts := ["签名人是否知悉已经或可能已经失密、是否及时告知有关各方、是否终止使用同一制作数据。"] }
  responseGaps

theorem gaps_iff (k p n t : FactStatus) :
    let aware := k = .established ∨ p = .established
    ((responseGaps k p n t).1 = .established ↔ aware ∧ n = .negated) ∧
    ((responseGaps k p n t).2 = .established ↔ aware ∧ t = .negated) := by
  simp only [responseGaps, FactStatus.and_eq_established_iff, eitherEstablished, negative, and_self]

theorem possible_loss_notice_only (k : FactStatus) :
    responseGaps k .established .established .negated = (.negated, .established) := by
  cases k <;> decide

example : responseGaps .undetermined .undetermined .negated .established =
    (.undetermined, .negated) ∧
    responseGaps .established .undetermined .negated .established =
    (.established, .negated) := by decide

/-- 第20条第1款。签名人申请证书时核对该次提交的信息是否存在缺陷。 -/
@[legal_model] def informationGap (applied truthful complete accurate : FactStatus) : FactStatus :=
  applied.and (truthful.not.or (complete.not.or accurate.not))

@[legal_model] def informationRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_019", "2019-04-23", 20, "1"⟩
                quotation := "电子签名人向电子认证服务提供者申请电子签名认证证书，应当提供真实、完整和准确的信息。" }
    methods := [.literal]
    conclusion := "签名人向电子认证服务提供者申请证书时，信息不真实、不完整或不准确任一即有缺口。"
    scopeNote := "只查签名人申请信息，不查服务提供者的审查义务。"
    externalFacts := ["申请事实及提交信息的真实性、完整性和准确性。"] }
  informationGap

theorem gap_iff (a t c p : FactStatus) :
    informationGap a t c p = .established ↔
      a = .established ∧ (t = .negated ∨ c = .negated ∨ p = .negated) := by
  simp only [informationGap, FactStatus.and_eq_established_iff, eitherEstablished, negative]

theorem missing_information (t p : FactStatus) :
    informationGap .established t .negated p = .established := by
  cases t <;> cases p <;> decide

/-- 第27条申请信息路径。损失必须由上面这一信息缺陷造成。
请求人为本次签名的依赖方或电子认证服务提供者。 -/
@[legal_model] def signerLiability (a t c p relyingParty provider causedLoss : FactStatus) :
    FactStatus :=
  (informationGap a t c p).and ((relyingParty.or provider).and causedLoss)

@[legal_model] def signerRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_019", "2019-04-23", 27, "1"⟩
                quotation := "电子签名人知悉电子签名制作数据已经失密或者可能已经失密未及时告知有关各方、并终止使用电子签名制作数据，未向电子认证服务提供者提供真实、完整和准确的信息，或者有其他过错，给电子签名依赖方、电子认证服务提供者造成损失的，承担赔偿责任。" }
    methods := [.literal, .systematic]
    supporting := [⟨informationRule.reading.source, .relatedProvision, "仅查申请认证证书时的信息义务。"⟩]
    conclusion := "本次申请信息缺陷给依赖方或认证服务提供者造成损失时，签名人负本条赔偿责任。"
    scopeNote := "按两类受损人可分别主张理解。失密处置和其他过错路径未建模，尤其不裁断首段未字的支配范围。"
    externalFacts := ["本次申请信息缺陷、请求人身份、损失及其与该缺陷的因果关系。"] }
  signerLiability

theorem signer_iff (a t c p r v l : FactStatus) :
    signerLiability a t c p r v l = .established ↔
      informationGap a t c p = .established ∧
      (r = .established ∨ v = .established) ∧ l = .established := by
  simp only [signerLiability, FactStatus.and_eq_established_iff, eitherEstablished]

theorem unrelated_loss (a t c p r v : FactStatus) :
    signerLiability a t c p r v .negated = .negated := by
  unfold signerLiability
  generalize informationGap a t c p = g
  generalize r.or v = f
  cases g <;> cases f <;> decide

example : signerLiability .established .established .negated .established
    .negated .established .undetermined = .undetermined := by decide

/-- 第28条。最后一项核对提供者能否证明自己无过错。举证评价尚未形成时保留待核。 -/
@[legal_model] def providerLiability
    (signer relyingParty lossFromReliance provesNoFault : FactStatus) : FactStatus :=
  (signer.or relyingParty).and (lossFromReliance.and provesNoFault.not)

@[legal_model] def providerRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_019", "2019-04-23", 28, "1"⟩
                quotation := "电子签名人或者电子签名依赖方因依据电子认证服务提供者提供的电子签名认证服务从事民事活动遭受损失，电子认证服务提供者不能证明自己无过错的，承担赔偿责任。" }
    methods := [.literal]
    conclusion := "签名人或依赖方因依据该认证服务从事民事活动而受损，提供者不能证明无过错时承担赔偿责任。"
    scopeNote := "不把尚未形成举证评价等同于已经不能证明。不计算赔偿额。"
    externalFacts := ["受损者身份、基于本次服务从事民事活动所致损失、提供者就自身无过错的证明结果。"] }
  providerLiability

theorem provider_iff (s r l p : FactStatus) :
    providerLiability s r l p = .established ↔
      (s = .established ∨ r = .established) ∧ l = .established ∧ p = .negated := by
  simp only [providerLiability, FactStatus.and_eq_established_iff, eitherEstablished, negative]

theorem proof_changes_result (r : FactStatus) :
    providerLiability .established r .established .undetermined = .undetermined ∧
    providerLiability .established r .established .negated = .established ∧
    providerLiability .established r .established .established = .negated := by
  cases r <;> decide

/-! ## NormVerify 逐条逐款结构化对照投影（第 13、14、15、20、27、28 条） -/

/-- 第 20 条第 2 款：电子认证服务提供者收到申请后应当查验申请人身份并审查有关材料。 -/
@[legal_model] def providerVerification : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_019", "2019-04-23", 20, "2"⟩,
     "电子认证服务提供者收到电子签名认证证书申请后，应当对申请人的身份进行查验，并对有关材料进行审查。"⟩
    "收到证书申请后，电子认证服务提供者须同时查验申请人身份并审查有关材料。"
    "限第 20 条第 2 款认证服务提供者审查义务，不推断证书签发结果。"
    (fun received identityChecked materialsReviewed =>
      match received with
      | .established => identityChecked.and materialsReviewed
      | .negated => .negated
      | .undetermined => .undetermined)
    (externalFacts := ["是否收到证书申请、是否查验申请人身份、是否审查有关材料。"])

/-- 第 13 条第 1 款四项可靠电子签名法定条件。 -/
@[legal_model, legal_non_action] inductive ReliabilityCondition where
  | exclusive | soleControl | signatureChangeDetectable | messageChangeDetectable
  deriving DecidableEq

@[legal_model] def art13p1Conditions : LegalModel (List ReliabilityCondition) :=
  statutoryRule.withExpected
    [.exclusive, .soleControl, .signatureChangeDetectable, .messageChangeDetectable]
    (conclusion := "第 13 条第 1 款四项法定可靠条件。")
    (scopeNote := "与 statutoryRule 对应，逐项映射第 13 条第 1 款（一）至（四）项。")

@[legal_model] def art13p1ConditionsMapping : LegalModel.EnumerationMapping art13p1Conditions :=
  art13p1Conditions.mapAtoms [
    ("电子签名制作数据用于电子签名时，属于电子签名人专有", .exclusive),
    ("签署时电子签名制作数据仅由电子签名人控制", .soleControl),
    ("签署后对电子签名的任何改动能够被发现", .signatureChangeDetectable),
    ("签署后对数据电文内容和形式的任何改动能够被发现", .messageChangeDetectable)
  ]

/-- 《电子签名法》第 13、14、15、20、27、28 条逐款对照条款标记。 -/
@[legal_model, legal_non_action] inductive ReliabilityNormClause where
  | art13p1Intro
  | art13p2Agreement
  | art14Equivalence
  | art15Safekeeping
  | art15LossResponse
  | art20p1ApplicantInfo
  | art20p2ProviderReview
  | art27SignerLiability
  | art28ProviderLiability
  deriving DecidableEq

@[legal_model] def art13p1IntroClause : LegalModel (List ReliabilityNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_019", "2019-04-23", 13, "1"⟩,
     "电子签名同时符合下列条件的，视为可靠的电子签名："⟩
    "第 13 条第 1 款统领句：同时符合四项条件的电子签名视为可靠的电子签名。"
    "对照第 13 条第 1 款统领句，四项条件明细见 art13p1ConditionsMapping。"
    [.art13p1Intro]

@[legal_model] def art13p1IntroMapping : LegalModel.EnumerationMapping art13p1IntroClause :=
  art13p1IntroClause.mapSingleExplicit "电子签名同时符合下列条件的，视为可靠的电子签名" [.art13p1Intro]

@[norm_projection] def art13p1IntroProjection : LegalModel.EnumerationProjection art13p1IntroClause :=
  art13p1IntroMapping.statement .composition "电子签名"
    (decode := art13p1IntroMapping.decodeExact
      "同时符合四项条件的电子签名视为可靠的电子签名"
      "电子签名同时符合下列条件的，视为可靠的电子签名")
    (prerequisites := [
      "电子签名制作数据用于电子签名时属于电子签名人专有",
      "签署时电子签名制作数据仅由电子签名人控制",
      "签署后对电子签名的任何改动能够被发现",
      "签署后对数据电文内容和形式的任何改动能够被发现"
    ])

@[legal_model] def art13p2Clause : LegalModel (List ReliabilityNormClause) :=
  agreementRule.withExpected [.art13p2Agreement]
    (conclusion := "第 13 条第 2 款：当事人也可选择使用符合其约定可靠条件的电子签名。")
    (scopeNote := "对照第 13 条第 2 款全文，实体判断见 agreementRule。")

@[legal_model] def art13p2Mapping : LegalModel.EnumerationMapping art13p2Clause :=
  art13p2Clause.mapSingleExplicit "当事人也可以选择使用符合其约定的可靠条件的电子签名" [.art13p2Agreement]

@[norm_projection] def art13p2Projection : LegalModel.EnumerationProjection art13p2Clause :=
  art13p2Mapping.statement .permission "当事人"
    (decode := art13p2Mapping.decodeWrapped "当事人也可以")

@[legal_model] def art14Clause : LegalModel (List ReliabilityNormClause) :=
  equivalenceRule.withExpected [.art14Equivalence]
    (conclusion := "第 14 条：可靠的电子签名与手写签名或者盖章具有同等的法律效力。")
    (scopeNote := "对照第 14 条全文，实体判断见 equivalenceRule。")

@[legal_model] def art14Mapping : LegalModel.EnumerationMapping art14Clause :=
  art14Clause.mapSingleExplicit "可靠的电子签名与手写签名或者盖章具有同等的法律效力" [.art14Equivalence]

@[norm_projection] def art14Projection : LegalModel.EnumerationProjection art14Clause :=
  art14Mapping.statement .effect "可靠的电子签名"
    (decode := art14Mapping.decodeWrapped "可靠的电子签名")

@[legal_model] def art15SafekeepingClause : LegalModel (List ReliabilityNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_019", "2019-04-23", 15, "1"⟩,
     "电子签名人应当妥善保管电子签名制作数据。"⟩
    "第 15 条首句：电子签名人应当妥善保管电子签名制作数据。"
    "对照第 15 条首句，与次句失密应对义务并列。"
    [.art15Safekeeping]

@[legal_model] def art15SafekeepingMapping : LegalModel.EnumerationMapping art15SafekeepingClause :=
  art15SafekeepingClause.mapSingleExplicit "电子签名人应当妥善保管电子签名制作数据" [.art15Safekeeping]

@[norm_projection] def art15SafekeepingProjection : LegalModel.EnumerationProjection art15SafekeepingClause :=
  art15SafekeepingMapping.statement .duty "电子签名人"
    (decode := art15SafekeepingMapping.decodeWrapped "电子签名人应当")

@[legal_model] def art15LossClause : LegalModel (List ReliabilityNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_019", "2019-04-23", 15, "1"⟩,
     "电子签名人知悉电子签名制作数据已经失密或者可能已经失密时，应当及时告知有关各方，并终止使用该电子签名制作数据。"⟩
    "第 15 条次句：知悉已经或可能失密时应当及时告知有关各方并终止使用。"
    "对照第 15 条次句，实体判断见 responseRule。"
    [.art15LossResponse]

@[legal_model] def art15LossMapping : LegalModel.EnumerationMapping art15LossClause :=
  art15LossClause.mapSingleExplicit
    "电子签名人知悉电子签名制作数据已经失密或者可能已经失密时，应当及时告知有关各方，并终止使用该电子签名制作数据"
    [.art15LossResponse]

@[norm_projection] def art15LossProjection : LegalModel.EnumerationProjection art15LossClause :=
  art15LossMapping.statement .duty "电子签名人"
    (decode := art15LossMapping.decodeWrapped
      "电子签名人知悉电子签名制作数据已经失密或者可能已经失密时，应当")
    (prerequisites := ["知悉电子签名制作数据已经失密或者可能已经失密"])
    (proceduralTiming := some "知悉时")

@[legal_model] def art20p1Clause : LegalModel (List ReliabilityNormClause) :=
  informationRule.withExpected [.art20p1ApplicantInfo]
    (conclusion := "第 20 条第 1 款：申请电子签名认证证书应当提供真实、完整和准确的信息。")
    (scopeNote := "对照第 20 条第 1 款全文，实体判断见 informationRule。")

@[legal_model] def art20p1Mapping : LegalModel.EnumerationMapping art20p1Clause :=
  art20p1Clause.mapSingleExplicit
    "电子签名人向电子认证服务提供者申请电子签名认证证书，应当提供真实、完整和准确的信息"
    [.art20p1ApplicantInfo]

@[norm_projection] def art20p1Projection : LegalModel.EnumerationProjection art20p1Clause :=
  art20p1Mapping.statement .duty "电子签名人"
    (decode := art20p1Mapping.decodeWrapped
      "电子签名人向电子认证服务提供者申请电子签名认证证书，应当")
    (prerequisites := ["向电子认证服务提供者申请电子签名认证证书"])

@[legal_model] def art20p2Clause : LegalModel (List ReliabilityNormClause) :=
  providerVerification.withExpected [.art20p2ProviderReview]
    (conclusion := "第 20 条第 2 款：电子认证服务提供者收到申请后查验身份并审查材料。")
    (scopeNote := "对照第 20 条第 2 款全文，实体判断见 providerVerification。")

@[legal_model] def art20p2Mapping : LegalModel.EnumerationMapping art20p2Clause :=
  art20p2Clause.mapSingleExplicit
    "电子认证服务提供者收到电子签名认证证书申请后，应当对申请人的身份进行查验，并对有关材料进行审查"
    [.art20p2ProviderReview]

@[norm_projection] def art20p2Projection : LegalModel.EnumerationProjection art20p2Clause :=
  art20p2Mapping.statement .duty "电子认证服务提供者"
    (decode := art20p2Mapping.decodeWrapped
      "电子认证服务提供者收到电子签名认证证书申请后，应当")
    (prerequisites := ["收到电子签名认证证书申请后"])

@[legal_model] def art27Clause : LegalModel (List ReliabilityNormClause) :=
  signerRule.withExpected [.art27SignerLiability]
    (conclusion := "第 27 条：电子签名人未尽义务或有其他过错造成损失的承担赔偿责任。")
    (scopeNote := "对照第 27 条全文，申请信息缺陷路径见 signerRule。")

@[legal_model] def art27Mapping : LegalModel.EnumerationMapping art27Clause :=
  art27Clause.mapSingleExplicit
    "电子签名人知悉电子签名制作数据已经失密或者可能已经失密未及时告知有关各方、并终止使用电子签名制作数据，未向电子认证服务提供者提供真实、完整和准确的信息，或者有其他过错，给电子签名依赖方、电子认证服务提供者造成损失的，承担赔偿责任"
    [.art27SignerLiability]

@[norm_projection] def art27Projection : LegalModel.EnumerationProjection art27Clause :=
  art27Mapping.statement .penalty "电子签名人"
    (decode := art27Mapping.decodeWrapped
      "电子签名人知悉电子签名制作数据已经失密或者可能已经失密未及时告知有关各方、并终止使用电子签名制作数据，未向电子认证服务提供者提供真实、完整和准确的信息，或者有其他过错，给电子签名依赖方、电子认证服务提供者造成损失的，")
    (prerequisites := [
      "知悉电子签名制作数据已经失密或者可能已经失密未及时告知有关各方、并终止使用电子签名制作数据，未向电子认证服务提供者提供真实、完整和准确的信息，或者有其他过错",
      "给电子签名依赖方、电子认证服务提供者造成损失"
    ])

@[legal_model] def art28Clause : LegalModel (List ReliabilityNormClause) :=
  providerRule.withExpected [.art28ProviderLiability]
    (conclusion := "第 28 条：电子认证服务提供者不能证明自己无过错的承担赔偿责任。")
    (scopeNote := "对照第 28 条全文，实体判断见 providerRule。")

@[legal_model] def art28Mapping : LegalModel.EnumerationMapping art28Clause :=
  art28Clause.mapSingleExplicit
    "电子签名人或者电子签名依赖方因依据电子认证服务提供者提供的电子签名认证服务从事民事活动遭受损失，电子认证服务提供者不能证明自己无过错的，承担赔偿责任"
    [.art28ProviderLiability]

@[norm_projection] def art28Projection : LegalModel.EnumerationProjection art28Clause :=
  art28Mapping.statement .penalty "电子认证服务提供者"
    (decode := art28Mapping.decodeWrapped
      "电子签名人或者电子签名依赖方因依据电子认证服务提供者提供的电子签名认证服务从事民事活动遭受损失，电子认证服务提供者不能证明自己无过错的，")
    (prerequisites := [
      "电子签名人或者电子签名依赖方因依据电子认证服务提供者提供的电子签名认证服务从事民事活动遭受损失",
      "电子认证服务提供者不能证明自己无过错"
    ])

end CnLaw.Semantics.ElectronicSignature.Reliability
