import CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-!
# 《中华人民共和国刑事诉讼法》第一编第五章：证据（第 50–65 条）

本模块基于 2018 年 10 月 26 日修正施行的《中华人民共和国刑事诉讼法》（`cn_09_001`）官方原文，
对第一编第五章全部 16 条（第 50 条至第 65 条）进行纯内核三态建模与全称双向性质证明。

## 阅读导航
- 第 50–54 条：八类法定证据明列及查证属实门槛、公诉/自诉举证责任分配、合法取证与严禁刑讯逼供及强迫自证其罪、文书忠实事实真象、行政执法四类实物/数据证据转化与保密及伪造隐匿毁灭追责。
- 第 55–60 条：重证据不轻信口供（孤证不能定案与无口供定案条件）及证据确实充分三要件、非法言词证据绝对排除与瑕疵实物证据可补正排除双层规则、检察调查核实、法庭合法性调查启动与线索材料要求、检察院合法性举证与侦查人员出庭、不能排除非法取证即予排除。
- 第 61–65 条：证人证言双方质证查实规则、作证义务与生理精神缺陷/年幼叠加辨别表达能力不足的证人资格排除、证人及近亲属安全保障与分层追责、重大案件五项专门保护措施、证人作证补助与所在单位不得克扣工资奖金福利禁令。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart1.EvidenceAndWitnesses

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-! ## 第五十条：证据定义、八类法定证据与查证属实门槛 -/

/-- 第五十条第二款明列的八类刑事诉讼证据。 -/
@[legal_model, legal_non_action] inductive Art50EvidenceCategory where
  | physicalEvidence
  | documentaryEvidence
  | witnessTestimony
  | victimStatement
  | suspectOrDefendantStatement
  | appraisalOpinion
  | inspectionAndExperimentRecord
  | audiovisualAndElectronicData
  deriving DecidableEq, Repr

/-- 第五十条第二款：八类法定证据明列模型。 -/
@[legal_model] def art50EvidenceCategoriesModel : LegalModel (List Art50EvidenceCategory) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 50) "2" "证据包括：")
    "第五十条第二款第（一）至（八）项完整列明刑事诉讼八大法定证据种类。"
    "各项均以对应项原文支撑，是否具备定案资格须另满足第三款查证属实要件。"
    [.physicalEvidence, .documentaryEvidence, .witnessTestimony, .victimStatement,
     .suspectOrDefendantStatement, .appraisalOpinion,
     .inspectionAndExperimentRecord, .audiovisualAndElectronicData]
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 50) "2.1" "（一）物证；") "第一项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 50) "2.2" "（二）书证；") "第二项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 50) "2.3" "（三）证人证言；") "第三项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 50) "2.4" "（四）被害人陈述；") "第四项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 50) "2.5" "（五）犯罪嫌疑人、被告人供述和辩解；") "第五项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 50) "2.6" "（六）鉴定意见；") "第六项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 50) "2.7" "（七）勘验、检查、辨认、侦查实验等笔录；") "第七项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 50) "2.8" "（八）视听资料、电子数据。") "第八项"])

/-- 第五十条第二款八类证据词项映射。 -/
@[legal_model] def art50EvidenceCategoriesMapping :
    LegalModel.EnumerationMapping art50EvidenceCategoriesModel :=
  art50EvidenceCategoriesModel.mapAtoms
    [("物证", .physicalEvidence),
     ("书证", .documentaryEvidence),
     ("证人证言", .witnessTestimony),
     ("被害人陈述", .victimStatement),
     ("犯罪嫌疑人、被告人供述和辩解", .suspectOrDefendantStatement),
     ("鉴定意见", .appraisalOpinion),
     ("勘验、检查、辨认、侦查实验等笔录", .inspectionAndExperimentRecord),
     ("视听资料、电子数据", .audiovisualAndElectronicData)]

/-- 第五十条第一、三款：返回（构成证据材料，可作为定案根据）。 -/
@[legal_model] def art50EvidenceAdmissionModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 50) "1" "可以用于证明案件事实的材料，都是证据。")
    "凡可用于证明案件事实的材料均为证据，但必须经过查证属实方能作为定案根据。"
    "两项输出严格区分证据材料属性与定案根据资格。"
    (fun canProveCaseFact verifiedTrue =>
      (canProveCaseFact, canProveCaseFact.and verifiedTrue))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 50) "3" "证据必须经过查证属实，才能作为定案的根据。")
        "第五十条第三款：查证属实方能作为定案根据。"])
    (externalFacts := ["材料是否可用于证明案件事实、是否已经过查证属实。"])

/-- 第五十条：证据属性与定案根据双输出全称充要条件。 -/
theorem art50_evidence_admission_iff (canProve verified : FactStatus) :
    ((art50EvidenceAdmissionModel.expected canProve verified).1 = .established ↔
      canProve = .established) ∧
    ((art50EvidenceAdmissionModel.expected canProve verified).1 = .negated ↔
      canProve = .negated) ∧
    ((art50EvidenceAdmissionModel.expected canProve verified).2 = .established ↔
      canProve = .established ∧ verified = .established) ∧
    ((art50EvidenceAdmissionModel.expected canProve verified).2 = .negated ↔
      canProve = .negated ∨ verified = .negated) := by
  simp [art50EvidenceAdmissionModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第五十一条至第五十四条：举证责任、合法取证、文书忠实与行政证据转化 -/

/-- 第五十一条：举证责任分配。返回（由人民检察院承担有罪举证责任，由自诉人承担有罪举证责任）。 -/
@[legal_model] def art51BurdenOfProofModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 51) "1"
      "公诉案件中被告人有罪的举证责任由人民检察院承担，自诉案件中被告人有罪的举证责任由自诉人承担。")
    "公诉案件被告人有罪举证责任归人民检察院，自诉案件被告人有罪举证责任归自诉人。"
    "两项输出分别对应公诉与自诉案件的有罪举证责任主体。"
    (fun isPublicProsecution isPrivateProsecution =>
      (isPublicProsecution, isPrivateProsecution))
    (externalFacts := ["案件是否属公诉案件、是否属自诉案件。"])

/-- 第五十一条：公诉与自诉举证责任分配双输出全称充要条件。 -/
theorem art51_burden_of_proof_iff (pub priv : FactStatus) :
    ((art51BurdenOfProofModel.expected pub priv).1 = .established ↔ pub = .established) ∧
    ((art51BurdenOfProofModel.expected pub priv).1 = .negated ↔ pub = .negated) ∧
    ((art51BurdenOfProofModel.expected pub priv).2 = .established ↔ priv = .established) ∧
    ((art51BurdenOfProofModel.expected pub priv).2 = .negated ↔ priv = .negated) := by
  simp [art51BurdenOfProofModel, LegalModel.literal]

/-- 第五十二条：依法全面收集证据、严禁非法取证与不得强迫自证其罪输入。 -/
@[legal_model] structure Art52CollectionFacts where
  followsLawfulProcedure : FactStatus
  collectsBothGuiltAndInnocence : FactStatus
  usesTortureOrIllegalMethod : FactStatus
  compelsSelfIncrimination : FactStatus
  guaranteesCitizenEvidenceCondition : FactStatus

/-- 第五十二条：返回（取证程序与反强迫合宪合规，构成非法取证或强迫自证其罪违禁）。 -/
@[legal_model] def art52LawfulCollectionModel :
    LegalModel (Art52CollectionFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 52) "1"
      "审判人员、检察人员、侦查人员必须依照法定程序，收集能够证实犯罪嫌疑人、被告人有罪或者无罪、犯罪情节轻重的各种证据。严禁刑讯逼供和以威胁、引诱、欺骗以及其他非法方法收集证据，不得强迫任何人证实自己有罪。必须保证一切与案件有关或者了解案情的公民，有客观地充分地提供证据的条件，除特殊情况外，可以吸收他们协助调查。")
    "合法取证须同时满足依法定程序、全面收集有罪无罪及罪轻罪重证据、未使用刑讯逼供等非法方法、未强迫任何人自证其罪且保障公民客观充分提供证据条件；使用非法方法或强迫自证其罪任一成立即构成违禁。"
    "第一输出刻画正面合规合取，第二输出独立标记违禁触发。"
    (fun f =>
      let forbidden := f.usesTortureOrIllegalMethod.or f.compelsSelfIncrimination
      (f.followsLawfulProcedure.and
        (f.collectsBothGuiltAndInnocence.and
          (forbidden.not.and f.guaranteesCitizenEvidenceCondition)),
       forbidden))
    (externalFacts := ["是否依法定程序、是否全面收集正反证据、是否使用刑讯逼供/威胁/引诱/欺骗等非法方法、是否强迫自证其罪、是否保障公民客观充分作证条件。"])

/-- 第五十二条：取证合规与非法强迫违禁双输出全称充要条件。 -/
theorem art52_lawful_collection_iff (f : Art52CollectionFacts) :
    ((art52LawfulCollectionModel.expected f).1 = .established ↔
      f.followsLawfulProcedure = .established ∧
      f.collectsBothGuiltAndInnocence = .established ∧
      f.usesTortureOrIllegalMethod = .negated ∧
      f.compelsSelfIncrimination = .negated ∧
      f.guaranteesCitizenEvidenceCondition = .established) ∧
    ((art52LawfulCollectionModel.expected f).1 = .negated ↔
      f.followsLawfulProcedure = .negated ∨
      f.collectsBothGuiltAndInnocence = .negated ∨
      f.usesTortureOrIllegalMethod = .established ∨
      f.compelsSelfIncrimination = .established ∨
      f.guaranteesCitizenEvidenceCondition = .negated) ∧
    ((art52LawfulCollectionModel.expected f).2 = .established ↔
      f.usesTortureOrIllegalMethod = .established ∨
      f.compelsSelfIncrimination = .established) ∧
    ((art52LawfulCollectionModel.expected f).2 = .negated ↔
      f.usesTortureOrIllegalMethod = .negated ∧
      f.compelsSelfIncrimination = .negated) := by
  simp [art52LawfulCollectionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-- 第五十三条：三大核心诉讼文书忠实事实真象及故意隐瞒追责。返回（文书忠实合规，应追究故意隐瞒责任）。 -/
@[legal_model] def art53DocumentTruthfulnessModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 53) "1"
      "公安机关提请批准逮捕书、人民检察院起诉书、人民法院判决书，必须忠实于事实真象。故意隐瞒事实真象的，应当追究责任。")
    "提请批准逮捕书、起诉书、判决书必须忠实于事实真象且无故意隐瞒；故意隐瞒事实真象的应当追究责任。"
    "两项输出区分正面忠实合规与故意隐瞒追责触发。"
    (fun isCoveredDocument faithfulToTruth intentionallyConcealsTruth =>
      (isCoveredDocument.and (faithfulToTruth.and intentionallyConcealsTruth.not),
       isCoveredDocument.and intentionallyConcealsTruth))
    (externalFacts := ["文书是否属提请批准逮捕书/起诉书/判决书、是否忠实于事实真象、是否故意隐瞒事实真象。"])

/-- 第五十三条：核心诉讼文书忠实真象与故意隐瞒追责双输出全称充要条件。 -/
theorem art53_document_truthfulness_iff (doc faithful conceal : FactStatus) :
    ((art53DocumentTruthfulnessModel.expected doc faithful conceal).1 = .established ↔
      doc = .established ∧ faithful = .established ∧ conceal = .negated) ∧
    ((art53DocumentTruthfulnessModel.expected doc faithful conceal).1 = .negated ↔
      doc = .negated ∨ faithful = .negated ∨ conceal = .established) ∧
    ((art53DocumentTruthfulnessModel.expected doc faithful conceal).2 = .established ↔
      doc = .established ∧ conceal = .established) ∧
    ((art53DocumentTruthfulnessModel.expected doc faithful conceal).2 = .negated ↔
      doc = .negated ∨ conceal = .negated) := by
  simp [art53DocumentTruthfulnessModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第五十四条第二款明列的行政执法收集并可在刑事诉讼中使用的四类客观证据材料。 -/
@[legal_model, legal_non_action] inductive Art54AdminEvidenceKind where
  | physicalEvidence
  | documentaryEvidence
  | audiovisualMaterial
  | electronicData
  deriving DecidableEq, Repr

/-- 第五十四条第二款：行政执法可转化刑事证据的四类材料明列模型。 -/
@[legal_model] def art54AdminEvidenceKindsModel : LegalModel (List Art54AdminEvidenceKind) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 54) "2"
      "行政机关在行政执法和查办案件过程中收集的物证、书证、视听资料、电子数据等证据材料，在刑事诉讼中可以作为证据使用。")
    "明确列明行政机关在行政执法和查办案件中收集的物证、书证、视听资料、电子数据四类客观证据材料可在刑事诉讼中作为证据使用。"
    "仅覆盖明列四类客观证据，言词笔录不在此明列清单之内。"
    [.physicalEvidence, .documentaryEvidence, .audiovisualMaterial, .electronicData]

/-- 第五十四条第二款四类行政执法证据词项映射。 -/
@[legal_model] def art54AdminEvidenceKindsMapping :
    LegalModel.EnumerationMapping art54AdminEvidenceKindsModel :=
  art54AdminEvidenceKindsModel.mapAtoms
    [("物证", .physicalEvidence),
     ("书证", .documentaryEvidence),
     ("视听资料", .audiovisualMaterial),
     ("电子数据", .electronicData)]

/-- 第五十四条第一至四款：返回（行政执法证据可在刑诉中使用，应当履行保密义务，伪造隐匿毁灭证据须受法律追究）。 -/
@[legal_model] def art54EvidenceCollectionAndTamperModel :
    LegalModel (FactStatus → (Art54AdminEvidenceKind → FactStatus) → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 54) "1"
      "人民法院、人民检察院和公安机关有权向有关单位和个人收集、调取证据。有关单位和个人应当如实提供证据。")
    "行政机关在行政执法和查办案件中收集的四类明列材料可在刑事诉讼中使用；涉及国家秘密、商业秘密、个人隐私的证据应当保密；无论何方伪造、隐匿或毁灭证据必须受法律追究。"
    "三项输出分别刻画行政证据转化资格、保密义务与妨害证据追责。"
    (fun collectedInAdminEnforcement kindStatus involvesSecretOrPrivacy forgedConcealedOrDestroyed =>
      (collectedInAdminEnforcement.and (anyOf (art54AdminEvidenceKindsModel.expected.map kindStatus)),
       involvesSecretOrPrivacy,
       forgedConcealedOrDestroyed))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 54) "2"
          "行政机关在行政执法和查办案件过程中收集的物证、书证、视听资料、电子数据等证据材料，在刑事诉讼中可以作为证据使用。")
        "第五十四条第二款：行政执法客观证据转化使用。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 54) "3" "对涉及国家秘密、商业秘密、个人隐私的证据，应当保密。")
        "第五十四条第三款：涉密与隐私证据保密义务。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 54) "4" "凡是伪造证据、隐匿证据或者毁灭证据的，无论属于何方，必须受法律追究。")
        "第五十四条第四款：伪造、隐匿、毁灭证据的普遍法律责任。"])
    (externalFacts := ["是否由行政机关在行政执法和查办案件过程中收集、是否属四类明列证据、是否涉及国家秘密/商业秘密/个人隐私、是否存在伪造/隐匿/毁灭证据行为。"])

/-- 第五十四条：行政证据转化、保密义务与篡改证据追责三输出全称充要条件。 -/
theorem art54_evidence_collection_and_tamper_iff (adminColl : FactStatus)
    (k : Art54AdminEvidenceKind → FactStatus) (secret tamper : FactStatus) :
    ((art54EvidenceCollectionAndTamperModel.expected adminColl k secret tamper).1 = .established ↔
      adminColl = .established ∧
      (k .physicalEvidence = .established ∨ k .documentaryEvidence = .established ∨
       k .audiovisualMaterial = .established ∨ k .electronicData = .established)) ∧
    ((art54EvidenceCollectionAndTamperModel.expected adminColl k secret tamper).1 = .negated ↔
      adminColl = .negated ∨
      (k .physicalEvidence = .negated ∧ k .documentaryEvidence = .negated ∧
       k .audiovisualMaterial = .negated ∧ k .electronicData = .negated)) ∧
    ((art54EvidenceCollectionAndTamperModel.expected adminColl k secret tamper).2.1 = .established ↔
      secret = .established) ∧
    ((art54EvidenceCollectionAndTamperModel.expected adminColl k secret tamper).2.1 = .negated ↔
      secret = .negated) ∧
    ((art54EvidenceCollectionAndTamperModel.expected adminColl k secret tamper).2.2 = .established ↔
      tamper = .established) ∧
    ((art54EvidenceCollectionAndTamperModel.expected adminColl k secret tamper).2.2 = .negated ↔
      tamper = .negated) := by
  simp [art54EvidenceCollectionAndTamperModel, art54AdminEvidenceKindsModel, LegalModel.literal,
    anyOf, and_est_iff, and_neg_iff, or_est_iff, or_neg_iff]

/-! ## 第五十五条至第六十条：证明标准、孤证禁令与非法证据排除程序 -/

/-- 第五十五条：定罪量刑证明标准与口供补强输入。 -/
@[legal_model] structure Art55ProofStandardFacts where
  hasDefendantConfession : FactStatus
  hasOtherEvidence : FactStatus
  convictionAndSentencingFactsProved : FactStatus
  allEvidenceLawfullyVerified : FactStatus
  reasonableDoubtExcluded : FactStatus

/-- 第五十五条第一、二款：返回（证据确实充分三要件成立，触发孤证不得定罪禁令，满足定罪处刑证据标准）。 -/
@[legal_model] def art55ProofStandardModel :
    LegalModel (Art55ProofStandardFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 55) "1"
      "对一切案件的判处都要重证据，重调查研究，不轻信口供。只有被告人供述，没有其他证据的，不能认定被告人有罪和处以刑罚；没有被告人供述，证据确实、充分的，可以认定被告人有罪和处以刑罚。")
    "证据确实、充分须同时具备三项条件；仅有被告人供述而无其他证据时不得认定有罪和处以刑罚；具备其他证据且证据确实、充分时，即便无被告人供述亦可认定有罪和处以刑罚。"
    "第三输出显式要求其他证据与确实充分三要件合取，从而无口供亦可定罪而仅有口供必然否定。"
    (fun f =>
      let sufficient :=
        f.convictionAndSentencingFactsProved.and
          (f.allEvidenceLawfullyVerified.and f.reasonableDoubtExcluded)
      let soleConfessionBar := f.hasDefendantConfession.and f.hasOtherEvidence.not
      (sufficient, soleConfessionBar, sufficient.and f.hasOtherEvidence))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 55) "2" "证据确实、充分，应当符合以下条件：") "第二款总领",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 55) "2.1" "（一）定罪量刑的事实都有证据证明；") "第一项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 55) "2.2" "（二）据以定案的证据均经法定程序查证属实；") "第二项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 55) "2.3" "（三）综合全案证据，对所认定事实已排除合理怀疑。") "第三项"])
    (externalFacts := ["有无被告人供述、有无其他证据、定罪量刑事实是否均有证据证明、定案证据是否均经法定程序查证属实、是否已排除合理怀疑。"])

/-- 第五十五条：证据确实充分、孤证禁令与定罪证据门槛三输出全称充要条件。 -/
theorem art55_proof_standard_iff (f : Art55ProofStandardFacts) :
    ((art55ProofStandardModel.expected f).1 = .established ↔
      f.convictionAndSentencingFactsProved = .established ∧
      f.allEvidenceLawfullyVerified = .established ∧
      f.reasonableDoubtExcluded = .established) ∧
    ((art55ProofStandardModel.expected f).1 = .negated ↔
      f.convictionAndSentencingFactsProved = .negated ∨
      f.allEvidenceLawfullyVerified = .negated ∨
      f.reasonableDoubtExcluded = .negated) ∧
    ((art55ProofStandardModel.expected f).2.1 = .established ↔
      f.hasDefendantConfession = .established ∧ f.hasOtherEvidence = .negated) ∧
    ((art55ProofStandardModel.expected f).2.1 = .negated ↔
      f.hasDefendantConfession = .negated ∨ f.hasOtherEvidence = .established) ∧
    ((art55ProofStandardModel.expected f).2.2 = .established ↔
      f.convictionAndSentencingFactsProved = .established ∧
      f.allEvidenceLawfullyVerified = .established ∧
      f.reasonableDoubtExcluded = .established ∧
      f.hasOtherEvidence = .established) ∧
    ((art55ProofStandardModel.expected f).2.2 = .negated ↔
      f.convictionAndSentencingFactsProved = .negated ∨
      f.allEvidenceLawfullyVerified = .negated ∨
      f.reasonableDoubtExcluded = .negated ∨
      f.hasOtherEvidence = .negated) := by
  simp [art55ProofStandardModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-- 第五十六条：非法言词证据绝对排除与瑕疵物证书证裁量补正排除输入。 -/
@[legal_model] structure Art56ExclusionFacts where
  illegalVerbalConfession : FactStatus
  illegalWitnessOrVictimStatement : FactStatus
  physicalOrDocProceduralViolation : FactStatus
  maySeriouslyAffectJustice : FactStatus
  correctedOrReasonablyExplained : FactStatus

/-- 第五十六条第一、二款：返回（言词证据绝对排除，物证书证因未补正/未合理解释应当排除，侦查/审查起诉/审判全阶段均不得作为依据）。 -/
@[legal_model] def art56IllegalEvidenceExclusionModel :
    LegalModel (Art56ExclusionFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 56) "1"
      "采用刑讯逼供等非法方法收集的犯罪嫌疑人、被告人供述和采用暴力、威胁等非法方法收集的证人证言、被害人陈述，应当予以排除。收集物证、书证不符合法定程序，可能严重影响司法公正的，应当予以补正或者作出合理解释；不能补正或者作出合理解释的，对该证据应当予以排除。")
    "非法收集的供述、证人证言与被害人陈述一律绝对排除；违程序收集的物证、书证仅在可能严重影响司法公正且不能补正或合理解释时排除；凡属应排除证据，在侦查、审查起诉、审判阶段均不得作为起诉意见、起诉决定和判决依据。"
    "严格分离绝对排除与可补正排除双层机制，并联动第二款全阶段禁用。"
    (fun f =>
      let verbalExcl := f.illegalVerbalConfession.or f.illegalWitnessOrVictimStatement
      let realExcl :=
        f.physicalOrDocProceduralViolation.and
          (f.maySeriouslyAffectJustice.and f.correctedOrReasonablyExplained.not)
      (verbalExcl, realExcl, verbalExcl.or realExcl))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 56) "2"
          "在侦查、审查起诉、审判时发现有应当排除的证据的，应当依法予以排除，不得作为起诉意见、起诉决定和判决的依据。")
        "第五十六条第二款：全阶段排除与禁用效力。"])
    (externalFacts := ["是否刑讯逼供等非法收集供述、是否暴力威胁等非法收集证言或被害人陈述、物证书证是否违反法定程序、是否可能严重影响司法公正、是否已补正或作出合理解释。"])

/-- 第五十六条：绝对排除、可补正排除及全阶段禁用三输出全称充要条件。 -/
theorem art56_illegal_evidence_exclusion_iff (f : Art56ExclusionFacts) :
    ((art56IllegalEvidenceExclusionModel.expected f).1 = .established ↔
      f.illegalVerbalConfession = .established ∨
      f.illegalWitnessOrVictimStatement = .established) ∧
    ((art56IllegalEvidenceExclusionModel.expected f).1 = .negated ↔
      f.illegalVerbalConfession = .negated ∧
      f.illegalWitnessOrVictimStatement = .negated) ∧
    ((art56IllegalEvidenceExclusionModel.expected f).2.1 = .established ↔
      f.physicalOrDocProceduralViolation = .established ∧
      f.maySeriouslyAffectJustice = .established ∧
      f.correctedOrReasonablyExplained = .negated) ∧
    ((art56IllegalEvidenceExclusionModel.expected f).2.1 = .negated ↔
      f.physicalOrDocProceduralViolation = .negated ∨
      f.maySeriouslyAffectJustice = .negated ∨
      f.correctedOrReasonablyExplained = .established) ∧
    ((art56IllegalEvidenceExclusionModel.expected f).2.2 = .established ↔
      (f.illegalVerbalConfession = .established ∨
       f.illegalWitnessOrVictimStatement = .established) ∨
      (f.physicalOrDocProceduralViolation = .established ∧
       f.maySeriouslyAffectJustice = .established ∧
       f.correctedOrReasonablyExplained = .negated)) ∧
    ((art56IllegalEvidenceExclusionModel.expected f).2.2 = .negated ↔
      (f.illegalVerbalConfession = .negated ∧
       f.illegalWitnessOrVictimStatement = .negated) ∧
      (f.physicalOrDocProceduralViolation = .negated ∨
       f.maySeriouslyAffectJustice = .negated ∨
       f.correctedOrReasonablyExplained = .established)) := by
  simp [art56IllegalEvidenceExclusionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第五十七条：检察院调查核实非法取证。返回（应当调查核实，应当提出纠正意见，应当依法追究刑事责任）。 -/
@[legal_model] def art57ProcuratorateInvestigationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 57) "1"
      "人民检察院接到报案、控告、举报或者发现侦查人员以非法方法收集证据的，应当进行调查核实。对于确有以非法方法收集证据情形的，应当提出纠正意见；构成犯罪的，依法追究刑事责任。")
    "接到报案控告举报或自行发现非法取证线索任一情形均触发检察院调查核实义务；查明确有非法取证的应当提出纠正意见；构成犯罪的依法追究刑事责任。"
    "三项输出呈阶梯递增关系，分别对应启动核查、提出纠正与追究刑责。"
    (fun receivedReportOrTip discoveredBySelf confirmedIllegal constitutesCrime =>
      let mustVerify := receivedReportOrTip.or discoveredBySelf
      let mustCorrect := mustVerify.and confirmedIllegal
      (mustVerify, mustCorrect, mustCorrect.and constitutesCrime))
    (externalFacts := ["是否接到报案/控告/举报、检察院是否自行发现、是否查明确有非法取证、是否构成犯罪。"])

/-- 第五十七条：检察核查非法取证、纠正意见与追责三输出全称充要条件。 -/
theorem art57_procuratorate_investigation_iff (rep disc conf crime : FactStatus) :
    ((art57ProcuratorateInvestigationModel.expected rep disc conf crime).1 = .established ↔
      rep = .established ∨ disc = .established) ∧
    ((art57ProcuratorateInvestigationModel.expected rep disc conf crime).1 = .negated ↔
      rep = .negated ∧ disc = .negated) ∧
    ((art57ProcuratorateInvestigationModel.expected rep disc conf crime).2.1 = .established ↔
      (rep = .established ∨ disc = .established) ∧ conf = .established) ∧
    ((art57ProcuratorateInvestigationModel.expected rep disc conf crime).2.1 = .negated ↔
      (rep = .negated ∧ disc = .negated) ∨ conf = .negated) ∧
    ((art57ProcuratorateInvestigationModel.expected rep disc conf crime).2.2 = .established ↔
      ((rep = .established ∨ disc = .established) ∧ conf = .established) ∧ crime = .established) ∧
    ((art57ProcuratorateInvestigationModel.expected rep disc conf crime).2.2 = .negated ↔
      ((rep = .negated ∧ disc = .negated) ∨ conf = .negated) ∨ crime = .negated) := by
  simp [art57ProcuratorateInvestigationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-- 第五十八条第一、二款：法庭调查证据合法性启动及排非申请门槛。返回（法庭应当依职权调查合法性，当事人方排非申请具备线索材料要件）。 -/
@[legal_model] def art58LegalityInquiryModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 58) "1"
      "法庭审理过程中，审判人员认为可能存在本法第五十六条规定的以非法方法收集证据情形的，应当对证据收集的合法性进行法庭调查。")
    "审理中审判人员认为可能存在第五十六条非法取证情形的，应当进行法庭调查；当事人及其辩护人、诉讼代理人申请排除非法证据的，应当提供相关线索或者材料。"
    "第一输出为依职权法庭调查触发，第二输出检验申请人身份与提供线索或材料双要件。"
    (fun inTrial judgeSuspectsArt56 isEligibleApplicant providedCluesOrMaterials =>
      (inTrial.and judgeSuspectsArt56,
       isEligibleApplicant.and providedCluesOrMaterials))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 58) "2"
          "当事人及其辩护人、诉讼代理人有权申请人民法院对以非法方法收集的证据依法予以排除。申请排除以非法方法收集的证据的，应当提供相关线索或者材料。")
        "第五十八条第二款：申请排除非法证据的主体与线索材料要件。"])
    (externalFacts := ["是否处于法庭审理过程、审判人员是否认为可能存在第五十六条情形、是否属当事人/辩护人/诉讼代理人、是否提供相关线索或材料。"])

/-- 第五十八条：依职权合法性调查与当事人排非申请门槛双输出全称充要条件。 -/
theorem art58_legality_inquiry_iff (trial susp app clues : FactStatus) :
    ((art58LegalityInquiryModel.expected trial susp app clues).1 = .established ↔
      trial = .established ∧ susp = .established) ∧
    ((art58LegalityInquiryModel.expected trial susp app clues).1 = .negated ↔
      trial = .negated ∨ susp = .negated) ∧
    ((art58LegalityInquiryModel.expected trial susp app clues).2 = .established ↔
      app = .established ∧ clues = .established) ∧
    ((art58LegalityInquiryModel.expected trial susp app clues).2 = .negated ↔
      app = .negated ∨ clues = .negated) := by
  simp [art58LegalityInquiryModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第五十九条第一、二款：合法性证明责任与侦查人员出庭说明。返回（检察院负合法性证明责任，可通知侦查人员等出庭，经法院通知应当出庭）。 -/
@[legal_model] def art59LegalityBurdenAndAppearanceModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 59) "1"
      "在对证据收集的合法性进行法庭调查的过程中，人民检察院应当对证据收集的合法性加以证明。")
    "合法性法庭调查过程中由人民检察院承担证明责任；现有证据不能证明合法性时可提请或由法院通知有关侦查人员等出庭说明；经人民法院通知的有关人员负有强制出庭义务。"
    "三项输出分别锁定检察院举证义务、通知出庭触发与经法院通知强制出庭义务。"
    (fun inLegalityInquiry existingProofSufficient notifiedByCourt =>
      (inLegalityInquiry,
       inLegalityInquiry.and existingProofSufficient.not,
       inLegalityInquiry.and notifiedByCourt))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 59) "2"
          "现有证据材料不能证明证据收集的合法性的，人民检察院可以提请人民法院通知有关侦查人员或者其他人员出庭说明情况；人民法院可以通知有关侦查人员或者其他人员出庭说明情况。有关侦查人员或者其他人员也可以要求出庭说明情况。经人民法院通知，有关人员应当出庭。")
        "第五十九条第二款：通知出庭说明与经法院通知应当出庭义务。"])
    (externalFacts := ["是否处于证据合法性法庭调查过程中、现有证据材料能否证明收集合法性、有关人员是否已经人民法院通知。"])

/-- 第五十九条：合法性证明责任与强制出庭三输出全称充要条件。 -/
theorem art59_legality_burden_and_appearance_iff (inq suff notif : FactStatus) :
    ((art59LegalityBurdenAndAppearanceModel.expected inq suff notif).1 = .established ↔
      inq = .established) ∧
    ((art59LegalityBurdenAndAppearanceModel.expected inq suff notif).1 = .negated ↔
      inq = .negated) ∧
    ((art59LegalityBurdenAndAppearanceModel.expected inq suff notif).2.1 = .established ↔
      inq = .established ∧ suff = .negated) ∧
    ((art59LegalityBurdenAndAppearanceModel.expected inq suff notif).2.1 = .negated ↔
      inq = .negated ∨ suff = .established) ∧
    ((art59LegalityBurdenAndAppearanceModel.expected inq suff notif).2.2 = .established ↔
      inq = .established ∧ notif = .established) ∧
    ((art59LegalityBurdenAndAppearanceModel.expected inq suff notif).2.2 = .negated ↔
      inq = .negated ∨ notif = .negated) := by
  simp [art59LegalityBurdenAndAppearanceModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第六十条：经法庭审理确认或者不能排除非法取证情形的，应当予以排除。 -/
@[legal_model] def art60ExclusionOutcomeModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 60) "1"
      "对于经过法庭审理，确认或者不能排除存在本法第五十六条规定的以非法方法收集证据情形的，对有关证据应当予以排除。")
    "经法庭审理后，确认存在第五十六条非法取证情形，或者不能排除存在该情形的，任一成立均应当排除有关证据。"
    "确认与不能排除呈析取关系，唯二者同时否定方不触发本条强制排除。"
    (fun afterTrial confirmedIllegal cannotRuleOutIllegal =>
      afterTrial.and (confirmedIllegal.or cannotRuleOutIllegal))
    (externalFacts := ["是否已经过法庭审理、是否确认存在第五十六条非法取证情形、是否不能排除存在该情形。"])

/-- 第六十条：确认或不能排除即予排除全称充要条件。 -/
theorem art60_exclusion_outcome_iff (trial conf cannotRuleOut : FactStatus) :
    (art60ExclusionOutcomeModel.expected trial conf cannotRuleOut = .established ↔
      trial = .established ∧ (conf = .established ∨ cannotRuleOut = .established)) ∧
    (art60ExclusionOutcomeModel.expected trial conf cannotRuleOut = .negated ↔
      trial = .negated ∨ (conf = .negated ∧ cannotRuleOut = .negated)) := by
  simp [art60ExclusionOutcomeModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-! ## 第六十一条至第六十五条：证人质证、作证能力、证人保护与补助保障 -/

/-- 第六十一条：证人证言质证查实与伪证处理。返回（可作为定案根据，应当依法处理伪证或隐匿罪证）。 -/
@[legal_model] def art61WitnessCrossExamModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 61) "1"
      "证人证言必须在法庭上经过公诉人、被害人和被告人、辩护人双方质证并且查实以后，才能作为定案的根据。法庭查明证人有意作伪证或者隐匿罪证的时候，应当依法处理。")
    "证人证言须在法庭上经控辩双方质证且查实后方可作为定案根据；法庭查明证人有意作伪证或隐匿罪证的应当依法处理。"
    "两项输出分别刻画证言定案门槛与伪证隐匿处理义务。"
    (fun crossExaminedByBothSides verifiedTrue intentionalPerjury concealedEvidence =>
      (crossExaminedByBothSides.and verifiedTrue,
       intentionalPerjury.or concealedEvidence))
    (externalFacts := ["是否经法庭上控辩双方质证、是否查实、是否查明有意作伪证或隐匿罪证。"])

/-- 第六十一条：证人证言定案门槛与伪证处理双输出全称充要条件。 -/
theorem art61_witness_cross_exam_iff (cross verif perj conc : FactStatus) :
    ((art61WitnessCrossExamModel.expected cross verif perj conc).1 = .established ↔
      cross = .established ∧ verif = .established) ∧
    ((art61WitnessCrossExamModel.expected cross verif perj conc).1 = .negated ↔
      cross = .negated ∨ verif = .negated) ∧
    ((art61WitnessCrossExamModel.expected cross verif perj conc).2 = .established ↔
      perj = .established ∨ conc = .established) ∧
    ((art61WitnessCrossExamModel.expected cross verif perj conc).2 = .negated ↔
      perj = .negated ∧ conc = .negated) := by
  simp [art61WitnessCrossExamModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-- 第六十二条：作证义务与证人能力排除输入。 -/
@[legal_model] structure Art62WitnessCompetencyFacts where
  knowsCaseFacts : FactStatus
  physicalOrMentalDefect : FactStatus
  youngAge : FactStatus
  cannotDistinguishRightWrong : FactStatus
  cannotExpressAccurately : FactStatus

/-- 第六十二条第一、二款：返回（不能作证人，负有作证义务且具备作证资格）。 -/
@[legal_model] def art62WitnessCompetencyModel :
    LegalModel (Art62WitnessCompetencyFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 62) "1" "凡是知道案件情况的人，都有作证的义务。")
    "知道案件情况的人负有作证义务；但生理上、精神上有缺陷或者年幼，且不能辨别是非或者不能正确表达的人，不能作证人。仅年幼或仅有缺陷但能辨别是非且能正确表达者不被排除。"
    "严格要求身心缺陷/年幼与辨别/表达障碍双重叠加方构成证人资格排除。"
    (fun f =>
      let disqualified :=
        (f.physicalOrMentalDefect.or f.youngAge).and
          (f.cannotDistinguishRightWrong.or f.cannotExpressAccurately)
      (disqualified, f.knowsCaseFacts.and disqualified.not))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 62) "2"
          "生理上、精神上有缺陷或者年幼，不能辨别是非、不能正确表达的人，不能作证人。")
        "第六十二条第二款：不能作证人的双重要件。"])
    (externalFacts := ["是否知道案件情况、是否生理或精神有缺陷、是否年幼、是否不能辨别是非、是否不能正确表达。"])

/-- 第六十二条：证人资格排除与有效作证义务双输出全称充要条件。 -/
theorem art62_witness_competency_iff (f : Art62WitnessCompetencyFacts) :
    ((art62WitnessCompetencyModel.expected f).1 = .established ↔
      (f.physicalOrMentalDefect = .established ∨ f.youngAge = .established) ∧
      (f.cannotDistinguishRightWrong = .established ∨ f.cannotExpressAccurately = .established)) ∧
    ((art62WitnessCompetencyModel.expected f).1 = .negated ↔
      (f.physicalOrMentalDefect = .negated ∧ f.youngAge = .negated) ∨
      (f.cannotDistinguishRightWrong = .negated ∧ f.cannotExpressAccurately = .negated)) ∧
    ((art62WitnessCompetencyModel.expected f).2 = .established ↔
      f.knowsCaseFacts = .established ∧
      ((f.physicalOrMentalDefect = .negated ∧ f.youngAge = .negated) ∨
       (f.cannotDistinguishRightWrong = .negated ∧ f.cannotExpressAccurately = .negated))) ∧
    ((art62WitnessCompetencyModel.expected f).2 = .negated ↔
      f.knowsCaseFacts = .negated ∨
      ((f.physicalOrMentalDefect = .established ∨ f.youngAge = .established) ∧
       (f.cannotDistinguishRightWrong = .established ∨ f.cannotExpressAccurately = .established))) := by
  simp [art62WitnessCompetencyModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第六十三条第一、二款：保障证人及近亲属安全与报复分层追责。返回（应追究刑事责任，应给予治安管理处罚）。 -/
@[legal_model] def art63WitnessRetaliationModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 63) "1" "人民法院、人民检察院和公安机关应当保障证人及其近亲属的安全。")
    "对证人及其近亲属实施威胁、侮辱、殴打或者打击报复的，构成犯罪的依法追究刑事责任，尚不够刑事处罚的依法给予治安管理处罚。"
    "两项输出互斥分流刑事追责与治安管理处罚，不因尚不够刑罚而免责。"
    (fun retaliatedAgainstWitnessOrRelative constitutesCrime =>
      (retaliatedAgainstWitnessOrRelative.and constitutesCrime,
       retaliatedAgainstWitnessOrRelative.and constitutesCrime.not))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 63) "2"
          "对证人及其近亲属进行威胁、侮辱、殴打或者打击报复，构成犯罪的，依法追究刑事责任；尚不够刑事处罚的，依法给予治安管理处罚。")
        "第六十三条第二款：报复证人及其近亲属的分层法律责任。"])
    (externalFacts := ["是否对证人及其近亲属实施威胁/侮辱/殴打/打击报复、是否构成犯罪。"])

/-- 第六十三条：报复证人刑事追责与治安处罚分流全称充要条件。 -/
theorem art63_witness_retaliation_iff (retal crime : FactStatus) :
    ((art63WitnessRetaliationModel.expected retal crime).1 = .established ↔
      retal = .established ∧ crime = .established) ∧
    ((art63WitnessRetaliationModel.expected retal crime).1 = .negated ↔
      retal = .negated ∨ crime = .negated) ∧
    ((art63WitnessRetaliationModel.expected retal crime).2 = .established ↔
      retal = .established ∧ crime = .negated) ∧
    ((art63WitnessRetaliationModel.expected retal crime).2 = .negated ↔
      retal = .negated ∨ crime = .established) := by
  simp [art63WitnessRetaliationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第六十四条第一款明列的五类证人、鉴定人、被害人专门保护措施。 -/
@[legal_model, legal_non_action] inductive Art64ProtectionMeasure where
  | hidePersonalInfo
  | concealAppearanceAndVoice
  | prohibitContactBySpecificPersons
  | specialPersonAndResidenceProtection
  | otherNecessaryMeasures
  deriving DecidableEq, Repr

/-- 第六十四条第一款：五项专门保护措施明列模型。 -/
@[legal_model] def art64ProtectionMeasuresModel : LegalModel (List Art64ProtectionMeasure) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 64) "1"
      "对于危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪、毒品犯罪等案件，证人、鉴定人、被害人因在诉讼中作证，本人或者其近亲属的人身安全面临危险的，人民法院、人民检察院和公安机关应当采取以下一项或者多项保护措施：")
    "明确列出特定重大案件中公检法应当采取的五项专门保护措施（可采取一项或多项）。"
    "五项措施均以对应子项原文支撑。"
    [.hidePersonalInfo, .concealAppearanceAndVoice, .prohibitContactBySpecificPersons,
     .specialPersonAndResidenceProtection, .otherNecessaryMeasures]
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 64) "1.1" "（一）不公开真实姓名、住址和工作单位等个人信息；") "第一项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 64) "1.2" "（二）采取不暴露外貌、真实声音等出庭作证措施；") "第二项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 64) "1.3" "（三）禁止特定的人员接触证人、鉴定人、被害人及其近亲属；") "第三项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 64) "1.4" "（四）对人身和住宅采取专门性保护措施；") "第四项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 64) "1.5" "（五）其他必要的保护措施。") "第五项"])

/-- 第六十四条第一款五项保护措施词项映射。 -/
@[legal_model] def art64ProtectionMeasuresMapping :
    LegalModel.EnumerationMapping art64ProtectionMeasuresModel :=
  art64ProtectionMeasuresModel.mapAtoms
    [("不公开真实姓名、住址和工作单位等个人信息", .hidePersonalInfo),
     ("采取不暴露外貌、真实声音等出庭作证措施", .concealAppearanceAndVoice),
     ("禁止特定的人员接触证人、鉴定人、被害人及其近亲属", .prohibitContactBySpecificPersons),
     ("对人身和住宅采取专门性保护措施", .specialPersonAndResidenceProtection),
     ("其他必要的保护措施", .otherNecessaryMeasures)]

/-- 第六十四条第一、二、三款：返回（应当采取专门保护措施，有权请求保护，有关单位个人应当配合）。 -/
@[legal_model] def art64SpecialProtectionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 64) "1"
      "对于危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪、毒品犯罪等案件，证人、鉴定人、被害人因在诉讼中作证，本人或者其近亲属的人身安全面临危险的，人民法院、人民检察院和公安机关应当采取以下一项或者多项保护措施：")
    "属四类等重大案件且证人/鉴定人/被害人因作证致本人或近亲属人身安全面临危险时，公检法应当采取一项或多项保护措施；相关人员认为面临危险时有权请求保护；依法采取措施时有关单位和个人负有配合义务。"
    "三项输出分别区分依职权强制保护、当事人请求保护与第三方配合义务。"
    (fun isMajorCaseType isProtectedRole safetyEndangeredByTestifying lawfulMeasuresAdopted =>
      let roleDanger := isProtectedRole.and safetyEndangeredByTestifying
      (isMajorCaseType.and roleDanger, roleDanger, lawfulMeasuresAdopted))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 64) "2"
          "证人、鉴定人、被害人认为因在诉讼中作证，本人或者其近亲属的人身安全面临危险的，可以向人民法院、人民检察院、公安机关请求予以保护。")
        "第六十四条第二款：请求保护权。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 64) "3"
          "人民法院、人民检察院、公安机关依法采取保护措施，有关单位和个人应当配合。")
        "第六十四条第三款：有关单位和个人配合义务。"])
    (externalFacts := ["是否属危害国家安全/恐怖活动/黑社会性质组织/毒品犯罪等案件、是否证人/鉴定人/被害人、是否因作证致本人或近亲属人身安全面临危险、公检法是否依法采取保护措施。"])

/-- 第六十四条：专门保护、请求保护与配合义务三输出全称充要条件。 -/
theorem art64_special_protection_iff (major role danger adopted : FactStatus) :
    ((art64SpecialProtectionModel.expected major role danger adopted).1 = .established ↔
      major = .established ∧ role = .established ∧ danger = .established) ∧
    ((art64SpecialProtectionModel.expected major role danger adopted).1 = .negated ↔
      major = .negated ∨ role = .negated ∨ danger = .negated) ∧
    ((art64SpecialProtectionModel.expected major role danger adopted).2.1 = .established ↔
      role = .established ∧ danger = .established) ∧
    ((art64SpecialProtectionModel.expected major role danger adopted).2.1 = .negated ↔
      role = .negated ∨ danger = .negated) ∧
    ((art64SpecialProtectionModel.expected major role danger adopted).2.2 = .established ↔
      adopted = .established) ∧
    ((art64SpecialProtectionModel.expected major role danger adopted).2.2 = .negated ↔
      adopted = .negated) := by
  simp [art64SpecialProtectionModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第六十五条第一、二款：证人作证补助与所在单位不得克扣待遇。返回（应当给予费用补助，所在单位禁止克扣或变相克扣工资奖金福利）。 -/
@[legal_model] def art65WitnessSubsidyAndPayProtectionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 65) "1"
      "证人因履行作证义务而支出的交通、住宿、就餐等费用，应当给予补助。证人作证的补助列入司法机关业务经费，由同级政府财政予以保障。")
    "证人因履行作证义务支出交通、住宿、就餐等费用的应当给予补助；有工作单位的证人作证的，所在单位不得克扣或变相克扣其工资、奖金及其他福利待遇。"
    "两项输出分别对应财政保障费用补助义务与用人单位不得克扣待遇禁令。"
    (fun fulfilledTestimonyDuty incurredTravelLodgingMeals hasWorkUnit =>
      (fulfilledTestimonyDuty.and incurredTravelLodgingMeals,
       fulfilledTestimonyDuty.and hasWorkUnit))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 65) "2"
          "有工作单位的证人作证，所在单位不得克扣或者变相克扣其工资、奖金及其他福利待遇。")
        "第六十五条第二款：所在单位不得克扣或变相克扣待遇。"])
    (externalFacts := ["证人是否履行作证义务、是否支出交通住宿就餐等费用、证人是否有工作单位。"])

/-- 第六十五条：证人作证补助与不得克扣待遇双输出全称充要条件。 -/
theorem art65_witness_subsidy_and_pay_protection_iff (duty exp unit : FactStatus) :
    ((art65WitnessSubsidyAndPayProtectionModel.expected duty exp unit).1 = .established ↔
      duty = .established ∧ exp = .established) ∧
    ((art65WitnessSubsidyAndPayProtectionModel.expected duty exp unit).1 = .negated ↔
      duty = .negated ∨ exp = .negated) ∧
    ((art65WitnessSubsidyAndPayProtectionModel.expected duty exp unit).2 = .established ↔
      duty = .established ∧ unit = .established) ∧
    ((art65WitnessSubsidyAndPayProtectionModel.expected duty exp unit).2 = .negated ↔
      duty = .negated ∨ unit = .negated) := by
  simp [art65WitnessSubsidyAndPayProtectionModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 边界与三态未决验证例 -/

example :
    art55ProofStandardModel.expected
      ⟨.established, .negated, .established, .established, .established⟩ =
      (.established, .established, .negated) ∧
    art55ProofStandardModel.expected
      ⟨.negated, .established, .established, .established, .established⟩ =
      (.established, .negated, .established) := by decide

example :
    art62WitnessCompetencyModel.expected
      ⟨.established, .negated, .established, .negated, .negated⟩ =
      (.negated, .established) ∧
    art62WitnessCompetencyModel.expected
      ⟨.established, .negated, .established, .established, .negated⟩ =
      (.established, .negated) := by decide

end CnLaw.Semantics.Procedural.CriminalProcedurePart1.EvidenceAndWitnesses
