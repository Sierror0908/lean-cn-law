import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国反外国制裁法》反制清单、反制措施与国内执行

2021-06-10 通过、公布并施行（第十六条：本法自公布之日起施行），全国目录 `cn_02_048`。
官方文本：中国人大网 http://www.npc.gov.cn/npc/c2/c30834/202106/t20210610_311892.html
（2021年6月10日第十三届全国人民代表大会常务委员会第二十九次会议通过）。

本模块建模第三条第二款的歧视性限制措施情形、第四条列入反制清单资格、
第五条对清单外关联个人与组织的延伸措施资格、第六条四项措施的授权范围、
第八条暂停/变更/取消的触发条件，以及第十一、十二条国内执行义务、
禁止执行外国歧视性限制措施与我国公民、组织的私人诉讼请求。
第四至六、八条均为“可以”的裁量授权：资格成立只表示落在授权范围内，
不表示国务院有关部门已决定列单或已采取措施（是否决定、采取何种组合须外部核定）。

配套规范：《实施〈中华人民共和国反外国制裁法〉的规定》（国务院令第803号，
2025-03-23 公布施行），司法部法规库 https://xzfg.moj.gov.cn/front/law/detail?LawID=1763 。
该规定第三条将本法第十五条所述危害行为一并纳入列单决定范围，第九条列举本法第六条第四项
“其他必要措施”包括处以罚款，第十三条列明不执行反制措施的处理方式，
第十四、十五条另开申请与评估后暂停/变更/取消的路径，第十六条规定特殊情形
经同意可进行被禁止或限制的相关活动。本模块以法律文本为模型法源，
配套规定仅以 `.companionNorm` 支持标注并列入双语映射的待复核问题，
不把配套规定的扩展静默并入法律条文的成立要件。

各输入均按同一对象、同一时点核定，未核定保留为 `undetermined`，
不得由缺证推定成立或不成立。本法无数额、期限门槛条文，故不设算术模型。
-/

namespace CnLaw.Semantics.AntiForeignSanctions
open CnLaw CnLaw.Organization

/-! ## 第三条第二款与第四条：列入反制清单资格 -/

/-- 第三条第二款情形的各描述要素。“以各种借口或者依据其本国法律”仅为方式描述，
不另设成立要件；“遏制、打压”合并为一个输入。 -/
@[legal_model] structure DiscriminatorySituation where
  byForeignState : FactStatus
  violatesInternationalLawOrBasicNorms : FactStatus
  containmentOrSuppression : FactStatus
  discriminatoryRestrictiveAgainstChinese : FactStatus
  interferesInternalAffairs : FactStatus

@[legal_model] def discriminatorySituation (s : DiscriminatorySituation) : FactStatus :=
  s.byForeignState.and (s.violatesInternationalLawOrBasicNorms.and
    (s.containmentOrSuppression.and (s.discriminatoryRestrictiveAgainstChinese.and
      s.interferesInternalAffairs)))

@[legal_source] def art3p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 3, "2"⟩
  quotation := "外国国家违反国际法和国际关系基本准则，以各种借口或者依据其本国法律对我国进行遏制、打压，对我国公民、组织采取歧视性限制措施，干涉我国内政的，我国有权采取相应反制措施。"

@[legal_source] def implArt3 : LawSource.SourceText where
  provision := ⟨.pending "impl-anti-foreign-sanctions-2025" "实施《中华人民共和国反外国制裁法》的规定", "2025-03-23", 3, "1"⟩
  quotation := "或者外国国家、组织、个人实施、协助、支持危害我国主权、安全、发展利益的行为的，国务院有关部门根据反外国制裁法和本规定，有权决定将有关组织、个人及与其相关的组织、个人列入反制清单、采取反制措施。"

@[legal_model] def discriminatoryModel : LegalModel (DiscriminatorySituation → FactStatus) :=
  ⟨{ source := art3p2, methods := [.literal]
     conclusion := "外国国家行为、违反国际法和国际关系基本准则、遏制打压、针对我国公民或组织的歧视性限制措施、干涉内政五要素同时成立，方落入第三条第二款情形。"
     scopeNote := "只刻画触发情形，不判断国际法违反本身（外部认定），也不直接授权对特定个人或组织列单。"
     supporting := [⟨implArt3, .companionNorm, "配套规定第三条另将危害行为纳入列单决定范围；本模型第四条路径不含该事由，本法第十五条参照路径待复核。"⟩]
     assumptions := ["“以各种借口或者依据其本国法律”按方式描述处理，不设为独立成立要件。"]
     externalFacts := ["行为归属外国国家、国际法违反、遏制打压及歧视性限制措施的认定。"] },
   discriminatorySituation⟩

/-- 第四条候选对象：个人或组织，直接或间接参与制定、决定或实施歧视性限制措施。 -/
@[legal_model] structure ListingCandidate where
  individual : FactStatus
  organization : FactStatus
  directParticipation : FactStatus
  indirectParticipation : FactStatus
  formulated : FactStatus
  decided : FactStatus
  implemented : FactStatus

@[legal_model] def listingEligible (s : DiscriminatorySituation) (c : ListingCandidate) : FactStatus :=
  (discriminatorySituation s).and (((c.individual.or c.organization).and
    ((c.directParticipation.or c.indirectParticipation).and
      (c.formulated.or (c.decided.or c.implemented)))))

@[legal_source] def art4 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 4, "1"⟩
  quotation := "国务院有关部门可以决定将直接或者间接参与制定、决定、实施本法第三条规定的歧视性限制措施的个人、组织列入反制清单。"

@[legal_model] def listingModel :=
  LegalModel.mk
    { source := art4, methods := [.literal, .systematic]
      supporting := [⟨art3p2, .relatedProvision, "第四条明示转致第三条规定的歧视性限制措施。"⟩]
      conclusion := "第三条情形成立，且对象为个人或组织，并直接或间接参与制定、决定、实施该歧视性限制措施，方具列单资格。"
      scopeNote := "“可以决定”属裁量授权：资格成立不表示已列入反制清单。"
      assumptions := ["直接/间接参与方式与制定/决定/实施活动分别择一即可。"]
      externalFacts := ["对象身份、参与方式与活动种类、第三条情形各要素。"] }
    (discriminatorySituation, listingEligible)

@[legal_auxiliary "三值逻辑析取成立的充要条件，不涉及具体法律判断"]
private theorem or_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑取反成立的充要条件，不涉及具体法律判断"]
private theorem not_yes (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑合取的右吸收律，不涉及具体法律判断"]
private theorem and_neg_right (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

/-- 五要素缺一即不落入第三条第二款情形；任一要素未核定则整体未定（除已有否定要素外）。 -/
theorem discriminatory_iff (s : DiscriminatorySituation) :
    discriminatorySituation s = .established ↔
      s.byForeignState = .established ∧ s.violatesInternationalLawOrBasicNorms = .established ∧
        s.containmentOrSuppression = .established ∧
        s.discriminatoryRestrictiveAgainstChinese = .established ∧
        s.interferesInternalAffairs = .established := by
  simp only [discriminatorySituation, FactStatus.and_eq_established_iff]

/-- 列单资格的充分必要条件：情形、主体类别、参与方式与活动三组条件须同时成立。 -/
theorem listingEligible_iff (s : DiscriminatorySituation) (c : ListingCandidate) :
    listingEligible s c = .established ↔
      discriminatorySituation s = .established ∧
        ((c.individual = .established ∨ c.organization = .established) ∧
          ((c.directParticipation = .established ∨ c.indirectParticipation = .established) ∧
            (c.formulated = .established ∨ c.decided = .established ∨
              c.implemented = .established))) := by
  simp only [listingEligible, FactStatus.and_eq_established_iff, or_yes]

/-- 情形与活动已核定、仅间接参与未核定时，资格不能断定成立或不成立。 -/
theorem listing_unknown_participation (s : DiscriminatorySituation) (c : ListingCandidate)
    (hs : discriminatorySituation s = .established)
    (horg : c.organization = .established) (hdir : c.directParticipation = .negated)
    (hind : c.indirectParticipation = .undetermined) (hform : c.formulated = .established) :
    listingEligible s c = .undetermined := by
  rw [listingEligible, hs, horg, hdir, hind, hform]
  cases h1 : c.individual <;> cases h2 : c.decided <;> cases h3 : c.implemented <;> decide

/-! ## 第五条：对清单外关联个人、组织的延伸措施资格 -/

/-- 第五条四项的关联事实。第一项限清单个人的配偶、直系亲属；第二项限清单组织的高级
管理人员或实际控制人；第三项的候选对象为组织且清单个人担当其高级管理人员；
第四项也限候选对象为组织，实际控制或参与设立、运营须由清单个人或组织作出。 -/
@[legal_model] structure ExtendedCandidate where
  alreadyArt4Listed : FactStatus
  spouseOfListedIndividual : FactStatus
  directRelativeOfListedIndividual : FactStatus
  seniorManagerOfListedOrganization : FactStatus
  actualControllerOfListedOrganization : FactStatus
  candidateIsOrganization : FactStatus
  listedIndividualServesAsCandidateSeniorManager : FactStatus
  listedActorActuallyControlsCandidate : FactStatus
  listedActorParticipatesInCandidateEstablishment : FactStatus
  listedActorParticipatesInCandidateOperation : FactStatus

@[legal_model] def extendedEligible (e : ExtendedCandidate) : FactStatus :=
  e.alreadyArt4Listed.not.and
    ((e.spouseOfListedIndividual.or e.directRelativeOfListedIndividual).or
      ((e.seniorManagerOfListedOrganization.or e.actualControllerOfListedOrganization).or
        ((e.candidateIsOrganization.and e.listedIndividualServesAsCandidateSeniorManager).or
          (e.candidateIsOrganization.and (e.listedActorActuallyControlsCandidate.or
            (e.listedActorParticipatesInCandidateEstablishment.or
              e.listedActorParticipatesInCandidateOperation))))))

@[legal_source] def art5Lead : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 5, "1"⟩
  quotation := "除根据本法第四条规定列入反制清单的个人、组织以外，国务院有关部门还可以决定对下列个人、组织采取反制措施："

@[legal_source] def art5Item1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 5, "1"⟩
  quotation := "（一）列入反制清单个人的配偶和直系亲属；"

@[legal_source] def art5Item2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 5, "1"⟩
  quotation := "（二）列入反制清单组织的高级管理人员或者实际控制人；"

@[legal_source] def art5Item3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 5, "1"⟩
  quotation := "（三）由列入反制清单个人担任高级管理人员的组织；"

@[legal_source] def art5Item4 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 5, "1"⟩
  quotation := "（四）由列入反制清单个人和组织实际控制或者参与设立、运营的组织。"

@[legal_model] def extendedModel : LegalModel (ExtendedCandidate → FactStatus) :=
  ⟨{ source := art5Lead, methods := [.literal]
     supporting := [⟨art5Item1, .relatedProvision, "第一项。"⟩,
       ⟨art5Item2, .relatedProvision, "第二项。"⟩,
       ⟨art5Item3, .relatedProvision, "第三项。"⟩,
       ⟨art5Item4, .relatedProvision, "第四项。"⟩]
     conclusion := "尚未按第四条列单，且与清单个人或组织存在第一至第四项任一关联关系的，具延伸措施资格。第三、四项均限组织，第三项还须由清单个人担任其高级管理人员。"
     scopeNote := "“还可以决定”属裁量授权。与清单组织的高级管理人员关系走第二项，不走第三项。"
     assumptions := ["第四项“个人和组织”按清单个人、清单组织两类主体分布式理解；“实际控制”与“参与设立、运营”分别输入，集体共同控制的读法待法学复核。"]
     externalFacts := ["是否已按第四条列单、候选对象是否为组织、亲属或任职或实际控制关系、参与设立或运营的事实。"] },
   extendedEligible⟩

/-- 延伸资格须先排除已按第四条列单者，四项事由任一成立即可。 -/
theorem extendedEligible_iff (e : ExtendedCandidate) :
    extendedEligible e = .established ↔
      e.alreadyArt4Listed = .negated ∧
        (((e.spouseOfListedIndividual = .established ∨
            e.directRelativeOfListedIndividual = .established) ∨
          ((e.seniorManagerOfListedOrganization = .established ∨
            e.actualControllerOfListedOrganization = .established) ∨
            (((e.candidateIsOrganization = .established ∧
                e.listedIndividualServesAsCandidateSeniorManager = .established) ∨
              (e.candidateIsOrganization = .established ∧
                (e.listedActorActuallyControlsCandidate = .established ∨
                  e.listedActorParticipatesInCandidateEstablishment = .established ∨
                  e.listedActorParticipatesInCandidateOperation = .established))))))) := by
  simp only [extendedEligible, FactStatus.and_eq_established_iff, or_yes, not_yes]

/-- 第四条路径与第五条路径在同一对象上互斥：已列单者不经第五条再入范围。 -/
theorem extended_excludes_already_listed (e : ExtendedCandidate)
    (h : extendedEligible e = .established) : e.alreadyArt4Listed = .negated :=
  ((extendedEligible_iff e).mp h).1

/-- 清单外且前三项关联均否定时，第四项任一关联成立，延伸资格与组织身份
同为成立、否定或未定。其余关联未核定不影响已成立的析取。 -/
theorem extended_item4_organization_status (e : ExtendedCandidate)
    (hl : e.alreadyArt4Listed = .negated)
    (hs : e.spouseOfListedIndividual = .negated)
    (hr : e.directRelativeOfListedIndividual = .negated)
    (hm : e.seniorManagerOfListedOrganization = .negated)
    (hc : e.actualControllerOfListedOrganization = .negated)
    (h3 : e.listedIndividualServesAsCandidateSeniorManager = .negated)
    (h4 : e.listedActorActuallyControlsCandidate = .established ∨
      e.listedActorParticipatesInCandidateEstablishment = .established ∨
      e.listedActorParticipatesInCandidateOperation = .established) :
    extendedEligible e = e.candidateIsOrganization := by
  rw [extendedEligible, hl, hs, hr, hm, hc, h3, and_neg_right,
    (or_yes _ _).mpr (h4.imp_right (or_yes _ _).mpr)]
  cases e.candidateIsOrganization <;> rfl

/-! ## 第六条：四项反制措施的授权范围 -/

/-- 第六条对象为第四条或第五条规定的个人、组织。 -/
@[legal_model] def countermeasureSubject (s : DiscriminatorySituation)
    (c : ListingCandidate) (e : ExtendedCandidate) : FactStatus :=
  (listingEligible s c).or (extendedEligible e)

@[legal_model] def visaMeasureWithin (subject : FactStatus) : FactStatus :=
  subject

@[legal_model] def propertyMeasureWithin (subject propertyInChina movable immovable otherKind : FactStatus) : FactStatus :=
  subject.and (propertyInChina.and (movable.or (immovable.or otherKind)))

@[legal_model] def transactionMeasureWithin (subject domesticActor transactionOrCooperation : FactStatus) : FactStatus :=
  subject.and (domesticActor.and transactionOrCooperation)

@[legal_model] def otherNecessaryMeasureWithin (subject necessary : FactStatus) : FactStatus :=
  subject.and necessary

@[legal_source] def art6Lead : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 6, "1"⟩
  quotation := "国务院有关部门可以按照各自职责和任务分工，对本法第四条、第五条规定的个人、组织，根据实际情况决定采取下列一种或者几种措施："

@[legal_source] def art6Item1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 6, "1"⟩
  quotation := "（一）不予签发签证、不准入境、注销签证或者驱逐出境；"

@[legal_source] def art6Item2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 6, "1"⟩
  quotation := "（二）查封、扣押、冻结在我国境内的动产、不动产和其他各类财产；"

@[legal_source] def art6Item3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 6, "1"⟩
  quotation := "（三）禁止或者限制我国境内的组织、个人与其进行有关交易、合作等活动；"

@[legal_source] def art6Item4 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 6, "1"⟩
  quotation := "（四）其他必要措施。"

@[legal_model] def measureModel :=
  LegalModel.mk
    { source := art6Lead, methods := [.literal, .systematic]
      supporting := [⟨art6Item1, .relatedProvision, "第一项签证入境类措施。"⟩,
        ⟨art6Item2, .relatedProvision, "第二项财产类措施，以财产在我国境内为限。"⟩,
        ⟨art6Item3, .relatedProvision, "第三项交易合作类措施，以我国境内组织、个人为行为主体。"⟩,
        ⟨art6Item4, .relatedProvision, "第四项开放列举，以必要性外部认定为前提。"⟩]
      conclusion := "对象须为第四条或第五条个人、组织。第二项财产须在我国境内且属动产、不动产或其他各类财产；第三项行为主体须为我国境内组织、个人且活动属交易、合作等；第四项须具必要性。"
      scopeNote := "四项可单选或组合（一种或者几种）；落入范围不表示已决定采取该措施。配套规定第七至九条对“其他各类财产”、活动领域与“其他必要措施”（含罚款）作列举但用“包括”作开放表述。"
      assumptions := ["第一项四种方式同属签证入境类，不另设区分条件。"]
      externalFacts := ["对象资格、财产所在地与类别、交易合作主体与活动性质、其他措施的必要性。"] }
    (countermeasureSubject, visaMeasureWithin, propertyMeasureWithin,
      transactionMeasureWithin, otherNecessaryMeasureWithin)

theorem countermeasureSubject_iff (s : DiscriminatorySituation) (c : ListingCandidate)
    (e : ExtendedCandidate) :
    countermeasureSubject s c e = .established ↔
      listingEligible s c = .established ∨ extendedEligible e = .established :=
  or_yes _ _

theorem visaMeasureWithin_iff (subject : FactStatus) :
    visaMeasureWithin subject = .established ↔ subject = .established :=
  Iff.rfl

/-- 第二项另要求财产在我国境内，境内未核定或财产类别未核定时整体未定。 -/
theorem propertyMeasureWithin_iff (subject propertyInChina movable immovable otherKind : FactStatus) :
    propertyMeasureWithin subject propertyInChina movable immovable otherKind = .established ↔
      subject = .established ∧ propertyInChina = .established ∧
        (movable = .established ∨ immovable = .established ∨ otherKind = .established) := by
  simp only [propertyMeasureWithin, FactStatus.and_eq_established_iff, or_yes]

theorem transactionMeasureWithin_iff (subject domesticActor transactionOrCooperation : FactStatus) :
    transactionMeasureWithin subject domesticActor transactionOrCooperation = .established ↔
      subject = .established ∧ domesticActor = .established ∧
        transactionOrCooperation = .established := by
  simp only [transactionMeasureWithin, FactStatus.and_eq_established_iff]

/-- 第四项开放列举：必要性未核定时不能断定落入或排除该项。 -/
theorem otherNecessaryMeasureWithin_iff (subject necessary : FactStatus) :
    otherNecessaryMeasureWithin subject necessary = .established ↔
      subject = .established ∧ necessary = .established := by
  simp only [otherNecessaryMeasureWithin, FactStatus.and_eq_established_iff]

/-! ## 第八条：暂停、变更、取消 -/

/-- 暂停、变更、取消三类处置共用同一触发条件：所依据的情形发生变化。 -/
@[legal_model, legal_action] inductive DispositionAction where
  | suspend | change | cancel
  deriving DecidableEq

@[legal_model] structure DispositionFacts where
  action : DispositionAction
  basisSituationChanged : FactStatus

@[legal_model] def dispositionWithinArt8 (r : DispositionFacts) : FactStatus :=
  match r.action with
  | .suspend => r.basisSituationChanged
  | .change => r.basisSituationChanged
  | .cancel => r.basisSituationChanged

@[legal_source] def art8 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 8, "1"⟩
  quotation := "采取反制措施所依据的情形发生变化的，国务院有关部门可以暂停、变更或者取消有关反制措施。"

@[legal_model] def dispositionActions : LegalModel (List DispositionAction) :=
  ⟨{ source := art8, methods := [.literal]
     conclusion := "第八条并列三种可选处置，分别保留暂停、变更和取消。"
     scopeNote := "仅列国务院有关部门对有关反制措施的处置种类，不判断情形变化或实际决定。" },
   [.suspend, .change, .cancel]⟩

@[legal_model] def dispositionMapping : LegalModel.EnumerationMapping dispositionActions where
  entries := [("暂停", [.suspend]), ("变更", [.change]), ("取消", [.cancel])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 共享词汇只投影上位动作，不能从 change 反推第八条的具体处置。 -/
@[legal_model] def dispositionConcepts :
    LegalModel (DispositionAction → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := art8, methods := [.literal]
     conclusion := "暂停暂时改变措施的执行状态，变更改变措施本身，二者仅在改变这一抽象层面共享 change。取消对应撤去有关措施的 revoke。"
     scopeNote := "只描述国务院有关部门对有关反制措施的动作成分。三种处置由本条枚举区分，授权条件仍由 dispositionWithinArt8 判断。" },
   fun
     | .suspend => [.change]
     | .change => [.change]
     | .cancel => [.revoke]⟩

@[legal_source] def implArt15 : LawSource.SourceText where
  provision := ⟨.pending "impl-anti-foreign-sanctions-2025" "实施《中华人民共和国反外国制裁法》的规定", "2025-03-23", 15, "2"⟩
  quotation := "作出采取反制措施决定的国务院有关部门根据评估结果或者根据对被采取反制措施的组织、个人申请事实和理由的审查情况，可以暂停、变更或者取消有关反制措施。"

@[legal_model] def dispositionModel : LegalModel (DispositionFacts → FactStatus) :=
  ⟨{ source := art8, methods := [.literal]
     conclusion := "所依据的情形发生变化时，暂停、变更、取消三种处置均落入第八条授权范围；情形未变化则三者皆不由此条进入。"
     scopeNote := "“可以”属裁量；本模型不判断情形是否实际变化。配套规定第十四、十五条另允许经申请审查或执行评估后暂停、变更、取消，路径宽于本条字面，待复核。"
     supporting := [⟨implArt15, .companionNorm, "配套规定第十五条第二款以评估结果或申请审查情况为依据，不纳入本法第八条的判断。"⟩]
     externalFacts := ["所依据情形是否变化、拟采取的处置种类。"] },
   dispositionWithinArt8⟩

theorem disposition_iff (r : DispositionFacts) :
    dispositionWithinArt8 r = .established ↔ r.basisSituationChanged = .established := by
  obtain ⟨act, changed⟩ := r
  cases act <;> exact Iff.rfl

/-! ## 第十一、十二条：国内执行、禁止协助与私人诉讼 -/

/-- 国内执行义务与禁止协助执行的对象范围不同：“我国境内的组织和个人”（第十一条）
与“任何组织和个人”（第十二条第一款）须分开核定，不合并为同一主体谓词。 -/
@[legal_model] structure DomesticConduct where
  domesticOrgOrIndividual : FactStatus
  countermeasureAdopted : FactStatus
  failedToExecuteCountermeasure : FactStatus
  foreignDiscriminatoryMeasure : FactStatus
  executedForeignMeasure : FactStatus
  assistedForeignMeasure : FactStatus

@[legal_model] structure ClaimFacts where
  claimantIsChineseCitizenOrOrganization : FactStatus
  lawfulRightsInfringed : FactStatus

@[legal_model] def art11Exposure (a : DomesticConduct) : FactStatus :=
  a.domesticOrgOrIndividual.and (a.countermeasureAdopted.and a.failedToExecuteCountermeasure)

@[legal_model] def art12ProhibitedConduct (a : DomesticConduct) : FactStatus :=
  a.foreignDiscriminatoryMeasure.and (a.executedForeignMeasure.or a.assistedForeignMeasure)

@[legal_model] def art12PrivateClaim (a : DomesticConduct) (f : ClaimFacts) : FactStatus :=
  (art12ProhibitedConduct a).and
    (f.claimantIsChineseCitizenOrOrganization.and f.lawfulRightsInfringed)

@[legal_source] def art11p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 11, "1"⟩
  quotation := "我国境内的组织和个人应当执行国务院有关部门采取的反制措施。"

@[legal_source] def art11p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 11, "2"⟩
  quotation := "对违反前款规定的组织和个人，国务院有关部门依法予以处理，限制或者禁止其从事相关活动。"

@[legal_source] def art12p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 12, "1"⟩
  quotation := "任何组织和个人均不得执行或者协助执行外国国家对我国公民、组织采取的歧视性限制措施。"

@[legal_source] def art12p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_048", "2021-06-10", 12, "2"⟩
  quotation := "组织和个人违反前款规定，侵害我国公民、组织合法权益的，我国公民、组织可以依法向人民法院提起诉讼，要求其停止侵害、赔偿损失。"

@[legal_model] def domesticModel :=
  LegalModel.mk
    { source := art11p1, methods := [.literal, .systematic]
      supporting := [⟨art11p2, .relatedProvision, "第十一条第二款处理与限制、禁止。"⟩,
        ⟨art12p1, .relatedProvision, "第十二条第一款禁止执行或协助执行。"⟩,
        ⟨art12p2, .relatedProvision, "第十二条第二款私人诉讼与停止侵害、赔偿损失。"⟩]
      conclusion := "境内组织或个人在反制措施已采取后不执行，构成第十一条第二款处理与限制、禁止的对象；执行或协助执行外国歧视性限制措施构成第十二条第一款禁止行为，并侵害我国公民、组织合法权益时产生第二款停止侵害、赔偿损失的诉讼请求范围。"
      scopeNote := "第十一条主体限我国境内组织和个人，第十二条第一款为任何组织和个人，范围不同。配套规定第十三条列举不执行反制措施的处理方式，第九条将罚款列为本法第六条第四项的其他必要措施，本模型不设数额。"
      externalFacts := ["行为人所在地与身份、反制措施是否已采取、未执行或执行协助的事实、外国措施的歧视性、被侵害人身份与权益受侵害事实。"] }
    (art11Exposure, art12ProhibitedConduct, art12PrivateClaim)

theorem art11Exposure_iff (a : DomesticConduct) :
    art11Exposure a = .established ↔
      a.domesticOrgOrIndividual = .established ∧ a.countermeasureAdopted = .established ∧
        a.failedToExecuteCountermeasure = .established := by
  simp only [art11Exposure, FactStatus.and_eq_established_iff]

theorem art12Prohibited_iff (a : DomesticConduct) :
    art12ProhibitedConduct a = .established ↔
      a.foreignDiscriminatoryMeasure = .established ∧
        (a.executedForeignMeasure = .established ∨ a.assistedForeignMeasure = .established) := by
  simp only [art12ProhibitedConduct, FactStatus.and_eq_established_iff, or_yes]

theorem art12PrivateClaim_iff (a : DomesticConduct) (f : ClaimFacts) :
    art12PrivateClaim a f = .established ↔
      art12ProhibitedConduct a = .established ∧
        f.claimantIsChineseCitizenOrOrganization = .established ∧
        f.lawfulRightsInfringed = .established := by
  simp only [art12PrivateClaim, FactStatus.and_eq_established_iff]

/-- 仅有禁止行为而无合法权益侵害时，不产生第十二条第二款的请求范围。 -/
theorem claim_negated_of_not_infringed (a : DomesticConduct) (f : ClaimFacts)
    (h : f.lawfulRightsInfringed = .negated) :
    art12PrivateClaim a f = .negated := by
  rw [art12PrivateClaim, h, and_neg_right, and_neg_right]

/-! ## 合成边界回归 -/

example :
    let s : DiscriminatorySituation :=
      ⟨.established, .established, .established, .established, .established⟩
    let c : ListingCandidate :=
      ⟨.negated, .established, .negated, .established, .negated, .negated, .established⟩
    discriminatorySituation s = .established ∧
      listingEligible s c = .established ∧
      listingEligible s { c with directParticipation := .negated, indirectParticipation := .negated } = .negated ∧
      listingEligible s { c with individual := .negated, organization := .negated } = .negated ∧
      listingEligible { s with interferesInternalAffairs := .negated } c = .negated ∧
      listingEligible { s with containmentOrSuppression := .undetermined } c = .undetermined := by
  decide

example :
    let e : ExtendedCandidate :=
      ⟨.negated, .established, .negated, .negated, .negated, .negated, .negated,
        .negated, .negated, .negated⟩
    extendedEligible e = .established ∧
      extendedEligible { e with alreadyArt4Listed := .established } = .negated ∧
      extendedEligible { e with spouseOfListedIndividual := .negated, seniorManagerOfListedOrganization := .established } = .established ∧
      extendedEligible { e with spouseOfListedIndividual := .negated, candidateIsOrganization := .negated, listedIndividualServesAsCandidateSeniorManager := .established } = .negated ∧
      extendedEligible { e with spouseOfListedIndividual := .negated, candidateIsOrganization := .established, listedIndividualServesAsCandidateSeniorManager := .established } = .established := by
  decide

-- 仅运营关联成立时逐一核对组织身份。组织身份已否定时，关联未定也不能使该项未定。
example :
    let e : ExtendedCandidate :=
      ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated,
        .negated, .negated, .established⟩
    extendedEligible e = .negated ∧
      extendedEligible { e with candidateIsOrganization := .established } = .established ∧
      extendedEligible { e with candidateIsOrganization := .undetermined } = .undetermined ∧
      extendedEligible { e with listedActorParticipatesInCandidateOperation := .undetermined } = .negated := by
  decide

example :
    propertyMeasureWithin .established .negated .established .negated .negated = .negated ∧
    propertyMeasureWithin .established .established .negated .negated .established = .established ∧
    propertyMeasureWithin .established .undetermined .established .negated .negated = .undetermined ∧
    transactionMeasureWithin .established .negated .established = .negated ∧
    transactionMeasureWithin .established .established .established = .established ∧
    otherNecessaryMeasureWithin .established .undetermined = .undetermined ∧
    visaMeasureWithin .established = .established := by
  decide

example :
    dispositionWithinArt8 ⟨.cancel, .negated⟩ = .negated ∧
    dispositionWithinArt8 ⟨.suspend, .undetermined⟩ = .undetermined ∧
    dispositionWithinArt8 ⟨.change, .established⟩ = .established := by
  decide

example :
    let a : DomesticConduct :=
      ⟨.established, .established, .established, .established, .established, .negated⟩
    let f : ClaimFacts := ⟨.established, .established⟩
    art11Exposure a = .established ∧
      art11Exposure { a with countermeasureAdopted := .negated } = .negated ∧
      art12ProhibitedConduct a = .established ∧
      art12PrivateClaim a f = .established ∧
      art12PrivateClaim a { f with lawfulRightsInfringed := .negated } = .negated ∧
      art12PrivateClaim { a with foreignDiscriminatoryMeasure := .negated } f = .negated := by
  decide

end CnLaw.Semantics.AntiForeignSanctions
