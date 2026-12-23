import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公证法》总则、公证机构设立与业务及公证员任免（增补语义模型）

正式法名：《中华人民共和国公证法》（`cn_04_047`，2017 年 9 月 1 日第十二届全国人大常委会第二十九次会议修正，2018 年 1 月 1 日施行）。
权威文本依据：全国人大网公布文本与仓库固定镜像 `china-law-mirror/法律/公证法`。

## 阅读导航
本模块补齐 `Notarization.Practice`（第 8、18–20、23(1.1)、24(1.2)、25、31 条）之外的第一章至第三章全部未覆盖实质规范：
- 第一章总则：第 2 条公证法定界定、第 3 条三项原则、第 4 条两级公证协会（对照律师法第 47 条无设区的市级协会）、第 5 条司法行政三类监督指导对象；
- 第二章公证机构：第 6 条非营利独立民事责任证明机构定位、第 7 条五类区划布局与不层层设立原则、第 9 条两级审批颁证程序、第 10 条三年以上执业经历负责人推选核准备案、第 11 条十一项公证事项枚举与法定必须公证、第 12 条五项公证事务枚举、第 13 条公证机构六项禁止行为、第 14 条内部管理与过错追责制度、第 15 条强制执业责任保险；
- 第三章公证员：第 16 条公证员法定界定、第 17 条省级配备方案核定与报备、第 21 条四阶段任命与颁证程序、第 22 条公证员职责与法定任免程序保障、第 23 条公证员九项完整禁止行为枚举、第 24 条四项完整法定免职事由与三级提请程序。

## 口径与边界
- 所有事实要件均采用三值 `FactStatus` 或 `Option Nat`，缺失证据保持未定。
- 第 1 条立法目的与第 47 条 2006 年原施行日留存条款不作浅层占位登记。
-/

namespace CnLaw.Semantics.Administrative.LawyersAndNotarization.NotaryInstitutionsAndStatus
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值否定成立的充要条件，不涉及具体法条判断"]
private theorem fs_not_eq_established (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取成立的充要条件，不涉及具体法条判断"]
private theorem fs_or_eq_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "含端点自然数下界测试，缺数保留未定"]
private def reachesYears (minYears : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some y => .ofBool (decide (minYears ≤ y))

@[legal_auxiliary "自然数下界测试成立的充要条件"]
private theorem reachesYears_iff (k : Nat) (v : Option Nat) :
    reachesYears k v = .established ↔ ∃ n, v = some n ∧ k ≤ n := by
  cases v with
  | none => simp [reachesYears]
  | some n => by_cases h : k ≤ n <;> simp [reachesYears, h, FactStatus.ofBool]

/-! ## 第一章 总则（第 2–5 条） -/

/-- 第 2 条公证证明的三类法定对象枚举。 -/
@[legal_model, legal_non_action] inductive NotarizationObject where
  | civilJuristicAct | legallySignificantFact | legalDocument
  deriving DecidableEq, Repr

@[legal_model] def notarizationObjects : LegalModel (List NotarizationObject) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 2 "1"
        "公证是公证机构根据自然人、法人或者其他组织的申请，依照法定程序对民事法律行为、有法律意义的事实和文书的真实性、合法性予以证明的活动。"
     methods := [.literal]
     conclusion := "公证法定证明对象为民事法律行为、有法律意义的事实和文书三类。"
     scopeNote := "仅界定公证证明对象类别；具体业务事项另见第 11 条。" },
   [.civilJuristicAct, .legallySignificantFact, .legalDocument]⟩

@[legal_model] def notarizationObjectsTerms :
    LegalModel.EnumerationMapping notarizationObjects :=
  { entries := [
      ("民事法律行为", [.civilJuristicAct]),
      ("有法律意义的事实", [.legallySignificantFact]),
      ("文书", [.legalDocument])] }

/-- 第 2 条公证行为法定构成要件输入。 -/
@[legal_model] structure NotarizationDefinitionFacts where
  performedByNotaryOffice : FactStatus
  uponApplicantRequest : FactStatus
  followsStatutoryProcedure : FactStatus
  objectKind : NotarizationObject
  certifiesAuthenticity : FactStatus
  certifiesLawfulness : FactStatus

@[legal_model] def notarizationDefinition : LegalModel (NotarizationDefinitionFacts → FactStatus) :=
  ⟨{ source := notarizationObjects.reading.source
     methods := [.literal]
     conclusion := "合法公证须由公证机构依申请、依程序对三类法定对象同时证明其真实性与合法性。"
     scopeNote := "真实性与合法性均须查核，缺一不构成本条法定证明要求。"
     externalFacts := ["主体是否为公证机构、是否依当事人申请、是否循法定程序、对象类别、真实性与合法性审查状态。"] },
   fun f => FactStatus.all [f.performedByNotaryOffice, f.uponApplicantRequest,
     f.followsStatutoryProcedure, .ofBool (notarizationObjects.expected.contains f.objectKind),
     f.certifiesAuthenticity, f.certifiesLawfulness]⟩

theorem notarization_definition_iff (f : NotarizationDefinitionFacts) :
    notarizationDefinition.expected f = .established ↔
      f.performedByNotaryOffice = .established ∧ f.uponApplicantRequest = .established ∧
      f.followsStatutoryProcedure = .established ∧
      f.certifiesAuthenticity = .established ∧ f.certifiesLawfulness = .established := by
  cases hk : f.objectKind <;>
    simp [notarizationDefinition, notarizationObjects, hk, FactStatus.all,
      FactStatus.and_eq_established_iff, FactStatus.ofBool]

/-- 第 3 条公证机构办理公证的三项法定原则。 -/
@[legal_model] def notarizationPrinciples :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 3 "1"
        "公证机构办理公证，应当遵守法律，坚持客观、公正的原则。"
     methods := [.literal]
     conclusion := "办理公证须同时满足遵守法律、客观、公正三项原则。"
     scopeNote := "仅核原则合取，不替代具体办证程序规则。"
     externalFacts := ["是否遵守法律、是否坚持客观原则、是否坚持公正原则。"] },
   fun abidesLaw objective impartial => FactStatus.all [abidesLaw, objective, impartial]⟩

theorem notarization_principles_iff (l o i : FactStatus) :
    notarizationPrinciples.expected l o i = .established ↔
      l = .established ∧ o = .established ∧ i = .established := by
  simp only [notarizationPrinciples, FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第 4 条公证协会两级设置与自律监督（仅全国和省级，不含设区的市级）。 -/
@[legal_model, legal_non_action] inductive NotaryAssociationTier where
  | national | provincial
  deriving DecidableEq, Repr

@[legal_model] def notaryAssociationTiers : LegalModel (List NotaryAssociationTier) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 4 "1"
        "全国设立中国公证协会，省、自治区、直辖市设立地方公证协会。中国公证协会和地方公证协会是社会团体法人。中国公证协会章程由会员代表大会制定，报国务院司法行政部门备案。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 4 "2"
        "公证协会是公证业的自律性组织，依据章程开展活动，对公证机构、公证员的执业活动进行监督。",
        .relatedProvision, "公证协会自律定位与对公证机构及公证员的监督职责。"⟩]
     conclusion := "公证协会依法仅分全国与省级两级设置，全国章程由会员代表大会制定并报国务院司法行政部门备案。"
     scopeNote := "与《律师法》第 47 条设区的市可设地方律协及第 48 条地方章程备案形成对比。" },
   [.national, .provincial]⟩

@[legal_model] def notaryAssociationTiersTerms :
    LegalModel.EnumerationMapping notaryAssociationTiers :=
  { entries := [
      ("全国设立中国公证协会", [.national]),
      ("省、自治区、直辖市设立地方公证协会", [.provincial])] }

@[legal_model] def notaryAssociationGovernance :
    LegalModel (NotaryAssociationTier → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := notaryAssociationTiers.reading.source
     methods := [.literal]
     supporting := notaryAssociationTiers.reading.supporting
     conclusion := "核验两级公证协会依法设立、全国章程由会员代表大会制定并报国务院司法行政部门备案、依章程监督公证机构和公证员。"
     scopeNote := "省级地方公证协会章程备案程序原文未在本条单独明文规定。"
     externalFacts := ["协会层级、全国章程是否经会员代表大会制定并报备案、是否依章程开展自律监督。"] },
   fun tier nationalCharterAdopted nationalCharterFiled supervisesByCharter =>
     match tier with
     | .national => FactStatus.all [nationalCharterAdopted, nationalCharterFiled, supervisesByCharter]
     | .provincial => supervisesByCharter⟩

theorem notary_association_governance_iff (t : NotaryAssociationTier) (a f s : FactStatus) :
    notaryAssociationGovernance.expected t a f s = .established ↔
      (t = .national ∧ a = .established ∧ f = .established ∧ s = .established) ∨
      (t = .provincial ∧ s = .established) := by
  cases t <;> simp [notaryAssociationGovernance, FactStatus.all,
    FactStatus.and_eq_established_iff]

/-- 第 5 条司法行政部门监督、指导的三类公证行业对象。 -/
@[legal_model, legal_non_action] inductive NotarySupervisionTarget where
  | notaryOffice | notary | notaryAssociation
  deriving DecidableEq, Repr

@[legal_model] def notarySupervisionTargets : LegalModel (List NotarySupervisionTarget) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 5 "1"
        "司法行政部门依照本法规定对公证机构、公证员和公证协会进行监督、指导。"
     methods := [.literal]
     conclusion := "司法行政部门依法监督、指导公证机构、公证员和公证协会三类主体。"
     scopeNote := "仅界定监督指导对象范围，具体行政层级与处罚权限由分则决定。" },
   [.notaryOffice, .notary, .notaryAssociation]⟩

@[legal_model] def notarySupervisionTargetsTerms :
    LegalModel.EnumerationMapping notarySupervisionTargets :=
  { entries := [
      ("公证机构", [.notaryOffice]),
      ("公证员", [.notary]),
      ("公证协会", [.notaryAssociation])] }

@[legal_model] def notaryJusticeSupervision :
    LegalModel (FactStatus → NotarySupervisionTarget → FactStatus → FactStatus) :=
  ⟨{ source := notarySupervisionTargets.reading.source
     methods := [.literal]
     conclusion := "司法行政部门依照本法对上述三类主体实施监督、指导。"
     scopeNote := "须同时确认机关属性及依法定职权行为。"
     externalFacts := ["司法行政部门身份及监督指导行为是否依照本法。"] },
   fun isJusticeAdmin target accordingToLaw =>
     FactStatus.all [isJusticeAdmin,
       .ofBool (notarySupervisionTargets.expected.contains target), accordingToLaw]⟩

theorem notary_justice_supervision_iff (j l : FactStatus) (t : NotarySupervisionTarget) :
    notaryJusticeSupervision.expected j t l = .established ↔
      j = .established ∧ l = .established := by
  cases t <;> simp [notaryJusticeSupervision, notarySupervisionTargets, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.ofBool]

/-! ## 第二章 公证机构（第 6、7、9–15 条） -/

/-- 第 6 条公证机构的四项法定属性输入。 -/
@[legal_model] structure NotaryOfficeNatureFacts where
  establishedByLaw : FactStatus
  nonProfit : FactStatus
  independentFunction : FactStatus
  bearsCivilLiability : FactStatus

@[legal_model] def notaryOfficeNature : LegalModel (NotaryOfficeNatureFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 6 "1"
        "公证机构是依法设立，不以营利为目的，依法独立行使公证职能、承担民事责任的证明机构。"
     methods := [.literal]
     conclusion := "公证机构须同时具备依法设立、非营利性、依法独立行使公证职能和独立承担民事责任四项特征。"
     scopeNote := "赔偿责任与追偿细则另见第 43 条。"
     externalFacts := ["设立合法性、非营利属性、职能独立性及民事责任主体资格。"] },
   fun f => FactStatus.all [f.establishedByLaw, f.nonProfit,
     f.independentFunction, f.bearsCivilLiability]⟩

theorem notary_office_nature_iff (f : NotaryOfficeNatureFacts) :
    notaryOfficeNature.expected f = .established ↔
      f.establishedByLaw = .established ∧ f.nonProfit = .established ∧
      f.independentFunction = .established ∧ f.bearsCivilLiability = .established := by
  simp only [notaryOfficeNature, FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第 7 条公证机构可设立的五类行政区划单位枚举。 -/
@[legal_model, legal_non_action] inductive NotarySetupDivision where
  | county | countyLevelCity | prefectureLevelCity | directMunicipality | municipalDistrict
  deriving DecidableEq, Repr

@[legal_model] def notarySetupDivisions : LegalModel (List NotarySetupDivision) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 7 "1"
        "公证机构按照统筹规划、合理布局的原则，可以在县、不设区的市、设区的市、直辖市或者市辖区设立；在设区的市、直辖市可以设立一个或者若干个公证机构。公证机构不按行政区划层层设立。"
     methods := [.literal]
     conclusion := "公证机构可在五类行政区划设立；设区的市与直辖市可设一个或多个，且不按行政区划层层设立。"
     scopeNote := "注意本条允许在县及不设区的市设立公证机构，而第 41、42 条未赋予县级司法行政部门处罚权。" },
   [.county, .countyLevelCity, .prefectureLevelCity, .directMunicipality, .municipalDistrict]⟩

@[legal_model] def notarySetupDivisionsTerms :
    LegalModel.EnumerationMapping notarySetupDivisions :=
  { entries := [
      ("县", [.county]),
      ("不设区的市", [.countyLevelCity]),
      ("设区的市", [.prefectureLevelCity]),
      ("直辖市", [.directMunicipality]),
      ("市辖区", [.municipalDistrict])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

@[legal_model] def notaryOfficeLayout :
    LegalModel (NotarySetupDivision → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := notarySetupDivisions.reading.source
     methods := [.literal]
     conclusion := "在设区的市或直辖市允许设立 1 个或多个（≥ 1）公证机构；其他允许区划须符合统筹规划合理布局且不强制层层设立。"
     scopeNote := "本模型核验区划适格性与多机构设立的明文授权，不替代省级统筹规划审批。"
     externalFacts := ["设立地行政区划类型、拟设机构数量及是否符合统筹规划合理布局。"] },
   fun div count planned =>
     let countOk := match count with
       | none => FactStatus.undetermined
       | some n =>
         match div with
         | .prefectureLevelCity | .directMunicipality => .ofBool (decide (1 ≤ n))
         | _ => .ofBool (decide (n = 1))
     planned.and countOk⟩

theorem notary_office_layout_iff (d : NotarySetupDivision) (n : Nat) (p : FactStatus) :
    notaryOfficeLayout.expected d (some n) p = .established ↔
      p = .established ∧
      match d with
      | .prefectureLevelCity | .directMunicipality => 1 ≤ n
      | _ => n = 1 := by
  have hof (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  cases d <;> simp [notaryOfficeLayout, FactStatus.and_eq_established_iff, hof]

/-- 第 9 条设立公证机构的两级审批与颁证程序。 -/
@[legal_model] def notaryOfficeApproval :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 9 "1"
        "设立公证机构，由所在地的司法行政部门报省、自治区、直辖市人民政府司法行政部门按照规定程序批准后，颁发公证机构执业证书。"
     methods := [.literal]
     conclusion := "设立公证机构须经所在地司法行政部门报送、省级司法行政部门按规定程序批准，并颁发公证机构执业证书。"
     scopeNote := "第 8 条实体设立条件见 `Notarization.Practice`；本条核审批与颁证程序链条。"
     externalFacts := ["所在地司法行政部门报送、省级司法行政部门批准及执业证书颁发事实。"] },
   fun submittedByLocal approvedByProvincial certificateIssued =>
     FactStatus.all [submittedByLocal, approvedByProvincial, certificateIssued]⟩

theorem notary_office_approval_iff (s a c : FactStatus) :
    notaryOfficeApproval.expected s a c = .established ↔
      s = .established ∧ a = .established ∧ c = .established := by
  simp only [notaryOfficeApproval, FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第 10 条公证机构负责人任职条件（3 年以上执业经历）、推选、核准与省级备案。 -/
@[legal_model] structure NotaryHeadFacts where
  isNotary : FactStatus
  practiceYears : Option Nat
  electedByPeers : FactStatus
  approvedByLocalJustice : FactStatus
  filedWithProvincialJustice : FactStatus

@[legal_model] def notaryOfficeHead : LegalModel (NotaryHeadFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 10 "1"
        "公证机构的负责人应当在有三年以上执业经历的公证员中推选产生，由所在地的司法行政部门核准，报省、自治区、直辖市人民政府司法行政部门备案。"
     methods := [.literal]
     conclusion := "公证机构负责人须为具有 3 年以上（含 3 年）执业经历的公证员，经推选产生、所在地司法行政部门核准并报省级司法行政部门备案。"
     scopeNote := "年数缺失保留未定；2 年不足，3 年达线。"
     externalFacts := ["公证员身份、已满完整执业年数、推选产生、所在地核准及报省级备案事实。"] },
   fun f => FactStatus.all [f.isNotary, reachesYears 3 f.practiceYears,
     f.electedByPeers, f.approvedByLocalJustice, f.filedWithProvincialJustice]⟩

theorem notary_office_head_iff (f : NotaryHeadFacts) :
    notaryOfficeHead.expected f = .established ↔
      f.isNotary = .established ∧ (∃ y, f.practiceYears = some y ∧ 3 ≤ y) ∧
      f.electedByPeers = .established ∧ f.approvedByLocalJustice = .established ∧
      f.filedWithProvincialJustice = .established := by
  simp only [notaryOfficeHead, FactStatus.all, FactStatus.and_eq_established_iff,
    reachesYears_iff, and_true]

/-- 第 11 条公证机构办理的十一类公证事项枚举。 -/
@[legal_model, legal_non_action] inductive NotarizationMatter where
  | contract | inheritance | mandateDeclarationGiftWill | propertyDivision
  | biddingAndAuction | marriageKinshipAdoption | civilStatusAndRecords
  | corporateCharter | evidencePreservation | signatureSealDateAndCopy
  | otherVoluntaryMatter
  deriving DecidableEq, Repr

@[legal_model] def notarizationMatters : LegalModel (List NotarizationMatter) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 11 "1"
        "根据自然人、法人或者其他组织的申请，公证机构办理下列公证事项："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 11 "1.1" "（一）合同；", .relatedProvision, "合同。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 11 "1.2" "（二）继承；", .relatedProvision, "继承。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 11 "1.3" "（三）委托、声明、赠与、遗嘱；", .relatedProvision, "单方及赠与行为。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 11 "1.4" "（四）财产分割；", .relatedProvision, "财产分割。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 11 "1.5" "（五）招标投标、拍卖；", .relatedProvision, "招投标与拍卖。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 11 "1.6" "（六）婚姻状况、亲属关系、收养关系；", .relatedProvision, "身份亲属收养关系。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 11 "1.7" "（七）出生、生存、死亡、身份、经历、学历、学位、职务、职称、有无违法犯罪记录；", .relatedProvision, "人身及履历事实。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 11 "1.8" "（八）公司章程；", .relatedProvision, "公司章程。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 11 "1.9" "（九）保全证据；", .relatedProvision, "保全证据。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 11 "1.10" "（十）文书上的签名、印鉴、日期，文书的副本、影印本与原本相符；", .relatedProvision, "签章日期与文本相符。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 11 "1.11" "（十一）自然人、法人或者其他组织自愿申请办理的其他公证事项。", .relatedProvision, "开放兜底自愿申请事项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 11 "2" "法律、行政法规规定应当公证的事项，有关自然人、法人或者其他组织应当向公证机构申请办理公证。", .relatedProvision, "法定必须公证义务。"⟩]
     conclusion := "完整列举十类具体公证事项及第十一项自愿兜底事项；法律或行政法规明定应当公证时转为强制申请义务。"
     scopeNote := "仅核业务范围与自愿/法定强制区分，具体受理审查见第四章。" },
   [.contract, .inheritance, .mandateDeclarationGiftWill, .propertyDivision,
    .biddingAndAuction, .marriageKinshipAdoption, .civilStatusAndRecords,
    .corporateCharter, .evidencePreservation, .signatureSealDateAndCopy,
    .otherVoluntaryMatter]⟩

@[legal_model] def notarizationMattersTerms :
    LegalModel.EnumerationMapping notarizationMatters :=
  { entries := [
      ("合同", [.contract]),
      ("继承", [.inheritance]),
      ("委托、声明、赠与、遗嘱", [.mandateDeclarationGiftWill]),
      ("财产分割", [.propertyDivision]),
      ("招标投标、拍卖", [.biddingAndAuction]),
      ("婚姻状况、亲属关系、收养关系", [.marriageKinshipAdoption]),
      ("出生、生存、死亡、身份、经历、学历、学位、职务、职称、有无违法犯罪记录", [.civilStatusAndRecords]),
      ("公司章程", [.corporateCharter]),
      ("保全证据", [.evidencePreservation]),
      ("文书上的签名、印鉴、日期，文书的副本、影印本与原本相符", [.signatureSealDateAndCopy]),
      ("自然人、法人或者其他组织自愿申请办理的其他公证事项", [.otherVoluntaryMatter])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

@[legal_model] def mandatoryNotarizationDuty :
    LegalModel (FactStatus → FactStatus → NotarizationMatter → FactStatus × FactStatus) :=
  ⟨{ source := notarizationMatters.reading.source
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 11 "2"
        "法律、行政法规规定应当公证的事项，有关自然人、法人或者其他组织应当向公证机构申请办理公证。",
        .relatedProvision, "仅法律与行政法规可设定必须公证义务。"⟩]
     conclusion := "输出（是否属第 11 条公证事项范围，是否负有法律或行政法规设定的应当申请公证义务）。"
     scopeNote := "部门规章或地方文件不得单独创设本条第二款所称法定必须公证义务。"
     externalFacts := ["是否存在适用法律或行政法规规定应当公证、事项类别。"] },
   fun requiredByStatute requiredByAdminReg matter =>
     (.ofBool (notarizationMatters.expected.contains matter),
      requiredByStatute.or requiredByAdminReg)⟩

theorem notarization_matters_and_mandatory_iff (s r : FactStatus) (m : NotarizationMatter) :
    (mandatoryNotarizationDuty.expected s r m).1 = .established ∧
    ((mandatoryNotarizationDuty.expected s r m).2 = .established ↔
      s = .established ∨ r = .established) := by
  cases m <;>
    simp [mandatoryNotarizationDuty, notarizationMatters, FactStatus.ofBool, fs_or_eq_established]

/-- 第 12 条公证机构可以办理的五类公证事务枚举。 -/
@[legal_model, legal_non_action] inductive NotaryAncillaryAffair where
  | statutoryRegistration | escrowDeposit | custodyOfWillsOrAssets
  | draftRelatedDocuments | notaryLegalConsultation
  deriving DecidableEq, Repr

@[legal_model] def notaryAncillaryAffairs : LegalModel (List NotaryAncillaryAffair) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 12 "1"
        "根据自然人、法人或者其他组织的申请，公证机构可以办理下列事务："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 12 "1.1" "（一）法律、行政法规规定由公证机构登记的事务；", .relatedProvision, "法定登记事务。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 12 "1.2" "（二）提存；", .relatedProvision, "提存事务。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 12 "1.3" "（三）保管遗嘱、遗产或者其他与公证事项有关的财产、物品、文书；", .relatedProvision, "保管事务。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 12 "1.4" "（四）代写与公证事项有关的法律事务文书；", .relatedProvision, "代写相关文书。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 12 "1.5" "（五）提供公证法律咨询。", .relatedProvision, "公证法律咨询。"⟩]
     conclusion := "明列公证机构依申请可办理的五类非出证配套公证事务；第（一）项须有法律或行政法规授权，第（三）（四）项须与公证事项有关。"
     scopeNote := "“可以办理”系授权性规范，不替代具体提存、登记细则。" },
   [.statutoryRegistration, .escrowDeposit, .custodyOfWillsOrAssets,
    .draftRelatedDocuments, .notaryLegalConsultation]⟩

@[legal_model] def notaryAncillaryAffairsTerms :
    LegalModel.EnumerationMapping notaryAncillaryAffairs :=
  { entries := [
      ("法律、行政法规规定由公证机构登记的事务", [.statutoryRegistration]),
      ("提存", [.escrowDeposit]),
      ("保管遗嘱、遗产或者其他与公证事项有关的财产、物品、文书", [.custodyOfWillsOrAssets]),
      ("代写与公证事项有关的法律事务文书", [.draftRelatedDocuments]),
      ("提供公证法律咨询", [.notaryLegalConsultation])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

@[legal_model] def ancillaryAffairAuthorized :
    LegalModel (FactStatus → NotaryAncillaryAffair → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := notaryAncillaryAffairs.reading.source
     methods := [.literal]
     supporting := notaryAncillaryAffairs.reading.supporting
     conclusion := "依申请办理五类事务时，第（一）项须核法律或行政法规规定，第（三）（四）项须核与公证事项的关联性。"
     scopeNote := "仅核第 12 条授权条件。"
     externalFacts := ["是否依当事人申请、是否属法律行政法规规定登记事务、是否与公证事项有关。"] },
   fun requested affair hasLawOrRegBasis relatedToNotaryMatter =>
     let cond := match affair with
       | .statutoryRegistration => hasLawOrRegBasis
       | .custodyOfWillsOrAssets | .draftRelatedDocuments => relatedToNotaryMatter
       | .escrowDeposit | .notaryLegalConsultation => .established
     requested.and cond⟩

theorem ancillary_affair_authorized_iff (req law rel : FactStatus) (a : NotaryAncillaryAffair) :
    ancillaryAffairAuthorized.expected req a law rel = .established ↔
      req = .established ∧
      match a with
      | .statutoryRegistration => law = .established
      | .custodyOfWillsOrAssets | .draftRelatedDocuments => rel = .established
      | .escrowDeposit | .notaryLegalConsultation => True := by
  cases a <;> simp [ancillaryAffairAuthorized, FactStatus.and_eq_established_iff]

/-- 第 13 条公证机构六项禁止行为枚举。 -/
@[legal_model, legal_non_action] inductive OfficeProhibitedAct where
  | falseOrUnlawfulCertificate | damageOrTamperArchives | unfairSolicitation
  | leakSecretOrPrivacy | illegalFeeCollection | otherProhibitedAct
  deriving DecidableEq, Repr

@[legal_model] def officeProhibitedActs : LegalModel (List OfficeProhibitedAct) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 13 "1"
        "公证机构不得有下列行为："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 13 "1.1" "（一）为不真实、不合法的事项出具公证书；", .relatedProvision, "对应第 42 条第（二）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 13 "1.2" "（二）毁损、篡改公证文书或者公证档案；", .relatedProvision, "对应第 42 条第（四）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 13 "1.3" "（三）以诋毁其他公证机构、公证员或者支付回扣、佣金等不正当手段争揽公证业务；", .relatedProvision, "对应第 41 条第（一）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 13 "1.4" "（四）泄露在执业活动中知悉的国家秘密、商业秘密或者个人隐私；", .relatedProvision, "对应第 42 条第（五）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 13 "1.5" "（五）违反规定的收费标准收取公证费；", .relatedProvision, "对应第 41 条第（二）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 13 "1.6" "（六）法律、法规、国务院司法行政部门规定禁止的其他行为。", .relatedProvision, "开放兜底禁止。"⟩]
     conclusion := "公证机构实施六项禁止行为之一即构成违法；其中（三）（五）对应第 41 条罚则，（一）（二）（四）对应第 42 条罚则。"
     scopeNote := "仅核行为禁止，处罚幅度见 NotaryProcedureAndLiability。" },
   [.falseOrUnlawfulCertificate, .damageOrTamperArchives, .unfairSolicitation,
    .leakSecretOrPrivacy, .illegalFeeCollection, .otherProhibitedAct]⟩

@[legal_model] def officeProhibitedActsTerms :
    LegalModel.EnumerationMapping officeProhibitedActs :=
  { entries := [
      ("为不真实、不合法的事项出具公证书", [.falseOrUnlawfulCertificate]),
      ("毁损、篡改公证文书或者公证档案", [.damageOrTamperArchives]),
      ("以诋毁其他公证机构、公证员或者支付回扣、佣金等不正当手段争揽公证业务", [.unfairSolicitation]),
      ("泄露在执业活动中知悉的国家秘密、商业秘密或者个人隐私", [.leakSecretOrPrivacy]),
      ("违反规定的收费标准收取公证费", [.illegalFeeCollection]),
      ("法律、法规、国务院司法行政部门规定禁止的其他行为", [.otherProhibitedAct])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

@[legal_model] def officeProhibitionHit :
    LegalModel (FactStatus → (OfficeProhibitedAct → FactStatus) → FactStatus) :=
  ⟨{ source := officeProhibitedActs.reading.source
     methods := [.literal]
     supporting := officeProhibitedActs.reading.supporting
     conclusion := "公证机构实施六项禁止行为任一项即命中第 13 条禁令。"
     scopeNote := "非公证机构返回未定。"
     externalFacts := ["公证机构主体身份及六项行为的事实状态。"] },
   fun isOffice act =>
     match isOffice with
     | .established => (officeProhibitedActs.expected.map act).foldr FactStatus.or .negated
     | _ => .undetermined⟩

theorem office_prohibition_art13_iff (isOffice : FactStatus) (act : OfficeProhibitedAct → FactStatus) :
    officeProhibitionHit.expected isOffice act = .established ↔
      isOffice = .established ∧ ∃ a : OfficeProhibitedAct, act a = .established := by
  cases isOffice with
  | negated => simp [officeProhibitionHit]
  | undetermined => simp [officeProhibitionHit]
  | established =>
    simp only [officeProhibitionHit, officeProhibitedActs, List.map, List.foldr,
      fs_or_eq_established, true_and]
    constructor
    · intro h
      rcases h with h | h | h | h | h | h | h
      · exact ⟨.falseOrUnlawfulCertificate, h⟩
      · exact ⟨.damageOrTamperArchives, h⟩
      · exact ⟨.unfairSolicitation, h⟩
      · exact ⟨.leakSecretOrPrivacy, h⟩
      · exact ⟨.illegalFeeCollection, h⟩
      · exact ⟨.otherProhibitedAct, h⟩
      · cases h
    · intro ⟨a, ha⟩
      cases a <;> simp [ha]

/-- 第 14 条公证机构内部管理制度、执业监督与过错追责制度。 -/
@[legal_model] structure OfficeGovernanceFacts where
  businessFinanceAssetSystems : FactStatus
  supervisesNotaryPractice : FactStatus
  faultAccountabilitySystem : FactStatus

@[legal_model] def officeInternalGovernance : LegalModel (OfficeGovernanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 14 "1"
        "公证机构应当建立业务、财务、资产等管理制度，对公证员的执业行为进行监督，建立执业过错责任追究制度。"
     methods := [.literal]
     conclusion := "公证机构须同时建立业务/财务/资产管理制度、对公证员执业实施监督、并建立执业过错责任追究制度。"
     scopeNote := "三项义务累计适用，缺一不合本条要求。"
     externalFacts := ["管理制度建设、执业监督落实及执业过错追责制度建设情况。"] },
   fun f => FactStatus.all [f.businessFinanceAssetSystems,
     f.supervisesNotaryPractice, f.faultAccountabilitySystem]⟩

theorem office_internal_governance_iff (f : OfficeGovernanceFacts) :
    officeInternalGovernance.expected f = .established ↔
      f.businessFinanceAssetSystems = .established ∧
      f.supervisesNotaryPractice = .established ∧
      f.faultAccountabilitySystem = .established := by
  simp only [officeInternalGovernance, FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第 15 条公证机构强制参加公证执业责任保险。 -/
@[legal_model] def officeLiabilityInsurance : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 15 "1"
        "公证机构应当参加公证执业责任保险。"
     methods := [.literal]
     conclusion := "凡依法设立的公证机构均负有强制参加公证执业责任保险的法定义务。"
     scopeNote := "未核定是否公证机构时保留未定；投保额度与理赔条件依保险合同及行业规范另核。"
     externalFacts := ["公证机构主体资格及是否参加公证执业责任保险。"] },
   fun isOffice insured =>
     match isOffice with
     | .established => insured
     | _ => .undetermined⟩

theorem office_liability_insurance_iff (o i : FactStatus) :
    officeLiabilityInsurance.expected o i = .established ↔
      o = .established ∧ i = .established := by
  cases o <;> simp [officeLiabilityInsurance]

/-! ## 第三章 公证员（第 16、17、21、22、23、24 条） -/

/-- 第 16 条公证员法定身份界定。 -/
@[legal_model] def notaryDefinition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 16 "1"
        "公证员是符合本法规定的条件，在公证机构从事公证业务的执业人员。"
     methods := [.literal]
     conclusion := "公证员身份须同时具备符合本法任职条件（第 18–20 条）及在公证机构从事公证业务两项要件。"
     scopeNote := "具体任职路径及排除事由见 `Notarization.Practice`。"
     externalFacts := ["是否符合法定任职条件及是否在公证机构从事公证业务。"] },
   fun meetsStatutoryConditions practicesInNotaryOffice =>
     meetsStatutoryConditions.and practicesInNotaryOffice⟩

theorem notary_definition_iff (c p : FactStatus) :
    notaryDefinition.expected c p = .established ↔
      c = .established ∧ p = .established := by
  simp only [notaryDefinition, FactStatus.and_eq_established_iff]

/-- 第 17 条省级司法行政部门核定公证员配备方案并报国务院司法行政部门备案。 -/
@[legal_model] def notaryStaffingPlan :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 17 "1"
        "公证员的数量根据公证业务需要确定。省、自治区、直辖市人民政府司法行政部门应当根据公证机构的设置情况和公证业务的需要核定公证员配备方案，报国务院司法行政部门备案。"
     methods := [.literal]
     conclusion := "公证员配备方案须依据公证机构设置和业务需要，由省级司法行政部门核定并报国务院司法行政部门备案。"
     scopeNote := "三项程序与依据要件累计适用。"
     externalFacts := ["是否依据机构设置与业务需要、是否经省级部门核定、是否报国务院司法行政部门备案。"] },
   fun basedOnOfficeAndNeed approvedByProvincial filedWithMoj =>
     FactStatus.all [basedOnOfficeAndNeed, approvedByProvincial, filedWithMoj]⟩

theorem notary_staffing_plan_iff (b p m : FactStatus) :
    notaryStaffingPlan.expected b p m = .established ↔
      b = .established ∧ p = .established ∧ m = .established := by
  simp only [notaryStaffingPlan, FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第 21 条公证员四阶段申请、推荐、审批任命与发证链条。 -/
@[legal_model] structure NotaryAppointmentFacts where
  meetsConditionsAndApplied : FactStatus
  recommendedByNotaryOffice : FactStatus
  forwardedByLocalJustice : FactStatus
  approvedByProvincialJustice : FactStatus
  appointedByMoj : FactStatus
  certificateIssuedByProvincial : FactStatus

@[legal_model] def notaryAppointmentProcedure : LegalModel (NotaryAppointmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 21 "1"
        "担任公证员，应当由符合公证员条件的人员提出申请，经公证机构推荐，由所在地的司法行政部门报省、自治区、直辖市人民政府司法行政部门审核同意后，报请国务院司法行政部门任命，并由省、自治区、直辖市人民政府司法行政部门颁发公证员执业证书。"
     methods := [.literal]
     conclusion := "公证员完整任命颁证须依次经过：符合条件申请 -> 公证机构推荐 -> 所在地报送 -> 省级审核同意 -> 国务院司法行政部门任命 -> 省级颁发执业证书。"
     scopeNote := "任一环节缺失或未核定即不成立完整程序。"
     externalFacts := ["上述六项递进程序节点的实际完成状态。"] },
   fun f => FactStatus.all [f.meetsConditionsAndApplied, f.recommendedByNotaryOffice,
     f.forwardedByLocalJustice, f.approvedByProvincialJustice,
     f.appointedByMoj, f.certificateIssuedByProvincial]⟩

theorem notary_appointment_procedure_iff (f : NotaryAppointmentFacts) :
    notaryAppointmentProcedure.expected f = .established ↔
      f.meetsConditionsAndApplied = .established ∧
      f.recommendedByNotaryOffice = .established ∧
      f.forwardedByLocalJustice = .established ∧
      f.approvedByProvincialJustice = .established ∧
      f.appointedByMoj = .established ∧
      f.certificateIssuedByProvincial = .established := by
  simp only [notaryAppointmentProcedure, FactStatus.all,
    FactStatus.and_eq_established_iff, and_true]

/-- 第 22 条公证员基本职责与非法定事由及法定程序不被免职/处罚保障。 -/
@[legal_model] structure NotaryRightsAndDutiesFacts where
  compliesWithLawAndEthics : FactStatus
  performsDutiesAndKeepsSecrets : FactStatus
  hasStatutoryGround : FactStatus
  followsStatutoryProcedure : FactStatus

@[legal_model] def notaryDutiesAndTenureGuarantee :
    LegalModel (NotaryRightsAndDutiesFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 22 "1"
        "公证员应当遵纪守法，恪守职业道德，依法履行公证职责，保守执业秘密。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 22 "2"
        "公证员有权获得劳动报酬，享受保险和福利待遇；有权提出辞职、申诉或者控告；非因法定事由和非经法定程序，不被免职或者处罚。",
        .relatedProvision, "第二款确立免职或处罚必须同时具备法定事由与法定程序双重前置条件。"⟩]
     conclusion := "输出（是否满足第一款履职保密义务，免职或处罚是否同时满足法定事由与法定程序双重保障要件）。"
     scopeNote := "欠缺法定事由或欠缺法定程序之一即违反第二款职务保障。"
     externalFacts := ["履职与保密事实、免职或处罚是否具有法定事由、是否经由法定程序。"] },
   fun f =>
     (f.compliesWithLawAndEthics.and f.performsDutiesAndKeepsSecrets,
      f.hasStatutoryGround.and f.followsStatutoryProcedure)⟩

theorem notary_duties_and_tenure_iff (f : NotaryRightsAndDutiesFacts) :
    (notaryDutiesAndTenureGuarantee.expected f).1 = .established ∧
    (notaryDutiesAndTenureGuarantee.expected f).2 = .established ↔
      f.compliesWithLawAndEthics = .established ∧
      f.performsDutiesAndKeepsSecrets = .established ∧
      f.hasStatutoryGround = .established ∧
      f.followsStatutoryProcedure = .established := by
  simp only [notaryDutiesAndTenureGuarantee, FactStatus.and_eq_established_iff, and_assoc]

/-- 第 23 条公证员九项完整禁止行为枚举（补齐 `Notarization.Practice` 仅覆盖第（一）项的其余八项）。 -/
@[legal_model, legal_non_action] inductive NotaryProhibitedAct where
  | twoOrMoreOffices | otherPaidOccupation | conflictSelfOrRelatives
  | privateCertificateIssuance | falseOrUnlawfulCertificate
  | embezzleFeesOrStealSupplies | damageOrTamperArchives
  | leakSecretOrPrivacy | otherProhibitedAct
  deriving DecidableEq, Repr

@[legal_model] def notaryProhibitedActs : LegalModel (List NotaryProhibitedAct) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 23 "1"
        "公证员不得有下列行为："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 23 "1.1" "（一）同时在二个以上公证机构执业；", .relatedProvision, "对应第 41 条第（三）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 23 "1.2" "（二）从事有报酬的其他职业；", .relatedProvision, "对应第 41 条第（四）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 23 "1.3" "（三）为本人及近亲属办理公证或者办理与本人及近亲属有利害关系的公证；", .relatedProvision, "对应第 41 条第（五）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 23 "1.4" "（四）私自出具公证书；", .relatedProvision, "对应第 42 条第（一）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 23 "1.5" "（五）为不真实、不合法的事项出具公证书；", .relatedProvision, "对应第 42 条第（二）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 23 "1.6" "（六）侵占、挪用公证费或者侵占、盗窃公证专用物品；", .relatedProvision, "对应第 42 条第（三）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 23 "1.7" "（七）毁损、篡改公证文书或者公证档案；", .relatedProvision, "对应第 42 条第（四）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 23 "1.8" "（八）泄露在执业活动中知悉的国家秘密、商业秘密或者个人隐私；", .relatedProvision, "对应第 42 条第（五）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 23 "1.9" "（九）法律、法规、国务院司法行政部门规定禁止的其他行为。", .relatedProvision, "开放兜底禁止。"⟩]
     conclusion := "完整列举公证员九项禁止行为：第（一）至（三）项对应第 41 条，第（四）至（八）项对应第 42 条。"
     scopeNote := "仅核在职公证员的行为禁令。" },
   [.twoOrMoreOffices, .otherPaidOccupation, .conflictSelfOrRelatives,
    .privateCertificateIssuance, .falseOrUnlawfulCertificate,
    .embezzleFeesOrStealSupplies, .damageOrTamperArchives,
    .leakSecretOrPrivacy, .otherProhibitedAct]⟩

@[legal_model] def notaryProhibitedActsTerms :
    LegalModel.EnumerationMapping notaryProhibitedActs :=
  { entries := [
      ("同时在二个以上公证机构执业", [.twoOrMoreOffices]),
      ("从事有报酬的其他职业", [.otherPaidOccupation]),
      ("为本人及近亲属办理公证或者办理与本人及近亲属有利害关系的公证", [.conflictSelfOrRelatives]),
      ("私自出具公证书", [.privateCertificateIssuance]),
      ("为不真实、不合法的事项出具公证书", [.falseOrUnlawfulCertificate]),
      ("侵占、挪用公证费或者侵占、盗窃公证专用物品", [.embezzleFeesOrStealSupplies]),
      ("毁损、篡改公证文书或者公证档案", [.damageOrTamperArchives]),
      ("泄露在执业活动中知悉的国家秘密、商业秘密或者个人隐私", [.leakSecretOrPrivacy]),
      ("法律、法规、国务院司法行政部门规定禁止的其他行为", [.otherProhibitedAct])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

@[legal_model] def notaryProhibitionFullHit :
    LegalModel (FactStatus → (NotaryProhibitedAct → FactStatus) → FactStatus) :=
  ⟨{ source := notaryProhibitedActs.reading.source
     methods := [.literal]
     supporting := notaryProhibitedActs.reading.supporting
     conclusion := "在职公证员实施九项禁止行为任一项即命中第 23 条禁令。"
     scopeNote := "未确认为在职公证员时返回未定。"
     externalFacts := ["在职公证员身份及九项行为逐项查明状态。"] },
   fun isNotary act =>
     match isNotary with
     | .established => (notaryProhibitedActs.expected.map act).foldr FactStatus.or .negated
     | _ => .undetermined⟩

theorem notary_prohibition_art23_full_iff (isNotary : FactStatus) (act : NotaryProhibitedAct → FactStatus) :
    notaryProhibitionFullHit.expected isNotary act = .established ↔
      isNotary = .established ∧ ∃ a : NotaryProhibitedAct, act a = .established := by
  cases isNotary with
  | negated => simp [notaryProhibitionFullHit]
  | undetermined => simp [notaryProhibitionFullHit]
  | established =>
    simp only [notaryProhibitionFullHit, notaryProhibitedActs, List.map, List.foldr,
      fs_or_eq_established, true_and]
    constructor
    · intro h
      rcases h with h | h | h | h | h | h | h | h | h | h
      · exact ⟨.twoOrMoreOffices, h⟩
      · exact ⟨.otherPaidOccupation, h⟩
      · exact ⟨.conflictSelfOrRelatives, h⟩
      · exact ⟨.privateCertificateIssuance, h⟩
      · exact ⟨.falseOrUnlawfulCertificate, h⟩
      · exact ⟨.embezzleFeesOrStealSupplies, h⟩
      · exact ⟨.damageOrTamperArchives, h⟩
      · exact ⟨.leakSecretOrPrivacy, h⟩
      · exact ⟨.otherProhibitedAct, h⟩
      · cases h
    · intro ⟨a, ha⟩
      cases a <;> simp [ha]

/-- 第 24 条公证员四项完整免职事由枚举及三级提请免职程序。 -/
@[legal_model, legal_non_action] inductive NotaryDismissalGround where
  | lostNationality | age65OrHealthInability | voluntaryResignation | certificateRevoked
  deriving DecidableEq, Repr

@[legal_model] def notaryDismissalGrounds : LegalModel (List NotaryDismissalGround) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 24 "1"
        "公证员有下列情形之一的，由所在地的司法行政部门报省、自治区、直辖市人民政府司法行政部门提请国务院司法行政部门予以免职："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 24 "1.1" "（一）丧失中华人民共和国国籍的；", .relatedProvision, "丧失国籍。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 24 "1.2" "（二）年满六十五周岁或者因健康原因不能继续履行职务的；", .relatedProvision, "年龄或健康原因。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 24 "1.3" "（三）自愿辞去公证员职务的；", .relatedProvision, "自愿辞职。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 24 "1.4" "（四）被吊销公证员执业证书的。", .relatedProvision, "吊证后免职。"⟩]
     conclusion := "四项免职事由任一成立即触发所在地报省级、省级提请国务院司法行政部门免职的三级程序。"
     scopeNote := "第（二）项在 65 周岁当日与第 18 条年龄上限重叠问题另见既有发现模块及本专题说明。" },
   [.lostNationality, .age65OrHealthInability, .voluntaryResignation, .certificateRevoked]⟩

@[legal_model] def notaryDismissalGroundsTerms :
    LegalModel.EnumerationMapping notaryDismissalGrounds :=
  { entries := [
      ("丧失中华人民共和国国籍的", [.lostNationality]),
      ("年满六十五周岁或者因健康原因不能继续履行职务的", [.age65OrHealthInability]),
      ("自愿辞去公证员职务的", [.voluntaryResignation]),
      ("被吊销公证员执业证书的", [.certificateRevoked])] }

@[legal_model] def notaryDismissalFullChain :
    LegalModel (FactStatus → (NotaryDismissalGround → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := notaryDismissalGrounds.reading.source
     methods := [.literal]
     supporting := notaryDismissalGrounds.reading.supporting
     conclusion := "输出（是否触发四项法定免职事由之一，是否已依所在地报省级提请国务院司法行政部门的三级程序完成免职）。"
     scopeNote := "非在职公证员返回未定。"
     externalFacts := ["在职身份、四项免职事由、所在地报送、省级提请及国务院司法行政部门免职决定。"] },
   fun isNotary ground localReported provincialSubmitted mojDismissed =>
     match isNotary with
     | .established =>
       let triggered := (notaryDismissalGrounds.expected.map ground).foldr FactStatus.or .negated
       (triggered, FactStatus.all [triggered, localReported, provincialSubmitted, mojDismissed])
     | _ => (.undetermined, .undetermined)⟩

theorem notary_dismissal_art24_full_iff (g : NotaryDismissalGround → FactStatus)
    (l p m : FactStatus) :
    (notaryDismissalFullChain.expected .established g l p m).2 = .established ↔
      (∃ x : NotaryDismissalGround, g x = .established) ∧
      l = .established ∧ p = .established ∧ m = .established := by
  simp only [notaryDismissalFullChain, notaryDismissalGrounds, List.map, List.foldr,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_eq_established, and_true]
  constructor
  · intro ⟨hg, hl, hp, hm⟩
    refine ⟨?_, hl, hp, hm⟩
    rcases hg with h | h | h | h | h
    · exact ⟨.lostNationality, h⟩
    · exact ⟨.age65OrHealthInability, h⟩
    · exact ⟨.voluntaryResignation, h⟩
    · exact ⟨.certificateRevoked, h⟩
    · cases h
  · intro ⟨⟨x, hx⟩, hl, hp, hm⟩
    refine ⟨?_, hl, hp, hm⟩
    cases x <;> simp [hx]

/-! ## 匿名回归检验 -/

example : notaryOfficeHead.expected ⟨.established, some 2, .established, .established, .established⟩ =
    .negated := by decide
example : notaryOfficeHead.expected ⟨.established, some 3, .established, .established, .established⟩ =
    .established := by decide
example : notaryOfficeLayout.expected .prefectureLevelCity (some 4) .established = .established := by decide
example : notaryOfficeLayout.expected .county (some 2) .established = .negated := by decide
example : (notaryDutiesAndTenureGuarantee.expected ⟨.established, .established, .established, .negated⟩).2 =
    .negated := by decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem notarization_definition_negated_iff (f : NotarizationDefinitionFacts) :
    notarizationDefinition.expected f = .negated ↔
      f.performedByNotaryOffice = .negated ∨
      f.uponApplicantRequest = .negated ∨
      f.followsStatutoryProcedure = .negated ∨
      f.certifiesAuthenticity = .negated ∨
      f.certifiesLawfulness = .negated := by
  cases ho : f.objectKind <;>
    simp [notarizationDefinition, notarizationObjects, ho, FactStatus.all,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]

theorem notarization_principles_negated_iff (l o i : FactStatus) :
    notarizationPrinciples.expected l o i = .negated ↔
      l = .negated ∨ o = .negated ∨ i = .negated := by
  simp [notarizationPrinciples, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem notary_association_governance_negated_iff (t : NotaryAssociationTier) (a f s : FactStatus) :
    notaryAssociationGovernance.expected t a f s = .negated ↔
      (t = .national ∧ (a = .negated ∨ f = .negated ∨ s = .negated)) ∨
      (t = .provincial ∧ s = .negated) := by
  cases t <;>
    simp [notaryAssociationGovernance, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem notary_justice_supervision_negated_iff (j l : FactStatus) (t : NotarySupervisionTarget) :
    notaryJusticeSupervision.expected j t l = .negated ↔ j = .negated ∨ l = .negated := by
  cases t <;>
    simp [notaryJusticeSupervision, notarySupervisionTargets, FactStatus.all,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]

theorem notary_office_nature_negated_iff (f : NotaryOfficeNatureFacts) :
    notaryOfficeNature.expected f = .negated ↔
      f.establishedByLaw = .negated ∨
      f.nonProfit = .negated ∨
      f.independentFunction = .negated ∨
      f.bearsCivilLiability = .negated := by
  simp [notaryOfficeNature, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem notary_office_layout_tristate_iff (d : NotarySetupDivision) (c : Option Nat) (p : FactStatus) :
    (notaryOfficeLayout.expected d c p = .established ↔
      p = .established ∧
      ∃ n, c = some n ∧
        match d with
        | .prefectureLevelCity | .directMunicipality => 1 ≤ n
        | _ => n = 1) ∧
    (notaryOfficeLayout.expected d c p = .negated ↔
      p = .negated ∨
      ∃ n, c = some n ∧
        match d with
        | .prefectureLevelCity | .directMunicipality => n = 0
        | _ => n ≠ 1) := by
  constructor
  · cases c <;> cases d <;>
      simp [notaryOfficeLayout, FactStatus.and_eq_established_iff,
        FactStatus.ofBool_eq_established_iff]
  · cases c <;> cases d <;>
      simp [notaryOfficeLayout, FactStatus.and_eq_negated_iff,
        FactStatus.ofBool_eq_negated_iff, Nat.not_le, Nat.lt_one_iff]

theorem notary_office_approval_negated_iff (s a c : FactStatus) :
    notaryOfficeApproval.expected s a c = .negated ↔
      s = .negated ∨ a = .negated ∨ c = .negated := by
  simp [notaryOfficeApproval, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem notary_office_head_negated_iff (f : NotaryHeadFacts) :
    notaryOfficeHead.expected f = .negated ↔
      f.isNotary = .negated ∨
      (∃ y, f.practiceYears = some y ∧ y < 3) ∨
      f.electedByPeers = .negated ∨
      f.approvedByLocalJustice = .negated ∨
      f.filedWithProvincialJustice = .negated := by
  cases hy : f.practiceYears <;>
    simp [notaryOfficeHead, reachesYears, hy, FactStatus.all,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff, Nat.not_le]

theorem notarization_matters_and_mandatory_negated_iff (s r : FactStatus) (m : NotarizationMatter) :
    (mandatoryNotarizationDuty.expected s r m).1 = .established ∧
    ((mandatoryNotarizationDuty.expected s r m).2 = .negated ↔ s = .negated ∧ r = .negated) := by
  constructor
  · cases m <;> rfl
  · simp [mandatoryNotarizationDuty, FactStatus.or_eq_negated_iff]

theorem ancillary_affair_authorized_negated_iff (req law rel : FactStatus)
    (a : NotaryAncillaryAffair) :
    ancillaryAffairAuthorized.expected req a law rel = .negated ↔
      req = .negated ∨
      match a with
      | .statutoryRegistration => law = .negated
      | .custodyOfWillsOrAssets | .draftRelatedDocuments => rel = .negated
      | .escrowDeposit | .notaryLegalConsultation => False := by
  cases a <;> simp [ancillaryAffairAuthorized, FactStatus.and_eq_negated_iff]

theorem office_prohibition_art13_negated_iff (isOffice : FactStatus)
    (act : OfficeProhibitedAct → FactStatus) :
    (officeProhibitionHit.expected isOffice act = .negated ↔
      isOffice = .established ∧ ∀ a : OfficeProhibitedAct, act a = .negated) ∧
    (isOffice ≠ .established → officeProhibitionHit.expected isOffice act = .undetermined) := by
  constructor
  · cases isOffice
    · simp only [officeProhibitionHit, officeProhibitedActs, List.map, List.foldr,
        FactStatus.or_eq_negated_iff, and_true, true_and]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩ a
        cases a <;> assumption
      · intro hall
        exact ⟨hall _, hall _, hall _, hall _, hall _, hall _⟩
    · simp [officeProhibitionHit]
    · simp [officeProhibitionHit]
  · intro hne
    cases isOffice
    · exact absurd rfl hne
    · rfl
    · rfl

theorem office_internal_governance_negated_iff (f : OfficeGovernanceFacts) :
    officeInternalGovernance.expected f = .negated ↔
      f.businessFinanceAssetSystems = .negated ∨
      f.supervisesNotaryPractice = .negated ∨
      f.faultAccountabilitySystem = .negated := by
  simp [officeInternalGovernance, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem office_liability_insurance_negated_iff (o i : FactStatus) :
    (officeLiabilityInsurance.expected o i = .negated ↔ o = .established ∧ i = .negated) ∧
    (o ≠ .established → officeLiabilityInsurance.expected o i = .undetermined) := by
  constructor
  · cases o <;> simp [officeLiabilityInsurance]
  · intro hne
    cases o
    · exact absurd rfl hne
    · rfl
    · rfl

theorem notary_definition_negated_iff (c p : FactStatus) :
    notaryDefinition.expected c p = .negated ↔ c = .negated ∨ p = .negated := by
  simp [notaryDefinition, FactStatus.and_eq_negated_iff]

theorem notary_staffing_plan_negated_iff (b p m : FactStatus) :
    notaryStaffingPlan.expected b p m = .negated ↔
      b = .negated ∨ p = .negated ∨ m = .negated := by
  simp [notaryStaffingPlan, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem notary_appointment_procedure_negated_iff (f : NotaryAppointmentFacts) :
    notaryAppointmentProcedure.expected f = .negated ↔
      f.meetsConditionsAndApplied = .negated ∨
      f.recommendedByNotaryOffice = .negated ∨
      f.forwardedByLocalJustice = .negated ∨
      f.approvedByProvincialJustice = .negated ∨
      f.appointedByMoj = .negated ∨
      f.certificateIssuedByProvincial = .negated := by
  simp [notaryAppointmentProcedure, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem notary_duties_and_tenure_tristate_iff (f : NotaryRightsAndDutiesFacts) :
    ((notaryDutiesAndTenureGuarantee.expected f).1 = .established ↔
      f.compliesWithLawAndEthics = .established ∧ f.performsDutiesAndKeepsSecrets = .established) ∧
    ((notaryDutiesAndTenureGuarantee.expected f).1 = .negated ↔
      f.compliesWithLawAndEthics = .negated ∨ f.performsDutiesAndKeepsSecrets = .negated) ∧
    ((notaryDutiesAndTenureGuarantee.expected f).2 = .established ↔
      f.hasStatutoryGround = .established ∧ f.followsStatutoryProcedure = .established) ∧
    ((notaryDutiesAndTenureGuarantee.expected f).2 = .negated ↔
      f.hasStatutoryGround = .negated ∨ f.followsStatutoryProcedure = .negated) := by
  simp [notaryDutiesAndTenureGuarantee, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem notary_prohibition_art23_full_negated_iff (isNotary : FactStatus)
    (act : NotaryProhibitedAct → FactStatus) :
    (notaryProhibitionFullHit.expected isNotary act = .negated ↔
      isNotary = .established ∧ ∀ a : NotaryProhibitedAct, act a = .negated) ∧
    (isNotary ≠ .established → notaryProhibitionFullHit.expected isNotary act = .undetermined) := by
  constructor
  · cases isNotary
    · simp only [notaryProhibitionFullHit, notaryProhibitedActs, List.map, List.foldr,
        FactStatus.or_eq_negated_iff, and_true, true_and]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ a
        cases a <;> assumption
      · intro hall
        exact ⟨hall _, hall _, hall _, hall _, hall _, hall _, hall _, hall _, hall _⟩
    · simp [notaryProhibitionFullHit]
    · simp [notaryProhibitionFullHit]
  · intro hne
    cases isNotary
    · exact absurd rfl hne
    · rfl
    · rfl

theorem notary_dismissal_art24_full_tristate_iff (isNotary : FactStatus)
    (g : NotaryDismissalGround → FactStatus) (l p m : FactStatus) :
    (isNotary ≠ .established →
      notaryDismissalFullChain.expected isNotary g l p m = (.undetermined, .undetermined)) ∧
    ((notaryDismissalFullChain.expected .established g l p m).1 = .established ↔
      ∃ x : NotaryDismissalGround, g x = .established) ∧
    ((notaryDismissalFullChain.expected .established g l p m).1 = .negated ↔
      ∀ x : NotaryDismissalGround, g x = .negated) ∧
    ((notaryDismissalFullChain.expected .established g l p m).2 = .negated ↔
      (∀ x : NotaryDismissalGround, g x = .negated) ∨
      l = .negated ∨ p = .negated ∨ m = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne
    cases isNotary
    · exact absurd rfl hne
    · rfl
    · rfl
  · simp only [notaryDismissalFullChain, notaryDismissalGrounds, List.map, List.foldr,
      FactStatus.or_eq_established_iff, reduceCtorEq, or_false]
    constructor
    · rintro (h1 | h2 | h3 | h4)
      · exact ⟨.lostNationality, h1⟩
      · exact ⟨.age65OrHealthInability, h2⟩
      · exact ⟨.voluntaryResignation, h3⟩
      · exact ⟨.certificateRevoked, h4⟩
    · rintro ⟨x, hx⟩
      cases x
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inr (Or.inr (Or.inr hx))
  · simp only [notaryDismissalFullChain, notaryDismissalGrounds, List.map, List.foldr,
      FactStatus.or_eq_negated_iff, and_true]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩ x
      cases x <;> assumption
    · intro hall
      exact ⟨hall _, hall _, hall _, hall _⟩
  · simp only [notaryDismissalFullChain, notaryDismissalGrounds, List.map, List.foldr,
      FactStatus.all, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
      reduceCtorEq, or_false, and_true]
    constructor
    · rintro (⟨h1, h2, h3, h4⟩ | hl | hp | hm)
      · left
        intro x
        cases x <;> assumption
      · exact Or.inr (Or.inl hl)
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr hm))
    · rintro (hall | hl | hp | hm)
      · exact Or.inl ⟨hall _, hall _, hall _, hall _⟩
      · exact Or.inr (Or.inl hl)
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr hm))

end CnLaw.Semantics.Administrative.LawyersAndNotarization.NotaryInstitutionsAndStatus
