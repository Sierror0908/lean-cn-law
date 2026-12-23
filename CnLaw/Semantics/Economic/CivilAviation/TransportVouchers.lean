import CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-!
# 《中华人民共和国民用航空法》第六章第三节：运输凭证（第 115–117、120、125、127 条）

本模块基于 2025 年 12 月 27 日修订通过、2026 年 7 月 1 日施行的《中华人民共和国民用航空法》（`cn_05_024`），
严格避开在途社区 PR 涵盖的第 118、119、121、122、123、124、126 条以及主分支既有的第 128–131 条，
对第六章第三节其余全部 6 条未覆盖条款（第 115、116、117、120、125、127 条）进行纯内核三态建模与全称双向性质证明：
- 第 115–116 条：客票出具及必载内容（出发地、目的地、经停地与民航主管部门规定其他内容）、客票初步证据效力及未出示/不符规定/遗失不影响旅客运输合同存在与有效；
- 第 117 条：每件托运行李出具行李票（可含于或结合于客票）、三项内容（三地、件数和重量、需声明交付利益时注明声明金额）、初步证据及瑕疵不影响合同存在与有效；
- 第 120 条：航空货运单法定最低必载内容（出发地、目的地、经停地及货物品名、重量，叠加主管部门规定内容）；
- 第 125 条：托运人和收货人履行合同义务条件下以本人名义（不论为本人或他人利益）行使第 123/124 条权利，以及任何与第 123/124 条不同的合同条款须在航空货运单上载明；
- 第 127 条：运输凭证书面形式（含合同书、信件、电报、电传、传真、数据电文等有形表现形式）及以数据电文出具时应旅客或托运人要求必须提供纸质凭证的强制义务。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.TransportVouchers

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-! ## 第一百一十五条至第一百一十七条：客票与行李票 -/

/-- 第一百一十五条第一、二款：承运人运送旅客出具客票及必载内容合规判定。 -/
@[legal_model] def art115PassengerTicketModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 115, "1"⟩ "承运人运送旅客，应当出具客票。")
    "承运人运送旅客须出具客票，且客票必须载明出发地点、目的地点、经停地点及国务院民航主管部门规定的其他内容。"
    "未运送旅客不触发客票出具义务；已出具客票仍须四项必载内容齐备方为合规。"
    (fun carryingPassenger ticketIssued hasDeparture hasDestination hasStoppingPlaces hasOtherCaacItems =>
      carryingPassenger.not.or
        (ticketIssued.and (hasDeparture.and (hasDestination.and (hasStoppingPlaces.and hasOtherCaacItems)))))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 115, "2"⟩
        "客票应当包括出发地点、目的地点和经停地点以及国务院民用航空主管部门规定的其他内容。")
        "第二款：客票法定必载内容。"])
    (externalFacts := ["承运人是否运送旅客、是否出具客票、客票是否载明出发地/目的地/经停地及民航主管部门规定其他内容。"])

/-- 第一百一十五条：客票出具与必载内容全称充要条件。 -/
theorem art115_passenger_ticket_iff (car iss dep dst stop oth : FactStatus) :
    (art115PassengerTicketModel.expected car iss dep dst stop oth = .established ↔
      car = .negated ∨
      (iss = .established ∧ dep = .established ∧ dst = .established ∧
       stop = .established ∧ oth = .established)) ∧
    (art115PassengerTicketModel.expected car iss dep dst stop oth = .negated ↔
      car = .established ∧
      (iss = .negated ∨ dep = .negated ∨ dst = .negated ∨
       stop = .negated ∨ oth = .negated)) := by
  simp [art115PassengerTicketModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百一十六条第一、二款：客票的初步证据效力与客票瑕疵（未出示/不符规定/遗失）不影响合同存在或有效。
返回（客票构成合同订立和条件的初步证据，合同存在与有效状态不受客票未出示/不符规定/遗失影响）。 -/
@[legal_model] def art116TicketEvidenceAndValidityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 116, "1"⟩ "客票是航空旅客运输合同订立和运输合同条件的初步证据。")
    "已出具且符合规定的客票构成合同订立和条件的初步证据；但旅客未能出示、客票不符合规定或客票遗失均不影响原已依法成立生效的旅客运输合同的存在或者有效。"
    "第二输出显性证明客票三大瑕疵与基础合同效力完全解耦。"
    (fun underlyingContractValid ticketIssued ticketNotPresented ticketIrregular ticketLost =>
      let _ := (ticketNotPresented, ticketIrregular, ticketLost)
      (ticketIssued, underlyingContractValid))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 116, "2"⟩
        "旅客未能出示客票、客票不符合规定或者客票遗失，不影响运输合同的存在或者有效。")
        "第二款：客票未出示、不符规定或遗失不影响运输合同存在与有效。"])
    (externalFacts := ["基础旅客运输合同是否有效成立、是否已出具客票、旅客是否未能出示/客票不符规定/客票遗失。"])

/-- 第一百一十六条：客票初步证据与三大瑕疵不毁损合同效力全称充要条件。 -/
theorem art116_ticket_evidence_and_validity_iff (vc iss np irr lost : FactStatus) :
    ((art116TicketEvidenceAndValidityModel.expected vc iss np irr lost).1 = .established ↔
      iss = .established) ∧
    ((art116TicketEvidenceAndValidityModel.expected vc iss np irr lost).1 = .negated ↔
      iss = .negated) ∧
    ((art116TicketEvidenceAndValidityModel.expected vc iss np irr lost).2 = .established ↔
      vc = .established) ∧
    ((art116TicketEvidenceAndValidityModel.expected vc iss np irr lost).2 = .negated ↔
      vc = .negated) := by
  simp [art116TicketEvidenceAndValidityModel, LegalModel.literal]

/-- 第一百一十七条：行李票出具、必载内容（含声明利益条件记载）与合同效力保全输入事实。 -/
@[legal_model] structure Art117BaggageCheckFacts where
  hasCheckedBaggage : FactStatus
  issuedPerPieceOrCombinedWithTicket : FactStatus
  hasThreePlaces : FactStatus
  hasPieceCountAndWeight : FactStatus
  needsDeclaredInterest : FactStatus
  declaredAmountStated : FactStatus
  underlyingContractValid : FactStatus
  checkNotPresentedIrregularOrLost : FactStatus

/-- 第一百一十七条第一至四款：返回（行李票出具与内容合规，构成行李托运及合同条件初步证据，合同存在有效不受行李票瑕疵影响）。 -/
@[legal_model] def art117BaggageCheckModel :
    LegalModel (Art117BaggageCheckFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 117, "1"⟩ "承运人应当就每一件托运行李向旅客出具行李票。")
    "托运行李须就每件出具行李票（可包含于客票内或与客票结合），载明出发/目的/经停地、件数和重量及需声明交付利益时的声明金额；行李票构成初步证据，且未出示、不符规定或遗失不影响运输合同存在与有效。"
    "无需声明交付利益时不强制要求注明声明金额。"
    (fun f =>
      let _ := f.checkNotPresentedIrregularOrLost
      let declaredOk := f.needsDeclaredInterest.not.or f.declaredAmountStated
      let checkCompliance :=
        f.hasCheckedBaggage.not.or
          (f.issuedPerPieceOrCombinedWithTicket.and
            (f.hasThreePlaces.and (f.hasPieceCountAndWeight.and declaredOk)))
      (checkCompliance, f.issuedPerPieceOrCombinedWithTicket, f.underlyingContractValid))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 117, "2"⟩
        "承运人载运托运行李时，行李票可以包含在客票之内或者与客票相结合。行李票应当包括下列内容：\n\n（一）出发地点、目的地点和经停地点；\n\n（二）托运行李的件数和重量；\n\n（三）需要声明托运行李在目的地点交付时的利益的，注明声明金额。")
        "第二款：行李票可结合于客票及三项必载内容。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 117, "3"⟩ "行李票是行李托运和运输合同条件的初步证据。")
        "第三款：行李票的初步证据效力。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 117, "4"⟩ "旅客未能出示行李票、行李票不符合规定或者行李票遗失，不影响运输合同的存在或者有效。")
        "第四款：行李票未出示、不符规定或遗失不影响合同存在或有效。"])
    (externalFacts := ["是否有托运行李、是否每件出具或结合于客票、是否载明三地/件数重量、是否需声明利益及注明声明金额、基础合同是否有效、行李票是否存在未出示/不符/遗失。"])

/-- 第一百一十七条：行李票出具内容、初步证据与合同效力保全三输出全称充要条件。 -/
theorem art117_baggage_check_iff (f : Art117BaggageCheckFacts) :
    ((art117BaggageCheckModel.expected f).1 = .established ↔
      f.hasCheckedBaggage = .negated ∨
      (f.issuedPerPieceOrCombinedWithTicket = .established ∧
       f.hasThreePlaces = .established ∧
       f.hasPieceCountAndWeight = .established ∧
       (f.needsDeclaredInterest = .negated ∨ f.declaredAmountStated = .established))) ∧
    ((art117BaggageCheckModel.expected f).1 = .negated ↔
      f.hasCheckedBaggage = .established ∧
      (f.issuedPerPieceOrCombinedWithTicket = .negated ∨
       f.hasThreePlaces = .negated ∨
       f.hasPieceCountAndWeight = .negated ∨
       (f.needsDeclaredInterest = .established ∧ f.declaredAmountStated = .negated))) ∧
    ((art117BaggageCheckModel.expected f).2.1 = .established ↔
      f.issuedPerPieceOrCombinedWithTicket = .established) ∧
    ((art117BaggageCheckModel.expected f).2.1 = .negated ↔
      f.issuedPerPieceOrCombinedWithTicket = .negated) ∧
    ((art117BaggageCheckModel.expected f).2.2 = .established ↔
      f.underlyingContractValid = .established) ∧
    ((art117BaggageCheckModel.expected f).2.2 = .negated ↔
      f.underlyingContractValid = .negated) := by
  simp [art117BaggageCheckModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-! ## 第一百二十条、第一百二十五条与第一百二十七条：货运单最低内容、本人名义行权与书面形式 -/

/-- 第一百二十条明列的航空货运单最低法定必载要素类别。 -/
@[legal_model, legal_non_action] inductive Art120WaybillMinimumItem where
  | departureDestinationStoppingPlaces
  | cargoNameAndWeight
  deriving DecidableEq, Repr

/-- 第一百二十条：航空货运单法定最低内容范围模型。 -/
@[legal_model] def art120WaybillMinItemsModel : LegalModel (List Art120WaybillMinimumItem) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 120, "1"⟩
      "航空货运单应当包括的内容由国务院民用航空主管部门规定，至少应当包括以下内容：\n\n（一）出发地点、目的地点和经停地点；\n\n（二）货物品名、重量。")
    "航空货运单至少须载明出发地/目的地/经停地以及货物品名、重量，并满足国务院民航主管部门规定的其他内容。"
    "缺任一法定最低必载项即不满足本条内容要求。"
    [.departureDestinationStoppingPlaces, .cargoNameAndWeight]

/-- 第一百二十条最低必载要素词项映射。 -/
@[legal_model] def art120WaybillMinItemsMapping :
    LegalModel.EnumerationMapping art120WaybillMinItemsModel :=
  art120WaybillMinItemsModel.mapAtoms
    [("出发地点、目的地点和经停地点", .departureDestinationStoppingPlaces),
     ("货物品名、重量", .cargoNameAndWeight)]

/-- 第一百二十条：航空货运单内容完备性判定。 -/
@[legal_model] def art120WaybillContentsModel :
    LegalModel ((Art120WaybillMinimumItem → FactStatus) → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 120, "1"⟩
      "航空货运单应当包括的内容由国务院民用航空主管部门规定，至少应当包括以下内容：\n\n（一）出发地点、目的地点和经停地点；\n\n（二）货物品名、重量。")
    "航空货运单须同时载明第（一）、（二）项法定最低必载内容及国务院民航主管部门规定的其他内容。"
    "三项要件强克莱尼合取。"
    (fun hasMinItem hasOtherCaacContents =>
      (allOf (art120WaybillMinItemsModel.expected.map hasMinItem)).and hasOtherCaacContents)
    (externalFacts := ["航空货运单是否载明出发/目的/经停地、是否载明货物品名和重量、是否包含民航主管部门规定的其他内容。"])

/-- 第一百二十条：航空货运单最低内容与规定内容全称充要条件。 -/
theorem art120_waybill_contents_iff (m : Art120WaybillMinimumItem → FactStatus)
    (oth : FactStatus) :
    (art120WaybillContentsModel.expected m oth = .established ↔
      m .departureDestinationStoppingPlaces = .established ∧
      m .cargoNameAndWeight = .established ∧
      oth = .established) ∧
    (art120WaybillContentsModel.expected m oth = .negated ↔
      m .departureDestinationStoppingPlaces = .negated ∨
      m .cargoNameAndWeight = .negated ∨
      oth = .negated) := by
  simp [art120WaybillContentsModel, art120WaybillMinItemsModel, LegalModel.literal, allOf,
    and_est_iff, and_neg_iff, and_assoc, or_assoc]

/-- 第一百二十五条第一、二款：托运人与收货人本人名义行权条件及变通条款须载明于货运单规则。
返回（得以本人名义行使第 123/124 条权利，变通约定条款形式合规）。 -/
@[legal_model] def art125OwnNameExerciseAndVariationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 125, "1"⟩
      "托运人和收货人在履行航空货物运输合同规定的义务的条件下，无论为本人或者他人的利益，可以以本人的名义分别行使本法第一百二十三条和第一百二十四条所赋予的权利。")
    "托运人或收货人履行合同规定义务后，不论为本人或他人利益均可以本人名义分别行使第 123/124 条权利；任何与第 123/124 条不同的合同条款必须在航空货运单上载明。"
    "为本人还是为他人利益不限缩本人名义行权资格；未载明于货运单的变通约定不符合第二款形式要求。"
    (fun isShipperOrConsignee contractObligationsPerformed actingForOwnInterest
         hasVaryingContractClause varyingClauseStatedOnWaybill =>
      let _ := actingForOwnInterest
      (isShipperOrConsignee.and contractObligationsPerformed,
       hasVaryingContractClause.not.or varyingClauseStatedOnWaybill))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 125, "2"⟩
        "任何与本法第一百二十三条和第一百二十四条规定不同的合同条款，应当在航空货运单上载明。")
        "第二款：与第 123、124 条不同的合同条款须载明于航空货运单。"])
    (externalFacts := ["是否托运人或收货人、是否履行航空货物运输合同义务、是否为本人或他人利益、是否存在与第123/124条不同的合同条款、该条款是否载明于航空货运单。"])

/-- 第一百二十五条：本人名义行权与货运单载明变通条款双输出全称充要条件。 -/
theorem art125_own_name_exercise_and_variation_iff (party obl own vary stated : FactStatus) :
    ((art125OwnNameExerciseAndVariationModel.expected party obl own vary stated).1 = .established ↔
      party = .established ∧ obl = .established) ∧
    ((art125OwnNameExerciseAndVariationModel.expected party obl own vary stated).1 = .negated ↔
      party = .negated ∨ obl = .negated) ∧
    ((art125OwnNameExerciseAndVariationModel.expected party obl own vary stated).2 = .established ↔
      vary = .negated ∨ stated = .established) ∧
    ((art125OwnNameExerciseAndVariationModel.expected party obl own vary stated).2 = .negated ↔
      vary = .established ∧ stated = .negated) := by
  simp [art125OwnNameExerciseAndVariationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百二十七条第二款明列的书面形式法定表现类别。 -/
@[legal_model, legal_non_action] inductive Art127WrittenFormKind where
  | writtenContract
  | letter
  | telegram
  | telex
  | fax
  | electronicDataMessage
  | otherTangibleExpression
  deriving DecidableEq, Repr

/-- 第一百二十七条第二款：运输凭证书面形式范围模型。 -/
@[legal_model] def art127WrittenFormKindsModel : LegalModel (List Art127WrittenFormKind) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 127, "2"⟩
      "前款所称书面形式，包括合同书、信件、电报、电传、传真以及数据电文等可以有形地表现所载内容的形式。")
    "客票、行李票、航空货运单等运输凭证的书面形式涵盖合同书、信件、电报、电传、传真、数据电文及其他可 tangible（有形）表现所载内容的形式。"
    "数据电文属合法书面形式，但触发第三款应要求提供纸质凭证义务。"
    [.writtenContract, .letter, .telegram, .telex, .fax,
     .electronicDataMessage, .otherTangibleExpression]

/-- 第一百二十七条第二款书面形式词项映射。 -/
@[legal_model] def art127WrittenFormKindsMapping :
    LegalModel.EnumerationMapping art127WrittenFormKindsModel :=
  art127WrittenFormKindsModel.mapAtoms
    [("合同书", .writtenContract), ("信件", .letter), ("电报", .telegram),
     ("电传", .telex), ("传真", .fax), ("数据电文", .electronicDataMessage),
     ("可以有形地表现所载内容的形式", .otherTangibleExpression)]

/-- 第一百二十七条第一至三款：运输凭证书面形式合规及数据电文应要求提供纸质凭证义务。
返回（符合书面形式要求，数据电文情形下纸质凭证交付义务合规）。 -/
@[legal_model] def art127WrittenFormAndPaperCopyModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 127, "1"⟩ "客票、行李票、航空货运单等运输凭证应当为书面形式。")
    "运输凭证必须采用可清晰有形表现所载内容的书面形式（含数据电文）；以数据电文出具的，旅客或托运人要求提供纸质凭证时，承运人必须提供。"
    "非数据电文出具或旅客/托运人未提出纸质要求时，不触发第三款额外交付纸质凭证义务。"
    (fun tangibleWrittenForm issuedAsDataMessage paperVoucherRequested paperVoucherProvided =>
      (tangibleWrittenForm,
       (issuedAsDataMessage.and paperVoucherRequested).not.or paperVoucherProvided))
    (supporting :=
      [.related art127WrittenFormKindsModel.reading.source "第二款：书面形式包括数据电文等有形表现形式。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 127, "3"⟩
        "承运人以数据电文形式出具运输凭证，旅客、托运人要求提供纸质凭证的，承运人应当提供。")
        "第三款：以数据电文出具时应要求提供纸质凭证的强制义务。"])
    (externalFacts := ["运输凭证是否采用可清晰有形表现所载内容的书面形式、是否以数据电文形式出具、旅客或托运人是否要求纸质凭证、承运人是否已提供纸质凭证。"])

/-- 第一百二十七条：书面形式与数据电文纸质交付义务双输出全称充要条件。 -/
theorem art127_written_form_and_paper_copy_iff (tang data req prov : FactStatus) :
    ((art127WrittenFormAndPaperCopyModel.expected tang data req prov).1 = .established ↔
      tang = .established) ∧
    ((art127WrittenFormAndPaperCopyModel.expected tang data req prov).1 = .negated ↔
      tang = .negated) ∧
    ((art127WrittenFormAndPaperCopyModel.expected tang data req prov).2 = .established ↔
      (data = .negated ∨ req = .negated) ∨ prov = .established) ∧
    ((art127WrittenFormAndPaperCopyModel.expected tang data req prov).2 = .negated ↔
      data = .established ∧ req = .established ∧ prov = .negated) := by
  simp [art127WrittenFormAndPaperCopyModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, and_assoc, or_assoc]

end CnLaw.Semantics.Economic.CivilAviation.TransportVouchers
