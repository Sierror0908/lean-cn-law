import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国国际刑事司法协助法》送达文书、调查取证与证人作证（第 20 至 32、34 至 38 条）

法源：《中华人民共和国国际刑事司法协助法》，2018 年 10 月 26 日通过并公布施行（`cn_09_010`，`2018-10-26` 版）。
对应全国骨架 `CnLawNational.S.Procedural.S010` 的 `s_20` 至 `s_32`、`s_34` 至 `s_38`。

本文件覆盖第三章送达文书、第四章调查取证以及第五章安排证人作证或者协助调查中全部尚未建模的 18 个条文
（第 33 条证人/鉴定人十五日离境安全保障已由既有 `StatutoryPeriods.Proceedings` 建模，本文件不重复建模）：
- 第 20 至 24 条：五类司法文书送达、请求书三项载明事项、协助送达不代表承认外国文书法律效力、
  出庭传票“条约优先 → 开庭前三个公历月”精确日历期限（调用 `CnLaw.Kernel.TimePeriod.Ymd.subMonthsClamped?`）、
  对中国公民接受讯问或作为被告人出庭传票“不负有协助送达义务”（严格区分不负义务与禁止）、送达结果报告与无法送达例外；
- 第 25 至 30 条：八类调查取证协助范围、九项调查取证载明事项、派员到场与外方人员守法服从义务、证据材料归还与归还保证；
- 第 31 至 32、34 至 38 条：安排证人/鉴定人出境/入境或视频音频作证、六项载明事项、证人补助、
  移交在押人员入境协议与羁押送回义务、外方请求证人须书面保证第 33 条第 1 款豁免、
  证人书面同意与视频音频作证派员到场及违法及时制止义务、移交中国在押人员出国须主管机关与在押人员双方同意
  及在外国羁押期限折抵刑期（并列未决在押人员范围边界候选解释）。
-/

namespace CnLaw.Semantics.Procedural.ExtraditionAndIntlCriminalAssistance.IntlAssistanceServiceEvidenceAndWitnesses

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值析取成立的纯逻辑刻画"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的纯逻辑刻画"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第三章（第 20 至 24 条）：送达文书 -/

@[legal_model, legal_non_action] inductive JudicialDocumentKind where
  | summons
  | notice
  | indictment
  | judgment
  | otherJudicialDocument
  deriving DecidableEq, Repr

@[legal_model] def judicialDocumentKinds : LegalModel (List JudicialDocumentKind) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 20 "1"
       "办案机关需要外国协助送达传票、通知书、起诉书、判决书和其他司法文书的，应当制作刑事司法协助请求书并附相关材料，经所属主管机关审核同意后，由对外联系机关及时向外国提出请求。"
     methods := [.literal]
     conclusion := "协助送达文书范围包括传票、通知书、起诉书、判决书和其他司法文书五类，向外国请求须经办案机关制作、所属主管机关审核同意、对外联系机关提出。"
     scopeNote := "第20条规定向外国请求送达，第22条第1款对应外国向中国请求送达的同一五类文书。" },
   [.summons, .notice, .indictment, .judgment, .otherJudicialDocument]⟩

@[legal_model] def judicialDocumentKindsMapping :
    LegalModel.EnumerationMapping judicialDocumentKinds where
  entries := [
    ("传票", [.summons]),
    ("通知书", [.notice]),
    ("起诉书", [.indictment]),
    ("判决书", [.judgment]),
    ("其他司法文书", [.otherJudicialDocument])]

@[legal_model] structure Art20OutboundServiceFacts where
  docKind : Option JudicialDocumentKind
  preparedRequestAndMaterials : FactStatus
  approvedByCompetentOrgan : FactStatus
  submittedByLiaisonOrgan : FactStatus

@[legal_model] def art20OutboundServiceValid :
    LegalModel (Art20OutboundServiceFacts → FactStatus) :=
  ⟨{ judicialDocumentKinds.reading with
     conclusion := "文书属五类之一且完成制作、审核同意与对外联系机关提出三步程序即符合第20条要求。"
     externalFacts := ["文书种类、请求书与材料齐备、所属主管机关审核同意、对外联系机关提出。"] },
   fun f =>
     let kindOk := match f.docKind with
       | some k => FactStatus.ofBool (judicialDocumentKinds.expected.contains k)
       | none => .undetermined
     FactStatus.all
       [kindOk, f.preparedRequestAndMaterials, f.approvedByCompetentOrgan,
        f.submittedByLiaisonOrgan]⟩

theorem art20_outbound_service_iff (f : Art20OutboundServiceFacts)
    (k : JudicialDocumentKind) (hk : f.docKind = some k) :
    art20OutboundServiceValid.expected f = .established ↔
      f.preparedRequestAndMaterials = .established ∧
      f.approvedByCompetentOrgan = .established ∧
      f.submittedByLiaisonOrgan = .established := by
  cases k <;>
    simp [art20OutboundServiceValid, judicialDocumentKinds, hk, FactStatus.all,
      FactStatus.and_eq_established_iff, FactStatus.ofBool]

/-- 第 21、23 条请求送达文书须载明的三项内容（双向同构）。 -/
@[legal_model, legal_non_action] inductive ServiceRequestField where
  | recipientName
  | serviceAddress
  | rightsAndObligationsNotice
  deriving DecidableEq, Repr

@[legal_model] def serviceRequestFields : LegalModel (List ServiceRequestField) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 21 "1"
       "向外国请求送达文书的,请求书应当载明受送达人的姓名或者名称、送达的地址以及需要告知受送达人的相关权利和义务。"
     methods := [.literal]
     conclusion := "向外国请求送达文书的请求书须完整载明受送达人姓名或名称、送达地址及需告知的权利义务三项。"
     scopeNote := "第21条适用于我国向外请求。" },
   [.recipientName, .serviceAddress, .rightsAndObligationsNotice]⟩

@[legal_model] def serviceRequestFieldsMapping :
    LegalModel.EnumerationMapping serviceRequestFields where
  entries := [
    ("受送达人的姓名或者名称", [.recipientName]),
    ("送达的地址", [.serviceAddress]),
    ("需要告知受送达人的相关权利和义务", [.rightsAndObligationsNotice])]

@[legal_model] def art21OutboundServiceContent :
    LegalModel ((ServiceRequestField → FactStatus) → FactStatus) :=
  ⟨{ serviceRequestFields.reading with
     conclusion := "向外国请求送达文书三项法定载明事项缺一不可。" },
   fun hasField => FactStatus.all (serviceRequestFields.expected.map hasField)⟩

theorem art21_service_content_iff (hasField : ServiceRequestField → FactStatus) :
    art21OutboundServiceContent.expected hasField = .established ↔
      ∀ k : ServiceRequestField, hasField k = .established := by
  simp only [art21OutboundServiceContent, FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · intro hall k
    apply hall (hasField k)
    refine ⟨k, ?_, rfl⟩
    cases k <;> decide
  · rintro hall _ ⟨k, _, rfl⟩
    exact hall k

/-- 第 23 条：外国向中华人民共和国请求送达文书的三项法定载明事项。 -/
@[legal_model] def art23InboundServiceContent :
    LegalModel ((ServiceRequestField → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 23 "1"
       "外国向中华人民共和国请求送达文书的,请求书应当载明受送达人的姓名或者名称、送达的地址以及需要告知受送达人的相关权利和义务。"
     methods := [.literal]
     conclusion := "外国向我国请求送达文书同样须完整载明受送达人姓名或名称、送达地址及需告知的权利义务三项。"
     scopeNote := "第23条适用于外国向我国请求，与第21条共享三项内容清单但分别绑定各自法源。" },
   fun hasField => FactStatus.all (serviceRequestFields.expected.map hasField)⟩

theorem art23_inbound_service_content_iff (hasField : ServiceRequestField → FactStatus) :
    art23InboundServiceContent.expected hasField = .established ↔
      ∀ k : ServiceRequestField, hasField k = .established := by
  simp only [art23InboundServiceContent, FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · intro hall k
    apply hall (hasField k)
    refine ⟨k, ?_, rfl⟩
    cases k <;> decide
  · rintro hall _ ⟨k, _, rfl⟩
    exact hall k

/-- 第 22 条外国请求送达审查事实。
第 2 款“至迟在开庭前三个月提出”严格调用 `CnLaw.TimePeriod.Ymd.subMonthsClamped? hearingDate 3`，
严禁以固定天数近似三个公历月。 -/
@[legal_model] structure Art22InboundServiceFacts where
  isAppearanceSummons : FactStatus
  treatySpecifiesDeadline : FactStatus
  compliesWithTreatyDeadline : FactStatus
  hearingDate : Ymd
  submissionDate : Ymd
  recipientIsPrcCitizen : FactStatus
  summonsForInterrogationOrAsDefendant : FactStatus

@[legal_model] structure Art22Outcome where
  /-- 第 1 款：协助送达不代表承认外国司法文书法律效力（恒为 `negated`）。 -/
  recognizesForeignDocumentLegalEffect : FactStatus
  /-- 第 2 款：出庭传票提交是否满足条约期限或开庭前三个公历月截止日。 -/
  summonsDeadlineMet : FactStatus
  /-- 第 3 款：中国是否免除协助送达义务（`established` 表示不负有协助送达义务，不等于明文禁止）。 -/
  exemptFromDutyToServe : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22DefaultSummonsCutoff : LegalModel (Ymd → Option Ymd) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 22 "2"
       "请求协助送达出庭传票的,应当按照有关条约规定的期限提出。没有条约或者条约没有规定的，应当至迟在开庭前三个月提出。"
     methods := [.literal]
     conclusion := "无条约或条约未规定期限时，出庭传票最迟提交日为开庭日前推三个公历月的对应日（无对应日时截断至目标月最后一日）。"
     scopeNote := "采用公历自然月回推，实际日历跨度随大小月与平闰二月在 89 至 92 日间变动。"
     externalFacts := ["外国法院确定的开庭公历日期。"] },
   fun hearingDate => hearingDate.subMonthsClamped? 3⟩

@[legal_model] def art22EvaluateInboundService : LegalModel (Art22InboundServiceFacts → Art22Outcome) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 22 "1"
       "外国可以请求中华人民共和国协助送达传票、通知书、起诉书、判决书和其他司法文书。中华人民共和国协助送达司法文书,不代表对外国司法文书法律效力的承认。"
     supporting := [
       ⟨art22DefaultSummonsCutoff.reading.source, .relatedProvision,
         "第2款规定出庭传票条约期限优先、无规定时至迟开庭前三个月提出。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 22 "3"
         "对于要求中华人民共和国公民接受讯问或者作为被告人出庭的传票,中华人民共和国不负有协助送达的义务。",
         .relatedProvision, "第3款规定涉及中国公民接受讯问或作为被告人出庭传票时不负协助送达义务。"⟩]
     methods := [.literal]
     conclusion := "协助送达不构成对外国文书法律效力的承认；出庭传票无条约规定时须至迟在开庭前三个公历月提出；要求中国公民接受讯问或作为被告人出庭的传票不负有协助送达义务。"
     scopeNote := "第3款法律效果为“不负有协助送达的义务”，严格区别于绝对禁止送达。"
     externalFacts := ["是否出庭传票、条约是否规定期限及是否合规、开庭日、提出日、受送达人是否中国公民及是否要求接受讯问或作为被告人出庭。"] },
   fun f =>
     let deadlineMet := match f.isAppearanceSummons with
       | .negated => .established
       | .undetermined => .undetermined
       | .established =>
         match f.treatySpecifiesDeadline with
         | .established => f.compliesWithTreatyDeadline
         | .undetermined => .undetermined
         | .negated =>
           if !f.submissionDate.valid then .undetermined
           else
             match art22DefaultSummonsCutoff.expected f.hearingDate with
             | none => .undetermined
             | some cutoff => FactStatus.ofBool (f.submissionDate.le cutoff)
     let exempt := f.isAppearanceSummons.and
       (f.recipientIsPrcCitizen.and f.summonsForInterrogationOrAsDefendant)
     { recognizesForeignDocumentLegalEffect := .negated
       summonsDeadlineMet := deadlineMet
       exemptFromDutyToServe := exempt }⟩

/-- 精确公历三个月边界与平闰年跨度证明：
- 开庭日 `2025-05-01` → 截止日 `2025-02-01`（相隔 89 日）；
- 开庭日 `2025-05-31` → 截断至 `2025-02-28`（相隔 92 日），`2025-03-01` 逾期；
- 开庭日 `2024-05-31`（闰年）→ 截断至 `2024-02-29`（相隔 92 日）；
同时证成无论何种输入，协助送达均不产生对外国文书法律效力的承认。 -/
theorem art22_three_calendar_months_and_citizen_exemption (f : Art22InboundServiceFacts) :
    (art22EvaluateInboundService.expected f).recognizesForeignDocumentLegalEffect = .negated ∧
    art22DefaultSummonsCutoff.expected ⟨2025, 5, 1⟩ = some ⟨2025, 2, 1⟩ ∧
    ((Ymd.mk 2025 5 1).toOrdinal - (Ymd.mk 2025 2 1).toOrdinal = 89) ∧
    art22DefaultSummonsCutoff.expected ⟨2025, 5, 31⟩ = some ⟨2025, 2, 28⟩ ∧
    ((Ymd.mk 2025 5 31).toOrdinal - (Ymd.mk 2025 2 28).toOrdinal = 92) ∧
    art22DefaultSummonsCutoff.expected ⟨2024, 5, 31⟩ = some ⟨2024, 2, 29⟩ ∧
    (art22EvaluateInboundService.expected
      ⟨.established, .negated, .undetermined, ⟨2025, 5, 31⟩, ⟨2025, 2, 28⟩,
       .established, .established⟩ = ⟨.negated, .established, .established⟩) ∧
    (art22EvaluateInboundService.expected
      ⟨.established, .negated, .undetermined, ⟨2025, 5, 31⟩, ⟨2025, 3, 1⟩,
       .negated, .negated⟩ = ⟨.negated, .negated, .negated⟩) := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem art22_evaluate_inbound_service_complete_iff (f : Art22InboundServiceFacts) :
    (art22EvaluateInboundService.expected f).recognizesForeignDocumentLegalEffect = .negated ∧
    ((art22EvaluateInboundService.expected f).summonsDeadlineMet = .established ↔
      f.isAppearanceSummons = .negated ∨
      (f.isAppearanceSummons = .established ∧
        ((f.treatySpecifiesDeadline = .established ∧ f.compliesWithTreatyDeadline = .established) ∨
         (f.treatySpecifiesDeadline = .negated ∧
          f.submissionDate.valid = true ∧
          ∃ cutoff, art22DefaultSummonsCutoff.expected f.hearingDate = some cutoff ∧
            f.submissionDate.le cutoff = true)))) ∧
    ((art22EvaluateInboundService.expected f).exemptFromDutyToServe = .established ↔
      f.isAppearanceSummons = .established ∧
      f.recipientIsPrcCitizen = .established ∧
      f.summonsForInterrogationOrAsDefendant = .established) := by
  refine ⟨rfl, ?_, ?_⟩
  · cases ha : f.isAppearanceSummons with
    | negated => simp [art22EvaluateInboundService, ha]
    | undetermined => simp [art22EvaluateInboundService, ha]
    | established =>
      cases ht : f.treatySpecifiesDeadline with
      | established => simp [art22EvaluateInboundService, ha, ht]
      | undetermined => simp [art22EvaluateInboundService, ha, ht]
      | negated =>
        cases hv : f.submissionDate.valid with
        | false => simp [art22EvaluateInboundService, ha, ht, hv]
        | true =>
          cases hc : art22DefaultSummonsCutoff.expected f.hearingDate with
          | none => simp [art22EvaluateInboundService, ha, ht, hv, hc]
          | some cutoff =>
            cases hle : f.submissionDate.le cutoff <;>
              simp [art22EvaluateInboundService, ha, ht, hv, hc, hle, FactStatus.ofBool]
  · simp [art22EvaluateInboundService, FactStatus.and_eq_established_iff]

/-- 第 24 条：送达执行结果逐级告知及送达回执附件要求（除无法送达情形外）。 -/
@[legal_model] structure Art24ServiceReportFacts where
  reportedViaCompetentToLiaison : FactStatus
  liaisonNotifiedRequestingState : FactStatus
  serviceImpossible : FactStatus
  signedReceiptOrProofAttached : FactStatus

@[legal_model] def art24ServiceReportCompliant : LegalModel (Art24ServiceReportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 24 "1"
       "负责执行协助送达文书的人民法院或者其他办案机关,应当及时将执行结果通过所属主管机关告知对外联系机关，由对外联系机关告知请求国。除无法送达的情形外，应当附有受送达人签收的送达回执或者其他证明文件。"
     methods := [.literal]
     conclusion := "送达结果须经所属主管机关转对外联系机关再告知请求国；除确认无法送达外，必须附有受送达人签收的送达回执或其他证明文件。"
     scopeNote := "无法送达时免附签收回执，但不免除逐级告知执行结果的义务。"
     externalFacts := ["是否逐级告知对外联系机关、对外联系机关是否告知请求国、是否无法送达及是否附签收回执或证明文件。"] },
   fun f =>
     let receiptCheck := match f.serviceImpossible with
       | .established => .established
       | .negated => f.signedReceiptOrProofAttached
       | .undetermined => .undetermined
     FactStatus.all
       [f.reportedViaCompetentToLiaison, f.liaisonNotifiedRequestingState, receiptCheck]⟩

theorem art24_receipt_exception_iff (f : Art24ServiceReportFacts) :
    (f.serviceImpossible = .negated →
      (art24ServiceReportCompliant.expected f = .established ↔
        f.reportedViaCompetentToLiaison = .established ∧
        f.liaisonNotifiedRequestingState = .established ∧
        f.signedReceiptOrProofAttached = .established)) ∧
    (f.serviceImpossible = .established →
      (art24ServiceReportCompliant.expected f = .established ↔
        f.reportedViaCompetentToLiaison = .established ∧
        f.liaisonNotifiedRequestingState = .established)) := by
  constructor
  · intro h; simp [art24ServiceReportCompliant, h, FactStatus.all, FactStatus.and_eq_established_iff]
  · intro h; simp [art24ServiceReportCompliant, h, FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 第四章（第 25 至 30 条）：调查取证 -/

@[legal_model, legal_non_action] inductive InvestigationMatter where
  | locateOrIdentifyPersons
  | queryAssetsOrFinancialAccounts
  | obtainTestimonyOrStatements
  | obtainDocsRecordsDataItems
  | obtainExpertOpinions
  | inspectSiteItemPersonCorpse
  | searchPersonItemResidencePlace
  | otherInvestigationMatter
  deriving DecidableEq, Repr

@[legal_model] def investigationMatters : LegalModel (List InvestigationMatter) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 25 "1"
       "办案机关需要外国就下列事项协助调查取证的,应当制作刑事司法协助请求书并附相关材料,经所属主管机关审核同意后，由对外联系机关及时向外国提出请求："
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 25 "1.1" "（一）查找、辨认有关人员;", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 25 "1.2" "（二）查询、核实涉案财物、金融账户信息;", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 25 "1.3" "（三）获取并提供有关人员的证言或者陈述;", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 25 "1.4" "（四）获取并提供有关文件、记录、电子数据和物品;", .relatedProvision, "第4项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 25 "1.5" "（五）获取并提供鉴定意见;", .relatedProvision, "第5项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 25 "1.6" "（六）勘验或者检查场所、物品、人身、尸体;", .relatedProvision, "第6项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 25 "1.7" "（七）搜查人身、物品、住所和其他有关场所;", .relatedProvision, "第7项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 25 "1.8" "（八）其他事项。", .relatedProvision, "第8项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 25 "2"
         "请求外国协助调查取证时,办案机关可以同时请求在执行请求时派员到场。", .relatedProvision,
         "第2款同时请求派员到场的权限。"⟩]
     methods := [.literal]
     conclusion := "调查取证协助明列八类事项（含第8项开放事项），向外提出须经制作、审核同意、对外联系机关提交，并可同时请求执行时派员到场。"
     scopeNote := "第28条第1款转致同一八类事项适用于外国向中国请求。" },
   [.locateOrIdentifyPersons, .queryAssetsOrFinancialAccounts, .obtainTestimonyOrStatements,
    .obtainDocsRecordsDataItems, .obtainExpertOpinions, .inspectSiteItemPersonCorpse,
    .searchPersonItemResidencePlace, .otherInvestigationMatter]⟩

@[legal_model] def investigationMattersMapping :
    LegalModel.EnumerationMapping investigationMatters where
  entries := [
    ("查找、辨认有关人员", [.locateOrIdentifyPersons]),
    ("查询、核实涉案财物、金融账户信息", [.queryAssetsOrFinancialAccounts]),
    ("获取并提供有关人员的证言或者陈述", [.obtainTestimonyOrStatements]),
    ("获取并提供有关文件、记录、电子数据和物品", [.obtainDocsRecordsDataItems]),
    ("获取并提供鉴定意见", [.obtainExpertOpinions]),
    ("勘验或者检查场所、物品、人身、尸体", [.inspectSiteItemPersonCorpse]),
    ("搜查人身、物品、住所和其他有关场所", [.searchPersonItemResidencePlace]),
    ("其他事项", [.otherInvestigationMatter])]

@[legal_model] def art25OutboundInvestigationValid :
    LegalModel (Option InvestigationMatter → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ investigationMatters.reading with
     conclusion := "请求事项属第25条第1款范围且满足制作、主管机关审核同意与对外联系机关提出三要件即合规。"
     externalFacts := ["协助调查取证事项类别、请求书与材料齐备、主管机关审核同意、对外联系机关提出。"] },
   fun matter prepared approved submitted =>
     let mOk := match matter with
       | some m => FactStatus.ofBool (investigationMatters.expected.contains m)
       | none => .undetermined
     FactStatus.all [mOk, prepared, approved, submitted]⟩

theorem art25_investigation_iff (m : InvestigationMatter) (p a s : FactStatus) :
    art25OutboundInvestigationValid.expected (some m) p a s = .established ↔
      p = .established ∧ a = .established ∧ s = .established := by
  cases m <;> simp [art25OutboundInvestigationValid, investigationMatters, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.ofBool]

/-- 第 26 条调查取证请求书“根据需要”载明的九类事项。 -/
@[legal_model, legal_non_action] inductive InvestigationContentItem where
  | subjectIdentityInfo
  | questionsToAsk
  | targetToLocateOrIdentify
  | assetAndAccountDetails
  | documentRecordDataDetails
  | appraisalObjectDetails
  | inspectionSiteOrItemDetails
  | searchTargetDetails
  | otherHelpfulMaterials
  deriving DecidableEq, Repr

@[legal_model] def investigationContentItems : LegalModel (List InvestigationContentItem) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 26 "1"
       "向外国请求调查取证的,请求书及所附材料应当根据需要载明下列事项:"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 26 "1.1" "（一）被调查人的姓名、性别、住址、身份信息、联系方式和有助于确认被调查人的其他资料;", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 26 "1.2" "（二）需要向被调查人提问的问题;", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 26 "1.3" "（三）需要查找、辨认人员的姓名、性别、住址、身份信息、联系方式、外表和行为特征以及有助于查找、辨认的其他资料;", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 26 "1.4" "（四）需要查询、核实的涉案财物的权属、地点、特性、外形和数量等具体信息，需要查询、核实的金融账户相关信息;", .relatedProvision, "第4项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 26 "1.5" "（五）需要获取的有关文件、记录、电子数据和物品的持有人、地点、特性、外形和数量等具体信息;", .relatedProvision, "第5项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 26 "1.6" "（六）需要鉴定的对象的具体信息;", .relatedProvision, "第6项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 26 "1.7" "（七）需要勘验或者检查的场所、物品等的具体信息;", .relatedProvision, "第7项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 26 "1.8" "（八）需要搜查的对象的具体信息;", .relatedProvision, "第8项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 26 "1.9" "（九）有助于执行请求的其他材料。", .relatedProvision, "第9项。"⟩]
     methods := [.literal]
     conclusion := "调查取证请求书及所附材料须按“根据需要”原则载明适用事项：凡属本案实际需要之项均须载明。"
     scopeNote := "仅对本案确定需要的事项要求载明，不需要的事项不强加义务。" },
   [.subjectIdentityInfo, .questionsToAsk, .targetToLocateOrIdentify,
    .assetAndAccountDetails, .documentRecordDataDetails, .appraisalObjectDetails,
    .inspectionSiteOrItemDetails, .searchTargetDetails, .otherHelpfulMaterials]⟩

@[legal_model] def investigationContentItemsMapping :
    LegalModel.EnumerationMapping investigationContentItems where
  entries := [
    ("有助于确认被调查人的其他资料", [.subjectIdentityInfo]),
    ("需要向被调查人提问的问题", [.questionsToAsk]),
    ("有助于查找、辨认的其他资料", [.targetToLocateOrIdentify]),
    ("需要查询、核实的金融账户相关信息", [.assetAndAccountDetails]),
    ("需要获取的有关文件、记录、电子数据和物品", [.documentRecordDataDetails]),
    ("需要鉴定的对象的具体信息", [.appraisalObjectDetails]),
    ("需要勘验或者检查的场所、物品等的具体信息", [.inspectionSiteOrItemDetails]),
    ("需要搜查的对象的具体信息", [.searchTargetDetails]),
    ("有助于执行请求的其他材料", [.otherHelpfulMaterials])]

/-- 按“根据需要”检验九项材料：`needed i = established` 时要求 `included i = established`。 -/
@[legal_model] def art26NeededContentMet :
    LegalModel ((InvestigationContentItem → FactStatus) → (InvestigationContentItem → FactStatus) → FactStatus) :=
  ⟨{ investigationContentItems.reading with
     conclusion := "对全部九项内容逐项核对：凡经认定本案确有需要的，请求书及附件须实际载明。"
     externalFacts := ["各项是否属本案需要，以及请求书及附件是否已实际载明。"] },
   fun needed included =>
     FactStatus.all (investigationContentItems.expected.map fun i =>
       match needed i with
       | .established => included i
       | .negated => .established
       | .undetermined => .undetermined)⟩

theorem art26_needed_content_iff (needed included : InvestigationContentItem → FactStatus) :
    art26NeededContentMet.expected needed included = .established ↔
      ∀ i : InvestigationContentItem,
        needed i = .negated ∨ (needed i = .established ∧ included i = .established) := by
  simp only [art26NeededContentMet, FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · intro hall i
    have hmem : i ∈ investigationContentItems.expected := by cases i <;> decide
    have hi := hall _ ⟨i, hmem, rfl⟩
    cases hn : needed i <;> simp [hn] at hi ⊢
    exact hi
  · rintro hall _ ⟨i, _, rfl⟩
    rcases hall i with hneg | ⟨hest, hinc⟩
    · simp [hneg]
    · simp [hest, hinc]

/-- 第 27 条：被请求国要求归还证据材料或物品的，办案机关应当尽快通过对外联系机关归还。 -/
@[legal_model] def art27ReturnDutyCompliant :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 27 "1"
       "被请求国要求归还其提供的证据材料或者物品的,办案机关应当尽快通过对外联系机关归还。"
     methods := [.literal]
     conclusion := "被请求国要求归还时，办案机关负有尽快经对外联系机关归还的义务；未要求归还时不触发本条归还义务。"
     scopeNote := "仅核归还义务触发与履行通道，不设定固定天数。"
     externalFacts := ["被请求国是否要求归还、办案机关是否经对外联系机关尽快归还。"] },
   fun requestedReturn returnedViaLiaison =>
     match requestedReturn with
     | .established => returnedViaLiaison
     | .negated => .established
     | .undetermined => .undetermined⟩

theorem art27_return_duty_iff (req ret : FactStatus) :
    art27ReturnDutyCompliant.expected req ret = .established ↔
      req = .negated ∨ (req = .established ∧ ret = .established) := by
  cases req <;> cases ret <;> decide

/-- 第 28 条：外国向中国请求调查取证适用第 25 条第 1 款事项与第 26 条根据需要载明内容。 -/
@[legal_model] def art28InboundInvestigationValid :
    LegalModel (Option InvestigationMatter → (InvestigationContentItem → FactStatus) →
      (InvestigationContentItem → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 28 "1"
       "外国可以请求中华人民共和国就本法第二十五条第一款规定的事项协助调查取证。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 28 "2"
         "外国向中华人民共和国请求调查取证的,请求书及所附材料应当根据需要载明本法第二十六条规定的事项。",
         .relatedProvision, "第2款转致第26条根据需要载明事项。"⟩]
     methods := [.literal]
     conclusion := "外国请求调查取证须属第25条第1款八类事项范围，并满足第26条按需载明要求。"
     scopeNote := "复用第25、26条类型化范围，实体拒绝事由仍另依第4、14、16条核查。"
     externalFacts := ["请求事项类别、各项是否需要及是否载明。"] },
   fun matter needed included =>
     let mOk := match matter with
       | some m => FactStatus.ofBool (investigationMatters.expected.contains m)
       | none => .undetermined
     mOk.and (art26NeededContentMet.expected needed included)⟩

theorem art28_inbound_investigation_iff (m : InvestigationMatter)
    (needed included : InvestigationContentItem → FactStatus) :
    art28InboundInvestigationValid.expected (some m) needed included = .established ↔
      art26NeededContentMet.expected needed included = .established := by
  cases m <;> simp [art28InboundInvestigationValid, investigationMatters,
    FactStatus.and_eq_established_iff, FactStatus.ofBool]

/-- 第 29 条：外方派员到场须经同意，到场人员应当遵守中国法律并服从主管机关和办案机关安排。 -/
@[legal_model] structure Art29ForeignPresenceFacts where
  consentedToBePresent : FactStatus
  obeysPrcLaw : FactStatus
  followsOrganArrangements : FactStatus

@[legal_model] def art29ForeignPresenceCompliant :
    LegalModel (Art29ForeignPresenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 29 "1"
       "外国向中华人民共和国请求调查取证时,可以同时请求在执行请求时派员到场。经同意到场的人员应当遵守中华人民共和国法律,服从主管机关和办案机关的安排。"
     methods := [.literal]
     conclusion := "外方人员须经同意方可到场，且到场后须同时遵守中国法律并服从主管机关和办案机关安排。"
     scopeNote := "未经同意不得自行到场参与调查取证。"
     externalFacts := ["是否经同意到场、是否遵守中国法律、是否服从主管机关与办案机关安排。"] },
   fun f => FactStatus.all [f.consentedToBePresent, f.obeysPrcLaw, f.followsOrganArrangements]⟩

theorem art29_foreign_presence_iff (f : Art29ForeignPresenceFacts) :
    art29ForeignPresenceCompliant.expected f = .established ↔
      f.consentedToBePresent = .established ∧
      f.obeysPrcLaw = .established ∧
      f.followsOrganArrangements = .established := by
  simp [art29ForeignPresenceCompliant, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第 30 条：办案机关要求请求国保证归还证据材料或物品的，请求国作出保证后可以提供。 -/
@[legal_model] def art30ProvisionWithReturnAssurance :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 30 "1"
       "办案机关要求请求国保证归还其提供的证据材料或者物品,请求国作出保证的,可以提供。"
     methods := [.literal]
     conclusion := "办案机关要求归还保证的，须请求国作出归还保证后方可依本条提供；未要求保证时不受该前置条件约束。"
     scopeNote := "“可以提供”表示满足保证条件后的许可，不强制提供。"
     externalFacts := ["办案机关是否要求归还保证、请求国是否作出归还保证。"] },
   fun returnAssuranceRequired foreignAssured =>
     match returnAssuranceRequired with
     | .established => foreignAssured
     | .negated => .established
     | .undetermined => .undetermined⟩

theorem art30_return_assurance_iff (req assured : FactStatus) :
    art30ProvisionWithReturnAssurance.expected req assured = .established ↔
      req = .negated ∨ (req = .established ∧ assured = .established) := by
  cases req <;> cases assured <;> decide

/-! ## 第五章（第 31、32、34 至 38 条）：安排证人作证或协助调查与移交在押人员 -/

@[legal_model, legal_non_action] inductive WitnessTestimonyMode where
  | inPersonCrossBorder
  | videoOrAudioLink
  | assistInvestigation
  deriving DecidableEq, Repr

@[legal_model] def witnessTestimonyModes : LegalModel (List WitnessTestimonyMode) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 31 "1"
       "办案机关需要外国协助安排证人、鉴定人来中华人民共和国作证或者通过视频、音频作证,或者协助调查的，应当制作刑事司法协助请求书并附相关材料,经所属主管机关审核同意后，由对外联系机关及时向外国提出请求。"
     methods := [.literal]
     conclusion := "安排证人、鉴定人协助涵盖入境/出境当面作证、视频音频作证与协助调查三种方式，向外请求须经制作、审核同意与对外联系机关提出。"
     scopeNote := "第36条第1款对应外国向我国请求的同一三种方式。" },
   [.inPersonCrossBorder, .videoOrAudioLink, .assistInvestigation]⟩

@[legal_model] def witnessTestimonyModesMapping :
    LegalModel.EnumerationMapping witnessTestimonyModes where
  entries := [
    ("来中华人民共和国作证", [.inPersonCrossBorder]),
    ("通过视频、音频作证", [.videoOrAudioLink]),
    ("协助调查", [.assistInvestigation])]

@[legal_model] def art31OutboundWitnessRequest :
    LegalModel (Option WitnessTestimonyMode → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ witnessTestimonyModes.reading with
     conclusion := "请求方式属法定三类之一且满足三步审批报送链即符合第31条。"
     externalFacts := ["作证或协助调查方式、请求书与材料齐备、主管机关审核同意、对外联系机关提出。"] },
   fun mode prepared approved submitted =>
     let mOk := match mode with
       | some m => FactStatus.ofBool (witnessTestimonyModes.expected.contains m)
       | none => .undetermined
     FactStatus.all [mOk, prepared, approved, submitted]⟩

theorem art31_outbound_witness_iff (m : WitnessTestimonyMode) (p a s : FactStatus) :
    art31OutboundWitnessRequest.expected (some m) p a s = .established ↔
      p = .established ∧ a = .established ∧ s = .established := by
  cases m <;> simp [art31OutboundWitnessRequest, witnessTestimonyModes, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.ofBool]

/-- 第 32 条证人、鉴定人请求书根据需要载明的六类事项。 -/
@[legal_model, legal_non_action] inductive WitnessContentItem where
  | witnessIdentityInfo
  | purposeNecessityTimePlace
  | witnessRightsAndObligations
  | protectionMeasures
  | witnessAllowances
  | otherHelpfulMaterials
  deriving DecidableEq, Repr

@[legal_model] def witnessContentItems : LegalModel (List WitnessContentItem) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 32 "1"
       "向外国请求安排证人、鉴定人作证或者协助调查的,请求书及所附材料应当根据需要载明下列事项："
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 32 "1.1" "（一）证人、鉴定人的姓名、性别、住址、身份信息、联系方式和有助于确认证人、鉴定人的其他资料;", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 32 "1.2" "（二）作证或者协助调查的目的、必要性、时间和地点等;", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 32 "1.3" "（三）证人、鉴定人的权利和义务;", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 32 "1.4" "（四）对证人、鉴定人的保护措施;", .relatedProvision, "第4项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 32 "1.5" "（五）对证人、鉴定人的补助;", .relatedProvision, "第5项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 32 "1.6" "（六）有助于执行请求的其他材料。", .relatedProvision, "第6项。"⟩]
     methods := [.literal]
     conclusion := "按“根据需要”原则核验证人、鉴定人请求书六项载明内容。"
     scopeNote := "第36条第2款转致同一六项清单适用于外国向我国请求。" },
   [.witnessIdentityInfo, .purposeNecessityTimePlace, .witnessRightsAndObligations,
    .protectionMeasures, .witnessAllowances, .otherHelpfulMaterials]⟩

@[legal_model] def witnessContentItemsMapping :
    LegalModel.EnumerationMapping witnessContentItems where
  entries := [
    ("有助于确认证人、鉴定人的其他资料", [.witnessIdentityInfo]),
    ("作证或者协助调查的目的、必要性、时间和地点等", [.purposeNecessityTimePlace]),
    ("证人、鉴定人的权利和义务", [.witnessRightsAndObligations]),
    ("对证人、鉴定人的保护措施", [.protectionMeasures]),
    ("对证人、鉴定人的补助", [.witnessAllowances]),
    ("有助于执行请求的其他材料", [.otherHelpfulMaterials])]

@[legal_model] def art32WitnessContentMet :
    LegalModel ((WitnessContentItem → FactStatus) → (WitnessContentItem → FactStatus) → FactStatus) :=
  ⟨{ witnessContentItems.reading with
     conclusion := "凡本案确有需要的证人请求事项均须在请求书及所附材料中载明。" },
   fun needed included =>
     FactStatus.all (witnessContentItems.expected.map fun i =>
       match needed i with
       | .established => included i
       | .negated => .established
       | .undetermined => .undetermined)⟩

theorem art32_witness_content_iff (needed included : WitnessContentItem → FactStatus) :
    art32WitnessContentMet.expected needed included = .established ↔
      ∀ i : WitnessContentItem,
        needed i = .negated ∨ (needed i = .established ∧ included i = .established) := by
  simp only [art32WitnessContentMet, FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · intro hall i
    have hmem : i ∈ witnessContentItems.expected := by cases i <;> decide
    have hi := hall _ ⟨i, hmem, rfl⟩
    cases hn : needed i <;> simp [hn] at hi ⊢
    exact hi
  · rintro hall _ ⟨i, _, rfl⟩
    rcases hall i with hneg | ⟨hest, hinc⟩
    · simp [hneg]
    · simp [hest, hinc]

/-- 第 34 条：对来中华人民共和国作证或者协助调查的证人、鉴定人，办案机关应当依法给予补助。 -/
@[legal_model] def art34AllowanceRequired : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 34 "1"
       "对来中华人民共和国作证或者协助调查的证人、鉴定人，办案机关应当依法给予补助。"
     methods := [.literal]
     conclusion := "凡来华作证或协助调查的证人、鉴定人，办案机关依法负有给予补助的强制义务。"
     scopeNote := "具体补助项目与数额由配套经费标准确定。"
     externalFacts := ["是否来华作证或协助调查、办案机关是否依法给予补助。"] },
   fun cameToPrcToTestifyOrAssist allowanceGranted =>
     match cameToPrcToTestifyOrAssist with
     | .established => allowanceGranted
     | .negated => .established
     | .undetermined => .undetermined⟩

theorem art34_allowance_iff (came granted : FactStatus) :
    art34AllowanceRequired.expected came granted = .established ↔
      came = .negated ∨ (came = .established ∧ granted = .established) := by
  cases came <;> cases granted <;> decide

/-- 第 35 条：来华作证或协助调查的在押人员移交协议、遵守协议、依法羁押与及时送回。 -/
@[legal_model] structure Art35InboundDetaineeFacts where
  personInCustodyAbroad : FactStatus
  priorAgreementByLiaisonAndCompetentOrgan : FactStatus
  compliesWithAgreementAndLawfulCustody : FactStatus
  timelyReturnedAfterCompletion : FactStatus

@[legal_model] def art35InboundDetaineeTransfer :
    LegalModel (Art35InboundDetaineeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 35 "1"
       "来中华人民共和国作证或者协助调查的人员系在押人员的,由对外联系机关会同主管机关与被请求国就移交在押人员的相关事项事先达成协议。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 35 "2"
         "主管机关和办案机关应当遵守协议内容,依法对被移交的人员予以羁押,并在作证或者协助调查结束后及时将其送回被请求国。",
         .relatedProvision, "第2款遵守协议、依法羁押与及时送回义务。"⟩]
     methods := [.literal]
     conclusion := "来华作证或协助调查系在押人员时，须事先由对外联系机关会同主管机关与被请求国达成协议，并全程遵守协议、依法羁押、结束后及时送回。"
     scopeNote := "非在押人员不适用本条移交协议。"
     externalFacts := ["是否系在押人员、是否事先会同达成协议、是否遵守协议依法羁押及结束后是否及时送回。"] },
   fun f =>
     match f.personInCustodyAbroad with
     | .negated => .established
     | .undetermined => .undetermined
     | .established =>
       FactStatus.all
         [f.priorAgreementByLiaisonAndCompetentOrgan,
          f.compliesWithAgreementAndLawfulCustody,
          f.timelyReturnedAfterCompletion]⟩

theorem art35_inbound_detainee_iff (f : Art35InboundDetaineeFacts)
    (hc : f.personInCustodyAbroad = .established) :
    art35InboundDetaineeTransfer.expected f = .established ↔
      f.priorAgreementByLiaisonAndCompetentOrgan = .established ∧
      f.compliesWithAgreementAndLawfulCustody = .established ∧
      f.timelyReturnedAfterCompletion = .established := by
  simp [art35InboundDetaineeTransfer, hc, FactStatus.all, FactStatus.and_eq_established_iff]

theorem art35_inbound_detainee_complete_iff (f : Art35InboundDetaineeFacts) :
    art35InboundDetaineeTransfer.expected f = .established ↔
      f.personInCustodyAbroad = .negated ∨
      (f.personInCustodyAbroad = .established ∧
       f.priorAgreementByLiaisonAndCompetentOrgan = .established ∧
       f.compliesWithAgreementAndLawfulCustody = .established ∧
       f.timelyReturnedAfterCompletion = .established) := by
  cases hc : f.personInCustodyAbroad <;>
    simp [art35InboundDetaineeTransfer, hc, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第 36 条：外国请求安排证人/鉴定人赴外或视频音频作证，须满足第 32 条载明要求并就第 33 条第 1 款作出书面保证。 -/
@[legal_model] structure Art36InboundWitnessRequestFacts where
  mode : Option WitnessTestimonyMode
  contentNeeded : WitnessContentItem → FactStatus
  contentIncluded : WitnessContentItem → FactStatus
  writtenAssuranceOfArt33Para1Immunity : FactStatus

@[legal_model] def art36InboundWitnessRequestValid :
    LegalModel (Art36InboundWitnessRequestFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 36 "3"
       "请求国应当就本法第三十三条第一款规定的内容作出书面保证。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 36 "1"
         "外国可以请求中华人民共和国协助安排证人、鉴定人赴外国作证或者通过视频、音频作证，或者协助调查。",
         .relatedProvision, "第1款外国请求安排证人、鉴定人范围。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 36 "2"
         "外国向中华人民共和国请求安排证人、鉴定人作证或者协助调查的,请求书及所附材料应当根据需要载明本法第三十二条规定的事项。",
         .relatedProvision, "第2款转致第32条载明事项。"⟩]
     methods := [.literal]
     conclusion := "外国请求安排证人、鉴定人赴外或视音频作证及协助调查，须满足法定方式、第32条按需载明事项，并由请求国就第33条第1款离境前不受追诉及人身自由保障作出书面保证。"
     scopeNote := "第3款仅转致第33条第1款安全保障内容，不替代第37条证人本人书面同意。"
     externalFacts := ["作证方式、第32条按需内容是否齐备、请求国是否作出书面安全保障保证。"] },
   fun f =>
     let mOk := match f.mode with
       | some m => FactStatus.ofBool (witnessTestimonyModes.expected.contains m)
       | none => .undetermined
     FactStatus.all
       [mOk, art32WitnessContentMet.expected f.contentNeeded f.contentIncluded,
        f.writtenAssuranceOfArt33Para1Immunity]⟩

theorem art36_requires_written_immunity_assurance (f : Art36InboundWitnessRequestFacts)
    (hno : f.writtenAssuranceOfArt33Para1Immunity = .negated) :
    art36InboundWitnessRequestValid.expected f = .negated := by
  simp only [art36InboundWitnessRequestValid, hno, FactStatus.all]
  generalize (match f.mode with
    | some m => FactStatus.ofBool (witnessTestimonyModes.expected.contains m)
    | none => FactStatus.undetermined) = a
  generalize art32WitnessContentMet.expected f.contentNeeded f.contentIncluded = b
  cases a <;> cases b <;> rfl

theorem art36_inbound_witness_request_complete_iff (f : Art36InboundWitnessRequestFacts) :
    art36InboundWitnessRequestValid.expected f = .established ↔
      f.mode.isSome = true ∧
      art32WitnessContentMet.expected f.contentNeeded f.contentIncluded = .established ∧
      f.writtenAssuranceOfArt33Para1Immunity = .established := by
  cases hm : f.mode with
  | none =>
    simp [art36InboundWitnessRequestValid, hm, FactStatus.all, FactStatus.and_eq_established_iff]
  | some m =>
    cases m <;>
      simp [art36InboundWitnessRequestValid, witnessTestimonyModes, hm, FactStatus.all,
        FactStatus.and_eq_established_iff, FactStatus.ofBool]

/-- 第 37 条：证人/鉴定人书面同意的逐级通报，以及视频音频作证时派员到场和发现损害底线情形时及时制止的义务。 -/
@[legal_model] structure Art37WitnessExecutionFacts where
  witnessWrittenConsent : FactStatus
  isVideoOrAudioTestimony : FactStatus
  organStaffPresentOnSite : FactStatus
  harmOrBasicPrincipleBreachDetected : FactStatus
  timelyHalted : FactStatus

@[legal_model] def art37WitnessExecution :
    LegalModel (Art37WitnessExecutionFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 37 "2"
       "安排证人、鉴定人通过视频、音频作证的,主管机关或者办案机关应当派员到场,发现有损害中华人民共和国的主权、安全和社会公共利益以及违反中华人民共和国法律的基本原则的情形的,应当及时制止。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 37 "1"
         "证人、鉴定人书面同意作证或者协助调查的,办案机关应当及时将证人、鉴定人的意愿、要求和条件通过所属主管机关通知对外联系机关,由对外联系机关通知请求国。",
         .relatedProvision, "第1款证人书面同意后的逐级通报义务。"⟩]
     methods := [.literal]
     conclusion := "证人、鉴定人书面同意时启动逐级通知义务；视频、音频作证须派员到场监督，一旦发现损害主权安全公共利益或违反中国法律基本原则情形必须及时制止。"
     scopeNote := "未经证人、鉴定人书面同意不得启动第1款通报；视频音频作证发现底线违规未制止即违法。"
     externalFacts := ["证人是否书面同意、是否视频音频作证、是否派员到场、是否发现违规情形及是否及时制止。"] },
   fun f =>
     let videoSafeguard := match f.isVideoOrAudioTestimony with
       | .negated => .established
       | .undetermined => .undetermined
       | .established =>
         let haltCheck := match f.harmOrBasicPrincipleBreachDetected with
           | .established => f.timelyHalted
           | .negated => .established
           | .undetermined => .undetermined
         f.organStaffPresentOnSite.and haltCheck
     (f.witnessWrittenConsent, videoSafeguard)⟩

theorem art37_video_halt_duty_iff (f : Art37WitnessExecutionFacts)
    (hv : f.isVideoOrAudioTestimony = .established)
    (hh : f.harmOrBasicPrincipleBreachDetected = .established) :
    (art37WitnessExecution.expected f).2 = .established ↔
      f.organStaffPresentOnSite = .established ∧ f.timelyHalted = .established := by
  simp [art37WitnessExecution, hv, hh, FactStatus.and_eq_established_iff]

theorem art37_witness_execution_complete_iff (f : Art37WitnessExecutionFacts) :
    (art37WitnessExecution.expected f).1 = f.witnessWrittenConsent ∧
    ((art37WitnessExecution.expected f).2 = .established ↔
      f.isVideoOrAudioTestimony = .negated ∨
      (f.isVideoOrAudioTestimony = .established ∧
       f.organStaffPresentOnSite = .established ∧
       (f.harmOrBasicPrincipleBreachDetected = .negated ∨
        (f.harmOrBasicPrincipleBreachDetected = .established ∧ f.timelyHalted = .established)))) := by
  refine ⟨rfl, ?_⟩
  cases hv : f.isVideoOrAudioTestimony with
  | negated => simp [art37WitnessExecution, hv]
  | undetermined => simp [art37WitnessExecution, hv]
  | established =>
    cases hh : f.harmOrBasicPrincipleBreachDetected <;>
      simp [art37WitnessExecution, hv, hh, FactStatus.and_eq_established_iff]

/-- 第 38 条：移交我国在押人员出国作证的“返回保证 + 主管机关同意 + 本人同意 + 事先协议”四要件，
以及第 2 款在外国羁押期限折抵刑期规则（含未决在押人员范围边界候选对照）。 -/
@[legal_model] structure Art38OutboundDetaineeFacts where
  foreignReturnGuarantee : FactStatus
  competentOrganConsents : FactStatus
  detaineeConsents : FactStatus
  priorAgreementReached : FactStatus
  sentencedTermDays : Option Nat
  foreignDetentionDays : Nat

/-- 第 38 条第 2 款折抵后剩余刑期（有生效判处刑期时一日折抵一日，无生效刑期时返回 `none`）。 -/
@[legal_model] def art38RemainingDaysAfterForeignCustody (sentenced : Option Nat)
    (foreignDetentionDays : Nat) : Option Nat :=
  sentenced.map (fun s => s - foreignDetentionDays)

/-- 严格文义读法：第 38 条第 2 款仅写明“折抵其在中华人民共和国被判处的刑期”，
对移交出国时尚未宣判的未决在押人员未直接写明羁押折抵衔接。 -/
@[legal_model] def art38LiteralPreTrialCreditSpecified (sentenced : Option Nat) : Bool :=
  sentenced.isSome

/-- 体系衔接候选读法（待法学复核）：结合刑法与刑事诉讼法羁押折抵一般原则，
未决在押人员在外国羁押期限日后经定罪判刑亦应一并折抵。 -/
@[legal_model] def art38SystematicPreTrialCreditCovered (_sentenced : Option Nat) : Bool :=
  true

@[legal_model] def art38LiteralCandidate : Interpretation.Candidate (Option Nat) where
  id := "criminal-assistance.art38.pretrial-credit.literal"
  provisionId := "cn_09_010:2018-10-26:38.2"
  methods := [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国国际刑事司法协助法》第38条第2款"
    effectiveDate := some 20181026
    scopeNote := "候选解释：条文字面仅及于“被判处的刑期”，未决羁押与无罪赔偿衔接未明示；待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun s => art38LiteralPreTrialCreditSpecified s = true

@[legal_model] def art38SystematicCandidate : Interpretation.Candidate (Option Nat) where
  id := "criminal-assistance.art38.pretrial-credit.systematic"
  provisionId := "cn_09_010:2018-10-26:38.2"
  methods := [.systematic]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "结合刑法羁押折抵一般规定涵盖未决在押人员之体系候选"
    effectiveDate := some 20181026
    scopeNote := "候选解释：主张移交时系未决羁押者日后判刑亦当然适用折抵；待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun s => art38SystematicPreTrialCreditCovered s = true

@[legal_model] structure Art38Outcome where
  transferAuthorized : FactStatus
  remainingSentenceDays : Option Nat
  candidates : List (Interpretation.Candidate (Option Nat))

@[legal_model] def art38OutboundDetaineeModel : LegalModel (Art38OutboundDetaineeFacts → Art38Outcome) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 38 "1"
       "外国请求移交在押人员出国作证或者协助调查，并保证在作证或者协助调查结束后及时将在押人员送回的,对外联系机关应当征求主管机关和在押人员的意见。主管机关和在押人员均同意出国作证或者协助调查的,由对外联系机关会同主管机关与请求国就移交在押人员的相关事项事先达成协议。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 38 "2"
         "在押人员在外国被羁押的期限，应当折抵其在中华人民共和国被判处的刑期。",
         .relatedProvision, "第2款在外国羁押期限折抵我国判处刑期。"⟩]
     methods := [.literal, .systematic]
     conclusion := "移交我国在押人员出国作证须满足外方送回保证、主管机关同意、在押人员本人同意及事先达成移交协议四要件；在外国羁押期限应当折抵我国判处刑期。"
     scopeNote := "主管机关与在押人员任一方不同意均不得移交；未决在押人员尚未宣判时第2款字面适用边界以两项 unverified 候选留待法学复核。"
     externalFacts := ["外方送回保证、主管机关同意、在押人员同意、事先协议及判处刑期与外国羁押日数。"] },
   fun f =>
     { transferAuthorized := FactStatus.all
         [f.foreignReturnGuarantee, f.competentOrganConsents,
          f.detaineeConsents, f.priorAgreementReached]
       remainingSentenceDays := art38RemainingDaysAfterForeignCustody f.sentencedTermDays f.foreignDetentionDays
       candidates := [art38LiteralCandidate, art38SystematicCandidate] }⟩

theorem art38_dual_consent_credit_and_pretrial_divergence (f : Art38OutboundDetaineeFacts)
    (s d : Nat) (hle : d ≤ s) :
    ((art38OutboundDetaineeModel.expected f).transferAuthorized = .established ↔
      f.foreignReturnGuarantee = .established ∧
      f.competentOrganConsents = .established ∧
      f.detaineeConsents = .established ∧
      f.priorAgreementReached = .established) ∧
    (art38RemainingDaysAfterForeignCustody (some s) d = some (s - d) ∧ (s - d) + d = s) ∧
    art38LiteralCandidate.isCurrent = false ∧
    art38SystematicCandidate.isCurrent = false ∧
    Interpretation.DisagreeOn (fun _ : Option Nat => True)
      art38LiteralCandidate.holds art38SystematicCandidate.holds := by
  refine ⟨by simp [art38OutboundDetaineeModel, FactStatus.all, FactStatus.and_eq_established_iff],
    ⟨rfl, by omega⟩, rfl, rfl, ?_⟩
  refine ⟨none, trivial, Or.inr ⟨rfl, ?_⟩⟩
  simp [art38LiteralCandidate, art38LiteralPreTrialCreditSpecified]

/-! ## 三态否定与完整刻画补充定理 -/

theorem art20_outbound_service_tristate_iff (f : Art20OutboundServiceFacts) :
    (art20OutboundServiceValid.expected f = .established ↔
      f.docKind.isSome = true ∧
      f.preparedRequestAndMaterials = .established ∧
      f.approvedByCompetentOrgan = .established ∧
      f.submittedByLiaisonOrgan = .established) ∧
    (art20OutboundServiceValid.expected f = .negated ↔
      f.preparedRequestAndMaterials = .negated ∨
      f.approvedByCompetentOrgan = .negated ∨
      f.submittedByLiaisonOrgan = .negated) := by
  rcases f with ⟨dk, p, a, s⟩
  cases dk with
  | none =>
    simp [art20OutboundServiceValid, FactStatus.all, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]
  | some k =>
    cases k <;>
      simp [art20OutboundServiceValid, judicialDocumentKinds, FactStatus.all,
        FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, FactStatus.ofBool]

theorem art21_service_content_negated_iff (hasField : ServiceRequestField → FactStatus) :
    art21OutboundServiceContent.expected hasField = .negated ↔
      ∃ k : ServiceRequestField, hasField k = .negated := by
  simp only [art21OutboundServiceContent, serviceRequestFields, List.map, FactStatus.all,
    FactStatus.and_eq_negated_iff, reduceCtorEq, or_false]
  constructor
  · rintro (h | h | h)
    · exact ⟨.recipientName, h⟩
    · exact ⟨.serviceAddress, h⟩
    · exact ⟨.rightsAndObligationsNotice, h⟩
  · rintro ⟨k, hk⟩
    cases k <;> simp [hk]

theorem art23_inbound_service_content_negated_iff (hasField : ServiceRequestField → FactStatus) :
    art23InboundServiceContent.expected hasField = .negated ↔
      ∃ k : ServiceRequestField, hasField k = .negated := by
  simp only [art23InboundServiceContent, serviceRequestFields, List.map, FactStatus.all,
    FactStatus.and_eq_negated_iff, reduceCtorEq, or_false]
  constructor
  · rintro (h | h | h)
    · exact ⟨.recipientName, h⟩
    · exact ⟨.serviceAddress, h⟩
    · exact ⟨.rightsAndObligationsNotice, h⟩
  · rintro ⟨k, hk⟩
    cases k <;> simp [hk]

theorem art22_evaluate_inbound_service_negated_iff (f : Art22InboundServiceFacts) :
    ((art22EvaluateInboundService.expected f).summonsDeadlineMet = .negated ↔
      f.isAppearanceSummons = .established ∧
      ((f.treatySpecifiesDeadline = .established ∧ f.compliesWithTreatyDeadline = .negated) ∨
       (f.treatySpecifiesDeadline = .negated ∧ f.submissionDate.valid = true ∧
        ∃ cutoff, art22DefaultSummonsCutoff.expected f.hearingDate = some cutoff ∧
          f.submissionDate.le cutoff = false))) ∧
    ((art22EvaluateInboundService.expected f).exemptFromDutyToServe = .negated ↔
      f.isAppearanceSummons = .negated ∨
      f.recipientIsPrcCitizen = .negated ∨
      f.summonsForInterrogationOrAsDefendant = .negated) := by
  constructor
  · cases hApp : f.isAppearanceSummons with
    | negated => simp [art22EvaluateInboundService, hApp]
    | undetermined => simp [art22EvaluateInboundService, hApp]
    | established =>
      cases hSpec : f.treatySpecifiesDeadline with
      | established => simp [art22EvaluateInboundService, hApp, hSpec]
      | undetermined => simp [art22EvaluateInboundService, hApp, hSpec]
      | negated =>
        cases hs : f.submissionDate.valid with
        | false => simp [art22EvaluateInboundService, hApp, hSpec, hs]
        | true =>
          cases hc : art22DefaultSummonsCutoff.expected f.hearingDate with
          | none => simp [art22EvaluateInboundService, hApp, hSpec, hs, hc]
          | some cutoff =>
            simp [art22EvaluateInboundService, hApp, hSpec, hs, hc, FactStatus.ofBool_eq_negated_iff]
  · simp [art22EvaluateInboundService, FactStatus.and_eq_negated_iff]

theorem art24_receipt_exception_tristate_iff (f : Art24ServiceReportFacts) :
    (art24ServiceReportCompliant.expected f = .established ↔
      f.reportedViaCompetentToLiaison = .established ∧
      f.liaisonNotifiedRequestingState = .established ∧
      (f.serviceImpossible = .established ∨
       (f.serviceImpossible = .negated ∧ f.signedReceiptOrProofAttached = .established))) ∧
    (art24ServiceReportCompliant.expected f = .negated ↔
      f.reportedViaCompetentToLiaison = .negated ∨
      f.liaisonNotifiedRequestingState = .negated ∨
      (f.serviceImpossible = .negated ∧ f.signedReceiptOrProofAttached = .negated)) := by
  rcases f with ⟨rep, notf, imp, recp⟩
  cases imp <;>
    simp [art24ServiceReportCompliant, FactStatus.all, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]

theorem art25_investigation_tristate_iff (matter : Option InvestigationMatter) (p a s : FactStatus) :
    (art25OutboundInvestigationValid.expected matter p a s = .established ↔
      matter.isSome = true ∧ p = .established ∧ a = .established ∧ s = .established) ∧
    (art25OutboundInvestigationValid.expected matter p a s = .negated ↔
      p = .negated ∨ a = .negated ∨ s = .negated) := by
  cases matter with
  | none =>
    simp [art25OutboundInvestigationValid, FactStatus.all, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]
  | some m =>
    cases m <;>
      simp [art25OutboundInvestigationValid, investigationMatters, FactStatus.all,
        FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, FactStatus.ofBool]

theorem art26_needed_content_negated_iff
    (needed included : InvestigationContentItem → FactStatus) :
    art26NeededContentMet.expected needed included = .negated ↔
      ∃ i : InvestigationContentItem, needed i = .established ∧ included i = .negated := by
  have item_neg : ∀ i : InvestigationContentItem,
      (match needed i with
       | .established => included i
       | .negated => .established
       | .undetermined => .undetermined) = .negated ↔
      needed i = .established ∧ included i = .negated := by
    intro i
    cases needed i <;> simp
  simp only [art26NeededContentMet, investigationContentItems, List.map, FactStatus.all,
    FactStatus.and_eq_negated_iff, item_neg, reduceCtorEq, or_false]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h)
    · exact ⟨.subjectIdentityInfo, h⟩
    · exact ⟨.questionsToAsk, h⟩
    · exact ⟨.targetToLocateOrIdentify, h⟩
    · exact ⟨.assetAndAccountDetails, h⟩
    · exact ⟨.documentRecordDataDetails, h⟩
    · exact ⟨.appraisalObjectDetails, h⟩
    · exact ⟨.inspectionSiteOrItemDetails, h⟩
    · exact ⟨.searchTargetDetails, h⟩
    · exact ⟨.otherHelpfulMaterials, h⟩
  · rintro ⟨i, hi⟩
    cases i <;> simp [hi]

theorem art27_return_duty_negated_iff (req ret : FactStatus) :
    art27ReturnDutyCompliant.expected req ret = .negated ↔
      req = .established ∧ ret = .negated := by
  cases req <;> cases ret <;> decide

theorem art28_inbound_investigation_tristate_iff (matter : Option InvestigationMatter)
    (needed included : InvestigationContentItem → FactStatus) :
    (art28InboundInvestigationValid.expected matter needed included = .established ↔
      matter.isSome = true ∧
      ∀ i : InvestigationContentItem,
        needed i = .negated ∨ (needed i = .established ∧ included i = .established)) ∧
    (art28InboundInvestigationValid.expected matter needed included = .negated ↔
      ∃ i : InvestigationContentItem, needed i = .established ∧ included i = .negated) := by
  cases matter with
  | none =>
    simp [art28InboundInvestigationValid, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, art26_needed_content_negated_iff]
  | some m =>
    cases m <;>
      simp [art28InboundInvestigationValid, investigationMatters, FactStatus.ofBool,
        FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
        art26_needed_content_iff, art26_needed_content_negated_iff]

theorem art29_foreign_presence_negated_iff (f : Art29ForeignPresenceFacts) :
    art29ForeignPresenceCompliant.expected f = .negated ↔
      f.consentedToBePresent = .negated ∨
      f.obeysPrcLaw = .negated ∨
      f.followsOrganArrangements = .negated := by
  simp [art29ForeignPresenceCompliant, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art30_return_assurance_negated_iff (req assured : FactStatus) :
    art30ProvisionWithReturnAssurance.expected req assured = .negated ↔
      req = .established ∧ assured = .negated := by
  cases req <;> cases assured <;> decide

theorem art31_outbound_witness_tristate_iff (mode : Option WitnessTestimonyMode)
    (p a s : FactStatus) :
    (art31OutboundWitnessRequest.expected mode p a s = .established ↔
      mode.isSome = true ∧ p = .established ∧ a = .established ∧ s = .established) ∧
    (art31OutboundWitnessRequest.expected mode p a s = .negated ↔
      p = .negated ∨ a = .negated ∨ s = .negated) := by
  cases mode with
  | none =>
    simp [art31OutboundWitnessRequest, FactStatus.all, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]
  | some m =>
    cases m <;>
      simp [art31OutboundWitnessRequest, witnessTestimonyModes, FactStatus.all,
        FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, FactStatus.ofBool]

theorem art32_witness_content_negated_iff
    (needed included : WitnessContentItem → FactStatus) :
    art32WitnessContentMet.expected needed included = .negated ↔
      ∃ i : WitnessContentItem, needed i = .established ∧ included i = .negated := by
  have item_neg : ∀ i : WitnessContentItem,
      (match needed i with
       | .established => included i
       | .negated => .established
       | .undetermined => .undetermined) = .negated ↔
      needed i = .established ∧ included i = .negated := by
    intro i
    cases needed i <;> simp
  simp only [art32WitnessContentMet, witnessContentItems, List.map, FactStatus.all,
    FactStatus.and_eq_negated_iff, item_neg, reduceCtorEq, or_false]
  constructor
  · rintro (h | h | h | h | h | h)
    · exact ⟨.witnessIdentityInfo, h⟩
    · exact ⟨.purposeNecessityTimePlace, h⟩
    · exact ⟨.witnessRightsAndObligations, h⟩
    · exact ⟨.protectionMeasures, h⟩
    · exact ⟨.witnessAllowances, h⟩
    · exact ⟨.otherHelpfulMaterials, h⟩
  · rintro ⟨i, hi⟩
    cases i <;> simp [hi]

theorem art34_allowance_negated_iff (came granted : FactStatus) :
    art34AllowanceRequired.expected came granted = .negated ↔
      came = .established ∧ granted = .negated := by
  cases came <;> cases granted <;> decide

theorem art35_inbound_detainee_negated_iff (f : Art35InboundDetaineeFacts) :
    art35InboundDetaineeTransfer.expected f = .negated ↔
      f.personInCustodyAbroad = .established ∧
      (f.priorAgreementByLiaisonAndCompetentOrgan = .negated ∨
       f.compliesWithAgreementAndLawfulCustody = .negated ∨
       f.timelyReturnedAfterCompletion = .negated) := by
  rcases f with ⟨cust, agr, comp, ret⟩
  cases cust <;>
    simp [art35InboundDetaineeTransfer, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art36_inbound_witness_request_negated_iff (f : Art36InboundWitnessRequestFacts) :
    art36InboundWitnessRequestValid.expected f = .negated ↔
      (∃ i : WitnessContentItem, f.contentNeeded i = .established ∧ f.contentIncluded i = .negated) ∨
      f.writtenAssuranceOfArt33Para1Immunity = .negated := by
  rcases f with ⟨mode, needed, included, ass⟩
  cases mode with
  | none =>
    simp [art36InboundWitnessRequestValid, FactStatus.all, FactStatus.and_eq_negated_iff,
      art32_witness_content_negated_iff]
  | some m =>
    cases m <;>
      simp [art36InboundWitnessRequestValid, witnessTestimonyModes, FactStatus.all,
        FactStatus.and_eq_negated_iff, FactStatus.ofBool, art32_witness_content_negated_iff]

theorem art37_witness_execution_negated_iff (f : Art37WitnessExecutionFacts) :
    (art37WitnessExecution.expected f).2 = .negated ↔
      f.isVideoOrAudioTestimony = .established ∧
      (f.organStaffPresentOnSite = .negated ∨
       (f.harmOrBasicPrincipleBreachDetected = .established ∧ f.timelyHalted = .negated)) := by
  rcases f with ⟨cons, vid, staff, harm, halt⟩
  cases vid <;> cases harm <;>
    simp [art37WitnessExecution, FactStatus.and_eq_negated_iff]

theorem art38_transfer_authorized_negated_iff (f : Art38OutboundDetaineeFacts) :
    (art38OutboundDetaineeModel.expected f).transferAuthorized = .negated ↔
      f.foreignReturnGuarantee = .negated ∨
      f.competentOrganConsents = .negated ∨
      f.detaineeConsents = .negated ∨
      f.priorAgreementReached = .negated := by
  simp [art38OutboundDetaineeModel, FactStatus.all, FactStatus.and_eq_negated_iff]

end CnLaw.Semantics.Procedural.ExtraditionAndIntlCriminalAssistance.IntlAssistanceServiceEvidenceAndWitnesses
