import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国档案法》开放审核、未开放档案利用与公布同意
本版自2021-01-01施行。https://www.saac.gov.cn/daj/falv/202006/79ca4f151fde470c996bec0d50601505.shtml

第28至32条。分别核对投诉处理、工作需要利用、国家档案馆馆藏开放审核、
优先利用和公布。每次核对同一档案、相关主体与同一次行为，未知保留三值。
实施条例采用2026-10-29修订文本，法规库 https://xzfg.moj.gov.cn/front/law/detail?LawID=1851
moj-1851 为来源追踪键，不作全国法律登记编号。
-/

namespace CnLaw.Semantics.Archives.UseAndPublication
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值否定确证条件，用于未履行和禁止条件的证明"]
private theorem denied (s : FactStatus) : s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值析取确证条件，区分择一同意和证据待核"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_source] def complaints : LawSource.SourceText where
  provision := ⟨.registered "cn_04_011", "2020-06-20", 28, "2"⟩
  quotation := "单位和个人持有合法证明，可以利用已经开放的档案。档案馆不按规定开放利用的，单位和个人可以向档案主管部门投诉，接到投诉的档案主管部门应当及时调查处理并将处理结果告知投诉人。"

/-- 前项为投诉权，后项为接诉后已能确认缺少法定处理步骤。
irregular 指档案馆未按规定开放利用，received 指档案主管部门实际接到本款投诉。 -/
@[legal_model] def complaint :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := complaints
     methods := [.literal]
     conclusion := "未按规定开放利用时，单位和个人可以投诉。主管部门接到投诉应及时调查处理并告知投诉人处理结果。"
     scopeNote := "投诉权和实际接诉分开，不要求先查实投诉内容再履行处理职责。核验时履行状态由外部按应履行时点确定。"
     externalFacts := ["是否未按规定开放、主管部门是否接诉、是否及时调查处理、是否依要求告知处理结果。"] },
   fun irregular received handled notified =>
     (irregular, received.and (handled.not.or notified.not))⟩

theorem handling_iff (i r h n : FactStatus) :
    (complaint.expected i r h n).2 = .established ↔
      r = .established ∧ (h = .negated ∨ n = .negated) := by
  simp only [complaint, FactStatus.and_eq_established_iff, either, denied]

theorem inquiry_without_result (i : FactStatus) :
    complaint.expected i .established .established .negated = (i, .established) := rfl

theorem no_receipt (h n : FactStatus) :
    complaint.expected .established .negated h n = (.established, .negated) := rfl

@[legal_source] def restricted : LawSource.SourceText where
  provision := ⟨.registered "cn_04_011", "2020-06-20", 29, "1"⟩
  quotation := "机关、团体、企业事业单位和其他组织以及公民根据经济建设、国防建设、教学科研和其他工作的需要，可以按照国家有关规定，利用档案馆未开放的档案以及有关机关、团体、企业事业单位和其他组织保存的档案。"
@[legal_source] def consultationText : LawSource.SourceText where
  provision := ⟨.pending "moj-1851" "中华人民共和国档案法实施条例", "2026-10-29", 34, "1"⟩
  quotation := "机关、团体、企业事业单位和其他组织以及公民利用国家档案馆保管的未开放的档案，应当经保管该档案的国家档案馆同意，必要时，国家档案馆应当征得档案形成单位或者移交单位同意。"

/-- 仅限法定主体申请利用国家档案馆保管的未开放档案。need 是工作需要，
additional 是另征同意的必要性，二者分别认定。 -/
@[legal_model] structure Request where
  need : FactStatus
  archiveConsent : FactStatus
  additional : FactStatus
  creatorConsent : FactStatus
  transferorConsent : FactStatus

@[legal_model] def useCheck : LegalModel (Request → FactStatus) :=
  ⟨{ source := restricted
     methods := [.literal, .systematic]
     supporting := [⟨consultationText, .companionNorm, "实施条例第34条第一款限定国家档案馆未开放馆藏的同意链。"⟩]
     conclusion := "工作需要与保管馆同意均须核实，必要时还须征得形成单位或移交单位同意。"
     scopeNote := "只判断本路径的需要和同意，不覆盖尚未移交的档案、其他利用要求或公布权限。"
     externalFacts := ["法定工作需要、保管馆同意、补充征求的必要性以及同一档案同一用途的各项同意。"] },
   fun r => (r.need.and r.archiveConsent).and
     (r.additional.not.or (r.creatorConsent.or r.transferorConsent))⟩

theorem use_iff (r : Request) :
    useCheck.expected r = .established ↔
      (r.need = .established ∧ r.archiveConsent = .established) ∧
      (r.additional = .negated ∨ r.creatorConsent = .established ∨
        r.transferorConsent = .established) := by
  simp only [useCheck, FactStatus.and_eq_established_iff, either, denied]

theorem supplementary_cannot_replace (a b : FactStatus) :
    useCheck.expected ⟨.established, .negated, a, b, .established⟩ = .negated := rfl

theorem additional_necessity (a : FactStatus) :
    useCheck.expected ⟨.established, .established, a, .negated, .negated⟩ = a.not ∧
    useCheck.expected ⟨.established, .established, a, .negated, .established⟩ =
      .established := by
  cases a <;> decide

@[legal_source] def review : LawSource.SourceText where
  provision := ⟨.registered "cn_04_011", "2020-06-20", 30, "1"⟩
  quotation := "馆藏档案的开放审核，由档案馆会同档案形成单位或者移交单位共同负责。尚未移交进馆档案的开放审核，由档案形成单位或者保管单位负责，并在移交时附具意见。"
@[legal_source] def succession : LawSource.SourceText where
  provision := ⟨.pending "moj-1851" "中华人民共和国档案法实施条例", "2026-10-29", 30, "1"⟩
  quotation := "国家档案馆应当建立馆藏档案开放审核协同机制，会同档案形成单位或者移交单位进行档案开放审核。档案形成单位或者移交单位撤销、合并、职权变更的，由有关的国家档案馆会同继续行使其职权的单位共同负责；无继续行使其职权的单位的，由有关的国家档案馆负责。"

/-- 所选相关单位是形成单位或移交单位。发生法定机构变化后跟踪其职权承接者。
jointOriginal 与 jointSuccessor 均指与本馆实际共同审核，不能凭机构存在推断。 -/
@[legal_model] structure ReviewFacts where
  archiveReviewed : FactStatus
  changed : FactStatus
  jointOriginal : FactStatus
  successorExists : FactStatus
  jointSuccessor : FactStatus

@[legal_model] def reviewers : LegalModel (ReviewFacts → FactStatus) :=
  ⟨{ source := review
     methods := [.literal, .systematic]
     supporting := [⟨succession, .companionNorm, "国家档案馆与原单位共同审核的机构变动例外。"⟩]
     conclusion := "一般须馆方与形成或移交单位共同审核。撤销、合并或职权变更后有承接单位的与其共同负责，确无承接单位的由馆方负责。"
     scopeNote := "只查国家档案馆馆藏的审核主体是否齐备。机构变化或承接情况待查不直接进入馆方单独负责路径。"
     externalFacts := ["馆方参加、机构变化及对应单位参加情况、承接主体存在与共同审核事实。"] },
   fun f =>
     let ordinary := f.changed.not.and f.jointOriginal
     let afterChange := f.successorExists.not.or (f.successorExists.and f.jointSuccessor)
     f.archiveReviewed.and (ordinary.or (f.changed.and afterChange))⟩

theorem ordinary_review (o s j : FactStatus) :
    reviewers.expected ⟨.established, .negated, o, s, j⟩ = o := by
  cases o <;> cases s <;> cases j <;> rfl

theorem succession_review (o j : FactStatus) :
    reviewers.expected ⟨.established, .established, o, .established, j⟩ = j := by
  cases o <;> cases j <;> rfl

theorem archive_alone (s : FactStatus) :
    reviewers.expected ⟨.established, .established, .negated, s, .negated⟩ = s.not := by
  cases s <;> rfl

theorem archive_missing (f : ReviewFacts) :
    reviewers.expected {f with archiveReviewed := .negated} = .negated := rfl

@[legal_source] def priority : LawSource.SourceText where
  provision := ⟨.registered "cn_04_011", "2020-06-20", 31, "1"⟩
  quotation := "向档案馆移交、捐献、寄存档案的单位和个人，可以优先利用该档案，并可以对档案中不宜向社会开放的部分提出限制利用的意见，档案馆应当予以支持，提供便利。"

/-- 分别返回优先利用和对指定部分提出限制利用意见的资格。 -/
@[legal_model] def contributor : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := priority
     methods := [.literal]
     conclusion := "移交、捐献或寄存者可优先利用该档案。提出限制利用意见另核所指部分不宜向社会开放。"
     scopeNote := "不推定意见等于已作出限制决定，不以优先利用取代同意手续。馆方支持、提供便利另核。"
     externalFacts := ["单位或个人与本档案的移交、捐献或寄存关系及指定部分是否不宜开放。"] },
   fun transferred donated deposited unsuitable =>
     let eligible := transferred.or (donated.or deposited)
     (eligible, eligible.and unsuitable)⟩

theorem restriction_iff (t d p u : FactStatus) :
    (contributor.expected t d p u).2 = .established ↔
      (t = .established ∨ d = .established ∨ p = .established) ∧
      u = .established := by
  simp only [contributor, FactStatus.and_eq_established_iff, either]

theorem priority_only (u : FactStatus) :
    contributor.expected .negated .established .negated u = (.established,u) := by
  cases u <;> rfl

@[legal_source] def publication : LawSource.SourceText where
  provision := ⟨.registered "cn_04_011", "2020-06-20", 32, "1"⟩
  quotation := "属于国家所有的档案，由国家授权的档案馆或者有关机关公布；未经档案馆或者有关机关同意，任何单位和个人无权公布。非国有企业、社会服务机构等单位和个人形成的档案，档案所有者有权公布。"
@[legal_source] def limits : LawSource.SourceText where
  provision := ⟨.registered "cn_04_011", "2020-06-20", 32, "2"⟩
  quotation := "公布档案应当遵守有关法律、行政法规的规定，不得损害国家安全和利益，不得侵犯他人的合法权益。"
@[legal_source] def depositTerm : LawSource.SourceText where
  provision := ⟨.pending "moj-1851" "中华人民共和国档案法实施条例", "2026-10-29", 36, "2"⟩
  quotation := "档案馆对寄存档案的公布，应当按照约定办理；没有约定的，应当征得档案所有者的同意。"

/-- 国家所有档案的普通利用人。本次拟公布是否因欠缺同意而无权，另查公布的一般限制。 -/
@[legal_model] def publicationChecks : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := publication
     methods := [.literal, .systematic]
     supporting := [⟨limits, .relatedProvision, "公布的一般合规义务及两项禁止。"⟩]
     conclusion := "未经档案馆或者有关机关同意，普通利用人无权公布国家所有档案。遵守相关法律行政法规、不损害国家安全和利益、不侵权须另核。"
     scopeNote := "同意须针对公布；已获同意只排除这一无权事由，不推定已具备完整公布资格。"
     externalFacts := ["馆方和有关机关的公布同意、法律法规遵守情况、是否损害国家安全和利益、是否侵犯他人合法权益。"] },
   fun archive organ compliance harm infringement =>
     ((archive.or organ).not, compliance.and (harm.not.and infringement.not))⟩

theorem no_consent_iff (a o c h i : FactStatus) :
    (publicationChecks.expected a o c h i).1 = .established ↔
      a = .negated ∧ o = .negated := by
  simp only [publicationChecks, denied, FactStatus.or_eq_negated_iff]

theorem consent_not_compliance (o c h : FactStatus) :
    publicationChecks.expected .established o c h .established = (.negated, .negated) := by
  cases o <;> cases c <;> cases h <;> rfl

theorem use_without_publication :
    useCheck.expected ⟨.established, .established, .negated, .negated, .negated⟩ =
      .established ∧
    (publicationChecks.expected .negated .negated .established .negated .negated).1 =
      .established := by decide

/-- 寄存档案由档案馆拟公布时，单查约定与所有者同意分支。 -/
@[legal_model] def depositCheck : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := publication
     methods := [.systematic]
     supporting := [⟨depositTerm, .companionNorm, "实施条例第36条第二款区分约定与所有者同意。"⟩]
     conclusion := "馆方公布寄存档案应按约定办理，没有约定才适用征得所有者同意的分支。"
     scopeNote := "只核寄存关系下的手续，不替代对所有权、公布主体及其他限制的核查。"
     externalFacts := ["有无公布约定、是否按约办理及是否取得档案所有者同意。"] },
   fun agreement follows owner =>
     (agreement.and follows).or (agreement.not.and owner)⟩

theorem deposit_routes (f o : FactStatus) :
    depositCheck.expected .established f o = f ∧
    depositCheck.expected .negated f o = o := by
  cases f <;> cases o <;> decide

theorem deposit_not_consent :
    (contributor.expected .negated .negated .established .negated).1 = .established ∧
    depositCheck.expected .negated .undetermined .negated = .negated ∧
    depositCheck.expected .undetermined .negated .established = .undetermined := by decide

/-! ## 逐条原文—规则机器核验投影（第 28 至 32 条） -/

/-- 本模块《档案法》开放利用与公布各规范分句类别。 -/
@[legal_model, legal_non_action] inductive ArchiveUseNormClause where
  | art28p1CatalogAndService
  | art28p2OpenUseRight
  | art28p2ComplaintRight
  | art28p2ComplaintHandlingDuty
  | art28p3IpAndPersonalInfoCompliance
  | art29WorkNeedUnopenedUse
  | art30CollectionOpenReview
  | art30PreTransferOpenReview
  | art31PriorityUseAndRestrictionOpinion
  | art31ArchiveSupportDuty
  | art32p1StateArchivePublicationPower
  | art32p1NoUnauthorizedStatePublication
  | art32p1NonStateOwnerPublicationRight
  | art32p2PublicationLawCompliance
  | art32p2NoSecurityHarmOrInfringement
  deriving DecidableEq, Repr

@[legal_source] def art28p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_04_011", "2020-06-20", .ordinary 28, "1"⟩
  quotation := "档案馆应当通过其网站或者其他方式定期公布开放档案的目录，不断完善利用规则，创新服务形式，强化服务功能，提高服务水平，积极为档案的利用创造条件，简化手续，提供便利。"

@[legal_model] def art28p1CatalogClause : LegalModel (List ArchiveUseNormClause) :=
  art28p1Source.literalModel
    "档案馆应当定期公布开放档案目录并不断完善利用规则、简化手续、提供便利。"
    "仅核对第 28 条第 1 款的目录公布与利用便利义务。"
    [.art28p1CatalogAndService]

@[legal_model] def art28p1CatalogMapping : LegalModel.EnumerationMapping art28p1CatalogClause :=
  art28p1CatalogClause.mapSingleExplicit
    "档案馆应当通过其网站或者其他方式定期公布开放档案的目录，不断完善利用规则，创新服务形式，强化服务功能，提高服务水平，积极为档案的利用创造条件，简化手续，提供便利"
    [.art28p1CatalogAndService]

@[norm_projection] def art28p1CatalogProjection : LegalModel.EnumerationProjection art28p1CatalogClause :=
  art28p1CatalogMapping.statement .duty "档案馆"
    (decode := art28p1CatalogMapping.decodeExact
      "通过其网站或者其他方式定期公布开放档案的目录，不断完善利用规则，创新服务形式，强化服务功能，提高服务水平，积极为档案的利用创造条件，简化手续，提供便利"
      "档案馆应当通过其网站或者其他方式定期公布开放档案的目录，不断完善利用规则，创新服务形式，强化服务功能，提高服务水平，积极为档案的利用创造条件，简化手续，提供便利")
    (proceduralTiming := some "定期")

@[legal_model] def art28p2OpenUseClause : LegalModel (List ArchiveUseNormClause) :=
  (complaints.atPosition (.ordinary 28) "2" "单位和个人持有合法证明，可以利用已经开放的档案。").literalModel
    "单位和个人持有合法证明，可以利用已经开放的档案。"
    "仅核对第 28 条第 2 款第一句的开放档案利用权。"
    [.art28p2OpenUseRight]

@[legal_model] def art28p2OpenUseMapping : LegalModel.EnumerationMapping art28p2OpenUseClause :=
  art28p2OpenUseClause.mapSingleExplicit "单位和个人持有合法证明，可以利用已经开放的档案" [.art28p2OpenUseRight]

@[norm_projection] def art28p2OpenUseProjection : LegalModel.EnumerationProjection art28p2OpenUseClause :=
  art28p2OpenUseMapping.statement .right "单位和个人"
    (decode := art28p2OpenUseMapping.decodeExact
      "持有合法证明，可以利用已经开放的档案"
      "单位和个人持有合法证明，可以利用已经开放的档案")
    (prerequisites := ["持有合法证明"])

@[legal_model] def art28p2ComplaintClause : LegalModel (List ArchiveUseNormClause) :=
  (complaints.atPosition (.ordinary 28) "2"
    "档案馆不按规定开放利用的，单位和个人可以向档案主管部门投诉，").literalModel
    "档案馆不按规定开放利用的，单位和个人可以向档案主管部门投诉。"
    "仅核对第 28 条第 2 款第二句前段的投诉权。"
    [.art28p2ComplaintRight]

@[legal_model] def art28p2ComplaintMapping : LegalModel.EnumerationMapping art28p2ComplaintClause :=
  art28p2ComplaintClause.mapSingleExplicit "档案馆不按规定开放利用的，单位和个人可以向档案主管部门投诉" [.art28p2ComplaintRight]

@[norm_projection] def art28p2ComplaintProjection : LegalModel.EnumerationProjection art28p2ComplaintClause :=
  art28p2ComplaintMapping.statement .right "单位和个人"
    (decode := art28p2ComplaintMapping.decodeExact
      "档案馆不按规定开放利用的，可以向档案主管部门投诉"
      "档案馆不按规定开放利用的，单位和个人可以向档案主管部门投诉")
    (prerequisites := ["档案馆不按规定开放利用"])

@[legal_model] def art28p2HandlingClause : LegalModel (List ArchiveUseNormClause) :=
  (complaints.atPosition (.ordinary 28) "2"
    "接到投诉的档案主管部门应当及时调查处理并将处理结果告知投诉人。").literalModel
    "接到投诉的档案主管部门应当及时调查处理并将处理结果告知投诉人。"
    "仅核对第 28 条第 2 款第二句后段的投诉调查告知义务。"
    [.art28p2ComplaintHandlingDuty]

@[legal_model] def art28p2HandlingMapping : LegalModel.EnumerationMapping art28p2HandlingClause :=
  art28p2HandlingClause.mapSingleExplicit "接到投诉的档案主管部门应当及时调查处理并将处理结果告知投诉人" [.art28p2ComplaintHandlingDuty]

@[norm_projection] def art28p2HandlingProjection : LegalModel.EnumerationProjection art28p2HandlingClause :=
  art28p2HandlingMapping.statement .duty "接到投诉的档案主管部门"
    (decode := art28p2HandlingMapping.decodeExact
      "及时调查处理并将处理结果告知投诉人"
      "接到投诉的档案主管部门应当及时调查处理并将处理结果告知投诉人")
    (prerequisites := ["接到投诉"])
    (proceduralTiming := some "及时")

@[legal_source] def art28p3Source : LawSource.SourceText where
  provision := ⟨.registered "cn_04_011", "2020-06-20", .ordinary 28, "3"⟩
  quotation := "利用档案涉及知识产权、个人信息的，应当遵守有关法律、行政法规的规定。"

@[legal_model] def art28p3IpClause : LegalModel (List ArchiveUseNormClause) :=
  art28p3Source.literalModel
    "利用档案涉及知识产权、个人信息的，应当遵守有关法律、行政法规的规定。"
    "仅核对第 28 条第 3 款的知识产权与个人信息合规义务。"
    [.art28p3IpAndPersonalInfoCompliance]

@[legal_model] def art28p3IpMapping : LegalModel.EnumerationMapping art28p3IpClause :=
  art28p3IpClause.mapSingleExplicit "利用档案涉及知识产权、个人信息的，应当遵守有关法律、行政法规的规定" [.art28p3IpAndPersonalInfoCompliance]

@[norm_projection] def art28p3IpProjection : LegalModel.EnumerationProjection art28p3IpClause :=
  art28p3IpMapping.statement .duty "利用档案的单位和个人"
    (decode := art28p3IpMapping.decodeExact
      "利用档案涉及知识产权、个人信息的，应当遵守有关法律、行政法规的规定"
      "利用档案涉及知识产权、个人信息的，应当遵守有关法律、行政法规的规定")
    (prerequisites := ["利用档案涉及知识产权、个人信息"])

@[legal_model] def art29UseClause : LegalModel (List ArchiveUseNormClause) :=
  restricted.literalModel
    "法定单位和公民根据经济建设、国防建设、教学科研和其他工作需要，可以按国家规定利用未开放档案及有关单位保存的档案。"
    "仅核对第 29 条第 1 款的未开放档案利用许可。"
    [.art29WorkNeedUnopenedUse]

@[legal_model] def art29UseMapping : LegalModel.EnumerationMapping art29UseClause :=
  art29UseClause.mapSingleExplicit
    "机关、团体、企业事业单位和其他组织以及公民根据经济建设、国防建设、教学科研和其他工作的需要，可以按照国家有关规定，利用档案馆未开放的档案以及有关机关、团体、企业事业单位和其他组织保存的档案"
    [.art29WorkNeedUnopenedUse]

@[norm_projection] def art29UseProjection : LegalModel.EnumerationProjection art29UseClause :=
  art29UseMapping.statement .permission "机关、团体、企业事业单位和其他组织以及公民"
    (decode := art29UseMapping.decodeExact
      "根据经济建设、国防建设、教学科研和其他工作的需要，可以按照国家有关规定，利用档案馆未开放的档案以及有关机关、团体、企业事业单位和其他组织保存的档案"
      "机关、团体、企业事业单位和其他组织以及公民根据经济建设、国防建设、教学科研和其他工作的需要，可以按照国家有关规定，利用档案馆未开放的档案以及有关机关、团体、企业事业单位和其他组织保存的档案")
    (prerequisites := ["根据经济建设、国防建设、教学科研和其他工作的需要"])

@[legal_model] def art30CollectionClause : LegalModel (List ArchiveUseNormClause) :=
  (review.atPosition (.ordinary 30) "1"
    "馆藏档案的开放审核，由档案馆会同档案形成单位或者移交单位共同负责。").literalModel
    "馆藏档案的开放审核，由档案馆会同档案形成单位或者移交单位共同负责。"
    "仅核对第 30 条第 1 款前句的馆藏档案共同审核程序。"
    [.art30CollectionOpenReview]

@[legal_model] def art30CollectionMapping : LegalModel.EnumerationMapping art30CollectionClause :=
  art30CollectionClause.mapSingleExplicit "馆藏档案的开放审核，由档案馆会同档案形成单位或者移交单位共同负责" [.art30CollectionOpenReview]

@[norm_projection] def art30CollectionProjection : LegalModel.EnumerationProjection art30CollectionClause :=
  art30CollectionMapping.statement .procedure "档案馆会同档案形成单位或者移交单位"
    (decode := art30CollectionMapping.decodeExact
      "馆藏档案的开放审核由档案馆会同档案形成单位或者移交单位共同负责"
      "馆藏档案的开放审核，由档案馆会同档案形成单位或者移交单位共同负责")
    (prerequisites := ["馆藏档案"])

@[legal_model] def art30PreTransferClause : LegalModel (List ArchiveUseNormClause) :=
  (review.atPosition (.ordinary 30) "1"
    "尚未移交进馆档案的开放审核，由档案形成单位或者保管单位负责，并在移交时附具意见。").literalModel
    "尚未移交进馆档案的开放审核，由档案形成单位或者保管单位负责并在移交时附具意见。"
    "仅核对第 30 条第 1 款后句的未进馆档案开放审核程序。"
    [.art30PreTransferOpenReview]

@[legal_model] def art30PreTransferMapping : LegalModel.EnumerationMapping art30PreTransferClause :=
  art30PreTransferClause.mapSingleExplicit "尚未移交进馆档案的开放审核，由档案形成单位或者保管单位负责，并在移交时附具意见" [.art30PreTransferOpenReview]

@[norm_projection] def art30PreTransferProjection : LegalModel.EnumerationProjection art30PreTransferClause :=
  art30PreTransferMapping.statement .procedure "档案形成单位或者保管单位"
    (decode := art30PreTransferMapping.decodeExact
      "尚未移交进馆档案的开放审核由档案形成单位或者保管单位负责，并在移交时附具意见"
      "尚未移交进馆档案的开放审核，由档案形成单位或者保管单位负责，并在移交时附具意见")
    (prerequisites := ["尚未移交进馆档案"])
    (proceduralTiming := some "移交时")

@[legal_model] def art31ContributorClause : LegalModel (List ArchiveUseNormClause) :=
  (priority.atPosition (.ordinary 31) "1"
    "向档案馆移交、捐献、寄存档案的单位和个人，可以优先利用该档案，并可以对档案中不宜向社会开放的部分提出限制利用的意见，").literalModel
    "向档案馆移交、捐献、寄存档案的单位和个人可以优先利用并就限制利用提出意见。"
    "仅核对第 31 条第 1 款前句的优先利用与限制利用意见权。"
    [.art31PriorityUseAndRestrictionOpinion]

@[legal_model] def art31ContributorMapping : LegalModel.EnumerationMapping art31ContributorClause :=
  art31ContributorClause.mapSingleExplicit
    "向档案馆移交、捐献、寄存档案的单位和个人，可以优先利用该档案，并可以对档案中不宜向社会开放的部分提出限制利用的意见"
    [.art31PriorityUseAndRestrictionOpinion]

@[norm_projection] def art31ContributorProjection : LegalModel.EnumerationProjection art31ContributorClause :=
  art31ContributorMapping.statement .right "向档案馆移交、捐献、寄存档案的单位和个人"
    (decode := art31ContributorMapping.decodeExact
      "可以优先利用该档案，并可以对档案中不宜向社会开放的部分提出限制利用的意见"
      "向档案馆移交、捐献、寄存档案的单位和个人，可以优先利用该档案，并可以对档案中不宜向社会开放的部分提出限制利用的意见")
    (prerequisites := ["向档案馆移交、捐献、寄存档案"])

@[legal_model] def art31SupportClause : LegalModel (List ArchiveUseNormClause) :=
  (priority.atPosition (.ordinary 31) "1" "档案馆应当予以支持，提供便利。").literalModel
    "档案馆对移交、捐献、寄存档案者的优先利用和限制利用意见应当予以支持，提供便利。"
    "仅核对第 31 条第 1 款后句的档案馆支持与便利义务。"
    [.art31ArchiveSupportDuty]

@[legal_model] def art31SupportMapping : LegalModel.EnumerationMapping art31SupportClause :=
  art31SupportClause.mapSingleExplicit "档案馆应当予以支持，提供便利" [.art31ArchiveSupportDuty]

@[norm_projection] def art31SupportProjection : LegalModel.EnumerationProjection art31SupportClause :=
  art31SupportMapping.statement .duty "档案馆"
    (decode := art31SupportMapping.decodeExact
      "应当予以支持，提供便利"
      "档案馆应当予以支持，提供便利")
    (prerequisites := ["单位和个人提出限制利用的意见"])

@[legal_model] def art32p1StatePubClause : LegalModel (List ArchiveUseNormClause) :=
  (publication.atPosition (.ordinary 32) "1"
    "属于国家所有的档案，由国家授权的档案馆或者有关机关公布；").literalModel
    "属于国家所有的档案，由国家授权的档案馆或者有关机关公布。"
    "仅核对第 32 条第 1 款第一句前段的国有档案公布职权。"
    [.art32p1StateArchivePublicationPower]

@[legal_model] def art32p1StatePubMapping : LegalModel.EnumerationMapping art32p1StatePubClause :=
  art32p1StatePubClause.mapSingleExplicit "属于国家所有的档案，由国家授权的档案馆或者有关机关公布" [.art32p1StateArchivePublicationPower]

@[norm_projection] def art32p1StatePubProjection : LegalModel.EnumerationProjection art32p1StatePubClause :=
  art32p1StatePubMapping.statement .authority "国家授权的档案馆或者有关机关"
    (decode := art32p1StatePubMapping.decodeExact
      "公布属于国家所有的档案"
      "属于国家所有的档案，由国家授权的档案馆或者有关机关公布")
    (prerequisites := ["档案属于国家所有"])

@[legal_model] def art32p1NoUnauthPubClause : LegalModel (List ArchiveUseNormClause) :=
  (publication.atPosition (.ordinary 32) "1"
    "未经档案馆或者有关机关同意，任何单位和个人无权公布。").literalModel
    "未经档案馆或者有关机关同意，任何单位和个人无权公布属于国家所有的档案。"
    "仅核对第 32 条第 1 款第一句后段的未经同意无权公布禁令。"
    [.art32p1NoUnauthorizedStatePublication]

@[legal_model] def art32p1NoUnauthPubMapping : LegalModel.EnumerationMapping art32p1NoUnauthPubClause :=
  art32p1NoUnauthPubClause.mapSingleExplicit "未经档案馆或者有关机关同意，任何单位和个人无权公布" [.art32p1NoUnauthorizedStatePublication]

@[norm_projection] def art32p1NoUnauthPubProjection : LegalModel.EnumerationProjection art32p1NoUnauthPubClause :=
  art32p1NoUnauthPubMapping.statement .prohibition "任何单位和个人"
    (decode := art32p1NoUnauthPubMapping.decodeExact
      "未经档案馆或者有关机关同意，无权公布属于国家所有的档案"
      "未经档案馆或者有关机关同意，任何单位和个人无权公布")
    (prerequisites := ["未经档案馆或者有关机关同意"])

@[legal_model] def art32p1NonStatePubClause : LegalModel (List ArchiveUseNormClause) :=
  (publication.atPosition (.ordinary 32) "1"
    "非国有企业、社会服务机构等单位和个人形成的档案，档案所有者有权公布。").literalModel
    "非国有企业、社会服务机构等单位和个人形成的档案，档案所有者有权公布。"
    "仅核对第 32 条第 1 款第二句的非国有档案所有者公布权。"
    [.art32p1NonStateOwnerPublicationRight]

@[legal_model] def art32p1NonStatePubMapping : LegalModel.EnumerationMapping art32p1NonStatePubClause :=
  art32p1NonStatePubClause.mapSingleExplicit "非国有企业、社会服务机构等单位和个人形成的档案，档案所有者有权公布"
  [.art32p1NonStateOwnerPublicationRight]

@[norm_projection] def art32p1NonStatePubProjection : LegalModel.EnumerationProjection art32p1NonStatePubClause :=
  art32p1NonStatePubMapping.statement .right "非国有企业、社会服务机构等单位和个人（档案所有者）"
    (decode := art32p1NonStatePubMapping.decodeExact
      "有权公布其形成的档案"
      "非国有企业、社会服务机构等单位和个人形成的档案，档案所有者有权公布")
    (prerequisites := ["档案由非国有企业、社会服务机构等单位和个人形成"])

@[legal_model] def art32p2ComplianceClause : LegalModel (List ArchiveUseNormClause) :=
  (limits.atPosition (.ordinary 32) "2" "公布档案应当遵守有关法律、行政法规的规定，").literalModel
    "公布档案应当遵守有关法律、行政法规的规定。"
    "仅核对第 32 条第 2 款前句的公布合规义务。"
    [.art32p2PublicationLawCompliance]

@[legal_model] def art32p2ComplianceMapping : LegalModel.EnumerationMapping art32p2ComplianceClause :=
  art32p2ComplianceClause.mapSingleExplicit "公布档案应当遵守有关法律、行政法规的规定" [.art32p2PublicationLawCompliance]

@[norm_projection] def art32p2ComplianceProjection : LegalModel.EnumerationProjection art32p2ComplianceClause :=
  art32p2ComplianceMapping.statement .duty "公布档案的单位和个人"
    (decode := art32p2ComplianceMapping.decodeExact
      "公布档案应当遵守有关法律、行政法规的规定"
      "公布档案应当遵守有关法律、行政法规的规定")

@[legal_model] def art32p2ProhibitionClause : LegalModel (List ArchiveUseNormClause) :=
  (limits.atPosition (.ordinary 32) "2" "不得损害国家安全和利益，不得侵犯他人的合法权益。").literalModel
    "公布档案不得损害国家安全和利益，不得侵犯他人的合法权益。"
    "仅核对第 32 条第 2 款后句的公布禁止行为。"
    [.art32p2NoSecurityHarmOrInfringement]

@[legal_model] def art32p2ProhibitionMapping : LegalModel.EnumerationMapping art32p2ProhibitionClause :=
  art32p2ProhibitionClause.mapSingleExplicit "不得损害国家安全和利益，不得侵犯他人的合法权益" [.art32p2NoSecurityHarmOrInfringement]

@[norm_projection] def art32p2ProhibitionProjection : LegalModel.EnumerationProjection art32p2ProhibitionClause :=
  art32p2ProhibitionMapping.statement .prohibition "公布档案的单位和个人"
    (decode := art32p2ProhibitionMapping.decodeExact
      "不得损害国家安全和利益，不得侵犯他人的合法权益"
      "不得损害国家安全和利益，不得侵犯他人的合法权益")

end CnLaw.Semantics.Archives.UseAndPublication
