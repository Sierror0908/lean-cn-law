import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国律师法》总则、执业规则、律师事务所治理与附则（增补语义模型）

正式法名：《中华人民共和国律师法》（`cn_04_027`，2026 年 8 月 28 日第十四届全国人大常委会第二十四次会议第四次修正，2026 年 9 月 1 日施行）。
权威文本依据：全国人大网公布文本与仓库固定镜像 `china-law-mirror/法律/律师法`。

## 阅读导航
本模块补齐 `Lawyer.FirmFormation`（第 17–19、22 条）、`Lawyer.Practice`（第 8–12、14、38、40–41、51 条）与
`StatutoryPeriods.Institutions`（第 24 条）之外的第一章至第三章及第七章实质规范：
- 第一章总则：第 2、3、4、5、6 条（律师法定界定、律所党组织保障、执业准则、执业权利保障、司法行政监督指导）；
- 第二章执业许可：第 13、15、16 条（单一律所执业与无地域限制、兼职律师准入及与公务员禁兼衔接、无证执业双轨禁止）；
- 第三章律师事务所：第 20、21、23、25、26、27、28、29、30 条（设立材料、两阶段审核期限、国资所独立责任、终止与整改、六项内控制度、年度报告、统一收案收费纳税、禁止不正当承揽、禁止非法律经营）；
- 第七章附则：第 61、62、63、64 条（军队律师适用、2026 年新增粤港澳大湾区九市执业地域例外、外国律所驻华管理权、国家层面律师收费办法制定权）。

## 口径与边界
- 所有事实要件均采用三值 `FactStatus`（确证、排除、未定）或 `Option Nat`，未知事实不自动坍缩为肯定或否定。
- 第 1 条立法目的、第 7 条涉外政策鼓励与第 65 条 2008 年原施行日留存条款不作浅层占位登记。
-/

namespace CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerLicensingAndFirms
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值合取与否定的一般化简引理，不涉及具体法条判断"]
private theorem fs_not_eq_established (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取成立的充要条件，不涉及具体法条判断"]
private theorem fs_or_eq_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "含端点自然数上界测试，缺数保留未定"]
private def withinDays (limit : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some d => .ofBool (decide (d ≤ limit))

@[legal_auxiliary "自然数上界测试成立的充要条件"]
private theorem withinDays_iff (limit : Nat) (v : Option Nat) :
    withinDays limit v = .established ↔ ∃ d, v = some d ∧ d ≤ limit := by
  cases v with
  | none => simp [withinDays]
  | some d => by_cases h : d ≤ limit <;> simp [withinDays, h, FactStatus.ofBool]

/-! ## 第一章 总则（第 2、3、4、5、6 条） -/

/-- 第 2 条律师法定身份与三项基本职责的核查输入。 -/
@[legal_model] structure LawyerIdentityFacts where
  hasCertificate : FactStatus
  entrusted : FactStatus
  assigned : FactStatus
  providesLegalService : FactStatus
  protectsClientRights : FactStatus
  upholdsCorrectLaw : FactStatus
  upholdsFairnessJustice : FactStatus

@[legal_model] def lawyerIdentity : LegalModel (LawyerIdentityFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 2 "1"
        "本法所称律师，是指依法取得律师执业证书，接受委托或者指定，为当事人提供法律服务的执业人员。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 2 "2"
        "律师应当维护当事人合法权益，维护法律正确实施，维护社会公平和正义。",
        .relatedProvision, "第二款规定律师执业的三项法定职责。"⟩]
     conclusion := "第一款核定律师身份需具备执业证书、接受委托或指定及提供法律服务三要件；第二款核定三项维护职责同时具备。"
     scopeNote := "仅核第二条的身份界定与基本职责，不替代执业许可或具体违法认定。"
     externalFacts := ["依法持证状态、委托或指定依据、实际提供法律服务及三项职责履行情况。"] },
   fun f =>
     (FactStatus.all [f.hasCertificate, f.entrusted.or f.assigned, f.providesLegalService],
      FactStatus.all [f.protectsClientRights, f.upholdsCorrectLaw, f.upholdsFairnessJustice])⟩

theorem lawyer_identity_iff (f : LawyerIdentityFacts) :
    (lawyerIdentity.expected f).1 = .established ∧
    (lawyerIdentity.expected f).2 = .established ↔
      f.hasCertificate = .established ∧
      (f.entrusted = .established ∨ f.assigned = .established) ∧
      f.providesLegalService = .established ∧
      f.protectsClientRights = .established ∧
      f.upholdsCorrectLaw = .established ∧
      f.upholdsFairnessJustice = .established := by
  simp only [lawyerIdentity, FactStatus.all, FactStatus.and_eq_established_iff,
    fs_or_eq_established, and_assoc, and_true]

/-- 第 3 条第 2 款律师事务所党组织设立与条件保障核查输入。 -/
@[legal_model] structure FirmPartyOrgFacts where
  isLawFirm : FactStatus
  followsCharterAndPartyRules : FactStatus
  partyOrgEstablished : FactStatus
  providesNecessaryConditions : FactStatus

@[legal_model] def firmPartyOrganization : LegalModel (FirmPartyOrgFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 3 "2"
        "在律师事务所中，按照中国共产党章程和有关党内法规，设立中国共产党的组织，开展党的活动，加强党的建设，发挥党组织的政治引领作用和党员律师先锋模范作用。律师事务所应当为党组织的活动提供必要条件。"
     methods := [.literal]
     conclusion := "对律师事务所核验依章程与党内法规设立党组织以及提供必要活动条件两项义务。"
     scopeNote := "2026 年修正新增条款；具体设立形式与条件标准依党章及有关党内法规另行核定。"
     externalFacts := ["律师事务所主体资格、符合党章及党内法规设立条件、已设立组织及提供必要条件。"] },
   fun f =>
     match f.isLawFirm with
     | .established => FactStatus.all [f.followsCharterAndPartyRules, f.partyOrgEstablished,
         f.providesNecessaryConditions]
     | _ => .undetermined⟩

theorem firm_party_org_iff (f : FirmPartyOrgFacts) :
    firmPartyOrganization.expected f = .established ↔
      f.isLawFirm = .established ∧ f.followsCharterAndPartyRules = .established ∧
      f.partyOrgEstablished = .established ∧ f.providesNecessaryConditions = .established := by
  cases h : f.isLawFirm <;>
    simp [firmPartyOrganization, h, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第 4 条律师执业三款准则的合取核查输入。 -/
@[legal_model] structure PracticeConductStandards where
  abidesConstitutionAndLaw : FactStatus
  observesEthicsAndDiscipline : FactStatus
  basedOnFacts : FactStatus
  guidedByLaw : FactStatus
  integrityAndCompliance : FactStatus
  socialResponsibility : FactStatus
  acceptsSupervision : FactStatus

@[legal_model] def practiceDuties : LegalModel (PracticeConductStandards → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 4 "1"
        "律师执业应当模范遵守宪法和法律，恪守律师职业道德和执业纪律。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 4 "2"
        "律师执业应当以事实为根据，以法律为准绳。", .relatedProvision, "事实与法律准绳。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 4 "3"
        "律师应当依法依规诚信执业，认真履行社会责任，接受国家、社会和当事人的监督。",
        .relatedProvision, "诚信执业、社会责任与三方监督。"⟩]
     conclusion := "第四条三款所列七项基本执业行为准则均须同时满足，任一项违背即不合本条要求。"
     scopeNote := "仅核一般行为准则，具体违纪与行政处罚分别适用第五、六章规则。"
     externalFacts := ["执业活动中对各项准则及接受监督义务的履行情况。"] },
   fun s => FactStatus.all [s.abidesConstitutionAndLaw, s.observesEthicsAndDiscipline,
     s.basedOnFacts, s.guidedByLaw, s.integrityAndCompliance,
     s.socialResponsibility, s.acceptsSupervision]⟩

theorem practice_duties_iff (s : PracticeConductStandards) :
    practiceDuties.expected s = .established ↔
      s.abidesConstitutionAndLaw = .established ∧ s.observesEthicsAndDiscipline = .established ∧
      s.basedOnFacts = .established ∧ s.guidedByLaw = .established ∧
      s.integrityAndCompliance = .established ∧ s.socialResponsibility = .established ∧
      s.acceptsSupervision = .established := by
  simp only [practiceDuties, FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第 5 条律师依法执业受保护及有关机关保障义务核查输入。 -/
@[legal_model] structure RightsProtectionFacts where
  lawfulPractice : FactStatus
  noInfringement : FactStatus
  isDesignatedObligor : FactStatus
  withinOfficialDuties : FactStatus
  systemEstablished : FactStatus
  rightsSafeguarded : FactStatus

@[legal_model] def rightsProtection : LegalModel (RightsProtectionFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 5 "1"
        "律师依法执业受法律保护，任何组织和个人不得侵害律师的合法权益。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 5 "2"
        "人民法院、人民检察院、公安机关、国家安全机关、司法行政部门和有关单位应当建立健全律师执业权利保障制度，在职责范围内依法保障律师执业权利。",
        .relatedProvision, "2026 年修正明确六类机关及有关单位的制度建立与职责内保障义务。"⟩]
     conclusion := "第一款核验依法执业前提下的无侵害保护；第二款核验法定机关及有关单位在职责范围内建制并保障执业权利。"
     scopeNote := "机关具体法定职责范围由诉讼法及组织法确定，本条不推定跨职权干预。"
     externalFacts := ["执业行为合法性、有无侵害事实、主体是否属法定保障单位及是否在职责范围内。"] },
   fun f =>
     (f.lawfulPractice.and f.noInfringement,
      FactStatus.all [f.isDesignatedObligor, f.withinOfficialDuties,
        f.systemEstablished, f.rightsSafeguarded])⟩

theorem rights_protection_iff (f : RightsProtectionFacts) :
    (rightsProtection.expected f).1 = .established ∧
    (rightsProtection.expected f).2 = .established ↔
      f.lawfulPractice = .established ∧ f.noInfringement = .established ∧
      f.isDesignatedObligor = .established ∧ f.withinOfficialDuties = .established ∧
      f.systemEstablished = .established ∧ f.rightsSafeguarded = .established := by
  simp only [rightsProtection, FactStatus.all, FactStatus.and_eq_established_iff, and_assoc, and_true]

/-- 第 6 条司法行政部门监督、指导的三类法定对象。 -/
@[legal_model, legal_non_action] inductive SupervisionTarget where
  | lawyer | lawFirm | barAssociation
  deriving DecidableEq, Repr

@[legal_model] def supervisionTargets : LegalModel (List SupervisionTarget) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 6 "1"
        "司法行政部门依照本法对律师、律师事务所和律师协会进行监督、指导。"
     methods := [.literal]
     conclusion := "明确司法行政部门依照本法实施监督、指导的三类法定对象：律师、律师事务所和律师协会。"
     scopeNote := "仅界定法定监督指导对象类别，具体行政层级与权限由分则条文确定。" },
   [.lawyer, .lawFirm, .barAssociation]⟩

@[legal_model] def supervisionTargetsTerms : LegalModel.EnumerationMapping supervisionTargets :=
  { entries := [
      ("律师", [.lawyer]),
      ("律师事务所", [.lawFirm]),
      ("律师协会", [.barAssociation])] }

@[legal_model] def justiceSupervision :
    LegalModel (FactStatus → SupervisionTarget → FactStatus → FactStatus) :=
  ⟨{ source := supervisionTargets.reading.source
     methods := [.literal]
     conclusion := "司法行政部门依照本法对列明三类对象享有监督、指导职权。"
     scopeNote := "须同时核验主体的司法行政部门身份及行为依据本法，不扩展至法定外对象。"
     externalFacts := ["主体是否为司法行政部门、具体监督指导行为是否符合本法授权。"] },
   fun isJusticeAdmin target accordingToLaw =>
     FactStatus.all [isJusticeAdmin,
       .ofBool (supervisionTargets.expected.contains target), accordingToLaw]⟩

theorem justice_supervision_iff (j l : FactStatus) (t : SupervisionTarget) :
    justiceSupervision.expected j t l = .established ↔
      j = .established ∧ l = .established := by
  cases t <;> simp [justiceSupervision, supervisionTargets, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.ofBool]

/-! ## 第二章 律师执业许可（第 13、15、16 条） -/

/-- 第 13 条单一律所执业、变更机构换证与无地域限制规则输入。 -/
@[legal_model] structure SingleFirmFacts where
  isLawyer : FactStatus
  simultaneousFirmCount : Option Nat
  changedFirm : FactStatus
  appliedReplacement : FactStatus
  outsideHomeRegion : FactStatus

@[legal_model] def singleFirmRule :
    LegalModel (SingleFirmFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 13 "1"
        "律师只能在一个律师事务所执业。律师变更执业机构的，应当申请换发律师执业证书。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 13 "2"
        "律师执业不受地域限制。", .relatedProvision, "第二款确立一般执业律师的全国无地域限制原则。"⟩]
     conclusion := "依次输出：（1）单一律所合规（同时执业律所数恰为 1）；（2）变更机构时已申请换证；（3）跨地域执业亦受第二款许可。"
     scopeNote := "仅适用于依本法一般规定执业的律师；粤港澳大湾区执业律师的九市地域限定另见第 62 条。"
     externalFacts := ["律师身份、同一时点执业律所数、是否发生机构变更及是否已申请换证。"] },
   fun f =>
     match f.isLawyer with
     | .established =>
       let singleOk := match f.simultaneousFirmCount with
         | none => FactStatus.undetermined
         | some n => .ofBool (decide (n = 1))
       let replaceOk := f.changedFirm.not.or f.appliedReplacement
       (singleOk, replaceOk, .established)
     | _ => (.undetermined, .undetermined, .undetermined)⟩

theorem single_firm_and_no_territory_limit_iff (f : SingleFirmFacts) :
    (singleFirmRule.expected f).1 = .established ∧
    (singleFirmRule.expected f).2.1 = .established ∧
    (singleFirmRule.expected f).2.2 = .established ↔
      f.isLawyer = .established ∧
      f.simultaneousFirmCount = some 1 ∧
      (f.changedFirm = .negated ∨ f.appliedReplacement = .established) := by
  cases hl : f.isLawyer <;> cases hc : f.simultaneousFirmCount with
  | none =>
    simp [singleFirmRule, hl, hc]
  | some n =>
    by_cases h1 : n = 1 <;>
      simp [singleFirmRule, hl, hc, h1, FactStatus.ofBool, fs_or_eq_established, fs_not_eq_established]

/-- 第 15 条兼职律师执业准入及与第 14 条第 1 款公务员禁兼衔接输入。 -/
@[legal_model] structure PartTimeApplicant where
  atUniversity : FactStatus
  atResearchInstitute : FactStatus
  engagedInLawTeachingOrResearch : FactStatus
  meetsArticle8 : FactStatus
  employerConsents : FactStatus
  followsArticle9Procedure : FactStatus
  isCivilServant : FactStatus

@[legal_model] def partTimeEligibility : LegalModel (PartTimeApplicant → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 15 "1"
        "高等院校、科研机构中从事法学教育、研究工作的人员，符合本法第八条规定条件的，经所在单位同意，依照本法第九条规定的程序，可以申请兼职律师执业。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 9 "2"
        "申请兼职律师执业的，还应当提交所在单位同意申请人兼职从事律师职业的证明。",
        .relatedProvision, "申请材料须含所在单位同意证明。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 14 "1"
        "公务员不得兼任执业律师。",
        .relatedProvision, "体系衔接：具备公务员身份者即便符合单位类型亦受第十四条第一款阻断。"⟩]
     conclusion := "兼职律师申请须同时满足高校或科研机构身份、从事法学教研、符合第八条条件、所在单位同意、循第九条程序，且排除公务员身份。"
     scopeNote := "仅核兼职律师申请准入要件，不涵盖第十条拒发事由或实际审核决定。"
     externalFacts := ["所在单位属性、岗位是否属法学教研、第八条条件、单位同意证明、程序履行及是否属公务员。"] },
   fun a => FactStatus.all [
     a.atUniversity.or a.atResearchInstitute,
     a.engagedInLawTeachingOrResearch,
     a.meetsArticle8,
     a.employerConsents,
     a.followsArticle9Procedure,
     a.isCivilServant.not]⟩

theorem part_time_eligibility_iff (a : PartTimeApplicant) :
    partTimeEligibility.expected a = .established ↔
      (a.atUniversity = .established ∨ a.atResearchInstitute = .established) ∧
      a.engagedInLawTeachingOrResearch = .established ∧
      a.meetsArticle8 = .established ∧
      a.employerConsents = .established ∧
      a.followsArticle9Procedure = .established ∧
      a.isCivilServant = .negated := by
  simp only [partTimeEligibility, FactStatus.all, FactStatus.and_eq_established_iff,
    fs_or_eq_established, fs_not_eq_established, and_true]

theorem part_time_civil_servant_barred (a : PartTimeApplicant)
    (h : a.isCivilServant = .established) :
    partTimeEligibility.expected a ≠ .established := by
  intro ok
  have hneg := (part_time_eligibility_iff a).mp ok |>.2.2.2.2.2
  rw [h] at hneg
  contradiction

/-- 第 16 条无证人员从事法律服务及诉讼代理/辩护的双轨禁止输入。 -/
@[legal_model] structure UnlicensedConduct where
  hasLawyerCertificate : FactStatus
  usesLawyerTitleForLegalService : FactStatus
  actsAsLitigationAgentOrDefender : FactStatus
  statutoryExceptionApplies : FactStatus

@[legal_model] def unlicensedProhibition :
    LegalModel (UnlicensedConduct → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 16 "1"
        "没有取得律师执业证书的人员，不得以律师名义从事法律服务业务；除法律另有规定外，不得从事诉讼代理或者辩护业务。"
     methods := [.literal]
     conclusion := "未取得律师执业证书者：（1）以律师名义提供法律服务一律禁止；（2）从事诉讼代理或辩护业务除法律另有规定外亦予禁止。"
     scopeNote := "分别输出两项禁止的命中状态；仅当确认无执业证时触发。法律另有规定包括诉讼法上的近亲属、基层法律服务工作者等。"
     externalFacts := ["是否持律师执业证书、是否以律师名义执业、是否担任诉讼代理人或辩护人及是否存在法定例外。"] },
   fun c =>
     let unlicensed := c.hasLawyerCertificate.not
     (unlicensed.and c.usesLawyerTitleForLegalService,
      unlicensed.and (c.actsAsLitigationAgentOrDefender.and c.statutoryExceptionApplies.not))⟩

theorem unlicensed_prohibition_iff (c : UnlicensedConduct) :
    ((unlicensedProhibition.expected c).1 = .established ↔
      c.hasLawyerCertificate = .negated ∧ c.usesLawyerTitleForLegalService = .established) ∧
    ((unlicensedProhibition.expected c).2 = .established ↔
      c.hasLawyerCertificate = .negated ∧ c.actsAsLitigationAgentOrDefender = .established ∧
      c.statutoryExceptionApplies = .negated) := by
  simp [unlicensedProhibition, FactStatus.and_eq_established_iff, fs_not_eq_established]

theorem unlicensed_statutory_exception_clears_litigation (c : UnlicensedConduct)
    (h : c.statutoryExceptionApplies = .established) :
    (unlicensedProhibition.expected c).2 = .negated ∨
    (unlicensedProhibition.expected c).2 = .undetermined := by
  have hne : (unlicensedProhibition.expected c).2 ≠ .established := by
    intro ok
    have hneg := ((unlicensed_prohibition_iff c).2.mp ok).2.2
    rw [h] at hneg
    contradiction
  cases hv : (unlicensedProhibition.expected c).2 with
  | established => exact absurd hv hne
  | negated => exact Or.inl rfl
  | undetermined => exact Or.inr rfl

/-! ## 第三章 律师事务所（第 20、21、23、25、26、27、28、29、30 条） -/

/-- 第 20 条申请设立律师事务所应当提交的材料核查输入。 -/
@[legal_model] structure FirmApplicationMaterials where
  applicationForm : FactStatus
  nameAndCharter : FactStatus
  lawyerRosterAndCredentials : FactStatus
  addressProof : FactStatus
  assetProof : FactStatus
  isPartnershipFirm : FactStatus
  partnershipAgreement : FactStatus

@[legal_model] def firmMaterialsComplete : LegalModel (FirmApplicationMaterials → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 20 "1"
        "申请设立律师事务所，应当提交下列材料："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 20 "1.1" "（一）申请书；", .relatedProvision, "申请书。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 20 "1.2" "（二）律师事务所的名称、章程；", .relatedProvision, "名称与章程。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 20 "1.3" "（三）律师的名单、简历、身份证明、律师执业证书；", .relatedProvision, "拟执业律师证明材料。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 20 "1.4" "（四）住所证明；", .relatedProvision, "住所证明。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 20 "1.5" "（五）资产证明。", .relatedProvision, "资产证明。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 20 "2" "设立合伙律师事务所，还应当提交合伙协议。", .relatedProvision, "合伙所附加材料。"⟩]
     conclusion := "设立任何形式律所均须齐备五项基础材料；设立合伙律师事务所还须额外提交合伙协议。"
     scopeNote := "仅核材料齐备性，不判断材料真实性或实体设立条件。"
     externalFacts := ["各项申请材料是否齐备，以及拟设立律所是否为合伙律师事务所。"] },
   fun m => FactStatus.all [m.applicationForm, m.nameAndCharter, m.lawyerRosterAndCredentials,
     m.addressProof, m.assetProof, m.isPartnershipFirm.not.or m.partnershipAgreement]⟩

theorem firm_materials_iff (m : FirmApplicationMaterials) :
    firmMaterialsComplete.expected m = .established ↔
      m.applicationForm = .established ∧ m.nameAndCharter = .established ∧
      m.lawyerRosterAndCredentials = .established ∧ m.addressProof = .established ∧
      m.assetProof = .established ∧
      (m.isPartnershipFirm = .negated ∨ m.partnershipAgreement = .established) := by
  simp only [firmMaterialsComplete, FactStatus.all, FactStatus.and_eq_established_iff,
    fs_or_eq_established, fs_not_eq_established, and_true]

/-- 第 21 条设立律师事务所两阶段审查与审核期限（20 日与 10 日分别计期，不可合并抵扣）。 -/
@[legal_model] def firmApprovalDeadlines :
    LegalModel (Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 21 "1"
        "设立律师事务所，应当向设区的市级或者直辖市的区人民政府司法行政部门提出申请，受理申请的部门应当自受理之日起二十日内予以审查，并将审查意见和全部申请材料报送省、自治区、直辖市人民政府司法行政部门。省、自治区、直辖市人民政府司法行政部门应当自收到报送材料之日起十日内予以审核，作出是否准予设立的决定。准予设立的，向申请人颁发律师事务所执业证书；不准予设立的，向申请人书面说明理由。"
     methods := [.literal]
     conclusion := "受理部门自受理之日起 20 日内审查报送，省级部门自收到报送材料之日起 10 日内审核决定，两段期限分别含末日且不得合并计算。"
     scopeNote := "仅核两阶段法定日数上限，不推定报送与收件为同一日，也不判断许可实体结论。"
     externalFacts := ["受理日至审查报送日的实际经过日数，以及省级部门收件日至作出决定日的实际经过日数。"] },
   fun municipalDays provincialDays =>
     (withinDays 20 municipalDays, withinDays 10 provincialDays)⟩

theorem firm_approval_deadlines_iff (m p : Option Nat) :
    ((firmApprovalDeadlines.expected m p).1 = .established ↔ ∃ d, m = some d ∧ d ≤ 20) ∧
    ((firmApprovalDeadlines.expected m p).2 = .established ↔ ∃ d, p = some d ∧ d ≤ 10) := by
  exact ⟨withinDays_iff 20 m, withinDays_iff 10 p⟩

theorem firm_approval_no_stage_pooling (n : Nat) (h : n ≤ 9) :
    firmApprovalDeadlines.expected (some (21 + n)) (some (9 - n)) = (.negated, .established) ∧
    firmApprovalDeadlines.expected (some (19 - n)) (some (11 + n)) = (.established, .negated) := by
  simp [firmApprovalDeadlines, withinDays, FactStatus.ofBool,
    show ¬21 + n ≤ 20 by omega, show 9 - n ≤ 10 by omega,
    show 19 - n ≤ 20 by omega, show ¬11 + n ≤ 10 by omega]

/-- 第 23 条国家出资设立的律师事务所自主执业与有限责任边界。 -/
@[legal_model] structure StateFundedFirmFacts where
  isStateFunded : FactStatus
  operatesAutonomouslyByLaw : FactStatus
  liabilityLimitedToAllFirmAssets : FactStatus

@[legal_model] def stateFundedFirmRule : LegalModel (StateFundedFirmFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 23 "1"
        "国家出资设立的律师事务所，依法自主开展律师业务，以该律师事务所的全部资产对其债务承担责任。"
     methods := [.literal]
     conclusion := "国家出资设立的律师事务所同时具备依法自主开展业务及以本所全部资产承担债务责任两项法定特征。"
     scopeNote := "区别于第 18 条合伙责任与第 19 条个人所设立人无限责任；本条不判断具体债务清偿顺位。"
     externalFacts := ["国资所设立性质、业务开展自主性以及债务责任承担范围。"] },
   fun f => FactStatus.all [f.isStateFunded, f.operatesAutonomouslyByLaw,
     f.liabilityLimitedToAllFirmAssets]⟩

theorem state_funded_firm_iff (f : StateFundedFirmFacts) :
    stateFundedFirmRule.expected f = .established ↔
      f.isStateFunded = .established ∧ f.operatesAutonomouslyByLaw = .established ∧
      f.liabilityLimitedToAllFirmAssets = .established := by
  simp only [stateFundedFirmRule, FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第 25 条律师事务所应当终止的四项法定事由。 -/
@[legal_model, legal_non_action] inductive FirmTerminationGround where
  | uncuredConditionLoss | certificateRevoked | voluntaryDissolution | otherStatutoryGround
  deriving DecidableEq, Repr

@[legal_model] def firmTerminationGrounds : LegalModel (List FirmTerminationGround) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 25 "1"
        "律师事务所有下列情形之一的，应当终止："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 25 "1.1"
        "（一）不能保持法定设立条件，经限期整改仍不符合条件的；", .relatedProvision, "须经限期整改仍不达标。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 25 "1.2"
        "（二）律师事务所执业证书被依法吊销的；", .relatedProvision, "吊销执业证书。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 25 "1.3"
        "（三）自行决定解散的；", .relatedProvision, "自行解散。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 25 "1.4"
        "（四）法律、行政法规规定应当终止的其他情形。", .relatedProvision, "兜底法定终止情形。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 25 "2"
        "律师事务所终止的，由颁发执业证书的部门注销该律师事务所的执业证书。",
        .relatedProvision, "第二款规定原颁证部门注销证书义务。"⟩]
     conclusion := "四项法定终止事由满足其一即应当终止并由原颁证部门注销执业证书。"
     scopeNote := "第（一）项包含不能保持条件与经限期整改仍不符合条件两个递进前提。" },
   [.uncuredConditionLoss, .certificateRevoked, .voluntaryDissolution, .otherStatutoryGround]⟩

@[legal_model] def firmTerminationGroundsTerms :
    LegalModel.EnumerationMapping firmTerminationGrounds :=
  { entries := [
      ("不能保持法定设立条件，经限期整改仍不符合条件的", [.uncuredConditionLoss]),
      ("律师事务所执业证书被依法吊销的", [.certificateRevoked]),
      ("自行决定解散的", [.voluntaryDissolution]),
      ("法律、行政法规规定应当终止的其他情形", [.otherStatutoryGround])] }

/-- 第 25 条终止事由与注销证书的联合核查输入。 -/
@[legal_model] structure FirmTerminationFacts where
  lostStatutoryConditions : FactStatus
  stillNonCompliantAfterCure : FactStatus
  certificateRevoked : FactStatus
  voluntaryDissolution : FactStatus
  otherStatutoryGround : FactStatus
  cancelledByIssuingOrgan : FactStatus

@[legal_model] def firmTermination :
    LegalModel (FirmTerminationFacts → FactStatus × FactStatus) :=
  ⟨{ source := firmTerminationGrounds.reading.source
     methods := [.literal]
     supporting := firmTerminationGrounds.reading.supporting
     conclusion := "输出（1）是否触发应当终止；（2）终止后原颁证部门是否已完成注销证书义务。"
     scopeNote := "仅条件丧失而未经历限期整改或整改后已达标的，不构成本条第（一）项终止事由。"
     externalFacts := ["各项终止事由、限期整改结果及原颁证部门注销行为。"] },
   fun f =>
     let g1 := f.lostStatutoryConditions.and f.stillNonCompliantAfterCure
     let shouldTerminate := g1.or (f.certificateRevoked.or
       (f.voluntaryDissolution.or f.otherStatutoryGround))
     (shouldTerminate, shouldTerminate.and f.cancelledByIssuingOrgan)⟩

theorem firm_termination_iff (f : FirmTerminationFacts) :
    (firmTermination.expected f).1 = .established ↔
      (f.lostStatutoryConditions = .established ∧ f.stillNonCompliantAfterCure = .established) ∨
      f.certificateRevoked = .established ∨
      f.voluntaryDissolution = .established ∨
      f.otherStatutoryGround = .established := by
  simp only [firmTermination, fs_or_eq_established, FactStatus.and_eq_established_iff]

theorem cured_condition_loss_avoids_termination (c : FactStatus) :
    (firmTermination.expected ⟨.established, .negated, .negated, .negated, .negated, c⟩).1 =
      .negated := by
  rfl

/-- 第 26 条律师事务所应当建立健全的六项内部管理制度。 -/
@[legal_model, legal_non_action] inductive FirmGovernanceSystem where
  | practiceManagement | conflictReview | feeAndFinance | complaintHandling
  | annualAssessment | archiveManagement
  deriving DecidableEq, Repr

@[legal_model] def firmGovernanceSystems : LegalModel (List FirmGovernanceSystem) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 26 "1"
        "律师事务所应当建立健全执业管理、利益冲突审查、收费与财务管理、投诉查处、年度考核、档案管理等制度，对律师在执业活动中遵守职业道德、执业纪律的情况进行监督。"
     methods := [.literal]
     conclusion := "列明律师事务所必须建立健全的六项核心内部管理制度，并保留“等”字对应的开放扩展空间。"
     scopeNote := "仅核六项明列制度及执业监督义务，不否定规章规定的其他配套管理制度。" },
   [.practiceManagement, .conflictReview, .feeAndFinance,
    .complaintHandling, .annualAssessment, .archiveManagement]⟩

@[legal_model] def firmGovernanceSystemsTerms :
    LegalModel.EnumerationMapping firmGovernanceSystems :=
  { entries := [
      ("执业管理", [.practiceManagement]),
      ("利益冲突审查", [.conflictReview]),
      ("收费与财务管理", [.feeAndFinance]),
      ("投诉查处", [.complaintHandling]),
      ("年度考核", [.annualAssessment]),
      ("档案管理", [.archiveManagement])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

@[legal_model] def firmGovernanceCompliance :
    LegalModel ((FirmGovernanceSystem → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := firmGovernanceSystems.reading.source
     methods := [.literal]
     conclusion := "六项法定管理制度全部建全且履行对本所律师职业道德与执业纪律的监督职责，始满足本条要求。"
     scopeNote := "每项制度的建全状态分别取证，缺一项即不满足全部合规。"
     externalFacts := ["六项内部制度建设状态及对律师执业道德纪律的监督落实情况。"] },
   fun hasSystem supervisesLawyers =>
     (FactStatus.all (firmGovernanceSystems.expected.map hasSystem)).and supervisesLawyers⟩

theorem firm_governance_iff (h : FirmGovernanceSystem → FactStatus) (s : FactStatus) :
    firmGovernanceCompliance.expected h s = .established ↔
      (∀ sys, h sys = .established) ∧ s = .established := by
  simp only [firmGovernanceCompliance, firmGovernanceSystems, List.map, FactStatus.all,
    FactStatus.and_eq_established_iff, and_true]
  constructor
  · intro ⟨⟨h1, h2, h3, h4, h5, h6⟩, hs⟩
    refine ⟨?_, hs⟩
    intro sys
    cases sys <;> assumption
  · intro ⟨hall, hs⟩
    exact ⟨⟨hall _, hall _, hall _, hall _, hall _, hall _⟩, hs⟩

/-- 第 27 条律师事务所年度考核后提交年度执业情况报告与考核结果。 -/
@[legal_model] def annualReportDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 27 "1"
        "律师事务所应当于每年的年度考核后，向设区的市级或者直辖市的区人民政府司法行政部门提交本所的年度执业情况报告和律师执业考核结果。"
     methods := [.literal]
     conclusion := "年度考核完成后，须向设区的市级或直辖市的区司法行政部门同时提交年度执业情况报告与律师执业考核结果。"
     scopeNote := "两份材料均须提交且报送机关层级准确，缺一即未完成报送义务。"
     externalFacts := ["年度考核完成情况、收件机关层级、年度执业情况报告及考核结果提交情况。"] },
   fun afterAssessment properOrgan submittedReport submittedResults =>
     FactStatus.all [afterAssessment, properOrgan, submittedReport, submittedResults]⟩

theorem annual_report_duty_iff (a o r res : FactStatus) :
    annualReportDuty.expected a o r res = .established ↔
      a = .established ∧ o = .established ∧ r = .established ∧ res = .established := by
  simp only [annualReportDuty, FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第 28 条律师事务所统一收案、书面委托合同、统一收费入账与依法纳税。 -/
@[legal_model] structure UnifiedEngagementFacts where
  acceptedByFirm : FactStatus
  writtenContract : FactStatus
  unifiedFeeCollection : FactStatus
  honestAccounting : FactStatus
  firmTaxPaid : FactStatus
  lawyerTaxPaid : FactStatus

@[legal_model] def unifiedEngagementDuty :
    LegalModel (UnifiedEngagementFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 28 "1"
        "律师承办业务，由律师事务所统一接受委托，与委托人签订书面委托合同，按照国家规定统一收取费用并如实入账。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 28 "2"
        "律师事务所和律师应当依法纳税。", .relatedProvision, "律所与律师各自的纳税义务。"⟩]
     conclusion := "第一款要求统一接受委托、签订书面委托合同、按国家规定统一收费并如实入账；第二款要求律所与律师均依法纳税。"
     scopeNote := "私自接受委托、收费或不如实入账另触及第 43 条第（一）项、第 52 条及第 54 条罚则。"
     externalFacts := ["收案主体、书面合同、收费入账凭证及律所与律师纳税情况。"] },
   fun f =>
     (FactStatus.all [f.acceptedByFirm, f.writtenContract, f.unifiedFeeCollection, f.honestAccounting],
      f.firmTaxPaid.and f.lawyerTaxPaid)⟩

theorem unified_engagement_iff (f : UnifiedEngagementFacts) :
    (unifiedEngagementDuty.expected f).1 = .established ∧
    (unifiedEngagementDuty.expected f).2 = .established ↔
      f.acceptedByFirm = .established ∧ f.writtenContract = .established ∧
      f.unifiedFeeCollection = .established ∧ f.honestAccounting = .established ∧
      f.firmTaxPaid = .established ∧ f.lawyerTaxPaid = .established := by
  simp only [unifiedEngagementDuty, FactStatus.all, FactStatus.and_eq_established_iff, and_assoc, and_true]

/-- 第 29 条禁止律师事务所和律师以不正当手段承揽业务。 -/
@[legal_model] def unfairSolicitationProhibited :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 29 "1"
        "律师事务所和律师不得以诋毁其他律师事务所、律师或者支付介绍费等不正当手段承揽业务。"
     methods := [.literal]
     conclusion := "诋毁同行、支付介绍费或采取其他不正当手段承揽业务，具备任一情形即违反本条禁令。"
     scopeNote := "保留“等”字开放列举，其他不正当手段须依法另行认定。"
     externalFacts := ["诋毁同行事实、支付介绍费事实或其他不正当承揽手段事实。"] },
   fun disparaging referralFee otherImproper =>
     disparaging.or (referralFee.or otherImproper)⟩

theorem unfair_solicitation_iff (d r o : FactStatus) :
    unfairSolicitationProhibited.expected d r o = .established ↔
      d = .established ∨ r = .established ∨ o = .established := by
  simp only [unfairSolicitationProhibited, fs_or_eq_established]

/-- 第 30 条禁止律师事务所从事法律服务以外的经营活动。 -/
@[legal_model] def nonLegalBusinessProhibited : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 30 "1"
        "律师事务所不得从事法律服务以外的经营活动。"
     methods := [.literal]
     conclusion := "主体为律师事务所且从事法律服务以外的经营活动，即构成违反本条禁令。"
     scopeNote := "主体限定为律师事务所；违背本条对应第 54 条第（三）项行政处罚。"
     externalFacts := ["律师事务所主体资格及所从事经营活动是否超出法律服务范围。"] },
   fun isLawFirm nonLegalCommercial => isLawFirm.and nonLegalCommercial⟩

theorem non_legal_business_iff (f n : FactStatus) :
    nonLegalBusinessProhibited.expected f n = .established ↔
      f = .established ∧ n = .established := by
  simp only [nonLegalBusinessProhibited, FactStatus.and_eq_established_iff]

/-! ## 第七章 附则（第 61、62、63、64 条） -/

/-- 第 61 条军队律师适用本法范围及具体管理办法制定权。 -/
@[legal_model] def militaryLawyerApplicability :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 61 "1"
        "为军队提供法律服务的军队律师，其律师资格的取得和权利、义务及行为准则，适用本法规定。军队律师的具体管理办法，由国务院和中央军事委员会制定。"
     methods := [.literal]
     conclusion := "对为军队提供法律服务的军队律师，资格取得、权利义务及行为准则适用本法；具体管理办法须由国务院和中央军事委员会共同制定。"
     scopeNote := "不替代国务院与中央军委制定的具体管理办法。"
     externalFacts := ["军队律师身份及为军队提供法律服务事实、具体办法制定主体是否为国务院与中央军委。"] },
   fun isMilitaryLawyer jointCouncilAndCmc => (isMilitaryLawyer, jointCouncilAndCmc)⟩

theorem military_lawyer_applicability_iff (m j : FactStatus) :
    militaryLawyerApplicability.expected m j = (.established, .established) ↔
      m = .established ∧ j = .established := by
  simp [militaryLawyerApplicability]

/-- 第 62 条（2026 年修正新增）粤港澳大湾区内地九市枚举。 -/
@[legal_model, legal_non_action] inductive GbaMainlandCity where
  | guangzhou | shenzhen | zhuhai | foshan | huizhou
  | dongguan | zhongshan | jiangmen | zhaoqing
  deriving DecidableEq, Repr

@[legal_model] def gbaCities : LegalModel (List GbaMainlandCity) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 62 "1"
        "香港特别行政区法律执业者、澳门特别行政区执业律师通过国务院司法行政部门组织的粤港澳大湾区律师执业考试，取得内地执业资质的，可以在广东省广州市、深圳市、珠海市、佛山市、惠州市、东莞市、中山市、江门市、肇庆市从事规定范围的法律业务。"
     methods := [.literal]
     conclusion := "法定明列粤港澳大湾区内地执业地域为广东省内上述九个设区的市，属于封闭地域清单。"
     scopeNote := "2026 年修正将全国人大常委会试点授权写入法律；具体执业范围及程序依第二款由国务院司法行政部门规定。" },
   [.guangzhou, .shenzhen, .zhuhai, .foshan, .huizhou,
    .dongguan, .zhongshan, .jiangmen, .zhaoqing]⟩

@[legal_model] def gbaCitiesTerms : LegalModel.EnumerationMapping gbaCities :=
  { entries := [
      ("广州市", [.guangzhou]),
      ("深圳市", [.shenzhen]),
      ("珠海市", [.zhuhai]),
      ("佛山市", [.foshan]),
      ("惠州市", [.huizhou]),
      ("东莞市", [.dongguan]),
      ("中山市", [.zhongshan]),
      ("江门市", [.jiangmen]),
      ("肇庆市", [.zhaoqing])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

/-- 第 62 条港澳法律执业者在粤港澳大湾区内地九市执业条件输入。 -/
@[legal_model] structure GbaLawyerFacts where
  isHkOrMacaoPractitioner : FactStatus
  passedMojGbaExam : FactStatus
  obtainedMainlandQualification : FactStatus
  targetCity : Option GbaMainlandCity
  outsideNineCities : FactStatus
  withinPrescribedScope : FactStatus

@[legal_model] def gbaLawyerPractice : LegalModel (GbaLawyerFacts → FactStatus) :=
  ⟨{ source := gbaCities.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 62 "2"
        "前款规定的考试的报名条件、申请执业程序、执业范围等事项由国务院司法行政部门规定。",
        .relatedProvision, "执业范围由国务院司法行政部门具体规定。"⟩,
       ⟨.inEdition ⟨"cn_04_027", "2026-09-01"⟩ 13 "2"
        "律师执业不受地域限制。",
        .relatedProvision, "体系对照：第 62 条对第 13 条第 2 款构成明确的九市地域限定特别规定。"⟩]
     conclusion := "港澳律师须经大湾区考试并取得内地执业资质，且仅限于法定九市及规定业务范围内执业；超出九市即不受本条授权。"
     scopeNote := "若 targetCity 为 none 且确认在九市之外，返回排除；地域未查明时保留未定。"
     externalFacts := ["港澳执业资格、大湾区考试合格与内地资质、执业所在城市及是否属规定业务范围。"] },
   fun f =>
     let cityOk := match f.targetCity with
       | some c => (.ofBool (gbaCities.expected.contains c) : FactStatus).and f.outsideNineCities.not
       | none => if f.outsideNineCities = .established then .negated else .undetermined
     FactStatus.all [f.isHkOrMacaoPractitioner, f.passedMojGbaExam,
       f.obtainedMainlandQualification, cityOk, f.withinPrescribedScope]⟩

theorem gba_lawyer_practice_iff (f : GbaLawyerFacts) :
    gbaLawyerPractice.expected f = .established ↔
      f.isHkOrMacaoPractitioner = .established ∧
      f.passedMojGbaExam = .established ∧
      f.obtainedMainlandQualification = .established ∧
      (∃ c, f.targetCity = some c) ∧
      f.outsideNineCities = .negated ∧
      f.withinPrescribedScope = .established := by
  cases hc : f.targetCity with
  | none =>
    cases ho : f.outsideNineCities <;>
      simp [gbaLawyerPractice, hc, ho, FactStatus.all, FactStatus.and_eq_established_iff]
  | some c =>
    cases c <;>
      simp [gbaLawyerPractice, gbaCities, hc, FactStatus.all,
        FactStatus.and_eq_established_iff, FactStatus.ofBool, fs_not_eq_established]

/-- 体系对照定理：第 13 条第 2 款赋予一般律师跨地域执业权，而第 62 条将大湾区律师限定于法定九市（九市之外被排除）。 -/
theorem gba_territorial_contrast_with_art13 :
    (singleFirmRule.expected ⟨.established, some 1, .negated, .negated, .established⟩).2.2 = .established ∧
    gbaLawyerPractice.expected ⟨.established, .established, .established, none, .established, .established⟩ = .negated := by
  decide

/-- 第 63 条外国律师事务所驻华机构管理办法的制定主体核查。 -/
@[legal_model] def foreignFirmManagementCompetence :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 63 "1"
        "外国律师事务所在中华人民共和国境内设立机构从事法律服务活动的管理办法，由国务院制定。"
     methods := [.literal]
     conclusion := "外国律师事务所在中国境内设立机构从事法律服务的管理办法由国务院制定。"
     scopeNote := "仅核立法授权层级，不判断具体办法实体内容。"
     externalFacts := ["是否属外国律所在境内设机构从事法律服务事项、制定机关是否为国务院。"] },
   fun isForeignFirmActivity issuedByStateCouncil =>
     isForeignFirmActivity.and issuedByStateCouncil⟩

theorem foreign_firm_competence_iff (a s : FactStatus) :
    foreignFirmManagementCompetence.expected a s = .established ↔
      a = .established ∧ s = .established := by
  simp only [foreignFirmManagementCompetence, FactStatus.and_eq_established_iff]

/-- 第 64 条律师收费办法由国务院价格主管部门会同国务院司法行政部门共同制定。 -/
@[legal_model] def lawyerFeeStandardCompetence :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 64 "1"
        "律师收费办法，由国务院价格主管部门会同国务院司法行政部门制定。"
     methods := [.literal]
     conclusion := "律师收费办法须由国务院价格主管部门与国务院司法行政部门联合制定，单部门或地方无本条直接制定权。"
     scopeNote := "与《公证法》第 46 条省级联合制定公证费标准形成中央与省级立法层级对照。"
     externalFacts := ["是否经国务院价格主管部门及国务院司法行政部门共同制定。"] },
   fun stateCouncilPriceAuth stateCouncilJusticeAuth =>
     stateCouncilPriceAuth.and stateCouncilJusticeAuth⟩

theorem lawyer_fee_competence_iff (p j : FactStatus) :
    lawyerFeeStandardCompetence.expected p j = .established ↔
      p = .established ∧ j = .established := by
  simp only [lawyerFeeStandardCompetence, FactStatus.and_eq_established_iff]

/-! ## 匿名回归检验 -/

example : (firmApprovalDeadlines.expected (some 20) (some 10)) = (.established, .established) := by decide
example : firmMaterialsComplete.expected ⟨.established, .established, .established, .established,
    .established, .established, .negated⟩ = .negated := by decide
example : firmMaterialsComplete.expected ⟨.established, .established, .established, .established,
    .established, .negated, .negated⟩ = .established := by decide
example : gbaLawyerPractice.expected ⟨.established, .established, .established, some .shenzhen,
    .negated, .established⟩ = .established := by decide
example : (singleFirmRule.expected ⟨.established, some 2, .negated, .negated, .negated⟩).1 = .negated := by decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem lawyer_identity_tristate_iff (f : LawyerIdentityFacts) :
    ((lawyerIdentity.expected f).1 = .established ↔
      f.hasCertificate = .established ∧
      (f.entrusted = .established ∨ f.assigned = .established) ∧
      f.providesLegalService = .established) ∧
    ((lawyerIdentity.expected f).1 = .negated ↔
      f.hasCertificate = .negated ∨
      (f.entrusted = .negated ∧ f.assigned = .negated) ∨
      f.providesLegalService = .negated) ∧
    ((lawyerIdentity.expected f).2 = .established ↔
      f.protectsClientRights = .established ∧
      f.upholdsCorrectLaw = .established ∧
      f.upholdsFairnessJustice = .established) ∧
    ((lawyerIdentity.expected f).2 = .negated ↔
      f.protectsClientRights = .negated ∨
      f.upholdsCorrectLaw = .negated ∨
      f.upholdsFairnessJustice = .negated) := by
  simp [lawyerIdentity, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem firm_party_org_negated_iff (f : FirmPartyOrgFacts) :
    (firmPartyOrganization.expected f = .negated ↔
      f.isLawFirm = .established ∧
      (f.followsCharterAndPartyRules = .negated ∨
       f.partyOrgEstablished = .negated ∨
       f.providesNecessaryConditions = .negated)) ∧
    (f.isLawFirm ≠ .established → firmPartyOrganization.expected f = .undetermined) := by
  constructor
  · cases hl : f.isLawFirm <;>
      simp [firmPartyOrganization, hl, FactStatus.all, FactStatus.and_eq_negated_iff]
  · intro hne
    cases hl : f.isLawFirm
    · exact absurd hl hne
    · simp [firmPartyOrganization, hl]
    · simp [firmPartyOrganization, hl]

theorem practice_duties_negated_iff (s : PracticeConductStandards) :
    practiceDuties.expected s = .negated ↔
      s.abidesConstitutionAndLaw = .negated ∨
      s.observesEthicsAndDiscipline = .negated ∨
      s.basedOnFacts = .negated ∨
      s.guidedByLaw = .negated ∨
      s.integrityAndCompliance = .negated ∨
      s.socialResponsibility = .negated ∨
      s.acceptsSupervision = .negated := by
  simp [practiceDuties, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem rights_protection_tristate_iff (f : RightsProtectionFacts) :
    ((rightsProtection.expected f).1 = .established ↔
      f.lawfulPractice = .established ∧ f.noInfringement = .established) ∧
    ((rightsProtection.expected f).1 = .negated ↔
      f.lawfulPractice = .negated ∨ f.noInfringement = .negated) ∧
    ((rightsProtection.expected f).2 = .established ↔
      f.isDesignatedObligor = .established ∧
      f.withinOfficialDuties = .established ∧
      f.systemEstablished = .established ∧
      f.rightsSafeguarded = .established) ∧
    ((rightsProtection.expected f).2 = .negated ↔
      f.isDesignatedObligor = .negated ∨
      f.withinOfficialDuties = .negated ∨
      f.systemEstablished = .negated ∨
      f.rightsSafeguarded = .negated) := by
  simp [rightsProtection, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem justice_supervision_negated_iff (j l : FactStatus) (t : SupervisionTarget) :
    justiceSupervision.expected j t l = .negated ↔ j = .negated ∨ l = .negated := by
  cases t <;>
    simp [justiceSupervision, supervisionTargets, FactStatus.all,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]

theorem single_firm_tristate_iff (f : SingleFirmFacts) :
    (f.isLawyer ≠ .established →
      singleFirmRule.expected f = (.undetermined, .undetermined, .undetermined)) ∧
    ((singleFirmRule.expected f).1 = .established ↔
      f.isLawyer = .established ∧ f.simultaneousFirmCount = some 1) ∧
    ((singleFirmRule.expected f).1 = .negated ↔
      f.isLawyer = .established ∧ ∃ n, f.simultaneousFirmCount = some n ∧ n ≠ 1) ∧
    ((singleFirmRule.expected f).2.1 = .established ↔
      f.isLawyer = .established ∧ (f.changedFirm = .negated ∨ f.appliedReplacement = .established)) ∧
    ((singleFirmRule.expected f).2.1 = .negated ↔
      f.isLawyer = .established ∧ f.changedFirm = .established ∧ f.appliedReplacement = .negated) ∧
    ((singleFirmRule.expected f).2.2 = .established ↔ f.isLawyer = .established) ∧
    ((singleFirmRule.expected f).2.2 ≠ .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    cases hl : f.isLawyer
    · exact absurd hl hne
    · simp [singleFirmRule, hl]
    · simp [singleFirmRule, hl]
  · cases hl : f.isLawyer <;> cases hc : f.simultaneousFirmCount <;>
      simp [singleFirmRule, hl, hc, FactStatus.ofBool_eq_established_iff]
  · cases hl : f.isLawyer <;> cases hc : f.simultaneousFirmCount <;>
      simp [singleFirmRule, hl, hc, FactStatus.ofBool_eq_negated_iff]
  · cases hl : f.isLawyer <;>
      simp [singleFirmRule, hl, FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]
  · cases hl : f.isLawyer <;>
      simp [singleFirmRule, hl, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]
  · cases hl : f.isLawyer <;> simp [singleFirmRule, hl]
  · cases hl : f.isLawyer <;> simp [singleFirmRule, hl]

theorem part_time_eligibility_negated_iff (a : PartTimeApplicant) :
    partTimeEligibility.expected a = .negated ↔
      (a.atUniversity = .negated ∧ a.atResearchInstitute = .negated) ∨
      a.engagedInLawTeachingOrResearch = .negated ∨
      a.meetsArticle8 = .negated ∨
      a.employerConsents = .negated ∨
      a.followsArticle9Procedure = .negated ∨
      a.isCivilServant = .established := by
  simp [partTimeEligibility, FactStatus.all,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem unlicensed_prohibition_negated_iff (c : UnlicensedConduct) :
    ((unlicensedProhibition.expected c).1 = .negated ↔
      c.hasLawyerCertificate = .established ∨ c.usesLawyerTitleForLegalService = .negated) ∧
    ((unlicensedProhibition.expected c).2 = .negated ↔
      c.hasLawyerCertificate = .established ∨
      c.actsAsLitigationAgentOrDefender = .negated ∨
      c.statutoryExceptionApplies = .established) := by
  simp [unlicensedProhibition, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem firm_materials_negated_iff (m : FirmApplicationMaterials) :
    firmMaterialsComplete.expected m = .negated ↔
      m.applicationForm = .negated ∨
      m.nameAndCharter = .negated ∨
      m.lawyerRosterAndCredentials = .negated ∨
      m.addressProof = .negated ∨
      m.assetProof = .negated ∨
      (m.isPartnershipFirm = .established ∧ m.partnershipAgreement = .negated) := by
  simp [firmMaterialsComplete, FactStatus.all,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem firm_approval_deadlines_negated_iff (m p : Option Nat) :
    ((firmApprovalDeadlines.expected m p).1 = .negated ↔ ∃ d, m = some d ∧ 20 < d) ∧
    ((firmApprovalDeadlines.expected m p).2 = .negated ↔ ∃ d, p = some d ∧ 10 < d) := by
  constructor
  · cases m <;> simp [firmApprovalDeadlines, withinDays, FactStatus.ofBool_eq_negated_iff, Nat.not_le]
  · cases p <;> simp [firmApprovalDeadlines, withinDays, FactStatus.ofBool_eq_negated_iff, Nat.not_le]

theorem state_funded_firm_negated_iff (f : StateFundedFirmFacts) :
    stateFundedFirmRule.expected f = .negated ↔
      f.isStateFunded = .negated ∨
      f.operatesAutonomouslyByLaw = .negated ∨
      f.liabilityLimitedToAllFirmAssets = .negated := by
  simp [stateFundedFirmRule, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem firm_termination_tristate_iff (f : FirmTerminationFacts) :
    ((firmTermination.expected f).1 = .negated ↔
      (f.lostStatutoryConditions = .negated ∨ f.stillNonCompliantAfterCure = .negated) ∧
      f.certificateRevoked = .negated ∧
      f.voluntaryDissolution = .negated ∧
      f.otherStatutoryGround = .negated) ∧
    ((firmTermination.expected f).2 = .established ↔
      ((f.lostStatutoryConditions = .established ∧ f.stillNonCompliantAfterCure = .established) ∨
       f.certificateRevoked = .established ∨
       f.voluntaryDissolution = .established ∨
       f.otherStatutoryGround = .established) ∧
      f.cancelledByIssuingOrgan = .established) ∧
    ((firmTermination.expected f).2 = .negated ↔
      ((f.lostStatutoryConditions = .negated ∨ f.stillNonCompliantAfterCure = .negated) ∧
       f.certificateRevoked = .negated ∧
       f.voluntaryDissolution = .negated ∧
       f.otherStatutoryGround = .negated) ∨
      f.cancelledByIssuingOrgan = .negated) := by
  simp [firmTermination, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem firm_governance_negated_iff (h : FirmGovernanceSystem → FactStatus) (s : FactStatus) :
    firmGovernanceCompliance.expected h s = .negated ↔
      (∃ sys : FirmGovernanceSystem, h sys = .negated) ∨ s = .negated := by
  simp only [firmGovernanceCompliance, firmGovernanceSystems,
    FactStatus.and_eq_negated_iff, FactStatus.all_eq_negated_iff, List.mem_map]
  constructor
  · rintro (⟨_, ⟨sys, _, rfl⟩, hneg⟩ | hs)
    · exact Or.inl ⟨sys, hneg⟩
    · exact Or.inr hs
  · rintro (⟨sys, hneg⟩ | hs)
    · left
      refine ⟨h sys, ⟨sys, ?_, rfl⟩, hneg⟩
      cases sys <;> simp
    · exact Or.inr hs

theorem annual_report_duty_negated_iff (a o r res : FactStatus) :
    annualReportDuty.expected a o r res = .negated ↔
      a = .negated ∨ o = .negated ∨ r = .negated ∨ res = .negated := by
  simp [annualReportDuty, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem unified_engagement_tristate_iff (f : UnifiedEngagementFacts) :
    ((unifiedEngagementDuty.expected f).1 = .established ↔
      f.acceptedByFirm = .established ∧ f.writtenContract = .established ∧
      f.unifiedFeeCollection = .established ∧ f.honestAccounting = .established) ∧
    ((unifiedEngagementDuty.expected f).1 = .negated ↔
      f.acceptedByFirm = .negated ∨ f.writtenContract = .negated ∨
      f.unifiedFeeCollection = .negated ∨ f.honestAccounting = .negated) ∧
    ((unifiedEngagementDuty.expected f).2 = .established ↔
      f.firmTaxPaid = .established ∧ f.lawyerTaxPaid = .established) ∧
    ((unifiedEngagementDuty.expected f).2 = .negated ↔
      f.firmTaxPaid = .negated ∨ f.lawyerTaxPaid = .negated) := by
  simp [unifiedEngagementDuty, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem unfair_solicitation_negated_iff (d r o : FactStatus) :
    unfairSolicitationProhibited.expected d r o = .negated ↔
      d = .negated ∧ r = .negated ∧ o = .negated := by
  simp [unfairSolicitationProhibited, FactStatus.or_eq_negated_iff]

theorem non_legal_business_negated_iff (f n : FactStatus) :
    nonLegalBusinessProhibited.expected f n = .negated ↔ f = .negated ∨ n = .negated := by
  simp [nonLegalBusinessProhibited, FactStatus.and_eq_negated_iff]

theorem military_lawyer_applicability_eq (m j : FactStatus) :
    militaryLawyerApplicability.expected m j = (m, j) := rfl

theorem gba_lawyer_practice_negated_iff (f : GbaLawyerFacts) :
    gbaLawyerPractice.expected f = .negated ↔
      f.isHkOrMacaoPractitioner = .negated ∨
      f.passedMojGbaExam = .negated ∨
      f.obtainedMainlandQualification = .negated ∨
      f.outsideNineCities = .established ∨
      f.withinPrescribedScope = .negated := by
  cases hc : f.targetCity with
  | none =>
    cases ho : f.outsideNineCities <;>
      simp [gbaLawyerPractice, hc, ho, FactStatus.all, FactStatus.and_eq_negated_iff]
  | some c =>
    cases c <;>
      simp [gbaLawyerPractice, gbaCities, hc, FactStatus.all,
        FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
        FactStatus.not_eq_negated_iff]

theorem foreign_firm_competence_negated_iff (a s : FactStatus) :
    foreignFirmManagementCompetence.expected a s = .negated ↔ a = .negated ∨ s = .negated := by
  simp [foreignFirmManagementCompetence, FactStatus.and_eq_negated_iff]

theorem lawyer_fee_competence_negated_iff (p j : FactStatus) :
    lawyerFeeStandardCompetence.expected p j = .negated ↔ p = .negated ∨ j = .negated := by
  simp [lawyerFeeStandardCompetence, FactStatus.and_eq_negated_iff]

end CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerLicensingAndFirms
