import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerLicensingAndFirms
import CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerLiabilityAndDefects

/-!
# 《中华人民共和国公证法》公证程序、法律责任、附则与跨法缺陷证明

正式法名：《中华人民共和国公证法》（`cn_04_047`，2017 年 9 月 1 日修正，2018 年 1 月 1 日施行）。
权威文本依据：全国人大网公布文本与仓库固定镜像 `china-law-mirror/法律/公证法`。

## 阅读导航
本模块补齐第四章（第 26–30、32–35 条）、第六章（第 41–44 条）与第七章（第 45–46 条）全部未覆盖实质规范，
并以纯内核确定性证明揭示五项实质缺陷与跨法不对称（包含既有总账本待证线索 `6b004423f5a0`）：
1. **第四章公证程序**：第 26 条代理与遗嘱/生存/收养本人办理例外、第 27 条当事人如实说明与公证机构告知存档义务、第 28 条四项法定审查事项、第 29 条核实与异地代核及协助义务、第 30 条 15 个工作日出证与三类不计入情形、第 32 条公证书格式签章生效及民族文字文本、第 33 条涉外认证、第 34 条付费与法律援助减免（与第 31 条第（九）项衔接）、第 35 条立卷归档与移交档案馆；
2. **第六章法律责任与第七章附则**：第 41 条与第 42 条两级罚则（精确分金额与停业整顿/停止执业自然月数）、第 42 条第 2 款故意或职务过失犯罪强制吊证与第 3 款诉讼代理限制、第 43 条公证机构相应赔偿与故意/重大过失追偿及民事诉讼、第 44 条当事人及第三人骗证伪造三轨责任、第 45 条驻外使领馆公证、第 46 条省级公证费标准制定权；
3. **纯内核缺陷与跨法证明**：
   - `art30_art31_unbounded_exclusion_and_missing_refusal_deadline`（`6b004423f5a0`）：证明第 30 条核实/补材不计入期间无次数和总时长上限（任意长经过工作日均可维持计入天数 ≤ 15），且第 31 条对不予办理未设任何决定期限；
   - `art41_vs_art42_penalty_band_inversion`：证明第 41 条轻档情节严重（机构 5 万元、公证员 5000 元并停业 6 个月）与第 42 条重档非严重下限（机构 2 万元、公证员 2000 元且未选停业 0 个月）在法定罚幅上存在交叉重叠（罚幅相交本身不证明个案裁量违法），另由 `notary_art42_complete_penalty_iff` 全称证成第 42 条完整最终处置方案中情节严重必由省级吊销公证员执业证书；
   - `notary_art42_lacks_office_revocation_unlike_lawyer_art54`：证明《公证法》第 42 条在情节严重时仅设吊销公证员执业证书，缺失吊销公证机构执业证书罚则（对照《律师法》第 54 条）；
   - `notary_art41_art42_lacks_county_authority`：证明尽管第 7 条允许在县设立公证机构，第 41/42 条仅授权省级和设区的市级司法行政部门处罚，对县级司法行政部门作出任何处罚方案均恒判定无权（`false`）；
   - `cross_law_criminal_bar_fee_level_and_recourse_comparison`：证明《公证法》第 42 条第 2 款对“职务过失犯罪”强制吊证而《律师法》第 53 条第 2 款排除全部过失犯罪；《公证法》第 46 条省级定价与《律师法》第 64 条国务院定价分层；以及两法（律师法第 58 条、公证法第 43 条）对一般过失均设内部追偿豁免。
-/

namespace CnLaw.Semantics.Administrative.LawyersAndNotarization.NotaryProcedureAndLiability
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerLicensingAndFirms
open CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerLiabilityAndDefects

@[legal_auxiliary "三值否定成立的充要条件，不涉及具体法条判断"]
private theorem fs_not_eq_established (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取成立的充要条件，不涉及具体法条判断"]
private theorem fs_or_eq_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第四章 公证程序（第 26–30、32–35 条） -/

/-- 第 26 条应当由本人办理公证的法定例外事项（保留“等”开放列举）。 -/
@[legal_model, legal_non_action] inductive PersonalAppearanceMatter where
  | will | survival | adoption | otherPersonalMatter
  deriving DecidableEq, Repr

@[legal_model] def personalAppearanceMatters : LegalModel (List PersonalAppearanceMatter) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 26 "1"
        "自然人、法人或者其他组织可以委托他人办理公证，但遗嘱、生存、收养关系等应当由本人办理公证的除外。"
     methods := [.literal]
     conclusion := "原则上允许委托他人办理公证；但遗嘱、生存、收养关系等具有高度人身专属性的事项必须由本人办理。"
     scopeNote := "保留“等”字对应的其他应当本人办理的公证事项（如声明、委托书签署等依办证规则另核）。" },
   [.will, .survival, .adoption, .otherPersonalMatter]⟩

@[legal_model] def personalAppearanceMattersTerms :
    LegalModel.EnumerationMapping personalAppearanceMatters :=
  { entries := [
      ("遗嘱", [.will]),
      ("生存", [.survival]),
      ("收养关系", [.adoption]),
      ("等应当由本人办理公证的", [.otherPersonalMatter])] }

@[legal_model] def agencyApplicationPermitted :
    LegalModel (FactStatus → Option PersonalAppearanceMatter → FactStatus) :=
  ⟨{ source := personalAppearanceMatters.reading.source
     methods := [.literal]
     conclusion := "申请事项不在应当本人办理的例外范围内时，委托他人代理申办公证方为合法；落入例外事项则禁止代理申办。"
     scopeNote := "仅核代理申办许可边界，不判断委托书真实性。"
     externalFacts := ["是否委托他人办理以及申请事项是否属应当由本人办理的例外类别。"] },
   fun usesAgent personalException =>
     match personalException with
     | some _ => usesAgent.not
     | none => .established⟩

theorem agency_application_permitted_iff (u : FactStatus) (e : Option PersonalAppearanceMatter) :
    agencyApplicationPermitted.expected u e = .established ↔
      e = none ∨ u = .negated := by
  cases e <;> simp [agencyApplicationPermitted, fs_not_eq_established]

/-- 第 27 条当事人如实说明、提供证明材料义务与公证机构告知存档义务。 -/
@[legal_model] structure ApplicationDisclosureFacts where
  truthfulStatement : FactStatus
  genuineLawfulSufficientProof : FactStatus
  officeAccepted : FactStatus
  officeInformedMeaningAndConsequences : FactStatus
  officeArchivedDisclosure : FactStatus

@[legal_model] def art27DisclosureAndArchiving :
    LegalModel (ApplicationDisclosureFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 27 "1"
        "申请办理公证的当事人应当向公证机构如实说明申请公证的事项的有关情况，提供真实、合法、充分的证明材料；提供的证明材料不充分的，公证机构可以要求补充。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 27 "2"
        "公证机构受理公证申请后，应当告知当事人申请公证事项的法律意义和可能产生的法律后果，并将告知内容记录存档。",
        .relatedProvision, "受理后公证机构的强制告知与记录存档义务。"⟩]
     conclusion := "第一款核验当事人如实说明与提供真实、合法、充分材料义务；第二款核验受理后公证机构履行法律意义/后果告知及记录存档双重义务。"
     scopeNote := "材料不充分时公证机构可要求补充，但本条未设定补充次数上限。"
     externalFacts := ["当事人说明真实性、证明材料齐备性、受理状态、告知履行及存档记录。"] },
   fun f =>
     (f.truthfulStatement.and f.genuineLawfulSufficientProof,
      FactStatus.all [f.officeAccepted, f.officeInformedMeaningAndConsequences, f.officeArchivedDisclosure])⟩

theorem art27_disclosure_and_archiving_iff (f : ApplicationDisclosureFacts) :
    (art27DisclosureAndArchiving.expected f).1 = .established ∧
    (art27DisclosureAndArchiving.expected f).2 = .established ↔
      f.truthfulStatement = .established ∧
      f.genuineLawfulSufficientProof = .established ∧
      f.officeAccepted = .established ∧
      f.officeInformedMeaningAndConsequences = .established ∧
      f.officeArchivedDisclosure = .established := by
  simp only [art27DisclosureAndArchiving, FactStatus.all, FactStatus.and_eq_established_iff, and_assoc, and_true]

/-- 第 28 条公证机构办理公证的四项法定审查事项枚举。 -/
@[legal_model, legal_non_action] inductive ExaminationItem where
  | identityQualificationRights | documentCompletenessClaritySeals
  | proofAuthenticityLawfulnessSufficiency | matterAuthenticityAndLawfulness
  deriving DecidableEq, Repr

@[legal_model] def examinationItems : LegalModel (List ExaminationItem) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 28 "1"
        "公证机构办理公证，应当根据不同公证事项的办证规则，分别审查下列事项："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 28 "1.1"
        "（一）当事人的身份、申请办理该项公证的资格以及相应的权利；", .relatedProvision, "主体资格与权利审查。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 28 "1.2"
        "（二）提供的文书内容是否完备，含义是否清晰，签名、印鉴是否齐全；", .relatedProvision, "文书完备清晰签章审查。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 28 "1.3"
        "（三）提供的证明材料是否真实、合法、充分；", .relatedProvision, "证明材料审查。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 28 "1.4"
        "（四）申请公证的事项是否真实、合法。", .relatedProvision, "公证事项实质审查。"⟩]
     conclusion := "公证机构依办证规则须完整审查上述四项法定要件，缺一项审查即不构成完整审查。"
     scopeNote := "四项要件须分别查证，不因其他项通过而免除单项审查。" },
   [.identityQualificationRights, .documentCompletenessClaritySeals,
    .proofAuthenticityLawfulnessSufficiency, .matterAuthenticityAndLawfulness]⟩

@[legal_model] def examinationItemsTerms : LegalModel.EnumerationMapping examinationItems :=
  { entries := [
      ("当事人的身份、申请办理该项公证的资格以及相应的权利", [.identityQualificationRights]),
      ("提供的文书内容是否完备，含义是否清晰，签名、印鉴是否齐全", [.documentCompletenessClaritySeals]),
      ("提供的证明材料是否真实、合法、充分", [.proofAuthenticityLawfulnessSufficiency]),
      ("申请公证的事项是否真实、合法", [.matterAuthenticityAndLawfulness])] }

@[legal_model] def art28ExaminationComplete :
    LegalModel ((ExaminationItem → FactStatus) → FactStatus) :=
  ⟨{ source := examinationItems.reading.source
     methods := [.literal]
     supporting := examinationItems.reading.supporting
     conclusion := "四项审查内容全部通过方构成第 28 条完整审查通过。"
     scopeNote := "任一项未定则整体保留未定。"
     externalFacts := ["四项法定审查要件各自的核查结论。"] },
   fun itemOk => FactStatus.all (examinationItems.expected.map itemOk)⟩

theorem art28_examination_complete_iff (f : ExaminationItem → FactStatus) :
    art28ExaminationComplete.expected f = .established ↔
      ∀ item, f item = .established := by
  simp only [art28ExaminationComplete, examinationItems, List.map, FactStatus.all,
    FactStatus.and_eq_established_iff, and_true]
  constructor
  · intro ⟨h1, h2, h3, h4⟩ item
    cases item <;> assumption
  · intro h
    exact ⟨h _, h _, h _, h _⟩

/-- 第 29 条公证核实义务、异地代核与有关单位个人协助义务。 -/
@[legal_model] structure VerificationDutyFacts where
  requiredByProcedureRules : FactStatus
  officeHasDoubt : FactStatus
  verifiedSelfOrDelegatedRemote : FactStatus
  thirdPartyAssistedByLaw : FactStatus

@[legal_model] def art29VerificationDuty :
    LegalModel (VerificationDutyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 29 "1"
        "公证机构对申请公证的事项以及当事人提供的证明材料，按照有关办证规则需要核实或者对其有疑义的，应当进行核实，或者委托异地公证机构代为核实，有关单位或者个人应当依法予以协助。"
     methods := [.literal]
     conclusion := "（1）办证规则要求核实或公证机构有疑义任一成立即触发应当核实义务；（2）核实可自行进行或委托异地公证机构代为进行，有关单位和个人负有依法协助义务。"
     scopeNote := "注意本条未对核实次数或单次核实最长天数设限，直接衔接第 30 条不计入期限规则。"
     externalFacts := ["规则是否要求核实、机构是否存在疑义、是否已自行或委托异地核实、有关单位或个人是否依法协助。"] },
   fun f =>
     let mustVerify := f.requiredByProcedureRules.or f.officeHasDoubt
     (mustVerify, mustVerify.and (f.verifiedSelfOrDelegatedRemote.and f.thirdPartyAssistedByLaw))⟩

theorem art29_verification_duty_iff (f : VerificationDutyFacts) :
    (art29VerificationDuty.expected f).1 = .established ∧
    (art29VerificationDuty.expected f).2 = .established ↔
      (f.requiredByProcedureRules = .established ∨ f.officeHasDoubt = .established) ∧
      f.verifiedSelfOrDelegatedRemote = .established ∧
      f.thirdPartyAssistedByLaw = .established := by
  simp only [art29VerificationDuty, FactStatus.and_eq_established_iff, fs_or_eq_established]
  constructor
  · intro ⟨h1, _, h2, h3⟩
    exact ⟨h1, h2, h3⟩
  · intro ⟨h1, h2, h3⟩
    exact ⟨h1, h1, h2, h3⟩

/-- 第 30 条不计入 15 个工作日出证期限的三类法定事由枚举。 -/
@[legal_model, legal_non_action] inductive IssuanceExclusionGround where
  | forceMajeure | supplementProof | verificationNeeded
  deriving DecidableEq, Repr

@[legal_model] def issuanceExclusionGrounds : LegalModel (List IssuanceExclusionGround) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 30 "1"
        "公证机构经审查，认为申请提供的证明材料真实、合法、充分，申请公证的事项真实、合法的，应当自受理公证申请之日起十五个工作日内向当事人出具公证书。但是，因不可抗力、补充证明材料或者需要核实有关情况的，所需时间不计算在期限内。"
     methods := [.literal]
     conclusion := "明列不计入 15 个工作日出证期限的三类事由：不可抗力、补充证明材料、需要核实有关情况。"
     scopeNote := "条文对补充材料与核实所需时间未设最高工作日上限或次数上限。" },
   [.forceMajeure, .supplementProof, .verificationNeeded]⟩

@[legal_model] def issuanceExclusionGroundsTerms :
    LegalModel.EnumerationMapping issuanceExclusionGrounds :=
  { entries := [
      ("不可抗力", [.forceMajeure]),
      ("补充证明材料", [.supplementProof]),
      ("需要核实有关情况", [.verificationNeeded])] }

/-- 第 30 条与第 31 条衔接计时模型（`countableWorkdays` 为计入 15 日限额的工作日，
`excludedWorkdays` 为三类排除事由占用的工作日，`hasArt31RefusalGround` 标识是否存在第 31 条不予办理事由；
第 31 条未设不予办理决定法定期限由独立模型 `art31RefusalStatutoryDeadline` 忠实表示为 `none`）。 -/
@[legal_model] structure IssuanceTimelineState where
  countableWorkdays : Nat
  excludedWorkdays : Nat
  hasArt31RefusalGround : Bool

@[legal_model] def art30IssuanceWithinLimit : LegalModel (IssuanceTimelineState → Bool) :=
  ⟨{ source := issuanceExclusionGrounds.reading.source
     methods := [.literal]
     conclusion := "按第 30 条原文，仅 `countableWorkdays ≤ 15` 受出证期限约束，`excludedWorkdays` 完全不计入期限且条文未设定上限。"
     scopeNote := "《公证程序规则》第 50 条另以当事人原因 6 个月不能出证作终止规则，但法律本身对机构核实拖延未设上限。"
     externalFacts := ["自受理以来计入期限的工作日数与三类法定不计入事由占用的工作日数。"] },
   fun s => s.countableWorkdays ≤ 15⟩

@[legal_model] def art31RefusalStatutoryDeadline : LegalModel (Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 31 "1"
        "有下列情形之一的，公证机构不予办理公证："
     methods := [.literal, .systematic]
     supporting := [⟨issuanceExclusionGrounds.reading.source, .relatedProvision,
       "第 30 条仅约束出具公证书的 15 个工作日，第 31 条对作出不予办理决定未设定任何法定期间。"⟩]
     conclusion := "《公证法》第 31 条未规定公证机构作出不予办理公证决定的法定工作日数上限（`none`）。"
     scopeNote := "属于程序衔接解释空白（`interpretiveGap` 候选），需结合部门规章与法学复核评估。" },
   none⟩

/-- 缺陷证明 N1（对应既有待证账本线索 `6b004423f5a0`）：
（1）对任意计入工作日数 `c`、排除工作日数 `e` 及是否存在第 31 条不予办理事由 `r`，全称证成第 30 条时限判定返回 `true` 当且仅当 `c ≤ 15`（故计入 15 日伴任意长排除期仍未超期，而计入 16 日即判定超期）；
（2）第 31 条模型返回 `none` 仅表示《公证法》第 31 条条内未对作出不予办理决定设定法定工作日上限，不单独证明公证机构在实务中必然不作拒绝决定。 -/
theorem art30_art31_unbounded_exclusion_and_missing_refusal_deadline (extraDays : Nat) :
    let st : IssuanceTimelineState := ⟨15, extraDays, false⟩
    art30IssuanceWithinLimit.expected st = true ∧
    art30IssuanceWithinLimit.expected ⟨16, extraDays, false⟩ = false ∧
    st.countableWorkdays + st.excludedWorkdays = 15 + extraDays ∧
    art31RefusalStatutoryDeadline.expected = none ∧
    (∀ (c e : Nat) (r : Bool),
      art30IssuanceWithinLimit.expected ⟨c, e, r⟩ = true ↔ c ≤ 15) := by
  refine ⟨by simp [art30IssuanceWithinLimit], by simp [art30IssuanceWithinLimit], rfl, rfl, ?_⟩
  intro c e r
  simp [art30IssuanceWithinLimit]

/-- 第 32 条公证书格式、签章生效要件及民族自治地方文字规则。 -/
@[legal_model] structure NotarialCertificateFormFacts where
  followsMojFormat : FactStatus
  notarySignature : FactStatus
  notarySignatureStamp : FactStatus
  officeSeal : FactStatus
  usesNationalCommonLanguage : FactStatus
  inAutonomousRegion : FactStatus
  partyRequestsMinorityLanguage : FactStatus

@[legal_model] def art32CertificateFormAndLanguage :
    LegalModel (NotarialCertificateFormFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 32 "1"
        "公证书应当按照国务院司法行政部门规定的格式制作，由公证员签名或者加盖签名章并加盖公证机构印章。公证书自出具之日起生效。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 32 "2"
        "公证书应当使用全国通用的文字；在民族自治地方，根据当事人的要求，可以制作当地通用的民族文字文本。",
        .relatedProvision, "通用文字义务与民族自治地方依申请制作民族文字文本的权限。"⟩]
     conclusion := "第一款要求国务院司法行政部门规定格式、（公证员签名或加盖签名章）、加盖公证机构印章及使用全国通用文字四要件齐备；第二款在民族自治地方依当事人要求可制作当地通用民族文字文本。"
     scopeNote := "输出（形式要件与通用文字是否齐备，是否满足制作民族文字文本条件）；公证书自出具之日起生效。"
     externalFacts := ["格式合规、签章齐全、文字使用及是否位于民族自治地方并由当事人提出民族文字要求。"] },
   fun f =>
     (FactStatus.all [f.followsMojFormat, f.notarySignature.or f.notarySignatureStamp,
        f.officeSeal, f.usesNationalCommonLanguage],
      f.inAutonomousRegion.and f.partyRequestsMinorityLanguage)⟩

theorem art32_certificate_form_iff (f : NotarialCertificateFormFacts) :
    (art32CertificateFormAndLanguage.expected f).1 = .established ∧
    ((art32CertificateFormAndLanguage.expected f).2 = .established ↔
      f.inAutonomousRegion = .established ∧ f.partyRequestsMinorityLanguage = .established) ↔
      f.followsMojFormat = .established ∧
      (f.notarySignature = .established ∨ f.notarySignatureStamp = .established) ∧
      f.officeSeal = .established ∧
      f.usesNationalCommonLanguage = .established := by
  simp [art32CertificateFormAndLanguage, FactStatus.all, FactStatus.and_eq_established_iff,
    fs_or_eq_established]

/-- 第 33 条涉外使用公证书的双认证条件。 -/
@[legal_model] structure ForeignUseLegalizationFacts where
  usedAbroad : FactStatus
  destinationCountryRequiresLegalization : FactStatus
  authenticatedByMfaOrAuthorized : FactStatus
  authenticatedByForeignEmbassyOrConsulate : FactStatus

@[legal_model] def art33ForeignLegalization :
    LegalModel (ForeignUseLegalizationFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 33 "1"
        "公证书需要在国外使用，使用国要求先认证的，应当经中华人民共和国外交部或者外交部授权的机构和有关国家驻中华人民共和国使（领）馆认证。"
     methods := [.literal]
     conclusion := "公证书在国外使用且使用国要求先认证时，须经外交部（或授权机构）与使用国驻华使（领）馆双重认证。"
     scopeNote := "《取消外国公文书认证要求的公约》（海牙附加证明书）对缔约国适用另循国际条约，本条忠实建模国内成文法原文。"
     externalFacts := ["国外使用需求、使用国是否要求认证、外交部或授权机构认证及驻华使领馆认证事实。"] },
   fun f =>
     let required := f.usedAbroad.and f.destinationCountryRequiresLegalization
     (required, required.and (f.authenticatedByMfaOrAuthorized.and f.authenticatedByForeignEmbassyOrConsulate))⟩

theorem art33_foreign_legalization_iff (f : ForeignUseLegalizationFacts) :
    (art33ForeignLegalization.expected f).2 = .established ↔
      f.usedAbroad = .established ∧ f.destinationCountryRequiresLegalization = .established ∧
      f.authenticatedByMfaOrAuthorized = .established ∧
      f.authenticatedByForeignEmbassyOrConsulate = .established := by
  simp only [art33ForeignLegalization, FactStatus.and_eq_established_iff, and_assoc]

/-- 第 34 条公证费支付义务与法律援助减免（与第 31 条第（九）项拒付规定费用衔接）。 -/
@[legal_model] structure NotaryFeeFacts where
  prescribedFeeFen : Nat
  qualifiesForLegalAid : Bool
  exemptedFeeFen : Nat
  paidFen : Nat

@[legal_model] def art34FeeAndLegalAid :
    LegalModel (NotaryFeeFacts → Nat × Bool) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 34 "1"
        "当事人应当按照规定支付公证费。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 34 "2"
        "对符合法律援助条件的当事人，公证机构应当按照规定减免公证费。",
        .relatedProvision, "法律援助减免直接调减当事人依法应付公证费。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 31 "1.9"
        "（九）当事人拒绝按照规定支付公证费的。",
        .relatedProvision, "体系衔接：全额免缴法律援助公证费时应付额为 0 分，不构成第 31 条第（九）项拒付。"⟩]
     conclusion := "输出（经法律援助减免后的法定应付公证费分额，当事人实付额是否已足额履行支付义务）。"
     scopeNote := "具体减免比例依规定核定；全额免缴时实付 0 分即履行完毕，不得以第 31 条第（九）项拒办。"
     externalFacts := ["规定收费标准（分）、是否符合法律援助条件、依规减免金额（分）与实付金额（分）。"] },
   fun f =>
     let due := if f.qualifiesForLegalAid then f.prescribedFeeFen - f.exemptedFeeFen else f.prescribedFeeFen
     (due, due ≤ f.paidFen)⟩

theorem art34_legal_aid_full_exemption_clears_fee_duty (fee : Nat) :
    art34FeeAndLegalAid.expected ⟨fee, true, fee, 0⟩ = (0, true) := by
  simp [art34FeeAndLegalAid]

/-- 第 35 条公证文书立卷归档与重要公证档案期满移交地方档案馆。 -/
@[legal_model] structure NotaryArchiveFacts where
  classifiedAndFiled : FactStatus
  archivedInOffice : FactStatus
  isImportantStatutoryArchive : FactStatus
  officeRetentionExpired : FactStatus
  transferredToLocalArchives : FactStatus

@[legal_model] def art35ArchivingAndTransfer :
    LegalModel (NotaryArchiveFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 35 "1"
        "公证机构应当将公证文书分类立卷，归档保存。法律、行政法规规定应当公证的事项等重要的公证档案在公证机构保存期满，应当按照规定移交地方档案馆保管。"
     methods := [.literal]
     conclusion := "第一句核验分类立卷与归档保存；第二句对法定应当公证等重要公证档案在保存期满时核验按规定移交地方档案馆。"
     scopeNote := "未达保存期满或非重要公证档案不触发移交地方档案馆义务。"
     externalFacts := ["分类立卷与归档状态、是否属重要公证档案、机构保存是否期满、是否已移交地方档案馆。"] },
   fun f =>
     let filedOk := f.classifiedAndFiled.and f.archivedInOffice
     let transferNeeded := f.isImportantStatutoryArchive.and f.officeRetentionExpired
     (filedOk, transferNeeded.not.or f.transferredToLocalArchives)⟩

theorem art35_archiving_and_transfer_iff (f : NotaryArchiveFacts) :
    (art35ArchivingAndTransfer.expected f).1 = .established ∧
    (art35ArchivingAndTransfer.expected f).2 = .established ↔
      f.classifiedAndFiled = .established ∧ f.archivedInOffice = .established ∧
      ((f.isImportantStatutoryArchive = .negated ∨ f.officeRetentionExpired = .negated) ∨
       f.transferredToLocalArchives = .established) := by
  have hneg (a b : FactStatus) : a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    cases a <;> cases b <;> decide
  simp only [art35ArchivingAndTransfer, FactStatus.and_eq_established_iff,
    fs_or_eq_established, fs_not_eq_established, hneg, and_assoc]

/-! ## 第六章 法律责任（第 41–44 条）与第七章 附则（第 45–46 条） -/

/-- 第 41 条与第 42 条规定的公证行政处罚机关层级（仅省级和设区的市级，不含县级）。 -/
@[legal_model, legal_non_action] inductive NotarySanctionAuthority where
  | county | prefectureCity | provincial
  deriving DecidableEq, Repr

@[legal_model] def notarySanctionAuthorities : LegalModel (List NotarySanctionAuthority) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 41 "1"
        "公证机构及其公证员有下列行为之一的，由省、自治区、直辖市或者设区的市人民政府司法行政部门给予警告；情节严重的，对公证机构处一万元以上五万元以下罚款，对公证员处一千元以上五千元以下罚款，并可以给予三个月以上六个月以下停止执业的处罚；有违法所得的，没收违法所得："
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 7 "1"
        "公证机构按照统筹规划、合理布局的原则，可以在县、不设区的市、设区的市、直辖市或者市辖区设立；在设区的市、直辖市可以设立一个或者若干个公证机构。公证机构不按行政区划层层设立。",
        .relatedProvision, "第 7 条允许在县设立公证机构，但第 41、42 条仅列省级与设区的市级处罚机关。"⟩]
     conclusion := "第 41、42 条授权省级与设区的市级司法行政部门处罚；县级司法行政部门不在本法处罚主体清单内。"
     scopeNote := "仅表征公证法处罚层级归属。" },
   [.county, .prefectureCity, .provincial]⟩

@[legal_model] def notarySanctionAuthoritiesTerms :
    LegalModel.EnumerationMapping notarySanctionAuthorities :=
  { entries := [
      ("县", [.county]),
      ("设区的市人民政府司法行政部门", [.prefectureCity]),
      ("省、自治区、直辖市", [.provincial])] }

/-- 第 41 条轻档六项违法行为枚举（注意第（一）（二）为机构行为，第（三）至（五）为公证员专属行为）。 -/
@[legal_model, legal_non_action] inductive NotaryArt41Violation where
  | unfairSolicitation | illegalFeeStandard | twoOrMoreOffices
  | otherPaidOccupation | conflictSelfOrRelatives | otherLawRegViolation
  deriving DecidableEq, Repr

@[legal_model] def notaryArt41Violations : LegalModel (List NotaryArt41Violation) :=
  ⟨{ source := notarySanctionAuthorities.reading.source
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 41 "1.1"
        "（一）以诋毁其他公证机构、公证员或者支付回扣、佣金等不正当手段争揽公证业务的；", .relatedProvision, "对应第 13 条第（三）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 41 "1.2"
        "（二）违反规定的收费标准收取公证费的；", .relatedProvision, "对应第 13 条第（五）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 41 "1.3"
        "（三）同时在二个以上公证机构执业的；", .relatedProvision, "对应第 23 条第（一）项公证员行为。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 41 "1.4"
        "（四）从事有报酬的其他职业的；", .relatedProvision, "对应第 23 条第（二）项公证员行为。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 41 "1.5"
        "（五）为本人及近亲属办理公证或者办理与本人及近亲属有利害关系的公证的；", .relatedProvision, "对应第 23 条第（三）项公证员行为。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 41 "1.6"
        "（六）依照法律、行政法规的规定，应当给予处罚的其他行为。", .relatedProvision, "兜底可罚行为。"⟩]
     conclusion := "明列第 41 条六项可罚行为；未区分主语即捆绑机构行为与公证员个人行为。"
     scopeNote := "一般情节仅警告并没收违法所得；情节严重对机构罚 1–5 万元、对公证员罚 1000–5000 元并可停业 3–6 个月。" },
   [.unfairSolicitation, .illegalFeeStandard, .twoOrMoreOffices,
    .otherPaidOccupation, .conflictSelfOrRelatives, .otherLawRegViolation]⟩

@[legal_model] def notaryArt41ViolationsTerms :
    LegalModel.EnumerationMapping notaryArt41Violations :=
  { entries := [
      ("以诋毁其他公证机构、公证员或者支付回扣、佣金等不正当手段争揽公证业务的", [.unfairSolicitation]),
      ("违反规定的收费标准收取公证费的", [.illegalFeeStandard]),
      ("同时在二个以上公证机构执业的", [.twoOrMoreOffices]),
      ("从事有报酬的其他职业的", [.otherPaidOccupation]),
      ("为本人及近亲属办理公证或者办理与本人及近亲属有利害关系的公证的", [.conflictSelfOrRelatives]),
      ("依照法律、行政法规的规定，应当给予处罚的其他行为", [.otherLawRegViolation])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

/-- 第 42 条重档六项违法行为枚举。 -/
@[legal_model, legal_non_action] inductive NotaryArt42Violation where
  | privateCertificateIssuance | falseOrUnlawfulCertificate | embezzleFeesOrStealSupplies
  | damageOrTamperArchives | leakSecretOrPrivacy | otherLawRegViolation
  deriving DecidableEq, Repr

@[legal_model] def notaryArt42Violations : LegalModel (List NotaryArt42Violation) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 42 "1"
        "公证机构及其公证员有下列行为之一的，由省、自治区、直辖市或者设区的市人民政府司法行政部门对公证机构给予警告，并处二万元以上十万元以下罚款，并可以给予一个月以上三个月以下停业整顿的处罚；对公证员给予警告，并处二千元以上一万元以下罚款，并可以给予三个月以上十二个月以下停止执业的处罚；有违法所得的，没收违法所得；情节严重的，由省、自治区、直辖市人民政府司法行政部门吊销公证员执业证书；构成犯罪的，依法追究刑事责任："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 42 "1.1" "（一）私自出具公证书的；", .relatedProvision, "对应第 23 条第（四）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 42 "1.2" "（二）为不真实、不合法的事项出具公证书的；", .relatedProvision, "对应第 13 条第（一）项与第 23 条第（五）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 42 "1.3" "（三）侵占、挪用公证费或者侵占、盗窃公证专用物品的；", .relatedProvision, "对应第 23 条第（六）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 42 "1.4" "（四）毁损、篡改公证文书或者公证档案的；", .relatedProvision, "对应第 13 条第（二）项与第 23 条第（七）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 42 "1.5" "（五）泄露在执业活动中知悉的国家秘密、商业秘密或者个人隐私的；", .relatedProvision, "对应第 13 条第（四）项与第 23 条第（八）项。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 42 "1.6" "（六）依照法律、行政法规的规定，应当给予处罚的其他行为。", .relatedProvision, "兜底可罚行为。"⟩]
     conclusion := "明列第 42 条六项重档违法行为；注意情节严重时仅设吊销公证员执业证书，无吊销公证机构执业证书罚则。"
     scopeNote := "机构停业整顿 1–3 月与公证员停业 3–12 月均为“并可以给予”（可选）。" },
   [.privateCertificateIssuance, .falseOrUnlawfulCertificate, .embezzleFeesOrStealSupplies,
    .damageOrTamperArchives, .leakSecretOrPrivacy, .otherLawRegViolation]⟩

@[legal_model] def notaryArt42ViolationsTerms :
    LegalModel.EnumerationMapping notaryArt42Violations :=
  { entries := [
      ("私自出具公证书的", [.privateCertificateIssuance]),
      ("为不真实、不合法的事项出具公证书的", [.falseOrUnlawfulCertificate]),
      ("侵占、挪用公证费或者侵占、盗窃公证专用物品的", [.embezzleFeesOrStealSupplies]),
      ("毁损、篡改公证文书或者公证档案的", [.damageOrTamperArchives]),
      ("泄露在执业活动中知悉的国家秘密、商业秘密或者个人隐私的", [.leakSecretOrPrivacy]),
      ("依照法律、行政法规的规定，应当给予处罚的其他行为", [.otherLawRegViolation])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

/-- 第 41/42 条公证行政处罚方案核验输入（所有金额均以分为单位精确表达）。 -/
@[legal_model] structure NotaryPenaltyProposal where
  organ : NotarySanctionAuthority
  severe : Bool
  warningGiven : Bool
  officeFineFen : Nat
  officeRectificationMonths : Nat
  officeRevocationOrdered : Bool
  notaryFineFen : Nat
  notarySuspensionMonths : Nat
  notaryRevocationOrdered : Bool
  illegalGainFen : Nat
  confiscatedGainFen : Nat

@[legal_model] def notaryArt41PenaltyValid : LegalModel (NotaryPenaltyProposal → Bool) :=
  ⟨{ source := notarySanctionAuthorities.reading.source
     methods := [.literal]
     conclusion := "省级或设区的市级部门给予警告并没收违法所得；情节严重时机构罚 1000000–5000000 分，公证员罚 100000–500000 分并可处 3–6 个月停止执业；不含停业整顿与吊证。"
     scopeNote := "停业月数为 0 表示未选择“并可以给予”的停业处罚。"
     externalFacts := ["处罚机关层级、情节严重认定、机构及公证员罚没金额与停业月数。"] },
   fun p =>
     (p.organ == .prefectureCity || p.organ == .provincial) &&
     p.warningGiven &&
     !p.officeRevocationOrdered && !p.notaryRevocationOrdered &&
     p.officeRectificationMonths == 0 &&
     p.confiscatedGainFen == p.illegalGainFen &&
     (if p.severe then
       1_000_000 ≤ p.officeFineFen && p.officeFineFen ≤ 5_000_000 &&
       100_000 ≤ p.notaryFineFen && p.notaryFineFen ≤ 500_000 &&
       (p.notarySuspensionMonths == 0 || (3 ≤ p.notarySuspensionMonths && p.notarySuspensionMonths ≤ 6))
      else
       p.officeFineFen == 0 && p.notaryFineFen == 0 && p.notarySuspensionMonths == 0)⟩

@[legal_model] def notaryArt42PenaltyValid : LegalModel (NotaryPenaltyProposal → Bool) :=
  ⟨{ source := notaryArt42Violations.reading.source
     methods := [.literal]
     conclusion := "校验第 42 条第 1 款完整最终行政处罚方案：对机构警告并罚 2000000–10000000 分（可并处 1–3 月停业整顿），对公证员警告并罚 200000–1000000 分（可并处 3–12 月停业），没收违法所得；情节严重时须由省级司法行政部门作出并包含吊销公证员执业证书（非严重时不得吊证，可由省级或设区的市级作出）；条文始终未设吊销公证机构执业证书之授权。"
     scopeNote := "本入口校验第 42 条完整最终处置方案：情节严重却未吊销公证员执业证书，或由设区的市级部门代为吊证，均判为 `false`（若设区的市级部门对严重案件先行作出警告/罚款等阶段性处罚并移送省级吊证，属于后续吊证尚待办理之阶段性决定，而非完整最终处置合格）；`officeRevocationOrdered` 恒须为 `false`。"
     externalFacts := ["处罚机关层级、情节严重认定、机构与公证员罚没、停业及吊证决定。"] },
   fun p =>
     let revocationOk :=
       if p.severe then
         p.organ == .provincial && p.notaryRevocationOrdered
       else
         (p.organ == .prefectureCity || p.organ == .provincial) && !p.notaryRevocationOrdered
     revocationOk &&
     p.warningGiven &&
     !p.officeRevocationOrdered &&
     2_000_000 ≤ p.officeFineFen && p.officeFineFen ≤ 10_000_000 &&
     (p.officeRectificationMonths == 0 || (1 ≤ p.officeRectificationMonths && p.officeRectificationMonths ≤ 3)) &&
     200_000 ≤ p.notaryFineFen && p.notaryFineFen ≤ 1_000_000 &&
     (p.notarySuspensionMonths == 0 || (3 ≤ p.notarySuspensionMonths && p.notarySuspensionMonths ≤ 12)) &&
     p.confiscatedGainFen == p.illegalGainFen⟩

/-- 缺陷证明 N2（第 41 条与第 42 条法定罚幅重叠对照）：
存在合法的第 41 条轻档情节严重处罚（机构罚 5 万元、公证员罚 5000 元并停业 6 个月）与合法的第 42 条重档非严重基础处罚
（机构罚 2 万元、公证员罚 2000 元且未选停业 0 个月），轻档严重三项量罚指标在法定区间上高于重档非严重下限。
本定理仅揭示法定罚幅交叉重叠以供立法/学理复核，罚幅相交本身不证明具体个案裁量违法。 -/
theorem art41_vs_art42_penalty_band_inversion :
    let minorSevere : NotaryPenaltyProposal :=
      ⟨.prefectureCity, true, true, 5_000_000, 0, false, 500_000, 6, false, 0, 0⟩
    let seriousBase : NotaryPenaltyProposal :=
      ⟨.prefectureCity, false, true, 2_000_000, 0, false, 200_000, 0, false, 0, 0⟩
    notaryArt41PenaltyValid.expected minorSevere = true ∧
    notaryArt42PenaltyValid.expected seriousBase = true ∧
    seriousBase.officeFineFen < minorSevere.officeFineFen ∧
    seriousBase.notaryFineFen < minorSevere.notaryFineFen ∧
    seriousBase.notarySuspensionMonths < minorSevere.notarySuspensionMonths := by
  decide

/-- 第 42 条第 1 款完整最终处置方案全称充要刻画及必含省级个人吊证核验：
1. 对任意方案 `p` 给出全部要件（严重与否对应机关及公证员吊证义务、警告、禁机构吊证、两类罚款闭区间、可选停业/停业整顿区间、没收违法所得）的充要条件；
2. 证成完整方案有效且情节严重时必为省级机关并已吊销公证员执业证书；
3. 核验具体对照反例：省级严重含吊证（停业 0 月或 6 月均通过）、省级严重漏吊证（拒绝）、非严重不吊证（通过）vs 非严重吊证（拒绝）、
   严重市级代吊或市级未吊（均拒绝）、机构吊证（拒绝）。 -/
theorem notary_art42_complete_penalty_iff (p : NotaryPenaltyProposal) :
    (notaryArt42PenaltyValid.expected p = true ↔
      ((p.severe = true → p.organ = .provincial ∧ p.notaryRevocationOrdered = true) ∧
       (p.severe = false →
         (p.organ = .prefectureCity ∨ p.organ = .provincial) ∧ p.notaryRevocationOrdered = false)) ∧
      p.warningGiven = true ∧
      p.officeRevocationOrdered = false ∧
      2_000_000 ≤ p.officeFineFen ∧ p.officeFineFen ≤ 10_000_000 ∧
      (p.officeRectificationMonths = 0 ∨
        (1 ≤ p.officeRectificationMonths ∧ p.officeRectificationMonths ≤ 3)) ∧
      200_000 ≤ p.notaryFineFen ∧ p.notaryFineFen ≤ 1_000_000 ∧
      (p.notarySuspensionMonths = 0 ∨
        (3 ≤ p.notarySuspensionMonths ∧ p.notarySuspensionMonths ≤ 12)) ∧
      p.confiscatedGainFen = p.illegalGainFen) ∧
    (notaryArt42PenaltyValid.expected p = true → p.severe = true →
      p.organ = .provincial ∧ p.notaryRevocationOrdered = true) ∧
    notaryArt42PenaltyValid.expected
      ⟨.provincial, true, true, 2_000_000, 0, false, 200_000, 0, true, 0, 0⟩ = true ∧
    notaryArt42PenaltyValid.expected
      ⟨.provincial, true, true, 2_000_000, 0, false, 200_000, 6, true, 0, 0⟩ = true ∧
    notaryArt42PenaltyValid.expected
      ⟨.provincial, true, true, 2_000_000, 0, false, 200_000, 0, false, 0, 0⟩ = false ∧
    notaryArt42PenaltyValid.expected
      ⟨.provincial, false, true, 2_000_000, 0, false, 200_000, 0, false, 0, 0⟩ = true ∧
    notaryArt42PenaltyValid.expected
      ⟨.provincial, false, true, 2_000_000, 0, false, 200_000, 0, true, 0, 0⟩ = false ∧
    notaryArt42PenaltyValid.expected
      ⟨.prefectureCity, true, true, 2_000_000, 0, false, 200_000, 0, true, 0, 0⟩ = false ∧
    notaryArt42PenaltyValid.expected
      ⟨.prefectureCity, true, true, 2_000_000, 0, false, 200_000, 0, false, 0, 0⟩ = false ∧
    notaryArt42PenaltyValid.expected
      ⟨.provincial, true, true, 2_000_000, 0, true, 200_000, 0, true, 0, 0⟩ = false := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · cases hs : p.severe <;> cases ho : p.organ <;>
      simp [notaryArt42PenaltyValid, hs, ho, Bool.and_eq_true, Bool.or_eq_true, and_assoc]
  · intro hvalid hs
    cases ho : p.organ <;> cases hr : p.notaryRevocationOrdered <;>
      simp [notaryArt42PenaltyValid, hs, ho, hr] at hvalid
    exact ⟨rfl, rfl⟩

/-- 缺陷证明 N3（《公证法》第 42 条缺失机构吊证罚则，对照《律师法》第 54 条）：
对任何试图吊销公证机构执业证书的处罚方案，`notaryArt42PenaltyValid` 恒返回 `false`；
而《律师法》第 54 条对情节特别严重的律师事务所明确允许省级部门吊销律所执业证书。 -/
theorem notary_art42_lacks_office_revocation_unlike_lawyer_art54 (p : NotaryPenaltyProposal)
    (hrev : p.officeRevocationOrdered = true) :
    notaryArt42PenaltyValid.expected p = false ∧
    art54FirmAndHeadPenaltyValid.expected ⟨.provincial, true, false, 0, 0, true, 0, 0, true, 0⟩ = true := by
  refine ⟨?_, by decide⟩
  simp [notaryArt42PenaltyValid, hrev]

/-- 缺陷证明 N4（县级处罚主体缺位）：尽管《公证法》第 7 条允许在县设立公证机构，
第 41、42 条对县级司法行政部门作出任何处罚方案均恒判定无权（`false`）。 -/
theorem notary_art41_art42_lacks_county_authority (p : NotaryPenaltyProposal)
    (hcounty : p.organ = .county) :
    notaryArt41PenaltyValid.expected p = false ∧
    notaryArt42PenaltyValid.expected p = false := by
  cases hs : p.severe <;> cases hr : p.notaryRevocationOrdered <;>
    simp [notaryArt41PenaltyValid, notaryArt42PenaltyValid, hcounty, hs, hr]

/-- 第 42 条第 2 款刑事强制吊证（故意犯罪或职务过失犯罪）与第 3 款被吊证公证员代理限制。 -/
@[legal_model] structure NotaryCriminalRevocationFacts where
  isNotary : FactStatus
  criminalPenalty : FactStatus
  intentionalCrime : FactStatus
  dutyNegligenceCrime : FactStatus

@[legal_model] def art42CriminalRevocation :
    LegalModel (NotaryCriminalRevocationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 42 "2"
        "因故意犯罪或者职务过失犯罪受刑事处罚的，应当吊销公证员执业证书。"
     methods := [.literal]
     conclusion := "公证员因故意犯罪或职务过失犯罪受刑事处罚的，均应当吊销公证员执业证书；普通过失犯罪不落入本款。"
     scopeNote := "注意本款原文未明写吊证实施机关（须体系参照第一款省级司法行政部门），并与《律师法》第 53 条第 2 款排除全部过失犯罪形成对照。"
     externalFacts := ["公证员身份、受刑事处罚事实、是否故意犯罪、是否职务过失犯罪。"] },
   fun f => FactStatus.all [f.isNotary, f.criminalPenalty,
     f.intentionalCrime.or f.dutyNegligenceCrime]⟩

@[legal_model] def art42RevokedLitigationBar :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 42 "3"
        "被吊销公证员执业证书的，不得担任辩护人、诉讼代理人，但系刑事诉讼、民事诉讼、行政诉讼当事人的监护人、近亲属的除外。"
     methods := [.literal]
     conclusion := "被吊销公证员执业证书者原则上不得担任辩护人或诉讼代理人，但系刑、民、行诉讼当事人的监护人或近亲属除外。"
     scopeNote := "与《律师法》第 57 条第 2 款完全对称。"
     externalFacts := ["被吊销公证员证事实、是否属三大诉讼当事人的监护人或近亲属。"] },
   fun revoked inLitigation isGuardian isCloseRelative =>
     revoked.and (inLitigation.and (isGuardian.or isCloseRelative)).not⟩

theorem notary_art42_revoked_litigation_bar_iff (r l g c : FactStatus) :
    art42RevokedLitigationBar.expected r l g c = .established ↔
      r = .established ∧ (l = .negated ∨ (g = .negated ∧ c = .negated)) := by
  have h1 (a b : FactStatus) : a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    cases a <;> cases b <;> decide
  have h2 (a b : FactStatus) : a.or b = .negated ↔ a = .negated ∧ b = .negated := by
    cases a <;> cases b <;> decide
  simp only [art42RevokedLitigationBar, FactStatus.and_eq_established_iff,
    fs_not_eq_established, h1, h2]

/-- 第 43 条公证机构过错赔偿、故意/重大过失追偿与赔偿争议民事诉讼。 -/
@[legal_model] structure NotaryCivilLiabilityFacts where
  officeOrNotaryFault : FactStatus
  causedLossToPartyOrInterested : FactStatus
  officeCompensated : FactStatus
  notaryIntentional : FactStatus
  notaryGrossNegligence : FactStatus
  compensationDispute : FactStatus

@[legal_model] def art43NotaryLiabilityAndRecourse :
    LegalModel (NotaryCivilLiabilityFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 43 "1"
        "公证机构及其公证员因过错给当事人、公证事项的利害关系人造成损失的，由公证机构承担相应的赔偿责任；公证机构赔偿后，可以向有故意或者重大过失的公证员追偿。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 43 "2"
        "当事人、公证事项的利害关系人与公证机构因赔偿发生争议的，可以向人民法院提起民事诉讼。",
        .relatedProvision, "赔偿争议的民事诉讼救济途径。"⟩]
     conclusion := "依次输出：（1）公证机构对外承担相应赔偿责任；（2）赔偿后仅得向故意或重大过失公证员追偿；（3）赔偿争议可提起民事诉讼。"
     scopeNote := "公证员一般过失同样享有内部追偿豁免，与《律师法》第 58 条对称。"
     externalFacts := ["过错与损失因果关系、公证机构已赔偿、公证员主观过错程度、是否存在赔偿争议。"] },
   fun f =>
     let officeLiable := f.officeOrNotaryFault.and f.causedLossToPartyOrInterested
     let canRecourse := officeLiable.and (f.officeCompensated.and
       (f.notaryIntentional.or f.notaryGrossNegligence))
     (officeLiable, canRecourse, f.compensationDispute)⟩

theorem art43_notary_liability_and_recourse_iff (f : NotaryCivilLiabilityFacts) :
    (art43NotaryLiabilityAndRecourse.expected f).1 = .established ∧
    (art43NotaryLiabilityAndRecourse.expected f).2.1 = .established ↔
      f.officeOrNotaryFault = .established ∧
      f.causedLossToPartyOrInterested = .established ∧
      f.officeCompensated = .established ∧
      (f.notaryIntentional = .established ∨ f.notaryGrossNegligence = .established) := by
  simp only [art43NotaryLiabilityAndRecourse, FactStatus.and_eq_established_iff,
    fs_or_eq_established, and_assoc]
  constructor
  · intro ⟨h1, h2, _, _, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · intro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h1, h2, h3, h4⟩

/-- 第 44 条当事人及第三人骗证、欺诈与伪造变造三项违法行为枚举及三轨责任。 -/
@[legal_model, legal_non_action] inductive PartyNotaryFraudAct where
  | falseProofToObtainCertificate | useFalseCertificateForFraud | forgeAlterOrTradeCertificateOrSeal
  deriving DecidableEq, Repr

@[legal_model] def partyNotaryFraudActs : LegalModel (List PartyNotaryFraudAct) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 44 "1"
        "当事人以及其他个人或者组织有下列行为之一，给他人造成损失的，依法承担民事责任；违反治安管理的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 44 "1.1" "（一）提供虚假证明材料，骗取公证书的；", .relatedProvision, "虚假材料骗证。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 44 "1.2" "（二）利用虚假公证书从事欺诈活动的；", .relatedProvision, "利用虚假公证书欺诈。"⟩,
       ⟨.inEdition ⟨"cn_04_047", "2018-01-01"⟩ 44 "1.3" "（三）伪造、变造或者买卖伪造、变造的公证书、公证机构印章的。", .relatedProvision, "伪造变造买卖证书印章。"⟩]
     conclusion := "明列三类违法涉证行为，并按造成他人损失、违反治安管理、构成犯罪分别触发民事、治安与刑事三轨责任。"
     scopeNote := "三轨责任可并行触发，互不替代。" },
   [.falseProofToObtainCertificate, .useFalseCertificateForFraud, .forgeAlterOrTradeCertificateOrSeal]⟩

@[legal_model] def partyNotaryFraudActsTerms :
    LegalModel.EnumerationMapping partyNotaryFraudActs :=
  { entries := [
      ("提供虚假证明材料，骗取公证书的", [.falseProofToObtainCertificate]),
      ("利用虚假公证书从事欺诈活动的", [.useFalseCertificateForFraud]),
      ("伪造、变造或者买卖伪造、变造的公证书、公证机构印章的", [.forgeAlterOrTradeCertificateOrSeal])] }

@[legal_model] def art44ThirdPartyLiability :
    LegalModel ((PartyNotaryFraudAct → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := partyNotaryFraudActs.reading.source
     methods := [.literal]
     supporting := partyNotaryFraudActs.reading.supporting
     conclusion := "存在三项涉证违法行为之一时，依次按造成他人损失、违反治安管理、构成犯罪输出民事责任、治安管理处罚和刑事责任触发状态。"
     scopeNote := "具体民事赔偿、治安处罚幅度与刑法罪名分别援引相应部门法。"
     externalFacts := ["三项行为的事实状态、是否给他人造成损失、是否违反治安管理、是否构成犯罪。"] },
   fun act causedLoss violatesPublicSecurity constitutesCrime =>
     let hasAct := (partyNotaryFraudActs.expected.map act).foldr FactStatus.or .negated
     (hasAct.and causedLoss, hasAct.and violatesPublicSecurity, hasAct.and constitutesCrime)⟩

theorem art44_third_party_liability_iff (act : PartyNotaryFraudAct → FactStatus)
    (loss sec crime : FactStatus) :
    (art44ThirdPartyLiability.expected act loss sec crime).1 = .established ↔
      (∃ a : PartyNotaryFraudAct, act a = .established) ∧ loss = .established := by
  simp only [art44ThirdPartyLiability, partyNotaryFraudActs, List.map, List.foldr,
    FactStatus.and_eq_established_iff, fs_or_eq_established]
  constructor
  · intro ⟨h, hl⟩
    refine ⟨?_, hl⟩
    rcases h with h | h | h | h
    · exact ⟨.falseProofToObtainCertificate, h⟩
    · exact ⟨.useFalseCertificateForFraud, h⟩
    · exact ⟨.forgeAlterOrTradeCertificateOrSeal, h⟩
    · cases h
  · intro ⟨⟨a, ha⟩, hl⟩
    refine ⟨?_, hl⟩
    cases a <;> simp [ha]

/-! ## 第七章 附则（第 45–46 条）与跨法比较证明 -/

/-- 第 45 条中华人民共和国驻外使（领）馆办理公证的法定与条约依据。 -/
@[legal_model] def art45ConsularNotarization :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 45 "1"
        "中华人民共和国驻外使（领）馆可以依照本法的规定或者中华人民共和国缔结或者参加的国际条约的规定，办理公证。"
     methods := [.literal]
     conclusion := "我国驻外使（领）馆依照本法或我国缔结/参加的国际条约任一依据均可办理公证。"
     scopeNote := "不替代驻在国主权限制或具体领事公证规程。"
     externalFacts := ["是否为中国驻外使（领）馆、是否依据本法或我国缔结/参加的国际条约。"] },
   fun isPrcMission accordingToThisLaw accordingToTreaty =>
     isPrcMission.and (accordingToThisLaw.or accordingToTreaty)⟩

theorem art45_consular_notarization_iff (m l t : FactStatus) :
    art45ConsularNotarization.expected m l t = .established ↔
      m = .established ∧ (l = .established ∨ t = .established) := by
  simp only [art45ConsularNotarization, FactStatus.and_eq_established_iff, fs_or_eq_established]

/-- 第 46 条公证费收费标准由省级价格主管部门会同同级司法行政部门制定。 -/
@[legal_model] def art46NotaryFeeCompetence :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 46 "1"
        "公证费的收费标准由省、自治区、直辖市人民政府价格主管部门会同同级司法行政部门制定。"
     methods := [.literal]
     conclusion := "公证费收费标准须由省级价格主管部门与同级司法行政部门联合制定。"
     scopeNote := "与《律师法》第 64 条国务院价格主管部门会同国务院司法行政部门制定律师收费办法形成省级与中央权限分层。"
     externalFacts := ["是否为省级价格主管部门及同级司法行政部门联合制定。"] },
   fun provincialPriceAuth provincialJusticeAuth =>
     provincialPriceAuth.and provincialJusticeAuth⟩

theorem art46_notary_fee_competence_iff (p j : FactStatus) :
    art46NotaryFeeCompetence.expected p j = .established ↔
      p = .established ∧ j = .established := by
  simp only [art46NotaryFeeCompetence, FactStatus.and_eq_established_iff]

/-- 跨法对照证明 N5（《律师法》与《公证法》三项结构对称与不对称）：
（1）职务过失犯罪受刑事处罚时，《公证法》第 42 条第 2 款强制吊销公证员证，而《律师法》第 53 条第 2 款不触发强制吊销律师证；
（2）收费办法制定层级：《律师法》第 64 条要求国务院两部门联合，仅省级联合不成立；《公证法》第 46 条要求省级两部门联合；
（3）内部追偿豁免对称：律师或公证员仅存在一般过失（非故意且非重大过失）造成损失时，机构均须对外赔偿且均不得向个人追偿。 -/
theorem cross_law_criminal_bar_fee_level_and_recourse_comparison :
    art42CriminalRevocation.expected ⟨.established, .established, .negated, .established⟩ = .established ∧
    art53IntentionalCrimeRevocation.expected .established .established .negated .provincial = .negated ∧
    lawyerFeeStandardCompetence.expected .negated .negated = .negated ∧
    art46NotaryFeeCompetence.expected .established .established = .established ∧
    art58FirmLiabilityAndRecourse.expected ⟨.negated, .established, .established, .established, .negated, .negated⟩ =
      (.established, .negated) ∧
    art43NotaryLiabilityAndRecourse.expected ⟨.established, .established, .established, .negated, .negated, .negated⟩ =
      (.established, .negated, .negated) := by
  decide

/-! ## 匿名回归检验 -/

example : agencyApplicationPermitted.expected .established (some .will) = .negated := by decide
example : agencyApplicationPermitted.expected .established none = .established := by decide
example : art34FeeAndLegalAid.expected ⟨50_000, true, 20_000, 30_000⟩ = (30_000, true) := by decide
example : art34FeeAndLegalAid.expected ⟨50_000, true, 20_000, 29_999⟩ = (30_000, false) := by decide
example : art42RevokedLitigationBar.expected .established .established .negated .established = .negated := by decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem agency_application_permitted_negated_iff (u : FactStatus)
    (e : Option PersonalAppearanceMatter) :
    agencyApplicationPermitted.expected u e = .negated ↔
      (∃ m, e = some m) ∧ u = .established := by
  cases e <;> simp [agencyApplicationPermitted, FactStatus.not_eq_negated_iff]

theorem art27_disclosure_and_archiving_tristate_iff (f : ApplicationDisclosureFacts) :
    ((art27DisclosureAndArchiving.expected f).1 = .established ↔
      f.truthfulStatement = .established ∧ f.genuineLawfulSufficientProof = .established) ∧
    ((art27DisclosureAndArchiving.expected f).1 = .negated ↔
      f.truthfulStatement = .negated ∨ f.genuineLawfulSufficientProof = .negated) ∧
    ((art27DisclosureAndArchiving.expected f).2 = .established ↔
      f.officeAccepted = .established ∧
      f.officeInformedMeaningAndConsequences = .established ∧
      f.officeArchivedDisclosure = .established) ∧
    ((art27DisclosureAndArchiving.expected f).2 = .negated ↔
      f.officeAccepted = .negated ∨
      f.officeInformedMeaningAndConsequences = .negated ∨
      f.officeArchivedDisclosure = .negated) := by
  simp [art27DisclosureAndArchiving, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art28_examination_complete_negated_iff (f : ExaminationItem → FactStatus) :
    art28ExaminationComplete.expected f = .negated ↔
      ∃ item : ExaminationItem, f item = .negated := by
  simp only [art28ExaminationComplete, examinationItems, FactStatus.all_eq_negated_iff, List.mem_map]
  constructor
  · rintro ⟨_, ⟨item, _, rfl⟩, hneg⟩
    exact ⟨item, hneg⟩
  · rintro ⟨item, hneg⟩
    refine ⟨f item, ⟨item, ?_, rfl⟩, hneg⟩
    cases item <;> simp

theorem art29_verification_duty_tristate_iff (f : VerificationDutyFacts) :
    ((art29VerificationDuty.expected f).1 = .established ↔
      f.requiredByProcedureRules = .established ∨ f.officeHasDoubt = .established) ∧
    ((art29VerificationDuty.expected f).1 = .negated ↔
      f.requiredByProcedureRules = .negated ∧ f.officeHasDoubt = .negated) ∧
    ((art29VerificationDuty.expected f).2 = .established ↔
      (f.requiredByProcedureRules = .established ∨ f.officeHasDoubt = .established) ∧
      f.verifiedSelfOrDelegatedRemote = .established ∧
      f.thirdPartyAssistedByLaw = .established) ∧
    ((art29VerificationDuty.expected f).2 = .negated ↔
      (f.requiredByProcedureRules = .negated ∧ f.officeHasDoubt = .negated) ∨
      f.verifiedSelfOrDelegatedRemote = .negated ∨
      f.thirdPartyAssistedByLaw = .negated) := by
  simp [art29VerificationDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art32_certificate_form_tristate_iff (f : NotarialCertificateFormFacts) :
    ((art32CertificateFormAndLanguage.expected f).1 = .established ↔
      f.followsMojFormat = .established ∧
      (f.notarySignature = .established ∨ f.notarySignatureStamp = .established) ∧
      f.officeSeal = .established ∧
      f.usesNationalCommonLanguage = .established) ∧
    ((art32CertificateFormAndLanguage.expected f).1 = .negated ↔
      f.followsMojFormat = .negated ∨
      (f.notarySignature = .negated ∧ f.notarySignatureStamp = .negated) ∨
      f.officeSeal = .negated ∨
      f.usesNationalCommonLanguage = .negated) ∧
    ((art32CertificateFormAndLanguage.expected f).2 = .established ↔
      f.inAutonomousRegion = .established ∧ f.partyRequestsMinorityLanguage = .established) ∧
    ((art32CertificateFormAndLanguage.expected f).2 = .negated ↔
      f.inAutonomousRegion = .negated ∨ f.partyRequestsMinorityLanguage = .negated) := by
  simp [art32CertificateFormAndLanguage, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art33_foreign_legalization_tristate_iff (f : ForeignUseLegalizationFacts) :
    ((art33ForeignLegalization.expected f).1 = .established ↔
      f.usedAbroad = .established ∧ f.destinationCountryRequiresLegalization = .established) ∧
    ((art33ForeignLegalization.expected f).1 = .negated ↔
      f.usedAbroad = .negated ∨ f.destinationCountryRequiresLegalization = .negated) ∧
    ((art33ForeignLegalization.expected f).2 = .negated ↔
      f.usedAbroad = .negated ∨
      f.destinationCountryRequiresLegalization = .negated ∨
      f.authenticatedByMfaOrAuthorized = .negated ∨
      f.authenticatedByForeignEmbassyOrConsulate = .negated) := by
  simp [art33ForeignLegalization, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    or_assoc]

theorem art35_archiving_and_transfer_tristate_iff (f : NotaryArchiveFacts) :
    ((art35ArchivingAndTransfer.expected f).1 = .established ↔
      f.classifiedAndFiled = .established ∧ f.archivedInOffice = .established) ∧
    ((art35ArchivingAndTransfer.expected f).1 = .negated ↔
      f.classifiedAndFiled = .negated ∨ f.archivedInOffice = .negated) ∧
    ((art35ArchivingAndTransfer.expected f).2 = .established ↔
      f.isImportantStatutoryArchive = .negated ∨
      f.officeRetentionExpired = .negated ∨
      f.transferredToLocalArchives = .established) ∧
    ((art35ArchivingAndTransfer.expected f).2 = .negated ↔
      f.isImportantStatutoryArchive = .established ∧
      f.officeRetentionExpired = .established ∧
      f.transferredToLocalArchives = .negated) := by
  simp [art35ArchivingAndTransfer, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, and_assoc, or_assoc]

theorem notary_art42_criminal_revocation_tristate_iff (f : NotaryCriminalRevocationFacts) :
    (art42CriminalRevocation.expected f = .established ↔
      f.isNotary = .established ∧
      f.criminalPenalty = .established ∧
      (f.intentionalCrime = .established ∨ f.dutyNegligenceCrime = .established)) ∧
    (art42CriminalRevocation.expected f = .negated ↔
      f.isNotary = .negated ∨
      f.criminalPenalty = .negated ∨
      (f.intentionalCrime = .negated ∧ f.dutyNegligenceCrime = .negated)) := by
  simp [art42CriminalRevocation, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem notary_art42_revoked_litigation_bar_negated_iff (r l g c : FactStatus) :
    art42RevokedLitigationBar.expected r l g c = .negated ↔
      r = .negated ∨ (l = .established ∧ (g = .established ∨ c = .established)) := by
  simp [art42RevokedLitigationBar, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art43_notary_liability_and_recourse_tristate_iff (f : NotaryCivilLiabilityFacts) :
    ((art43NotaryLiabilityAndRecourse.expected f).1 = .established ↔
      f.officeOrNotaryFault = .established ∧ f.causedLossToPartyOrInterested = .established) ∧
    ((art43NotaryLiabilityAndRecourse.expected f).1 = .negated ↔
      f.officeOrNotaryFault = .negated ∨ f.causedLossToPartyOrInterested = .negated) ∧
    ((art43NotaryLiabilityAndRecourse.expected f).2.1 = .established ↔
      f.officeOrNotaryFault = .established ∧
      f.causedLossToPartyOrInterested = .established ∧
      f.officeCompensated = .established ∧
      (f.notaryIntentional = .established ∨ f.notaryGrossNegligence = .established)) ∧
    ((art43NotaryLiabilityAndRecourse.expected f).2.1 = .negated ↔
      f.officeOrNotaryFault = .negated ∨
      f.causedLossToPartyOrInterested = .negated ∨
      f.officeCompensated = .negated ∨
      (f.notaryIntentional = .negated ∧ f.notaryGrossNegligence = .negated)) ∧
    (art43NotaryLiabilityAndRecourse.expected f).2.2 = f.compensationDispute := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · simp [art43NotaryLiabilityAndRecourse, FactStatus.and_eq_established_iff]
  · simp [art43NotaryLiabilityAndRecourse, FactStatus.and_eq_negated_iff]
  · simp [art43NotaryLiabilityAndRecourse, FactStatus.and_eq_established_iff,
      FactStatus.or_eq_established_iff, and_assoc]
  · simp [art43NotaryLiabilityAndRecourse, FactStatus.and_eq_negated_iff,
      FactStatus.or_eq_negated_iff, or_assoc]

theorem art44_third_party_liability_tristate_iff (act : PartyNotaryFraudAct → FactStatus)
    (loss sec crime : FactStatus) :
    ((art44ThirdPartyLiability.expected act loss sec crime).1 = .negated ↔
      (∀ a : PartyNotaryFraudAct, act a = .negated) ∨ loss = .negated) ∧
    ((art44ThirdPartyLiability.expected act loss sec crime).2.1 = .established ↔
      (∃ a : PartyNotaryFraudAct, act a = .established) ∧ sec = .established) ∧
    ((art44ThirdPartyLiability.expected act loss sec crime).2.1 = .negated ↔
      (∀ a : PartyNotaryFraudAct, act a = .negated) ∨ sec = .negated) ∧
    ((art44ThirdPartyLiability.expected act loss sec crime).2.2 = .established ↔
      (∃ a : PartyNotaryFraudAct, act a = .established) ∧ crime = .established) ∧
    ((art44ThirdPartyLiability.expected act loss sec crime).2.2 = .negated ↔
      (∀ a : PartyNotaryFraudAct, act a = .negated) ∨ crime = .negated) := by
  have hEst :
      ((partyNotaryFraudActs.expected.map act).foldr FactStatus.or .negated = .established ↔
        ∃ a : PartyNotaryFraudAct, act a = .established) := by
    simp only [partyNotaryFraudActs, List.map, List.foldr, FactStatus.or_eq_established_iff,
      reduceCtorEq, or_false]
    constructor
    · rintro (h1 | h2 | h3)
      · exact ⟨.falseProofToObtainCertificate, h1⟩
      · exact ⟨.useFalseCertificateForFraud, h2⟩
      · exact ⟨.forgeAlterOrTradeCertificateOrSeal, h3⟩
    · rintro ⟨a, ha⟩
      cases a
      · exact Or.inl ha
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr ha)
  have hNeg :
      ((partyNotaryFraudActs.expected.map act).foldr FactStatus.or .negated = .negated ↔
        ∀ a : PartyNotaryFraudAct, act a = .negated) := by
    simp only [partyNotaryFraudActs, List.map, List.foldr, FactStatus.or_eq_negated_iff, and_true]
    constructor
    · rintro ⟨h1, h2, h3⟩ a
      cases a <;> assumption
    · intro hall
      exact ⟨hall _, hall _, hall _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [art44ThirdPartyLiability, FactStatus.and_eq_negated_iff, hNeg]
  · simp only [art44ThirdPartyLiability, FactStatus.and_eq_established_iff, hEst]
  · simp only [art44ThirdPartyLiability, FactStatus.and_eq_negated_iff, hNeg]
  · simp only [art44ThirdPartyLiability, FactStatus.and_eq_established_iff, hEst]
  · simp only [art44ThirdPartyLiability, FactStatus.and_eq_negated_iff, hNeg]

theorem art45_consular_notarization_negated_iff (m l t : FactStatus) :
    art45ConsularNotarization.expected m l t = .negated ↔
      m = .negated ∨ (l = .negated ∧ t = .negated) := by
  simp [art45ConsularNotarization, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art46_notary_fee_competence_negated_iff (p j : FactStatus) :
    art46NotaryFeeCompetence.expected p j = .negated ↔ p = .negated ∨ j = .negated := by
  simp [art46NotaryFeeCompetence, FactStatus.and_eq_negated_iff]

end CnLaw.Semantics.Administrative.LawyersAndNotarization.NotaryProcedureAndLiability
