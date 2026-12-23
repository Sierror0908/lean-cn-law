import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.CounterEspionageLiabilityAndRemedies

/-!
# 《中华人民共和国反有组织犯罪法》国家工作人员责任、国际合作、证人保护与法律责任（第50至77条未覆盖条款）

2021-12-24 通过，2022-05-01 施行（全国目录 `cn_08_003`）。
原文逐字核对自全国人大公布的有效文本与仓库固定镜像 `法律/反有组织犯罪法`。

本模块建模第五章至第九章中既有 `Emergency.lean`（第71条）之外的全部条款（共 27 条）：
1. 第50至53条：国家工作人员涉有组织犯罪六项情形及组织领导参加从重处罚、五机关线索移送与群众举报受理、办案人员五项禁令、防恶意举报干扰与诬告陷害追责澄清；
2. 第54至57条：国际合作条约互惠原则、国务院部门授权与公安部批准边境跨境警务机制、司法协助引渡、国际合作证据使用与条约/承诺排除例外；
3. 第58至65条：组织物质经费保障与专业力量、第61至62条证人举报人六项保护措施及三级权限分工（公安机关专属执行第3/4项、国务院公安部门专属批准组织实施第5项变更身份）、配合侦审人员参照保护、执法司法人员保护、伤残死亡待遇；
4. 第66至68条：境内外刑事追责、涉未成年人从重追究刑事责任、人民法院从业禁止及通报行业主管部门；
5. 第69条五项非罪违法行为两档精确拘留与罚款（一般档 5–10 日 + 可以并处 1 万元以下；较重档 10–15 日 + 必须并处 1–3 万元）、违法所得被害人返还优先于没收、涉未成年人从重，并严格证出：
   - 一般档与较重档在 10 日 / 1 万元处无缝衔接，但较重档将罚款由任意“可以并处”切换为强制“并处 1–3 万元”；
   - 第69条第（五）项“司法机关”与第26条“公安机关核查线索”之间的狭义/广义解释分歧；
6. 第70条违反第19条报告义务的两阶段追责（含 `TimePeriod.PeriodSpec.years 5` 精确五年自然年报告期效验与拒不改正 5–10 日拘留 + 3 万元以下并处罚款无正数下限对照）；
7. 第72至77条：电信互联网拒不协助/不执行处置转致网络安全法、国家机关/主管部门履职失职滥权追责、保密义务、第50/52条国家工作人员刑责处分、第76条行政复议或诉讼自由选择（与《反间谍法》第68条复议前置跨法对照）以及第77条施行日期（2022-05-01）。
-/

namespace CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.OrganizedCrimeOfficialLiabilityAndCooperation
open CnLaw Organization TimePeriod Shared.ActionVocabulary
open CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.CounterEspionageLiabilityAndRemedies

@[legal_auxiliary "三值判断的适用域保护，主体或前提未核实时保持未决"]
def inScope (domain result : FactStatus) : FactStatus :=
  match domain with
  | .established => result
  | _ => .undetermined

@[legal_auxiliary "三值析取成立的等价展开，供证明复用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的等价展开，供证明复用"]
private theorem negative (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 一、第五章 国家工作人员涉有组织犯罪的处理（第50至53条） -/

/-- 第50条：国家工作人员涉有组织犯罪六项法定情形。 -/
@[legal_model, legal_non_action] inductive OfficialInvolvementKind where
  | organizeLeadParticipate
  | assistOrganizationOrCrime
  | harborOrConnive
  | derelictionInCaseHandling
  | interfereUsingPowerOrInfluence
  | otherOrganizedCrimeViolation
  deriving DecidableEq

@[legal_model] def officialInvolvementKinds : LegalModel (List OfficialInvolvementKind) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 50, "1"⟩,
        "国家工作人员有下列行为的，应当全面调查，依法作出处理：\n（一）组织、领导、参加有组织犯罪活动的；\n（二）为有组织犯罪组织及其犯罪活动提供帮助的；\n（三）包庇有组织犯罪组织、纵容有组织犯罪活动的；\n（四）在查办有组织犯罪案件工作中失职渎职的；\n（五）利用职权或者职务上的影响干预反有组织犯罪工作的；\n（六）其他涉有组织犯罪的违法犯罪行为。"⟩
     methods := [.literal]
     conclusion := "国家工作人员存在六项情形之一均触发全面调查与依法处理；其中第（一）项另受第2款依法从重处罚约束。"
     scopeNote := "第（六）项为开放兜底情形。" },
   [.organizeLeadParticipate, .assistOrganizationOrCrime, .harborOrConnive,
    .derelictionInCaseHandling, .interfereUsingPowerOrInfluence, .otherOrganizedCrimeViolation]⟩

@[legal_model] def officialInvolvementKindsMapping :
    LegalModel.EnumerationMapping officialInvolvementKinds :=
  { entries := [
      ("组织、领导、参加有组织犯罪活动", [.organizeLeadParticipate]),
      ("为有组织犯罪组织及其犯罪活动提供帮助", [.assistOrganizationOrCrime]),
      ("包庇有组织犯罪组织、纵容有组织犯罪活动", [.harborOrConnive]),
      ("失职渎职", [.derelictionInCaseHandling]),
      ("利用职权或者职务上的影响干预反有组织犯罪工作", [.interfereUsingPowerOrInfluence]),
      ("其他涉有组织犯罪的违法犯罪行为", [.otherOrganizedCrimeViolation])] }

/-- 第52条：查办或协助查办有组织犯罪案件的国家工作人员五项禁止行为。 -/
@[legal_model, legal_non_action] inductive CaseOfficialProhibition where
  | refuseOrConcealOrUnauthorizedHandleClue
  | tipOffOffenderOrObstruct
  | handleAgainstFactsOrLaw
  | unlawfulAssetRestraintOrDisposal
  | otherAbuseNeglectFavoritism
  deriving DecidableEq

@[legal_model] def caseOfficialProhibitions : LegalModel (List CaseOfficialProhibition) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 52, "1"⟩,
        "依法查办有组织犯罪案件或者依照职责支持、协助查办有组织犯罪案件的国家工作人员，不得有下列行为：\n（一）接到报案、控告、举报不受理，发现犯罪信息、线索隐瞒不报、不如实报告，或者未经批准、授权擅自处置、不移送犯罪线索、涉案材料；\n（二）向违法犯罪人员通风报信，阻碍案件查处；\n（三）违背事实和法律处理案件；\n（四）违反规定查封、扣押、冻结、处置涉案财物；\n（五）其他滥用职权、玩忽职守、徇私舞弊的行为。"⟩
     methods := [.literal]
     conclusion := "第52条对办案及协助办案国家工作人员确立五项禁止行为，违反者依第75条追究刑事责任或依法处分。"
     scopeNote := "第（五）项为兜底情形。" },
   [.refuseOrConcealOrUnauthorizedHandleClue, .tipOffOffenderOrObstruct,
    .handleAgainstFactsOrLaw, .unlawfulAssetRestraintOrDisposal, .otherAbuseNeglectFavoritism]⟩

@[legal_model] def caseOfficialProhibitionsMapping :
    LegalModel.EnumerationMapping caseOfficialProhibitions :=
  { entries := [
      ("接到报案、控告、举报不受理", [.refuseOrConcealOrUnauthorizedHandleClue]),
      ("向违法犯罪人员通风报信", [.tipOffOffenderOrObstruct]),
      ("违背事实和法律处理案件", [.handleAgainstFactsOrLaw]),
      ("违反规定查封、扣押、冻结、处置涉案财物", [.unlawfulAssetRestraintOrDisposal]),
      ("其他滥用职权、玩忽职守、徇私舞弊的行为", [.otherAbuseNeglectFavoritism])] }

@[legal_model] def art50OfficialInvolvement :
    LegalModel (FactStatus → OfficialInvolvementKind → FactStatus × FactStatus) :=
  ⟨{ source := officialInvolvementKinds.reading.source
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 50, "2"⟩,
        "国家工作人员组织、领导、参加有组织犯罪的，应当依法从重处罚。"⟩,
        .relatedProvision, "第50条第2款组织领导参加有组织犯罪从重处罚。"⟩]
     conclusion := "六项情形均触发全面调查依法处理；第2款从重处罚严格对应第（一）项。"
     scopeNote := "第50条第2款从重处罚不自动扩及单纯失职渎职。"
     externalFacts := ["国家工作人员身份与行为类别。"] },
   fun isOfficial kind =>
     (inScope isOfficial (.ofBool (decide (kind ∈ officialInvolvementKinds.expected))),
      inScope isOfficial (.ofBool (decide (kind = .organizeLeadParticipate))))⟩

@[legal_model] def art51OfficialClueTransfer : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 51, "1"⟩,
        "监察机关、人民法院、人民检察院、公安机关、司法行政机关应当加强协作配合，建立线索办理沟通机制，发现国家工作人员涉嫌本法第五十条规定的违法犯罪的线索，应当依法处理或者及时移送主管机关处理。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 51, "2"⟩,
        "任何单位和个人发现国家工作人员与有组织犯罪有关的违法犯罪行为，有权向监察机关、人民检察院、公安机关等部门报案、控告、举报。有关部门接到报案、控告、举报后，应当及时处理。"⟩,
        .relatedProvision, "第51条第2款单位个人举报权与有关部门及时处理义务。"⟩]
     conclusion := "发现国家工作人员涉第50条违法犯罪线索须依法处理或及时移送主管机关，接到举报须及时处理。"
     scopeNote := "未发现线索时返回未决。"
     externalFacts := ["发现国家工作人员涉案线索、已依法处理或及时移送事实。"] },
   fun clueFound handledOrTransferred => inScope clueFound handledOrTransferred⟩

@[legal_model] def art52CaseOfficialProhibitionCheck :
    LegalModel (FactStatus → CaseOfficialProhibition → FactStatus → FactStatus) :=
  ⟨{ source := caseOfficialProhibitions.reading.source
     methods := [.literal]
     conclusion := "查办或协助查办案件的国家工作人员实施五项禁止行为之一的，构成第52条违禁。"
     scopeNote := "法律责任衔接第75条。"
     externalFacts := ["办案或协助办案国家工作人员身份、行为类别、实施该禁止行为事实。"] },
   fun isCaseOfficial kind committed =>
     inScope (isCaseOfficial.and (.ofBool (decide (kind ∈ caseOfficialProhibitions.expected)))) committed⟩

@[legal_model] def art53AntiMaliciousComplaint : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 53, "2"⟩,
        "对利用举报等方式歪曲捏造事实，诬告陷害从事反有组织犯罪工作的执法、司法工作人员的，应当依法追究责任；造成不良影响的，应当按照规定及时澄清事实，恢复名誉，消除不良影响。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 53, "1"⟩,
        "有关机关接到对从事反有组织犯罪工作的执法、司法工作人员的举报后，应当依法处理，防止犯罪嫌疑人、被告人等利用举报干扰办案、打击报复。"⟩,
        .relatedProvision, "第53条第1款防止利用举报干扰办案和打击报复。"⟩]
     conclusion := "诬告陷害从事反有组织犯罪工作的执法司法人员须依法追责；造成不良影响须及时澄清事实、恢复名誉、消除不良影响。"
     scopeNote := "未构成诬告陷害时不触发澄清追责。"
     externalFacts := ["构成诬告陷害执法司法人员、已追责并在造成不良影响时及时澄清恢复名誉。"] },
   fun falseAccusation handledAndCleared => inScope falseAccusation handledAndCleared⟩

theorem art50_official_aggravation_iff (k : OfficialInvolvementKind) :
    (art50OfficialInvolvement.expected .established k).1 = .established ∧
    ((art50OfficialInvolvement.expected .established k).2 = .established ↔
      k = .organizeLeadParticipate) := by
  cases k <;> decide

theorem art51_official_clue_iff (a b : FactStatus) :
    art51OfficialClueTransfer.expected a b = .established ↔
      a = .established ∧ b = .established := by
  simp only [art51OfficialClueTransfer, inScope]; cases a <;> simp

theorem art52_case_official_prohibition_iff (k : CaseOfficialProhibition) (a b : FactStatus) :
    art52CaseOfficialProhibitionCheck.expected a k b = .established ↔
      a = .established ∧ b = .established := by
  have hk : FactStatus.ofBool (decide (k ∈ caseOfficialProhibitions.expected)) = .established := by
    cases k <;> decide
  simp only [art52CaseOfficialProhibitionCheck, hk, FactStatus.and_established, inScope]
  cases a <;> simp

theorem art53_malicious_complaint_iff (a b : FactStatus) :
    art53AntiMaliciousComplaint.expected a b = .established ↔
      a = .established ∧ b = .established := by
  simp only [art53AntiMaliciousComplaint, inScope]; cases a <;> simp

/-! ## 二、第六章 国际合作与第七章 保障措施及证人保护三级权限（第54至65条） -/

/-- 第54至57条：国际合作原则、国务院部门/公安部批准跨境机制、司法协助引渡与境外合作证据例外排除。 -/
@[legal_model] structure InternationalCoopFact where
  treatyOrReciprocityBasis : FactStatus
  isBorderPoliceMechanism : FactStatus
  mpsApprovedBorderMechanism : FactStatus
  mlaOrExtraditionPerLaw : FactStatus
  obtainedViaInternationalCoop : FactStatus
  barredByTreatyOrUndertaking : FactStatus

@[legal_model] def art54TreatyOrReciprocity : LegalModel (InternationalCoopFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 54, "1"⟩,
        "中华人民共和国根据缔结或者参加的国际条约，或者按照平等互惠原则，与其他国家、地区、国际组织开展反有组织犯罪合作。"⟩
     methods := [.literal]
     conclusion := "对外反有组织犯罪合作须依据缔结参加的国际条约或平等互惠原则开展。"
     scopeNote := "两者择一具备即可。"
     externalFacts := ["具备条约依据或平等互惠基础事实。"] },
   fun f => f.treatyOrReciprocityBasis⟩

@[legal_model] def art55BorderPoliceMechanism : LegalModel (InternationalCoopFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 55, "2"⟩,
        "国务院公安部门应当加强跨境反有组织犯罪警务合作，推动与有关国家和地区建立警务合作机制。经国务院公安部门批准，边境地区公安机关可以与相邻国家或者地区执法机构建立跨境有组织犯罪情报信息交流和警务合作机制。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 55, "1"⟩,
        "国务院有关部门根据国务院授权，代表中国政府与外国政府和有关国际组织开展反有组织犯罪情报信息交流和执法合作。"⟩,
        .relatedProvision, "第55条第1款国务院有关部门经国务院授权对外合作。"⟩]
     conclusion := "边境地区公安机关与相邻国家或地区执法机构建立跨境有组织犯罪警务合作机制须经国务院公安部门批准。"
     scopeNote := "未经国务院公安部门批准不得擅自建立。"
     externalFacts := ["边境地区跨境合作机制、经国务院公安部门批准事实。"] },
   fun f => inScope f.isBorderPoliceMechanism f.mpsApprovedBorderMechanism⟩

@[legal_model] def art56MlaAndExtradition : LegalModel (InternationalCoopFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 56, "1"⟩,
        "涉及有组织犯罪的刑事司法协助、引渡，依照有关法律的规定办理。"⟩
     methods := [.literal]
     conclusion := "涉有组织犯罪的刑事司法协助与引渡依照刑事司法协助法、引渡法等有关法律办理。"
     scopeNote := "具体程序依有关法律另核。"
     externalFacts := ["符合刑事司法协助与引渡有关法律规定事实。"] },
   fun f => f.mlaOrExtraditionPerLaw⟩

@[legal_model] def art57IntlEvidenceAdmissibility : LegalModel (InternationalCoopFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 57, "1"⟩,
        "通过反有组织犯罪国际合作取得的材料可以在行政处罚、刑事诉讼中作为证据使用，但依据条约规定或者我方承诺不作为证据使用的除外。"⟩
     methods := [.literal]
     conclusion := "国际合作取得的材料可作为行政处罚或刑事诉讼证据使用，但存在条约禁止或我方承诺不使用例外时严格排除。"
     scopeNote := "例外成立时严禁作为证据使用。"
     externalFacts := ["材料通过国际合作取得、是否存在条约或我方承诺排除例外。"] },
   fun f => inScope f.obtainedViaInternationalCoop f.barredByTreatyOrUndertaking.not⟩

theorem art54_treaty_reciprocity_iff (f : InternationalCoopFact) :
    art54TreatyOrReciprocity.expected f = f.treatyOrReciprocityBasis := rfl

theorem art55_border_mechanism_iff (f : InternationalCoopFact) :
    art55BorderPoliceMechanism.expected f = .established ↔
      f.isBorderPoliceMechanism = .established ∧ f.mpsApprovedBorderMechanism = .established := by
  simp only [art55BorderPoliceMechanism, inScope]; cases f.isBorderPoliceMechanism <;> simp

theorem art56_mla_extradition_iff (f : InternationalCoopFact) :
    art56MlaAndExtradition.expected f = f.mlaOrExtraditionPerLaw := rfl

theorem art57_intl_evidence_exclusion_iff (f : InternationalCoopFact) :
    art57IntlEvidenceAdmissibility.expected f = .established ↔
      f.obtainedViaInternationalCoop = .established ∧ f.barredByTreatyOrUndertaking = .negated := by
  simp only [art57IntlEvidenceAdmissibility, inScope]
  cases f.obtainedViaInternationalCoop <;> simp [negative]

/-- 第61、62条：证人举报人六项保护措施及三级执行/审批权限划分。 -/
@[legal_model, legal_action] inductive WitnessProtectionMeasure where
  | withholdPersonalInfo
  | concealAppearanceOrVoiceInCourt
  | banSpecificPersonContact
  | dedicatedPersonalAndHomeProtection
  | changeIdentityRelocate
  | otherNecessaryProtection
  deriving DecidableEq

@[legal_model] def witnessProtectionMeasures : LegalModel (List WitnessProtectionMeasure) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 61, "1"⟩,
        "因举报、控告和制止有组织犯罪活动，在有组织犯罪案件中作证，本人或者其近亲属的人身安全面临危险的，公安机关、人民检察院、人民法院应当按照有关规定，采取下列一项或者多项保护措施：\n（一）不公开真实姓名、住址和工作单位等个人信息；\n（二）采取不暴露外貌、真实声音等出庭作证措施；\n（三）禁止特定的人接触被保护人员；\n（四）对人身和住宅采取专门性保护措施；\n（五）变更被保护人员的身份，重新安排住所和工作单位；\n（六）其他必要的保护措施。"⟩
     methods := [.literal]
     conclusion := "第61条规定六项证人举报人保护措施，且第62条对第（三）（四）项与第（五）项分别设置公安机关专属执行与国务院公安部门专属批准组织实施的权限门槛。"
     scopeNote := "第（六）项为开放兜底措施。" },
   [.withholdPersonalInfo, .concealAppearanceOrVoiceInCourt, .banSpecificPersonContact,
    .dedicatedPersonalAndHomeProtection, .changeIdentityRelocate, .otherNecessaryProtection]⟩

@[legal_model] def witnessProtectionMeasuresMapping :
    LegalModel.EnumerationMapping witnessProtectionMeasures :=
  { entries := [
      ("不公开真实姓名、住址和工作单位等个人信息", [.withholdPersonalInfo]),
      ("不暴露外貌、真实声音", [.concealAppearanceOrVoiceInCourt]),
      ("禁止特定的人接触被保护人员", [.banSpecificPersonContact]),
      ("对人身和住宅采取专门性保护措施", [.dedicatedPersonalAndHomeProtection]),
      ("变更被保护人员的身份，重新安排住所和工作单位", [.changeIdentityRelocate]),
      ("其他必要的保护措施", [.otherNecessaryProtection])] }

@[legal_model] def witnessProtectionMeasureConcepts :
    LegalModel (WitnessProtectionMeasure → List Action) :=
  ⟨{ source := witnessProtectionMeasures.reading.source
     methods := [.literal]
     conclusion := "六项证人保护措施均以保护被保护人及近亲属人身安全为核心，其中第（三）项兼含限制特定人接触。"
     scopeNote := "具体执行与审批权限由第62条分级模型限定。" },
   fun
   | .banSpecificPersonContact => [.protect, .constrain]
   | _ => [.protect]⟩

@[legal_model] structure ProtectionAndSafeguardFact where
  orgMaterialAndForceReady : FactStatus
  budgetIncludedByTier : FactStatus
  protectedSubjectAtRisk : FactStatus
  measure : WitnessProtectionMeasure
  executedByPolice : FactStatus
  approvedAndOrganizedByMps : FactStatus
  relevantUnitAndPersonCooperated : FactStatus
  cooperatingOffenderKeyRole : FactStatus
  officerOrRelativeNeedsProtection : FactStatus
  injuredOrDeceasedInDutyOrAssist : FactStatus
  statutoryBenefitsGranted : FactStatus

@[legal_model] def art58InstitutionalGuarantee : LegalModel (ProtectionAndSafeguardFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 58, "1"⟩,
        "国家为反有组织犯罪工作提供必要的组织保障、制度保障和物质保障。"⟩
     methods := [.literal]
     conclusion := "国家为反有组织犯罪工作提供必要组织、制度与物质保障。"
     scopeNote := "制度性保障评价。"
     externalFacts := ["组织、制度与物质保障落实事实。"] },
   fun f => f.orgMaterialAndForceReady⟩

@[legal_model] def art59SpecializedForce : LegalModel (ProtectionAndSafeguardFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 59, "1"⟩,
        "公安机关和有关部门应当依照职责，建立健全反有组织犯罪专业力量，加强人才队伍建设和专业训练，提升反有组织犯罪工作能力。"⟩
     methods := [.literal]
     conclusion := "公安机关和有关部门须依法建立健全专业力量、加强人才队伍建设与专业训练。"
     scopeNote := "制度性履职评价。"
     externalFacts := ["专业力量建设与训练落实事实。"] },
   fun f => f.orgMaterialAndForceReady⟩

@[legal_model] def art60FiscalBudgetGuarantee : LegalModel (ProtectionAndSafeguardFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 60, "1"⟩,
        "国务院和县级以上地方各级人民政府应当按照事权划分，将反有组织犯罪工作经费列入本级财政预算。"⟩
     methods := [.literal]
     conclusion := "国务院和县级以上地方各级人民政府按事权划分将反有组织犯罪工作经费列入本级财政预算。"
     scopeNote := "经费分级保障核验。"
     externalFacts := ["按事权划分列入本级财政预算事实。"] },
   fun f => f.budgetIncludedByTier⟩

@[legal_model] def art61WitnessProtectionTrigger : LegalModel (ProtectionAndSafeguardFact → FactStatus) :=
  ⟨{ source := witnessProtectionMeasures.reading.source
     methods := [.literal]
     conclusion := "举报控告制止作证致本人或近亲属人身安全面临危险时，公检法三机关应依法采取一项或多项列明保护措施。"
     scopeNote := "具体执行与审批权限见第62条。"
     externalFacts := ["面临人身安全危险事实及所选保护措施属于六项法定范围。"] },
   fun f => inScope f.protectedSubjectAtRisk (.ofBool (decide (f.measure ∈ witnessProtectionMeasures.expected)))⟩

@[legal_model] def art62ProtectionCompetence : LegalModel (ProtectionAndSafeguardFact → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 62, "1"⟩,
        "采取本法第六十一条第三项、第四项规定的保护措施，由公安机关执行。根据本法第六十一条第五项规定，变更被保护人员身份的，由国务院公安部门批准和组织实施。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 62, "2"⟩,
        "公安机关、人民检察院、人民法院依法采取保护措施，有关单位和个人应当配合。"⟩,
        .relatedProvision, "第62条第2款有关单位个人配合义务。"⟩]
     conclusion := "第一项核对保护措施执行审批权限合规（第3/4项公安机关专属执行，第5项变更身份国务院公安部门专属批准组织实施）；第二项核对有关单位个人配合义务。"
     scopeNote := "地方公安、检察或法院未经国务院公安部门批准不得擅自实施变更身份措施。"
     externalFacts := ["受保护资格、所选措施、公安执行、国务院公安部门批准组织实施及有关单位个人配合。"] },
   fun f =>
     let eligibleTarget := f.protectedSubjectAtRisk.or (f.cooperatingOffenderKeyRole.or f.officerOrRelativeNeedsProtection)
     let competenceOk := match f.measure with
       | .banSpecificPersonContact | .dedicatedPersonalAndHomeProtection => f.executedByPolice
       | .changeIdentityRelocate => f.approvedAndOrganizedByMps
       | .withholdPersonalInfo | .concealAppearanceOrVoiceInCourt | .otherNecessaryProtection => .established
     let measureOk := inScope eligibleTarget competenceOk
     (measureOk, inScope measureOk f.relevantUnitAndPersonCooperated)⟩

@[legal_model] def art63CooperatingOffenderProtection : LegalModel (ProtectionAndSafeguardFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 63, "1"⟩,
        "实施有组织犯罪的人员配合侦查、起诉、审判等工作，对侦破案件或者查明案件事实起到重要作用的，可以参照证人保护的规定执行。"⟩
     methods := [.literal]
     conclusion := "实施有组织犯罪的人员配合侦审且对侦破或查明事实起重要作用时，可参照证人保护规定执行。"
     scopeNote := "须同样遵守第62条执行与审批权限。"
     externalFacts := ["配合侦审并起重要作用事实。"] },
   fun f => f.cooperatingOffenderKeyRole⟩

@[legal_model] def art64OfficerProtection : LegalModel (ProtectionAndSafeguardFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 64, "1"⟩,
        "对办理有组织犯罪案件的执法、司法工作人员及其近亲属，可以采取人身保护、禁止特定的人接触等保护措施。"⟩
     methods := [.literal]
     conclusion := "办理有组织犯罪案件的执法司法工作人员及其近亲属可依法获得人身保护与禁止接触保护。"
     scopeNote := "包含执法司法工作人员及其近亲属。"
     externalFacts := ["执法司法人员及其近亲属保护需要事实。"] },
   fun f => f.officerOrRelativeNeedsProtection⟩

@[legal_model] def art65InjuryDeathBenefits : LegalModel (ProtectionAndSafeguardFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 65, "1"⟩,
        "对因履行反有组织犯罪工作职责或者协助、配合有关部门开展反有组织犯罪工作导致伤残或者死亡的人员，按照国家有关规定给予相应的待遇。"⟩
     methods := [.literal]
     conclusion := "因履职或协助配合反有组织犯罪工作导致伤残或死亡的人员，依国家有关规定给予相应待遇。"
     scopeNote := "未核实伤残死亡事实时返回未决。"
     externalFacts := ["因履职或协助致伤残死亡及依法给予相应待遇事实。"] },
   fun f => inScope f.injuredOrDeceasedInDutyOrAssist f.statutoryBenefitsGranted⟩

theorem art58_guarantee_iff (f : ProtectionAndSafeguardFact) :
    art58InstitutionalGuarantee.expected f = f.orgMaterialAndForceReady := rfl

theorem art59_specialized_force_iff (f : ProtectionAndSafeguardFact) :
    art59SpecializedForce.expected f = f.orgMaterialAndForceReady := rfl

theorem art60_fiscal_budget_iff (f : ProtectionAndSafeguardFact) :
    art60FiscalBudgetGuarantee.expected f = f.budgetIncludedByTier := rfl

theorem art61_witness_protection_iff (f : ProtectionAndSafeguardFact) :
    art61WitnessProtectionTrigger.expected f = .established ↔ f.protectedSubjectAtRisk = .established := by
  have hm : FactStatus.ofBool (decide (f.measure ∈ witnessProtectionMeasures.expected)) = .established := by
    cases f.measure <;> decide
  simp only [art61WitnessProtectionTrigger, hm, inScope]; cases f.protectedSubjectAtRisk <;> simp

theorem art62_identity_change_requires_mps (f : ProtectionAndSafeguardFact)
    (hRisk : f.protectedSubjectAtRisk = .established)
    (hM : f.measure = .changeIdentityRelocate) (hNoMps : f.approvedAndOrganizedByMps = .negated) :
    (art62ProtectionCompetence.expected f).1 = .negated := by
  simp [art62ProtectionCompetence, hRisk, hM, hNoMps, FactStatus.or, inScope]

theorem art62_contact_ban_requires_police_execution (f : ProtectionAndSafeguardFact)
    (hRisk : f.protectedSubjectAtRisk = .established)
    (hM : f.measure = .banSpecificPersonContact) (hNoPolice : f.executedByPolice = .negated) :
    (art62ProtectionCompetence.expected f).1 = .negated := by
  simp [art62ProtectionCompetence, hRisk, hM, hNoPolice, FactStatus.or, inScope]

theorem art63_cooperating_offender_iff (f : ProtectionAndSafeguardFact) :
    art63CooperatingOffenderProtection.expected f = f.cooperatingOffenderKeyRole := rfl

theorem art64_officer_protection_iff (f : ProtectionAndSafeguardFact) :
    art64OfficerProtection.expected f = f.officerOrRelativeNeedsProtection := rfl

theorem art65_benefits_iff (f : ProtectionAndSafeguardFact) :
    art65InjuryDeathBenefits.expected f = .established ↔
      f.injuredOrDeceasedInDutyOrAssist = .established ∧ f.statutoryBenefitsGranted = .established := by
  simp only [art65InjuryDeathBenefits, inScope]; cases f.injuredOrDeceasedInDutyOrAssist <;> simp

/-! ## 三、第八章 法律责任与第九章 附则（第66至70、72至77条） -/

/-- 第66至68条：境内外刑事追责、涉未成年人从重追究刑责及从业禁止并通报行业主管部门。 -/
@[legal_model] def art66CriminalAccountability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 66, "1"⟩,
        "组织、领导、参加黑社会性质组织，国家机关工作人员包庇、纵容黑社会性质组织，以及黑社会性质组织、恶势力组织实施犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 66, "2"⟩,
        "境外的黑社会组织的人员到中华人民共和国境内发展组织成员、实施犯罪，以及在境外对中华人民共和国国家或者公民犯罪的，依法追究刑事责任。"⟩,
        .relatedProvision, "第66条第2款境外黑社会组织人员刑事追责。"⟩]
     conclusion := "境内黑社会性质组织/恶势力组织犯罪或境外黑社会组织人员满足第2款情形的，依法追究刑事责任。"
     scopeNote := "具体罪名与法定刑依刑法核定。"
     externalFacts := ["第1款境内有组织犯罪事实、第2款境外黑社会组织人员犯罪事实。"] },
   fun domesticCrime overseasTriadCrime => domesticCrime.or overseasTriadCrime⟩

@[legal_model] def art67MinorAggravatedCriminalLiability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 67, "1"⟩,
        "发展未成年人参加黑社会性质组织、境外的黑社会组织，教唆、诱骗未成年人实施有组织犯罪，或者实施有组织犯罪侵害未成年人合法权益的，依法从重追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "涉及发展、教唆诱骗未成年人参加实施有组织犯罪或侵害未成年人合法权益的，依法从重追究刑事责任。"
     scopeNote := "尚不构成犯罪的行政从重见第69条第2款。"
     externalFacts := ["构成有组织犯罪、存在第67条涉未成年人法定情形。"] },
   fun crimeCommitted involvesMinor => crimeCommitted.and involvesMinor⟩

@[legal_model] def art68OccupationalBanAndNotice :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 68, "1"⟩,
        "对有组织犯罪的罪犯，人民法院可以依照《中华人民共和国刑法》有关从业禁止的规定，禁止其从事相关职业，并通报相关行业主管部门。"⟩
     methods := [.literal]
     conclusion := "人民法院对有组织犯罪罪犯宣告从业禁止的，须同时通报相关行业主管部门。"
     scopeNote := "从业禁止期限与起算点转致刑法第37条之一。"
     externalFacts := ["有组织犯罪罪犯身份、法院宣告从业禁止、已通报相关行业主管部门。"] },
   fun isConvict courtBanned notifiedRegulator => inScope (isConvict.and courtBanned) notifiedRegulator⟩

theorem art66_criminal_accountability_iff (a b : FactStatus) :
    art66CriminalAccountability.expected a b = .established ↔ a = .established ∨ b = .established := by
  simp [art66CriminalAccountability, either]

theorem art67_minor_aggravation_iff (a b : FactStatus) :
    art67MinorAggravatedCriminalLiability.expected a b = .established ↔
      a = .established ∧ b = .established := by
  simp [art67MinorAggravatedCriminalLiability, FactStatus.and_eq_established_iff]

theorem art68_occupational_ban_notice_iff (a b c : FactStatus) :
    art68OccupationalBanAndNotice.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  simp only [art68OccupationalBanAndNotice, inScope]
  cases a <;> cases b <;> simp [FactStatus.and]

/-- 第69条第1款：五项尚不构成犯罪的行政处罚违法行为类别。 -/
@[legal_model, legal_non_action] inductive Art69Offense where
  | joinOverseasTriad
  | activelyJoinEvilForce
  | instigateLureOrBlockExit
  | provideFundsPremisesSupport
  | obstructReportingOrRefuseEvidence
  deriving DecidableEq

@[legal_model] def art69Offenses : LegalModel (List Art69Offense) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 69, "1"⟩,
        "有下列情形之一，尚不构成犯罪的，由公安机关处五日以上十日以下拘留，可以并处一万元以下罚款；情节较重的，处十日以上十五日以下拘留，并处一万元以上三万元以下罚款；有违法所得的，除依法应当返还被害人的以外，应当予以没收：\n（一）参加境外的黑社会组织的；\n（二）积极参加恶势力组织的；\n（三）教唆、诱骗他人参加有组织犯罪组织，或者阻止他人退出有组织犯罪组织的；\n（四）为有组织犯罪活动提供资金、场所等支持、协助、便利的；\n（五）阻止他人检举揭发有组织犯罪、提供有组织犯罪证据，或者明知他人有有组织犯罪行为，在司法机关向其调查有关情况、收集有关证据时拒绝提供的。"⟩
     methods := [.literal]
     conclusion := "第69条第1款列明五项非罪违法情形，区分一般档（5–10 日拘留，可以并处 1 万元以下罚款）与情节较重档（10–15 日拘留，并处 1–3 万元罚款），并确立被害人返还优先于没收的违法所得处置顺序。"
     scopeNote := "第（二）项限“积极参加恶势力组织”；第（五）项使用“司法机关”表述，详见下方解释分歧模型。" },
   [.joinOverseasTriad, .activelyJoinEvilForce, .instigateLureOrBlockExit,
    .provideFundsPremisesSupport, .obstructReportingOrRefuseEvidence]⟩

@[legal_model] def art69OffensesMapping : LegalModel.EnumerationMapping art69Offenses :=
  { entries := [
      ("参加境外的黑社会组织", [.joinOverseasTriad]),
      ("积极参加恶势力组织", [.activelyJoinEvilForce]),
      ("教唆、诱骗他人参加有组织犯罪组织", [.instigateLureOrBlockExit]),
      ("为有组织犯罪活动提供资金、场所等支持、协助、便利", [.provideFundsPremisesSupport]),
      ("阻止他人检举揭发有组织犯罪", [.obstructReportingOrRefuseEvidence])] }

/-- 第69条第1款处罚幅度合法性模型（精确整数“分”，拘留为整日）：
- 一般情节（`aggravated = false`）：`5 ≤ detention ≤ 10` 且 `fine ≤ 1_000_000`（`0` 分合法，因“可以并处”）；
- 情节较重（`aggravated = true`）：`10 ≤ detention ≤ 15` 且 `1_000_000 ≤ fine ≤ 3_000_000`（`0` 分非法，因“并处一万元以上三万元以下罚款”）。 -/
@[legal_model] def art69PenaltyValid :
    LegalModel (Art69Offense → FactStatus → FactStatus → Bool → Nat → Nat → FactStatus) :=
  ⟨{ source := art69Offenses.reading.source
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 69, "2"⟩,
        "教唆、诱骗未成年人参加有组织犯罪组织或者阻止未成年人退出有组织犯罪组织，尚不构成犯罪的，依照前款规定从重处罚。"⟩,
        .relatedProvision, "第69条第2款涉未成年人教唆诱骗阻止退出的从重处罚规则。"⟩]
     conclusion := "一般情节档拘留 [5, 10] 日且可选并处罚款 [0, 1000000] 分；情节较重档拘留 [10, 15] 日且必须并处罚款 [1000000, 3000000] 分。"
     scopeNote := "10 日与 1000000 分（1 万元）为两档交界点，两档均含本数。"
     externalFacts := ["行为类别、行为成立、尚不构成犯罪、是否情节较重、拟处拘留日数与罚款额（分）。"] },
   fun off actProven notCrime aggravated detentionDays fineFen =>
     let boundsOk :=
       if !aggravated then decide (5 ≤ detentionDays ∧ detentionDays ≤ 10 ∧ fineFen ≤ 1_000_000)
       else decide (10 ≤ detentionDays ∧ detentionDays ≤ 15 ∧ 1_000_000 ≤ fineFen ∧ fineFen ≤ 3_000_000)
     inScope (FactStatus.all [.ofBool (decide (off ∈ art69Offenses.expected)), actProven, notCrime])
       (.ofBool boundsOk)⟩

/-- 第69条违法所得被害人返还优先于没收精确算术模型（单位：分）。 -/
@[legal_model] def art69ConfiscableAfterVictimRestitution :
    LegalModel (Nat → Nat → Option Nat) :=
  ⟨{ source := art69Offenses.reading.source
     methods := [.literal]
     conclusion := "违法所得须先扣除依法应当返还被害人的部分，余额方予没收；若申报返还额大于违法所得总额（数据矛盾），fail-closed 返回 none。"
     scopeNote := "被害人返还份额严格优先于国库没收。"
     externalFacts := ["经核定的违法所得总额（分）及依法应当返还被害人的金额（分）。"] },
   fun illegalGainFen victimRestitutionFen =>
     if victimRestitutionFen ≤ illegalGainFen then some (illegalGainFen - victimRestitutionFen)
     else none⟩

/-- 第69条第（五）项“司法机关”涵盖范围的两种法学解释：
- `narrowCourtProcuratorateOnly`：严格按宪法与刑事诉讼法术语，仅指人民法院、人民检察院；
- `broadIncludesPublicSecurity`：广义包含在反有组织犯罪第26条下核查线索的公安机关。 -/
@[legal_model, legal_non_action] inductive JudicialOrganReading where
  | narrowCourtProcuratorateOnly
  | broadIncludesPublicSecurity
  deriving DecidableEq

@[legal_model] def judicialOrganReadings : LegalModel (List JudicialOrganReading) :=
  ⟨{ source := art69Offenses.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 26, "1"⟩,
        "公安机关核查有组织犯罪线索，可以按照国家有关规定采取调查措施。公安机关向有关单位和个人收集、调取相关信息和材料的，有关单位和个人应当如实提供。"⟩,
        .relatedProvision, "第26条赋予公安机关核查线索时收集调取材料权及有关单位个人如实提供义务。"⟩]
     conclusion := "第69条第（五）项中“司法机关”在狭义读法下不含第26条核查线索的公安机关，在广义读法下包含公安机关，列明供法学复核。"
     scopeNote := "列出竞争解释不代表认定某一种为有权解释。" },
   [.narrowCourtProcuratorateOnly, .broadIncludesPublicSecurity]⟩

@[legal_model] def judicialOrganReadingsMapping :
    LegalModel.EnumerationMapping judicialOrganReadings :=
  { entries := [("司法机关", [.narrowCourtProcuratorateOnly, .broadIncludesPublicSecurity])] }

@[legal_model] def art69Item5AppliesToPoliceClueInquiry :
    LegalModel (JudicialOrganReading → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art69Offenses.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨judicialOrganReadings.reading.source, .relatedProvision, "两种“司法机关”术语解释边界。"⟩]
     conclusion := "面对公安机关依第26条核查线索收集证据时明知而拒绝提供：狭义读法下不落入第69条第（五）项，广义读法下落入。"
     scopeNote := "若调查机关本身系人民检察院或人民法院，则两读法一致肯定适用。"
     externalFacts := ["明知他人有有组织犯罪行为、在公安机关依第26条核查线索收集证据时拒绝提供。"] },
   fun reading knowsCrime refusedPoliceInquiry =>
     match reading with
     | .narrowCourtProcuratorateOnly => .negated
     | .broadIncludesPublicSecurity => knowsCrime.and refusedPoliceInquiry⟩

/-- 第69条两档交界、强制并处罚款切换、被害人返还优先与“司法机关”解释分歧定理：
1. 10 日拘留与 1 万元罚款同时满足一般档与较重档；0 元罚款在一般档合法，在较重档违法（999,999 分亦违法）；
2. 违法所得返还被害人后余额与返还额之和守恒，超额返还申报返回 `none`；
3. 面对公安机关第26条核查拒绝提供证据，狭义与广义“司法机关”读法得出相反结论。 -/
theorem art69_tiers_restitution_and_judicial_organ_divergence (gain rest : Nat) (h : rest ≤ gain) :
    art69PenaltyValid.expected .joinOverseasTriad .established .established false 10 1_000_000 = .established ∧
    art69PenaltyValid.expected .joinOverseasTriad .established .established true 10 1_000_000 = .established ∧
    art69PenaltyValid.expected .joinOverseasTriad .established .established false 5 0 = .established ∧
    art69PenaltyValid.expected .joinOverseasTriad .established .established true 10 0 = .negated ∧
    art69PenaltyValid.expected .joinOverseasTriad .established .established true 10 999_999 = .negated ∧
    art69ConfiscableAfterVictimRestitution.expected gain rest = some (gain - rest) ∧
    rest + (gain - rest) = gain ∧
    art69ConfiscableAfterVictimRestitution.expected gain (gain + 1) = none ∧
    art69Item5AppliesToPoliceClueInquiry.expected .narrowCourtProcuratorateOnly .established .established = .negated ∧
    art69Item5AppliesToPoliceClueInquiry.expected .broadIncludesPublicSecurity .established .established = .established := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by omega, ?_, by decide, by decide⟩
  · simp [art69ConfiscableAfterVictimRestitution, h]
  · simp [art69ConfiscableAfterVictimRestitution]

/-- 第70条（衔接第19条五年自然年报告期）：不按决定如实报告的两阶段处罚模型。
使用 `CnLaw.Kernel.TimePeriod` 精确核对自刑罚执行完毕之日起不超过 5 个自然年的报告期限（含闰日收束）。 -/
@[legal_model] def art70ReportingViolationPenalty :
    LegalModel (Ymd → Ymd → FactStatus → FactStatus → Nat → Nat →
      TimeOutcome Ymd × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 70, "1"⟩,
        "违反本法第十九条规定，不按照公安机关的决定如实报告个人财产及日常活动的，由公安机关给予警告，并责令改正；拒不改正的，处五日以上十日以下拘留，并处三万元以下罚款。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 19, "1"⟩,
        "对因组织、领导黑社会性质组织被判处刑罚的人员，设区的市级以上公安机关可以决定其自刑罚执行完毕之日起，按照国家有关规定向公安机关报告个人财产及日常活动。报告期限不超过五年。"⟩,
        .relatedProvision, "第19条确定自刑罚执行完毕之日起不超过五年的自然年报告上限。"⟩]
     conclusion := "在五年法定自然年上限内不按决定如实报告的，第一阶段处警告并责令改正；拒不改正的，处 [5, 10] 日拘留并处 [0, 3000000] 分罚款（注意条文“并处三万元以下罚款”未设定正数下限，区别于第69条较重档一万元下限）。"
     scopeNote := "超过 5 年自然年上限后的日期不再受第19条报告义务约束；管辖依《公安机关反有组织犯罪工作规定》第73条归接受报告的公安机关。"
     externalFacts := ["刑罚执行完毕日期、涉嫌违规日期、未按决定如实报告事实、拒不改正事实、拟处拘留日数与罚款额（分）。"] },
   fun completionDate breachDate failedTruthfulReport refusedCorrection detentionDays fineFen =>
     let maxEnd := computePeriodEnd completionDate (.years 5) .excludeStartDay .noRollover (fun _ => .workday)
     let withinFiveYears := match maxEnd with
       | .unknown _ => .undetermined
       | .determined endDay =>
         if !breachDate.valid then .undetermined
         else .ofBool (Ymd.le completionDate breachDate && Ymd.le breachDate endDay)
     let stage1WarnOrder := inScope withinFiveYears failedTruthfulReport
     let stage2Valid := inScope (FactStatus.all [withinFiveYears, failedTruthfulReport, refusedCorrection])
       (.ofBool (decide (5 ≤ detentionDays ∧ detentionDays ≤ 10 ∧ fineFen ≤ 3_000_000)))
     (maxEnd, stage1WarnOrder, stage2Valid)⟩

/-- 第70条 × 第19条五年自然年闰日边界与二阶段罚则边界定理。 -/
theorem art70_five_year_calendar_and_refusal_bounds :
    (art70ReportingViolationPenalty.expected ⟨2024, 2, 29⟩ ⟨2029, 2, 28⟩ .established .established 5 3_000_000) =
      (.determined ⟨2029, 2, 28⟩, .established, .established) ∧
    (art70ReportingViolationPenalty.expected ⟨2024, 2, 29⟩ ⟨2029, 3, 1⟩ .established .established 5 3_000_000).2.2 =
      .undetermined ∧
    (art70ReportingViolationPenalty.expected ⟨2024, 2, 29⟩ ⟨2029, 2, 28⟩ .established .established 4 100_000).2.2 =
      .negated ∧
    (art70ReportingViolationPenalty.expected ⟨2024, 2, 29⟩ ⟨2029, 2, 28⟩ .established .established 10 3_000_001).2.2 =
      .negated := by
  decide

/-- 第70条三分量全称等式：对任意刑满日期、违规日期、报告与拒改状态、拘留日数及罚款额精确锁定五年自然年届满日、第一阶段警告责改与第二阶段拘留罚款合法性。 -/
theorem art70_reporting_violation_penalty_eq (completionDate breachDate : Ymd)
    (failedTruthfulReport refusedCorrection : FactStatus) (detentionDays fineFen : Nat) :
    let maxEnd := computePeriodEnd completionDate (.years 5) .excludeStartDay .noRollover (fun _ => .workday)
    let withinFiveYears := match maxEnd with
      | .unknown _ => .undetermined
      | .determined endDay =>
        if !breachDate.valid then .undetermined
        else .ofBool (Ymd.le completionDate breachDate && Ymd.le breachDate endDay)
    art70ReportingViolationPenalty.expected completionDate breachDate
        failedTruthfulReport refusedCorrection detentionDays fineFen =
      (maxEnd,
       inScope withinFiveYears failedTruthfulReport,
       inScope (FactStatus.all [withinFiveYears, failedTruthfulReport, refusedCorrection])
         (.ofBool (decide (5 ≤ detentionDays ∧ detentionDays ≤ 10 ∧ fineFen ≤ 3_000_000)))) := rfl

/-- 第72至75条：电信互联网违约转致、国家机关失职滥权、保密违约与国家工作人员第50/52条追责。 -/
@[legal_model] structure InstitutionalLiabilityFact where
  ispBreachedTechSupportOrDisposal : FactStatus
  refusedCorrectionOrSerious : FactStatus
  organDerelictionOrAbuse : FactStatus
  organSeriousCircumstances : FactStatus
  organConstitutesCrime : FactStatus
  leakedProtectedSecretOrPrivacy : FactStatus
  officialViolatedArt50Or52 : FactStatus
  officialConstitutesCrime : FactStatus

@[legal_model] def art72IspRefusalLiability : LegalModel (InstitutionalLiabilityFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 72, "1"⟩,
        "电信业务经营者、互联网服务提供者有下列情形之一的，由有关主管部门责令改正；拒不改正或者情节严重的，由有关主管部门依照《中华人民共和国网络安全法》的有关规定给予处罚：\n（一）拒不为侦查有组织犯罪提供技术支持和协助的；\n（二）不按照主管部门的要求对含有宣扬、诱导有组织犯罪内容的信息停止传输、采取消除等处置措施、保存相关记录的。"⟩
     methods := [.literal]
     conclusion := "电信业务经营者、互联网服务提供者违反两项协助或处置义务且拒不改正或情节严重的，转致网络安全法处罚。"
     scopeNote := "初犯未拒改且情节非严重时先由主管部门责令改正。"
     externalFacts := ["存在第72条两项违约情形之一、拒不改正或情节严重。"] },
   fun f => f.ispBreachedTechSupportOrDisposal.and f.refusedCorrectionOrSerious⟩

@[legal_model] def art73OrganDerelictionLiability : LegalModel (InstitutionalLiabilityFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 73, "1"⟩,
        "有关国家机关、行业主管部门拒不履行或者拖延履行反有组织犯罪法定职责，或者拒不配合反有组织犯罪调查取证，或者在其他工作中滥用反有组织犯罪工作有关措施的，由其上级机关责令改正；情节严重的，对负有责任的领导人员和直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "国家机关或行业主管部门失职拖延、拒不配合取证或滥用措施且情节严重的，对负责领导与直接责任人员依法处分。"
     scopeNote := "未达情节严重时由上级机关责令改正；构成犯罪的依法追究刑事责任。"
     externalFacts := ["机关失职拖延拒不配合或滥用措施、情节严重。"] },
   fun f => f.organDerelictionOrAbuse.and f.organSeriousCircumstances⟩

@[legal_model] def art74ConfidentialityBreach : LegalModel (InstitutionalLiabilityFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 74, "1"⟩,
        "有关部门和单位、个人应当对在反有组织犯罪工作过程中知悉的国家秘密、商业秘密和个人隐私予以保密。违反规定泄露国家秘密、商业秘密和个人隐私的，依法追究法律责任。"⟩
     methods := [.literal]
     conclusion := "违反规定泄露工作过程中知悉的国家秘密、商业秘密或个人隐私的，依法追究法律责任。"
     scopeNote := "覆盖有关部门、单位与个人三类主体。"
     externalFacts := ["违反规定泄露国家秘密、商业秘密或个人隐私事实。"] },
   fun f => f.leakedProtectedSecretOrPrivacy⟩

@[legal_model] def art75OfficialSanctionLink : LegalModel (InstitutionalLiabilityFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 75, "1"⟩,
        "国家工作人员有本法第五十条、第五十二条规定的行为，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予处分。"⟩
     methods := [.literal]
     conclusion := "国家工作人员有第50条、第52条行为尚不构成犯罪的，依法给予处分；构成犯罪的依法追究刑事责任。"
     scopeNote := "此项输出刻画尚不构成犯罪时的依法处分触发。"
     externalFacts := ["国家工作人员有第50或第52条行为、是否构成犯罪。"] },
   fun f => f.officialViolatedArt50Or52.and f.officialConstitutesCrime.not⟩

/-- 第76条：行政复议或行政诉讼自由选择（与《反间谍法》第68条复议前置对照）。 -/
@[legal_model] def art76DirectLitigationOrReview :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 76, "1"⟩,
        "有关单位和个人对依照本法作出的行政处罚和行政强制措施决定不服的，可以依法申请行政复议或者提起行政诉讼。"⟩
     methods := [.literal]
     conclusion := "对依照本法作出的行政处罚或行政强制措施决定不服的，当事人享有申请行政复议或直接提起行政诉讼的自由选择权，不设复议前置。"
     scopeNote := "第一项为可申请行政复议，第二项为未经复议亦可直接提起行政诉讼。"
     externalFacts := ["对本法下行政处罚或行政强制措施决定不服、是否先申请过行政复议。"] },
   fun dissatisfied _priorReviewDone => (dissatisfied, dissatisfied)⟩

/-- 第77条：施行日期（2022-05-01）。 -/
@[legal_model] def art77EffectiveDateInForce : LegalModel (Ymd → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 77, "1"⟩,
        "本法自2022年5月1日起施行。"⟩
     methods := [.literal]
     conclusion := "《中华人民共和国反有组织犯罪法》自 2022-05-01（含当日）起施行；无效公历日期返回未决。"
     scopeNote := "仅核对文本施行日边界，不判定个案溯及力。"
     externalFacts := ["待核对的有效公历日期。"] },
   fun d =>
     if !d.valid then .undetermined
     else .ofBool (Ymd.le ⟨2022, 5, 1⟩ d)⟩

theorem art72_isp_refusal_iff (f : InstitutionalLiabilityFact) :
    art72IspRefusalLiability.expected f = .established ↔
      f.ispBreachedTechSupportOrDisposal = .established ∧ f.refusedCorrectionOrSerious = .established := by
  simp [art72IspRefusalLiability, FactStatus.and_eq_established_iff]

theorem art73_organ_dereliction_iff (f : InstitutionalLiabilityFact) :
    art73OrganDerelictionLiability.expected f = .established ↔
      f.organDerelictionOrAbuse = .established ∧ f.organSeriousCircumstances = .established := by
  simp [art73OrganDerelictionLiability, FactStatus.and_eq_established_iff]

theorem art74_confidentiality_iff (f : InstitutionalLiabilityFact) :
    art74ConfidentialityBreach.expected f = f.leakedProtectedSecretOrPrivacy := rfl

theorem art75_official_sanction_iff (f : InstitutionalLiabilityFact) :
    art75OfficialSanctionLink.expected f = .established ↔
      f.officialViolatedArt50Or52 = .established ∧ f.officialConstitutesCrime = .negated := by
  simp [art75OfficialSanctionLink, FactStatus.and_eq_established_iff, negative]

/-- 跨法救济程序对比定理（《反有组织犯罪法》第76条 vs 《反间谍法》第68条）：
对同一行政处罚决定不服且未经行政复议时，《反有组织犯罪法》第76条允许直接提起行政诉讼，
而《反间谍法》第68条因实行复议前置严格否定直接起诉。 -/
theorem art76_vs_counterespionage_art68_remedy_contrast :
    (art76DirectLitigationOrReview.expected .established .negated).2 = .established ∧
    (art68ReviewAndLitigation.expected .adminPenalty ⟨2025, 1, 1⟩ none .established).2.2 = .negated := by
  decide

theorem art77_effective_date_boundaries :
    art77EffectiveDateInForce.expected ⟨2022, 4, 30⟩ = .negated ∧
    art77EffectiveDateInForce.expected ⟨2022, 5, 1⟩ = .established ∧
    art77EffectiveDateInForce.expected ⟨2022, 2, 29⟩ = .undetermined := by
  decide

-- 回归检验：核对第50至77条全部27个主法源定位无错位
example :
    [officialInvolvementKinds.reading.source, art51OfficialClueTransfer.reading.source,
     caseOfficialProhibitions.reading.source, art53AntiMaliciousComplaint.reading.source,
     art54TreatyOrReciprocity.reading.source, art55BorderPoliceMechanism.reading.source,
     art56MlaAndExtradition.reading.source, art57IntlEvidenceAdmissibility.reading.source,
     art58InstitutionalGuarantee.reading.source, art59SpecializedForce.reading.source,
     art60FiscalBudgetGuarantee.reading.source, witnessProtectionMeasures.reading.source,
     art62ProtectionCompetence.reading.source, art63CooperatingOffenderProtection.reading.source,
     art64OfficerProtection.reading.source, art65InjuryDeathBenefits.reading.source,
     art66CriminalAccountability.reading.source, art67MinorAggravatedCriminalLiability.reading.source,
     art68OccupationalBanAndNotice.reading.source, art69Offenses.reading.source,
     art70ReportingViolationPenalty.reading.source, art72IspRefusalLiability.reading.source,
     art73OrganDerelictionLiability.reading.source, art74ConfidentialityBreach.reading.source,
     art75OfficialSanctionLink.reading.source, art76DirectLitigationOrReview.reading.source,
     art77EffectiveDateInForce.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(50, "1"), (51, "1"), (52, "1"), (53, "2"), (54, "1"), (55, "2"), (56, "1"), (57, "1"),
     (58, "1"), (59, "1"), (60, "1"), (61, "1"), (62, "1"), (63, "1"), (64, "1"), (65, "1"),
     (66, "1"), (67, "1"), (68, "1"), (69, "1"), (70, "1"), (72, "1"), (73, "1"), (74, "1"),
     (75, "1"), (76, "1"), (77, "1")] := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art50_official_involvement_tristate_iff (isOff : FactStatus) (k : OfficialInvolvementKind) :
    (isOff ≠ .established →
      art50OfficialInvolvement.expected isOff k = (.undetermined, .undetermined)) ∧
    ((art50OfficialInvolvement.expected .established k).2 = .negated ↔
      k ≠ .organizeLeadParticipate) := by
  constructor
  · intro hne
    cases isOff
    · exact absurd rfl hne
    · rfl
    · rfl
  · cases k <;> decide

theorem art51_official_clue_negated_iff (a b : FactStatus) :
    (art51OfficialClueTransfer.expected a b = .negated ↔ a = .established ∧ b = .negated) ∧
    (a ≠ .established → art51OfficialClueTransfer.expected a b = .undetermined) := by
  constructor
  · cases a <;> simp [art51OfficialClueTransfer, inScope]
  · intro hne
    cases a
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art52_case_official_prohibition_negated_iff (k : CaseOfficialProhibition)
    (a b : FactStatus) :
    (art52CaseOfficialProhibitionCheck.expected a k b = .negated ↔
      a = .established ∧ b = .negated) ∧
    (a ≠ .established → art52CaseOfficialProhibitionCheck.expected a k b = .undetermined) := by
  have hk : FactStatus.ofBool (decide (k ∈ caseOfficialProhibitions.expected)) = .established := by
    cases k <;> decide
  constructor
  · cases a <;> simp [art52CaseOfficialProhibitionCheck, inScope, hk, FactStatus.and]
  · intro hne
    cases a
    · exact absurd rfl hne
    · simp [art52CaseOfficialProhibitionCheck, inScope, FactStatus.and]
    · simp [art52CaseOfficialProhibitionCheck, inScope, hk, FactStatus.and]

theorem art53_malicious_complaint_negated_iff (a b : FactStatus) :
    (art53AntiMaliciousComplaint.expected a b = .negated ↔ a = .established ∧ b = .negated) ∧
    (a ≠ .established → art53AntiMaliciousComplaint.expected a b = .undetermined) := by
  constructor
  · cases a <;> simp [art53AntiMaliciousComplaint, inScope]
  · intro hne
    cases a
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art55_border_mechanism_negated_iff (f : InternationalCoopFact) :
    (art55BorderPoliceMechanism.expected f = .negated ↔
      f.isBorderPoliceMechanism = .established ∧ f.mpsApprovedBorderMechanism = .negated) ∧
    (f.isBorderPoliceMechanism ≠ .established →
      art55BorderPoliceMechanism.expected f = .undetermined) := by
  constructor
  · cases h : f.isBorderPoliceMechanism <;> simp [art55BorderPoliceMechanism, inScope, h]
  · intro hne
    cases h : f.isBorderPoliceMechanism
    · exact absurd h hne
    · simp [art55BorderPoliceMechanism, inScope, h]
    · simp [art55BorderPoliceMechanism, inScope, h]

theorem art57_intl_evidence_exclusion_negated_iff (f : InternationalCoopFact) :
    (art57IntlEvidenceAdmissibility.expected f = .negated ↔
      f.obtainedViaInternationalCoop = .established ∧ f.barredByTreatyOrUndertaking = .established) ∧
    (f.obtainedViaInternationalCoop ≠ .established →
      art57IntlEvidenceAdmissibility.expected f = .undetermined) := by
  constructor
  · cases h : f.obtainedViaInternationalCoop <;>
      simp [art57IntlEvidenceAdmissibility, inScope, h, FactStatus.not_eq_negated_iff]
  · intro hne
    cases h : f.obtainedViaInternationalCoop
    · exact absurd h hne
    · simp [art57IntlEvidenceAdmissibility, inScope, h]
    · simp [art57IntlEvidenceAdmissibility, inScope, h]

theorem art61_witness_protection_tristate_iff (f : ProtectionAndSafeguardFact) :
    (f.protectedSubjectAtRisk ≠ .established →
      art61WitnessProtectionTrigger.expected f = .undetermined) ∧
    (art61WitnessProtectionTrigger.expected f ≠ .negated) := by
  have hm : FactStatus.ofBool (decide (f.measure ∈ witnessProtectionMeasures.expected)) = .established := by
    cases f.measure <;> decide
  constructor
  · intro hne
    cases h : f.protectedSubjectAtRisk
    · exact absurd h hne
    · simp [art61WitnessProtectionTrigger, inScope, h]
    · simp [art61WitnessProtectionTrigger, inScope, h]
  · cases h : f.protectedSubjectAtRisk <;> simp [art61WitnessProtectionTrigger, inScope, h, hm]

theorem art62_protection_competence_tristate_iff (f : ProtectionAndSafeguardFact) :
    ((art62ProtectionCompetence.expected f).1 = .established ↔
      (f.protectedSubjectAtRisk = .established ∨ f.cooperatingOffenderKeyRole = .established ∨
       f.officerOrRelativeNeedsProtection = .established) ∧
      match f.measure with
      | .banSpecificPersonContact | .dedicatedPersonalAndHomeProtection =>
        f.executedByPolice = .established
      | .changeIdentityRelocate => f.approvedAndOrganizedByMps = .established
      | .withholdPersonalInfo | .concealAppearanceOrVoiceInCourt | .otherNecessaryProtection => True) ∧
    ((art62ProtectionCompetence.expected f).1 = .negated ↔
      (f.protectedSubjectAtRisk = .established ∨ f.cooperatingOffenderKeyRole = .established ∨
       f.officerOrRelativeNeedsProtection = .established) ∧
      match f.measure with
      | .banSpecificPersonContact | .dedicatedPersonalAndHomeProtection =>
        f.executedByPolice = .negated
      | .changeIdentityRelocate => f.approvedAndOrganizedByMps = .negated
      | .withholdPersonalInfo | .concealAppearanceOrVoiceInCourt | .otherNecessaryProtection => False) ∧
    ((art62ProtectionCompetence.expected f).2 = .established ↔
      (art62ProtectionCompetence.expected f).1 = .established ∧
      f.relevantUnitAndPersonCooperated = .established) ∧
    ((art62ProtectionCompetence.expected f).2 = .negated ↔
      (art62ProtectionCompetence.expected f).1 = .established ∧
      f.relevantUnitAndPersonCooperated = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases h1 : f.protectedSubjectAtRisk <;> cases h2 : f.cooperatingOffenderKeyRole <;>
    cases h3 : f.officerOrRelativeNeedsProtection <;> cases hm : f.measure <;>
      simp [art62ProtectionCompetence, inScope, h1, h2, h3, hm, FactStatus.or]
  · cases h1 : f.protectedSubjectAtRisk <;> cases h2 : f.cooperatingOffenderKeyRole <;>
    cases h3 : f.officerOrRelativeNeedsProtection <;> cases hm : f.measure <;>
      simp [art62ProtectionCompetence, inScope, h1, h2, h3, hm, FactStatus.or]
  · dsimp [art62ProtectionCompetence]
    generalize h : inScope (f.protectedSubjectAtRisk.or (f.cooperatingOffenderKeyRole.or f.officerOrRelativeNeedsProtection))
      (match f.measure with
       | .banSpecificPersonContact | .dedicatedPersonalAndHomeProtection => f.executedByPolice
       | .changeIdentityRelocate => f.approvedAndOrganizedByMps
       | .withholdPersonalInfo | .concealAppearanceOrVoiceInCourt | .otherNecessaryProtection => .established) = mOk
    cases mOk <;> simp [inScope]
  · dsimp [art62ProtectionCompetence]
    generalize h : inScope (f.protectedSubjectAtRisk.or (f.cooperatingOffenderKeyRole.or f.officerOrRelativeNeedsProtection))
      (match f.measure with
       | .banSpecificPersonContact | .dedicatedPersonalAndHomeProtection => f.executedByPolice
       | .changeIdentityRelocate => f.approvedAndOrganizedByMps
       | .withholdPersonalInfo | .concealAppearanceOrVoiceInCourt | .otherNecessaryProtection => .established) = mOk
    cases mOk <;> simp [inScope]

theorem art65_benefits_negated_iff (f : ProtectionAndSafeguardFact) :
    (art65InjuryDeathBenefits.expected f = .negated ↔
      f.injuredOrDeceasedInDutyOrAssist = .established ∧ f.statutoryBenefitsGranted = .negated) ∧
    (f.injuredOrDeceasedInDutyOrAssist ≠ .established →
      art65InjuryDeathBenefits.expected f = .undetermined) := by
  constructor
  · cases h : f.injuredOrDeceasedInDutyOrAssist <;> simp [art65InjuryDeathBenefits, inScope, h]
  · intro hne
    cases h : f.injuredOrDeceasedInDutyOrAssist
    · exact absurd h hne
    · simp [art65InjuryDeathBenefits, inScope, h]
    · simp [art65InjuryDeathBenefits, inScope, h]

theorem art66_criminal_accountability_negated_iff (a b : FactStatus) :
    art66CriminalAccountability.expected a b = .negated ↔ a = .negated ∧ b = .negated := by
  simp [art66CriminalAccountability, FactStatus.or_eq_negated_iff]

theorem art67_minor_aggravation_negated_iff (a b : FactStatus) :
    art67MinorAggravatedCriminalLiability.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  simp [art67MinorAggravatedCriminalLiability, FactStatus.and_eq_negated_iff]

theorem art68_occupational_ban_notice_negated_iff (a b c : FactStatus) :
    (art68OccupationalBanAndNotice.expected a b c = .negated ↔
      a = .established ∧ b = .established ∧ c = .negated) ∧
    (a ≠ .established ∨ b ≠ .established →
      art68OccupationalBanAndNotice.expected a b c = .undetermined) := by
  constructor
  · cases a <;> cases b <;> simp [art68OccupationalBanAndNotice, inScope, FactStatus.and]
  · intro hne
    cases a <;> cases b <;> simp [art68OccupationalBanAndNotice, inScope, FactStatus.and] at hne ⊢

theorem art69_penalty_valid_tristate_iff (off : Art69Offense) (a nc : FactStatus)
    (agg : Bool) (d fine : Nat) :
    (a ≠ .established ∨ nc ≠ .established →
      art69PenaltyValid.expected off a nc agg d fine = .undetermined) ∧
    (art69PenaltyValid.expected off .established .established agg d fine = .established ↔
      if agg = false then 5 ≤ d ∧ d ≤ 10 ∧ fine ≤ 1_000_000
      else 10 ≤ d ∧ d ≤ 15 ∧ 1_000_000 ≤ fine ∧ fine ≤ 3_000_000) ∧
    (art69PenaltyValid.expected off .established .established agg d fine = .negated ↔
      if agg = false then d < 5 ∨ 10 < d ∨ 1_000_000 < fine
      else d < 10 ∨ 15 < d ∨ fine < 1_000_000 ∨ 3_000_000 < fine) := by
  have hoff : FactStatus.ofBool (decide (off ∈ art69Offenses.expected)) = .established := by
    cases off <;> decide
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    cases a <;> cases nc <;>
      simp [art69PenaltyValid, inScope, hoff, FactStatus.all, FactStatus.and] at hne ⊢
  · cases agg <;>
      simp [art69PenaltyValid, inScope, hoff, FactStatus.all, FactStatus.and,
        FactStatus.ofBool_eq_established_iff]
  · cases agg <;>
      (simp [art69PenaltyValid, inScope, hoff, FactStatus.all, FactStatus.and,
        FactStatus.ofBool_eq_negated_iff]; omega)

theorem art69_item5_police_inquiry_tristate_eq (reading : JudicialOrganReading)
    (k r : FactStatus) :
    art69Item5AppliesToPoliceClueInquiry.expected reading k r =
      match reading with
      | .narrowCourtProcuratorateOnly => .negated
      | .broadIncludesPublicSecurity => k.and r := by
  cases reading <;> rfl

theorem art72_isp_refusal_negated_iff (f : InstitutionalLiabilityFact) :
    art72IspRefusalLiability.expected f = .negated ↔
      f.ispBreachedTechSupportOrDisposal = .negated ∨ f.refusedCorrectionOrSerious = .negated := by
  simp [art72IspRefusalLiability, FactStatus.and_eq_negated_iff]

theorem art73_organ_dereliction_negated_iff (f : InstitutionalLiabilityFact) :
    art73OrganDerelictionLiability.expected f = .negated ↔
      f.organDerelictionOrAbuse = .negated ∨ f.organSeriousCircumstances = .negated := by
  simp [art73OrganDerelictionLiability, FactStatus.and_eq_negated_iff]

theorem art75_official_sanction_negated_iff (f : InstitutionalLiabilityFact) :
    art75OfficialSanctionLink.expected f = .negated ↔
      f.officialViolatedArt50Or52 = .negated ∨ f.officialConstitutesCrime = .established := by
  simp [art75OfficialSanctionLink, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art76_direct_litigation_or_review_eq (d p : FactStatus) :
    art76DirectLitigationOrReview.expected d p = (d, d) := rfl

theorem art77_effective_date_tristate_iff (d : Ymd) :
    (d.valid = false → art77EffectiveDateInForce.expected d = .undetermined) ∧
    (d.valid = true →
      (art77EffectiveDateInForce.expected d = .established ↔ Ymd.le ⟨2022, 5, 1⟩ d = true) ∧
      (art77EffectiveDateInForce.expected d = .negated ↔ Ymd.le ⟨2022, 5, 1⟩ d = false)) := by
  constructor
  · intro hinv
    simp [art77EffectiveDateInForce, hinv]
  · intro hv
    simp [art77EffectiveDateInForce, hv, FactStatus.ofBool_eq_established_iff,
      FactStatus.ofBool_eq_negated_iff]

end CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.OrganizedCrimeOfficialLiabilityAndCooperation
