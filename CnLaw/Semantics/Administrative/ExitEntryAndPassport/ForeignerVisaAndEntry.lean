import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.ExitEntryAndPassport.GeneralAndCitizens

/-!
# 《中华人民共和国出境入境管理法》外国人签证、入境与出境（第15–28条）

2012年6月30日通过，2013年7月1日施行，现行有效（全国法律骨架 `cn_04_058`）。
官方文本核对自国家法律法规数据库与固定镜像 `lexifina/china-law@8cfb75cf/法律/出境入境管理法`。

本模块完整形式化第三章第一节（签证，第15–23条）与第二节（入境出境，第24–28条）共14条：
1. 签证一般申请与例外（第15条）、四类签证划分与规章制定权限（第16条）、签证登记项目（第17条）、
   驻外签证申请材料手续面谈（第18条）、邀请函件及真实性责任（第19条）；
2. 口岸签证与团体旅游签证、一次入境及30日停留上限（第20条）、第21条六项不予签发签证及不说明理由；
3. 第22条四类免签情形（含24小时过境不离口岸边界）、第23条三类临时入境及15日上限与保证措施；
4. 第24条入境查验、第25条四项不准入境（精确转致第21条第1款第1–4项，不含第5–6项）、
   第26条责令/强制返回与限定区域、第27条出境查验、第28条四项外国人不准出境（含第1项移管被判刑人但书
   与第3项拖欠劳动报酬禁出境）；
5. 显性刻画第16条第2/3款签发规则、第21条拒签规则与第91条外交领事特别法优先之间的规范张力。
-/

namespace CnLaw.Semantics.Administrative.ExitEntryAndPassport.ForeignerVisaAndEntry
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Administrative.ExitEntryAndPassport.GeneralAndCitizens

@[legal_auxiliary "三值前提未确证时保留未定，避免越域推出肯定或否定结论"]
private def whenConfirmed (condition result : FactStatus) : FactStatus :=
  if condition = .established then result else .undetermined

@[legal_auxiliary "对可缺失数值应用布尔测试，缺失时保持未定"]
private def test? {α : Type} (x : Option α) (p : α → Bool) : FactStatus :=
  match x with
  | none => .undetermined
  | some v => .ofBool (p v)

@[legal_auxiliary "三值前提门控展开辅助定理，不含独立法律判断"]
private theorem whenConfirmed_iff (c r : FactStatus) :
    whenConfirmed c r = .established ↔ c = .established ∧ r = .established := by
  cases c <;> cases r <;> decide

@[legal_auxiliary "三值逻辑合取展开辅助定理，不含独立法律判断"]
private theorem both_iff (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取展开辅助定理，不含独立法律判断"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定展开辅助定理，不含独立法律判断"]
private theorem not_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值布尔提升还原辅助定理，不含独立法律判断"]
private theorem ofBool_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

/-! ## 第一节 签证（第15–23条） -/

/-- 第15条：外国人入境向驻外签证机关申办签证之原则与本法另有规定但书。 -/
@[legal_model] def art15VisaApplicationDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 15, "1"⟩,
        "外国人入境，应当向驻外签证机关申请办理签证，但是本法另有规定的除外。"⟩
     methods := [.literal]
     conclusion := "外国人入境原则上须向驻外签证机关申请签证，但存在本法另有规定（如第20条口岸签证、第22条免签、第23条临时入境等）时豁免该一般路径。"
     scopeNote := "仅核外国人入境的一般签证申请义务与法定例外，不替代具体豁免条款实体审查。"
     externalFacts := ["外国人入境事实、是否向驻外签证机关申请签证、是否适用本法另有规定之例外。"] },
   fun foreignerEntering appliedOverseas statutoryException =>
     whenConfirmed foreignerEntering (appliedOverseas.or statutoryException)⟩

theorem art15VisaApplicationDuty_iff (a e : FactStatus) :
    (art15VisaApplicationDuty.expected .established a e = .established ↔
      a = .established ∨ e = .established) ∧
    (art15VisaApplicationDuty.expected .established a e = .negated ↔
      a = .negated ∧ e = .negated) := by
  simp [art15VisaApplicationDuty, whenConfirmed, either_iff, FactStatus.or_eq_negated_iff]

/-- 第16条第1款明列的四类签证。 -/
@[legal_model, legal_non_action] inductive VisaCategory where
  | diplomatic
  | courtesy
  | service
  | ordinary
  deriving DecidableEq, Repr

@[legal_model] def art16VisaCategories : LegalModel (List VisaCategory) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 16, "1"⟩,
        "签证分为外交签证、礼遇签证、公务签证、普通签证。"⟩
     methods := [.literal]
     conclusion := "本法项下签证划分为外交、礼遇、公务与普通四类。"
     scopeNote := "普通签证的细分类别由国务院另行规定（第16条第3款）。"
     externalFacts := ["待核查的签证大类。"] },
   [.diplomatic, .courtesy, .service, .ordinary]⟩

@[legal_model] def art16VisaCategoryTerms : LegalModel.EnumerationMapping art16VisaCategories where
  entries := [
    ("外交签证", [.diplomatic]),
    ("礼遇签证", [.courtesy]),
    ("公务签证", [.service]),
    ("普通签证", [.ordinary])
  ]

/-- 第16条第2–3款：签证类别分派与规章制定权限（外交部 vs 国务院）。 -/
@[legal_model] structure VisaRulemakingAuthority where
  mfaPrescribes : Bool
  stateCouncilPrescribes : Bool
  deriving DecidableEq, Repr

@[legal_model] def art16VisaRulemaking : LegalModel (VisaCategory → VisaRulemakingAuthority) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 16, "2"⟩,
        "对因外交、公务事由入境的外国人，签发外交、公务签证；对因身份特殊需要给予礼遇的外国人，签发礼遇签证。外交签证、礼遇签证、公务签证的签发范围和签发办法由外交部规定。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 16, "3"⟩,
         "对因工作、学习、探亲、旅游、商务活动、人才引进等非外交、公务事由入境的外国人，签发相应类别的普通签证。普通签证的类别和签发办法由国务院规定。"⟩,
        .relatedProvision, "第16条第3款规定普通签证的适用事由与国务院制定权限。"⟩
     ]
     conclusion := "外交、礼遇、公务签证的签发范围和办法由外交部规定；普通签证的类别和签发办法由国务院规定，二者职权严格分立。"
     scopeNote := "仅刻画四类签证的法定制定权限分配，不替代具体行政法规或外交部规定的细目条件。"
     externalFacts := ["拟适用或拟审查的签证类别。"] },
   fun cat => match cat with
     | .diplomatic | .courtesy | .service => ⟨true, false⟩
     | .ordinary => ⟨false, true⟩⟩

theorem art16Rulemaking_partition (c : VisaCategory) :
    ((art16VisaRulemaking.expected c).mfaPrescribes = true ↔ c ≠ .ordinary) ∧
    ((art16VisaRulemaking.expected c).stateCouncilPrescribes = true ↔ c = .ordinary) := by
  cases c <;> decide

/-- 第17条：签证登记项目明列字段（原文含“等”开放尾项）。 -/
@[legal_model] structure VisaRegisteredItems where
  visaCategory : FactStatus
  holderName : FactStatus
  gender : FactStatus
  birthDate : FactStatus
  entryCount : FactStatus
  entryValidityPeriod : FactStatus
  stayDuration : FactStatus
  issueDate : FactStatus
  issuePlace : FactStatus
  passportOrTravelDocNumber : FactStatus

@[legal_model] def art17VisaItemsComplete : LegalModel (VisaRegisteredItems → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 17, "1"⟩,
        "签证的登记项目包括：签证种类，持有人姓名、性别、出生日期、入境次数、入境有效期、停留期限，签发日期、地点，护照或者其他国际旅行证件号码等。"⟩
     methods := [.literal]
     conclusion := "签证法定明列登记项目包含签证种类、持有人姓名、性别、出生日期、入境次数、入境有效期、停留期限、签发日期、签发地点及护照或其他国际旅行证件号码十项核心字段。"
     scopeNote := "“等”所及补充项目依主管部门规定另核，本函数核对十项明文必备字段齐备性。"
     externalFacts := ["签证页上十项明文登记项目是否逐项载明。"] },
   fun r => FactStatus.all
     [r.visaCategory, r.holderName, r.gender, r.birthDate, r.entryCount,
      r.entryValidityPeriod, r.stayDuration, r.issueDate, r.issuePlace, r.passportOrTravelDocNumber]⟩

theorem art17VisaItemsComplete_iff (r : VisaRegisteredItems) :
    (art17VisaItemsComplete.expected r = .established ↔
      r.visaCategory = .established ∧ r.holderName = .established ∧ r.gender = .established ∧
      r.birthDate = .established ∧ r.entryCount = .established ∧ r.entryValidityPeriod = .established ∧
      r.stayDuration = .established ∧ r.issueDate = .established ∧ r.issuePlace = .established ∧
      r.passportOrTravelDocNumber = .established) ∧
    (art17VisaItemsComplete.expected r = .negated ↔
      r.visaCategory = .negated ∨ r.holderName = .negated ∨ r.gender = .negated ∨
      r.birthDate = .negated ∨ r.entryCount = .negated ∨ r.entryValidityPeriod = .negated ∨
      r.stayDuration = .negated ∨ r.issueDate = .negated ∨ r.issuePlace = .negated ∨
      r.passportOrTravelDocNumber = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art17VisaItemsComplete, FactStatus.all_eq_established_iff,
    FactStatus.all_eq_negated_iff, neg_eq_symm]

/-- 第18条：驻外签证申请材料、手续与面谈要求。 -/
@[legal_model] structure OverseasVisaFilingInput where
  submittedPassportOrTravelDoc : FactStatus
  submittedPurposeMaterials : FactStatus
  completedRequiredProcedures : FactStatus
  interviewRequired : FactStatus
  attendedInterview : FactStatus

@[legal_model] def art18OverseasVisaFiling : LegalModel (OverseasVisaFilingInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 18, "1"⟩,
        "外国人申请办理签证，应当向驻外签证机关提交本人的护照或者其他国际旅行证件，以及申请事由的相关材料，按照驻外签证机关的要求办理相关手续、接受面谈。"⟩
     methods := [.literal]
     conclusion := "向驻外签证机关申办签证须提交本人护照或其他国际旅行证件、事由材料、履行手续，并在签证机关要求面谈时接受面谈。"
     scopeNote := "仅核申请人程序性配合义务，不替代第21条实质拒签审查。"
     externalFacts := ["证件与材料提交、手续办理、驻外签证机关是否要求面谈及申请人是否接受面谈。"] },
   fun r => FactStatus.all
     [r.submittedPassportOrTravelDoc, r.submittedPurposeMaterials,
      r.completedRequiredProcedures, r.interviewRequired.not.or r.attendedInterview]⟩

theorem art18OverseasVisaFiling_iff (r : OverseasVisaFilingInput) :
    art18OverseasVisaFiling.expected r = .established ↔
      r.submittedPassportOrTravelDoc = .established ∧
      r.submittedPurposeMaterials = .established ∧
      r.completedRequiredProcedures = .established ∧
      (r.interviewRequired = .negated ∨ r.attendedInterview = .established) := by
  simp [art18OverseasVisaFiling, FactStatus.all_eq_established_iff, either_iff, not_iff]

/-- 第19条：邀请函件提交及出具单位或个人真实性责任。 -/
@[legal_model] structure InvitationLetterInput where
  invitationRequired : FactStatus
  providedAsRequested : FactStatus
  inviterContentTruthful : FactStatus

@[legal_model] structure InvitationLetterOutcome where
  applicantSubmissionCompliant : FactStatus
  inviterTruthfulnessCompliant : FactStatus

@[legal_model] def art19InvitationLetter :
    LegalModel (InvitationLetterInput → InvitationLetterOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 19, "1"⟩,
        "外国人申请办理签证需要提供中国境内的单位或者个人出具的邀请函件的，申请人应当按照驻外签证机关的要求提供。出具邀请函件的单位或者个人应当对邀请内容的真实性负责。"⟩
     methods := [.literal]
     conclusion := "需提供境内邀请函件时，申请人负有按要求提交义务，出具单位或个人对邀请内容真实性独立负责。"
     scopeNote := "违法出具邀请函件的行政处罚另见第74条。"
     externalFacts := ["是否需要邀请函件、申请人是否按要求提供及邀请内容是否真实。"] },
   fun r =>
     { applicantSubmissionCompliant := r.invitationRequired.not.or r.providedAsRequested
       inviterTruthfulnessCompliant := whenConfirmed r.invitationRequired r.inviterContentTruthful }⟩

theorem art19InvitationLetter_spec (r : InvitationLetterInput) :
    ((art19InvitationLetter.expected r).applicantSubmissionCompliant = .established ↔
      r.invitationRequired = .negated ∨ r.providedAsRequested = .established) ∧
    ((art19InvitationLetter.expected r).inviterTruthfulnessCompliant = .established ↔
      r.invitationRequired = .established ∧ r.inviterContentTruthful = .established) := by
  constructor
  · simp [art19InvitationLetter, either_iff, not_iff]
  · by_cases h : r.invitationRequired = .established
    · simp [art19InvitationLetter, whenConfirmed, h]
    · simp [art19InvitationLetter, whenConfirmed, h]

/-- 第20条口岸签证与团体旅游签证资格及一次入境、30日上限输入。 -/
@[legal_model] structure PortVisaInput where
  atApprovedPortVisaPort : FactStatus
  appliedToMpsDelegatedPortVisaOrgan : FactStatus
  humanitarianEmergency : FactStatus
  urgentBusinessOrRepair : FactStatus
  otherUrgentNeedWithDeptApproval : FactStatus
  travelAgencyGroupTour : FactStatus
  submittedDocsAndProcedures : FactStatus
  entersViaApplicationPort : FactStatus
  /-- 签发口岸签证注明的入境次数（法定限一次入境有效）。 -/
  entriesGranted : Option Nat
  /-- 签发口岸签证注明的停留日数（法定不得超过30日）。 -/
  stayDaysGranted : Option Nat

@[legal_model] structure PortVisaOutcome where
  eligibleToApply : FactStatus
  entryAndFilingCompliant : FactStatus
  issuedTermsLawful : FactStatus

@[legal_model] def art20PortVisa : LegalModel (PortVisaInput → PortVisaOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 20, "4"⟩,
        "口岸签证机关签发的签证一次入境有效，签证注明的停留期限不得超过三十日。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 20, "1"⟩,
         "出于人道原因需要紧急入境，应邀入境从事紧急商务、工程抢修或者具有其他紧急入境需要并持有有关主管部门同意在口岸申办签证的证明材料的外国人，可以在国务院批准办理口岸签证业务的口岸，向公安部委托的口岸签证机关（以下简称口岸签证机关）申请办理口岸签证。"⟩,
        .relatedProvision, "第20条第1款规定个人紧急事由申办口岸签证的口岸资质、机关委托与事由要件。"⟩,
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 20, "2"⟩,
         "旅行社按照国家有关规定组织入境旅游的，可以向口岸签证机关申请办理团体旅游签证。"⟩,
        .relatedProvision, "第20条第2款规定旅行社申办团体旅游签证路径。"⟩,
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 20, "3"⟩,
         "外国人向口岸签证机关申请办理签证，应当提交本人的护照或者其他国际旅行证件，以及申请事由的相关材料，按照口岸签证机关的要求办理相关手续，并从申请签证的口岸入境。"⟩,
        .relatedProvision, "第20条第3款规定提交证件材料、履行手续及从申请口岸入境之限定。"⟩
     ]
     conclusion := "口岸签证须在国务院批准口岸向公安部委托口岸签证机关申请，具备人道紧急、应邀紧急商务/工程抢修、其他紧急需要并持主管部门同意证明或旅行社依规团体旅游事由之一，须从申请口岸入境，且签发签证限一次入境有效、停留期限不超过30日（含30日）。"
     scopeNote := "三十日为法定日计数上限，含第30日；未核定入境次数或停留日数时保留未决。"
     externalFacts := ["口岸批准资格、机关委托、紧急或团体事由、入境口岸一致性、签证载明入境次数与停留日数。"] },
   fun r =>
     let ground := (r.humanitarianEmergency.or r.urgentBusinessOrRepair).or
       (r.otherUrgentNeedWithDeptApproval.or r.travelAgencyGroupTour)
     let elig := FactStatus.all [r.atApprovedPortVisaPort, r.appliedToMpsDelegatedPortVisaOrgan, ground]
     let filing := r.submittedDocsAndProcedures.and r.entersViaApplicationPort
     let entriesOk := test? r.entriesGranted (fun n => decide (n = 1))
     let stayOk := test? r.stayDaysGranted (fun d => decide (1 ≤ d ∧ d ≤ 30))
     { eligibleToApply := elig
       entryAndFilingCompliant := elig.and filing
       issuedTermsLawful := entriesOk.and stayOk }⟩

/-- 口岸签证须限一次入境且停留期限为1至30日（含30日）；31日或两次入境均越界。 -/
theorem art20PortVisa_terms_iff (r : PortVisaInput) (e d : Nat)
    (he : r.entriesGranted = some e) (hd : r.stayDaysGranted = some d) :
    ((art20PortVisa.expected r).issuedTermsLawful = .established ↔ e = 1 ∧ 1 ≤ d ∧ d ≤ 30) ∧
    ((art20PortVisa.expected r).issuedTermsLawful = .negated ↔ e ≠ 1 ∨ ¬ (1 ≤ d ∧ d ≤ 30)) := by
  simp [art20PortVisa, he, hd, test?, both_iff, FactStatus.and_eq_negated_iff,
    ofBool_iff, FactStatus.ofBool_eq_negated_iff]

theorem art20PortVisa_boundary (r : PortVisaInput) :
    (art20PortVisa.expected { r with entriesGranted := some 1, stayDaysGranted := some 30 }).issuedTermsLawful = .established ∧
    (art20PortVisa.expected { r with entriesGranted := some 1, stayDaysGranted := some 31 }).issuedTermsLawful = .negated ∧
    (art20PortVisa.expected { r with entriesGranted := some 2, stayDaysGranted := some 15 }).issuedTermsLawful = .negated := by
  simp [art20PortVisa, test?, FactStatus.ofBool, FactStatus.and]

/-- 第21条不予签发签证的六项情形记录。 -/
@[legal_model] structure VisaRefusalInput where
  /-- （一）被处驱逐出境或者被决定遣送出境，未满不准入境规定年限的。 -/
  expelledOrRepatriatedWithinBan : FactStatus
  /-- （二）患有严重精神障碍、传染性肺结核病或者有可能对公共卫生造成重大危害的其他传染病的。 -/
  severeMentalOrPublicHealthDisease : FactStatus
  /-- （三）可能危害中国国家安全和利益、破坏社会公共秩序或者从事其他违法犯罪活动的。 -/
  securityOrderOrCrimeRisk : FactStatus
  /-- （四）在申请签证过程中弄虚作假或者不能保障在中国境内期间所需费用的。 -/
  fraudOrInsufficientFunds : FactStatus
  /-- （五）不能提交签证机关要求提交的相关材料的。 -/
  cannotSubmitRequiredMaterials : FactStatus
  /-- （六）签证机关认为不宜签发签证的其他情形。 -/
  otherUnsuitableFoundByVisaOrgan : FactStatus

/-- 第21条第1款前四项（被第25条第1款第2项精确转致用于口岸不准入境）。 -/
@[legal_model] def art21Items1To4 (r : VisaRefusalInput) : FactStatus :=
  (r.expelledOrRepatriatedWithinBan.or r.severeMentalOrPublicHealthDisease).or
  (r.securityOrderOrCrimeRisk.or r.fraudOrInsufficientFunds)

@[legal_model] structure VisaRefusalOutcome where
  mustRefuseVisa : FactStatus
  mayOmitReasons : FactStatus

@[legal_model] def art21VisaRefusal : LegalModel (VisaRefusalInput → VisaRefusalOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 21, "1"⟩,
        "外国人有下列情形之一的，不予签发签证：\n（一）被处驱逐出境或者被决定遣送出境，未满不准入境规定年限的；\n（二）患有严重精神障碍、传染性肺结核病或者有可能对公共卫生造成重大危害的其他传染病的；\n（三）可能危害中国国家安全和利益、破坏社会公共秩序或者从事其他违法犯罪活动的；\n（四）在申请签证过程中弄虚作假或者不能保障在中国境内期间所需费用的；\n（五）不能提交签证机关要求提交的相关材料的；\n（六）签证机关认为不宜签发签证的其他情形。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 21, "2"⟩,
         "对不予签发签证的，签证机关可以不说明理由。"⟩,
        .relatedProvision, "第21条第2款明文豁免拒签时的说明理由义务。"⟩
     ]
     conclusion := "外国人具有第21条第1款六项情形之一的，不予签发签证，且签证机关可以不说明理由；其中第1至4项同时构成第25条第1款第2项的口岸不准入境事由。"
     scopeNote := "第六项为签证机关裁量兜底，须由外部核定机关认定；与第16条第2/3款签发规则的关系为禁止性阻却优先，涉外交领事人员时另须先核第91条特别法。"
     externalFacts := ["六项法定拒签事由各自的事实核定与不准入境年限状态。"] },
   fun r =>
     let refused := (art21Items1To4 r).or
       (r.cannotSubmitRequiredMaterials.or r.otherUnsuitableFoundByVisaOrgan)
     { mustRefuseVisa := refused
       mayOmitReasons := refused }⟩

theorem art21VisaRefusal_iff (r : VisaRefusalInput) :
    ((art21VisaRefusal.expected r).mustRefuseVisa = .established ↔
      r.expelledOrRepatriatedWithinBan = .established ∨
      r.severeMentalOrPublicHealthDisease = .established ∨
      r.securityOrderOrCrimeRisk = .established ∨
      r.fraudOrInsufficientFunds = .established ∨
      r.cannotSubmitRequiredMaterials = .established ∨
      r.otherUnsuitableFoundByVisaOrgan = .established) ∧
    ((art21VisaRefusal.expected r).mustRefuseVisa = .negated ↔
      r.expelledOrRepatriatedWithinBan = .negated ∧
      r.severeMentalOrPublicHealthDisease = .negated ∧
      r.securityOrderOrCrimeRisk = .negated ∧
      r.fraudOrInsufficientFunds = .negated ∧
      r.cannotSubmitRequiredMaterials = .negated ∧
      r.otherUnsuitableFoundByVisaOrgan = .negated) := by
  simp [art21VisaRefusal, art21Items1To4, either_iff, FactStatus.or_eq_negated_iff, or_assoc, and_assoc]

/-- 规范张力刻画（第16条第2/3款 × 第21条第1款 × 第91条）：
即便符合第16条第2款（外交/公务/礼遇事由）或第3款（普通事由）之类别前提，
只要第21条第1款任一拒签事由成立，除第91条存在其他法律特别规定外，仍触发不予签发签证；
第16条属“类别配置规范”，并非绕开第21条的绝对签发义务。 -/
@[legal_model] def art16Art21Art91Interaction :
    LegalModel (VisaCategory → VisaRefusalInput → DiplomaticPrecedenceInput → FactStatus) :=
  ⟨{ source := art21VisaRefusal.reading.source
     methods := [.systematic]
     supporting := [
       ⟨art16VisaRulemaking.reading.source, .relatedProvision, "第16条第2款外交、公务、礼遇签证分类。"⟩,
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 16, "3"⟩,
         "对因工作、学习、探亲、旅游、商务活动、人才引进等非外交、公务事由入境的外国人，签发相应类别的普通签证。普通签证的类别和签发办法由国务院规定。"⟩,
        .relatedProvision, "第16条第3款普通签证分类。"⟩,
       ⟨art91DiplomaticPrecedence.reading.source, .relatedProvision, "第91条外交领事及特权豁免特别法优先条款。"⟩
     ]
     conclusion := "第16条与第21条系一般分类配置与禁止性阻却关系而非规范矛盾；涉外交、礼遇、公务签证时，仅当第91条特别法另有规定时先适用特别法，否则第21条拒签事由仍起阻却作用。"
     scopeNote := "用于回应自动化初筛对第16条与第21条的规范张力提示，明确体系顺位而非机械认定矛盾。"
     externalFacts := ["签证类别、第21条拒签事实及第91条特别法适用事实。"] },
   fun _ ref dip =>
     if (art91DiplomaticPrecedence.expected dip).specialLawGoverns = .established then
       .undetermined
     else
       (art21VisaRefusal.expected ref).mustRefuseVisa⟩

/-- 无第91条特别法覆盖时，第21条拒签事由对全部四类签证（含外交、公务、礼遇、普通）均触发拒签；
存在第91条特别法优先时，本法拒签判断让位于特别法并保留未决。 -/
theorem art16_art21_art91_tension_resolved (cat : VisaCategory) (ref : VisaRefusalInput)
    (dip : DiplomaticPrecedenceInput) :
    ((art91DiplomaticPrecedence.expected dip).specialLawGoverns ≠ .established →
      art16Art21Art91Interaction.expected cat ref dip = (art21VisaRefusal.expected ref).mustRefuseVisa) ∧
    ((art91DiplomaticPrecedence.expected dip).specialLawGoverns = .established →
      art16Art21Art91Interaction.expected cat ref dip = .undetermined) := by
  constructor <;> intro h <;> simp [art16Art21Art91Interaction, h]

/-- 第22条：免办签证的四类情形（含24小时过境不离口岸精确边界）。 -/
@[legal_model] structure VisaExemptionInput where
  mutualVisaExemptionAgreement : FactStatus
  holdsValidResidencePermit : FactStatus
  hasConnectingTicketToThirdCountry : FactStatus
  internationalAirShipOrTrain : FactStatus
  transitStayHours : Option Nat
  staysInsidePort : FactStatus
  inStateCouncilApprovedZoneWithinLimit : FactStatus
  otherStateCouncilExemption : FactStatus

@[legal_model] def art22VisaExemption : LegalModel (VisaExemptionInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 22, "1"⟩,
        "外国人有下列情形之一的，可以免办签证：\n（一）根据中国政府与其他国家政府签订的互免签证协议，属于免办签证人员的；\n（二）持有效的外国人居留证件的；\n（三）持联程客票搭乘国际航行的航空器、船舶、列车从中国过境前往第三国或者地区，在中国境内停留不超过二十四小时且不离开口岸，或者在国务院批准的特定区域内停留不超过规定时限的；\n（四）国务院规定的可以免办签证的其他情形。"⟩
     methods := [.literal]
     conclusion := "四项择一即可免办签证；第3项过境免签须持联程客票搭乘国际航空器、船舶或列车前往第三国/地区，并满足停留不超过24小时（含24小时）且不离开口岸，或者在国务院批准特定区域内未超时限。"
     scopeNote := "24小时含本数，按小时计且须同时不离开口岸；需离开口岸时须转依第23条第1款第2项办理临时入境。"
     externalFacts := ["互免协议资格、居留证件有效性、联程客票、交通工具性质、过境停留小时数、是否离开口岸及国务院特别规定。"] },
   fun r =>
     let transitBase := r.hasConnectingTicketToThirdCountry.and r.internationalAirShipOrTrain
     let transit24h := (test? r.transitStayHours (fun h => decide (h ≤ 24))).and r.staysInsidePort
     let item3 := transitBase.and (transit24h.or r.inStateCouncilApprovedZoneWithinLimit)
     (r.mutualVisaExemptionAgreement.or r.holdsValidResidencePermit).or
       (item3.or r.otherStateCouncilExemption)⟩

theorem art22Transit24h_boundary (r : VisaExemptionInput)
    (h1 : r.mutualVisaExemptionAgreement = .negated)
    (h2 : r.holdsValidResidencePermit = .negated)
    (h3 : r.hasConnectingTicketToThirdCountry = .established)
    (h4 : r.internationalAirShipOrTrain = .established)
    (h5 : r.staysInsidePort = .established)
    (h6 : r.inStateCouncilApprovedZoneWithinLimit = .negated)
    (h7 : r.otherStateCouncilExemption = .negated) :
    art22VisaExemption.expected { r with transitStayHours := some 24 } = .established ∧
    art22VisaExemption.expected { r with transitStayHours := some 25 } = .negated ∧
    art22VisaExemption.expected { r with transitStayHours := some 24, staysInsidePort := .negated } = .negated := by
  simp [art22VisaExemption, h1, h2, h3, h4, h5, h6, h7, test?, FactStatus.ofBool,
    FactStatus.and, FactStatus.or]

/-- 第23条：临时入境许可的三类事由、15日上限与三方保证措施。 -/
@[legal_model] structure TemporaryEntryInput where
  foreignCrewOrFamilyLandingPortCity : FactStatus
  art22Item3TransitLeavingPort : FactStatus
  forceMajeureOrEmergency : FactStatus
  appliedToBorderInspection : FactStatus
  /-- 拟批准或实际临时入境日数（不得超过15日）。 -/
  temporaryStayDays : Option Nat
  guaranteeDemanded : FactStatus
  guaranteeProvidedBySelfCarrierOrAgent : FactStatus

@[legal_model] structure TemporaryEntryOutcome where
  dutyToApplyTriggered : FactStatus
  durationWithin15Days : FactStatus
  guaranteeCompliant : FactStatus
  overallCompliant : FactStatus

@[legal_model] def art23TemporaryEntry : LegalModel (TemporaryEntryInput → TemporaryEntryOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 23, "1"⟩,
        "有下列情形之一的外国人需要临时入境的，应当向出入境边防检查机关申请办理临时入境手续：\n（一）外国船员及其随行家属登陆港口所在城市的；\n（二）本法第二十二条第三项规定的人员需要离开口岸的；\n（三）因不可抗力或者其他紧急原因需要临时入境的。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 23, "2"⟩,
         "临时入境的期限不得超过十五日。"⟩,
        .relatedProvision, "第23条第2款规定临时入境15日硬上限。"⟩,
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 23, "3"⟩,
         "对申请办理临时入境手续的外国人，出入境边防检查机关可以要求外国人本人、载运其入境的交通运输工具的负责人或者交通运输工具出境入境业务代理单位提供必要的保证措施。"⟩,
        .relatedProvision, "第23条第3款规定边检机关可要求三类主体提供保证措施。"⟩
     ]
     conclusion := "外国船员及其随行家属登陆港口城市、第22条第3项过境人员离开口岸或因不可抗力/紧急原因临时入境的，须向边检机关申请临时入境手续；期限不得超过15日（含15日）；边检要求保证措施时须由本人、交通运输工具负责人或业务代理单位提供。"
     scopeNote := "外国船员及其随行家属如需离开港口所在城市，须另依第34条办理外国人停留证件。"
     externalFacts := ["三类临时入境事由、向边检申请事实、临时入境日数、边检是否要求保证措施及保证履行情况。"] },
   fun r =>
     let trig := (r.foreignCrewOrFamilyLandingPortCity.or r.art22Item3TransitLeavingPort).or
       r.forceMajeureOrEmergency
     let dur := test? r.temporaryStayDays (fun d => decide (1 ≤ d ∧ d ≤ 15))
     let guar := r.guaranteeDemanded.not.or r.guaranteeProvidedBySelfCarrierOrAgent
     { dutyToApplyTriggered := trig
       durationWithin15Days := dur
       guaranteeCompliant := guar
       overallCompliant := whenConfirmed trig (FactStatus.all [r.appliedToBorderInspection, dur, guar]) }⟩

theorem art23TemporaryEntry_boundary (r : TemporaryEntryInput) :
    (art23TemporaryEntry.expected { r with temporaryStayDays := some 15 }).durationWithin15Days = .established ∧
    (art23TemporaryEntry.expected { r with temporaryStayDays := some 16 }).durationWithin15Days = .negated ∧
    (art23TemporaryEntry.expected { r with temporaryStayDays := none }).durationWithin15Days = .undetermined := by
  simp [art23TemporaryEntry, test?, FactStatus.ofBool]

/-! ## 第二节 入境出境（第24–28条） -/

/-- 第24条：外国人入境交验护照/国际旅行证件、签证/入境许可与边检查验准许。 -/
@[legal_model] def art24ForeignerEntryClearance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 24, "1"⟩,
        "外国人入境，应当向出入境边防检查机关交验本人的护照或者其他国际旅行证件、签证或者其他入境许可证明，履行规定的手续，经查验准许，方可入境。"⟩
     methods := [.literal]
     conclusion := "外国人入境须同时具备交验本人护照/国际旅行证件、交验签证/其他入境许可证明、履行规定手续并经边检查验准许四要件。"
     scopeNote := "免办签证入境时仍须核实对应免签入境许可凭证或资格，具体免签情形见第22条。"
     externalFacts := ["外国人身份、交验旅行证件、交验签证或入境许可、履行手续与边检查验准许。"] },
   fun foreigner presentedPassport presentedVisaOrPermit procedures cleared =>
     whenConfirmed foreigner (FactStatus.all [presentedPassport, presentedVisaOrPermit, procedures, cleared])⟩

theorem art24ForeignerEntryClearance_iff (p v pr c : FactStatus) :
    (art24ForeignerEntryClearance.expected .established p v pr c = .established ↔
      p = .established ∧ v = .established ∧ pr = .established ∧ c = .established) ∧
    (art24ForeignerEntryClearance.expected .established p v pr c = .negated ↔
      p = .negated ∨ v = .negated ∨ pr = .negated ∨ c = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art24ForeignerEntryClearance, whenConfirmed,
    FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

/-- 第25条：外国人不准入境的四项情形（精确转致第21条第1款第1至4项，不含第5、6项）及不说明理由。 -/
@[legal_model] structure ForeignerEntryBanInput where
  noValidDocOrEvadesInspection : FactStatus
  visaRefusalFacts : VisaRefusalInput
  likelyActivityMismatchesVisa : FactStatus
  otherLawOrAdminRegEntryBan : FactStatus

@[legal_model] structure ForeignerEntryBanOutcome where
  entryBarred : FactStatus
  mayOmitReasons : FactStatus

@[legal_model] def art25ForeignerEntryBan :
    LegalModel (ForeignerEntryBanInput → ForeignerEntryBanOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 25, "1"⟩,
        "外国人有下列情形之一的，不准入境：\n（一）未持有效出境入境证件或者拒绝、逃避接受边防检查的；\n（二）具有本法第二十一条第一款第一项至第四项规定情形的；\n（三）入境后可能从事与签证种类不符的活动的；\n（四）法律、行政法规规定不准入境的其他情形。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 25, "2"⟩,
         "对不准入境的，出入境边防检查机关可以不说明理由。"⟩,
        .relatedProvision, "第25条第2款明文授权边检机关对不准入境可以不说明理由。"⟩,
       ⟨art21VisaRefusal.reading.source, .relatedProvision,
        "第25条第1款第2项仅精确转致第21条第1款第1至4项，不包含第5、6项。"⟩
     ]
     conclusion := "外国人具有第25条第1款四项情形之一的，不准入境，且边检机关可以不说明理由；其中第2项严格限定于第21条第1款第1至4项。"
     scopeNote := "单独存在第21条第1款第5项或第6项（签证阶段材料/签证机关不宜判断）并不自动落入第25条第1款第2项。"
     externalFacts := ["有效证件与边检配合情况、第21条前四项事实、与签证种类不符风险及其他法定不准入境事由。"] },
   fun r =>
     let barred := (r.noValidDocOrEvadesInspection.or (art21Items1To4 r.visaRefusalFacts)).or
       (r.likelyActivityMismatchesVisa.or r.otherLawOrAdminRegEntryBan)
     { entryBarred := barred
       mayOmitReasons := barred }⟩

/-- 精确转致检验：仅具有第21条第1款第5项或第6项（而第1至4项及其他各项均否定）时，
触发第21条拒签但并不触发第25条第1款第2项不准入境。 -/
theorem art25_excludes_art21_items5_and_6 (item5 item6 : FactStatus)
    (h56 : item5 = .established ∨ item6 = .established) :
    let v : VisaRefusalInput := ⟨.negated, .negated, .negated, .negated, item5, item6⟩
    let e : ForeignerEntryBanInput := ⟨.negated, v, .negated, .negated⟩
    (art21VisaRefusal.expected v).mustRefuseVisa = .established ∧
    (art25ForeignerEntryBan.expected e).entryBarred = .negated := by
  cases item5 <;> cases item6 <;> simp at h56 <;> decide

/-- 第26条：对未被准许入境外国人的责令返回、强制返回与等待返回期限定区域义务。 -/
@[legal_model] structure RefusedEntryReturnInput where
  entryRefused : FactStatus
  refusesToReturn : FactStatus
  waitingForReturn : FactStatus
  stayedInDesignatedArea : FactStatus

@[legal_model] structure RefusedEntryReturnOutcome where
  orderReturnDuty : FactStatus
  forcibleReturnTriggered : FactStatus
  waitingAreaCompliant : FactStatus

@[legal_model] def art26RefusedEntryReturn :
    LegalModel (RefusedEntryReturnInput → RefusedEntryReturnOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 26, "1"⟩,
        "对未被准许入境的外国人，出入境边防检查机关应当责令其返回；对拒不返回的，强制其返回。外国人等待返回期间，不得离开限定的区域。"⟩
     methods := [.literal]
     conclusion := "边检机关对未被准许入境外国人应当责令返回；拒不返回时强制返回；等待返回期间外国人不得离开限定区域。"
     scopeNote := "交通运输工具负责人的载离义务另见第52条第2款。"
     externalFacts := ["是否未被准许入境、是否拒不返回、是否处于等待返回期间及是否离开限定区域。"] },
   fun r =>
     { orderReturnDuty := r.entryRefused
       forcibleReturnTriggered := r.entryRefused.and r.refusesToReturn
       waitingAreaCompliant := whenConfirmed (r.entryRefused.and r.waitingForReturn) r.stayedInDesignatedArea }⟩

theorem art26RefusedEntryReturn_spec (r : RefusedEntryReturnInput) :
    ((art26RefusedEntryReturn.expected r).forcibleReturnTriggered = .established ↔
      r.entryRefused = .established ∧ r.refusesToReturn = .established) ∧
    ((art26RefusedEntryReturn.expected r).forcibleReturnTriggered = .negated ↔
      r.entryRefused = .negated ∨ r.refusesToReturn = .negated) ∧
    ((art26RefusedEntryReturn.expected r).waitingAreaCompliant = .established ↔
      r.entryRefused = .established ∧ r.waitingForReturn = .established ∧
      r.stayedInDesignatedArea = .established) ∧
    ((art26RefusedEntryReturn.expected r).waitingAreaCompliant = .negated ↔
      r.entryRefused = .established ∧ r.waitingForReturn = .established ∧
      r.stayedInDesignatedArea = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [art26RefusedEntryReturn, both_iff]
  · simp [art26RefusedEntryReturn, FactStatus.and_eq_negated_iff]
  · simp [art26RefusedEntryReturn, whenConfirmed_iff, both_iff, and_assoc]
  · have whenConfirmed_neg_iff : ∀ c r : FactStatus,
        whenConfirmed c r = .negated ↔ c = .established ∧ r = .negated :=
      fun c r => by cases c <;> cases r <;> decide
    simp [art26RefusedEntryReturn, whenConfirmed_neg_iff, both_iff, and_assoc]

/-- 第27条：外国人出境交验护照/国际旅行证件、履行手续与边检查验准许。 -/
@[legal_model] def art27ForeignerExitClearance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 27, "1"⟩,
        "外国人出境，应当向出入境边防检查机关交验本人的护照或者其他国际旅行证件等出境入境证件，履行规定的手续，经查验准许，方可出境。"⟩
     methods := [.literal]
     conclusion := "外国人出境须同时满足交验本人出境入境证件、履行规定手续与经边检查验准许三要件。"
     scopeNote := "不替代第28条不准出境实体阻却审查。"
     externalFacts := ["外国人身份、交验本人证件、履行手续与边检查验准许。"] },
   fun foreigner presentedDoc procedures cleared =>
     whenConfirmed foreigner (FactStatus.all [presentedDoc, procedures, cleared])⟩

theorem art27ForeignerExitClearance_iff (d p c : FactStatus) :
    (art27ForeignerExitClearance.expected .established d p c = .established ↔
      d = .established ∧ p = .established ∧ c = .established) ∧
    (art27ForeignerExitClearance.expected .established d p c = .negated ↔
      d = .negated ∨ p = .negated ∨ c = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art27ForeignerExitClearance, whenConfirmed,
    FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

/-- 第28条：外国人不准出境四项情形（含第1项移管被判刑人协议但书及第3项拖欠劳动报酬禁出境）。 -/
@[legal_model] structure ForeignerExitBanInput where
  isForeigner : FactStatus
  uncompletedSentenceOrCriminalDefendantSuspect : FactStatus
  transferredUnderSentencedPersonTreaty : FactStatus
  pendingCivilCaseWithCourtBan : FactStatus
  unpaidWagesWithStateCouncilOrProvincialBan : FactStatus
  otherLawOrAdminRegExitBan : FactStatus

@[legal_model] def art28ForeignerExitBan : LegalModel (ForeignerExitBanInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 28, "1"⟩,
        "外国人有下列情形之一的，不准出境：\n（一）被判处刑罚尚未执行完毕或者属于刑事案件被告人、犯罪嫌疑人的，但是按照中国与外国签订的有关协议，移管被判刑人的除外；\n（二）有未了结的民事案件，人民法院决定不准出境的；\n（三）拖欠劳动者的劳动报酬，经国务院有关部门或者省、自治区、直辖市人民政府决定不准出境的；\n（四）法律、行政法规规定不准出境的其他情形。"⟩
     methods := [.literal]
     conclusion := "外国人具有四项情形之一的，不准出境；但第1项明文排除依据中外移管被判刑人协议移管出境之情形；第3项须同时存在拖欠劳动报酬及国务院有关部门或省级政府不准出境决定。"
     scopeNote := "区别于第12条中国公民不准出境，第28条未列“未满遣返禁出境年限”，而增设了拖欠劳动报酬不准出境与移管被判刑人但书。"
     externalFacts := ["外国人身份、刑罚/刑事身份及移管协议事实、民事法院决定、拖欠工资及省级以上行政决定、其他法定事由。"] },
   fun r =>
     whenConfirmed r.isForeigner
       (((r.uncompletedSentenceOrCriminalDefendantSuspect.and
          r.transferredUnderSentencedPersonTreaty.not).or
         r.pendingCivilCaseWithCourtBan).or
        (r.unpaidWagesWithStateCouncilOrProvincialBan.or r.otherLawOrAdminRegExitBan))⟩

/-- 第1项但书检验：依中外协议移管被判刑人时，不因第1项触发不准出境。 -/
theorem art28TreatyTransfer_exception (r : ForeignerExitBanInput)
    (hf : r.isForeigner = .established)
    (h1 : r.uncompletedSentenceOrCriminalDefendantSuspect = .established)
    (ht : r.transferredUnderSentencedPersonTreaty = .established)
    (h2 : r.pendingCivilCaseWithCourtBan = .negated)
    (h3 : r.unpaidWagesWithStateCouncilOrProvincialBan = .negated)
    (h4 : r.otherLawOrAdminRegExitBan = .negated) :
    art28ForeignerExitBan.expected r = .negated := by
  simp [art28ForeignerExitBan, whenConfirmed, hf, h1, ht, h2, h3, h4,
    FactStatus.not, FactStatus.and, FactStatus.or]

theorem art28ForeignerExitBan_iff (r : ForeignerExitBanInput) :
    art28ForeignerExitBan.expected r = .established ↔
      r.isForeigner = .established ∧
      ((r.uncompletedSentenceOrCriminalDefendantSuspect = .established ∧
        r.transferredUnderSentencedPersonTreaty = .negated) ∨
       r.pendingCivilCaseWithCourtBan = .established ∨
       r.unpaidWagesWithStateCouncilOrProvincialBan = .established ∨
       r.otherLawOrAdminRegExitBan = .established) := by
  by_cases h : r.isForeigner = .established
  · simp [art28ForeignerExitBan, whenConfirmed, h, both_iff, either_iff, not_iff, or_assoc]
  · simp [art28ForeignerExitBan, whenConfirmed, h]

-- 回归检验：核对第15–28条全部14条法源定位。
example :
    [art15VisaApplicationDuty.reading.source, art16VisaCategories.reading.source,
     art17VisaItemsComplete.reading.source, art18OverseasVisaFiling.reading.source,
     art19InvitationLetter.reading.source, art20PortVisa.reading.source,
     art21VisaRefusal.reading.source, art22VisaExemption.reading.source,
     art23TemporaryEntry.reading.source, art24ForeignerEntryClearance.reading.source,
     art25ForeignerEntryBan.reading.source, art26RefusedEntryReturn.reading.source,
     art27ForeignerExitClearance.reading.source, art28ForeignerExitBan.reading.source].map
      (fun s => s.provision.article) =
    [ArticleId.ordinary 15, ArticleId.ordinary 16, ArticleId.ordinary 17, ArticleId.ordinary 18,
     ArticleId.ordinary 19, ArticleId.ordinary 20, ArticleId.ordinary 21, ArticleId.ordinary 22,
     ArticleId.ordinary 23, ArticleId.ordinary 24, ArticleId.ordinary 25, ArticleId.ordinary 26,
     ArticleId.ordinary 27, ArticleId.ordinary 28] := by
  decide

end CnLaw.Semantics.Administrative.ExitEntryAndPassport.ForeignerVisaAndEntry
