import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国国徽法》许可使用、特别授权、禁区、监管与法律责任（第9–13、15、17–19条）

2020 年 10 月 17 日第十三届全国人民代表大会常务委员会第二十二次会议第二次修正，修正决定自
2021 年 1 月 1 日起施行（全国目录 `cn_02_021`，官方文本锚点
`lexifina/china-law@8cfb75cfc5/法律/国徽法`）。

## 已建模条款与阅读导航
1. **第9条（主权标志物与法定货币使用）**：`art9SovereigntyAndCurrencyModel` 核对国界线界桩/界碑、领海基点标志碑、其他主权标志物及中国人民银行法定货币四类许可。
2. **第10条（证件证照、徽章核心图案与公民庄重场合佩戴）**：`art10PermittedUseModel` 区分证件证照、机关与武装力量徽章核心图案及公民庄重场合佩戴国徽徽章三款许可。
3. **第11条（外事与驻外机构对外使用两步授权）**：`art11ForeignUseApprovalModel` 要求外交部规定并报国务院批准后施行，缺任一步骤均不成立。
4. **第12条（法定范围以外悬挂或使用联合授权）**：`art12ExtraScopeApprovalModel` 要求全国人大常委会办公厅或国务院办公厅“会同有关主管部门”规定。
5. **第13条（四类禁止用途）**：`art13ProhibitedUseModel` 核对商标/专利外观设计/商业广告、日常用品与生活陈设、私人庆吊活动及国务院办公厅规定的其他禁用场合。
6. **第15条（爱国主义教育、中小学教学与新闻媒体宣传）**：`art15EducationMediaModel` 核对中小学与新闻媒体各自的双项职责。
7. **第17条（三维监督管理分工）**：`art17SupervisionModel` 区分国务院办公厅/地方各级政府统筹协调、市场监管部门管制作销售、县级政府确定部门管悬挂使用收回。
8. **第18条（侮辱国徽的刑责与公安机关十五日以下拘留分流）**：`art18InsultRouteModel` 与 `art18DetentionLimitModel` 核对公共场合、故意、侮辱国徽、五类或兜底方式、情节较轻分流及 1–15 日闭区间拘留上限（14/15/16 日边界）。
9. **第19条（1991-10-01 原施行日与 2021-01-01 二次修正施行日双时间边界）**：`art19CommencementModel` 采用 `CnLaw.TimePeriod.Ymd` 精确区分原始施行与 2020 年修正决定施行边界。

## 共用计算口径与模型边界
- 全部事实采用三态 `CnLaw.Organization.FactStatus`，未查明事实保持 `.undetermined`。
- 第 14、16 条已由 `CnLaw.Semantics.Constitutional.NationalEmblem.Display` 建模，第 1–8 条见同目录 `OfficialDisplayAndSeals`。
-/

namespace CnLaw.Semantics.Constitutional.NationalEmblem.PermittedUseProhibitionsAndLiability

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.TimePeriod
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans (localGovernmentType)

@[legal_auxiliary "三态列表析取聚合助手，空列表无肯定证据"]
private def anyOf {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

@[legal_auxiliary "三态析取肯定充要引理"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态合取否定充要引理"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定肯定充要引理"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三态否定之否定充要引理"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三态空列表全合取不为否定引理"]
private theorem all_nil_negated : (FactStatus.all [] = .negated) ↔ False := by decide

@[legal_auxiliary "三态非空全合取否定充要引理"]
private theorem all_cons_negated (x : FactStatus) (xs : List FactStatus) :
    FactStatus.all (x :: xs) = .negated ↔ x = .negated ∨ FactStatus.all xs = .negated := by
  simp only [FactStatus.all, and_negated_iff]

@[legal_auxiliary "三态列表析取否定全称引理"]
private theorem anyOf_negated_iff {α : Type} (xs : List α) (f : α → FactStatus) :
    anyOf xs f = .negated ↔ ∀ x ∈ xs, f x = .negated := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    change (f x).or (anyOf xs f) = .negated ↔ _
    simp [FactStatus.or_eq_negated_iff, ih]

@[legal_auxiliary "三态列表析取肯定存在性引理"]
private theorem anyOf_established_iff {α : Type} (xs : List α) (f : α → FactStatus) :
    anyOf xs f = .established ↔ ∃ x ∈ xs, f x = .established := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    change (f x).or (anyOf xs f) = .established ↔ _
    simp [or_established_iff, ih]

/-! ## 第9条：主权标志物与法定货币使用国徽图案 -/

/-- 第9条明列可以使用国徽图案的四类主权标志物与法定货币。 -/
@[legal_model, legal_non_action] inductive Art9MarkerKind where
  | boundaryPostOrMonument
  | territorialSeaBasepointMonument
  | otherStateSovereigntyMarker
  | pbcLegalTender
  deriving DecidableEq, Repr

@[legal_model] def art9Markers : LegalModel (List Art9MarkerKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 9) "1"
    "标示国界线的界桩、界碑和标示领海基点方位的标志碑以及其他用于显示国家主权的标志物可以使用国徽图案。").literalModel
    "国界线界桩界碑、领海基点方位标志碑、其他显示国家主权标志物及中国人民银行发行的法定货币均可使用国徽图案。"
    "属于许可性规范（“可以使用”），不构成强制义务。"
    [.boundaryPostOrMonument, .territorialSeaBasepointMonument,
     .otherStateSovereigntyMarker, .pbcLegalTender]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 9) "2" "中国人民银行发行的法定货币可以使用国徽图案。")
      "第二款许可中国人民银行发行的法定货币使用国徽图案。"])

@[legal_model] def art9MarkersMap : EnumerationMapping art9Markers :=
  art9Markers.mapAtoms
    [("标示国界线的界桩、界碑", .boundaryPostOrMonument),
     ("标示领海基点方位的标志碑", .territorialSeaBasepointMonument),
     ("其他用于显示国家主权的标志物", .otherStateSovereigntyMarker),
     ("中国人民银行发行的法定货币", .pbcLegalTender)]

@[legal_model] structure Art9UseFacts where
  markerMatch : Art9MarkerKind → FactStatus
  /-- 核验第二款货币支：须系中国人民银行发行且属于法定货币。 -/
  issuedByPbc : FactStatus
  isLegalTender : FactStatus

@[legal_model] def art9SovereigntyAndCurrencyModel : LegalModel (Art9UseFacts → FactStatus) :=
  art9Markers.withExpected
    (fun f =>
      let sovereigntyOk :=
        (f.markerMatch .boundaryPostOrMonument).or
          ((f.markerMatch .territorialSeaBasepointMonument).or
            (f.markerMatch .otherStateSovereigntyMarker))
      let currencyOk :=
        FactStatus.all [f.markerMatch .pbcLegalTender, f.issuedByPbc, f.isLegalTender]
      sovereigntyOk.or currencyOk)
    (conclusion := "三类主权标志物各自独立许可；法定货币支须同时满足中国人民银行发行与法定货币两项属性。")
    (scopeNote := "仅核第9条许可条件，不排除其他条文许可或第13条禁止用途。")

theorem art9_permitted_iff (f : Art9UseFacts) :
    (art9SovereigntyAndCurrencyModel.expected f = .established ↔
      f.markerMatch .boundaryPostOrMonument = .established ∨
      f.markerMatch .territorialSeaBasepointMonument = .established ∨
      f.markerMatch .otherStateSovereigntyMarker = .established ∨
      (f.markerMatch .pbcLegalTender = .established ∧
        f.issuedByPbc = .established ∧ f.isLegalTender = .established)) ∧
    (art9SovereigntyAndCurrencyModel.expected f = .negated ↔
      f.markerMatch .boundaryPostOrMonument = .negated ∧
      f.markerMatch .territorialSeaBasepointMonument = .negated ∧
      f.markerMatch .otherStateSovereigntyMarker = .negated ∧
      (f.markerMatch .pbcLegalTender = .negated ∨
        f.issuedByPbc = .negated ∨ f.isLegalTender = .negated)) := by
  constructor
  · simp only [art9SovereigntyAndCurrencyModel, LegalModel.withExpected, or_established_iff,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, or_assoc]
  · simp only [art9SovereigntyAndCurrencyModel, LegalModel.withExpected, FactStatus.or_eq_negated_iff,
      all_cons_negated, all_nil_negated, or_false, and_assoc]

/-! ## 第10条：证件证照、徽章核心图案与公民庄重场合佩戴 -/

/-- 第10条三款明列可以使用国徽图案或佩戴国徽徽章的五类情形。 -/
@[legal_model, legal_non_action] inductive Art10UseKind where
  | agencyStaffOrEnforcementCredential
  | agencyIssuedLicenseOrCertificate
  | residentIdOrPassportEntryExitDoc
  | agencyOrArmedForcesCoreInsignia
  | citizenSolemnOccasionBadge
  deriving DecidableEq, Repr

@[legal_model] def art10Uses : LegalModel (List Art10UseKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 10) "1"
    "下列证件、证照可以使用国徽图案：\n（一）国家机关工作人员的工作证件、执法证件等；\n（二）国家机关颁发的营业执照、许可证书、批准证书、资格证书、权利证书等；\n（三）居民身份证，中华人民共和国护照等法定出入境证件。").literalModel
    "第10条覆盖三类证件证照、国家机关和武装力量徽章核心图案以及公民在庄重场合佩戴国徽徽章。"
    "第（一）（二）（三）项中的“等”保留同类法定证件开放性；第三款严格限定于“公民”在“庄重的场合”佩戴。"
    [.agencyStaffOrEnforcementCredential, .agencyIssuedLicenseOrCertificate,
     .residentIdOrPassportEntryExitDoc, .agencyOrArmedForcesCoreInsignia,
     .citizenSolemnOccasionBadge]
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 10) "2" "国家机关和武装力量的徽章可以将国徽图案作为核心图案。")
        "第二款许可国家机关和武装力量徽章以国徽图案作为核心图案。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 10) "3" "公民在庄重的场合可以佩戴国徽徽章，表达爱国情感。")
        "第三款许可公民在庄重场合佩戴国徽徽章表达爱国情感。"])

@[legal_model] def art10UsesMap : EnumerationMapping art10Uses :=
  art10Uses.mapAtoms
    [("国家机关工作人员的工作证件、执法证件等", .agencyStaffOrEnforcementCredential),
     ("国家机关颁发的营业执照、许可证书、批准证书、资格证书、权利证书等", .agencyIssuedLicenseOrCertificate),
     ("居民身份证，中华人民共和国护照等法定出入境证件", .residentIdOrPassportEntryExitDoc),
     ("国家机关和武装力量的徽章可以将国徽图案作为核心图案", .agencyOrArmedForcesCoreInsignia),
     ("公民在庄重的场合可以佩戴国徽徽章，表达爱国情感", .citizenSolemnOccasionBadge)]

/-- 第10条许可使用核查输入。 -/
@[legal_model] structure Art10UseFacts where
  isCredentialItem1 : FactStatus
  isLicenseItem2 : FactStatus
  isIdOrPassportItem3 : FactStatus
  /-- 第10条第2款：是否将国徽图案作为国家机关或武装力量徽章的「核心图案」（不含仅作边饰等非核心用途）。 -/
  isAgencyOrArmedForcesInsignia : FactStatus
  isCitizen : FactStatus
  isSolemnOccasion : FactStatus
  isWearingEmblemBadge : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10PermittedUseModel : LegalModel (Art10UseFacts → FactStatus) :=
  art10Uses.withExpected
    (fun f =>
      let citizenBadgeOk :=
        FactStatus.all [f.isCitizen, f.isSolemnOccasion, f.isWearingEmblemBadge]
      f.isCredentialItem1.or
        (f.isLicenseItem2.or
          (f.isIdOrPassportItem3.or
            (f.isAgencyOrArmedForcesInsignia.or citizenBadgeOk))))
    (conclusion := "三类证件证照、国家机关或武装力量徽章核心图案各自触发许可；公民佩戴国徽徽章须同时满足公民身份、庄重场合与佩戴国徽徽章三要件。")
    (scopeNote := "仅判断第10条许可；`isAgencyOrArmedForcesInsignia` 以国徽图案「作为核心图案」为核验前提，不涵盖仅作非核心边饰的用途；仍须另核第13条禁止用途边界。")

theorem art10_permitted_iff (f : Art10UseFacts) :
    (art10PermittedUseModel.expected f = .established ↔
      f.isCredentialItem1 = .established ∨
      f.isLicenseItem2 = .established ∨
      f.isIdOrPassportItem3 = .established ∨
      f.isAgencyOrArmedForcesInsignia = .established ∨
      (f.isCitizen = .established ∧
        f.isSolemnOccasion = .established ∧
        f.isWearingEmblemBadge = .established)) ∧
    (art10PermittedUseModel.expected f = .negated ↔
      f.isCredentialItem1 = .negated ∧
      f.isLicenseItem2 = .negated ∧
      f.isIdOrPassportItem3 = .negated ∧
      f.isAgencyOrArmedForcesInsignia = .negated ∧
      (f.isCitizen = .negated ∨
        f.isSolemnOccasion = .negated ∨
        f.isWearingEmblemBadge = .negated)) := by
  constructor
  · simp only [art10PermittedUseModel, LegalModel.withExpected, or_established_iff,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [art10PermittedUseModel, LegalModel.withExpected, FactStatus.or_eq_negated_iff,
      all_cons_negated, all_nil_negated, or_false]

/-! ## 第11条：外事活动与驻外机构对外使用国徽图案的两步授权程序 -/

@[legal_model] def art11Approver : LegalModel (List OrgId) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 11) "1"
    "外事活动和国家驻外使馆、领馆以及其他外交代表机构对外使用国徽图案的办法，由外交部规定，报国务院批准后施行。").literalModel
    "对外使用国徽图案的办法须经国务院批准后施行。"
    "前置起草制定主体为外交部。"
    [stateCouncilOrgId]

@[legal_model] def art11ApproverMap : EnumerationMapping art11Approver :=
  art11Approver.mapSingle "国务院"

@[legal_model, legal_organization_use] def art11ApproverRefs :
    OrganizationReferences art11ApproverMap :=
  art11ApproverMap.uniformOrgId stateCouncilOrgId

/-- 第11条对外使用办法生效程序核查输入。 -/
@[legal_model] structure Art11ForeignRuleFacts where
  isForeignAffairsOrDiplomaticUse : FactStatus
  prescribedByForeignMinistry : FactStatus
  approvedByStateCouncil : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11ForeignUseApprovalModel : LegalModel (Art11ForeignRuleFacts → FactStatus) :=
  art11Approver.withExpected
    (fun f =>
      FactStatus.all
        [f.isForeignAffairsOrDiplomaticUse, f.prescribedByForeignMinistry, f.approvedByStateCouncil])
    (conclusion := "外事活动和驻外外交代表机构对外使用国徽图案的办法，须由外交部规定且报国务院批准后方得施行，缺一不可。")
    (scopeNote := "仅核对第11条授权与批准程序完整性，不评价办法具体条款内容。")

theorem art11_two_stage_approval_iff (f : Art11ForeignRuleFacts) :
    (art11ForeignUseApprovalModel.expected f = .established ↔
      f.isForeignAffairsOrDiplomaticUse = .established ∧
      f.prescribedByForeignMinistry = .established ∧
      f.approvedByStateCouncil = .established) ∧
    (art11ForeignUseApprovalModel.expected f = .negated ↔
      f.isForeignAffairsOrDiplomaticUse = .negated ∨
      f.prescribedByForeignMinistry = .negated ∨
      f.approvedByStateCouncil = .negated) := by
  constructor
  · simp only [art11ForeignUseApprovalModel, LegalModel.withExpected,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [art11ForeignUseApprovalModel, LegalModel.withExpected,
      all_cons_negated, all_nil_negated, or_false]

/-! ## 第12条：本法规定范围以外悬挂或使用国徽图案的联合授权 -/

/-- 第12条明列可会同有关主管部门作出规定的两家办公厅。 -/
@[legal_model, legal_non_action] inductive Art12LeadOffice where
  | npcscGeneralOffice
  | stateCouncilGeneralOffice
  deriving DecidableEq, Repr

@[legal_model] def art12LeadOffices : LegalModel (List Art12LeadOffice) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 12) "1"
    "在本法规定的范围以外需要悬挂国徽或者使用国徽图案的，由全国人民代表大会常务委员会办公厅或者国务院办公厅会同有关主管部门规定。").literalModel
    "范围以外的悬挂或使用须由全国人大常委会办公厅或国务院办公厅之一牵头，并会同有关主管部门规定。"
    "两家办公厅择一即可，但均不得绕开“会同有关主管部门”要件。"
    [.npcscGeneralOffice, .stateCouncilGeneralOffice]

@[legal_model] def art12LeadOfficesMap : EnumerationMapping art12LeadOffices :=
  art12LeadOffices.mapAtoms
    [("全国人民代表大会常务委员会办公厅", .npcscGeneralOffice),
     ("国务院办公厅", .stateCouncilGeneralOffice)]

/-- 第12条范围外特别规定核查输入。 -/
@[legal_model] structure Art12ExtraScopeFacts where
  outsideStatutoryScopeNeed : FactStatus
  leadOfficeActs : Art12LeadOffice → FactStatus
  jointlyWithCompetentDepartment : FactStatus

@[legal_model] def art12ExtraScopeApprovalModel : LegalModel (Art12ExtraScopeFacts → FactStatus) :=
  art12LeadOffices.withExpected
    (fun f =>
      FactStatus.all
        [f.outsideStatutoryScopeNeed,
         anyOf art12LeadOffices.expected f.leadOfficeActs,
         f.jointlyWithCompetentDepartment])
    (conclusion := "在本法范围以外需要悬挂国徽或使用国徽图案的，须由全国人大常委会办公厅或国务院办公厅会同有关主管部门共同规定。")
    (scopeNote := "仅判断第12条程序权限，不替代具体主管部门的实质审核。")

theorem art12_extra_scope_iff (f : Art12ExtraScopeFacts) :
    (art12ExtraScopeApprovalModel.expected f = .established ↔
      f.outsideStatutoryScopeNeed = .established ∧
      (f.leadOfficeActs .npcscGeneralOffice = .established ∨
        f.leadOfficeActs .stateCouncilGeneralOffice = .established) ∧
      f.jointlyWithCompetentDepartment = .established) ∧
    (art12ExtraScopeApprovalModel.expected f = .negated ↔
      f.outsideStatutoryScopeNeed = .negated ∨
      (f.leadOfficeActs .npcscGeneralOffice = .negated ∧
        f.leadOfficeActs .stateCouncilGeneralOffice = .negated) ∨
      f.jointlyWithCompetentDepartment = .negated) := by
  constructor
  · simp [art12ExtraScopeApprovalModel, LegalModel.withExpected, art12LeadOffices,
      LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, anyOf_established_iff]
  · simp [art12ExtraScopeApprovalModel, LegalModel.withExpected, art12LeadOffices,
      LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false, anyOf_negated_iff]

/-- 任一办公厅单方决定而未会同有关主管部门，对任意需要性与办公厅主体均不满足第12条联合授权程序。 -/
theorem art12_unilateral_office_insufficient (need : FactStatus) (lead : Art12LeadOffice → FactStatus) :
    art12ExtraScopeApprovalModel.expected ⟨need, lead, .negated⟩ = .negated := by
  exact (art12_extra_scope_iff _).2.mpr (Or.inr (Or.inr rfl))

/-! ## 第13条：国徽及其图案的四类禁止用途 -/

/-- 第13条明列的六项禁止用途（覆盖第（一）至（四）项）。 -/
@[legal_model, legal_non_action] inductive ProhibitedEmblemUse where
  | trademark
  | patentedDesign
  | commercialAd
  | dailyGoodsOrLivingDecor
  | privateCelebrationOrMourning
  | otherStateCouncilGoBannedOccasion
  deriving DecidableEq, Repr

@[legal_model] def prohibitedEmblemUses : LegalModel (List ProhibitedEmblemUse) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 13) "1"
    "国徽及其图案不得用于：\n（一）商标、授予专利权的外观设计、商业广告；\n（二）日常用品、日常生活的陈设布置；\n（三）私人庆吊活动；\n（四）国务院办公厅规定不得使用国徽及其图案的其他场合。").literalModel
    "国徽及其图案禁止用于商标、授予专利权的外观设计、商业广告、日常用品与生活陈设布置、私人庆吊活动以及国务院办公厅规定的其他禁用场合。"
    "实物国徽与国徽图案均受本条限制；破损污损不合规格的禁挂事由见第14条。"
    [.trademark, .patentedDesign, .commercialAd, .dailyGoodsOrLivingDecor,
     .privateCelebrationOrMourning, .otherStateCouncilGoBannedOccasion]

@[legal_model] def prohibitedEmblemUsesMap : EnumerationMapping prohibitedEmblemUses :=
  prohibitedEmblemUses.mapAtoms
    [("商标", .trademark),
     ("授予专利权的外观设计", .patentedDesign),
     ("商业广告", .commercialAd),
     ("日常用品、日常生活的陈设布置", .dailyGoodsOrLivingDecor),
     ("私人庆吊活动", .privateCelebrationOrMourning),
     ("国务院办公厅规定不得使用国徽及其图案的其他场合", .otherStateCouncilGoBannedOccasion)]

@[legal_model] def art13ProhibitedUseModel :
    LegalModel ((ProhibitedEmblemUse → FactStatus) → FactStatus) :=
  prohibitedEmblemUses.withExpected
    (fun u => anyOf prohibitedEmblemUses.expected u)
    (conclusion := "四项所列六类禁用情形任一成立即触发第13条禁止。")
    (scopeNote := "全部排除本条禁因不自动创设使用许可，仍须核对第4至12条依据。")

theorem art13_prohibited_iff (u : ProhibitedEmblemUse → FactStatus) :
    (art13ProhibitedUseModel.expected u = .established ↔
      ∃ k ∈ prohibitedEmblemUses.expected, u k = .established) ∧
    (art13ProhibitedUseModel.expected u = .negated ↔
      ∀ k ∈ prohibitedEmblemUses.expected, u k = .negated) := by
  simp [art13ProhibitedUseModel, LegalModel.withExpected, anyOf_established_iff, anyOf_negated_iff]

/-! ## 第15条：爱国主义教育、中小学教学与新闻媒体宣传职责 -/

/-- 第15条规定的两类具体履责主体（中小学、新闻媒体）及其双项职责。 -/
@[legal_model, legal_non_action] inductive Art15ActorKind where
  | primarySecondarySchool
  | newsMedia
  deriving DecidableEq, Repr

@[legal_model] def art15Actors : LegalModel (List Art15ActorKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 15) "2" "中小学应当教育学生了解国徽的历史和精神内涵。").literalModel
    "中小学负责教育学生了解国徽的历史和精神内涵；新闻媒体负责积极宣传国徽知识并引导正确使用国徽及其图案。"
    "第一款确立国徽为爱国主义教育重要内容，作为整体导向。"
    [.primarySecondarySchool, .newsMedia]
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 15) "1" "国徽应当作为爱国主义教育的重要内容。") "第一款总括定位。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 15) "3" "新闻媒体应当积极宣传国徽知识，引导公民和组织正确使用国徽及其图案。")
        "第三款规定新闻媒体双项宣传引导义务。"])

@[legal_model] def art15ActorsMap : EnumerationMapping art15Actors :=
  art15Actors.mapAtoms [("中小学", .primarySecondarySchool), ("新闻媒体", .newsMedia)]

@[legal_model] structure Art15EducationMediaFacts where
  isPrimarySecondarySchool : FactStatus
  teachesEmblemHistory : FactStatus
  teachesSpiritualConnotation : FactStatus
  isNewsMedia : FactStatus
  publicizesEmblemKnowledge : FactStatus
  guidesProperUse : FactStatus
  deriving DecidableEq, Repr

/-- 第15条：依次输出（中小学履行教学义务状态，新闻媒体履行宣传引导义务状态）。 -/
@[legal_model] def art15EducationMediaModel :
    LegalModel (Art15EducationMediaFacts → FactStatus × FactStatus) :=
  art15Actors.withExpected
    (fun f =>
      let schoolOk :=
        FactStatus.all [f.isPrimarySecondarySchool, f.teachesEmblemHistory, f.teachesSpiritualConnotation]
      let mediaOk :=
        FactStatus.all [f.isNewsMedia, f.publicizesEmblemKnowledge, f.guidesProperUse]
      (schoolOk, mediaOk))
    (conclusion := "中小学须同时教育学生了解国徽历史与精神内涵；新闻媒体须同时积极宣传国徽知识与引导公民和组织正确使用。")
    (scopeNote := "仅核对第15条第二、三款履责完整性，不涉及具体课程安排或行政处分。")

theorem art15_education_media_iff (f : Art15EducationMediaFacts) :
    ((art15EducationMediaModel.expected f).1 = .established ↔
      f.isPrimarySecondarySchool = .established ∧
      f.teachesEmblemHistory = .established ∧
      f.teachesSpiritualConnotation = .established) ∧
    ((art15EducationMediaModel.expected f).1 = .negated ↔
      f.isPrimarySecondarySchool = .negated ∨
      f.teachesEmblemHistory = .negated ∨
      f.teachesSpiritualConnotation = .negated) ∧
    ((art15EducationMediaModel.expected f).2 = .established ↔
      f.isNewsMedia = .established ∧
      f.publicizesEmblemKnowledge = .established ∧
      f.guidesProperUse = .established) ∧
    ((art15EducationMediaModel.expected f).2 = .negated ↔
      f.isNewsMedia = .negated ∨
      f.publicizesEmblemKnowledge = .negated ∨
      f.guidesProperUse = .negated) := by
  simp [art15EducationMediaModel, LegalModel.withExpected, FactStatus.all_eq_established_iff,
    all_cons_negated, all_nil_negated, or_false]

/-! ## 第17条：国徽管理的统筹协调与分环节监督管理分工 -/

/-- 第17条明列的四项国徽管理与监督职责类别。 -/
@[legal_model, legal_non_action] inductive EmblemSupervisionTask where
  | nationalCoordination
  | localAdminRegionCoordination
  | productionAndSaleSupervision
  | localDisplayUseRecoverySupervision
  deriving DecidableEq, Repr

@[legal_model] def emblemSupervisionTasks : LegalModel (List EmblemSupervisionTask) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 17) "1"
    "国务院办公厅统筹协调全国范围内国徽管理有关工作。地方各级人民政府统筹协调本行政区域内国徽管理有关工作。").literalModel
    "第17条将国徽管理明确划分为全国统筹、地方统筹、制作销售监管和本行政区域悬挂使用收回监管四项职能。"
    "各项职能归属不同法定主体，防止越权或监管缺位。"
    [.nationalCoordination, .localAdminRegionCoordination,
     .productionAndSaleSupervision, .localDisplayUseRecoverySupervision]
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 17) "2" "各级人民政府市场监督管理部门对国徽的制作和销售实施监督管理。")
        "第二款指定市场监督管理部门监管制作和销售。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 17) "3" "县级人民政府确定的部门对本行政区域内国徽的悬挂、使用和收回实施监督管理。")
        "第三款指定县级人民政府确定的部门监管本行政区域内悬挂、使用和收回。"])

@[legal_model] def emblemSupervisionTasksMap : EnumerationMapping emblemSupervisionTasks :=
  emblemSupervisionTasks.mapAtoms
    [("统筹协调全国范围内国徽管理有关工作", .nationalCoordination),
     ("统筹协调本行政区域内国徽管理有关工作", .localAdminRegionCoordination),
     ("对国徽的制作和销售实施监督管理", .productionAndSaleSupervision),
     ("对本行政区域内国徽的悬挂、使用和收回实施监督管理", .localDisplayUseRecoverySupervision)]

/-- 第17条明列的四类法定管理监督主体。 -/
@[legal_model, legal_non_action] inductive EmblemSupervisorKind where
  | stateCouncilGeneralOffice
  | localPeopleGovernment
  | marketRegulationDept
  | countyGovDesignatedDept
  deriving DecidableEq, Repr

@[legal_model] def emblemSupervisors : LegalModel (List EmblemSupervisorKind) :=
  emblemSupervisionTasks.withExpected
    [.stateCouncilGeneralOffice, .localPeopleGovernment,
     .marketRegulationDept, .countyGovDesignatedDept]
    (conclusion := "四类主体分别对应全国统筹、地方统筹、制作销售监管及本行政区域悬挂使用收回监管。")
    (scopeNote := "仅对应第17条明列主体，具体县级政府确定的部门依地方确定文件核实。")

@[legal_model] def emblemSupervisorsMap : EnumerationMapping emblemSupervisors :=
  emblemSupervisors.mapAtoms
    [("国务院办公厅", .stateCouncilGeneralOffice),
     ("地方各级人民政府", .localPeopleGovernment),
     ("各级人民政府市场监督管理部门", .marketRegulationDept),
     ("县级人民政府确定的部门", .countyGovDesignatedDept)]

@[legal_model, legal_organization_use] def emblemSupervisorsRefs :
    OrganizationReferences emblemSupervisorsMap :=
  emblemSupervisorsMap.orgRefs fun
    | .localPeopleGovernment => some (.organizationType localGovernmentType)
    | _ => none

/-- 第17条：判断特定主体在指定地域范围内对特定国徽管理任务是否具备法定职权。 -/
@[legal_model] def art17SupervisionModel :
    LegalModel (EmblemSupervisorKind → EmblemSupervisionTask → FactStatus → FactStatus) :=
  emblemSupervisionTasks.withExpected
    (fun sup task withinJurisdiction =>
      let matchesTask := match sup, task with
        | .stateCouncilGeneralOffice, .nationalCoordination => true
        | .localPeopleGovernment, .localAdminRegionCoordination => true
        | .marketRegulationDept, .productionAndSaleSupervision => true
        | .countyGovDesignatedDept, .localDisplayUseRecoverySupervision => true
        | _, _ => false
      (FactStatus.ofBool matchesTask).and withinJurisdiction)
    (conclusion := "四类主体与四项国徽管理监督职责一一对应，且地方及县级主体须在本行政区域管辖范围内履职。")
    (scopeNote := "市场监管部门不直接取代县级确定部门的悬挂收回监管，反之亦然（除非县级政府另行指定同一部门）。")

theorem art17_supervision_division_iff (sup : EmblemSupervisorKind)
    (task : EmblemSupervisionTask) (inScope : FactStatus) :
    (art17SupervisionModel.expected sup task inScope = .established ↔
      ((sup = .stateCouncilGeneralOffice ∧ task = .nationalCoordination) ∨
       (sup = .localPeopleGovernment ∧ task = .localAdminRegionCoordination) ∨
       (sup = .marketRegulationDept ∧ task = .productionAndSaleSupervision) ∨
       (sup = .countyGovDesignatedDept ∧ task = .localDisplayUseRecoverySupervision)) ∧
      inScope = .established) ∧
    (art17SupervisionModel.expected sup task inScope = .negated ↔
      ¬ ((sup = .stateCouncilGeneralOffice ∧ task = .nationalCoordination) ∨
         (sup = .localPeopleGovernment ∧ task = .localAdminRegionCoordination) ∨
         (sup = .marketRegulationDept ∧ task = .productionAndSaleSupervision) ∨
         (sup = .countyGovDesignatedDept ∧ task = .localDisplayUseRecoverySupervision)) ∨
      inScope = .negated) := by
  cases sup <;> cases task <;> cases inScope <;> decide

/-! ## 第18条：公共场合故意侮辱国徽的刑责与十五日以下拘留分流 -/

/-- 第18条明列的五种侮辱国徽行为方式。 -/
@[legal_model, legal_action] inductive EmblemInsultMeans where
  | burn | destroy | scribble | defile | trample
  deriving DecidableEq, Repr

@[legal_model] def emblemInsultMeans : LegalModel (List EmblemInsultMeans) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 18) "1"
    "在公共场合故意以焚烧、毁损、涂划、玷污、践踏等方式侮辱中华人民共和国国徽的，依法追究刑事责任；情节较轻的，由公安机关处以十五日以下拘留。").literalModel
    "第18条明列焚烧、毁损、涂划、玷污、践踏五种方式，并以“等方式”保留其他侮辱方式。"
    "须同时具备公共场合、故意与侮辱中华人民共和国国徽三项要件。"
    [.burn, .destroy, .scribble, .defile, .trample]

@[legal_model] def emblemInsultMeansMap : EnumerationMapping emblemInsultMeans :=
  emblemInsultMeans.mapAtoms
    [("焚烧", .burn), ("毁损", .destroy), ("涂划", .scribble),
     ("玷污", .defile), ("践踏", .trample)]

@[legal_model] def emblemInsultMeansActionAdapter :
    LegalModel (EmblemInsultMeans → List Shared.ActionVocabulary.Action) :=
  emblemInsultMeans.withExpected
    (fun _ => [.conduct])
    (conclusion := "五种方式在抽象动作层均属实施侮辱行为，具体主观故意与侮辱性由本条另核。")
    (scopeNote := "不从客观毁损行为直接推定故意。")

@[legal_model] def art18DetainingAuthority : LegalModel (List OrgType) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 18) "1" "公安机关").literalModel
    "情节较轻分支的行政拘留处罚主体限定为公安机关。"
    "不判断个案地域管辖。"
    [publicSecurityType]

@[legal_model] def art18DetainingAuthorityMap : EnumerationMapping art18DetainingAuthority :=
  art18DetainingAuthority.mapSingle "公安机关"

@[legal_model, legal_organization_use] def art18DetainingAuthorityRefs :
    OrganizationReferences art18DetainingAuthorityMap :=
  art18DetainingAuthorityMap.uniformOrgType publicSecurityType

/-- 第18条公共场合故意侮辱国徽行为事实输入。 -/
@[legal_model] structure Art18ConductFacts where
  publicPlace : FactStatus
  intentional : FactStatus
  insultsNationalEmblem : FactStatus
  specifiedMeans : EmblemInsultMeans → FactStatus
  otherMeans : FactStatus

/-- 第18条共同构成要件核查。 -/
@[legal_model] def art18CommonConditionModel : LegalModel (Art18ConductFacts → FactStatus) :=
  emblemInsultMeans.withExpected
    (fun c =>
      FactStatus.all
        [c.publicPlace, c.intentional, c.insultsNationalEmblem,
         (anyOf emblemInsultMeans.expected c.specifiedMeans).or c.otherMeans])
    (conclusion := "须同时核实公共场合、故意、侮辱中华人民共和国国徽及明列五种或其他侮辱方式。")
    (scopeNote := "非公共场合或过失损毁不满足本条共同构成要件。")

/-- 第18条：在共同构成要件成立时，按“情节较轻”分流输出（依法追究刑责，公安机关拘留分支）。 -/
@[legal_model] def art18InsultRouteModel :
    LegalModel (Art18ConductFacts → FactStatus → FactStatus × FactStatus) :=
  emblemInsultMeans.withExpected
    (fun c minor =>
      let base := art18CommonConditionModel.expected c
      (base.and minor.not, base.and minor))
    (conclusion := "共同构成要件成立时，非情节较轻进入刑责轨道，情节较轻进入公安机关十五日以下拘留轨道；共同要件已否定时两轨均否定；共同要件未核实时，已被情节判断排除的分支为否定，其余分支未定。")
    (scopeNote := "不替代刑法第299条定罪量刑或治安管理处罚具体裁量；注意本条未如国歌法第15条另设“警告”选项。")

/-- 第18条共同构成要件与分流轨道全称三态刻画（显式展开 `art18CommonConditionModel` 全部要件：
公共场合、故意、侮辱国徽、五类明列方式与兜底方式，覆盖刑责与拘留两项输出及三态保护）。 -/
theorem art18_route_iff (c : Art18ConductFacts) (minor : FactStatus) :
    (art18CommonConditionModel.expected c = .established ↔
      c.publicPlace = .established ∧
      c.intentional = .established ∧
      c.insultsNationalEmblem = .established ∧
      ((∃ m ∈ emblemInsultMeans.expected, c.specifiedMeans m = .established) ∨
       c.otherMeans = .established)) ∧
    (art18CommonConditionModel.expected c = .negated ↔
      c.publicPlace = .negated ∨
      c.intentional = .negated ∨
      c.insultsNationalEmblem = .negated ∨
      ((∀ m ∈ emblemInsultMeans.expected, c.specifiedMeans m = .negated) ∧
       c.otherMeans = .negated)) ∧
    ((art18InsultRouteModel.expected c minor).1 = .established ↔
      art18CommonConditionModel.expected c = .established ∧ minor = .negated) ∧
    ((art18InsultRouteModel.expected c minor).1 = .negated ↔
      art18CommonConditionModel.expected c = .negated ∨ minor = .established) ∧
    ((art18InsultRouteModel.expected c minor).2 = .established ↔
      art18CommonConditionModel.expected c = .established ∧ minor = .established) ∧
    ((art18InsultRouteModel.expected c minor).2 = .negated ↔
      art18CommonConditionModel.expected c = .negated ∨ minor = .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [art18CommonConditionModel, LegalModel.withExpected, FactStatus.all_eq_established_iff,
      or_established_iff, anyOf_established_iff]
  · simp [art18CommonConditionModel, LegalModel.withExpected, all_cons_negated, all_nil_negated, or_false,
      FactStatus.or_eq_negated_iff, anyOf_negated_iff]
  · simp [art18InsultRouteModel, LegalModel.withExpected, FactStatus.and_eq_established_iff,
      not_established_iff]
  · simp [art18InsultRouteModel, LegalModel.withExpected, and_negated_iff, not_negated_iff]
  · simp [art18InsultRouteModel, LegalModel.withExpected, FactStatus.and_eq_established_iff]
  · simp [art18InsultRouteModel, LegalModel.withExpected, and_negated_iff]

/-- 第18条较轻分支公安机关十五日以下拘留方案核查：未知机关（`none`）或 0 日/缺失日数保持未定；
已核定非公安机关或拟处 16 日及以上明确否定；公安机关 1 至 15 日合规。 -/
@[legal_model] def art18DetentionLimitModel :
    LegalModel (Option OrgType → Option Nat → FactStatus) :=
  art18DetainingAuthority.withExpected
    (fun issuer days =>
      let organOk : FactStatus := match issuer with
        | none => .undetermined
        | some o => FactStatus.ofBool (art18DetainingAuthority.expected.contains o)
      let daysOk : FactStatus := match days with
        | none => .undetermined
        | some n => if n == 0 then .undetermined else FactStatus.ofBool (decide (n ≤ 15))
      organOk.and daysOk)
    (conclusion := "“十五日以下”包含本数 15 日；公安机关拟处 1 至 15 日拘留合规；非公安机关或 16 日及以上拘留明确否定；未知机关（`none`）、0 日或缺失日数在无否定前提下保持未定。")
    (scopeNote := "独立于第18条违法构成要件检验处罚主体与拘留日数上限，不创设法定下限。")

theorem art18_detention_edges :
    art18DetentionLimitModel.expected (some publicSecurityType) (some 14) = .established ∧
    art18DetentionLimitModel.expected (some publicSecurityType) (some 15) = .established ∧
    art18DetentionLimitModel.expected (some publicSecurityType) (some 16) = .negated ∧
    art18DetentionLimitModel.expected (some localGovernmentType) (some 10) = .negated ∧
    art18DetentionLimitModel.expected none (some 10) = .undetermined ∧
    art18DetentionLimitModel.expected (some publicSecurityType) (some 0) = .undetermined ∧
    art18DetentionLimitModel.expected (some publicSecurityType) none = .undetermined := by
  decide

/-- 第18条拘留上限全称三态刻画：独立于违法构成要件，对任意可选机关与日数严格刻画合规、否定与未定三态。 -/
theorem art18_detention_limit_iff (issuer : Option OrgType) (days : Option Nat) :
    (art18DetentionLimitModel.expected issuer days = .established ↔
      issuer = some publicSecurityType ∧ ∃ n, days = some n ∧ 0 < n ∧ n ≤ 15) ∧
    (art18DetentionLimitModel.expected issuer days = .negated ↔
      (∃ o, issuer = some o ∧ o ≠ publicSecurityType) ∨
      (∃ n, days = some n ∧ 15 < n)) := by
  cases issuer with
  | none =>
    cases days with
    | none => simp [art18DetentionLimitModel, LegalModel.withExpected, FactStatus.and]
    | some n =>
      cases n with
      | zero => simp [art18DetentionLimitModel, LegalModel.withExpected, FactStatus.and]
      | succ k =>
        simp only [art18DetentionLimitModel, LegalModel.withExpected, beq_iff_eq, Nat.succ_ne_zero,
          ↓reduceIte, reduceCtorEq, false_and, iff_false, Option.some.injEq, exists_eq_left',
          exists_false, false_or]
        cases hle : decide (k + 1 ≤ 15)
        · simp_all [FactStatus.ofBool, FactStatus.and]; omega
        · simp_all [FactStatus.ofBool, FactStatus.and]
  | some o =>
    by_cases ho : o = publicSecurityType
    · subst ho
      cases days with
      | none =>
        simp [art18DetentionLimitModel, LegalModel.withExpected, art18DetainingAuthority,
          LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.ofBool, FactStatus.and]
      | some n =>
        cases n with
        | zero =>
          simp [art18DetentionLimitModel, LegalModel.withExpected, art18DetainingAuthority,
            LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.ofBool, FactStatus.and]
        | succ k =>
          simp only [art18DetentionLimitModel, LegalModel.withExpected, art18DetainingAuthority,
            LawSource.SourceText.literalModel, LegalModel.literal, List.contains_eq_mem,
            List.mem_singleton, decide_true, FactStatus.ofBool, beq_iff_eq, Nat.succ_ne_zero,
            ↓reduceIte, Option.some.injEq, true_and, exists_eq_left', Nat.zero_lt_succ]
          cases hle : decide (k + 1 ≤ 15)
          · simp_all [FactStatus.and]; omega
          · simp_all [FactStatus.and]
    · cases days with
      | none =>
        simp [art18DetentionLimitModel, LegalModel.withExpected, art18DetainingAuthority,
          LawSource.SourceText.literalModel, LegalModel.literal, ho, FactStatus.ofBool, FactStatus.and]
      | some n =>
        cases n with
        | zero =>
          simp [art18DetentionLimitModel, LegalModel.withExpected, art18DetainingAuthority,
            LawSource.SourceText.literalModel, LegalModel.literal, ho, FactStatus.ofBool, FactStatus.and]
        | succ k =>
          simp only [art18DetentionLimitModel, LegalModel.withExpected, art18DetainingAuthority,
            LawSource.SourceText.literalModel, LegalModel.literal, List.contains_eq_mem,
            List.mem_singleton, FactStatus.ofBool, beq_iff_eq, Nat.succ_ne_zero,
            ↓reduceIte, Option.some.injEq, ho, false_and, iff_false, exists_eq_left']
          cases decide (k + 1 ≤ 15) <;> simp [FactStatus.and, ho]

/-! ## 第19条：1991-10-01 原施行日与 2021-01-01 第二次修正施行日双边界 -/

/-- 第19条保留的原法施行日（1991 年 10 月 1 日）。 -/
@[legal_model] def originalCommencementDate : Ymd := ⟨1991, 10, 1⟩

/-- 2020-10-17 第二次修正决定的施行日（2021 年 1 月 1 日）。 -/
@[legal_model] def secondAmendmentEffectiveDate : Ymd := ⟨2021, 1, 1⟩

/-- 第19条：以精确 `Ymd` 分别输出（本法原施行日已到达，2020 年第二次修正版已施行）。 -/
@[legal_model] def art19CommencementModel : LegalModel (Ymd → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_021", "2021-01-01"⟩ (.ordinary 19) "1" "本法自1991年10月1日起施行。").literalModel
    "第19条正文保留原始施行日 1991 年 10 月 1 日，而 2020 年 10 月 17 日第二次修正决定自 2021 年 1 月 1 日起施行（例如第7条网站首页使用、第9条法定货币、第10条公民佩戴徽章及第17条监管分工均随该修正生效）。"
    "精确区分两处时间边界，避免将 1991-10-01 误当作 2020 年新增条款的生效起点；非法公历日期失败关闭为未定。"
    (fun d =>
      if !d.valid then (.undetermined, .undetermined)
      else (FactStatus.ofBool (originalCommencementDate.le d),
            FactStatus.ofBool (secondAmendmentEffectiveDate.le d)))
    (methods := [.literal, .historical])
    (assumptions := ["采用 `CnLaw.TimePeriod.Ymd` 公历日期校验，非法公历日期返回 `.undetermined`。"])
    (externalFacts := ["待核查行为或事件发生的实际公历日期。"])

theorem art19_dual_commencement_boundaries :
    art19CommencementModel.expected ⟨1991, 9, 30⟩ = (.negated, .negated) ∧
    art19CommencementModel.expected ⟨1991, 10, 1⟩ = (.established, .negated) ∧
    art19CommencementModel.expected ⟨2020, 12, 31⟩ = (.established, .negated) ∧
    art19CommencementModel.expected ⟨2021, 1, 1⟩ = (.established, .established) ∧
    art19CommencementModel.expected ⟨2021, 2, 29⟩ = (.undetermined, .undetermined) := by
  decide

/-- 第19条全称三态刻画：对任意日期 `d`，同时完整刻画原法施行与二次修正施行两项输出的成立、否定及非法日期未定保护。 -/
theorem art19_commencement_iff (d : Ymd) :
    ((art19CommencementModel.expected d).1 = .established ↔
      d.valid = true ∧ originalCommencementDate.le d = true) ∧
    ((art19CommencementModel.expected d).1 = .negated ↔
      d.valid = true ∧ originalCommencementDate.le d = false) ∧
    ((art19CommencementModel.expected d).2 = .established ↔
      d.valid = true ∧ secondAmendmentEffectiveDate.le d = true) ∧
    ((art19CommencementModel.expected d).2 = .negated ↔
      d.valid = true ∧ secondAmendmentEffectiveDate.le d = false) ∧
    (d.valid = false → art19CommencementModel.expected d = (.undetermined, .undetermined)) := by
  simp only [art19CommencementModel, LawSource.SourceText.literalModel, LegalModel.literal]
  cases hv : d.valid <;> cases h1 : originalCommencementDate.le d <;>
    cases h2 : secondAmendmentEffectiveDate.le d <;> simp [FactStatus.ofBool]

/-! ## 合成边界回归示例 -/

example :
    art11ForeignUseApprovalModel.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art11ForeignUseApprovalModel.expected ⟨.established, .established, .established⟩ = .established ∧
    art10PermittedUseModel.expected
      ⟨.negated, .negated, .negated, .negated, .established, .negated, .established⟩ = .negated ∧
    art10PermittedUseModel.expected
      ⟨.negated, .negated, .negated, .negated, .established, .established, .established⟩ = .established := by
  decide

end CnLaw.Semantics.Constitutional.NationalEmblem.PermittedUseProhibitionsAndLiability
