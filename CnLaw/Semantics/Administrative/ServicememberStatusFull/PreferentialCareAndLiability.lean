import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国军人地位和权益保障法》抚恤优待、法律责任与附则全章建模（第 45–47、49、51、54–56、58–59、63–65、70–71 条）

- 正式法名：《中华人民共和国军人地位和权益保障法》（`cn_04_075`）
- 版本与施行日：2021 年 6 月 10 日第十三届全国人民代表大会常务委员会第二十九次会议通过，
  中华人民共和国主席令第八十六号公布，自 2021 年 8 月 1 日起施行（edition: `"2021-08-01"`）
- 本模块覆盖条款：第 45、46、47、49、51、54、55、56、58、59、63、64、65、70、71 条（共 15 条；
  第 48、50、52、53、57、60、61、62、66、67、68、69 条已由既有模块 `CnLaw.Semantics.Administrative.ServicememberStatus.ServicememberStatus` 建模并登记，
  本模块不重复登记既有覆盖条文，并按三值 `Ymd` 补齐第 71 条正式深度覆盖登记，实现全法 71/71 条完整覆盖）

## 阅读导航
1. **抚恤优待（第 45–47、49、51、54–56、58–59 条）**：四类对象优待抚恤分轨、军人家属凭制发证件享受优待、
   公民普惠待遇与抚恤优待叠加非互斥、因战/因公/因病致残评残抚恤及符合条件安置、公立/军队/民营三类医疗机构优待义务与残疾军人特别保障、
   配偶自主就业创业与个体经营扶持、第 55 条六款子女教育优待梯度与病故军人子女缺口分化、光荣院/优抚医院“优先+优惠”与公办养老机构“同等条件优先安排”分流、
   严重生活困难救助慰问、特定生活困难帮扶与社会援助非强制鼓励。
2. **法律责任与附则（第 63–65、70–71 条）**：国家机关与军队单位公职人员渎职责令改正及处分、群团企事业社会组织不履行优待义务责令改正与处分边界、
   侵害荣誉名誉及荣誉标识的跨部门行政处理与精神损害赔偿、省/自治区/直辖市制定具体办法权限边界及 2021-08-01 三态施行日期边界。

## 待法学复核事项与模型边界
- **第 55 条第 3–6 款跨类子女优待梯度与缺口（待法学复核）**：第 55 条第 3 款高中/中职录取优待与第 6 款民办学校鼓励均明列“烈士、因公牺牲军人的子女”，
  未列“病故军人的子女”；第 4 款高校报考区分烈士子女加分等优待与因公牺牲/符合条件军人子女优先录取；第 5 款学生资助明列“烈士子女和符合规定条件的军人子女”。
  本模块显性证出该多档梯度与缺口差异（呼应既有模块第 52 条就业安置差异记录），具体定性留待法学复核。
- **第 64 条“依法给予处分”适用边界（待法学复核）**：第 64 条义务主体含企业事业单位、社会组织和其他组织，但对责任人员仅规定“依法给予处分”，
  未设“不适用处分的人员由有关主管部门依法予以处理”之兜底条款。本模型对“不适用处分范围人员”忠实输出 `.negated`，绝不擅自补写兜底罚则。
-/

namespace CnLaw.Semantics.Administrative.ServicememberStatusFull.PreferentialCareAndLiability

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值强克林逻辑合取成立充要辅助引理"]
private theorem fs_and_est (a b : FactStatus) :
    FactStatus.and a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑合取否定充要辅助引理"]
private theorem fs_and_neg (a b : FactStatus) :
    FactStatus.and a b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑析取成立充要辅助引理"]
private theorem fs_or_est (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑析取否定充要辅助引理"]
private theorem fs_or_neg (a b : FactStatus) :
    FactStatus.or a b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第 45 条：抚恤优待对象分轨保障 -/

/-- 第 45 条明列的四类抚恤优待与生活保障对象。 -/
@[legal_model, legal_non_action] inductive Art45CareSubject where
  | servicemember
  | militaryFamilyMember
  | bereavedOfMartyrDutyOrIllness
  | disabledServicemember
  deriving DecidableEq, Repr

/-- 第 45 条四类对象全集。 -/
@[legal_model] def art45SubjectsScope : LegalModel (List Art45CareSubject) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 45, "1"⟩, "国家和社会尊重军人、军人家庭为国防和军队建设做出的奉献和牺牲，优待军人、军人家属，抚恤优待烈士、因公牺牲军人、病故军人的遗属，保障残疾军人的生活。"⟩
    "第 45 条分轨确立对军人及军人家属的优待、对三类遗属的抚恤优待以及对残疾军人的生活保障。"
    "具体抚恤优待标准由国家按第 45 条第 2 款合理确定并逐步提高。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 45, "2"⟩, "国家建立抚恤优待保障体系，合理确定抚恤优待标准，逐步提高抚恤优待水平。"⟩
        "第 45 条第 2 款规定抚恤优待保障体系与逐步提高水平原则。"])
    [.servicemember, .militaryFamilyMember, .bereavedOfMartyrDutyOrIllness, .disabledServicemember]

/-- 第 45 条对象词项映射。 -/
@[legal_model] def art45SubjectsMapping : LegalModel.EnumerationMapping art45SubjectsScope :=
  art45SubjectsScope.mapAtoms
    [("军人", .servicemember),
     ("军人家属", .militaryFamilyMember),
     ("烈士、因公牺牲军人、病故军人的遗属", .bereavedOfMartyrDutyOrIllness),
     ("残疾军人", .disabledServicemember)]

/-- 第 45 条输出：优待保障、抚恤优待保障与残疾军人生活保障三轨状态。 -/
@[legal_model] structure Art45CareResult where
  preferentialTreatmentTrack : FactStatus
  pensionAndPreferentialTrack : FactStatus
  disabledLivelihoodGuaranteeTrack : FactStatus
  deriving DecidableEq, Repr

/-- 依第 45 条判定四类对象对应的优待、抚恤优待与生活保障轨道。 -/
@[legal_model] def art45EvaluateCareTrack
    (subject : Art45CareSubject) (statusVerified : FactStatus) : Art45CareResult :=
  match subject with
  | .servicemember | .militaryFamilyMember =>
    ⟨statusVerified, .negated, .negated⟩
  | .bereavedOfMartyrDutyOrIllness =>
    ⟨statusVerified, statusVerified, .negated⟩
  | .disabledServicemember =>
    ⟨statusVerified, .negated, statusVerified⟩

/-- 第 45 条模型绑定。 -/
@[legal_model] def art45CareTrackModel :
    LegalModel (Art45CareSubject → FactStatus → Art45CareResult) :=
  art45SubjectsScope.withExpected art45EvaluateCareTrack
    "军人及军人家属适用优待轨道；三类遗属适用抚恤优待轨道；残疾军人适用生活保障及军人优待轨道。"
    "三类遗属与残疾军人的具体抚恤金与优待标准详见第 48、49 条及《军人抚恤优待条例》。"

/-- 第 45 条全称三输出三态刻画。 -/
theorem art45_care_track_iff (s : Art45CareSubject) (v : FactStatus) :
    ((art45EvaluateCareTrack s v).preferentialTreatmentTrack = .established ↔ v = .established) ∧
    ((art45EvaluateCareTrack s v).preferentialTreatmentTrack = .negated ↔ v = .negated) ∧
    ((art45EvaluateCareTrack s v).pensionAndPreferentialTrack = .established ↔
      s = .bereavedOfMartyrDutyOrIllness ∧ v = .established) ∧
    ((art45EvaluateCareTrack s v).pensionAndPreferentialTrack = .negated ↔
      s ≠ .bereavedOfMartyrDutyOrIllness ∨ v = .negated) ∧
    ((art45EvaluateCareTrack s v).disabledLivelihoodGuaranteeTrack = .established ↔
      s = .disabledServicemember ∧ v = .established) ∧
    ((art45EvaluateCareTrack s v).disabledLivelihoodGuaranteeTrack = .negated ↔
      s ≠ .disabledServicemember ∨ v = .negated) := by
  cases s <;> simp [art45EvaluateCareTrack]

/-! ## 第 46 条：军人家属凭制发证件享受优待保障 -/

/-- 第 46 条输出：凭制发证件享受优待保障资格与国务院中央军委有关部门联合制定办法有效性。 -/
@[legal_model] structure Art46CertificateResult where
  preferentialAccessByCertificate : FactStatus
  jointDepartmentRulesValid : FactStatus
  deriving DecidableEq, Repr

/-- 依第 46 条判定军人家属凭有关部门制发证件享受优待保障资格及制定权限。 -/
@[legal_model] def art46EvaluateCertificate
    (isMilitaryFamilyMember
     holdsIssuedOfficialCertificate
     stateCouncilDeptParticipated
     cmcDeptParticipated : FactStatus) : Art46CertificateResult :=
  { preferentialAccessByCertificate :=
      FactStatus.and isMilitaryFamilyMember holdsIssuedOfficialCertificate
    jointDepartmentRulesValid :=
      FactStatus.and stateCouncilDeptParticipated cmcDeptParticipated }

/-- 第 46 条模型绑定。 -/
@[legal_model] def art46CertificateModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art46CertificateResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 46, "1"⟩, "军人家属凭有关部门制发的证件享受法律法规规定的优待保障。具体办法由国务院和中央军事委员会有关部门制定。"⟩
    "军人家属须同时具备军人家属身份并持有有关部门制发证件，方凭证明享受法定优待保障；具体办法由国务院和中央军委有关部门共同制定。"
    "证件遗失补办或电子凭证替代规则由具体办法规定。"
    art46EvaluateCertificate

/-- 第 46 条全称双输出三态刻画。 -/
theorem art46_certificate_iff (f c sc cmc : FactStatus) :
    ((art46EvaluateCertificate f c sc cmc).preferentialAccessByCertificate = .established ↔
      f = .established ∧ c = .established) ∧
    ((art46EvaluateCertificate f c sc cmc).preferentialAccessByCertificate = .negated ↔
      f = .negated ∨ c = .negated) ∧
    ((art46EvaluateCertificate f c sc cmc).jointDepartmentRulesValid = .established ↔
      sc = .established ∧ cmc = .established) ∧
    ((art46EvaluateCertificate f c sc cmc).jointDepartmentRulesValid = .negated ↔
      sc = .negated ∨ cmc = .negated) := by
  simp [art46EvaluateCertificate, fs_and_est, fs_and_neg]

/-! ## 第 47 条：公民普惠待遇与抚恤优待叠加不互斥原则 -/

/-- 第 47 条输出：公民普惠待遇保障、相应抚恤优待待遇保障以及双待遇同时叠加保障。 -/
@[legal_model] structure Art47DualEntitlementResult where
  universalCitizenBenefitGuaranteed : FactStatus
  preferentialPensionBenefitGuaranteed : FactStatus
  simultaneousDualEntitlement : FactStatus
  deriving DecidableEq, Repr

/-- 依第 47 条判定抚恤优待对象同时享有公民普惠待遇与相应抚恤优待待遇（严禁因享有优待而扣减普惠待遇）。 -/
@[legal_model] def art47EvaluateDualEntitlement
    (isPreferentialSubject
     eligibleForUniversalCitizenBenefit
     eligibleForCorrespondingPreferentialBenefit : FactStatus) : Art47DualEntitlementResult :=
  let u := FactStatus.and isPreferentialSubject eligibleForUniversalCitizenBenefit
  let p := FactStatus.and isPreferentialSubject eligibleForCorrespondingPreferentialBenefit
  { universalCitizenBenefitGuaranteed := u
    preferentialPensionBenefitGuaranteed := p
    simultaneousDualEntitlement := FactStatus.and u p }

/-- 第 47 条模型绑定。 -/
@[legal_model] def art47DualEntitlementModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Art47DualEntitlementResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 47, "1"⟩, "各级人民政府应当保障抚恤优待对象享受公民普惠待遇，同时享受相应的抚恤优待待遇。"⟩
    "抚恤优待对象享有公民普惠待遇与相应抚恤优待待遇系叠加并存关系，取得抚恤优待绝不排斥或冲抵公民普惠待遇。"
    "各项普惠待遇自身法定资格仍依对应社会保障或公共服务规范核定。"
    art47EvaluateDualEntitlement

/-- 第 47 条全称三输出三态刻画：显性锁定双待遇叠加非互斥。 -/
theorem art47_dual_entitlement_iff (s u p : FactStatus) :
    ((art47EvaluateDualEntitlement s u p).universalCitizenBenefitGuaranteed = .established ↔
      s = .established ∧ u = .established) ∧
    ((art47EvaluateDualEntitlement s u p).universalCitizenBenefitGuaranteed = .negated ↔
      s = .negated ∨ u = .negated) ∧
    ((art47EvaluateDualEntitlement s u p).preferentialPensionBenefitGuaranteed = .established ↔
      s = .established ∧ p = .established) ∧
    ((art47EvaluateDualEntitlement s u p).preferentialPensionBenefitGuaranteed = .negated ↔
      s = .negated ∨ p = .negated) ∧
    ((art47EvaluateDualEntitlement s u p).simultaneousDualEntitlement = .established ↔
      s = .established ∧ u = .established ∧ p = .established) ∧
    ((art47EvaluateDualEntitlement s u p).simultaneousDualEntitlement = .negated ↔
      s = .negated ∨ u = .negated ∨ p = .negated) := by
  cases s <;> cases u <;> cases p <;> simp [art47EvaluateDualEntitlement, FactStatus.and]

/-! ## 第 49 条：军人残疾抚恤制度与符合条件安置 -/

/-- 第 49 条第 2 款明列的三类法定致残原因与范围外对照。 -/
@[legal_model, legal_non_action] inductive Art49DisabilityCause where
  | combat
  | onDuty
  | illness
  /-- 范围外对照组：非因战、因公、因病致残。 -/
  | otherNonStatutoryCause
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于验证第 49 条第 2 款因战/因公/因病致残封闭列举边界的对照组，非条文明列原因"]
  Art49DisabilityCause.otherNonStatutoryCause

/-- 第 49 条第 2 款法定致残原因全集。 -/
@[legal_model] def art49CausesScope : LegalModel (List Art49DisabilityCause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 49, "2"⟩, "军人因战、因公、因病致残的，按照国家有关规定评定残疾等级并颁发证件，享受残疾抚恤金和其他待遇，符合规定条件的以安排工作、供养、退休等方式妥善安置。"⟩
    "军人因战、因公、因病致残的，按规定评定残疾等级、颁发证件并享受残疾抚恤金和其他待遇；叠加符合规定条件的，以安排工作、供养、退休等方式妥善安置。"
    "各等级评残标准（一级至十级）与因病评残等级限制由《军人抚恤优待条例》另行规定。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 49, "1"⟩, "国家实行军人残疾抚恤制度。"⟩
        "第 49 条第 1 款确立军人残疾抚恤制度。"])
    [.combat, .onDuty, .illness]

/-- 第 49 条致残原因词项映射。 -/
@[legal_model] def art49CausesMapping : LegalModel.EnumerationMapping art49CausesScope :=
  art49CausesScope.mapAtoms
    [("因战", .combat),
     ("因公", .onDuty),
     ("因病", .illness)]

/-- 第 49 条输出：评残发证及残疾抚恤金资格，以及符合规定条件妥善安置资格。 -/
@[legal_model] structure Art49DisabilityResult where
  gradeAssessmentCertAndPension : FactStatus
  properResettlementEligible : FactStatus
  deriving DecidableEq, Repr

/-- 依第 49 条判定军人致残后的评残抚恤及妥善安置资格。 -/
@[legal_model] def art49EvaluateDisability
    (wasServicemember : FactStatus)
    (cause : Art49DisabilityCause)
    (disabilityVerified
     meetsResettlementConditions : FactStatus) : Art49DisabilityResult :=
  let causeOk : FactStatus :=
    match cause with
    | .combat | .onDuty | .illness => .established
    | .otherNonStatutoryCause => .negated
  let base := FactStatus.and wasServicemember (FactStatus.and causeOk disabilityVerified)
  { gradeAssessmentCertAndPension := base
    properResettlementEligible := FactStatus.and base meetsResettlementConditions }

/-- 第 49 条模型绑定。 -/
@[legal_model] def art49DisabilityModel :
    LegalModel (FactStatus → Art49DisabilityCause → FactStatus → FactStatus → Art49DisabilityResult) :=
  art49CausesScope.withExpected art49EvaluateDisability
    "因战、因公、因病致残且核实致残事实的军人享有评残发证与残疾抚恤金；叠加符合规定条件方触发安排工作、供养、退休等妥善安置。"
    "非因战、因公、因病致残不触发本条军人残疾抚恤。"

/-- 第 49 条全称双输出三态刻画。 -/
theorem art49_disability_iff (m : FactStatus) (c : Art49DisabilityCause) (d r : FactStatus) :
    ((art49EvaluateDisability m c d r).gradeAssessmentCertAndPension = .established ↔
      m = .established ∧ c ≠ .otherNonStatutoryCause ∧ d = .established) ∧
    ((art49EvaluateDisability m c d r).gradeAssessmentCertAndPension = .negated ↔
      m = .negated ∨ c = .otherNonStatutoryCause ∨ d = .negated) ∧
    ((art49EvaluateDisability m c d r).properResettlementEligible = .established ↔
      m = .established ∧ c ≠ .otherNonStatutoryCause ∧ d = .established ∧ r = .established) ∧
    ((art49EvaluateDisability m c d r).properResettlementEligible = .negated ↔
      m = .negated ∨ c = .otherNonStatutoryCause ∨ d = .negated ∨ r = .negated) := by
  cases c <;> simp [art49EvaluateDisability, fs_and_est, fs_and_neg, and_assoc, or_assoc]

/-! ## 第 51 条：公立、军队与民营医疗机构优待义务分化及残疾军人特别保障 -/

/-- 第 51 条区分的三类医疗机构。 -/
@[legal_model, legal_non_action] inductive Art51MedicalInstitution where
  | militaryHospital
  | publicHospital
  | privateHospital
  deriving DecidableEq, Repr

/-- 第 51 条三类医疗机构全集。 -/
@[legal_model] def art51InstitutionsScope : LegalModel (List Art51MedicalInstitution) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 51, "1"⟩, "公立医疗机构应当为军人就医提供优待服务。军人家属和烈士、因公牺牲军人、病故军人的遗属，在军队医疗机构和公立医疗机构就医享受医疗优待。"⟩
    "第 51 条区分军队医疗机构、公立医疗机构（法定优待）与民营医疗机构（国家鼓励而非强制）。"
    "军人自身在军队医疗机构的免费医疗已由第 36 条第 1 款另行保障。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 51, "2"⟩, "国家鼓励民营医疗机构为军人、军人家属和烈士、因公牺牲军人、病故军人的遗属就医提供优待服务。"⟩
        "第 51 条第 2 款明确民营医疗机构优待为国家鼓励而非强制义务。"])
    [.militaryHospital, .publicHospital, .privateHospital]

/-- 第 51 条医疗机构词项映射。 -/
@[legal_model] def art51InstitutionsMapping : LegalModel.EnumerationMapping art51InstitutionsScope :=
  art51InstitutionsScope.mapAtoms
    [("军队医疗机构", .militaryHospital),
     ("公立医疗机构", .publicHospital),
     ("民营医疗机构", .privateHospital)]

/-- 第 51 条区分的三类就医主体。 -/
@[legal_model, legal_non_action] inductive Art51PatientKind where
  | activeServicemember
  | familyOrThreeBereaved
  | disabledServicemember
  deriving DecidableEq, Repr

/-- 第 51 条三类就医主体全集。 -/
@[legal_model] def art51PatientsScope : LegalModel (List Art51PatientKind) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 51, "3"⟩, "国家和社会对残疾军人的医疗依法给予特别保障。"⟩
    "第 51 条三款分别规范军人、军人家属及三类遗属、残疾军人的就医优待与特别保障。"
    "残疾军人同时受第 51 条第 3 款特别保障。"
    (methods := [.literal, .systematic])
    (supporting := [
      art51InstitutionsScope.asRelatedSupport "第 51 条第 1 款规范军人、军人家属及三类遗属在公立和军队医疗机构的优待。"])
    [.activeServicemember, .familyOrThreeBereaved, .disabledServicemember]

/-- 第 51 条就医主体词项映射。 -/
@[legal_model] def art51PatientsMapping : LegalModel.EnumerationMapping art51PatientsScope :=
  art51PatientsScope.mapAtoms
    [("军人", .activeServicemember),
     ("军人家属和烈士、因公牺牲军人、病故军人的遗属", .familyOrThreeBereaved),
     ("残疾军人", .disabledServicemember)]

/-- 第 51 条输出：法定强制医疗优待、民营机构国家鼓励优待与残疾军人特别医疗保障。 -/
@[legal_model] structure Art51MedicalPreferenceResult where
  mandatoryPreferentialCare : FactStatus
  privateInstitutionEncouraged : FactStatus
  disabledSpecialMedicalGuarantee : FactStatus
  deriving DecidableEq, Repr

/-- 依第 51 条三款判定医疗机构与就医主体对应的强制优待、鼓励优待及残疾军人特别保障。 -/
@[legal_model] def art51EvaluateMedicalPreference
    (inst : Art51MedicalInstitution)
    (patient : Art51PatientKind)
    (statusVerified : FactStatus) : Art51MedicalPreferenceResult :=
  let mandatory : FactStatus :=
    match inst, patient with
    | .publicHospital, .activeServicemember => statusVerified
    | .publicHospital, .familyOrThreeBereaved => statusVerified
    | .militaryHospital, .familyOrThreeBereaved => statusVerified
    | .militaryHospital, .activeServicemember => statusVerified
    | .publicHospital, .disabledServicemember => statusVerified
    | .militaryHospital, .disabledServicemember => statusVerified
    | .privateHospital, _ => .negated
  let encouraged : FactStatus :=
    match inst with
    | .privateHospital => statusVerified
    | .militaryHospital | .publicHospital => .negated
  let specialDisabled : FactStatus :=
    match patient with
    | .disabledServicemember => statusVerified
    | .activeServicemember | .familyOrThreeBereaved => .negated
  { mandatoryPreferentialCare := mandatory
    privateInstitutionEncouraged := encouraged
    disabledSpecialMedicalGuarantee := specialDisabled }

/-- 第 51 条三款模型绑定。 -/
@[legal_model] def art51MedicalPreferenceModel :
    LegalModel (Art51MedicalInstitution → Art51PatientKind → FactStatus → Art51MedicalPreferenceResult) :=
  art51InstitutionsScope.withExpected art51EvaluateMedicalPreference
    "公立与军队医疗机构负法定医疗优待义务；民营医疗机构仅为国家鼓励对象、不负本条强制义务；残疾军人另享国家和社会依法给予的医疗特别保障。"
    "军队医疗机构对现役军人的免费医疗保障与第 36 条第 1 款一致；本条第 2 款民营医疗机构鼓励不转化为强制罚则。"

/-- 第 51 条全称三输出三态刻画：锁定民营机构非强制边界与残疾军人特别保障专属边界。 -/
theorem art51_medical_preference_iff
    (i : Art51MedicalInstitution) (p : Art51PatientKind) (v : FactStatus) :
    ((art51EvaluateMedicalPreference i p v).mandatoryPreferentialCare = .established ↔
      i ≠ .privateHospital ∧ v = .established) ∧
    ((art51EvaluateMedicalPreference i p v).mandatoryPreferentialCare = .negated ↔
      i = .privateHospital ∨ v = .negated) ∧
    ((art51EvaluateMedicalPreference i p v).privateInstitutionEncouraged = .established ↔
      i = .privateHospital ∧ v = .established) ∧
    ((art51EvaluateMedicalPreference i p v).privateInstitutionEncouraged = .negated ↔
      i ≠ .privateHospital ∨ v = .negated) ∧
    ((art51EvaluateMedicalPreference i p v).disabledSpecialMedicalGuarantee = .established ↔
      p = .disabledServicemember ∧ v = .established) ∧
    ((art51EvaluateMedicalPreference i p v).disabledSpecialMedicalGuarantee = .negated ↔
      p ≠ .disabledServicemember ∨ v = .negated) := by
  cases i <;> cases p <;> simp [art51EvaluateMedicalPreference]

/-! ## 第 54 条：军人配偶自主就业创业与个体经营扶持 -/

/-- 第 54 条输出：自主就业创业鼓励扶持与个体经营国家优惠政策支持。 -/
@[legal_model] structure Art54SpouseSelfEmploymentResult where
  selfEmploymentAndStartupSupport : FactStatus
  soleProprietorshipTaxOrPolicyPreference : FactStatus
  deriving DecidableEq, Repr

/-- 依第 54 条判定军人配偶自主就业创业及从事个体经营的扶持资格。 -/
@[legal_model] def art54EvaluateSpouseSelfEmployment
    (isMilitarySpouse engagesInSoleProprietorship : FactStatus) :
    Art54SpouseSelfEmploymentResult :=
  { selfEmploymentAndStartupSupport := isMilitarySpouse
    soleProprietorshipTaxOrPolicyPreference :=
      FactStatus.and isMilitarySpouse engagesInSoleProprietorship }

/-- 第 54 条模型绑定。 -/
@[legal_model] def art54SpouseSelfEmploymentModel :
    LegalModel (FactStatus → FactStatus → Art54SpouseSelfEmploymentResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 54, "1"⟩, "国家鼓励和扶持军人配偶自主就业、自主创业。军人配偶从事个体经营的，按照国家有关优惠政策给予支持。"⟩
    "军人配偶普遍受国家鼓励扶持自主就业创业；从事个体经营的，另按国家有关优惠政策给予支持。"
    "具体税收减免与创业贷款额度依财政部、税务总局等部门优惠政策执行。"
    art54EvaluateSpouseSelfEmployment

/-- 第 54 条全称双输出三态刻画。 -/
theorem art54_spouse_self_employment_iff (s p : FactStatus) :
    ((art54EvaluateSpouseSelfEmployment s p).selfEmploymentAndStartupSupport = .established ↔ s = .established) ∧
    ((art54EvaluateSpouseSelfEmployment s p).selfEmploymentAndStartupSupport = .negated ↔ s = .negated) ∧
    ((art54EvaluateSpouseSelfEmployment s p).soleProprietorshipTaxOrPolicyPreference = .established ↔
      s = .established ∧ p = .established) ∧
    ((art54EvaluateSpouseSelfEmployment s p).soleProprietorshipTaxOrPolicyPreference = .negated ↔
      s = .negated ∨ p = .negated) := by
  simp [art54EvaluateSpouseSelfEmployment, fs_and_est, fs_and_neg]

/-! ## 第 55 条：军人子女教育优待六款全景与跨类子女梯度分化 -/

/-- 第 55 条第 2 款明列的义务教育及普惠性幼儿园七类合法入学地点。 -/
@[legal_model, legal_non_action] inductive Art55EnrollmentLocation where
  | childHukouPlace
  | parentHukouPlace
  | paternalGrandparentHukouPlace
  | maternalGrandparentHukouPlace
  | otherLegalGuardianHukouPlace
  | parentResidencePlace
  | militaryUnitStationPlace
  deriving DecidableEq, Repr

/-- 第 55 条第 2 款七类入学地点全集。 -/
@[legal_model] def art55LocationsScope : LegalModel (List Art55EnrollmentLocation) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 55, "2"⟩, "军人子女入读公办义务教育阶段学校和普惠性幼儿园，可以在本人、父母、祖父母、外祖父母或者其他法定监护人户籍所在地，或者父母居住地、部队驻地入学，享受当地军人子女教育优待政策。"⟩
    "军人子女入读公办义务教育阶段学校和普惠性幼儿园可在七类法定户籍地、居住地或部队驻地入学并享受当地教育优待政策。"
    "具体划片与学籍办理流程由当地教育行政部门依优待政策执行。"
    [.childHukouPlace, .parentHukouPlace, .paternalGrandparentHukouPlace,
     .maternalGrandparentHukouPlace, .otherLegalGuardianHukouPlace,
     .parentResidencePlace, .militaryUnitStationPlace]

/-- 第 55 条第 2 款入学地点词项映射。 -/
@[legal_model] def art55LocationsMapping : LegalModel.EnumerationMapping art55LocationsScope :=
  art55LocationsScope.mapAtoms
    [("本人", .childHukouPlace),
     ("父母", .parentHukouPlace),
     ("祖父母", .paternalGrandparentHukouPlace),
     ("外祖父母", .maternalGrandparentHukouPlace),
     ("其他法定监护人户籍所在地", .otherLegalGuardianHukouPlace),
     ("父母居住地", .parentResidencePlace),
     ("部队驻地", .militaryUnitStationPlace)]

/-- 第 55 条第 3–6 款涉及的五类子女身份分类（含病故军人子女以显性检验跨款缺口）。 -/
@[legal_model, legal_non_action] inductive Art55ChildCategory where
  | martyrChild
  | diedOnDutyChild
  | qualifyingServicememberChild
  | generalServicememberChild
  /-- 对照组：病故军人子女（第 55 条第 3–6 款均未明文列举，留待法学复核）。 -/
  | diedOfIllnessChild
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于显性检验第 55 条第 3–6 款未明列病故军人子女之跨条差异，非第 55 条明列主体"]
  Art55ChildCategory.diedOfIllnessChild

/-- 第 55 条第 3–6 款明列的四类子女主体集合。 -/
@[legal_model] def art55ChildCategoriesScope : LegalModel (List Art55ChildCategory) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 55, "3"⟩, "军人子女报考普通高中、中等职业学校，同等条件下优先录取；烈士、因公牺牲军人的子女和符合规定条件的军人子女，按照当地军人子女教育优待政策享受录取等方面的优待。"⟩
    "第 55 条第 3–6 款按烈士子女、因公牺牲军人子女、符合规定条件军人子女与一般军人子女分设多档升学录取、加分、资助及民办学校鼓励优待；均未明列病故军人子女。"
    "对照第 50、57、60、61、68 条并列三类遗属之体例，本条与第 52 条均未单列病故军人子女/遗属，具体定性留待法学复核。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 55, "1"⟩, "国家对军人子女予以教育优待。地方各级人民政府及其有关部门应当为军人子女提供当地优质教育资源，创造接受良好教育的条件。"⟩
        "第 55 条第 1 款确立军人子女教育优待总原则。",
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 55, "4"⟩, "因公牺牲军人的子女和符合规定条件的军人子女报考高等学校，按照国家有关规定优先录取；烈士子女享受加分等优待。"⟩
        "第 55 条第 4 款区分高校报考优先录取与烈士子女加分等优待。",
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 55, "5"⟩, "烈士子女和符合规定条件的军人子女按照规定享受奖学金、助学金和有关费用免除等学生资助政策。"⟩
        "第 55 条第 5 款规定学生资助适用烈士子女与符合规定条件军人子女。",
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 55, "6"⟩, "国家鼓励和扶持具备条件的民办学校，为军人子女和烈士、因公牺牲军人的子女提供教育优待。"⟩
        "第 55 条第 6 款规定鼓励扶持民办学校提供教育优待。"])
    [.martyrChild, .diedOnDutyChild, .qualifyingServicememberChild, .generalServicememberChild]

/-- 第 55 条子女类别词项映射。 -/
@[legal_model] def art55ChildCategoriesMapping :
    LegalModel.EnumerationMapping art55ChildCategoriesScope :=
  art55ChildCategoriesScope.mapAtoms
    [("烈士", .martyrChild),
     ("因公牺牲军人的子女", .diedOnDutyChild),
     ("符合规定条件的军人子女", .qualifyingServicememberChild),
     ("军人子女", .generalServicememberChild)]

/-- 第 55 条输出：六款分阶段教育优待状态。 -/
@[legal_model] structure Art55EducationResult where
  /-- 第 2 款：公办义务教育及普惠性幼儿园七地入学优待。 -/
  compulsoryAndPreschoolAccess : FactStatus
  /-- 第 3 款前句：普通高中/中职同等条件优先录取。 -/
  highSchoolEqualPriority : FactStatus
  /-- 第 3 款后句：普通高中/中职当地政策录取等方面优待。 -/
  highSchoolPolicyPreference : FactStatus
  /-- 第 4 款前句：高校报考按国家规定优先录取。 -/
  collegePriorityAdmission : FactStatus
  /-- 第 4 款后句：高校报考加分等优待（专属烈士子女）。 -/
  collegeBonusScorePreference : FactStatus
  /-- 第 5 款：奖学金、助学金及费用免除等学生资助政策。 -/
  studentFinancialAid : FactStatus
  /-- 第 6 款：具备条件的民办学校教育优待鼓励扶持（非强制）。 -/
  privateSchoolEncouraged : FactStatus
  deriving DecidableEq, Repr

/-- 依第 55 条六款忠实计算各子女类别在不同教育阶段的法定优待状态。
第 6 款民办学校鼓励扶持须同时具备法定子女资格与“具备条件的民办学校”要件。 -/
@[legal_model] def art55EvaluateEducation
    (child : Art55ChildCategory)
    (location : Art55EnrollmentLocation)
    (equalConditionsMet
     identityVerified
     privateSchoolMeetsConditions : FactStatus) : Art55EducationResult :=
  let locOk : FactStatus :=
    match location with
    | .childHukouPlace | .parentHukouPlace | .paternalGrandparentHukouPlace
    | .maternalGrandparentHukouPlace | .otherLegalGuardianHukouPlace
    | .parentResidencePlace | .militaryUnitStationPlace => .established
  let privateSchoolOk := FactStatus.and identityVerified privateSchoolMeetsConditions
  match child with
  | .martyrChild =>
    { compulsoryAndPreschoolAccess := FactStatus.and identityVerified locOk
      highSchoolEqualPriority := FactStatus.and identityVerified equalConditionsMet
      highSchoolPolicyPreference := identityVerified
      collegePriorityAdmission := .negated
      collegeBonusScorePreference := identityVerified
      studentFinancialAid := identityVerified
      privateSchoolEncouraged := privateSchoolOk }
  | .diedOnDutyChild =>
    { compulsoryAndPreschoolAccess := FactStatus.and identityVerified locOk
      highSchoolEqualPriority := FactStatus.and identityVerified equalConditionsMet
      highSchoolPolicyPreference := identityVerified
      collegePriorityAdmission := identityVerified
      collegeBonusScorePreference := .negated
      studentFinancialAid := .negated
      privateSchoolEncouraged := privateSchoolOk }
  | .qualifyingServicememberChild =>
    { compulsoryAndPreschoolAccess := FactStatus.and identityVerified locOk
      highSchoolEqualPriority := FactStatus.and identityVerified equalConditionsMet
      highSchoolPolicyPreference := identityVerified
      collegePriorityAdmission := identityVerified
      collegeBonusScorePreference := .negated
      studentFinancialAid := identityVerified
      privateSchoolEncouraged := privateSchoolOk }
  | .generalServicememberChild =>
    { compulsoryAndPreschoolAccess := FactStatus.and identityVerified locOk
      highSchoolEqualPriority := FactStatus.and identityVerified equalConditionsMet
      highSchoolPolicyPreference := .negated
      collegePriorityAdmission := .negated
      collegeBonusScorePreference := .negated
      studentFinancialAid := .negated
      privateSchoolEncouraged := privateSchoolOk }
  | .diedOfIllnessChild =>
    { compulsoryAndPreschoolAccess := .negated
      highSchoolEqualPriority := .negated
      highSchoolPolicyPreference := .negated
      collegePriorityAdmission := .negated
      collegeBonusScorePreference := .negated
      studentFinancialAid := .negated
      privateSchoolEncouraged := .negated }

/-- 第 55 条六款模型绑定。 -/
@[legal_model] def art55EducationModel :
    LegalModel (Art55ChildCategory → Art55EnrollmentLocation → FactStatus → FactStatus → FactStatus → Art55EducationResult) :=
  art55ChildCategoriesScope.withExpected art55EvaluateEducation
    "按第 55 条第 2–6 款原文忠实区分五类子女在义务教育、高中/中职、高校录取/加分、学生资助与具备条件的民办学校鼓励中的法定档次与明文缺口。"
    "病故军人子女及因公牺牲军人子女在部分款项未明文列入，是否由《军人抚恤优待条例》或地方政策补足留待法学复核；第 6 款民办学校是否“具备条件”保留为三值外部输入。"

/-- 第 55 条全称七输出三态刻画：锁定各学段优待的充要边界、烈士加分专属边界与第 6 款民办学校具备条件要件。 -/
theorem art55_education_iff
    (c : Art55ChildCategory) (loc : Art55EnrollmentLocation)
    (eqCond v privSchoolQual : FactStatus) :
    ((art55EvaluateEducation c loc eqCond v privSchoolQual).compulsoryAndPreschoolAccess = .established ↔
      c ≠ .diedOfIllnessChild ∧ v = .established) ∧
    ((art55EvaluateEducation c loc eqCond v privSchoolQual).compulsoryAndPreschoolAccess = .negated ↔
      c = .diedOfIllnessChild ∨ v = .negated) ∧
    ((art55EvaluateEducation c loc eqCond v privSchoolQual).highSchoolEqualPriority = .established ↔
      c ≠ .diedOfIllnessChild ∧ v = .established ∧ eqCond = .established) ∧
    ((art55EvaluateEducation c loc eqCond v privSchoolQual).highSchoolEqualPriority = .negated ↔
      c = .diedOfIllnessChild ∨ v = .negated ∨ eqCond = .negated) ∧
    ((art55EvaluateEducation c loc eqCond v privSchoolQual).highSchoolPolicyPreference = .established ↔
      (c = .martyrChild ∨ c = .diedOnDutyChild ∨ c = .qualifyingServicememberChild) ∧ v = .established) ∧
    ((art55EvaluateEducation c loc eqCond v privSchoolQual).highSchoolPolicyPreference = .negated ↔
      (c = .generalServicememberChild ∨ c = .diedOfIllnessChild) ∨ v = .negated) ∧
    ((art55EvaluateEducation c loc eqCond v privSchoolQual).collegePriorityAdmission = .established ↔
      (c = .diedOnDutyChild ∨ c = .qualifyingServicememberChild) ∧ v = .established) ∧
    ((art55EvaluateEducation c loc eqCond v privSchoolQual).collegePriorityAdmission = .negated ↔
      (c ≠ .diedOnDutyChild ∧ c ≠ .qualifyingServicememberChild) ∨ v = .negated) ∧
    ((art55EvaluateEducation c loc eqCond v privSchoolQual).collegeBonusScorePreference = .established ↔
      c = .martyrChild ∧ v = .established) ∧
    ((art55EvaluateEducation c loc eqCond v privSchoolQual).collegeBonusScorePreference = .negated ↔
      c ≠ .martyrChild ∨ v = .negated) ∧
    ((art55EvaluateEducation c loc eqCond v privSchoolQual).studentFinancialAid = .established ↔
      (c = .martyrChild ∨ c = .qualifyingServicememberChild) ∧ v = .established) ∧
    ((art55EvaluateEducation c loc eqCond v privSchoolQual).studentFinancialAid = .negated ↔
      (c ≠ .martyrChild ∧ c ≠ .qualifyingServicememberChild) ∨ v = .negated) ∧
    ((art55EvaluateEducation c loc eqCond v privSchoolQual).privateSchoolEncouraged = .established ↔
      c ≠ .diedOfIllnessChild ∧ v = .established ∧ privSchoolQual = .established) ∧
    ((art55EvaluateEducation c loc eqCond v privSchoolQual).privateSchoolEncouraged = .negated ↔
      c = .diedOfIllnessChild ∨ v = .negated ∨ privSchoolQual = .negated) := by
  cases c <;> cases loc <;> simp [art55EvaluateEducation, fs_and_est, fs_and_neg]

/-- 第 55 条第 6 款反例：一般军人子女身份已核，但民办学校明确不具备条件或是否具备条件仍待核时，
`privateSchoolEncouraged` 分别输出 `.negated` 与 `.undetermined`，不得仅凭子女身份即直接判为成立。 -/
theorem art55p6_unqualified_or_undetermined_private_school_counterexample
    (loc : Art55EnrollmentLocation) (eqCond : FactStatus) :
    (art55EvaluateEducation .generalServicememberChild loc eqCond .established .negated).privateSchoolEncouraged = .negated ∧
    (art55EvaluateEducation .generalServicememberChild loc eqCond .established .undetermined).privateSchoolEncouraged = .undetermined := by
  cases loc <;> simp [art55EvaluateEducation, FactStatus.and]

/-- 第 55 条跨类分化定理：显性证出烈士子女（高校加分+资助）、因公牺牲军人子女（高校优先录取但第 5 款未单列资助）、
一般军人子女（无高中政策优待与高校优待）与病故军人子女（第 55 条各款未明文列入）四重法定分化。 -/
theorem art55_child_tier_and_illness_differentiation (loc : Art55EnrollmentLocation) :
    let m := art55EvaluateEducation .martyrChild loc .established .established .established
    let d := art55EvaluateEducation .diedOnDutyChild loc .established .established .established
    let g := art55EvaluateEducation .generalServicememberChild loc .established .established .established
    let i := art55EvaluateEducation .diedOfIllnessChild loc .established .established .established
    m.collegeBonusScorePreference = .established ∧
    m.studentFinancialAid = .established ∧
    d.collegePriorityAdmission = .established ∧
    d.collegeBonusScorePreference = .negated ∧
    d.studentFinancialAid = .negated ∧
    g.highSchoolEqualPriority = .established ∧
    g.highSchoolPolicyPreference = .negated ∧
    i.highSchoolPolicyPreference = .negated ∧
    i.collegePriorityAdmission = .negated ∧
    i.studentFinancialAid = .negated := by
  cases loc <;> simp [art55EvaluateEducation, FactStatus.and]

/-! ## 第 56 条：光荣院/优抚医院优先优惠与公办养老机构同等条件优先安排 -/

/-- 第 56 条区分的两类国家/公办供养与养老机构。 -/
@[legal_model, legal_non_action] inductive Art56CareInstitution where
  | honorHomeOrPreferentialHospital
  | publicEldercareInstitution
  deriving DecidableEq, Repr

/-- 第 56 条两类机构全集。 -/
@[legal_model] def art56InstitutionsScope : LegalModel (List Art56CareInstitution) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 56, "1"⟩, "军人家属和烈士、因公牺牲军人、病故军人的遗属，符合规定条件申请在国家兴办的光荣院、优抚医院集中供养、住院治疗、短期疗养的，享受优先、优惠待遇；申请到公办养老机构养老的，同等条件下优先安排。"⟩
    "第 56 条区分国家兴办的光荣院/优抚医院（符合规定条件享“优先、优惠”待遇）与公办养老机构（“同等条件下优先安排”，无“优惠”明文）。"
    "公办养老机构是否另设费用减免由地方政策另定，本模型忠实保留条文分化。"
    [.honorHomeOrPreferentialHospital, .publicEldercareInstitution]

/-- 第 56 条机构词项映射。 -/
@[legal_model] def art56InstitutionsMapping : LegalModel.EnumerationMapping art56InstitutionsScope :=
  art56InstitutionsScope.mapAtoms
    [("光荣院、优抚医院", .honorHomeOrPreferentialHospital),
     ("公办养老机构", .publicEldercareInstitution)]

/-- 第 56 条输出：优先安排待遇与优惠待遇两项独立结果。 -/
@[legal_model] structure Art56CareResult where
  priorityTreatment : FactStatus
  feeDiscountPreference : FactStatus
  deriving DecidableEq, Repr

/-- 依第 56 条判定两类机构的优先与优惠待遇分化。 -/
@[legal_model] def art56EvaluateCare
    (inst : Art56CareInstitution)
    (isFamilyOrThreeBereaved
     meetsHonorHomeConditions
     equalConditionsForPublicEldercare : FactStatus) : Art56CareResult :=
  match inst with
  | .honorHomeOrPreferentialHospital =>
    let ok := FactStatus.and isFamilyOrThreeBereaved meetsHonorHomeConditions
    { priorityTreatment := ok
      feeDiscountPreference := ok }
  | .publicEldercareInstitution =>
    { priorityTreatment := FactStatus.and isFamilyOrThreeBereaved equalConditionsForPublicEldercare
      feeDiscountPreference := .negated }

/-- 第 56 条模型绑定。 -/
@[legal_model] def art56CareModel :
    LegalModel (Art56CareInstitution → FactStatus → FactStatus → FactStatus → Art56CareResult) :=
  art56InstitutionsScope.withExpected art56EvaluateCare
    "光荣院/优抚医院须符合规定条件并同享优先与优惠待遇；公办养老机构须满足同等条件且仅明文享有优先安排，不含法定优惠待遇。"
    "三类遗属与军人家属同等覆盖，具体入院评估条件由民政与退役军人事务部门核定。"

/-- 第 56 条全称双输出三态刻画。 -/
theorem art56_care_iff (i : Art56CareInstitution) (f h e : FactStatus) :
    ((art56EvaluateCare i f h e).priorityTreatment = .established ↔
      f = .established ∧
      ((i = .honorHomeOrPreferentialHospital ∧ h = .established) ∨
       (i = .publicEldercareInstitution ∧ e = .established))) ∧
    ((art56EvaluateCare i f h e).priorityTreatment = .negated ↔
      f = .negated ∨
      (i = .honorHomeOrPreferentialHospital ∧ h = .negated) ∨
      (i = .publicEldercareInstitution ∧ e = .negated)) ∧
    ((art56EvaluateCare i f h e).feeDiscountPreference = .established ↔
      i = .honorHomeOrPreferentialHospital ∧ f = .established ∧ h = .established) ∧
    ((art56EvaluateCare i f h e).feeDiscountPreference = .negated ↔
      i = .publicEldercareInstitution ∨ f = .negated ∨ h = .negated) := by
  cases i <;> simp [art56EvaluateCare, fs_and_est, fs_and_neg]

/-! ## 第 58 条：严重生活困难军人家庭救助和慰问义务 -/

/-- 第 58 条明列的致困原因类别。 -/
@[legal_model, legal_non_action] inductive Art58HardshipCause where
  | naturalDisaster
  | unexpectedAccident
  | majorIllness
  | otherQualifyingHardshipCause
  deriving DecidableEq, Repr

/-- 第 58 条致困原因全集。 -/
@[legal_model] def art58CausesScope : LegalModel (List Art58HardshipCause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 58, "1"⟩, "地方人民政府和军队单位对因自然灾害、意外事故、重大疾病等原因，基本生活出现严重困难的军人家庭，应当给予救助和慰问。"⟩
    "地方人民政府和军队单位对因自然灾害、意外事故、重大疾病等原因致基本生活出现严重困难的军人家庭负有强制救助和慰问义务。"
    "“严重困难”及“等原因”的认定由民政、退役军人事务及军队有关救助标准核定。"
    [.naturalDisaster, .unexpectedAccident, .majorIllness, .otherQualifyingHardshipCause]

/-- 第 58 条致困原因词项映射。 -/
@[legal_model] def art58CausesMapping : LegalModel.EnumerationMapping art58CausesScope :=
  art58CausesScope.mapAtoms
    [("自然灾害", .naturalDisaster),
     ("意外事故", .unexpectedAccident),
     ("重大疾病", .majorIllness),
     ("等原因", .otherQualifyingHardshipCause)]

/-- 判定地方人民政府和军队单位是否负有第 58 条救助和慰问义务。 -/
@[legal_model] def art58ReliefAndCondolenceDuty
    (isMilitaryFamily : FactStatus)
    (cause : Art58HardshipCause)
    (causeOccurred basicLivingSeverelyHard : FactStatus) : FactStatus :=
  match cause with
  | .naturalDisaster | .unexpectedAccident | .majorIllness | .otherQualifyingHardshipCause =>
    FactStatus.and isMilitaryFamily (FactStatus.and causeOccurred basicLivingSeverelyHard)

/-- 第 58 条模型绑定。 -/
@[legal_model] def art58ReliefModel :
    LegalModel (FactStatus → Art58HardshipCause → FactStatus → FactStatus → FactStatus) :=
  art58CausesScope.withExpected art58ReliefAndCondolenceDuty
    "须同时满足军人家庭身份、法定致困原因发生且基本生活出现严重困难，方触发地方政府和军队单位救助和慰问义务。"
    "具体救助金额标准由地方与军队困难救助办法规定。"

/-- 第 58 条全称三态刻画。 -/
theorem art58_relief_duty_iff (f : FactStatus) (c : Art58HardshipCause) (o s : FactStatus) :
    (art58ReliefAndCondolenceDuty f c o s = .established ↔
      f = .established ∧ o = .established ∧ s = .established) ∧
    (art58ReliefAndCondolenceDuty f c o s = .negated ↔
      f = .negated ∨ o = .negated ∨ s = .negated) := by
  cases c <;> simp [art58ReliefAndCondolenceDuty, fs_and_est, fs_and_neg]

/-! ## 第 59 条：特定生活困难帮扶义务与社会力量援助鼓励 -/

/-- 第 59 条输出：政府和军队单位必要帮扶义务、社会力量援助国家鼓励及社会力量强制义务（恒否定）。 -/
@[legal_model] structure Art59AssistanceResult where
  govAndMilitaryAssistanceDuty : FactStatus
  societyAidEncouraged : FactStatus
  societyActorMandatoryDuty : FactStatus
  deriving DecidableEq, Repr

/-- 依第 59 条两款区分地方政府/军队单位的强制帮扶义务与社会力量的非强制援助鼓励。
第 1 款分别接收明列的未成年子女入学入托困难、老年人养老困难及“等方面”其他困难的外部认定；
第 2 款独立接收“困难军人家庭”的外部困难认定，避免将明列两项均否直接等同于一切困难均否。 -/
@[legal_model] def art59EvaluateAssistance
    (isMilitaryFamily
     facesChildSchoolingOrNurseryDifficulty
     facesElderlyCareDifficulty
     facesOtherPara1Difficulty
     isPara2HardshipFamily
     societyActorOffersAidService : FactStatus) : Art59AssistanceResult :=
  let para1HasDifficulty :=
    FactStatus.or facesChildSchoolingOrNurseryDifficulty
      (FactStatus.or facesElderlyCareDifficulty facesOtherPara1Difficulty)
  { govAndMilitaryAssistanceDuty := FactStatus.and isMilitaryFamily para1HasDifficulty
    societyAidEncouraged :=
      FactStatus.and isMilitaryFamily
        (FactStatus.and isPara2HardshipFamily societyActorOffersAidService)
    societyActorMandatoryDuty := .negated }

/-- 第 59 条双款模型绑定。 -/
@[legal_model] def art59AssistanceModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art59AssistanceResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 59, "1"⟩, "地方人民政府和军队单位对在未成年子女入学入托、老年人养老等方面遇到困难的军人家庭，应当给予必要的帮扶。"⟩
    "地方人民政府和军队单位对在未成年子女入学入托、老年人养老或“等方面”其他领域遇到困难的军人家庭负强制帮扶义务；企业事业单位、社会组织及个人为困难军人家庭提供援助服务属国家鼓励支持而非强制义务。"
    "第 1 款“等方面”的其他生活困难类型与第 2 款“困难军人家庭”的困难认定均独立保留为三值外部输入，缺证保持 `.undetermined`，不将明列两项均否直接等同于一切困难均否。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 59, "2"⟩, "国家鼓励和支持企业事业单位、社会组织和其他组织以及个人为困难军人家庭提供援助服务。"⟩
        "第 59 条第 2 款确立社会力量为困难军人家庭提供援助服务的国家鼓励与支持定位。"])
    art59EvaluateAssistance

/-- 第 59 条全称三输出三态刻画：分别锁定第 1 款“等方面”其他困难入口与第 2 款“困难军人家庭”要件。 -/
theorem art59_assistance_iff (f ch el oth1 h2 soc : FactStatus) :
    ((art59EvaluateAssistance f ch el oth1 h2 soc).govAndMilitaryAssistanceDuty = .established ↔
      f = .established ∧ (ch = .established ∨ el = .established ∨ oth1 = .established)) ∧
    ((art59EvaluateAssistance f ch el oth1 h2 soc).govAndMilitaryAssistanceDuty = .negated ↔
      f = .negated ∨ (ch = .negated ∧ el = .negated ∧ oth1 = .negated)) ∧
    ((art59EvaluateAssistance f ch el oth1 h2 soc).societyAidEncouraged = .established ↔
      f = .established ∧ h2 = .established ∧ soc = .established) ∧
    ((art59EvaluateAssistance f ch el oth1 h2 soc).societyAidEncouraged = .negated ↔
      f = .negated ∨ h2 = .negated ∨ soc = .negated) ∧
    ((art59EvaluateAssistance f ch el oth1 h2 soc).societyActorMandatoryDuty = .negated) := by
  simp [art59EvaluateAssistance, fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-- 第 59 条反例与分款困难边界定理：
1. 无任何困难的军人家庭获社会力量提供服务时，第 2 款“为困难军人家庭提供援助服务”的鼓励要件为 `.negated`（困难状态待核时为 `.undetermined`），不因军人家庭身份即直接成立；
2. 第 1 款明列两项困难均否，但“等方面”其他困难已核定成立或仍待核时，帮扶义务分别输出 `.established` 与 `.undetermined`，不将明列两项均否直接等同于一切困难均否。 -/
theorem art59_hardship_boundary_counterexamples :
    (art59EvaluateAssistance .established .negated .negated .negated .negated .established).societyAidEncouraged = .negated ∧
    (art59EvaluateAssistance .established .negated .negated .negated .undetermined .established).societyAidEncouraged = .undetermined ∧
    (art59EvaluateAssistance .established .negated .negated .established .negated .negated).govAndMilitaryAssistanceDuty = .established ∧
    (art59EvaluateAssistance .established .negated .negated .undetermined .negated .negated).govAndMilitaryAssistanceDuty = .undetermined := by
  simp [art59EvaluateAssistance, FactStatus.and, FactStatus.or]

/-! ## 第 63 条：国家机关与军队单位公职人员违纪渎职法律责任 -/

/-- 第 63 条输出：责令改正义务与对负有责任的领导人员和直接责任人员依法给予处分。 -/
@[legal_model] structure Art63OfficialLiabilityResult where
  orderRectification : FactStatus
  disciplinarySanctionOnResponsiblePersonnel : FactStatus
  deriving DecidableEq, Repr

/-- 依第 63 条判定国家机关或军队单位工作人员渎职行为触发的责令改正与处分责任。 -/
@[legal_model] def art63EvaluateLiability
    (isStateOrganOrMilitaryUnitActor
     violatesThisLawInProtectionWork
     abuseOfPower
     neglectOfDuty
     favoritismForPersonalGain : FactStatus) : Art63OfficialLiabilityResult :=
  let misconduct :=
    FactStatus.or abuseOfPower (FactStatus.or neglectOfDuty favoritismForPersonalGain)
  let triggered :=
    FactStatus.and isStateOrganOrMilitaryUnitActor
      (FactStatus.and violatesThisLawInProtectionWork misconduct)
  { orderRectification := triggered
    disciplinarySanctionOnResponsiblePersonnel := triggered }

/-- 第 63 条模型绑定。 -/
@[legal_model] def art63LiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art63OfficialLiabilityResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 63, "1"⟩, "国家机关及其工作人员、军队单位及其工作人员违反本法规定，在军人地位和权益保障工作中滥用职权、玩忽职守、徇私舞弊的，由其所在单位、主管部门或者上级机关责令改正；对负有责任的领导人员和直接责任人员，依法给予处分。"⟩
    "国家机关或军队单位及其工作人员在保障工作中违反本法且存在滥用职权、玩忽职守、徇私舞弊三类情形之一的，由所在单位、主管部门或上级机关责令改正并对责任人员依法给予处分。"
    "构成犯罪时的刑事责任衔接由既有模块第 67 条第 2 款独立处理。"
    art63EvaluateLiability

/-- 第 63 条全称双输出三态刻画。 -/
theorem art63_liability_iff (s v a n p : FactStatus) :
    ((art63EvaluateLiability s v a n p).orderRectification = .established ↔
      s = .established ∧ v = .established ∧
      (a = .established ∨ n = .established ∨ p = .established)) ∧
    ((art63EvaluateLiability s v a n p).orderRectification = .negated ↔
      s = .negated ∨ v = .negated ∨
      (a = .negated ∧ n = .negated ∧ p = .negated)) ∧
    ((art63EvaluateLiability s v a n p).disciplinarySanctionOnResponsiblePersonnel = .established ↔
      s = .established ∧ v = .established ∧
      (a = .established ∨ n = .established ∨ p = .established)) ∧
    ((art63EvaluateLiability s v a n p).disciplinarySanctionOnResponsiblePersonnel = .negated ↔
      s = .negated ∨ v = .negated ∨
      (a = .negated ∧ n = .negated ∧ p = .negated)) := by
  simp [art63EvaluateLiability, fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-! ## 第 64 条：群团、企事业、社会组织不履行优待义务法律责任 -/

/-- 第 64 条输出：由有关部门责令改正与对适用处分范围的直接负责主管人员和直接责任人员依法给予处分。 -/
@[legal_model] structure Art64OrgDefaultLiabilityResult where
  orderRectificationByDept : FactStatus
  disciplinarySanctionOnResponsiblePersonnel : FactStatus
  deriving DecidableEq, Repr

/-- 依第 64 条判定群团组织、企事业单位、社会组织和其他组织不履行优待义务时的法律责任。
对是否适用处分范围实行独立三态核验，绝不捏造法外兜底条款。 -/
@[legal_model] def art64EvaluateLiability
    (isCoveredNonStateOrganization
     failsToPerformPreferentialObligation
     personnelSubjectToDisciplinarySanction : FactStatus) : Art64OrgDefaultLiabilityResult :=
  let base := FactStatus.and isCoveredNonStateOrganization failsToPerformPreferentialObligation
  { orderRectificationByDept := base
    disciplinarySanctionOnResponsiblePersonnel :=
      FactStatus.and base personnelSubjectToDisciplinarySanction }

/-- 第 64 条模型绑定。 -/
@[legal_model] def art64LiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Art64OrgDefaultLiabilityResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 64, "1"⟩, "群团组织、企业事业单位、社会组织和其他组织违反本法规定，不履行优待义务的，由有关部门责令改正；对直接负责的主管人员和其他直接责任人员，依法给予处分。"⟩
    "四类组织违反本法不履行优待义务的，由有关部门责令改正；对适用处分范围的直接负责主管人员和其他直接责任人员依法给予处分。"
    "本条未就民营企业或社会组织中不适用政务/行政处分的人员另设“依法予以处理”兜底条款，模型忠实输出处分否定而不补写兜底措施，留待法学复核。"
    art64EvaluateLiability

/-- 第 64 条全称双输出三态刻画。 -/
theorem art64_liability_iff (o f s : FactStatus) :
    ((art64EvaluateLiability o f s).orderRectificationByDept = .established ↔
      o = .established ∧ f = .established) ∧
    ((art64EvaluateLiability o f s).orderRectificationByDept = .negated ↔
      o = .negated ∨ f = .negated) ∧
    ((art64EvaluateLiability o f s).disciplinarySanctionOnResponsiblePersonnel = .established ↔
      o = .established ∧ f = .established ∧ s = .established) ∧
    ((art64EvaluateLiability o f s).disciplinarySanctionOnResponsiblePersonnel = .negated ↔
      o = .negated ∨ f = .negated ∨ s = .negated) := by
  simp [art64EvaluateLiability, fs_and_est, fs_and_neg, and_assoc, or_assoc]

/-! ## 第 65 条：侵害军人荣誉名誉及荣誉标识的跨部门行政处理与精神损害赔偿 -/

/-- 第 65 条明列的七类有权监管部门。 -/
@[legal_model, legal_non_action] inductive Art65CompetentDept where
  | publicSecurity
  | cultureAndTourism
  | pressAndPublication
  | filmAuthority
  | radioAndTelevision
  | cyberspaceAdministration
  | otherCompetentDept
  deriving DecidableEq, Repr

/-- 第 65 条主管执法部门全集。 -/
@[legal_model] def art65DeptsScope : LegalModel (List Art65CompetentDept) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 65, "1"⟩, "违反本法规定，通过大众传播媒介或者其他方式，诋毁、贬损军人荣誉，侮辱、诽谤军人名誉，或者故意毁损、玷污军人的荣誉标识的，由公安、文化和旅游、新闻出版、电影、广播电视、网信或者其他有关主管部门依据各自的职权责令改正，并依法予以处理；造成精神损害的，受害人有权请求精神损害赔偿。"⟩
    "侵害军人荣誉、名誉或故意毁损玷污荣誉标识的，由七类法定主管部门依各自职权责令改正并依法处理；造成精神损害的，受害人另享精神损害赔偿请求权。"
    "须在各自职权范围内执法；精神损害赔偿以“造成精神损害”为独立附加要件。"
    [.publicSecurity, .cultureAndTourism, .pressAndPublication, .filmAuthority,
     .radioAndTelevision, .cyberspaceAdministration, .otherCompetentDept]

/-- 第 65 条主管执法部门词项映射。 -/
@[legal_model] def art65DeptsMapping : LegalModel.EnumerationMapping art65DeptsScope :=
  art65DeptsScope.mapAtoms
    [("公安", .publicSecurity),
     ("文化和旅游", .cultureAndTourism),
     ("新闻出版", .pressAndPublication),
     ("电影", .filmAuthority),
     ("广播电视", .radioAndTelevision),
     ("网信", .cyberspaceAdministration),
     ("其他有关主管部门", .otherCompetentDept)]

/-- 第 65 条输出：主管部门依职权责令改正并依法处理，以及受害人请求精神损害赔偿权。 -/
@[legal_model] structure Art65HonorInfringementResult where
  adminRectifyAndHandle : FactStatus
  mentalDistressDamagesClaim : FactStatus
  deriving DecidableEq, Repr

/-- 依第 65 条判定侵害军人荣誉名誉或荣誉标识行为的行政处理与精神损害赔偿请求权。 -/
@[legal_model] def art65EvaluateInfringement
    (dept : Art65CompetentDept)
    (withinDeptCompetence
     defamesHonorOrReputation
     intentionallyDamagesHonorInsignia
     causedMentalDistress : FactStatus) : Art65HonorInfringementResult :=
  let wrongfulAct := FactStatus.or defamesHonorOrReputation intentionallyDamagesHonorInsignia
  match dept with
  | .publicSecurity | .cultureAndTourism | .pressAndPublication | .filmAuthority
  | .radioAndTelevision | .cyberspaceAdministration | .otherCompetentDept =>
    { adminRectifyAndHandle := FactStatus.and wrongfulAct withinDeptCompetence
      mentalDistressDamagesClaim := FactStatus.and wrongfulAct causedMentalDistress }

/-- 第 65 条模型绑定。 -/
@[legal_model] def art65InfringementModel :
    LegalModel (Art65CompetentDept → FactStatus → FactStatus → FactStatus → FactStatus →
      Art65HonorInfringementResult) :=
  art65DeptsScope.withExpected art65EvaluateInfringement
    "诋毁贬损军人荣誉、侮辱诽谤军人名誉或故意毁损玷污军人荣誉标识三类行为任一成立时，由相应职权主管部门责令改正并依法处理；造成精神损害的，受害人独立享有精神损害赔偿请求权（不以行政部门先行处罚为前置条件）。"
    "是否构成治安管理处罚或侮辱诽谤罪/侵害英雄烈士名誉荣誉罪另依第 67 条第 2 款及刑法、治安管理处罚法核定。"

/-- 第 65 条全称双输出三态刻画。 -/
theorem art65_infringement_iff (d : Art65CompetentDept) (c r i m : FactStatus) :
    ((art65EvaluateInfringement d c r i m).adminRectifyAndHandle = .established ↔
      (r = .established ∨ i = .established) ∧ c = .established) ∧
    ((art65EvaluateInfringement d c r i m).adminRectifyAndHandle = .negated ↔
      (r = .negated ∧ i = .negated) ∨ c = .negated) ∧
    ((art65EvaluateInfringement d c r i m).mentalDistressDamagesClaim = .established ↔
      (r = .established ∨ i = .established) ∧ m = .established) ∧
    ((art65EvaluateInfringement d c r i m).mentalDistressDamagesClaim = .negated ↔
      (r = .negated ∧ i = .negated) ∨ m = .negated) := by
  cases d <;> simp [art65EvaluateInfringement, fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-! ## 第 70 条：省级地方制定具体办法权限边界 -/

/-- 第 70 条区分的地方层级（仅省、自治区、直辖市享有本条授权）。 -/
@[legal_model, legal_non_action] inductive Art70RegionLevel where
  | province
  | autonomousRegion
  | municipalityDirectlyUnderCentralGov
  /-- 范围外对照组：设区的市级及以下地方（非第 70 条明文授权主体）。 -/
  | subProvincialLevel
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于验证第 70 条仅授权省/自治区/直辖市制定具体办法的越权边界对照组"]
  Art70RegionLevel.subProvincialLevel

/-- 第 70 条三类省级授权主体全集。 -/
@[legal_model] def art70RegionsScope : LegalModel (List Art70RegionLevel) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 70, "1"⟩, "省、自治区、直辖市可以结合本地实际情况，根据本法制定保障军人地位和权益的具体办法。"⟩
    "仅省、自治区、直辖市享有依据第 70 条结合本地实际制定具体办法的法定授权；设区的市级及以下不享有本条直接授权。"
    "具体立法主体（省级人大及其常委会或省级政府）依《立法法》核定。"
    [.province, .autonomousRegion, .municipalityDirectlyUnderCentralGov]

/-- 第 70 条省级主体词项映射。 -/
@[legal_model] def art70RegionsMapping : LegalModel.EnumerationMapping art70RegionsScope :=
  art70RegionsScope.mapAtoms
    [("省", .province),
     ("自治区", .autonomousRegion),
     ("直辖市", .municipalityDirectlyUnderCentralGov)]

/-- 判定地方是否具备第 70 条根据本法制定具体办法的权限（须属省级且根据本法制定）。 -/
@[legal_model] def art70LocalMeasuresAuthorized
    (level : Art70RegionLevel)
    (basedOnThisLawAndLocalConditions : FactStatus) : FactStatus :=
  match level with
  | .province | .autonomousRegion | .municipalityDirectlyUnderCentralGov =>
    basedOnThisLawAndLocalConditions
  | .subProvincialLevel => .negated

/-- 第 70 条模型绑定。 -/
@[legal_model] def art70LocalMeasuresModel :
    LegalModel (Art70RegionLevel → FactStatus → FactStatus) :=
  art70RegionsScope.withExpected art70LocalMeasuresAuthorized
    "省、自治区、直辖市结合本地实际并根据本法制定具体办法具备法定授权；设区的市及以下地方不具有本条直接授权。"
    "本条使用“可以”，属授权性而非强制性立法义务。"

/-- 第 70 条全称三态刻画。 -/
theorem art70_local_measures_iff (lv : Art70RegionLevel) (b : FactStatus) :
    (art70LocalMeasuresAuthorized lv b = .established ↔
      lv ≠ .subProvincialLevel ∧ b = .established) ∧
    (art70LocalMeasuresAuthorized lv b = .negated ↔
      lv = .subProvincialLevel ∨ b = .negated) := by
  cases lv <;> simp [art70LocalMeasuresAuthorized]

/-! ## 第 71 条：本法施行日期精确公历三态边界（2021 年 8 月 1 日） -/

/-- 第 71 条规定的施行起始公历日期：2021 年 8 月 1 日。 -/
@[legal_model] def art71EffectiveYmd : Ymd := ⟨2021, 8, 1⟩

/-- 按第 71 条判定给定公历日期 `d` 本法是否已施行：
非法公历日期返回 `.undetermined`，早于 2021-08-01 返回 `.negated`，2021-08-01 及之后返回 `.established`。 -/
@[legal_model] def art71InForceOn (d : Ymd) : FactStatus :=
  if d.valid then
    if d.lt art71EffectiveYmd then .negated else .established
  else
    .undetermined

/-- 第 71 条施行日期三态模型绑定。 -/
@[legal_model] def art71InForceModel : LegalModel (Ymd × (Ymd → FactStatus)) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 71, "1"⟩, "本法自2021年8月1日起施行。"⟩
    "本法自 2021 年 8 月 1 日起施行；有效公历日期早于 2021-08-01 为尚未施行（否定），当日及之后为已施行（成立），非法公历日期保持未定。"
    "仅刻画整法文本生效时间起点，不替代个案溯及力或旧规范衔接规则。"
    (assumptions := ["采用公历 Ymd.valid 合法性校验与字典序日期比较 Ymd.lt。"])
    (art71EffectiveYmd, art71InForceOn)

/-- 第 71 条全称三态刻画：精确区分有效施行日及之后、有效施行前日期与非法公历日期。 -/
theorem art71_in_force_tri_state_iff (d : Ymd) :
    (art71InForceOn d = .established ↔ d.valid = true ∧ d.lt ⟨2021, 8, 1⟩ = false) ∧
    (art71InForceOn d = .negated ↔ d.valid = true ∧ d.lt ⟨2021, 8, 1⟩ = true) ∧
    (art71InForceOn d = .undetermined ↔ d.valid = false) := by
  by_cases hv : d.valid = true
  · by_cases hlt : d.lt ⟨2021, 8, 1⟩ = true
    · simp [art71InForceOn, art71EffectiveYmd, hv, hlt]
    · have hltf : d.lt ⟨2021, 8, 1⟩ = false := by cases h : d.lt ⟨2021, 8, 1⟩ <;> simp_all
      simp [art71InForceOn, art71EffectiveYmd, hv, hltf]
  · have hvf : d.valid = false := by cases h : d.valid <;> simp_all
    simp [art71InForceOn, hvf]

/-- 第 71 条临界日期见证：2021-07-31 未施行，2021-08-01 施行，非法日期 2021-02-29 保持未定。 -/
example :
    art71InForceOn ⟨2021, 7, 31⟩ = .negated ∧
    art71InForceOn ⟨2021, 8, 1⟩ = .established ∧
    art71InForceOn ⟨2021, 2, 29⟩ = .undetermined := by decide

end CnLaw.Semantics.Administrative.ServicememberStatusFull.PreferentialCareAndLiability
