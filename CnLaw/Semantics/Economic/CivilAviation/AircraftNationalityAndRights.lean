import CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-!
# 《中华人民共和国民用航空法》第二章第一、二节：民用航空器国籍与权利（第 11–24 条）

本模块基于 2025 年 12 月 27 日修订通过、2026 年 7 月 1 日施行的《中华人民共和国民用航空法》（`cn_05_024`），
对第二章第一节民用航空器国籍（第 11–15 条）及第二节民用航空器权利（第 16–24 条）共 14 条进行纯内核建模与证明：
- 第 11 条：民用航空器法定界定（明确排除军事、海关、警务、消防救援四类飞行任务航空器）；
- 第 12–15 条：国籍登记取得国籍、禁止双重国籍、国家机构应当登记与三类可登记主体及境外租赁三要件、标志标明与“先取得国籍再申请适航证书”硬前置；
- 第 16–19 条：航空器权利客体范围（含暂时拆离物品）、四类可登记权利（含精确公历 6 个月租赁门槛）与善意第三人对抗规则、书面合同与抵押共同申请、统一权利登记簿与公众查阅权、权利/国籍转移至国外限制；
- 第 20–24 条：民用航空器优先权先于抵押权与随债权转移、援救报酬与保管维护必需费用“后发生先受偿”逆序规则、人民法院扣押行使方式、第 21/23 条精确公历三个月登记与终止期间（复用 `CnLaw.Kernel.TimePeriod` 并以 `.unverified` 候选解释并列呈现起算日排除与包含双读法及其精确分歧域，同时证明单纯登记不足以阻断满三个月终止），以及第 24 条共同利益执行拍卖费用先行拨付精确整数分（`Nat`）清偿顺位。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.AircraftNationalityAndRights

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-! ## 第十一条至第十五条：民用航空器定义与国籍登记 -/

/-- 第十一条明列排除在民用航空器范围外的四类国家飞行任务。 -/
@[legal_model, legal_non_action] inductive Art11ExcludedFlightMission where
  | military
  | customs
  | police
  | fireRescue
  deriving DecidableEq, Repr

/-- 第十一条：四类非民用飞行任务排除范围模型。 -/
@[legal_model] def art11ExcludedMissionsModel : LegalModel (List Art11ExcludedFlightMission) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 11, "1"⟩
      "本法所称民用航空器，是指除用于执行军事、海关、警务、消防救援飞行任务外的航空器。")
    "完整列明用于执行军事、海关、警务、消防救援四类飞行任务的航空器不属于本法所称民用航空器。"
    "2025 年修订新增“消防救援”排除项，与军事、海关、警务并列。"
    [.military, .customs, .police, .fireRescue]

/-- 第十一条排除任务词项映射。 -/
@[legal_model] def art11ExcludedMissionsMapping :
    LegalModel.EnumerationMapping art11ExcludedMissionsModel :=
  art11ExcludedMissionsModel.mapAtoms
    [("军事", .military), ("海关", .customs), ("警务", .police), ("消防救援", .fireRescue)]

/-- 第十一条：判断一架航空器是否属于本法所称民用航空器。 -/
@[legal_model] def art11CivilAircraftModel :
    LegalModel (FactStatus → (Art11ExcludedFlightMission → FactStatus) → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 11, "1"⟩
      "本法所称民用航空器，是指除用于执行军事、海关、警务、消防救援飞行任务外的航空器。")
    "属于航空器且未用于执行军事、海关、警务、消防救援任一飞行任务的，为本法所称民用航空器。"
    "任一排除任务成立即否定民用航空器属性；任一任务未核定且其余未成立时保持未决。"
    (fun isAircraft usedForMission =>
      let anyExcluded := anyOf (art11ExcludedMissionsModel.expected.map usedForMission)
      isAircraft.and anyExcluded.not)
    (externalFacts := ["是否属于航空器、是否用于执行军事/海关/警务/消防救援飞行任务。"])

/-- 第十一条：民用航空器界定全称充要条件。 -/
theorem art11_civil_aircraft_iff (isAc : FactStatus) (m : Art11ExcludedFlightMission → FactStatus) :
    (art11CivilAircraftModel.expected isAc m = .established ↔
      isAc = .established ∧
      m .military = .negated ∧ m .customs = .negated ∧
      m .police = .negated ∧ m .fireRescue = .negated) ∧
    (art11CivilAircraftModel.expected isAc m = .negated ↔
      isAc = .negated ∨
      m .military = .established ∨ m .customs = .established ∨
      m .police = .established ∨ m .fireRescue = .established) := by
  simp [art11CivilAircraftModel, art11ExcludedMissionsModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第十二条第一、二款：国籍登记取得中华人民共和国国籍、发证与统一登记簿记载。
返回（具有中国国籍并获发国籍登记证书，纳入统一国籍登记簿记载合规）。 -/
@[legal_model] def art12NationalityRegistrationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 12, "1"⟩
      "经国务院民用航空主管部门依法进行国籍登记的民用航空器，具有中华人民共和国国籍，由国务院民用航空主管部门发给国籍登记证书。")
    "民用航空器经国务院民用航空主管部门依法办理国籍登记的，取得中华人民共和国国籍并获发国籍登记证书，且登记事项统一记载于国籍登记簿。"
    "两项输出区分国籍取得发证与登记簿统一记载义务。"
    (fun isCivilAircraft registeredByCaac recordedInUnifiedRegister =>
      let hasNationality := isCivilAircraft.and registeredByCaac
      (hasNationality, hasNationality.not.or recordedInUnifiedRegister))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 12, "2"⟩
        "国务院民用航空主管部门设立中华人民共和国民用航空器国籍登记簿，统一记载民用航空器的国籍登记事项。")
        "第二款：设立统一国籍登记簿记载国籍登记事项。"])
    (externalFacts := ["是否民用航空器、是否经国务院民航主管部门依法进行国籍登记、是否统一记载于国籍登记簿。"])

/-- 第十二条：国籍取得发证与登记簿统一记载双输出全称充要条件。 -/
theorem art12_nationality_registration_iff (ac reg rec : FactStatus) :
    ((art12NationalityRegistrationModel.expected ac reg rec).1 = .established ↔
      ac = .established ∧ reg = .established) ∧
    ((art12NationalityRegistrationModel.expected ac reg rec).1 = .negated ↔
      ac = .negated ∨ reg = .negated) ∧
    ((art12NationalityRegistrationModel.expected ac reg rec).2 = .established ↔
      (ac = .negated ∨ reg = .negated) ∨ rec = .established) ∧
    ((art12NationalityRegistrationModel.expected ac reg rec).2 = .negated ↔
      ac = .established ∧ reg = .established ∧ rec = .negated) := by
  simp [art12NationalityRegistrationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-- 第十三条：禁止双重国籍与未注销外国国籍不得在华申请登记。
返回（不违反双重国籍禁令，满足在华申请国籍登记的前置无外国国籍条件）。 -/
@[legal_model] def art13NoDualNationalityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 13, "1"⟩
      "民用航空器不得具有双重国籍。未注销外国国籍的民用航空器不得在中华人民共和国申请国籍登记。")
    "民用航空器不得同时具有两个以上国籍；曾具有外国国籍的，必须先注销原外国国籍方可在中国申请国籍登记。"
    "无外国国籍或已注销外国国籍均满足申请前置条件。"
    (fun holdsTwoOrMoreNationalities hasForeignNationality foreignNationalityCancelled =>
      (holdsTwoOrMoreNationalities.not,
       hasForeignNationality.not.or foreignNationalityCancelled))
    (externalFacts := ["是否同时具有双重国籍、是否存在外国国籍、原外国国籍是否已注销。"])

/-- 第十三条：双重国籍禁令与申请登记前置条件全称充要条件。 -/
theorem art13_no_dual_nationality_iff (dual hasFor canc : FactStatus) :
    ((art13NoDualNationalityModel.expected dual hasFor canc).1 = .established ↔ dual = .negated) ∧
    ((art13NoDualNationalityModel.expected dual hasFor canc).1 = .negated ↔ dual = .established) ∧
    ((art13NoDualNationalityModel.expected dual hasFor canc).2 = .established ↔
      hasFor = .negated ∨ canc = .established) ∧
    ((art13NoDualNationalityModel.expected dual hasFor canc).2 = .negated ↔
      hasFor = .established ∧ canc = .negated) := by
  simp [art13NoDualNationalityModel, LegalModel.literal,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第十四条第二款明列的可申请中国国籍登记的三类非国家机构主体。 -/
@[legal_model, legal_non_action] inductive Art14PermissiveOwnerCategory where
  | prcLegalOrUnincorporatedEntity
  | prcCitizenDomiciledInPrc
  | caacApprovedOther
  deriving DecidableEq, Repr

/-- 第十四条第二款：可申请中国国籍登记的三类主体范围模型。 -/
@[legal_model] def art14PermissiveOwnersModel : LegalModel (List Art14PermissiveOwnerCategory) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 14, "2"⟩
      "下列民用航空器可以进行中华人民共和国国籍登记：\n\n（一）依照中华人民共和国法律设立的法人和非法人组织的民用航空器；\n\n（二）在中华人民共和国境内有住所的中国公民的民用航空器；\n\n（三）国务院民用航空主管部门准予登记的其他民用航空器。")
    "列明中国法人及非法人组织、境内有住所的中国公民及民航主管部门准予登记的其他航空器三类可登记主体。"
    "国家机构航空器适用第一款应当登记规则；境外租赁航空器适用第三款叠加条件。"
    [.prcLegalOrUnincorporatedEntity, .prcCitizenDomiciledInPrc, .caacApprovedOther]

/-- 第十四条第二款可登记主体词项映射。 -/
@[legal_model] def art14PermissiveOwnersMapping :
    LegalModel.EnumerationMapping art14PermissiveOwnersModel :=
  art14PermissiveOwnersModel.mapAtoms
    [("依照中华人民共和国法律设立的法人和非法人组织的民用航空器", .prcLegalOrUnincorporatedEntity),
     ("在中华人民共和国境内有住所的中国公民的民用航空器", .prcCitizenDomiciledInPrc),
     ("国务院民用航空主管部门准予登记的其他民用航空器", .caacApprovedOther)]

/-- 第十四条：国籍登记资格与义务输入事实。 -/
@[legal_model] structure Art14RegistrationFacts where
  isStateOrganAircraft : FactStatus
  ownerMatchesPermissive : Art14PermissiveOwnerCategory → FactStatus
  leasedFromAbroad : FactStatus
  lesseeMatchesPermissive : Art14PermissiveOwnerCategory → FactStatus
  crewProvidedByLessee : FactStatus
  priorNationalityCancelled : FactStatus

/-- 第十四条第一至三款：返回（应当登记，依第二款可以直接申请登记，依第三款境外租赁可申请登记）。 -/
@[legal_model] def art14NationalityEligibilityModel :
    LegalModel (Art14RegistrationFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 14, "1"⟩
      "中华人民共和国国家机构的民用航空器应当进行中华人民共和国国籍登记。")
    "国家机构民用航空器负有应当登记义务；三类法定主体航空器可以进行登记；自境外租赁的航空器须同时满足承租人符合第二款资格、机组由承租人配备及先注销原国籍登记三要件。"
    "三项输出分别锁定第一款强制登记、第二款任意登记与第三款境外租赁登记资格。"
    (fun f =>
      let ownerEligible := anyOf (art14PermissiveOwnersModel.expected.map f.ownerMatchesPermissive)
      let lesseeEligible := anyOf (art14PermissiveOwnersModel.expected.map f.lesseeMatchesPermissive)
      let foreignLeaseEligible :=
        f.leasedFromAbroad.and
          (lesseeEligible.and (f.crewProvidedByLessee.and f.priorNationalityCancelled))
      (f.isStateOrganAircraft, ownerEligible, foreignLeaseEligible))
    (supporting :=
      [.related art14PermissiveOwnersModel.reading.source "第二款：三类可以申请国籍登记的民用航空器。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 14, "3"⟩
        "自境外租赁的民用航空器，承租人符合前款规定且该民用航空器的机组人员由承租人配备的，可以申请进行中华人民共和国国籍登记，但是必须先注销该民用航空器原国籍登记。")
        "第三款：境外租赁民用航空器申请中国国籍登记三要件。"])
    (externalFacts := ["是否国家机构民用航空器、所有人或承租人是否符合第二款三类情形、是否自境外租赁、机组是否由承租人配备、原国籍是否已注销。"])

/-- 第十四条：强制登记、任意登记与境外租赁登记三输出全称充要条件。 -/
theorem art14_nationality_eligibility_iff (f : Art14RegistrationFacts) :
    ((art14NationalityEligibilityModel.expected f).1 = .established ↔
      f.isStateOrganAircraft = .established) ∧
    ((art14NationalityEligibilityModel.expected f).1 = .negated ↔
      f.isStateOrganAircraft = .negated) ∧
    ((art14NationalityEligibilityModel.expected f).2.1 = .established ↔
      f.ownerMatchesPermissive .prcLegalOrUnincorporatedEntity = .established ∨
      f.ownerMatchesPermissive .prcCitizenDomiciledInPrc = .established ∨
      f.ownerMatchesPermissive .caacApprovedOther = .established) ∧
    ((art14NationalityEligibilityModel.expected f).2.1 = .negated ↔
      f.ownerMatchesPermissive .prcLegalOrUnincorporatedEntity = .negated ∧
      f.ownerMatchesPermissive .prcCitizenDomiciledInPrc = .negated ∧
      f.ownerMatchesPermissive .caacApprovedOther = .negated) ∧
    ((art14NationalityEligibilityModel.expected f).2.2 = .established ↔
      f.leasedFromAbroad = .established ∧
      (f.lesseeMatchesPermissive .prcLegalOrUnincorporatedEntity = .established ∨
       f.lesseeMatchesPermissive .prcCitizenDomiciledInPrc = .established ∨
       f.lesseeMatchesPermissive .caacApprovedOther = .established) ∧
      f.crewProvidedByLessee = .established ∧
      f.priorNationalityCancelled = .established) ∧
    ((art14NationalityEligibilityModel.expected f).2.2 = .negated ↔
      f.leasedFromAbroad = .negated ∨
      (f.lesseeMatchesPermissive .prcLegalOrUnincorporatedEntity = .negated ∧
       f.lesseeMatchesPermissive .prcCitizenDomiciledInPrc = .negated ∧
       f.lesseeMatchesPermissive .caacApprovedOther = .negated) ∨
      f.crewProvidedByLessee = .negated ∨
      f.priorNationalityCancelled = .negated) := by
  simp [art14NationalityEligibilityModel, art14PermissiveOwnersModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff]

/-- 第十五条第一、二款：国籍登记标志标明义务与申请适航证书的国籍前置门槛。
返回（国籍标志和登记标志标明合规，具备向民航主管部门申请适航证书的国籍前提）。 -/
@[legal_model] def art15MarksAndAirworthinessPrerequisiteModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 15, "1"⟩
      "依法取得中华人民共和国国籍的民用航空器，应当标明规定的国籍标志和登记标志。")
    "依法取得中国国籍的航空器应当同时标明国籍标志和登记标志，且必须先取得中国国籍方可申请适航证书。"
    "未取得中国国籍时直接否定第二款适航证书申请前置资格。"
    (fun hasPrcNationality nationalityMarkDisplayed registrationMarkDisplayed =>
      (hasPrcNationality.not.or (nationalityMarkDisplayed.and registrationMarkDisplayed),
       hasPrcNationality))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 15, "2"⟩
        "民用航空器取得中华人民共和国国籍后，方可向国务院民用航空主管部门申请取得适航证书。")
        "第二款：取得中国国籍系申请适航证书的法定前置顺序条件。"])
    (externalFacts := ["是否依法取得中华人民共和国国籍、是否标明规定国籍标志、是否标明规定登记标志。"])

/-- 第十五条：标志标明与适航证书国籍前置双输出全称充要条件。 -/
theorem art15_marks_and_airworthiness_prereq_iff (nat nmark rmark : FactStatus) :
    ((art15MarksAndAirworthinessPrerequisiteModel.expected nat nmark rmark).1 = .established ↔
      nat = .negated ∨ (nmark = .established ∧ rmark = .established)) ∧
    ((art15MarksAndAirworthinessPrerequisiteModel.expected nat nmark rmark).1 = .negated ↔
      nat = .established ∧ (nmark = .negated ∨ rmark = .negated)) ∧
    ((art15MarksAndAirworthinessPrerequisiteModel.expected nat nmark rmark).2 = .established ↔
      nat = .established) ∧
    ((art15MarksAndAirworthinessPrerequisiteModel.expected nat nmark rmark).2 = .negated ↔
      nat = .negated) := by
  simp [art15MarksAndAirworthinessPrerequisiteModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-! ## 第十六条至第十九条：民用航空器权利范围、登记对抗与登记簿公开 -/

/-- 第十六条明列的民用航空器权利客体组成类别。 -/
@[legal_model, legal_non_action] inductive Art16AircraftComponent where
  | airframe
  | engine
  | propeller
  | radioEquipment
  | otherOnboardArticle
  deriving DecidableEq, Repr

/-- 第十六条：航空器权利客体范围模型。 -/
@[legal_model] def art16ComponentsModel : LegalModel (List Art16AircraftComponent) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 16, "1"⟩
      "本法规定的对民用航空器的权利，包括对民用航空器构架、发动机、螺旋桨、无线电设备和其他一切为了在民用航空器上使用的，无论安装于其上或者暂时拆离的物品的权利。")
    "对民用航空器的权利延及构架、发动机、螺旋桨、无线电设备及一切为机上使用之物，无论安装于其上或暂时拆离。"
    "永久拆除改作他用且不再为机上使用的物品不落入本条客体范围。"
    [.airframe, .engine, .propeller, .radioEquipment, .otherOnboardArticle]

/-- 第十六条权利客体词项映射。 -/
@[legal_model] def art16ComponentsMapping :
    LegalModel.EnumerationMapping art16ComponentsModel :=
  art16ComponentsModel.mapAtoms
    [("构架", .airframe), ("发动机", .engine), ("螺旋桨", .propeller),
     ("无线电设备", .radioEquipment), ("其他一切为了在民用航空器上使用的", .otherOnboardArticle)]

/-- 第十六条：判断物品是否纳入民用航空器权利客体范围。 -/
@[legal_model] def art16RightScopeModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 16, "1"⟩
      "本法规定的对民用航空器的权利，包括对民用航空器构架、发动机、螺旋桨、无线电设备和其他一切为了在民用航空器上使用的，无论安装于其上或者暂时拆离的物品的权利。")
    "凡为在民用航空器上使用且安装于其上或者暂时拆离的物品，均纳入民用航空器权利客体范围。"
    "区分“暂时拆离”与非暂时拆离，保持三态未决传播。"
    (fun intendedForAircraftUse installedOnAircraft temporarilyDetached =>
      intendedForAircraftUse.and (installedOnAircraft.or temporarilyDetached))
    (externalFacts := ["物品是否为了在民用航空器上使用、是否安装于航空器上、是否系暂时拆离。"])

/-- 第十六条：航空器权利客体延及全称充要条件。 -/
theorem art16_right_scope_iff (use inst detach : FactStatus) :
    (art16RightScopeModel.expected use inst detach = .established ↔
      use = .established ∧ (inst = .established ∨ detach = .established)) ∧
    (art16RightScopeModel.expected use inst detach = .negated ↔
      use = .negated ∨ (inst = .negated ∧ detach = .negated)) := by
  simp [art16RightScopeModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-- 第十七条第一款明列的四类可登记民用航空器权利。 -/
@[legal_model, legal_non_action] inductive Art17RegistrableRight where
  | ownership
  | purchasePossession
  | leaseOrFinanceLeasePossession
  | mortgage
  deriving DecidableEq, Repr

/-- 第十七条第一款：四类可登记权利范围模型。 -/
@[legal_model] def art17RegistrableRightsModel : LegalModel (List Art17RegistrableRight) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 17, "1"⟩
      "民用航空器权利人可以就下列权利分别向国务院民用航空主管部门申请办理权利登记；未经登记，不得对抗善意第三人：\n\n（一）民用航空器所有权；\n\n（二）通过购买行为取得并占有民用航空器的权利；\n\n（三）根据融资租赁合同或者租赁期限为六个月以上的租赁合同占有民用航空器的权利；\n\n（四）民用航空器抵押权。")
    "列明民用航空器所有权、购买取得占有权、融资租赁或六个月以上普通租赁占有权及抵押权四类可登记权利。"
    "采用登记对抗主义：未经登记不得对抗善意第三人。"
    [.ownership, .purchasePossession, .leaseOrFinanceLeasePossession, .mortgage]

/-- 第十七条第一款四类可登记权利词项映射。 -/
@[legal_model] def art17RegistrableRightsMapping :
    LegalModel.EnumerationMapping art17RegistrableRightsModel :=
  art17RegistrableRightsModel.mapAtoms
    [("民用航空器所有权", .ownership),
     ("通过购买行为取得并占有民用航空器的权利", .purchasePossession),
     ("根据融资租赁合同或者租赁期限为六个月以上的租赁合同占有民用航空器的权利", .leaseOrFinanceLeasePossession),
     ("民用航空器抵押权", .mortgage)]

/-- 第十七条第一款第（三）项：精确公历判断普通租赁合同期限是否满六个月（复用 `TimePeriod.computePeriodEnd`）。
不含融资租赁情形；融资租赁不论期限长短均可登记。 -/
@[legal_model] def art17LeaseAtLeastSixMonthsModel :
    LegalModel (Ymd → Ymd → TimeOutcome Bool) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 17, "1"⟩
      "民用航空器权利人可以就下列权利分别向国务院民用航空主管部门申请办理权利登记；未经登记，不得对抗善意第三人：\n\n（一）民用航空器所有权；\n\n（二）通过购买行为取得并占有民用航空器的权利；\n\n（三）根据融资租赁合同或者租赁期限为六个月以上的租赁合同占有民用航空器的权利；\n\n（四）民用航空器抵押权。")
    "普通租赁合同自起租日起按精确公历六个月计算最短满期日（排除 180 天近似），租期届满日不早于该六个月满期日即满足“租赁期限为六个月以上”。"
    "输入任一日期非法或租期结束日早于起租日时返回 `.unknown` 失败关闭。"
    (fun leaseStart leaseEnd =>
      if !leaseStart.valid || !leaseEnd.valid then .unknown .invalidDate
      else if !leaseStart.le leaseEnd then .unknown .chronologyViolation
      else
        match computePeriodEnd leaseStart (.months 6) .includeStartDay .noRollover (fun _ => .workday) with
        | .unknown r => .unknown r
        | .determined minEnd => .determined (minEnd.le leaseEnd))
    (externalFacts := ["租赁合同起租公历日期与租期届满公历日期。"])

/-- 第十七条第（三）项：精确公历六个月租赁门槛全称性质（覆盖非法日期、时间倒置与合法顺时全输入域）及闰年边界见证。 -/
theorem art17_lease_six_months_calendar_witness :
    (∀ s e : Ymd, (s.valid = false ∨ e.valid = false) →
      art17LeaseAtLeastSixMonthsModel.expected s e = .unknown .invalidDate) ∧
    (∀ s e : Ymd, s.valid = true → e.valid = true → s.le e = false →
      art17LeaseAtLeastSixMonthsModel.expected s e = .unknown .chronologyViolation) ∧
    (∀ s e : Ymd, s.valid = true → e.valid = true → s.le e = true →
      art17LeaseAtLeastSixMonthsModel.expected s e =
        match computePeriodEnd s (.months 6) .includeStartDay .noRollover (fun _ => .workday) with
        | .unknown r => .unknown r
        | .determined minEnd => .determined (minEnd.le e)) ∧
    art17LeaseAtLeastSixMonthsModel.expected ⟨2026, 7, 1⟩ ⟨2026, 12, 31⟩ = .determined true ∧
    art17LeaseAtLeastSixMonthsModel.expected ⟨2026, 7, 1⟩ ⟨2026, 12, 30⟩ = .determined false ∧
    art17LeaseAtLeastSixMonthsModel.expected ⟨2027, 8, 31⟩ ⟨2028, 2, 29⟩ = .determined true ∧
    art17LeaseAtLeastSixMonthsModel.expected ⟨2026, 7, 10⟩ ⟨2026, 7, 1⟩ = .unknown .chronologyViolation ∧
    art17LeaseAtLeastSixMonthsModel.expected ⟨2026, 2, 30⟩ ⟨2026, 9, 1⟩ = .unknown .invalidDate := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · intro s e h
    rcases h with hs | he
    · simp [art17LeaseAtLeastSixMonthsModel, LegalModel.literal, hs]
    · simp [art17LeaseAtLeastSixMonthsModel, LegalModel.literal, he]
  · intro s e hs he hlt
    simp [art17LeaseAtLeastSixMonthsModel, LegalModel.literal, hs, he, hlt]
  · intro s e hs he hle
    simp [art17LeaseAtLeastSixMonthsModel, LegalModel.literal, hs, he, hle]

/-- 第十七条第一至三款：权利登记资格、对抗善意第三人效力、所有权转让书面形式与抵押共同申请判定。
返回（可申请权利登记，可对抗善意第三人，所有权转让合同形式合规，抵押权登记申请主体合规）。 -/
@[legal_model] def art17RightsRegistrationModel :
    LegalModel (Art17RegistrableRight → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 17, "1"⟩
      "民用航空器权利人可以就下列权利分别向国务院民用航空主管部门申请办理权利登记；未经登记，不得对抗善意第三人：\n\n（一）民用航空器所有权；\n\n（二）通过购买行为取得并占有民用航空器的权利；\n\n（三）根据融资租赁合同或者租赁期限为六个月以上的租赁合同占有民用航空器的权利；\n\n（四）民用航空器抵押权。")
    "四类权利均可申请登记（其中普通租赁须满六个月或属融资租赁），未经登记不得对抗善意第三人；转让所有权须签书面合同；抵押权登记须抵押权人与抵押人共同申请。"
    "四项输出分别检验可登记性、对抗善意第三人效力、第二款书面形式及第三款共同申请。"
    (fun right isFinanceLease leaseAtLeast6M registered writtenTransferContract mortgageeApplied mortgagorApplied =>
      let registrable :=
        match right with
        | .leaseOrFinanceLeasePossession => isFinanceLease.or leaseAtLeast6M
        | _ => .established
      let opposableToBonaFideThirdParty := registrable.and registered
      let transferFormOk :=
        match right with
        | .ownership => writtenTransferContract
        | _ => .established
      let mortgageJointAppOk :=
        match right with
        | .mortgage => mortgageeApplied.and mortgagorApplied
        | _ => .established
      (registrable, opposableToBonaFideThirdParty, transferFormOk, mortgageJointAppOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 17, "2"⟩ "转让民用航空器所有权，应当签订书面合同。")
        "第二款：转让民用航空器所有权须签订书面合同。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 17, "3"⟩ "民用航空器抵押权登记由抵押权人和抵押人共同向国务院民用航空主管部门申请办理。")
        "第三款：抵押权登记须抵押权人与抵押人共同申请。"])
    (externalFacts := ["权利类别、是否融资租赁、普通租赁是否满六个月、是否已办理登记、是否签订书面转让合同、抵押权人与抵押人是否共同申请。"])

/-- 第十七条：四类权利登记、对抗效力、书面转让与抵押共同申请四输出全称充要条件。 -/
theorem art17_rights_registration_iff (r : Art17RegistrableRight)
    (fin l6 reg writ mee mor : FactStatus) :
    ((art17RightsRegistrationModel.expected r fin l6 reg writ mee mor).1 = .established ↔
      r ≠ .leaseOrFinanceLeasePossession ∨ fin = .established ∨ l6 = .established) ∧
    ((art17RightsRegistrationModel.expected r fin l6 reg writ mee mor).1 = .negated ↔
      r = .leaseOrFinanceLeasePossession ∧ fin = .negated ∧ l6 = .negated) ∧
    ((art17RightsRegistrationModel.expected r fin l6 reg writ mee mor).2.1 = .established ↔
      (r ≠ .leaseOrFinanceLeasePossession ∨ fin = .established ∨ l6 = .established) ∧
      reg = .established) ∧
    ((art17RightsRegistrationModel.expected r fin l6 reg writ mee mor).2.1 = .negated ↔
      (r = .leaseOrFinanceLeasePossession ∧ fin = .negated ∧ l6 = .negated) ∨
      reg = .negated) ∧
    ((art17RightsRegistrationModel.expected r fin l6 reg writ mee mor).2.2.1 = .established ↔
      r ≠ .ownership ∨ writ = .established) ∧
    ((art17RightsRegistrationModel.expected r fin l6 reg writ mee mor).2.2.1 = .negated ↔
      r = .ownership ∧ writ = .negated) ∧
    ((art17RightsRegistrationModel.expected r fin l6 reg writ mee mor).2.2.2 = .established ↔
      r ≠ .mortgage ∨ (mee = .established ∧ mor = .established)) ∧
    ((art17RightsRegistrationModel.expected r fin l6 reg writ mee mor).2.2.2 = .negated ↔
      r = .mortgage ∧ (mee = .negated ∨ mor = .negated)) := by
  cases r <;>
    simp [art17RightsRegistrationModel, LegalModel.literal, and_est_iff, and_neg_iff,
      or_est_iff, or_neg_iff]

/-- 第十八条第一、二款：同一航空器权利统一登记簿记载及公众查询复制摘录权。
返回（同一航空器权利记载于同一登记簿合规，公众查询复制摘录权获保障）。 -/
@[legal_model] def art18RightsRegisterPublicityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 18, "1"⟩
      "国务院民用航空主管部门设立民用航空器权利登记簿。同一民用航空器的权利登记事项应当记载于同一权利登记簿中。")
    "同一民用航空器的全部权利登记事项须记载于同一权利登记簿中，并供公众查询、复制或者摘录。"
    "两项输出区分登记簿一元化记载与公众查阅复制摘录公开义务。"
    (fun sameAircraftSameRegister publicInspectionAllowed publicCopyAndExcerptAllowed =>
      (sameAircraftSameRegister, publicInspectionAllowed.and publicCopyAndExcerptAllowed))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 18, "2"⟩ "民用航空器权利登记事项，可以供公众查询、复制或者摘录。")
        "第二款：权利登记事项供公众查询、复制或者摘录。"])
    (externalFacts := ["同一航空器权利是否记载于同一权利登记簿、是否向公众开放查询、是否允许复制与摘录。"])

/-- 第十八条：统一权利登记簿与公众查阅权双输出全称充要条件。 -/
theorem art18_rights_register_publicity_iff (same insp copy : FactStatus) :
    ((art18RightsRegisterPublicityModel.expected same insp copy).1 = .established ↔ same = .established) ∧
    ((art18RightsRegisterPublicityModel.expected same insp copy).1 = .negated ↔ same = .negated) ∧
    ((art18RightsRegisterPublicityModel.expected same insp copy).2 = .established ↔
      insp = .established ∧ copy = .established) ∧
    ((art18RightsRegisterPublicityModel.expected same insp copy).2 = .negated ↔
      insp = .negated ∨ copy = .negated) := by
  simp [art18RightsRegisterPublicityModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第十九条：民用航空器国籍登记或权利登记转移至国外的限制。 -/
@[legal_model] def art19TransferRegistrationAbroadModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 19, "1"⟩
      "除民用航空器经依法强制拍卖外，在已经登记的民用航空器权利得到补偿或者民用航空器权利人同意之前，民用航空器的国籍登记或者权利登记不得转移至国外。")
    "存在已登记民用航空器权利时，非经依法强制拍卖、且该权利尚未得到补偿也未获权利人同意的，不得将国籍登记或权利登记转移至国外。"
    "无已登记权利、经依法强制拍卖、权利已得补偿或权利人已同意四者居其一即允许转移至国外。"
    (fun hasRegisteredRights judicialForcedAuction rightsCompensated rightsHolderConsented =>
      hasRegisteredRights.not.or
        (judicialForcedAuction.or (rightsCompensated.or rightsHolderConsented)))
    (externalFacts := ["是否存在已登记的民用航空器权利、是否经依法强制拍卖、已登记权利是否得到补偿、权利人是否同意转移。"])

/-- 第十九条：登记转移至国外限制与三项例外全称充要条件。 -/
theorem art19_transfer_registration_abroad_iff (hasR auct comp cons : FactStatus) :
    (art19TransferRegistrationAbroadModel.expected hasR auct comp cons = .established ↔
      hasR = .negated ∨ auct = .established ∨ comp = .established ∨ cons = .established) ∧
    (art19TransferRegistrationAbroadModel.expected hasR auct comp cons = .negated ↔
      hasR = .established ∧ auct = .negated ∧ comp = .negated ∧ cons = .negated) := by
  simp [art19TransferRegistrationAbroadModel, LegalModel.literal, or_est_iff, or_neg_iff,
    not_est_iff, not_neg_iff]

/-! ## 第二十条至第二十四条：民用航空器优先权、精确公历三个月期间与拍卖拨付顺位 -/

/-- 第二十条第一至三款：民用航空器优先权成立、先于抵押权受偿与随债权转移。
返回（享有民用航空器优先权，优先于抵押权受偿，债权受让人承继优先权）。 -/
@[legal_model] def art20AircraftLienModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 20, "1"⟩
      "民用航空器优先权，是指债权人依照本法第二十一条规定，向民用航空器所有人、承租人提出请求，对产生该请求的民用航空器具有优先受偿的权利。")
    "依第二十一条享有特定债权并向所有人或承租人提出请求的，对该航空器享有先于抵押权受偿的优先权，且优先权随该债权转移而自动转移。"
    "三项输出分别刻画优先权产生、先于抵押权顺位及随债权移转性。"
    (fun qualifyingArt21Claim claimAgainstOwnerOrLessee claimTransferred lienStillActive =>
      let hasLien := qualifyingArt21Claim.and (claimAgainstOwnerOrLessee.and lienStillActive)
      (hasLien, hasLien, hasLien.and claimTransferred))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 20, "2"⟩ "民用航空器优先权先于民用航空器抵押权受偿。")
        "第二款：优先权绝对先于抵押权受偿。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 20, "3"⟩ "本法第二十一条规定的债权转移的，其民用航空器优先权随之转移。")
        "第三款：第二十一条债权转移时优先权随之转移。"])
    (externalFacts := ["债权是否属于第二十一条两类债权、是否向所有人或承租人提出请求、债权是否已转移、优先权是否尚未终止。"])

/-- 第二十条：优先权成立、先于抵押权与随债权转移三输出全称充要条件。 -/
theorem art20_aircraft_lien_iff (c21 req trans act : FactStatus) :
    ((art20AircraftLienModel.expected c21 req trans act).1 = .established ↔
      c21 = .established ∧ req = .established ∧ act = .established) ∧
    ((art20AircraftLienModel.expected c21 req trans act).1 = .negated ↔
      c21 = .negated ∨ req = .negated ∨ act = .negated) ∧
    ((art20AircraftLienModel.expected c21 req trans act).2.1 =
      (art20AircraftLienModel.expected c21 req trans act).1) ∧
    ((art20AircraftLienModel.expected c21 req trans act).2.2 = .established ↔
      c21 = .established ∧ req = .established ∧ act = .established ∧ trans = .established) ∧
    ((art20AircraftLienModel.expected c21 req trans act).2.2 = .negated ↔
      c21 = .negated ∨ req = .negated ∨ act = .negated ∨ trans = .negated) := by
  simp [art20AircraftLienModel, LegalModel.literal, and_est_iff, and_neg_iff, and_assoc, or_assoc]

/-- 第二十一条第一款明列的两类享有民用航空器优先权的债权。 -/
@[legal_model, legal_non_action] inductive Art21LienClaimKind where
  | salvageRemuneration
  | necessaryPreservationAndMaintenanceExpense
  deriving DecidableEq, Repr

/-- 第二十一条第一款：两类优先权债权范围模型。 -/
@[legal_model] def art21LienClaimKindsModel : LegalModel (List Art21LienClaimKind) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 21, "1"⟩
      "下列各项债权具有民用航空器优先权：\n\n（一）援救该民用航空器的报酬；\n\n（二）保管维护该民用航空器的必需费用。")
    "仅援救该民用航空器的报酬与保管维护该民用航空器的必需费用两类债权享有民用航空器优先权。"
    "排他列举，其他普通债权不享有民用航空器优先权。"
    [.salvageRemuneration, .necessaryPreservationAndMaintenanceExpense]

/-- 第二十一条第一款两类优先权债权词项映射。 -/
@[legal_model] def art21LienClaimKindsMapping :
    LegalModel.EnumerationMapping art21LienClaimKindsModel :=
  art21LienClaimKindsModel.mapAtoms
    [("援救该民用航空器的报酬", .salvageRemuneration),
     ("保管维护该民用航空器的必需费用", .necessaryPreservationAndMaintenanceExpense)]

/-- 第二十一条第二款：同类优先权债权“后发生的先受偿”逆序顺位比较（输入两项债权发生日序号 `occurredDayA`, `occurredDayB`）。
返回 `true` 表示债权 A 严格先于债权 B 受偿（即 `occurredDayB < occurredDayA`）。 -/
@[legal_model] def art21InversePriorityOrderModel : LegalModel (Nat → Nat → Bool) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 21, "2"⟩
      "前款规定的债权，后发生的先受偿；债权人应当自援救或者保管维护工作终了之日起三个月内，就其债权向国务院民用航空主管部门申请登记。")
    "第二十一条第一款所列两类优先权债权适用逆时序受偿规则：后发生的债权优先于先发生的债权受偿。"
    "输入为两项债权的序数时间戳，仅比较严格先后；同日发生需结合具体时点或按比例另行核定。"
    (fun occurredDayA occurredDayB => decide (occurredDayB < occurredDayA))
    (externalFacts := ["两项优先权债权各自发生的先后时间序数。"])

/-- 第二十一条：后发生先受偿逆序严格偏序性质（反对称、传递、严格后发生优先）。 -/
theorem art21_inverse_priority_order_spec (a b c : Nat) :
    (art21InversePriorityOrderModel.expected a b = true ↔ b < a) ∧
    (art21InversePriorityOrderModel.expected a b = true →
      art21InversePriorityOrderModel.expected b a = false) ∧
    (art21InversePriorityOrderModel.expected a b = true →
      art21InversePriorityOrderModel.expected b c = true →
      art21InversePriorityOrderModel.expected a c = true) := by
  refine ⟨by simp [art21InversePriorityOrderModel, LegalModel.literal], ?_, ?_⟩
  · intro h
    simp only [art21InversePriorityOrderModel, LegalModel.literal, decide_eq_true_eq] at h
    have hna : ¬ a < b := Nat.not_lt.mpr (Nat.le_of_lt h)
    simp [art21InversePriorityOrderModel, LegalModel.literal, hna]
  · intro h1 h2
    simp only [art21InversePriorityOrderModel, LegalModel.literal, decide_eq_true_eq] at h1 h2 ⊢
    exact Nat.lt_trans h2 h1

/-- 第二十一条第二款与第二十三条第一款：精确公历三个月登记及终止期满日计算（复用 `TimePeriod.computePeriodEnd`，杜绝 90 日近似）。 -/
@[legal_model] def art21And23ThreeMonthDeadlineModel :
    LegalModel (Ymd → StartRule → TimeOutcome Ymd) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 21, "2"⟩
      "前款规定的债权，后发生的先受偿；债权人应当自援救或者保管维护工作终了之日起三个月内，就其债权向国务院民用航空主管部门申请登记。")
    "援救或保管维护工作终了之日起三个月登记及终止期限严格按公历三个月运算（自动处理大小月与闰年月末截断），并显式开放起算日排除/包含参数供双候选对照。"
    "不作 90 日硬编码近似；第二十三条除斥期间不因节假日另设顺延（`.noRollover`）。"
    (fun completionDate startRule =>
      computePeriodEnd completionDate (.months 3) startRule .noRollover (fun _ => .workday))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 23, "1"⟩
        "民用航空器优先权自援救或者保管维护工作终了之日起满三个月时终止；但是，债权人就其债权已经依照本法第二十一条规定登记，并具有下列情形之一的除外：\n\n（一）债权人、债务人已经就此项债权的金额达成协议；\n\n（二）有关此项债权的诉讼已经开始。")
        "第二十三条第一款：同一起算点起满三个月时优先权终止。"])
    (externalFacts := ["援救或保管维护工作终了公历日期、起算当日计入规则。"])

/-- 第二十一条/第二十三条三个月期限起算日核查情形。 -/
@[legal_model] structure Art21StartDayCase where
  completionDate : Ymd
  actionDate : Ymd
  deriving DecidableEq, Repr

/-- 第二十一条/第二十三条：判断 `actionDate` 是否仍在三个月登记/存续期内。 -/
@[legal_model] def art21WithinThreeMonthsModel :
    LegalModel (StartRule → Art21StartDayCase → Bool) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 21, "2"⟩
      "前款规定的债权，后发生的先受偿；债权人应当自援救或者保管维护工作终了之日起三个月内，就其债权向国务院民用航空主管部门申请登记。")
    "在给定工作终了日、核查日及起算日规则下，检验该核查日是否未超过三个月公历届满日。"
    "起算日非法或核查日早于工作终了日时返回 `false`。"
    (fun startRule c =>
      if !c.completionDate.valid || !c.actionDate.valid || !c.completionDate.le c.actionDate then
        false
      else
        match art21And23ThreeMonthDeadlineModel.expected c.completionDate startRule with
        | .determined endDay => c.actionDate.le endDay
        | .unknown _ => false)
    (externalFacts := ["援救或保管维护工作终了日与申请登记/主张权利核查日。"])

/-- 候选解释甲（未核验）：体系衔接民法典第二百零一条，排除工作终了当日，自次日起算三个公历月（`.excludeStartDay`）。 -/
@[legal_auxiliary "第二十一条/第二十三条三个月起算日的未核验候选解释（排除终了当日）"]
def art21ExcludeStartDayCandidate : Candidate Art21StartDayCase where
  id := "cav_art21_art23_exclude_completion_day"
  provisionId := "cn_05_024#21.2"
  methods := [.systematic]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国民用航空法》（2026-07-01）第二十一条、第二十三条体系衔接《民法典》第二百零一条（开始的当日不计入）"
    effectiveDate := some 20260701
    scopeNote := "适用于援救或保管维护工作终了之日起三个月登记及优先权终止期满日计算。"
  }
  status := .unverified
  applies := fun c => c.completionDate.valid = true ∧ c.actionDate.valid = true ∧ c.completionDate.le c.actionDate = true
  holds := fun c => art21WithinThreeMonthsModel.expected .excludeStartDay c = true

/-- 候选解释乙（未核验）：依“自援救或者保管维护工作终了之日起”字面起算，终了当日计入三个月期间（`.includeStartDay`）。 -/
@[legal_auxiliary "第二十一条/第二十三条三个月起算日的未核验候选解释（包含终了当日）"]
def art21IncludeStartDayCandidate : Candidate Art21StartDayCase where
  id := "cav_art21_art23_include_completion_day"
  provisionId := "cn_05_024#21.2"
  methods := [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国民用航空法》（2026-07-01）第二十一条、第二十三条（字面“自工作终了之日起”包含当日读法）"
    effectiveDate := some 20260701
    scopeNote := "适用于援救或保管维护工作终了之日起三个月登记及优先权终止期满日计算。"
  }
  status := .unverified
  applies := fun c => c.completionDate.valid = true ∧ c.actionDate.valid = true ∧ c.completionDate.le c.actionDate = true
  holds := fun c => art21WithinThreeMonthsModel.expected .includeStartDay c = true

/-- 第二十一条/第二十三条：三个月起算日双候选精确分歧域全称充要条件。
在有效日期域内，两项候选解释发生分歧当且仅当：按包含当日算已届满（`actionDate > endIncl`），
而按排除当日算尚未届满（`actionDate ≤ endExcl`）。 -/
theorem art21_start_day_candidates_disagreement_iff (c : Art21StartDayCase)
    (endExcl endIncl : Ymd)
    (hValid : c.completionDate.valid = true ∧ c.actionDate.valid = true ∧
      c.completionDate.le c.actionDate = true)
    (hExcl : art21And23ThreeMonthDeadlineModel.expected c.completionDate .excludeStartDay = .determined endExcl)
    (hIncl : art21And23ThreeMonthDeadlineModel.expected c.completionDate .includeStartDay = .determined endIncl) :
    ((art21ExcludeStartDayCandidate.holds c ∧ ¬ art21IncludeStartDayCandidate.holds c) ∨
     (art21IncludeStartDayCandidate.holds c ∧ ¬ art21ExcludeStartDayCandidate.holds c)) ↔
      ((c.actionDate.le endExcl = true ∧ c.actionDate.le endIncl = false) ∨
       (c.actionDate.le endIncl = true ∧ c.actionDate.le endExcl = false)) := by
  rcases hValid with ⟨h1, h2, h3⟩
  simp [art21ExcludeStartDayCandidate, art21IncludeStartDayCandidate,
    art21WithinThreeMonthsModel, LegalModel.literal, h1, h2, h3, hExcl, hIncl]

/-- 第二十一条/第二十三条：非重言见证（双有效、分歧点、双失效）与闰年月末精确截断验证。
2027-11-30 工作终了加三个公历月精确截断至闰年 2028-02-29（排除起算日）；
2026-07-01 工作终了时：2026-09-30 双有效、2026-10-01 分歧、2026-10-02 双失效。 -/
theorem art21_start_day_candidates_witness_and_leap :
    art21ExcludeStartDayCandidate.status = .unverified ∧
    art21IncludeStartDayCandidate.status = .unverified ∧
    art21And23ThreeMonthDeadlineModel.expected ⟨2027, 11, 30⟩ .excludeStartDay = .determined ⟨2028, 2, 29⟩ ∧
    art21WithinThreeMonthsModel.expected .excludeStartDay ⟨⟨2026, 7, 1⟩, ⟨2026, 9, 30⟩⟩ = true ∧
    art21WithinThreeMonthsModel.expected .includeStartDay ⟨⟨2026, 7, 1⟩, ⟨2026, 9, 30⟩⟩ = true ∧
    art21WithinThreeMonthsModel.expected .excludeStartDay ⟨⟨2026, 7, 1⟩, ⟨2026, 10, 1⟩⟩ = true ∧
    art21WithinThreeMonthsModel.expected .includeStartDay ⟨⟨2026, 7, 1⟩, ⟨2026, 10, 1⟩⟩ = false ∧
    art21WithinThreeMonthsModel.expected .excludeStartDay ⟨⟨2026, 7, 1⟩, ⟨2026, 10, 2⟩⟩ = false ∧
    art21WithinThreeMonthsModel.expected .includeStartDay ⟨⟨2026, 7, 1⟩, ⟨2026, 10, 2⟩⟩ = false ∧
    DisagreeOn
      (fun c => c.completionDate.valid = true ∧ c.actionDate.valid = true ∧ c.completionDate.le c.actionDate = true)
      art21ExcludeStartDayCandidate.holds art21IncludeStartDayCandidate.holds := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨⟨⟨2026, 7, 1⟩, ⟨2026, 10, 1⟩⟩, by decide, Or.inl ?_⟩
  simp [art21ExcludeStartDayCandidate, art21IncludeStartDayCandidate]
  decide

/-- 第二十二条：民用航空器优先权的行使方式（必须通过人民法院扣押产生优先权的航空器）。 -/
@[legal_model] def art22LienEnforcementModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 22, "1"⟩
      "民用航空器优先权应当通过人民法院扣押产生优先权的民用航空器行使。")
    "行使民用航空器优先权必须通过人民法院依法扣押产生该优先权的特定民用航空器。"
    "私力扣留或扣押非产生该优先权的其他航空器均不符合本条行使要件。"
    (fun throughPeoplesCourt aircraftArrested isOriginatingAircraft =>
      throughPeoplesCourt.and (aircraftArrested.and isOriginatingAircraft))
    (externalFacts := ["是否通过人民法院实施、是否扣押航空器、被扣押的是否系产生该优先权的民用航空器。"])

/-- 第二十二条：人民法院扣押行使优先权全称充要条件。 -/
theorem art22_lien_enforcement_iff (court arrest orig : FactStatus) :
    (art22LienEnforcementModel.expected court arrest orig = .established ↔
      court = .established ∧ arrest = .established ∧ orig = .established) ∧
    (art22LienEnforcementModel.expected court arrest orig = .negated ↔
      court = .negated ∨ arrest = .negated ∨ orig = .negated) := by
  simp [art22LienEnforcementModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第二十三条第一、二款：民用航空器优先权满三个月终止、抗辩例外与所有权转让/强制拍卖消灭规则。
返回（因满三个月而终止，因所有权转让或强制拍卖而消灭）。 -/
@[legal_model] def art23LienExtinctionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 23, "1"⟩
      "民用航空器优先权自援救或者保管维护工作终了之日起满三个月时终止；但是，债权人就其债权已经依照本法第二十一条规定登记，并具有下列情形之一的除外：\n\n（一）债权人、债务人已经就此项债权的金额达成协议；\n\n（二）有关此项债权的诉讼已经开始。")
    "满三个月时优先权终止，仅在已依第二十一条登记且已就金额达成协议或诉讼已开始时得以存续；优先权不因所有权转让消灭，但经依法强制拍卖的消灭。"
    "单纯登记而未达成金额协议亦未起诉的，满三个月时优先权仍告终止。"
    (fun threeMonthsElapsed registeredPerArt21 amountAgreed litigationStarted ownershipTransferred forcedAuction =>
      let preservedAfter3M := registeredPerArt21.and (amountAgreed.or litigationStarted)
      let terminatedByTime := threeMonthsElapsed.and preservedAfter3M.not
      let extinguishedByAuction := forcedAuction
      let _ := ownershipTransferred
      (terminatedByTime, extinguishedByAuction))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 23, "2"⟩
        "民用航空器优先权不因民用航空器所有权的转让而消灭；但是，民用航空器经依法强制拍卖的除外。")
        "第二款：所有权转让不消灭优先权，依法强制拍卖消灭优先权。"])
    (externalFacts := ["自工作终了日起是否已满三个月、是否已依第21条登记、双方是否已就债权金额达成协议、诉讼是否已开始、所有权是否转让、是否经依法强制拍卖。"])

/-- 第二十三条：满三个月终止、单纯登记不能保权、所有权转让免疫与强制拍卖消灭全称充要条件。 -/
theorem art23_lien_extinction_iff (elap reg agr lit trans auct : FactStatus) :
    ((art23LienExtinctionModel.expected elap reg agr lit trans auct).1 = .established ↔
      elap = .established ∧ (reg = .negated ∨ (agr = .negated ∧ lit = .negated))) ∧
    ((art23LienExtinctionModel.expected elap reg agr lit trans auct).1 = .negated ↔
      elap = .negated ∨ (reg = .established ∧ (agr = .established ∨ lit = .established))) ∧
    ((art23LienExtinctionModel.expected elap reg agr lit trans auct).2 = .established ↔
      auct = .established) ∧
    ((art23LienExtinctionModel.expected elap reg agr lit trans auct).2 = .negated ↔
      auct = .negated) := by
  simp [art23LienExtinctionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第二十四条：执行判决及拍卖共同利益费用从拍卖价款中先行拨付（精确整数分 `Nat` 分配）。
输入：（拍卖所得价款分，共同利益执行拍卖费用分，优先权债权总额分，抵押权债权总额分）。
返回：（先行拨付费用分，优先权受偿分，抵押权受偿分，剩余价款分）。 -/
@[legal_model] def art24AuctionDistributionFenModel :
    LegalModel (Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 24, "1"⟩
      "为了债权人的共同利益，在执行人民法院判决以及拍卖过程中产生的费用，应当从民用航空器拍卖所得价款中先行拨付。")
    "民用航空器拍卖所得价款（整数分）须按严格顺位分配：第一顺位先行拨付共同利益执行与拍卖费用，余额先偿付民用航空器优先权（第 20 条第 2 款），再偿付抵押权。"
    "全程采用精确自然数整数分算术，守恒恒等式保证零分差漏损。"
    (fun proceedsFen commonCostsFen lienClaimsFen mortgageClaimsFen =>
      let paidCosts := min proceedsFen commonCostsFen
      let remAfterCosts := proceedsFen - paidCosts
      let paidLien := min remAfterCosts lienClaimsFen
      let remAfterLien := remAfterCosts - paidLien
      let paidMortgage := min remAfterLien mortgageClaimsFen
      let surplus := remAfterLien - paidMortgage
      (paidCosts, paidLien, paidMortgage, surplus))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 20, "2"⟩ "民用航空器优先权先于民用航空器抵押权受偿。")
        "联动第二十条第二款：共同利益费用先行拨付后的余额先偿优先权、后偿抵押权。"])
    (externalFacts := ["拍卖所得价款、共同利益执行拍卖费用、有效优先权债权额、有效抵押权债权额（均以整数分计）。"])

/-- 第二十四条：拍卖价款先行拨付全输出精确顺位公式、守恒恒等式与边界性质（全称自然数整数分）。 -/
theorem art24_auction_distribution_spec (p c l m : Nat) :
    let (pc, pl, pm, s) := art24AuctionDistributionFenModel.expected p c l m
    pc = min p c ∧
    pl = min (p - pc) l ∧
    pm = min (p - pc - pl) m ∧
    s = p - pc - pl - pm ∧
    pc + pl + pm + s = p ∧
    pc ≤ c ∧ pl ≤ l ∧ pm ≤ m ∧
    (p ≤ c → pl = 0 ∧ pm = 0 ∧ s = 0) ∧
    (c + l ≤ p → pc = c ∧ pl = l) ∧
    (c + l + m ≤ p → pc = c ∧ pl = l ∧ pm = m) := by
  dsimp only [art24AuctionDistributionFenModel, LegalModel.literal]
  omega

end CnLaw.Semantics.Economic.CivilAviation.AircraftNationalityAndRights
