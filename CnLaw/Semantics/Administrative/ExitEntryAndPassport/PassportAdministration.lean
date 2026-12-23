import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Administrative.ExitEntryAndPassport.LegalLiabilityAndDefects
import CnLaw.Semantics.Administrative.ExitEntryAndPassport.StayWorkAndPermanentResidence
import CnLaw.Semantics.Administrative.Passport.Issuance

/-!
# 《中华人民共和国护照法》其余全部条文及与《出境入境管理法》跨法衔接证明（第1、2、5、8、9、12、15、17–26条）

2006年4月29日通过，2007年1月1日施行，现行有效（全国法律骨架 `cn_04_048`）。
官方文本核对自国家法律法规数据库与固定镜像 `lexifina/china-law@8cfb75cf/法律/护照法`。

本模块完整覆盖 `Passport.Issuance`（第3、4、7、10、11、13、14、16条）与 `PublicServices.Identity`（第6条）
之外的全部17个《护照法》条文，实现《护照法》26/26全条文覆盖，并建立与《出境入境管理法》的跨法精确对照：
1. 基础定位、申请、种类、登记与技术保密（第1、2、5、8、9、12条）：
   - 显性对比第7条第1款普通护照8项登记项目（含“签发地点”）与第9条第1款外交/公务护照7项登记项目（不含“签发地点”）；
2. 案件扣押与法律责任（第15、17–20条）：
   - 第15条五类办案扣押机关（如实按2006年原文保留“行政监察机关”，并在 `scopeNote` 注明2018年《监察法》机构演进）；
   - **跨法多解释分歧证明（`CnLaw.Kernel.Interpretation`）**：对“弄虚作假骗取护照且情节严重”一案，
     并行建构候选解释一（特别法优先 + 公安部《普通护照和出入境通行证签发管理办法》第27条指引适用《护照法》第17条：
     仅2,000–5,000元罚款、0日拘留）与候选解释二（后法涵盖“等出境入境证件”适用《出境入境管理法》第73条：
     10–15日拘留并处5,000–20,000元罚款），用纯内核证明 `DisagreeOn` 成立且单一口径不构成跨解释稳健结论；
   - 第18条提供伪造/变造护照或出售护照（刑事优先，不够刑事处罚时没收违法所得 + 10–15日拘留 + 2,000–5,000元罚款 + 收缴设备）、
     第19条持伪造变造或冒用护照出入国（边）境（明文转致《出境入境管理法》第71条）、第20条工作人员六项违法违纪处分；
3. 监制、收费、三类特种旅行证件与施行过渡（第21–26条）：
   - 第21条公安部/外交部式样监制分工、第22条工本费加注费上缴国库及两部委定价公布；
   - 第23条短期出国遗失被盗损毁申办旅行证、第24条边境贸易旅游申办出入境通行证、第25条海员申办海员证（呼应《出境入境管理法》第9条第3款）；
   - 第26条2007年1月1日施行及施行前签发护照在有效期内继续有效之过渡规则。
-/

namespace CnLaw.Semantics.Administrative.ExitEntryAndPassport.PassportAdministration
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.Administrative.ExitEntryAndPassport.LegalLiabilityAndDefects
open CnLaw.Semantics.Administrative.ExitEntryAndPassport.StayWorkAndPermanentResidence

@[legal_auxiliary "三值前提未确证时保留未定，避免越域推出肯定或否定结论"]
private def whenConfirmed (condition result : FactStatus) : FactStatus :=
  if condition = .established then result else .undetermined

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

/-! ## 第1、2、5条：立法宗旨、护照法律性质与禁止侵害、普通护照申请 -/

/-- 第1条：护照法立法宗旨核对。 -/
@[legal_model] def art1PassportPurpose :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 1, "1"⟩,
        "为了规范中华人民共和国护照的申请、签发和管理，保障中华人民共和国公民出入中华人民共和国国境的权益，促进对外交往，制定本法。"⟩
     methods := [.literal]
     conclusion := "第1条确立规范护照申请签发管理、保障公民出入国境权益、促进对外交往三项立法宗旨。"
     scopeNote := "仅作体系与目的解释基准，不直接创设具体发证或处罚构成要件。"
     externalFacts := ["三项立法宗旨的外部核定状态。"] },
   fun regulatesPassport protectsCitizenRights promotesExchange =>
     FactStatus.all [regulatesPassport, protectsCitizenRights, promotesExchange]⟩

theorem art1PassportPurpose_iff (a b c : FactStatus) :
    (art1PassportPurpose.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (art1PassportPurpose.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art1PassportPurpose, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

/-- 第2条第2款禁止任何组织或者个人实施的五类侵害护照行为。 -/
@[legal_model, legal_non_action] inductive PassportProhibitedAct where
  | forge
  | alter
  | transfer
  | intentionallyDamage
  | unlawfullyDetain
  deriving DecidableEq, Repr

@[legal_model] def art2ProhibitedActs : LegalModel (List PassportProhibitedAct) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 2, "2"⟩,
        "任何组织或者个人不得伪造、变造、转让、故意损毁或者非法扣押护照。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 2, "1"⟩,
         "中华人民共和国护照是中华人民共和国公民出入国境和在国外证明国籍和身份的证件。"⟩,
        .relatedProvision, "第2条第1款界定护照作为公民出入国境及在国外证明国籍身份的双重法律功能。"⟩
     ]
     conclusion := "任何组织或个人一律禁止实施伪造、变造、转让、故意损毁或非法扣押护照五类行为；合法办案扣押须符合第15条。"
     scopeNote := "第1款明确护照系在国外证明国籍和身份之证件；在境内证明身份之特别情形见《出境入境管理法》第14条（定居国外的中国公民）。"
     externalFacts := ["涉案行为是否属于五类禁止行为之一。"] },
   [.forge, .alter, .transfer, .intentionallyDamage, .unlawfullyDetain]⟩

@[legal_model] def art2ProhibitedActTerms : LegalModel.EnumerationMapping art2ProhibitedActs where
  entries := [
    ("伪造", [.forge]),
    ("变造", [.alter]),
    ("转让", [.transfer]),
    ("故意损毁", [.intentionallyDamage]),
    ("非法扣押", [.unlawfullyDetain])
  ]

@[legal_model] def art2PassportProtection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art2ProhibitedActs.reading.source
     methods := [.literal]
     conclusion := "伪造、变造、转让、故意损毁、非法扣押五类行为任一成立即违反第2条第2款禁令。"
     scopeNote := "仅判是否触犯第2条第2款禁止性规范，具体行政或刑事处罚另见第17–19条及《刑法》。"
     externalFacts := ["五类禁止行为各自是否成立。"] },
   fun forged altered transferred intentionallyDamaged unlawfullyDetained =>
     ((forged.or altered).or (transferred.or intentionallyDamaged)).or unlawfullyDetained⟩

theorem art2PassportProtection_iff (a b c d e : FactStatus) :
    (art2PassportProtection.expected a b c d e = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨
      d = .established ∨ e = .established) ∧
    (art2PassportProtection.expected a b c d e = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated ∧
      d = .negated ∧ e = .negated) := by
  simp [art2PassportProtection, either_iff, FactStatus.or_eq_negated_iff, or_assoc, and_assoc]

/-- 第5条：公民因非公务原因出国申请普通护照。 -/
@[legal_model] structure OrdinaryPassportFilingInput where
  isChineseCitizen : FactStatus
  nonOfficialAbroadReason : FactStatus
  filedInPerson : FactStatus
  filedAtHukouCountyPlusPoliceExitEntry : FactStatus

@[legal_model] def art5OrdinaryPassportFiling :
    LegalModel (OrdinaryPassportFilingInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 5, "1"⟩,
        "公民因前往外国定居、探亲、学习、就业、旅行、从事商务活动等非公务原因出国的，由本人向户籍所在地的县级以上地方人民政府公安机关出入境管理机构申请普通护照。"⟩
     methods := [.literal]
     conclusion := "中国公民因非公务原因出国申请普通护照，须由本人向户籍所在地县级以上地方公安出入境管理机构提出申请。"
     scopeNote := "本条反映2006年成文法原文之户籍所在地规则；后续全国通办等便民改革属行政改革措施，不改写2006年原文定位。"
     externalFacts := ["中国公民身份、非公务出国事由、是否本人申请及受理机构是否为户籍地县级以上公安出入境管理机构。"] },
   fun r => FactStatus.all
     [r.isChineseCitizen, r.nonOfficialAbroadReason, r.filedInPerson, r.filedAtHukouCountyPlusPoliceExitEntry]⟩

theorem art5OrdinaryPassportFiling_iff (r : OrdinaryPassportFilingInput) :
    (art5OrdinaryPassportFiling.expected r = .established ↔
      r.isChineseCitizen = .established ∧ r.nonOfficialAbroadReason = .established ∧
      r.filedInPerson = .established ∧ r.filedAtHukouCountyPlusPoliceExitEntry = .established) ∧
    (art5OrdinaryPassportFiling.expected r = .negated ↔
      r.isChineseCitizen = .negated ∨ r.nonOfficialAbroadReason = .negated ∨
      r.filedInPerson = .negated ∨ r.filedAtHukouCountyPlusPoliceExitEntry = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art5OrdinaryPassportFiling, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

/-! ## 第8、9、12条：外交与公务护照持用范围、登记项目差异及防伪保密 -/

/-- 第8条：外交护照、公务护照的法定持用主体与单位申请路径。 -/
@[legal_model] structure OfficialPassportEligibilityInput where
  isDiplomatConsularOrFamilyOrCourier : FactStatus
  isGovDispatchedMissionOrIgoStaffOrFamily : FactStatus
  otherCitizenOnOfficialDutyAbroad : FactStatus
  workUnitAppliedToForeignAffairs : FactStatus

@[legal_model] structure OfficialPassportEligibilityOutcome where
  holdsDiplomaticDirectly : FactStatus
  holdsServiceDirectly : FactStatus
  eligibleForDiscretionaryDiplomaticOrService : FactStatus

@[legal_model] def art8OfficialPassportEligibility :
    LegalModel (OfficialPassportEligibilityInput → OfficialPassportEligibilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 8, "1"⟩,
        "外交官员、领事官员及其随行配偶、未成年子女和外交信使持用外交护照。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 8, "2"⟩,
         "在中华人民共和国驻外使馆、领馆或者联合国、联合国专门机构以及其他政府间国际组织中工作的中国政府派出的职员及其随行配偶、未成年子女持用公务护照。"⟩,
        .relatedProvision, "第8条第2款界定直接持用公务护照的中国政府派出驻外使领馆/国际组织职员及其随行配偶、未成年子女。"⟩,
       ⟨⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 8, "3"⟩,
         "前两款规定之外的公民出国执行公务的，由其工作单位依照本法第四条第二款、第三款的规定向外交部门提出申请，由外交部门根据需要签发外交护照或者公务护照。"⟩,
        .relatedProvision, "第8条第3款规定其他出国执行公务公民须由工作单位向外交部门申请，由外交部门根据需要签发。"⟩
     ]
     conclusion := "外交/领事官员及随行配偶未成年子女与外交信使直接持外交护照；驻外使领馆及联合国/政府间国际组织中国政府派出职员及随行配偶未成年子女直接持公务护照；其他出国执行公务公民须由工作单位向外交部门申请，由外交部门裁量签发外交或公务护照。"
     scopeNote := "第1、2款随行子女明文限定“未成年子女”，成年子女不直接落入前两款范围。"
     externalFacts := ["人员身份类别、随行配偶/未成年子女身份、是否出国执行公务及工作单位是否向外交部门申请。"] },
   fun r =>
     { holdsDiplomaticDirectly := r.isDiplomatConsularOrFamilyOrCourier
       holdsServiceDirectly := r.isGovDispatchedMissionOrIgoStaffOrFamily
       eligibleForDiscretionaryDiplomaticOrService :=
         r.otherCitizenOnOfficialDutyAbroad.and r.workUnitAppliedToForeignAffairs }⟩

theorem art8OfficialPassport_spec (r : OfficialPassportEligibilityInput) :
    (art8OfficialPassportEligibility.expected r).holdsDiplomaticDirectly = r.isDiplomatConsularOrFamilyOrCourier ∧
    (art8OfficialPassportEligibility.expected r).holdsServiceDirectly = r.isGovDispatchedMissionOrIgoStaffOrFamily ∧
    ((art8OfficialPassportEligibility.expected r).eligibleForDiscretionaryDiplomaticOrService = .established ↔
      r.otherCitizenOnOfficialDutyAbroad = .established ∧ r.workUnitAppliedToForeignAffairs = .established) ∧
    ((art8OfficialPassportEligibility.expected r).eligibleForDiscretionaryDiplomaticOrService = .negated ↔
      r.otherCitizenOnOfficialDutyAbroad = .negated ∨ r.workUnitAppliedToForeignAffairs = .negated) := by
  simp [art8OfficialPassportEligibility, both_iff, FactStatus.and_eq_negated_iff]

/-- 第9条：外交护照、公务护照七项法定登记项目（对比第7条第1款普通护照八项，不含“签发地点”）。 -/
@[legal_model, legal_non_action] inductive DiplomaticServiceItem where
  | name
  | gender
  | birthDate
  | birthPlace
  | issueDate
  | validityPeriod
  | issuingAuthority
  deriving DecidableEq, Repr

@[legal_model] def art9OfficialPassportItems : LegalModel (List DiplomaticServiceItem) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 9, "1"⟩,
        "外交护照、公务护照的登记项目包括：护照持有人的姓名、性别、出生日期、出生地，护照的签发日期、有效期和签发机关。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 9, "2"⟩,
         "外交护照、公务护照的签发范围、签发办法、有效期以及公务护照的具体类别，由外交部规定。"⟩,
        .relatedProvision, "第9条第2款将外交、公务护照有效期及具体类别授权外交部规定。"⟩,
       ⟨⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 7, "1"⟩,
         "普通护照的登记项目包括：护照持有人的姓名、性别、出生日期、出生地，护照的签发日期、有效期、签发地点和签发机关。"⟩,
        .relatedProvision, "对照第7条第1款普通护照八项登记项目多出“签发地点”一项。"⟩
     ]
     conclusion := "外交护照与公务护照法定登记项目共7项（姓名、性别、出生日期、出生地、签发日期、有效期、签发机关），较第7条第1款普通护照8项少“签发地点”一项；其签发范围、办法、有效期与公务护照具体类别由外交部规定。"
     scopeNote := "严格按第9条第1款明列七项核对，不把第7条第1款普通护照的“签发地点”强加于外交/公务护照。"
     externalFacts := ["外交/公务护照载明的登记项目清单。"] },
   [.name, .gender, .birthDate, .birthPlace, .issueDate, .validityPeriod, .issuingAuthority]⟩

@[legal_model] def art9OfficialPassportItemTerms :
    LegalModel.EnumerationMapping art9OfficialPassportItems where
  entries := [
    ("姓名", [.name]),
    ("性别", [.gender]),
    ("出生日期", [.birthDate]),
    ("出生地", [.birthPlace]),
    ("签发日期", [.issueDate]),
    ("有效期", [.validityPeriod]),
    ("签发机关", [.issuingAuthority])
  ]

theorem art9OfficialPassportItems_count_is_7 :
    art9OfficialPassportItems.expected.length = 7 := by
  decide

/-- 第12条：护照视读机读双功能、国际防伪标准及公民个人信息保密义务。 -/
@[legal_model] structure PassportTechAndPrivacyInput where
  hasVisualReadingFunction : FactStatus
  hasMachineReadingFunction : FactStatus
  antiCounterfeitFollowsIntlStandard : FactStatus
  staffKeptPersonalInfoConfidential : FactStatus

@[legal_model] structure PassportTechAndPrivacyOutcome where
  technicalStandardMet : FactStatus
  confidentialityDutyMet : FactStatus

@[legal_model] def art12TechAndConfidentiality :
    LegalModel (PassportTechAndPrivacyInput → PassportTechAndPrivacyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 12, "3"⟩,
        "护照签发机关及其工作人员对因制作、签发护照而知悉的公民个人信息，应当予以保密。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 12, "1"⟩,
         "护照具备视读与机读两种功能。"⟩,
        .relatedProvision, "第12条第1款确立视读与机读双功能要求。"⟩,
       ⟨⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 12, "2"⟩,
         "护照的防伪性能参照国际技术标准制定。"⟩,
        .relatedProvision, "第12条第2款确立防伪性能参照国际技术标准。"⟩
     ]
     conclusion := "护照须同时具备视读与机读功能并参照国际防伪技术标准；护照签发机关及其工作人员对因制作、签发护照知悉的公民个人信息负有法定保密义务。"
     scopeNote := "泄露个人信息侵害公民合法权益时的处分与刑事责任见第20条第5项。"
     externalFacts := ["视读/机读功能配置、防伪标准采用情况及个人信息保密履行情况。"] },
   fun r =>
     { technicalStandardMet := FactStatus.all
         [r.hasVisualReadingFunction, r.hasMachineReadingFunction, r.antiCounterfeitFollowsIntlStandard]
       confidentialityDutyMet := r.staffKeptPersonalInfoConfidential }⟩

theorem art12TechAndConfidentiality_spec (r : PassportTechAndPrivacyInput) :
    ((art12TechAndConfidentiality.expected r).technicalStandardMet = .established ↔
      r.hasVisualReadingFunction = .established ∧ r.hasMachineReadingFunction = .established ∧
      r.antiCounterfeitFollowsIntlStandard = .established) ∧
    ((art12TechAndConfidentiality.expected r).technicalStandardMet = .negated ↔
      r.hasVisualReadingFunction = .negated ∨ r.hasMachineReadingFunction = .negated ∨
      r.antiCounterfeitFollowsIntlStandard = .negated) ∧
    (art12TechAndConfidentiality.expected r).confidentialityDutyMet = r.staffKeptPersonalInfoConfidential := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art12TechAndConfidentiality, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

/-! ## 第15、17–20条：办案扣押与法律责任（含《护照法》第17条 × 《出境入境管理法》第73条多解释分歧证明） -/

/-- 第15条办案扣押护照的五类法定国家机关及拒不交出提请作废输入。
历史沿革提示：2018年《监察法》施行后原“行政监察机关”职权已由监察委员会承继，但2006年《护照法》尚未修正文本；
本结构忠实按2006年原文列出五类机关，不对机构演进作无明文条文修改的自动替换。 -/
@[legal_model] structure Art15SeizureInput where
  isPeoplesCourt : FactStatus
  isPeoplesProcuratorate : FactStatus
  isPublicSecurityOrgan : FactStatus
  isStateSecurityOrgan : FactStatus
  isAdminSupervisionOrgan : FactStatus
  neededForCaseHandling : FactStatus
  partyRefusesToSurrender : FactStatus

@[legal_model] structure Art15SeizureOutcome where
  authorizedOrgan : FactStatus
  maySeizePassport : FactStatus
  mayRequestIssuerDeclareInvalid : FactStatus

@[legal_model] def art15CaseSeizure : LegalModel (Art15SeizureInput → Art15SeizureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 15, "1"⟩,
        "人民法院、人民检察院、公安机关、国家安全机关、行政监察机关因办理案件需要，可以依法扣押案件当事人的护照。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 15, "2"⟩,
         "案件当事人拒不交出护照的，前款规定的国家机关可以提请护照签发机关宣布案件当事人的护照作废。"⟩,
        .relatedProvision, "第15条第2款规定当事人拒不交出时，上述五类机关可提请签发机关宣布作废。"⟩
     ]
     conclusion := "人民法院、人民检察院、公安机关、国家安全机关或行政监察机关因办案需要可依法扣押案件当事人护照；当事人拒不交出时，上述机关可提请护照签发机关宣布该护照作废。"
     scopeNote := "非此五类机关（如一般用人单位或基层行政部门）无权依本条扣押护照或提请宣布作废；原“行政监察机关”职权演进依2018年《监察法》另核。"
     externalFacts := ["机关身份类别、办案需要及案件当事人是否拒不交出护照。"] },
   fun r =>
     let organOk := (r.isPeoplesCourt.or r.isPeoplesProcuratorate).or
       (r.isPublicSecurityOrgan.or (r.isStateSecurityOrgan.or r.isAdminSupervisionOrgan))
     let seizeOk := organOk.and r.neededForCaseHandling
     { authorizedOrgan := organOk
       maySeizePassport := seizeOk
       mayRequestIssuerDeclareInvalid := seizeOk.and r.partyRefusesToSurrender }⟩

theorem art15CaseSeizure_spec (r : Art15SeizureInput) :
    let organEst :=
      r.isPeoplesCourt = .established ∨ r.isPeoplesProcuratorate = .established ∨
      r.isPublicSecurityOrgan = .established ∨ r.isStateSecurityOrgan = .established ∨
      r.isAdminSupervisionOrgan = .established
    let organNeg :=
      r.isPeoplesCourt = .negated ∧ r.isPeoplesProcuratorate = .negated ∧
      r.isPublicSecurityOrgan = .negated ∧ r.isStateSecurityOrgan = .negated ∧
      r.isAdminSupervisionOrgan = .negated
    ((art15CaseSeizure.expected r).authorizedOrgan = .established ↔ organEst) ∧
    ((art15CaseSeizure.expected r).authorizedOrgan = .negated ↔ organNeg) ∧
    ((art15CaseSeizure.expected r).maySeizePassport = .established ↔
      organEst ∧ r.neededForCaseHandling = .established) ∧
    ((art15CaseSeizure.expected r).maySeizePassport = .negated ↔
      organNeg ∨ r.neededForCaseHandling = .negated) ∧
    ((art15CaseSeizure.expected r).mayRequestIssuerDeclareInvalid = .established ↔
      (organEst ∧ r.neededForCaseHandling = .established) ∧
      r.partyRefusesToSurrender = .established) ∧
    ((art15CaseSeizure.expected r).mayRequestIssuerDeclareInvalid = .negated ↔
      (organNeg ∨ r.neededForCaseHandling = .negated) ∨
      r.partyRefusesToSurrender = .negated) := by
  simp [art15CaseSeizure, both_iff, FactStatus.and_eq_negated_iff,
    either_iff, FactStatus.or_eq_negated_iff, or_assoc, and_assoc]

/-- 第17条：弄虚作假骗取护照的收缴/作废、2,000至5,000元罚款与刑事保留。 -/
@[legal_model] structure Art17FraudPassportOutcome where
  issuerConfiscateOrCancel : Bool
  policeFineMinFen : Nat
  policeFineMaxFen : Nat
  detentionMaxDays : Nat
  criminalReservation : Bool
  deriving DecidableEq, Repr

@[legal_model] def art17FraudPassportPenalty : LegalModel (Bool → Art17FraudPassportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 17, "1"⟩,
        "弄虚作假骗取护照的，由护照签发机关收缴护照或者宣布护照作废；由公安机关处二千元以上五千元以下罚款；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "弄虚作假骗取护照的，由签发机关收缴或宣布作废，并由公安机关处2,000至5,000元罚款（200,000至500,000分），本条未设“情节严重”拘留档或单位双罚；构成犯罪的追究刑事责任。"
     scopeNote := "公安部《普通护照和出入境通行证签发管理办法》第27条亦明确指引骗取普通护照依本条处理；本条与后法《出境入境管理法》第73条在情节严重情形存在跨法竞合，见下方多解释分歧定理。"
     externalFacts := ["是否弄虚作假骗取护照及是否构成犯罪。"] },
   fun constitutesCrime =>
     { issuerConfiscateOrCancel := true
       policeFineMinFen := 200_000
       policeFineMaxFen := 500_000
       detentionMaxDays := 0
       criminalReservation := constitutesCrime }⟩

/-- 跨法多解释分歧情境（《护照法》第17条 × 《出境入境管理法》第73条）：
当行为人弄虚作假骗取中华人民共和国护照且属于“情节严重”（尚不构成犯罪）时，
两种现行可接受法律解释在“是否可处行政拘留及超过5,000元罚款”上给出截然相反的结论。 -/
@[legal_model] structure FraudPassportCrossLawCase where
  isPrcPassport : Bool
  seriousCircumstances : Bool
  notConstitutingCrime : Bool
  deriving DecidableEq, Repr

@[legal_model] structure FraudPassportReadingPair where
  lexSpecialis : Candidate FraudPassportCrossLawCase
  lexPosterior : Candidate FraudPassportCrossLawCase

@[legal_model] def fraudPassportCrossLawReadings :
    LegalModel FraudPassportReadingPair :=
  ⟨{ source := art17FraudPassportPenalty.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨art73FraudulentExitEntryDoc.reading.source, .relatedProvision,
        "《出境入境管理法》（2013年施行）第73条对弄虚作假骗取签证、停留居留证件等出境入境证件情节严重者处10至15日拘留并处5,000至20,000元罚款。"⟩,
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 11, "1"⟩,
         "中国公民出境入境，应当向出入境边防检查机关交验本人的护照或者其他旅行证件等出境入境证件，履行规定的手续，经查验准许，方可出境入境。"⟩,
        .relatedProvision, "《出境入境管理法》第11条明文将护照归入“出境入境证件”。"⟩
     ]
     conclusion := "就“弄虚作假骗取中国护照且情节严重（尚不构成犯罪）可否处拘留及超过5,000元罚款”存在两项可接受竞争解释：口径一依特别法优先及公安部签发管理办法第27条专适《护照法》第17条（上限5,000元、0日拘留）；口径二依新法涵盖“等出境入境证件”适用《出境入境管理法》第73条（10–15日拘留并处5,000–20,000元罚款）。"
     scopeNote := "严格遵循多解释内核与反隐藏冲突铁律，不擅自替司法或执法机关二选一，将两口径并列建模供法学复核。"
     externalFacts := ["涉案证件是否为中国护照、是否情节严重及是否达到入罪标准。"] },
   { lexSpecialis :=
       { id := "passport_art17_lex_specialis"
         provisionId := "cn_04_048#art17"
         methods := [.literal, .systematic]
         basis := { kind := .adminNormative
                    sourceTitle := "《护照法》第17条及公安部《普通护照和出入境通行证签发管理办法》第27条"
                    effectiveDate := some 20070101
                    scopeNote := "特别法优先及部门规章明文指引骗取普通护照依《护照法》第17条处理。" }
         status := .admissibleOpen
         applies := fun c => c.isPrcPassport = true ∧ c.notConstitutingCrime = true
         holds := fun _ =>
           (art17FraudPassportPenalty.expected false).detentionMaxDays > 0 ∨
           (art17FraudPassportPenalty.expected false).policeFineMaxFen > 500_000 }
     lexPosterior :=
       { id := "exit_entry_art73_lex_posterior"
         provisionId := "cn_04_058#art73"
         methods := [.literal, .systematic]
         basis := { kind := .statutoryText
                    sourceTitle := "《出境入境管理法》第11条、第73条（2013-07-01施行）"
                    effectiveDate := some 20130701
                    scopeNote := "后法将护照明确列为出境入境证件，第73条对骗取出境入境证件情节严重者规定10至15日拘留并处5,000至20,000元罚款。" }
         status := .admissibleOpen
         applies := fun c => c.isPrcPassport = true ∧ c.notConstitutingCrime = true
         holds := fun c =>
           let b := (art73FraudulentExitEntryDoc.expected false c.seriousCircumstances).individualBand
           b.detentionMaxDays > 0 ∨ b.fineMaxFen > 500_000 } }⟩

/-- 纯内核跨法多解释分歧定理（`cn_04_048` 第17条 × `cn_04_058` 第73条）：
1. 在“骗取中国护照且情节严重（尚不构成犯罪）”适用域上，两现行开放解释严格 `DisagreeOn`；
2. 既无法得出“跨解释稳健地可处拘留或超5,000元罚款”，也无法得出“跨解释稳健地仅限5,000元以下罚款”。 -/
theorem art17_vs_art73_cross_law_divergence :
    let D : FraudPassportCrossLawCase → Prop :=
      fun c => c.isPrcPassport = true ∧ c.seriousCircumstances = true ∧ c.notConstitutingCrime = true
    let r := fraudPassportCrossLawReadings.expected
    let cands := [r.lexSpecialis, r.lexPosterior]
    r.lexSpecialis.isCurrent = true ∧ r.lexPosterior.isCurrent = true ∧
    DisagreeOn D r.lexSpecialis.holds r.lexPosterior.holds ∧
    ¬ RobustPropertyOn D cands (fun R => ∀ x, D x → R x) ∧
    ¬ RobustPropertyOn D cands (fun R => ∀ x, D x → ¬ R x) := by
  dsimp only [fraudPassportCrossLawReadings]
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · refine ⟨⟨true, true, true⟩, ⟨rfl, rfl, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
    · simp [art73FraudulentExitEntryDoc]
    · simp [art17FraudPassportPenalty]
  · intro ⟨_, hall⟩
    have hfail := hall _ List.mem_cons_self (by decide) (fun x hx => ⟨hx.1, hx.2.2⟩)
      ⟨true, true, true⟩ ⟨rfl, rfl, rfl⟩
    simp [art17FraudPassportPenalty] at hfail
  · intro ⟨_, hall⟩
    have hfail := hall _ (List.mem_cons_of_mem _ List.mem_cons_self) (by decide)
      (fun x hx => ⟨hx.1, hx.2.2⟩) ⟨true, true, true⟩ ⟨rfl, rfl, rfl⟩
    simp [art73FraudulentExitEntryDoc] at hfail

/-- 第18条：提供伪造/变造护照或出售护照（刑事优先，不够刑事处罚时的行政拘留、罚款与没收收缴）。 -/
@[legal_model] structure Art18SupplyOrSellInput where
  providedForgedOrAlteredPassport : FactStatus
  soldPassport : FactStatus
  reachesCriminalThreshold : FactStatus

@[legal_model] structure Art18SupplyOrSellOutcome where
  criminalLiabilityTriggered : FactStatus
  adminPenaltyTriggered : FactStatus
  adminBand : PenaltyBand
  confiscateIllegalPassportsAndEquipment : FactStatus

@[legal_model] def art18SupplyOrSellPassport :
    LegalModel (Art18SupplyOrSellInput → Art18SupplyOrSellOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 18, "1"⟩,
        "为他人提供伪造、变造的护照，或者出售护照的，依法追究刑事责任；尚不够刑事处罚的，由公安机关没收违法所得，处十日以上十五日以下拘留，并处二千元以上五千元以下罚款；非法护照及其印制设备由公安机关收缴。"⟩
     methods := [.literal]
     conclusion := "为他人提供伪造、变造护照或出售护照的，依法追究刑事责任；尚不够刑事处罚的，由公安机关没收违法所得、处10至15日拘留并处2,000至5,000元罚款，并收缴非法护照及其印制设备。"
     scopeNote := "仅在达到行为要件且明确尚不够刑事处罚时触发行政拘留与罚款；刑事门槛未核定时保留未决。"
     externalFacts := ["提供伪造/变造护照或出售护照事实及是否达到刑事追诉标准。"] },
   fun r =>
     let act := r.providedForgedOrAlteredPassport.or r.soldPassport
     let admin := act.and r.reachesCriminalThreshold.not
     { criminalLiabilityTriggered := act.and r.reachesCriminalThreshold
       adminPenaltyTriggered := admin
       adminBand :=
         { mandatoryFineMinFen := 200_000, statedFineMinFen := 200_000, fineMaxFen := 500_000,
           detentionMinDays := 10, detentionMaxDays := 15,
           includesWarning := false, confiscateIllegalGains := true }
       confiscateIllegalPassportsAndEquipment := admin }⟩

theorem art18SupplyOrSellPassport_spec (r : Art18SupplyOrSellInput) :
    ((art18SupplyOrSellPassport.expected r).adminPenaltyTriggered = .established ↔
      (r.providedForgedOrAlteredPassport = .established ∨ r.soldPassport = .established) ∧
      r.reachesCriminalThreshold = .negated) ∧
    (art18SupplyOrSellPassport.expected r).adminBand.detentionMinDays = 10 ∧
    (art18SupplyOrSellPassport.expected r).adminBand.detentionMaxDays = 15 ∧
    (art18SupplyOrSellPassport.expected r).adminBand.mandatoryFineMinFen = 200_000 ∧
    (art18SupplyOrSellPassport.expected r).adminBand.fineMaxFen = 500_000 := by
  simp [art18SupplyOrSellPassport, both_iff, either_iff, not_iff]

/-- 第19条：持用伪造变造护照或冒用他人护照出入国（边）境（明文转致《出境入境管理法》第71条并收缴非法护照）。 -/
@[legal_model] structure Art19BorderUseOutcome where
  routedToExitEntryLawArt71 : FactStatus
  confiscateIllegalPassport : FactStatus
  exitEntryLawBand : PenaltyBand

@[legal_model] def art19FakeOrImpersonatedBorderUse :
    LegalModel (FactStatus → FactStatus → Bool → Art19BorderUseOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 19, "1"⟩,
        "持用伪造或者变造的护照或者冒用他人护照出入国（边）境的，由公安机关依照出境入境管理的法律规定予以处罚；非法护照由公安机关收缴。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨art71IllegalCrossingPenalty.reading.source, .relatedProvision,
        "《出境入境管理法》第71条第1、2项承接持伪造/变造/骗取出境入境证件或冒用他人出境入境证件出境入境之处罚。"⟩
     ]
     conclusion := "持用伪造、变造护照或冒用他人护照出入国（边）境的，由公安机关转致适用《出境入境管理法》第71条予以处罚，并由公安机关收缴非法护照。"
     scopeNote := "对比第17条未作转致而单设罚款，第19条明文转致出境入境管理法律规定，从而无跨法冲突。"
     externalFacts := ["持用伪造/变造护照或冒用他人护照出入国（边）境事实及是否属《出境入境管理法》第71条情节严重。"] },
   fun usedFakePassport impersonatedPassport serious =>
     let trig := usedFakePassport.or impersonatedPassport
     let res71 := art71IllegalCrossingPenalty.expected
       ⟨usedFakePassport, impersonatedPassport, .negated, .negated, serious⟩
     { routedToExitEntryLawArt71 := trig
       confiscateIllegalPassport := trig
       exitEntryLawBand := res71.band }⟩

/-- 第 19 条转致《出境入境管理法》第 71 条全分量全称定理：
对任意三态持用伪造/变造护照（`u`）、冒用他人护照（`i`）及严重情节标志（`s`），同时锁定：
1. `routedToExitEntryLawArt71` 与 `confiscateIllegalPassport` 均精确等于三态析取 `u.or i` 且与第 71 条 `liabilityTriggered` 一致；
2. `exitEntryLawBand` 精确等于第 71 条对应档次，并以独立数值分别锁定一般档（`100_000..500_000` 分、拘留 `0..0` 日）与严重档（拘留 `5..10` 日、可选并罚 `mandatoryFineMinFen = 0`、`statedFineMinFen = 200_000`、`fineMaxFen = 1_000_000` 分）；
3. 显式核验仅持用伪造护照一般档与严重档、未证持用（`.undetermined`）与两项均否（`.negated`）四类场景，防止漏传 `serious`、关闭收缴或混淆 `.undetermined` 与 `.negated`。 -/
theorem art19_routes_cleanly_to_art71 (u i : FactStatus) (s : Bool) :
    let out := art19FakeOrImpersonatedBorderUse.expected u i s
    let res71 := art71IllegalCrossingPenalty.expected ⟨u, i, .negated, .negated, s⟩
    out.routedToExitEntryLawArt71 = u.or i ∧
    out.routedToExitEntryLawArt71 = res71.liabilityTriggered ∧
    out.confiscateIllegalPassport = u.or i ∧
    out.exitEntryLawBand = res71.band ∧
    (s = false → out.exitEntryLawBand =
      { mandatoryFineMinFen := 100_000, statedFineMinFen := 100_000, fineMaxFen := 500_000,
        detentionMinDays := 0, detentionMaxDays := 0,
        includesWarning := false, confiscateIllegalGains := false }) ∧
    (s = true → out.exitEntryLawBand =
      { mandatoryFineMinFen := 0, statedFineMinFen := 200_000, fineMaxFen := 1_000_000,
        detentionMinDays := 5, detentionMaxDays := 10,
        includesWarning := false, confiscateIllegalGains := false }) ∧
    art19FakeOrImpersonatedBorderUse.expected .established .negated false =
      { routedToExitEntryLawArt71 := .established
        confiscateIllegalPassport := .established
        exitEntryLawBand :=
          { mandatoryFineMinFen := 100_000, statedFineMinFen := 100_000, fineMaxFen := 500_000,
            detentionMinDays := 0, detentionMaxDays := 0,
            includesWarning := false, confiscateIllegalGains := false } } ∧
    art19FakeOrImpersonatedBorderUse.expected .established .negated true =
      { routedToExitEntryLawArt71 := .established
        confiscateIllegalPassport := .established
        exitEntryLawBand :=
          { mandatoryFineMinFen := 0, statedFineMinFen := 200_000, fineMaxFen := 1_000_000,
            detentionMinDays := 5, detentionMaxDays := 10,
            includesWarning := false, confiscateIllegalGains := false } } ∧
    (art19FakeOrImpersonatedBorderUse.expected .undetermined .negated false).routedToExitEntryLawArt71 = .undetermined ∧
    (art19FakeOrImpersonatedBorderUse.expected .undetermined .negated false).confiscateIllegalPassport = .undetermined ∧
    (art19FakeOrImpersonatedBorderUse.expected .negated .negated false).routedToExitEntryLawArt71 = .negated ∧
    (art19FakeOrImpersonatedBorderUse.expected .negated .negated false).confiscateIllegalPassport = .negated := by
  cases u <;> cases i <;> cases s <;>
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    intro h <;> first | rfl | cases h

/-- 第20条：护照签发机关工作人员六项违法违纪行为行政处分与刑事责任。 -/
@[legal_model] structure Art20StaffMisconductInput where
  isPassportIssuingStaff : FactStatus
  refusedMandatoryAcceptance : FactStatus
  delayedIssuanceWithoutJustification : FactStatus
  overchargedFees : FactStatus
  solicitedOrAcceptedBribes : FactStatus
  leakedPersonalInfoHarmingRights : FactStatus
  otherAbuseNeglectOrFavoritism : FactStatus
  constitutesCrime : FactStatus

@[legal_model] structure Art20StaffMisconductOutcome where
  disciplinarySanctionTriggered : FactStatus
  criminalLiabilityTriggered : FactStatus

@[legal_model] def art20PassportStaffMisconduct :
    LegalModel (Art20StaffMisconductInput → Art20StaffMisconductOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 20, "1"⟩,
        "护照签发机关工作人员在办理护照过程中有下列行为之一的，依法给予行政处分；构成犯罪的，依法追究刑事责任：\n（一）应当受理而不予受理的；\n（二）无正当理由不在法定期限内签发的；\n（三）超出国家规定标准收取费用的；\n（四）向申请人索取或者收受贿赂的；\n（五）泄露因制作、签发护照而知悉的公民个人信息，侵害公民合法权益的；\n（六）滥用职权、玩忽职守、徇私舞弊的其他行为。"⟩
     methods := [.literal]
     conclusion := "护照签发机关工作人员在办理护照过程中实施六项违法违纪行为之一的，依法给予行政处分；构成犯罪的，依法追究刑事责任。"
     scopeNote := "第2项“法定期限”就普通护照对应第6条15日（批准延长至30日）。"
     externalFacts := ["工作人员身份、六项违纪行为事实及是否构成犯罪。"] },
   fun r =>
     let act := ((r.refusedMandatoryAcceptance.or r.delayedIssuanceWithoutJustification).or
       (r.overchargedFees.or r.solicitedOrAcceptedBribes)).or
       (r.leakedPersonalInfoHarmingRights.or r.otherAbuseNeglectOrFavoritism)
     let disc := whenConfirmed r.isPassportIssuingStaff act
     { disciplinarySanctionTriggered := disc
       criminalLiabilityTriggered := disc.and r.constitutesCrime }⟩

theorem art20PassportStaffMisconduct_iff (r : Art20StaffMisconductInput) :
    ((art20PassportStaffMisconduct.expected r).disciplinarySanctionTriggered = .established ↔
      r.isPassportIssuingStaff = .established ∧
      (r.refusedMandatoryAcceptance = .established ∨
       r.delayedIssuanceWithoutJustification = .established ∨
       r.overchargedFees = .established ∨
       r.solicitedOrAcceptedBribes = .established ∨
       r.leakedPersonalInfoHarmingRights = .established ∨
       r.otherAbuseNeglectOrFavoritism = .established)) ∧
    ((art20PassportStaffMisconduct.expected r).disciplinarySanctionTriggered = .negated ↔
      r.isPassportIssuingStaff = .established ∧
      r.refusedMandatoryAcceptance = .negated ∧
      r.delayedIssuanceWithoutJustification = .negated ∧
      r.overchargedFees = .negated ∧
      r.solicitedOrAcceptedBribes = .negated ∧
      r.leakedPersonalInfoHarmingRights = .negated ∧
      r.otherAbuseNeglectOrFavoritism = .negated) := by
  by_cases h : r.isPassportIssuingStaff = .established
  · simp [art20PassportStaffMisconduct, whenConfirmed, h,
      either_iff, FactStatus.or_eq_negated_iff, or_assoc, and_assoc]
  · simp [art20PassportStaffMisconduct, whenConfirmed, h]

/-! ## 第21–26条：式样监制、收费上缴、三类特种旅行证件与2007年施行过渡 -/

/-- 第21条：护照式样规定与监制分工（普通护照归公安部，外交/公务护照归外交部）。 -/
@[legal_model] structure PassportProductionAuthority where
  mpsPrescribesAndSupervises : Bool
  mfaPrescribesAndSupervises : Bool
  deriving DecidableEq, Repr

@[legal_model] def art21DesignAndProduction :
    LegalModel (CnLaw.Semantics.Passport.Issuance.Kind → PassportProductionAuthority) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 21, "1"⟩,
        "普通护照由公安部规定式样并监制；外交护照、公务护照由外交部规定式样并监制。"⟩
     methods := [.literal]
     conclusion := "普通护照式样规定与监制专属公安部；外交护照与公务护照式样规定与监制专属外交部。"
     scopeNote := "复用 `Passport.Issuance.Kind` 三种法定护照分类。"
     externalFacts := ["待核查护照种类。"] },
   fun k => match k with
     | .ordinary => ⟨true, false⟩
     | .diplomatic | .service => ⟨false, true⟩⟩

theorem art21DesignAndProduction_partition (k : CnLaw.Semantics.Passport.Issuance.Kind) :
    ((art21DesignAndProduction.expected k).mpsPrescribesAndSupervises = true ↔ k = .ordinary) ∧
    ((art21DesignAndProduction.expected k).mfaPrescribesAndSupervises = true ↔ k ≠ .ordinary) := by
  cases k <;> decide

/-- 第22条：护照工本费、加注费收取、上缴国库及两部委定价公布规则。 -/
@[legal_model] structure PassportFeeInput where
  collectedByIssuingOrgan : FactStatus
  isCostOrEndorsementFee : FactStatus
  remittedToStateTreasury : FactStatus
  rateJointlySetAndPublishedByPriceAndFinance : FactStatus

@[legal_model] def art22PassportFees : LegalModel (PassportFeeInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 22, "1"⟩,
        "护照签发机关可以收取护照的工本费、加注费。收取的工本费和加注费上缴国库。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 22, "2"⟩,
         "护照工本费和加注费的标准由国务院价格行政部门会同国务院财政部门规定、公布。"⟩,
        .relatedProvision, "第22条第2款规定收费标准须由国务院价格行政部门会同财政部门规定并公布。"⟩
     ]
     conclusion := "合法收取护照费用须同时满足由签发机关收取、限于工本费或加注费、按国务院价格与财政部门共同规定公布的标准执行，且全部上缴国库。"
     scopeNote := "超标准收费触发第20条第3项工作人员行政处分。"
     externalFacts := ["收费主体、收费名目、上缴国库事实及收费标准合法公布事实。"] },
   fun r => FactStatus.all
     [r.collectedByIssuingOrgan, r.isCostOrEndorsementFee,
      r.remittedToStateTreasury, r.rateJointlySetAndPublishedByPriceAndFinance]⟩

theorem art22PassportFees_iff (r : PassportFeeInput) :
    (art22PassportFees.expected r = .established ↔
      r.collectedByIssuingOrgan = .established ∧ r.isCostOrEndorsementFee = .established ∧
      r.remittedToStateTreasury = .established ∧ r.rateJointlySetAndPublishedByPriceAndFinance = .established) ∧
    (art22PassportFees.expected r = .negated ↔
      r.collectedByIssuingOrgan = .negated ∨ r.isCostOrEndorsementFee = .negated ∨
      r.remittedToStateTreasury = .negated ∨ r.rateJointlySetAndPublishedByPriceAndFinance = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art22PassportFees, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

/-- 第23条：短期出国公民在国外护照遗失、被盗或损毁不能使用申办中华人民共和国旅行证。 -/
@[legal_model] structure TravelDocumentInput where
  isShortTermAbroadCitizen : FactStatus
  passportLostStolenOrUnusable : FactStatus
  appliedToOverseasMissionOrMfaPost : FactStatus

@[legal_model] def art23TravelDocument : LegalModel (TravelDocumentInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 23, "1"⟩,
        "短期出国的公民在国外发生护照遗失、被盗或者损毁不能使用等情形，应当向中华人民共和国驻外使馆、领馆或者外交部委托的其他驻外机构申请中华人民共和国旅行证。"⟩
     methods := [.literal]
     conclusion := "短期出国公民在国外遭遇护照遗失、被盗或损毁不能使用等情形的，应当向驻外使领馆或外交部委托的其他驻外机构申请旅行证。"
     scopeNote := "区别于第11条第2款长期居留国外或回国换补普通护照路径，本条针对短期出国应急回国/旅行情形。"
     externalFacts := ["短期出国公民身份、国外发生遗失被盗损毁情形及向驻外使领馆或受托驻外机构申请事实。"] },
   fun r => whenConfirmed (r.isShortTermAbroadCitizen.and r.passportLostStolenOrUnusable)
     r.appliedToOverseasMissionOrMfaPost⟩

theorem art23TravelDocument_iff (r : TravelDocumentInput) :
    (art23TravelDocument.expected r = .established ↔
      r.isShortTermAbroadCitizen = .established ∧
      r.passportLostStolenOrUnusable = .established ∧
      r.appliedToOverseasMissionOrMfaPost = .established) ∧
    (art23TravelDocument.expected r = .negated ↔
      r.isShortTermAbroadCitizen = .established ∧
      r.passportLostStolenOrUnusable = .established ∧
      r.appliedToOverseasMissionOrMfaPost = .negated) := by
  have whenConfirmed_neg_iff : ∀ c r : FactStatus,
      whenConfirmed c r = .negated ↔ c = .established ∧ r = .negated :=
    fun c r => by cases c <;> cases r <;> decide
  simp [art23TravelDocument, whenConfirmed_iff, whenConfirmed_neg_iff, both_iff, and_assoc]

/-- 第24条：边境贸易、边境旅游服务或参加边境旅游申办出入境通行证。 -/
@[legal_model] structure ExitEntryPermitInput where
  isChineseCitizen : FactStatus
  borderTradeOrTourismReason : FactStatus
  appliedToMpsDelegatedCountyPlusExitEntry : FactStatus

@[legal_model] def art24BorderExitEntryPermit : LegalModel (ExitEntryPermitInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 24, "1"⟩,
        "公民从事边境贸易、边境旅游服务或者参加边境旅游等情形，可以向公安部委托的县级以上地方人民政府公安机关出入境管理机构申请中华人民共和国出入境通行证。"⟩
     methods := [.literal]
     conclusion := "公民从事边境贸易、边境旅游服务或参加边境旅游等情形，可向公安部委托的县级以上地方公安出入境管理机构申请出入境通行证。"
     scopeNote := "受理机关须同时满足县级以上地方公安出入境管理机构与获公安部委托两要件。"
     externalFacts := ["中国公民身份、边境贸易/边境旅游事由及受理机关是否获公安部委托。"] },
   fun r => FactStatus.all
     [r.isChineseCitizen, r.borderTradeOrTourismReason, r.appliedToMpsDelegatedCountyPlusExitEntry]⟩

theorem art24BorderExitEntryPermit_iff (r : ExitEntryPermitInput) :
    (art24BorderExitEntryPermit.expected r = .established ↔
      r.isChineseCitizen = .established ∧ r.borderTradeOrTourismReason = .established ∧
      r.appliedToMpsDelegatedCountyPlusExitEntry = .established) ∧
    (art24BorderExitEntryPermit.expected r = .negated ↔
      r.isChineseCitizen = .negated ∨ r.borderTradeOrTourismReason = .negated ∨
      r.appliedToMpsDelegatedCountyPlusExitEntry = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art24BorderExitEntryPermit, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

/-- 第25条：海员出入国境和在国外船舶工作申办中华人民共和国海员证。 -/
@[legal_model] structure SeafarerCertInput where
  isChineseCitizenSeafarerWorkingAbroad : FactStatus
  appliedToMotDelegatedMaritimeAdmin : FactStatus

@[legal_model] def art25SeafarerCertificate : LegalModel (SeafarerCertInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 25, "1"⟩,
        "公民以海员身份出入国境和在国外船舶上从事工作的，应当向交通部委托的海事管理机构申请中华人民共和国海员证。"⟩
     methods := [.literal]
     conclusion := "中国公民以海员身份出入国境并在国外船舶从事工作的，应当向交通部委托的海事管理机构申请中华人民共和国海员证。"
     scopeNote := "历史沿革提示：2008年国务院机构改革后原“交通部”已组建为“交通运输部”，本模型忠实按2006年原文定位，并与《出境入境管理法》第9条第3款衔接。"
     externalFacts := ["海员在国外船舶工作身份及受理海事管理机构是否获授权委托。"] },
   fun r => whenConfirmed r.isChineseCitizenSeafarerWorkingAbroad r.appliedToMotDelegatedMaritimeAdmin⟩

theorem art25SeafarerCertificate_iff (r : SeafarerCertInput) :
    (art25SeafarerCertificate.expected r = .established ↔
      r.isChineseCitizenSeafarerWorkingAbroad = .established ∧
      r.appliedToMotDelegatedMaritimeAdmin = .established) ∧
    (art25SeafarerCertificate.expected r = .negated ↔
      r.isChineseCitizenSeafarerWorkingAbroad = .established ∧
      r.appliedToMotDelegatedMaritimeAdmin = .negated) := by
  by_cases h : r.isChineseCitizenSeafarerWorkingAbroad = .established <;>
    simp [art25SeafarerCertificate, whenConfirmed, h]

/-- 第26条：2007年1月1日施行及施行前签发护照在有效期内继续有效之过渡规则。 -/
@[legal_model] structure PassportTransitionOutcome where
  lawInForce : FactStatus
  pre2007PassportContinuesValid : FactStatus

@[legal_model] def art26CommencementAndGrandfather :
    LegalModel (Ymd → FactStatus → FactStatus → PassportTransitionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", ArticleId.ordinary 26, "1"⟩,
        "本法自2007年1月1日起施行。本法施行前签发的护照在有效期内继续有效。"⟩
     methods := [.literal]
     conclusion := "《护照法》自2007年1月1日（含当日）起施行；施行前签发的护照在有效期内继续有效，有效期届满或被依法宣布作废的不再继续有效；无效日期保持未决。"
     scopeNote := "仅刻画施行日与施行前签发护照的过渡续效边界，不取代第16条无效事由检查。"
     assumptions := ["以公历有效日期 `Ymd` 判断，2007年1月1日含本数。"]
     externalFacts := ["查询日、护照是否于2007年1月1日前签发及是否仍处于有效期内。"] },
   fun day issuedBefore2007 withinValidityPeriod =>
     if !day.valid then { lawInForce := .undetermined, pre2007PassportContinuesValid := .undetermined }
     else
       let active := FactStatus.ofBool (Ymd.le ⟨2007, 1, 1⟩ day)
       { lawInForce := active
         pre2007PassportContinuesValid := active.and (issuedBefore2007.and withinValidityPeriod) }⟩

theorem art26Commencement_boundaries :
    (art26CommencementAndGrandfather.expected ⟨2006, 12, 31⟩ .established .established).lawInForce = .negated ∧
    (art26CommencementAndGrandfather.expected ⟨2007, 1, 1⟩ .established .established).lawInForce = .established ∧
    (art26CommencementAndGrandfather.expected ⟨2007, 1, 1⟩ .established .established).pre2007PassportContinuesValid = .established ∧
    (art26CommencementAndGrandfather.expected ⟨2007, 1, 1⟩ .established .negated).pre2007PassportContinuesValid = .negated ∧
    (art26CommencementAndGrandfather.expected ⟨2007, 2, 29⟩ .established .established).lawInForce = .undetermined := by
  decide

/-! ## 跨两法救济与终局制度体系对照 -/

/-- 跨两法终局与救济制度对照定理：
《出境入境管理法》第36条（五类不予办理签证/居留证件决定）与第81条第2款（公安部驱逐出境）均为最终决定，
而《护照法》第6条第2款普通护照拒发则明文保障行政复议与行政诉讼双轨救济。 -/
theorem cross_statute_finality_contrast :
    art36IsFinalDecision.expected .established (some .stayOrResidencePermit) = .established ∧
    (art81DepartureAndExpulsion.expected ⟨.negated, .established, .established, none, ⟨2024, 1, 1⟩⟩).expulsionLawfulAndFinal = .established ∧
    CnLaw.Semantics.PublicServices.OrdinaryPassport.refusalNotice true true true = true ∧
    CnLaw.Semantics.PublicServices.OrdinaryPassport.refusalNotice true true false = false := by
  decide

-- 回归检验：核对《护照法》其余全部17条法源定位。
example :
    [art1PassportPurpose.reading.source, art2ProhibitedActs.reading.source,
     art5OrdinaryPassportFiling.reading.source, art8OfficialPassportEligibility.reading.source,
     art9OfficialPassportItems.reading.source, art12TechAndConfidentiality.reading.source,
     art15CaseSeizure.reading.source, art17FraudPassportPenalty.reading.source,
     art18SupplyOrSellPassport.reading.source, art19FakeOrImpersonatedBorderUse.reading.source,
     art20PassportStaffMisconduct.reading.source, art21DesignAndProduction.reading.source,
     art22PassportFees.reading.source, art23TravelDocument.reading.source,
     art24BorderExitEntryPermit.reading.source, art25SeafarerCertificate.reading.source,
     art26CommencementAndGrandfather.reading.source].map (fun s => s.provision.article) =
    [ArticleId.ordinary 1, ArticleId.ordinary 2, ArticleId.ordinary 5, ArticleId.ordinary 8,
     ArticleId.ordinary 9, ArticleId.ordinary 12, ArticleId.ordinary 15, ArticleId.ordinary 17,
     ArticleId.ordinary 18, ArticleId.ordinary 19, ArticleId.ordinary 20, ArticleId.ordinary 21,
     ArticleId.ordinary 22, ArticleId.ordinary 23, ArticleId.ordinary 24, ArticleId.ordinary 25,
     ArticleId.ordinary 26] := by
  decide

end CnLaw.Semantics.Administrative.ExitEntryAndPassport.PassportAdministration
