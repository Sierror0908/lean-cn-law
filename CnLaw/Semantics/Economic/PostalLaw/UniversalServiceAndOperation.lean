import CnLaw.Semantics.Economic.PostalLaw.Editions

/-!
# 《中华人民共和国邮政法》第三章 邮政服务（上：第 14–18、20–26 条）

版本：2015-04-24 第二次修正，同日施行（`cn_05_006`）。
涵盖条文：第 14、15（第 1–2、4 款）、16、17、18、20、21、22、23、24、25、26 条。
说明：第 15 条第 3 款（停限办审批与临时处置）已由 `PostalServices.Access` 建模，
第 19 条（城乡营业与投递频次）已由 `MarketDuties.Transactions` 建模，本文件不改动既有文件。

## 阅读导航
- 第 14 条：邮政企业五类法定业务枚举；
- 第 15 条第 1–2、4 款：邮政普遍服务单件精确重量界限（印刷品 ≤ 5000 克、包裹 ≤ 10000 克）、五类特殊服务与标准制定权限；
- 第 16–18 条：普遍服务补贴与监督、邮政普遍服务基金设立程序、普遍服务与竞争性业务分业经营；
- 第 20–21 条：寄递时限与服务规范、五项营业场所法定公示义务；
- 第 22 条：格式条款转致已废止《合同法》的多解释对照（`Interpretation.Candidate`，区分文义静态失效与《民法典》第 496–498 条体系承接）；
- 第 23–26 条：准确书写与免费邮编查询、禁限寄双向合规、信件与非信件收寄验视分流规则及违禁品处置管辖。
-/

namespace CnLaw.Semantics.Economic.PostalLaw.UniversalServiceAndOperation
open CnLaw CnLaw.Organization CnLaw.Semantics.Economic.PostalLaw

/-- 第 14 条明列的邮政企业五类经营业务。 -/
@[legal_model, legal_non_action] inductive PostalBusinessLine where
  | mailDelivery
  | remittanceAndSavings
  | stampsAndPhilately
  | domesticPublications
  | statePrescribedOther
  deriving DecidableEq, Repr

@[legal_model] def postalBusinessLines : LegalModel (List PostalBusinessLine) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 14) "1"
        "邮政企业经营下列业务："
     methods := [.literal]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 14) "1.1" "（一）邮件寄递；", .relatedProvision, "第1项。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 14) "1.2" "（二）邮政汇兑、邮政储蓄；", .relatedProvision, "第2项。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 14) "1.3" "（三）邮票发行以及集邮票品制作、销售；", .relatedProvision, "第3项。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 14) "1.4" "（四）国内报刊、图书等出版物发行；", .relatedProvision, "第4项。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 14) "1.5" "（五）国家规定的其他业务。", .relatedProvision, "第5项开放兜底。"⟩]
     conclusion := "第14条明列邮政企业四类具体经营业务及国家规定的其他业务。"
     scopeNote := "列举范围不直接决定何项业务属于邮政普遍服务，普遍服务范围由第15条第1款确定。" },
   [.mailDelivery, .remittanceAndSavings, .stampsAndPhilately,
    .domesticPublications, .statePrescribedOther]⟩

@[legal_model] def postalBusinessLineTerms : LegalModel.EnumerationMapping postalBusinessLines :=
  { entries := [
      ("邮件寄递", [.mailDelivery]),
      ("邮政汇兑、邮政储蓄", [.remittanceAndSavings]),
      ("邮票发行以及集邮票品制作、销售", [.stampsAndPhilately]),
      ("国内报刊、图书等出版物发行", [.domesticPublications]),
      ("国家规定的其他业务", [.statePrescribedOther])] }

theorem postalBusinessLines_complete (b : PostalBusinessLine) :
    b ∈ postalBusinessLines.expected := by
  cases b <;> decide

/-- 第 15 条第 1 款普遍服务客体类别。 -/
@[legal_model, legal_non_action] inductive UniversalServiceItem where
  | letter
  | printedMatter
  | parcel
  | postalRemittance
  deriving DecidableEq, Repr

@[legal_model] def universalServiceItems : LegalModel (List UniversalServiceItem) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 15) "1"
        "邮政企业应当对信件、单件重量不超过五千克的印刷品、单件重量不超过十千克的包裹的寄递以及邮政汇兑提供邮政普遍服务。"
     methods := [.literal]
     conclusion := "邮政普遍服务涵盖信件、单件不超过5千克印刷品、单件不超过10千克包裹寄递及邮政汇兑四类客体。"
     scopeNote := "印刷品和包裹的重量上限在 `universalServiceWeightCovered` 中按克精确核验。" },
   [.letter, .printedMatter, .parcel, .postalRemittance]⟩

@[legal_model] def universalServiceItemTerms : LegalModel.EnumerationMapping universalServiceItems :=
  { entries := [
      ("信件", [.letter]),
      ("印刷品", [.printedMatter]),
      ("包裹", [.parcel]),
      ("邮政汇兑", [.postalRemittance])] }

/-- 第 15 条第 1 款：按精确整数克数判定单件是否落入邮政普遍服务重量范围。
印刷品上限 5000 克（5 千克含本数），包裹上限 10000 克（10 千克含本数）；
未核定克数时保持 `.undetermined`（信件与汇兑无需单件重量限额）。 -/
@[legal_model] def universalServiceWeightCovered :
    LegalModel (UniversalServiceItem → Option Nat → FactStatus) :=
  ⟨{ source := universalServiceItems.reading.source
     methods := [.literal]
     conclusion := "“不超过”含本数：印刷品单件重量 ≤ 5000 克、包裹单件重量 ≤ 10000 克落入普遍服务范围，多 1 克即超出范围；信件与邮政汇兑本款未设重量上限。"
     scopeNote := "重量单位为整数克（g），杜绝浮点误差。单件超出 10 千克但未超过 50 千克的包裹仍属第84条法定包裹，但依第45条第2款转适用一般民事法律赔偿规则。"
     assumptions := ["输入重量以整数克表示，`none` 表示重量尚未核定。"]
     externalFacts := ["邮件种类及单件称重克数。"] },
   fun item weightGrams =>
     match item with
     | .letter | .postalRemittance => .established
     | .printedMatter =>
       match weightGrams with
       | none => .undetermined
       | some g => .ofBool (decide (g ≤ 5000))
     | .parcel =>
       match weightGrams with
       | none => .undetermined
       | some g => .ofBool (decide (g ≤ 10000))⟩

/-- 第 15 条第 1 款印刷品重量全称判定与临界复验：
对任意已知整数克数 `g`，落入普遍服务当且仅当 `g ≤ 5000`，超出当且仅当 `5000 < g`；
重量未知（`none`）保留 `.undetermined`；并复验正常重量 `4999` 克与临界值 `5000`、`5001` 克。 -/
theorem universalService_printedMatter_cliff :
    (∀ g : Nat,
      (universalServiceWeightCovered.expected .printedMatter (some g) = .established ↔ g ≤ 5000) ∧
      (universalServiceWeightCovered.expected .printedMatter (some g) = .negated ↔ 5000 < g)) ∧
    universalServiceWeightCovered.expected .printedMatter none = .undetermined ∧
    universalServiceWeightCovered.expected .printedMatter (some 4999) = .established ∧
    universalServiceWeightCovered.expected .printedMatter (some 5000) = .established ∧
    universalServiceWeightCovered.expected .printedMatter (some 5001) = .negated := by
  refine ⟨fun g => ?_, rfl, rfl, rfl, rfl⟩
  simp only [universalServiceWeightCovered, FactStatus.ofBool]
  by_cases h : g ≤ 5000
  · have hgt : ¬ (5000 < g) := by omega
    simp [h, hgt]
  · have hgt : 5000 < g := by omega
    simp [h, hgt]

/-- 第 15 条第 1 款包裹重量全称判定与临界复验：
对任意已知整数克数 `g`，落入普遍服务当且仅当 `g ≤ 10000`，超出当且仅当 `10000 < g`；
重量未知（`none`）保留 `.undetermined`；并复验正常重量 `9999` 克与临界值 `10000`、`10001` 克。 -/
theorem universalService_parcel_cliff :
    (∀ g : Nat,
      (universalServiceWeightCovered.expected .parcel (some g) = .established ↔ g ≤ 10000) ∧
      (universalServiceWeightCovered.expected .parcel (some g) = .negated ↔ 10000 < g)) ∧
    universalServiceWeightCovered.expected .parcel none = .undetermined ∧
    universalServiceWeightCovered.expected .parcel (some 9999) = .established ∧
    universalServiceWeightCovered.expected .parcel (some 10000) = .established ∧
    universalServiceWeightCovered.expected .parcel (some 10001) = .negated := by
  refine ⟨fun g => ?_, rfl, rfl, rfl, rfl⟩
  simp only [universalServiceWeightCovered, FactStatus.ofBool]
  by_cases h : g ≤ 10000
  · have hgt : ¬ (10000 < g) := by omega
    simp [h, hgt]
  · have hgt : 10000 < g := by omega
    simp [h, hgt]

/-- 第 15 条第 1 款信件与邮政汇兑无重量限制全称定理：
对任意 `w : Option Nat`（无论缺值或任意已知克数），信件与邮政汇兑在重量维度均恒为 `.established`，
不受印刷品 5000 克与包裹 10000 克阈值影响。 -/
theorem universalService_letter_and_remittance_weight_unrestricted (w : Option Nat) :
    universalServiceWeightCovered.expected .letter w = .established ∧
    universalServiceWeightCovered.expected .postalRemittance w = .established :=
  ⟨rfl, rfl⟩

/-- 第 15 条第 2 款明列的五项特殊服务业务（含三项免费寄递）。 -/
@[legal_model, legal_non_action] inductive SpecialServiceKind where
  | confidentialCommunication
  | prescribedPublications
  | conscriptOrdinaryLetter
  | blindLiterature
  | martyrRelics
  deriving DecidableEq, Repr

@[legal_model] def specialServiceKinds : LegalModel (List SpecialServiceKind) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 15) "2"
        "邮政企业按照国家规定办理机要通信、国家规定报刊的发行，以及义务兵平常信函、盲人读物和革命烈士遗物的免费寄递等特殊服务业务。"
     methods := [.literal]
     conclusion := "第15条第2款明列机要通信、国家规定报刊发行以及三类免费寄递特殊服务。"
     scopeNote := "条文含“等”字开放尾标，其他特殊服务须另依国家规定核定。" },
   [.confidentialCommunication, .prescribedPublications,
    .conscriptOrdinaryLetter, .blindLiterature, .martyrRelics]⟩

@[legal_model] def specialServiceKindTerms : LegalModel.EnumerationMapping specialServiceKinds :=
  { entries := [
      ("机要通信", [.confidentialCommunication]),
      ("国家规定报刊的发行", [.prescribedPublications]),
      ("义务兵平常信函", [.conscriptOrdinaryLetter]),
      ("盲人读物", [.blindLiterature]),
      ("革命烈士遗物", [.martyrRelics])] }

/-- 第 15 条第 2 款：三类免费寄递特殊服务判定；并配套第 4 款规范制定权限检查。 -/
@[legal_model] def specialServiceFreePostage : LegalModel (SpecialServiceKind → Bool) :=
  ⟨{ source := specialServiceKinds.reading.source
     methods := [.literal]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 15) "4"
         "邮政普遍服务标准，由国务院邮政管理部门会同国务院有关部门制定；邮政普遍服务监督管理的具体办法，由国务院邮政管理部门制定。", .relatedProvision, "普遍服务标准须会同有关部门制定，监督管理具体办法由国务院邮政管理部门单独制定。"⟩]
     conclusion := "义务兵平常信函、盲人读物和革命烈士遗物适用免费寄递；机要通信与国家规定报刊发行不自动归入免费寄递。"
     scopeNote := "不替代“按照国家规定”的具体资格核验（如义务兵身份、平常信函而非给据邮件等）。" },
   fun k => match k with
     | .conscriptOrdinaryLetter | .blindLiterature | .martyrRelics => true
     | .confidentialCommunication | .prescribedPublications => false⟩

theorem specialService_free_iff (k : SpecialServiceKind) :
    specialServiceFreePostage.expected k = true ↔
      k = .conscriptOrdinaryLetter ∨ k = .blindLiterature ∨ k = .martyrRelics := by
  cases k <;> decide

/-- 第 16 条：国家对邮政普遍服务与特殊服务给予补贴并加强资金使用监督。 -/
@[legal_model] def stateSubsidyEligibility :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 16) "1"
        "国家对邮政企业提供邮政普遍服务、特殊服务给予补贴，并加强对补贴资金使用的监督。"
     methods := [.literal]
     conclusion := "第一分量核验是否具备补贴对象与服务要件（邮政企业且提供普遍服务或特殊服务）；第二分量核验补贴资金使用监督是否落实。"
     scopeNote := "本条未设定补贴具体金额算式，补贴标准与拨付条件须依财政配套办法另核。"
     externalFacts := ["邮政企业身份、提供普遍服务或特殊服务事实、补贴资金使用监督落实情况。"] },
   fun isPostal providesUniversal providesSpecial fundSupervised =>
     let eligible := isPostal.and (providesUniversal.or providesSpecial)
     (eligible, eligible.and fundSupervised)⟩

theorem stateSubsidy_eligible_iff (p u s f : FactStatus) :
    (stateSubsidyEligibility.expected p u s f).1 = .established ↔
      p = .established ∧ (u = .established ∨ s = .established) := by
  simp [stateSubsidyEligibility, fs_and_established, fs_or_established]

/-- 第 17 条：邮政普遍服务基金具体办法的三步制定公布程序。 -/
@[legal_model] def universalServiceFundProcedure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 17) "1"
        "国家设立邮政普遍服务基金。邮政普遍服务基金征收、使用和监督管理的具体办法由国务院财政部门会同国务院有关部门制定，报国务院批准后公布施行。"
     methods := [.literal]
     conclusion := "基金具体办法须同时满足国务院财政部门牵头、会同国务院有关部门制定、报国务院批准并公布施行四要件。"
     scopeNote := "仅核验程序合规性，不推断具体征收比例或基金用途明细。"
     externalFacts := ["财政部门牵头、会同有关部门制定、国务院批准及公布施行事实。"] },
   fun financeLed jointRelevantDepts stateCouncilApproved promulgated =>
     FactStatus.all [financeLed, jointRelevantDepts, stateCouncilApproved, promulgated]⟩

theorem universalServiceFund_iff (a b c d : FactStatus) :
    universalServiceFundProcedure.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  simp [universalServiceFundProcedure, FactStatus.all, fs_and_established]

/-- 第 18 条：邮政企业普遍服务业务与竞争性业务分业经营义务。 -/
@[legal_model] def businessLineSeparationRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 18) "1"
        "邮政企业的邮政普遍服务业务与竞争性业务应当分业经营。"
     methods := [.literal]
     conclusion := "邮政企业同时经营普遍服务业务与竞争性业务时，须实行分业经营。"
     scopeNote := "仅核验法定分业经营义务履行状态；本法第八章未对违反本条设独立罚款条款，具体监管措施须结合配套规章另核。"
     externalFacts := ["邮政企业身份、是否兼营两类业务及是否已实行分业经营。"] },
   fun isPostal operatesBoth separated =>
     if isPostal.and operatesBoth = .established then separated else .undetermined⟩

theorem businessSeparation_iff (p b s : FactStatus) :
    businessLineSeparationRule.expected p b s = .established ↔
      p = .established ∧ b = .established ∧ s = .established := by
  simp [businessLineSeparationRule, fs_guarded_established, fs_and_established, and_assoc]

/-- 第 20 条：邮政企业寄递时限与服务规范双重合规义务。 -/
@[legal_model] def deliveryTimeAndNormCheck :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 20) "1"
        "邮政企业寄递邮件，应当符合国务院邮政管理部门规定的寄递时限和服务规范。"
     methods := [.literal]
     conclusion := "邮政企业寄递邮件须同时符合国务院邮政管理部门规定的寄递时限与服务规范。"
     scopeNote := "具体时限天数与服务指标按国务院邮政管理部门现行标准另行核对。"
     externalFacts := ["邮政企业寄递邮件事实、是否符合寄递时限、是否符合服务规范。"] },
   fun isPostalMail meetsTimeLimit meetsServiceNorm =>
     if isPostalMail = .established then meetsTimeLimit.and meetsServiceNorm
     else .undetermined⟩

theorem deliveryTimeAndNorm_iff (p t n : FactStatus) :
    deliveryTimeAndNormCheck.expected p t n = .established ↔
      p = .established ∧ t = .established ∧ n = .established := by
  simp [deliveryTimeAndNormCheck, fs_guarded_established, fs_and_established]

/-- 第 21 条营业场所（或以其他方式）须公示的五项法定信息。 -/
@[legal_model] structure PublicDisclosureInput where
  /-- 邮政企业，或经第59条准用的快递企业。 -/
  coveredEnterprise : FactStatus
  serviceTypes : FactStatus
  businessHours : FactStatus
  tariffStandards : FactStatus
  inquiryAndCompensationRules : FactStatus
  qualityComplaintRules : FactStatus

@[legal_model] def mandatoryDisclosureRule : LegalModel (PublicDisclosureInput → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 21) "1"
        "邮政企业应当在其营业场所公示或者以其他方式公布其服务种类、营业时间、资费标准、邮件和汇款的查询及损失赔偿办法以及用户对其服务质量的投诉办法。"
     methods := [.literal]
     conclusion := "五项内容均须在营业场所公示或以其他方式公布，缺任一项即不完全合规。"
     scopeNote := "经第59条亦准用于快递企业；未明示资费标准另衔接第74条价格违法责任。"
     externalFacts := ["企业主体属性及五项内容各自实际公示/公布状态。"] },
   fun x =>
     if x.coveredEnterprise = .established then
       FactStatus.all [x.serviceTypes, x.businessHours, x.tariffStandards,
         x.inquiryAndCompensationRules, x.qualityComplaintRules]
     else .undetermined⟩

theorem mandatoryDisclosure_iff (x : PublicDisclosureInput) :
    mandatoryDisclosureRule.expected x = .established ↔
      x.coveredEnterprise = .established ∧ x.serviceTypes = .established ∧
      x.businessHours = .established ∧ x.tariffStandards = .established ∧
      x.inquiryAndCompensationRules = .established ∧ x.qualityComplaintRules = .established := by
  simp [mandatoryDisclosureRule, fs_guarded_established, FactStatus.all, fs_and_established]

/-! ### 第 22 条：格式条款与《合同法》废止后的规范链接断裂（多解释对照） -/

/-- 第 22 条格式条款审查情景（日期采用 `YYYYMMDD` 整数）。 -/
@[legal_model] structure StandardClauseCase where
  /-- 案件/适用日期（`YYYYMMDD`）。 -/
  day : Nat
  /-- 企业采用其提供的格式条款确定与用户权利义务。 -/
  usesStandardClause : Bool
  /-- 条款已通过格式条款提示说明与效力审查。 -/
  passesClauseReview : Bool

/-- 第 22 条字面静态转致模型：按条文原字面链接至《中华人民共和国合同法》（2021-01-01 被《民法典》第 1260 条废止）。 -/
@[legal_model] def standardClauseLiteralRef : LegalModel (StandardClauseCase → Bool) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 22) "1"
        "邮政企业采用其提供的格式条款确定与用户的权利义务的，该格式条款适用《中华人民共和国合同法》关于合同格式条款的规定。"
     methods := [.literal]
     conclusion := "按条文原字面静态转致《合同法》，仅在《合同法》施行期内（2021-01-01 前）可直接定位有效目标文本；2021-01-01 起目标法已废止，字面链接落空。"
     scopeNote := "仅刻画静态字面转致状态，用于与《民法典》第496–498条体系承接读法并列对照，不否定司法实务的体系替代适用。经第59条该条款亦适用于快递企业。"
     assumptions := ["`day` 为 `YYYYMMDD` 整数日期，`20210101` 为《民法典》第1260条废止《合同法》之日。"]
     externalFacts := ["案件适用日期、是否采用格式条款及格式条款实体审查结果。"] },
   fun c => c.usesStandardClause && decide (20091001 ≤ c.day ∧ c.day < 20210101) && c.passesClauseReview⟩

/-- 第 22 条体系替代转致模型：2021-01-01 后经体系解释承接至《民法典》第 496–498 条及合同编通则司法解释第 10 条。 -/
@[legal_model] def standardClauseCivilCodeSuccessor : LegalModel (StandardClauseCase → Bool) :=
  ⟨{ source := standardClauseLiteralRef.reading.source
     methods := [.systematic, .purposive]
     conclusion := "《民法典》第1260条废止《合同法》后，体系解释下第22条所指合同格式条款规则由《民法典》第496–498条及合同编通则解释第10条承接，审查链接不致落空。"
     scopeNote := "体现司法实践中的体系替补口径（待法学复核对立法修订必要性作最终定性）；不替代第47条第2–3款给据邮件特别提示义务。"
     assumptions := ["2021-01-01 起承接适用《民法典》合同编格式条款规则。"]
     externalFacts := ["案件适用日期、是否采用格式条款及格式条款实体审查结果。"] },
   fun c => c.usesStandardClause && decide (20091001 ≤ c.day) && c.passesClauseReview⟩

/-- 第 22 条两条候选解释（`Interpretation.Candidate`）：字面静态读法 vs. 体系承接读法。 -/
@[legal_model] def art22LiteralCandidate :
    LegalModel (CnLaw.Interpretation.Candidate StandardClauseCase) :=
  ⟨standardClauseLiteralRef.reading,
   { id := "postal_art22_literal_contract_law"
     provisionId := "cn_05_006#art22"
     methods := [.literal]
     basis := {
       kind := .statutoryText
       sourceTitle := "中华人民共和国邮政法第22条（静态援引已废止之合同法）"
       effectiveDate := some 20091001
       endDate := some 20210101
       scopeNote := "2021-01-01《民法典》第1260条废止《合同法》后，静态字面目标法失效。" }
     status := .admissibleOpen
     applies := fun c => c.usesStandardClause = true ∧ 20091001 ≤ c.day
     holds := fun c => standardClauseLiteralRef.expected c = true }⟩

@[legal_model] def art22CivilCodeCandidate :
    LegalModel (CnLaw.Interpretation.Candidate StandardClauseCase) :=
  ⟨standardClauseCivilCodeSuccessor.reading,
   { id := "postal_art22_systematic_civil_code"
     provisionId := "cn_05_006#art22"
     methods := [.systematic, .purposive]
     basis := {
       kind := .judicialInterpretation
       sourceTitle := "民法典第496-498条及合同编通则司法解释第10条体系承接"
       effectiveDate := some 20210101
       scopeNote := "2021-01-01起由《民法典》合同编承接格式条款提示与无效审查。" }
     status := .admissibleOpen
     applies := fun c => c.usesStandardClause = true ∧ 20091001 ≤ c.day
     holds := fun c => standardClauseCivilCodeSuccessor.expected c = true }⟩

/-- 第 22 条核心分歧定理：2021-01-01 前两条读法完全等价；2021-01-01 及以后在有效格式条款场景下严格分歧。 -/
theorem art22_pre_civil_code_equivalent :
    CnLaw.Interpretation.EquivalentOn
      (fun c : StandardClauseCase => c.usesStandardClause = true ∧ 20091001 ≤ c.day ∧ c.day < 20210101)
      art22LiteralCandidate.expected.holds
      art22CivilCodeCandidate.expected.holds := by
  intro c ⟨hu, h1, h2⟩
  simp [art22LiteralCandidate, art22CivilCodeCandidate,
    standardClauseLiteralRef, standardClauseCivilCodeSuccessor, hu, h1, h2]

theorem art22_post_2021_disagreement :
    CnLaw.Interpretation.DisagreeOn
      (fun c : StandardClauseCase => c.usesStandardClause = true ∧ 20210101 ≤ c.day)
      art22LiteralCandidate.expected.holds
      art22CivilCodeCandidate.expected.holds := by
  refine ⟨⟨20210101, true, true⟩, ⟨rfl, Nat.le_refl _⟩, Or.inr ?_⟩
  simp [art22LiteralCandidate, art22CivilCodeCandidate,
    standardClauseLiteralRef, standardClauseCivilCodeSuccessor]

theorem art22_date_boundaries :
    standardClauseLiteralRef.expected ⟨20090930, true, true⟩ = false ∧
    standardClauseLiteralRef.expected ⟨20091001, true, true⟩ = true ∧
    standardClauseLiteralRef.expected ⟨20201231, true, true⟩ = true ∧
    standardClauseLiteralRef.expected ⟨20210101, true, true⟩ = false ∧
    standardClauseCivilCodeSuccessor.expected ⟨20090930, true, true⟩ = false ∧
    standardClauseCivilCodeSuccessor.expected ⟨20091001, true, true⟩ = true ∧
    standardClauseCivilCodeSuccessor.expected ⟨20210101, true, true⟩ = true := by
  decide

/-- 第 23 条：用户准确填写收件信息、企业免费提供邮编查询与邮政编码编制监督。 -/
@[legal_model] structure AddressingInput where
  recipientNameClear : FactStatus
  recipientAddressClear : FactStatus
  postalCodeAccurate : FactStatus
  freeLookupProvidedAtOutlet : FactStatus
  compiledPerNationalRules : FactStatus

@[legal_model] def addressingAndPostalCodeRule :
    LegalModel (AddressingInput → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 23) "1"
        "用户交寄邮件，应当清楚、准确地填写收件人姓名、地址和邮政编码。邮政企业应当在邮政营业场所免费为用户提供邮政编码查询服务。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 23) "2"
         "邮政编码由邮政企业根据国务院邮政管理部门制定的编制规则编制。邮政管理部门依法对邮政编码的编制和使用实施监督。", .relatedProvision, "邮政编码编制规则遵循义务。"⟩]
     conclusion := "第一分量核验用户三要素填写合规；第二分量核验邮政企业免费邮编查询及按规则编制两项义务。"
     scopeNote := "仅核对第23条静态义务，不推断填写瑕疵导致的投递不能是否免除全部赔偿责任。"
     externalFacts := ["收件人姓名、地址、邮编填写准确性，营业场所免费查询提供情况及编制规则合规性。"] },
   fun x =>
     (FactStatus.all [x.recipientNameClear, x.recipientAddressClear, x.postalCodeAccurate],
      x.freeLookupProvidedAtOutlet.and x.compiledPerNationalRules)⟩

theorem addressing_user_duty_iff (x : AddressingInput) :
    (addressingAndPostalCodeRule.expected x).1 = .established ↔
      x.recipientNameClear = .established ∧ x.recipientAddressClear = .established ∧
      x.postalCodeAccurate = .established := by
  simp [addressingAndPostalCodeRule, FactStatus.all, fs_and_established]

/-- 第 24 条：禁寄/限寄物品双向合规义务（经第 59 条亦准用于快递企业）。 -/
@[legal_model] def prohibitedRestrictedCompliance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 24) "1"
        "邮政企业收寄邮件和用户交寄邮件，应当遵守法律、行政法规以及国务院和国务院有关部门关于禁止寄递或者限制寄递物品的规定。"
     methods := [.literal]
     conclusion := "禁止寄递物品一律不得收寄/交寄；限制寄递物品须满足法定限制条件，否则同样违规。企业与用户分别独立核验。"
     scopeNote := "返回 `(是否属禁限寄违规状态, 是否合规)`；具体禁限寄物品目录由国务院及有关部门目录另核。违规责任衔接第75条。"
     externalFacts := ["物品是否属禁止寄递物品、是否属限制寄递物品、是否满足限制条件。"] },
   fun isProhibited isRestricted meetsRestriction =>
     let violated := isProhibited.or (isRestricted.and meetsRestriction.not)
     (violated, violated.not)⟩

theorem prohibited_always_violates_art24 (r m : FactStatus) :
    (prohibitedRestrictedCompliance.expected .established r m).1 = .established ∧
    (prohibitedRestrictedCompliance.expected .established r m).2 = .negated := by
  cases r <;> cases m <;> decide

/-- 第 25 条：邮件收寄验视制度（信件与非信件分流，经第 59 条亦准用于快递企业）。 -/
@[legal_model] structure AcceptanceInspectionInput where
  /-- 是否已建立收寄验视制度。 -/
  systemEstablished : FactStatus
  /-- 物品是否为信件（`.established` 为信件，`.negated` 为信件以外的邮件）。 -/
  isLetter : FactStatus
  /-- 信件情形下是否存在开拆验视之必要。 -/
  necessaryToOpenLetter : FactStatus
  /-- 用户是否配合开拆/验视。 -/
  userAgreedInspection : FactStatus
  /-- 企业是否当场验视内件（非信件必查）。 -/
  inspectedOnSpot : FactStatus
  /-- 企业是否检查了信件内容（信件绝对禁止）。 -/
  inspectedLetterContent : FactStatus
  /-- 企业是否予以收寄。 -/
  acceptedForMailing : FactStatus

/-- 输出 `(本次收寄操作是否合规, 是否触犯不得检查信件内容禁令)`。 -/
@[legal_model] def acceptanceInspectionRule :
    LegalModel (AcceptanceInspectionInput → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 25) "2"
        "对用户交寄的信件，必要时邮政企业可以要求用户开拆，进行验视，但不得检查信件内容。用户拒绝开拆的，邮政企业不予收寄。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 25) "1"
         "邮政企业应当依法建立并执行邮件收寄验视制度。", .relatedProvision, "建立并执行制度前提。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 25) "3"
         "对信件以外的邮件，邮政企业收寄时应当当场验视内件。用户拒绝验视的，邮政企业不予收寄。", .relatedProvision, "非信件强制当场验视内件。"⟩]
     conclusion := "信件在必要时可要求用户开拆验视但绝对禁止检查信件内容，用户拒绝开拆则须不予收寄；非信件须当场验视内件，用户拒绝验视则须不予收寄。"
     scopeNote := "经第59条同样适用于快递企业；不建立或不执行验视制度衔接第75条法律责任。"
     externalFacts := ["验视制度建立情况、是否信件、开拆必要性、用户配合度、当场验视、检查信件内容及收寄决定。"] },
   fun x =>
     let contentBreach := x.isLetter.and x.inspectedLetterContent
     let letterOk :=
       x.inspectedLetterContent.not.and
         ((x.necessaryToOpenLetter.and x.userAgreedInspection.not).not.or x.acceptedForMailing.not)
     let nonLetterOk :=
       (x.acceptedForMailing.not).or (x.userAgreedInspection.and x.inspectedOnSpot)
     let opCompliant :=
       match x.isLetter with
       | .established => x.systemEstablished.and letterOk
       | .negated => x.systemEstablished.and nonLetterOk
       | .undetermined => .undetermined
     (opCompliant, contentBreach)⟩

theorem letter_content_inspection_always_unlawful (x : AcceptanceInspectionInput)
    (hl : x.isLetter = .established) (hc : x.inspectedLetterContent = .established) :
    (acceptanceInspectionRule.expected x).1 ≠ .established ∧
    (acceptanceInspectionRule.expected x).2 = .established := by
  cases x with
  | mk sys isL nec agr insp cont acc =>
    simp only at hl hc
    subst hl; subst hc
    cases sys <;> cases nec <;> cases agr <;> cases insp <;> cases acc <;> decide

theorem nonLetter_acceptance_requires_spot_inspection (sys agr insp : FactStatus) :
    (acceptanceInspectionRule.expected
      ⟨sys, .negated, .negated, agr, insp, .negated, .established⟩).1 = .established ↔
      sys = .established ∧ agr = .established ∧ insp = .established := by
  cases sys <;> cases agr <;> cases insp <;> decide

/-- 第 26 条：夹带禁限寄物品的境内按国家规定处置与进出境海关处置分流（经第 59 条亦准用于快递企业与快件）。 -/
@[legal_model] def contrabandHandlingRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 26) "1"
        "邮政企业发现邮件内夹带禁止寄递或者限制寄递的物品的，应当按照国家有关规定处理。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 26) "2"
         "进出境邮件中夹带国家禁止进出境或者限制进出境的物品的，由海关依法处理。", .relatedProvision, "进出境夹带物品专属海关依法处理。"⟩]
     conclusion := "第一分量核验境内夹带禁限寄物品是否由企业按国家有关规定处理；第二分量核验进出境夹带禁限进出境物品是否移交海关依法处理。"
     scopeNote := "第1款经第59条准用于快递企业，第2款经第59条准用于快件。"
     externalFacts := ["发现夹带事实、进出境属性、企业按国家规定处置事实及海关依法处置事实。"] },
   fun contrabandFound isCrossBorder handledByStateRules handledByCustoms =>
     (contrabandFound.and (isCrossBorder.not.and handledByStateRules),
      contrabandFound.and (isCrossBorder.and handledByCustoms))⟩

theorem contraband_crossBorder_routes_to_customs (h1 h2 : FactStatus) :
    (contrabandHandlingRule.expected .established .established h1 h2).1 = .negated ∧
    ((contrabandHandlingRule.expected .established .established h1 h2).2 = .established ↔
      h2 = .established) := by
  cases h1 <;> cases h2 <;> decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem stateSubsidy_tristate_iff (p u s f : FactStatus) :
    ((stateSubsidyEligibility.expected p u s f).1 = .negated ↔
      p = .negated ∨ (u = .negated ∧ s = .negated)) ∧
    ((stateSubsidyEligibility.expected p u s f).2 = .established ↔
      p = .established ∧ (u = .established ∨ s = .established) ∧ f = .established) ∧
    ((stateSubsidyEligibility.expected p u s f).2 = .negated ↔
      p = .negated ∨ (u = .negated ∧ s = .negated) ∨ f = .negated) := by
  simp [stateSubsidyEligibility, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, and_assoc, or_assoc]

theorem universalServiceFund_negated_iff (a b c d : FactStatus) :
    universalServiceFundProcedure.expected a b c d = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated := by
  simp [universalServiceFundProcedure, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem businessSeparation_negated_iff (p b s : FactStatus) :
    businessLineSeparationRule.expected p b s = .negated ↔
      p = .established ∧ b = .established ∧ s = .negated := by
  cases p <;> cases b <;> cases s <;> decide

theorem deliveryTimeAndNorm_negated_iff (p t n : FactStatus) :
    deliveryTimeAndNormCheck.expected p t n = .negated ↔
      p = .established ∧ (t = .negated ∨ n = .negated) := by
  cases p <;>
    simp [deliveryTimeAndNormCheck, FactStatus.and_eq_negated_iff]

theorem mandatoryDisclosure_negated_iff (x : PublicDisclosureInput) :
    mandatoryDisclosureRule.expected x = .negated ↔
      x.coveredEnterprise = .established ∧
      (x.serviceTypes = .negated ∨
       x.businessHours = .negated ∨
       x.tariffStandards = .negated ∨
       x.inquiryAndCompensationRules = .negated ∨
       x.qualityComplaintRules = .negated) := by
  cases h : x.coveredEnterprise <;>
    simp [mandatoryDisclosureRule, h, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem addressing_and_postalCode_tristate_iff (x : AddressingInput) :
    ((addressingAndPostalCodeRule.expected x).1 = .negated ↔
      x.recipientNameClear = .negated ∨
      x.recipientAddressClear = .negated ∨
      x.postalCodeAccurate = .negated) ∧
    ((addressingAndPostalCodeRule.expected x).2 = .established ↔
      x.freeLookupProvidedAtOutlet = .established ∧
      x.compiledPerNationalRules = .established) ∧
    ((addressingAndPostalCodeRule.expected x).2 = .negated ↔
      x.freeLookupProvidedAtOutlet = .negated ∨
      x.compiledPerNationalRules = .negated) := by
  simp [addressingAndPostalCodeRule, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem prohibitedRestricted_tristate_iff (p r m : FactStatus) :
    ((prohibitedRestrictedCompliance.expected p r m).1 = .established ↔
      p = .established ∨ (r = .established ∧ m = .negated)) ∧
    ((prohibitedRestrictedCompliance.expected p r m).1 = .negated ↔
      p = .negated ∧ (r = .negated ∨ m = .established)) ∧
    ((prohibitedRestrictedCompliance.expected p r m).2 = .established ↔
      p = .negated ∧ (r = .negated ∨ m = .established)) ∧
    ((prohibitedRestrictedCompliance.expected p r m).2 = .negated ↔
      p = .established ∨ (r = .established ∧ m = .negated)) := by
  simp [prohibitedRestrictedCompliance, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff]

theorem acceptanceInspection_tristate_iff (x : AcceptanceInspectionInput) :
    ((acceptanceInspectionRule.expected x).1 = .established ↔
      (x.isLetter = .established ∧ x.systemEstablished = .established ∧
       x.inspectedLetterContent = .negated ∧
       ((x.necessaryToOpenLetter = .negated ∨ x.userAgreedInspection = .established) ∨
        x.acceptedForMailing = .negated)) ∨
      (x.isLetter = .negated ∧ x.systemEstablished = .established ∧
       (x.acceptedForMailing = .negated ∨
        (x.userAgreedInspection = .established ∧ x.inspectedOnSpot = .established)))) ∧
    ((acceptanceInspectionRule.expected x).1 = .negated ↔
      (x.isLetter = .established ∧
       (x.systemEstablished = .negated ∨ x.inspectedLetterContent = .established ∨
        (x.necessaryToOpenLetter = .established ∧ x.userAgreedInspection = .negated ∧
         x.acceptedForMailing = .established))) ∨
      (x.isLetter = .negated ∧
       (x.systemEstablished = .negated ∨
        (x.acceptedForMailing = .established ∧
         (x.userAgreedInspection = .negated ∨ x.inspectedOnSpot = .negated))))) ∧
    ((acceptanceInspectionRule.expected x).2 = .established ↔
      x.isLetter = .established ∧ x.inspectedLetterContent = .established) ∧
    ((acceptanceInspectionRule.expected x).2 = .negated ↔
      x.isLetter = .negated ∨ x.inspectedLetterContent = .negated) := by
  cases h : x.isLetter <;>
    simp [acceptanceInspectionRule, h, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
      FactStatus.or_eq_negated_iff, FactStatus.not_eq_established_iff,
      FactStatus.not_eq_negated_iff, and_assoc, or_assoc]

theorem contrabandHandling_tristate_iff (f cb s c : FactStatus) :
    ((contrabandHandlingRule.expected f cb s c).1 = .established ↔
      f = .established ∧ cb = .negated ∧ s = .established) ∧
    ((contrabandHandlingRule.expected f cb s c).1 = .negated ↔
      f = .negated ∨ cb = .established ∨ s = .negated) ∧
    ((contrabandHandlingRule.expected f cb s c).2 = .established ↔
      f = .established ∧ cb = .established ∧ c = .established) ∧
    ((contrabandHandlingRule.expected f cb s c).2 = .negated ↔
      f = .negated ∨ cb = .negated ∨ c = .negated) := by
  simp [contrabandHandlingRule, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff]

end CnLaw.Semantics.Economic.PostalLaw.UniversalServiceAndOperation
