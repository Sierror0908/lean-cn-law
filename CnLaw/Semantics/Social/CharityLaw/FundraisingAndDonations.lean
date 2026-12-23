import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Social.Charity.Fundraising

/-!
# 《中华人民共和国慈善法》慈善募捐与慈善捐赠全章语义模型

法源：`cn_06_024`（2023-12-29 修正，2024-09-05 施行），复用
`CnLaw.Semantics.CharityFundraising.family`，覆盖第三章慈善募捐未覆盖条款及补充款项
（第 21、22 条第 2 款、23、24–25、27 条第 2 款、28、31–33 条）与第四章慈善捐赠未覆盖条款
及多解释争点（第 34–38、39 条第 2 款、40 条第 2 款、41 条互联网公开承诺免除报告地分歧、
42 条第 1 款、43 条）。

核心建模与证明亮点：
1. **跨区域公开募捐备案与捐赠人无地域限制**（第 21、22.2、23 条）：区分四类公开募捐方式，
   证成第（一）（二）项跨原登记管辖区须具备“确有必要”并向活动地县级以上民政部门备案，
   同时第（三）项媒体发布及捐赠人自身捐赠行为均不受原登记管辖区地域限制；
2. **募捐方案九项要素、现场公示与指定互联网平台三项禁止**（第 24–25、27.2、28、31–33 条）：
   精确刻画指定互联网公开募捐服务平台不得无正当理由拒绝服务、不得收费、不得插播商业广告及链接，
   以及媒体/网络服务商/电信运营商的双证验证义务；
3. **经营性活动公益承诺、财政监制捐赠票据与烟草禁宣**（第 34–38、39.2、40.2、42.1、43 条）：
   区分经由慈善组织与直接向受益人捐赠两路径、六类合法财产及实物安全环保与企业产品质量责任、
   国有企业捐赠的国资批准与备案双程序；
4. **复核线索 `2cf832569d27`（第 41 条互联网公开承诺免除报告地连接点分歧）**：
   使用 `CnLaw.Kernel.Interpretation` 并列建模三种有效地域连接点解释（捐赠人住所地、受赠慈善组织
   登记地、网络平台运营地），纯内核证成在跨城网络公开承诺场景（如北京捐赠人经杭州平台承诺向上海
   慈善组织捐赠）中任意两种解释均构成 `DisagreeOn`，且在缺乏有权管辖规则时对任一单一地点均不成立
   跨解释一致结论（`¬ ConclusionAt`）。
-/

namespace CnLaw.Semantics.Social.CharityLaw.FundraisingAndDonations

open CnLaw CnLaw.Organization CnLaw.Interpretation
open CnLaw.Semantics.CharityFundraising

@[legal_auxiliary "三值逻辑否定等价引理"]
private theorem factStatus_not_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值逻辑析取成立等价引理"]
private theorem factStatus_or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定为否等价引理"]
private theorem factStatus_not_negated_iff (s : FactStatus) :
    s.not = .negated ↔ s = .established := by
  cases s <;> decide

@[legal_auxiliary "三值逻辑析取为否等价引理"]
private theorem factStatus_or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第三章 慈善募捐（第 21、22.2、23–25、27.2、28、31–33 条） -/

@[legal_model, legal_non_action] inductive FundraisingType where
  | publicFundraising
  | targetedFundraising
  deriving DecidableEq, Repr

@[legal_model] def fundraisingTypes : LegalModel (List FundraisingType) :=
  ⟨{ source := ⟨.fromFamily family .v2023 21 "2",
        "慈善募捐，包括面向社会公众的公开募捐和面向特定对象的定向募捐。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 21 "1",
         "本法所称慈善募捐，是指慈善组织基于慈善宗旨募集财产的活动。"⟩,
        .relatedProvision, "第1款慈善募捐定义。"⟩]
     methods := [.literal]
     conclusion := "慈善募捐由慈善组织基于慈善宗旨开展，分为公开募捐与定向募捐两类。"
     scopeNote := "非慈善组织或个人不享有独立开展慈善募捐的主体资格（合作例外见第26条）。" },
   [.publicFundraising, .targetedFundraising]⟩

@[legal_model] def fundraisingTypeTerms : LegalModel.EnumerationMapping fundraisingTypes where
  entries := [
    ("面向社会公众的公开募捐", [.publicFundraising]),
    ("面向特定对象的定向募捐", [.targetedFundraising])]

@[legal_model] def charityFundraisingQualification :
    LegalModel (FactStatus → FactStatus → FundraisingType → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 21 "1",
        "本法所称慈善募捐，是指慈善组织基于慈善宗旨募集财产的活动。"⟩
     supporting := [⟨fundraisingTypes.reading.source, .relatedProvision, "两类募捐形式。"⟩]
     methods := [.literal]
     conclusion := "主体为慈善组织且基于慈善宗旨募集财产，方构成第21条所称慈善募捐。"
     scopeNote := "公开募捐另须取得第22条公募资格。"
     externalFacts := ["活动主体是否为慈善组织、是否基于慈善宗旨。"] },
   fun isCharity basedOnPurpose kind =>
     if fundraisingTypes.expected.contains kind then isCharity.and basedOnPurpose else .negated⟩

theorem fundraising_definition_iff (c p : FactStatus) (k : FundraisingType) :
    (charityFundraisingQualification.expected c p k = .established ↔
      c = .established ∧ p = .established) ∧
    (charityFundraisingQualification.expected c p k = .negated ↔
      c = .negated ∨ p = .negated) := by
  cases k <;> exact ⟨FactStatus.and_eq_established_iff c p, FactStatus.and_eq_negated_iff c p⟩

/-- 第 22 条第 2 款：其他法律、行政法规规定可公开募捐的非营利组织直接发证（免受满一年申请等待期限制）。 -/
@[legal_model] def directPublicCertIssuance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 22 "2",
        "其他法律、行政法规规定可以公开募捐的非营利性组织，由县级以上人民政府民政部门直接发给公开募捐资格证书。"⟩
     methods := [.literal, .systematic]
     conclusion := "非营利组织有其他法律或行政法规明文授予公开募捐权的（如红十字会），县级以上民政部门应当直接发证，不受第22条第1款登记满一年限制。"
     scopeNote := "发证机关须为县级以上人民政府民政部门。"
     externalFacts := ["是否属非营利性组织、是否有其他法律或行政法规授权公开募捐、发证机关是否为县级以上民政部门。"] },
   fun isNonprofit authorizedByOtherStatute isCountyPlusMca =>
     FactStatus.all [isNonprofit, authorizedByOtherStatute, isCountyPlusMca]⟩

theorem direct_cert_issuance_iff (n a m : FactStatus) :
    (directPublicCertIssuance.expected n a m = .established ↔
      n = .established ∧ a = .established ∧ m = .established) ∧
    (directPublicCertIssuance.expected n a m = .negated ↔
      n = .negated ∨ a = .negated ∨ m = .negated) := by
  constructor <;> simp [directPublicCertIssuance, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 23 条四类公开募捐方式与跨管辖区域备案规则（及捐赠人不受地域限制）。 -/
@[legal_model, legal_non_action] inductive PublicFundraisingMethod where
  | publicDonationBox
  | publicCharityEvent
  | mediaPublication
  | otherPublicMethod
  deriving DecidableEq, Repr

@[legal_model] def publicFundraisingMethods : LegalModel (List PublicFundraisingMethod) :=
  ⟨{ source := ⟨.fromFamily family .v2023 23 "1",
        "开展公开募捐，可以采取下列方式："⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 23 "1.1", "（一）在公共场所设置募捐箱；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨.fromFamily family .v2023 23 "1.2", "（二）举办面向社会公众的义演、义赛、义卖、义展、义拍、慈善晚会等；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨.fromFamily family .v2023 23 "1.3", "（三）通过广播、电视、报刊、互联网等媒体发布募捐信息；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨.fromFamily family .v2023 23 "1.4", "（四）其他公开募捐方式。"⟩, .relatedProvision, "第4项。"⟩]
     methods := [.literal]
     conclusion := "第23条第1款列举四类公开募捐方式，第一、二项线下实体活动受第2款地域管辖约束。"
     scopeNote := "第4项保留开放公开募捐方式。" },
   [.publicDonationBox, .publicCharityEvent, .mediaPublication, .otherPublicMethod]⟩

@[legal_model] def publicFundraisingMethodTerms :
    LegalModel.EnumerationMapping publicFundraisingMethods where
  entries := [
    ("在公共场所设置募捐箱", [.publicDonationBox]),
    ("举办面向社会公众的义演、义赛、义卖、义展、义拍、慈善晚会等", [.publicCharityEvent]),
    ("通过广播、电视、报刊、互联网等媒体发布募捐信息", [.mediaPublication]),
    ("其他公开募捐方式", [.otherPublicMethod])]

@[legal_model] structure TerritorialFundraisingInput where
  method : PublicFundraisingMethod
  withinRegisteringMcaJurisdiction : FactStatus
  trulyNecessaryOutside : FactStatus
  filedWithActivityLocationMca : FactStatus

@[legal_model] structure TerritorialFundraisingVerdict where
  territorialRuleSatisfied : FactStatus
  donorUnrestrictedByRegion : Bool
  deriving DecidableEq, Repr

@[legal_model] def territorialPublicFundraising :
    LegalModel (TerritorialFundraisingInput → TerritorialFundraisingVerdict) :=
  ⟨{ source := ⟨.fromFamily family .v2023 23 "2",
        "慈善组织采取前款第一项、第二项规定的方式开展公开募捐的，应当在办理其登记的民政部门管辖区域内进行，确有必要在办理其登记的民政部门管辖区域外进行的，应当报其开展募捐活动所在地的县级以上人民政府民政部门备案。捐赠人的捐赠行为不受地域限制。"⟩
     supporting := [⟨publicFundraisingMethods.reading.source, .relatedProvision, "第1款列举的四种方式。"⟩]
     methods := [.literal]
     conclusion := "采取募捐箱或线下义演义卖等方式跨原登记民政部门辖区募捐的，须满足确有必要并报活动地县级以上民政部门备案；媒体发布及捐赠人捐赠均不受该地域限制。"
     scopeNote := "媒体互联网公募另须遵守第27条指定平台义务。"
     externalFacts := ["募捐方式、是否处于原登记民政部门辖区内、跨区是否确有必要、是否向活动地县级以上民政部门备案。"] },
   fun x =>
     let sat := match x.method with
       | .publicDonationBox | .publicCharityEvent =>
         x.withinRegisteringMcaJurisdiction.or (x.trulyNecessaryOutside.and x.filedWithActivityLocationMca)
       | .mediaPublication | .otherPublicMethod => .established
     ⟨sat, true⟩⟩

theorem territorial_offline_vs_media (outside nec filed : FactStatus) :
    (territorialPublicFundraising.expected ⟨.publicDonationBox, .negated, nec, filed⟩).territorialRuleSatisfied =
      nec.and filed ∧
    (territorialPublicFundraising.expected ⟨.mediaPublication, outside, nec, filed⟩).territorialRuleSatisfied =
      .established ∧
    (territorialPublicFundraising.expected ⟨.publicCharityEvent, .negated, .negated, .negated⟩).donorUnrestrictedByRegion = true := by
  cases nec <;> cases filed <;> cases outside <;> decide

theorem territorial_public_fundraising_complete_iff (x : TerritorialFundraisingInput) :
    ((territorialPublicFundraising.expected x).territorialRuleSatisfied = .established ↔
      match x.method with
      | .publicDonationBox | .publicCharityEvent =>
        x.withinRegisteringMcaJurisdiction = .established ∨
        (x.trulyNecessaryOutside = .established ∧ x.filedWithActivityLocationMca = .established)
      | .mediaPublication | .otherPublicMethod => True) ∧
    ((territorialPublicFundraising.expected x).territorialRuleSatisfied = .negated ↔
      match x.method with
      | .publicDonationBox | .publicCharityEvent =>
        x.withinRegisteringMcaJurisdiction = .negated ∧
        (x.trulyNecessaryOutside = .negated ∨ x.filedWithActivityLocationMca = .negated)
      | .mediaPublication | .otherPublicMethod => False) ∧
    ((territorialPublicFundraising.expected x).donorUnrestrictedByRegion = true) := by
  rcases x with ⟨m, w, n, f⟩
  cases m <;> cases w <;> cases n <;> cases f <;> decide

/-- 第 24 条公开募捐方案九项必备要素及事前备案义务（应急例外见第 73 条）。 -/
@[legal_model] structure FundraisingPlanInput where
  hasPurpose : FactStatus
  hasTimeAndRegion : FactStatus
  hasLeaderAndOffice : FactStatus
  hasDonationMethods : FactStatus
  hasBankAccount : FactStatus
  hasBeneficiary : FactStatus
  hasUseOfFunds : FactStatus
  hasFundraisingCost : FactStatus
  hasRemainderHandling : FactStatus
  filedBeforeLaunchWithRegisteringMca : FactStatus
  emergencyPostFilingApplies : FactStatus

@[legal_model] def fundraisingPlanCompliance :
    LegalModel (FundraisingPlanInput → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 24 "1",
        "开展公开募捐，应当制定募捐方案。募捐方案包括募捐目的、起止时间和地域、活动负责人姓名和办公地址、接受捐赠方式、银行账户、受益人、募得款物用途、募捐成本、剩余财产的处理等。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 24 "2",
         "募捐方案应当在开展募捐活动前报慈善组织登记的民政部门备案。"⟩,
        .relatedProvision, "第2款事前向登记民政部门备案。"⟩,
       ⟨⟨.fromFamily family .v2023 73 "1",
         "为应对重大突发事件开展公开募捐，无法在募捐活动前办理募捐方案备案的，应当在活动开始后十日内补办备案手续。"⟩,
        .relatedProvision, "第73条突发事件无法事前备案的10日补办例外。"⟩]
     methods := [.literal, .systematic]
     conclusion := "依次输出方案九项明列要素是否齐备、以及事前备案（或第73条合法事后补办）程序是否满足。"
     scopeNote := "第24条以“等”字保留配套备案指引要求的其他要素；本模型精确核对九项法条明列要素。"
     externalFacts := ["九项方案内容齐备状态、事前向登记民政部门备案情况、是否适用第73条应急补办例外。"] },
   fun p =>
     let complete := FactStatus.all [p.hasPurpose, p.hasTimeAndRegion, p.hasLeaderAndOffice,
       p.hasDonationMethods, p.hasBankAccount, p.hasBeneficiary, p.hasUseOfFunds,
       p.hasFundraisingCost, p.hasRemainderHandling]
     let filed := p.filedBeforeLaunchWithRegisteringMca.or p.emergencyPostFilingApplies
     (complete, complete.and filed)⟩

theorem fundraising_plan_iff (p : FundraisingPlanInput) :
    ((fundraisingPlanCompliance.expected p).2 = .established ↔
      (p.hasPurpose = .established ∧ p.hasTimeAndRegion = .established ∧
       p.hasLeaderAndOffice = .established ∧ p.hasDonationMethods = .established ∧
       p.hasBankAccount = .established ∧ p.hasBeneficiary = .established ∧
       p.hasUseOfFunds = .established ∧ p.hasFundraisingCost = .established ∧
       p.hasRemainderHandling = .established) ∧
      (p.filedBeforeLaunchWithRegisteringMca = .established ∨ p.emergencyPostFilingApplies = .established)) ∧
    ((fundraisingPlanCompliance.expected p).2 = .negated ↔
      (p.hasPurpose = .negated ∨ p.hasTimeAndRegion = .negated ∨
       p.hasLeaderAndOffice = .negated ∨ p.hasDonationMethods = .negated ∨
       p.hasBankAccount = .negated ∨ p.hasBeneficiary = .negated ∨
       p.hasUseOfFunds = .negated ∨ p.hasFundraisingCost = .negated ∨
       p.hasRemainderHandling = .negated) ∨
      (p.filedBeforeLaunchWithRegisteringMca = .negated ∧ p.emergencyPostFilingApplies = .negated)) := by
  constructor
  · simp only [fundraisingPlanCompliance, FactStatus.all, FactStatus.and_eq_established_iff,
      factStatus_or_established_iff, and_assoc]
    constructor
    · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, hf⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hf⟩
    · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hf⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, trivial, hf⟩
  · simp [fundraisingPlanCompliance, FactStatus.all, FactStatus.and_eq_negated_iff,
      factStatus_or_negated_iff, or_assoc]

theorem fundraising_plan_complete_iff (p : FundraisingPlanInput) :
    ((fundraisingPlanCompliance.expected p).1 = .established ↔
      p.hasPurpose = .established ∧ p.hasTimeAndRegion = .established ∧
      p.hasLeaderAndOffice = .established ∧ p.hasDonationMethods = .established ∧
      p.hasBankAccount = .established ∧ p.hasBeneficiary = .established ∧
      p.hasUseOfFunds = .established ∧ p.hasFundraisingCost = .established ∧
      p.hasRemainderHandling = .established) ∧
    ((fundraisingPlanCompliance.expected p).1 = .negated ↔
      p.hasPurpose = .negated ∨ p.hasTimeAndRegion = .negated ∨
      p.hasLeaderAndOffice = .negated ∨ p.hasDonationMethods = .negated ∨
      p.hasBankAccount = .negated ∨ p.hasBeneficiary = .negated ∨
      p.hasUseOfFunds = .negated ∨ p.hasFundraisingCost = .negated ∨
      p.hasRemainderHandling = .negated) ∧
    ((fundraisingPlanCompliance.expected p).2 = .established ↔
      (p.hasPurpose = .established ∧ p.hasTimeAndRegion = .established ∧
       p.hasLeaderAndOffice = .established ∧ p.hasDonationMethods = .established ∧
       p.hasBankAccount = .established ∧ p.hasBeneficiary = .established ∧
       p.hasUseOfFunds = .established ∧ p.hasFundraisingCost = .established ∧
       p.hasRemainderHandling = .established) ∧
      (p.filedBeforeLaunchWithRegisteringMca = .established ∨ p.emergencyPostFilingApplies = .established)) ∧
    ((fundraisingPlanCompliance.expected p).2 = .negated ↔
      (p.hasPurpose = .negated ∨ p.hasTimeAndRegion = .negated ∨
       p.hasLeaderAndOffice = .negated ∨ p.hasDonationMethods = .negated ∨
       p.hasBankAccount = .negated ∨ p.hasBeneficiary = .negated ∨
       p.hasUseOfFunds = .negated ∨ p.hasFundraisingCost = .negated ∨
       p.hasRemainderHandling = .negated) ∨
      (p.filedBeforeLaunchWithRegisteringMca = .negated ∧ p.emergencyPostFilingApplies = .negated)) := by
  refine ⟨?_, ?_, (fundraising_plan_iff p).1, (fundraising_plan_iff p).2⟩
  · simp [fundraisingPlanCompliance, FactStatus.all, FactStatus.and_eq_established_iff]
  · simp [fundraisingPlanCompliance, FactStatus.all, FactStatus.and_eq_negated_iff]

/-- 第 25 条公开募捐现场或载体显著位置五项公示义务。 -/
@[legal_model] structure OnSitePublicityInput where
  prominentPosition : FactStatus
  showsOrgName : FactStatus
  showsPublicCert : FactStatus
  showsPlan : FactStatus
  showsContact : FactStatus
  showsQueryMethod : FactStatus

@[legal_model] def onSitePublicityCompliance : LegalModel (OnSitePublicityInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 25 "1",
        "开展公开募捐，应当在募捐活动现场或者募捐活动载体的显著位置，公布募捐组织名称、公开募捐资格证书、募捐方案、联系方式、募捐信息查询方法等。"⟩
     methods := [.literal]
     conclusion := "公开募捐须在现场或载体的显著位置公布五项明列识别与查询信息。"
     scopeNote := "未显著展示或缺失五项之一即不满足第25条。"
     externalFacts := ["展示位置是否显著及五项法定公布内容是否完整。"] },
   fun x => FactStatus.all [x.prominentPosition, x.showsOrgName, x.showsPublicCert,
     x.showsPlan, x.showsContact, x.showsQueryMethod]⟩

theorem onsite_publicity_iff (x : OnSitePublicityInput) :
    (onSitePublicityCompliance.expected x = .established ↔
      x.prominentPosition = .established ∧ x.showsOrgName = .established ∧
      x.showsPublicCert = .established ∧ x.showsPlan = .established ∧
      x.showsContact = .established ∧ x.showsQueryMethod = .established) ∧
    (onSitePublicityCompliance.expected x = .negated ↔
      x.prominentPosition = .negated ∨ x.showsOrgName = .negated ∨
      x.showsPublicCert = .negated ∨ x.showsPlan = .negated ∨
      x.showsContact = .negated ∨ x.showsQueryMethod = .negated) := by
  constructor <;> simp [onSitePublicityCompliance, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 27 条第 2 款：国务院民政部门指定的互联网公开募捐服务平台的三项服务与三项禁止义务（2023 修正新增）。 -/
@[legal_model] structure InternetPlatformDutiesInput where
  designatedByStateCouncilMca : FactStatus
  providesDisplayPaymentQuery : FactStatus
  refusedQualifiedCharityWithoutJustCause : FactStatus
  chargedFeeToCharity : FactStatus
  insertedCommercialAdsOrLinks : FactStatus

@[legal_model] def internetPlatformCompliance :
    LegalModel (InternetPlatformDutiesInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 27 "2",
        "国务院民政部门指定的互联网公开募捐服务平台，提供公开募捐信息展示、捐赠支付、捐赠财产使用情况查询等服务；无正当理由不得拒绝为具有公开募捐资格的慈善组织提供服务，不得向其收费，不得在公开募捐信息页面插入商业广告和商业活动链接。"⟩
     methods := [.literal]
     conclusion := "指定平台须提供展示、支付与使用查询服务，且严格禁止无正当理由拒绝服务、向慈善组织收费或在公开募捐页面插入商业广告及商业活动链接。"
     scopeNote := "违反本款义务按第114条第1款由省级以上民政部门责令改正，逾期由国务院民政部门取消指定。"
     externalFacts := ["指定资质、三项基础服务提供状态、以及三项禁止行为是否发生。"] },
   fun x => FactStatus.all [x.designatedByStateCouncilMca, x.providesDisplayPaymentQuery,
     x.refusedQualifiedCharityWithoutJustCause.not, x.chargedFeeToCharity.not,
     x.insertedCommercialAdsOrLinks.not]⟩

theorem internet_platform_compliance_iff (x : InternetPlatformDutiesInput) :
    (internetPlatformCompliance.expected x = .established ↔
      x.designatedByStateCouncilMca = .established ∧ x.providesDisplayPaymentQuery = .established ∧
      x.refusedQualifiedCharityWithoutJustCause = .negated ∧ x.chargedFeeToCharity = .negated ∧
      x.insertedCommercialAdsOrLinks = .negated) ∧
    (internetPlatformCompliance.expected x = .negated ↔
      x.designatedByStateCouncilMca = .negated ∨ x.providesDisplayPaymentQuery = .negated ∨
      x.refusedQualifiedCharityWithoutJustCause = .established ∨ x.chargedFeeToCharity = .established ∨
      x.insertedCommercialAdsOrLinks = .established) := by
  constructor <;> simp [internetPlatformCompliance, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_not_established_iff, factStatus_not_negated_iff]

/-- 第 28 条媒体、网络服务提供者及电信运营商的双证验证义务。 -/
@[legal_model] def mediaVerificationDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 28 "1",
        "广播、电视、报刊以及网络服务提供者、电信运营商，应当对利用其平台开展公开募捐的慈善组织的登记证书、公开募捐资格证书进行验证。"⟩
     methods := [.literal]
     conclusion := "利用广播、电视、报刊、网络服务或电信运营平台开展公开募捐时，平台方须同时验证登记证书与公开募捐资格证书，缺一不可。"
     scopeNote := "未履行验证义务的处罚见第114条第3款。"
     externalFacts := ["慈善组织利用其平台开展公开募捐、登记证书已验证、公开募捐资格证书已验证。"] },
   fun usedForPublic verifiedRegCert verifiedPublicCert =>
     usedForPublic.and (verifiedRegCert.and verifiedPublicCert)⟩

theorem media_verification_requires_both_certs (r p : FactStatus) :
    (mediaVerificationDuty.expected .established r p = .established ↔
      r = .established ∧ p = .established) ∧
    (mediaVerificationDuty.expected .established r p = .negated ↔
      r = .negated ∨ p = .negated) := by
  constructor <;> simp [mediaVerificationDuty,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem media_verification_complete_iff (u r p : FactStatus) :
    (mediaVerificationDuty.expected u r p = .established ↔
      u = .established ∧ r = .established ∧ p = .established) ∧
    (mediaVerificationDuty.expected u r p = .negated ↔
      u = .negated ∨ r = .negated ∨ p = .negated) := by
  constructor <;> simp [mediaVerificationDuty,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 31–33 条募捐活动诚信、反摊派与禁止假借慈善骗取财产。 -/
@[legal_model] structure FundraisingIntegrityInput where
  protectsRightsAndInformed : FactStatus
  deceivesOrInducesByFabrication : FactStatus
  forcesOrDisguisesApportionment : FactStatus
  obstructsPublicOrderOrLivelihood : FactStatus
  fakeCharityFraud : FactStatus

@[legal_model] structure FundraisingIntegrityVerdict where
  art31Compliant : FactStatus
  art32Compliant : FactStatus
  art33ViolatedFraud : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def fundraisingIntegrityCheck :
    LegalModel (FundraisingIntegrityInput → FundraisingIntegrityVerdict) :=
  ⟨{ source := ⟨.fromFamily family .v2023 31 "1",
        "开展募捐活动，应当尊重和维护募捐对象的合法权益，保障募捐对象的知情权，不得通过虚构事实等方式欺骗、诱导募捐对象实施捐赠。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 32 "1",
         "开展募捐活动，不得摊派或者变相摊派，不得妨碍公共秩序、企业生产经营和居民生活。"⟩,
        .relatedProvision, "第32条禁止摊派与妨碍公共秩序。"⟩,
       ⟨⟨.fromFamily family .v2023 33 "1",
         "禁止任何组织或者个人假借慈善名义或者假冒慈善组织开展募捐活动，骗取财产。"⟩,
        .relatedProvision, "第33条绝对禁止假借慈善骗取财产。"⟩]
     methods := [.literal]
     conclusion := "分别核验第31条知情权与禁欺诈、第32条禁摊派与禁妨碍秩序、以及第33条假借慈善骗取财产行为。"
     scopeNote := "第31–32条违法对应第111条民政处罚，第33条违法对应第113条第2款公安机关查处。"
     externalFacts := ["知情权保障、欺骗诱导、摊派/变相摊派、妨碍秩序及假冒慈善骗财事实。"] },
   fun x =>
     ⟨x.protectsRightsAndInformed.and x.deceivesOrInducesByFabrication.not,
      x.forcesOrDisguisesApportionment.not.and x.obstructsPublicOrderOrLivelihood.not,
      x.fakeCharityFraud⟩⟩

theorem art31_anti_deception_iff (x : FundraisingIntegrityInput) :
    ((fundraisingIntegrityCheck.expected x).art31Compliant = .established ↔
      x.protectsRightsAndInformed = .established ∧ x.deceivesOrInducesByFabrication = .negated) ∧
    ((fundraisingIntegrityCheck.expected x).art31Compliant = .negated ↔
      x.protectsRightsAndInformed = .negated ∨ x.deceivesOrInducesByFabrication = .established) := by
  constructor <;> simp [fundraisingIntegrityCheck,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_not_established_iff, factStatus_not_negated_iff]

theorem art32_anti_apportionment_and_order_iff (x : FundraisingIntegrityInput) :
    ((fundraisingIntegrityCheck.expected x).art32Compliant = .established ↔
      x.forcesOrDisguisesApportionment = .negated ∧ x.obstructsPublicOrderOrLivelihood = .negated) ∧
    ((fundraisingIntegrityCheck.expected x).art32Compliant = .negated ↔
      x.forcesOrDisguisesApportionment = .established ∨ x.obstructsPublicOrderOrLivelihood = .established) := by
  constructor <;> simp [fundraisingIntegrityCheck,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_not_established_iff, factStatus_not_negated_iff]

theorem art33_fake_charity_fraud_iff (x : FundraisingIntegrityInput) :
    ((fundraisingIntegrityCheck.expected x).art33ViolatedFraud = .established ↔
      x.fakeCharityFraud = .established) ∧
    ((fundraisingIntegrityCheck.expected x).art33ViolatedFraud = .negated ↔
      x.fakeCharityFraud = .negated) :=
  ⟨Iff.rfl, Iff.rfl⟩

theorem fundraising_art31_art32_art33_iff (x : FundraisingIntegrityInput) :
    ((fundraisingIntegrityCheck.expected x).art31Compliant = .established ↔
      x.protectsRightsAndInformed = .established ∧ x.deceivesOrInducesByFabrication = .negated) ∧
    ((fundraisingIntegrityCheck.expected x).art31Compliant = .negated ↔
      x.protectsRightsAndInformed = .negated ∨ x.deceivesOrInducesByFabrication = .established) ∧
    ((fundraisingIntegrityCheck.expected x).art32Compliant = .established ↔
      x.forcesOrDisguisesApportionment = .negated ∧ x.obstructsPublicOrderOrLivelihood = .negated) ∧
    ((fundraisingIntegrityCheck.expected x).art32Compliant = .negated ↔
      x.forcesOrDisguisesApportionment = .established ∨ x.obstructsPublicOrderOrLivelihood = .established) ∧
    ((fundraisingIntegrityCheck.expected x).art33ViolatedFraud = .established ↔
      x.fakeCharityFraud = .established) ∧
    ((fundraisingIntegrityCheck.expected x).art33ViolatedFraud = .negated ↔
      x.fakeCharityFraud = .negated) :=
  ⟨(art31_anti_deception_iff x).1, (art31_anti_deception_iff x).2,
   (art32_anti_apportionment_and_order_iff x).1, (art32_anti_apportionment_and_order_iff x).2,
   (art33_fake_charity_fraud_iff x).1, (art33_fake_charity_fraud_iff x).2⟩

/-! ## 第四章 慈善捐赠（第 34–38、39.2、40.2、41.2 地域连接点分歧、42.1、43 条） -/

/-- 第 34 条与第 35 条：慈善捐赠定义及双通道（通过慈善组织或直接向受益人）。 -/
@[legal_model] structure DonationChannelInput where
  statutoryActor : FactStatus
  charitablePurpose : FactStatus
  voluntary : FactStatus
  gratuitous : FactStatus
  viaCharityOrg : FactStatus
  directToBeneficiary : FactStatus

@[legal_model] def donationDefinitionAndChannel :
    LegalModel (DonationChannelInput → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 34 "1",
        "本法所称慈善捐赠，是指自然人、法人和非法人组织基于慈善目的，自愿、无偿赠与财产的活动。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 35 "1",
         "捐赠人可以通过慈善组织捐赠，也可以直接向受益人捐赠。"⟩,
        .relatedProvision, "第35条双渠道捐赠权。"⟩]
     methods := [.literal]
     conclusion := "依次输出是否构成第34条慈善捐赠、以及是否落入第35条任一合法捐赠通道。"
     scopeNote := "直接向受益人捐赠虽属合法，但部分税收/费用免征规则（如第91条）以向慈善组织捐赠为前提。"
     externalFacts := ["捐赠主体、慈善目的、自愿、无偿及实际捐赠路径。"] },
   fun x =>
     let isDonation := FactStatus.all [x.statutoryActor, x.charitablePurpose, x.voluntary, x.gratuitous]
     (isDonation, isDonation.and (x.viaCharityOrg.or x.directToBeneficiary))⟩

theorem art34_donation_voluntary_gratuitous_iff (x : DonationChannelInput) :
    ((donationDefinitionAndChannel.expected x).1 = .established ↔
      x.statutoryActor = .established ∧ x.charitablePurpose = .established ∧
      x.voluntary = .established ∧ x.gratuitous = .established) ∧
    ((donationDefinitionAndChannel.expected x).1 = .negated ↔
      x.statutoryActor = .negated ∨ x.charitablePurpose = .negated ∨
      x.voluntary = .negated ∨ x.gratuitous = .negated) := by
  constructor <;> simp [donationDefinitionAndChannel, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem donation_definition_and_channel_iff (x : DonationChannelInput) :
    ((donationDefinitionAndChannel.expected x).2 = .established ↔
      x.statutoryActor = .established ∧ x.charitablePurpose = .established ∧
      x.voluntary = .established ∧ x.gratuitous = .established ∧
      (x.viaCharityOrg = .established ∨ x.directToBeneficiary = .established)) ∧
    ((donationDefinitionAndChannel.expected x).2 = .negated ↔
      x.statutoryActor = .negated ∨ x.charitablePurpose = .negated ∨
      x.voluntary = .negated ∨ x.gratuitous = .negated ∨
      (x.viaCharityOrg = .negated ∧ x.directToBeneficiary = .negated)) := by
  constructor
  · simp only [donationDefinitionAndChannel, FactStatus.all, FactStatus.and_eq_established_iff,
      factStatus_or_established_iff, and_assoc]
    constructor
    · intro ⟨h1, h2, h3, h4, _, hc⟩; exact ⟨h1, h2, h3, h4, hc⟩
    · intro ⟨h1, h2, h3, h4, hc⟩; exact ⟨h1, h2, h3, h4, trivial, hc⟩
  · simp [donationDefinitionAndChannel, FactStatus.all, FactStatus.and_eq_negated_iff,
      factStatus_or_negated_iff, or_assoc]

/-- 第 36 条六类可捐赠财产、实物标准及企业自有产品责任。 -/
@[legal_model, legal_non_action] inductive DonatedAssetKind where
  | currency
  | physicalGoods
  | realEstate
  | securities
  | equity
  | intellectualProperty
  deriving DecidableEq, Repr

@[legal_model] def donatedAssetKinds : LegalModel (List DonatedAssetKind) :=
  ⟨{ source := ⟨.fromFamily family .v2023 36 "1",
        "捐赠人捐赠的财产应当是其有权处分的合法财产。捐赠财产包括货币、实物、房屋、有价证券、股权、知识产权等有形和无形财产。"⟩
     methods := [.literal]
     conclusion := "列举六类常见有形与无形可捐赠财产，均须为捐赠人有权处分的合法财产。"
     scopeNote := "条文以“等”字保持开放。" },
   [.currency, .physicalGoods, .realEstate, .securities, .equity, .intellectualProperty]⟩

@[legal_model] def donatedAssetKindTerms : LegalModel.EnumerationMapping donatedAssetKinds where
  entries := [
    ("货币", [.currency]),
    ("实物", [.physicalGoods]),
    ("房屋", [.realEstate]),
    ("有价证券", [.securities]),
    ("股权", [.equity]),
    ("知识产权", [.intellectualProperty])]

@[legal_model] structure DonatedPropertyInput where
  kind : DonatedAssetKind
  lawfulAndDisposable : FactStatus
  hasUseValueAndStandards : FactStatus
  isOwnEnterpriseProduct : FactStatus
  productQualityCompliant : FactStatus

@[legal_model] def donatedPropertyCompliance :
    LegalModel (DonatedPropertyInput → FactStatus × FactStatus) :=
  ⟨{ source := donatedAssetKinds.reading.source
     supporting := [
       ⟨⟨.fromFamily family .v2023 36 "2",
         "捐赠人捐赠的实物应当具有使用价值，符合安全、卫生、环保等标准。"⟩,
        .relatedProvision, "第2款实物质量标准。"⟩,
       ⟨⟨.fromFamily family .v2023 36 "3",
         "捐赠人捐赠本企业产品的，应当依法承担产品质量责任和义务。"⟩,
        .relatedProvision, "第3款企业自有产品责任。"⟩]
     methods := [.literal]
     conclusion := "依次输出财产合规性（实物须附加使用价值及安全卫生环保标准）与自有产品责任是否触发并满足。"
     scopeNote := "货币、房屋、证券、股权、知识产权不适用第2款实物标准，但均须为有权处分的合法财产。"
     externalFacts := ["财产类别、权属合法性、实物使用价值与安全卫生环保达标状态、是否本企业产品及质量责任履行情况。"] },
   fun x =>
     let baseOk := match x.kind with
       | .physicalGoods => x.lawfulAndDisposable.and x.hasUseValueAndStandards
       | _ => x.lawfulAndDisposable
     let prodDuty := x.isOwnEnterpriseProduct.and x.productQualityCompliant
     (baseOk, prodDuty)⟩

theorem physical_goods_require_standards (s : FactStatus) :
    (donatedPropertyCompliance.expected ⟨.physicalGoods, .established, s, .negated, .negated⟩).1 = s ∧
    (donatedPropertyCompliance.expected ⟨.currency, .established, s, .negated, .negated⟩).1 = .established := by
  cases s <;> decide

theorem donated_property_complete_iff (x : DonatedPropertyInput) :
    ((donatedPropertyCompliance.expected x).1 = .established ↔
      x.lawfulAndDisposable = .established ∧
      (x.kind = .physicalGoods → x.hasUseValueAndStandards = .established)) ∧
    ((donatedPropertyCompliance.expected x).1 = .negated ↔
      x.lawfulAndDisposable = .negated ∨
      (x.kind = .physicalGoods ∧ x.hasUseValueAndStandards = .negated)) ∧
    ((donatedPropertyCompliance.expected x).2 = .established ↔
      x.isOwnEnterpriseProduct = .established ∧ x.productQualityCompliant = .established) ∧
    ((donatedPropertyCompliance.expected x).2 = .negated ↔
      x.isOwnEnterpriseProduct = .negated ∨ x.productQualityCompliant = .negated) := by
  rcases x with ⟨k, ld, uv, own, pq⟩
  refine ⟨?_, ?_, FactStatus.and_eq_established_iff own pq, FactStatus.and_eq_negated_iff own pq⟩
  · cases k <;> cases ld <;> cases uv <;> simp [donatedPropertyCompliance, FactStatus.and]
  · cases k <;> cases ld <;> cases uv <;> simp [donatedPropertyCompliance, FactStatus.and]

/-- 第 37 条经营性活动公益承诺三步义务（事前协议、事后履约、向社会公开）。 -/
@[legal_model] structure CommercialCharityPledgeInput where
  commercialActivityWithCharityPledge : FactStatus
  signedAgreementBeforeEvent : FactStatus
  performedAfterEvent : FactStatus
  disclosedToPublic : FactStatus

@[legal_model] def commercialCharityPledgeCompliance :
    LegalModel (CommercialCharityPledgeInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 37 "1",
        "自然人、法人和非法人组织开展演出、比赛、销售、拍卖等经营性活动，承诺将全部或者部分所得用于慈善目的的，应当在举办活动前与慈善组织或者其他接受捐赠的人签订捐赠协议，活动结束后按照捐赠协议履行捐赠义务，并将捐赠情况向社会公开。"⟩
     methods := [.literal]
     conclusion := "经营性活动承诺全部或部分所得用于慈善的，须同时履行事前签订捐赠协议、事后按约履行及向社会公开捐赠情况三项义务。"
     scopeNote := "未区分全部所得还是部分所得，只要作出慈善承诺即触发全部三项义务。"
     externalFacts := ["经营性活动公益承诺、事前签协议、事后履行、向社会公开。"] },
   fun x => FactStatus.all [x.commercialActivityWithCharityPledge, x.signedAgreementBeforeEvent,
     x.performedAfterEvent, x.disclosedToPublic]⟩

theorem commercial_pledge_iff (x : CommercialCharityPledgeInput) :
    (commercialCharityPledgeCompliance.expected x = .established ↔
      x.commercialActivityWithCharityPledge = .established ∧
      x.signedAgreementBeforeEvent = .established ∧
      x.performedAfterEvent = .established ∧
      x.disclosedToPublic = .established) ∧
    (commercialCharityPledgeCompliance.expected x = .negated ↔
      x.commercialActivityWithCharityPledge = .negated ∨
      x.signedAgreementBeforeEvent = .negated ∨
      x.performedAfterEvent = .negated ∨
      x.disclosedToPublic = .negated) := by
  constructor <;> simp [commercialCharityPledgeCompliance, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 38 条财政统一监（印）制捐赠票据开具义务与匿名/放弃票据记录义务。 -/
@[legal_model] structure DonationReceiptInput where
  acceptedDonation : FactStatus
  donorAnonymousOrWaived : FactStatus
  issuedFiscalReceiptWithMandatoryFields : FactStatus
  keptProperRecords : FactStatus

@[legal_model] def donationReceiptCompliance : LegalModel (DonationReceiptInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 38 "1",
        "慈善组织接受捐赠，应当向捐赠人开具由财政部门统一监（印）制的捐赠票据。捐赠票据应当载明捐赠人、捐赠财产的种类及数量、慈善组织名称和经办人姓名、票据日期等。捐赠人匿名或者放弃接受捐赠票据的，慈善组织应当做好相关记录。"⟩
     methods := [.literal]
     conclusion := "一般情形须开具财政部门统一监（印）制且要素齐全的捐赠票据；捐赠人匿名或放弃接受票据时，慈善组织转为履行做好相关记录义务。"
     scopeNote := "不依法开具票据的行政责任见第115条。"
     externalFacts := ["接受捐赠、是否匿名或放弃票据、是否开具财政监制要素齐全票据、是否做好相关记录。"] },
   fun x =>
     x.acceptedDonation.and (match x.donorAnonymousOrWaived with
       | .established => x.keptProperRecords
       | .negated => x.issuedFiscalReceiptWithMandatoryFields
       | .undetermined => .undetermined)⟩

theorem receipt_branch_iff (r k : FactStatus) :
    donationReceiptCompliance.expected ⟨.established, .negated, r, k⟩ = r ∧
    donationReceiptCompliance.expected ⟨.established, .established, r, k⟩ = k := by
  cases r <;> cases k <;> decide

theorem donation_receipt_complete_iff (x : DonationReceiptInput) :
    (donationReceiptCompliance.expected x = .established ↔
      x.acceptedDonation = .established ∧
      ((x.donorAnonymousOrWaived = .established ∧ x.keptProperRecords = .established) ∨
       (x.donorAnonymousOrWaived = .negated ∧ x.issuedFiscalReceiptWithMandatoryFields = .established))) ∧
    (donationReceiptCompliance.expected x = .negated ↔
      x.acceptedDonation = .negated ∨
      (x.donorAnonymousOrWaived = .established ∧ x.keptProperRecords = .negated) ∨
      (x.donorAnonymousOrWaived = .negated ∧ x.issuedFiscalReceiptWithMandatoryFields = .negated)) := by
  rcases x with ⟨a, anon, rec, kept⟩
  cases a <;> cases anon <;> cases rec <;> cases kept <;> decide

/-- 第 39 条第 2 款书面捐赠协议六项必备内容。 -/
@[legal_model] structure WrittenAgreementContentInput where
  hasPartiesNames : FactStatus
  hasAssetKind : FactStatus
  hasAssetQuantity : FactStatus
  hasAssetQuality : FactStatus
  hasPurpose : FactStatus
  hasDeliveryTime : FactStatus

@[legal_model] def writtenAgreementContents : LegalModel (WrittenAgreementContentInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 39 "2",
        "书面捐赠协议包括捐赠人和慈善组织名称，捐赠财产的种类、数量、质量、用途、交付时间等内容。"⟩
     methods := [.literal]
     conclusion := "书面捐赠协议须载明双方名称及财产种类、数量、质量、用途、交付时间六项核心条款。"
     scopeNote := "第39条第1款签订义务触发条件已在 Charity.DonationAgreement 建模。"
     externalFacts := ["六项书面协议必备要素是否载明。"] },
   fun w => FactStatus.all [w.hasPartiesNames, w.hasAssetKind, w.hasAssetQuantity,
     w.hasAssetQuality, w.hasPurpose, w.hasDeliveryTime]⟩

theorem written_agreement_contents_iff (w : WrittenAgreementContentInput) :
    (writtenAgreementContents.expected w = .established ↔
      w.hasPartiesNames = .established ∧ w.hasAssetKind = .established ∧
      w.hasAssetQuantity = .established ∧ w.hasAssetQuality = .established ∧
      w.hasPurpose = .established ∧ w.hasDeliveryTime = .established) ∧
    (writtenAgreementContents.expected w = .negated ↔
      w.hasPartiesNames = .negated ∨ w.hasAssetKind = .negated ∨
      w.hasAssetQuantity = .negated ∨ w.hasAssetQuality = .negated ∨
      w.hasPurpose = .negated ∨ w.hasDeliveryTime = .negated) := by
  constructor <;> simp [writtenAgreementContents, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 40 条第 2 款：禁止利用慈善捐赠违规宣传烟草制品或法律禁止宣传的产品和事项。 -/
@[legal_model] def prohibitedDonationPromotion :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 40 "2",
        "任何组织和个人不得利用慈善捐赠违反法律规定宣传烟草制品，不得利用慈善捐赠以任何方式宣传法律禁止宣传的产品和事项。"⟩
     methods := [.literal]
     conclusion := "利用慈善捐赠违规宣传烟草制品，或以任何方式宣传法律禁止宣传的产品和事项，即构成违反第40条第2款。"
     scopeNote := "适用于任何组织和个人，不限于慈善组织或捐赠人。"
     externalFacts := ["是否利用慈善捐赠、是否违规宣传烟草制品、是否宣传法律禁止宣传的产品或事项。"] },
   fun usesCharityDonation promotesTobaccoUnlawfully promotesProhibitedItem =>
     usesCharityDonation.and (promotesTobaccoUnlawfully.or promotesProhibitedItem)⟩

theorem prohibited_promotion_iff (u t p : FactStatus) :
    (prohibitedDonationPromotion.expected u t p = .established ↔
      u = .established ∧ (t = .established ∨ p = .established)) ∧
    (prohibitedDonationPromotion.expected u t p = .negated ↔
      u = .negated ∨ (t = .negated ∧ p = .negated)) := by
  constructor <;> simp only [prohibitedDonationPromotion,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_or_established_iff, factStatus_or_negated_iff]

/-- 复核线索 `2cf832569d27`（第 41 条第 1–2 款）：互联网公开承诺捐赠后经济显著恶化申请免除，
“公开承诺捐赠地”在跨地域互联网场景下缺乏法定连接点优先级，三种合理解释在跨城案件中直接冲突。 -/
@[legal_model] structure InternetHardshipVenueCase where
  donorDomicileRegion : Nat
  charityRegion : Nat
  platformOperatorRegion : Nat
  reportedRegion : Nat
  significantDeterioration : Bool
  disclosedPublicly : Bool

@[legal_model] structure Art41VenueReadings where
  byDonorDomicile : Bool
  byCharityRegion : Bool
  byPlatformRegion : Bool

/-- 第 41 条第 1–2 款“公开承诺捐赠地”并列三种连接点解释模型：
捐赠人住所地（信息发布地）、受赠慈善组织登记地、发布公开承诺的互联网平台运营地。 -/
@[legal_model] def art41VenueReadings : LegalModel (InternetHardshipVenueCase → Art41VenueReadings) :=
  ⟨{ source := ⟨.fromFamily family .v2023 41 "2",
        "捐赠人公开承诺捐赠或者签订书面捐赠协议后经济状况显著恶化，严重影响其生产经营或者家庭生活的，经向公开承诺捐赠地或者书面捐赠协议签订地的县级以上人民政府民政部门报告并向社会公开说明情况后，可以不再履行捐赠义务。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 41 "1.1",
         "（一）捐赠人通过广播、电视、报刊、互联网等媒体公开承诺捐赠的；"⟩,
        .relatedProvision, "第1款第1项明确涵盖互联网媒体公开承诺捐赠。"⟩]
     methods := [.literal, .systematic, .purposive]
     conclusion := "并列刻画互联网公开承诺免除报告地的三种合理解释：捐赠人住所地、受赠慈善组织登记地及互联网平台运营地；三者在跨城情形下互不相容。"
     scopeNote := "仅作多解释对照分支，不代表有权机关已选定任一连接点（复核线索 2cf832569d27）。"
     externalFacts := ["捐赠人住所地、受赠慈善组织所在地、网络平台运营地、实际报告地及显著恶化/公开说明事实。"] },
   fun c =>
     ⟨c.significantDeterioration && c.disclosedPublicly && c.reportedRegion == c.donorDomicileRegion,
      c.significantDeterioration && c.disclosedPublicly && c.reportedRegion == c.charityRegion,
      c.significantDeterioration && c.disclosedPublicly && c.reportedRegion == c.platformOperatorRegion⟩⟩

@[legal_model] structure Art41VenueCandidateSet where
  branches : List (Candidate InternetHardshipVenueCase)

@[legal_model] def art41InternetVenueCandidates :
    LegalModel Art41VenueCandidateSet :=
  ⟨{ source := art41VenueReadings.reading.source
     supporting := art41VenueReadings.reading.supporting
     methods := [.literal, .systematic, .purposive]
     conclusion := "并列登记互联网公开承诺免除报告地的三种合理解释分支（捐赠人住所地、慈善组织登记地、平台运营地）。"
     scopeNote := "三分支均处于 admissibleOpen 状态；现行法条未规定跨城互联网承诺的连接点顺位（复核线索 2cf832569d27）。" },
   ⟨[ { id := "art41-donor-domicile"
        provisionId := "cn_06_024#art41p2"
        methods := [.systematic]
        basis := ⟨.statutoryText, "慈善法第41条第2款（捐赠人住所地读法）", "", some 20240905, none, "按承诺人所在地确定报告地。"⟩
        status := .admissibleOpen
        applies := fun _ => True
        holds := fun c => (art41VenueReadings.expected c).byDonorDomicile = true },
      { id := "art41-charity-region"
        provisionId := "cn_06_024#art41p2"
        methods := [.purposive]
        basis := ⟨.statutoryText, "慈善法第41条第2款（受赠慈善组织登记地读法）", "", some 20240905, none, "按受赠慈善组织登记地确定报告地。"⟩
        status := .admissibleOpen
        applies := fun _ => True
        holds := fun c => (art41VenueReadings.expected c).byCharityRegion = true },
      { id := "art41-platform-region"
        provisionId := "cn_06_024#art41p2"
        methods := [.literal]
        basis := ⟨.statutoryText, "慈善法第41条第2款（互联网平台运营地读法）", "", some 20240905, none, "按网络平台运营地确定报告地。"⟩
        status := .admissibleOpen
        applies := fun _ => True
        holds := fun c => (art41VenueReadings.expected c).byPlatformRegion = true } ]⟩⟩

/-- 全称分歧定理（复核线索 `2cf832569d27`）：当捐赠人住所地 `r₁`、慈善组织登记地 `r₂` 与平台运营地 `r₃`
两两不同（例如北京=1、上海=2、杭州=3）时，无论捐赠人向其中任一地县级以上民政部门报告，
在三分支现行候选集合下均无法达成跨解释一致免除结论（`¬ ConclusionAt ... True`），且任意两分支之间均存在 `DisagreeOn`！ -/
theorem art41_internet_venue_divergence (r₁ r₂ r₃ rep : Nat)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) :
    ¬ ConclusionAt art41InternetVenueCandidates.expected.branches 20250601
        ⟨r₁, r₂, r₃, rep, true, true⟩ True ∧
    DisagreeOn (fun _ : InternetHardshipVenueCase => True)
      (fun c => (art41VenueReadings.expected c).byDonorDomicile = true)
      (fun c => (art41VenueReadings.expected c).byCharityRegion = true) ∧
    DisagreeOn (fun _ : InternetHardshipVenueCase => True)
      (fun c => (art41VenueReadings.expected c).byDonorDomicile = true)
      (fun c => (art41VenueReadings.expected c).byPlatformRegion = true) ∧
    DisagreeOn (fun _ : InternetHardshipVenueCase => True)
      (fun c => (art41VenueReadings.expected c).byCharityRegion = true)
      (fun c => (art41VenueReadings.expected c).byPlatformRegion = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hconc
    have hAll := hconc.2
    have h1 := hAll {
        id := "art41-donor-domicile", provisionId := "cn_06_024#art41p2", methods := [.systematic]
        basis := ⟨.statutoryText, "慈善法第41条第2款（捐赠人住所地读法）", "", some 20240905, none, "按承诺人所在地确定报告地。"⟩
        status := .admissibleOpen, applies := fun _ => True
        holds := fun c => (art41VenueReadings.expected c).byDonorDomicile = true }
      (by simp [art41InternetVenueCandidates])
      (by simp [Candidate.eligibleAt, Candidate.isCurrent, CandidateStatus.inCurrentRuleSet, AuthorityBasis.activeOn])
    have h2 := hAll {
        id := "art41-charity-region", provisionId := "cn_06_024#art41p2", methods := [.purposive]
        basis := ⟨.statutoryText, "慈善法第41条第2款（受赠慈善组织登记地读法）", "", some 20240905, none, "按受赠慈善组织登记地确定报告地。"⟩
        status := .admissibleOpen, applies := fun _ => True
        holds := fun c => (art41VenueReadings.expected c).byCharityRegion = true }
      (by simp [art41InternetVenueCandidates])
      (by simp [Candidate.eligibleAt, Candidate.isCurrent, CandidateStatus.inCurrentRuleSet, AuthorityBasis.activeOn])
    have hrep1 : rep = r₁ := by
      have := h1.mpr trivial
      simp [art41VenueReadings] at this
      exact this
    have hrep2 : rep = r₂ := by
      have := h2.mpr trivial
      simp [art41VenueReadings] at this
      exact this
    exact h12 (hrep1.symm.trans hrep2)
  · refine ⟨⟨r₁, r₂, r₃, r₁, true, true⟩, trivial, Or.inl ⟨?_, ?_⟩⟩
    · simp [art41VenueReadings]
    · simp [art41VenueReadings, h12]
  · refine ⟨⟨r₁, r₂, r₃, r₁, true, true⟩, trivial, Or.inl ⟨?_, ?_⟩⟩
    · simp [art41VenueReadings]
    · simp [art41VenueReadings, h13]
  · refine ⟨⟨r₁, r₂, r₃, r₂, true, true⟩, trivial, Or.inl ⟨?_, ?_⟩⟩
    · simp [art41VenueReadings]
    · simp [art41VenueReadings, h23]

/-- 第 42 条第 1 款捐赠人查询复制权与慈善组织主动反馈义务。 -/
@[legal_model] def donorInfoRightAndFeedback :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 42 "1",
        "捐赠人有权查询、复制其捐赠财产管理使用的有关资料，慈善组织应当及时主动向捐赠人反馈有关情况。"⟩
     methods := [.literal]
     conclusion := "捐赠人对其捐赠财产管理使用资料享有查询复制权，且慈善组织负有及时主动反馈义务（不以捐赠人先申请为前提）。"
     scopeNote := "第42条第2款滥用救济已在 Charity.DonationAgreement 建模；未及时主动反馈的处罚见第115条。"
     externalFacts := ["是否存在有效捐赠关系、慈善组织是否允许查询复制、是否及时主动反馈。"] },
   fun isDonor allowsQueryCopy proactivelyFeedback =>
     (isDonor.and allowsQueryCopy, isDonor.and proactivelyFeedback)⟩

theorem donor_feedback_independent_of_query (q f : FactStatus) :
    donorInfoRightAndFeedback.expected .established q f = (q, f) := by
  cases q <;> cases f <;> decide

/-- 第 43 条国有企业慈善捐赠的国资批准与备案程序。 -/
@[legal_model] structure SoeDonationInput where
  isSoe : FactStatus
  compliesWithStateAssetRules : FactStatus
  approved : FactStatus
  filed : FactStatus

@[legal_model] def soeDonationCompliance : LegalModel (SoeDonationInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 43 "1",
        "国有企业实施慈善捐赠应当遵守有关国有资产管理的规定，履行批准和备案程序。"⟩
     methods := [.literal]
     conclusion := "国有企业实施慈善捐赠须同时遵守国有资产管理规定并履行批准与备案两道程序。"
     scopeNote := "非国有企业不触发本条特别国资审批程序。"
     externalFacts := ["是否国有企业、是否遵守国资管理规定、是否完成批准、是否完成备案。"] },
   fun x =>
     match x.isSoe with
     | .negated => .established
     | .undetermined => .undetermined
     | .established => FactStatus.all [x.compliesWithStateAssetRules, x.approved, x.filed]⟩

theorem soe_donation_iff (x : SoeDonationInput) :
    (soeDonationCompliance.expected x = .established ↔
      x.isSoe = .negated ∨
      (x.isSoe = .established ∧ x.compliesWithStateAssetRules = .established ∧
       x.approved = .established ∧ x.filed = .established)) ∧
    (soeDonationCompliance.expected x = .negated ↔
      x.isSoe = .established ∧
      (x.compliesWithStateAssetRules = .negated ∨ x.approved = .negated ∨ x.filed = .negated)) := by
  rcases x with ⟨s, c, a, f⟩
  cases s <;> cases c <;> cases a <;> cases f <;> decide

-- 纯内核回归验证
example : (territorialPublicFundraising.expected ⟨.publicDonationBox, .negated, .established, .negated⟩).territorialRuleSatisfied = .negated ∧
    (territorialPublicFundraising.expected ⟨.publicDonationBox, .negated, .established, .established⟩).territorialRuleSatisfied = .established ∧
    (art41VenueReadings.expected ⟨1, 2, 3, 1, true, true⟩).byDonorDomicile = true ∧
    (art41VenueReadings.expected ⟨1, 2, 3, 1, true, true⟩).byCharityRegion = false := by decide

end CnLaw.Semantics.Social.CharityLaw.FundraisingAndDonations
