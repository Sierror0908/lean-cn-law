import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Social.Charity.Fundraising

/-!
# 《中华人民共和国慈善法》信息公开全章语义模型

法源：`cn_06_024`（2023-12-29 修正，2024-09-05 施行），复用
`CnLaw.Semantics.CharityFundraising.family`，完整覆盖第九章信息公开（第 75–82 条），
并结合配套部门规章《慈善组织信息公开办法》（民政部令第 61 号，2018-09-01 施行）第 12–13 条
与 `CnLaw.Kernel.TimePeriod` 公历月计算内核对第 79 条六个月/三个月期间作精确建模。

核心建模与证明亮点：
1. **统一慈善信息平台四款体制与政府九项法定公开清单**（第 75–76 条）：
   精确枚举政府应当公开的九类慈善信息并绑定 `EnumerationMapping`；
2. **真实完整及时标准与公募组织财务报告强制审计区分**（第 77–78 条）：
   证成仅具有公开募捐资格的慈善组织负有第 78 条第 2 款财务会计报告须经审计的法定义务，
   不具公募资格的慈善组织仍须公开年报但本款不强加审计要件；
3. **第 79 条六个月与三个月精确公历计算（零固定 90/180 日近似）及配套规章对照**：
   - 借助 `CnLaw.TimePeriod.computePeriodEnd` 计算精确六个月与三个月公历届满日；
   - 证成 2025-01-01 至 2025-07-01 跨度达 181 天仍恰满六个公历月而“未超过六个月”（证明固定
     180 天近似会系统性误判第 79 条阶段公开触发点），2025-07-02（182 天）方严格超过六个月；
   - 通过 `CnLaw.Kernel.Interpretation` 并列对比第 79 条第 2 款句内条件字面读法与
     《慈善组织信息公开办法》第 12–13 条（所有公开募捐/慈善项目结束后三个月内均须全面公开），
     证成在短于六个月的募捐活动上两读法存在 `DisagreeOn` 且配套规章已作出明确细化；
4. **定向募捐告知、受益人标准告知与第 82 条强制保密红线**（第 80–82 条）：
   证成涉及国家秘密、商业秘密、个人隐私或捐赠人/信托委托人不同意公开的姓名/住所/通讯方式时，
   第 82 条强制禁公开规则绝对排除一般公开义务。
-/

namespace CnLaw.Semantics.Social.CharityLaw.InformationDisclosure

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation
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

/-! ## 第 75–78 条：统一平台、政府九项公开与慈善组织年报审计 -/

/-- 第 75 条全国统一慈善信息平台四款职责。 -/
@[legal_model] structure UnifiedPlatformInput where
  stateCouncilMcaProvidesFreePlatform : FactStatus
  countyPlusMcaDisclosesTimelyOnPlatform : FactStatus
  orgOrTrusteePublishesOnPlatform : FactStatus
  orgOrTrusteeEnsuresTruthfulness : FactStatus

@[legal_model] def unifiedPlatformArchitecture :
    LegalModel (UnifiedPlatformInput → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 75 "4",
        "慈善组织和慈善信托的受托人应当在本条第二款规定的平台发布慈善信息，并对信息的真实性负责。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 75 "1", "国家建立健全慈善信息统计和发布制度。"⟩,
        .relatedProvision, "第1款信息统计和发布制度。"⟩,
       ⟨⟨.fromFamily family .v2023 75 "2",
         "国务院民政部门建立健全统一的慈善信息平台，免费提供慈善信息发布服务。"⟩,
        .relatedProvision, "第2款国务院民政部门免费统一平台。"⟩,
       ⟨⟨.fromFamily family .v2023 75 "3",
         "县级以上人民政府民政部门应当在前款规定的平台及时向社会公开慈善信息。"⟩,
        .relatedProvision, "第3款县级以上民政部门统一平台公开义务。"⟩]
     methods := [.literal]
     conclusion := "依次核验政府端统一平台建设与及时公开义务、以及慈善组织/慈善信托受托人端在统一平台发布并对真实性负责的双重要件。"
     scopeNote := "仅在自有官网发布而未在国务院民政部门统一平台发布的，不满足第75条第4款。"
     externalFacts := ["统一免费平台运行状态、县级以上民政部门及时公开、组织/受托人平台发布与信息真实性。"] },
   fun x =>
     (x.stateCouncilMcaProvidesFreePlatform.and x.countyPlusMcaDisclosesTimelyOnPlatform,
      x.orgOrTrusteePublishesOnPlatform.and x.orgOrTrusteeEnsuresTruthfulness)⟩

theorem unified_platform_duties_iff (x : UnifiedPlatformInput) :
    ((unifiedPlatformArchitecture.expected x).1 = .established ↔
      x.stateCouncilMcaProvidesFreePlatform = .established ∧
      x.countyPlusMcaDisclosesTimelyOnPlatform = .established) ∧
    ((unifiedPlatformArchitecture.expected x).1 = .negated ↔
      x.stateCouncilMcaProvidesFreePlatform = .negated ∨
      x.countyPlusMcaDisclosesTimelyOnPlatform = .negated) ∧
    ((unifiedPlatformArchitecture.expected x).2 = .established ↔
      x.orgOrTrusteePublishesOnPlatform = .established ∧
      x.orgOrTrusteeEnsuresTruthfulness = .established) ∧
    ((unifiedPlatformArchitecture.expected x).2 = .negated ↔
      x.orgOrTrusteePublishesOnPlatform = .negated ∨
      x.orgOrTrusteeEnsuresTruthfulness = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _,
   FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _⟩

/-- 第 76 条县级以上人民政府民政部门和其他有关部门应当及时公开的九项慈善信息。 -/
@[legal_model, legal_non_action] inductive GovDisclosureItem where
  | orgRegistration
  | trustFiling
  | publicFundraisingOrgList
  | taxReceiptQualifiedOrgList
  | taxAndSubsidyPromotionMeasures
  | govServicePurchaseInfo
  | inspectionAndEvaluationResults
  | commendationAndPenaltyResults
  | otherStatutoryInfo
  deriving DecidableEq, Repr

@[legal_model] def govDisclosureItems : LegalModel (List GovDisclosureItem) :=
  ⟨{ source := ⟨.fromFamily family .v2023 76 "1",
        "县级以上人民政府民政部门和其他有关部门应当及时向社会公开下列慈善信息："⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 76 "1.1", "（一）慈善组织登记事项；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨.fromFamily family .v2023 76 "1.2", "（二）慈善信托备案事项；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨.fromFamily family .v2023 76 "1.3", "（三）具有公开募捐资格的慈善组织名单；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨.fromFamily family .v2023 76 "1.4", "（四）具有出具公益性捐赠税前扣除票据资格的慈善组织名单；"⟩, .relatedProvision, "第4项。"⟩,
       ⟨⟨.fromFamily family .v2023 76 "1.5", "（五）对慈善活动的税收优惠、资助补贴等促进措施；"⟩, .relatedProvision, "第5项。"⟩,
       ⟨⟨.fromFamily family .v2023 76 "1.6", "（六）向慈善组织购买服务的信息；"⟩, .relatedProvision, "第6项。"⟩,
       ⟨⟨.fromFamily family .v2023 76 "1.7", "（七）对慈善组织、慈善信托开展检查、评估的结果；"⟩, .relatedProvision, "第7项。"⟩,
       ⟨⟨.fromFamily family .v2023 76 "1.8", "（八）对慈善组织和其他组织以及个人的表彰、处罚结果；"⟩, .relatedProvision, "第8项。"⟩,
       ⟨⟨.fromFamily family .v2023 76 "1.9", "（九）法律法规规定应当公开的其他信息。"⟩, .relatedProvision, "第9项。"⟩]
     methods := [.literal]
     conclusion := "县级以上民政部门和其他有关部门须及时公开九类慈善信息，第九项保留其他法律法规公开项。"
     scopeNote := "未依法履行政府信息公开义务对应第120条第（一）项追责。" },
   [.orgRegistration, .trustFiling, .publicFundraisingOrgList, .taxReceiptQualifiedOrgList,
    .taxAndSubsidyPromotionMeasures, .govServicePurchaseInfo, .inspectionAndEvaluationResults,
    .commendationAndPenaltyResults, .otherStatutoryInfo]⟩

@[legal_model] def govDisclosureItemTerms : LegalModel.EnumerationMapping govDisclosureItems where
  entries := [
    ("慈善组织登记事项", [.orgRegistration]),
    ("慈善信托备案事项", [.trustFiling]),
    ("具有公开募捐资格的慈善组织名单", [.publicFundraisingOrgList]),
    ("具有出具公益性捐赠税前扣除票据资格的慈善组织名单", [.taxReceiptQualifiedOrgList]),
    ("对慈善活动的税收优惠、资助补贴等促进措施", [.taxAndSubsidyPromotionMeasures]),
    ("向慈善组织购买服务的信息", [.govServicePurchaseInfo]),
    ("对慈善组织、慈善信托开展检查、评估的结果", [.inspectionAndEvaluationResults]),
    ("对慈善组织和其他组织以及个人的表彰、处罚结果", [.commendationAndPenaltyResults]),
    ("法律法规规定应当公开的其他信息", [.otherStatutoryInfo])]

@[legal_model] def govDisclosureCompliance :
    LegalModel ((GovDisclosureItem → FactStatus) → FactStatus) :=
  ⟨{ source := govDisclosureItems.reading.source
     supporting := govDisclosureItems.reading.supporting
     methods := [.literal]
     conclusion := "九类法定政府公开事项全部及时公开方满足第76条整体要求。"
     scopeNote := "各部门按自身职责分工分别公开对应事项。"
     externalFacts := ["九类政府慈善信息各自的及时公开状态。"] },
   fun itemDisclosed => FactStatus.all (govDisclosureItems.expected.map itemDisclosed)⟩

theorem gov_disclosure_all_nine_iff (f : GovDisclosureItem → FactStatus) :
    (govDisclosureCompliance.expected f = .established ↔
      ∀ item : GovDisclosureItem, f item = .established) ∧
    (govDisclosureCompliance.expected f = .negated ↔
      ∃ item : GovDisclosureItem, f item = .negated) := by
  constructor
  · unfold govDisclosureCompliance
    rw [FactStatus.all_eq_established_iff]
    constructor
    · intro h item
      exact h (f item) (List.mem_map.mpr ⟨item, by cases item <;> decide, rfl⟩)
    · intro h x hx
      obtain ⟨item, _, rfl⟩ := List.mem_map.mp hx
      exact h item
  · unfold govDisclosureCompliance
    rw [FactStatus.all_eq_negated_iff]
    constructor
    · intro ⟨x, hx, hneg⟩
      obtain ⟨item, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨item, hneg⟩
    · intro ⟨item, hneg⟩
      exact ⟨f item, List.mem_map.mpr ⟨item, by cases item <;> decide, rfl⟩, hneg⟩

/-- 第 77 条慈善组织和慈善信托受托人信息公开三要素（真实、完整、及时）。 -/
@[legal_model] def disclosureQualityStandard :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 77 "1",
        "慈善组织、慈善信托的受托人应当依法履行信息公开义务。信息公开应当真实、完整、及时。"⟩
     methods := [.literal]
     conclusion := "信息公开须同时满足真实、完整、及时三项质量标准。"
     scopeNote := "第82条涉密及不同意公开信息优先排除一般公开义务。"
     externalFacts := ["公开信息是否真实、是否完整、是否及时。"] },
   fun truthful complete timely => FactStatus.all [truthful, complete, timely]⟩

theorem disclosure_quality_iff (tr co ti : FactStatus) :
    (disclosureQualityStandard.expected tr co ti = .established ↔
      tr = .established ∧ co = .established ∧ ti = .established) ∧
    (disclosureQualityStandard.expected tr co ti = .negated ↔
      tr = .negated ∨ co = .negated ∨ ti = .negated) := by
  constructor <;> simp [disclosureQualityStandard, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 78 条慈善组织基础信息、重大变更及年度报告公开（公募组织财报强制审计）。 -/
@[legal_model] structure OrgAnnualDisclosureInput where
  disclosedCharterAndMembersAndMcaRequired : FactStatus
  hadMaterialChange : FactStatus
  timelyDisclosedMaterialChange : FactStatus
  disclosedAnnualWorkAndFinancialReports : FactStatus
  hasPublicFundraisingQualification : FactStatus
  financialReportAudited : FactStatus

@[legal_model] def orgAnnualDisclosureCompliance :
    LegalModel (OrgAnnualDisclosureInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 78 "2",
        "慈善组织应当每年向社会公开其年度工作报告和财务会计报告。具有公开募捐资格的慈善组织的财务会计报告须经审计。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 78 "1",
         "慈善组织应当向社会公开组织章程和决策、执行、监督机构成员信息以及国务院民政部门要求公开的其他信息。上述信息有重大变更的，慈善组织应当及时向社会公开。"⟩,
        .relatedProvision, "第1款组织基础信息及重大变更公开义务。"⟩]
     methods := [.literal]
     conclusion := "所有慈善组织均须公开章程、机构成员、重大变更及年度双报告；但财务会计报告强制审计仅针对具有公开募捐资格的慈善组织。"
     scopeNote := "不具公募资格的慈善组织无需因第78条第2款强制审计，但仍受其他登记审计规章约束时另核。"
     externalFacts := ["基础信息公开、是否发生重大变更及及时公开、年报公开、是否具有公募资格及财报是否经审计。"] },
   fun x =>
     let changeOk := match x.hadMaterialChange with
       | .negated => .established
       | .undetermined => .undetermined
       | .established => x.timelyDisclosedMaterialChange
     let auditOk := match x.hasPublicFundraisingQualification with
       | .negated => .established
       | .undetermined => .undetermined
       | .established => x.financialReportAudited
     FactStatus.all [x.disclosedCharterAndMembersAndMcaRequired, changeOk,
       x.disclosedAnnualWorkAndFinancialReports, auditOk]⟩

theorem art78_audit_only_for_public_fundraising_charities (aud : FactStatus) :
    orgAnnualDisclosureCompliance.expected ⟨.established, .negated, .negated, .established, .established, aud⟩ = aud ∧
    orgAnnualDisclosureCompliance.expected ⟨.established, .negated, .negated, .established, .negated, aud⟩ = .established := by
  cases aud <;> decide

theorem art78_org_annual_disclosure_complete_iff (x : OrgAnnualDisclosureInput) :
    (orgAnnualDisclosureCompliance.expected x = .established ↔
      x.disclosedCharterAndMembersAndMcaRequired = .established ∧
      (x.hadMaterialChange = .negated ∨
       (x.hadMaterialChange = .established ∧ x.timelyDisclosedMaterialChange = .established)) ∧
      x.disclosedAnnualWorkAndFinancialReports = .established ∧
      (x.hasPublicFundraisingQualification = .negated ∨
       (x.hasPublicFundraisingQualification = .established ∧ x.financialReportAudited = .established))) ∧
    (orgAnnualDisclosureCompliance.expected x = .negated ↔
      x.disclosedCharterAndMembersAndMcaRequired = .negated ∨
      (x.hadMaterialChange = .established ∧ x.timelyDisclosedMaterialChange = .negated) ∨
      x.disclosedAnnualWorkAndFinancialReports = .negated ∨
      (x.hasPublicFundraisingQualification = .established ∧ x.financialReportAudited = .negated)) := by
  rcases x with ⟨dc, hm, tm, da, pub, aud⟩
  cases dc <;> cases hm <;> cases tm <;> cases da <;> cases pub <;> cases aud <;> decide

/-! ## 第 79 条：公募与项目周期六个月/三个月精确公历规则及配套规章对照 -/

@[legal_auxiliary "判断活动起止公历日期是否严格超过六个公历月（无效日期或时间倒挂返回 none）"]
private def exceedsSixCalendarMonths (startDay endDay : Ymd) : Option Bool :=
  if !startDay.valid || !endDay.valid || endDay.lt startDay then none
  else match computePeriodEnd startDay (.months 6) .excludeStartDay .noRollover (fun _ => .unknown) with
    | .unknown _ => none
    | .determined sixMonthEnd => some (sixMonthEnd.lt endDay)

@[legal_auxiliary "判断公开日期是否落在基准日起三个公历月内（含届满日，无效或倒挂返回 none）"]
private def withinThreeCalendarMonths (baseDay actDay : Ymd) : Option Bool :=
  if !baseDay.valid || !actDay.valid || actDay.lt baseDay then none
  else match computePeriodEnd baseDay (.months 3) .excludeStartDay .noRollover (fun _ => .unknown) with
    | .unknown _ => none
    | .determined threeMonthEnd => some (actDay.le threeMonthEnd)

@[legal_model] structure Art79DisclosureCase where
  startDay : Ymd
  endDay : Ymd
  lastInterimDisclosureDay : Option Ymd
  finalFullDisclosureDay : Option Ymd

@[legal_model] structure Art79CheckResult where
  exceedsSixMonths : Bool
  interimPeriodicRequired : Bool
  finalDisclosureWithinThreeMonths : Option Bool
  deriving DecidableEq, Repr

/-- 第 79 条第 2–3 款精确公历周期评估（含阶段公开 3 个月与结束后 3 个月全面公开边界）。 -/
@[legal_model] def art79CalendarDisclosure :
    LegalModel (Art79DisclosureCase → Option Art79CheckResult) :=
  ⟨{ source := ⟨.fromFamily family .v2023 79 "2",
        "公开募捐周期超过六个月的，至少每三个月公开一次募捐情况，公开募捐活动结束后三个月内应当全面、详细公开募捐情况。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 79 "1",
         "具有公开募捐资格的慈善组织应当定期向社会公开其募捐情况和慈善项目实施情况。"⟩,
        .relatedProvision, "第1款定期公开总要求。"⟩,
       ⟨⟨.fromFamily family .v2023 79 "3",
         "慈善项目实施周期超过六个月的，至少每三个月公开一次项目实施情况，项目结束后三个月内应当全面、详细公开项目实施情况和募得款物使用情况。"⟩,
        .relatedProvision, "第3款慈善项目同构的六个月/三个月公开规则。"⟩]
     methods := [.literal, .systematic]
     conclusion := "使用 TimePeriod.computePeriodEnd 精确计算六个月和三个月公历界点：仅当结束日严格晚于起算日加六个公历月时触发每三个月一次阶段公开义务；结束后全面公开须落入结束日起三个公历月内。"
     scopeNote := "杜绝 180 日与 90 日固定天数近似；对于不超过六个月的短期活动是否同样负有结束后三个月内全面公开义务，见下文配套规章多解释对照。"
     assumptions := ["六个月与三个月均按公历对应日（月底无对应日则顺缩至月末最后一日）计算。"]
     externalFacts := ["募捐或项目起止公历日期、最近阶段公开日及结束后全面公开日。"] },
   fun c =>
     match exceedsSixCalendarMonths c.startDay c.endDay with
     | none => none
     | some over6 =>
       let finalOk := match c.finalFullDisclosureDay with
         | none => none
         | some fd => withinThreeCalendarMonths c.endDay fd
       some ⟨over6, over6, finalOk⟩⟩

@[legal_model] structure Art79PostEndReadings where
  literalScoped : Option Bool
  companionRule : Option Bool

/-- 第 79 条第 2–3 款活动结束后三个月内全面公开的并列口径对照：
字面单句作用域读法（逗号统领仅覆盖超过六个月的活动）vs 现行《慈善组织信息公开办法》第 12–13 条配套规章读法（无论周期长短均须三个月内全面公开）。 -/
@[legal_model] def art79PostEndReadings : LegalModel (Art79DisclosureCase → Art79PostEndReadings) :=
  ⟨{ source := art79CalendarDisclosure.reading.source
     supporting := [
       ⟨⟨⟨.pending "mca_order_61" "慈善组织信息公开办法", "2018-08-06", 12, "1"⟩,
         "具有公开募捐资格的慈善组织开展公开募捐活动，应当在公开募捐活动结束后三个月内在统一信息平台公开下列信息："⟩,
        .companionNorm, "《慈善组织信息公开办法》第12条明确所有公开募捐活动结束后三个月内均须公开，不受是否超过六个月限制。"⟩,
       ⟨⟨⟨.pending "mca_order_61" "慈善组织信息公开办法", "2018-08-06", 13, "1"⟩,
         "具有公开募捐资格的慈善组织，应当在慈善项目终止后三个月内，在统一信息平台向社会公开慈善项目实施情况"⟩,
        .companionNorm, "《慈善组织信息公开办法》第13条对慈善项目作同样明确。"⟩]
     methods := [.literal, .systematic]
     conclusion := "并列对比单句逗号作用域字面读法与现行《慈善组织信息公开办法》第12–13条配套规章读法：配套规章已明确无论周期长短，活动或项目结束后三个月内均须全面公开。"
     scopeNote := "提示：该办法第22条所引“《慈善法》第九十九条”系2016版旧条号，对应2023修正版第110条。" },
   fun c =>
     match art79CalendarDisclosure.expected c with
     | none => ⟨none, none⟩
     | some r =>
       ⟨if !r.exceedsSixMonths then some true else r.finalDisclosureWithinThreeMonths,
        r.finalDisclosureWithinThreeMonths⟩⟩

/-- 精确公历边界与配套规章对照定理：
1. 2025-01-01 至 2025-07-01 历时 181 天仍恰满六个公历月（`exceedsSixMonths = false`），
   2025-07-02（182 天）方严格超过六个月（证成 180 天近似会误触发阶段公开）；
2. 对持续 3 个月且结束后第 4 个月才公开的募捐活动，单句字面作用域读法与现行《慈善组织信息公开办法》
   读法构成 `DisagreeOn`（配套规章已填补第 79 条逗号作用域歧义）。 -/
theorem art79_calendar_six_months_and_companion_resolution :
    (art79CalendarDisclosure.expected ⟨⟨2025, 1, 1⟩, ⟨2025, 7, 1⟩, none, some ⟨2025, 10, 1⟩⟩ =
      some ⟨false, false, some true⟩) ∧
    (Ymd.toOrdinal ⟨2025, 7, 1⟩ - Ymd.toOrdinal ⟨2025, 1, 1⟩ = 181) ∧
    (art79CalendarDisclosure.expected ⟨⟨2025, 1, 1⟩, ⟨2025, 7, 2⟩, none, some ⟨2025, 10, 3⟩⟩ =
      some ⟨true, true, some false⟩) ∧
    DisagreeOn (fun c : Art79DisclosureCase => c.startDay.valid = true ∧ c.endDay.valid = true)
      (fun c => (art79PostEndReadings.expected c).literalScoped = some true)
      (fun c => (art79PostEndReadings.expected c).companionRule = some true) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  refine ⟨⟨⟨2025, 1, 1⟩, ⟨2025, 4, 1⟩, none, some ⟨2025, 8, 1⟩⟩, ⟨by decide, by decide⟩, ?_⟩
  left
  exact ⟨by decide, by decide⟩

/-! ## 第 80–82 条：定向募捐告知、受益人标准告知与强制保密优先规则 -/

/-- 第 80 条定向募捐向捐赠人的及时告知义务。 -/
@[legal_model] def targetedFundraisingDonorNotice :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 80 "1",
        "慈善组织开展定向募捐的，应当及时向捐赠人告知募捐情况、募得款物的管理使用情况。"⟩
     methods := [.literal]
     conclusion := "开展定向募捐时，慈善组织须及时向捐赠人同时告知募捐情况及募得款物管理使用情况（不同于向社会公众公开）。"
     scopeNote := "仅在开展定向募捐时触发。"
     externalFacts := ["是否开展定向募捐、是否及时告知捐赠人募捐情况及款物管理使用情况。"] },
   fun isTargeted informedFundraising informedAssetUse =>
     match isTargeted with
     | .negated => .established
     | .undetermined => .undetermined
     | .established => informedFundraising.and informedAssetUse⟩

theorem art80_targeted_notice_iff (f u : FactStatus) :
    (targetedFundraisingDonorNotice.expected .established f u = .established ↔
      f = .established ∧ u = .established) ∧
    (targetedFundraisingDonorNotice.expected .established f u = .negated ↔
      f = .negated ∨ u = .negated) :=
  ⟨FactStatus.and_eq_established_iff f u, FactStatus.and_eq_negated_iff f u⟩

theorem art80_targeted_notice_complete_iff (t f u : FactStatus) :
    (targetedFundraisingDonorNotice.expected t f u = .established ↔
      t = .negated ∨ (t = .established ∧ f = .established ∧ u = .established)) ∧
    (targetedFundraisingDonorNotice.expected t f u = .negated ↔
      t = .established ∧ (f = .negated ∨ u = .negated)) := by
  cases t <;> cases f <;> cases u <;> decide

/-- 第 81 条慈善组织及慈善信托受托人向受益人的三项告知义务。 -/
@[legal_model] def beneficiaryStandardsNotice :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 81 "1",
        "慈善组织、慈善信托的受托人应当向受益人告知其资助标准、工作流程和工作规范等信息。"⟩
     methods := [.literal]
     conclusion := "慈善组织与慈善信托受托人均须向受益人完整告知资助标准、工作流程及工作规范三类信息。"
     scopeNote := "同时适用于慈善组织与慈善信托受托人。"
     externalFacts := ["资助标准、工作流程与工作规范是否已向受益人告知。"] },
   fun standards workflow norms => FactStatus.all [standards, workflow, norms]⟩

theorem art81_beneficiary_notice_iff (s w n : FactStatus) :
    (beneficiaryStandardsNotice.expected s w n = .established ↔
      s = .established ∧ w = .established ∧ n = .established) ∧
    (beneficiaryStandardsNotice.expected s w n = .negated ↔
      s = .negated ∨ w = .negated ∨ n = .negated) := by
  constructor <;> simp [beneficiaryStandardsNotice, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 82 条强制不得公开的信息红线（绝对优先于一般信息公开义务）。 -/
@[legal_model] structure ConfidentialityCheckInput where
  generalDisclosureTriggered : FactStatus
  involvesStateSecret : FactStatus
  involvesTradeSecret : FactStatus
  involvesPersonalPrivacy : FactStatus
  donorWithheldIdentityOrContactConsent : FactStatus
  settlorWithheldIdentityOrContactConsent : FactStatus

@[legal_model] structure ConfidentialityOutcome where
  prohibitedToDisclose : FactStatus
  permittedToDisclose : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def mandatoryConfidentialityBan :
    LegalModel (ConfidentialityCheckInput → ConfidentialityOutcome) :=
  ⟨{ source := ⟨.fromFamily family .v2023 82 "1",
        "涉及国家秘密、商业秘密、个人隐私的信息以及捐赠人、慈善信托的委托人不同意公开的姓名、名称、住所、通讯方式等信息，不得公开。"⟩
     methods := [.literal, .systematic]
     conclusion := "凡涉及国家秘密、商业秘密、个人隐私，或捐赠人/慈善信托委托人不同意公开的姓名、名称、住所、通讯方式之一，绝对禁止公开，直接阻断一般公开许可。"
     scopeNote := "违反本条泄露个人隐私或不同意公开信息对应第110条第1款第（九）项；泄露国家秘密、商业秘密对应第110条第2款。"
     externalFacts := ["是否触及国家秘密、商业秘密、个人隐私或捐赠人/委托人不同意公开的识别联系信息。"] },
   fun x =>
     let barred := x.involvesStateSecret.or (x.involvesTradeSecret.or
       (x.involvesPersonalPrivacy.or (x.donorWithheldIdentityOrContactConsent.or
         x.settlorWithheldIdentityOrContactConsent)))
     ⟨barred, x.generalDisclosureTriggered.and barred.not⟩⟩

/-- 第 82 条保密红线优先定理：只要命中任一法定保密情形，即使一般公开义务成立，亦绝对禁止公开（`permittedToDisclose = .negated`）。 -/
theorem art82_confidentiality_overrides_general_disclosure (x : ConfidentialityCheckInput) :
    ((mandatoryConfidentialityBan.expected x).prohibitedToDisclose = .established ↔
      x.involvesStateSecret = .established ∨ x.involvesTradeSecret = .established ∨
      x.involvesPersonalPrivacy = .established ∨ x.donorWithheldIdentityOrContactConsent = .established ∨
      x.settlorWithheldIdentityOrContactConsent = .established) ∧
    ((mandatoryConfidentialityBan.expected x).prohibitedToDisclose = .negated ↔
      x.involvesStateSecret = .negated ∧ x.involvesTradeSecret = .negated ∧
      x.involvesPersonalPrivacy = .negated ∧ x.donorWithheldIdentityOrContactConsent = .negated ∧
      x.settlorWithheldIdentityOrContactConsent = .negated) ∧
    ((mandatoryConfidentialityBan.expected x).permittedToDisclose = .established ↔
      x.generalDisclosureTriggered = .established ∧
      x.involvesStateSecret = .negated ∧ x.involvesTradeSecret = .negated ∧
      x.involvesPersonalPrivacy = .negated ∧ x.donorWithheldIdentityOrContactConsent = .negated ∧
      x.settlorWithheldIdentityOrContactConsent = .negated) ∧
    ((mandatoryConfidentialityBan.expected x).permittedToDisclose = .negated ↔
      x.generalDisclosureTriggered = .negated ∨
      x.involvesStateSecret = .established ∨ x.involvesTradeSecret = .established ∨
      x.involvesPersonalPrivacy = .established ∨ x.donorWithheldIdentityOrContactConsent = .established ∨
      x.settlorWithheldIdentityOrContactConsent = .established) ∧
    ((mandatoryConfidentialityBan.expected x).prohibitedToDisclose = .established →
      (mandatoryConfidentialityBan.expected x).permittedToDisclose = .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [mandatoryConfidentialityBan, factStatus_or_established_iff]
  · simp only [mandatoryConfidentialityBan, factStatus_or_negated_iff]
  · simp only [mandatoryConfidentialityBan, FactStatus.and_eq_established_iff,
      factStatus_not_established_iff, factStatus_or_negated_iff]
  · simp only [mandatoryConfidentialityBan, FactStatus.and_eq_negated_iff,
      factStatus_not_negated_iff, factStatus_or_established_iff]
  · intro h
    unfold mandatoryConfidentialityBan at h ⊢
    dsimp only at h ⊢
    rw [h]
    cases x.generalDisclosureTriggered <;> decide

theorem art82_confidentiality_complete_iff (x : ConfidentialityCheckInput) :
    ((mandatoryConfidentialityBan.expected x).prohibitedToDisclose = .established ↔
      x.involvesStateSecret = .established ∨ x.involvesTradeSecret = .established ∨
      x.involvesPersonalPrivacy = .established ∨ x.donorWithheldIdentityOrContactConsent = .established ∨
      x.settlorWithheldIdentityOrContactConsent = .established) ∧
    ((mandatoryConfidentialityBan.expected x).permittedToDisclose = .established ↔
      x.generalDisclosureTriggered = .established ∧
      x.involvesStateSecret = .negated ∧ x.involvesTradeSecret = .negated ∧
      x.involvesPersonalPrivacy = .negated ∧ x.donorWithheldIdentityOrContactConsent = .negated ∧
      x.settlorWithheldIdentityOrContactConsent = .negated) ∧
    ((mandatoryConfidentialityBan.expected x).permittedToDisclose = .negated ↔
      x.generalDisclosureTriggered = .negated ∨
      x.involvesStateSecret = .established ∨ x.involvesTradeSecret = .established ∨
      x.involvesPersonalPrivacy = .established ∨ x.donorWithheldIdentityOrContactConsent = .established ∨
      x.settlorWithheldIdentityOrContactConsent = .established) := by
  rcases x with ⟨g, s, t, p, d, se⟩
  cases g <;> cases s <;> cases t <;> cases p <;> cases d <;> cases se <;> decide

-- 纯内核回归验证
example : art79CalendarDisclosure.expected ⟨⟨2025, 8, 31⟩, ⟨2026, 2, 28⟩, none, some ⟨2026, 5, 28⟩⟩ =
    some ⟨false, false, some true⟩ ∧
    art79CalendarDisclosure.expected ⟨⟨2025, 8, 31⟩, ⟨2026, 3, 1⟩, none, some ⟨2026, 6, 1⟩⟩ =
    some ⟨true, true, some true⟩ := by decide

end CnLaw.Semantics.Social.CharityLaw.InformationDisclosure
