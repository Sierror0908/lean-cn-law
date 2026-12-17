import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国深海海底区域资源勘探开发法：许可、合同履约与分级法律责任

- **官方正式法名**：《中华人民共和国深海海底区域资源勘探开发法》（全国目录 `cn_07_017`）
- **版本与施行日**：2016年2月26日第十二届全国人民代表大会常务委员会第十九次会议通过，自2016年5月1日起施行（现行唯一版本，未修正）。
- **官方来源**：全国人大网 `http://www.npc.gov.cn/npc/c2/c10134/201905/t20190521_290521.html`（已与仓库固定镜像 `lexifina/china-law@8cfb75cf` 逐字核对一致）。
- **本模块建模条款**：
  1. 第8条第1–3款：许可审查实质条件与60个工作日许可期限、许可+国际海底管理局合同双重前置条件、合同签订后30日备案期限；
  2. 第10条第1–2款：合同转让/重大变更的事前同意与转让/变更/终止的30日备案不对称边界；
  3. 第23条第1–2款：撤销许可并撤回相关文件的三项法定情形，以及仅限第（二）项的赔偿责任；
  4. 第24条：五项程序性/备案/汇交/报告/配合检查违法的2万元至10万元必处罚款区间；
  5. 第26条：违反第9条第3款、第11条、第12条并造成特定损害时的50万元至100万元必处罚款区间及与第24条档次的严格分离。

## 共用口径与建模边界
- **精确算术**：罚款金额统一采用整数“分”（`Nat`，1元 = 100分），闭区间两端（含“以上”“以下”）按中国立法惯例均包含端点。
- **期限计数**：第8条第1款采用“工作日”（60个工作日），第8条第3款与第10条第2款采用“日”（30日）；本模型以已经外部核定的已过工作日/日数作为精确自然数输入，不自行推算公历节假日或顺延规则。
- **既有成果不重复**：第25条第1款（无许可或未签合同处10万至50万元罚款）已在 `CnLaw.Semantics.Administrative.FixedFines.Ecology`（PR #1771）建模；第11条×第26条“可能发生事故但未造成损害”的罚则缺口已在 `CnLaw.Findings.NationalAudit.Ecological`（PR #1718）证明。本模块不重复上述定义，在覆盖登记分片中分别补登记。
- **模型边界**：不判定具体主体的国家利益评估、资金技术装备实质审查标准、违法所得数额认定、刑事犯罪构成及跨法竞合裁量。
-/

namespace CnLaw.Semantics.DeepSeabed

open CnLaw CnLaw.Organization
open CnLaw.LawSource (SourceText)

/-! ## 一、第8条第1–3款：许可审查期限、双重前置条件与合同备案期限 -/

@[legal_source] def sourceArt8p1 : SourceText where
  provision := ⟨.registered "cn_07_017", "2016-05-01", 8, "1"⟩
  quotation := "国务院海洋主管部门应当对申请者提交的材料进行审查，对于符合国家利益并具备资金、技术、装备等能力条件的，应当在六十个工作日内予以许可，并出具相关文件。"

@[legal_source] def sourceArt8p2 : SourceText where
  provision := ⟨.registered "cn_07_017", "2016-05-01", 8, "2"⟩
  quotation := "获得许可的申请者在与国际海底管理局签订勘探、开发合同成为承包者后，方可从事勘探、开发活动。"

@[legal_source] def sourceArt8p3 : SourceText where
  provision := ⟨.registered "cn_07_017", "2016-05-01", 8, "3"⟩
  quotation := "承包者应当自勘探、开发合同签订之日起三十日内，将合同副本报国务院海洋主管部门备案。"

/-- 第8条第1款：许可审查实质条件判定。
要求同时满足“符合国家利益”与“具备资金、技术、装备等能力条件”；任一事实未核定时保留 `.undetermined`。 -/
@[legal_model] def permitSubstantiveEligible (meetsNationalInterest hasCapability : FactStatus) : FactStatus :=
  meetsNationalInterest.and hasCapability

@[legal_model] def permitSubstantiveBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt8p1
     methods := [.literal]
     conclusion := "申请者同时符合国家利益并具备资金、技术、装备等能力条件的，应当予以许可；任一要件未核定时不推定满足或否定。"
     scopeNote := "仅刻画第8条第1款的并列实质条件；具体审查标准与申请材料完备性（第7条）由外部核定。"
     externalFacts := ["是否符合国家利益", "是否具备资金、技术、装备等能力条件"] },
   permitSubstantiveEligible⟩

/-- 第8条第1款：许可审查期限是否未超过六十个工作日（含第60个工作日）。 -/
@[legal_model] def permitReviewWithinDeadline (elapsedWorkingDays : Nat) : Bool :=
  decide (elapsedWorkingDays ≤ 60)

@[legal_model] def permitReviewDeadlineBinding : LegalModel (Nat → Bool) :=
  ⟨{ source := sourceArt8p1
     methods := [.literal]
     conclusion := "国务院海洋主管部门对符合条件的申请应当在六十个工作日内（含第60个工作日）予以许可。"
     scopeNote := "输入为已核定的经过工作日数；不包含节假日历算与中止/补正扣除规则。"
     assumptions := ["“六十个工作日内”包含第60个工作日当日，第61个工作日超期。"]
     externalFacts := ["受理起算日至许可作出日的实际工作日数"] },
   permitReviewWithinDeadline⟩

/-- 第8条第2款：从事深海海底区域资源勘探、开发活动的双重前置条件。
须同时取得国务院海洋主管部门许可并与国际海底管理局签订勘探、开发合同成为承包者。 -/
@[legal_model] def mayEngageExplorationOrDevelopment (hasPermit hasIsaContract : FactStatus) : FactStatus :=
  hasPermit.and hasIsaContract

@[legal_model] def activityAuthorizationBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt8p2
     methods := [.literal]
     conclusion := "获得国内许可且与国际海底管理局签订勘探、开发合同成为承包者后，方可从事勘探、开发活动；缺一不可。"
     scopeNote := "仅刻画第8条第2款的正面准入双重前提；违反本款的10万至50万元罚款已在 FixedFines.SeabedContract 建模。"
     externalFacts := ["是否已获国务院海洋主管部门许可", "是否已与国际海底管理局签订有效勘探、开发合同"] },
   mayEngageExplorationOrDevelopment⟩

/-- 第8条第3款：合同副本备案是否符合自签订之日起三十日内（含第30日）的期限。 -/
@[legal_model] def contractCopyFilingTimely (filed : Bool) (elapsedDays : Nat) : Bool :=
  filed && decide (elapsedDays ≤ 30)

@[legal_model] def contractCopyFilingBinding : LegalModel (Bool → Nat → Bool) :=
  ⟨{ source := sourceArt8p3
     methods := [.literal]
     conclusion := "承包者自勘探、开发合同签订之日起三十日内（含第30日）将合同副本报国务院海洋主管部门备案方为按期履行。"
     scopeNote := "仅判定合同签订后的初次备案期限；不替代备案材料形式要件审核。"
     assumptions := ["“三十日内”包含第30日当日，第31日起超期。"]
     externalFacts := ["是否已提交合同副本备案", "自合同签订之日起经过的日数"] },
   contractCopyFilingTimely⟩

/-- 第8条第1款全称定理：实质条件成立当且仅当国家利益与能力条件均已核定成立。 -/
theorem permitReview_iff (ni cap : FactStatus) :
    permitSubstantiveEligible ni cap = .established ↔ ni = .established ∧ cap = .established := by
  cases ni <;> cases cap <;> decide

/-- 第8条第1款全称定理：许可审查按期当且仅当经过工作日数不超过60。 -/
theorem permitDeadline_iff (days : Nat) :
    permitReviewWithinDeadline days = true ↔ days ≤ 60 := by
  simp [permitReviewWithinDeadline]

/-- 第8条第2款全称定理：准许从事勘探、开发活动当且仅当同时具备许可与国际海底管理局合同。 -/
theorem authorization_iff (permit contract : FactStatus) :
    mayEngageExplorationOrDevelopment permit contract = .established ↔
      permit = .established ∧ contract = .established := by
  cases permit <;> cases contract <;> decide

/-- 第8条第3款全称定理：合同副本备案按期当且仅当已备案且经过日数不超过30日。 -/
theorem contractCopyFiling_iff (filed : Bool) (days : Nat) :
    contractCopyFilingTimely filed days = true ↔ filed = true ∧ days ≤ 30 := by
  simp [contractCopyFilingTimely]

/-- 第8条边界回归：60/61个工作日、30/31日及未核定事实状态。 -/
example :
    permitReviewWithinDeadline 0 = true ∧
    permitReviewWithinDeadline 60 = true ∧
    permitReviewWithinDeadline 61 = false ∧
    contractCopyFilingTimely true 0 = true ∧
    contractCopyFilingTimely true 30 = true ∧
    contractCopyFilingTimely true 31 = false ∧
    contractCopyFilingTimely false 10 = false ∧
    permitSubstantiveEligible .established .undetermined = .undetermined ∧
    mayEngageExplorationOrDevelopment .established .negated = .negated := by
  decide

/-! ## 二、第10条第1–2款：合同转让、变更与终止的事前同意及事后备案不对称边界 -/

@[legal_source] def sourceArt10p1 : SourceText where
  provision := ⟨.registered "cn_07_017", "2016-05-01", 10, "1"⟩
  quotation := "承包者在转让勘探、开发合同的权利、义务前，或者在对勘探、开发合同作出重大变更前，应当报经国务院海洋主管部门同意。"

@[legal_source] def sourceArt10p2 : SourceText where
  provision := ⟨.registered "cn_07_017", "2016-05-01", 10, "2"⟩
  quotation := "承包者应当自勘探、开发合同转让、变更或者终止之日起三十日内，报国务院海洋主管部门备案。"

/-- 第10条涉及的四类合同变动事件：
将“变更”细分为第1款明列的“重大变更”与非重大的一般变更，以精确刻画第1款事前同意与第2款事后备案的范围差异。 -/
@[legal_model, legal_non_action] inductive ContractEvent where
  | transfer
  | majorChange
  | otherChange
  | termination
  deriving DecidableEq, Repr

/-- 第10条第1款明列须事前报经同意的合同变动事件：转让、重大变更。 -/
@[legal_model] def priorConsentEvents : List ContractEvent :=
  [.transfer, .majorChange]

@[legal_model] def priorConsentEventsBinding : LegalModel (List ContractEvent) :=
  ⟨{ source := sourceArt10p1
     methods := [.literal]
     conclusion := "第10条第1款仅对合同权利义务转让与重大变更设定事前报经国务院海洋主管部门同意义务。"
     scopeNote := "未将一般变更或合同终止纳入第1款事前同意范围；是否构成“重大变更”须由外部结合规章与合同认定。"
     externalFacts := ["合同变动是否达到“重大变更”标准"] },
   priorConsentEvents⟩

@[legal_model] def priorConsentEventsMapping : LegalModel.EnumerationMapping priorConsentEventsBinding :=
  { entries := [("转让", [.transfer]), ("重大变更", [.majorChange])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第10条第2款明列须于三十日内备案的合同变动事件：转让、变更（含重大变更与非重大变更）、终止。 -/
@[legal_model] def filingEvents : List ContractEvent :=
  [.transfer, .majorChange, .otherChange, .termination]

@[legal_model] def filingEventsBinding : LegalModel (List ContractEvent) :=
  ⟨{ source := sourceArt10p2
     methods := [.literal, .systematic]
     conclusion := "第10条第2款对合同转让、变更（不限于重大变更）与终止均设定三十日内备案义务。"
     scopeNote := "结合第10条第1款，第2款中的“变更”涵盖重大变更与非重大变更两类情形。"
     supporting := [⟨sourceArt10p1, .relatedProvision, "第1款仅限定“重大变更”须事前同意，与第2款宽泛的“变更”形成体系对照。"⟩]
     assumptions := ["将“变更”拆分为 majorChange 与 otherChange 两构造子以区分两款作用域。"] },
   filingEvents⟩

@[legal_model] def filingEventsMapping : LegalModel.EnumerationMapping filingEventsBinding :=
  { entries := [("转让", [.transfer]), ("变更", [.majorChange, .otherChange]), ("终止", [.termination])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第10条第1款：某类合同变动事件是否须事前报经国务院海洋主管部门同意。 -/
@[legal_model] def requiresPriorConsent (e : ContractEvent) : Bool :=
  priorConsentEvents.contains e

@[legal_model] def requiresPriorConsentBinding : LegalModel (ContractEvent → Bool) :=
  ⟨{ source := sourceArt10p1
     methods := [.literal]
     conclusion := "仅合同转让或重大变更须事前报经同意；非重大变更与终止不触发第10条第1款事前同意义务。"
     scopeNote := "不排除国际海底管理局合同或其他规章对合同终止/一般变更另行设定的程序要求。" },
   requiresPriorConsent⟩

/-- 第10条第2款：合同转让、变更或终止后，三十日内备案是否按期履行。 -/
@[legal_model] def contractChangeFilingTimely (e : ContractEvent) (filed : Bool) (elapsedDays : Nat) : Bool :=
  filingEvents.contains e && filed && decide (elapsedDays ≤ 30)

@[legal_model] def contractChangeFilingBinding : LegalModel (ContractEvent → Bool → Nat → Bool) :=
  ⟨{ source := sourceArt10p2
     methods := [.literal]
     conclusion := "合同转让、变更（含重大与非重大变更）或终止均须自发生之日起三十日内报备案。"
     scopeNote := "仅判定第10条第2款备案时限；未备案或超期转入第24条第（二）项罚则。"
     assumptions := ["“三十日内”包含第30日当日，第31日起超期。"]
     externalFacts := ["合同变动生效或终止日期与实际备案日期的间隔日数"] },
   contractChangeFilingTimely⟩

/-- 第10条第1款全称定理：须事前报经同意当且仅当事件为转让或重大变更。 -/
theorem priorConsent_iff (e : ContractEvent) :
    requiresPriorConsent e = true ↔ e = .transfer ∨ e = .majorChange := by
  cases e <;> decide

/-- 第10条第2款全称定理：任意合同变动事件均须在30日内备案。 -/
theorem changeFiling_iff (e : ContractEvent) (filed : Bool) (days : Nat) :
    contractChangeFilingTimely e filed days = true ↔ filed = true ∧ days ≤ 30 := by
  cases e <;> simp [contractChangeFilingTimely, filingEvents]

/-- 第10条第1款×第2款不对称边界定理：非重大变更与终止无须第1款事前同意，但仍受第2款30日备案约束。 -/
theorem art10_consent_filing_asymmetry :
    requiresPriorConsent .otherChange = false ∧
    requiresPriorConsent .termination = false ∧
    contractChangeFilingTimely .otherChange true 30 = true ∧
    contractChangeFilingTimely .otherChange true 31 = false ∧
    contractChangeFilingTimely .termination true 30 = true ∧
    contractChangeFilingTimely .termination true 31 = false := by
  decide

/-! ## 三、第23条第1–2款：撤销许可的三项事由与仅限第（二）项的赔偿责任 -/

@[legal_source] def sourceArt23p1 : SourceText where
  provision := ⟨.registered "cn_07_017", "2016-05-01", 23, "1"⟩
  quotation := "违反本法第七条、第九条第二款、第十条第一款规定，有下列行为之一的，国务院海洋主管部门可以撤销许可并撤回相关文件：（一）提交虚假材料取得许可的；（二）不履行勘探、开发合同义务或者履行合同义务不符合约定的；（三）未经同意，转让勘探、开发合同的权利、义务或者对勘探、开发合同作出重大变更的。"

@[legal_source] def sourceArt23p2 : SourceText where
  provision := ⟨.registered "cn_07_017", "2016-05-01", 23, "2"⟩
  quotation := "承包者有前款第二项行为的，还应当承担相应的赔偿责任。"

/-- 第23条第1款明列的三项可撤销许可事由。 -/
@[legal_model, legal_non_action] inductive RevocationGround where
  | falseMaterials
  | contractBreach
  | unapprovedTransferOrMajorChange
  deriving DecidableEq, Repr

@[legal_model] def revocationGrounds : List RevocationGround :=
  [.falseMaterials, .contractBreach, .unapprovedTransferOrMajorChange]

@[legal_model] def revocationGroundsBinding : LegalModel (List RevocationGround) :=
  ⟨{ source := sourceArt23p1
     methods := [.literal]
     conclusion := "第23条第1款明列三项可由国务院海洋主管部门撤销许可并撤回相关文件的违法事由。"
     scopeNote := "第23条第1款为授权性“可以撤销”规定，不自动等同于必须撤销；引述第9条第2款但仅在（二）项列举合同义务违约，未单列作业人员人身安全违约（第9条第4款另转致安全生产、劳动保护法律法规）。" },
   revocationGrounds⟩

@[legal_model] def revocationGroundsMapping : LegalModel.EnumerationMapping revocationGroundsBinding :=
  { entries :=
      [("提交虚假材料取得许可的", [.falseMaterials]),
       ("不履行勘探、开发合同义务或者履行合同义务不符合约定的", [.contractBreach]),
       ("未经同意，转让勘探、开发合同的权利、义务或者对勘探、开发合同作出重大变更的", [.unapprovedTransferOrMajorChange])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第23条第1款：具备任一法定事由时，主管机关可以撤销许可并撤回相关文件。 -/
@[legal_model] def mayRevokePermit (g : RevocationGround) : Bool :=
  revocationGrounds.contains g

@[legal_model] def mayRevokePermitBinding : LegalModel (RevocationGround → Bool) :=
  ⟨{ source := sourceArt23p1
     methods := [.literal]
     conclusion := "三项明列事由均触发国务院海洋主管部门撤销许可并撤回相关文件的裁量权限。"
     scopeNote := "仅判定撤销权限是否被触发，不裁决行政机关在具体个案中是否应当行使撤销权。" },
   mayRevokePermit⟩

/-- 第23条第2款：是否触发本款规定的“还应当承担相应的赔偿责任”。
仅前款第（二）项（合同违约）触发本款赔偿责任；第（一）（三）项不直接触发本款赔偿责任。 -/
@[legal_model] def art23MandatoryCompensation : RevocationGround → Bool
  | .contractBreach => true
  | .falseMaterials => false
  | .unapprovedTransferOrMajorChange => false

@[legal_model] def art23CompensationBinding : LegalModel (RevocationGround → Bool) :=
  ⟨{ source := sourceArt23p2
     methods := [.literal, .systematic]
     conclusion := "仅承包者有第23条第1款第（二）项行为时，依本款承担相应赔偿责任。"
     scopeNote := "不排除第（一）（三）项行为依民法典、国际海底管理局合同或其他法律产生民事或行政责任。"
     supporting := [⟨sourceArt23p1, .relatedProvision, "“前款第二项”指向第23条第1款第（二）项。"⟩] },
   art23MandatoryCompensation⟩

/-- 第23条第1款全称定理：全部三项明列事由均触发可撤销许可权限。 -/
theorem revocation_iff (g : RevocationGround) :
    mayRevokePermit g = true := by
  cases g <;> decide

/-- 第23条第2款全称定理：触发本款法定赔偿责任当且仅当事由为第（二）项合同违约。 -/
theorem compensation_iff (g : RevocationGround) :
    art23MandatoryCompensation g = true ↔ g = .contractBreach := by
  cases g <;> decide

/-! ## 四、第24条：五项程序性违法与2万元至10万元罚款区间 -/

@[legal_source] def sourceArt24 : SourceText where
  provision := ⟨.registered "cn_07_017", "2016-05-01", 24, "1"⟩
  quotation := "违反本法第八条第三款、第十条第二款、第十八条、第二十条、第二十二条规定，有下列行为之一的，由国务院海洋主管部门责令改正，处二万元以上十万元以下的罚款：（一）未按规定将勘探、开发合同副本报备案的；（二）转让、变更或者终止勘探、开发合同，未按规定报备案的；（三）未按规定汇交有关资料副本、实物样本或者目录的；（四）未按规定报告履行勘探、开发合同事项的；（五）不协助、配合监督检查的。"

/-- 第24条明列的五项程序性/备案/汇交/报告/配合检查违法行为。 -/
@[legal_model, legal_non_action] inductive ProceduralViolation where
  | unfiledContractCopy
  | unfiledContractChangeOrTermination
  | unsubmittedDataOrSamples
  | unreportedContractPerformance
  | uncooperativeWithInspection
  deriving DecidableEq, Repr

@[legal_model] def proceduralViolations : List ProceduralViolation :=
  [.unfiledContractCopy, .unfiledContractChangeOrTermination,
   .unsubmittedDataOrSamples, .unreportedContractPerformance, .uncooperativeWithInspection]

@[legal_model] def proceduralViolationsBinding : LegalModel (List ProceduralViolation) :=
  ⟨{ source := sourceArt24
     methods := [.literal]
     conclusion := "第24条明列五项程序性义务违反行为，分别对应第8条第3款、第10条第2款、第18条、第20条、第22条。"
     scopeNote := "仅判定五项明列行为归属；各项前置义务是否已履行由外部核定。" },
   proceduralViolations⟩

@[legal_model] def proceduralViolationsMapping : LegalModel.EnumerationMapping proceduralViolationsBinding :=
  { entries :=
      [("未按规定将勘探、开发合同副本报备案的", [.unfiledContractCopy]),
       ("转让、变更或者终止勘探、开发合同，未按规定报备案的", [.unfiledContractChangeOrTermination]),
       ("未按规定汇交有关资料副本、实物样本或者目录的", [.unsubmittedDataOrSamples]),
       ("未按规定报告履行勘探、开发合同事项的", [.unreportedContractPerformance]),
       ("不协助、配合监督检查的", [.uncooperativeWithInspection])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第24条罚款金额合法性判定（单位：分，1元 = 100分）。
触发任一明列违法行为时，必处二万元（2,000,000分）以上十万元（10,000,000分）以下罚款，不得免予罚款（0分不合法）。 -/
@[legal_model] def art24FineAdmissible (v : Option ProceduralViolation) (fineFen : Nat) : Bool :=
  match v with
  | none => false
  | some k => proceduralViolations.contains k && decide (2000000 ≤ fineFen ∧ fineFen ≤ 10000000)

@[legal_model] def art24FineBinding : LegalModel (Option ProceduralViolation → Nat → Bool) :=
  ⟨{ source := sourceArt24
     methods := [.literal]
     conclusion := "存在第24条明列五项违法行为之一时，必处2万元至10万元罚款（2000000分至10000000分闭区间）；无对应违法行为时不适用本条罚款。"
     scopeNote := "仅核算本条法定罚款幅度，不替代行政处罚法关于减轻、不予处罚等一般裁量规则。"
     assumptions := ["金额以整数分表示；“二万元以上十万元以下”包含两端点。"]
     externalFacts := ["是否构成五项明列违法行为之一", "拟处或实处罚款金额（分）"] },
   art24FineAdmissible⟩

/-- 第24条全称定理：罚款合法当且仅当存在一项明列违法行为且金额落在 [2000000, 10000000] 分区间。 -/
theorem art24Fine_iff (v : Option ProceduralViolation) (fineFen : Nat) :
    art24FineAdmissible v fineFen = true ↔
      v.isSome = true ∧ 2000000 ≤ fineFen ∧ fineFen ≤ 10000000 := by
  cases v with
  | none => simp [art24FineAdmissible]
  | some k => cases k <;> simp [art24FineAdmissible, proceduralViolations]

/-- 第24条边界回归：0分（漏罚）、下限-1、下限、上限、上限+1及无违法情形。 -/
example :
    art24FineAdmissible (some .unfiledContractCopy) 0 = false ∧
    art24FineAdmissible (some .unfiledContractCopy) 1999999 = false ∧
    art24FineAdmissible (some .unfiledContractCopy) 2000000 = true ∧
    art24FineAdmissible (some .unfiledContractCopy) 10000000 = true ∧
    art24FineAdmissible (some .unfiledContractCopy) 10000001 = false ∧
    art24FineAdmissible none 5000000 = false := by
  decide

/-! ## 五、第26条：环境与文物铺设物损害罚则（50万元至100万元）与档次分离 -/

@[legal_source] def sourceArt26 : SourceText where
  provision := ⟨.registered "cn_07_017", "2016-05-01", 26, "1"⟩
  quotation := "违反本法第九条第三款、第十一条、第十二条规定，造成海洋环境污染损害或者作业区域内文物、铺设物等损害的，由国务院海洋主管部门责令停止违法行为，处五十万元以上一百万元以下的罚款；构成犯罪的，依法追究刑事责任。"

/-- 第26条引用的三项前置行为义务条文。 -/
@[legal_model, legal_non_action] inductive DamagePredicate where
  | relicOrInstallationDuty
  | emergencyResponseDuty
  | pollutionPreventionDuty
  deriving DecidableEq, Repr

@[legal_model] def damagePredicates : List DamagePredicate :=
  [.relicOrInstallationDuty, .emergencyResponseDuty, .pollutionPreventionDuty]

@[legal_model] def damagePredicatesBinding : LegalModel (List DamagePredicate) :=
  ⟨{ source := sourceArt26
     methods := [.literal]
     conclusion := "第26条的前置行为义务限定于第9条第3款、第11条与第12条三项条款。"
     scopeNote := "未引述第13条（环境基线与监测）及第14条（生物多样性保护），该范围差异留待法学复核。" },
   damagePredicates⟩

@[legal_model] def damagePredicatesMapping : LegalModel.EnumerationMapping damagePredicatesBinding :=
  { entries :=
      [("第九条第三款", [.relicOrInstallationDuty]),
       ("第十一条", [.emergencyResponseDuty]),
       ("第十二条", [.pollutionPreventionDuty])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第26条明列的两类法定损害结果。 -/
@[legal_model, legal_non_action] inductive DamageKind where
  | marinePollutionDamage
  | relicOrInstallationDamage
  deriving DecidableEq, Repr

@[legal_model] def damageKinds : List DamageKind :=
  [.marinePollutionDamage, .relicOrInstallationDamage]

@[legal_model] def damageKindsBinding : LegalModel (List DamageKind) :=
  ⟨{ source := sourceArt26
     methods := [.literal]
     conclusion := "第26条以造成海洋环境污染损害或作业区域内文物、铺设物等损害为结果要件。"
     scopeNote := "“文物、铺设物等”中的“等”字是否存在兜底扩展须由外部解释核定，本模型仅绑定明列两类损害。" },
   damageKinds⟩

@[legal_model] def damageKindsMapping : LegalModel.EnumerationMapping damageKindsBinding :=
  { entries :=
      [("海洋环境污染损害", [.marinePollutionDamage]),
       ("作业区域内文物、铺设物等损害", [.relicOrInstallationDamage])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第26条罚款金额合法性判定（单位：分）。
须同时满足违反三项前置条款之一且造成两类损害之一，必处五十万元（50,000,000分）以上一百万元（100,000,000分）以下罚款。 -/
@[legal_model] def art26FineAdmissible (pred : Option DamagePredicate) (dmg : Option DamageKind) (fineFen : Nat) : Bool :=
  match pred, dmg with
  | some p, some d =>
      damagePredicates.contains p && damageKinds.contains d &&
      decide (50000000 ≤ fineFen ∧ fineFen ≤ 100000000)
  | _, _ => false

@[legal_model] def art26FineBinding : LegalModel (Option DamagePredicate → Option DamageKind → Nat → Bool) :=
  ⟨{ source := sourceArt26
     methods := [.literal]
     conclusion := "违反第9条第3款、第11条或第12条且造成法定损害结果时，必处50万元至100万元罚款（50000000分至100000000分闭区间）；仅违约而无损害结果时不落入本条罚款。"
     scopeNote := "仅核算本条行政罚款区间；“构成犯罪的，依法追究刑事责任”的刑事追责及民事赔偿另依刑法与相关法律。"
     assumptions := ["金额以整数分表示；“五十万元以上一百万元以下”包含两端点。"]
     externalFacts := ["是否违反第9条第3款、第11条或第12条", "是否实际造成海洋环境污染损害或作业区域内文物、铺设物等损害", "拟处或实处罚款金额（分）"] },
   art26FineAdmissible⟩

/-- 第26条全称定理：罚款合法当且仅当同时具备前置违约与法定损害结果且金额落在 [50000000, 100000000] 分。 -/
theorem art26Fine_iff (pred : Option DamagePredicate) (dmg : Option DamageKind) (fineFen : Nat) :
    art26FineAdmissible pred dmg fineFen = true ↔
      pred.isSome = true ∧ dmg.isSome = true ∧ 50000000 ≤ fineFen ∧ fineFen ≤ 100000000 := by
  cases pred with
  | none => simp [art26FineAdmissible]
  | some p =>
    cases dmg with
    | none => simp [art26FineAdmissible]
    | some d =>
      cases p <;> cases d <;> simp [art26FineAdmissible, damagePredicates, damageKinds]

/-- 第26条无损害结果边界定理：即使已违反第11条等前置义务，未造成法定损害结果时，任何金额均不触发第26条罚款。 -/
theorem art26_no_damage_no_fine (p : DamagePredicate) (fineFen : Nat) :
    art26FineAdmissible (some p) none fineFen = false := by
  rfl

/-- 罚则阶梯严格分离定理：第24条（2万–10万元）与第26条（50万–100万元）的合法罚款区间严格不相交且前者严格小于后者。 -/
theorem art24_strictly_below_art26 (v : Option ProceduralViolation) (p : Option DamagePredicate)
    (d : Option DamageKind) (n24 n26 : Nat)
    (h24 : art24FineAdmissible v n24 = true) (h26 : art26FineAdmissible p d n26 = true) :
    n24 < n26 := by
  rw [art24Fine_iff] at h24
  rw [art26Fine_iff] at h26
  omega

/-- 第26条边界回归：0分、下限-1、下限、上限、上限+1，以及无损害或无违约情形。 -/
example :
    art26FineAdmissible (some .emergencyResponseDuty) (some .marinePollutionDamage) 0 = false ∧
    art26FineAdmissible (some .emergencyResponseDuty) (some .marinePollutionDamage) 49999999 = false ∧
    art26FineAdmissible (some .emergencyResponseDuty) (some .marinePollutionDamage) 50000000 = true ∧
    art26FineAdmissible (some .emergencyResponseDuty) (some .marinePollutionDamage) 100000000 = true ∧
    art26FineAdmissible (some .emergencyResponseDuty) (some .marinePollutionDamage) 100000001 = false ∧
    art26FineAdmissible (some .emergencyResponseDuty) none 50000000 = false ∧
    art26FineAdmissible none (some .marinePollutionDamage) 50000000 = false := by
  decide

end CnLaw.Semantics.DeepSeabed
