import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Social.Charity.Fundraising

/-!
# 《中华人民共和国慈善法》法律责任全章语义模型与反例证明

法源：`cn_06_024`（2023-12-29 修正，2024-09-05 施行），复用
`CnLaw.Semantics.CharityFundraising.family`，完整覆盖第十二章法律责任全章（第 109–121 条），
全部金额以人民币“分”为精确整数单位，全部按年计期禁业/累犯窗口严格采用 `CnLaw.Kernel.TimePeriod`
公历计算（零 365/1825 日硬编码近似）。

核心建模与实质反例/分歧证明：
1. **第 110 条第 3 款“前两款”与“前款”跨款指代不对称分歧定理（新发现，待法学复核）**：
   - 第 110 条第 1 款列举九类慈善组织一般违法行为，第 2 款专指泄露国家秘密、商业秘密；
   - 第 3 款却写“慈善组织有**前两款**规定的情形，经依法处理后一年内再出现**前款**规定的情形……吊销登记证书”；
   - 本模块结合 `TimePeriod.computePeriodEnd` 精确公历一年窗口与 `CnLaw.Kernel.Interpretation`，
     证成严格字面读法（“前款”仅指紧邻第 2 款）与体系目的读法（“前款”扩张涵盖前两款）在慈善组织
     一年内两次触发第 1 款违法情形时直接构成 `DisagreeOn`，并给出改用“再出现前两款规定的情形”后的收敛补丁；
2. **第 111–112 条五年公募禁申期、1–5 年管理人员禁任期与组织—个人首违罚则不对称**：
   - 精确刻画 2 万元至 20 万元（`2_000_000..20_000_000` 分）个人罚款边界、第 111 条公募资格被吊销后
     精确公历五年禁申期、第 112 条情节严重 1–5 年管理人员禁任期；
   - 显性证成第 110 条第 1 款首违场景下，慈善组织本身仅受责令限期改正+警告+没收违法所得（无组织罚款），
     而第 112 条字面对直接责任人员即触发 2 万–20 万元个人罚款（未附“逾期不改正”前置门槛）；
3. **第 114 条三级执法管辖与第 116–117 条吊销门槛对照**：
   - 证成第 114 条第 1 款指定互联网平台责令改正限省级以上民政部门、取消指定专属国务院民政部门
     （县级/设区市级民政部门均无管辖权）；
   - 证成第 117 条危害国家安全或公共利益直接触发强制吊销登记证书（无需像第 116 条骗税那样以“情节严重”为前提）；
4. **第 118 条慈善信托五项罚则对第 48 条受托人变更七日重新备案义务的遗漏证明**；
5. **第 119 条慈善服务侵权追偿与不可抗力适当补偿、第 120–121 条公职追责与刑行衔接**：
   - 精确区分志愿者一般过失（慈善组织对外担责但无权追偿）与故意/重大过失（慈善组织有权追偿），
     以及志愿者因慈善组织过错受损（赔偿责任）与因不可抗力受损（适当补偿）。
-/

namespace CnLaw.Semantics.Social.CharityLaw.LegalLiability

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

@[legal_auxiliary "判断两公历日间隔是否落入 n 个公历年内（含届满日，无效或倒挂失败关闭）"]
private def withinCalendarYears (years : Nat) (startDay checkDay : Ymd) : Option Bool :=
  if !startDay.valid || !checkDay.valid || checkDay.lt startDay then none
  else match computePeriodEnd startDay (.years years) .excludeStartDay .noRollover (fun _ => .unknown) with
    | .unknown _ => none
    | .determined endDay => some (checkDay.le endDay)

@[legal_auxiliary "二万元以上二十万元以下法定罚款区间校验（单位：人民币分，含两端）"]
private def in20kTo200kFineRangeFen (fineFen : Nat) : Bool :=
  decide (2_000_000 ≤ fineFen ∧ fineFen ≤ 20_000_000)

/-! ## 第 109 条：慈善组织三类严重违法与阶梯处罚 -/

@[legal_model, legal_non_action] inductive Art109Violation where
  | deviatesFromCharityPurpose
  | dividesMisappropriatesWithholdsOrEmbezzles
  | unlawfulOrImmoralConditions
  deriving DecidableEq, Repr

@[legal_model] def art109Violations : LegalModel (List Art109Violation) :=
  ⟨{ source := ⟨.fromFamily family .v2023 109 "1",
        "慈善组织有下列情形之一的，由县级以上人民政府民政部门责令限期改正，予以警告或者责令限期停止活动，并没收违法所得；情节严重的，吊销登记证书并予以公告："⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 109 "1.1", "（一）未按照慈善宗旨开展活动的；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨.fromFamily family .v2023 109 "1.2", "（二）私分、挪用、截留或者侵占慈善财产的；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨.fromFamily family .v2023 109 "1.3",
         "（三）接受附加违反法律法规或者违背社会公德条件的捐赠，或者对受益人附加违反法律法规或者违背社会公德的条件的。"⟩,
        .relatedProvision, "第3项。"⟩]
     methods := [.literal]
     conclusion := "列举第109条三类慈善组织严重违法情形。"
     scopeNote := "同时联动第112条对直接责任人员并处个人罚款及情节严重禁任。" },
   [.deviatesFromCharityPurpose, .dividesMisappropriatesWithholdsOrEmbezzles,
    .unlawfulOrImmoralConditions]⟩

@[legal_model] def art109ViolationTerms : LegalModel.EnumerationMapping art109Violations where
  entries := [
    ("未按照慈善宗旨开展活动", [.deviatesFromCharityPurpose]),
    ("私分、挪用、截留或者侵占慈善财产", [.dividesMisappropriatesWithholdsOrEmbezzles]),
    ("接受附加违反法律法规或者违背社会公德条件的捐赠", [.unlawfulOrImmoralConditions])]

@[legal_model] structure Art109SanctionOutcome where
  orderCureAndWarnOrStopAndConfiscate : FactStatus
  revokeRegistrationAndAnnounce : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art109Sanction :
    LegalModel (FactStatus → Option Art109Violation → FactStatus → Art109SanctionOutcome) :=
  ⟨{ source := art109Violations.reading.source
     supporting := art109Violations.reading.supporting
     methods := [.literal]
     conclusion := "命中三类情形之一即由县级以上民政部门责令限期改正、警告或责令限期停止活动并没收违法所得；情节严重时吊销登记证书并公告。"
     scopeNote := "不以逾期不改正作为一般档处罚前置条件（区分于第110条第1款停止活动须逾期不改正）。"
     externalFacts := ["执法机关是否为县级以上民政部门、命中具体情形、是否情节严重。"] },
   fun isCountyPlusMca violOpt serious =>
     match violOpt with
     | none => ⟨.negated, .negated⟩
     | some v =>
       if art109Violations.expected.contains v then
         ⟨isCountyPlusMca, isCountyPlusMca.and serious⟩
       else ⟨.negated, .negated⟩⟩

theorem art109_serious_triggers_revocation (v : Art109Violation) (s : FactStatus) :
    art109Sanction.expected .established (some v) s = ⟨.established, s⟩ := by
  cases v <;> cases s <;> decide

theorem art109_sanction_complete_iff (mca : FactStatus) (v : Option Art109Violation) (s : FactStatus) :
    ((art109Sanction.expected mca v s).orderCureAndWarnOrStopAndConfiscate = .established ↔
      v.isSome ∧ mca = .established) ∧
    ((art109Sanction.expected mca v s).orderCureAndWarnOrStopAndConfiscate = .negated ↔
      v.isNone ∨ mca = .negated) ∧
    ((art109Sanction.expected mca v s).revokeRegistrationAndAnnounce = .established ↔
      v.isSome ∧ mca = .established ∧ s = .established) ∧
    ((art109Sanction.expected mca v s).revokeRegistrationAndAnnounce = .negated ↔
      v.isNone ∨ mca = .negated ∨ s = .negated) := by
  cases v with
  | none => cases mca <;> cases s <;> decide
  | some x => cases x <;> cases mca <;> cases s <;> decide

/-! ## 第 110 条：九项一般违法、涉密转致与第 3 款“前两款”vs“前款”累犯分歧定理 -/

@[legal_model, legal_non_action] inductive Art110Item where
  | art14Loss
  | relatedPartyBeneficiary
  | prohibitedAssetInvestment
  | unauthorizedUseChange
  | mismanagementMajorLoss
  | spendingOrCostViolation
  | disclosureFailure
  | annualReportOrPlanFilingFailure
  | privacyOrNonConsentedInfoLeak
  deriving DecidableEq, Repr

@[legal_model] def art110Items : LegalModel (List Art110Item) :=
  ⟨{ source := ⟨.fromFamily family .v2023 110 "1",
        "慈善组织有下列情形之一的，由县级以上人民政府民政部门责令限期改正，予以警告，并没收违法所得；逾期不改正的，责令限期停止活动并进行整改："⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 110 "1.1", "（一）违反本法第十四条规定造成慈善财产损失的；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨.fromFamily family .v2023 110 "1.2", "（二）指定或者变相指定捐赠人、慈善组织管理人员的利害关系人作为受益人的；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨.fromFamily family .v2023 110 "1.3", "（三）将不得用于投资的财产用于投资的；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨.fromFamily family .v2023 110 "1.4", "（四）擅自改变捐赠财产用途的；"⟩, .relatedProvision, "第4项。"⟩,
       ⟨⟨.fromFamily family .v2023 110 "1.5", "（五）因管理不善造成慈善财产重大损失的；"⟩, .relatedProvision, "第5项。"⟩,
       ⟨⟨.fromFamily family .v2023 110 "1.6", "（六）开展慈善活动的年度支出、管理费用或者募捐成本违反规定的；"⟩, .relatedProvision, "第6项。"⟩,
       ⟨⟨.fromFamily family .v2023 110 "1.7", "（七）未依法履行信息公开义务的；"⟩, .relatedProvision, "第7项。"⟩,
       ⟨⟨.fromFamily family .v2023 110 "1.8", "（八）未依法报送年度工作报告、财务会计报告或者报备募捐方案的；"⟩, .relatedProvision, "第8项。"⟩,
       ⟨⟨.fromFamily family .v2023 110 "1.9", "（九）泄露捐赠人、志愿者、受益人个人隐私以及捐赠人、慈善信托的委托人不同意公开的姓名、名称、住所、通讯方式等信息的。"⟩, .relatedProvision, "第9项。"⟩]
     methods := [.literal]
     conclusion := "列举第110条第1款九项违法行为；首违责令限期改正、警告并没收违法所得，逾期不改正方责令限期停止活动并整改。"
     scopeNote := "第110条第2款专指泄露国家秘密、商业秘密；第3款规定一年内累犯或情节严重吊销登记证书。" },
   [.art14Loss, .relatedPartyBeneficiary, .prohibitedAssetInvestment, .unauthorizedUseChange,
    .mismanagementMajorLoss, .spendingOrCostViolation, .disclosureFailure,
    .annualReportOrPlanFilingFailure, .privacyOrNonConsentedInfoLeak]⟩

@[legal_model] def art110ItemTerms : LegalModel.EnumerationMapping art110Items where
  entries := [
    ("违反本法第十四条规定造成慈善财产损失", [.art14Loss]),
    ("指定或者变相指定捐赠人、慈善组织管理人员的利害关系人", [.relatedPartyBeneficiary]),
    ("将不得用于投资的财产用于投资", [.prohibitedAssetInvestment]),
    ("擅自改变捐赠财产用途", [.unauthorizedUseChange]),
    ("因管理不善造成慈善财产重大损失", [.mismanagementMajorLoss]),
    ("年度支出、管理费用或者募捐成本违反规定", [.spendingOrCostViolation]),
    ("未依法履行信息公开义务", [.disclosureFailure]),
    ("未依法报送年度工作报告", [.annualReportOrPlanFilingFailure]),
    ("泄露捐赠人、志愿者、受益人个人隐私", [.privacyOrNonConsentedInfoLeak])]

/-- 第 110 条第 1–2 款基础与逾期升级处置。 -/
@[legal_model] structure Art110BaseOutcome where
  orderCureWarnConfiscate : FactStatus
  orderStopActivityAndRectify : FactStatus
  referToSecretLawPenalty : FactStatus
  orgMonetaryFineAuthorized : Bool
  deriving DecidableEq, Repr

@[legal_model] def art110BaseSanction :
    LegalModel (FactStatus → Option Art110Item → FactStatus → FactStatus → Art110BaseOutcome) :=
  ⟨{ source := art110Items.reading.source
     supporting := art110Items.reading.supporting ++ [
       ⟨⟨.fromFamily family .v2023 110 "2",
         "慈善组织违反本法规定泄露国家秘密、商业秘密的，依照有关法律的规定予以处罚。"⟩,
        .relatedProvision, "第2款泄露国家秘密、商业秘密转致有关法律处罚。"⟩]
     methods := [.literal]
     conclusion := "第1款九项任一成立且逾期不改正时升级为停止活动并整改，本条对慈善组织本身不设行政罚款；第2款泄露国家秘密或商业秘密转致有关法律处罚。"
     scopeNote := "直接负责主管人员和责任人员的个人罚款另由第112条触发。"
     externalFacts := ["是否县级以上民政部门、第1款命中项、是否逾期不改正、是否泄露国家秘密或商业秘密。"] },
   fun isCountyPlusMca itemOpt failedToCure leakedStateOrTradeSecret =>
     let p1Hit := match itemOpt with
       | none => FactStatus.negated
       | some it => if art110Items.expected.contains it then isCountyPlusMca else .negated
     ⟨p1Hit, p1Hit.and failedToCure, leakedStateOrTradeSecret, false⟩⟩

theorem art110_base_sanction_complete_iff (mca : FactStatus) (item : Option Art110Item)
    (failedToCure leaked : FactStatus) :
    ((art110BaseSanction.expected mca item failedToCure leaked).orderCureWarnConfiscate = .established ↔
      item.isSome ∧ mca = .established) ∧
    ((art110BaseSanction.expected mca item failedToCure leaked).orderCureWarnConfiscate = .negated ↔
      item.isNone ∨ mca = .negated) ∧
    ((art110BaseSanction.expected mca item failedToCure leaked).orderStopActivityAndRectify = .established ↔
      item.isSome ∧ mca = .established ∧ failedToCure = .established) ∧
    ((art110BaseSanction.expected mca item failedToCure leaked).orderStopActivityAndRectify = .negated ↔
      item.isNone ∨ mca = .negated ∨ failedToCure = .negated) ∧
    ((art110BaseSanction.expected mca item failedToCure leaked).referToSecretLawPenalty = leaked) ∧
    ((art110BaseSanction.expected mca item failedToCure leaked).orgMonetaryFineAuthorized = false) := by
  cases item with
  | none =>
    cases mca <;> cases failedToCure <;> simp [art110BaseSanction, FactStatus.and]
  | some it =>
    cases it <;> cases mca <;> cases failedToCure <;>
      simp [art110BaseSanction, art110Items, FactStatus.and]

/-- 第 110 条第 3 款累犯吊销案情输入（使用 `TimePeriod.Ymd` 精确公历一年窗口）。 -/
@[legal_model] structure Art110RecidivismCase where
  firstViolationInPara1 : Bool
  firstViolationInPara2 : Bool
  firstHandledDay : Ymd
  secondViolationInPara1 : Bool
  secondViolationInPara2 : Bool
  secondViolationDay : Ymd
  otherSeriousCircumstance : Bool

@[legal_model] structure Art110RecidivismReadings where
  literal : Option Bool
  systematic : Option Bool

/-- 第 110 条第 3 款“前两款”vs“前款”并列多解释模型：
严格字面读法下紧邻“前款”仅指第 2 款（泄露国家秘密、商业秘密）；体系目的读法（或修法建议“前两款”）涵盖第 1 款与第 2 款。 -/
@[legal_model] def art110RecidivismReadings : LegalModel (Art110RecidivismCase → Art110RecidivismReadings) :=
  ⟨{ source := ⟨.fromFamily family .v2023 110 "3",
        "慈善组织有前两款规定的情形，经依法处理后一年内再出现前款规定的情形，或者有其他情节严重情形的，由县级以上人民政府民政部门吊销登记证书并予以公告。"⟩
     supporting := [
       ⟨art110Items.reading.source, .relatedProvision, "第1款九项违法情形。"⟩,
       ⟨⟨.fromFamily family .v2023 110 "2",
         "慈善组织违反本法规定泄露国家秘密、商业秘密的，依照有关法律的规定予以处罚。"⟩,
        .relatedProvision, "第2款泄露国家秘密、商业秘密（系第3款之紧邻“前款”）。"⟩]
     methods := [.literal, .systematic, .purposive]
     conclusion := "并列刻画第110条第3款严格紧邻字面读法与体系目的读法：在一年内重复实施第1款九项违法行为且无其他情节严重事由时，两口径得出相反结论。"
     scopeNote := "属待法学复核的条文跨款指代瑕疵线索，一年期间按公历周年计算。"
     assumptions := ["一年期由 TimePeriod.computePeriodEnd (.years 1) 计算，含届满当日；非法日期或时间倒挂返回 none。"] },
   fun c =>
     match withinCalendarYears 1 c.firstHandledDay c.secondViolationDay with
     | none => ⟨none, none⟩
     | some within1y =>
       let firstHit := c.firstViolationInPara1 || c.firstViolationInPara2
       let secondLiteralHit := c.secondViolationInPara2
       let secondSysHit := c.secondViolationInPara1 || c.secondViolationInPara2
       ⟨some ((firstHit && within1y && secondLiteralHit) || c.otherSeriousCircumstance),
        some ((firstHit && within1y && secondSysHit) || c.otherSeriousCircumstance)⟩⟩

/-- 第 110 条第 3 款“前两款”vs“前款”跨款指代分歧与精确公历一年边界定理：
1. 慈善组织因第 1 款违法于 2025-03-01 被依法处理，于 2026-02-28（一年内）再次实施第 1 款违法且无其他严重情节时，
   字面读法返回 `some false`、体系读法返回 `some true`，严格证成 `DisagreeOn`；
2. 在体系读法下，2026-03-01（满一公历年届满日）仍命中，2026-03-02（逾一年）不再命中。 -/
theorem art110_para3_qiankuan_vs_qianliangkuan_divergence :
    DisagreeOn (fun c : Art110RecidivismCase =>
        c.firstHandledDay.valid = true ∧ c.secondViolationDay.valid = true ∧
        !c.secondViolationDay.lt c.firstHandledDay = true)
      (fun c => (art110RecidivismReadings.expected c).literal = some true)
      (fun c => (art110RecidivismReadings.expected c).systematic = some true) ∧
    ((art110RecidivismReadings.expected ⟨true, false, ⟨2025, 3, 1⟩, true, false, ⟨2026, 3, 1⟩, false⟩).systematic = some true) ∧
    ((art110RecidivismReadings.expected ⟨true, false, ⟨2025, 3, 1⟩, true, false, ⟨2026, 3, 2⟩, false⟩).systematic = some false) := by
  refine ⟨?_, by decide, by decide⟩
  refine ⟨⟨true, false, ⟨2025, 3, 1⟩, true, false, ⟨2026, 2, 28⟩, false⟩,
    ⟨by decide, by decide, by decide⟩, ?_⟩
  right
  exact ⟨by decide, by decide⟩

/-! ## 第 111 条：募捐违法六项、财产退还收缴及吊销公募证五年禁申期 -/

@[legal_model, legal_non_action] inductive Art111Violation where
  | deceptionOrFabrication
  | forcedOrDisguisedApportionment
  | obstructsPublicOrderOrLivelihood
  | violatesArt26Cooperation
  | violatesArt27InternetPlatform
  | untimelyEmergencyAllocation
  deriving DecidableEq, Repr

@[legal_model] def art111Violations : LegalModel (List Art111Violation) :=
  ⟨{ source := ⟨.fromFamily family .v2023 111 "1",
        "慈善组织开展募捐活动有下列情形之一的，由县级以上人民政府民政部门予以警告，责令停止募捐活动；责令退还违法募集的财产，无法退还的，由民政部门予以收缴，转给其他慈善组织用于慈善目的；情节严重的，吊销公开募捐资格证书或者登记证书并予以公告，公开募捐资格证书被吊销的，五年内不得再次申请："⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 111 "1.1", "（一）通过虚构事实等方式欺骗、诱导募捐对象实施捐赠的；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨.fromFamily family .v2023 111 "1.2", "（二）向单位或者个人摊派或者变相摊派的；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨.fromFamily family .v2023 111 "1.3", "（三）妨碍公共秩序、企业生产经营或者居民生活的；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨.fromFamily family .v2023 111 "1.4", "（四）与不具有公开募捐资格的组织或者个人合作，违反本法第二十六条规定的；"⟩, .relatedProvision, "第4项（2023修正新增）。"⟩,
       ⟨⟨.fromFamily family .v2023 111 "1.5", "（五）通过互联网开展公开募捐，违反本法第二十七条规定的；"⟩, .relatedProvision, "第5项（2023修正新增）。"⟩,
       ⟨⟨.fromFamily family .v2023 111 "1.6", "（六）为应对重大突发事件开展公开募捐，不及时分配、使用募得款物的。"⟩, .relatedProvision, "第6项（2023修正新增）。"⟩]
     methods := [.literal]
     conclusion := "列举第111条六项违法募捐情形（含2023修正新增的合作募捐、互联网平台与应急款物不及时分配三项）。"
     scopeNote := "情节严重吊销公开募捐资格证书的，五年禁申期按精确公历周年计算。" },
   [.deceptionOrFabrication, .forcedOrDisguisedApportionment, .obstructsPublicOrderOrLivelihood,
    .violatesArt26Cooperation, .violatesArt27InternetPlatform, .untimelyEmergencyAllocation]⟩

@[legal_model] def art111ViolationTerms : LegalModel.EnumerationMapping art111Violations where
  entries := [
    ("通过虚构事实等方式欺骗、诱导募捐对象实施捐赠的", [.deceptionOrFabrication]),
    ("向单位或者个人摊派或者变相摊派的", [.forcedOrDisguisedApportionment]),
    ("妨碍公共秩序、企业生产经营或者居民生活的", [.obstructsPublicOrderOrLivelihood]),
    ("与不具有公开募捐资格的组织或者个人合作，违反本法第二十六条规定的", [.violatesArt26Cooperation]),
    ("通过互联网开展公开募捐，违反本法第二十七条规定的", [.violatesArt27InternetPlatform]),
    ("为应对重大突发事件开展公开募捐，不及时分配、使用募得款物的", [.untimelyEmergencyAllocation])]

@[legal_model] structure Art111ReapplyInput where
  violation : Art111Violation
  seriousRevokedPublicCert : Bool
  revocationDay : Ymd
  reapplyDay : Ymd
  fundsCanBeRefunded : Bool

@[legal_model] structure Art111SanctionOutcome where
  warnStopAndRefundOrConfiscate : Bool
  mcaConfiscatesUnrefundable : Bool
  barredFromReapplyingPublicCert : Option Bool
  deriving DecidableEq, Repr

@[legal_model] def art111FundraisingSanction :
    LegalModel (Art111ReapplyInput → Art111SanctionOutcome) :=
  ⟨{ source := art111Violations.reading.source
     supporting := art111Violations.reading.supporting
     methods := [.literal]
     conclusion := "违法募捐须警告、责令停止并退还财产（无法退还时由民政部门收缴转给其他慈善组织）；公募资格证书被吊销的，自吊销日起五个公历年内（含届满日）禁止再次申请。"
     scopeNote := "五年禁申期由 TimePeriod.computePeriodEnd (.years 5) 精确计算。" },
   fun x =>
     let hit := art111Violations.expected.contains x.violation
     let barred := if !x.seriousRevokedPublicCert then some false
       else withinCalendarYears 5 x.revocationDay x.reapplyDay
     ⟨hit, hit && !x.fundsCanBeRefunded, barred⟩⟩

theorem art111_five_year_reapply_bar_calendar :
    (art111FundraisingSanction.expected ⟨.untimelyEmergencyAllocation, true, ⟨2025, 1, 10⟩, ⟨2030, 1, 10⟩, false⟩) =
      ⟨true, true, some true⟩ ∧
    (art111FundraisingSanction.expected ⟨.untimelyEmergencyAllocation, true, ⟨2025, 1, 10⟩, ⟨2030, 1, 11⟩, true⟩) =
      ⟨true, false, some false⟩ := by
  decide

theorem art111_fundraising_sanction_complete_iff (x : Art111ReapplyInput) :
    (art111FundraisingSanction.expected x).warnStopAndRefundOrConfiscate = true ∧
    ((art111FundraisingSanction.expected x).mcaConfiscatesUnrefundable = true ↔
      x.fundsCanBeRefunded = false) ∧
    ((art111FundraisingSanction.expected x).barredFromReapplyingPublicCert =
      if x.seriousRevokedPublicCert then withinCalendarYears 5 x.revocationDay x.reapplyDay
      else some false) := by
  rcases x with ⟨v, rev, rday, aday, ref⟩
  cases v <;> cases rev <;> cases ref <;> simp [art111FundraisingSanction, art111Violations]

/-! ## 第 112 条：直接责任人员 2–20 万元罚款、1–5 年禁任与组织/个人首违不对称 -/

@[legal_model] structure Art112PersonalInput where
  triggeredByArt109Or110Or111 : Bool
  proposedFineFen : Nat
  serious : Bool
  proposedManagerBanYears : Nat
  banStartDay : Ymd
  checkDay : Ymd

@[legal_model] structure Art112PersonalOutcome where
  personalFineLawful : Bool
  managerBanLawful : Bool
  currentlyBarredFromManaging : Option Bool
  deriving DecidableEq, Repr

@[legal_model] def art112PersonalLiability :
    LegalModel (Art112PersonalInput → Art112PersonalOutcome) :=
  ⟨{ source := ⟨.fromFamily family .v2023 112 "1",
        "慈善组织有本法第一百零九条、第一百一十条、第一百一十一条规定情形的，由县级以上人民政府民政部门对直接负责的主管人员和其他直接责任人员处二万元以上二十万元以下罚款，并没收违法所得；情节严重的，禁止其一年至五年内担任慈善组织的管理人员。"⟩
     methods := [.literal, .systematic]
     conclusion := "只要慈善组织出现第109、110或111条规定情形，即可对直接负责主管人员和其他直接责任人员处 2 万元至 20 万元罚款并没收违法所得；情节严重的，另可在 1 至 5 个公历年幅度内禁止担任慈善组织管理人员。"
     scopeNote := "对比第110条第1款可知，首违时组织本身无罚款且须逾期不改正才停业，而第112条字面未以逾期不改正或情节严重作为个人2–20万元罚款的前置条件（执法裁量须另结合《行政处罚法》第33条与民发〔2025〕61号基准判断）。" },
   fun x =>
     let fineOk := x.triggeredByArt109Or110Or111 && in20kTo200kFineRangeFen x.proposedFineFen
     let banValid := x.triggeredByArt109Or110Or111 && x.serious &&
       decide (1 ≤ x.proposedManagerBanYears ∧ x.proposedManagerBanYears ≤ 5)
     let barredNow := if !banValid then some false
       else withinCalendarYears x.proposedManagerBanYears x.banStartDay x.checkDay
     ⟨fineOk, banValid, barredNow⟩⟩

/-- 第 112 条罚款精确界限、1–5 年禁任期及与第 110 条首违无组织罚款的不对称对比定理。 -/
theorem art112_fine_bounds_and_org_personal_asymmetry (fineFen : Nat) :
    ((art112PersonalLiability.expected ⟨true, fineFen, false, 0, ⟨2025, 1, 1⟩, ⟨2025, 1, 1⟩⟩).personalFineLawful = true ↔
      2_000_000 ≤ fineFen ∧ fineFen ≤ 20_000_000) ∧
    ((art110BaseSanction.expected .established (some .disclosureFailure) .negated .negated).orgMonetaryFineAuthorized = false ∧
     (art112PersonalLiability.expected ⟨true, 2_000_000, false, 0, ⟨2025, 1, 1⟩, ⟨2025, 1, 1⟩⟩).personalFineLawful = true) ∧
    ((art112PersonalLiability.expected ⟨true, 2_000_000, true, 5, ⟨2025, 5, 1⟩, ⟨2030, 5, 1⟩⟩).currentlyBarredFromManaging = some true) ∧
    ((art112PersonalLiability.expected ⟨true, 2_000_000, true, 6, ⟨2025, 5, 1⟩, ⟨2026, 5, 1⟩⟩).managerBanLawful = false) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  simp [art112PersonalLiability, in20kTo200kFineRangeFen]

theorem art112_personal_liability_complete_iff (x : Art112PersonalInput) :
    ((art112PersonalLiability.expected x).personalFineLawful = true ↔
      x.triggeredByArt109Or110Or111 = true ∧
      2_000_000 ≤ x.proposedFineFen ∧ x.proposedFineFen ≤ 20_000_000) ∧
    ((art112PersonalLiability.expected x).managerBanLawful = true ↔
      x.triggeredByArt109Or110Or111 = true ∧ x.serious = true ∧
      1 ≤ x.proposedManagerBanYears ∧ x.proposedManagerBanYears ≤ 5) ∧
    ((art112PersonalLiability.expected x).currentlyBarredFromManaging =
      if (art112PersonalLiability.expected x).managerBanLawful then
        withinCalendarYears x.proposedManagerBanYears x.banStartDay x.checkDay
      else some false) := by
  rcases x with ⟨trig, fine, ser, yrs, bday, cday⟩
  refine ⟨?_, ?_, ?_⟩
  · cases trig <;> simp [art112PersonalLiability, in20kTo200kFineRangeFen]
  · cases trig <;> cases ser <;> simp [art112PersonalLiability]
  · cases trig <;> cases ser <;>
      by_cases hy : 1 ≤ yrs ∧ yrs ≤ 5 <;>
      simp [art112PersonalLiability, hy] <;> omega

/-! ## 第 113–117 条：擅自公募与假冒骗财、平台三级管辖、票据及骗税/危安吊销 -/

/-- 第 113 条擅自公开募捐（情节严重处 2–20 万元罚款）与假借慈善骗财由公安机关查处。 -/
@[legal_model] structure Art113Input where
  unqualifiedPublicFundraising : Bool
  serious : Bool
  proposedFineFen : Nat
  fakeCharityFraud : Bool

@[legal_model] structure Art113Outcome where
  mcaWarnStopRefundOrConfiscate : Bool
  mcaFineLawful : Bool
  publicSecurityInvestigationTriggered : Bool
  deriving DecidableEq, Repr

@[legal_model] def art113UnauthorizedAndFraud : LegalModel (Art113Input → Art113Outcome) :=
  ⟨{ source := ⟨.fromFamily family .v2023 113 "1",
        "不具有公开募捐资格的组织或者个人擅自开展公开募捐的，由县级以上人民政府民政部门予以警告，责令停止募捐活动；责令退还违法募集的财产，无法退还的，由民政部门予以收缴，转给慈善组织用于慈善目的；情节严重的，对有关组织或者个人处二万元以上二十万元以下罚款。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 113 "2",
         "自然人、法人或者非法人组织假借慈善名义或者假冒慈善组织骗取财产的，由公安机关依法查处。"⟩,
        .relatedProvision, "第2款假借慈善骗取财产归公安机关管辖。"⟩]
     methods := [.literal]
     conclusion := "无公募资格擅自公开募捐由县级以上民政部门警告、停止、退还或收缴，仅情节严重时处 2–20 万元罚款；假借慈善骗取财产的由公安机关依法查处。"
     scopeNote := "第1款罚款仅适用于情节严重情形，区分于第112条对慈善组织责任人的一般罚款。" },
   fun x =>
     ⟨x.unqualifiedPublicFundraising,
      x.unqualifiedPublicFundraising && x.serious && in20kTo200kFineRangeFen x.proposedFineFen,
      x.fakeCharityFraud⟩⟩

theorem art113_fine_requires_serious (fineFen : Nat) :
    (art113UnauthorizedAndFraud.expected ⟨true, false, fineFen, false⟩).mcaFineLawful = false ∧
    ((art113UnauthorizedAndFraud.expected ⟨true, true, fineFen, false⟩).mcaFineLawful = true ↔
      2_000_000 ≤ fineFen ∧ fineFen ≤ 20_000_000) := by
  simp [art113UnauthorizedAndFraud, in20kTo200kFineRangeFen]

theorem art113_unauthorized_and_fraud_complete_iff (x : Art113Input) :
    ((art113UnauthorizedAndFraud.expected x).mcaWarnStopRefundOrConfiscate = x.unqualifiedPublicFundraising) ∧
    ((art113UnauthorizedAndFraud.expected x).mcaFineLawful = true ↔
      x.unqualifiedPublicFundraising = true ∧ x.serious = true ∧
      2_000_000 ≤ x.proposedFineFen ∧ x.proposedFineFen ≤ 20_000_000) ∧
    ((art113UnauthorizedAndFraud.expected x).publicSecurityInvestigationTriggered = x.fakeCharityFraud) := by
  rcases x with ⟨unq, ser, fine, fr⟩
  refine ⟨rfl, ?_, rfl⟩
  cases unq <;> cases ser <;> simp [art113UnauthorizedAndFraud, in20kTo200kFineRangeFen]

/-- 第 114 条三款平台及媒体责任（精确区分省级以上民政部门与国务院民政部门专属管辖）。 -/
@[legal_model] structure Art114Input where
  -- 第 1 款：指定互联网平台违反第 27 条
  designatedPlatformViolatesArt27 : FactStatus
  isProvincialOrAboveMca : FactStatus
  isStateCouncilMca : FactStatus
  overdueUncured : FactStatus
  -- 第 2 款：未经指定互联网服务提供者擅自提供服务
  undesignatedIspProvidesPublicFundraising : FactStatus
  isCountyOrAboveMca : FactStatus
  jointWithCacAndMiit : FactStatus
  -- 第 3 款：广播电视报刊网络服务商电信运营商未履行第 28 条验证义务
  mediaFailedVerification : FactStatus
  isMediaCompetentDept : FactStatus

@[legal_model] structure Art114Outcome where
  p1OrderCureLawful : FactStatus
  p1CancelDesignationLawful : FactStatus
  p2JointHandlingLawful : FactStatus
  p3PublicCriticismLawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art114PlatformAndMediaSanction : LegalModel (Art114Input → Art114Outcome) :=
  ⟨{ source := ⟨.fromFamily family .v2023 114 "1",
        "互联网公开募捐服务平台违反本法第二十七条规定的，由省级以上人民政府民政部门责令限期改正；逾期不改正的，由国务院民政部门取消指定。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 114 "2",
         "未经指定的互联网信息服务提供者擅自提供互联网公开募捐服务的，由县级以上人民政府民政部门责令限期改正；逾期不改正的，由县级以上人民政府民政部门会同网信、工业和信息化部门依法进行处理。"⟩,
        .relatedProvision, "第2款未经指定平台逾期不改由县级以上民政会同网信、工信部门处理。"⟩,
       ⟨⟨.fromFamily family .v2023 114 "3",
         "广播、电视、报刊以及网络服务提供者、电信运营商未依法履行验证义务的，由其主管部门责令限期改正，予以警告；逾期不改正的，予以通报批评。"⟩,
        .relatedProvision, "第3款媒体/网络/电信验证义务罚则。"⟩]
     methods := [.literal]
     conclusion := "第1款责令改正限省级以上民政部门，逾期取消指定专属国务院民政部门；第2款未经指定平台逾期由县级以上民政部门会同网信、工信部门处理；第3款媒体等逾期不改由其主管部门通报批评。"
     scopeNote := "不适用于第124条个人求助网络服务平台。"
     externalFacts := ["三类主体违法事实、逾期不改状态及执法机关层级与会同部门状态。"] },
   fun x =>
     ⟨x.designatedPlatformViolatesArt27.and x.isProvincialOrAboveMca,
      FactStatus.all [x.designatedPlatformViolatesArt27, x.overdueUncured, x.isStateCouncilMca],
      FactStatus.all [x.undesignatedIspProvidesPublicFundraising, x.overdueUncured,
        x.isCountyOrAboveMca, x.jointWithCacAndMiit],
      FactStatus.all [x.mediaFailedVerification, x.overdueUncured, x.isMediaCompetentDept]⟩⟩

theorem art114_provincial_and_state_council_competence (prov sc : FactStatus) :
    (art114PlatformAndMediaSanction.expected ⟨.established, prov, sc, .established, .negated, .established, .negated, .negated, .negated⟩).p1OrderCureLawful = prov ∧
    (art114PlatformAndMediaSanction.expected ⟨.established, prov, sc, .established, .negated, .established, .negated, .negated, .negated⟩).p1CancelDesignationLawful = sc := by
  cases prov <;> cases sc <;> decide

theorem art114_platform_and_media_complete_iff (x : Art114Input) :
    ((art114PlatformAndMediaSanction.expected x).p1OrderCureLawful = .established ↔
      x.designatedPlatformViolatesArt27 = .established ∧ x.isProvincialOrAboveMca = .established) ∧
    ((art114PlatformAndMediaSanction.expected x).p1OrderCureLawful = .negated ↔
      x.designatedPlatformViolatesArt27 = .negated ∨ x.isProvincialOrAboveMca = .negated) ∧
    ((art114PlatformAndMediaSanction.expected x).p1CancelDesignationLawful = .established ↔
      x.designatedPlatformViolatesArt27 = .established ∧ x.overdueUncured = .established ∧
      x.isStateCouncilMca = .established) ∧
    ((art114PlatformAndMediaSanction.expected x).p1CancelDesignationLawful = .negated ↔
      x.designatedPlatformViolatesArt27 = .negated ∨ x.overdueUncured = .negated ∨
      x.isStateCouncilMca = .negated) ∧
    ((art114PlatformAndMediaSanction.expected x).p2JointHandlingLawful = .established ↔
      x.undesignatedIspProvidesPublicFundraising = .established ∧ x.overdueUncured = .established ∧
      x.isCountyOrAboveMca = .established ∧ x.jointWithCacAndMiit = .established) ∧
    ((art114PlatformAndMediaSanction.expected x).p2JointHandlingLawful = .negated ↔
      x.undesignatedIspProvidesPublicFundraising = .negated ∨ x.overdueUncured = .negated ∨
      x.isCountyOrAboveMca = .negated ∨ x.jointWithCacAndMiit = .negated) ∧
    ((art114PlatformAndMediaSanction.expected x).p3PublicCriticismLawful = .established ↔
      x.mediaFailedVerification = .established ∧ x.overdueUncured = .established ∧
      x.isMediaCompetentDept = .established) ∧
    ((art114PlatformAndMediaSanction.expected x).p3PublicCriticismLawful = .negated ↔
      x.mediaFailedVerification = .negated ∨ x.overdueUncured = .negated ∨
      x.isMediaCompetentDept = .negated) := by
  simp [art114PlatformAndMediaSanction, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 115–117 条：票据/证明/反馈违约、骗税与危害国家安全/公共利益（对比第 116 与 117 条吊销门槛）。 -/
@[legal_model] structure Art115To117Input where
  isCountyPlusMca : FactStatus
  -- 第 115 条
  failedReceiptOrVolunteerCertOrFeedback : FactStatus
  overdueUncured : FactStatus
  -- 第 116 条
  taxFraud : FactStatus
  taxFraudSerious : FactStatus
  -- 第 117 条
  endangersNationalSecurityOrPublicInterest : FactStatus

@[legal_model] structure Art115To117Outcome where
  art115StopActivity : FactStatus
  art116RevokeRegistration : FactStatus
  art117RevokeRegistration : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art115To117Sanctions : LegalModel (Art115To117Input → Art115To117Outcome) :=
  ⟨{ source := ⟨.fromFamily family .v2023 115 "1",
        "慈善组织不依法向捐赠人开具捐赠票据、不依法向志愿者出具志愿服务记录证明或者不及时主动向捐赠人反馈有关情况的，由县级以上人民政府民政部门予以警告，责令限期改正；逾期不改正的，责令限期停止活动。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 116 "1",
         "慈善组织弄虚作假骗取税收优惠的，由税务机关依法查处；情节严重的，由县级以上人民政府民政部门吊销登记证书并予以公告。"⟩,
        .relatedProvision, "第116条骗取税收优惠情节严重方可吊销登记证书。"⟩,
       ⟨⟨.fromFamily family .v2023 117 "1",
         "慈善组织从事、资助危害国家安全或者社会公共利益活动的，由有关机关依法查处，由县级以上人民政府民政部门吊销登记证书并予以公告。"⟩,
        .relatedProvision, "第117条危害国家安全或社会公共利益直接吊销登记证书（不要求另行认定情节严重）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第115条须逾期不改正方责令限期停止活动；第116条骗税须情节严重方吊销登记证书；第117条危害国家安全或社会公共利益即直接触发民政部门吊销登记证书并公告。"
     scopeNote := "第116条税务机关查处与第117条有关机关查处分别并行适用。"
     externalFacts := ["机关层级、三类违法事实、逾期不改及骗税情节严重认定。"] },
   fun x =>
     ⟨FactStatus.all [x.isCountyPlusMca, x.failedReceiptOrVolunteerCertOrFeedback, x.overdueUncured],
      FactStatus.all [x.isCountyPlusMca, x.taxFraud, x.taxFraudSerious],
      x.isCountyPlusMca.and x.endangersNationalSecurityOrPublicInterest⟩⟩

theorem art115_overdue_stop_activity_iff (x : Art115To117Input) :
    ((art115To117Sanctions.expected x).art115StopActivity = .established ↔
      x.isCountyPlusMca = .established ∧ x.failedReceiptOrVolunteerCertOrFeedback = .established ∧
      x.overdueUncured = .established) ∧
    ((art115To117Sanctions.expected x).art115StopActivity = .negated ↔
      x.isCountyPlusMca = .negated ∨ x.failedReceiptOrVolunteerCertOrFeedback = .negated ∨
      x.overdueUncured = .negated) := by
  constructor <;> simp [art115To117Sanctions, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art117_national_security_mandatory_revocation_iff (x : Art115To117Input) :
    ((art115To117Sanctions.expected x).art117RevokeRegistration = .established ↔
      x.isCountyPlusMca = .established ∧ x.endangersNationalSecurityOrPublicInterest = .established) ∧
    ((art115To117Sanctions.expected x).art117RevokeRegistration = .negated ↔
      x.isCountyPlusMca = .negated ∨ x.endangersNationalSecurityOrPublicInterest = .negated) :=
  ⟨FactStatus.and_eq_established_iff x.isCountyPlusMca x.endangersNationalSecurityOrPublicInterest,
   FactStatus.and_eq_negated_iff x.isCountyPlusMca x.endangersNationalSecurityOrPublicInterest⟩

theorem art116_tax_fraud_revocation_iff (x : Art115To117Input) :
    ((art115To117Sanctions.expected x).art116RevokeRegistration = .established ↔
      x.isCountyPlusMca = .established ∧ x.taxFraud = .established ∧
      x.taxFraudSerious = .established) ∧
    ((art115To117Sanctions.expected x).art116RevokeRegistration = .negated ↔
      x.isCountyPlusMca = .negated ∨ x.taxFraud = .negated ∨
      x.taxFraudSerious = .negated) := by
  constructor <;> simp [art115To117Sanctions, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art116_vs_art117_revocation_threshold :
    (art115To117Sanctions.expected ⟨.established, .negated, .negated, .established, .negated, .negated⟩).art116RevokeRegistration = .negated ∧
    (art115To117Sanctions.expected ⟨.established, .negated, .negated, .negated, .negated, .established⟩).art117RevokeRegistration = .established ∧
    (art115To117Sanctions.expected ⟨.established, .established, .negated, .negated, .negated, .negated⟩).art115StopActivity = .negated ∧
    (art115To117Sanctions.expected ⟨.established, .established, .established, .negated, .negated, .negated⟩).art115StopActivity = .established := by
  decide

/-! ## 第 118 条：慈善信托五项违法处罚与第 48 条变更重备义务罚则缺口 -/

@[legal_model, legal_non_action] inductive Art118TrustViolation where
  | nonCharitableUse
  | relatedPartyBeneficiary
  | missingAnnualMcaReport
  | spendingOrManagementStandardViolation
  | disclosureFailure
  deriving DecidableEq, Repr

@[legal_model] def art118TrustViolations : LegalModel (List Art118TrustViolation) :=
  ⟨{ source := ⟨.fromFamily family .v2023 118 "1",
        "慈善信托的委托人、受托人有下列情形之一的，由县级以上人民政府民政部门责令限期改正，予以警告，并没收违法所得；对直接负责的主管人员和其他直接责任人员处二万元以上二十万元以下罚款："⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 118 "1.1", "（一）将信托财产及其收益用于非慈善目的的；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨.fromFamily family .v2023 118 "1.2", "（二）指定或者变相指定委托人、受托人及其工作人员的利害关系人作为受益人的；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨.fromFamily family .v2023 118 "1.3", "（三）未按照规定将信托事务处理情况及财务状况向民政部门报告的；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨.fromFamily family .v2023 118 "1.4", "（四）违反慈善信托的年度支出或者管理费用标准的；"⟩, .relatedProvision, "第4项（2023修正新增）。"⟩,
       ⟨⟨.fromFamily family .v2023 118 "1.5", "（五）未依法履行信息公开义务的。"⟩, .relatedProvision, "第5项。"⟩]
     methods := [.literal]
     conclusion := "第118条对慈善信托委托人、受托人实行封闭五项列举（无“其他违反本法规定的情形”兜底项），未涵摄第48条变更受托人后七日内重新备案义务。"
     scopeNote := "第45条首次未备案有第45条第2款“不享受税收优惠”的专门后果，而第48条变更后逾期未重新备案在慈善法内既无第45条第2款后果亦未列入第118条。" },
   [.nonCharitableUse, .relatedPartyBeneficiary, .missingAnnualMcaReport,
    .spendingOrManagementStandardViolation, .disclosureFailure]⟩

@[legal_model] def art118TrustViolationTerms :
    LegalModel.EnumerationMapping art118TrustViolations where
  entries := [
    ("将信托财产及其收益用于非慈善目的的", [.nonCharitableUse]),
    ("指定或者变相指定委托人、受托人及其工作人员的利害关系人作为受益人的", [.relatedPartyBeneficiary]),
    ("未按照规定将信托事务处理情况及财务状况向民政部门报告的", [.missingAnnualMcaReport]),
    ("违反慈善信托的年度支出或者管理费用标准的", [.spendingOrManagementStandardViolation]),
    ("未依法履行信息公开义务的", [.disclosureFailure])]

@[legal_model] def art118TrustSanction :
    LegalModel (Option Art118TrustViolation → Nat → Bool × Bool) :=
  ⟨{ source := art118TrustViolations.reading.source
     supporting := art118TrustViolations.reading.supporting
     methods := [.literal]
     conclusion := "命中五项封闭清单之一即触发责令限期改正、警告、没收违法所得及对直接责任人员 2–20 万元罚款；未命中五项（如仅违反第48条7日重新备案义务，输入 none）时无法依第118条处罚。"
     scopeNote := "第118条封闭列举结构对第48条的义务—罚则缺口属待法学复核线索。" },
   fun violOpt proposedPersonalFineFen =>
     match violOpt with
     | none => (false, false)
     | some v =>
       let hit := art118TrustViolations.expected.contains v
       (hit, hit && in20kTo200kFineRangeFen proposedPersonalFineFen)⟩

theorem art118_closed_list_and_fine_bounds (v : Art118TrustViolation) (fineFen : Nat) :
    (art118TrustSanction.expected none fineFen = (false, false)) ∧
    ((art118TrustSanction.expected (some v) fineFen).2 = true ↔
      2_000_000 ≤ fineFen ∧ fineFen ≤ 20_000_000) := by
  cases v <;> simp [art118TrustSanction, art118TrustViolations, in20kTo200kFineRangeFen]

theorem art118_trust_sanction_complete_iff (v : Option Art118TrustViolation) (fineFen : Nat) :
    ((art118TrustSanction.expected v fineFen).1 = true ↔ v.isSome) ∧
    ((art118TrustSanction.expected v fineFen).2 = true ↔
      v.isSome ∧ 2_000_000 ≤ fineFen ∧ fineFen ≤ 20_000_000) := by
  cases v with
  | none => simp [art118TrustSanction]
  | some x => cases x <;> simp [art118TrustSanction, art118TrustViolations, in20kTo200kFineRangeFen]

/-! ## 第 119–121 条：慈善服务民事赔偿追偿补偿、公职追责六项与治安刑事衔接 -/

/-- 第 119 条慈善服务民事赔偿、志愿者故意/重大过失追偿及不可抗力适当补偿。 -/
@[legal_model] structure ServiceTortInput where
  -- 第 1 款：受益人或第三人受损
  thirdPartyHarmed : FactStatus
  charityFault : FactStatus
  volunteerOrdinaryNegligence : FactStatus
  volunteerIntentOrGrossNegligence : FactStatus
  -- 第 2 款：志愿者受损
  volunteerHarmed : FactStatus
  volunteerHarmedByCharityFault : FactStatus
  volunteerHarmedByForceMajeure : FactStatus

@[legal_model] structure ServiceTortOutcome where
  charityLiableToThirdParty : FactStatus
  charityHasRecourseAgainstVolunteer : FactStatus
  charityLiableDamagesToVolunteer : FactStatus
  charityAppropriateCompToVolunteer : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art119ServiceCivilLiability :
    LegalModel (ServiceTortInput → ServiceTortOutcome) :=
  ⟨{ source := ⟨.fromFamily family .v2023 119 "1",
        "慈善服务过程中，因慈善组织或者志愿者过错造成受益人、第三人损害的，慈善组织依法承担赔偿责任；损害是由志愿者故意或者重大过失造成的，慈善组织可以向其追偿。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 119 "2",
         "志愿者在参与慈善服务过程中，因慈善组织过错受到损害的，慈善组织依法承担赔偿责任；损害是由不可抗力造成的，慈善组织应当给予适当补偿。"⟩,
        .relatedProvision, "第2款志愿者受损的过错赔偿与不可抗力适当补偿。"⟩]
     methods := [.literal]
     conclusion := "慈善组织对受益人/第三人因组织或志愿者过错所受损害承担替代赔偿责任，仅在志愿者故意或重大过失时享有追偿权（一般过失不得追偿）；志愿者自身受损时，组织过错触发赔偿责任，不可抗力触发适当补偿义务。"
     scopeNote := "区分侵权全额赔偿责任与公平性的适当补偿义务。"
     externalFacts := ["受害主体、慈善组织过错、志愿者一般过失与故意/重大过失、不可抗力事实。"] },
   fun x =>
     let anyFault := x.charityFault.or (x.volunteerOrdinaryNegligence.or x.volunteerIntentOrGrossNegligence)
     ⟨x.thirdPartyHarmed.and anyFault,
      x.thirdPartyHarmed.and x.volunteerIntentOrGrossNegligence,
      x.volunteerHarmed.and x.volunteerHarmedByCharityFault,
      x.volunteerHarmed.and x.volunteerHarmedByForceMajeure⟩⟩

/-- 第 119 条追偿边界定理：志愿者仅具一般过失致受益人或第三人受损时，慈善组织对外担责但无权向志愿者追偿；
志愿者因不可抗力受损且慈善组织无过错时，触发适当补偿而非过错赔偿。 -/
theorem art119_ordinary_negligence_no_recourse_and_force_majeure :
    let s1 : ServiceTortInput := ⟨.established, .negated, .established, .negated, .negated, .negated, .negated⟩
    let s2 : ServiceTortInput := ⟨.negated, .negated, .negated, .negated, .established, .negated, .established⟩
    (art119ServiceCivilLiability.expected s1).charityLiableToThirdParty = .established ∧
    (art119ServiceCivilLiability.expected s1).charityHasRecourseAgainstVolunteer = .negated ∧
    (art119ServiceCivilLiability.expected s2).charityLiableDamagesToVolunteer = .negated ∧
    (art119ServiceCivilLiability.expected s2).charityAppropriateCompToVolunteer = .established := by
  decide

theorem art119_service_civil_liability_complete_iff (x : ServiceTortInput) :
    ((art119ServiceCivilLiability.expected x).charityLiableToThirdParty = .established ↔
      x.thirdPartyHarmed = .established ∧
      (x.charityFault = .established ∨ x.volunteerOrdinaryNegligence = .established ∨
       x.volunteerIntentOrGrossNegligence = .established)) ∧
    ((art119ServiceCivilLiability.expected x).charityLiableToThirdParty = .negated ↔
      x.thirdPartyHarmed = .negated ∨
      (x.charityFault = .negated ∧ x.volunteerOrdinaryNegligence = .negated ∧
       x.volunteerIntentOrGrossNegligence = .negated)) ∧
    ((art119ServiceCivilLiability.expected x).charityHasRecourseAgainstVolunteer = .established ↔
      x.thirdPartyHarmed = .established ∧ x.volunteerIntentOrGrossNegligence = .established) ∧
    ((art119ServiceCivilLiability.expected x).charityHasRecourseAgainstVolunteer = .negated ↔
      x.thirdPartyHarmed = .negated ∨ x.volunteerIntentOrGrossNegligence = .negated) ∧
    ((art119ServiceCivilLiability.expected x).charityLiableDamagesToVolunteer = .established ↔
      x.volunteerHarmed = .established ∧ x.volunteerHarmedByCharityFault = .established) ∧
    ((art119ServiceCivilLiability.expected x).charityLiableDamagesToVolunteer = .negated ↔
      x.volunteerHarmed = .negated ∨ x.volunteerHarmedByCharityFault = .negated) ∧
    ((art119ServiceCivilLiability.expected x).charityAppropriateCompToVolunteer = .established ↔
      x.volunteerHarmed = .established ∧ x.volunteerHarmedByForceMajeure = .established) ∧
    ((art119ServiceCivilLiability.expected x).charityAppropriateCompToVolunteer = .negated ↔
      x.volunteerHarmed = .negated ∨ x.volunteerHarmedByForceMajeure = .negated) := by
  simp [art119ServiceCivilLiability,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_or_established_iff, factStatus_or_negated_iff]

/-- 第 120 条政府民政等部门及其工作人员六项失职追责。 -/
@[legal_model, legal_non_action] inductive Art120OfficialMisconduct where
  | govDisclosureFailure
  | forcedApportionmentOrDesignation
  | failureToSupervise
  | unlawfulCoercionOrPenalty
  | embezzlesCharityAssets
  | otherAbuseNeglectMalpractice
  deriving DecidableEq, Repr

@[legal_model] def art120OfficialMisconducts : LegalModel (List Art120OfficialMisconduct) :=
  ⟨{ source := ⟨.fromFamily family .v2023 120 "1",
        "县级以上人民政府民政部门和其他有关部门及其工作人员有下列情形之一的，由上级机关或者监察机关责令改正；依法应当给予处分的，由任免机关或者监察机关对直接负责的主管人员和其他直接责任人员给予处分："⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 120 "1.1", "（一）未依法履行信息公开义务的；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨.fromFamily family .v2023 120 "1.2", "（二）摊派或者变相摊派捐赠任务，强行指定志愿者、慈善组织提供服务的；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨.fromFamily family .v2023 120 "1.3", "（三）未依法履行监督管理职责的；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨.fromFamily family .v2023 120 "1.4", "（四）违法实施行政强制措施和行政处罚的；"⟩, .relatedProvision, "第4项。"⟩,
       ⟨⟨.fromFamily family .v2023 120 "1.5", "（五）私分、挪用、截留或者侵占慈善财产的；"⟩, .relatedProvision, "第5项。"⟩,
       ⟨⟨.fromFamily family .v2023 120 "1.6", "（六）其他滥用职权、玩忽职守、徇私舞弊的行为。"⟩, .relatedProvision, "第6项。"⟩]
     methods := [.literal]
     conclusion := "列举县级以上民政等有关部门及其工作人员六类违法失职情形，由上级机关或监察机关责令改正，并由任免机关或监察机关依法给予处分。"
     scopeNote := "第6项为滥用职权、玩忽职守、徇私舞弊兜底。" },
   [.govDisclosureFailure, .forcedApportionmentOrDesignation, .failureToSupervise,
    .unlawfulCoercionOrPenalty, .embezzlesCharityAssets, .otherAbuseNeglectMalpractice]⟩

@[legal_model] def art120OfficialMisconductTerms :
    LegalModel.EnumerationMapping art120OfficialMisconducts where
  entries := [
    ("未依法履行信息公开义务的", [.govDisclosureFailure]),
    ("摊派或者变相摊派捐赠任务，强行指定志愿者、慈善组织提供服务的", [.forcedApportionmentOrDesignation]),
    ("未依法履行监督管理职责的", [.failureToSupervise]),
    ("违法实施行政强制措施和行政处罚的", [.unlawfulCoercionOrPenalty]),
    ("私分、挪用、截留或者侵占慈善财产的", [.embezzlesCharityAssets]),
    ("其他滥用职权、玩忽职守、徇私舞弊的行为", [.otherAbuseNeglectMalpractice])]

@[legal_model] def art120OfficialSanction :
    LegalModel (Option Art120OfficialMisconduct → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art120OfficialMisconducts.reading.source
     supporting := art120OfficialMisconducts.reading.supporting
     methods := [.literal]
     conclusion := "依次输出责令改正（上级机关或监察机关）及依法给予处分（任免机关或监察机关）。"
     scopeNote := "构成犯罪的另依第121条追究刑事责任。"
     externalFacts := ["是否命中六类公职违法情形、是否依法应当给予处分。"] },
   fun mOpt warrantsDiscipline =>
     match mOpt with
     | none => (.negated, .negated)
     | some m =>
       if art120OfficialMisconducts.expected.contains m then (.established, warrantsDiscipline)
       else (.negated, .negated)⟩

theorem art120_official_sanction_iff (m : Art120OfficialMisconduct) (d : FactStatus) :
    art120OfficialSanction.expected (some m) d = (.established, d) := by
  cases m <;> cases d <;> decide

theorem art120_official_sanction_complete_iff (m : Option Art120OfficialMisconduct) (d : FactStatus) :
    ((art120OfficialSanction.expected m d).1 = .established ↔ m.isSome) ∧
    ((art120OfficialSanction.expected m d).1 = .negated ↔ m.isNone) ∧
    ((art120OfficialSanction.expected m d).2 = .established ↔ m.isSome ∧ d = .established) ∧
    ((art120OfficialSanction.expected m d).2 = .negated ↔ m.isNone ∨ d = .negated) := by
  cases m with
  | none => cases d <;> decide
  | some x => cases x <;> cases d <;> decide

/-- 第 121 条违反本法与治安管理处罚及刑事责任的双向衔接。 -/
@[legal_model] def art121SecurityAndCriminalBridge :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 121 "1",
        "违反本法规定，构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "以违反本法为前提，构成违反治安管理行为由公安机关给予治安管理处罚，构成犯罪依法追究刑事责任。"
     scopeNote := "未违反本法时，不经由本条转致治安或刑事责任。"
     externalFacts := ["是否违反本法规定、是否构成违反治安管理行为、是否构成犯罪。"] },
   fun violatesCharityLaw isPublicSecurityOffense isCrime =>
     (violatesCharityLaw.and isPublicSecurityOffense, violatesCharityLaw.and isCrime)⟩

theorem art121_bridge_iff (v s c : FactStatus) :
    ((art121SecurityAndCriminalBridge.expected v s c).1 = .established ↔
      v = .established ∧ s = .established) ∧
    ((art121SecurityAndCriminalBridge.expected v s c).1 = .negated ↔
      v = .negated ∨ s = .negated) ∧
    ((art121SecurityAndCriminalBridge.expected v s c).2 = .established ↔
      v = .established ∧ c = .established) ∧
    ((art121SecurityAndCriminalBridge.expected v s c).2 = .negated ↔
      v = .negated ∨ c = .negated) :=
  ⟨FactStatus.and_eq_established_iff v s, FactStatus.and_eq_negated_iff v s,
   FactStatus.and_eq_established_iff v c, FactStatus.and_eq_negated_iff v c⟩

-- 纯内核回归验证
example : (art110RecidivismReadings.expected ⟨true, false, ⟨2025, 3, 1⟩, true, false, ⟨2026, 2, 28⟩, false⟩).literal = some false ∧
    (art110RecidivismReadings.expected ⟨true, false, ⟨2025, 3, 1⟩, true, false, ⟨2026, 2, 28⟩, false⟩).systematic = some true ∧
    (art110RecidivismReadings.expected ⟨false, true, ⟨2025, 3, 1⟩, false, true, ⟨2026, 2, 28⟩, false⟩).literal = some true := by
  decide

end CnLaw.Semantics.Social.CharityLaw.LegalLiability
