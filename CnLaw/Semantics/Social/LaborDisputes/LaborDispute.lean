import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition
import CnLaw.Generated.Social.LaborDisputeInterp1
import CnLaw.Generated.Social.LaborDisputeInterp2
import CnLaw.Generated.Social.PublicInstitutionServiceReply
import CnLaw.Generated.Social.WorkInjuryAdminInterp

/-!
# 劳动争议司法解释：小范围文字规则

本模块只把已认定事实连接到特定条款的规则分支；`outsideModeledRule` 不是否定
请求。日历、证明力、案件时际适用和裁量均由调用者认定。本模块不认定劳动关系，
不判断案件胜负。法条原文见对应 corpus 文档。
-/

namespace CnLaw.Semantics.LaborDispute

open CnLaw

namespace WageIOU

/- 法释〔2020〕26号第十五条（2021-01-01 施行）。
限劳动者直接起诉追索欠薪。欠条是否为用人单位的工资欠条且用作证据、
诉请涉及哪些劳动关系其他争议，均由外部核定。 -/
theorem article15_source :
    (TextPosition.ofPath? Generated.corpusDigest? Generated.LaborDisputeInterp1.sec_15
      [1]).isSome = true := by decide

inductive AdditionalDispute where
  | confirmEmployment
  | otherLaborDispute
  deriving DecidableEq, Repr

inductive Outcome where
  | acceptAsOrdinaryCivilWageArrears
  | outsideArticle15
  deriving DecidableEq, Repr

/-- 以正整数分记录追索额。条文本身没有金额门槛，未适用本条时不判断其他受理途径。 -/
def route (_claimedFen : { n : Nat // 0 < n }) (usesEmployerWageIOU : Bool)
    (additional : List AdditionalDispute) : Outcome :=
  match usesEmployerWageIOU, additional with
  | true, [] => .acceptAsOrdinaryCivilWageArrears
  | _, _ => .outsideArticle15

theorem accept_iff (amount evidence additional) :
    route amount evidence additional = .acceptAsOrdinaryCivilWageArrears ↔
      evidence = true ∧ additional = [] := by
  cases evidence <;> cases additional <;> simp [route]

theorem outside_iff (amount evidence additional) :
    route amount evidence additional = .outsideArticle15 ↔
      evidence = false ∨ additional ≠ [] := by
  cases evidence <;> cases additional <;> simp [route]

theorem confirmation_excludes (amount evidence additional)
    (h : AdditionalDispute.confirmEmployment ∈ additional) :
    route amount evidence additional = .outsideArticle15 := by
  apply (outside_iff ..).mpr
  exact Or.inr (List.ne_nil_of_mem h)

theorem amount_independent (a b evidence additional) :
    route a evidence additional = route b evidence additional := rfl

theorem wage_iou_examples :
    route ⟨2_000_000, by decide⟩ true [] = .acceptAsOrdinaryCivilWageArrears ∧
    route ⟨2_000_000, by decide⟩ true [.confirmEmployment] = .outsideArticle15 ∧
    route ⟨2_000_000, by decide⟩ false [] = .outsideArticle15 := by decide

end WageIOU

/-- 仅作规范快照的有效状态；`day` 是有效日历日期的 YYYYMMDD 表示，
不是案件发生日、受理日或裁判日的选择器。2021-01-01 施行前返回 `none`
（尚未施行，区别于已施行规范中的“保留”条文）。 -/
def interp1Article32ParagraphStatus (paragraph day : Nat) : Option Status :=
  if paragraph != 1 && paragraph != 2 then none
  else if day < 20210101 then none
  else if paragraph == 1 && day ≥ 20250901 then some .repealed
  else some .inForce

theorem repeal_boundary :
    interp1Article32ParagraphStatus 1 20201231 = none ∧
    interp1Article32ParagraphStatus 1 20210101 = some .inForce ∧
    interp1Article32ParagraphStatus 1 20250831 = some .inForce ∧
    interp1Article32ParagraphStatus 1 20250901 = some .repealed ∧
    interp1Article32ParagraphStatus 2 20250901 = some .inForce := by decide

theorem repeal_preserves_paragraph_two (day : Nat) (h : day ≥ 20210101) :
    interp1Article32ParagraphStatus 2 day = some .inForce := by
  have h' : ¬day < 20210101 := by omega
  simp [interp1Article32ParagraphStatus, h']

theorem repeal_paragraph_one_from_20250901 (day : Nat) (h : day ≥ 20250901) :
    interp1Article32ParagraphStatus 1 day = some .repealed := by
  have h1 : ¬day < 20210101 := by omega
  simp [interp1Article32ParagraphStatus, h1, h]

theorem release_snapshot_marks_only_repealed_paragraph :
    CnLaw.Generated.LaborDisputeInterp1.sec_32.live "" = true ∧
    CnLaw.Generated.LaborDisputeInterp1.sec_32.live "1" = false ∧
    CnLaw.Generated.LaborDisputeInterp1.sec_32.live "2" = true := by decide

inductive TextOutcome where
  | supportsSpecifiedRequest
  | rejectsSpecifiedGround
  | judicialAssessment
  | outsideModeledRule
  deriving DecidableEq, Repr

inductive ContinuationWageResult where
  | payNormalWages (amountFen : Nat)
  | apportionMutualFault
  | outsideModeledRule
  deriving DecidableEq, Repr

/-- 解释（二）第十八条：已认定属违法解除或终止、劳动合同可以继续履行且劳动者
请求支付期间工资时，若非双方均有过错（`bothAtFault = false`）按外部已核定期间
的正常工资明细求和；若双方对于解除或终止都有过错（第 18 条第 2 款），交由裁判者
确定各自相应责任（`apportionMutualFault`），不在此计算日历、扣减或过错比例。 -/
def continuationWageDecision (unlawful canContinue wageRequested bothAtFault : Bool)
    (normalWagesForPeriodFen : List Nat) : ContinuationWageResult :=
  if unlawful && canContinue && wageRequested then
    if bothAtFault then .apportionMutualFault
    else .payNormalWages normalWagesForPeriodFen.sum
  else .outsideModeledRule

def continuationWagesFen (unlawful canContinue wageRequested bothAtFault : Bool)
    (normalWagesForPeriodFen : List Nat) : Option Nat :=
  match continuationWageDecision unlawful canContinue wageRequested bothAtFault normalWagesForPeriodFen with
  | .payNormalWages amt => some amt
  | .apportionMutualFault | .outsideModeledRule => none

theorem continuation_does_not_apportion_mutual_fault (wages : List Nat) :
    continuationWageDecision true true true true wages = .apportionMutualFault ∧
    continuationWagesFen true true true true wages = none := by
  simp [continuationWageDecision, continuationWagesFen]

theorem continuation_requires_all_statutory_premises
    (unlawful canContinue wageRequested bothAtFault : Bool) (wages : List Nat)
    (h : (unlawful && canContinue && wageRequested) = false) :
    continuationWageDecision unlawful canContinue wageRequested bothAtFault wages = .outsideModeledRule := by
  simp [continuationWageDecision, h]

theorem continuation_wages_example :
    continuationWageDecision true true true false [41000, 39000, 42000] = .payNormalWages 122000 ∧
    continuationWagesFen true true true false [41000, 39000, 42000] = some 122000 ∧
    continuationWageDecision true false true false [41000] = .outsideModeledRule := by decide

/-- 解释（二）第十九条：以已认定存在约定/承诺、未依法缴纳、依《劳动合同法》
第 38 条第 1 款第 3 项请求解除并支付经济补偿、依法补缴、用人单位已支付社会保险费补偿
及请求返还等为独立布尔输入，严格按条文“有前款规定情形”区分三项结论。 -/
structure SocialInsuranceFacts where
  waiverAgreementOrPromise : Bool
  employerUnlawfullyUnpaid : Bool
  employeeInvokes38_1_3AndRequestsCompensation : Bool
  employerLawfullyPaidArrears : Bool
  employerPaidContributionCompensation : Bool
  employerRequestsContributionCompensationBack : Bool
  deriving DecidableEq, Repr

def socialWaiverInvalid (f : SocialInsuranceFacts) : Bool :=
  f.waiverAgreementOrPromise

def socialTerminationCompensation (f : SocialInsuranceFacts) : TextOutcome :=
  if f.employerUnlawfullyUnpaid && f.employeeInvokes38_1_3AndRequestsCompensation
  then .supportsSpecifiedRequest else .outsideModeledRule

def socialContributionCompensationReturn (f : SocialInsuranceFacts) : TextOutcome :=
  if f.waiverAgreementOrPromise &&
      f.employerUnlawfullyUnpaid &&
      f.employeeInvokes38_1_3AndRequestsCompensation &&
      f.employerLawfullyPaidArrears &&
      f.employerPaidContributionCompensation &&
      f.employerRequestsContributionCompensationBack
  then .supportsSpecifiedRequest else .outsideModeledRule

theorem social_waiver_invalid_even_without_return (f : SocialInsuranceFacts)
    (hwaiver : f.waiverAgreementOrPromise = true)
    (hnopay : f.employerLawfullyPaidArrears = false) :
    socialWaiverInvalid f = true ∧
    socialContributionCompensationReturn f = .outsideModeledRule := by
  simp [socialWaiverInvalid, socialContributionCompensationReturn, hwaiver, hnopay]

theorem social_return_requires_prior_paragraph_and_arrears (f : SocialInsuranceFacts)
    (h : socialContributionCompensationReturn f = .supportsSpecifiedRequest) :
    f.waiverAgreementOrPromise = true ∧
    f.employerUnlawfullyUnpaid = true ∧
    f.employeeInvokes38_1_3AndRequestsCompensation = true ∧
    f.employerLawfullyPaidArrears = true ∧
    f.employerPaidContributionCompensation = true ∧
    f.employerRequestsContributionCompensationBack = true := by
  unfold socialContributionCompensationReturn at h
  by_cases hc :
      (f.waiverAgreementOrPromise &&
        f.employerUnlawfullyUnpaid &&
        f.employeeInvokes38_1_3AndRequestsCompensation &&
        f.employerLawfullyPaidArrears &&
        f.employerPaidContributionCompensation &&
        f.employerRequestsContributionCompensationBack) = true
  · simp only [Bool.and_eq_true] at hc
    exact ⟨hc.1.1.1.1.1, hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
  · simp [hc] at h

theorem social_waiver_alone_does_not_grant_return :
    socialWaiverInvalid ⟨true, false, false, false, false, false⟩ = true ∧
    socialTerminationCompensation ⟨true, false, false, false, false, false⟩ = .outsideModeledRule ∧
    socialContributionCompensationReturn ⟨true, true, false, true, true, true⟩ =
      .outsideModeledRule := by decide

theorem social_compensation_and_return_are_separate :
    socialTerminationCompensation ⟨false, true, true, false, false, false⟩ =
      .supportsSpecifiedRequest ∧
    socialContributionCompensationReturn ⟨true, true, true, true, true, true⟩ =
      .supportsSpecifiedRequest := by decide

/-- 解释（二）第二十条输入：按一/二审阶段与再审阶段分别接收与各款对应的已认定事实，
避免交叉阶段携带无关参数。这里不计算仲裁时效期间。 -/
inductive LimitationDefenseQuery where
  | firstOrSecondInstance (omittedDueToOwnReason newEvidenceProvesExpiry : Bool)
  | retrial (previouslyRaisedUnderParagraph1 : Bool)
  deriving DecidableEq, Repr

def limitationDefense : LimitationDefenseQuery → TextOutcome
  | .firstOrSecondInstance omittedDueToOwnReason newEvidenceProvesExpiry =>
    if newEvidenceProvesExpiry then .supportsSpecifiedRequest
    else if omittedDueToOwnReason then .rejectsSpecifiedGround
    else .outsideModeledRule
  | .retrial previouslyRaisedUnderParagraph1 =>
    if previouslyRaisedUnderParagraph1 then .outsideModeledRule
    else .rejectsSpecifiedGround

theorem limitation_new_evidence_always_supported_in_trial (omitted : Bool) :
    limitationDefense (.firstOrSecondInstance omitted true) = .supportsSpecifiedRequest := by
  cases omitted <;> rfl

theorem limitation_new_evidence_changes_trial_rule :
    limitationDefense (.firstOrSecondInstance true false) = .rejectsSpecifiedGround ∧
    limitationDefense (.firstOrSecondInstance true true) = .supportsSpecifiedRequest ∧
    limitationDefense (.firstOrSecondInstance false true) = .supportsSpecifiedRequest ∧
    limitationDefense (.firstOrSecondInstance false false) = .outsideModeledRule := by decide

theorem limitation_retrial_has_no_automatic_new_evidence_exception (prior : Bool) :
    (prior = false → limitationDefense (.retrial prior) = .rejectsSpecifiedGround) ∧
    (prior = true → limitationDefense (.retrial prior) = .outsideModeledRule) := by
  cases prior <;> simp [limitationDefense]

/-- 法释〔2026〕14号的一、二所列争议焦点：涵盖《劳动合同法》第 22 条、第 25 条
与《事业单位人事管理条例》第 23 条相关的效力抗辩、超额服务期、违约赔偿责任
以及违约金过高酌减主张。 -/
inductive ServiceIssue where
  | invalidSolelyUnderLaborContract22Or25
  | unreasonableTermExcess
  | institutionRequestsAgreedLiabilityAfterBreach
  | clearlyDisproportionatePenaltyReduction
  | educationIsTrainingClaimingFeeCap
  deriving DecidableEq, Repr

/-- 法释〔2026〕14号的一、二。调用者先确认是事业单位工作人员
脱产参加全日制学历教育、约定服务期且满足相应请求所列前提。
《劳动合同法》第九十六条关于特殊规定及补充适用的选择不是此布尔开关推导的。
-/
def publicEducationService (withinSpecifiedScope : Bool) (issue : ServiceIssue) : TextOutcome :=
  if !withinSpecifiedScope then .outsideModeledRule
  else match issue with
  | .invalidSolelyUnderLaborContract22Or25 | .educationIsTrainingClaimingFeeCap =>
    .rejectsSpecifiedGround
  | .unreasonableTermExcess | .clearlyDisproportionatePenaltyReduction =>
    .judicialAssessment
  | .institutionRequestsAgreedLiabilityAfterBreach =>
    .supportsSpecifiedRequest

theorem education_service_outside_scope_all (issue : ServiceIssue) :
    publicEducationService false issue = .outsideModeledRule := by
  rfl

theorem education_service_keeps_scope_and_discretion :
    publicEducationService false .educationIsTrainingClaimingFeeCap = .outsideModeledRule ∧
    publicEducationService true .invalidSolelyUnderLaborContract22Or25 = .rejectsSpecifiedGround ∧
    publicEducationService true .educationIsTrainingClaimingFeeCap = .rejectsSpecifiedGround ∧
    publicEducationService true .unreasonableTermExcess = .judicialAssessment ∧
    publicEducationService true .clearlyDisproportionatePenaltyReduction = .judicialAssessment ∧
    publicEducationService true .institutionRequestsAgreedLiabilityAfterBreach = .supportsSpecifiedRequest := by decide

inductive WorkInjuryPath where
  | unlawfulTransferToIneligibleParty
  | individualUsingAnotherUnitsName
  deriving DecidableEq, Repr

inductive WorkInjuryResponsible where
  | transferringHiringUnit
  | nameLendingUnit
  deriving DecidableEq, Repr

/-- 工伤保险行政案件规定第三条第一款（四）（五）及第二款。
路径表示法律条件已满足并且发生规定所述因工伤亡；不是工伤认定器。
追偿另需已发生该条规定的承担工伤保险责任的单位承担赔偿责任或者社会保险经办机构
从工伤保险基金支付工伤保险待遇。
-/
def workInjuryResponsibility (path : WorkInjuryPath) : WorkInjuryResponsible :=
  match path with
  | .unlawfulTransferToIneligibleParty => .transferringHiringUnit
  | .individualUsingAnotherUnitsName => .nameLendingUnit

inductive WorkInjuryPotentialRecoveryClaimant where
  | payingUnit (unit : WorkInjuryResponsible)
  | socialInsuranceAgency
  deriving DecidableEq, Repr

/-- Separate the possible claimants for portions they actually paid; this does
not grant duplicate recovery or decide the liable organization, unit, or individual, or exact amount. -/
def workInjuryRecovery (path : WorkInjuryPath) (unitBoreLiability fundPaid : Bool) :
    List WorkInjuryPotentialRecoveryClaimant :=
  (if unitBoreLiability then [.payingUnit (workInjuryResponsibility path)] else []) ++
  (if fundPaid then [.socialInsuranceAgency] else [])

theorem work_injury_recovery_membership
    (path : WorkInjuryPath) (unitBoreLiability fundPaid : Bool) :
    (WorkInjuryPotentialRecoveryClaimant.payingUnit (workInjuryResponsibility path) ∈
        workInjuryRecovery path unitBoreLiability fundPaid ↔ unitBoreLiability = true) ∧
    (WorkInjuryPotentialRecoveryClaimant.socialInsuranceAgency ∈
        workInjuryRecovery path unitBoreLiability fundPaid ↔ fundPaid = true) := by
  cases unitBoreLiability <;> cases fundPaid <;>
    simp [workInjuryRecovery, workInjuryResponsibility]

theorem work_injury_liability_does_not_imply_automatic_recovery :
    workInjuryRecovery .unlawfulTransferToIneligibleParty false false = [] ∧
    workInjuryRecovery .unlawfulTransferToIneligibleParty true false =
      [.payingUnit .transferringHiringUnit] ∧
    workInjuryResponsibility .individualUsingAnotherUnitsName = .nameLendingUnit ∧
    workInjuryRecovery .individualUsingAnotherUnitsName false true =
      [.socialInsuranceAgency] ∧
    workInjuryRecovery .unlawfulTransferToIneligibleParty true true =
      [.payingUnit .transferringHiringUnit, .socialInsuranceAgency] := by decide

end CnLaw.Semantics.LaborDispute
