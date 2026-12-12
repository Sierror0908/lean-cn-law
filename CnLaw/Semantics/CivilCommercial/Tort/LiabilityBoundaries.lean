/-!
# 《民法典》侵权责任编：自甘风险、安全保障义务与好意同乘的责任边界

本模块对《民法典》第一千一百七十六条、第一千一百九十八条、第一千二百一十七条作
**正面核验**，不新增 `SEMANTIC_FAULTS`，不主张立法缺陷，也不提出修法方案。

- 第1176条：自愿参加具有一定风险的文体活动，因其他参加者的行为受到损害，且其他
  参加者没有故意或重大过失时，受害人对该参加者不得请求侵权责任；活动组织者的责任
  另依第1198—1201条判断。
- 第1198条：经营场所、公共场所的经营者、管理者或者群众性活动的组织者未尽安全保障
  义务造成损害的，承担直接责任；因第三人行为造成损害的，先由第三人承担侵权责任，
  经营者、管理者或者组织者未尽安全保障义务的，承担相应的补充责任，承担后可向第三人
  追偿。
- 第1217条：非营运机动车发生交通事故造成无偿搭乘人损害，属于该机动车一方责任的，
  应当减轻其赔偿责任；机动车使用人有故意或者重大过失的除外。

“相应补充责任”“减轻”的具体比例、过错与因果关系的认定、活动是否属于“具有一定风险
的文体活动”、场所是否属于经营场所或公共场所、机动车是否营运、搭乘是否无偿等，均由
外部事实与法律适用确认。本模块只核验这些前提已给定后的责任结果标签与例外顺序。

本模块使用布尔标签表达已认定的事实，不把标签本身当作事实认定；金额与赔偿比例不在
本模块范围内。全部定理只依赖 Lean 标准逻辑公理。
-/

namespace CnLaw.Semantics.TortLiabilityBoundaries

/-- 侵权责任编中可精确区分的责任结果标签；“相应”“减轻”的程度由外部认定。 -/
inductive LiabilityOutcome where
  | noLiability
  | reducedLiability
  | ordinaryLiability
  | supplementaryLiability
  | otherLawApplies
  deriving DecidableEq, Repr

/-! ## 第1176条：自甘风险 -/

/-- 第1176条第1款：自甘风险的参加者免责条件。只有自愿参加具有一定风险的文体活动、
损害由其他参加者的行为造成，且该参加者对损害的发生没有故意或重大过失时，才对该参加者免责；
其他情形交回一般侵权规则。 -/
def selfRiskParticipantOutcome
    (voluntary risky injuryByParticipant intent grossNegligence : Bool) : LiabilityOutcome :=
  if !(voluntary && risky && injuryByParticipant) then
    .otherLawApplies
  else if intent || grossNegligence then
    .ordinaryLiability
  else
    .noLiability

/-- 第1176条第1款免责的完整条件。 -/
theorem selfRisk_noLiability_iff
    (voluntary risky injuryByParticipant intent grossNegligence : Bool) :
    selfRiskParticipantOutcome voluntary risky injuryByParticipant intent grossNegligence =
        .noLiability ↔
      voluntary = true ∧ risky = true ∧ injuryByParticipant = true ∧
        intent = false ∧ grossNegligence = false := by
  cases voluntary <;> cases risky <;> cases injuryByParticipant <;>
    cases intent <;> cases grossNegligence <;> decide

/-- 第1176条第1款：参加者存在故意或重大过失时，不适用自甘风险免责。 -/
theorem selfRisk_exception_blocks_exemption
    (voluntary risky injuryByParticipant : Bool) (fault : Bool)
    (h : fault = true) :
    selfRiskParticipantOutcome voluntary risky injuryByParticipant fault false ≠
      .noLiability := by
  cases voluntary <;> cases risky <;> cases injuryByParticipant <;> cases fault <;>
    simp_all [selfRiskParticipantOutcome]

/-- 第1176条第2款：活动组织者的责任不因参加者之间的自甘风险免责而当然免除，
而应另依第1198—1201条判断。 -/
inductive OrganizerRoute where
  | applySafetyProvisions
  | notOrganizer
  deriving DecidableEq, Repr

def organizerRoute (organizer : Bool) : OrganizerRoute :=
  if organizer then .applySafetyProvisions else .notOrganizer

theorem organizerRoute_iff (organizer : Bool) :
    organizerRoute organizer = .applySafetyProvisions ↔ organizer = true := by
  cases organizer <;> simp [organizerRoute]

/-! ## 第1198条：安全保障义务 -/

/-- 第1198条：区分直接责任、第三人原因下的补充责任与不承担本条责任。
`covered` 表示场所/活动属于本条覆盖范围，`operatorRole` 表示被告是经营者、管理者
或群众性活动组织者，`failedSafetyDuty` 表示未尽安全保障义务，`harm` 表示造成他人
损害，`thirdPartyCaused` 表示损害由第三人行为造成。 -/
def safetyObligationOutcome
    (covered operatorRole failedSafetyDuty harm thirdPartyCaused : Bool) : LiabilityOutcome :=
  if !(covered && operatorRole && harm) then
    .otherLawApplies
  else if thirdPartyCaused then
    if failedSafetyDuty then .supplementaryLiability else .noLiability
  else if failedSafetyDuty then
    .ordinaryLiability
  else
    .noLiability

/-- 第1198条第1款：没有第三人行为时，未尽安全保障义务导致损害的直接责任。 -/
theorem safety_direct_iff
    (covered operatorRole failedSafetyDuty harm thirdPartyCaused : Bool) :
    safetyObligationOutcome covered operatorRole failedSafetyDuty harm thirdPartyCaused =
        .ordinaryLiability ↔
      covered = true ∧ operatorRole = true ∧ harm = true ∧
        thirdPartyCaused = false ∧ failedSafetyDuty = true := by
  cases covered <;> cases operatorRole <;> cases failedSafetyDuty <;> cases harm <;>
    cases thirdPartyCaused <;> decide

/-- 第1198条第2款：第三人行为造成损害且经营者、管理者或组织者未尽安全保障义务时，
承担相应的补充责任。 -/
theorem safety_supplementary_iff
    (covered operatorRole failedSafetyDuty harm thirdPartyCaused : Bool) :
    safetyObligationOutcome covered operatorRole failedSafetyDuty harm thirdPartyCaused =
        .supplementaryLiability ↔
      covered = true ∧ operatorRole = true ∧ harm = true ∧
        thirdPartyCaused = true ∧ failedSafetyDuty = true := by
  cases covered <;> cases operatorRole <;> cases failedSafetyDuty <;> cases harm <;>
    cases thirdPartyCaused <;> decide

/-- 第1198条：已尽安全保障义务时，不承担本条的补充责任或直接责任。 -/
theorem safety_no_liability_iff
    (covered operatorRole failedSafetyDuty harm thirdPartyCaused : Bool) :
    safetyObligationOutcome covered operatorRole failedSafetyDuty harm thirdPartyCaused =
        .noLiability ↔
      covered = true ∧ operatorRole = true ∧ harm = true ∧
        failedSafetyDuty = false := by
  cases covered <;> cases operatorRole <;> cases failedSafetyDuty <;> cases harm <;>
    cases thirdPartyCaused <;> decide

/-- 第1198条第2款：第三人原因造成损害时，经营者、管理者或组织者承担的是补充责任，
不是与第三人并列的直接责任。 -/
theorem third_party_never_direct
    (covered operatorRole failedSafetyDuty harm : Bool) :
    safetyObligationOutcome covered operatorRole failedSafetyDuty harm true ≠
      .ordinaryLiability := by
  cases covered <;> cases operatorRole <;> cases failedSafetyDuty <;> cases harm <;> decide

/-- 补充责任承担后可以向第三人追偿；其他责任结果不适用本条的追偿规则。 -/
def recourseAgainstThirdParty (outcome : LiabilityOutcome) : Bool :=
  outcome == .supplementaryLiability

theorem recourse_iff (outcome : LiabilityOutcome) :
    recourseAgainstThirdParty outcome = true ↔ outcome = .supplementaryLiability := by
  cases outcome <;> simp [recourseAgainstThirdParty]

/-! ## 第1217条：好意同乘 -/

/-- 第1217条：非营运机动车、交通事故、无偿搭乘、属于机动车一方责任四项前提均满足时，
没有故意或重大过失的，减轻赔偿责任；有故意或重大过失的，不减轻，仍按一般侵权规则
承担；前提不满足的，本条不适用。 -/
def goodSamaritanRideOutcome
    (nonCommercial trafficAccident freeRide vehicleSideLiable intent grossNegligence : Bool) :
    LiabilityOutcome :=
  if !(nonCommercial && trafficAccident && freeRide && vehicleSideLiable) then
    .otherLawApplies
  else if intent || grossNegligence then
    .ordinaryLiability
  else
    .reducedLiability

/-- 第1217条减轻责任的条件。 -/
theorem ride_reduced_iff
    (nonCommercial trafficAccident freeRide vehicleSideLiable intent grossNegligence : Bool) :
    goodSamaritanRideOutcome nonCommercial trafficAccident freeRide vehicleSideLiable intent
        grossNegligence = .reducedLiability ↔
      nonCommercial = true ∧ trafficAccident = true ∧ freeRide = true ∧
        vehicleSideLiable = true ∧ intent = false ∧ grossNegligence = false := by
  cases nonCommercial <;> cases trafficAccident <;> cases freeRide <;>
    cases vehicleSideLiable <;> cases intent <;> cases grossNegligence <;> decide

/-- 第1217条：机动车使用人有故意或重大过失时，不适用减轻规则。 -/
theorem ride_exception_blocks_reduction
    (nonCommercial trafficAccident freeRide vehicleSideLiable : Bool) (fault : Bool)
    (h : fault = true) :
    goodSamaritanRideOutcome nonCommercial trafficAccident freeRide vehicleSideLiable fault false ≠
      .reducedLiability := by
  cases nonCommercial <;> cases trafficAccident <;> cases freeRide <;>
    cases vehicleSideLiable <;> cases fault <;> simp_all [goodSamaritanRideOutcome]

/-- 第1217条只规定“减轻”，不规定免责；无论前提与过错如何，本条都不会产生
`noLiability`。 -/
theorem ride_never_exempts
    (nonCommercial trafficAccident freeRide vehicleSideLiable intent grossNegligence : Bool) :
    goodSamaritanRideOutcome nonCommercial trafficAccident freeRide vehicleSideLiable intent
        grossNegligence ≠ .noLiability := by
  cases nonCommercial <;> cases trafficAccident <;> cases freeRide <;>
    cases vehicleSideLiable <;> cases intent <;> cases grossNegligence <;> decide

/-- 第1176条与第1217条的共同结构：故意或重大过失都会阻断免责或减责的特别规则。 -/
theorem fault_blocks_self_risk_and_ride_leniency
    (voluntary risky injuryByParticipant nonCommercial trafficAccident freeRide vehicleSideLiable
      : Bool) (intent grossNegligence : Bool)
    (hFault : (intent || grossNegligence) = true) :
    selfRiskParticipantOutcome voluntary risky injuryByParticipant intent grossNegligence ≠
        .noLiability ∧
      goodSamaritanRideOutcome nonCommercial trafficAccident freeRide vehicleSideLiable intent
          grossNegligence ≠ .reducedLiability := by
  constructor
  · intro h
    have hc := (selfRisk_noLiability_iff voluntary risky injuryByParticipant intent
      grossNegligence).mp h
    have hz : (intent || grossNegligence) = false := by
      simp [hc.2.2.2.1, hc.2.2.2.2]
    simp [hz] at hFault
  · intro h
    have hc := (ride_reduced_iff nonCommercial trafficAccident freeRide vehicleSideLiable intent
      grossNegligence).mp h
    have hz : (intent || grossNegligence) = false := by
      simp [hc.2.2.2.2.1, hc.2.2.2.2.2]
    simp [hz] at hFault

/-- 算例：自愿参加风险活动、因其他参加者行为受损且无故意/重大过失，对该参加者免责。 -/
theorem selfRisk_example :
    selfRiskParticipantOutcome true true true false false = .noLiability := by
  decide

/-- 算例：其他参加者有重大过失时，不适用自甘风险免责。 -/
theorem selfRisk_gross_negligence_example :
    selfRiskParticipantOutcome true true true false true = .ordinaryLiability := by
  decide

/-- 算例：第三人造成损害且经营者未尽安全保障义务时，承担补充责任。 -/
theorem safety_supplementary_example :
    safetyObligationOutcome true true true true true = .supplementaryLiability := by
  decide

/-- 算例：非营运、无偿搭乘、机动车一方责任且无故意/重大过失时，减轻责任。 -/
theorem ride_reduced_example :
    goodSamaritanRideOutcome true true true true false false = .reducedLiability := by
  decide

/-- 算例：机动车使用人有重大过失时，不减轻责任。 -/
theorem ride_gross_negligence_example :
    goodSamaritanRideOutcome true true true true false true = .ordinaryLiability := by
  decide

end CnLaw.Semantics.TortLiabilityBoundaries
