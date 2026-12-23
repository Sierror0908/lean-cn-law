import CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-!
# 《中华人民共和国民用航空法》第十章对第三人损害的赔偿责任（第185–200条）

- 官方法源：《中华人民共和国民用航空法》（2025年12月27日修订，2026年7月1日起施行，`cn_05_024`）。
- 覆盖范围：第十章对第三人损害的赔偿责任全部 **16 条**（第185–200条）。
- 建模要点：
  1. 第185条：飞行中航空器或坠落人/物致地面第三人损害无过错责任、两项除外情形（非直接后果、合规空中通过）及重于空气/轻于空气航空器“飞行中”双轨法定期间界定；
  2. 第186–188条：运营人认定（含保留航行控制权、受雇人/代理人**无论是否越权**均视为运营人使用、登记所有人推定及举证并追加当事人抗辩）、非运营所有人/出租人/融资人免责（故意除外）、未经同意使用人与控制权人连带责任（适当注意抗辩）；
  3. 第189–193条：武装冲突/骚乱、核损害及国家机关依法剥夺使用权完全免责；受害人或其受雇人/代理人完全/部分过错免减责及**受雇人/代理人越权不免不减**反例外（含他人代诉）；双机以上连带责任；抗辩权延伸与追偿权保留；
  4. 第194–198条：境内起降强制第三人责任险/财务担保、保险人/担保人法定限定抗辩及**飞行中期满延续（下一次降落前且不超过24小时）**（附备降/非计划降落双候选解释分歧 `.unverified`）、受害人三项直接诉权、专项优先赔付及排除运营人债权人扣留；
  5. 第199–200条：**精确公历二年诉讼时效与任何情况不得超过三年绝对上限**（`CnLaw.TimePeriod.computePeriodEnd`，附起算日双候选解释分歧 `.unverified` 及闰年验证），及第三人界定与两项排除适用情形。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.ThirdPartySurfaceLiability

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Interpretation
open CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-! ## 第185–188条：第三人损害无过错责任、飞行中界定、运营人认定与非法使用连带 -/

/-- 第185条第2款区分的两类民用航空器“飞行中”起止标准。 -/
@[legal_model, legal_non_action] inductive Art185AircraftLiftKind where
  | heavierThanAir
  | lighterThanAir
  deriving DecidableEq, Repr

/-- 第185条航空器分类清单。 -/
@[legal_model] def art185AircraftKinds : LegalModel (List Art185AircraftLiftKind) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 185, "2"⟩, "前款所称飞行中，是指自民用航空器完成登机或者装货后所有外部舱门均已关闭时起，至其任一此种舱门为下机或者卸货目的开启时止的任何时间；就轻于空气的民用航空器而言，飞行中是指自其离开地面时起至其重新着地时止。"⟩
    "一般航空器按舱门全闭至为下机卸货开启任一舱门界定飞行中；轻于空气的航空器按离地至重新着地界定飞行中。"
    "两类航空器适用互斥的物理起止界点。"
    [.heavierThanAir, .lighterThanAir]

/-- 第185条航空器分类词项映射。 -/
@[legal_model] def art185AircraftKindTerms :
    LegalModel.EnumerationMapping art185AircraftKinds :=
  art185AircraftKinds.mapAtoms [
    ("民用航空器完成登机或者装货后所有外部舱门均已关闭时起", .heavierThanAir),
    ("轻于空气的民用航空器", .lighterThanAir)
  ]

/-- 第185条核验输入。 -/
@[legal_model] structure Art185ThirdPartyDamageFacts where
  aircraftKind : Art185AircraftLiftKind
  allExternalDoorsClosedUntilDisembarkOpen : FactStatus
  liftedOffUntilTouchdown : FactStatus
  causedByAircraftOrFallingPersonOrObject : FactStatus
  thirdPartyInjuryOrPropertyDamage : FactStatus
  isDirectConsequenceOfAccident : FactStatus
  solelyLawfulAirspacePassage : FactStatus

/-- 第185条双输出：处于法定“飞行中”状态、受害人享有第185条赔偿请求权。 -/
@[legal_auxiliary "第185条第三人赔偿请求权双输出"]
structure Art185ThirdPartyDamageOutcome where
  isInFlight : FactStatus
  victimEntitledToCompensation : FactStatus
  deriving DecidableEq, Repr

/-- 第185条第1–2款：飞行中民用航空器或坠落人/物致第三人损害赔偿请求权及两项除外。 -/
@[legal_model] def art185ThirdPartyCompensationRight :
    LegalModel (Art185ThirdPartyDamageFacts → Art185ThirdPartyDamageOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 185, "1"⟩, "因飞行中的民用航空器或者从飞行中的民用航空器上落下的人或者物，造成第三人人身伤亡或者财产损害的，受害人有权获得赔偿；但是，所受损害并非造成损害的事故的直接后果，或者所受损害仅是民用航空器依照国家有关空中交通规则在空中通过造成的，受害人无权要求赔偿。"⟩
    "须航空器处于法定飞行中、致第三人伤亡或财损、属于造成损害事故的直接后果且非仅因合规空中通过造成，受害人方有权获赔。"
    "第189、190条免减责抗辩及第200条主体/事项排除独立核验。"
    (supporting := [.related art185AircraftKinds.reading.source "第2款飞行中双轨起止时间。"])
    (externalFacts := ["航空器类型、是否舱门全闭至开启期间、是否离地至着地期间、是否航空器或坠落人物致损、第三人伤亡或财损、是否直接后果、是否仅因合规空中通过。"])
    (fun f =>
      let inFlight :=
        match f.aircraftKind with
        | .heavierThanAir => f.allExternalDoorsClosedUntilDisembarkOpen
        | .lighterThanAir => f.liftedOffUntilTouchdown
      let entitled :=
        inFlight.and
          (f.causedByAircraftOrFallingPersonOrObject.and
            (f.thirdPartyInjuryOrPropertyDamage.and
              (f.isDirectConsequenceOfAccident.and f.solelyLawfulAirspacePassage.not)))
      ⟨inFlight, entitled⟩)

/-- 第185条全称充要刻画。 -/
theorem art185_third_party_compensation_iff (f : Art185ThirdPartyDamageFacts) :
    ((art185ThirdPartyCompensationRight.expected f).isInFlight = .established ↔
      (match f.aircraftKind with
       | .heavierThanAir => f.allExternalDoorsClosedUntilDisembarkOpen = .established
       | .lighterThanAir => f.liftedOffUntilTouchdown = .established)) ∧
    ((art185ThirdPartyCompensationRight.expected f).isInFlight = .negated ↔
      (match f.aircraftKind with
       | .heavierThanAir => f.allExternalDoorsClosedUntilDisembarkOpen = .negated
       | .lighterThanAir => f.liftedOffUntilTouchdown = .negated)) ∧
    ((art185ThirdPartyCompensationRight.expected f).victimEntitledToCompensation = .established ↔
      (match f.aircraftKind with
       | .heavierThanAir => f.allExternalDoorsClosedUntilDisembarkOpen = .established
       | .lighterThanAir => f.liftedOffUntilTouchdown = .established) ∧
      f.causedByAircraftOrFallingPersonOrObject = .established ∧
      f.thirdPartyInjuryOrPropertyDamage = .established ∧
      f.isDirectConsequenceOfAccident = .established ∧
      f.solelyLawfulAirspacePassage = .negated) ∧
    ((art185ThirdPartyCompensationRight.expected f).victimEntitledToCompensation = .negated ↔
      (match f.aircraftKind with
       | .heavierThanAir => f.allExternalDoorsClosedUntilDisembarkOpen = .negated
       | .lighterThanAir => f.liftedOffUntilTouchdown = .negated) ∨
      f.causedByAircraftOrFallingPersonOrObject = .negated ∨
      f.thirdPartyInjuryOrPropertyDamage = .negated ∨
      f.isDirectConsequenceOfAccident = .negated ∨
      f.solelyLawfulAirspacePassage = .established) := by
  cases hk : f.aircraftKind <;>
    simp [art185ThirdPartyCompensationRight, hk, FactStatus.and_eq_established_iff,
      and_eq_negated_iff, not_eq_established_iff, not_eq_negated_iff]

/-- 第186条民用航空器运营人认定核验输入。 -/
@[legal_model] structure Art186OperatorFacts where
  actualUser : FactStatus
  grantedUseButRetainedNavControl : FactStatus
  staffUsedInCourseOfEmployment : FactStatus
  isRegisteredOwner : FactStatus
  ownerProvedOtherIsOperator : FactStatus
  ownerTookAppropriateJoinderSteps : FactStatus

/-- 第186条双输出：直接或视同民用航空器运营人、登记所有人推定运营人身份成立。 -/
@[legal_auxiliary "第186条运营人认定双输出"]
structure Art186OperatorOutcome where
  deemedOperatorLiable : FactStatus
  registeredOwnerPresumedOperator : FactStatus
  deriving DecidableEq, Repr

/-- 第186条第1–4款：运营人承担第185条责任；保留航行控制权、受雇人/代理人受雇代理过程中使用（无论是否越权）均视同运营人；登记所有人推定为运营人除非举证他人为运营人并采取适当措施使其成为当事人。 -/
@[legal_model] def art186OperatorIdentification :
    LegalModel (Art186OperatorFacts → Art186OperatorOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 186, "2"⟩, "本法所称民用航空器运营人，是指使用民用航空器的人。民用航空器的使用权已经直接或者间接地授予他人，本人保留对该民用航空器的航行控制权的，本人仍被视为民用航空器运营人。"⟩
    "使用人、授出使用权但保留航行控制权者、受雇人/代理人在受雇代理过程中使用（无论是否超出受雇代理范围）之雇主，均构成或视同运营人；登记所有人除非在诉讼中证明他人系运营人并依法采取适当措施使其成为诉讼当事人之一，否则视为运营人担责。"
    "注意第3款明确无论受雇人、代理人是否在其受雇代理范围内行事，均视为运营人使用。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 186, "1"⟩, "本法第一百八十五条规定的赔偿责任，由民用航空器运营人承担。"⟩ "第1款运营人担责主体。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 186, "3"⟩, "民用航空器运营人的受雇人、代理人在受雇、代理过程中使用民用航空器，无论是否在其受雇、代理范围内行事，均视为民用航空器运营人使用民用航空器。"⟩ "第3款受雇人代理人使用视同运营人使用。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 186, "4"⟩, "民用航空器登记的所有人应当被视为民用航空器运营人，并承担民用航空器运营人的责任；除非在判定其责任的诉讼中，所有人证明民用航空器运营人是他人，并在法律程序许可的范围内采取适当措施使该人成为诉讼当事人之一。"⟩ "第4款登记所有人推定与举证并追加当事人免除。"])
    (externalFacts := ["实际使用人、保留航行控制权、受雇人代理人在受雇代理过程中使用、登记所有人、举证运营人为他人、在程序许可范围内采取适当措施使该人成为当事人。"])
    (fun f =>
      let ownerRebutted := f.ownerProvedOtherIsOperator.and f.ownerTookAppropriateJoinderSteps
      let ownerPresumed := f.isRegisteredOwner.and ownerRebutted.not
      let operatorLiable :=
        f.actualUser.or
          (f.grantedUseButRetainedNavControl.or
            (f.staffUsedInCourseOfEmployment.or ownerPresumed))
      ⟨operatorLiable, ownerPresumed⟩)

/-- 第186条全称充要刻画。 -/
theorem art186_operator_identification_iff (f : Art186OperatorFacts) :
    ((art186OperatorIdentification.expected f).registeredOwnerPresumedOperator = .established ↔
      f.isRegisteredOwner = .established ∧
      (f.ownerProvedOtherIsOperator = .negated ∨ f.ownerTookAppropriateJoinderSteps = .negated)) ∧
    ((art186OperatorIdentification.expected f).registeredOwnerPresumedOperator = .negated ↔
      f.isRegisteredOwner = .negated ∨
      (f.ownerProvedOtherIsOperator = .established ∧ f.ownerTookAppropriateJoinderSteps = .established)) ∧
    ((art186OperatorIdentification.expected f).deemedOperatorLiable = .established ↔
      f.actualUser = .established ∨ f.grantedUseButRetainedNavControl = .established ∨
      f.staffUsedInCourseOfEmployment = .established ∨
      (f.isRegisteredOwner = .established ∧
        (f.ownerProvedOtherIsOperator = .negated ∨ f.ownerTookAppropriateJoinderSteps = .negated))) ∧
    ((art186OperatorIdentification.expected f).deemedOperatorLiable = .negated ↔
      f.actualUser = .negated ∧ f.grantedUseButRetainedNavControl = .negated ∧
      f.staffUsedInCourseOfEmployment = .negated ∧
      (f.isRegisteredOwner = .negated ∨
        (f.ownerProvedOtherIsOperator = .established ∧ f.ownerTookAppropriateJoinderSteps = .established))) := by
  simp [art186OperatorIdentification, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff, not_eq_established_iff,
    not_eq_negated_iff]

/-- 第187条：非第186条运营人的所有人、出租人、融资人及其受雇人/代理人不对第三人承担赔偿责任，但故意致损者除外。 -/
@[legal_model] def art187NonOperatorLessorImmunity :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 187, "1"⟩, "民用航空器所有人、出租人或者保留民用航空器所有权或者持有其担保权益的融资人，或者其受雇人、代理人，不是本法第一百八十六条规定的民用航空器运营人的，不对第三人所受的损害承担赔偿责任，但是故意造成此种损害的人除外。"⟩
    "所有人、出租人、保留所有权或担保权益的融资人及其受雇人、代理人，只要不是第186条运营人且非故意致损，即对第三人免责。"
    "输出为是否享有第187条免责保护。"
    (externalFacts := ["属于所有人/出租人/融资人或其受雇人代理人、属于第186条运营人、故意造成该第三人损害。"])
    (fun isProtectedRole isOperatorUnderArt186 causedIntentionally =>
      isProtectedRole.and (isOperatorUnderArt186.not.and causedIntentionally.not))

/-- 第187条全称充要刻画。 -/
theorem art187_non_operator_immunity_iff (r op intent : FactStatus) :
    (art187NonOperatorLessorImmunity.expected r op intent = .established ↔
      r = .established ∧ op = .negated ∧ intent = .negated) ∧
    (art187NonOperatorLessorImmunity.expected r op intent = .negated ↔
      r = .negated ∨ op = .established ∨ intent = .established) := by
  simp [art187NonOperatorLessorImmunity, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第188条：未经航行控制权人同意使用航空器致第三人损害，控制权人除证明已适当注意防止外与非法使用人承担连带责任。 -/
@[legal_model] def art188UnauthorizedUseJointLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 188, "1"⟩, "未经对民用航空器有航行控制权的人同意而使用民用航空器，对第三人造成损害的，有航行控制权的人除证明本人已经适当注意防止此种使用外，应当与该非法使用人承担连带责任。"⟩
    "未经航行控制权人同意使用航空器致第三人损害的，控制权人须证明本人已尽适当注意防止方免于与非法使用人承担连带责任。"
    "控制权人仍依第192条享有运营人法定抗辩权。"
    (externalFacts := ["未经航行控制权人同意使用航空器、对第三人造成损害、控制权人证明已适当注意防止此种使用。"])
    (fun unauthorizedUse causedThirdPartyDamage provedDueCarePrevention =>
      unauthorizedUse.and (causedThirdPartyDamage.and provedDueCarePrevention.not))

/-- 第188条全称充要刻画。 -/
theorem art188_unauthorized_use_joint_iff (u d c : FactStatus) :
    (art188UnauthorizedUseJointLiability.expected u d c = .established ↔
      u = .established ∧ d = .established ∧ c = .negated) ∧
    (art188UnauthorizedUseJointLiability.expected u d c = .negated ↔
      u = .negated ∨ d = .negated ∨ c = .established) := by
  simp [art188UnauthorizedUseJointLiability, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-! ## 第189–193条：法定免责、受害人过错免减责及越权例外、多机连带、抗辩延伸与追偿 -/

/-- 第189条第1–2款：武装冲突或骚乱直接致损、核事件核损害、损害发生时使用权业经国家机关依法剥夺的，均不承担责任。 -/
@[legal_model] def art189StatutoryExoneration :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 189, "1"⟩, "对于武装冲突或者骚乱直接造成的损害，以及由核事件造成的核损害，依照本章规定应当承担责任的人不承担责任。"⟩
    "武装冲突/骚乱直接致损、核事件造成核损害或损害发生时使用权业经国家机关依法剥夺三项中任一项成立，责任人即完全免责。"
    "输出为是否构成第189条完全免责。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 189, "2"⟩, "依照本章规定应当承担责任的人在损害发生时对民用航空器的使用权业经国家机关依法剥夺的，不承担责任。"⟩ "第2款使用权被国家机关依法剥夺免责。"])
    (externalFacts := ["武装冲突或骚乱直接造成、核事件造成核损害、损害发生时使用权经国家机关依法剥夺。"])
    (fun armedConflictOrDisturbance nuclearEventDamage lawfullyDeprivedByState =>
      armedConflictOrDisturbance.or (nuclearEventDamage.or lawfullyDeprivedByState))

/-- 第189条全称充要刻画。 -/
theorem art189_statutory_exoneration_iff (a n d : FactStatus) :
    (art189StatutoryExoneration.expected a n d = .established ↔
      a = .established ∨ n = .established ∨ d = .established) ∧
    (art189StatutoryExoneration.expected a n d = .negated ↔
      a = .negated ∧ n = .negated ∧ d = .negated) := by
  simp [art189StatutoryExoneration, or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第190条受害人或其受雇人/代理人过错免减责输入。 -/
@[legal_model] structure Art190ContributoryFaultFacts where
  isDirectVictimClaim : FactStatus
  isDerivativeDeathOrInjuryAction : FactStatus
  provedSoleFaultOfVictimOrStaff : FactStatus
  provedPartialFaultOfVictimOrStaff : FactStatus
  faultIsByVictimStaff : FactStatus
  victimProvedStaffExceededAuthorization : FactStatus

/-- 第190条双输出：免除赔偿责任、相应减轻赔偿责任（均受受害人受雇人/代理人越权反例外阻却，且适用于直接索赔及第2款代诉死伤索赔）。 -/
@[legal_auxiliary "第190条受害人过错免减责双输出"]
structure Art190ContributoryFaultOutcome where
  liabilityExonerated : FactStatus
  liabilityReduced : FactStatus
  deriving DecidableEq, Repr

/-- 第190条第1–2款：受害人或其受雇人/代理人完全过错免责、部分过错减轻责任；但受害人证明其受雇人/代理人行为超出授权范围的不免除也不减轻；代为提起死伤赔偿诉讼同样适用。 -/
@[legal_model] def art190ContributoryFault :
    LegalModel (Art190ContributoryFaultFacts → Art190ContributoryFaultOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 190, "1"⟩, "依照本章规定应当承担责任的人证明损害是完全由于受害人或者其受雇人、代理人的过错造成的，免除其赔偿责任；应当承担责任的人证明损害是部分由于受害人或者其受雇人、代理人的过错造成的，相应减轻其赔偿责任。但是，损害是由于受害人的受雇人、代理人的过错造成的，受害人证明其受雇人、代理人的行为超出其所授权的范围的，不免除或者不减轻应当承担责任的人的赔偿责任。"⟩
    "无论受害人本人直接起诉抑或他人就另一人死亡或伤害提起诉讼（第2款），责任人证明损害完全归因受害人方过错则免责、部分归因则减轻；但若过错源于受害人的受雇人或代理人且受害人证明其行为超出授权范围，则既不免除也不减轻。"
    "越权反例外仅在过错出自受害人受雇人或代理人时触发。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 190, "2"⟩, "一人对另一人的死亡或者伤害提起诉讼，请求赔偿时，损害是该另一人或者其受雇人、代理人的过错造成的，适用前款规定。"⟩ "第2款他人就死亡或伤害起诉同等适用。"])
    (externalFacts := ["受害人本人直接索赔、他人就死亡或伤害代诉、证明完全因受害人方过错、证明部分因受害人方过错、过错出自受害人受雇人或代理人、受害人证明受雇人代理人超出授权范围。"])
    (fun f =>
      let claimInScope := f.isDirectVictimClaim.or f.isDerivativeDeathOrInjuryAction
      let unauthorizedStaffShield := f.faultIsByVictimStaff.and f.victimProvedStaffExceededAuthorization
      let exonerate := claimInScope.and (f.provedSoleFaultOfVictimOrStaff.and unauthorizedStaffShield.not)
      let reduce := claimInScope.and
        (f.provedPartialFaultOfVictimOrStaff.and
          (f.provedSoleFaultOfVictimOrStaff.not.and unauthorizedStaffShield.not))
      ⟨exonerate, reduce⟩)

/-- 第190条全称充要刻画。 -/
theorem art190_contributory_fault_iff (f : Art190ContributoryFaultFacts) :
    ((art190ContributoryFault.expected f).liabilityExonerated = .established ↔
      (f.isDirectVictimClaim = .established ∨ f.isDerivativeDeathOrInjuryAction = .established) ∧
      f.provedSoleFaultOfVictimOrStaff = .established ∧
      (f.faultIsByVictimStaff = .negated ∨ f.victimProvedStaffExceededAuthorization = .negated)) ∧
    ((art190ContributoryFault.expected f).liabilityExonerated = .negated ↔
      (f.isDirectVictimClaim = .negated ∧ f.isDerivativeDeathOrInjuryAction = .negated) ∨
      f.provedSoleFaultOfVictimOrStaff = .negated ∨
      (f.faultIsByVictimStaff = .established ∧ f.victimProvedStaffExceededAuthorization = .established)) ∧
    ((art190ContributoryFault.expected f).liabilityReduced = .established ↔
      (f.isDirectVictimClaim = .established ∨ f.isDerivativeDeathOrInjuryAction = .established) ∧
      f.provedPartialFaultOfVictimOrStaff = .established ∧
      f.provedSoleFaultOfVictimOrStaff = .negated ∧
      (f.faultIsByVictimStaff = .negated ∨ f.victimProvedStaffExceededAuthorization = .negated)) ∧
    ((art190ContributoryFault.expected f).liabilityReduced = .negated ↔
      (f.isDirectVictimClaim = .negated ∧ f.isDerivativeDeathOrInjuryAction = .negated) ∨
      f.provedPartialFaultOfVictimOrStaff = .negated ∨
      f.provedSoleFaultOfVictimOrStaff = .established ∨
      (f.faultIsByVictimStaff = .established ∧ f.victimProvedStaffExceededAuthorization = .established)) := by
  simp [art190ContributoryFault, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第191条：造成损害的事件涉及两架或者两架以上民用航空器的，有关民用航空器运营人承担连带责任。 -/
@[legal_model] def art191MultiAircraftJointLiability :
    LegalModel (FactStatus → Option Nat → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 191, "1"⟩, "造成损害的事件涉及两架或者两架以上民用航空器，有关民用航空器运营人应当对第三人所受的损害承担连带责任。"⟩
    "致损事件涉及的民用航空器数量大于等于 2 架时，各有关运营人对第三人承担连带责任。"
    "精确锁定 `aircraftCount ≥ 2` 临界边界。"
    (externalFacts := ["属于造成第三人损害的本章事件、涉事民用航空器架数。"])
    (fun isDamageEvent aircraftCount => isDamageEvent.and (atLeast 2 aircraftCount))

/-- 第191条全称充要刻画。 -/
theorem art191_multi_aircraft_joint_iff (e : FactStatus) (n : Option Nat) :
    (art191MultiAircraftJointLiability.expected e n = .established ↔
      e = .established ∧ ∃ k, n = some k ∧ 2 ≤ k) ∧
    (art191MultiAircraftJointLiability.expected e n = .negated ↔
      e = .negated ∨ ∃ k, n = some k ∧ k < 2) := by
  simp [art191MultiAircraftJointLiability, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    atLeast_eq_established_iff, atLeast_eq_negated_iff]

/-- 第192条：第186条第4款推定登记所有人及第188条航行控制权人，享有运营人依照本章所能援用的抗辩权。 -/
@[legal_model] def art192ExtendedOperatorDefenses :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 192, "1"⟩, "本法第一百八十六条第四款和第一百八十八条规定的人，享有依照本章规定民用航空器运营人所能援用的抗辩权。"⟩
    "第186条第4款推定运营人（登记所有人）或第188条航行控制权人之一成立且存在运营人可援用的本章抗辩时，均享有同等抗辩权。"
    "连接第189条法定免责与第190条受害人过错抗辩。"
    (externalFacts := ["属于第186条第4款规定的人、属于第188条规定的人、运营人依照本章享有相应抗辩权。"])
    (fun isArt186p4Person isArt188Person operatorDefenseAvailable =>
      (isArt186p4Person.or isArt188Person).and operatorDefenseAvailable)

/-- 第192条全称充要刻画。 -/
theorem art192_extended_defenses_iff (a b d : FactStatus) :
    (art192ExtendedOperatorDefenses.expected a b d = .established ↔
      (a = .established ∨ b = .established) ∧ d = .established) ∧
    (art192ExtendedOperatorDefenses.expected a b d = .negated ↔
      (a = .negated ∧ b = .negated) ∨ d = .negated) := by
  simp [art192ExtendedOperatorDefenses, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第193条：本章不妨碍依照本章承担赔偿责任的人向他人追偿的权利。 -/
@[legal_model] def art193RecourseRightPreserved :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 193, "1"⟩, "本章不妨碍依照本章规定应当对损害承担责任的人向他人追偿的权利。"⟩
    "依第十章担责主体对外部有责他人享有追偿基础时，第十章规定不阻却其追偿权。"
    "追偿实体基础依相关合同或侵权法另行核定。"
    (externalFacts := ["属于依本章承担责任的主体、对他人具备实体追偿事由。"])
    (fun liableUnderCh10 hasRecourseBasisAgainstOther =>
      liableUnderCh10.and hasRecourseBasisAgainstOther)

/-- 第193条全称充要刻画。 -/
theorem art193_recourse_preserved_iff (l r : FactStatus) :
    (art193RecourseRightPreserved.expected l r = .established ↔
      l = .established ∧ r = .established) ∧
    (art193RecourseRightPreserved.expected l r = .negated ↔
      l = .negated ∨ r = .negated) := by
  simp [art193RecourseRightPreserved, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第194–198条：强制第三人责任险、保险人抗辩限制（含24小时延续与备降分歧）、直接诉权与优先隔离 -/

/-- 第194条：在中华人民共和国境内起飞或降落的民用航空器，其运营人应当投保第三人责任险或取得相应财务担保。 -/
@[legal_model] def art194MandatoryThirdPartySecurity :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 194, "1"⟩, "在中华人民共和国境内起飞或者降落的民用航空器，其运营人应当投保第三人责任险或者取得相应的财务担保。"⟩
    "民用航空器在境内起飞或降落任一情形发生时，其运营人必须已投保第三人责任险或取得相应财务担保。"
    "外国民用航空器入领空证明义务衔接第203条。"
    (externalFacts := ["在境内起飞、在境内降落、已投保第三人责任险、已取得相应财务担保。"])
    (fun takesOffInPrc landsInPrc hasThirdPartyInsurance hasFinancialGuarantee =>
      (takesOffInPrc.or landsInPrc).and (hasThirdPartyInsurance.or hasFinancialGuarantee))

/-- 第194条全称充要刻画。 -/
theorem art194_mandatory_security_iff (to ld ins fg : FactStatus) :
    (art194MandatoryThirdPartySecurity.expected to ld ins fg = .established ↔
      (to = .established ∨ ld = .established) ∧ (ins = .established ∨ fg = .established)) ∧
    (art194MandatoryThirdPartySecurity.expected to ld ins fg = .negated ↔
      (to = .negated ∧ ld = .negated) ∨ (ins = .negated ∧ fg = .negated)) := by
  simp [art194MandatoryThirdPartySecurity, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第195条保险人/担保人限定抗辩核验输入（时间上限24小时以精确分钟 `1440` 计）。 -/
@[legal_model] structure Art195InsurerDefenseFacts where
  operatorDefenseValid : FactStatus
  forgedDocumentDefense : FactStatus
  damageAfterPolicyTermination : FactStatus
  expiredInFlight : FactStatus
  beforeNextFlightPlanLanding : FactStatus
  elapsedMinutesAfterExpiry : Option Nat
  continuationFavorableToVictim : FactStatus
  damageOutsideDesignatedTerritory : FactStatus
  excusedByForceMajeureOrAidOrNavError : FactStatus

/-- 第195条三输出：飞行中期满继续有效且对受害人有利、保险人/担保人法定抗辩成立、第1项期满抗辩成立。 -/
@[legal_auxiliary "第195条保险人限定抗辩三输出"]
structure Art195InsurerDefenseOutcome where
  midFlightContinuationActive : FactStatus
  expiryDefenseSucceeds : FactStatus
  insurerDefenseSucceeds : FactStatus
  deriving DecidableEq, Repr

/-- 第195条第1–2款：保险人/担保人除运营人抗辩与伪造证件抗辩外，仅可行使（一）期满抗辩（但飞行中期满在下一次计划降落前且不超过24小时 = `1440` 分钟内继续有效，且仅在对受害人有利时适用）及（二）超地域抗辩（不可抗力、援助他人、驾驶/航行/领航差错除外）。 -/
@[legal_model] def art195InsurerLimitedDefenses :
    LegalModel (Art195InsurerDefenseFacts → Art195InsurerDefenseOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 195, "1"⟩, "保险人和担保人除享有与民用航空器运营人相同的抗辩权，以及对于伪造证件进行抗辩的权利外，对于依照本章规定提出的赔偿请求只能进行下列抗辩："⟩
    "保险人/担保人抗辩严格限于运营人抗辩、伪造证件、有效终止后致损（受飞行中期满不超过24小时且在计划下一次降落前继续有效且须对受害人有利之限制）及指定地域外致损（受不可抗力、援助他人、驾驶/航行/领航差错之限制）。"
    "24小时精确以 `1440` 分钟闭上界刻画；非计划备降是否终止延续另设双候选解释。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 195, "1.1"⟩, "（一）损害发生在保险或者担保终止有效后；然而保险或者担保在飞行中期满的，该项保险或者担保在飞行计划中所载下一次降落前继续有效，但是不得超过二十四小时；"⟩ "第1款第1项期满抗辩与24小时飞行中延续。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 195, "1.2"⟩, "（二）损害发生在保险或者担保所指定的地区范围外，除非飞行超出该范围是由于不可抗力、援助他人所必需，或者驾驶、航行或者领航上的差错造成的。"⟩ "第1款第2项超地域抗辩与三项豁免。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 195, "2"⟩, "前款关于保险或者担保继续有效的规定，只在对受害人有利时适用。"⟩ "第2款继续有效仅在对受害人有利时适用。"])
    (externalFacts := ["运营人抗辩、伪造证件、期满后致损、飞行中期满、计划下一次降落前、期满后经过分钟数、继续有效对受害人有利、超指定地域、不可抗力/援助他人/驾驶航行领航差错。"])
    (fun f =>
      let continuation :=
        f.expiredInFlight.and
          (f.beforeNextFlightPlanLanding.and
            ((withinLimit 1440 f.elapsedMinutesAfterExpiry).and f.continuationFavorableToVictim))
      let expiryDefense := f.damageAfterPolicyTermination.and continuation.not
      let territoryDefense :=
        f.damageOutsideDesignatedTerritory.and f.excusedByForceMajeureOrAidOrNavError.not
      let anyDefense :=
        f.operatorDefenseValid.or
          (f.forgedDocumentDefense.or (expiryDefense.or territoryDefense))
      ⟨continuation, expiryDefense, anyDefense⟩)

/-- 第195条全称充要刻画（锁定24小时 = `1440` 分钟边界与第2款受害人有利条件）。 -/
theorem art195_insurer_defenses_iff (f : Art195InsurerDefenseFacts) :
    ((art195InsurerLimitedDefenses.expected f).midFlightContinuationActive = .established ↔
      f.expiredInFlight = .established ∧ f.beforeNextFlightPlanLanding = .established ∧
      (∃ m, f.elapsedMinutesAfterExpiry = some m ∧ m ≤ 1440) ∧
      f.continuationFavorableToVictim = .established) ∧
    ((art195InsurerLimitedDefenses.expected f).midFlightContinuationActive = .negated ↔
      f.expiredInFlight = .negated ∨ f.beforeNextFlightPlanLanding = .negated ∨
      (∃ m, f.elapsedMinutesAfterExpiry = some m ∧ 1440 < m) ∨
      f.continuationFavorableToVictim = .negated) ∧
    ((art195InsurerLimitedDefenses.expected f).expiryDefenseSucceeds = .established ↔
      f.damageAfterPolicyTermination = .established ∧
      (f.expiredInFlight = .negated ∨ f.beforeNextFlightPlanLanding = .negated ∨
        (∃ m, f.elapsedMinutesAfterExpiry = some m ∧ 1440 < m) ∨
        f.continuationFavorableToVictim = .negated)) ∧
    ((art195InsurerLimitedDefenses.expected f).expiryDefenseSucceeds = .negated ↔
      f.damageAfterPolicyTermination = .negated ∨
      (f.expiredInFlight = .established ∧ f.beforeNextFlightPlanLanding = .established ∧
        (∃ m, f.elapsedMinutesAfterExpiry = some m ∧ m ≤ 1440) ∧
        f.continuationFavorableToVictim = .established)) ∧
    ((art195InsurerLimitedDefenses.expected f).insurerDefenseSucceeds = .established ↔
      f.operatorDefenseValid = .established ∨ f.forgedDocumentDefense = .established ∨
      (f.damageAfterPolicyTermination = .established ∧
        (f.expiredInFlight = .negated ∨ f.beforeNextFlightPlanLanding = .negated ∨
          (∃ m, f.elapsedMinutesAfterExpiry = some m ∧ 1440 < m) ∨
          f.continuationFavorableToVictim = .negated)) ∨
      (f.damageOutsideDesignatedTerritory = .established ∧
        f.excusedByForceMajeureOrAidOrNavError = .negated)) ∧
    ((art195InsurerLimitedDefenses.expected f).insurerDefenseSucceeds = .negated ↔
      f.operatorDefenseValid = .negated ∧ f.forgedDocumentDefense = .negated ∧
      (f.damageAfterPolicyTermination = .negated ∨
        (f.expiredInFlight = .established ∧ f.beforeNextFlightPlanLanding = .established ∧
          (∃ m, f.elapsedMinutesAfterExpiry = some m ∧ m ≤ 1440) ∧
          f.continuationFavorableToVictim = .established)) ∧
      (f.damageOutsideDesignatedTerritory = .negated ∨
        f.excusedByForceMajeureOrAidOrNavError = .established)) := by
  simp [art195InsurerLimitedDefenses, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff, not_eq_established_iff,
    not_eq_negated_iff, withinLimit_eq_established_iff, withinLimit_eq_negated_iff]

/-- 第195条第1款第1项非计划备降双候选核验输入。 -/
@[legal_model] structure Art195DiversionLandingCase where
  expiredInFlight : Bool
  unscheduledDiversionOccurredBeforeDamage : Bool
  beforeFlightPlanDestinationLanding : Bool
  elapsedMinutesAfterExpiry : Nat
  favorableToVictim : Bool
  deriving DecidableEq, Repr

/-- 第195条第1款第1项双候选输出：按字面坚持至飞行计划所载降落（≤24h） vs. 任一实际备降即终止延续。 -/
@[legal_auxiliary "第195条非计划备降延续双候选输出"]
structure Art195DiversionDualOutcome where
  continuesUntilFlightPlanLanding : Bool
  terminatesAtAnyActualLanding : Bool
  deriving DecidableEq, Repr

/-- 第195条第1款第1项“飞行计划中所载下一次降落前”遇非计划备降双候选求值函数。 -/
@[legal_model] def art195DiversionDualEval :
    LegalModel (Art195DiversionLandingCase → Art195DiversionDualOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 195, "1.1"⟩, "（一）损害发生在保险或者担保终止有效后；然而保险或者担保在飞行中期满的，该项保险或者担保在飞行计划中所载下一次降落前继续有效，但是不得超过二十四小时；"⟩
    "并列比较“在飞行计划中所载下一次降落前继续有效”在24小时内发生非计划备降后再起飞飞往原计划目的地时，按字面延续至原计划降落与按实际降落即告终止两种读法。"
    "均保持 `.unverified` 留交法学复核。"
    (methods := [.literal, .systematic])
    (fun c =>
      let base := c.expiredInFlight && c.beforeFlightPlanDestinationLanding &&
        decide (c.elapsedMinutesAfterExpiry ≤ 1440) && c.favorableToVictim
      ⟨base, base && !c.unscheduledDiversionOccurredBeforeDamage⟩)

/-- 候选解释一：字面按原飞行计划所载下一次降落界定（24小时内中途非计划备降不影响向原计划降落点延续）。 -/
@[legal_model] def art195LiteralFlightPlanCandidate :
    Interpretation.Candidate Art195DiversionLandingCase where
  id := "cn_05_024-art195-literal-flight-plan-landing"
  provisionId := "cn_05_024:2026-07-01:195.1.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《民用航空法》第195条第1款第1项（字面飞行计划所载降落口径）"
             scopeNote := "待法学复核，不自动选边。" }
  status := .unverified
  applies := fun c => c.expiredInFlight = true ∧ c.favorableToVictim = true
  holds := fun c => (art195DiversionDualEval.expected c).continuesUntilFlightPlanLanding = true

/-- 候选解释二：实质飞行终结口径——中途已实施非计划备降着陆后即结束该次飞行，不再延续。 -/
@[legal_model] def art195ActualLandingCutoffCandidate :
    Interpretation.Candidate Art195DiversionLandingCase where
  id := "cn_05_024-art195-actual-landing-cutoff"
  provisionId := "cn_05_024:2026-07-01:195.1.1"
  methods := [.systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《民用航空法》第195条第1款第1项（实际着陆终结延续口径）"
             scopeNote := "待法学复核，不自动选边。" }
  status := .unverified
  applies := fun c => c.expiredInFlight = true ∧ c.favorableToVictim = true
  holds := fun c => (art195DiversionDualEval.expected c).terminatesAtAnyActualLanding = true

/-- 第195条非计划备降双候选容器与绑定。 -/
@[legal_model] structure Art195DiversionCandidatePair where
  literalFlightPlan : Interpretation.Candidate Art195DiversionLandingCase
  actualLandingCutoff : Interpretation.Candidate Art195DiversionLandingCase

@[legal_model] def art195DiversionCandidates : LegalModel Art195DiversionCandidatePair :=
  LegalModel.literal
    art195DiversionDualEval.reading.source
    "并列绑定第195条第1款第1项飞行中保险延续遇非计划备降两项未核验候选解释。"
    "均保持 `.unverified` 状态。"
    (methods := [.literal, .systematic])
    ⟨art195LiteralFlightPlanCandidate, art195ActualLandingCutoffCandidate⟩

/-- 第195条非计划备降双候选全称精确分歧域定理。 -/
theorem art195_diversion_disagreement_iff (c : Art195DiversionLandingCase) :
    (art195LiteralFlightPlanCandidate.holds c ∧ ¬ art195ActualLandingCutoffCandidate.holds c) ↔
      (c.expiredInFlight = true ∧ c.beforeFlightPlanDestinationLanding = true ∧
       c.elapsedMinutesAfterExpiry ≤ 1440 ∧ c.favorableToVictim = true ∧
       c.unscheduledDiversionOccurredBeforeDamage = true) := by
  cases c with
  | mk e u b m fv =>
    cases e <;> cases u <;> cases b <;> cases fv <;>
      simp [art195LiteralFlightPlanCandidate, art195ActualLandingCutoffCandidate,
        art195DiversionDualEval]

/-- 第195条非重言三态见证（含未备降一致、1440分备降分歧、1441分超24小时均否定）。 -/
theorem art195_diversion_candidates_witness :
    DisagreeOn
      (fun c => c.expiredInFlight = true ∧ c.favorableToVictim = true)
      art195LiteralFlightPlanCandidate.holds
      art195ActualLandingCutoffCandidate.holds ∧
    art195DiversionDualEval.expected ⟨true, false, true, 1440, true⟩ = ⟨true, true⟩ ∧
    art195DiversionDualEval.expected ⟨true, true, true, 1440, true⟩ = ⟨true, false⟩ ∧
    art195DiversionDualEval.expected ⟨true, true, true, 1441, true⟩ = ⟨false, false⟩ := by
  refine ⟨⟨⟨true, true, true, 1440, true⟩, ⟨rfl, rfl⟩,
    Or.inl ⟨by simp [art195LiteralFlightPlanCandidate]; decide,
            by simp [art195ActualLandingCutoffCandidate]; decide⟩⟩,
    by decide, by decide, by decide⟩

/-- 第196条第1款明列的受害人可直接起诉保险人或担保人的三项情形。 -/
@[legal_model, legal_non_action] inductive Art196DirectActionGround where
  | policyContinuesUnderArt195
  | operatorBankrupt
  | directSuitByInsuranceOrGuaranteeLaw
  deriving DecidableEq, Repr

/-- 第196条直接诉权三项事由清单。 -/
@[legal_model] def art196DirectActionGrounds : LegalModel (List Art196DirectActionGround) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 196, "1"⟩, "仅在下列情形下，受害人可以直接对保险人或者担保人提起诉讼："⟩
    "受害人直接起诉保险人或担保人以法定三项情形为限；且保险人/担保人除第195条第1款抗辩外不得以保险或担保无效或追溯力终止抗辩。"
    "“仅在下列情形下”系封闭列举。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 196, "1.1"⟩, "（一）依据本法第一百九十五条第一款第一项、第二项规定，保险或者担保继续有效的；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 196, "1.2"⟩, "（二）民用航空器运营人破产的；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 196, "1.3"⟩, "（三）依据有关保险合同或者担保合同的法律规定提起直接诉讼的。"⟩ "第三项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 196, "2"⟩, "除本法第一百九十五条第一款规定的抗辩权，保险人或者担保人对受害人依照本章规定提起的直接诉讼不得以保险或者担保的无效或者追溯力终止为由进行抗辩。"⟩ "第2款禁止无效或追溯终止抗辩。"])
    [.policyContinuesUnderArt195, .operatorBankrupt, .directSuitByInsuranceOrGuaranteeLaw]

/-- 第196条三项直接诉权词项映射。 -/
@[legal_model] def art196DirectActionGroundTerms :
    LegalModel.EnumerationMapping art196DirectActionGrounds :=
  art196DirectActionGrounds.mapAtoms [
    ("依据本法第一百九十五条第一款第一项、第二项规定，保险或者担保继续有效的", .policyContinuesUnderArt195),
    ("民用航空器运营人破产的", .operatorBankrupt),
    ("依据有关保险合同或者担保合同的法律规定提起直接诉讼的", .directSuitByInsuranceOrGuaranteeLaw)
  ]

/-- 第196条第1–2款核验输入：三项直接诉权法定事由、保险人/担保人是否拟以无效或追溯力终止抗辩，
以及该抗辩是否落入第195条第1款保留抗辩范围。 -/
@[legal_model] structure Art196DirectActionFacts where
  groundPresent : Art196DirectActionGround → FactStatus
  invokesInvalidityOrRetroTermination : FactStatus
  fallsUnderArt195PreservedDefense : FactStatus

/-- 第196条第1–2款两输出：
1. `directActionAvailable`：受害人依第196条第1款三项封闭事由是否享有本章直接诉权；
2. `invalidityDefenseBarredByArt196`：在依本章提起的直接诉讼适用范围内，保险人或担保人拟以无效或追溯力终止抗辩（且不属于第195条第1款保留抗辩）是否触发第196条第2款禁令。
本输出绝不将无直接诉权或未触发本款禁令解释为保险人享有实体抗辩许可；第195条第1款保留抗辩的实体成立要件另由 `art195InsurerLimitedDefenses` 独立核验。 -/
@[legal_auxiliary "第196条直接诉权与第2款抗辩禁令触发两输出"]
structure Art196DirectActionOutcome where
  directActionAvailable : FactStatus
  invalidityDefenseBarredByArt196 : FactStatus
  deriving DecidableEq, Repr

/-- 第196条第1–2款：直接诉权成立判定及第2款无效/追溯终止抗辩禁令触发判定。 -/
@[legal_model] def art196DirectActionAndDefenseBar :
    LegalModel (Art196DirectActionFacts → Art196DirectActionOutcome) :=
  LegalModel.literal
    art196DirectActionGrounds.reading.source
    "三项法定直接诉权事由任一成立即享有本章直接诉权；在依本章提起的直接诉讼适用范围内，除第195条第1款规定的抗辩权外，保险人或担保人拟以保险或担保无效或者追溯力终止为由抗辩的，触发第196条第2款禁止抗辩红线。"
    "第一输出 `directActionAvailable` 仅判定第196条第1款直接诉权；第二输出 `invalidityDefenseBarredByArt196` 仅判定第196条第2款禁令何时触发。三项事由均不成立时本款禁令不触发，但不据此肯定保险人享有实体抗辩许可（拟援引亦不证明有权援引）；第195条第1款保留抗辩依但书不落入本款禁令，其实际成立边界另见 `art195InsurerLimitedDefenses`。"
    (supporting := art196DirectActionGrounds.reading.supporting)
    (externalFacts := ["三项直接诉权事由核定状态、保险人/担保人是否拟以无效或追溯力终止抗辩、该抗辩是否属于第195条第1款保留抗辩。"])
    (fun f =>
      let canSue := anyStatus (art196DirectActionGrounds.expected.map f.groundPresent)
      let barTriggered :=
        canSue.and (f.invokesInvalidityOrRetroTermination.and f.fallsUnderArt195PreservedDefense.not)
      ⟨canSue, barTriggered⟩)

/-- 第196条全称充要刻画（严格刻画直接诉权与第2款禁令在适用范围内的触发边界，不将无直接诉权证成为允许抗辩）。 -/
theorem art196_direct_action_iff (f : Art196DirectActionFacts) :
    ((art196DirectActionAndDefenseBar.expected f).directActionAvailable = .established ↔
      ∃ k ∈ art196DirectActionGrounds.expected, f.groundPresent k = .established) ∧
    ((art196DirectActionAndDefenseBar.expected f).directActionAvailable = .negated ↔
      ∀ k ∈ art196DirectActionGrounds.expected, f.groundPresent k = .negated) ∧
    ((art196DirectActionAndDefenseBar.expected f).invalidityDefenseBarredByArt196 = .established ↔
      (∃ k ∈ art196DirectActionGrounds.expected, f.groundPresent k = .established) ∧
      f.invokesInvalidityOrRetroTermination = .established ∧
      f.fallsUnderArt195PreservedDefense = .negated) ∧
    ((art196DirectActionAndDefenseBar.expected f).invalidityDefenseBarredByArt196 = .negated ↔
      (∀ k ∈ art196DirectActionGrounds.expected, f.groundPresent k = .negated) ∨
      f.invokesInvalidityOrRetroTermination = .negated ∨
      f.fallsUnderArt195PreservedDefense = .established) := by
  simp [art196DirectActionAndDefenseBar, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff, anyStatus_eq_established_iff,
    anyStatus_eq_negated_iff]

/-- 第196条边界区分见证：
1. 仅运营人破产成立、保险人拟以无效抗辩且非第195条保留抗辩：享有直接诉权且触发第2款抗辩禁令；
2. 三项直接诉权事由均不成立、保险人拟以无效抗辩：无直接诉权且第2款禁令未触发（模型不输出“抗辩允许”）；
3. 享有直接诉权但抗辩落入第195条第1款保留抗辩：第2款禁令不触发，归由第195条独立审查；
4. 直接诉权事由或保留抗辩属性未查明时保持 `.undetermined`，严格区分事实未决与明确否定。 -/
theorem art196_defense_bar_and_boundary_witness :
    let onlyBankrupt : Art196DirectActionGround → FactStatus
      | .operatorBankrupt => .established
      | _ => .negated
    let noGround : Art196DirectActionGround → FactStatus := fun _ => .negated
    let unknownBankrupt : Art196DirectActionGround → FactStatus
      | .operatorBankrupt => .undetermined
      | _ => .negated
    art196DirectActionAndDefenseBar.expected ⟨onlyBankrupt, .established, .negated⟩ =
      ⟨.established, .established⟩ ∧
    art196DirectActionAndDefenseBar.expected ⟨noGround, .established, .negated⟩ =
      ⟨.negated, .negated⟩ ∧
    art196DirectActionAndDefenseBar.expected ⟨onlyBankrupt, .established, .established⟩ =
      ⟨.established, .negated⟩ ∧
    art196DirectActionAndDefenseBar.expected ⟨unknownBankrupt, .established, .negated⟩ =
      ⟨.undetermined, .undetermined⟩ ∧
    art196DirectActionAndDefenseBar.expected ⟨onlyBankrupt, .established, .undetermined⟩ =
      ⟨.established, .undetermined⟩ := by
  decide

/-- 第197条：依照第194条提供的保险或担保，应当被专门指定优先支付第十章规定的赔偿。 -/
@[legal_model] def art197DedicatedPriorityPayment :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 197, "1"⟩, "依照本法第一百九十四条规定提供的保险或者担保，应当被专门指定优先支付本章规定的赔偿。"⟩
    "第194条强制第三人责任险或财务担保须专门指定优先用于支付第十章第三人赔偿。"
    "与第198条排除运营人债权人扣留共同构成专项责任财产隔离。"
    (externalFacts := ["属于第194条提供的保险或担保、已专门指定优先支付第十章赔偿。"])
    (fun isArt194Security designatedPriorityForCh10 =>
      isArt194Security.and designatedPriorityForCh10)

/-- 第197条全称充要刻画。 -/
theorem art197_dedicated_priority_iff (s d : FactStatus) :
    (art197DedicatedPriorityPayment.expected s d = .established ↔
      s = .established ∧ d = .established) ∧
    (art197DedicatedPriorityPayment.expected s d = .negated ↔
      s = .negated ∨ d = .negated) := by
  simp [art197DedicatedPriorityPayment, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第198条两输出：
1. `shieldedFromOperatorCreditors`：款项当前受第198条防运营人债权人扣留与处理的特别保护；
2. `art198SpecialShieldLifted`：该类应付运营人款项上第198条设定的特别防扣留限制已因第三人赔偿请求获满足而解除（仅表示本条特别限制不再适用，不产生或肯定债权人的实体扣留、保全或强制执行处分权）。 -/
@[legal_auxiliary "第198条第三人赔付隔离保护与特别限制解除两输出"]
structure Art198CreditorShieldOutcome where
  shieldedFromOperatorCreditors : FactStatus
  art198SpecialShieldLifted : FactStatus
  deriving DecidableEq, Repr

/-- 第198条：保险人应当支付给运营人的款项，在第十章第三人赔偿请求未满足前，不受运营人债权人扣留和处理。 -/
@[legal_model] def art198CreditorAttachmentShield :
    LegalModel (FactStatus → FactStatus → Art198CreditorShieldOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 198, "1"⟩, "保险人应当支付给民用航空器运营人的款项，在本章规定的第三人的赔偿请求未满足前，不受民用航空器运营人的债权人的扣留和处理。"⟩
    "只要保险人应付运营人款项对应的第十章第三人赔偿请求尚未获得满足，该款项即受第198条特别隔离保护，不受运营人债权人扣留和处理；赔偿请求获满足后仅解除本条特别限制，不据此创设债权人的扣留或处分权。"
    "第一输出 `shieldedFromOperatorCreditors` 为款项受本条防扣留隔离保护；第二输出 `art198SpecialShieldLifted` 最多表示该类款项上第198条特别防扣留限制已解除，绝不表示债权人已取得民事保全、扣留或强制执行权限（另依民事与执行法律核定）。"
    (externalFacts := ["属于保险人应付给运营人的款项、第十章第三人赔偿请求已获满足。"])
    (fun isInsurerPayoutToOperator ch10ClaimsSatisfied =>
      ⟨isInsurerPayoutToOperator.and ch10ClaimsSatisfied.not,
       isInsurerPayoutToOperator.and ch10ClaimsSatisfied⟩)

/-- 第198条全称充要刻画（保留隔离保护第一输出，明确第二输出仅表本条特别限制已解除）。 -/
theorem art198_creditor_shield_iff (p s : FactStatus) :
    ((art198CreditorAttachmentShield.expected p s).shieldedFromOperatorCreditors = .established ↔
      p = .established ∧ s = .negated) ∧
    ((art198CreditorAttachmentShield.expected p s).shieldedFromOperatorCreditors = .negated ↔
      p = .negated ∨ s = .established) ∧
    ((art198CreditorAttachmentShield.expected p s).art198SpecialShieldLifted = .established ↔
      p = .established ∧ s = .established) ∧
    ((art198CreditorAttachmentShield.expected p s).art198SpecialShieldLifted = .negated ↔
      p = .negated ∨ s = .negated) := by
  simp [art198CreditorAttachmentShield, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第198条隔离保护与特别限制解除边界见证（区分未满足受保护、已满足仅解除本条特别限制、请求满足状态未决及非本条款项）。 -/
theorem art198_shield_lift_boundary_witness :
    art198CreditorAttachmentShield.expected .established .negated = ⟨.established, .negated⟩ ∧
    art198CreditorAttachmentShield.expected .established .established = ⟨.negated, .established⟩ ∧
    art198CreditorAttachmentShield.expected .established .undetermined = ⟨.undetermined, .undetermined⟩ ∧
    art198CreditorAttachmentShield.expected .negated .established = ⟨.negated, .negated⟩ := by
  decide

/-! ## 第199–200条：二年诉讼时效/三年绝对上限（精确公历 + 双候选）与第三人适用范围 -/

/-- 第199条诉讼时效与三年绝对上限核验输入（使用精确 `Ymd` 公历日期）。 -/
@[legal_model] structure Art199LimitationFacts where
  damageDate : Ymd
  claimDate : Ymd
  hasValidTollingExtension : FactStatus
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第199条三输出：在二年普通时效内、在三年绝对上限内、综合判定未过时效（含中止/中断延续受三年绝对封顶）。 -/
@[legal_auxiliary "第199条二年时效与三年绝对上限三输出"]
structure Art199LimitationOutcome where
  withinOrdinaryTwoYears : FactStatus
  withinAbsoluteThreeYearCap : FactStatus
  claimTimely : FactStatus
  deriving DecidableEq, Repr

/-- 第199条：第三人损害赔偿诉讼时效为二年，自损害发生之日起计算；但在任何情况下时效期间不得超过自损害发生之日起三年。 -/
@[legal_model] def art199ThirdPartyLimitation :
    LegalModel (Art199LimitationFacts → Art199LimitationOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 199, "1"⟩, "第三人损害赔偿的诉讼时效期间为二年，自损害发生之日起计算；但是，在任何情况下，时效期间不得超过自损害发生之日起三年。"⟩
    "直接调用 `TimePeriod.computePeriodEnd` 计算精确公历二年与三年届满日：二年内起诉恒及时；超过三年任何情况下均已超期；落入（二年，三年]区间时须具备合法时效延续事由方仍及时。"
    "对“自损害发生之日起计算”排除/包含损害发生当日两种口径另设双候选解释。"
    (externalFacts := ["损害发生日期、起诉主张日期、存在合法时效中止或中断延续事由。"])
    (fun f =>
      let w2 := withinCalendarPeriod f.damageDate f.claimDate (.years 2) f.startRule f.policy f.schedule
      let w3 := withinCalendarPeriod f.damageDate f.claimDate (.years 3) f.startRule f.policy f.schedule
      let timely := w3.and (w2.or f.hasValidTollingExtension)
      ⟨w2, w3, timely⟩)

/-- 第199条全称充要刻画。 -/
theorem art199_third_party_limitation_iff (f : Art199LimitationFacts) :
    ((art199ThirdPartyLimitation.expected f).withinOrdinaryTwoYears = .established ↔
      ∃ end2,
        exactPeriodEnd f.damageDate (.years 2) f.startRule f.policy f.schedule = .determined end2 ∧
        f.damageDate.valid = true ∧ f.claimDate.valid = true ∧ end2.valid = true ∧
        f.damageDate.toOrdinal ≤ f.claimDate.toOrdinal ∧ f.claimDate.toOrdinal ≤ end2.toOrdinal) ∧
    ((art199ThirdPartyLimitation.expected f).withinOrdinaryTwoYears = .negated ↔
      ∃ end2,
        exactPeriodEnd f.damageDate (.years 2) f.startRule f.policy f.schedule = .determined end2 ∧
        f.damageDate.valid = true ∧ f.claimDate.valid = true ∧ end2.valid = true ∧
        f.damageDate.toOrdinal ≤ f.claimDate.toOrdinal ∧ end2.toOrdinal < f.claimDate.toOrdinal) ∧
    ((art199ThirdPartyLimitation.expected f).withinAbsoluteThreeYearCap = .established ↔
      ∃ end3,
        exactPeriodEnd f.damageDate (.years 3) f.startRule f.policy f.schedule = .determined end3 ∧
        f.damageDate.valid = true ∧ f.claimDate.valid = true ∧ end3.valid = true ∧
        f.damageDate.toOrdinal ≤ f.claimDate.toOrdinal ∧ f.claimDate.toOrdinal ≤ end3.toOrdinal) ∧
    ((art199ThirdPartyLimitation.expected f).withinAbsoluteThreeYearCap = .negated ↔
      ∃ end3,
        exactPeriodEnd f.damageDate (.years 3) f.startRule f.policy f.schedule = .determined end3 ∧
        f.damageDate.valid = true ∧ f.claimDate.valid = true ∧ end3.valid = true ∧
        f.damageDate.toOrdinal ≤ f.claimDate.toOrdinal ∧ end3.toOrdinal < f.claimDate.toOrdinal) ∧
    ((art199ThirdPartyLimitation.expected f).claimTimely = .established ↔
      (∃ end3,
        exactPeriodEnd f.damageDate (.years 3) f.startRule f.policy f.schedule = .determined end3 ∧
        f.damageDate.valid = true ∧ f.claimDate.valid = true ∧ end3.valid = true ∧
        f.damageDate.toOrdinal ≤ f.claimDate.toOrdinal ∧ f.claimDate.toOrdinal ≤ end3.toOrdinal) ∧
      ((∃ end2,
        exactPeriodEnd f.damageDate (.years 2) f.startRule f.policy f.schedule = .determined end2 ∧
        f.damageDate.valid = true ∧ f.claimDate.valid = true ∧ end2.valid = true ∧
        f.damageDate.toOrdinal ≤ f.claimDate.toOrdinal ∧ f.claimDate.toOrdinal ≤ end2.toOrdinal) ∨
       f.hasValidTollingExtension = .established)) ∧
    ((art199ThirdPartyLimitation.expected f).claimTimely = .negated ↔
      (∃ end3,
        exactPeriodEnd f.damageDate (.years 3) f.startRule f.policy f.schedule = .determined end3 ∧
        f.damageDate.valid = true ∧ f.claimDate.valid = true ∧ end3.valid = true ∧
        f.damageDate.toOrdinal ≤ f.claimDate.toOrdinal ∧ end3.toOrdinal < f.claimDate.toOrdinal) ∨
      ((∃ end2,
        exactPeriodEnd f.damageDate (.years 2) f.startRule f.policy f.schedule = .determined end2 ∧
        f.damageDate.valid = true ∧ f.claimDate.valid = true ∧ end2.valid = true ∧
        f.damageDate.toOrdinal ≤ f.claimDate.toOrdinal ∧ end2.toOrdinal < f.claimDate.toOrdinal) ∧
       f.hasValidTollingExtension = .negated)) := by
  simp [art199ThirdPartyLimitation, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    withinCalendarPeriod_eq_established_iff, withinCalendarPeriod_eq_negated_iff]

/-- 第199条三年绝对上限起算日双候选核验输入。 -/
@[legal_model] structure Art199CapStartDayCase where
  damageDate : Ymd
  claimDate : Ymd
  deriving DecidableEq, Repr

/-- 第199条三年绝对上限双候选输出。 -/
@[legal_auxiliary "第199条三年绝对上限起算日双候选输出"]
structure Art199CapStartDayDualOutcome where
  withinThreeYearsIfExcludeStartDay : Option Bool
  withinThreeYearsIfIncludeStartDay : Option Bool
  deriving DecidableEq, Repr

/-- 第199条“不得超过自损害发生之日起三年”排除起算日与包含起算日双候选求值函数。 -/
@[legal_model] def art199CapStartDayDualEval :
    LegalModel (Art199CapStartDayCase → Art199CapStartDayDualOutcome) :=
  LegalModel.literal
    art199ThirdPartyLimitation.reading.source
    "并行比较第199条三年绝对上限按次日起算（`.excludeStartDay`）与字面包含损害发生当日（`.includeStartDay`）两种口径。"
    "均保持 `.unverified` 留交法学复核。"
    (methods := [.literal, .systematic])
    (fun c =>
      let evalRule (r : StartRule) : Option Bool :=
        match exactPeriodEnd c.damageDate (.years 3) r .noRollover calendarOnlySchedule with
        | .determined endDay =>
          match ymdLe? c.damageDate c.claimDate, ymdLe? c.claimDate endDay with
          | some true, some ok => some ok
          | _, _ => none
        | .unknown _ => none
      ⟨evalRule .excludeStartDay, evalRule .includeStartDay⟩)

/-- 候选解释一：排除损害发生当日（参照民法典第201条期间次日起算通例）。 -/
@[legal_model] def art199ExcludeStartCandidate :
    Interpretation.Candidate Art199CapStartDayCase where
  id := "cn_05_024-art199-exclude-start-day"
  provisionId := "cn_05_024:2026-07-01:199.1"
  methods := [.systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《民用航空法》第199条（排除损害发生当日次日起算三年上限）"
             scopeNote := "待法学复核，不自动选边。" }
  status := .unverified
  applies := fun c => c.damageDate.valid = true ∧ c.claimDate.valid = true
  holds := fun c => (art199CapStartDayDualEval.expected c).withinThreeYearsIfExcludeStartDay = some true

/-- 候选解释二：字面包含损害发生当日。 -/
@[legal_model] def art199IncludeStartCandidate :
    Interpretation.Candidate Art199CapStartDayCase where
  id := "cn_05_024-art199-include-start-day"
  provisionId := "cn_05_024:2026-07-01:199.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《民用航空法》第199条（字面包含损害发生当日三年上限）"
             scopeNote := "待法学复核，不自动选边。" }
  status := .unverified
  applies := fun c => c.damageDate.valid = true ∧ c.claimDate.valid = true
  holds := fun c => (art199CapStartDayDualEval.expected c).withinThreeYearsIfIncludeStartDay = some true

/-- 第199条起算日双候选容器与绑定。 -/
@[legal_model] structure Art199CapStartDayCandidatePair where
  excludeStartDay : Interpretation.Candidate Art199CapStartDayCase
  includeStartDay : Interpretation.Candidate Art199CapStartDayCase

@[legal_model] def art199CapStartDayCandidates : LegalModel Art199CapStartDayCandidatePair :=
  LegalModel.literal
    art199ThirdPartyLimitation.reading.source
    "并列绑定第199条三年绝对时效上限起算日排除与包含两项未核验候选解释。"
    "均保持 `.unverified` 状态。"
    (methods := [.literal, .systematic])
    ⟨art199ExcludeStartCandidate, art199IncludeStartCandidate⟩

/-- 第199条起算日双候选全称精确分歧域定理。 -/
theorem art199_cap_start_day_disagreement_iff (c : Art199CapStartDayCase) (eEx eIn : Ymd)
    (hEx : exactPeriodEnd c.damageDate (.years 3) .excludeStartDay .noRollover calendarOnlySchedule = .determined eEx)
    (hIn : exactPeriodEnd c.damageDate (.years 3) .includeStartDay .noRollover calendarOnlySchedule = .determined eIn)
    (hvd : c.damageDate.valid = true) (hvc : c.claimDate.valid = true)
    (hvEx : eEx.valid = true) (hvIn : eIn.valid = true)
    (hord : c.damageDate.toOrdinal ≤ c.claimDate.toOrdinal) :
    (art199ExcludeStartCandidate.holds c ∧ ¬ art199IncludeStartCandidate.holds c) ↔
      (eIn.toOrdinal < c.claimDate.toOrdinal ∧ c.claimDate.toOrdinal ≤ eEx.toOrdinal) := by
  unfold art199ExcludeStartCandidate art199IncludeStartCandidate art199CapStartDayDualEval
  simp only [literal_expected, hEx, hIn, ymdLe?, hvd, hvc, hvEx, hvIn, Bool.and_self, ↓reduceIte,
    hord, decide_true, Option.some.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, hn2⟩
    exact ⟨Nat.lt_of_not_le hn2, h1⟩
  · rintro ⟨hlt, h1⟩
    exact ⟨h1, Nat.not_le.mpr hlt⟩

/-- 第199条闰年校验与三态非重言见证（2024-02-29 起两年 2026-02-28、三年 2027-02-28；2026-07-01 起算三年 2029-06-30/07-01/07-02 三态分流）。 -/
theorem art199_cap_start_day_witness_and_leap :
    DisagreeOn
      (fun c => c.damageDate.valid = true ∧ c.claimDate.valid = true)
      art199ExcludeStartCandidate.holds
      art199IncludeStartCandidate.holds ∧
    exactPeriodEnd ⟨2024, 2, 29⟩ (.years 2) = .determined ⟨2026, 2, 28⟩ ∧
    exactPeriodEnd ⟨2024, 2, 29⟩ (.years 3) = .determined ⟨2027, 2, 28⟩ ∧
    art199CapStartDayDualEval.expected ⟨⟨2026, 7, 1⟩, ⟨2029, 6, 30⟩⟩ = ⟨some true, some true⟩ ∧
    art199CapStartDayDualEval.expected ⟨⟨2026, 7, 1⟩, ⟨2029, 7, 1⟩⟩ = ⟨some true, some false⟩ ∧
    art199CapStartDayDualEval.expected ⟨⟨2026, 7, 1⟩, ⟨2029, 7, 2⟩⟩ = ⟨some false, some false⟩ := by
  refine ⟨⟨⟨⟨2026, 7, 1⟩, ⟨2029, 7, 1⟩⟩, by decide,
    Or.inl ⟨by simp [art199ExcludeStartCandidate]; decide,
            by simp [art199IncludeStartCandidate]; decide⟩⟩,
    by decide, by decide, by decide, by decide, by decide⟩

/-- 第200条第1款排除在“第三人”之外的四类主体身份。 -/
@[legal_model, legal_non_action] inductive Art200VictimRole where
  | aircraftOperator
  | passenger
  | cargoShipper
  | cargoConsignee
  | otherPerson
  deriving DecidableEq, Repr

/-- 第200条主体身份清单。 -/
@[legal_model] def art200VictimRoles : LegalModel (List Art200VictimRole) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 200, "1"⟩, "本章所称第三人，是指除民用航空器运营人、旅客、货物的托运人及收货人以外的其他人。"⟩
    "仅民用航空器运营人、旅客、货物托运人及收货人以外的其他人构成第十章所称第三人。"
    "须同时检验第2款两项不适用本章的损害情形。"
    [.aircraftOperator, .passenger, .cargoShipper, .cargoConsignee, .otherPerson]

/-- 第200条主体身份词项映射。 -/
@[legal_model] def art200VictimRoleTerms :
    LegalModel.EnumerationMapping art200VictimRoles :=
  art200VictimRoles.mapAtoms [
    ("民用航空器运营人", .aircraftOperator),
    ("旅客", .passenger),
    ("货物的托运人", .cargoShipper),
    ("收货人", .cargoConsignee),
    ("其他人", .otherPerson)
  ]

/-- 第200条第1–2款：第三人身份认定及第十章适用排除（飞行中航空器/机上人物损害、合同或劳动法职工赔偿约束损害）。 -/
@[legal_model] def art200ChapterTenScope :
    LegalModel (Art200VictimRole → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    art200VictimRoles.reading.source
    "受害人须为运营人、旅客、托运人、收货人以外的其他人，且损害不属于对飞行中航空器/机上人物之损害，亦不受其与运营人/使用人所订合同或劳动合同职工赔偿法律约束，方适用第十章。"
    "第一输出为属于第十章所称第三人，第二输出为第十章整体适用。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 200, "2"⟩, "本章规定不适用于下列损害："⟩ "第2款排除适用统领句。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 200, "2.1"⟩, "（一）对飞行中的民用航空器或者对该航空器上的人或者物造成的损害；"⟩ "第2款第1项排除飞行中航空器及机上人物损害。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 200, "2.2"⟩, "（二）为受害人同民用航空器运营人或者同发生损害时对民用航空器有使用权的人订立的合同所约束，或者为适用两方之间的劳动合同的法律有关职工赔偿的规定所约束的损害。"⟩ "第2款第2项排除合同或劳动职工赔偿约束损害。"])
    (externalFacts := ["受害人身份、是否对飞行中航空器或机上人物造成损害、是否受合同或劳动法职工赔偿规定约束。"])
    (fun role damageToInFlightAircraftOrOnboard governedByContractOrLaborLaw =>
      let isThirdParty : FactStatus :=
        match role with
        | .otherPerson => .established
        | .aircraftOperator | .passenger | .cargoShipper | .cargoConsignee => .negated
      let ch10Applies := isThirdParty.and
        (damageToInFlightAircraftOrOnboard.not.and governedByContractOrLaborLaw.not)
      (isThirdParty, ch10Applies))

/-- 第200条全称充要刻画。 -/
theorem art200_chapter_ten_scope_iff (r : Art200VictimRole) (inf cont : FactStatus) :
    ((art200ChapterTenScope.expected r inf cont).1 = .established ↔ r = .otherPerson) ∧
    ((art200ChapterTenScope.expected r inf cont).1 = .negated ↔ r ≠ .otherPerson) ∧
    ((art200ChapterTenScope.expected r inf cont).2 = .established ↔
      r = .otherPerson ∧ inf = .negated ∧ cont = .negated) ∧
    ((art200ChapterTenScope.expected r inf cont).2 = .negated ↔
      r ≠ .otherPerson ∨ inf = .established ∨ cont = .established) := by
  cases r <;>
    simp [art200ChapterTenScope, FactStatus.and_eq_established_iff, and_eq_negated_iff,
      not_eq_established_iff, not_eq_negated_iff]

end CnLaw.Semantics.Economic.CivilAviation.ThirdPartySurfaceLiability
