import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Procedural.LaborDisputeArbitration.Editions
import CnLaw.Semantics.Procedural.LaborDisputeArbitration.ArbitrationInstitutionsAndParties
import CnLaw.Semantics.Procedural.LaborDisputeArbitration.LimitationAndFiling

/-!
# 《中华人民共和国劳动争议调解仲裁法》先予执行、裁决表决、终局裁决与附则（第44至53条）

- 官方法源：《中华人民共和国劳动争议调解仲裁法》（2007年12月29日通过，2008年5月1日施行，
  `cn_09_007`，固定语料 `corpus/labor_arbitration_law.md`）。
- 覆盖范围：第三章第三节第44至51条及第四章附则第52、53条。
  第43条（45日审限与15日延期）已由 `CnLaw.Semantics.Procedural.LaborArbitration.Period` 覆盖；
  第54条（整法施行日）由本专题 `Editions` 覆盖，本文件不重复登记。
- 精确算术与跨条张力说明：
  1. 第47条第1项“不超过当地月最低工资标准十二个月金额”采用整数“分”（`Nat`）精确计算，
     对 `monthlyMinWageFen = 0` 或空项目列表失败关闭；并列呈现单项核定（`labor_arbitration_case_rules` 第50条
     及 `labor_dispute_interp1` 第19条口径）与合计总额两项 `.unverified` 候选解释并证明非空 `DisagreeOn`；
  2. 第48、49、50条 15 日/30 日救济期限复用 `CnLaw.TimePeriod.computePeriodEnd`；
  3. 显性证明第47、48、49、51条在单部法条文本内的并行救济与即刻生效衔接空白（`interpretiveGap` 线索，
     实务中由《最高人民法院关于审理劳动争议案件适用法律问题的解释（一）》第21、25条协调，交法学复核）。
-/

namespace CnLaw.Semantics.Procedural.LaborDisputeArbitration.AwardsRemediesAndSupplementary

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.Procedural.LaborDisputeArbitration.Editions
open CnLaw.Semantics.Procedural.LaborDisputeArbitration.ArbitrationInstitutionsAndParties
open CnLaw.Semantics.Procedural.LaborDisputeArbitration.LimitationAndFiling

/-! ## 第44条：先予执行范围、双要件与劳动者免担保 -/

/-- 第44条第1款明列的可申请先予执行的四类劳动者追索案件事项。 -/
@[legal_model, legal_non_action] inductive Art44AdvanceClaimKind where
  | laborRemuneration
  | workInjuryMedicalFee
  | economicCompensation
  | damages
  deriving DecidableEq, Repr

/-- 第44条第1款可先予执行事项清单。 -/
@[legal_model] def art44AdvanceClaimKinds : LegalModel (List Art44AdvanceClaimKind) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 44) "1"
      "仲裁庭对追索劳动报酬、工伤医疗费、经济补偿或者赔偿金的案件，根据当事人的申请，可以裁决先予执行，移送人民法院执行。")
    "先予执行仅限于追索劳动报酬、工伤医疗费、经济补偿或者赔偿金四类案件，并须依当事人申请移送人民法院执行。"
    "仲裁庭享有“可以裁决”的裁量权；具体执行程序适用《民事诉讼法》。"
    [.laborRemuneration, .workInjuryMedicalFee, .economicCompensation, .damages]

/-- 第44条第1款事项原文词项映射。 -/
@[legal_model] def art44AdvanceClaimKindTerms :
    LegalModel.EnumerationMapping art44AdvanceClaimKinds :=
  art44AdvanceClaimKinds.mapAtoms [
    ("劳动报酬", .laborRemuneration),
    ("工伤医疗费", .workInjuryMedicalFee),
    ("经济补偿", .economicCompensation),
    ("赔偿金", .damages)
  ]

/-- 第44条先予执行审查事实输入。 -/
@[legal_model] structure Art44AdvanceExecutionFacts where
  claimKind : Art44AdvanceClaimKind
  partyApplied : FactStatus
  rightsAndObligationsClear : FactStatus
  nonExecutionSeriouslyAffectsLivelihood : FactStatus
  applicantIsWorker : FactStatus
  securityProvided : FactStatus
  deriving DecidableEq, Repr

/-- 第44条：符合四类案件、当事人申请、权利义务关系明确、不先予执行将严重影响申请人生活四要件可裁决先予执行；
劳动者申请的可以不提供担保。 -/
@[legal_model] def art44AdvanceExecutionEligible :
    LegalModel (Art44AdvanceExecutionFacts → FactStatus) :=
  LegalModel.literal
    art44AdvanceClaimKinds.reading.source
    "仲裁庭裁决先予执行须同时具备当事人申请、权利义务关系明确及不先予执行将严重影响生活三项法定要件；劳动者申请先予执行的，未提供担保不影响资格。"
    "非劳动者申请时是否须提供担保按配套民诉规则另核，本模型在 `applicantIsWorker = .negated` 且未提供担保时返回未决而非径行许可。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 44) "2" "仲裁庭裁决先予执行的，应当符合下列条件：") "第44条第2款",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 44) "2.1" "（一）当事人之间权利义务关系明确；") "第44条第2款第1项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 44) "2.2" "（二）不先予执行将严重影响申请人的生活。") "第44条第2款第2项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 44) "3" "劳动者申请先予执行的，可以不提供担保。") "第44条第3款"
    ])
    (externalFacts := ["案件请求类别、当事人是否申请、权利义务关系是否明确、是否严重影响生活及申请人身份与担保情况。"])
    (fun f =>
      let _ := f.claimKind
      let securityGate : FactStatus := match f.applicantIsWorker with
        | .established => .established
        | .negated => match f.securityProvided with
          | .established => .established
          | .negated | .undetermined => .undetermined
        | .undetermined => match f.securityProvided with
          | .established => .established
          | .negated | .undetermined => .undetermined
      FactStatus.all
        [f.partyApplied, f.rightsAndObligationsClear,
         f.nonExecutionSeriouslyAffectsLivelihood, securityGate])

/-- 第44条全称三态刻画：先予执行在成立、否定与未决三态的完整充要条件（非劳动者未提供担保保持未决而非否定）。 -/
theorem art44_advance_execution_full_spec (f : Art44AdvanceExecutionFacts) :
    (art44AdvanceExecutionEligible.expected f = .established ↔
      f.partyApplied = .established ∧
      f.rightsAndObligationsClear = .established ∧
      f.nonExecutionSeriouslyAffectsLivelihood = .established ∧
      (f.applicantIsWorker = .established ∨ f.securityProvided = .established)) ∧
    (art44AdvanceExecutionEligible.expected f = .negated ↔
      f.partyApplied = .negated ∨
      f.rightsAndObligationsClear = .negated ∨
      f.nonExecutionSeriouslyAffectsLivelihood = .negated) ∧
    (f.partyApplied = .established → f.rightsAndObligationsClear = .established →
     f.nonExecutionSeriouslyAffectsLivelihood = .established →
     f.applicantIsWorker = .negated → f.securityProvided = .negated →
     art44AdvanceExecutionEligible.expected f = .undetermined) := by
  cases f with
  | mk k pa clr liv wkr sec =>
    cases k <;> cases pa <;> cases clr <;> cases liv <;> cases wkr <;> cases sec <;> decide

/-- 第44条：劳动者未提供担保仍可满足先予执行要件；权利义务不明确或不严重影响生活则均不满足。 -/
theorem art44_worker_no_security_and_two_conditions (k : Art44AdvanceClaimKind) :
    art44AdvanceExecutionEligible.expected
      ⟨k, .established, .established, .established, .established, .negated⟩ = .established ∧
    art44AdvanceExecutionEligible.expected
      ⟨k, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art44AdvanceExecutionEligible.expected
      ⟨k, .established, .established, .negated, .established, .established⟩ = .negated := by
  cases k <;> decide

/-! ## 第45条：合议庭多数意见、首席仲裁员破僵与少数意见记入笔录 -/

/-- 第45条三人仲裁庭表决结果输出（模型输出结构，非条文明列）。 -/
@[legal_auxiliary "第45条三人仲裁庭表决结果与少数意见存在标识"]
structure Art45PanelDecision where
  adoptedOpinion : Nat
  hasMinorityDissent : Bool
  deriving DecidableEq, Repr

/-- 第45条三人仲裁庭评议意见输入（各仲裁员意见以自然数标签区分是否一致）。 -/
@[legal_model] structure Art45VoteProfile where
  chiefOpinion : Nat
  memberOneOpinion : Nat
  memberTwoOpinion : Nat
  deriving DecidableEq, Repr

/-- 第45条：三人仲裁庭按多数意见作出裁决；不能形成多数意见（三人意见各异）时按首席仲裁员意见作出。 -/
@[legal_model] def art45MajorityOrChiefDecision :
    LegalModel (Art45VoteProfile → Art45PanelDecision) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 45) "1"
      "裁决应当按照多数仲裁员的意见作出，少数仲裁员的不同意见应当记入笔录。仲裁庭不能形成多数意见时，裁决应当按照首席仲裁员的意见作出。")
    "两名仲裁员意见一致即形成多数意见（即便与首席意见相反）；三人意见互不相同而无法形成多数意见时，按首席仲裁员意见作出；非全票一致时存在须记入笔录的少数不同意见。"
    "仅刻画三人合议庭表决规则；独任仲裁庭仅一名仲裁员，不适用合议表决。"
    (externalFacts := ["首席仲裁员与另两名仲裁员各自评议意见是否一致。"])
    (fun v =>
      if v.memberOneOpinion == v.memberTwoOpinion then
        ⟨v.memberOneOpinion, v.chiefOpinion != v.memberOneOpinion⟩
      else if v.chiefOpinion == v.memberOneOpinion then
        ⟨v.chiefOpinion, true⟩
      else if v.chiefOpinion == v.memberTwoOpinion then
        ⟨v.chiefOpinion, true⟩
      else
        ⟨v.chiefOpinion, true⟩)

/-- 第45条评议笔录对少数不同意见的记录合规核验输入。 -/
@[legal_model] structure Art45DissentRecordFacts where
  profile : Art45VoteProfile
  minorityOpinionRecordedInMinutes : FactStatus
  deriving DecidableEq, Repr

/-- 第45条第1句后段：存在少数仲裁员不同意见时，应当记入笔录。 -/
@[legal_model] def art45DissentRecordingCompliant :
    LegalModel (Art45DissentRecordFacts → FactStatus) :=
  LegalModel.literal
    art45MajorityOrChiefDecision.reading.source
    "凡评议未达成全体一致（存在少数不同意见或三人意见分歧）的，少数仲裁员不同意见应当记入笔录。"
    "全体一致时无少数意见，不触发额外记录义务。"
    (externalFacts := ["三位仲裁员意见分布以及不同意见是否已记入评议笔录。"])
    (fun f =>
      if (art45MajorityOrChiefDecision.expected f.profile).hasMinorityDissent then
        f.minorityOpinionRecordedInMinutes
      else
        .established)

/-- 第45条全称表决刻画：对任意三人意见分布，两人一致形成多数即采纳多数意见（含两普通仲裁员压倒首席），
三人互异时采纳首席意见，且当且仅当三人全票一致时无少数不同意见。 -/
theorem art45_panel_decision_universal (v : Art45VoteProfile) :
    (v.memberOneOpinion = v.memberTwoOpinion →
      art45MajorityOrChiefDecision.expected v =
        ⟨v.memberOneOpinion, v.chiefOpinion != v.memberOneOpinion⟩) ∧
    (v.memberOneOpinion ≠ v.memberTwoOpinion →
      art45MajorityOrChiefDecision.expected v = ⟨v.chiefOpinion, true⟩) ∧
    ((art45MajorityOrChiefDecision.expected v).hasMinorityDissent = false ↔
      v.chiefOpinion = v.memberOneOpinion ∧ v.memberOneOpinion = v.memberTwoOpinion) := by
  cases v with
  | mk c m1 m2 =>
    by_cases h12 : m1 = m2
    · by_cases hc1 : c = m1 <;>
        simp [art45MajorityOrChiefDecision, LegalModel.literal, h12, hc1]
    · by_cases hc1 : c = m1 <;> by_cases hc2 : c = m2 <;>
        simp [art45MajorityOrChiefDecision, LegalModel.literal, h12, hc1, hc2]

/-- 第45条少数意见记入笔录全称三态刻画：全体一致恒合规；非全体一致时合规当且仅当少数意见已记入笔录，否定当且仅当未记入笔录。 -/
theorem art45_dissent_recording_full_spec (f : Art45DissentRecordFacts) :
    (art45DissentRecordingCompliant.expected f = .established ↔
      (f.profile.chiefOpinion = f.profile.memberOneOpinion ∧
       f.profile.memberOneOpinion = f.profile.memberTwoOpinion) ∨
      f.minorityOpinionRecordedInMinutes = .established) ∧
    (art45DissentRecordingCompliant.expected f = .negated ↔
      ¬(f.profile.chiefOpinion = f.profile.memberOneOpinion ∧
        f.profile.memberOneOpinion = f.profile.memberTwoOpinion) ∧
      f.minorityOpinionRecordedInMinutes = .negated) := by
  have hDis := (art45_panel_decision_universal f.profile).2.2
  cases hd : (art45MajorityOrChiefDecision.expected f.profile).hasMinorityDissent with
  | false =>
    have hUnan := hDis.mp hd
    simp [art45DissentRecordingCompliant, LegalModel.literal, hd, hUnan]
  | true =>
    have hNotUnan : ¬(f.profile.chiefOpinion = f.profile.memberOneOpinion ∧
        f.profile.memberOneOpinion = f.profile.memberTwoOpinion) := by
      intro h; have := hDis.mpr h; rw [hd] at this; exact absurd this (by decide)
    simp [art45DissentRecordingCompliant, LegalModel.literal, hd, hNotUnan]

/-- 第45条：两名普通仲裁员形成多数时压倒首席意见；三人分歧时按首席意见裁决；有不同意见未记入笔录则不合规。 -/
theorem art45_majority_overrides_chief_and_three_way_tie_uses_chief :
    art45MajorityOrChiefDecision.expected ⟨1, 2, 2⟩ = ⟨2, true⟩ ∧
    art45MajorityOrChiefDecision.expected ⟨1, 2, 3⟩ = ⟨1, true⟩ ∧
    art45MajorityOrChiefDecision.expected ⟨1, 1, 1⟩ = ⟨1, false⟩ ∧
    art45DissentRecordingCompliant.expected ⟨⟨1, 2, 3⟩, .negated⟩ = .negated ∧
    art45DissentRecordingCompliant.expected ⟨⟨1, 2, 3⟩, .established⟩ = .established := by
  decide

/-! ## 第46条：裁决书五项必载内容、签章及不同意见仲裁员可不签名 -/

/-- 第46条明列的裁决书五项应当载明内容。 -/
@[legal_model, legal_non_action] inductive Art46AwardElement where
  | arbitrationClaims
  | disputedFacts
  | awardReasons
  | awardResult
  | awardDate
  deriving DecidableEq, Repr

/-- 第46条裁决书五项必载事项清单。 -/
@[legal_model] def art46AwardElements : LegalModel (List Art46AwardElement) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 46) "1"
      "裁决书应当载明仲裁请求、争议事实、裁决理由、裁决结果和裁决日期。裁决书由仲裁员签名，加盖劳动争议仲裁委员会印章。对裁决持不同意见的仲裁员，可以签名，也可以不签名。")
    "裁决书应当载明仲裁请求、争议事实、裁决理由、裁决结果与裁决日期五项法定内容。"
    "仅核对第46条形式载明与签章要件，不审查实体裁判结论是否正确。"
    [.arbitrationClaims, .disputedFacts, .awardReasons, .awardResult, .awardDate]

/-- 第46条必载事项原文词项映射。 -/
@[legal_model] def art46AwardElementTerms : LegalModel.EnumerationMapping art46AwardElements :=
  art46AwardElements.mapAtoms [
    ("仲裁请求", .arbitrationClaims),
    ("争议事实", .disputedFacts),
    ("裁决理由", .awardReasons),
    ("裁决结果", .awardResult),
    ("裁决日期", .awardDate)
  ]

/-- 第46条裁决书形式要件事实输入。 -/
@[legal_model] structure Art46AwardFacts where
  statesClaims : FactStatus
  statesDisputedFacts : FactStatus
  statesReasons : FactStatus
  statesResult : FactStatus
  statesDate : FactStatus
  supportingArbitratorsSigned : FactStatus
  commissionSealAffixed : FactStatus
  dissentingArbitratorSigned : FactStatus
  deriving DecidableEq, Repr

/-- 第46条：裁决书须具备五项必载内容、支持裁决的仲裁员签名及委员会印章；持不同意见的仲裁员签名与否不影响形式有效。 -/
@[legal_model] def art46AwardFormValid : LegalModel (Art46AwardFacts → FactStatus) :=
  LegalModel.literal
    art46AwardElements.reading.source
    "裁决书须载明五项法定要素、经赞成裁决的仲裁员签名并加盖委员会印章；对裁决持不同意见的仲裁员可以签名也可以不签名，其未签名不导致裁决书形式无效。"
    "不涵盖裁决书文字错漏补正规则。"
    (externalFacts := ["裁决书五项载明要素、赞成仲裁员签名、委员会印章以及不同意见仲裁员签名状态。"])
    (fun f =>
      match f.dissentingArbitratorSigned with
      | .established | .negated | .undetermined =>
        FactStatus.all
          [f.statesClaims, f.statesDisputedFacts, f.statesReasons, f.statesResult,
           f.statesDate, f.supportingArbitratorsSigned, f.commissionSealAffixed])

/-- 第46条全称三态刻画：形式有效在成立与否定两态的完整充要条件（均与不同意见仲裁员是否签名无关）。 -/
theorem art46_award_form_iff (f : Art46AwardFacts) :
    (art46AwardFormValid.expected f = .established ↔
      f.statesClaims = .established ∧ f.statesDisputedFacts = .established ∧
      f.statesReasons = .established ∧ f.statesResult = .established ∧
      f.statesDate = .established ∧ f.supportingArbitratorsSigned = .established ∧
      f.commissionSealAffixed = .established) ∧
    (art46AwardFormValid.expected f = .negated ↔
      f.statesClaims = .negated ∨ f.statesDisputedFacts = .negated ∨
      f.statesReasons = .negated ∨ f.statesResult = .negated ∨
      f.statesDate = .negated ∨ f.supportingArbitratorsSigned = .negated ∨
      f.commissionSealAffixed = .negated) := by
  cases f with
  | mk cl fa re rs dt ss sl ds =>
    constructor
    · cases ds <;>
        simp only [art46AwardFormValid, LegalModel.literal, FactStatus.all_eq_established_iff,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    · cases ds <;>
        simp only [art46AwardFormValid, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff,
          reduceCtorEq, or_false]

/-- 第46条不变式：不同意见仲裁员无论签名、未签名或状态未决，均不影响裁决书形式有效性；但缺失委员会印章即无效。 -/
theorem art46_dissenting_signature_optional (dissentSign : FactStatus) :
    art46AwardFormValid.expected
      ⟨.established, .established, .established, .established, .established,
       .established, .established, dissentSign⟩ = .established ∧
    art46AwardFormValid.expected
      ⟨.established, .established, .established, .established, .established,
       .established, .negated, dissentSign⟩ = .negated := by
  cases dissentSign <;> decide

/-! ## 第47条：终局裁决范围、十二个月最低工资门槛与单项/合计双候选读法 -/

/-- 第47条明列的两类适用终局裁决的劳动争议类别。 -/
@[legal_model, legal_non_action] inductive Art47FinalCategory where
  | cappedMonetaryClaim
  | nationalLaborStandardDispute
  deriving DecidableEq, Repr

/-- 第47条终局裁决两类适用情形清单。 -/
@[legal_model] def art47FinalCategories : LegalModel (List Art47FinalCategory) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 47) "1"
      "下列劳动争议，除本法另有规定的外，仲裁裁决为终局裁决，裁决书自作出之日起发生法律效力：")
    "第47条将不超过当地月最低工资标准十二个月金额的四类追索争议以及执行国家劳动标准的工时休假社保争议列为终局裁决，自作出之日起生效。"
    "“除本法另有规定的外”指向第48条劳动者15日起诉权与第49条用人单位30日申请撤裁权。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 47) "1.1"
        "（一）追索劳动报酬、工伤医疗费、经济补偿或者赔偿金，不超过当地月最低工资标准十二个月金额的争议；")
        "第47条第1款第1项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 47) "1.2"
        "（二）因执行国家的劳动标准在工作时间、休息休假、社会保险等方面发生的争议。")
        "第47条第1款第2项"
    ])
    [.cappedMonetaryClaim, .nationalLaborStandardDispute]

/-- 第47条终局裁决两类适用情形原文词项映射。 -/
@[legal_model] def art47FinalCategoryTerms : LegalModel.EnumerationMapping art47FinalCategories :=
  art47FinalCategories.mapAtoms [
    ("追索劳动报酬、工伤医疗费、经济补偿或者赔偿金，不超过当地月最低工资标准十二个月金额的争议",
     .cappedMonetaryClaim),
    ("因执行国家的劳动标准在工作时间、休息休假、社会保险等方面发生的争议",
     .nationalLaborStandardDispute)
  ]

/-- 第47条第1项金额上限双读法核验输入（金额均以精确整数“分”计）。 -/
@[legal_model] structure Art47CapCase where
  monthlyMinWageFen : Nat
  awardedItemsFen : List Nat
  deriving DecidableEq, Repr

/-- 第47条第1项单项口径与合计口径并行判定结果（模型输出结构，非条文明列）。 -/
@[legal_auxiliary "第47条第1项单项不超限与合计不超限双读法并行结果"]
structure Art47DualCapResult where
  finalByPerItemCap : Option Bool
  finalByAggregateSumCap : Option Bool
  deriving DecidableEq, Repr

/-- 第47条第1项：并行计算“单项裁决数额均不超过12个月当地月最低工资”（《办案规则》第50条与
《劳动争议解释（一）》第19条口径）与“争议合计总额不超过12个月当地月最低工资”（单条字面口径）。 -/
@[legal_model] def art47MonetaryCapDualEval : LegalModel (Art47CapCase → Art47DualCapResult) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 47) "1.1"
      "（一）追索劳动报酬、工伤医疗费、经济补偿或者赔偿金，不超过当地月最低工资标准十二个月金额的争议；")
    "第47条第1项原文使用“……的争议”而未明示多笔追索事项按单项抑或合计计算十二个月最低工资上限；本模型对 `monthlyMinWageFen = 0` 或空事项列表失败关闭，并并行输出单项与合计两种精确整数分计算结果。"
    "两项候选读法在纯单条文本层面标为 `.unverified`；实务中《劳动人事争议仲裁办案规则》第50条与《劳动争议司法解释（一）》第19条均采单项数额分别计算口径。"
    (methods := [.literal, .systematic])
    (assumptions := ["全部金额以精确整数“分”（`Nat`）表达，12个月上限为 `12 * monthlyMinWageFen`，含端点（`≤`）。"])
    (externalFacts := ["当地月最低工资标准（分）及各项已认定的裁决金额列表（分）。"])
    (fun c =>
      if c.monthlyMinWageFen = 0 || c.awardedItemsFen.isEmpty then
        ⟨none, none⟩
      else
        let cap := 12 * c.monthlyMinWageFen
        let perItem := c.awardedItemsFen.all (fun x => decide (x ≤ cap))
        let total := c.awardedItemsFen.foldl (· + ·) 0
        ⟨some perItem, some (decide (total ≤ cap))⟩)

/-- 候选解释一（单项分别封顶）：多项追索裁决时每项数额均不超过12个月当地月最低工资即属终局裁决。 -/
@[legal_model] def art47PerItemCapCandidate : Interpretation.Candidate Art47CapCase where
  id := "cn_09_007-art47-per-item-cap"
  provisionId := "cn_09_007:2008-05-01:47.1.1"
  methods := [.systematic, .purposive]
  basis := { kind := .statutoryText
             sourceTitle := "《劳动争议调解仲裁法》第47条第1项（单项数额分别核定读法，配套见办案规则第50条、解释一第19条）"
             scopeNote := "仅比较本条单条文义层候选口径，待法学复核对配套解释的纳入。" }
  status := .unverified
  applies := fun c => 0 < c.monthlyMinWageFen ∧ !c.awardedItemsFen.isEmpty
  holds := fun c => (art47MonetaryCapDualEval.expected c).finalByPerItemCap = some true

/-- 候选解释二（争议总额封顶）：按“……的争议”字面将多项裁决金额合并求总后与12个月最低工资比较。 -/
@[legal_model] def art47AggregateSumCapCandidate : Interpretation.Candidate Art47CapCase where
  id := "cn_09_007-art47-aggregate-sum-cap"
  provisionId := "cn_09_007:2008-05-01:47.1.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《劳动争议调解仲裁法》第47条第1项（多笔争议金额合并计算字面读法）"
             scopeNote := "纯单条字面候选对照，待法学复核。" }
  status := .unverified
  applies := fun c => 0 < c.monthlyMinWageFen ∧ !c.awardedItemsFen.isEmpty
  holds := fun c => (art47MonetaryCapDualEval.expected c).finalByAggregateSumCap = some true

/-- 第47条第1项单项与合计双候选读法并列容器（不自动选边，交法学复核）。 -/
@[legal_model] structure Art47CapCandidatePair where
  perItemCap : Interpretation.Candidate Art47CapCase
  aggregateSumCap : Interpretation.Candidate Art47CapCase

/-- 第47条第1项双候选解释直接法源绑定。 -/
@[legal_model] def art47CapCandidates : LegalModel Art47CapCandidatePair :=
  LegalModel.literal
    art47MonetaryCapDualEval.reading.source
    "将第47条第1项十二个月当地月最低工资上限的单项分别核定与合计总额核定两项未核验候选解释并列绑定于本法源。"
    "两项候选均保持 `.unverified` 状态，不进入现行规则集；实务配套见《办案规则》第50条与《劳动争议司法解释（一）》第19条。"
    (methods := [.literal, .systematic])
    ⟨art47PerItemCapCandidate, art47AggregateSumCapCandidate⟩

/-- 非负自然数列表中任意元素不超过列表累加和（用于证明合计不超限必推出单项不超限）。 -/
@[legal_auxiliary "自然数列表元素不大于列表累加和的纯算术引理"]
private theorem mem_le_foldl_add : ∀ (xs : List Nat) (init x : Nat),
    x ∈ xs → x ≤ xs.foldl (· + ·) init
  | [], _, _, h => nomatch h
  | y :: ys, init, x, h => by
    have hmono : ∀ (l : List Nat) (a b : Nat), a ≤ b → l.foldl (· + ·) a ≤ l.foldl (· + ·) b := by
      intro l
      induction l with
      | nil => intro a b hab; exact hab
      | cons z zs ih => intro a b hab; exact ih (a + z) (b + z) (Nat.add_le_add_right hab z)
    have hinit : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl (· + ·) a := by
      intro l
      induction l with
      | nil => intro a; exact Nat.le_refl a
      | cons z zs ih =>
        intro a
        exact Nat.le_trans (Nat.le_add_right a z) (ih (a + z))
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.le_trans (Nat.le_add_left x init) (hinit ys (init + x))
    · exact mem_le_foldl_add ys (init + y) x hmem

/-- 第47条第1项全称双读法与精确分歧域刻画：对任意月最低工资 `m` 与裁决金额列表 `items`，
`m = 0` 或列表为空时双读法均失败关闭返回 `none`；正基准非空列表下精确刻画两项读法的成立域，
且两项读法产生分歧当且仅当正基准非空、每一单项均不超过 `12 * m` 且合计总额严格大于 `12 * m`。 -/
theorem art47_cap_dual_full_spec (c : Art47CapCase) :
    (art47MonetaryCapDualEval.expected c = ⟨none, none⟩ ↔
      c.monthlyMinWageFen = 0 ∨ c.awardedItemsFen = []) ∧
    (0 < c.monthlyMinWageFen → c.awardedItemsFen ≠ [] →
      ((art47MonetaryCapDualEval.expected c).finalByPerItemCap = some true ↔
        ∀ x ∈ c.awardedItemsFen, x ≤ 12 * c.monthlyMinWageFen) ∧
      ((art47MonetaryCapDualEval.expected c).finalByAggregateSumCap = some true ↔
        c.awardedItemsFen.foldl (· + ·) 0 ≤ 12 * c.monthlyMinWageFen)) ∧
    ((art47MonetaryCapDualEval.expected c).finalByPerItemCap ≠
      (art47MonetaryCapDualEval.expected c).finalByAggregateSumCap ↔
      0 < c.monthlyMinWageFen ∧ c.awardedItemsFen ≠ [] ∧
      (∀ x ∈ c.awardedItemsFen, x ≤ 12 * c.monthlyMinWageFen) ∧
      12 * c.monthlyMinWageFen < c.awardedItemsFen.foldl (· + ·) 0) := by
  cases c with
  | mk m items =>
    refine ⟨?_, ?_, ?_⟩
    · by_cases hm : m = 0
      · simp [art47MonetaryCapDualEval, LegalModel.literal, hm]
      · cases items with
        | nil => simp [art47MonetaryCapDualEval, LegalModel.literal, hm]
        | cons x xs => simp [art47MonetaryCapDualEval, LegalModel.literal, hm]
    · intro hm hne
      have hm0 : m ≠ 0 := Nat.ne_of_gt hm
      cases items with
      | nil => exact absurd rfl hne
      | cons x xs =>
        simp [art47MonetaryCapDualEval, LegalModel.literal, hm0, List.all_eq_true]
    · by_cases hm : m = 0
      · simp [art47MonetaryCapDualEval, LegalModel.literal, hm]
      · cases items with
        | nil => simp [art47MonetaryCapDualEval, LegalModel.literal, hm]
        | cons y ys =>
          have hpos : 0 < m := Nat.pos_of_ne_zero hm
          have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
          have hdm : decide (m = 0) = false := decide_eq_false hm
          simp only [art47MonetaryCapDualEval, LegalModel.literal, hdm, List.isEmpty_cons,
            Bool.or_false, Bool.false_eq_true, ite_false, ne_eq, Option.some.injEq,
            eq_true hpos, eq_true hne, true_and]
          by_cases hall : (y :: ys).all (fun x => decide (x ≤ 12 * m)) = true
          · have hallP : ∀ x ∈ y :: ys, x ≤ 12 * m := by
              simpa [List.all_eq_true] using hall
            by_cases hsum : (y :: ys).foldl (· + ·) 0 ≤ 12 * m
            · have hsumT : decide ((y :: ys).foldl (· + ·) 0 ≤ 12 * m) = true := decide_eq_true hsum
              have hnotGt : ¬ 12 * m < (y :: ys).foldl (· + ·) 0 := Nat.not_lt.mpr hsum
              rw [hall, hsumT]
              exact ⟨fun h => absurd rfl h, fun h => absurd h.2 hnotGt⟩
            · have hsumF : decide ((y :: ys).foldl (· + ·) 0 ≤ 12 * m) = false := decide_eq_false hsum
              have hgt : 12 * m < (y :: ys).foldl (· + ·) 0 := Nat.lt_of_not_ge hsum
              rw [hall, hsumF]
              exact ⟨fun _ => ⟨hallP, hgt⟩, fun _ => by decide⟩
          · have hallF : (y :: ys).all (fun x => decide (x ≤ 12 * m)) = false :=
              Bool.eq_false_iff.mpr hall
            have hnotP : ¬ ∀ x ∈ y :: ys, x ≤ 12 * m := by
              intro hp; exact hall (List.all_eq_true.mpr (fun x hx => decide_eq_true (hp x hx)))
            have hnotSum : ¬ (y :: ys).foldl (· + ·) 0 ≤ 12 * m := by
              intro hsum
              exact hnotP (fun x hx => Nat.le_trans (mem_le_foldl_add (y :: ys) 0 x hx) hsum)
            have hsumF : decide ((y :: ys).foldl (· + ·) 0 ≤ 12 * m) = false := decide_eq_false hnotSum
            rw [hallF, hsumF]
            exact ⟨fun h => absurd rfl h, fun h => absurd h.1 hnotP⟩

/-- 第47条第1项双读法非空分歧与边界验证：当地月最低工资 2000 元（12个月门槛 24000 元），
若同时裁决劳动报酬 20000 元与经济补偿 10000 元（合计 30000 元），单项读法为终局裁决、合计读法为非终局裁决；
单笔恰达门槛 24000 元通过，多 1 分（24000.01 元）即超限；月最低工资为 0 时失败关闭。 -/
theorem art47_cap_candidates_disagree_and_exact_endpoints :
    let witness : Art47CapCase := ⟨200_000, [2_000_000, 1_000_000]⟩
    Interpretation.DisagreeOn
      (fun c => 0 < c.monthlyMinWageFen ∧ !c.awardedItemsFen.isEmpty)
      art47CapCandidates.expected.perItemCap.holds
      art47CapCandidates.expected.aggregateSumCap.holds ∧
    art47MonetaryCapDualEval.expected witness = ⟨some true, some false⟩ ∧
    art47MonetaryCapDualEval.expected ⟨200_000, [2_400_000]⟩ = ⟨some true, some true⟩ ∧
    art47MonetaryCapDualEval.expected ⟨200_000, [2_400_001]⟩ = ⟨some false, some false⟩ ∧
    art47MonetaryCapDualEval.expected ⟨0, [100]⟩ = ⟨none, none⟩ := by
  refine ⟨⟨⟨200_000, [2_000_000, 1_000_000]⟩, by decide, Or.inl ⟨?_, ?_⟩⟩,
    by decide, by decide, by decide, by decide⟩
  · simp only [art47CapCandidates, LegalModel.literal, art47PerItemCapCandidate]; decide
  · simp only [art47CapCandidates, LegalModel.literal, art47AggregateSumCapCandidate]; decide

/-- 第47条第1、2项综合终局性及即刻生效判定输入。 -/
@[legal_model] structure Art47FinalityFacts where
  category : Art47FinalCategory
  monthlyMinWageFen : Nat
  awardedItemsFen : List Nat
  statutoryExceptionApplies : FactStatus
  awardIssued : FactStatus
  deriving DecidableEq, Repr

/-- 第47条：落入第1项（按单项上限）或第2项（国家劳动标准，无金额上限）且无本法另有规定例外时，
仲裁裁决为终局裁决并自作出之日起发生法律效力。 -/
@[legal_model] def art47FinalAwardEffectiveAtIssuance :
    LegalModel (Art47FinalityFacts → FactStatus) :=
  LegalModel.literal
    art47FinalCategories.reading.source
    "第47条第2项国家劳动标准争议不受12个月最低工资上限约束；符合任一项且无“本法另有规定”排除且裁决已作出时，裁决自作出之日起发生法律效力。"
    "第1项分支采用单项核定结果；若涉及合计口径分歧请结合 `art47MonetaryCapDualEval` 对照审阅。"
    (methods := [.literal, .systematic])
    (supporting := art47FinalCategories.reading.supporting)
    (externalFacts := ["争议是否落入第47条第1项或第2项、金额与最低工资标准、是否适用例外及裁决是否已作出。"])
    (fun f =>
      let categoryQualified : FactStatus := match f.category with
        | .nationalLaborStandardDispute => .established
        | .cappedMonetaryClaim =>
          match (art47MonetaryCapDualEval.expected ⟨f.monthlyMinWageFen, f.awardedItemsFen⟩).finalByPerItemCap with
          | some b => FactStatus.ofBool b
          | none => .undetermined
      FactStatus.all [categoryQualified, negateStatus f.statutoryExceptionApplies, f.awardIssued])

/-- 第47条全称三态刻画：完整刻画终局裁决自作出之日起生效在成立与否定两态的充要条件
（涵盖第1项单项上限、0基准或空列表保留未决、第2项无上限国家劳动标准、例外排除与裁决已作出全部要素）。 -/
theorem art47_finality_full_spec (f : Art47FinalityFacts) :
    (art47FinalAwardEffectiveAtIssuance.expected f = .established ↔
      (f.category = .nationalLaborStandardDispute ∨
       (f.category = .cappedMonetaryClaim ∧ 0 < f.monthlyMinWageFen ∧ f.awardedItemsFen ≠ [] ∧
        ∀ x ∈ f.awardedItemsFen, x ≤ 12 * f.monthlyMinWageFen)) ∧
      f.statutoryExceptionApplies = .negated ∧
      f.awardIssued = .established) ∧
    (art47FinalAwardEffectiveAtIssuance.expected f = .negated ↔
      (f.category = .cappedMonetaryClaim ∧ 0 < f.monthlyMinWageFen ∧ f.awardedItemsFen ≠ [] ∧
       ∃ x ∈ f.awardedItemsFen, 12 * f.monthlyMinWageFen < x) ∨
      f.statutoryExceptionApplies = .established ∨
      f.awardIssued = .negated) := by
  have hNegE : ∀ s : FactStatus, negateStatus s = .established ↔ s = .negated := by
    intro s; cases s <;> decide
  have hNegN : ∀ s : FactStatus, negateStatus s = .negated ↔ s = .established := by
    intro s; cases s <;> decide
  cases f with
  | mk cat m items exc iss =>
    constructor
    · cases cat with
      | nationalLaborStandardDispute =>
        simp only [art47FinalAwardEffectiveAtIssuance, LegalModel.literal,
          FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hNegE, true_and, true_or]
      | cappedMonetaryClaim =>
        by_cases hm : m = 0
        · simp [art47FinalAwardEffectiveAtIssuance, art47MonetaryCapDualEval, LegalModel.literal,
            hm, FactStatus.all_eq_established_iff]
        · cases items with
          | nil =>
            simp [art47FinalAwardEffectiveAtIssuance, art47MonetaryCapDualEval, LegalModel.literal,
              hm, FactStatus.all_eq_established_iff]
          | cons y ys =>
            have hpos : 0 < m := Nat.pos_of_ne_zero hm
            have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
            have hdm : decide (m = 0) = false := decide_eq_false hm
            by_cases hall : (y :: ys).all (fun x => decide (x ≤ 12 * m)) = true
            · have hallP : ∀ x ∈ y :: ys, x ≤ 12 * m := by
                simpa [List.all_eq_true] using hall
              simp only [art47FinalAwardEffectiveAtIssuance, art47MonetaryCapDualEval, LegalModel.literal,
                hdm, List.isEmpty_cons, Bool.or_false, Bool.false_eq_true, ite_false, hall,
                FactStatus.ofBool, FactStatus.all, FactStatus.and_eq_established_iff, hNegE,
                reduceCtorEq, false_or, eq_true hpos, eq_true hne, eq_true hallP, true_and, and_true]
            · have hallF : (y :: ys).all (fun x => decide (x ≤ 12 * m)) = false :=
                Bool.eq_false_iff.mpr hall
              have hnotP : ¬ ∀ x ∈ y :: ys, x ≤ 12 * m := by
                intro hp; exact hall (List.all_eq_true.mpr (fun x hx => decide_eq_true (hp x hx)))
              simp only [art47FinalAwardEffectiveAtIssuance, art47MonetaryCapDualEval, LegalModel.literal,
                hm, List.isEmpty_cons, Bool.or_false, ite_false, hallF, FactStatus.ofBool,
                FactStatus.all, FactStatus.and_eq_established_iff, reduceCtorEq, false_and,
                false_iff, not_and, false_or]
              rintro ⟨_, _, _, hp⟩ _ _; exact hnotP hp
    · cases cat with
      | nationalLaborStandardDispute =>
        simp only [art47FinalAwardEffectiveAtIssuance, LegalModel.literal,
          FactStatus.all, factAnd_eq_negated_iff, reduceCtorEq, false_and, false_or, or_false, hNegN]
      | cappedMonetaryClaim =>
        by_cases hm : m = 0
        · simp [art47FinalAwardEffectiveAtIssuance, art47MonetaryCapDualEval, LegalModel.literal,
            hm, FactStatus.all, factAnd_eq_negated_iff, hNegN]
        · cases items with
          | nil =>
            simp [art47FinalAwardEffectiveAtIssuance, art47MonetaryCapDualEval, LegalModel.literal,
              hm, FactStatus.all, factAnd_eq_negated_iff, hNegN]
          | cons y ys =>
            have hpos : 0 < m := Nat.pos_of_ne_zero hm
            have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
            by_cases hall : (y :: ys).all (fun x => decide (x ≤ 12 * m)) = true
            · have hallP : ∀ x ∈ y :: ys, x ≤ 12 * m := by
                simpa [List.all_eq_true] using hall
              have hnoGt : ¬ ∃ x ∈ y :: ys, 12 * m < x := by
                rintro ⟨x, hx, hgt⟩; exact Nat.not_lt.mpr (hallP x hx) hgt
              simp only [art47FinalAwardEffectiveAtIssuance, art47MonetaryCapDualEval, LegalModel.literal,
                hm, List.isEmpty_cons, Bool.or_false, ite_false, hall, FactStatus.ofBool,
                FactStatus.all, factAnd_eq_negated_iff, reduceCtorEq, false_or, or_false, hNegN,
                hnoGt, and_false]
            · have hallF : (y :: ys).all (fun x => decide (x ≤ 12 * m)) = false :=
                Bool.eq_false_iff.mpr hall
              have hexGt : ∃ x ∈ y :: ys, 12 * m < x := by
                rw [List.all_eq_false] at hallF
                rcases hallF with ⟨x, hx, hxf⟩
                exact ⟨x, hx, Nat.lt_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr hxf))⟩
              have hdm : decide (m = 0) = false := decide_eq_false hm
              simp only [art47FinalAwardEffectiveAtIssuance, art47MonetaryCapDualEval, LegalModel.literal,
                hdm, List.isEmpty_cons, Bool.or_false, Bool.false_eq_true, ite_false, hallF,
                FactStatus.ofBool, FactStatus.all, factAnd_eq_negated_iff, true_or,
                eq_true hpos, eq_true hne, eq_true hexGt, true_and]

/-- 第47条第2项：执行国家劳动标准争议即便金额或最低工资基准未填（0）仍直接构成终局裁决。 -/
theorem art47_labor_standard_dispute_uncapped :
    art47FinalAwardEffectiveAtIssuance.expected
      ⟨.nationalLaborStandardDispute, 0, [], .negated, .established⟩ = .established := by
  decide

/-! ## 第48条：劳动者对终局裁决15日内向人民法院起诉权 -/

/-- 第48条劳动者对终局裁决起诉资格核验输入。 -/
@[legal_model] structure Art48WorkerSuitFacts where
  isFinalAwardUnderArt47 : FactStatus
  litigantIsWorker : FactStatus
  workerDissatisfied : FactStatus
  awardReceiptDate : Ymd
  suitFilingDate : Ymd
  startRule : StartRule
  holidayPolicy : HolidayPolicy
  schedule : DaySchedule

/-- 第48条：劳动者对第47条终局裁决不服的，可自收到裁决书之日起15日内向人民法院提起诉讼；用人单位无第48条起诉权。 -/
@[legal_model] def art48WorkerMaySue : LegalModel (Art48WorkerSuitFacts → FactStatus) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 48) "1"
      "劳动者对本法第四十七条规定的仲裁裁决不服的，可以自收到仲裁裁决书之日起十五日内向人民法院提起诉讼。")
    "第48条赋予劳动者对终局裁决自收到裁决书之日起十五日内起诉的单向救济权；用人单位不得依第48条直接起诉，仅得依第49条申请撤裁。"
    "十五日按《办案规则》第80条及民事诉讼期间通例为自然日，使用 `TimePeriod.computePeriodEnd` 精确计算。"
    (externalFacts := ["是否属第47条终局裁决、起诉人是否为劳动者且不服、裁决书收到日与起诉日。"])
    (fun f =>
      let timely : FactStatus :=
        match computePeriodEnd f.awardReceiptDate (.days 15) f.startRule f.holidayPolicy f.schedule with
        | .unknown _ => .undetermined
        | .determined deadline =>
          match ymdLe? f.awardReceiptDate f.suitFilingDate, ymdLe? f.suitFilingDate deadline with
          | some true, some ok => FactStatus.ofBool ok
          | _, _ => .undetermined
      FactStatus.all [f.isFinalAwardUnderArt47, f.litigantIsWorker, f.workerDissatisfied, timely])

/-- 第48条全称三态刻画：完整刻画劳动者15日起诉权在成立与否定两态的充要条件（涵盖终局属性、劳动者主体、不服与精确15日期限，任一未决绝不塌缩为否定）。 -/
theorem art48_worker_suit_tristate_universal (f : Art48WorkerSuitFacts) :
    (art48WorkerMaySue.expected f = .established ↔
      f.isFinalAwardUnderArt47 = .established ∧
      f.litigantIsWorker = .established ∧
      f.workerDissatisfied = .established ∧
      ∃ deadline,
        computePeriodEnd f.awardReceiptDate (.days 15) f.startRule f.holidayPolicy f.schedule =
          .determined deadline ∧
        ymdLe? f.awardReceiptDate f.suitFilingDate = some true ∧
        ymdLe? f.suitFilingDate deadline = some true) ∧
    (art48WorkerMaySue.expected f = .negated ↔
      f.isFinalAwardUnderArt47 = .negated ∨
      f.litigantIsWorker = .negated ∨
      f.workerDissatisfied = .negated ∨
      ∃ deadline,
        computePeriodEnd f.awardReceiptDate (.days 15) f.startRule f.holidayPolicy f.schedule =
          .determined deadline ∧
        ymdLe? f.awardReceiptDate f.suitFilingDate = some true ∧
        ymdLe? f.suitFilingDate deadline = some false) := by
  constructor
  · simp only [art48WorkerMaySue, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    cases hEnd : computePeriodEnd f.awardReceiptDate (.days 15) f.startRule f.holidayPolicy f.schedule with
    | unknown _ => simp
    | determined dl =>
      cases h1 : ymdLe? f.awardReceiptDate f.suitFilingDate with
      | none => simp
      | some b1 =>
        cases b1 with
        | false => simp
        | true =>
          cases h2 : ymdLe? f.suitFilingDate dl with
          | none => simp [h2]
          | some b2 => cases b2 <;> simp [h2, FactStatus.ofBool]
  · simp only [art48WorkerMaySue, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff,
      reduceCtorEq, or_false]
    cases hEnd : computePeriodEnd f.awardReceiptDate (.days 15) f.startRule f.holidayPolicy f.schedule with
    | unknown _ => simp
    | determined dl =>
      cases h1 : ymdLe? f.awardReceiptDate f.suitFilingDate with
      | none => simp
      | some b1 =>
        cases b1 with
        | false => simp
        | true =>
          cases h2 : ymdLe? f.suitFilingDate dl with
          | none => simp [h2]
          | some b2 => cases b2 <;> simp [h2, FactStatus.ofBool]

/-- 第48条：劳动者在收到裁决书第15日内起诉成立、第16日逾期否定；用人单位依第48条起诉直接否定；主体未决保持未决。 -/
theorem art48_worker_fifteen_day_suit_and_employer_barred :
    art48WorkerMaySue.expected
      ⟨.established, .established, .established, ⟨2024, 5, 1⟩, ⟨2024, 5, 16⟩,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ = .established ∧
    art48WorkerMaySue.expected
      ⟨.established, .established, .established, ⟨2024, 5, 1⟩, ⟨2024, 5, 17⟩,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ = .negated ∧
    art48WorkerMaySue.expected
      ⟨.established, .negated, .established, ⟨2024, 5, 1⟩, ⟨2024, 5, 10⟩,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ = .negated ∧
    art48WorkerMaySue.expected
      ⟨.established, .undetermined, .established, ⟨2024, 5, 1⟩, ⟨2024, 5, 10⟩,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ = .undetermined := by
  decide

/-! ## 第49条：用人单位30日内向中院申请撤销终局裁决、六项法定事由与撤销后15日起诉 -/

/-- 第49条第1款明列的用人单位申请撤销终局裁决的六项法定情形。 -/
@[legal_model, legal_non_action] inductive Art49SetAsideGround where
  | erroneousLawOrRegApplication
  | lackOfJurisdiction
  | proceduralViolation
  | forgedEvidence
  | counterpartyConcealedMaterialEvidence
  | arbitratorBriberyMalpracticeOrUnlawfulRuling
  deriving DecidableEq, Repr

/-- 第49条第1款撤销终局裁决六项法定事由清单。 -/
@[legal_model] def art49SetAsideGrounds : LegalModel (List Art49SetAsideGround) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 49) "1"
      "用人单位有证据证明本法第四十七条规定的仲裁裁决有下列情形之一，可以自收到仲裁裁决书之日起三十日内向劳动争议仲裁委员会所在地的中级人民法院申请撤销裁决：")
    "用人单位仅在有证据证明终局裁决存在六项法定情形之一时，方可在收到裁决书起30日内向仲裁委员会所在地中级人民法院申请撤销。"
    "六项事由构成封闭列举，事实认定一般分歧不属于撤裁事由。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 49) "1.1" "（一）适用法律、法规确有错误的；") "第49条第1款第1项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 49) "1.2" "（二）劳动争议仲裁委员会无管辖权的；") "第49条第1款第2项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 49) "1.3" "（三）违反法定程序的；") "第49条第1款第3项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 49) "1.4" "（四）裁决所根据的证据是伪造的；") "第49条第1款第4项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 49) "1.5" "（五）对方当事人隐瞒了足以影响公正裁决的证据的；") "第49条第1款第5项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 49) "1.6" "（六）仲裁员在仲裁该案时有索贿受贿、徇私舞弊、枉法裁决行为的。")
        "第49条第1款第6项"
    ])
    [.erroneousLawOrRegApplication, .lackOfJurisdiction, .proceduralViolation,
     .forgedEvidence, .counterpartyConcealedMaterialEvidence,
     .arbitratorBriberyMalpracticeOrUnlawfulRuling]

/-- 第49条第1款撤销事由原文词项映射。 -/
@[legal_model] def art49SetAsideGroundTerms : LegalModel.EnumerationMapping art49SetAsideGrounds :=
  art49SetAsideGrounds.mapAtoms [
    ("适用法律、法规确有错误的", .erroneousLawOrRegApplication),
    ("劳动争议仲裁委员会无管辖权的", .lackOfJurisdiction),
    ("违反法定程序的", .proceduralViolation),
    ("裁决所根据的证据是伪造的", .forgedEvidence),
    ("对方当事人隐瞒了足以影响公正裁决的证据的", .counterpartyConcealedMaterialEvidence),
    ("仲裁员在仲裁该案时有索贿受贿、徇私舞弊、枉法裁决行为的",
     .arbitratorBriberyMalpracticeOrUnlawfulRuling)
  ]

/-- 第49条第1、2款用人单位申请撤裁及中级法院合议庭核实撤销事实输入。 -/
@[legal_model] structure Art49SetAsideFacts where
  isFinalAwardUnderArt47 : FactStatus
  applicantIsEmployer : FactStatus
  ground : Art49SetAsideGround
  evidenceProvidedForGround : FactStatus
  filedAtCommissionLocationIntermediateCourt : FactStatus
  awardReceiptDate : Ymd
  applicationDate : Ymd
  collegialPanelVerifiedGround : FactStatus
  startRule : StartRule
  holidayPolicy : HolidayPolicy
  schedule : DaySchedule

/-- 第49条第1、2款：用人单位撤裁申请适格与法院应当裁定撤销的并行结果（模型输出结构，非条文明列）。 -/
@[legal_auxiliary "第49条第1、2款申请适格与法院裁定撤销义务并行结果"]
structure Art49SetAsideOutcome where
  applicationAdmissible : FactStatus
  courtMustOrderSetAside : FactStatus
  deriving DecidableEq, Repr

/-- 第49条第1、2款：用人单位30日内向仲裁委所在地中院举证申请撤销终局裁决，经合议庭审查核实存在该情形的应当裁定撤销。 -/
@[legal_model] def art49SetAsideReview : LegalModel (Art49SetAsideFacts → Art49SetAsideOutcome) :=
  LegalModel.literal
    art49SetAsideGrounds.reading.source
    "用人单位有证据证明六项法定情形之一、于收到裁决书30日内向仲裁委员会所在地中级人民法院提出申请方适格；经合议庭审查核实存在该情形的，法院应当裁定撤销。"
    "基层人民法院无第49条撤裁管辖权；独任审查不满足第2款合议庭要求。"
    (methods := [.literal, .systematic])
    (supporting := art49SetAsideGrounds.reading.supporting ++ [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 49) "2"
        "人民法院经组成合议庭审查核实裁决有前款规定情形之一的，应当裁定撤销。")
        "第49条第2款规定合议庭审查核实并应当裁定撤销。"
    ])
    (externalFacts := ["终局裁决属性、申请人是否为用人单位、法定事由证据、受案中院管辖、收到与申请日期及合议庭核实结果。"])
    (fun f =>
      let _ := f.ground
      let timely : FactStatus :=
        match computePeriodEnd f.awardReceiptDate (.days 30) f.startRule f.holidayPolicy f.schedule with
        | .unknown _ => .undetermined
        | .determined deadline =>
          match ymdLe? f.awardReceiptDate f.applicationDate, ymdLe? f.applicationDate deadline with
          | some true, some ok => FactStatus.ofBool ok
          | _, _ => .undetermined
      let admissible := FactStatus.all
        [f.isFinalAwardUnderArt47, f.applicantIsEmployer, f.evidenceProvidedForGround,
         f.filedAtCommissionLocationIntermediateCourt, timely]
      ⟨admissible, admissible.and f.collegialPanelVerifiedGround⟩)

/-- 第49条第3款裁决被撤销后双方15日内起诉事实输入。 -/
@[legal_model] structure Art49PostSetAsideSuitFacts where
  awardSetAsideByCourtRuling : FactStatus
  rulingReceiptDate : Ymd
  suitFilingDate : Ymd
  startRule : StartRule
  holidayPolicy : HolidayPolicy
  schedule : DaySchedule

/-- 第49条第3款：仲裁裁决被人民法院裁定撤销的，当事人（不限劳动者或用人单位）可自收到裁定书之日起15日内起诉。 -/
@[legal_model] def art49PostSetAsideSuit : LegalModel (Art49PostSetAsideSuitFacts → FactStatus) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 49) "3"
      "仲裁裁决被人民法院裁定撤销的，当事人可以自收到裁定书之日起十五日内就该劳动争议事项向人民法院提起诉讼。")
    "终局裁决经法院裁定撤销后，劳动者与用人单位双方均可自收到撤销裁定书之日起15日内就该劳动争议事项起诉。"
    "使用 `TimePeriod.computePeriodEnd` 精确计算15自然日窗口。"
    (externalFacts := ["裁决是否已被裁定撤销、收到撤销裁定书日期及起诉日期。"])
    (fun f =>
      let timely : FactStatus :=
        match computePeriodEnd f.rulingReceiptDate (.days 15) f.startRule f.holidayPolicy f.schedule with
        | .unknown _ => .undetermined
        | .determined deadline =>
          match ymdLe? f.rulingReceiptDate f.suitFilingDate, ymdLe? f.suitFilingDate deadline with
          | some true, some ok => FactStatus.ofBool ok
          | _, _ => .undetermined
      f.awardSetAsideByCourtRuling.and timely)

/-- 第49条第1、2款全称双输出三态刻画：完全展开 `applicationAdmissible` 全部五项要件与 `courtMustOrderSetAside` 合议庭核实要件在成立与否定两态的充要条件。 -/
theorem art49_set_aside_dual_output_universal (f : Art49SetAsideFacts) :
    ((art49SetAsideReview.expected f).applicationAdmissible = .established ↔
      f.isFinalAwardUnderArt47 = .established ∧
      f.applicantIsEmployer = .established ∧
      f.evidenceProvidedForGround = .established ∧
      f.filedAtCommissionLocationIntermediateCourt = .established ∧
      ∃ deadline,
        computePeriodEnd f.awardReceiptDate (.days 30) f.startRule f.holidayPolicy f.schedule =
          .determined deadline ∧
        ymdLe? f.awardReceiptDate f.applicationDate = some true ∧
        ymdLe? f.applicationDate deadline = some true) ∧
    ((art49SetAsideReview.expected f).applicationAdmissible = .negated ↔
      f.isFinalAwardUnderArt47 = .negated ∨
      f.applicantIsEmployer = .negated ∨
      f.evidenceProvidedForGround = .negated ∨
      f.filedAtCommissionLocationIntermediateCourt = .negated ∨
      ∃ deadline,
        computePeriodEnd f.awardReceiptDate (.days 30) f.startRule f.holidayPolicy f.schedule =
          .determined deadline ∧
        ymdLe? f.awardReceiptDate f.applicationDate = some true ∧
        ymdLe? f.applicationDate deadline = some false) ∧
    ((art49SetAsideReview.expected f).courtMustOrderSetAside = .established ↔
      (art49SetAsideReview.expected f).applicationAdmissible = .established ∧
      f.collegialPanelVerifiedGround = .established) ∧
    ((art49SetAsideReview.expected f).courtMustOrderSetAside = .negated ↔
      (art49SetAsideReview.expected f).applicationAdmissible = .negated ∨
      f.collegialPanelVerifiedGround = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [art49SetAsideReview, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    cases hEnd : computePeriodEnd f.awardReceiptDate (.days 30) f.startRule f.holidayPolicy f.schedule with
    | unknown _ => simp
    | determined dl =>
      cases h1 : ymdLe? f.awardReceiptDate f.applicationDate with
      | none => simp
      | some b1 =>
        cases b1 with
        | false => simp
        | true =>
          cases h2 : ymdLe? f.applicationDate dl with
          | none => simp [h2]
          | some b2 => cases b2 <;> simp [h2, FactStatus.ofBool]
  · simp only [art49SetAsideReview, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff,
      reduceCtorEq, or_false]
    cases hEnd : computePeriodEnd f.awardReceiptDate (.days 30) f.startRule f.holidayPolicy f.schedule with
    | unknown _ => simp
    | determined dl =>
      cases h1 : ymdLe? f.awardReceiptDate f.applicationDate with
      | none => simp
      | some b1 =>
        cases b1 with
        | false => simp
        | true =>
          cases h2 : ymdLe? f.applicationDate dl with
          | none => simp [h2]
          | some b2 => cases b2 <;> simp [h2, FactStatus.ofBool]
  · simp only [art49SetAsideReview, LegalModel.literal, FactStatus.and_eq_established_iff]
  · simp only [art49SetAsideReview, LegalModel.literal, factAnd_eq_negated_iff]

/-- 第49条第3款全称三态刻画：撤销裁定后15日起诉权在成立与否定两态的完整充要条件。 -/
theorem art49_post_set_aside_suit_full_spec (f : Art49PostSetAsideSuitFacts) :
    (art49PostSetAsideSuit.expected f = .established ↔
      f.awardSetAsideByCourtRuling = .established ∧
      ∃ deadline,
        computePeriodEnd f.rulingReceiptDate (.days 15) f.startRule f.holidayPolicy f.schedule =
          .determined deadline ∧
        ymdLe? f.rulingReceiptDate f.suitFilingDate = some true ∧
        ymdLe? f.suitFilingDate deadline = some true) ∧
    (art49PostSetAsideSuit.expected f = .negated ↔
      f.awardSetAsideByCourtRuling = .negated ∨
      ∃ deadline,
        computePeriodEnd f.rulingReceiptDate (.days 15) f.startRule f.holidayPolicy f.schedule =
          .determined deadline ∧
        ymdLe? f.rulingReceiptDate f.suitFilingDate = some true ∧
        ymdLe? f.suitFilingDate deadline = some false) := by
  constructor
  · simp only [art49PostSetAsideSuit, LegalModel.literal, FactStatus.and_eq_established_iff]
    cases hEnd : computePeriodEnd f.rulingReceiptDate (.days 15) f.startRule f.holidayPolicy f.schedule with
    | unknown _ => simp
    | determined dl =>
      cases h1 : ymdLe? f.rulingReceiptDate f.suitFilingDate with
      | none => simp
      | some b1 =>
        cases b1 with
        | false => simp
        | true =>
          cases h2 : ymdLe? f.suitFilingDate dl with
          | none => simp [h2]
          | some b2 => cases b2 <;> simp [h2, FactStatus.ofBool]
  · simp only [art49PostSetAsideSuit, LegalModel.literal, factAnd_eq_negated_iff]
    cases hEnd : computePeriodEnd f.rulingReceiptDate (.days 15) f.startRule f.holidayPolicy f.schedule with
    | unknown _ => simp
    | determined dl =>
      cases h1 : ymdLe? f.rulingReceiptDate f.suitFilingDate with
      | none => simp
      | some b1 =>
        cases b1 with
        | false => simp
        | true =>
          cases h2 : ymdLe? f.suitFilingDate dl with
          | none => simp [h2]
          | some b2 => cases b2 <;> simp [h2, FactStatus.ofBool]

/-- 第49条：30日内向仲裁委所在地中院撤裁并经合议庭核实应当撤销；第31日逾期否定；撤销后15日内双方均可起诉。 -/
theorem art49_thirty_day_set_aside_and_post_suit :
    art49SetAsideReview.expected
      ⟨.established, .established, .proceduralViolation, .established, .established,
       ⟨2024, 5, 1⟩, ⟨2024, 5, 31⟩, .established,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ = ⟨.established, .established⟩ ∧
    art49SetAsideReview.expected
      ⟨.established, .established, .proceduralViolation, .established, .established,
       ⟨2024, 5, 1⟩, ⟨2024, 6, 1⟩, .established,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ = ⟨.negated, .negated⟩ ∧
    art49PostSetAsideSuit.expected
      ⟨.established, ⟨2024, 7, 1⟩, ⟨2024, 7, 16⟩,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ = .established ∧
    art49PostSetAsideSuit.expected
      ⟨.established, ⟨2024, 7, 1⟩, ⟨2024, 7, 17⟩,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ = .negated := by
  decide

/-! ## 第50条：非终局裁决双方15日起诉权与期满不起诉生效 -/

/-- 第50条非终局裁决救济与生效核验输入。 -/
@[legal_model] structure Art50NonFinalAwardFacts where
  isFinalAwardUnderArt47 : FactStatus
  awardReceiptDate : Ymd
  evaluationDate : Ymd
  eitherPartySuedWithinWindow : FactStatus
  startRule : StartRule
  holidayPolicy : HolidayPolicy
  schedule : DaySchedule

/-- 第50条非终局裁决起诉权与生效状态并行输出（模型输出结构，非条文明列）。 -/
@[legal_auxiliary "第50条非终局裁决15日起诉期与期满生效状态并行结果"]
structure Art50Outcome where
  partyMayStillSueUnderArt50 : FactStatus
  effectiveUnderArt50 : FactStatus
  deriving DecidableEq, Repr

/-- 第50条：对第47条以外的其他劳动争议仲裁裁决，双方当事人均可自收到裁决书之日起15日内起诉；期满不起诉的，裁决书发生法律效力。 -/
@[legal_model] def art50NonFinalAwardEffect : LegalModel (Art50NonFinalAwardFacts → Art50Outcome) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 50) "1"
      "当事人对本法第四十七条规定以外的其他劳动争议案件的仲裁裁决不服的，可以自收到仲裁裁决书之日起十五日内向人民法院提起诉讼；期满不起诉的，裁决书发生法律效力。")
    "非终局裁决自收到裁决书之日起15日内允许任一方起诉，在15日期间届满前尚未依第50条生效；仅在15日期满且无人起诉时方发生法律效力。若是否属终局裁决未决，则两项输出均保持未决。"
    "与第47条“自作出之日起发生法律效力”形成鲜明区分；终局裁决适用第47至49条而不适用第50条。"
    (externalFacts := ["是否属于非终局裁决、收到裁决书日期、评估日期及期内双方是否已起诉。"])
    (fun f =>
      match f.isFinalAwardUnderArt47 with
      | .established => ⟨.negated, .negated⟩
      | .undetermined => ⟨.undetermined, .undetermined⟩
      | .negated =>
        match computePeriodEnd f.awardReceiptDate (.days 15) f.startRule f.holidayPolicy f.schedule with
        | .unknown _ => ⟨.undetermined, .undetermined⟩
        | .determined deadline =>
          match ymdLe? f.awardReceiptDate f.evaluationDate, ymdLe? f.evaluationDate deadline with
          | some true, some withinWindow =>
            if withinWindow then
              ⟨.established, .negated⟩
            else
              ⟨.negated, negateStatus f.eitherPartySuedWithinWindow⟩
          | _, _ => ⟨.undetermined, .undetermined⟩)

/-- 第50条全称双输出与三态刻画：完整覆盖终局/未决/非终局全部三态以及任意起诉期内/期满/无效日期下
`partyMayStillSueUnderArt50` 与 `effectiveUnderArt50` 两项输出（含期满后起诉状态未决保持未决）。 -/
theorem art50_non_final_tristate_universal (f : Art50NonFinalAwardFacts) :
    (f.isFinalAwardUnderArt47 = .established →
      art50NonFinalAwardEffect.expected f = ⟨.negated, .negated⟩) ∧
    (f.isFinalAwardUnderArt47 = .undetermined →
      art50NonFinalAwardEffect.expected f = ⟨.undetermined, .undetermined⟩) ∧
    (∀ deadline,
      f.isFinalAwardUnderArt47 = .negated →
      computePeriodEnd f.awardReceiptDate (.days 15) f.startRule f.holidayPolicy f.schedule =
        .determined deadline →
      ymdLe? f.awardReceiptDate f.evaluationDate = some true →
      ymdLe? f.evaluationDate deadline = some true →
      art50NonFinalAwardEffect.expected f = ⟨.established, .negated⟩) ∧
    (∀ deadline,
      f.isFinalAwardUnderArt47 = .negated →
      computePeriodEnd f.awardReceiptDate (.days 15) f.startRule f.holidayPolicy f.schedule =
        .determined deadline →
      ymdLe? f.awardReceiptDate f.evaluationDate = some true →
      ymdLe? f.evaluationDate deadline = some false →
      art50NonFinalAwardEffect.expected f = ⟨.negated, negateStatus f.eitherPartySuedWithinWindow⟩) ∧
    (f.isFinalAwardUnderArt47 = .negated →
      (computePeriodEnd f.awardReceiptDate (.days 15) f.startRule f.holidayPolicy f.schedule).isUnknown = true →
      art50NonFinalAwardEffect.expected f = ⟨.undetermined, .undetermined⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [art50NonFinalAwardEffect, LegalModel.literal, h]
  · intro h; simp [art50NonFinalAwardEffect, LegalModel.literal, h]
  · intro dl h1 h2 h3 h4; simp [art50NonFinalAwardEffect, LegalModel.literal, h1, h2, h3, h4]
  · intro dl h1 h2 h3 h4; simp [art50NonFinalAwardEffect, LegalModel.literal, h1, h2, h3, h4]
  · intro h1 hunk
    cases hEnd : computePeriodEnd f.awardReceiptDate (.days 15) f.startRule f.holidayPolicy f.schedule with
    | determined _ => rw [hEnd] at hunk; simp [TimeOutcome.isUnknown] at hunk
    | unknown _ => simp [art50NonFinalAwardEffect, LegalModel.literal, h1, hEnd]

/-- 第50条：非终局裁决在15日内可起诉但未生效；第16日期满无人起诉则生效且不得再依第50条起诉；期内有人起诉则不生效。 -/
theorem art50_non_final_window_and_expiry_effect :
    art50NonFinalAwardEffect.expected
      ⟨.negated, ⟨2024, 5, 1⟩, ⟨2024, 5, 16⟩, .negated,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ = ⟨.established, .negated⟩ ∧
    art50NonFinalAwardEffect.expected
      ⟨.negated, ⟨2024, 5, 1⟩, ⟨2024, 5, 17⟩, .negated,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ = ⟨.negated, .established⟩ ∧
    art50NonFinalAwardEffect.expected
      ⟨.negated, ⟨2024, 5, 1⟩, ⟨2024, 5, 17⟩, .established,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ = ⟨.negated, .negated⟩ := by
  decide

/-! ## 第51条：生效调解书、裁决书的履行与向人民法院申请强制执行 -/

/-- 第51条明列的生效执行依据文书类型（调解书、裁决书）。 -/
@[legal_model, legal_non_action] inductive Art51EnforceableDocument where
  | mediationStatement
  | arbitrationAward
  deriving DecidableEq, Repr

/-- 第51条可执行仲裁文书类型清单。 -/
@[legal_model] def art51EnforceableDocuments : LegalModel (List Art51EnforceableDocument) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 51) "1"
      "当事人对发生法律效力的调解书、裁决书，应当依照规定的期限履行。一方当事人逾期不履行的，另一方当事人可以依照民事诉讼法的有关规定向人民法院申请执行。受理申请的人民法院应当依法执行。")
    "发生法律效力的调解书与裁决书在义务方逾期不履行时，权利方可依法向人民法院申请强制执行。"
    "法院审查不予执行事由另见《民事诉讼法》及《劳动争议司法解释（一）》第24条。"
    [.mediationStatement, .arbitrationAward]

/-- 第51条可执行文书原文词项映射。 -/
@[legal_model] def art51EnforceableDocumentTerms :
    LegalModel.EnumerationMapping art51EnforceableDocuments :=
  art51EnforceableDocuments.mapAtoms [
    ("调解书", .mediationStatement),
    ("裁决书", .arbitrationAward)
  ]

/-- 第51条强制执行申请资格事实输入。 -/
@[legal_model] structure Art51EnforcementFacts where
  document : Art51EnforceableDocument
  documentLegallyEffective : FactStatus
  performanceDeadlineExpired : FactStatus
  obligorFailedToPerform : FactStatus
  deriving DecidableEq, Repr

/-- 第51条：调解书或裁决书已发生法律效力、履行期限届满且一方逾期不履行的，另一方可申请人民法院强制执行。 -/
@[legal_model] def art51CourtEnforcementEligible : LegalModel (Art51EnforcementFacts → FactStatus) :=
  LegalModel.literal
    art51EnforceableDocuments.reading.source
    "强制执行申请资格以文书已生效、规定履行期限已届满且义务方未履行为三项必备要件。"
    "履行期尚未届满或文书尚未生效（例如第50条15日起诉期内）均不得触发强制执行。"
    (externalFacts := ["文书是否发生法律效力、履行期限是否届满及义务方是否逾期未履行。"])
    (fun f =>
      let _ := f.document
      FactStatus.all
        [f.documentLegallyEffective, f.performanceDeadlineExpired, f.obligorFailedToPerform])

/-- 第51条全称三态刻画：强制执行资格成立当且仅当三要件全成立；否定当且仅当任一要件否定。 -/
theorem art51_enforcement_iff (f : Art51EnforcementFacts) :
    (art51CourtEnforcementEligible.expected f = .established ↔
      f.documentLegallyEffective = .established ∧
      f.performanceDeadlineExpired = .established ∧
      f.obligorFailedToPerform = .established) ∧
    (art51CourtEnforcementEligible.expected f = .negated ↔
      f.documentLegallyEffective = .negated ∨
      f.performanceDeadlineExpired = .negated ∨
      f.obligorFailedToPerform = .negated) := by
  constructor
  · simp only [art51CourtEnforcementEligible, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art51CourtEnforcementEligible, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff,
      reduceCtorEq, or_false]

/-- 跨条结构张力见证（待法学复核，`interpretiveGap` 线索，非立法技术漏洞夸大）：
单就本法第47、48、49、51条文本而言，终局裁决自作出之日起即发生法律效力（第47条），若履行期满未履行即具备
第51条申请强制执行前提；与此同时，在收到裁决书后第10日，第48条仍赋予劳动者15日内起诉权、第49条仍赋予用人单位
30日内向中院申请撤裁权，本法正文未明文规定三线并行时的中止执行或审理顺位（实务中由《最高人民法院关于审理劳动争议案件适用法律问题的解释（一）》第21、25条填补）。 -/
theorem art47_48_49_51_concurrent_remedy_tension :
    let finalEff := art47FinalAwardEffectiveAtIssuance.expected
      ⟨.cappedMonetaryClaim, 200_000, [1_000_000], .negated, .established⟩
    finalEff = .established ∧
    art51CourtEnforcementEligible.expected ⟨.arbitrationAward, finalEff, .established, .established⟩ =
      .established ∧
    art48WorkerMaySue.expected
      ⟨.established, .established, .established, ⟨2024, 5, 1⟩, ⟨2024, 5, 11⟩,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ = .established ∧
    (art49SetAsideReview.expected
      ⟨.established, .established, .erroneousLawOrRegApplication, .established, .established,
       ⟨2024, 5, 1⟩, ⟨2024, 5, 11⟩, .undetermined,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩).applicationAdmissible = .established := by
  decide

/-! ## 第52条：事业单位聘用制工作人员适用本法及特别规定优先 -/

/-- 第52条法律适用分流输出（模型输出标签，非条文明列）。 -/
@[legal_auxiliary "第52条事业单位聘用制争议适用法律分流结果"]
inductive Art52ApplicationOutcome where
  | applyThisLaw
  | applySpecialProvision
  | outsideArt52Scope
  | undetermined
  deriving DecidableEq, Repr

/-- 第52条事业单位聘用制适用规则输入。 -/
@[legal_model] structure Art52PublicInstitutionFacts where
  isPublicInstitutionContractStaffDispute : FactStatus
  specialLawAdminRegOrStateCouncilProvides : FactStatus
  deriving DecidableEq, Repr

/-- 第52条：事业单位实行聘用制的工作人员与本单位发生劳动争议的，依照本法执行；
法律、行政法规或者国务院另有规定的，依照其规定。 -/
@[legal_model] def art52PublicInstitutionRule :
    LegalModel (Art52PublicInstitutionFacts → Art52ApplicationOutcome) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 52) "1"
      "事业单位实行聘用制的工作人员与本单位发生劳动争议的，依照本法执行；法律、行政法规或者国务院另有规定的，依照其规定。")
    "事业单位聘用制工作人员与本单位的劳动争议原则上依照本法执行；存在法律、行政法规或国务院另有规定的，优先适用该特别规定；是否存在特别规定未决时保持未决。"
    "部门规章或地方规范性文件不构成“法律、行政法规或者国务院另有规定”的排他位阶。"
    (externalFacts := ["是否属事业单位实行聘用制的工作人员与本单位争议，以及是否存在法律、行政法规或国务院另有规定。"])
    (fun f =>
      match f.isPublicInstitutionContractStaffDispute with
      | .negated => .outsideArt52Scope
      | .undetermined => .undetermined
      | .established =>
        match f.specialLawAdminRegOrStateCouncilProvides with
        | .negated => .applyThisLaw
        | .established => .applySpecialProvision
        | .undetermined => .undetermined)

/-- 第52条全称四态分流刻画：完整刻画适用本法、适用特别规定、超出第52条范围与未决的充要条件。 -/
theorem art52_public_institution_full_spec (f : Art52PublicInstitutionFacts) :
    (art52PublicInstitutionRule.expected f = .applyThisLaw ↔
      f.isPublicInstitutionContractStaffDispute = .established ∧
      f.specialLawAdminRegOrStateCouncilProvides = .negated) ∧
    (art52PublicInstitutionRule.expected f = .applySpecialProvision ↔
      f.isPublicInstitutionContractStaffDispute = .established ∧
      f.specialLawAdminRegOrStateCouncilProvides = .established) ∧
    (art52PublicInstitutionRule.expected f = .outsideArt52Scope ↔
      f.isPublicInstitutionContractStaffDispute = .negated) ∧
    (art52PublicInstitutionRule.expected f = .undetermined ↔
      f.isPublicInstitutionContractStaffDispute = .undetermined ∨
      (f.isPublicInstitutionContractStaffDispute = .established ∧
       f.specialLawAdminRegOrStateCouncilProvides = .undetermined)) := by
  cases f with
  | mk p s =>
    cases p <;> cases s <;> decide

/-- 第52条：无特别规定时适用本法；存在上位特别规定时优先适用特别规定；特别规定存否未决保持未决。 -/
theorem art52_default_vs_special_override :
    art52PublicInstitutionRule.expected ⟨.established, .negated⟩ = .applyThisLaw ∧
    art52PublicInstitutionRule.expected ⟨.established, .established⟩ = .applySpecialProvision ∧
    art52PublicInstitutionRule.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art52PublicInstitutionRule.expected ⟨.negated, .negated⟩ = .outsideArt52Scope := by
  decide

/-! ## 第53条：劳动争议仲裁不收费与财政经费保障 -/

/-- 第53条劳动争议仲裁收费与经费保障核验输入（收费金额以精确整数“分”计）。 -/
@[legal_model] structure Art53FeeAndFundingFacts where
  arbitrationFeeChargedFen : Option Nat
  fundingGuaranteedByPublicFinance : FactStatus
  deriving DecidableEq, Repr

/-- 第53条：劳动争议仲裁不收费，劳动争议仲裁委员会的经费由财政予以保障。 -/
@[legal_model] def art53FreeArbitrationAndFiscalFunding :
    LegalModel (Art53FeeAndFundingFacts → FactStatus) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 53) "1"
      "劳动争议仲裁不收费。劳动争议仲裁委员会的经费由财政予以保障。")
    "劳动争议仲裁不得向当事人收取任何仲裁费用（`arbitrationFeeChargedFen = some 0`），且仲裁委员会经费须由财政保障。"
    "不涵盖当事人自行委托律师费或第三方鉴定费等非仲裁委员会收费项目。"
    (externalFacts := ["仲裁委员会是否收取任何仲裁费用（分）及委员会经费是否由财政予以保障。"])
    (fun f =>
      let zeroFee : FactStatus := match f.arbitrationFeeChargedFen with
        | some fee => FactStatus.ofBool (decide (fee = 0))
        | none => .undetermined
      zeroFee.and f.fundingGuaranteedByPublicFinance)

/-- 第53条全称三态刻画：合规成立当且仅当收费精确为0分且财政保障；否定当且仅当收费大于0或财政未保障（收费未知且财政保障时保持未决）。 -/
theorem art53_fee_and_funding_iff (f : Art53FeeAndFundingFacts) :
    (art53FreeArbitrationAndFiscalFunding.expected f = .established ↔
      f.arbitrationFeeChargedFen = some 0 ∧ f.fundingGuaranteedByPublicFinance = .established) ∧
    (art53FreeArbitrationAndFiscalFunding.expected f = .negated ↔
      (∃ n, f.arbitrationFeeChargedFen = some n ∧ 0 < n) ∨
      f.fundingGuaranteedByPublicFinance = .negated) ∧
    (f.arbitrationFeeChargedFen = none → f.fundingGuaranteedByPublicFinance = .established →
      art53FreeArbitrationAndFiscalFunding.expected f = .undetermined) := by
  cases f with
  | mk fee fund =>
    refine ⟨?_, ?_, ?_⟩
    · cases fee with
      | none =>
        cases fund <;> simp [art53FreeArbitrationAndFiscalFunding, LegalModel.literal, FactStatus.and]
      | some n =>
        by_cases h : n = 0 <;> cases fund <;>
          simp [art53FreeArbitrationAndFiscalFunding, LegalModel.literal, h, FactStatus.ofBool, FactStatus.and]
    · cases fee with
      | none =>
        cases fund <;> simp [art53FreeArbitrationAndFiscalFunding, LegalModel.literal, FactStatus.and]
      | some n =>
        by_cases h : n = 0
        · cases fund <;> simp [art53FreeArbitrationAndFiscalFunding, LegalModel.literal, h,
            FactStatus.ofBool, FactStatus.and]
        · have hpos : 0 < n := Nat.pos_of_ne_zero h
          cases fund <;> simp [art53FreeArbitrationAndFiscalFunding, LegalModel.literal, h, hpos,
            FactStatus.ofBool, FactStatus.and]
    · intro h1 h2
      simp only at h1 h2
      subst h1; subst h2; rfl

/-- 第53条：收取哪怕 1 分仲裁费即违反“不收费”禁令；收费为 0 且财政保障方合规；收费未知保持未决。 -/
theorem art53_zero_fee_and_fiscal_guarantee :
    art53FreeArbitrationAndFiscalFunding.expected ⟨some 0, .established⟩ = .established ∧
    art53FreeArbitrationAndFiscalFunding.expected ⟨some 1, .established⟩ = .negated ∧
    art53FreeArbitrationAndFiscalFunding.expected ⟨some 0, .negated⟩ = .negated ∧
    art53FreeArbitrationAndFiscalFunding.expected ⟨none, .established⟩ = .undetermined := by
  decide

end CnLaw.Semantics.Procedural.LaborDisputeArbitration.AwardsRemediesAndSupplementary
