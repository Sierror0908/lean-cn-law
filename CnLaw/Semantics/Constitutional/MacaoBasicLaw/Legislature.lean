import CnLaw.Kernel.VotingThreshold
import CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common
import CnLaw.Semantics.Constitutional.MacaoBasicLaw.ChiefExecutiveAndExecutive

/-!
# 《中华人民共和国澳门特别行政区基本法》第四章第三节：立法机关（第 67–81 条）

- **正式法名**：中华人民共和国澳门特别行政区基本法（全国目录 `cn_02_024`）
- **版本与施行日期**：1993-03-31 通过并公布，1999-12-20 施行
- **已建模条款**：第 67 条至第 81 条（共 15 条）
- **阅读导航**：
  1. 第 67–70 条：立法会立法机关地位、议员永久性居民资格与多数选举产生及经济状况申报、每届四年任期、经解散后九十日内重新产生；
  2. 第 71 条：立法会八项法定职权完整明列及第（七）项行政长官弹劾程序（1/3 联合动议 -> 立法会决议 -> 终审法院院长独立调查委员会 -> 充分证据 -> 2/3 多数通过 -> 报中央人民政府决定）；
  3. 第 72–74 条：主席、副主席互选与中国籍连续满 15 年资格、缺席代理与出缺另选、主席六项职权及政府议案优先列入议程；
  4. 第 75–76 条：议员提案权三级分层（禁止涉公共收支/政治体制/政府运作；涉政府政策须行政长官书面同意；其余可个别或联名提出），含与第 50 条第（十四）项的财政动议衔接边界定理；质询权；
  5. 第 77–80 条：法定人数（不少于全体议员 1/2）与一般通过门槛（全体议员过半数）之奇偶席次差异全称定理、法案经签署公布方生效、会议发言表决豁免权、非经许可不受逮捕及现行犯例外；
  6. 第 81 条：丧失立法会议员资格五项法定事由及精确数值门槛（连续 5 次 / 间断 15 次无合理解释缺席、监禁 30 日以上）与经立法会决定要件。
-/

namespace CnLaw.Semantics.Constitutional.MacaoBasicLaw.Legislature

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.VotingThreshold CnLaw.LegalModel
open CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common
open CnLaw.Semantics.Constitutional.MacaoBasicLaw.ChiefExecutiveAndExecutive (art50Powers)

/-! ## 第 67 条：立法机关定位 -/

/-- 第 67 条立法机关定位核定事实。 -/
@[legal_model] structure Art67LegislatureFacts where
  isMacaoLegislativeAssembly : FactStatus
  exercisesLegislativePower : FactStatus
  deriving DecidableEq, Repr

/-- 第 67 条：澳门特别行政区立法会是澳门特别行政区的立法机关。 -/
@[legal_model] def art67LegislatureStatus : LegalModel (Art67LegislatureFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 67) "1" "澳门特别行政区立法会是澳门特别行政区的立法机关。")
    "确认澳门特别行政区立法会作为特区立法机关的唯一宪制地位。"
    "立法会具体组成、任期和职权见第68至81条。"
    (fun f => FactStatus.and f.isMacaoLegislativeAssembly f.exercisesLegislativePower)

theorem art67_legislature_status_iff (a p : FactStatus) :
    (art67LegislatureStatus.expected ⟨a, p⟩ = .established ↔
      a = .established ∧ p = .established) ∧
    (art67LegislatureStatus.expected ⟨a, p⟩ = .negated ↔
      a = .negated ∨ p = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff a p, and_eq_negated_iff a p⟩

/-! ## 第 68 条：立法会议员资格、多数选举产生与经济状况申报 -/

/-- 第 68 条立法会组成与议员就任核定事实。 -/
@[legal_model] structure Art68LegislatorFacts where
  isPermanentResident : FactStatus
  electedSeats : Nat
  totalSeats : Nat
  declaredEconomicStatusOnTakingOffice : FactStatus
  deriving DecidableEq, Repr

/-- 第 68 条：议员须为澳门永久性居民、立法会多数议员由选举产生（严格过半 `strictHalf`），且就任时依法申报经济状况。 -/
@[legal_model] def art68LegislatorAndComposition : LegalModel (Art68LegislatorFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 68) "1" "澳门特别行政区立法会议员由澳门特别行政区永久性居民担任。")
    "立法会议员须具备永久性居民身份并依法申报经济状况，且立法会多数议员（严格过半数）须由选举产生。"
    "具体直选、间选与委任席位分配见附件二及其2012年修正案（现行33席中选举26席）。"
    (fun f =>
      let majorityElected : FactStatus :=
        if f.totalSeats = 0 || f.electedSeats > f.totalSeats then .undetermined
        else FactStatus.ofBool (strictHalf.meets f.electedSeats f.totalSeats)
      FactStatus.all [f.isPermanentResident, majorityElected, f.declaredEconomicStatusOnTakingOffice])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 68) "2" "立法会多数议员由选举产生。") "第68条第2款要求多数议员由选举产生。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 68) "3" "立法会的产生办法由附件二《澳门特别行政区立法会的产生办法》规定。") "第68条第3款转致附件二。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 68) "4" "立法会议员就任时应依法申报经济状况。") "第68条第4款规定就职经济状况申报义务。"
    ])

theorem art68_majority_elected_exact_half_fails (f : Art68LegislatorFacts) :
    let maj : FactStatus :=
      if f.totalSeats = 0 || f.electedSeats > f.totalSeats then .undetermined
      else FactStatus.ofBool (strictHalf.meets f.electedSeats f.totalSeats)
    (art68LegislatorAndComposition.expected f = .established ↔
      f.isPermanentResident = .established ∧ maj = .established ∧ f.declaredEconomicStatusOnTakingOffice = .established) ∧
    (art68LegislatorAndComposition.expected f = .negated ↔
      f.isPermanentResident = .negated ∨ maj = .negated ∨ f.declaredEconomicStatusOnTakingOffice = .negated) ∧
    art68LegislatorAndComposition.expected ⟨.established, 14, 28, .established⟩ = .negated ∧
    art68LegislatorAndComposition.expected ⟨.established, 15, 28, .established⟩ = .established ∧
    art68LegislatorAndComposition.expected ⟨.established, 26, 33, .established⟩ = .established := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · simp only [art68LegislatorAndComposition, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art68LegislatorAndComposition, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第 69 条：每届四年任期（第一届另有规定除外） -/

/-- 第 69 条立法会任期核定事实。 -/
@[legal_model] structure Art69TermFacts where
  termNumber : Nat
  termStartDate : Ymd
  deriving DecidableEq, Repr

/-- 第 69 条：除第一届另有规定（返回 `none` 表示适用全国人大特别决定）外，每届任期 4 个公历年（`Ymd.addYearsClamped? 4`）。 -/
@[legal_model] def art69StandardTermEnd : LegalModel (Art69TermFacts → Option Ymd) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 69) "1" "澳门特别行政区立法会除第一届另有规定外，每届任期四年。")
    "第二届及以后各届立法会任期为精确4个公历年；第一届依全国人大关于第一届政府、立法会和司法机关产生办法的决定另有规定，故不由4年公式覆盖。"
    "对无效起始日期或第0届输入均失败关闭返回 `none`。"
    (fun f =>
      if f.termNumber ≤ 1 then none
      else f.termStartDate.addYearsClamped? 4)

theorem art69_first_term_excluded_and_four_year_calendar (f : Art69TermFacts) :
    (f.termNumber ≤ 1 → art69StandardTermEnd.expected f = none) ∧
    (2 ≤ f.termNumber → art69StandardTermEnd.expected f = f.termStartDate.addYearsClamped? 4) ∧
    art69StandardTermEnd.expected ⟨1, ⟨1999, 12, 20⟩⟩ = none ∧
    art69StandardTermEnd.expected ⟨2, ⟨2001, 10, 16⟩⟩ = some ⟨2005, 10, 16⟩ := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro h; simp [art69StandardTermEnd, LegalModel.literal, h]
  · intro h; have h' : ¬ (f.termNumber ≤ 1) := by omega
    simp [art69StandardTermEnd, LegalModel.literal, h']

/-! ## 第 70 条：立法会解散后九十日内重新产生 -/

/-- 第 70 条解散后重新产生核定事实。
注意口径：`elapsedDaysSinceDissolution` 必须输入解散日至新一届立法会**重新组成**之日的自然日距
（参看澳门第 3/2000 号法律第 2、3 条 2025 年修订本，不得以首次会议日距替代），未作外部顺延调整。 -/
@[legal_model] structure Art70ReconstitutionFacts where
  dissolvedLawfullyByCe : FactStatus
  elapsedDaysSinceDissolution : Nat
  reconstitutedPerArt68 : FactStatus
  deriving DecidableEq, Repr

/-- 第 70 条：立法会经行政长官依法解散的，须于 90 日内依照第 68 条重新产生（不含起算日基准 `elapsed ≤ 90`）。 -/
@[legal_model] def art70ReconstitutionTimely : LegalModel (Art70ReconstitutionFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 70) "1" "澳门特别行政区立法会如经行政长官依照本法规定解散，须于九十日内依照本法第六十八条的规定重新产生。")
    "经合法解散的立法会必须在90日内依第68条重新产生；超期或未依第68条重新产生即不合规。"
    "本函数输入解散至新立法会重组（非首次开会）之未顺延自然日距，以不含起算日口径（elapsed ≤ 90；参看澳门《民法典》第272条b项、第289条及第3/2000号法律第2、3条）作基准；含起算日仅作假设对照。"
    (fun f =>
      whenStatus f.dissolvedLawfullyByCe
        (FactStatus.and (FactStatus.ofBool (decide (f.elapsedDaysSinceDissolution ≤ 90))) f.reconstitutedPerArt68)
        .undetermined)

theorem art70_ninety_day_boundary (f : Art70ReconstitutionFacts) :
    (art70ReconstitutionTimely.expected f = .established ↔
      f.dissolvedLawfullyByCe = .established ∧ f.elapsedDaysSinceDissolution ≤ 90 ∧
      f.reconstitutedPerArt68 = .established) ∧
    (art70ReconstitutionTimely.expected f = .negated ↔
      f.dissolvedLawfullyByCe = .established ∧
      (90 < f.elapsedDaysSinceDissolution ∨ f.reconstitutedPerArt68 = .negated)) ∧
    art70ReconstitutionTimely.expected ⟨.established, 90, .established⟩ = .established ∧
    art70ReconstitutionTimely.expected ⟨.established, 91, .established⟩ = .negated := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · simp only [art70ReconstitutionTimely, LegalModel.literal, whenStatus_eq_established_iff,
      FactStatus.and_eq_established_iff]
    cases hd : decide (f.elapsedDaysSinceDissolution ≤ 90) <;>
      cases f.dissolvedLawfullyByCe <;> cases f.reconstitutedPerArt68 <;> simp_all [FactStatus.ofBool]
  · simp only [art70ReconstitutionTimely, LegalModel.literal, whenStatus_eq_negated_iff,
      and_eq_negated_iff]
    cases hd : decide (f.elapsedDaysSinceDissolution ≤ 90) <;>
      cases f.dissolvedLawfullyByCe <;> cases f.reconstitutedPerArt68 <;> simp_all [FactStatus.ofBool, Nat.not_le]

/-! ## 第 71 条：立法会八项职权与第（七）项行政长官弹劾程序 -/

/-- 第 71 条明列的立法会八项职权。 -/
@[legal_model, legal_non_action] inductive Art71LaPower where
  | legislateLaws               -- （一）制定、修改、暂停实施和废除法律
  | budgetApprovalAndReview     -- （二）审核、通过财政预算案；审议预算执行情况报告
  | taxationAndDebtApproval     -- （三）根据政府提案决定税收，批准由政府承担的债务
  | policyAddressDebate         -- （四）听取行政长官的施政报告并进行辩论
  | publicInterestDebate        -- （五）就公共利益问题进行辩论
  | handleResidentComplaints    -- （六）接受澳门居民申诉并作出处理
  | impeachChiefExecutive       -- （七）弹劾行政长官并报请中央人民政府决定
  | summonWitnessesAndEvidence  -- （八）行使上述职权时传召和要求有关人士作证和提供证据
  deriving DecidableEq, Repr

@[legal_model] def art71LaPowers : LegalModel (List Art71LaPower) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 71) "1" "澳门特别行政区立法会行使下列职权：\n（一）依照本法规定和法定程序制定、修改、暂停实施和废除法律；\n（二）审核、通过政府提出的财政预算案；审议政府提出的预算执行情况报告；\n（三）根据政府提案决定税收，批准由政府承担的债务；\n（四）听取行政长官的施政报告并进行辩论；\n（五）就公共利益问题进行辩论；\n（六）接受澳门居民申诉并作出处理；\n（七）如立法会全体议员三分之一联合动议，指控行政长官有严重违法或渎职行为而不辞职，经立法会通过决议，可委托终审法院院长负责组成独立的调查委员会进行调查。调查委员会如认为有足够证据构成上述指控，立法会以全体议员三分之二多数通过，可提出弹劾案，报请中央人民政府决定；\n（八）在行使上述各项职权时，如有需要，可传召和要求有关人士作证和提供证据。")
    "第71条穷尽明列立法会八项法定职权，其中第（三）项税收决定须以政府提案为前提，第（七）项弹劾行政长官设有多阶段法定门槛并最终报请中央人民政府决定。"
    "第（八）项传召政府官员作证须受第50条第（十五）项行政长官基于安全或重大公共利益决定权制约。"
    [.legislateLaws, .budgetApprovalAndReview, .taxationAndDebtApproval, .policyAddressDebate,
     .publicInterestDebate, .handleResidentComplaints, .impeachChiefExecutive, .summonWitnessesAndEvidence]

@[legal_model] def art71LaPowersMap : LegalModel.EnumerationMapping art71LaPowers :=
  art71LaPowers.mapAtoms [
    ("依照本法规定和法定程序制定、修改、暂停实施和废除法律", .legislateLaws),
    ("审核、通过政府提出的财政预算案；审议政府提出的预算执行情况报告", .budgetApprovalAndReview),
    ("根据政府提案决定税收，批准由政府承担的债务", .taxationAndDebtApproval),
    ("听取行政长官的施政报告并进行辩论", .policyAddressDebate),
    ("就公共利益问题进行辩论", .publicInterestDebate),
    ("接受澳门居民申诉并作出处理", .handleResidentComplaints),
    ("可提出弹劾案，报请中央人民政府决定", .impeachChiefExecutive),
    ("在行使上述各项职权时，如有需要，可传召和要求有关人士作证和提供证据", .summonWitnessesAndEvidence)
  ]

/-- 第 71 条第（七）项行政长官弹劾程序各阶段核定事实。 -/
@[legal_model] structure Art71ImpeachmentFacts where
  totalMembers : Nat
  jointMotionSponsors : Nat
  allegedSeriousBreachOrDerelictionAndRefusesResign : FactStatus
  laResolutionPassedToCommissionCfaPresident : FactStatus
  independentCommitteeFoundSufficientEvidence : FactStatus
  impeachmentYesVotes : Nat
  reportedToCentralGovtForDecision : FactStatus
  deriving DecidableEq, Repr

/-- 第 71 条第（七）项：完整校验弹劾行政长官报请中央人民政府决定的全部六道关口。
其中联合动议门槛为 `atLeastThird`（≥ 1/3），最终弹劾表决基准口径为 `atLeastTwoThirds`（≥ 2/3，与第 54 条双读法同源）。 -/
@[legal_model] def art71ImpeachmentProcedureValid :
    LegalModel (Art71ImpeachmentFacts → FactStatus) :=
  art71LaPowers.withExpected
    (fun f =>
      if f.totalMembers = 0 || f.jointMotionSponsors > f.totalMembers || f.impeachmentYesVotes > f.totalMembers then
        .undetermined
      else
        let oneThirdOk := FactStatus.ofBool (atLeastThird.meets f.jointMotionSponsors f.totalMembers)
        let twoThirdsOk := FactStatus.ofBool (atLeastTwoThirds.meets f.impeachmentYesVotes f.totalMembers)
        FactStatus.all [
          oneThirdOk,
          f.allegedSeriousBreachOrDerelictionAndRefusesResign,
          f.laResolutionPassedToCommissionCfaPresident,
          f.independentCommitteeFoundSufficientEvidence,
          twoThirdsOk,
          f.reportedToCentralGovtForDecision
        ])
    (conclusion := "提出弹劾行政长官案报请中央人民政府决定，须依次通过：全体议员≥1/3联合动议、严重违法或渎职且不辞职事由、立法会决议委托终审法院院长组独立调查委员会、调查委员会认定证据足够、全体议员≥2/3通过，并报请中央人民政府决定。")
    (scopeNote := "立法会无权自行罢免行政长官，最终决定权归属中央人民政府。")

theorem art71_impeachment_exact_one_third_and_two_thirds_thresholds_on_33_seats (f : Art71ImpeachmentFacts) :
    let validCounts := !(f.totalMembers = 0 || f.jointMotionSponsors > f.totalMembers || f.impeachmentYesVotes > f.totalMembers)
    (validCounts = false → art71ImpeachmentProcedureValid.expected f = .undetermined) ∧
    (validCounts = true →
      (art71ImpeachmentProcedureValid.expected f = .established ↔
        atLeastThird.meets f.jointMotionSponsors f.totalMembers = true ∧
        f.allegedSeriousBreachOrDerelictionAndRefusesResign = .established ∧
        f.laResolutionPassedToCommissionCfaPresident = .established ∧
        f.independentCommitteeFoundSufficientEvidence = .established ∧
        atLeastTwoThirds.meets f.impeachmentYesVotes f.totalMembers = true ∧
        f.reportedToCentralGovtForDecision = .established) ∧
      (art71ImpeachmentProcedureValid.expected f = .negated ↔
        atLeastThird.meets f.jointMotionSponsors f.totalMembers = false ∨
        f.allegedSeriousBreachOrDerelictionAndRefusesResign = .negated ∨
        f.laResolutionPassedToCommissionCfaPresident = .negated ∨
        f.independentCommitteeFoundSufficientEvidence = .negated ∨
        atLeastTwoThirds.meets f.impeachmentYesVotes f.totalMembers = false ∨
        f.reportedToCentralGovtForDecision = .negated)) ∧
    art71ImpeachmentProcedureValid.expected ⟨33, 11, .established, .established, .established, 22, .established⟩ = .established ∧
    art71ImpeachmentProcedureValid.expected ⟨33, 10, .established, .established, .established, 22, .established⟩ = .negated ∧
    art71ImpeachmentProcedureValid.expected ⟨33, 11, .established, .established, .established, 21, .established⟩ = .negated ∧
    art71ImpeachmentProcedureValid.expected ⟨33, 11, .established, .established, .negated, 22, .established⟩ = .negated := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · intro hv
    have hb : (f.totalMembers = 0 || f.jointMotionSponsors > f.totalMembers || f.impeachmentYesVotes > f.totalMembers) = true := by
      cases h : (f.totalMembers = 0 || f.jointMotionSponsors > f.totalMembers || f.impeachmentYesVotes > f.totalMembers) <;> simp_all
    simp only [art71ImpeachmentProcedureValid, LegalModel.withExpected, hb, ite_true]
  · intro hv
    have hb : (f.totalMembers = 0 || f.jointMotionSponsors > f.totalMembers || f.impeachmentYesVotes > f.totalMembers) = false := by
      cases h : (f.totalMembers = 0 || f.jointMotionSponsors > f.totalMembers || f.impeachmentYesVotes > f.totalMembers) <;> simp_all
    constructor
    · simp only [art71ImpeachmentProcedureValid, LegalModel.withExpected, hb, Bool.false_eq_true, ite_false,
        FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      cases h1 : atLeastThird.meets f.jointMotionSponsors f.totalMembers <;>
        cases h2 : atLeastTwoThirds.meets f.impeachmentYesVotes f.totalMembers <;> simp [FactStatus.ofBool]
    · simp only [art71ImpeachmentProcedureValid, LegalModel.withExpected, hb, Bool.false_eq_true, ite_false,
        all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      cases h1 : atLeastThird.meets f.jointMotionSponsors f.totalMembers <;>
        cases h2 : atLeastTwoThirds.meets f.impeachmentYesVotes f.totalMembers <;> simp [FactStatus.ofBool]

/-! ## 第 72、73、74 条：立法会主席、副主席资格、代理出缺及主席六项职权 -/

/-- 第 72 条立法会主席、副主席任职资格核定事实。 -/
@[legal_model] structure Art72PresidingOfficerFacts where
  electedByLaMembers : FactStatus
  continuousOrdinaryYears : Option Nat
  isPermanentResident : FactStatus
  isChineseCitizen : FactStatus
  deriving DecidableEq, Repr

/-- 第 72 条：立法会主席、副主席各一人，由议员互选产生，须为连续通常居住满 15 年的中国籍永久性居民。 -/
@[legal_model] def art72PresidingOfficerEligible :
    LegalModel (Art72PresidingOfficerFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 72) "2" "澳门特别行政区立法会主席、副主席由在澳门通常居住连续满十五年的澳门特别行政区永久性居民中的中国公民担任。")
    "立法会主席与副主席须经议员互选产生，并满足连续通常居住≥15年、永久性居民及中国公民三项资格。"
    "普通立法会议员仅须澳门永久性居民（第68条），而主席和副主席额外附加中国公民与15年连续居住要件。"
    (fun f =>
      let resOk : FactStatus :=
        match f.continuousOrdinaryYears with
        | some y => FactStatus.ofBool (decide (15 ≤ y))
        | none => .undetermined
      FactStatus.all [f.electedByLaMembers, resOk, f.isPermanentResident, f.isChineseCitizen])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 72) "1" "澳门特别行政区立法会设主席、副主席各一人。主席、副主席由立法会议员互选产生。")
        "第72条第1款确立人数与互选机制。"
    ])

theorem art72_fifteen_year_residence_boundary (f : Art72PresidingOfficerFacts) :
    let resOk : FactStatus := match f.continuousOrdinaryYears with | some y => FactStatus.ofBool (decide (15 ≤ y)) | none => .undetermined
    (art72PresidingOfficerEligible.expected f = .established ↔
      f.electedByLaMembers = .established ∧ resOk = .established ∧
      f.isPermanentResident = .established ∧ f.isChineseCitizen = .established) ∧
    (art72PresidingOfficerEligible.expected f = .negated ↔
      f.electedByLaMembers = .negated ∨ resOk = .negated ∨
      f.isPermanentResident = .negated ∨ f.isChineseCitizen = .negated) ∧
    art72PresidingOfficerEligible.expected ⟨.established, some 15, .established, .established⟩ = .established ∧
    art72PresidingOfficerEligible.expected ⟨.established, some 14, .established, .established⟩ = .negated := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · simp only [art72PresidingOfficerEligible, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art72PresidingOfficerEligible, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 73 条主席缺席代理与主席/副主席出缺另选核定事实。 -/
@[legal_model] structure Art73AbsenceVacancyFacts where
  presidentAbsent : FactStatus
  vicePresidentActs : FactStatus
  presidentOrViceVacant : FactStatus
  newElectionHeld : FactStatus
  deriving DecidableEq, Repr

/-- 第 73 条：主席缺席由副主席代理；主席或副主席出缺时须另行选举。 -/
@[legal_model] def art73SuccessionCompliant : LegalModel (Art73AbsenceVacancyFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 73) "1" "澳门特别行政区立法会主席缺席时由副主席代理。")
    "主席缺席时由副主席代理，主席或副主席出缺时须另行选举（而非由副主席自动永久继任主席）。"
    "两款合并核对缺席代理与出缺另选两项义务。"
    (fun f =>
      let absentOk := whenStatus f.presidentAbsent f.vicePresidentActs .established
      let vacantOk := whenStatus f.presidentOrViceVacant f.newElectionHeld .established
      FactStatus.and absentOk vacantOk)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 73) "2" "澳门特别行政区立法会主席或副主席出缺时，另行选举。")
        "第73条第2款规定出缺另行选举。"
    ])

theorem art73_vacancy_requires_new_election (f : Art73AbsenceVacancyFacts) :
    art73SuccessionCompliant.expected f =
      FactStatus.and (whenStatus f.presidentAbsent f.vicePresidentActs .established)
        (whenStatus f.presidentOrViceVacant f.newElectionHeld .established) ∧
    art73SuccessionCompliant.expected ⟨.established, .negated, f.presidentOrViceVacant, f.newElectionHeld⟩ = .negated ∧
    art73SuccessionCompliant.expected ⟨f.presidentAbsent, f.vicePresidentActs, .established, .negated⟩ = .negated := by
  refine ⟨rfl, ?_, ?_⟩
  · cases f.presidentOrViceVacant <;> cases f.newElectionHeld <;> decide
  · cases f.presidentAbsent <;> cases f.vicePresidentActs <;> decide

/-- 第 74 条明列的立法会主席六项职权。 -/
@[legal_model, legal_non_action] inductive Art74PresidentPower where
  | presideMeetings          -- （一）主持会议
  | setAgendaWithGovPriority -- （二）决定议程，应行政长官的要求将政府提出的议案优先列入议程
  | setMeetingDates          -- （三）决定开会日期
  | conveneSpecialInRecess   -- （四）在休会期间可召开特别会议
  | conveneEmergencySession  -- （五）召开紧急会议或应行政长官的要求召开紧急会议
  | otherRulesPowers         -- （六）立法会议事规则所规定的其他职权
  deriving DecidableEq, Repr

@[legal_model] def art74PresidentPowers : LegalModel (List Art74PresidentPower) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 74) "1" "澳门特别行政区立法会主席行使下列职权：\n（一）主持会议；\n（二）决定议程，应行政长官的要求将政府提出的议案优先列入议程；\n（三）决定开会日期；\n（四）在休会期间可召开特别会议；\n（五）召开紧急会议或应行政长官的要求召开紧急会议；\n（六）立法会议事规则所规定的其他职权。")
    "第74条明列立法会主席六项职权，其中应行政长官要求优先列入政府议案（第（二）项）及召开紧急会议（第（五）项）体现行政主导机制。"
    "议事规则不得与本法相抵触（第77条第2款）。"
    [.presideMeetings, .setAgendaWithGovPriority, .setMeetingDates,
     .conveneSpecialInRecess, .conveneEmergencySession, .otherRulesPowers]

@[legal_model] def art74PresidentPowersMap : LegalModel.EnumerationMapping art74PresidentPowers :=
  art74PresidentPowers.mapAtoms [
    ("主持会议", .presideMeetings),
    ("决定议程，应行政长官的要求将政府提出的议案优先列入议程", .setAgendaWithGovPriority),
    ("决定开会日期", .setMeetingDates),
    ("在休会期间可召开特别会议", .conveneSpecialInRecess),
    ("召开紧急会议或应行政长官的要求召开紧急会议", .conveneEmergencySession),
    ("立法会议事规则所规定的其他职权", .otherRulesPowers)
  ]

/-- 第 74 条第（二）项：当行政长官要求将政府议案优先列入议程时，立法会主席须予优先安排。 -/
@[legal_model] structure Art74AgendaPriorityFacts where
  isGovernmentBill : FactStatus
  ceRequestedPriority : FactStatus
  placedWithPriorityOnAgenda : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art74AgendaPriorityCompliant : LegalModel (Art74AgendaPriorityFacts → FactStatus) :=
  art74PresidentPowers.withExpected
    (fun f =>
      whenStatus (FactStatus.and f.isGovernmentBill f.ceRequestedPriority)
        f.placedWithPriorityOnAgenda .established)
    (conclusion := "对政府提出的议案，只要行政长官提出优先列入议程要求，主席即负有优先列入义务。")

theorem art74_ce_priority_request_binds_agenda (f : Art74AgendaPriorityFacts) :
    (art74AgendaPriorityCompliant.expected f = .established ↔
      (f.isGovernmentBill = .established ∧ f.ceRequestedPriority = .established ∧ f.placedWithPriorityOnAgenda = .established) ∨
      f.isGovernmentBill = .negated ∨ f.ceRequestedPriority = .negated) ∧
    (art74AgendaPriorityCompliant.expected f = .negated ↔
      f.isGovernmentBill = .established ∧ f.ceRequestedPriority = .established ∧ f.placedWithPriorityOnAgenda = .negated) ∧
    art74AgendaPriorityCompliant.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art74AgendaPriorityCompliant.expected ⟨.established, .established, .established⟩ = .established := by
  cases f with | mk g r p => cases g <;> cases r <;> cases p <;> decide

/-! ## 第 75 条：议员提案三级限制及与第 50 条第（十四）项的衔接边界 -/

/-- 第 75 条议员提案审查核定事实。 -/
@[legal_model] structure Art75BillInitiativeFacts where
  involvesPublicRevenueOrExpenditure : FactStatus
  involvesPoliticalStructure : FactStatus
  involvesGovernmentOperation : FactStatus
  involvesGovernmentPolicy : FactStatus
  hasCePriorWrittenConsent : FactStatus
  deriving DecidableEq, Repr

/-- 第 75 条：议员不得提出涉及公共收支、政治体制或政府运作的议案；
不涉及上述三项但涉及政府政策的议案，须在提出前取得行政长官书面同意；其余可个别或联名提出。 -/
@[legal_model] def art75LegislatorMayIntroduceBill :
    LegalModel (Art75BillInitiativeFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 75) "1" "澳门特别行政区立法会议员依照本法规定和法定程序提出议案。凡不涉及公共收支、政治体制或政府运作的议案，可由立法会议员个别或联名提出。凡涉及政府政策的议案，在提出前必须得到行政长官的书面同意。")
    "第75条对议员提案权设三级门槛：涉公共收支/政治体制/政府运作一律不得由议员提出；不涉前述三项但涉政府政策须事前获行政长官书面同意；均不涉及者可个别或联名提出。"
    "本模型忠实按第75条字面将涉公共收支议案划为议员禁止提案区；与第50条第（十四）项“批准向立法会提出有关财政收入或支出的动议”的字面张力见下方跨条定理。"
    (fun f =>
      let prohibitedDomain := anyStatus [
        f.involvesPublicRevenueOrExpenditure,
        f.involvesPoliticalStructure,
        f.involvesGovernmentOperation
      ]
      let policyGate := whenStatus f.involvesGovernmentPolicy f.hasCePriorWrittenConsent .established
      FactStatus.and (FactStatus.not prohibitedDomain) policyGate)

theorem art75_three_tier_initiative_boundaries (f : Art75BillInitiativeFacts) :
    let prohibited := anyStatus [f.involvesPublicRevenueOrExpenditure, f.involvesPoliticalStructure, f.involvesGovernmentOperation]
    let policyGate := whenStatus f.involvesGovernmentPolicy f.hasCePriorWrittenConsent .established
    (art75LegislatorMayIntroduceBill.expected f = .established ↔
      prohibited = .negated ∧ policyGate = .established) ∧
    (art75LegislatorMayIntroduceBill.expected f = .negated ↔
      prohibited = .established ∨ policyGate = .negated) ∧
    art75LegislatorMayIntroduceBill.expected ⟨.negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art75LegislatorMayIntroduceBill.expected ⟨.negated, .negated, .negated, .established, .negated⟩ = .negated ∧
    art75LegislatorMayIntroduceBill.expected ⟨.negated, .negated, .negated, .established, .established⟩ = .established ∧
    art75LegislatorMayIntroduceBill.expected ⟨.established, .negated, .negated, .negated, .established⟩ = .negated := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · simp only [art75LegislatorMayIntroduceBill, LegalModel.literal, FactStatus.and_eq_established_iff, not_eq_established_iff]
  · simp only [art75LegislatorMayIntroduceBill, LegalModel.literal, and_eq_negated_iff, not_eq_negated_iff]

/-- 跨条规范张力定理（第 50 条第（十四）项 vs 第 75 条）：
第 50 条第（十四）项明文授予行政长官“批准向立法会提出有关财政收入或支出的动议”之职权，
但第 75 条字面将所有涉及“公共收支”的议案一律排除在议员可提出范围之外，即使获得行政长官书面同意亦不能通过第 75 条门槛。
此二条在“经行政长官批准的议员财政动议是否可提出”上存在显著体系衔接张力，留交法学专家结合澳门立法会议事规则及实务复核定性。 -/
theorem art50_art75_fiscal_motion_initiative_tension :
    art50Powers.expected.contains .approveFiscalMotionToLa = true ∧
    art75LegislatorMayIntroduceBill.expected ⟨.established, .negated, .negated, .negated, .established⟩ = .negated := by
  decide

/-! ## 第 76 条：议员质询权 -/

/-- 第 76 条质询权行使核定事实。 -/
@[legal_model] structure Art76QuestionFacts where
  isLegislator : FactStatus
  targetsGovernmentWork : FactStatus
  followsStatutoryProcedure : FactStatus
  deriving DecidableEq, Repr

/-- 第 76 条：立法会议员有权依照法定程序对政府的工作提出质询。 -/
@[legal_model] def art76QuestionRight : LegalModel (Art76QuestionFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 76) "1" "澳门特别行政区立法会议员有权依照法定程序对政府的工作提出质询。")
    "立法会议员依照法定程序对政府工作提出质询的，政府依第65条负有答复义务。"
    "对非政府工作事项（如司法个案审判）不属本条质询范围。"
    (fun f => FactStatus.all [f.isLegislator, f.targetsGovernmentWork, f.followsStatutoryProcedure])

theorem art76_question_right_iff (f : Art76QuestionFacts) :
    (art76QuestionRight.expected f = .established ↔
      f.isLegislator = .established ∧ f.targetsGovernmentWork = .established ∧
      f.followsStatutoryProcedure = .established) ∧
    (art76QuestionRight.expected f = .negated ↔
      f.isLegislator = .negated ∨ f.targetsGovernmentWork = .negated ∨
      f.followsStatutoryProcedure = .negated) := by
  constructor
  · simp only [art76QuestionRight, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art76QuestionRight, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第 77 条：法定人数（≥ 1/2）、一般通过门槛（> 1/2）及奇偶席次差异定理 -/

/-- 第 77 条立法会会议法定人数与一般法案议案表决核定事实。 -/
@[legal_model] structure Art77SessionVoteFacts where
  totalMembers : Nat
  presentMembers : Nat
  yesVotes : Nat
  rulesOfProcedureConflictBasicLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 77 条评估结果：是否达到法定人数、一般法案议案是否通过、以及议事规则是否合宪。 -/
@[legal_model] structure Art77Outcome where
  quorumMet : Option Bool
  billPassedDefault : Option Bool
  rulesCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第 77 条：法定人数为不少于全体议员 1/2（`atLeastHalf`）；
除本法另有规定外，法案、议案由全体议员过半数通过（`strictHalf`）；议事规则不得与本法相抵触。 -/
@[legal_model] def art77QuorumAndPassage : LegalModel (Art77SessionVoteFacts → Art77Outcome) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 77) "1" "澳门特别行政区立法会举行会议的法定人数为不少于全体议员的二分之一。除本法另有规定外，立法会的法案、议案由全体议员过半数通过。")
    "第77条严格区分会议法定人数（不少于全体议员1/2，含本数）与法案议案一般通过门槛（全体议员过半数，不含本数）。"
    "当总席次为偶数时，恰好达到1/2法定人数之出席规模即使全票赞成亦无法过半数通过法案。"
    (fun f =>
      let quorum : Option Bool :=
        if f.totalMembers = 0 || f.presentMembers > f.totalMembers then none
        else some (atLeastHalf.meets f.presentMembers f.totalMembers)
      let passed : Option Bool :=
        if f.totalMembers = 0 || f.presentMembers > f.totalMembers || f.yesVotes > f.presentMembers then none
        else if atLeastHalf.meets f.presentMembers f.totalMembers then
          some (strictHalf.meets f.yesVotes f.totalMembers)
        else some false
      { quorumMet := quorum
        billPassedDefault := passed
        rulesCompliant := FactStatus.not f.rulesOfProcedureConflictBasicLaw })
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 77) "2" "立法会议事规则由立法会自行制定，但不得与本法相抵触。")
        "第77条第2款确立议事规则不得抵触基本法边界。"
    ])

/-- 第 77 条奇偶席次精确数学定理：
1. 对任意正偶数席次 `total = 2 * k`（`k ≥ 1`），仅满足最低法定人数 `present = k` 时，
   即使出席议员全票赞成（`yes = k`），亦永远无法通过一般法案（`billPassedDefault = some false`）；
2. 对任意奇数席次 `total = 2 * k + 1`（如澳门附件二 27/29/33 席），最低法定人数 `present = k + 1`
   在出席议员全票赞成时即可通过一般法案（`billPassedDefault = some true`）。 -/
theorem art77_even_size_bare_quorum_cannot_pass_vs_odd_can (k : Nat) (hk : 1 ≤ k) :
    (art77QuorumAndPassage.expected ⟨2 * k, k, k, .negated⟩).quorumMet = some true ∧
    (art77QuorumAndPassage.expected ⟨2 * k, k, k, .negated⟩).billPassedDefault = some false ∧
    (art77QuorumAndPassage.expected ⟨2 * k + 1, k + 1, k + 1, .negated⟩).quorumMet = some true ∧
    (art77QuorumAndPassage.expected ⟨2 * k + 1, k + 1, k + 1, .negated⟩).billPassedDefault = some true := by
  have h2k0 : ¬ (2 * k = 0) := by omega
  have hk_le : ¬ (k > 2 * k) := by omega
  have hkk : ¬ (k > k) := by omega
  have hk1_le : ¬ (k + 1 > 2 * k + 1) := by omega
  have hk1k1 : ¬ (k + 1 > k + 1) := by omega
  have hq_odd : 2 * k + 1 ≤ 2 * (k + 1) := by omega
  have hp_odd : 2 * k + 1 < 2 * (k + 1) := by omega
  simp [art77QuorumAndPassage, LegalModel.literal, atLeastHalf, strictHalf,
    RatioThreshold.meets, h2k0, hk_le, hkk, hk1_le, hk1k1, hq_odd, hp_odd]

/-- 第 77 条三输出全称刻画、无效计数失败关闭与议事规则未决传播定理。 -/
theorem art77_full_outcome_universal (f : Art77SessionVoteFacts) :
    let out := art77QuorumAndPassage.expected f
    out.quorumMet =
      (if f.totalMembers = 0 || f.presentMembers > f.totalMembers then none
       else some (atLeastHalf.meets f.presentMembers f.totalMembers)) ∧
    out.billPassedDefault =
      (if f.totalMembers = 0 || f.presentMembers > f.totalMembers || f.yesVotes > f.presentMembers then none
       else if atLeastHalf.meets f.presentMembers f.totalMembers then
         some (strictHalf.meets f.yesVotes f.totalMembers)
       else some false) ∧
    out.rulesCompliant = FactStatus.not f.rulesOfProcedureConflictBasicLaw ∧
    (art77QuorumAndPassage.expected ⟨0, f.presentMembers, f.yesVotes, .undetermined⟩) =
      ⟨none, none, .undetermined⟩ := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! ## 第 78 条：法案签署公布方生效 -/

/-- 第 78 条法案生效核定事实。 -/
@[legal_model] structure Art78EffectiveFacts where
  passedByLa : FactStatus
  signedByCe : FactStatus
  promulgatedByCe : FactStatus
  deriving DecidableEq, Repr

/-- 第 78 条：立法会通过的法案，须经行政长官签署、公布，方能生效。 -/
@[legal_model] def art78BillTakesEffect : LegalModel (Art78EffectiveFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 78) "1" "澳门特别行政区立法会通过的法案，须经行政长官签署、公布，方能生效。")
    "立法会通过、行政长官签署及公布三者均为法律生效的必要条件，缺一不生效。"
    "报全国人大常委会备案不影响生效（见第17条第2款）。"
    (fun f => FactStatus.all [f.passedByLa, f.signedByCe, f.promulgatedByCe])

theorem art78_requires_pass_sign_and_promulgate (f : Art78EffectiveFacts) :
    (art78BillTakesEffect.expected f = .established ↔
      f.passedByLa = .established ∧ f.signedByCe = .established ∧ f.promulgatedByCe = .established) ∧
    (art78BillTakesEffect.expected f = .negated ↔
      f.passedByLa = .negated ∨ f.signedByCe = .negated ∨ f.promulgatedByCe = .negated) := by
  constructor
  · simp only [art78BillTakesEffect, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art78BillTakesEffect, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第 79、80 条：议员发言表决豁免权与非现行犯逮捕许可保护 -/

/-- 第 79 条发言表决豁免权核定事实。 -/
@[legal_model] structure Art79ImmunityFacts where
  isLegislator : FactStatus
  isSpeechOrVoteAtLaMeeting : FactStatus
  deriving DecidableEq, Repr

/-- 第 79 条：立法会议员在立法会会议上的发言和表决，不受法律追究。 -/
@[legal_model] def art79ImmuneFromLegalLiability : LegalModel (Art79ImmunityFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 79) "1" "澳门特别行政区立法会议员在立法会会议上的发言和表决，不受法律追究。")
    "豁免严格限定于立法会议员在立法会会议上的发言和表决；会议之外的言行不适用本条绝对豁免。"
    "不涵盖会议外发表的言论。"
    (fun f => FactStatus.and f.isLegislator f.isSpeechOrVoteAtLaMeeting)

theorem art79_immunity_limited_to_la_meetings (l m : FactStatus) :
    (art79ImmuneFromLegalLiability.expected ⟨l, m⟩ = .established ↔
      l = .established ∧ m = .established) ∧
    (art79ImmuneFromLegalLiability.expected ⟨l, m⟩ = .negated ↔
      l = .negated ∨ m = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff l m, and_eq_negated_iff l m⟩

/-- 第 80 条逮捕限制与现行犯例外核定事实。 -/
@[legal_model] structure Art80ArrestFacts where
  isLegislator : FactStatus
  laConsentedToArrest : FactStatus
  isInFlagranteDelicto : FactStatus
  deriving DecidableEq, Repr

/-- 第 80 条：对立法会议员实施逮捕，仅在获立法会许可或属现行犯时方为合法。 -/
@[legal_model] def art80ArrestPermitted : LegalModel (Art80ArrestFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 80) "1" "澳门特别行政区立法会议员非经立法会许可不受逮捕，但现行犯不在此限。")
    "逮捕立法会议员必须满足“经立法会许可”或“现行犯”二者之一；非现行犯且未经立法会许可的逮捕不合法。"
    "对非立法会议员不适用本条特权（返回 `.undetermined`）。"
    (fun f => whenStatus f.isLegislator
      (FactStatus.or f.laConsentedToArrest f.isInFlagranteDelicto) .undetermined)

theorem art80_flagrante_exception_and_consent_rule (f : Art80ArrestFacts) :
    (art80ArrestPermitted.expected f = .established ↔
      f.isLegislator = .established ∧ (f.laConsentedToArrest = .established ∨ f.isInFlagranteDelicto = .established)) ∧
    (art80ArrestPermitted.expected f = .negated ↔
      f.isLegislator = .established ∧ f.laConsentedToArrest = .negated ∧ f.isInFlagranteDelicto = .negated) ∧
    art80ArrestPermitted.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art80ArrestPermitted.expected ⟨.established, .established, .negated⟩ = .established ∧
    art80ArrestPermitted.expected ⟨.established, .negated, .established⟩ = .established := by
  cases f with | mk l c fl => cases l <;> cases c <;> cases fl <;> decide

/-! ## 第 81 条：丧失立法会议员资格五项法定事由与精确阈值 -/

/-- 第 81 条明列的五项丧失议员资格事由。 -/
@[legal_model, legal_non_action] inductive Art81DisqualificationGround where
  | unableToDischargeDuties -- （一）因严重疾病或其他原因无力履行职务
  | incompatibleOffice      -- （二）担任法律规定不得兼任的职务
  | unexcusedAbsences       -- （三）未得到立法会主席同意，连续五次或间断十五次缺席会议而无合理解释
  | violatedOath            -- （四）违反立法会议员誓言
  | criminalImprisonment30d -- （五）在澳门特别行政区区内或区外犯有刑事罪行，被判处监禁三十日以上
  deriving DecidableEq, Repr

@[legal_model] def art81DisqualificationGrounds : LegalModel (List Art81DisqualificationGround) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 81) "1" "澳门特别行政区立法会议员如有下列情况之一，经立法会决定，即丧失其立法会议员的资格：\n（一）因严重疾病或其他原因无力履行职务；\n（二）担任法律规定不得兼任的职务；\n（三）未得到立法会主席同意，连续五次或间断十五次缺席会议而无合理解释；\n（四）违反立法会议员誓言；\n（五）在澳门特别行政区区内或区外犯有刑事罪行，被判处监禁三十日以上。")
    "第81条穷尽明列五项丧失立法会议员资格事由，且明确要求“经立法会决定”方丧失资格（非自动丧失）。"
    "第（三）项精确阈值为连续≥5次或间断≥15次，第（五）项精确阈值为判处监禁≥30日（含本数），且不区分澳门区内或区外犯罪。"
    [.unableToDischargeDuties, .incompatibleOffice, .unexcusedAbsences,
     .violatedOath, .criminalImprisonment30d]

@[legal_model] def art81DisqualificationGroundsMap :
    LegalModel.EnumerationMapping art81DisqualificationGrounds :=
  art81DisqualificationGrounds.mapAtoms [
    ("因严重疾病或其他原因无力履行职务", .unableToDischargeDuties),
    ("担任法律规定不得兼任的职务", .incompatibleOffice),
    ("未得到立法会主席同意，连续五次或间断十五次缺席会议而无合理解释", .unexcusedAbsences),
    ("违反立法会议员誓言", .violatedOath),
    ("在澳门特别行政区区内或区外犯有刑事罪行，被判处监禁三十日以上", .criminalImprisonment30d)
  ]

/-- 第 81 条丧失议员资格核定事实。 -/
@[legal_model] structure Art81DisqualificationFacts where
  unableToDischarge : FactStatus
  holdsIncompatibleOffice : FactStatus
  presidentConsentedAbsence : FactStatus
  hasReasonableExplanation : FactStatus
  consecutiveAbsences : Nat
  intermittentAbsences : Nat
  violatedOath : FactStatus
  convictedCriminalOffense : FactStatus
  imprisonmentDays : Nat
  laDecidedDisqualification : FactStatus
  deriving DecidableEq, Repr

/-- 第 81 条：任一法定事由成立且经立法会决定，即丧失立法会议员资格。 -/
@[legal_model] def art81SeatLost : LegalModel (Art81DisqualificationFacts → FactStatus) :=
  art81DisqualificationGrounds.withExpected
    (fun f =>
      let absenceCountMet := FactStatus.ofBool
        (decide (5 ≤ f.consecutiveAbsences ∨ 15 ≤ f.intermittentAbsences))
      let ground3 := FactStatus.all [
        FactStatus.not f.presidentConsentedAbsence,
        FactStatus.not f.hasReasonableExplanation,
        absenceCountMet
      ]
      let ground5 := FactStatus.and f.convictedCriminalOffense
        (FactStatus.ofBool (decide (30 ≤ f.imprisonmentDays)))
      let anyGround := anyStatus [
        f.unableToDischarge, f.holdsIncompatibleOffice, ground3, f.violatedOath, ground5
      ]
      FactStatus.and anyGround f.laDecidedDisqualification)
    (conclusion := "满足五项事由之一（其中缺席须无主席同意、无合理解释且连续≥5次或间断≥15次；刑罚须构成刑事罪行且被判监禁≥30日）并经立法会决定，即丧失立法会议员资格。")

theorem art81_exact_absence_and_imprisonment_thresholds (f : Art81DisqualificationFacts) :
    let g3 := FactStatus.all [FactStatus.not f.presidentConsentedAbsence, FactStatus.not f.hasReasonableExplanation,
      FactStatus.ofBool (decide (5 ≤ f.consecutiveAbsences ∨ 15 ≤ f.intermittentAbsences))]
    let g5 := FactStatus.and f.convictedCriminalOffense (FactStatus.ofBool (decide (30 ≤ f.imprisonmentDays)))
    let anyG := anyStatus [f.unableToDischarge, f.holdsIncompatibleOffice, g3, f.violatedOath, g5]
    (art81SeatLost.expected f = .established ↔ anyG = .established ∧ f.laDecidedDisqualification = .established) ∧
    (art81SeatLost.expected f = .negated ↔ anyG = .negated ∨ f.laDecidedDisqualification = .negated) ∧
    art81SeatLost.expected ⟨.negated, .negated, .negated, .negated, 4, 14, .negated, .negated, 0, .established⟩ = .negated ∧
    art81SeatLost.expected ⟨.negated, .negated, .negated, .negated, 5, 0, .negated, .negated, 0, .established⟩ = .established ∧
    art81SeatLost.expected ⟨.negated, .negated, .negated, .negated, 0, 15, .negated, .negated, 0, .established⟩ = .established ∧
    art81SeatLost.expected ⟨.negated, .negated, .negated, .negated, 0, 0, .negated, .established, 29, .established⟩ = .negated ∧
    art81SeatLost.expected ⟨.negated, .negated, .negated, .negated, 0, 0, .negated, .established, 30, .established⟩ = .established ∧
    art81SeatLost.expected ⟨.negated, .negated, .negated, .negated, 0, 0, .negated, .established, 30, .negated⟩ = .negated := by
  exact ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

end CnLaw.Semantics.Constitutional.MacaoBasicLaw.Legislature
