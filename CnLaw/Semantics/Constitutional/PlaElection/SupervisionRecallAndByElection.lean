import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.VotingThreshold
import CnLaw.Semantics.Constitutional.PlaElection.OrgAndFranchise
import CnLaw.Semantics.Constitutional.PlaElection.NominationAndVoting

/-!
# 《中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法》监督、罢免、辞职、补选与附则（第 32–40 条）

- **正式法名**：《中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法》（全国目录编号 `cn_02_029`）。
- **版本与施行**：1981 年通过，1996 年修订，2012 年第一次修正，2021 年 4 月 29 日第十三届全国人民代表大会常务委员会第二十八次会议第二次修正，自 `2021-04-30` 起施行。
- **已建模条款**：第七章与第八章全部九条（第 32–40 条），与同目录 `OrgAndFranchise`（第 1–17 条）、
  `NominationAndVoting`（第 18、20–31 条）及既有 `CnLaw.Findings.NationalZ3Discoveries`（第 19 条）
  共同实现全法 40/40 条号登记。
- **阅读导航**：
  1. 第 32–36 条：选民和原选举单位监督与罢免权、县级代表 10 人以上书面联名罢免及申辩印发主持程序、军人代表大会选举代表由团级以上选举委员会在大会会议期间提出罢免案及申辩表决程序、罢免一律无记名投票、县级罢免须原选区**全体选民过半数**通过（证成与第 29 条第 1 款当选分母的显性不对称）及双重备案义务；
  2. 第 37 条：分级书面辞职、全体人员过半数接受及双重备案，以及因执行任务无法召开军人代表大会时由团级以上选举委员会代为接受辞职的应急例外（严格限定于设区的市及以上和全国人大代表，不适用于县级直接选举代表）与及时通报/双重备案义务；
  3. 第 38 条：任期内出缺补选、地方县级以上代表调离本行政区域代表资格自行终止（区别于全国人大代表）、补选允许等额或差额（显性放宽第 19 条第 1 款强制差额要求）、因执行任务无法召开军人代表大会时由本级选举委员会补选；
  4. 第 39–40 条：选举经费由军费开支、人民武装警察部队选举全国和县级以上地方各级人大代表全面适用本办法。
- **共用计算口径与模型边界**：
  - 全部过半数门槛复用 `CnLaw.VotingThreshold` 精确交叉相乘，事实前提采用三值 `CnLaw.Organization.FactStatus`；
  - 本模块限定作用域于《解放军选举人大代表办法》（`cn_02_029`），不与《代表法》或《地方组织法》混同条款。
-/

namespace CnLaw.Semantics.Constitutional.PlaElection.SupervisionRecallAndByElection

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.LegalModel CnLaw.VotingThreshold
open CnLaw.Semantics.Constitutional.PlaElection.OrgAndFranchise
open CnLaw.Semantics.Constitutional.PlaElection.NominationAndVoting

/-! ## 第 32–36 条：监督权、分级罢免启动、无记名表决、全体过半数门槛与双重备案 -/

/-- 第 32 条：代表受原选民和原选举单位监督，并可由原选民或原选举单位罢免。 -/
@[legal_model] def art32RecallStandingValid
    (isOriginalVoterOrElectoralUnit electedByThisBody : FactStatus) : FactStatus :=
  FactStatus.and isOriginalVoterOrElectoralUnit electedByThisBody

@[legal_model] def art32Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 32, "1"⟩
    "人民解放军选出的全国和县级以上地方各级人民代表大会代表，受选民和原选举单位的监督。选民或者选举单位都有权罢免自己选出的代表。").literalModel
    "监督权与罢免权归属于选出该代表的原选民或原选举单位，非原选举主体无权直接行使罢免。"
    "具体罢免提出与表决程序分别由第 33–36 条规制。"
    art32RecallStandingValid
    (externalFacts := ["拟行权主体是否系选出该代表的原选区选民或原选举单位。"])

@[legal_auxiliary "纯三值强 Kleene 逻辑 FactStatus.all 否定充要辅助引理"]
private theorem factStatus_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    have ih := factStatus_all_eq_negated_iff xs
    cases x <;> cases h : FactStatus.all xs <;> simp [FactStatus.all, FactStatus.and, h]
    all_goals first
      | exact fun hm => by have := ih.mpr ⟨.negated, hm, rfl⟩; simp [h] at this
      | exact by obtain ⟨y, hy, rfl⟩ := ih.mp h; exact hy

theorem art32_recall_standing_iff (o e : FactStatus) :
    (art32RecallStandingValid o e = .established ↔ o = .established ∧ e = .established) ∧
    (art32RecallStandingValid o e = .negated ↔ o = .negated ∨ e = .negated) := by
  cases o <;> cases e <;> decide

/-- 第 33 条：县级直接选举代表罢免要求程序（原选区 10 人以上书面联名 + 写明理由 + 申辩权保障 + 旅团级选举委员会印发并主持表决）。 -/
@[legal_model] structure Art33DirectRecallFacts where
  originalDistrictPetitioners : Nat
  submittedInWritingToBrigadeOrRegimentEc : FactStatus
  statesRecallReasons : FactStatus
  defenseRightProtected : FactStatus
  distributedToDistrictVoters : FactStatus
  presidedByBrigadeOrRegimentEc : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33DirectRecallProcedureValid (f : Art33DirectRecallFacts) : FactStatus :=
  FactStatus.all
    [FactStatus.ofBool (decide (10 ≤ f.originalDistrictPetitioners)),
     f.submittedInWritingToBrigadeOrRegimentEc, f.statesRecallReasons,
     f.defenseRightProtected, f.distributedToDistrictVoters, f.presidedByBrigadeOrRegimentEc]

@[legal_model] def art33Binding : LegalModel (Art33DirectRecallFacts → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 33, "1"⟩
    "对于县级人民代表大会代表，原选区选民十人以上联名，可以向旅、团级选举委员会书面提出罢免要求。").literalModel
    "罢免县级代表须满足原选区十人以上联名、向旅团级选举委员会书面提出、写明罢免理由、保障代表在军人大会或书面申辩权、由旅团级选举委员会印发原选区选民并主持表决全部六项要件。"
    "九人以下联名不满足法定提出门槛。"
    art33DirectRecallProcedureValid
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 33, "2"⟩ "罢免要求应当写明罢免理由。被提出罢免的代表有权在军人大会上提出申辩意见，也可以书面提出申辩意见。",
        .relatedProvision, "第 33 条第 2 款罢免理由与代表口头/书面申辩权。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 33, "3"⟩ "旅、团级选举委员会应当将罢免要求和被提出罢免的代表的书面申辩意见印发原选区选民。",
        .relatedProvision, "第 33 条第 3 款印发选民义务。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 33, "4"⟩ "表决罢免要求，由旅、团级选举委员会主持。",
        .relatedProvision, "第 33 条第 4 款旅团级选举委员会主持表决。"⟩])

theorem art33_petitioner_threshold_9_vs_10 (f : Art33DirectRecallFacts) :
    (art33DirectRecallProcedureValid f = .established ↔
      10 ≤ f.originalDistrictPetitioners ∧
      f.submittedInWritingToBrigadeOrRegimentEc = .established ∧
      f.statesRecallReasons = .established ∧
      f.defenseRightProtected = .established ∧
      f.distributedToDistrictVoters = .established ∧
      f.presidedByBrigadeOrRegimentEc = .established) ∧
    (art33DirectRecallProcedureValid f = .negated ↔
      f.originalDistrictPetitioners < 10 ∨
      f.submittedInWritingToBrigadeOrRegimentEc = .negated ∨
      f.statesRecallReasons = .negated ∨
      f.defenseRightProtected = .negated ∨
      f.distributedToDistrictVoters = .negated ∨
      f.presidedByBrigadeOrRegimentEc = .negated) ∧
    (f.submittedInWritingToBrigadeOrRegimentEc = .established →
      f.statesRecallReasons = .established → f.defenseRightProtected = .established →
      f.distributedToDistrictVoters = .established →
      f.presidedByBrigadeOrRegimentEc = .established →
      art33DirectRecallProcedureValid { f with originalDistrictPetitioners := 9 } = .negated ∧
      art33DirectRecallProcedureValid { f with originalDistrictPetitioners := 10 } = .established) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold art33DirectRecallProcedureValid
    rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      refine ⟨?_, h1, h2, h3, h4, h5⟩
      cases hd : decide (10 ≤ f.originalDistrictPetitioners)
      · simp [hd, FactStatus.ofBool] at h0
      · exact of_decide_eq_true hd
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      exact ⟨by simp [h0, FactStatus.ofBool], h1, h2, h3, h4, h5⟩
  · unfold art33DirectRecallProcedureValid
    rw [factStatus_all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro (h0 | h1 | h2 | h3 | h4 | h5)
      · left
        cases hd : decide (10 ≤ f.originalDistrictPetitioners)
        · have hnot : ¬ (10 ≤ f.originalDistrictPetitioners) := of_decide_eq_false hd; omega
        · simp [hd, FactStatus.ofBool] at h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
    · rintro (h0 | h1 | h2 | h3 | h4 | h5)
      · left
        have hnot : ¬ (10 ≤ f.originalDistrictPetitioners) := by omega
        simp [hnot, FactStatus.ofBool]
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
  · intro h1 h2 h3 h4 h5
    simp [art33DirectRecallProcedureValid, h1, h2, h3, h4, h5, FactStatus.ofBool, FactStatus.all, FactStatus.and]

/-- 第 34 条：军人代表大会选出代表的罢免案提出与审议表决程序。 -/
@[legal_model] structure Art34IndirectRecallFacts where
  congressInSession : FactStatus
  proposedByRegimentAndAboveEc : FactStatus
  statesRecallReasons : FactStatus
  defenseRightProtected : FactStatus
  deliberatedBeforeVote : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34IndirectRecallProcedureValid (f : Art34IndirectRecallFacts) : FactStatus :=
  FactStatus.all
    [f.congressInSession, f.proposedByRegimentAndAboveEc, f.statesRecallReasons,
     f.defenseRightProtected, f.deliberatedBeforeVote]

@[legal_model] def art34Binding : LegalModel (Art34IndirectRecallFacts → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 34, "1"⟩
    "军人代表大会举行会议时，团级以上单位的选举委员会可以提出对由该级军人代表大会选出的人民代表大会代表的罢免案。罢免案应当写明罢免理由。").literalModel
    "间接选举代表的罢免案须在军人代表大会举行会议期间由团级以上选举委员会提出、写明理由、保障代表口头或书面申辩权并经会议审议后表决。"
    "闭会期间本条未授权选举委员会替代大会直接表决罢免（对照第 37 条第 2 款辞职与第 38 条第 4 款补选的应急例外）。"
    art34IndirectRecallProcedureValid
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 34, "2"⟩ "军人代表大会举行会议时，被提出罢免的代表有权在会议上提出申辩意见，或者书面提出申辩意见。罢免案经会议审议后予以表决。",
        .relatedProvision, "第 34 条第 2 款申辩权与审议后表决。"⟩])

theorem art34_indirect_recall_requires_session (f : Art34IndirectRecallFacts) :
    (art34IndirectRecallProcedureValid f = .established ↔
      f.congressInSession = .established ∧
      f.proposedByRegimentAndAboveEc = .established ∧
      f.statesRecallReasons = .established ∧
      f.defenseRightProtected = .established ∧
      f.deliberatedBeforeVote = .established) ∧
    (art34IndirectRecallProcedureValid f = .negated ↔
      f.congressInSession = .negated ∨
      f.proposedByRegimentAndAboveEc = .negated ∨
      f.statesRecallReasons = .negated ∨
      f.defenseRightProtected = .negated ∨
      f.deliberatedBeforeVote = .negated) := by
  rcases f with ⟨s, p, r, d, del⟩
  cases s <;> cases p <;> cases r <;> cases d <;> cases del <;> decide

/-- 第 35 条：罢免代表一律采用无记名投票的表决方式。 -/
@[legal_model] def art35SecretBallotCompliant (usedSecretBallot : FactStatus) : FactStatus :=
  usedSecretBallot

@[legal_model] def art35Binding : LegalModel (FactStatus → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 35, "1"⟩ "罢免代表采用无记名投票的表决方式。").literalModel
    "无论直接选举抑或间接选举产生的代表，罢免表决均必须采用无记名投票方式。"
    "举手或记名表决不符合第 35 条强制性程序规范。"
    art35SecretBallotCompliant

theorem art35_secret_ballot_required (s : FactStatus) :
    art35SecretBallotCompliant s = s := rfl

/-- 第 36 条：罢免通过门槛（无论县级直接选举抑或军人代表大会间接选举，一律须**全体选民/全体代表过半数**）及双重备案义务。 -/
@[legal_model] def art36RecallVoteRule : VoteRule :=
  { quorum := none
    approval := strictHalf
    approvalBase := .totalEligible
    minTotal := 1 }

@[legal_model] def art36EvaluateRecallVote (t : Tally) : Option VoteOutcome :=
  evaluateVote art36RecallVoteRule t

@[legal_model] def art36DualFilingCompliant
    (filedWithSameLevelPcsc filedWithHigherMilitaryEc : FactStatus) : FactStatus :=
  FactStatus.and filedWithSameLevelPcsc filedWithHigherMilitaryEc

@[legal_model] def art36Binding :
    LegalModel ((Tally → Option VoteOutcome) × (FactStatus → FactStatus → FactStatus)) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 36, "1"⟩ "罢免县级人民代表大会代表，须经原选区过半数的选民通过。").literalModel
    "县级代表罢免须经原选区全体选民过半数通过，军人代表大会选出代表罢免须经该级全体代表过半数通过，且罢免决议须同时报送同级人大常委会和军队上一级选举委员会双重备案。"
    "县级代表当选（第 29 条第 1 款，参投选民过半数）与罢免（第 36 条第 1 款，全体选民过半数）存在显性分母不对称。"
    (art36EvaluateRecallVote, art36DualFilingCompliant)
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 36, "2"⟩ "罢免由军人代表大会选出的人民代表大会代表，由各该级军人代表大会过半数的代表通过。",
        .relatedProvision, "第 36 条第 2 款间接选举代表罢免全体代表过半数门槛。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 36, "3"⟩ "罢免的决议，须报送同级人民代表大会常务委员会和军队上一级选举委员会备案。",
        .relatedProvision, "第 36 条第 3 款同级人大常委会与军队上一级选举委员会双重备案。"⟩])

/-- 第 29 条第 1 款 vs 第 36 条全称刻画与分母不对称定理：
全称刻画第 36 条全体过半数罢免表决（`approved`/`rejected`/`none`）与双重备案充要及三值保真，
并证成 100 名选民中 60 人参投得 31 票足以依第 29 条第 1 款当选但依第 36 条第 1 款不足以罢免。 -/
theorem art29_vs_art36_county_election_vs_recall_asymmetry (t : Tally) (f1 f2 : FactStatus) :
    (art36EvaluateRecallVote t = some .approved ↔ t.valid 1 = true ∧ t.eligibleTotal < 2 * t.yes) ∧
    (art36EvaluateRecallVote t = none ↔ t.valid 1 = false) ∧
    (art36DualFilingCompliant f1 f2 = .established ↔ f1 = .established ∧ f2 = .established) ∧
    (art36DualFilingCompliant f1 f2 = .negated ↔ f1 = .negated ∨ f2 = .negated) ∧
    art29EvaluateDirect ⟨100, 0, 60, 31⟩ = some .approved ∧
    art36EvaluateRecallVote ⟨100, 0, 60, 31⟩ = some .rejected ∧
    art36EvaluateRecallVote ⟨100, 0, 60, 51⟩ = some .approved := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · unfold art36EvaluateRecallVote art36RecallVoteRule
    rw [evaluateVote_approved_iff]
    simp [VoteRule.valid, VoteRule.hasQuorum, VoteRule.hasApproval, strictHalf,
      RatioThreshold.valid, RatioThreshold.meets]
  · unfold art36EvaluateRecallVote art36RecallVoteRule
    rw [evaluateVote_none_iff]
    simp [VoteRule.valid, strictHalf, RatioThreshold.valid]
  · cases f1 <;> cases f2 <;> decide
  · cases f1 <;> cases f2 <;> decide

/-! ## 第 37 条：代表辞职、受理机关、全体过半数接受、应急委员会代为接受例外边界与双重备案 -/

/-- 第 37 条第 1 款明列的两类书面辞职受理机关。 -/
@[legal_model, legal_non_action] inductive Art37ResignationRecipient where
  | originalElectoralUnitEc
  | originalDistrictEcOrServicemensCommittee
  deriving DecidableEq, Repr

@[legal_model] def art37RecipientsModel : LegalModel (List Art37ResignationRecipient) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 37, "1"⟩
    "人民解放军选出的设区的市、自治州、省、自治区、直辖市和全国人民代表大会代表，可以向原选举单位的选举委员会书面提出辞职。人民解放军选出的县级人民代表大会代表，可以向原选区的选举委员会或者军人委员会书面提出辞职。接受辞职，须经军人代表大会或者军人大会全体人员的过半数通过，并报送各该级人民代表大会常务委员会和军队上一级选举委员会备案。").literalModel
    "第 37 条第 1 款区分两类辞职受理机关：设区的市及以上和全国人大代表向原选举单位的选举委员会书面提出；县级人大代表向原选区的选举委员会或者军人委员会书面提出。"
    "乡级人大代表不在本办法适用范围内。"
    [.originalElectoralUnitEc, .originalDistrictEcOrServicemensCommittee]

@[legal_model] def art37RecipientsMapping : EnumerationMapping art37RecipientsModel :=
  art37RecipientsModel.mapAtoms
    [("原选举单位的选举委员会", .originalElectoralUnitEc),
     ("原选区的选举委员会或者军人委员会", .originalDistrictEcOrServicemensCommittee)]

/-- 第 37 条第 1 款分级书面辞职法定受理机关。 -/
@[legal_model] def art37ResignationRecipient : CongressLevel → Option Art37ResignationRecipient
  | .townshipLevel => none
  | .countyLevel => some .originalDistrictEcOrServicemensCommittee
  | .prefecturalOrAutonomousPrefecture | .provincialLevel | .nationalPeoplesCongress =>
    some .originalElectoralUnitEc

@[legal_model] structure Art37ResignationFacts where
  level : CongressLevel
  submittedInWriting : FactStatus
  unableToConveneCongressDueToMission : FactStatus
  tallyIfAssemblyOrCongressMet : Tally
  acceptedByRegimentAndAboveEc : FactStatus
  notifiedCongressDeputiesTimely : FactStatus
  filedWithSameLevelPcsc : FactStatus
  filedWithHigherMilitaryEc : FactStatus
  deriving DecidableEq, Repr

/-- 第 37 条辞职生效与备案合规判定：
- 县级代表（第 37 条第 1 款）：由原选区军人大会全体选民过半数通过并完成双重备案，**严格独立于**团级以上单位能否召开军人代表大会（`unableToConveneCongressDueToMission`）及委员会代受事实；仅有团级以上选举委员会代受而无合格军人大会表决时不得通过；
- 设区的市/自治州/省级/全国人大代表：常规路径由军人代表大会全体代表过半数通过并双重备案；第 37 条第 2 款因执行任务等原因无法召开军人代表大会时，可由团级以上选举委员会代为接受、及时通报大会代表并完成双重备案；能否召开大会未决时保留三值保真。 -/
@[legal_model] def art37ResignationAcceptedAndFiled (f : Art37ResignationFacts) : FactStatus :=
  let regularVoteGate : FactStatus :=
    match evaluateVote art36RecallVoteRule f.tallyIfAssemblyOrCongressMet with
    | some .approved => .established
    | some _ => .negated
    | none => .undetermined
  match f.level with
  | .townshipLevel => .negated
  | .countyLevel =>
    -- 县级代表经原选区军人大会表决，独立于团级以上军人代表大会能否召开；第 37 条第 2 款应急代受不适用于县级代表
    FactStatus.all
      [f.submittedInWriting, regularVoteGate, f.filedWithSameLevelPcsc, f.filedWithHigherMilitaryEc]
  | .prefecturalOrAutonomousPrefecture | .provincialLevel | .nationalPeoplesCongress =>
    let acceptGate :=
      match f.unableToConveneCongressDueToMission with
      | .established =>
        FactStatus.all [f.acceptedByRegimentAndAboveEc, f.notifiedCongressDeputiesTimely]
      | .negated =>
        regularVoteGate
      | .undetermined =>
        FactStatus.or regularVoteGate
          (FactStatus.all [.undetermined, f.acceptedByRegimentAndAboveEc, f.notifiedCongressDeputiesTimely])
    FactStatus.all [f.submittedInWriting, acceptGate, f.filedWithSameLevelPcsc, f.filedWithHigherMilitaryEc]

@[legal_model] def art37Binding :
    LegalModel ((CongressLevel → Option Art37ResignationRecipient) ×
      (Art37ResignationFacts → FactStatus)) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 37, "1"⟩
    "人民解放军选出的设区的市、自治州、省、自治区、直辖市和全国人民代表大会代表，可以向原选举单位的选举委员会书面提出辞职。人民解放军选出的县级人民代表大会代表，可以向原选区的选举委员会或者军人委员会书面提出辞职。接受辞职，须经军人代表大会或者军人大会全体人员的过半数通过，并报送各该级人民代表大会常务委员会和军队上一级选举委员会备案。").literalModel
    "第一分量按层级指明书面辞职法定受理机关；第二分量判定辞职接受与双重备案合规：县级代表由军人大会全体选民过半数表决且独立于军人代表大会能否召开，不适用第 37 条第 2 款委员会应急代受；设区的市及以上和全国人大代表在无法召开军人代表大会时可适用委员会代受并须及时通报及双重备案。"
    "应急例外下仍须及时通报原大会代表并完成双重备案；是否无法召开军人代表大会采用三值 FactStatus。"
    (art37ResignationRecipient, art37ResignationAcceptedAndFiled)
    (methods := [.literal, .systematic])
    (supporting :=
      [art37RecipientsModel.asRelatedSupport "第 37 条第 1 款两类书面辞职法定受理机关。",
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 37, "2"⟩
        "因执行任务等原因无法召开军人代表大会的，团级以上单位的选举委员会可以接受各该级选出的设区的市、自治州、省、自治区、直辖市和全国人民代表大会代表辞职。选举委员会接受人民代表大会代表辞职后，应当及时通报选举产生该代表的军人代表大会的代表，并报送各该级人民代表大会常务委员会和军队上一级选举委员会备案。",
        .relatedProvision, "第 37 条第 2 款无法召开军人代表大会时的应急辞职接受规则。"⟩])

/-- 第 37 条全称层级、县级独立常规表决、应急委员会代为接受与三值保真定理：
1. 受理机关按县级 vs 设区的市及以上/全国精确区分；
2. 县级代表常规表决严格独立于 `unableToConveneCongressDueToMission`、`acceptedByRegimentAndAboveEc` 及 `notifiedCongressDeputiesTimely`，仅依赖书面提出、军人大会全体过半数表决及双重备案（50/100 否、51/100 是；仅有委员会代受而无合格表决时为否）；
3. 设区的市及以上和全国人大代表在能否召开军人代表大会已证实、已否定、待定三种状态下均全称刻画最终接受及备案结果：待定分支由常规票决通过或“待定前提 ∧ 委员会代受 ∧ 及时通报”析取并与书面提出及双重备案合取，排除待定塌缩为恒否，同时保留任一备案明确缺失即否。 -/
theorem art37_emergency_bypass_excludes_county_level (f : Art37ResignationFacts) :
    (art37ResignationRecipient .townshipLevel = none ∧
     art37ResignationRecipient .countyLevel = some .originalDistrictEcOrServicemensCommittee ∧
     art37ResignationRecipient .prefecturalOrAutonomousPrefecture = some .originalElectoralUnitEc ∧
     art37ResignationRecipient .provincialLevel = some .originalElectoralUnitEc ∧
     art37ResignationRecipient .nationalPeoplesCongress = some .originalElectoralUnitEc) ∧
    (f.level = .townshipLevel → art37ResignationAcceptedAndFiled f = .negated) ∧
    (f.level = .countyLevel →
      (∀ u a n : FactStatus,
        art37ResignationAcceptedAndFiled
          { f with unableToConveneCongressDueToMission := u,
                   acceptedByRegimentAndAboveEc := a,
                   notifiedCongressDeputiesTimely := n } =
        art37ResignationAcceptedAndFiled f) ∧
      (art37ResignationAcceptedAndFiled f = .established ↔
        f.submittedInWriting = .established ∧
        evaluateVote art36RecallVoteRule f.tallyIfAssemblyOrCongressMet = some .approved ∧
        f.filedWithSameLevelPcsc = .established ∧
        f.filedWithHigherMilitaryEc = .established) ∧
      (art37ResignationAcceptedAndFiled f = .negated ↔
        f.submittedInWriting = .negated ∨
        (∃ o, evaluateVote art36RecallVoteRule f.tallyIfAssemblyOrCongressMet = some o ∧ o ≠ .approved) ∨
        f.filedWithSameLevelPcsc = .negated ∨
        f.filedWithHigherMilitaryEc = .negated)) ∧
    ((f.level = .prefecturalOrAutonomousPrefecture ∨ f.level = .provincialLevel ∨
        f.level = .nationalPeoplesCongress) → f.unableToConveneCongressDueToMission = .negated →
      (art37ResignationAcceptedAndFiled f = .established ↔
        f.submittedInWriting = .established ∧
        evaluateVote art36RecallVoteRule f.tallyIfAssemblyOrCongressMet = some .approved ∧
        f.filedWithSameLevelPcsc = .established ∧
        f.filedWithHigherMilitaryEc = .established) ∧
      (art37ResignationAcceptedAndFiled f = .negated ↔
        f.submittedInWriting = .negated ∨
        (∃ o, evaluateVote art36RecallVoteRule f.tallyIfAssemblyOrCongressMet = some o ∧ o ≠ .approved) ∨
        f.filedWithSameLevelPcsc = .negated ∨
        f.filedWithHigherMilitaryEc = .negated)) ∧
    ((f.level = .prefecturalOrAutonomousPrefecture ∨ f.level = .provincialLevel ∨
        f.level = .nationalPeoplesCongress) → f.unableToConveneCongressDueToMission = .established →
      (art37ResignationAcceptedAndFiled f = .established ↔
        f.submittedInWriting = .established ∧
        f.acceptedByRegimentAndAboveEc = .established ∧
        f.notifiedCongressDeputiesTimely = .established ∧
        f.filedWithSameLevelPcsc = .established ∧
        f.filedWithHigherMilitaryEc = .established) ∧
      (art37ResignationAcceptedAndFiled f = .negated ↔
        f.submittedInWriting = .negated ∨
        f.acceptedByRegimentAndAboveEc = .negated ∨
        f.notifiedCongressDeputiesTimely = .negated ∨
        f.filedWithSameLevelPcsc = .negated ∨
        f.filedWithHigherMilitaryEc = .negated)) ∧
    ((f.level = .prefecturalOrAutonomousPrefecture ∨ f.level = .provincialLevel ∨
        f.level = .nationalPeoplesCongress) → f.unableToConveneCongressDueToMission = .undetermined →
      (art37ResignationAcceptedAndFiled f =
        FactStatus.all
          [f.submittedInWriting,
           FactStatus.or
             (match evaluateVote art36RecallVoteRule f.tallyIfAssemblyOrCongressMet with
              | some .approved => .established
              | some _ => .negated
              | none => .undetermined)
             (FactStatus.all
               [.undetermined, f.acceptedByRegimentAndAboveEc, f.notifiedCongressDeputiesTimely]),
           f.filedWithSameLevelPcsc,
           f.filedWithHigherMilitaryEc]) ∧
      (art37ResignationAcceptedAndFiled f = .established ↔
        f.submittedInWriting = .established ∧
        evaluateVote art36RecallVoteRule f.tallyIfAssemblyOrCongressMet = some .approved ∧
        f.filedWithSameLevelPcsc = .established ∧
        f.filedWithHigherMilitaryEc = .established) ∧
      (art37ResignationAcceptedAndFiled f = .negated ↔
        f.submittedInWriting = .negated ∨
        ((∃ o, evaluateVote art36RecallVoteRule f.tallyIfAssemblyOrCongressMet = some o ∧ o ≠ .approved) ∧
         (f.acceptedByRegimentAndAboveEc = .negated ∨ f.notifiedCongressDeputiesTimely = .negated)) ∨
        f.filedWithSameLevelPcsc = .negated ∨
        f.filedWithHigherMilitaryEc = .negated)) ∧
    (∀ u : FactStatus,
      art37ResignationAcceptedAndFiled
        ⟨.countyLevel, .established, u, ⟨100, 0, 60, 51⟩, .negated, .negated, .established, .established⟩ =
        .established ∧
      art37ResignationAcceptedAndFiled
        ⟨.countyLevel, .established, u, ⟨100, 0, 60, 50⟩, .established, .established, .established, .established⟩ =
        .negated) := by
  rcases f with ⟨lvl, w, em, t, acc, notf, p1, p2⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hl; subst hl; rfl
  · intro hl
    subst hl
    refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
    · unfold art37ResignationAcceptedAndFiled
      dsimp only
      cases hv : evaluateVote art36RecallVoteRule t with
      | none =>
        cases w <;> cases p1 <;> cases p2 <;> simp [FactStatus.all, FactStatus.and]
      | some o =>
        cases o <;> cases w <;> cases p1 <;> cases p2 <;> simp [FactStatus.all, FactStatus.and]
    · unfold art37ResignationAcceptedAndFiled
      dsimp only
      cases hv : evaluateVote art36RecallVoteRule t with
      | none =>
        cases w <;> cases p1 <;> cases p2 <;> simp [FactStatus.all, FactStatus.and]
      | some o =>
        cases o <;> cases w <;> cases p1 <;> cases p2 <;> simp [FactStatus.all, FactStatus.and]
  · intro hl hem
    subst hem
    rcases hl with rfl | rfl | rfl <;>
      (unfold art37ResignationAcceptedAndFiled
       dsimp only
       cases hv : evaluateVote art36RecallVoteRule t with
       | none =>
         cases w <;> cases p1 <;> cases p2 <;> simp [FactStatus.all, FactStatus.and]
       | some o =>
         cases o <;> cases w <;> cases p1 <;> cases p2 <;> simp [FactStatus.all, FactStatus.and])
  · intro hl hem
    subst hem
    rcases hl with rfl | rfl | rfl <;>
      (cases w <;> cases acc <;> cases notf <;> cases p1 <;> cases p2 <;>
        simp [art37ResignationAcceptedAndFiled, FactStatus.all, FactStatus.and])
  · intro hl hem
    subst hem
    have hor_est : ∀ a b : FactStatus, FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
      intro a b; cases a <;> cases b <;> decide
    have hor_neg : ∀ a b : FactStatus, FactStatus.or a b = .negated ↔ a = .negated ∧ b = .negated := by
      intro a b; cases a <;> cases b <;> decide
    have hgate_est :
        (match evaluateVote art36RecallVoteRule t with
         | some .approved => FactStatus.established
         | some _ => .negated
         | none => .undetermined) = .established ↔
        evaluateVote art36RecallVoteRule t = some .approved := by
      cases hv : evaluateVote art36RecallVoteRule t with
      | none => simp
      | some o => cases o <;> simp
    have hgate_neg :
        (match evaluateVote art36RecallVoteRule t with
         | some .approved => FactStatus.established
         | some _ => .negated
         | none => .undetermined) = .negated ↔
        ∃ o, evaluateVote art36RecallVoteRule t = some o ∧ o ≠ .approved := by
      cases hv : evaluateVote art36RecallVoteRule t with
      | none => simp
      | some o => cases o <;> simp
    have hstep :
        (FactStatus.all
          [w,
           FactStatus.or
             (match evaluateVote art36RecallVoteRule t with
              | some .approved => .established
              | some _ => .negated
              | none => .undetermined)
             (FactStatus.all [.undetermined, acc, notf]),
           p1, p2] = .established ↔
          w = .established ∧
          evaluateVote art36RecallVoteRule t = some .approved ∧
          p1 = .established ∧ p2 = .established) ∧
        (FactStatus.all
          [w,
           FactStatus.or
             (match evaluateVote art36RecallVoteRule t with
              | some .approved => .established
              | some _ => .negated
              | none => .undetermined)
             (FactStatus.all [.undetermined, acc, notf]),
           p1, p2] = .negated ↔
          w = .negated ∨
          ((∃ o, evaluateVote art36RecallVoteRule t = some o ∧ o ≠ .approved) ∧
           (acc = .negated ∨ notf = .negated)) ∨
          p1 = .negated ∨ p2 = .negated) := by
      constructor
      · simp [FactStatus.all, FactStatus.and_eq_established_iff, hor_est, hgate_est]
      · simp [FactStatus.all, FactStatus.and_eq_negated_iff, hor_neg, hgate_neg]
    rcases hl with rfl | rfl | rfl <;> exact ⟨rfl, hstep.1, hstep.2⟩
  · intro u
    cases u <;> decide

/-! ## 第 38 条：原选区/原选举单位补选主体、地方代表调离行政区域资格自行终止与等额/差额补选放宽 -/

/-- 第 38 条第 4 款：间接选举代表因执行任务等原因无法召开军人代表大会时的应急补选输入（全部事实采用三值 `FactStatus`）。 -/
@[legal_model] structure Art38EmergencyByElectionFacts where
  level : CongressLevel
  unableToConveneCongressDueToMission : FactStatus
  conductedBySameLevelEc : FactStatus
  deriving DecidableEq, Repr

/-- 第 38 条第 1 款：普通补选的合法实施主体——代表在任期内因故出缺，须由原选区（县级）或者原选举单位（设区的市及以上/全国）补选，无关选区或无关选举单位无权办理。 -/
@[legal_model] def art38OrdinaryByElectionBodyValid (level : CongressLevel)
    (seatVacantInTerm conductedByOriginalDistrictOrUnit : FactStatus) : FactStatus :=
  match level with
  | .townshipLevel => .negated
  | .countyLevel | .prefecturalOrAutonomousPrefecture | .provincialLevel | .nationalPeoplesCongress =>
    FactStatus.and seatVacantInTerm conductedByOriginalDistrictOrUnit

/-- 第 38 条第 2 款：县级以上地方各级人大代表调离本行政区域，其代表资格自行终止；全国人大代表不触发本款地方行政区域调离终止。 -/
@[legal_model] def art38QualificationAutoTerminates (level : CongressLevel)
    (transferredOutOfAdminArea : FactStatus) : FactStatus :=
  match level with
  | .countyLevel | .prefecturalOrAutonomousPrefecture | .provincialLevel =>
    transferredOutOfAdminArea
  | .nationalPeoplesCongress | .townshipLevel => .negated

/-- 第 38 条第 3 款：补选代表时，候选人名额可以多于应选名额，也可以同应选名额相等（即 `0 < seats ≤ candidates`）。 -/
@[legal_model] def art38ByElectionCandidateCountValid (seatsToFill candidatesCount : Nat) : Bool :=
  decide (0 < seatsToFill ∧ seatsToFill ≤ candidatesCount)

/-- 第 38 条第 4 款：间接选举代表因执行任务等原因无法召开军人代表大会的，可由本级选举委员会补选。 -/
@[legal_model] def art38EmergencyCommitteeByElectionAllowed (f : Art38EmergencyByElectionFacts) : FactStatus :=
  match f.level with
  | .prefecturalOrAutonomousPrefecture | .provincialLevel | .nationalPeoplesCongress =>
    FactStatus.and f.unableToConveneCongressDueToMission f.conductedBySameLevelEc
  | .countyLevel | .townshipLevel => .negated

@[legal_model] def art38Binding :
    LegalModel ((CongressLevel → FactStatus → FactStatus → FactStatus) ×
      (CongressLevel → FactStatus → FactStatus) × (Nat → Nat → Bool) ×
      (Art38EmergencyByElectionFacts → FactStatus)) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 38, "3"⟩
    "补选代表时，代表候选人的名额可以多于应选代表的名额，也可以同应选代表的名额相等。").literalModel
    "整合第 38 条四款：（1）普通补选主体资格（须存在任期内出缺并由原选区或原选举单位办理，无关选区或选举单位否定）；（2）县级以上地方代表调离本行政区域资格自行终止；（3）补选允许等额（`candidates = seats`）或差额（`candidates > seats`）；（4）无法召开军人代表大会时设区的市及以上与全国人大代表可由本级选举委员会补选。"
    "第 38 条第 3 款显性放宽第 19 条第 1 款换届强制差额要求；第 38 条第 4 款排除县级系结合第 15–16 条军人大会 vs 军人代表大会架构作体系解释。"
    (art38OrdinaryByElectionBodyValid, art38QualificationAutoTerminates,
     art38ByElectionCandidateCountValid, art38EmergencyCommitteeByElectionAllowed)
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 38, "1"⟩ "代表在任期内因故出缺，由原选区或者原选举单位补选。",
        .relatedProvision, "第 38 条第 1 款原选区或原选举单位补选原则。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 38, "2"⟩ "人民解放军选出的县级以上地方各级人民代表大会代表，在任期内调离本行政区域的，其代表资格自行终止，缺额另行补选。",
        .relatedProvision, "第 38 条第 2 款地方代表调离本行政区域资格自行终止。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 38, "4"⟩ "因执行任务等原因无法召开军人代表大会的，可以由本级选举委员会进行补选。",
        .relatedProvision, "第 38 条第 4 款无法召开大会时由本级选举委员会补选。"⟩])

/-- 第 38 条全称边界与三值保真定理：
全称刻画第 1 款普通补选主体（原选区/原选举单位 vs 无关选区对照）、第 2 款全部五个 `CongressLevel` 调离行政区域资格自动终止、
第 3 款等额/差额补选人数边界、以及第 4 款全部层级与三值应急前提下的委员会补选规则。 -/
theorem art38_equal_candidate_and_local_transfer_rules (seats cand : Nat)
    (lvl : CongressLevel) (vac orig tr : FactStatus) (ef : Art38EmergencyByElectionFacts) :
    (art38OrdinaryByElectionBodyValid lvl vac orig = .established ↔
      lvl ≠ .townshipLevel ∧ vac = .established ∧ orig = .established) ∧
    (art38OrdinaryByElectionBodyValid lvl vac orig = .negated ↔
      lvl = .townshipLevel ∨ vac = .negated ∨ orig = .negated) ∧
    art38OrdinaryByElectionBodyValid .countyLevel .established .established = .established ∧
    art38OrdinaryByElectionBodyValid .countyLevel .established .negated = .negated ∧
    (art38ByElectionCandidateCountValid seats cand = true ↔ 0 < seats ∧ seats ≤ cand) ∧
    (art38QualificationAutoTerminates lvl tr =
      match lvl with
      | .countyLevel | .prefecturalOrAutonomousPrefecture | .provincialLevel => tr
      | .nationalPeoplesCongress | .townshipLevel => .negated) ∧
    (art38EmergencyCommitteeByElectionAllowed ef =
      match ef.level with
      | .prefecturalOrAutonomousPrefecture | .provincialLevel | .nationalPeoplesCongress =>
        FactStatus.and ef.unableToConveneCongressDueToMission ef.conductedBySameLevelEc
      | .countyLevel | .townshipLevel => .negated) := by
  refine ⟨?_, ?_, by decide, by decide, ?_, rfl, rfl⟩
  · cases lvl <;> cases vac <;> cases orig <;> decide
  · cases lvl <;> cases vac <;> cases orig <;> decide
  · unfold art38ByElectionCandidateCountValid
    exact decide_eq_true_iff

/-! ## 第八章：附则（第 39–40 条） -/

/-- 第 39 条：选举经费来源主体（军费开支）。 -/
@[legal_model, legal_non_action] inductive ElectionFundingSource where
  | militaryExpenditure
  | nonMilitaryLocalBudget
  deriving DecidableEq, Repr

attribute [legal_auxiliary "地方非军费预算用于对照第 39 条人民解放军选举经费须由军费开支"]
  ElectionFundingSource.nonMilitaryLocalBudget

@[legal_model] def art39FundingModel : LegalModel (List ElectionFundingSource) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 39, "1"⟩ "人民解放军的选举经费，由军费开支。").literalModel
    "第 39 条规定人民解放军选举经费统一由军费开支。"
    "不转嫁地方财政一般预算负担。"
    [.militaryExpenditure]

@[legal_model] def art39FundingMapping : EnumerationMapping art39FundingModel :=
  art39FundingModel.mapAtoms [("军费开支", .militaryExpenditure)]

@[legal_model] def art39FundingCompliant (srcFund : ElectionFundingSource) : Bool :=
  srcFund == .militaryExpenditure

@[legal_model] def art39Binding : LegalModel (ElectionFundingSource → Bool) :=
  art39FundingModel.withExpected art39FundingCompliant
    "人民解放军选举经费仅当由军费开支时符合第 39 条。"
    "仅规范选举经费列支渠道。"

theorem art39_funding_source_iff (s : ElectionFundingSource) :
    art39FundingCompliant s = true ↔ s = .militaryExpenditure := by
  cases s <;> decide

/-- 第 40 条：人民武装警察部队选举全国和县级以上地方各级人大代表适用本办法。 -/
@[legal_model, legal_non_action] inductive ArmedForceScope where
  | peoplesLiberationArmy
  | peoplesArmedPoliceForce
  deriving DecidableEq, Repr

@[legal_model] def art40ArmedForcesModel : LegalModel (List ArmedForceScope) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 40, "1"⟩ "人民武装警察部队选举全国人民代表大会和县级以上地方各级人民代表大会代表，适用本办法。").literalModel
    "第 40 条将本办法的完整适用范围延伸至人民武装警察部队选举全国人大和县级以上地方各级人大代表，与第 2 条人民解放军共同构成适用本办法的两大武装力量主体。"
    "乡级人大代表选举仍不在适用层级内。"
    [.peoplesLiberationArmy, .peoplesArmedPoliceForce]
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 2, "1"⟩ "人民解放军军人和参加军队选举的其他人员依照本办法选举全国人民代表大会和县级以上地方各级人民代表大会代表。",
        .relatedProvision, "第 2 条人民解放军主体范围。"⟩])

@[legal_model] def art40ArmedForcesMapping : EnumerationMapping art40ArmedForcesModel :=
  art40ArmedForcesModel.mapAtoms
    [("人民解放军", .peoplesLiberationArmy), ("人民武装警察部队", .peoplesArmedPoliceForce)]

@[legal_model] def art40PlaMeasuresApply (force : ArmedForceScope) (lvl : CongressLevel) : Bool :=
  match force, lvl with
  | _, .townshipLevel => false
  | .peoplesLiberationArmy, _ => true
  | .peoplesArmedPoliceForce, _ => true

@[legal_model] def art40Binding : LegalModel (ArmedForceScope → CongressLevel → Bool) :=
  art40ArmedForcesModel.withExpected art40PlaMeasuresApply
    "人民解放军与人民武装警察部队选举全国及县级以上地方各级人大代表均适用本办法；乡级不适用。"
    "完整覆盖第 2 条与第 40 条主体与层级范围。"

theorem art40_pap_covered_for_county_and_above (force : ArmedForceScope) (lvl : CongressLevel) :
    art40PlaMeasuresApply force lvl = true ↔ lvl ≠ .townshipLevel := by
  cases force <;> cases lvl <;> decide

end CnLaw.Semantics.Constitutional.PlaElection.SupervisionRecallAndByElection
