import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.VotingThreshold

/-!
# 《中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法》代表候选人提出与选举程序（第 18、20–31 条及第 19 条衔接）

- **正式法名**：《中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法》（全国目录编号 `cn_02_029`）。
- **版本与施行**：1981 年通过，1996 年修订，2012 年第一次修正，2021 年 4 月 29 日第十三届全国人民代表大会常务委员会第二十八次会议第二次修正，自 `2021-04-30` 起施行。
- **已建模条款**：第五章与第六章全部未建模条款（第 18、20–31 条），并衔接第 19 条差额比例内核（第 19 条单名额无解结论既有证成见 `CnLaw.Findings.NationalZ3Discoveries`）。
- **阅读导航**：
  1. 第 18、21 条：党组织推荐与 10 人以上联名推荐门槛、候选人如实报告个人基本情况及不实通报义务、军人代表大会选举候选人不限于本级代表；
  2. 第 20 条（含第 19 条衔接）：直接选举候选人“选举日的十五日以前 / 七日以前”公历日距双候选解释（含本数 vs 严格早于）与非空分歧见证、超最高差额比例触发协商与预选；间接选举提名酝酿不少于 2 天、预选触发以及第 19 条第 2 款与第 20 条第 2 款在单名额（`seats = 1`）上的跨条算术僵局（对照第 30 条第 2 款另行选举特例）；
  3. 第 22–27 条：选举日必须停止介绍候选人（精确 `Ymd` 边界）、投票站/军人大会/流动票箱及主持主体、无记名投票与秘密写票处及残疾代写、委托投票书面/同意/不超过 3 人上限、四种合法表决意思表示、监票计票核对签字与候选人近亲属回避；
  4. 第 28–31 条：每次选举总票数与每张选票所选人数的精确有效边界、直接选举双过半 vs 间接选举全体代表过半（复用 `CnLaw.VotingThreshold` 精确交叉相乘）、同票再投、另行选举单名额 2 名候选人特例、另行选举县级 `≥ 1/3` vs 间接选举全体过半不对称门槛、选举结果效力确定与宣布。
- **共用计算口径与模型边界**：
  - 比例门槛与差额区间全面复用 `CnLaw.VotingThreshold` 精确交叉相乘，零浮点误差、零整除截断；
  - 公历日期间隔全面采用 `CnLaw.TimePeriod.Ymd.toOrdinal`（先校验日期合法性与时序）；
  - 第 20 条“十五日以前 / 七日以前”的端点包含与否以 `CnLaw.Interpretation.Candidate`（状态 `.unverified`）双候选并列呈现，不擅自隐藏或单方裁定。
-/

namespace CnLaw.Semantics.Constitutional.PlaElection.NominationAndVoting

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.LegalModel CnLaw.TimePeriod
  CnLaw.VotingThreshold CnLaw.Interpretation

/-! ## 第 18、21 条：推荐渠道、十人联名门槛、情况如实提供义务与不限本级代表 -/

/-- 第 18 条第 2 款明列的两类代表候选人推荐渠道。 -/
@[legal_model, legal_non_action] inductive NominationChannel where
  | cpcOrganizationInMilitary
  | jointNominationByTenOrMore
  deriving DecidableEq, Repr

@[legal_model] def art18ChannelsModel : LegalModel (List NominationChannel) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 18, "2"⟩
    "中国共产党在军队中的各级组织，可以推荐代表候选人。选民或者军人代表大会代表，十人以上联名，也可以推荐代表候选人。推荐者应向选举委员会或者军人委员会介绍候选人的情况。接受推荐的代表候选人应当向选举委员会或者军人委员会如实提供个人基本情况。提供的基本情况不实的，选举委员会或者军人委员会应当向选民或者军人代表大会代表通报。").literalModel
    "第 18 条第 2 款明列党在军队中的各级组织推荐以及选民或军人代表大会代表十人以上联名推荐两类渠道，并规定候选人如实提供个人基本情况及不实通报义务。"
    "「十人以上」按立法通例含本数（≥ 10）；不实通报义务与推荐本身有效与否分开记账。"
    [.cpcOrganizationInMilitary, .jointNominationByTenOrMore]
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 18, "1"⟩ "人民解放军选举全国和县级以上地方各级人民代表大会代表，候选人按选区或者选举单位提名产生。",
        .relatedProvision, "第 18 条第 1 款按选区或选举单位提名产生原则。"⟩])

@[legal_model] def art18ChannelsMapping : EnumerationMapping art18ChannelsModel :=
  art18ChannelsModel.mapAtoms
    [("中国共产党在军队中的各级组织", .cpcOrganizationInMilitary),
     ("十人以上联名", .jointNominationByTenOrMore)]

@[legal_model] structure Art18NominationFacts where
  channel : NominationChannel
  jointNominatorCount : Nat
  proposedInDistrictOrUnit : FactStatus
  nominatorIntroducedCandidate : FactStatus
  candidateProfileTruthful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art18Outcome where
  nominationValid : FactStatus
  mustNotifyVotersOfUntruthfulProfile : FactStatus
  deriving DecidableEq, Repr

/-- 第 18 条核验：党组织推荐不设联名人数下限；联名推荐须满足 `≥ 10` 人；候选人基本情况不实时强制触发委员会向选民或代表通报义务。 -/
@[legal_model] def art18EvaluateNomination (f : Art18NominationFacts) : Art18Outcome :=
  let channelGate :=
    match f.channel with
    | .cpcOrganizationInMilitary => .established
    | .jointNominationByTenOrMore => FactStatus.ofBool (decide (10 ≤ f.jointNominatorCount))
  { nominationValid := FactStatus.all [f.proposedInDistrictOrUnit, channelGate, f.nominatorIntroducedCandidate]
    mustNotifyVotersOfUntruthfulProfile := f.candidateProfileTruthful.not }

@[legal_model] def art18Binding : LegalModel (Art18NominationFacts → Art18Outcome) :=
  art18ChannelsModel.withExpected art18EvaluateNomination
    "党组织推荐或十人以上联名推荐并按选区/选举单位提出、介绍情况时提名合规；基本情况确认不实时委员会应当通报选民或代表。"
    "基本情况真实性未决时通报义务保持未定，不静默否定。"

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

theorem art18_joint_nomination_boundary_9_vs_10 (f : Art18NominationFacts) :
    ((art18EvaluateNomination f).nominationValid = .established ↔
      f.proposedInDistrictOrUnit = .established ∧ f.nominatorIntroducedCandidate = .established ∧
      (f.channel = .cpcOrganizationInMilitary ∨ 10 ≤ f.jointNominatorCount)) ∧
    ((art18EvaluateNomination f).nominationValid = .negated ↔
      f.proposedInDistrictOrUnit = .negated ∨ f.nominatorIntroducedCandidate = .negated ∨
      (f.channel = .jointNominationByTenOrMore ∧ f.jointNominatorCount < 10)) ∧
    ((art18EvaluateNomination f).mustNotifyVotersOfUntruthfulProfile = f.candidateProfileTruthful.not) ∧
    (f.proposedInDistrictOrUnit = .established → f.nominatorIntroducedCandidate = .established →
      (art18EvaluateNomination { f with channel := .jointNominationByTenOrMore, jointNominatorCount := 9 }).nominationValid = .negated ∧
      (art18EvaluateNomination { f with channel := .jointNominationByTenOrMore, jointNominatorCount := 10 }).nominationValid = .established) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · rcases f with ⟨ch, cnt, p, i, tr⟩
    cases ch
    · cases p <;> cases i <;> simp [art18EvaluateNomination, FactStatus.all, FactStatus.and]
    · unfold art18EvaluateNomination
      dsimp only
      rw [FactStatus.all_eq_established_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        reduceCtorEq, false_or]
      constructor
      · rintro ⟨hp, hcnt, hi⟩
        refine ⟨hp, hi, ?_⟩
        cases h : decide (10 ≤ cnt)
        · simp [h, FactStatus.ofBool] at hcnt
        · exact of_decide_eq_true h
      · rintro ⟨hp, hi, hcnt⟩
        exact ⟨hp, by simp [hcnt, FactStatus.ofBool], hi⟩
  · rcases f with ⟨ch, cnt, p, i, tr⟩
    cases ch
    · cases p <;> cases i <;> simp [art18EvaluateNomination, FactStatus.all, FactStatus.and]
    · unfold art18EvaluateNomination
      dsimp only
      rw [factStatus_all_eq_negated_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        eq_self, true_and]
      constructor
      · rintro (hp | hcnt | hi)
        · exact Or.inl hp
        · right; right
          cases h : decide (10 ≤ cnt)
          · have hnot : ¬ (10 ≤ cnt) := of_decide_eq_false h; omega
          · simp [h, FactStatus.ofBool] at hcnt
        · exact Or.inr (Or.inl hi)
      · rintro (hp | hi | hcnt)
        · exact Or.inl hp
        · exact Or.inr (Or.inr hi)
        · right; left
          have hnot : ¬ (10 ≤ cnt) := by omega
          simp [hnot, FactStatus.ofBool]
  · intro hp hi
    simp [art18EvaluateNomination, hp, hi, FactStatus.ofBool, FactStatus.all, FactStatus.and]

theorem art18_untruthful_profile_triggers_notification (f : Art18NominationFacts) :
    ((art18EvaluateNomination f).mustNotifyVotersOfUntruthfulProfile = .established ↔
      f.candidateProfileTruthful = .negated) ∧
    ((art18EvaluateNomination f).mustNotifyVotersOfUntruthfulProfile = .negated ↔
      f.candidateProfileTruthful = .established) := by
  cases h : f.candidateProfileTruthful <;> simp [art18EvaluateNomination, h, FactStatus.not]

/-- 第 21 条：军人代表大会选举人大代表时，代表候选人不限于本级军人代表大会代表。 -/
@[legal_model] def art21CandidateEligibleRegardlessOfCongressSeat
    (hasGeneralEligibility isDeputyOfThisCongress : FactStatus) : FactStatus :=
  let _ := isDeputyOfThisCongress
  hasGeneralEligibility

@[legal_model] def art21Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 21, "1"⟩
    "军人代表大会在选举全国和县级以上地方各级人民代表大会代表时，代表候选人不限于本级军人代表大会代表。").literalModel
    "在军人代表大会选举中，是否系本级军人代表大会代表不构成候选人资格限制；具备一般被选举权即可成为候选人。"
    "显式保留 isDeputyOfThisCongress 输入以证成非本级代表亦具候选人资格。"
    art21CandidateEligibleRegardlessOfCongressSeat
    (externalFacts := ["候选人是否具备一般法定被选举权。"])

theorem art21_non_deputy_eligible (elig isDeputy : FactStatus) :
    art21CandidateEligibleRegardlessOfCongressSeat elig isDeputy = elig := rfl

/-! ## 第 20 条（衔接第 19 条）：直接选举 15 日/7 日公布期限双候选读法、间接选举 2 日酝酿期与预选触发 -/

/-- 第 19 条第 2 款差额比例区间（复用 `CnLaw.VotingThreshold.ExcessRatioBand`）：
直接选举多于 `1/3` 至 `1` 倍；军人代表大会选举多于 `1/5` 至 `1/2`。 -/
@[legal_model] def art19DirectExcessBand : ExcessRatioBand := ⟨1, 3, 1, 1⟩

@[legal_model] def art19IndirectExcessBand : ExcessRatioBand := ⟨1, 5, 1, 2⟩

@[legal_model] def art19BandsBinding : LegalModel (ExcessRatioBand × ExcessRatioBand) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 19, "2"⟩
    "由选民直接选举的，代表候选人的人数应多于应选代表名额三分之一至一倍；由军人代表大会选举的，代表候选人的人数应多于应选代表名额五分之一至二分之一。").literalModel
    "以精确有理区间刻画第 19 条第 2 款两类法定差额比例（`excess = candidates - seats`）。"
    "与第 20 条预选触发和第 30 条第 2 款另行选举单名额特例直接联动。"
    (art19DirectExcessBand, art19IndirectExcessBand)
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 19, "1"⟩
        "人民解放军选举全国和县级以上地方各级人民代表大会代表实行差额选举，代表候选人的人数应多于应选代表的名额。",
        .relatedProvision, "第 19 条第 1 款差额选举一般原则。"⟩])

/-- 第 20 条第 1 款直接选举候选人公布期限与预选核验输入。 -/
@[legal_model] structure DirectNoticeCase where
  electionDay : Ymd
  prelimPublishDay : Ymd
  formalPublishDay : Ymd
  seats : Nat
  nominatedCandidates : Nat
  consensusFormed : FactStatus
  deriving DecidableEq, Repr

/-- 第 20 条第 1 款直接选举期限与预选阶段判定结果。 -/
@[legal_model] structure DirectNoticeOutcome where
  prelimDeadlineMet : Option Bool
  formalDeadlineMet : Option Bool
  exceedsMaxDirectRatio : Bool
  requiresPrimaryElection : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "计算两个合法公历日期之间的非负日距（先校验日期有效且不倒置）"]
private def calendarGapDays? (earlier later : Ymd) : Option Nat :=
  if !earlier.valid || !later.valid || !earlier.le later then none
  else some (later.toOrdinal - earlier.toOrdinal)

/-- 第 20 条第 1 款候选读法 A（含本数读法，`gap ≥ 15` 且 `gap ≥ 7`）：
将“在选举日的十五日以前 / 七日以前公布”理解为公布日至选举日公历间隔不少于 15 日 / 7 日（含第 15 日、第 7 日当天）。 -/
@[legal_model] def art20DirectEvalInclusive (c : DirectNoticeCase) : DirectNoticeOutcome :=
  let prelimOk := (calendarGapDays? c.prelimPublishDay c.electionDay).map (fun g => decide (15 ≤ g))
  let formalOk := (calendarGapDays? c.formalPublishDay c.electionDay).map (fun g => decide (7 ≤ g))
  let exceeds := decide (0 < c.seats ∧ 2 * c.seats < c.nominatedCandidates)
  let primaryReq :=
    if !exceeds then .negated
    else c.consensusFormed.not
  { prelimDeadlineMet := prelimOk
    formalDeadlineMet := formalOk
    exceedsMaxDirectRatio := exceeds
    requiresPrimaryElection := primaryReq }

/-- 第 20 条第 1 款候选读法 B（严格早于读法，`gap > 15` 且 `gap > 7`）：
将“在选举日的十五日以前 / 七日以前公布”理解为公布日须严格早于选举日前第 15 日 / 第 7 日（不含端点当日，即间隔 `≥ 16` / `≥ 8` 日）。 -/
@[legal_model] def art20DirectEvalStrict (c : DirectNoticeCase) : DirectNoticeOutcome :=
  let prelimOk := (calendarGapDays? c.prelimPublishDay c.electionDay).map (fun g => decide (15 < g))
  let formalOk := (calendarGapDays? c.formalPublishDay c.electionDay).map (fun g => decide (7 < g))
  let exceeds := decide (0 < c.seats ∧ 2 * c.seats < c.nominatedCandidates)
  let primaryReq :=
    if !exceeds then .negated
    else c.consensusFormed.not
  { prelimDeadlineMet := prelimOk
    formalDeadlineMet := formalOk
    exceedsMaxDirectRatio := exceeds
    requiresPrimaryElection := primaryReq }

@[legal_model] def art20p1InclusiveBinding : LegalModel (DirectNoticeCase → DirectNoticeOutcome) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 20, "1"⟩
    "由选民直接选举的，代表候选人由选举委员会或者军人委员会汇总后，将代表候选人名单以及代表候选人的基本情况在选举日的十五日以前公布，并交各该选区的选民反复讨论、协商，确定正式代表候选人名单。如果所提代表候选人的人数超过本办法第十九条规定的最高差额比例，由选举委员会或者军人委员会交各该选区的选民讨论、协商，根据较多数选民的意见，确定正式代表候选人名单；对正式代表候选人不能形成较为一致意见的，进行预选，根据预选时得票多少的顺序，确定正式代表候选人名单。正式代表候选人名单以及代表候选人的基本情况应当在选举日的七日以前公布。").literalModel
    "按含本数读法，“选举日的十五日以前 / 七日以前”对应公历日距 `≥ 15` 日 / `≥ 7` 日；提名超最高差额（`candidates > 2 * seats`）且协商不能形成较一致意见时须进行预选。"
    "与严格早于读法并列作为 `.unverified` 候选解释呈交法学复核，不单方裁定“以前”是否含端点日。"
    art20DirectEvalInclusive
    (supporting := [art19BandsBinding.asRelatedSupport "第 19 条第 2 款直接选举最高差额比例（多于应选名额 1 倍，即总候选人不超过 2 * seats）。"])
    (assumptions := ["公布日与选举日均须为合法公历 Ymd 日期且不倒置，否则期限判定 fail-closed 返回 none。"])

@[legal_model] def art20p1StrictBinding : LegalModel (DirectNoticeCase → DirectNoticeOutcome) :=
  art20p1InclusiveBinding.withExpected art20DirectEvalStrict
    "按严格早于读法，“选举日的十五日以前 / 七日以前”要求公历日距严格大于 15 日 / 7 日（不含端点当日）。"
    "与含本数读法在日距恰好等于 15 日或 7 日处产生显性分歧，留待法学复核定性。"

/-- 第 20 条第 1 款初步公布期限（选举日的十五日以前）的两条 `.unverified` 候选解释（供 `DisagreeOn` 跨解释分歧核验）。 -/
@[legal_model] def art20PrelimDeadlineCandidateInclusive : Candidate DirectNoticeCase :=
  { id := "pla_election_art20_prelim_inclusive"
    provisionId := "cn_02_029:art20p1"
    methods := [.literal, .systematic]
    basis := { kind := .statutoryText, sourceTitle := "中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法", effectiveDate := some 20210430, scopeNote := "初步名单含端点日读法：日距 ≥ 15" }
    status := .unverified
    applies := fun c => c.electionDay.valid = true ∧ c.prelimPublishDay.valid = true ∧ c.prelimPublishDay.le c.electionDay = true
    holds := fun c => (art20DirectEvalInclusive c).prelimDeadlineMet = some true }

@[legal_model] def art20PrelimDeadlineCandidateStrict : Candidate DirectNoticeCase :=
  { id := "pla_election_art20_prelim_strict"
    provisionId := "cn_02_029:art20p1"
    methods := [.literal]
    basis := { kind := .statutoryText, sourceTitle := "中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法", effectiveDate := some 20210430, scopeNote := "初步名单严格早于读法：日距 > 15" }
    status := .unverified
    applies := fun c => c.electionDay.valid = true ∧ c.prelimPublishDay.valid = true ∧ c.prelimPublishDay.le c.electionDay = true
    holds := fun c => (art20DirectEvalStrict c).prelimDeadlineMet = some true }

/-- 第 20 条第 1 款正式公布期限（选举日的七日以前）的两条 `.unverified` 候选解释（供 `DisagreeOn` 跨解释分歧核验）。 -/
@[legal_model] def art20FormalDeadlineCandidateInclusive : Candidate DirectNoticeCase :=
  { id := "pla_election_art20_formal_inclusive"
    provisionId := "cn_02_029:art20p1"
    methods := [.literal, .systematic]
    basis := { kind := .statutoryText, sourceTitle := "中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法", effectiveDate := some 20210430, scopeNote := "正式名单含端点日读法：日距 ≥ 7" }
    status := .unverified
    applies := fun c => c.electionDay.valid = true ∧ c.formalPublishDay.valid = true ∧ c.formalPublishDay.le c.electionDay = true
    holds := fun c => (art20DirectEvalInclusive c).formalDeadlineMet = some true }

@[legal_model] def art20FormalDeadlineCandidateStrict : Candidate DirectNoticeCase :=
  { id := "pla_election_art20_formal_strict"
    provisionId := "cn_02_029:art20p1"
    methods := [.literal]
    basis := { kind := .statutoryText, sourceTitle := "中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法", effectiveDate := some 20210430, scopeNote := "正式名单严格早于读法：日距 > 7" }
    status := .unverified
    applies := fun c => c.electionDay.valid = true ∧ c.formalPublishDay.valid = true ∧ c.formalPublishDay.le c.electionDay = true
    holds := fun c => (art20DirectEvalStrict c).formalDeadlineMet = some true }

@[legal_model] def art20CandidatesBinding :
    LegalModel ((Candidate DirectNoticeCase × Candidate DirectNoticeCase) ×
      (Candidate DirectNoticeCase × Candidate DirectNoticeCase)) :=
  art20p1InclusiveBinding.withExpected
    ((art20PrelimDeadlineCandidateInclusive, art20PrelimDeadlineCandidateStrict),
     (art20FormalDeadlineCandidateInclusive, art20FormalDeadlineCandidateStrict))
    "第 20 条第 1 款初步名单“选举日的十五日以前”与正式名单“选举日的七日以前”各自对应的含本数与严格早于并列候选解释登记。"
    "四项候选均保持 unverified 未核验状态，不单方选定端点口径或断言已存在规范空白，留待取得军队适用文件或有权解释后核定。"

/-- 第 20 条第 1 款初步名单与正式名单双对象并列候选一致性与非空分歧定理：
1. 四项候选均保持 `.unverified` 状态，且各自的 `holds` 与 `prelimDeadlineMet` / `formalDeadlineMet` 严格对应；
2. 正式名单于前恰好第 7 日（2026-05-09）公布而初步名单于前第 16 日（2026-04-30）公布时，正式候选严格分歧（`DisagreeOn`）；
3. 初步名单于前恰好第 15 日（2026-05-01）公布而正式名单于前第 8 日（2026-05-08）公布时，初步候选严格分歧（`DisagreeOn`），且正式两候选均为真；
4. 保持正式名单提前 8 日不变、仅将初步名单日距改为 16 日（2026-04-30）时，初步两候选均为真，分歧消除。 -/
theorem art20_deadline_candidates_disagree_at_exact_boundary (c : DirectNoticeCase) :
    art20PrelimDeadlineCandidateInclusive.status = .unverified ∧
    art20PrelimDeadlineCandidateStrict.status = .unverified ∧
    art20FormalDeadlineCandidateInclusive.status = .unverified ∧
    art20FormalDeadlineCandidateStrict.status = .unverified ∧
    (art20PrelimDeadlineCandidateInclusive.holds c ↔ (art20DirectEvalInclusive c).prelimDeadlineMet = some true) ∧
    (art20PrelimDeadlineCandidateStrict.holds c ↔ (art20DirectEvalStrict c).prelimDeadlineMet = some true) ∧
    (art20FormalDeadlineCandidateInclusive.holds c ↔ (art20DirectEvalInclusive c).formalDeadlineMet = some true) ∧
    (art20FormalDeadlineCandidateStrict.holds c ↔ (art20DirectEvalStrict c).formalDeadlineMet = some true) ∧
    DisagreeOn
      (fun x => x.electionDay.valid = true ∧ x.formalPublishDay.valid = true ∧ x.formalPublishDay.le x.electionDay = true)
      art20FormalDeadlineCandidateInclusive.holds
      art20FormalDeadlineCandidateStrict.holds ∧
    DisagreeOn
      (fun x => x.electionDay.valid = true ∧ x.prelimPublishDay.valid = true ∧ x.prelimPublishDay.le x.electionDay = true)
      art20PrelimDeadlineCandidateInclusive.holds
      art20PrelimDeadlineCandidateStrict.holds ∧
    (let c15 : DirectNoticeCase := ⟨⟨2026, 5, 16⟩, ⟨2026, 5, 1⟩, ⟨2026, 5, 8⟩, 2, 3, .established⟩
     let c16 : DirectNoticeCase := ⟨⟨2026, 5, 16⟩, ⟨2026, 4, 30⟩, ⟨2026, 5, 8⟩, 2, 3, .established⟩
     art20PrelimDeadlineCandidateInclusive.holds c15 ∧
     ¬ art20PrelimDeadlineCandidateStrict.holds c15 ∧
     art20FormalDeadlineCandidateInclusive.holds c15 ∧
     art20FormalDeadlineCandidateStrict.holds c15 ∧
     art20PrelimDeadlineCandidateInclusive.holds c16 ∧
     art20PrelimDeadlineCandidateStrict.holds c16) := by
  refine ⟨rfl, rfl, rfl, rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨2026, 5, 16⟩, ⟨2026, 4, 30⟩, ⟨2026, 5, 9⟩, 2, 3, .established⟩, by decide, ?_⟩
    left
    exact ⟨by simp only [art20FormalDeadlineCandidateInclusive]; decide,
           by simp only [art20FormalDeadlineCandidateStrict]; decide⟩
  · refine ⟨⟨⟨2026, 5, 16⟩, ⟨2026, 5, 1⟩, ⟨2026, 5, 8⟩, 2, 3, .established⟩, by decide, ?_⟩
    left
    exact ⟨by simp only [art20PrelimDeadlineCandidateInclusive]; decide,
           by simp only [art20PrelimDeadlineCandidateStrict]; decide⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [art20PrelimDeadlineCandidateInclusive]; decide
    · simp only [art20PrelimDeadlineCandidateStrict]; decide
    · simp only [art20FormalDeadlineCandidateInclusive]; decide
    · simp only [art20FormalDeadlineCandidateStrict]; decide
    · simp only [art20PrelimDeadlineCandidateInclusive]; decide
    · simp only [art20PrelimDeadlineCandidateStrict]; decide

/-- 第 20 条第 1 款全称全四分量刻画与精确分歧域定理：
对任意 `c : DirectNoticeCase`，完整锁定含端点与严格早于两读法的全部四项输出字段（非法或倒置日期返 `none`、
有效有序日期精确比较 15 日/7 日、超差额标志 `0 < seats ∧ 2 * seats < nominatedCandidates`、预选需求三值保真），
并证成两读法在正式/初步名单上分歧当且仅当公历日距恰好等于 7 日 / 15 日。 -/
theorem art20_deadline_candidates_exact_disagreement_iff (c : DirectNoticeCase) :
    ((art20DirectEvalInclusive c).prelimDeadlineMet =
      if c.prelimPublishDay.valid = true ∧ c.electionDay.valid = true ∧ c.prelimPublishDay.le c.electionDay = true
      then some (decide (15 ≤ c.electionDay.toOrdinal - c.prelimPublishDay.toOrdinal)) else none) ∧
    ((art20DirectEvalStrict c).prelimDeadlineMet =
      if c.prelimPublishDay.valid = true ∧ c.electionDay.valid = true ∧ c.prelimPublishDay.le c.electionDay = true
      then some (decide (15 < c.electionDay.toOrdinal - c.prelimPublishDay.toOrdinal)) else none) ∧
    ((art20DirectEvalInclusive c).formalDeadlineMet =
      if c.formalPublishDay.valid = true ∧ c.electionDay.valid = true ∧ c.formalPublishDay.le c.electionDay = true
      then some (decide (7 ≤ c.electionDay.toOrdinal - c.formalPublishDay.toOrdinal)) else none) ∧
    ((art20DirectEvalStrict c).formalDeadlineMet =
      if c.formalPublishDay.valid = true ∧ c.electionDay.valid = true ∧ c.formalPublishDay.le c.electionDay = true
      then some (decide (7 < c.electionDay.toOrdinal - c.formalPublishDay.toOrdinal)) else none) ∧
    ((art20DirectEvalInclusive c).exceedsMaxDirectRatio =
      decide (0 < c.seats ∧ 2 * c.seats < c.nominatedCandidates)) ∧
    ((art20DirectEvalStrict c).exceedsMaxDirectRatio =
      (art20DirectEvalInclusive c).exceedsMaxDirectRatio) ∧
    ((art20DirectEvalInclusive c).requiresPrimaryElection =
      if 0 < c.seats ∧ 2 * c.seats < c.nominatedCandidates then c.consensusFormed.not else .negated) ∧
    ((art20DirectEvalStrict c).requiresPrimaryElection =
      (art20DirectEvalInclusive c).requiresPrimaryElection) ∧
    (c.electionDay.valid = true → c.formalPublishDay.valid = true → c.formalPublishDay.le c.electionDay = true →
      ((art20DirectEvalInclusive c).formalDeadlineMet ≠ (art20DirectEvalStrict c).formalDeadlineMet ↔
        c.electionDay.toOrdinal - c.formalPublishDay.toOrdinal = 7)) ∧
    (c.electionDay.valid = true → c.prelimPublishDay.valid = true → c.prelimPublishDay.le c.electionDay = true →
      ((art20DirectEvalInclusive c).prelimDeadlineMet ≠ (art20DirectEvalStrict c).prelimDeadlineMet ↔
        c.electionDay.toOrdinal - c.prelimPublishDay.toOrdinal = 15)) := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · unfold art20DirectEvalInclusive calendarGapDays?
    cases hp : c.prelimPublishDay.valid <;> cases he : c.electionDay.valid <;>
      cases hle : c.prelimPublishDay.le c.electionDay <;> simp
  · unfold art20DirectEvalStrict calendarGapDays?
    cases hp : c.prelimPublishDay.valid <;> cases he : c.electionDay.valid <;>
      cases hle : c.prelimPublishDay.le c.electionDay <;> simp
  · unfold art20DirectEvalInclusive calendarGapDays?
    cases hf : c.formalPublishDay.valid <;> cases he : c.electionDay.valid <;>
      cases hle : c.formalPublishDay.le c.electionDay <;> simp
  · unfold art20DirectEvalStrict calendarGapDays?
    cases hf : c.formalPublishDay.valid <;> cases he : c.electionDay.valid <;>
      cases hle : c.formalPublishDay.le c.electionDay <;> simp
  · unfold art20DirectEvalInclusive
    dsimp only
    by_cases h : 0 < c.seats ∧ 2 * c.seats < c.nominatedCandidates <;> simp [h]
  · intro he hfv hfle
    simp only [art20DirectEvalInclusive, art20DirectEvalStrict, calendarGapDays?,
      he, hfv, hfle, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Option.map_some, ne_eq, Option.some.injEq]
    constructor
    · intro hne
      by_cases h7 : c.electionDay.toOrdinal - c.formalPublishDay.toOrdinal = 7
      · exact h7
      · exfalso; apply hne
        by_cases hlt : 7 < c.electionDay.toOrdinal - c.formalPublishDay.toOrdinal
        · have hle : 7 ≤ c.electionDay.toOrdinal - c.formalPublishDay.toOrdinal := by omega
          simp [hlt, hle]
        · have hnotle : ¬ (7 ≤ c.electionDay.toOrdinal - c.formalPublishDay.toOrdinal) := by omega
          simp [hlt, hnotle]
    · intro h7; simp [h7]
  · intro he hpv hple
    simp only [art20DirectEvalInclusive, art20DirectEvalStrict, calendarGapDays?,
      he, hpv, hple, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Option.map_some, ne_eq, Option.some.injEq]
    constructor
    · intro hne
      by_cases h15 : c.electionDay.toOrdinal - c.prelimPublishDay.toOrdinal = 15
      · exact h15
      · exfalso; apply hne
        by_cases hlt : 15 < c.electionDay.toOrdinal - c.prelimPublishDay.toOrdinal
        · have hle : 15 ≤ c.electionDay.toOrdinal - c.prelimPublishDay.toOrdinal := by omega
          simp [hlt, hle]
        · have hnotle : ¬ (15 ≤ c.electionDay.toOrdinal - c.prelimPublishDay.toOrdinal) := by omega
          simp [hlt, hnotle]
    · intro h15; simp [h15]

/-- 第 20 条第 2 款：团级以上单位军人代表大会间接选举提名酝酿不少于两天、差额比例直接投票或超比例预选。 -/
@[legal_model, legal_non_action] inductive IndirectVoteStage where
  | directBallot
  | primaryElectionRequired
  | insufficientOrUnsolvableRatio
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于刻画未达到第 19 条第 2 款最低差额比例或单名额无自然数解时的 fail-closed 状态"]
  IndirectVoteStage.insufficientOrUnsolvableRatio

@[legal_model] def art20IndirectStagesModel : LegalModel (List IndirectVoteStage) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 20, "2"⟩
    "团级以上单位的军人代表大会在选举人民代表大会代表时，提名、酝酿代表候选人的时间不得少于两天。各该级选举委员会将依法提出的代表候选人名单以及代表候选人的基本情况印发军人代表大会全体代表酝酿、讨论。如果所提代表候选人的人数符合本办法第十九条规定的差额比例，直接进行投票选举。如果所提代表候选人的人数超过本办法第十九条规定的最高差额比例，进行预选，根据预选时得票多少的顺序，按照本级军人代表大会确定的具体差额比例，确定正式代表候选人名单，进行投票选举。").literalModel
    "第 20 条第 2 款规定间接选举提名酝酿不得少于两天；候选人数符合第 19 条差额比例时直接投票选举，超过最高差额比例时进行预选。"
    "不隐藏当 `seats = 1` 时第 19 条第 2 款 `[1/5, 1/2]` 在自然数域无解导致直接投票分支永不可达的结构张力。"
    [.directBallot, .primaryElectionRequired]

@[legal_model] def art20IndirectStagesMapping : EnumerationMapping art20IndirectStagesModel :=
  art20IndirectStagesModel.mapAtoms
    [("直接进行投票选举", .directBallot), ("进行预选", .primaryElectionRequired)]

@[legal_model] structure IndirectNominationFacts where
  deliberationDays : Nat
  seats : Nat
  nominatedCandidates : Nat
  deriving DecidableEq, Repr

@[legal_model] def art20IndirectStage (f : IndirectNominationFacts) : Option IndirectVoteStage :=
  if f.deliberationDays < 2 || f.seats = 0 then none
  else if 3 * f.seats < 2 * f.nominatedCandidates then
    some .primaryElectionRequired
  else if f.seats ≤ f.nominatedCandidates &&
      decide (6 * f.seats ≤ 5 * f.nominatedCandidates ∧ 2 * f.nominatedCandidates ≤ 3 * f.seats) then
    some .directBallot
  else
    some .insufficientOrUnsolvableRatio

@[legal_model] def art20p2Binding : LegalModel (IndirectNominationFacts → Option IndirectVoteStage) :=
  art20IndirectStagesModel.withExpected art20IndirectStage
    "提名酝酿少于 2 天或应选名额为 0 时 fail-closed 返回 none；超过最高差额（`2 * candidates > 3 * seats`）进入预选；符合 `[1/5, 1/2]` 差额比例时直接投票；低于最低比例或无解时返回 `insufficientOrUnsolvableRatio`。"
    "当 `seats = 1` 时，任何自然数候选人数均无法落入第 20 条第 2 款直接投票分支。"

/-- 第 19 条第 2 款与第 20 条第 2 款跨条反隐藏定理：军人代表大会换届选举应选 1 名代表时，
不存在任何自然数候选人数可满足第 19 条第 2 款差额比例从而进入第 20 条第 2 款“直接进行投票选举”分支。 -/
theorem art20_indirect_one_seat_never_direct_ballot (days cand : Nat) :
    art20IndirectStage ⟨days, 1, cand⟩ ≠ some .directBallot := by
  have hunsat := excess_unsat_when_upper_below_one art19IndirectExcessBand 1 (by decide) (by decide) (by decide)
  unfold art20IndirectStage
  split
  · simp
  · split
    · simp
    · split
      · rename_i _ _ hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hex : art19IndirectExcessBand.satisfiedBy 1 (cand - 1) := by
          unfold ExcessRatioBand.satisfiedBy art19IndirectExcessBand
          omega
        exact absurd hex (hunsat (cand - 1))
      · simp

theorem art20_deliberation_days_boundary (f : IndirectNominationFacts) :
    (art20IndirectStage f = none ↔ f.deliberationDays < 2 ∨ f.seats = 0) ∧
    (art20IndirectStage f = some .primaryElectionRequired ↔
      2 ≤ f.deliberationDays ∧ 0 < f.seats ∧ 3 * f.seats < 2 * f.nominatedCandidates) ∧
    (art20IndirectStage f = some .directBallot ↔
      2 ≤ f.deliberationDays ∧ 0 < f.seats ∧ f.seats ≤ f.nominatedCandidates ∧
      6 * f.seats ≤ 5 * f.nominatedCandidates ∧ 2 * f.nominatedCandidates ≤ 3 * f.seats) ∧
    (art20IndirectStage f = some .insufficientOrUnsolvableRatio ↔
      2 ≤ f.deliberationDays ∧ 0 < f.seats ∧ 2 * f.nominatedCandidates ≤ 3 * f.seats ∧
      5 * f.nominatedCandidates < 6 * f.seats) := by
  unfold art20IndirectStage
  by_cases hbad : f.deliberationDays < 2 ∨ f.seats = 0
  · have hb : (decide (f.deliberationDays < 2) || decide (f.seats = 0)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad
    simp only [hb, ↓reduceIte, true_iff, reduceCtorEq, false_iff, not_and]
    refine ⟨hbad, ?_, ?_, ?_⟩ <;> omega
  · have hb : (decide (f.deliberationDays < 2) || decide (f.seats = 0)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hhi : 3 * f.seats < 2 * f.nominatedCandidates
    · simp only [ite_eq_left hhi, Option.some.injEq, eq_self, reduceCtorEq, false_iff, true_iff]
      refine ⟨hbad, ⟨by omega, by omega, hhi⟩, by rintro ⟨_, _, _, _, _⟩; omega,
        by rintro ⟨_, _, _, _⟩; omega⟩
    · simp only [ite_eq_right hhi]
      by_cases hok : f.seats ≤ f.nominatedCandidates ∧
          6 * f.seats ≤ 5 * f.nominatedCandidates ∧ 2 * f.nominatedCandidates ≤ 3 * f.seats
      · have hokb : (decide (f.seats ≤ f.nominatedCandidates) &&
            decide (6 * f.seats ≤ 5 * f.nominatedCandidates ∧ 2 * f.nominatedCandidates ≤ 3 * f.seats)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hok.1, hok.2⟩
        simp only [hokb, ↓reduceIte, Option.some.injEq, eq_self, reduceCtorEq, false_iff, true_iff]
        refine ⟨hbad, by rintro ⟨_, _, _⟩; omega, ⟨by omega, by omega, hok.1, hok.2.1, hok.2.2⟩,
          by rintro ⟨_, _, _, _⟩; omega⟩
      · have hokb : (decide (f.seats ≤ f.nominatedCandidates) &&
            decide (6 * f.seats ≤ 5 * f.nominatedCandidates ∧ 2 * f.nominatedCandidates ≤ 3 * f.seats)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [hokb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, eq_self, reduceCtorEq, false_iff, true_iff]
        refine ⟨hbad, by rintro ⟨_, _, _⟩; omega, fun h => hok ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
          ⟨by omega, by omega, by omega,
            Classical.byContradiction fun hle => hok ⟨by omega, by omega, by omega⟩⟩⟩

/-! ## 第 22–27 条：停止介绍边界、投票方式、无记名与委托上限、表决选项及监票回避 -/

/-- 第 22 条：选举日必须停止对代表候选人的介绍（精确公历 `Ymd` 边界；选举日之后返回 `some false` 系限定于本次选前介绍程序窗口之内）。 -/
@[legal_model] def art22IntroductionAllowed (activityDate electionDate : Ymd) : Option Bool :=
  if !activityDate.valid || !electionDate.valid then none
  else if activityDate == electionDate then some false
  else some (activityDate.lt electionDate)

/-- 第 22 条第 2 款直接选举选民要求组织代表候选人与选民见面的输入。 -/
@[legal_model] structure Art22MeetVotersFacts where
  isDirectElection : FactStatus
  votersRequestedMeeting : FactStatus
  activityDate : Ymd
  electionDate : Ymd
  deriving DecidableEq, Repr

/-- 第 22 条第 2 款：直接选举中，在选举日前合法公历日内，选民提出见面要求时触发选举委员会或军人委员会组织代表候选人与选民见面的义务；
未提出要求或非直接选举时不据此触发；选举日当日（及选前窗口结束后）因必须停止介绍而不允许组织；非法日期 fail-closed 返回 `none`。 -/
@[legal_model] def art22MeetVotersDutyTriggered (f : Art22MeetVotersFacts) : Option FactStatus :=
  match art22IntroductionAllowed f.activityDate f.electionDate with
  | none => none
  | some false => some .negated
  | some true => some (FactStatus.and f.isDirectElection f.votersRequestedMeeting)

@[legal_model] def art22Binding :
    LegalModel ((Ymd → Ymd → Option Bool) × (Art22MeetVotersFacts → Option FactStatus)) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 22, "2"⟩
    "推荐代表候选人的组织或者个人可以在选民小组或者军人代表大会小组会议上介绍所推荐的代表候选人的情况。直接选举时，选举委员会或者军人委员会根据选民的要求，应当组织代表候选人与选民见面，由代表候选人介绍本人的情况，回答选民的问题。但是，在选举日必须停止对代表候选人的介绍。").literalModel
    "第一分量判定选举日前合法公历日可开展候选人介绍、选举日当日（及本次选前窗口之后）必须停止；第二分量判定直接选举中在选举日前合法日期内，选民提出见面要求触发委员会组织见面义务，未提出要求则不据此触发。"
    "选举委员会或军人委员会负有介绍候选人情况的一般义务（第 22 条第 1 款）；选后返回 false 属本次选举介绍窗口的程序范围假设。"
    (art22IntroductionAllowed, art22MeetVotersDutyTriggered)
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 22, "1"⟩ "选举委员会或者军人委员会应当介绍代表候选人的情况。",
        .relatedProvision, "第 22 条第 1 款委员会介绍义务。"⟩])

theorem art22_must_stop_on_election_day (a e : Ymd) (f : Art22MeetVotersFacts) :
    (art22IntroductionAllowed a e = none ↔ a.valid = false ∨ e.valid = false) ∧
    (art22IntroductionAllowed a e = some true ↔ a.valid = true ∧ e.valid = true ∧ a.lt e = true) ∧
    (e.valid = true → art22IntroductionAllowed e e = some false) ∧
    (art22MeetVotersDutyTriggered f = none ↔ f.activityDate.valid = false ∨ f.electionDate.valid = false) ∧
    (art22MeetVotersDutyTriggered f = some .established ↔
      f.activityDate.valid = true ∧ f.electionDate.valid = true ∧ f.activityDate.lt f.electionDate = true ∧
      f.isDirectElection = .established ∧ f.votersRequestedMeeting = .established) ∧
    (art22MeetVotersDutyTriggered f = some .negated ↔
      f.activityDate.valid = true ∧ f.electionDate.valid = true ∧
      (f.activityDate.lt f.electionDate = false ∨
        f.isDirectElection = .negated ∨ f.votersRequestedMeeting = .negated)) ∧
    art22MeetVotersDutyTriggered ⟨.established, .established, ⟨2026, 5, 15⟩, ⟨2026, 5, 16⟩⟩ = some .established ∧
    art22MeetVotersDutyTriggered ⟨.established, .negated, ⟨2026, 5, 15⟩, ⟨2026, 5, 16⟩⟩ = some .negated ∧
    art22MeetVotersDutyTriggered ⟨.established, .established, ⟨2026, 5, 16⟩, ⟨2026, 5, 16⟩⟩ = some .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · unfold art22IntroductionAllowed
    cases ha : a.valid <;> cases he : e.valid <;> simp
    split <;> simp
  · unfold art22IntroductionAllowed
    cases ha : a.valid <;> cases he : e.valid <;> simp
    by_cases heq : a = e
    · subst heq; simp [Ymd.lt]
    · simp [heq]
  · intro he; unfold art22IntroductionAllowed; simp [he]
  · rcases f with ⟨dir, req, act, elec⟩
    unfold art22MeetVotersDutyTriggered art22IntroductionAllowed
    cases ha : act.valid <;> cases he : elec.valid <;> simp
    by_cases heq : act = elec
    · simp [heq]
    · cases hlt : act.lt elec <;> simp [heq]
  · rcases f with ⟨dir, req, act, elec⟩
    unfold art22MeetVotersDutyTriggered art22IntroductionAllowed
    cases ha : act.valid <;> cases he : elec.valid <;> simp
    by_cases heq : act = elec
    · subst heq; simp [Ymd.lt]
    · cases hlt : act.lt elec
      · simp [heq]
      · simp only [heq, ↓reduceIte, Option.some.injEq, true_and]
        cases dir <;> cases req <;> decide
  · rcases f with ⟨dir, req, act, elec⟩
    unfold art22MeetVotersDutyTriggered art22IntroductionAllowed
    cases ha : act.valid <;> cases he : elec.valid <;> simp
    by_cases heq : act = elec
    · subst heq; simp [Ymd.lt]
    · cases hlt : act.lt elec
      · simp [heq]
      · simp only [heq, ↓reduceIte, Bool.true_eq_false, false_or, Option.some.injEq]
        cases dir <;> cases req <;> decide

/-- 第 23 条明列的直接选举三种投票形式。 -/
@[legal_model, legal_non_action] inductive DirectVotingVenue where
  | servicemensAssembly
  | pollingStation
  | mobileBallotBox
  deriving DecidableEq, Repr

@[legal_model] def art23VenuesModel : LegalModel (List DirectVotingVenue) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 23, "1"⟩
    "直接选举时，各选区应当召开军人大会进行选举，或者按照方便选民投票的原则设立投票站进行选举。驻地分散或者行动不便的选民，可以在流动票箱投票。投票选举由军人委员会或者选举委员会主持。").literalModel
    "直接选举可采用召开军人大会、设立投票站，以及针对驻地分散或行动不便选民使用流动票箱三种形式；直接选举由军人委员会或选举委员会主持，军人代表大会投票选举仅由选举委员会主持。"
    "流动票箱须具备驻地分散或者行动不便法定前提。"
    [.servicemensAssembly, .pollingStation, .mobileBallotBox]
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 23, "2"⟩ "军人代表大会的投票选举，由选举委员会主持。",
        .relatedProvision, "第 23 条第 2 款间接选举由选举委员会主持。"⟩])

@[legal_model] def art23VenuesMapping : EnumerationMapping art23VenuesModel :=
  art23VenuesModel.mapAtoms
    [("军人大会", .servicemensAssembly), ("投票站", .pollingStation), ("流动票箱", .mobileBallotBox)]

@[legal_model] def art23VenuePermitted (venue : DirectVotingVenue)
    (dispersedOrMobilityImpaired : FactStatus) : FactStatus :=
  match venue with
  | .servicemensAssembly | .pollingStation => .established
  | .mobileBallotBox => dispersedOrMobilityImpaired

@[legal_model] def art23VenueBinding : LegalModel (DirectVotingVenue → FactStatus → FactStatus) :=
  art23VenuesModel.withExpected art23VenuePermitted
    "军人大会与投票站直接可用；流动票箱须核定选民驻地分散或行动不便。"
    "不替代主持人资格校验（军人代表大会投票选举须由选举委员会主持）。"

theorem art23_mobile_box_requires_statutory_condition (v : DirectVotingVenue) (c : FactStatus) :
    art23VenuePermitted .mobileBallotBox c = c ∧
    art23VenuePermitted .pollingStation c = .established ∧
    art23VenuePermitted .servicemensAssembly c = .established ∧
    (art23VenuePermitted v c = .established ↔ v ≠ .mobileBallotBox ∨ c = .established) ∧
    (art23VenuePermitted v c = .negated ↔ v = .mobileBallotBox ∧ c = .negated) := by
  cases v <;> cases c <;> decide

/-- 第 24 条：无记名投票、秘密写票处与因残疾等原因委托信任人代写（全部事实前提均采用三值 `FactStatus`）。 -/
@[legal_model] structure Art24BallotPrivacyFacts where
  secretBallotUsed : FactStatus
  secretBoothProvided : FactStatus
  usesProxyWriter : FactStatus
  unableToWriteDueToDisabilityEtc : FactStatus
  trustedPersonChosenByVoter : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24BallotPrivacyCompliant (f : Art24BallotPrivacyFacts) : FactStatus :=
  let proxyGate :=
    FactStatus.or f.usesProxyWriter.not
      (FactStatus.and f.unableToWriteDueToDisabilityEtc f.trustedPersonChosenByVoter)
  FactStatus.all [f.secretBallotUsed, f.secretBoothProvided, proxyGate]

@[legal_model] def art24Binding : LegalModel (Art24BallotPrivacyFacts → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 24, "1"⟩ "人民解放军选举全国和县级以上地方各级人民代表大会代表，一律采用无记名投票的方法。选举时应当设有秘密写票处。").literalModel
    "选举一律采用无记名投票并设秘密写票处；采用代写选票时须满足选民因残疾等原因不能写选票且委托其信任的人代写；是否代写未决时不塌缩为否定。"
    "无记名投票与秘密写票处均为强制性程序要件。"
    art24BallotPrivacyCompliant
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 24, "2"⟩ "选民因残疾等原因不能写选票，可以委托他信任的人代写。",
        .relatedProvision, "第 24 条第 2 款因残疾等原因委托信任人代写规则。"⟩])

theorem art24_proxy_writing_requires_inability_and_trust (f : Art24BallotPrivacyFacts) :
    (art24BallotPrivacyCompliant f = .established ↔
      f.secretBallotUsed = .established ∧ f.secretBoothProvided = .established ∧
      (f.usesProxyWriter = .negated ∨
        (f.unableToWriteDueToDisabilityEtc = .established ∧ f.trustedPersonChosenByVoter = .established))) ∧
    (art24BallotPrivacyCompliant f = .negated ↔
      f.secretBallotUsed = .negated ∨ f.secretBoothProvided = .negated ∨
      (f.usesProxyWriter = .established ∧
        (f.unableToWriteDueToDisabilityEtc = .negated ∨ f.trustedPersonChosenByVoter = .negated))) := by
  rcases f with ⟨sb, booth, useP, unable, trust⟩
  cases sb <;> cases booth <;> cases useP <;> cases unable <;> cases trust <;> decide

/-- 第 25 条：外出选民委托投票四要件与每人受托上限（不超过 3 人）。 -/
@[legal_model] structure Art25ProxyVoteFacts where
  awayDuringElection : FactStatus
  committeeConsented : FactStatus
  writtenAuthorization : FactStatus
  proxyIsAnotherVoter : FactStatus
  acceptedProxyCount : Nat
  votesPerPrincipalsWill : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25ProxyVoteValid (f : Art25ProxyVoteFacts) : FactStatus :=
  FactStatus.all
    [f.awayDuringElection, f.committeeConsented, f.writtenAuthorization,
     f.proxyIsAnotherVoter, FactStatus.ofBool (decide (f.acceptedProxyCount ≤ 3)),
     f.votesPerPrincipalsWill]

@[legal_model] def art25Binding : LegalModel (Art25ProxyVoteFacts → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 25, "1"⟩
    "选民如果在选举期间外出，经军人委员会或者选举委员会同意，可以书面委托其他选民代为投票。每一选民接受的委托不得超过三人，并应当按照委托人的意愿代为投票。").literalModel
    "委托投票须同时满足选举期间外出、经委员会同意、书面委托其他选民、受托总数不超过 3 人（含 3 人）以及按委托人意愿投票全部要件。"
    "接受第 4 份委托即触发超限无效。"
    art25ProxyVoteValid
    (externalFacts := ["外出事实、委员会同意、书面委托书、受托人选民身份、受托人数及按意愿投票情况。"])

theorem art25_proxy_cap_3_vs_4 (f : Art25ProxyVoteFacts) :
    (art25ProxyVoteValid f = .established ↔
      f.awayDuringElection = .established ∧ f.committeeConsented = .established ∧
      f.writtenAuthorization = .established ∧ f.proxyIsAnotherVoter = .established ∧
      f.acceptedProxyCount ≤ 3 ∧ f.votesPerPrincipalsWill = .established) ∧
    (art25ProxyVoteValid f = .negated ↔
      f.awayDuringElection = .negated ∨ f.committeeConsented = .negated ∨
      f.writtenAuthorization = .negated ∨ f.proxyIsAnotherVoter = .negated ∨
      3 < f.acceptedProxyCount ∨ f.votesPerPrincipalsWill = .negated) ∧
    (f.awayDuringElection = .established → f.committeeConsented = .established →
      f.writtenAuthorization = .established → f.proxyIsAnotherVoter = .established →
      f.votesPerPrincipalsWill = .established →
      art25ProxyVoteValid { f with acceptedProxyCount := 3 } = .established ∧
      art25ProxyVoteValid { f with acceptedProxyCount := 4 } = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold art25ProxyVoteValid
    rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, h2, h3, h4, ?_, h6⟩
      cases hd : decide (f.acceptedProxyCount ≤ 3)
      · simp [hd, FactStatus.ofBool] at h5
      · exact of_decide_eq_true hd
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3, h4, by simp [h5, FactStatus.ofBool], h6⟩
  · unfold art25ProxyVoteValid
    rw [factStatus_all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro (h1 | h2 | h3 | h4 | h5 | h6)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · right; right; right; right; left
        cases hd : decide (f.acceptedProxyCount ≤ 3)
        · have hnot : ¬ (f.acceptedProxyCount ≤ 3) := of_decide_eq_false hd; omega
        · simp [hd, FactStatus.ofBool] at h5
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
    · rintro (h1 | h2 | h3 | h4 | h5 | h6)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · right; right; right; right; left
        have hnot : ¬ (f.acceptedProxyCount ≤ 3) := by omega
        simp [hnot, FactStatus.ofBool]
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
  · intro h1 h2 h3 h4 h5
    simp [art25ProxyVoteValid, h1, h2, h3, h4, h5, FactStatus.ofBool, FactStatus.all, FactStatus.and]

/-- 第 26 条明列的选举人四种合法投票意思表示。 -/
@[legal_model, legal_non_action] inductive BallotChoice where
  | voteFor
  | voteAgainst
  | writeInOtherVoter
  | abstain
  deriving DecidableEq, Repr

@[legal_model] def art26ChoicesModel : LegalModel (List BallotChoice) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 26, "1"⟩ "选举人对代表候选人可以投赞成票，可以投反对票，可以另选其他任何选民，也可以弃权。").literalModel
    "第 26 条明列选举人四项合法投票选项：赞成、反对、另选其他任何选民、弃权。"
    "四种意思表示均受法律同等保护。"
    [.voteFor, .voteAgainst, .writeInOtherVoter, .abstain]

@[legal_model] def art26ChoicesMapping : EnumerationMapping art26ChoicesModel :=
  art26ChoicesModel.mapAtoms
    [("投赞成票", .voteFor), ("投反对票", .voteAgainst),
     ("另选其他任何选民", .writeInOtherVoter), ("弃权", .abstain)]

theorem art26_all_four_choices_lawful (c : BallotChoice) : c ∈ art26ChoicesModel.expected := by
  cases c <;> decide

/-- 第 27 条：投票后票数核对记录签字，以及代表候选人近亲属不得担任监票人、计票人回避规则。 -/
@[legal_model] structure Art27ScrutinyFacts where
  reconciledAndRecorded : FactStatus
  signedByScrutineer : FactStatus
  scrutineerOrCounterIsCandidateCloseRelative : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27ScrutinyCompliant (f : Art27ScrutinyFacts) : FactStatus :=
  FactStatus.all
    [f.reconciledAndRecorded, f.signedByScrutineer,
     f.scrutineerOrCounterIsCandidateCloseRelative.not]

@[legal_model] def art27Binding : LegalModel (Art27ScrutinyFacts → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 27, "1"⟩
    "投票结束后，由选民推选的或者军人代表大会代表推选的监票、计票人员和选举委员会或者军人委员会的人员将投票人数和票数加以核对，作出记录，并由监票人签字。").literalModel
    "投票后须核对投票人数与票数、作出记录并由监票人签字，且监票人、计票人不得为代表候选人的近亲属。"
    "近亲属范围依相关军事及选举配套规范核定。"
    art27ScrutinyCompliant
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 27, "2"⟩ "代表候选人的近亲属不得担任监票人、计票人。",
        .relatedProvision, "第 27 条第 2 款监票人、计票人近亲属回避。"⟩])

theorem art27_close_relative_disqualified (f : Art27ScrutinyFacts) :
    (art27ScrutinyCompliant f = .established ↔
      f.reconciledAndRecorded = .established ∧
      f.signedByScrutineer = .established ∧
      f.scrutineerOrCounterIsCandidateCloseRelative = .negated) ∧
    (art27ScrutinyCompliant f = .negated ↔
      f.reconciledAndRecorded = .negated ∨
      f.signedByScrutineer = .negated ∨
      f.scrutineerOrCounterIsCandidateCloseRelative = .established) := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-! ## 第 28–31 条：票数效力、双过半与全体过半门槛、另行选举单名额特例及三分之一 vs 过半不对称 -/

/-- 第 28 条：每次选举总票数效力（`ballotsCast ≤ votersWhoVoted`）与每张选票所选人数效力（`selectedCount ≤ seatsToElect`）。 -/
@[legal_model] def art28ElectionBallotTotalValid (ballotsCast votersWhoVoted : Nat) : Bool :=
  decide (ballotsCast ≤ votersWhoVoted)

@[legal_model] def art28SingleBallotValid (selectedCount seatsToElect : Nat) : Bool :=
  decide (selectedCount ≤ seatsToElect)

@[legal_model] def art28Binding : LegalModel ((Nat → Nat → Bool) × (Nat → Nat → Bool)) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 28, "1"⟩ "每次选举所投的票数，多于投票人数的无效，等于或者少于投票人数的有效。").literalModel
    "总票数等于或少于投票人数有效、多于投票人数无效；单张选票所选人数等于或少于应选代表人数有效、多于应选代表人数作废。"
    "严格以精确自然数不等式 `≤` 与 `>` 区分临界点。"
    (art28ElectionBallotTotalValid, art28SingleBallotValid)
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 28, "2"⟩ "每一选票所选的人数，多于规定应选代表人数的作废，等于或者少于规定应选代表人数的有效。",
        .relatedProvision, "第 28 条第 2 款单票作废边界。"⟩])

theorem art28_exact_validity_boundaries (a b : Nat) :
    (art28ElectionBallotTotalValid a b = true ↔ a ≤ b) ∧
    (art28SingleBallotValid a b = true ↔ a ≤ b) := by
  unfold art28ElectionBallotTotalValid art28SingleBallotValid
  exact ⟨decide_eq_true_iff, decide_eq_true_iff⟩

/-- 第 29 条第 1 款（直接选举双过半规则，复用 `CnLaw.VotingThreshold.VoteRule`）：
投票人数须超过选区全体选民的半数，且当选须获得参加投票选民的过半数选票。 -/
@[legal_model] def art29DirectVoteRule : VoteRule :=
  { quorum := some strictHalf
    approval := strictHalf
    approvalBase := .presentEligible
    minTotal := 1 }

/-- 第 29 条第 2 款（军人代表大会间接选举规则）：当选须获得全体代表过半数选票。 -/
@[legal_model] def art29IndirectVoteRule : VoteRule :=
  { quorum := none
    approval := strictHalf
    approvalBase := .totalEligible
    minTotal := 1 }

@[legal_model] def art29EvaluateDirect (t : Tally) : Option VoteOutcome :=
  evaluateVote art29DirectVoteRule t

@[legal_model] def art29EvaluateIndirect (t : Tally) : Option VoteOutcome :=
  evaluateVote art29IndirectVoteRule t

@[legal_model] def art29Binding :
    LegalModel ((Tally → Option VoteOutcome) × (Tally → Option VoteOutcome)) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 29, "1"⟩
    "直接选举时，参加投票的选民超过选区全体选民的半数，选举有效。代表候选人获得参加投票的选民过半数的选票时，始得当选。").literalModel
    "直接选举实行“参加投票过全体半数 + 得票过参加投票半数”两阶段规则；军人代表大会选举须获全体代表过半数选票始得当选（均采用精确交叉相乘，严禁整除截断）。"
    "复用 CnLaw.VotingThreshold.evaluateVote，非法计数（如 yes > present 或 total = 0）fail-closed 返回 none。"
    (art29EvaluateDirect, art29EvaluateIndirect)
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 29, "2"⟩ "军人代表大会选举时，代表候选人获得全体代表过半数的选票，始得当选。",
        .relatedProvision, "第 29 条第 2 款间接选举全体代表过半数门槛。"⟩])

/-- 第 29 条全称门槛刻画、分母分化与平票否决定理：
全称刻画直接选举与间接选举的通过充要条件，同时给出 100 名选民中 60 人参投得 31 票的分母分化见证与任意 `k > 0` 平票否决。 -/
theorem art29_direct_vs_indirect_divergence_and_tie_deadlock (t : Tally) (k : Nat) (hk : 0 < k) :
    (art29EvaluateDirect t = some .approved ↔
      t.valid 1 = true ∧ t.eligibleTotal < 2 * t.present ∧ 0 < t.present ∧ t.present < 2 * t.yes) ∧
    (art29EvaluateIndirect t = some .approved ↔
      t.valid 1 = true ∧ t.eligibleTotal < 2 * t.yes) ∧
    art29EvaluateDirect ⟨100, 0, 60, 31⟩ = some .approved ∧
    art29EvaluateIndirect ⟨100, 0, 60, 31⟩ = some .rejected ∧
    art29EvaluateIndirect ⟨2 * k, 0, 2 * k, k⟩ = some .rejected := by
  refine ⟨?_, ?_, by decide, by decide, ?_⟩
  · unfold art29EvaluateDirect art29DirectVoteRule
    rw [evaluateVote_approved_iff]
    simp [VoteRule.valid, VoteRule.hasQuorum, VoteRule.hasApproval, strictHalf,
      RatioThreshold.valid, RatioThreshold.meets]
  · unfold art29EvaluateIndirect art29IndirectVoteRule
    rw [evaluateVote_approved_iff]
    simp [VoteRule.valid, VoteRule.hasQuorum, VoteRule.hasApproval, strictHalf,
      RatioThreshold.valid, RatioThreshold.meets]
  · unfold art29EvaluateIndirect art29IndirectVoteRule
    rw [evaluateVote_rejected_iff]
    refine ⟨by decide, ?_, ?_, ?_⟩
    · unfold Tally.valid Tally.eligibleTotal
      simp only [decide_eq_true_eq]; omega
    · simp [VoteRule.hasQuorum]
    · unfold VoteRule.hasApproval strictHalf RatioThreshold.meets Tally.eligibleTotal
      simp only [decide_eq_false_iff_not]; omega

/-- 第 30 条第 1 款：超额过半当选与票数相等再投规则；第 2 款：不足名额另行选举与单名额二人特例；
第 3 款：另行选举县级 `≥ 1/3` vs 间接选举全体过半不对称门槛。 -/
@[legal_model, legal_non_action] inductive Art30PostCountAction where
  | electExactWinners
  | electHighestVotes
  | tieBreakerRevote
  | runoffElectionForShortfall
  deriving DecidableEq, Repr

@[legal_model] def art30ActionsModel : LegalModel (List Art30PostCountAction) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 30, "1"⟩
    "获得过半数选票的代表候选人的人数超过应选代表名额时，以得票多的当选。如遇票数相等不能确定当选人时，应就票数相等的候选人再次投票，以得票多的当选。").literalModel
    "第 30 条第 1–2 款依过半人数与应选名额关系分流为：恰好相等全部当选、超额取高票、临界同票再投、不足名额就缺额另行选举。"
    "另行选举只选一人时候选人应为二人（第 30 条第 2 款末句）。"
    [.electExactWinners, .electHighestVotes, .tieBreakerRevote, .runoffElectionForShortfall]
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 30, "2"⟩
        "获得过半数选票的当选代表的人数少于应选代表名额时，不足的名额另行选举。另行选举时，根据在第一次投票时得票多少的顺序，按照本办法第十九条规定的差额比例，确定候选人名单。如果只选一人，候选人应为二人。",
        .relatedProvision, "第 30 条第 2 款不足名额另行选举与单名额 2 候选人规则。"⟩])

@[legal_model] def art30ActionsMapping : EnumerationMapping art30ActionsModel :=
  art30ActionsModel.mapAtoms
    [("以得票多的当选", .electHighestVotes),
     ("就票数相等的候选人再次投票", .tieBreakerRevote),
     ("不足的名额另行选举", .runoffElectionForShortfall),
     ("获得过半数选票的代表候选人的人数", .electExactWinners)]

/-- 第 30 条第 1–2 款计票分流。 -/
@[legal_model] def art30PostCountBranch (seats qualifiedCount : Nat) (tiedAtCutoff : Bool) :
    Option Art30PostCountAction :=
  if seats = 0 then none
  else if qualifiedCount < seats then some .runoffElectionForShortfall
  else if qualifiedCount = seats then some .electExactWinners
  else if tiedAtCutoff then some .tieBreakerRevote
  else some .electHighestVotes

/-- 第 30 条第 2 款另行选举候选人数规则：只选 1 人时强制候选人为 2 人；其余按第 19 条第 2 款对应差额比例。 -/
@[legal_model] def art30RunoffCandidateCountValid (isDirect : Bool) (remainingSeats candidates : Nat) :
    Bool :=
  if remainingSeats = 0 then false
  else if remainingSeats = 1 then decide (candidates = 2)
  else if candidates < remainingSeats then false
  else
    let excess := candidates - remainingSeats
    if isDirect then
      decide (art19DirectExcessBand.loNum * remainingSeats ≤ art19DirectExcessBand.loDen * excess ∧
        art19DirectExcessBand.hiDen * excess ≤ art19DirectExcessBand.hiNum * remainingSeats)
    else
      decide (art19IndirectExcessBand.loNum * remainingSeats ≤ art19IndirectExcessBand.loDen * excess ∧
        art19IndirectExcessBand.hiDen * excess ≤ art19IndirectExcessBand.hiNum * remainingSeats)

/-- 第 30 条第 3 款另行选举当选门槛：
县级直接选举须得票不少于选票的 `1/3`（`atLeastThird`，即 `ballots ≤ 3 * votes`）；
团级以上军人代表大会间接选举仍须获全体代表过半数（`strictHalf`，即 `totalDeputies < 2 * votes`）。 -/
@[legal_model] def art30RunoffMeetsThreshold (isCountyDirect : Bool)
    (votes denominator : Nat) : Option Bool :=
  if denominator = 0 || denominator < votes then none
  else if isCountyDirect then some (atLeastThird.meets votes denominator)
  else some (strictHalf.meets votes denominator)

@[legal_model] def art30Binding :
    LegalModel ((Nat → Nat → Bool → Option Art30PostCountAction) ×
      (Bool → Nat → Nat → Bool) × (Bool → Nat → Nat → Option Bool)) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 30, "3"⟩
    "依照前款规定另行选举县级人民代表大会代表时，代表候选人以得票多的当选，但是得票数不得少于选票的三分之一；团级以上单位的军人代表大会在另行选举设区的市、自治州、省、自治区、直辖市和全国人民代表大会代表时，代表候选人获得军人代表大会全体代表过半数的选票，始得当选。").literalModel
    "完整刻画第 30 条三款：超额取高票/同票再投、另行选举单名额 2 候选人特例（填补第 19 条第 2 款单名额空白）、以及另行选举县级 ≥ 1/3 vs 间接选举全体过半数不对称门槛。"
    "县级另行选举尚须“以得票多的当选”之相对多数排序，此处核验法定最低票数底线。"
    (art30PostCountBranch, art30RunoffCandidateCountValid, art30RunoffMeetsThreshold)
    (methods := [.literal, .systematic])
    (supporting :=
      [art30ActionsModel.asRelatedSupport "第 30 条第 1 款超额与同票再投。",
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 30, "2"⟩
         "获得过半数选票的当选代表的人数少于应选代表名额时，不足的名额另行选举。另行选举时，根据在第一次投票时得票多少的顺序，按照本办法第十九条规定的差额比例，确定候选人名单。如果只选一人，候选人应为二人。",
         .relatedProvision, "第 30 条第 2 款另行选举及只选一人候选人应为二人特例。"⟩])

/-- 第 30 条全称分流、另行选举候选人区间与不对称门槛定理：
全称刻画 `art30PostCountBranch` 全部五类结果、`art30RunoffCandidateCountValid`（含单名额二人特例与直选/间选多席位差额区间）
以及 `art30RunoffMeetsThreshold`（含非法分母返 `none`、县级 `≥ 1/3` 与间接选举 `> 1/2` 充要条件及 34/100 不对称见证）。 -/
theorem art30_runoff_one_seat_and_threshold_asymmetry
    (seats qual c votes denom : Nat) (tied isDirect : Bool) :
    (art30PostCountBranch seats qual tied = none ↔ seats = 0) ∧
    (art30PostCountBranch seats qual tied = some .runoffElectionForShortfall ↔ 0 < seats ∧ qual < seats) ∧
    (art30PostCountBranch seats qual tied = some .electExactWinners ↔ 0 < seats ∧ qual = seats) ∧
    (art30PostCountBranch seats qual tied = some .tieBreakerRevote ↔ 0 < seats ∧ seats < qual ∧ tied = true) ∧
    (art30PostCountBranch seats qual tied = some .electHighestVotes ↔ 0 < seats ∧ seats < qual ∧ tied = false) ∧
    (art30RunoffCandidateCountValid isDirect 0 c = false) ∧
    (art30RunoffCandidateCountValid isDirect 1 c = true ↔ c = 2) ∧
    (2 ≤ seats →
      (art30RunoffCandidateCountValid true seats c = true ↔
        seats ≤ c ∧ 4 * seats ≤ 3 * c ∧ c ≤ 2 * seats) ∧
      (art30RunoffCandidateCountValid false seats c = true ↔
        seats ≤ c ∧ 6 * seats ≤ 5 * c ∧ 2 * c ≤ 3 * seats)) ∧
    (art30RunoffMeetsThreshold isDirect votes denom = none ↔ denom = 0 ∨ denom < votes) ∧
    (art30RunoffMeetsThreshold true votes denom = some true ↔
      0 < denom ∧ votes ≤ denom ∧ denom ≤ 3 * votes) ∧
    (art30RunoffMeetsThreshold false votes denom = some true ↔
      0 < denom ∧ votes ≤ denom ∧ denom < 2 * votes) ∧
    art30RunoffMeetsThreshold true 34 100 = some true ∧
    art30RunoffMeetsThreshold false 34 100 = some false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp [art30RunoffCandidateCountValid], ?_, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · unfold art30PostCountBranch
    by_cases h0 : seats = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases hlt : qual < seats
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : qual = seats
        · simp [heq]
        · simp only [heq, ↓reduceIte]; cases tied <;> simp
  · unfold art30PostCountBranch
    by_cases h0 : seats = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases hlt : qual < seats
      · simp [hlt]; omega
      · simp only [hlt, ↓reduceIte]
        by_cases heq : qual = seats
        · simp [heq]
        · simp only [heq, ↓reduceIte]; cases tied <;> simp
  · unfold art30PostCountBranch
    by_cases h0 : seats = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases hlt : qual < seats
      · simp only [hlt, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff]; omega
      · simp only [hlt, ↓reduceIte]
        by_cases heq : qual = seats
        · simp [heq]; omega
        · simp only [heq, ↓reduceIte]; cases tied <;> simp
  · unfold art30PostCountBranch
    by_cases h0 : seats = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases hlt : qual < seats
      · simp only [hlt, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff]; omega
      · simp only [hlt, ↓reduceIte]
        by_cases heq : qual = seats
        · simp only [heq, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff]; omega
        · simp only [heq, ↓reduceIte]
          cases tied
          · simp
          · simp; omega
  · unfold art30PostCountBranch
    by_cases h0 : seats = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases hlt : qual < seats
      · simp only [hlt, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff]; omega
      · simp only [hlt, ↓reduceIte]
        by_cases heq : qual = seats
        · simp only [heq, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff]; omega
        · simp only [heq, ↓reduceIte]
          cases tied
          · simp; omega
          · simp
  · simp [art30RunoffCandidateCountValid]
  · intro hge
    have h0 : seats ≠ 0 := by omega
    have h1 : seats ≠ 1 := by omega
    constructor
    · unfold art30RunoffCandidateCountValid art19DirectExcessBand
      simp only [h0, h1, ↓reduceIte]
      by_cases hlt : c < seats
      · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff]; omega
      · simp only [hlt, ↓reduceIte, decide_eq_true_eq]; omega
    · unfold art30RunoffCandidateCountValid art19IndirectExcessBand
      simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : c < seats
      · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff]; omega
      · simp only [hlt, ↓reduceIte, decide_eq_true_eq]; omega
  · unfold art30RunoffMeetsThreshold
    by_cases hbad : denom = 0 ∨ denom < votes
    · have hb : (decide (denom = 0) || decide (denom < votes)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad
      simp [hb, hbad]
    · have hb : (decide (denom = 0) || decide (denom < votes)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      cases isDirect <;> simp [hbad]
  · unfold art30RunoffMeetsThreshold atLeastThird RatioThreshold.meets
    by_cases hbad : denom = 0 ∨ denom < votes
    · have hb : (decide (denom = 0) || decide (denom < votes)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad
      simp only [hb, ↓reduceIte, reduceCtorEq, false_iff]; omega
    · have hb : (decide (denom = 0) || decide (denom < votes)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, decide_eq_true_eq]; omega
  · unfold art30RunoffMeetsThreshold strictHalf RatioThreshold.meets
    by_cases hbad : denom = 0 ∨ denom < votes
    · have hb : (decide (denom = 0) || decide (denom < votes)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad
      simp only [hb, ↓reduceIte, reduceCtorEq, false_iff]; omega
    · have hb : (decide (denom = 0) || decide (denom < votes)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, decide_eq_true_eq]; omega

/-- 第 31 条：选举结果由选举委员会或者军人委员会根据本办法确定是否有效并予以宣布。 -/
@[legal_model] def art31ResultValidAndAnnounced
    (determinedByCommitteeInAccordanceWithMeasures announced : FactStatus) : FactStatus :=
  FactStatus.and determinedByCommitteeInAccordanceWithMeasures announced

@[legal_model] def art31Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 31, "1"⟩ "选举结果由选举委员会或者军人委员会根据本办法确定是否有效，并予以宣布。").literalModel
    "选举结果须由有权限的选举委员会或军人委员会依法确定有效并予以宣布。"
    "确定有效须以第 28–30 条票数与门槛核验为基础。"
    art31ResultValidAndAnnounced
    (externalFacts := ["委员会是否依法确认选举有效，以及是否已予以宣布。"])

theorem art31_result_valid_and_announced_iff (v a : FactStatus) :
    (art31ResultValidAndAnnounced v a = .established ↔ v = .established ∧ a = .established) ∧
    (art31ResultValidAndAnnounced v a = .negated ↔ v = .negated ∨ a = .negated) := by
  cases v <;> cases a <;> decide

end CnLaw.Semantics.Constitutional.PlaElection.NominationAndVoting
