import CnLaw.Semantics.Procedural.CivilProcedurePart1.Common

/-!
# 《中华人民共和国民事诉讼法》（2023 年修正）第十五章（特别程序）语义模型

本模块覆盖《中华人民共和国民事诉讼法》（`cn_09_003`，2023-09-01 修正，2024-01-01 施行）第十五章
中尚未在主干登记的全部 18 条条款（第 184、185、187–197、199、205–208 条；不触动主干已登记的
第 186、198、200–204 条）：
- **一般规定（第 184、185、187 条）**：七类特别程序适用范围、一审终审与合议/独任分工、三十日审限及选民资格案件例外；
- **选民资格案件（第 188–189 条）**：选举日五日以前起诉双候选读法（包含第五日 vs 严格大于五日）及精确分歧域定理、选举日前审结送达与必到场主体；
- **宣告失踪与宣告死亡（第 190–193 条）**：满二年/满四年/意外满二年/不可能生存公历满年阈值、三个月与一年公告期、重新出现撤销原判；
- **指定遗产管理人（第 194–197 条）**：有争议指定管辖与材料、有利管理原则、另行指定及失职撤销改任；
- **无/限制民事行为能力鉴定审查（第 199 条）**；
- **确认调解协议（第 205–206 条）**：三十日双方共同申请、邀请调解与自行调解管辖分层、裁定有效可执行与驳回后救济；
- **实现担保物权（第 207–208 条）**：申请主体与管辖法院、裁定拍卖变卖可执行与驳回后起诉。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart2.SpecialProcedures

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.Procedural.CivilProcedurePart2

/-! ## 第 184 条：特别程序七类案件适用范围与兜底准用 -/

/-- 第 184 条明列的七类特别程序案件。 -/
@[legal_model, legal_non_action] inductive Art184SpecialCase where
  | voterQualification
  | missingOrDeathDeclaration
  | estateAdministratorDesignation
  | civilCapacityDetermination
  | ownerlessProperty
  | mediationConfirmation
  | securityInterestRealization
  deriving DecidableEq, Repr

@[legal_model] def art184SpecialCases : LegalModel (List Art184SpecialCase) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 184) "1"
      "人民法院审理选民资格案件、宣告失踪或者宣告死亡案件、指定遗产管理人案件、认定公民无民事行为能力或者限制民事行为能力案件、认定财产无主案件、确认调解协议案件和实现担保物权案件，适用本章规定。本章没有规定的，适用本法和其他法律的有关规定。")
    "第184条明列适用第十五章特别程序的全部七类法定案件，并确立本章无规定时准用本法及其他法律有关规定的补充规则。"
    "本条七类案件清单构成特别程序正面范围，具体各节条件分别见第188至208条及主干既有模块。"
    [.voterQualification, .missingOrDeathDeclaration, .estateAdministratorDesignation,
     .civilCapacityDetermination, .ownerlessProperty, .mediationConfirmation,
     .securityInterestRealization]

@[legal_model] def art184SpecialCaseTerms : LegalModel.EnumerationMapping art184SpecialCases :=
  art184SpecialCases.mapAtoms [
    ("选民资格案件", .voterQualification),
    ("宣告失踪或者宣告死亡案件", .missingOrDeathDeclaration),
    ("指定遗产管理人案件", .estateAdministratorDesignation),
    ("认定公民无民事行为能力或者限制民事行为能力案件", .civilCapacityDetermination),
    ("认定财产无主案件", .ownerlessProperty),
    ("确认调解协议案件", .mediationConfirmation),
    ("实现担保物权案件", .securityInterestRealization)
  ]

/-- 第 184 条：特别程序适用与补充准用判定输入。 -/
@[legal_model] structure Art184Facts where
  caseKind : Art184SpecialCase
  chapter15HasProvision : FactStatus
  deriving DecidableEq, Repr

/-- 第 184 条输出：适用特别程序与准用本法及其他法律规定。 -/
@[legal_model] structure Art184Outcome where
  chapter15Applies : FactStatus
  fallbackToOtherProvisions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art184ScopeAndFallback : LegalModel (Art184Facts → Art184Outcome) :=
  art184SpecialCases.withExpected
    (fun f =>
      let inList := FactStatus.ofBool (art184SpecialCases.expected.contains f.caseKind)
      ⟨inList, inList.and f.chapter15HasProvision.not⟩)
    "七类特别程序案件优先适用第十五章规定；本章未规定事项准用本法及其他法律有关规定。"
    "审理过程中发现民事权益争议的终结特别程序转换规则（第186条）已在主干其他模块登记。"

theorem art184_full_tristate_spec (f : Art184Facts) :
    (art184ScopeAndFallback.expected f).chapter15Applies = .established ∧
    ((art184ScopeAndFallback.expected f).fallbackToOtherProvisions = .established ↔
      f.chapter15HasProvision = .negated) ∧
    ((art184ScopeAndFallback.expected f).fallbackToOtherProvisions = .negated ↔
      f.chapter15HasProvision = .established) := by
  have hk : f.caseKind ∈ art184SpecialCases.expected := by
    cases f.caseKind <;> decide
  simp [art184ScopeAndFallback, LegalModel.withExpected, hk, FactStatus.ofBool,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 185 条：特别程序一审终审与合议庭/独任审理分工 -/

/-- 第 185 条：特别程序审级与审判组织输入。 -/
@[legal_model] structure Art185Facts where
  triedUnderChapter15 : FactStatus
  isVoterQualificationCase : FactStatus
  isMajorOrComplexCase : FactStatus
  deriving DecidableEq, Repr

/-- 第 185 条输出：一审终审、须由审判员组成合议庭与由审判员一人独任审理。 -/
@[legal_model] structure Art185Outcome where
  oneInstanceFinal : FactStatus
  collegialJudgesPanelRequired : FactStatus
  soleJudgeRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art185FinalityAndPanel : LegalModel (Art185Facts → Art185Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 185) "1"
      "依照本章程序审理的案件，实行一审终审。选民资格案件或者重大、疑难的案件，由审判员组成合议庭审理；其他案件由审判员一人独任审理。")
    "特别程序实行一审终审；选民资格案件及重大疑难案件由审判员组成合议庭审理（不含人民陪审员），其余案件由审判员一人独任审理。"
    "对已生效的特别程序裁判不得上诉；重大疑难属性未查明时合议与独任均保持未决。"
    (fun f =>
      let needPanel := f.isVoterQualificationCase.or f.isMajorOrComplexCase
      ⟨f.triedUnderChapter15,
       f.triedUnderChapter15.and needPanel,
       f.triedUnderChapter15.and needPanel.not⟩)
    (externalFacts := ["案件是否依照第十五章特别程序审理", "是否为选民资格案件", "是否为重大、疑难案件"])

theorem art185_full_tristate_spec (f : Art185Facts) :
    ((art185FinalityAndPanel.expected f).oneInstanceFinal = .established ↔
      f.triedUnderChapter15 = .established) ∧
    ((art185FinalityAndPanel.expected f).oneInstanceFinal = .negated ↔
      f.triedUnderChapter15 = .negated) ∧
    ((art185FinalityAndPanel.expected f).collegialJudgesPanelRequired = .established ↔
      f.triedUnderChapter15 = .established ∧
      (f.isVoterQualificationCase = .established ∨ f.isMajorOrComplexCase = .established)) ∧
    ((art185FinalityAndPanel.expected f).collegialJudgesPanelRequired = .negated ↔
      f.triedUnderChapter15 = .negated ∨
      (f.isVoterQualificationCase = .negated ∧ f.isMajorOrComplexCase = .negated)) ∧
    ((art185FinalityAndPanel.expected f).soleJudgeRequired = .established ↔
      f.triedUnderChapter15 = .established ∧
      f.isVoterQualificationCase = .negated ∧ f.isMajorOrComplexCase = .negated) ∧
    ((art185FinalityAndPanel.expected f).soleJudgeRequired = .negated ↔
      f.triedUnderChapter15 = .negated ∨
      f.isVoterQualificationCase = .established ∨ f.isMajorOrComplexCase = .established) := by
  simp [art185FinalityAndPanel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 187 条：特别程序三十日审限及选民资格案件除外 -/

/-- 第 187 条：特别程序审限与院长批准延期输入。 -/
@[legal_model] structure Art187Facts where
  isVoterQualificationCase : FactStatus
  hasNoticePeriod : FactStatus
  filingDate : Ymd
  noticeExpiryDate : Ymd
  closeDate : Ymd
  specialCircumstances : FactStatus
  presidentApprovedExtension : FactStatus
  deriving DecidableEq, Repr

/-- 第 187 条输出：是否适用本条三十日审限、三十日内审结及院长批准延期有效。 -/
@[legal_model] structure Art187Outcome where
  thirtyDayRuleApplies : FactStatus
  withinThirtyDays : FactStatus
  extensionValid : FactStatus
  timelyUnderArt187 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art187SpecialProcedureLimit : LegalModel (Art187Facts → Art187Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 187) "1"
      "人民法院适用特别程序审理的案件，应当在立案之日起三十日内或者公告期满后三十日内审结。有特殊情况需要延长的，由本院院长批准。但审理选民资格的案件除外。")
    "非选民资格特别程序案件自立案之日（无公告期）或公告期满后（有公告期）三十日内审结，特殊情况可经院长批准延长；选民资格案件受但书完全排除，适用第189条选举日前审结刚性规则。"
    "采用精确公历加日（`Ymd.addDays?`）；选民资格案件不得援引本条三十日审限或院长批准延长至选举日之后。"
    (fun f =>
      let applies := f.isVoterQualificationCase.not
      let within30 :=
        (f.hasNoticePeriod.not.and (withinCalendarDays f.filingDate f.closeDate 30)).or
          (f.hasNoticePeriod.and (withinCalendarDays f.noticeExpiryDate f.closeDate 30))
      let ext := applies.and (f.specialCircumstances.and f.presidentApprovedExtension)
      ⟨applies, within30, ext, applies.and (within30.or ext)⟩)
    (externalFacts := ["是否为选民资格案件", "本案是否存在法定公告期", "立案日、公告期满日与审结日", "是否存在特殊情况且经本院院长批准延长"])

theorem art187_full_tristate_spec (f : Art187Facts) :
    ((art187SpecialProcedureLimit.expected f).thirtyDayRuleApplies = .established ↔
      f.isVoterQualificationCase = .negated) ∧
    ((art187SpecialProcedureLimit.expected f).thirtyDayRuleApplies = .negated ↔
      f.isVoterQualificationCase = .established) ∧
    ((art187SpecialProcedureLimit.expected f).withinThirtyDays = .established ↔
      (f.hasNoticePeriod = .negated ∧ f.filingDate.valid = true ∧ f.closeDate.valid = true ∧
        f.closeDate.lt f.filingDate = false ∧
        ∃ c, f.filingDate.addDays? 30 = some c ∧ f.closeDate.le c = true) ∨
      (f.hasNoticePeriod = .established ∧ f.noticeExpiryDate.valid = true ∧ f.closeDate.valid = true ∧
        f.closeDate.lt f.noticeExpiryDate = false ∧
        ∃ c, f.noticeExpiryDate.addDays? 30 = some c ∧ f.closeDate.le c = true)) ∧
    ((art187SpecialProcedureLimit.expected f).withinThirtyDays = .negated ↔
      (f.hasNoticePeriod = .established ∨
        (f.filingDate.valid = true ∧ f.closeDate.valid = true ∧ f.closeDate.lt f.filingDate = false ∧
          ∃ c, f.filingDate.addDays? 30 = some c ∧ f.closeDate.le c = false)) ∧
      (f.hasNoticePeriod = .negated ∨
        (f.noticeExpiryDate.valid = true ∧ f.closeDate.valid = true ∧ f.closeDate.lt f.noticeExpiryDate = false ∧
          ∃ c, f.noticeExpiryDate.addDays? 30 = some c ∧ f.closeDate.le c = false))) ∧
    ((art187SpecialProcedureLimit.expected f).extensionValid = .established ↔
      f.isVoterQualificationCase = .negated ∧
      f.specialCircumstances = .established ∧ f.presidentApprovedExtension = .established) ∧
    ((art187SpecialProcedureLimit.expected f).extensionValid = .negated ↔
      f.isVoterQualificationCase = .established ∨
      f.specialCircumstances = .negated ∨ f.presidentApprovedExtension = .negated) ∧
    ((art187SpecialProcedureLimit.expected f).timelyUnderArt187 =
      (art187SpecialProcedureLimit.expected f).thirtyDayRuleApplies.and
        ((art187SpecialProcedureLimit.expected f).withinThirtyDays.or
          (art187SpecialProcedureLimit.expected f).extensionValid)) := by
  simp [art187SpecialProcedureLimit, LegalModel.literal, withinCalendarDays_spec,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 188 条：选民资格起诉及“选举日的五日以前”双候选读法 -/

/-- 第 188 条：“选举日的五日以前”边界包含与否双候选读法标识。 -/
@[legal_model, legal_non_action] inductive Art188FiveDaysReading where
  | inclusiveFiveDaysPrior
  | strictMoreThanFiveDaysPrior
  deriving DecidableEq, Repr

@[legal_model] def art188FiveDaysReadings : LegalModel (List Art188FiveDaysReading) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 188) "1"
      "公民不服选举委员会对选民资格的申诉所作的处理决定，可以在选举日的五日以前向选区所在地基层人民法院起诉。")
    "第188条“选举日的五日以前”未明示是否包含选举日前第5日当天，存在包含本数（距选举日满5日及以上）与严格早于（距选举日大于5日即6日及以上）两种文义读法。"
    "两项候选读法均保持待法学复核状态（`.unverified`），供结合选举法与司法实务口径进一步定性。"
    [.inclusiveFiveDaysPrior, .strictMoreThanFiveDaysPrior]

@[legal_model] def art188FiveDaysReadingTerms :
    LegalModel.EnumerationMapping art188FiveDaysReadings :=
  art188FiveDaysReadings.mapSingle "选举日的五日以前"

/-- 第 188 条：选民资格案件起诉要件输入。 -/
@[legal_model] structure Art188Facts where
  dissatisfiedWithElectionCommitteeDecision : FactStatus
  filedAtConstituencyBasicCourt : FactStatus
  daysBeforeElection : Option Nat
  deriving DecidableEq, Repr

/-- 第 188 条双候选读法输出：包含第 5 日读法与严格早于第 5 日读法。 -/
@[legal_model] structure Art188Outcome where
  inclusiveFiveDaysPrior : FactStatus
  strictMoreThanFiveDaysPrior : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art188VoterQualificationSuit : LegalModel (Art188Facts → Art188Outcome) :=
  art188FiveDaysReadings.withExpected
    (fun f =>
      let core := f.dissatisfiedWithElectionCommitteeDecision.and f.filedAtConstituencyBasicCourt
      ⟨core.and (geNatStatus f.daysBeforeElection 5),
       core.and (gtNatStatus f.daysBeforeElection 5)⟩)
    "公民不服选举委员会对选民资格申诉的处理决定并向选区所在地基层法院起诉的，须在选举日五日以前提出；本模型并列刻画包含第5日（daysBefore ≥ 5）与严格多于5日（daysBefore > 5）两项候选读法。"
    "两项候选仅在核心前提成立且距选举日恰好为5日时产生实质分歧，其余全部输入域结论完全一致。"

/-- 第 188 条候选读法登记（均标记为 `.unverified`，不代替有权解释裁断）。 -/
@[legal_model] def art188Candidates :
    LegalModel (Candidate Art188Facts × Candidate Art188Facts) :=
  art188FiveDaysReadings.withExpected
    ( { id := "art188_inclusive_five_days_prior"
        provisionId := "cn_09_003#art188p1"
        methods := [.literal, .purposive]
        basis := {
          kind := .statutoryText
          sourceTitle := "中华人民共和国民事诉讼法（2023年修正）第188条"
          effectiveDate := some 20240101
          scopeNote := "将“选举日的五日以前”解释为包含选举日前第5日当天（daysBeforeElection ≥ 5），与选举实践保留五日审理周期相协调。"
        }
        status := .unverified
        applies := fun f =>
          f.dissatisfiedWithElectionCommitteeDecision = .established ∧
          f.filedAtConstituencyBasicCourt = .established
        holds := fun f =>
          (art188VoterQualificationSuit.expected f).inclusiveFiveDaysPrior = .established },
      { id := "art188_strict_more_than_five_days_prior"
        provisionId := "cn_09_003#art188p1"
        methods := [.literal, .systematic]
        basis := {
          kind := .statutoryText
          sourceTitle := "中华人民共和国民事诉讼法（2023年修正）第188条"
          effectiveDate := some 20240101
          scopeNote := "将“选举日的五日以前”按严格早于理解（daysBeforeElection > 5，即至少提前6日），因民法典第1259条未将“以前”纳入包括本数清单。"
        }
        status := .unverified
        applies := fun f =>
          f.dissatisfiedWithElectionCommitteeDecision = .established ∧
          f.filedAtConstituencyBasicCourt = .established
        holds := fun f =>
          (art188VoterQualificationSuit.expected f).strictMoreThanFiveDaysPrior = .established } )
    "并列记录第188条“选举日的五日以前”两项未核验候选读法，不自行默认择一。"
    "仅作待法学复核分歧留痕。"

theorem art188_full_tristate_spec (f : Art188Facts) :
    ((art188VoterQualificationSuit.expected f).inclusiveFiveDaysPrior = .established ↔
      (f.dissatisfiedWithElectionCommitteeDecision = .established ∧
        f.filedAtConstituencyBasicCourt = .established) ∧
      ∃ n, f.daysBeforeElection = some n ∧ 5 ≤ n) ∧
    ((art188VoterQualificationSuit.expected f).inclusiveFiveDaysPrior = .negated ↔
      (f.dissatisfiedWithElectionCommitteeDecision = .negated ∨
        f.filedAtConstituencyBasicCourt = .negated) ∨
      ∃ n, f.daysBeforeElection = some n ∧ n < 5) ∧
    ((art188VoterQualificationSuit.expected f).strictMoreThanFiveDaysPrior = .established ↔
      (f.dissatisfiedWithElectionCommitteeDecision = .established ∧
        f.filedAtConstituencyBasicCourt = .established) ∧
      ∃ n, f.daysBeforeElection = some n ∧ 5 < n) ∧
    ((art188VoterQualificationSuit.expected f).strictMoreThanFiveDaysPrior = .negated ↔
      (f.dissatisfiedWithElectionCommitteeDecision = .negated ∨
        f.filedAtConstituencyBasicCourt = .negated) ∨
      ∃ n, f.daysBeforeElection = some n ∧ n ≤ 5) := by
  simp [art188VoterQualificationSuit, LegalModel.withExpected, geNatStatus_spec, gtNatStatus_spec,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第 188 条双候选读法精确分歧域全称定理：两读法分歧当且仅当核心起诉前提未否定且距选举日恰好为 5 日。 -/
theorem art188_five_days_exact_disagreement_domain (f : Art188Facts) :
    (art188VoterQualificationSuit.expected f).inclusiveFiveDaysPrior ≠
      (art188VoterQualificationSuit.expected f).strictMoreThanFiveDaysPrior ↔
      (f.dissatisfiedWithElectionCommitteeDecision ≠ .negated ∧
        f.filedAtConstituencyBasicCourt ≠ .negated ∧
        f.daysBeforeElection = some 5) := by
  cases hd : f.dissatisfiedWithElectionCommitteeDecision <;>
  cases hc : f.filedAtConstituencyBasicCourt <;>
  cases hn : f.daysBeforeElection with
  | none =>
    simp [art188VoterQualificationSuit, LegalModel.withExpected, geNatStatus, gtNatStatus,
      hd, hc, hn, FactStatus.and]
  | some n =>
    simp only [art188VoterQualificationSuit, LegalModel.withExpected, geNatStatus, gtNatStatus,
      hd, hc, hn, FactStatus.and, ne_eq, Option.some.injEq]
    by_cases h5 : n = 5
    · subst h5; decide
    · have hcmp : decide (5 ≤ n) = decide (5 < n) := by
        by_cases hle : 5 ≤ n
        · have hlt : 5 < n := by omega
          simp [hle, hlt]
        · have hlt : ¬ (5 < n) := by omega
          simp [hle, hlt]
      simp [hcmp, h5]

/-- 第 188 条非重言分歧见证：提前 6 日双成立、提前 5 日实质分歧、提前 4 日双否定、天数未知双未决，
且两项 `Candidate.holds` 在共同适用域上直接满足 `DisagreeOn`。 -/
theorem art188_five_days_non_tautological_witnesses :
    art188VoterQualificationSuit.expected ⟨.established, .established, some 6⟩ =
      ⟨.established, .established⟩ ∧
    art188VoterQualificationSuit.expected ⟨.established, .established, some 5⟩ =
      ⟨.established, .negated⟩ ∧
    art188VoterQualificationSuit.expected ⟨.established, .established, some 4⟩ =
      ⟨.negated, .negated⟩ ∧
    art188VoterQualificationSuit.expected ⟨.established, .established, none⟩ =
      ⟨.undetermined, .undetermined⟩ ∧
    DisagreeOn art188Candidates.expected.1.applies
      art188Candidates.expected.1.holds art188Candidates.expected.2.holds := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨⟨.established, .established, some 5⟩, ⟨rfl, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
  · simp only [art188Candidates, LegalModel.withExpected]; decide
  · simp only [art188Candidates, LegalModel.withExpected]; decide

/-! ## 第 189 条：选民资格案件选举日前审结、三方必到场及选举日前送达 -/

/-- 第 189 条：选民资格案件审理与送达输入。 -/
@[legal_model] structure Art189Facts where
  closeDate : Ymd
  serviceDate : Ymd
  electionDate : Ymd
  plaintiffAttended : FactStatus
  committeeRepAttended : FactStatus
  relevantCitizenAttended : FactStatus
  servedToCommitteeAndPlaintiff : FactStatus
  notifiedRelevantCitizen : FactStatus
  deriving DecidableEq, Repr

/-- 第 189 条输出：选举日前审结、必参加主体齐全、选举日前送达并通知。 -/
@[legal_model] structure Art189Outcome where
  concludedBeforeElectionDay : FactStatus
  mandatoryAttendanceMet : FactStatus
  servedAndNotifiedBeforeElectionDay : FactStatus
  allRequirementsMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art189VoterQualificationTrial : LegalModel (Art189Facts → Art189Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 189) "1-3"
      "人民法院受理选民资格案件后，必须在选举日前审结。\n审理时，起诉人、选举委员会的代表和有关公民必须参加。\n人民法院的判决书，应当在选举日前送达选举委员会和起诉人，并通知有关公民。")
    "选民资格案件必须在选举日前审结，起诉人、选举委员会代表及有关公民三方必须参加审理，且判决书须在选举日前送达选举委员会和起诉人并通知有关公民。"
    "采用严格早于选举日（`strictlyBeforeDate`）；选举日当天审结或送达均不符合“选举日前”刚性要求。"
    (fun f =>
      let concl := strictlyBeforeDate f.closeDate f.electionDate
      let attend := FactStatus.all [f.plaintiffAttended, f.committeeRepAttended, f.relevantCitizenAttended]
      let served := FactStatus.all [strictlyBeforeDate f.serviceDate f.electionDate,
        f.servedToCommitteeAndPlaintiff, f.notifiedRelevantCitizen]
      ⟨concl, attend, served, FactStatus.all [concl, attend, served]⟩)
    (externalFacts := ["审结日、判决书送达日与选举日", "起诉人、选举委员会代表及有关公民是否参加审理", "是否向选举委员会和起诉人送达判决书并通知有关公民"])

theorem art189_full_tristate_spec (f : Art189Facts) :
    ((art189VoterQualificationTrial.expected f).concludedBeforeElectionDay = .established ↔
      f.closeDate.valid = true ∧ f.electionDate.valid = true ∧ f.closeDate.lt f.electionDate = true) ∧
    ((art189VoterQualificationTrial.expected f).concludedBeforeElectionDay = .negated ↔
      f.closeDate.valid = true ∧ f.electionDate.valid = true ∧ f.closeDate.lt f.electionDate = false) ∧
    ((art189VoterQualificationTrial.expected f).mandatoryAttendanceMet = .established ↔
      f.plaintiffAttended = .established ∧ f.committeeRepAttended = .established ∧
      f.relevantCitizenAttended = .established) ∧
    ((art189VoterQualificationTrial.expected f).mandatoryAttendanceMet = .negated ↔
      f.plaintiffAttended = .negated ∨ f.committeeRepAttended = .negated ∨
      f.relevantCitizenAttended = .negated) ∧
    ((art189VoterQualificationTrial.expected f).servedAndNotifiedBeforeElectionDay = .established ↔
      (f.serviceDate.valid = true ∧ f.electionDate.valid = true ∧ f.serviceDate.lt f.electionDate = true) ∧
      f.servedToCommitteeAndPlaintiff = .established ∧ f.notifiedRelevantCitizen = .established) ∧
    ((art189VoterQualificationTrial.expected f).servedAndNotifiedBeforeElectionDay = .negated ↔
      (f.serviceDate.valid = true ∧ f.electionDate.valid = true ∧ f.serviceDate.lt f.electionDate = false) ∨
      f.servedToCommitteeAndPlaintiff = .negated ∨ f.notifiedRelevantCitizen = .negated) ∧
    ((art189VoterQualificationTrial.expected f).allRequirementsMet =
      FactStatus.all [(art189VoterQualificationTrial.expected f).concludedBeforeElectionDay,
        (art189VoterQualificationTrial.expected f).mandatoryAttendanceMet,
        (art189VoterQualificationTrial.expected f).servedAndNotifiedBeforeElectionDay]) := by
  simp [art189VoterQualificationTrial, LegalModel.literal, strictlyBeforeDate_spec,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

/-! ## 第 190 条：宣告失踪申请（下落不明满二年） -/

/-- 第 190 条：申请宣告失踪要件输入。 -/
@[legal_model] structure Art190Facts where
  missingStartDate : Ymd
  applicationDate : Ymd
  applicantIsInterestedParty : FactStatus
  filedAtDomicileBasicCourt : FactStatus
  statesFactsTimeAndClaim : FactStatus
  attachedOfficialMissingCert : FactStatus
  deriving DecidableEq, Repr

/-- 第 190 条输出：是否满二年公历期间及申请要件是否齐备。 -/
@[legal_model] structure Art190Outcome where
  missingFullTwoYears : FactStatus
  applicationCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art190MissingDeclarationApplication : LegalModel (Art190Facts → Art190Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 190) "1-2"
      "公民下落不明满二年，利害关系人申请宣告其失踪的，向下落不明人住所地基层人民法院提出。\n申请书应当写明失踪的事实、时间和请求，并附有公安机关或者其他有关机关关于该公民下落不明的书面证明。")
    "申请宣告失踪须满足公民下落不明满二个公历年、由利害关系人向下落不明人住所地基层法院提出、申请书载明事实时间请求并附公安机关或其他有关机关书面证明。"
    "采用精确公历满年（`Ymd.addYearsClamped? 2`），不以730天近似；战争期间起算规则见民法典第41条。"
    (fun f =>
      let twoY := reachedCalendarYears f.missingStartDate f.applicationDate 2
      let ok := FactStatus.all [twoY, f.applicantIsInterestedParty, f.filedAtDomicileBasicCourt,
        f.statesFactsTimeAndClaim, f.attachedOfficialMissingCert]
      ⟨twoY, ok⟩)
    (externalFacts := ["公民下落不明起算公历日与申请日", "申请人是否为利害关系人", "是否向下落不明人住所地基层法院提出", "申请书是否写明事实时间请求并附有关机关书面证明"])

theorem art190_full_tristate_spec (f : Art190Facts) :
    ((art190MissingDeclarationApplication.expected f).missingFullTwoYears = .established ↔
      f.missingStartDate.valid = true ∧ f.applicationDate.valid = true ∧
      f.applicationDate.lt f.missingStartDate = false ∧
      ∃ c, f.missingStartDate.addYearsClamped? 2 = some c ∧ c.le f.applicationDate = true) ∧
    ((art190MissingDeclarationApplication.expected f).missingFullTwoYears = .negated ↔
      f.missingStartDate.valid = true ∧ f.applicationDate.valid = true ∧
      f.applicationDate.lt f.missingStartDate = false ∧
      ∃ c, f.missingStartDate.addYearsClamped? 2 = some c ∧ c.le f.applicationDate = false) ∧
    ((art190MissingDeclarationApplication.expected f).applicationCompliant = .established ↔
      (art190MissingDeclarationApplication.expected f).missingFullTwoYears = .established ∧
      f.applicantIsInterestedParty = .established ∧ f.filedAtDomicileBasicCourt = .established ∧
      f.statesFactsTimeAndClaim = .established ∧ f.attachedOfficialMissingCert = .established) ∧
    ((art190MissingDeclarationApplication.expected f).applicationCompliant = .negated ↔
      (art190MissingDeclarationApplication.expected f).missingFullTwoYears = .negated ∨
      f.applicantIsInterestedParty = .negated ∨ f.filedAtDomicileBasicCourt = .negated ∨
      f.statesFactsTimeAndClaim = .negated ∨ f.attachedOfficialMissingCert = .negated) := by
  simp [art190MissingDeclarationApplication, LegalModel.literal, reachedCalendarYears_spec,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

/-! ## 第 191 条：宣告死亡申请（满四年 / 意外满二年 / 意外不可能生存三路径） -/

/-- 第 191 条：申请宣告死亡要件输入。 -/
@[legal_model] structure Art191Facts where
  missingStartDate : Ymd
  applicationDate : Ymd
  dueToAccident : FactStatus
  authorityCertifiesImpossibleSurvival : FactStatus
  applicantIsInterestedParty : FactStatus
  filedAtDomicileBasicCourt : FactStatus
  statesFactsTimeAndClaim : FactStatus
  attachedOfficialMissingCert : FactStatus
  deriving DecidableEq, Repr

/-- 第 191 条输出：三条法定时间/事件路径各自判定、实质路径总成立及申请总合规。 -/
@[legal_model] structure Art191Outcome where
  ordinaryFourYearsMet : FactStatus
  accidentTwoYearsMet : FactStatus
  accidentImpossibleSurvivalMet : FactStatus
  substantiveThresholdMet : FactStatus
  applicationCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art191DeathDeclarationApplication : LegalModel (Art191Facts → Art191Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 191) "1-2"
      "公民下落不明满四年，或者因意外事件下落不明满二年，或者因意外事件下落不明，经有关机关证明该公民不可能生存，利害关系人申请宣告其死亡的，向下落不明人住所地基层人民法院提出。\n申请书应当写明下落不明的事实、时间和请求，并附有公安机关或者其他有关机关关于该公民下落不明的书面证明。")
    "宣告死亡申请满足一般下落不明满四年、意外事件下落不明满二年、或意外事件下落不明经有关机关证明不可能生存（无年限等待）三路径之一，且具备利害关系人、住所地基层法院、申请书与书面证明要件。"
    "采用精确公历满年计算（`Ymd.addYearsClamped? 4` / `2`）；第三路径免除二年等待但仍须有关机关证明不可能生存。"
    (fun f =>
      let p1 := reachedCalendarYears f.missingStartDate f.applicationDate 4
      let p2 := f.dueToAccident.and (reachedCalendarYears f.missingStartDate f.applicationDate 2)
      let p3 := f.dueToAccident.and f.authorityCertifiesImpossibleSurvival
      let subst := p1.or (p2.or p3)
      let ok := FactStatus.all [subst, f.applicantIsInterestedParty, f.filedAtDomicileBasicCourt,
        f.statesFactsTimeAndClaim, f.attachedOfficialMissingCert]
      ⟨p1, p2, p3, subst, ok⟩)
    (externalFacts := ["下落不明起算日与申请日", "是否因意外事件下落不明", "是否经有关机关证明不可能生存", "利害关系人、住所地基层法院、申请书及书面证明是否齐全"])

theorem art191_full_tristate_spec (f : Art191Facts) :
    ((art191DeathDeclarationApplication.expected f).ordinaryFourYearsMet = .established ↔
      f.missingStartDate.valid = true ∧ f.applicationDate.valid = true ∧
      f.applicationDate.lt f.missingStartDate = false ∧
      ∃ c, f.missingStartDate.addYearsClamped? 4 = some c ∧ c.le f.applicationDate = true) ∧
    ((art191DeathDeclarationApplication.expected f).ordinaryFourYearsMet = .negated ↔
      f.missingStartDate.valid = true ∧ f.applicationDate.valid = true ∧
      f.applicationDate.lt f.missingStartDate = false ∧
      ∃ c, f.missingStartDate.addYearsClamped? 4 = some c ∧ c.le f.applicationDate = false) ∧
    ((art191DeathDeclarationApplication.expected f).accidentTwoYearsMet = .established ↔
      f.dueToAccident = .established ∧ f.missingStartDate.valid = true ∧
      f.applicationDate.valid = true ∧ f.applicationDate.lt f.missingStartDate = false ∧
      ∃ c, f.missingStartDate.addYearsClamped? 2 = some c ∧ c.le f.applicationDate = true) ∧
    ((art191DeathDeclarationApplication.expected f).accidentTwoYearsMet = .negated ↔
      f.dueToAccident = .negated ∨
        (f.missingStartDate.valid = true ∧ f.applicationDate.valid = true ∧
          f.applicationDate.lt f.missingStartDate = false ∧
          ∃ c, f.missingStartDate.addYearsClamped? 2 = some c ∧ c.le f.applicationDate = false)) ∧
    ((art191DeathDeclarationApplication.expected f).accidentImpossibleSurvivalMet = .established ↔
      f.dueToAccident = .established ∧ f.authorityCertifiesImpossibleSurvival = .established) ∧
    ((art191DeathDeclarationApplication.expected f).accidentImpossibleSurvivalMet = .negated ↔
      f.dueToAccident = .negated ∨ f.authorityCertifiesImpossibleSurvival = .negated) ∧
    ((art191DeathDeclarationApplication.expected f).substantiveThresholdMet =
      (art191DeathDeclarationApplication.expected f).ordinaryFourYearsMet.or
        ((art191DeathDeclarationApplication.expected f).accidentTwoYearsMet.or
          (art191DeathDeclarationApplication.expected f).accidentImpossibleSurvivalMet)) ∧
    ((art191DeathDeclarationApplication.expected f).applicationCompliant =
      FactStatus.all [(art191DeathDeclarationApplication.expected f).substantiveThresholdMet,
        f.applicantIsInterestedParty, f.filedAtDomicileBasicCourt,
        f.statesFactsTimeAndClaim, f.attachedOfficialMissingCert]) := by
  simp [art191DeathDeclarationApplication, LegalModel.literal, reachedCalendarYears_spec,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 192 条：寻找下落不明人公告期间（三个月 / 一年 / 三个月）与期满判决 -/

/-- 第 192 条明列的三类公告期情形。 -/
@[legal_model, legal_non_action] inductive Art192NoticeCase where
  | missingDeclaration
  | ordinaryDeathDeclaration
  | accidentImpossibleSurvivalDeath
  deriving DecidableEq, Repr

@[legal_model] def art192NoticeCases : LegalModel (List Art192NoticeCase) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 192) "1"
      "人民法院受理宣告失踪、宣告死亡案件后，应当发出寻找下落不明人的公告。宣告失踪的公告期间为三个月，宣告死亡的公告期间为一年。因意外事件下落不明，经有关机关证明该公民不可能生存的，宣告死亡的公告期间为三个月。")
    "第192条第1款将寻人公告期区分为宣告失踪三个月、一般宣告死亡一年及意外不可能生存宣告死亡三个月三类。"
    "采用精确公历加月/加年计算，不以90天/365天近似。"
    [.missingDeclaration, .ordinaryDeathDeclaration, .accidentImpossibleSurvivalDeath]

@[legal_model] def art192NoticeCaseTerms : LegalModel.EnumerationMapping art192NoticeCases :=
  art192NoticeCases.mapAtoms [
    ("宣告失踪的公告期间为三个月", .missingDeclaration),
    ("宣告死亡的公告期间为一年", .ordinaryDeathDeclaration),
    ("因意外事件下落不明，经有关机关证明该公民不可能生存的，宣告死亡的公告期间为三个月", .accidentImpossibleSurvivalDeath)
  ]

/-- 第 192 条：公告期届满与判决分流输入。 -/
@[legal_model] structure Art192Facts where
  noticeCase : Art192NoticeCase
  noticeIssuedDate : Ymd
  checkDate : Ymd
  factsConfirmed : FactStatus
  deriving DecidableEq, Repr

/-- 第 192 条输出：公告期是否届满、作出宣告判决或驳回申请判决。 -/
@[legal_model] structure Art192Outcome where
  noticePeriodExpired : FactStatus
  declareJudgmentRequired : FactStatus
  dismissJudgmentRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art192NoticeAndJudgment : LegalModel (Art192Facts → Art192Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 192) "2"
      "公告期间届满，人民法院应当根据被宣告失踪、宣告死亡的事实是否得到确认，作出宣告失踪、宣告死亡的判决或者驳回申请的判决。")
    "公告期满（3个公历月或1个公历年）后，事实得到确认的作出宣告判决，未得到确认的作出驳回申请判决。"
    "公告期尚未届满前不得提前作出实体宣告或驳回判决。"
    (fun f =>
      let expired := match f.noticeCase with
        | .missingDeclaration => reachedCalendarMonths f.noticeIssuedDate f.checkDate 3
        | .ordinaryDeathDeclaration => reachedCalendarYears f.noticeIssuedDate f.checkDate 1
        | .accidentImpossibleSurvivalDeath => reachedCalendarMonths f.noticeIssuedDate f.checkDate 3
      ⟨expired, expired.and f.factsConfirmed, expired.and f.factsConfirmed.not⟩)
    (supporting := [art192NoticeCases.asRelatedSupport "第192条第1款三类公告期间规则。"])
    (externalFacts := ["案件所属公告期类型", "公告发出公历日与核查日", "被宣告失踪或死亡的事实是否得到确认"])

theorem art192_full_tristate_spec (f : Art192Facts) :
    ((art192NoticeAndJudgment.expected f).noticePeriodExpired =
      match f.noticeCase with
      | .missingDeclaration => reachedCalendarMonths f.noticeIssuedDate f.checkDate 3
      | .ordinaryDeathDeclaration => reachedCalendarYears f.noticeIssuedDate f.checkDate 1
      | .accidentImpossibleSurvivalDeath => reachedCalendarMonths f.noticeIssuedDate f.checkDate 3) ∧
    ((art192NoticeAndJudgment.expected f).declareJudgmentRequired = .established ↔
      (art192NoticeAndJudgment.expected f).noticePeriodExpired = .established ∧
      f.factsConfirmed = .established) ∧
    ((art192NoticeAndJudgment.expected f).declareJudgmentRequired = .negated ↔
      (art192NoticeAndJudgment.expected f).noticePeriodExpired = .negated ∨
      f.factsConfirmed = .negated) ∧
    ((art192NoticeAndJudgment.expected f).dismissJudgmentRequired = .established ↔
      (art192NoticeAndJudgment.expected f).noticePeriodExpired = .established ∧
      f.factsConfirmed = .negated) ∧
    ((art192NoticeAndJudgment.expected f).dismissJudgmentRequired = .negated ↔
      (art192NoticeAndJudgment.expected f).noticePeriodExpired = .negated ∨
      f.factsConfirmed = .established) := by
  simp [art192NoticeAndJudgment, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 193 条：被宣告失踪、宣告死亡公民重新出现撤销原判 -/

/-- 第 193 条：重新出现撤销原判决输入。 -/
@[legal_model] structure Art193Facts where
  declaredMissingOrDeadReappeared : FactStatus
  appliedBySelf : FactStatus
  appliedByInterestedParty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art193RevokeOnReappearance : LegalModel (Art193Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 193) "1"
      "被宣告失踪、宣告死亡的公民重新出现，经本人或者利害关系人申请，人民法院应当作出新判决，撤销原判决。")
    "被宣告失踪或死亡的公民重新出现并经本人或者利害关系人申请的，人民法院应当作出新判决撤销原判决。"
    "法院须以新判决撤销原判决，而非依职权径行取消；撤销后婚姻与财产后果另见民法典第50至53条。"
    (fun f => f.declaredMissingOrDeadReappeared.and (f.appliedBySelf.or f.appliedByInterestedParty))
    (externalFacts := ["被宣告失踪或死亡的公民是否重新出现", "是否由本人或者利害关系人提出申请"])

theorem art193_full_tristate_spec (f : Art193Facts) :
    (art193RevokeOnReappearance.expected f = .established ↔
      f.declaredMissingOrDeadReappeared = .established ∧
      (f.appliedBySelf = .established ∨ f.appliedByInterestedParty = .established)) ∧
    (art193RevokeOnReappearance.expected f = .negated ↔
      f.declaredMissingOrDeadReappeared = .negated ∨
      (f.appliedBySelf = .negated ∧ f.appliedByInterestedParty = .negated)) := by
  simp [art193RevokeOnReappearance, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第 194–197 条：指定遗产管理人案件 -/

/-- 第 194 条：申请指定遗产管理人要件输入。 -/
@[legal_model] structure Art194Facts where
  disputeOverAdministratorDetermination : FactStatus
  applicantIsInterestedParty : FactStatus
  filedAtDeceasedDomicileBasicCourt : FactStatus
  filedAtPrincipalEstateBasicCourt : FactStatus
  statesDeathTimeReasonAndRequest : FactStatus
  attachedDeathEvidence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art194EstateAdminApplication : LegalModel (Art194Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 194) "1-2"
      "对遗产管理人的确定有争议，利害关系人申请指定遗产管理人的，向被继承人死亡时住所地或者主要遗产所在地基层人民法院提出。\n申请书应当写明被继承人死亡的时间、申请事由和具体请求，并附有被继承人死亡的相关证据。")
    "对遗产管理人确定有争议时，由利害关系人向被继承人死亡时住所地或主要遗产所在地基层法院提出申请，申请书载明死亡时间、事由和具体请求并附死亡证据。"
    "本条为2023年修正新增第四节首条，衔接民法典第1146条指定遗产管理人制度。"
    (fun f =>
      FactStatus.all [f.disputeOverAdministratorDetermination, f.applicantIsInterestedParty,
        f.filedAtDeceasedDomicileBasicCourt.or f.filedAtPrincipalEstateBasicCourt,
        f.statesDeathTimeReasonAndRequest, f.attachedDeathEvidence])
    (externalFacts := ["对遗产管理人确定是否存在争议", "申请人是否为利害关系人", "是否向死亡时住所地或主要遗产所在地基层法院提出", "申请书内容及死亡证据是否齐全"])

theorem art194_full_tristate_spec (f : Art194Facts) :
    (art194EstateAdminApplication.expected f = .established ↔
      f.disputeOverAdministratorDetermination = .established ∧
      f.applicantIsInterestedParty = .established ∧
      (f.filedAtDeceasedDomicileBasicCourt = .established ∨
        f.filedAtPrincipalEstateBasicCourt = .established) ∧
      f.statesDeathTimeReasonAndRequest = .established ∧
      f.attachedDeathEvidence = .established) ∧
    (art194EstateAdminApplication.expected f = .negated ↔
      f.disputeOverAdministratorDetermination = .negated ∨
      f.applicantIsInterestedParty = .negated ∨
      (f.filedAtDeceasedDomicileBasicCourt = .negated ∧
        f.filedAtPrincipalEstateBasicCourt = .negated) ∨
      f.statesDeathTimeReasonAndRequest = .negated ∨
      f.attachedDeathEvidence = .negated) := by
  simp [art194EstateAdminApplication, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第 195 条：判决指定遗产管理人要件输入。 -/
@[legal_model] structure Art195Facts where
  applicationAccepted : FactStatus
  reviewedAndVerified : FactStatus
  conduciveToEstateAdministration : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art195DesignateEstateAdmin : LegalModel (Art195Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 195) "1"
      "人民法院受理申请后，应当审查核实，并按照有利于遗产管理的原则，判决指定遗产管理人。")
    "法院受理指定遗产管理人申请后，须经审查核实并遵循有利于遗产管理原则，以判决方式指定遗产管理人。"
    "有利于遗产管理的实体判断标准结合民法典第1145、1146条个案核定。"
    (fun f => FactStatus.all [f.applicationAccepted, f.reviewedAndVerified, f.conduciveToEstateAdministration])
    (externalFacts := ["申请是否已受理", "法院是否审查核实", "拟指定人选是否符合有利于遗产管理原则"])

theorem art195_full_tristate_spec (f : Art195Facts) :
    (art195DesignateEstateAdmin.expected f = .established ↔
      f.applicationAccepted = .established ∧ f.reviewedAndVerified = .established ∧
      f.conduciveToEstateAdministration = .established) ∧
    (art195DesignateEstateAdmin.expected f = .negated ↔
      f.applicationAccepted = .negated ∨ f.reviewedAndVerified = .negated ∨
      f.conduciveToEstateAdministration = .negated) := by
  simp [art195DesignateEstateAdmin, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

/-- 第 196 条：另行指定遗产管理人要件输入。 -/
@[legal_model] structure Art196Facts where
  adminDied : FactStatus
  adminTerminated : FactStatus
  adminLostCivilCapacity : FactStatus
  adminOtherwiseUnable : FactStatus
  appliedByInterestedParty : FactStatus
  appliedByAdminSelf : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art196ReplaceEstateAdmin : LegalModel (Art196Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 196) "1"
      "被指定的遗产管理人死亡、终止、丧失民事行为能力或者存在其他无法继续履行遗产管理职责情形的，人民法院可以根据利害关系人或者本人的申请另行指定遗产管理人。")
    "被指定遗产管理人出现死亡、终止、丧失民事行为能力或其他无法履职情形，且经利害关系人或本人申请的，法院可另行指定遗产管理人。"
    "相较第197条失职撤销，本条针对客观不能履职情形且允许遗产管理人本人提出申请。"
    (fun f =>
      let unable := fsAny [f.adminDied, f.adminTerminated, f.adminLostCivilCapacity, f.adminOtherwiseUnable]
      unable.and (f.appliedByInterestedParty.or f.appliedByAdminSelf))
    (externalFacts := ["被指定管理人是否死亡、终止、丧失民事行为能力或存在其他无法继续履职情形", "是否有利害关系人或本人申请"])

theorem art196_full_tristate_spec (f : Art196Facts) :
    (art196ReplaceEstateAdmin.expected f = .established ↔
      (f.adminDied = .established ∨ f.adminTerminated = .established ∨
        f.adminLostCivilCapacity = .established ∨ f.adminOtherwiseUnable = .established) ∧
      (f.appliedByInterestedParty = .established ∨ f.appliedByAdminSelf = .established)) ∧
    (art196ReplaceEstateAdmin.expected f = .negated ↔
      (f.adminDied = .negated ∧ f.adminTerminated = .negated ∧
        f.adminLostCivilCapacity = .negated ∧ f.adminOtherwiseUnable = .negated) ∨
      (f.appliedByInterestedParty = .negated ∧ f.appliedByAdminSelf = .negated)) := by
  simp [art196ReplaceEstateAdmin, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_any_cons_eq_established_iff, fs_any_nil_eq_established_iff,
    fs_any_cons_eq_negated_iff, fs_any_nil_eq_negated_iff]

/-- 第 197 条：撤销失职遗产管理人资格并依法指定新管理人输入。 -/
@[legal_model] structure Art197Facts where
  violatedAdminDuties : FactStatus
  seriouslyInfringedProtectedRights : FactStatus
  appliedByInterestedParty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art197RevokeEstateAdmin : LegalModel (Art197Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 197) "1"
      "遗产管理人违反遗产管理职责，严重侵害继承人、受遗赠人或者债权人合法权益的，人民法院可以根据利害关系人的申请，撤销其遗产管理人资格，并依法指定新的遗产管理人。")
    "遗产管理人违反职责且严重侵害继承人、受遗赠人或债权人合法权益，经利害关系人申请的，法院可撤销其资格并依法指定新管理人。"
    "须同时满足违背职责与严重侵害合法权益双要件，且须由利害关系人申请启动。"
    (fun f => FactStatus.all [f.violatedAdminDuties, f.seriouslyInfringedProtectedRights, f.appliedByInterestedParty])
    (externalFacts := ["遗产管理人是否违反遗产管理职责", "是否严重侵害继承人、受遗赠人或债权人合法权益", "是否有利害关系人提出申请"])

theorem art197_full_tristate_spec (f : Art197Facts) :
    (art197RevokeEstateAdmin.expected f = .established ↔
      f.violatedAdminDuties = .established ∧ f.seriouslyInfringedProtectedRights = .established ∧
      f.appliedByInterestedParty = .established) ∧
    (art197RevokeEstateAdmin.expected f = .negated ↔
      f.violatedAdminDuties = .negated ∨ f.seriouslyInfringedProtectedRights = .negated ∨
      f.appliedByInterestedParty = .negated) := by
  simp [art197RevokeEstateAdmin, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

/-! ## 第 199 条：无/限制民事行为能力案件鉴定与既有鉴定意见审查 -/

/-- 第 199 条：行为能力鉴定与既有鉴定意见审查输入。 -/
@[legal_model] structure Art199Facts where
  applicationAccepted : FactStatus
  appraisalNecessary : FactStatus
  applicantProvidedAppraisalOpinion : FactStatus
  deriving DecidableEq, Repr

/-- 第 199 条输出：应当进行鉴定与应当审查申请人已提供的鉴定意见。 -/
@[legal_model] structure Art199Outcome where
  courtAppraisalRequired : FactStatus
  reviewProvidedOpinionRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art199CapacityAppraisal : LegalModel (Art199Facts → Art199Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 199) "1"
      "人民法院受理申请后，必要时应当对被请求认定为无民事行为能力或者限制民事行为能力的公民进行鉴定。申请人已提供鉴定意见的，应当对鉴定意见进行审查。")
    "受理认定行为能力申请后，必要时法院应当组织鉴定；申请人已提供鉴定意见的，法院应当对该鉴定意见进行审查。"
    "本节第198、200、201条已在主干模块建模，本条补齐第199条鉴定与审查衔接。"
    (fun f =>
      ⟨f.applicationAccepted.and f.appraisalNecessary,
       f.applicationAccepted.and f.applicantProvidedAppraisalOpinion⟩)
    (externalFacts := ["申请是否已受理", "是否具有鉴定必要性", "申请人是否已提供鉴定意见"])

theorem art199_full_tristate_spec (f : Art199Facts) :
    ((art199CapacityAppraisal.expected f).courtAppraisalRequired = .established ↔
      f.applicationAccepted = .established ∧ f.appraisalNecessary = .established) ∧
    ((art199CapacityAppraisal.expected f).courtAppraisalRequired = .negated ↔
      f.applicationAccepted = .negated ∨ f.appraisalNecessary = .negated) ∧
    ((art199CapacityAppraisal.expected f).reviewProvidedOpinionRequired = .established ↔
      f.applicationAccepted = .established ∧ f.applicantProvidedAppraisalOpinion = .established) ∧
    ((art199CapacityAppraisal.expected f).reviewProvidedOpinionRequired = .negated ↔
      f.applicationAccepted = .negated ∨ f.applicantProvidedAppraisalOpinion = .negated) := by
  simp [art199CapacityAppraisal, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 205–206 条：确认调解协议案件 -/

/-- 第 205 条：司法确认调解协议申请条件与管辖分层输入。 -/
@[legal_model] structure Art205Facts where
  lawfullyEstablishedMediationOrg : FactStatus
  bothPartiesJointlyApply : FactStatus
  agreementEffectiveDate : Ymd
  applicationDate : Ymd
  courtInvitedPreLitigationMediation : FactStatus
  filedAtInvitingCourt : FactStatus
  disputeWithinIntermediateCourtJurisdiction : FactStatus
  filedAtProperBasicCourt : FactStatus
  filedAtCorrespondingIntermediateCourt : FactStatus
  deriving DecidableEq, Repr

/-- 第 205 条输出：三十日内申请、管辖法院正确及申请总合规。 -/
@[legal_model] structure Art205Outcome where
  withinThirtyDays : FactStatus
  jurisdictionProper : FactStatus
  applicationCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art205MediationConfirmationApplication :
    LegalModel (Art205Facts → Art205Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 205) "1"
      "经依法设立的调解组织调解达成调解协议，申请司法确认的，由双方当事人自调解协议生效之日起三十日内，共同向下列人民法院提出：\n（一）人民法院邀请调解组织开展先行调解的，向作出邀请的人民法院提出；\n（二）调解组织自行开展调解的，向当事人住所地、标的物所在地、调解组织所在地的基层人民法院提出；调解协议所涉纠纷应当由中级人民法院管辖的，向相应的中级人民法院提出。")
    "司法确认须经依法设立的调解组织达成协议、双方自协议生效起30日内共同申请，并按法院邀请先行调解（向邀请法院）或自行调解（向基层法院或对应中级法院）分层确定管辖。"
    "一方单独申请司法确认不符合“双方当事人共同提出”要件；30日采用精确公历加日计算。"
    (fun f =>
      let within30 := withinCalendarDays f.agreementEffectiveDate f.applicationDate 30
      let invJuris := f.courtInvitedPreLitigationMediation.and f.filedAtInvitingCourt
      let selfJuris := f.courtInvitedPreLitigationMediation.not.and
        ((f.disputeWithinIntermediateCourtJurisdiction.not.and f.filedAtProperBasicCourt).or
          (f.disputeWithinIntermediateCourtJurisdiction.and f.filedAtCorrespondingIntermediateCourt))
      let juris := invJuris.or selfJuris
      ⟨within30, juris, FactStatus.all [f.lawfullyEstablishedMediationOrg,
        f.bothPartiesJointlyApply, within30, juris]⟩)
    (externalFacts := ["调解组织是否依法设立", "是否由双方当事人共同申请", "协议生效日与申请日", "是否系法院邀请先行调解及所选管辖法院级别地域"])

theorem art205_full_tristate_spec (f : Art205Facts) :
    ((art205MediationConfirmationApplication.expected f).withinThirtyDays = .established ↔
      f.agreementEffectiveDate.valid = true ∧ f.applicationDate.valid = true ∧
      f.applicationDate.lt f.agreementEffectiveDate = false ∧
      ∃ c, f.agreementEffectiveDate.addDays? 30 = some c ∧ f.applicationDate.le c = true) ∧
    ((art205MediationConfirmationApplication.expected f).withinThirtyDays = .negated ↔
      f.agreementEffectiveDate.valid = true ∧ f.applicationDate.valid = true ∧
      f.applicationDate.lt f.agreementEffectiveDate = false ∧
      ∃ c, f.agreementEffectiveDate.addDays? 30 = some c ∧ f.applicationDate.le c = false) ∧
    ((art205MediationConfirmationApplication.expected f).jurisdictionProper = .established ↔
      (f.courtInvitedPreLitigationMediation = .established ∧ f.filedAtInvitingCourt = .established) ∨
      (f.courtInvitedPreLitigationMediation = .negated ∧
        ((f.disputeWithinIntermediateCourtJurisdiction = .negated ∧
            f.filedAtProperBasicCourt = .established) ∨
          (f.disputeWithinIntermediateCourtJurisdiction = .established ∧
            f.filedAtCorrespondingIntermediateCourt = .established)))) ∧
    ((art205MediationConfirmationApplication.expected f).jurisdictionProper = .negated ↔
      (f.courtInvitedPreLitigationMediation = .negated ∨ f.filedAtInvitingCourt = .negated) ∧
      (f.courtInvitedPreLitigationMediation = .established ∨
        ((f.disputeWithinIntermediateCourtJurisdiction = .established ∨
            f.filedAtProperBasicCourt = .negated) ∧
          (f.disputeWithinIntermediateCourtJurisdiction = .negated ∨
            f.filedAtCorrespondingIntermediateCourt = .negated)))) ∧
    ((art205MediationConfirmationApplication.expected f).applicationCompliant =
      FactStatus.all [f.lawfullyEstablishedMediationOrg, f.bothPartiesJointlyApply,
        (art205MediationConfirmationApplication.expected f).withinThirtyDays,
        (art205MediationConfirmationApplication.expected f).jurisdictionProper]) := by
  simp [art205MediationConfirmationApplication, LegalModel.literal, withinCalendarDays_spec,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第 206 条：确认调解协议审查结果及后续执行/起诉救济输入。 -/
@[legal_model] structure Art206Facts where
  applicationAccepted : FactStatus
  conformsToLaw : FactStatus
  onePartyRefusesOrIncompletePerformance : FactStatus
  deriving DecidableEq, Repr

/-- 第 206 条输出：裁定有效、可申请执行、裁定驳回及可重新调解或起诉。 -/
@[legal_model] structure Art206Outcome where
  ruleAgreementValid : FactStatus
  enforcementApplicationPermitted : FactStatus
  ruleDismissApplication : FactStatus
  remediateOrSuePermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art206MediationConfirmationOutcome :
    LegalModel (Art206Facts → Art206Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 206) "1"
      "人民法院受理申请后，经审查，符合法律规定的，裁定调解协议有效，一方当事人拒绝履行或者未全部履行的，对方当事人可以向人民法院申请执行；不符合法律规定的，裁定驳回申请，当事人可以通过调解方式变更原调解协议或者达成新的调解协议，也可以向人民法院提起诉讼。")
    "经审查符合法律规定的裁定调解协议有效且一方不履行或未全部履行时对方可申请执行；不符合法律规定的裁定驳回，当事人可变更/重签调解协议或提起诉讼。"
    "确认有效裁定赋予强制执行力；驳回申请不阻断实体诉权。"
    (fun f =>
      let valid := f.applicationAccepted.and f.conformsToLaw
      let enforce := valid.and f.onePartyRefusesOrIncompletePerformance
      let dismiss := f.applicationAccepted.and f.conformsToLaw.not
      ⟨valid, enforce, dismiss, dismiss⟩)
    (externalFacts := ["申请是否已受理", "调解协议经审查是否符合法律规定", "是否有一方当事人拒绝履行或未全部履行"])

theorem art206_full_tristate_spec (f : Art206Facts) :
    ((art206MediationConfirmationOutcome.expected f).ruleAgreementValid = .established ↔
      f.applicationAccepted = .established ∧ f.conformsToLaw = .established) ∧
    ((art206MediationConfirmationOutcome.expected f).ruleAgreementValid = .negated ↔
      f.applicationAccepted = .negated ∨ f.conformsToLaw = .negated) ∧
    ((art206MediationConfirmationOutcome.expected f).enforcementApplicationPermitted = .established ↔
      (f.applicationAccepted = .established ∧ f.conformsToLaw = .established) ∧
      f.onePartyRefusesOrIncompletePerformance = .established) ∧
    ((art206MediationConfirmationOutcome.expected f).enforcementApplicationPermitted = .negated ↔
      (f.applicationAccepted = .negated ∨ f.conformsToLaw = .negated) ∨
      f.onePartyRefusesOrIncompletePerformance = .negated) ∧
    ((art206MediationConfirmationOutcome.expected f).ruleDismissApplication = .established ↔
      f.applicationAccepted = .established ∧ f.conformsToLaw = .negated) ∧
    ((art206MediationConfirmationOutcome.expected f).ruleDismissApplication = .negated ↔
      f.applicationAccepted = .negated ∨ f.conformsToLaw = .established) ∧
    ((art206MediationConfirmationOutcome.expected f).remediateOrSuePermitted =
      (art206MediationConfirmationOutcome.expected f).ruleDismissApplication) := by
  simp [art206MediationConfirmationOutcome, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 207–208 条：实现担保物权案件 -/

/-- 第 207 条：申请实现担保物权主体与管辖输入。 -/
@[legal_model] structure Art207Facts where
  isSecurityHolderOrEntitledPerson : FactStatus
  filedAtPropertyLocationBasicCourt : FactStatus
  filedAtRegistrationBasicCourt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art207SecurityRealizationApplication : LegalModel (Art207Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 207) "1"
      "申请实现担保物权，由担保物权人以及其他有权请求实现担保物权的人依照民法典等法律，向担保财产所在地或者担保物权登记地基层人民法院提出。")
    "实现担保物权须由担保物权人或其他依法有权请求实现的人，向担保财产所在地或担保物权登记地基层人民法院提出。"
    "有权请求实现的主体范围依据民法典物权编担保物权章及相关司法解释核定。"
    (fun f =>
      f.isSecurityHolderOrEntitledPerson.and
        (f.filedAtPropertyLocationBasicCourt.or f.filedAtRegistrationBasicCourt))
    (externalFacts := ["申请人是否为担保物权人或其他依法有权请求实现的人", "是否向担保财产所在地或担保物权登记地基层法院提出"])

theorem art207_full_tristate_spec (f : Art207Facts) :
    (art207SecurityRealizationApplication.expected f = .established ↔
      f.isSecurityHolderOrEntitledPerson = .established ∧
      (f.filedAtPropertyLocationBasicCourt = .established ∨
        f.filedAtRegistrationBasicCourt = .established)) ∧
    (art207SecurityRealizationApplication.expected f = .negated ↔
      f.isSecurityHolderOrEntitledPerson = .negated ∨
      (f.filedAtPropertyLocationBasicCourt = .negated ∧
        f.filedAtRegistrationBasicCourt = .negated)) := by
  simp [art207SecurityRealizationApplication, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第 208 条：实现担保物权审查结果输入。 -/
@[legal_model] structure Art208Facts where
  applicationAccepted : FactStatus
  conformsToLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 208 条输出：裁定拍卖变卖、可依裁定申请执行、裁定驳回及可另行起诉。 -/
@[legal_model] structure Art208Outcome where
  ruleAuctionOrSale : FactStatus
  enforcementPermitted : FactStatus
  ruleDismissApplication : FactStatus
  litigationPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art208SecurityRealizationOutcome : LegalModel (Art208Facts → Art208Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 208) "1"
      "人民法院受理申请后，经审查，符合法律规定的，裁定拍卖、变卖担保财产，当事人依据该裁定可以向人民法院申请执行；不符合法律规定的，裁定驳回申请，当事人可以向人民法院提起诉讼。")
    "受理实现担保物权申请经审查符合法律规定的，裁定拍卖、变卖担保财产并可据此申请执行；不符合的裁定驳回申请，当事人可向法院提起诉讼。"
    "对实质性担保权利争议驳回后转入普通诉讼程序解决。"
    (fun f =>
      let ok := f.applicationAccepted.and f.conformsToLaw
      let dismiss := f.applicationAccepted.and f.conformsToLaw.not
      ⟨ok, ok, dismiss, dismiss⟩)
    (externalFacts := ["申请是否已受理", "经审查是否符合法律规定"])

theorem art208_full_tristate_spec (f : Art208Facts) :
    ((art208SecurityRealizationOutcome.expected f).ruleAuctionOrSale = .established ↔
      f.applicationAccepted = .established ∧ f.conformsToLaw = .established) ∧
    ((art208SecurityRealizationOutcome.expected f).ruleAuctionOrSale = .negated ↔
      f.applicationAccepted = .negated ∨ f.conformsToLaw = .negated) ∧
    ((art208SecurityRealizationOutcome.expected f).enforcementPermitted =
      (art208SecurityRealizationOutcome.expected f).ruleAuctionOrSale) ∧
    ((art208SecurityRealizationOutcome.expected f).ruleDismissApplication = .established ↔
      f.applicationAccepted = .established ∧ f.conformsToLaw = .negated) ∧
    ((art208SecurityRealizationOutcome.expected f).ruleDismissApplication = .negated ↔
      f.applicationAccepted = .negated ∨ f.conformsToLaw = .established) ∧
    ((art208SecurityRealizationOutcome.expected f).litigationPermitted =
      (art208SecurityRealizationOutcome.expected f).ruleDismissApplication) := by
  simp [art208SecurityRealizationOutcome, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 匿名临界回归样例 -/

example : (art189VoterQualificationTrial.expected
    ⟨⟨2024, 5, 9⟩, ⟨2024, 5, 9⟩, ⟨2024, 5, 10⟩, .established, .established, .established,
     .established, .established⟩).allRequirementsMet = .established := by decide
example : (art189VoterQualificationTrial.expected
    ⟨⟨2024, 5, 10⟩, ⟨2024, 5, 10⟩, ⟨2024, 5, 10⟩, .established, .established, .established,
     .established, .established⟩).concludedBeforeElectionDay = .negated := by decide
example : (art190MissingDeclarationApplication.expected
    ⟨⟨2020, 2, 29⟩, ⟨2022, 2, 28⟩, .established, .established, .established, .established⟩).missingFullTwoYears = .established := by decide
example : (art192NoticeAndJudgment.expected
    ⟨.ordinaryDeathDeclaration, ⟨2024, 2, 29⟩, ⟨2025, 2, 28⟩, .established⟩).declareJudgmentRequired = .established := by decide

end CnLaw.Semantics.Procedural.CivilProcedurePart2.SpecialProcedures
