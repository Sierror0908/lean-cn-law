import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitutional.LocalOrganization.DispatchedOrgans

/-!
# 《地方各级人民代表大会和地方各级人民政府组织法》第33、34、38条：专门委员会任期终止衔接

2022年3月11日修正，2022年3月12日起施行（现行有效，`cn_02_001`）。
官方公开来源：国家法律法规数据库 https://flk.npc.gov.cn/ （核对日期 2026-12-15）。
法源版别键按全国骨架登记为 `2022-03-11`（施行日 2022-03-12）。
本模块核验第9条、第33条全部两款、第34条全部两款及第38条，核查统一缺陷账本
线索 `dad00ec86c9b`：第33条专门委员会采「根据需要可以设」的非强制模式，
第34条却以「下届人民代表大会产生新的专门委员会」作为履职终止条件；
若下届人大不产生新专门委员会，上届委员会履职终止条件落空，并与第38条代表任期
至下届人大第一次会议为止产生衔接张力。此处只作防误报核验；候选解释全部 `unverified`，
不进入现行规则集，不作为缺陷入库，待法学复核。

## 共用口径与建模边界
- 任期以年/月整数表示；第9条五年任期换算为六十个月；
- 第33、34条「根据需要可以设」为授权而非强制，是否设立由外部事实核定；
- 第34条终止条件与第38条代表任期分别以三值状态建模，不擅自添加原文没有的终止条件；
- 不建模第35条专门委员会具体工作、第37条代表资格审查委员会及第48条常务委员会终止规则。
-/

namespace CnLaw.Semantics.LocalOrganization.CommitteeTermination

open CnLaw CnLaw.Organization CnLaw.Semantics.LocalOrganization

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem and_negated_right (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem and_negated_left (a : FactStatus) : FactStatus.negated.and a = .negated := by
  cases a <;> rfl

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem all2_eq_established_iff (a b : FactStatus) :
    FactStatus.all [a, b] = .established ↔
      a = .established ∧ b = .established := by
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem all4_eq_established_iff (a b c d : FactStatus) :
    FactStatus.all [a, b, c, d] = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 第9条：地方各级人民代表大会每届任期 -/

@[legal_source] def art9Source : LawSource.SourceText :=
  localOrganizationFamily.source .amended2022 9 "1" "地方各级人民代表大会每届任期五年。"

/-- 每届任期五年；单一年度口径，可换算为六十个日历月。 -/
@[legal_model] def termYears : Nat := 5

@[legal_model] def termModel : LegalModel Nat :=
  ⟨{ source := art9Source
     methods := [.literal]
     conclusion := "地方各级人民代表大会每届任期为五年。"
     scopeNote := "仅记录任期年数；起算与届满日依第38条及会议事实另核。"
     assumptions := ["一年按十二个日历月换算仅用于整年比较。"] },
   termYears⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem termYears_spec : termYears = 5 ∧ termYears * 12 = 60 := by
  decide

/-! ## 第33条：专门委员会的授权设立与领导关系 -/

@[legal_source] def art33p1Source : LawSource.SourceText :=
  localOrganizationFamily.source .amended2022 33 "1" "省、自治区、直辖市、自治州、设区的市的人民代表大会根据需要，可以设法制委员会、财政经济委员会、教育科学文化卫生委员会、环境与资源保护委员会、社会建设委员会和其他需要设立的专门委员会；县、自治县、不设区的市、市辖区的人民代表大会根据需要，可以设法制委员会、财政经济委员会等专门委员会。"

@[legal_source] def art33p2Source : LawSource.SourceText :=
  localOrganizationFamily.source .amended2022 33 "2" "各专门委员会受本级人民代表大会领导；在大会闭会期间，受本级人民代表大会常务委员会领导。"

@[legal_model] structure LevelFacts where
  provincialOrPrefectureCongress : FactStatus
  countyOrDistrictCongress : FactStatus
  needed : FactStatus

/-- 第33条第1款授权：省/自治区/直辖市/自治州/设区的市或县级人大，根据需要可以设立专门委员会。 -/
@[legal_model] def mayEstablishCommittee (f : LevelFacts) : FactStatus :=
  FactStatus.all
    [f.provincialOrPrefectureCongress.or f.countyOrDistrictCongress, f.needed]

@[legal_model] def establishmentModel : LegalModel (LevelFacts → FactStatus) :=
  ⟨{ source := art33p1Source
     methods := [.literal]
     conclusion := "各级人大按层级范围并根据需要可以设立专门委员会；「可以设」为授权而非强制，下届人大可以不设。"
     scopeNote := "不判断具体名称的专门委员会是否属于列明范围，也不推定每届必须设立。"
     externalFacts := ["本级人大所属层级范围及是否需要设立专门委员会。"] },
   mayEstablishCommittee⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem mayEstablishCommittee_iff (f : LevelFacts) :
    mayEstablishCommittee f = .established ↔
      (f.provincialOrPrefectureCongress = .established ∨
        f.countyOrDistrictCongress = .established) ∧
      f.needed = .established := by
  unfold mayEstablishCommittee
  rw [all2_eq_established_iff, or_eq_established_iff]

@[legal_model] structure LeadershipFacts where
  betweenSessions : FactStatus
  congressLeadership : FactStatus
  standingCommitteeLeadership : FactStatus

/-- 第33条第2款领导关系：大会期间受本级人大领导，闭会期间受本级人大常委会领导。 -/
@[legal_model] def leadershipCompliant (f : LeadershipFacts) : FactStatus :=
  match f.betweenSessions with
  | .established => f.standingCommitteeLeadership
  | .negated => f.congressLeadership
  | .undetermined => f.congressLeadership.and f.standingCommitteeLeadership

@[legal_model] def leadershipModel : LegalModel (LeadershipFacts → FactStatus) :=
  ⟨{ source := art33p2Source
     methods := [.literal]
     conclusion := "各专门委员会受本级人大领导；大会闭会期间受本级人大常委会领导。"
     scopeNote := "仅核对领导关系适用期间，不判断领导权限具体内容。"
     externalFacts := ["是否处于大会闭会期间及对应领导主体的领导事实。"] },
   leadershipCompliant⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem leadershipCompliant_spec (f : LeadershipFacts) :
    (f.betweenSessions = .established →
      leadershipCompliant f = f.standingCommitteeLeadership) ∧
    (f.betweenSessions = .negated →
      leadershipCompliant f = f.congressLeadership) ∧
    (f.betweenSessions = .undetermined →
      leadershipCompliant f = f.congressLeadership.and f.standingCommitteeLeadership) := by
  unfold leadershipCompliant
  cases f.betweenSessions <;> simp

/-! ## 第34条第1款：专门委员会组成人员的产生与闭会期间任免 -/

@[legal_source] def art34p1Source : LawSource.SourceText :=
  localOrganizationFamily.source .amended2022 34 "1" "各专门委员会的主任委员、副主任委员和委员的人选，由主席团在代表中提名，大会通过。在大会闭会期间，常务委员会可以任免专门委员会的个别副主任委员和部分委员，由主任会议提名，常务委员会会议通过。"

@[legal_model] structure SelectionFacts where
  nominatedByPresidium : FactStatus
  nominatedFromDeputies : FactStatus
  approvedByCongress : FactStatus

/-- 第34条第1款前句：人选由主席团在代表中提名，大会通过。 -/
@[legal_model] def selectionValid (f : SelectionFacts) : FactStatus :=
  FactStatus.all [f.nominatedByPresidium, f.nominatedFromDeputies, f.approvedByCongress]

@[legal_model] def selectionModel : LegalModel (SelectionFacts → FactStatus) :=
  ⟨{ source := art34p1Source
     methods := [.literal]
     conclusion := "主任委员、副主任委员和委员须由主席团在代表中提名并由大会通过。"
     scopeNote := "仅核对提名主体、代表身份与通过机关；具体人选资格另核。"
     externalFacts := ["主席团是否提名、人选是否属于代表及大会是否通过。"] },
   selectionValid⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem selectionValid_iff (f : SelectionFacts) :
    selectionValid f = .established ↔
      f.nominatedByPresidium = .established ∧
      f.nominatedFromDeputies = .established ∧
      f.approvedByCongress = .established := by
  unfold selectionValid
  rw [FactStatus.all_eq_established_iff]
  simp [List.mem_cons, forall_eq_or_imp, forall_eq]

@[legal_model] structure InterimChangeFacts where
  betweenSessions : FactStatus
  individualDeputyChairOrSomeMembers : FactStatus
  nominatedByChairmenMeeting : FactStatus
  approvedByStandingCommittee : FactStatus

/-- 第34条第1款后句：闭会期间常委会可任免个别副主任委员和部分委员，
由主任会议提名，常委会会议通过。 -/
@[legal_model] def interimChangeValid (f : InterimChangeFacts) : FactStatus :=
  FactStatus.all
    [f.betweenSessions, f.individualDeputyChairOrSomeMembers,
     f.nominatedByChairmenMeeting, f.approvedByStandingCommittee]

@[legal_model] def interimChangeModel : LegalModel (InterimChangeFacts → FactStatus) :=
  ⟨{ source := art34p1Source
     methods := [.literal]
     conclusion := "大会闭会期间，常委会可以任免个别副主任委员和部分委员，由主任会议提名并经常委会会议通过。"
     scopeNote := "不扩张至主任委员或全体委员任免，也不判断实际任免程序是否合法。"
     externalFacts := ["是否闭会期间、任免范围是否限于个别副主任委员和部分委员、提名及通过事实。"] },
   interimChangeValid⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem interimChangeValid_iff (f : InterimChangeFacts) :
    interimChangeValid f = .established ↔
      f.betweenSessions = .established ∧
      f.individualDeputyChairOrSomeMembers = .established ∧
      f.nominatedByChairmenMeeting = .established ∧
      f.approvedByStandingCommittee = .established := by
  unfold interimChangeValid
  rw [all4_eq_established_iff]

/-! ## 第34条第2款：任期与「产生新的专门委员会」终止条件 -/

@[legal_source] def art34p2Source : LawSource.SourceText :=
  localOrganizationFamily.source .amended2022 34 "2" "各专门委员会每届任期同本级人民代表大会每届任期相同，履行职责到下届人民代表大会产生新的专门委员会为止。"

@[legal_model] structure ContinuityFacts where
  sameTermAsCongress : FactStatus
  currentCongressTermExpired : FactStatus
  newCommitteeCreated : FactStatus

/-- 第34条第2款终止条件：履行职责至下届人大产生新的专门委员会为止。
本届人大任期届满本身不改变该终止条件。 -/
@[legal_model] def committeeDutiesEnded (f : ContinuityFacts) : FactStatus :=
  f.newCommitteeCreated

@[legal_model] def continuityModel : LegalModel (ContinuityFacts → FactStatus) :=
  ⟨{ source := art34p2Source
     methods := [.literal]
     conclusion := "专门委员会每届任期同本级人大每届任期相同，履行职责至下届人大产生新的专门委员会为止；终止条件以产生新专门委员会为准。"
     scopeNote := "第34条未规定下届人大未产生新专门委员会时的终止规则；不擅自补加任期届满即终止。"
     externalFacts := ["是否产生新的专门委员会、是否已至本届任期届满及任期设置事实。"] },
   committeeDutiesEnded⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem committeeDutiesEnded_iff (f : ContinuityFacts) :
    committeeDutiesEnded f = .established ↔ f.newCommitteeCreated = .established := by
  rfl

/-- 本届人大任期届满本身不等于专门委员会履职终止：改变该事实不改变终止状态。
防误报；不作为缺陷入库；待法学复核。 -/
theorem termExpiry_not_termination (f : ContinuityFacts) (v : FactStatus) :
    committeeDutiesEnded { f with currentCongressTermExpired := v } =
      committeeDutiesEnded f := by
  rfl

/-! ## 第38条：代表任期从第一次会议到下届第一次会议 -/

@[legal_source] def art38Source : LawSource.SourceText :=
  localOrganizationFamily.source .amended2022 38 "1" "地方各级人民代表大会代表任期，从每届本级人民代表大会举行第一次会议开始，到下届本级人民代表大会举行第一次会议为止。"

@[legal_model] structure DeputyTermFacts where
  firstSessionHeld : FactStatus
  nextFirstSessionHeld : FactStatus

/-- 第38条代表任期存续状态：本届第一次会议已举行且下届第一次会议尚未举行。 -/
@[legal_model] def deputyTermActive (f : DeputyTermFacts) : FactStatus :=
  FactStatus.all [f.firstSessionHeld, f.nextFirstSessionHeld.not]

@[legal_model] def deputyTermModel : LegalModel (DeputyTermFacts → FactStatus) :=
  ⟨{ source := art38Source
     methods := [.literal]
     conclusion := "代表任期自本届人大第一次会议开始，至下届人大第一次会议为止；下届第一次会议举行即任期终止。"
     scopeNote := "仅核对代表任期起止节点，不判断代表资格其他变动情形。"
     externalFacts := ["本届及下届人大第一次会议是否已举行。"] },
   deputyTermActive⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem deputyTermActive_iff (f : DeputyTermFacts) :
    deputyTermActive f = .established ↔
      f.firstSessionHeld = .established ∧
      f.nextFirstSessionHeld = .negated := by
  unfold deputyTermActive
  rw [all2_eq_established_iff]
  simp [not_eq_established_iff]

/-- 下届人大第一次会议一旦举行，代表任期即不再存续。
防误报；不作为缺陷入库；待法学复核。 -/
theorem nextSession_ends_deputy_term (f : DeputyTermFacts)
    (h : f.nextFirstSessionHeld = .established) :
    deputyTermActive f = .negated := by
  unfold deputyTermActive
  simp [FactStatus.all, FactStatus.not, h, and_negated_left, and_negated_right]

/-- 合成对照：第33条授权设立、第34条产生与终止条件、第38条代表任期节点。
防误报；不作为缺陷入库；待法学复核。 -/
theorem committeeExamples :
    mayEstablishCommittee ⟨.established, .negated, .established⟩ = .established ∧
    mayEstablishCommittee ⟨.established, .negated, .negated⟩ = .negated ∧
    mayEstablishCommittee ⟨.negated, .negated, .established⟩ = .negated ∧
    mayEstablishCommittee ⟨.established, .negated, .undetermined⟩ = .undetermined ∧
    selectionValid ⟨.established, .established, .established⟩ = .established ∧
    selectionValid ⟨.established, .negated, .established⟩ = .negated ∧
    interimChangeValid ⟨.established, .established, .established, .established⟩ =
      .established ∧
    interimChangeValid ⟨.negated, .established, .established, .established⟩ =
      .negated ∧
    committeeDutiesEnded ⟨.established, .established, .negated⟩ = .negated ∧
    committeeDutiesEnded ⟨.established, .established, .established⟩ = .established ∧
    deputyTermActive ⟨.established, .negated⟩ = .established ∧
    deputyTermActive ⟨.established, .established⟩ = .negated ∧
    deputyTermActive ⟨.established, .undetermined⟩ = .undetermined := by
  decide

/-! ## 下届不设新专门委员会时的终止衔接与候选解释 -/

@[legal_model] structure ExpiryScenario where
  nextFirstSessionHeld : FactStatus
  newCommitteeCreated : FactStatus

/-- 严格文义：专门委员会履职至下届人大产生新的专门委员会时终止。 -/
@[legal_model] def literalDutiesTerminate (s : ExpiryScenario) : FactStatus :=
  s.newCommitteeCreated

/-- 会议节点候选：结合第34条任期同本届人大及第38条代表任期节点，
履职至下届人大第一次会议为止。 -/
@[legal_model] def sessionBoundDutiesTerminate (s : ExpiryScenario) : FactStatus :=
  s.nextFirstSessionHeld

@[legal_model] def expiryReadingsModel :
    LegalModel ((ExpiryScenario → FactStatus) × (ExpiryScenario → FactStatus)) :=
  ⟨{ source := art34p2Source
     methods := [.literal, .systematic]
     supporting := [⟨art38Source, .relatedProvision,
       "第38条规定代表任期至下届人大第一次会议为止。"⟩,
       ⟨art33p1Source, .relatedProvision,
       "第33条专门委员会为根据需要可以设，下届人大可能不设新专门委员会。"⟩]
     conclusion := "第34条以产生新专门委员会为终止条件；下届人大第一次会议节点是否同时终止履职属候选解释争点。"
     scopeNote := "候选解释全部 unverified，不进入现行规则集；不将衔接张力直接定性为立法瑕疵。"
     externalFacts := ["下届人大第一次会议是否举行及是否产生新的专门委员会。"] },
   (literalDutiesTerminate, sessionBoundDutiesTerminate)⟩

/-- 严格文义下，未产生新专门委员会时原委员会仍处于履职状态。 -/
@[legal_model] def literalCommitteeStillServing (s : ExpiryScenario) : FactStatus :=
  s.newCommitteeCreated.not

/-- 第38条下，下届人大第一次会议后代表任期不再存续。 -/
@[legal_model] def representativeTermStillActive (s : ExpiryScenario) : FactStatus :=
  s.nextFirstSessionHeld.not

@[legal_model] def expiryTensionModel :
    LegalModel ((ExpiryScenario → FactStatus) × (ExpiryScenario → FactStatus)) :=
  ⟨{ source := art34p2Source
     methods := [.literal, .systematic]
     supporting := [⟨art33p1Source, .relatedProvision,
       "第33条允许下届人大不设新专门委员会。"⟩,
       ⟨art38Source, .relatedProvision,
       "第38条代表任期止于下届人大第一次会议。"⟩]
     conclusion := "若下届人大已举行第一次会议但未产生新专门委员会，则代表任期已终止而原委员会按第34条文义仍继续履职。"
     scopeNote := "仅显示两条文本条件的并存状态，不判断是否构成法律漏洞或应如何补正。"
     externalFacts := ["下届人大第一次会议是否举行及是否产生新专门委员会。"] },
   (literalCommitteeStillServing, representativeTermStillActive)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem expiry_tension_iff (s : ExpiryScenario) :
    representativeTermStillActive s = .negated ∧
      literalCommitteeStillServing s = .established ↔
      s.nextFirstSessionHeld = .established ∧
      s.newCommitteeCreated = .negated := by
  unfold representativeTermStillActive literalCommitteeStillServing
  cases s.nextFirstSessionHeld <;> cases s.newCommitteeCreated <;>
    simp [FactStatus.not]

@[legal_auxiliary "第34、38条终止条件衔接的候选解释记录，非现行法律判断"]
def literalTerminationCandidate : Interpretation.Candidate ExpiryScenario where
  id := "local-orgs-committee-literal-new-committee"
  provisionId := "cn_02_001#art34p2"
  methods := [.literal]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第34条第2款以产生新专门委员会为终止条件的文义假设"
             effectiveDate := some 20220312
             scopeNote := "仅检验终止条件是否限于产生新专门委员会，待法学复核" }
  status := .unverified
  applies := fun _ => True
  holds := fun s => literalDutiesTerminate s = .established

@[legal_auxiliary "第34、38条终止条件衔接的候选解释记录，非现行法律判断"]
def sessionBoundTerminationCandidate : Interpretation.Candidate ExpiryScenario where
  id := "local-orgs-committee-session-bound"
  provisionId := "cn_02_001#art34p2"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "结合第34条任期同本届人大与第38条代表任期节点的候选假设"
             effectiveDate := some 20220312
             scopeNote := "仅检验下届人大第一次会议是否同时终止专门委员会履职，待法学复核" }
  status := .unverified
  applies := fun _ => True
  holds := fun s => sessionBoundDutiesTerminate s = .established

/-- 两项候选均不进入现行规则集；在下属届第一次会议已举行的共同情形下，
仅当未产生新的专门委员会时两候选对履职是否终止发生分歧。
防误报；不作为缺陷入库；待法学复核。 -/
theorem committee_candidates_disagree_iff :
    literalTerminationCandidate.isCurrent = false ∧
    sessionBoundTerminationCandidate.isCurrent = false ∧
    (Interpretation.DisagreeOn (fun s => s.nextFirstSessionHeld = .established)
      literalTerminationCandidate.holds sessionBoundTerminationCandidate.holds ↔
      ∃ s : ExpiryScenario,
        s.nextFirstSessionHeld = .established ∧
        s.newCommitteeCreated ≠ .established) ∧
    literalDutiesTerminate
      { nextFirstSessionHeld := .established, newCommitteeCreated := .negated } =
      .negated := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  constructor
  · rintro ⟨s, hd, hdiff⟩
    rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hsess : sessionBoundTerminationCandidate.holds s := by
        simp [sessionBoundTerminationCandidate, sessionBoundDutiesTerminate, hd]
      exact absurd hsess h2
    · have hnew : s.newCommitteeCreated ≠ .established := by
        intro heq
        apply h2
        simp [literalTerminationCandidate, literalDutiesTerminate, heq]
      exact ⟨s, hd, hnew⟩
  · rintro ⟨s, hd, hnew⟩
    refine ⟨s, hd, Or.inr ⟨?_, ?_⟩⟩
    · simp [sessionBoundTerminationCandidate, sessionBoundDutiesTerminate, hd]
    · intro h
      have heq : s.newCommitteeCreated = .established := by
        simpa [literalTerminationCandidate, literalDutiesTerminate] using h
      exact hnew heq

/-- 合成对照：下届第一次会议已举行而未产生新专门委员会时，代表任期已终止，
严格文义下原委员会仍在履职；产生新专门委员会后严格文义亦终止；
若下届第一次会议尚未举行，会议节点候选认为履职尚未终止。
防误报；不作为缺陷入库；待法学复核。 -/
theorem committeeGapExamples :
    let s : ExpiryScenario :=
      { nextFirstSessionHeld := .established, newCommitteeCreated := .negated }
    literalDutiesTerminate s = .negated ∧
    sessionBoundDutiesTerminate s = .established ∧
    literalCommitteeStillServing s = .established ∧
    representativeTermStillActive s = .negated ∧
    literalDutiesTerminate { s with newCommitteeCreated := .established } =
      .established ∧
    sessionBoundDutiesTerminate
      { s with nextFirstSessionHeld := .negated } = .negated := by
  decide

end CnLaw.Semantics.LocalOrganization.CommitteeTermination
