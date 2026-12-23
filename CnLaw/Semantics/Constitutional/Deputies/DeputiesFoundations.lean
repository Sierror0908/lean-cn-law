import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国全国人民代表大会和地方各级人民代表大会代表法》第一章：总则与代表基础制度

版本：2025年3月11日第十四届全国人民代表大会第三次会议第四次修正，2025年3月12日施行（全国目录编号 `cn_02_023`）。

## 已建模条款与阅读导航
- **第1条**：宪法立法依据与依法履职、履行义务、发挥代表作用三项立法目的。
- **第2条（第1—3款）**：依法选举产生、最高/地方国家权力机关组成人员身份区分，以及“每届任期五年”与“从本届第一次会议开始到下届第一次会议为止”的公历五年边界及多解释分歧检验（复用 `CnLaw.Kernel.TimePeriod` 与 `CnLaw.Interpretation.Candidate`）。
- **第3—6条**：政治方向与民主集中制原则（第3条）、人民代表大会制度与“四个机关”建设履职定位（第4条）、以人民为中心与全过程人民民主（第5条）、忠于宪法与维护社会主义法制统一（第6条）。
- **第7条**：代表八项法定权利完整明列与行使核验。
- **第8条**：代表八项法定义务完整明列、履行核验及与会议发言表决免责（第38条）的作用域正交界定。
- **第9条（第1—3款）**：会期工作与闭会活动统一构成执行代表职务、国家和社会保障，以及不脱离原生产工作且优先执行代表职务规则。
- **第10—12条**：原选区选民（直接选举）或原选举单位（间接选举）监督通道（第10条）、县级以上人大常委会与乡镇人大主席团及“一府一委两院”联系代表义务（第11条）、县级以上人大常委会设立代表工作委员会的层级界限（第12条）。

## 口径与外部事实边界
- 各项事实前提均采用三值 `FactStatus`（已证实、已否定、未定），避免将尚待核查的事实压缩为布尔值。
- 公历五年任期边界严格使用 `CnLaw.Kernel.TimePeriod` 的 `Ymd`、`PeriodSpec.years 5` 与 `computePeriodEnd`，不采用固定天数近似。
- 本模块仅建模第一章（第1—12条），不重复修改或登记既有 `Deputies.Duties` 中的条文。
-/

namespace CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.DeputiesFoundations

open CnLaw
open CnLaw.Organization
open CnLaw.TimePeriod
open CnLaw.Interpretation

/-! ## 基础层级与选举类型 -/

/-- 本法第一章区分的国家权力机关层级。 -/
@[legal_model, legal_non_action] inductive OrganTier where
  | national
  | localCountyPlus
  | township
  deriving DecidableEq, Repr

@[legal_model] def organTierDualList : LegalModel (List OrganTier) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 2) "2"
       "全国人民代表大会代表是最高国家权力机关组成人员，地方各级人民代表大会代表是地方各级国家权力机关组成人员。"
     methods := [.literal]
     conclusion := "第2条第2款将代表所属机关分为最高国家权力机关与地方各级国家权力机关两类。"
     scopeNote := "地方各级涵盖县级以上地方与乡、民族乡、镇，不预先区分地方内部层级。" },
   [.national]⟩

@[legal_model] def organTierDualMapping : LegalModel.EnumerationMapping organTierDualList where
  entries := [("全国人民代表大会代表", [.national])]

@[legal_model] def organTierLiaisonList : LegalModel (List OrganTier) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 11) "1"
       "县级以上的各级人民代表大会常务委员会和乡、民族乡、镇的人民代表大会主席团应当密切同代表的联系，丰富代表联系人民群众的内容和形式，加强代表工作能力建设，支持和保障代表依法履职，充分发挥代表作用。"
     methods := [.literal]
     conclusion := "第11条第1款在联系代表的组织架构上明确区分县级以上人大常委会与乡、民族乡、镇人大主席团。"
     scopeNote := "本明列区分地方县级以上与乡镇两类地方层级；全国层面同样适用县级以上规则。" },
   [.localCountyPlus, .township]⟩

@[legal_model] def organTierLiaisonMapping : LegalModel.EnumerationMapping organTierLiaisonList where
  entries := [
    ("县级以上的各级人民代表大会常务委员会", [.localCountyPlus]),
    ("乡、民族乡、镇的人民代表大会主席团", [.township])]

@[legal_auxiliary "判断该层级是否属于县级以上并设有本级人大常委会"]
def OrganTier.isCountyPlus : OrganTier → Bool
  | .national | .localCountyPlus => true
  | .township => false

/-! ## 第1条：立法依据与三项目标 -/

/-- 第1条立法保障的三项核心制度目标核验记录。 -/
@[legal_model] structure PurposeAssessment where
  constitutionalBasis : FactStatus
  exercisePowersLawfully : FactStatus
  performDuties : FactStatus
  playDeputyRole : FactStatus
  deriving DecidableEq, Repr

/-- 第1条：根据宪法制定本法，综合保障代表依法行使职权、履行义务、发挥代表作用。 -/
@[legal_model] def art1StatutoryPurpose : LegalModel (PurposeAssessment → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 1) "1"
       "为保证全国人民代表大会和地方各级人民代表大会代表依法行使代表的职权，履行代表的义务，发挥代表作用，根据宪法，制定本法。"
     methods := [.literal]
     conclusion := "本法以宪法为依据，以保障代表依法行使职权、履行义务与发挥代表作用三项要素共同构成总则评价基准。"
     scopeNote := "仅形式化第1条所列宪法依据与三项保障目标的合取满足状态，不替代具体程序条文的独立要件。"
     externalFacts := ["是否符合宪法依据，以及相关制度安排是否满足依法行使职权、履行义务与发挥代表作用三项目标。"] },
   fun a => FactStatus.all [a.constitutionalBasis, a.exercisePowersLawfully, a.performDuties, a.playDeputyRole]⟩

theorem art1_purpose_iff (a : PurposeAssessment) :
    art1StatutoryPurpose.expected a = .established ↔
      a.constitutionalBasis = .established ∧
      a.exercisePowersLawfully = .established ∧
      a.performDuties = .established ∧
      a.playDeputyRole = .established := by
  rcases a with ⟨c, p, d, r⟩
  cases c <;> cases p <;> cases d <;> cases r <;> decide

/-! ## 第2条：选举产生、机关组成地位与五年任期多解释边界 -/

/-- 第2条第1—2款代表资格与所属权力机关组成地位的核验事实。 -/
@[legal_model] structure DeputyCompositionFacts where
  tier : OrganTier
  electedAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第2条第1—2款核验结果：第一项为最高国家权力机关组成人员资格，第二项为地方各级国家权力机关组成人员资格。 -/
@[legal_model] def art2CompositionStatus :
    LegalModel (DeputyCompositionFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 2) "2"
       "全国人民代表大会代表是最高国家权力机关组成人员，地方各级人民代表大会代表是地方各级国家权力机关组成人员。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 2) "1"
          "全国人民代表大会和地方各级人民代表大会代表依照法律规定选举产生。",
        .relatedProvision, "第1款要求代表须依照法律规定选举产生，作为组成人员身份前提。"⟩]
     conclusion := "依法选举产生后，全国人大代表属于最高国家权力机关组成人员，地方各级人大代表属于地方各级国家权力机关组成人员，两者互斥。"
     scopeNote := "仅核定第2条第1、2款下的组成人员类别归属，不判断具体选举程序是否有效。"
     externalFacts := ["代表是否依法选举产生及其所属人大层级。"] },
   fun f =>
     match f.tier with
     | .national => (f.electedAccordingToLaw, FactStatus.negated)
     | .localCountyPlus | .township => (FactStatus.negated, f.electedAccordingToLaw)⟩

theorem art2_composition_partition (f : DeputyCompositionFacts) :
    (art2CompositionStatus.expected f).1 = .established ↔
      f.tier = .national ∧ f.electedAccordingToLaw = .established := by
  rcases f with ⟨t, e⟩
  cases t <;> cases e <;> decide

theorem art2_local_composition_iff (f : DeputyCompositionFacts) :
    (art2CompositionStatus.expected f).2 = .established ↔
      f.tier ≠ .national ∧ f.electedAccordingToLaw = .established := by
  rcases f with ⟨t, e⟩
  cases t <;> cases e <;> decide

/-- 第2条第3款任期边界核验输入：本届第一次会议日期、下届第一次会议日期与查询日期。 -/
@[legal_model] structure TermQuery where
  currentFirstSession : Ymd
  nextFirstSession : Ymd
  queryDate : Ymd
  deriving DecidableEq, Repr

/-- 第2条第3款按公历“每届任期五年”计算无顺延的对应周年止日（调用 `CnLaw.Kernel.TimePeriod.computePeriodEnd`）。 -/
@[legal_model] def art2CalendarFiveYearEnd : LegalModel (Ymd → TimeOutcome Ymd) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 2) "3"
       "全国人民代表大会和地方各级人民代表大会代表每届任期五年，从每届本级人民代表大会举行第一次会议开始，到下届本级人民代表大会举行第一次会议为止。"
     methods := [.literal]
     conclusion := "按公历五年周年规则，从本届第一次会议日起计算五年对应日（闰日自动截齐至目标年2月28日），不采用固定天数折算。"
     scopeNote := "仅刻画“每届任期五年”的精确公历五年期限终点，需与“到下届本级人民代表大会举行第一次会议为止”的事件止点对照。"
     assumptions := ["使用公历周年对应日且不作节假日顺延。"]
     externalFacts := ["本届本级人民代表大会举行第一次会议的公历日期。"] },
   fun start => computePeriodEnd start (.years 5) .excludeStartDay .noRollover (fun _ => .unknown)⟩

/-- 第2条第3款事件止点读法：查询日期落入 `[本届第一次会议, 下届第一次会议)` 区间（闭开区间，下届第一次会议举行时本届任期止）。 -/
@[legal_model] def art2SessionBoundedInTerm : LegalModel (TermQuery → TimeOutcome Bool) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 2) "3"
       "全国人民代表大会和地方各级人民代表大会代表每届任期五年，从每届本级人民代表大会举行第一次会议开始，到下届本级人民代表大会举行第一次会议为止。"
     methods := [.literal, .constitutional]
     conclusion := "依“从每届本级人民代表大会举行第一次会议开始，到下届本级人民代表大会举行第一次会议为止”，任期实际起止以两届第一次会议日期界定。"
     scopeNote := "日期非法或下届第一次会议不晚于本届第一次会议时返回未决错误，不静默返回布尔值。"
     externalFacts := ["本届与下届本级人大第一次会议实际举行日期及核查日期。"] },
   fun q =>
     if !q.currentFirstSession.valid || !q.nextFirstSession.valid || !q.queryDate.valid then
       .unknown .invalidDate
     else if !q.currentFirstSession.lt q.nextFirstSession then
       .unknown .chronologyViolation
     else
       .determined (q.currentFirstSession.le q.queryDate && q.queryDate.lt q.nextFirstSession)⟩

/-- 第2条第3款公历五年读法：查询日期落入 `[本届第一次会议, 公历满五年日)` 区间。 -/
@[legal_model] def art2CalendarBoundedInTerm : LegalModel (TermQuery → TimeOutcome Bool) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 2) "3"
       "全国人民代表大会和地方各级人民代表大会代表每届任期五年，从每届本级人民代表大会举行第一次会议开始，到下届本级人民代表大会举行第一次会议为止。"
     methods := [.literal]
     conclusion := "按“每届任期五年”字面公历满五年界定任期终点，与下届第一次会议日期提前或推迟召开时可能出现边界分歧。"
     scopeNote := "仅用于与事件止点读法对照，不主张公历满五年可脱离下届第一次会议自动产生空窗期。"
     externalFacts := ["本届第一次会议实际日期与核查日期。"] },
   fun q =>
     if !q.currentFirstSession.valid || !q.nextFirstSession.valid || !q.queryDate.valid then
       .unknown .invalidDate
     else if !q.currentFirstSession.lt q.nextFirstSession then
       .unknown .chronologyViolation
     else
       match art2CalendarFiveYearEnd.expected q.currentFirstSession with
       | .unknown r => .unknown r
       | .determined fiveYearEnd =>
         .determined (q.currentFirstSession.le q.queryDate && q.queryDate.lt fiveYearEnd)⟩

/-- 第2条第3款并列候选解释：事件止点读法（宪政实务主线）与字面公历五年读法。 -/
@[legal_auxiliary "第2条第3款并列候选解释集合（对照已绑定的事件止点与公历五年两套法律模型，非原文明列范围）"]
def art2TermCandidates : List (Candidate TermQuery) :=
   [ { id := "art2_session_bounded"
       provisionId := "cn_02_023#art2.3"
       methods := [.literal, .constitutional]
       basis := { kind := .statutoryText
                  sourceTitle := "中华人民共和国全国人民代表大会和地方各级人民代表大会代表法（2025年修正）第2条第3款"
                  effectiveDate := some 20250312
                  scopeNote := "以两届第一次会议起止界定任期连续性。" }
       status := .admissibleOpen
       applies := fun q => q.currentFirstSession.valid = true ∧ q.nextFirstSession.valid = true ∧
         q.queryDate.valid = true ∧ q.currentFirstSession.lt q.nextFirstSession = true
       holds := fun q => art2SessionBoundedInTerm.expected q = .determined true },
     { id := "art2_calendar_five_years"
       provisionId := "cn_02_023#art2.3"
       methods := [.literal]
       basis := { kind := .statutoryText
                  sourceTitle := "中华人民共和国全国人民代表大会和地方各级人民代表大会代表法（2025年修正）第2条第3款"
                  effectiveDate := some 20250312
                  scopeNote := "严格按公历五年周年计算任期止日。" }
       status := .admissibleOpen
       applies := fun q => q.currentFirstSession.valid = true ∧ q.nextFirstSession.valid = true ∧
         q.queryDate.valid = true ∧ q.currentFirstSession.lt q.nextFirstSession = true
       holds := fun q => art2CalendarBoundedInTerm.expected q = .determined true } ]

/-- 闰年周年截齐定理：2024-02-29 开始的公历五年满期日为 2029-02-28，非闰年不越月。 -/
theorem art2_leap_year_five_year_clamp :
    art2CalendarFiveYearEnd.expected ⟨2024, 2, 29⟩ = .determined ⟨2029, 2, 28⟩ := by
  decide

/-- 任期起止多解释分歧定理：当下届第一次会议晚于公历五年周年召开（例如 2023-03-05 至 2028-03-10，查 2028-03-06），
事件止点读法与公历五年读法在共同有效域上严格分歧（`DisagreeOn`）。 -/
theorem art2_term_readings_diverge :
    DisagreeOn
      (fun q => q.currentFirstSession.valid = true ∧ q.nextFirstSession.valid = true ∧
        q.queryDate.valid = true ∧ q.currentFirstSession.lt q.nextFirstSession = true)
      (fun q => art2SessionBoundedInTerm.expected q = .determined true)
      (fun q => art2CalendarBoundedInTerm.expected q = .determined true) := by
  refine ⟨⟨⟨2023, 3, 5⟩, ⟨2028, 3, 10⟩, ⟨2028, 3, 6⟩⟩, ?_, ?_⟩
  · decide
  · left
    constructor <;> decide

theorem art2_session_invalid_date (q : TermQuery)
    (h : q.currentFirstSession.valid = false ∨ q.nextFirstSession.valid = false ∨ q.queryDate.valid = false) :
    art2SessionBoundedInTerm.expected q = .unknown .invalidDate := by
  rcases h with h | h | h <;> simp [art2SessionBoundedInTerm, h]

/-- 第2条第3款两套任期入口全称闭开区间与异常刻画定理：
对任意 `q : TermQuery`，完整连接 `art2SessionBoundedInTerm`（事件止点读法）与 `art2CalendarBoundedInTerm`（公历五年读法）至各自闭开区间与异常分支：
1. 任一日期非法时，两入口均返回 `.unknown .invalidDate`；
2. 三日期均合法且下届第一次会议不晚于本届第一次会议（含同日，`q.currentFirstSession.lt q.nextFirstSession = false`）时，两入口均返回 `.unknown .chronologyViolation`；
3. 三日期均合法且 `q.currentFirstSession.lt q.nextFirstSession = true` 的有效域内：
   - 事件止点入口精确返回 `.determined (q.currentFirstSession.le q.queryDate && q.queryDate.lt q.nextFirstSession)`（半开区间 `[本届, 下届)`）；
   - 公历五年入口按独立公历五年终点计算结果分流：若 `computePeriodEnd q.currentFirstSession (.years 5) .excludeStartDay .noRollover (fun _ => .unknown)` 返回 `.unknown r`，则原样透传 `.unknown r`；若返回 `.determined fiveYearEnd`，则精确返回 `.determined (q.currentFirstSession.le q.queryDate && q.queryDate.lt fiveYearEnd)`（半开区间 `[本届, 公历五年周年日)`）。 -/
theorem art2_term_entries_complete_spec (q : TermQuery) :
    ((q.currentFirstSession.valid = false ∨ q.nextFirstSession.valid = false ∨ q.queryDate.valid = false) →
      art2SessionBoundedInTerm.expected q = .unknown .invalidDate ∧
      art2CalendarBoundedInTerm.expected q = .unknown .invalidDate) ∧
    ((q.currentFirstSession.valid = true ∧ q.nextFirstSession.valid = true ∧ q.queryDate.valid = true ∧
      q.currentFirstSession.lt q.nextFirstSession = false) →
      art2SessionBoundedInTerm.expected q = .unknown .chronologyViolation ∧
      art2CalendarBoundedInTerm.expected q = .unknown .chronologyViolation) ∧
    ((q.currentFirstSession.valid = true ∧ q.nextFirstSession.valid = true ∧ q.queryDate.valid = true ∧
      q.currentFirstSession.lt q.nextFirstSession = true) →
      art2SessionBoundedInTerm.expected q =
        .determined (q.currentFirstSession.le q.queryDate && q.queryDate.lt q.nextFirstSession) ∧
      (∀ r, computePeriodEnd q.currentFirstSession (.years 5) .excludeStartDay .noRollover (fun _ => .unknown) = .unknown r →
        art2CalendarBoundedInTerm.expected q = .unknown r) ∧
      (∀ fiveYearEnd, computePeriodEnd q.currentFirstSession (.years 5) .excludeStartDay .noRollover (fun _ => .unknown) = .determined fiveYearEnd →
        art2CalendarBoundedInTerm.expected q =
          .determined (q.currentFirstSession.le q.queryDate && q.queryDate.lt fiveYearEnd))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases h with h | h | h <;> simp [art2SessionBoundedInTerm, art2CalendarBoundedInTerm, h]
  · rintro ⟨hv1, hv2, hv3, hlt⟩
    simp [art2SessionBoundedInTerm, art2CalendarBoundedInTerm, hv1, hv2, hv3, hlt]
  · rintro ⟨hv1, hv2, hv3, hlt⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [art2SessionBoundedInTerm, hv1, hv2, hv3, hlt]
    · intro r hr
      simp [art2CalendarBoundedInTerm, art2CalendarFiveYearEnd, hv1, hv2, hv3, hlt, hr]
    · intro fiveYearEnd hfe
      simp [art2CalendarBoundedInTerm, art2CalendarFiveYearEnd, hv1, hv2, hv3, hlt, hfe]

/-- 第2条第3款任期止点与同日时序异常回归对照：2023-03-05 至 2028-03-10，事件说 3 月 9 日是、10 日否；
周年说 3 月 4 日是、5 日否；两届同为 2025-03-01 时两入口均报 `.unknown .chronologyViolation`。 -/
example :
    art2SessionBoundedInTerm.expected ⟨⟨2023, 3, 5⟩, ⟨2028, 3, 10⟩, ⟨2028, 3, 9⟩⟩ = .determined true ∧
    art2SessionBoundedInTerm.expected ⟨⟨2023, 3, 5⟩, ⟨2028, 3, 10⟩, ⟨2028, 3, 10⟩⟩ = .determined false ∧
    art2CalendarBoundedInTerm.expected ⟨⟨2023, 3, 5⟩, ⟨2028, 3, 10⟩, ⟨2028, 3, 4⟩⟩ = .determined true ∧
    art2CalendarBoundedInTerm.expected ⟨⟨2023, 3, 5⟩, ⟨2028, 3, 10⟩, ⟨2028, 3, 5⟩⟩ = .determined false ∧
    art2SessionBoundedInTerm.expected ⟨⟨2025, 3, 1⟩, ⟨2025, 3, 1⟩, ⟨2025, 3, 1⟩⟩ = .unknown .chronologyViolation ∧
    art2CalendarBoundedInTerm.expected ⟨⟨2025, 3, 1⟩, ⟨2025, 3, 1⟩, ⟨2025, 3, 1⟩⟩ = .unknown .chronologyViolation := by
  decide

/-! ## 第3—6条：政治指导、制度使命、人民中心与宪法忠诚 -/

/-- 第3条代表参加行使国家权力的核心遵循要素。 -/
@[legal_model] structure Art3GuidanceFacts where
  upholdsPartyLeadership : FactStatus
  followsConstitutionalAndStatutoryPowers : FactStatus
  followsDemocraticCentralism : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3ExercisePrinciple : LegalModel (Art3GuidanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 3) "1"
       "全国人民代表大会和地方各级人民代表大会代表应当坚持中国共产党的领导，坚持以马克思列宁主义、毛泽东思想、邓小平理论、“三个代表”重要思想、科学发展观、习近平新时代中国特色社会主义思想为指导，坚定不移走中国特色社会主义政治发展道路，依照宪法和法律赋予本级人民代表大会的各项职权，遵循民主集中制原则，参加行使国家权力。"
     methods := [.literal]
     conclusion := "代表参加行使国家权力须同时坚持党的领导、依照宪法法律赋予本级人大的职权并遵循民主集中制原则。"
     scopeNote := "将政治与原则性要求抽象为外部可核验的三值前提，不自动裁断具体言行是否违宪违法。"
     externalFacts := ["坚持党的领导、依法按本级人大职权履职、遵循民主集中制原则的事实评估。"] },
   fun f => FactStatus.all [f.upholdsPartyLeadership, f.followsConstitutionalAndStatutoryPowers, f.followsDemocraticCentralism]⟩

theorem art3_principle_iff (f : Art3GuidanceFacts) :
    art3ExercisePrinciple.expected f = .established ↔
      f.upholdsPartyLeadership = .established ∧
      f.followsConstitutionalAndStatutoryPowers = .established ∧
      f.followsDemocraticCentralism = .established := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- 第4条明列的各级人大及其常委会“四个机关”建设定位。 -/
@[legal_model, legal_non_action] inductive FourOrganRole where
  | politicalOrgan
  | statePowerOrgan
  | workingOrgan
  | representativeOrgan
  deriving DecidableEq, Repr

@[legal_model] def art4FourOrganList : LegalModel (List FourOrganRole) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 4) "1"
       "全国人民代表大会和地方各级人民代表大会代表应当以坚持好、完善好、运行好人民代表大会制度为己任，做到政治坚定、服务人民、尊崇法治、发扬民主、勤勉尽责，为各级人民代表大会及其常务委员会建设自觉坚持中国共产党领导的政治机关、保证人民当家作主的国家权力机关、全面担负宪法法律赋予的各项职责的工作机关、始终同人民群众保持密切联系的代表机关而积极履职。"
     methods := [.literal]
     conclusion := "第4条明确各级人大及其常委会建设政治机关、国家权力机关、工作机关、代表机关四重定位。"
     scopeNote := "仅明列第4条所列“四个机关”类别，不替代具体履职考核标准。" },
   [.politicalOrgan, .statePowerOrgan, .workingOrgan, .representativeOrgan]⟩

@[legal_model] def art4FourOrganMapping : LegalModel.EnumerationMapping art4FourOrganList where
  entries := [
    ("政治机关", [.politicalOrgan]),
    ("国家权力机关", [.statePowerOrgan]),
    ("工作机关", [.workingOrgan]),
    ("代表机关", [.representativeOrgan])]

/-- 第4条代表积极履职的多维度评估事实。 -/
@[legal_model] structure Art4DutyFacts where
  upholdsCongressSystem : FactStatus
  meetsFiveQualities : FactStatus
  supportsRole : FourOrganRole → FactStatus

@[legal_model] def art4SystemMandate : LegalModel (Art4DutyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 4) "1"
       "全国人民代表大会和地方各级人民代表大会代表应当以坚持好、完善好、运行好人民代表大会制度为己任，做到政治坚定、服务人民、尊崇法治、发扬民主、勤勉尽责，为各级人民代表大会及其常务委员会建设自觉坚持中国共产党领导的政治机关、保证人民当家作主的国家权力机关、全面担负宪法法律赋予的各项职责的工作机关、始终同人民群众保持密切联系的代表机关而积极履职。"
     methods := [.literal]
     conclusion := "代表积极履职需同时满足坚持完善运行人民代表大会制度、具备五项基本素质并服务于“四个机关”全部建设定位。"
     scopeNote := "四项机关定位缺一则整体履职评价不为已证实。"
     externalFacts := ["对坚持完善运行人大制度、五项基本素质及四个机关建设贡献的外部评估。"] },
   fun f =>
     let rolesOk := art4FourOrganList.expected.foldr (fun r acc => (f.supportsRole r).and acc) .established
     (f.upholdsCongressSystem.and f.meetsFiveQualities).and rolesOk⟩

theorem art4_mandate_iff (f : Art4DutyFacts) :
    art4SystemMandate.expected f = .established ↔
      f.upholdsCongressSystem = .established ∧
      f.meetsFiveQualities = .established ∧
      f.supportsRole .politicalOrgan = .established ∧
      f.supportsRole .statePowerOrgan = .established ∧
      f.supportsRole .workingOrgan = .established ∧
      f.supportsRole .representativeOrgan = .established := by
  rcases f with ⟨u, m, s⟩
  simp only [art4SystemMandate, art4FourOrganList, List.foldr,
    FactStatus.and_eq_established_iff, FactStatus.and_established, and_assoc]

/-- 第5条：以人民为中心、全过程人民民主、密切联系群众、代表人民利益意志与自觉接受人民监督。 -/
@[legal_model] structure Art5PeopleFacts where
  peopleCentered : FactStatus
  wholeProcessDemocracy : FactStatus
  closeTiesWithPeople : FactStatus
  faithfullyRepresentsPeople : FactStatus
  acceptsSupervision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5PeopleMandate : LegalModel (Art5PeopleFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 5) "1"
       "全国人民代表大会和地方各级人民代表大会代表应当坚持以人民为中心，践行全过程人民民主，始终同人民群众保持密切联系，忠实代表人民的利益和意志，自觉接受人民监督。"
     methods := [.literal]
     conclusion := "第5条设定五项并列的代表人民性义务，缺一则整体义务未完全确立。"
     scopeNote := "仅核验第5条所列五项要件的合取状态。"
     externalFacts := ["代表在联系群众、反映意志与接受监督方面的实际履职事实。"] },
   fun f => FactStatus.all [f.peopleCentered, f.wholeProcessDemocracy, f.closeTiesWithPeople,
     f.faithfullyRepresentsPeople, f.acceptsSupervision]⟩

theorem art5_people_mandate_iff (f : Art5PeopleFacts) :
    art5PeopleMandate.expected f = .established ↔
      f.peopleCentered = .established ∧ f.wholeProcessDemocracy = .established ∧
      f.closeTiesWithPeople = .established ∧ f.faithfullyRepresentsPeople = .established ∧
      f.acceptsSupervision = .established := by
  rcases f with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- 第6条：忠于宪法、弘扬宪法精神、维护宪法权威与维护社会主义法制统一和尊严。 -/
@[legal_model] structure Art6ConstitutionalFacts where
  loyalToConstitution : FactStatus
  promotesConstitutionalSpirit : FactStatus
  upholdsConstitutionalAuthority : FactStatus
  upholdsLegalUnityAndDignity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6ConstitutionalLoyalty : LegalModel (Art6ConstitutionalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 6) "1"
       "全国人民代表大会和地方各级人民代表大会代表应当忠于宪法，弘扬宪法精神，维护宪法权威，维护社会主义法制的统一和尊严，为推进全面依法治国、建设更高水平的社会主义法治国家贡献力量。"
     methods := [.literal]
     conclusion := "代表须同时履行忠于宪法、弘扬宪法精神、维护宪法权威与维护社会主义法制统一和尊严四项核心法治义务。"
     scopeNote := "仅形式化第6条所列核心宪法义务要件。"
     externalFacts := ["代表在宪法实施与法制统一方面的履职事实。"] },
   fun f => FactStatus.all [f.loyalToConstitution, f.promotesConstitutionalSpirit,
     f.upholdsConstitutionalAuthority, f.upholdsLegalUnityAndDignity]⟩

theorem art6_loyalty_iff (f : Art6ConstitutionalFacts) :
    art6ConstitutionalLoyalty.expected f = .established ↔
      f.loyalToConstitution = .established ∧ f.promotesConstitutionalSpirit = .established ∧
      f.upholdsConstitutionalAuthority = .established ∧ f.upholdsLegalUnityAndDignity = .established := by
  rcases f with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ## 第7条与第8条：代表八项权利、八项义务及免责作用域正交定理 -/

/-- 第7条明列的代表八项权利（含第8项法律规定的其他权利开放兜底）。 -/
@[legal_model, legal_non_action] inductive DeputyRight where
  | attendAndDeliberate
  | jointlyProposeMotions
  | submitSuggestions
  | participateInElections
  | participateInVotes
  | joinOrganizedRecessActivities
  | obtainInfoAndGuarantees
  | otherStatutoryRights
  deriving DecidableEq, Repr

@[legal_model] def art7RightList : LegalModel (List DeputyRight) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 7) "1"
       "代表享有下列权利：\n（一）出席本级人民代表大会会议，参加审议各项议案、报告和其他议题，发表意见；\n（二）依法联名提出议案、质询案、罢免案等；\n（三）提出对各方面工作的建议、批评和意见；\n（四）参加本级人民代表大会的各项选举；\n（五）参加本级人民代表大会的各项表决；\n（六）参加本级人民代表大会闭会期间统一组织的履职活动；\n（七）获得依法履职所需的信息资料和各项保障；\n（八）法律规定的其他权利。"
     methods := [.literal]
     conclusion := "第7条完整列举七项具体代表权利，并以第（八）项保留其他法律规定的权利。"
     scopeNote := "第（八）项作为法定开放兜底项保留，须另有法律明文授权方可成立。" },
   [.attendAndDeliberate, .jointlyProposeMotions, .submitSuggestions, .participateInElections,
    .participateInVotes, .joinOrganizedRecessActivities, .obtainInfoAndGuarantees, .otherStatutoryRights]⟩

@[legal_model] def art7RightMapping : LegalModel.EnumerationMapping art7RightList where
  entries := [
    ("出席本级人民代表大会会议，参加审议各项议案、报告和其他议题，发表意见", [.attendAndDeliberate]),
    ("依法联名提出议案、质询案、罢免案等", [.jointlyProposeMotions]),
    ("提出对各方面工作的建议、批评和意见", [.submitSuggestions]),
    ("参加本级人民代表大会的各项选举", [.participateInElections]),
    ("参加本级人民代表大会的各项表决", [.participateInVotes]),
    ("参加本级人民代表大会闭会期间统一组织的履职活动", [.joinOrganizedRecessActivities]),
    ("获得依法履职所需的信息资料和各项保障", [.obtainInfoAndGuarantees]),
    ("法律规定的其他权利", [.otherStatutoryRights])]

/-- 第7条单次权利行使核验：须已核定有效代表身份（未暂停履职且未终止资格）；
第（八）项另须具备明确其他法律授权依据。 -/
@[legal_model] def art7RightEntitlement :
    LegalModel (FactStatus → FactStatus → DeputyRight → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 7) "1"
       "代表享有下列权利：\n（一）出席本级人民代表大会会议，参加审议各项议案、报告和其他议题，发表意见；\n（二）依法联名提出议案、质询案、罢免案等；\n（三）提出对各方面工作的建议、批评和意见；\n（四）参加本级人民代表大会的各项选举；\n（五）参加本级人民代表大会的各项表决；\n（六）参加本级人民代表大会闭会期间统一组织的履职活动；\n（七）获得依法履职所需的信息资料和各项保障；\n（八）法律规定的其他权利。"
     methods := [.literal, .systematic]
     conclusion := "具备有效代表资格且未处于暂停执行职务状态时，依法享有前七项明列权利；主张第（八）项须另核明具体法律授权。"
     scopeNote := "仅核权利主体资格与第（八）项额外授权门槛，联名人数、会期规则等具体程序条件见第二、三章。"
     externalFacts := ["有效代表身份、未暂停执行职务状态，及主张第（八）项时的具体法律依据。"] },
   fun activeDeputy notSuspended right otherLawBasis =>
     let base := activeDeputy.and notSuspended
     match right with
     | .otherStatutoryRights => base.and otherLawBasis
     | _ => base⟩

theorem art7_enumerated_right_iff (d s b : FactStatus) (r : DeputyRight) (h : r ≠ .otherStatutoryRights) :
    art7RightEntitlement.expected d s r b = .established ↔
      d = .established ∧ s = .established := by
  cases r with
  | otherStatutoryRights => contradiction
  | _ => cases d <;> cases s <;> simp [art7RightEntitlement, FactStatus.and]

theorem art7_catchall_requires_other_law (d s b : FactStatus) :
    art7RightEntitlement.expected d s .otherStatutoryRights b = .established ↔
      d = .established ∧ s = .established ∧ b = .established := by
  cases d <;> cases s <;> cases b <;> decide

/-- 第8条明列的代表八项义务（含第8项法律规定的其他义务开放兜底）。 -/
@[legal_model, legal_non_action] inductive DeputyObligation where
  | observeLawAndSecrets
  | attendAndObserveDiscipline
  | publicizeSessionSpirit
  | joinInspectionAndResearch
  | strengthenLearningAndResearch
  | maintainCloseConstituentTies
  | practiceValuesAndIntegrity
  | otherStatutoryObligations
  deriving DecidableEq, Repr

@[legal_model] def art8ObligationList : LegalModel (List DeputyObligation) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 8) "1"
       "代表应当履行下列义务：\n（一）模范地遵守宪法和法律，保守国家秘密，在自己参加的生产、工作和社会活动中，协助宪法和法律的实施；\n（二）按时出席本级人民代表大会会议，认真审议各项议案、报告和其他议题，发表意见，参加选举和表决，遵守会议纪律，做好会议期间的各项工作；\n（三）带头宣传贯彻本级人民代表大会会议精神；\n（四）积极参加统一组织的视察、专题调研、执法检查等履职活动；\n（五）加强履职学习和调查研究，不断提高履职能力；\n（六）与原选区选民或者原选举单位和人民群众保持密切联系，听取和反映他们的意见和要求，努力为人民服务；\n（七）带头践行社会主义核心价值观，铸牢中华民族共同体意识，自觉遵守社会公德，廉洁自律，公道正派，勤勉尽责；\n（八）法律规定的其他义务。"
     methods := [.literal]
     conclusion := "第8条规定七项具体代表义务并以第（八）项涵盖其他法律规定的义务。"
     scopeNote := "第（八）项须依具体法律规定核验。" },
   [.observeLawAndSecrets, .attendAndObserveDiscipline, .publicizeSessionSpirit,
    .joinInspectionAndResearch, .strengthenLearningAndResearch, .maintainCloseConstituentTies,
    .practiceValuesAndIntegrity, .otherStatutoryObligations]⟩

@[legal_model] def art8ObligationMapping : LegalModel.EnumerationMapping art8ObligationList where
  entries := [
    ("模范地遵守宪法和法律", [.observeLawAndSecrets]),
    ("按时出席本级人民代表大会会议", [.attendAndObserveDiscipline]),
    ("带头宣传贯彻本级人民代表大会会议精神", [.publicizeSessionSpirit]),
    ("视察、专题调研、执法检查", [.joinInspectionAndResearch]),
    ("加强履职学习和调查研究", [.strengthenLearningAndResearch]),
    ("与原选区选民或者原选举单位", [.maintainCloseConstituentTies]),
    ("带头践行社会主义核心价值观", [.practiceValuesAndIntegrity]),
    ("法律规定的其他义务", [.otherStatutoryObligations])]

/-- 第8条义务履行与第38条会议发言表决免责的作用域区分记录。 -/
@[legal_model] structure ObligationCompliance where
  complied : DeputyObligation → FactStatus
  inCongressMeetingSpeechOrVote : FactStatus

/-- 第8条全部明列义务的整体履行核验，及与第38条免责边界的对照明细：
第一项核查全部八项义务是否均已履行；第二项核查非会议发言/表决行为的违约是否脱离第38条免责保护。 -/
@[legal_model] def art8ComplianceAndImmunityBoundary :
    LegalModel (ObligationCompliance → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 8) "1"
       "代表应当履行下列义务：\n（一）模范地遵守宪法和法律，保守国家秘密，在自己参加的生产、工作和社会活动中，协助宪法和法律的实施；\n（二）按时出席本级人民代表大会会议，认真审议各项议案、报告和其他议题，发表意见，参加选举和表决，遵守会议纪律，做好会议期间的各项工作；\n（三）带头宣传贯彻本级人民代表大会会议精神；\n（四）积极参加统一组织的视察、专题调研、执法检查等履职活动；\n（五）加强履职学习和调查研究，不断提高履职能力；\n（六）与原选区选民或者原选举单位和人民群众保持密切联系，听取和反映他们的意见和要求，努力为人民服务；\n（七）带头践行社会主义核心价值观，铸牢中华民族共同体意识，自觉遵守社会公德，廉洁自律，公道正派，勤勉尽责；\n（八）法律规定的其他义务。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 38) "1"
          "代表在人民代表大会各种会议上的发言和表决，不受法律追究。",
        .relatedProvision, "第38条免责仅覆盖在人大会议上的发言和表决，不消除代表履行第8条义务及接受政治监督的责任。"⟩]
     conclusion := "第8条设定的全部义务与第38条会议发言表决不受法律追究并行不悖：守法保密等义务全场景适用，第38条仅豁免人大会议上的发言和表决法律追究，不豁免会外违约或选民/选举单位依法罢免。"
     scopeNote := "用于澄清自动初筛中第8条与第38条的表面张力线索，不代替个案保密或法律责任裁断。"
     externalFacts := ["各项义务实际履行情况及涉案行为是否属于人大会议上的发言或表决。"] },
   fun c =>
     let allOk := art8ObligationList.expected.foldr (fun o acc => (c.complied o).and acc) .established
     let nonMeetingBreachExposed := allOk.not.and c.inCongressMeetingSpeechOrVote.not
     (allOk, nonMeetingBreachExposed)⟩

/-- 非矛盾与边界定理：代表可同时完整履行第8条全部义务并受第38条保护；而会外违反保密等义务时不受第38条豁免。 -/
theorem art8_compatible_with_art38_and_nonmeeting_breach :
    art8ComplianceAndImmunityBoundary.expected ⟨fun _ => .established, .established⟩ = (.established, .negated) ∧
    art8ComplianceAndImmunityBoundary.expected
      ⟨fun o => if o == .observeLawAndSecrets then .negated else .established, .negated⟩ =
      (.negated, .established) := by
  decide

theorem art8_all_obligations_iff (c : ObligationCompliance) :
    ((art8ComplianceAndImmunityBoundary.expected c).1 = .established ↔
      ∀ o ∈ art8ObligationList.expected, c.complied o = .established) ∧
    ((art8ComplianceAndImmunityBoundary.expected c).2 = .established ↔
      (art8ComplianceAndImmunityBoundary.expected c).1 = .negated ∧
      c.inCongressMeetingSpeechOrVote = .negated) := by
  rcases c with ⟨f, m⟩
  constructor
  · simp only [art8ComplianceAndImmunityBoundary, art8ObligationList, List.foldr,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      FactStatus.and_eq_established_iff, and_true]
  · simp only [art8ComplianceAndImmunityBoundary]
    generalize art8ObligationList.expected.foldr (fun o acc => (f o).and acc) .established = allOk
    cases allOk <;> cases m <;> decide

/-! ## 第9条：执行代表职务的范围、保障与优先履职规则 -/

/-- 第9条第1款界定的执行代表职务两类时段场景。 -/
@[legal_model, legal_non_action] inductive DutyPhase where
  | inSessionWork
  | recessActivity
  deriving DecidableEq, Repr

@[legal_model] def art9DutyPhaseList : LegalModel (List DutyPhase) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 9) "1"
       "代表依照本法的规定在本级人民代表大会会议期间的工作和在本级人民代表大会闭会期间的活动，都是执行代表职务。"
     methods := [.literal]
     conclusion := "依法开展的会期工作与闭会期间活动均同等构成执行代表职务。"
     scopeNote := "须以依照本法规定为前提。" },
   [.inSessionWork, .recessActivity]⟩

@[legal_model] def art9DutyPhaseMapping : LegalModel.EnumerationMapping art9DutyPhaseList where
  entries := [
    ("在本级人民代表大会会议期间的工作", [.inSessionWork]),
    ("在本级人民代表大会闭会期间的活动", [.recessActivity])]

/-- 第9条第1—3款核验事实：时段、是否依法开展、是否触发统一组织/出席会议、是否妥善安排本职并优先履职。 -/
@[legal_model] structure Art9DutyFacts where
  phase : DutyPhase
  underThisLaw : FactStatus
  attendingSessionOrOrganizedRecess : FactStatus
  arrangedOwnWork : FactStatus
  prioritizedDeputyDuty : FactStatus
  deriving DecidableEq, Repr

/-- 第9条：第一项判断构成执行代表职务（并触发第2款国家与社会保障）；第二项判断第3款优先执行代表职务义务是否满足。 -/
@[legal_model] def art9PerformingDuty : LegalModel (Art9DutyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 9) "3"
       "代表不脱离各自的生产和工作。代表出席本级人民代表大会会议，参加闭会期间统一组织的履职活动，应当安排好本人的生产和工作，优先执行代表职务。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 9) "1"
          "代表依照本法的规定在本级人民代表大会会议期间的工作和在本级人民代表大会闭会期间的活动，都是执行代表职务。",
        .relatedProvision, "第1款界定执行代表职务的统一外延。"⟩,
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 9) "2"
          "国家和社会为代表执行代表职务提供保障。",
        .relatedProvision, "第2款规定执行代表职务享有国家和社会保障。"⟩]
     conclusion := "依法进行的会期工作和闭会活动均构成执行代表职务；出席本级会议或参加闭会统一组织活动时，须安排好个人生产工作并优先执行代表职务。"
     scopeNote := "非统一组织的日常个人活动不自动触发第3款优先履职冲突规则。"
     externalFacts := ["活动是否依法进行、是否属于出席会议或闭会统一组织活动、个人生产工作安排及履职优先状态。"] },
   fun f =>
     let isDuty := if art9DutyPhaseList.expected.contains f.phase then f.underThisLaw else .undetermined
     let priorityOk := f.attendingSessionOrOrganizedRecess.not.or (f.arrangedOwnWork.and f.prioritizedDeputyDuty)
     (isDuty, priorityOk)⟩

theorem art9_duty_and_priority_iff (f : Art9DutyFacts) :
    (art9PerformingDuty.expected f).1 = .established ↔ f.underThisLaw = .established := by
  rcases f with ⟨p, u, a, w, pr⟩
  cases p <;> cases u <;> simp [art9PerformingDuty, art9DutyPhaseList]

theorem art9_priority_when_scheduled (p : DutyPhase) (u w pr : FactStatus) :
    (art9PerformingDuty.expected ⟨p, u, .established, w, pr⟩).2 = .established ↔
      w = .established ∧ pr = .established := by
  cases p <;> cases w <;> cases pr <;> simp [art9PerformingDuty, FactStatus.or, FactStatus.not, FactStatus.and]

theorem art9_performing_duty_complete_iff (f : Art9DutyFacts) :
    (art9PerformingDuty.expected f).1 = f.underThisLaw ∧
    ((art9PerformingDuty.expected f).2 = .established ↔
      f.attendingSessionOrOrganizedRecess = .negated ∨
      (f.arrangedOwnWork = .established ∧ f.prioritizedDeputyDuty = .established)) := by
  rcases f with ⟨p, u, a, w, pr⟩
  cases p <;> cases u <;> cases a <;> cases w <;> cases pr <;> decide

/-! ## 第10—12条：选民/选举单位监督、机关联系义务与代表工作委员会设置 -/

/-- 第10条监督主体类别：直接选举对应原选区选民，间接选举对应原选举单位。 -/
@[legal_model, legal_non_action] inductive SupervisionSource where
  | originalConstituencyVoters
  | originalElectoralUnit
  deriving DecidableEq, Repr

@[legal_model] def art10SupervisorList : LegalModel (List SupervisionSource) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 10) "1"
       "代表受原选区选民或者原选举单位的监督。"
     methods := [.literal]
     conclusion := "代表分别按直接选举与间接选举来源接受原选区选民或者原选举单位监督。"
     scopeNote := "具体选举方式依《选举法》确定。" },
   [.originalConstituencyVoters, .originalElectoralUnit]⟩

@[legal_model] def art10SupervisorMapping : LegalModel.EnumerationMapping art10SupervisorList where
  entries := [
    ("原选区选民", [.originalConstituencyVoters]),
    ("原选举单位", [.originalElectoralUnit])]

/-- 第10条：检查监督主体是否与代表的产生路径（是否由选民直接选举）匹配。 -/
@[legal_model] def art10SupervisionMatch :
    LegalModel (FactStatus → SupervisionSource → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 10) "1"
       "代表受原选区选民或者原选举单位的监督。"
     methods := [.literal, .systematic]
     conclusion := "直接选举产生的代表受原选区选民监督，间接选举产生的代表受原选举单位监督；选举方式不明时结果未定。"
     scopeNote := "仅判断监督渠道匹配，不替代罢免或报告履职的具体程序。"
     externalFacts := ["该级代表是否由选民直接选举产生。"] },
   fun directlyElected source =>
     match directlyElected, source with
     | .established, .originalConstituencyVoters => .established
     | .established, .originalElectoralUnit => .negated
     | .negated, .originalElectoralUnit => .established
     | .negated, .originalConstituencyVoters => .negated
     | .undetermined, _ => .undetermined⟩

/-- 第10条监督渠道完整 3×2 三态刻画：同时证明匹配肯定、已知不匹配否定及选举方式不明保持未定。 -/
theorem art10_supervision_match_iff (d : FactStatus) (s : SupervisionSource) :
    (art10SupervisionMatch.expected d s = .established ↔
      (d = .established ∧ s = .originalConstituencyVoters) ∨
      (d = .negated ∧ s = .originalElectoralUnit)) ∧
    (art10SupervisionMatch.expected d s = .negated ↔
      (d = .established ∧ s = .originalElectoralUnit) ∨
      (d = .negated ∧ s = .originalConstituencyVoters)) ∧
    (art10SupervisionMatch.expected d s = .undetermined ↔ d = .undetermined) := by
  cases d <;> cases s <;> decide

/-- 第11条第2款明列须加强同代表联系的四类国家机关。 -/
@[legal_model, legal_non_action] inductive LiaisonStateOrgan where
  | peoplesGovernment
  | supervisoryCommission
  | peoplesCourt
  | peoplesProcuratorate
  deriving DecidableEq, Repr

@[legal_model] def art11StateOrganList : LegalModel (List LiaisonStateOrgan) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 11) "2"
       "各级人民政府、监察委员会、人民法院、人民检察院应当加强同代表的联系，听取代表的意见和建议，加强和改进各方面工作。"
     methods := [.literal]
     conclusion := "第11条第2款明列“一府一委两院”四类国家机关均负有联系代表与听取意见建议的义务。"
     scopeNote := "具体某层级是否设监察委员会、法院、检察院须结合宪法与相关组织法核实。" },
   [.peoplesGovernment, .supervisoryCommission, .peoplesCourt, .peoplesProcuratorate]⟩

@[legal_model] def art11StateOrganMapping : LegalModel.EnumerationMapping art11StateOrganList where
  entries := [
    ("人民政府", [.peoplesGovernment]),
    ("监察委员会", [.supervisoryCommission]),
    ("人民法院", [.peoplesCourt]),
    ("人民检察院", [.peoplesProcuratorate])]

@[legal_model, legal_organization_use] def art11StateOrganRefs :
    OrganizationReferences art11StateOrganMapping :=
  ⟨fun
    | .peoplesCourt => some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleCourtType)
    | .peoplesProcuratorate => some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleProcuratorateType)
    | _ => none⟩

/-- 第11条第1—2款综合联系义务核验：第一项按层级分别核查常委会（县级以上）或主席团（乡镇）的联系支持义务；
第二项核查“一府一委两院”中具体机关是否履行加强联系并听取意见建议的义务。 -/
@[legal_model] def art11LiaisonDuties :
    LegalModel (OrganTier → FactStatus → FactStatus → LiaisonStateOrgan → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 11) "1"
       "县级以上的各级人民代表大会常务委员会和乡、民族乡、镇的人民代表大会主席团应当密切同代表的联系，丰富代表联系人民群众的内容和形式，加强代表工作能力建设，支持和保障代表依法履职，充分发挥代表作用。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 11) "2"
          "各级人民政府、监察委员会、人民法院、人民检察院应当加强同代表的联系，听取代表的意见和建议，加强和改进各方面工作。",
        .relatedProvision, "第2款对一府一委两院课以加强同代表联系并听取意见建议的义务。"⟩]
     conclusion := "县级以上由本级人大常委会、乡镇由本级人大主席团履行联系与支持代表义务；同时各级政府、监委、法院、检察院均须加强联系并听取意见建议。"
     scopeNote := "分别核查人大组织渠道与一府一委两院渠道，不以一方履职替代另一方。"
     externalFacts := ["人大层级、常委会或主席团履职事实、目标国家机关加强联系与听取意见建议事实。"] },
   fun tier scFulfilled presidiumFulfilled organ strengthened heard =>
     let congressSide := if tier.isCountyPlus then scFulfilled else presidiumFulfilled
     let organSide := if art11StateOrganList.expected.contains organ then strengthened.and heard else .undetermined
     (congressSide, organSide)⟩

theorem art11_township_uses_presidium (sc pr s h : FactStatus) (o : LiaisonStateOrgan) :
    art11LiaisonDuties.expected .township sc pr o s h = (pr, s.and h) := by
  cases o <;> rfl

theorem art11_county_plus_uses_sc (t : OrganTier) (ht : t ≠ .township)
    (sc pr s h : FactStatus) (o : LiaisonStateOrgan) :
    art11LiaisonDuties.expected t sc pr o s h = (sc, s.and h) := by
  cases t with
  | township => contradiction
  | _ => cases o <;> rfl

/-- 第12条：县级以上各级人大常委会必须设立代表工作委员会作为工作机构；乡镇不设常委会，不适用本条设立义务。 -/
@[legal_model] def art12DeputyWorkCommittee :
    LegalModel (OrganTier → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_023", "2025-03-12"⟩ (.ordinary 12) "1"
       "县级以上的各级人民代表大会常务委员会设立代表工作委员会，作为常务委员会的工作机构。"
     methods := [.literal]
     conclusion := "县级以上各级人大常委会须设立代表工作委员会作为工作机构；乡、民族乡、镇不设人大常委会，无此设立义务。"
     scopeNote := "第一项表示是否负有法定设立义务，第二项表示在负有义务前提下是否已设立工作机构。"
     externalFacts := ["人大层级及本级人大常委会是否已设立代表工作委员会。"] },
   fun tier committeeEstablished =>
     if tier.isCountyPlus then (.established, committeeEstablished) else (.negated, .negated)⟩

theorem art12_committee_required_iff (t : OrganTier) (e : FactStatus) :
    (art12DeputyWorkCommittee.expected t e).1 = .established ↔ t ≠ .township := by
  cases t <;> simp [art12DeputyWorkCommittee, OrganTier.isCountyPlus]

theorem art12_township_exempt (e : FactStatus) :
    art12DeputyWorkCommittee.expected .township e = (.negated, .negated) := by
  rfl

theorem art12_deputy_work_committee_complete (t : OrganTier) (e : FactStatus) :
    art12DeputyWorkCommittee.expected t e =
      if t.isCountyPlus then (.established, e) else (.negated, .negated) := by
  cases t <;> rfl

-- 回归检验
example : art2CalendarFiveYearEnd.expected ⟨2025, 3, 12⟩ = .determined ⟨2030, 3, 12⟩ := by decide
example : art7RightEntitlement.expected .established .established .attendAndDeliberate .negated = .established := by decide
example : art7RightEntitlement.expected .established .established .otherStatutoryRights .negated = .negated := by decide
example : art12DeputyWorkCommittee.expected .localCountyPlus .established = (.established, .established) := by decide

end CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.DeputiesFoundations
