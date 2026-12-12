import CnLaw.Kernel.DatedReference

/-!
# CnLaw.Semantics.CivilCodeTimeEffect — 《民法典》时间效力司法解释深度形式化

对应官方固定语料：`corpus/civil_code_time_effect.md`
（《最高人民法院关于适用〈中华人民共和国民法典〉时间效力的若干规定》，法释〔2020〕15号，
自 `2021-01-01` 起施行）。

本模块将最高人民法院时间效力司法解释核心规则形式化为可执行 Lean 4 模型，覆盖第 1–5、8、14–15、20、23、25、27–28 条：
1. **终审再审不溯及红线（第 5 条）与施行范围（第 28 条）**：民法典施行前已终审的再审案件一律不适用民法典，
   优先于一般溯及与具体溯及规则；本规定自 `2021-01-01` 起施行，适用于施行后尚未审结的一审、二审案件；
2. **一般时际路由（第 1–4 条）**：施行后事实适用民法典；跨越施行日的持续事实除另有特别规定外适用民法典；
   施行前事实原则适用当时法律、司法解释，但另有特别规定的依特别规定，旧法有规定且满足第 2 条“三更有利”时适用民法典，
   旧法空白且未触及第 3 条三项除外红线时允许溯及适用民法典（`mayApplyCivilCode`），旧法仅有原则性规定时适用旧法并可依民法典具体规定裁判说理；
3. **具体溯及与衔接边界（第 8、14、15、20、23、25、27 条）**：
   - 第 8 条：施行前成立但依旧法无效、依民法典有效的合同，适用民法典相关规定；
   - 第 14 条：被继承人施行前死亡、**遗产无人继承又无人受遗赠**且遗产未在施行前处理完毕时，侄甥代位继承溯及适用民法典第 1128 条第 2、3 款；
   - 第 15 条：施行前以打印方式立的遗嘱且遗产未在施行前处理完毕时，溯及适用民法典第 1136 条；
   - 第 20 条：跨施行日履行的合同按引发争议的履行行为时段切分（施行前适用旧法；施行后适用民法典第三编第四章和第五章）；
   - 第 23 条：针对“施行前立公证遗嘱 + 其后又立相抵触之非公证新遗嘱”场景，区分施行后立新遗嘱（适用民法典第 1142 条第 3 款）、
     立遗嘱人死亡于施行前（适用旧继承法）、两份遗嘱均立于施行前而死亡于施行后（第 23 条未明文覆盖之 `interpretiveGap`）以及非法时间顺序输入；
   - 第 25 条：显式校验全部四项法定前提（施行前成立合同、旧法无规定、当事人无约定、对方未催告），在 `2021-01-01` 切分起算规则，
     并保留民法典第 564 条第 2 款“一年或催告后合理期限”双消灭分支说明；
   - 第 27 条：显式校验施行前成立保证合同且主债务履行期限在施行前届满的前提，保留旧法体系下未届满的 24 个月（约定不明）与 6 个月（无约定）
     过渡保证期间（区别于民法典第 692 条第 2 款统一 6 个月的新规）。
-/

namespace CnLaw.Semantics.CivilCodeTimeEffect

/-- 《民法典》及法释〔2020〕15号施行日期：`2021-01-01`（第 28 条第 1 款）。 -/
def commencementDay : CnLaw.DatedReference.Day := 20210101

/-- 第 28 条案件程序阶段分类。 -/
inductive CaseStage where
  | firstOrSecondInstancePending  -- 尚未审结的一审、二审案件
  | preCommencementFinalRetrial   -- 第5条：民法典施行前已终审的再审案件
  | postCommencementFinalRetrial  -- 民法典施行后已终审的再审案件
  deriving DecidableEq, Repr

/-- 第 28 条联动第 5 条：判断某审理日期及程序阶段是否适用法释〔2020〕15号。 -/
def appliesArt28 (adjudicationDay : CnLaw.DatedReference.Day) (stage : CaseStage) : Bool :=
  if adjudicationDay < commencementDay then
    false
  else
    match stage with
    | .firstOrSecondInstancePending => true
    | .preCommencementFinalRetrial => false
    | .postCommencementFinalRetrial => true

theorem art28_before_commencement_false (day : CnLaw.DatedReference.Day) (stage : CaseStage)
    (h : day < commencementDay) :
    appliesArt28 day stage = false := by
  simp [appliesArt28, h]

theorem art28_applies_on_or_after_iff (day : CnLaw.DatedReference.Day) (stage : CaseStage)
    (h : commencementDay ≤ day) :
    appliesArt28 day stage = true ↔ stage ≠ .preCommencementFinalRetrial := by
  have hnotlt : ¬ day < commencementDay := Nat.not_lt.mpr h
  cases stage <;> simp [appliesArt28, hnotlt]

/-- 法律事实相对民法典施行日（`2021-01-01`）的时间位置（第 1 条）。 -/
inductive FactTiming where
  | afterCommencement        -- 第1条第1款：施行后的法律事实
  | beforeCommencement       -- 第1条第2款：施行前的法律事实
  | spanningCommencement     -- 第1条第3款：施行前发生并持续至施行后
  deriving DecidableEq, Repr

/-- 时际法律适用路由结果（第 1–5 条）。 -/
inductive GoverningRegime where
  | civilCode                -- 应当适用民法典（第1条第1款/第3款、第2条除外或特别溯及规定）
  | mayApplyCivilCode        -- 第3条：旧法空白且无三项除外情形，可以适用民法典
  | noCivilCodeRetroactivity -- 第3条但书：旧法空白但触及减损/增负/背离预期红线，不得溯及适用民法典
  | oldLaw                   -- 适用当时的法律、司法解释（第1条第2款、第2条主句、第5条再审不溯及）
  | oldLawWithCodeReasoning  -- 第4条：适用当时原则性规定，可依民法典具体规定裁判说理
  deriving DecidableEq, Repr

/-- 当时法律、司法解释就该事项的规范供给状态（第 2–4 条）。 -/
inductive OldLawState where
  | specificRule             -- 第2条：当时法律、司法解释有规定
  | gap                      -- 第3条：当时法律、司法解释没有规定而民法典有规定
  | principleOnly            -- 第4条：当时法律、司法解释仅有原则性规定而民法典有具体规定
  deriving DecidableEq, Repr

/-- 一般时际路由的事实输入（第 1–5 条）。 -/
structure GeneralCase where
  finalBeforeCommencement : Bool  -- 第5条：施行前已终审（现申请再审或审监再审）
  timing : FactTiming
  oldLawState : OldLawState
  /-- 第2条三项累积有利要件：更有利于保护合法权益 ∧ 维护社会经济秩序 ∧ 弘扬核心价值观。 -/
  art2BeneficialAllThree : Bool := false
  /-- 第3条三项除外情形之一：明显减损合法权益 ∨ 增加法定义务 ∨ 背离合理预期。 -/
  art3AnyAdverseBar : Bool := false
  /-- 第1条第2、3款但书：法律、司法解释另有特别规定（交由具体条款处理）。 -/
  specialOverrideToCode : Bool := false
  specialOverrideToOld : Bool := false
  deriving DecidableEq, Repr

/-- 一般时际法律适用决策函数（第 1–5 条）。 -/
def resolveGeneral (c : GeneralCase) : GoverningRegime :=
  if c.finalBeforeCommencement then
    .oldLaw
  else
    match c.timing with
    | .afterCommencement => .civilCode
    | .spanningCommencement =>
      if c.specialOverrideToOld then .oldLaw else .civilCode
    | .beforeCommencement =>
      if c.specialOverrideToCode then
        .civilCode
      else
        match c.oldLawState with
        | .specificRule =>
          if c.art2BeneficialAllThree then .civilCode else .oldLaw
        | .gap =>
          if c.art3AnyAdverseBar then .noCivilCodeRetroactivity else .mayApplyCivilCode
        | .principleOnly => .oldLawWithCodeReasoning

/-- 第 5 条硬红线：只要施行前已终审，再审案件一律不适用民法典（不受第 2、3 条及特别溯及影响）。 -/
theorem art5_final_judgment_retrial_always_old (c : GeneralCase)
    (h : c.finalBeforeCommencement = true) :
    resolveGeneral c = .oldLaw := by
  simp [resolveGeneral, h]

/-- 第 1 条第 1 款：非施行前终审案件，施行后法律事实恒适用民法典。 -/
theorem art1_para1_after_always_code (c : GeneralCase)
    (hnotfinal : c.finalBeforeCommencement = false)
    (hafter : c.timing = .afterCommencement) :
    resolveGeneral c = .civilCode := by
  simp [resolveGeneral, hnotfinal, hafter]

/-- 第 1 条第 2 款但书：施行前法律事实存在法律、司法解释特别溯及规定且非施行前终审的，适用民法典。 -/
theorem art1_para2_special_override_code (c : GeneralCase)
    (hnotfinal : c.finalBeforeCommencement = false)
    (hbefore : c.timing = .beforeCommencement)
    (hover : c.specialOverrideToCode = true) :
    resolveGeneral c = .civilCode := by
  simp [resolveGeneral, hnotfinal, hbefore, hover]

/-- 第 1 条第 3 款：跨越施行日的持续法律事实，除另有特别规定外适用民法典。 -/
theorem art1_para3_spanning_iff (c : GeneralCase)
    (hnotfinal : c.finalBeforeCommencement = false)
    (hspan : c.timing = .spanningCommencement) :
    resolveGeneral c = .civilCode ↔ c.specialOverrideToOld = false := by
  cases ho : c.specialOverrideToOld <;> simp [resolveGeneral, hnotfinal, hspan, ho]

/-- 第 2 条：施行前事实且旧法有具体规定且无特别溯及的，适用民法典当且仅当满足“三更有利”。 -/
theorem art2_beneficial_retroactivity_iff (c : GeneralCase)
    (hnotfinal : c.finalBeforeCommencement = false)
    (hbefore : c.timing = .beforeCommencement)
    (hspec : c.oldLawState = .specificRule)
    (hnoOverride : c.specialOverrideToCode = false) :
    resolveGeneral c = .civilCode ↔ c.art2BeneficialAllThree = true := by
  simp [resolveGeneral, hnotfinal, hbefore, hspec, hnoOverride]

/-- 第 3 条：施行前事实且旧法空白的，可以适用民法典当且仅当不触及三项减损/增负/背离预期红线。 -/
theorem art3_gap_filling_iff (c : GeneralCase)
    (hnotfinal : c.finalBeforeCommencement = false)
    (hbefore : c.timing = .beforeCommencement)
    (hgap : c.oldLawState = .gap)
    (hnoOverride : c.specialOverrideToCode = false) :
    resolveGeneral c = .mayApplyCivilCode ↔ c.art3AnyAdverseBar = false := by
  cases hbar : c.art3AnyAdverseBar <;> simp [resolveGeneral, hnotfinal, hbefore, hgap, hnoOverride, hbar]

/-- 第 4 条：旧法仅有原则性规定且无特别溯及的，适用旧法并允许依民法典具体规定说理。 -/
theorem art4_principle_only_reasoning (c : GeneralCase)
    (hnotfinal : c.finalBeforeCommencement = false)
    (hbefore : c.timing = .beforeCommencement)
    (hprin : c.oldLawState = .principleOnly)
    (hnoOverride : c.specialOverrideToCode = false) :
    resolveGeneral c = .oldLawWithCodeReasoning := by
  simp [resolveGeneral, hnotfinal, hbefore, hprin, hnoOverride]

/-- 第 8 条：施行前成立的合同，旧法无效而民法典有效时，适用民法典（受第 5 条终审红线约束）。 -/
def resolveArt8ContractValidity
    (finalBeforeCommencement formedBeforeCommencement validUnderOld validUnderCode : Bool) :
    GoverningRegime :=
  if finalBeforeCommencement then
    .oldLaw
  else if !formedBeforeCommencement then
    .civilCode
  else if !validUnderOld && validUnderCode then
    .civilCode
  else
    .oldLaw

theorem art8_rescues_pre2021_contract_iff (finalBefore validOld validCode : Bool) :
    resolveArt8ContractValidity finalBefore true validOld validCode = .civilCode ↔
      finalBefore = false ∧ validOld = false ∧ validCode = true := by
  cases finalBefore <;> cases validOld <;> cases validCode <;> decide

/-- 第 14 条：被继承人施行前死亡、遗产无人继承又无人受遗赠且遗产未在施行前处理完毕时，
侄甥代位继承溯及适用民法典第 1128 条第 2、3 款（受第 5 条约束）。 -/
def resolveArt14NieceNephewSubrogation
    (finalBeforeCommencement deathBeforeCommencement vacantEstate estateSettledBeforeCommencement : Bool) :
    GoverningRegime :=
  if finalBeforeCommencement then
    .oldLaw
  else if !deathBeforeCommencement then
    .civilCode
  else if vacantEstate && !estateSettledBeforeCommencement then
    .civilCode
  else
    .oldLaw

theorem art14_subrogation_retroactive_iff (finalBefore vacant settled : Bool) :
    resolveArt14NieceNephewSubrogation finalBefore true vacant settled = .civilCode ↔
      finalBefore = false ∧ vacant = true ∧ settled = false := by
  cases finalBefore <;> cases vacant <;> cases settled <;> decide

/-- 第 15 条：施行前以打印方式立的遗嘱，遗产未在施行前处理完毕时溯及适用民法典第 1136 条（受第 5 条约束）。 -/
def resolveArt15PrintedWill
    (finalBeforeCommencement willMadeBeforeCommencement estateSettledBeforeCommencement : Bool) :
    GoverningRegime :=
  if finalBeforeCommencement then
    .oldLaw
  else if !willMadeBeforeCommencement then
    .civilCode
  else if !estateSettledBeforeCommencement then
    .civilCode
  else
    .oldLaw

theorem art15_printed_will_retroactive_iff (finalBefore settled : Bool) :
    resolveArt15PrintedWill finalBefore true settled = .civilCode ↔
      finalBefore = false ∧ settled = false := by
  cases finalBefore <;> cases settled <;> decide

/-- 第 20 条跨施行日履行合同的适用结果（区分旧法与民法典第三编第四章、第五章）。 -/
inductive Art20Regime where
  | oldLaw
  | civilCodeBook3Ch4Ch5
  deriving DecidableEq, Repr

/-- 第 20 条：施行前成立且履行持续至施行后的合同，按引发争议的履行行为时段切分适用。 -/
def resolveArt20SpanningContract
    (finalBeforeCommencement : Bool) (disputedPerformanceDay : CnLaw.DatedReference.Day) :
    Art20Regime :=
  if finalBeforeCommencement then
    .oldLaw
  else if disputedPerformanceDay < commencementDay then
    .oldLaw
  else
    .civilCodeBook3Ch4Ch5

theorem art20_applies_civil_code_iff
    (finalBefore : Bool) (day : CnLaw.DatedReference.Day) :
    resolveArt20SpanningContract finalBefore day = .civilCodeBook3Ch4Ch5 ↔
      finalBefore = false ∧ commencementDay ≤ day := by
  cases finalBefore
  · by_cases h : day < commencementDay
    · have hnot : ¬ commencementDay ≤ day := Nat.not_le.mpr h
      simp [resolveArt20SpanningContract, h, hnot]
    · have hle : commencementDay ≤ day := Nat.le_of_not_lt h
      simp [resolveArt20SpanningContract, h, hle]
  · simp [resolveArt20SpanningContract]

theorem art20_boundary_anchors :
    resolveArt20SpanningContract false 20201231 = .oldLaw ∧
    resolveArt20SpanningContract false 20210101 = .civilCodeBook3Ch4Ch5 ∧
    resolveArt20SpanningContract true 20201231 = .oldLaw := by
  decide

/-- 第 23 条跨法公证遗嘱抵触规则（假设较后抵触遗嘱为非公证遗嘱；若后立者亦为公证遗嘱，
则依旧继承法第 20 条第 3 款与民法典第 1142 条第 3 款均以后立者为准）。
- 明确覆盖场景：施行前立公证遗嘱、施行后立新遗嘱且死亡于新遗嘱当日或之后 → 适用民法典第 1142 条第 3 款；
- 未明文边界场景（`interpretiveGap`）：公证遗嘱与抵触新遗嘱均立于施行前（含同日）、立遗嘱人死亡于施行后，
  第 23 条文义仅写“民法典施行后又立有新遗嘱”，实务中存在按立遗嘱行为日与按继承开始日两种口径分歧。 -/
inductive Art23WillOutcome where
  | invalidChronology           -- 时间序异常：新遗嘱早于原公证遗嘱，或任一遗嘱晚于死亡日
  | civilCodeLatestWill         -- 第23条明确适用民法典第1142条第3款（最后遗嘱优先）
  | oldLawNotarizedWins         -- 施行前已终审或死亡于施行前：适用旧继承法第20条第3款（公证遗嘱优先）
  | bothPre2021DeathPost2021Gap -- 第23条未明文覆盖：两份遗嘱均立于施行前（含同日）而死亡于施行后
  deriving DecidableEq, Repr

def resolveArt23NotarizedWill
    (finalBeforeCommencement : Bool)
    (notarizedWillDay laterWillDay deathDay : CnLaw.DatedReference.Day) : Art23WillOutcome :=
  if !(notarizedWillDay ≤ laterWillDay && laterWillDay ≤ deathDay) then
    .invalidChronology
  else if finalBeforeCommencement || deathDay < commencementDay then
    .oldLawNotarizedWins
  else if notarizedWillDay < commencementDay && commencementDay ≤ laterWillDay then
    .civilCodeLatestWill
  else if notarizedWillDay < commencementDay && laterWillDay < commencementDay then
    .bothPre2021DeathPost2021Gap
  else
    .civilCodeLatestWill

theorem art23_invalid_chronology_iff
    (finalBefore : Bool) (notarizedDay laterDay deathDay : CnLaw.DatedReference.Day) :
    resolveArt23NotarizedWill finalBefore notarizedDay laterDay deathDay = .invalidChronology ↔
      ¬ (notarizedDay ≤ laterDay ∧ laterDay ≤ deathDay) := by
  by_cases hord : notarizedDay ≤ laterDay ∧ laterDay ≤ deathDay
  · rcases hord with ⟨h1, h2⟩
    have hcond : (notarizedDay ≤ laterDay && laterDay ≤ deathDay) = true := by
      simp [h1, h2]
    unfold resolveArt23NotarizedWill
    rw [hcond]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · simp [h1, h2]
    · split
      · simp [h1, h2]
      · split <;> simp [h1, h2]
  · have hcond : (notarizedDay ≤ laterDay && laterDay ≤ deathDay) = false := by
      cases h1 : decide (notarizedDay ≤ laterDay) <;> cases h2 : decide (laterDay ≤ deathDay)
      · rfl
      · rfl
      · rfl
      · exfalso
        exact hord ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
    unfold resolveArt23NotarizedWill
    rw [hcond]
    simp [hord]

theorem art23_cross_era_new_will_uses_civil_code
    (notarizedDay laterDay deathDay : CnLaw.DatedReference.Day)
    (h1 : notarizedDay < commencementDay)
    (h2 : commencementDay ≤ laterDay)
    (h3 : laterDay ≤ deathDay) :
    resolveArt23NotarizedWill false notarizedDay laterDay deathDay = .civilCodeLatestWill := by
  have hord : notarizedDay ≤ laterDay := Nat.le_trans (Nat.le_of_lt h1) h2
  have hd : ¬ deathDay < commencementDay := Nat.not_lt.mpr (Nat.le_trans h2 h3)
  simp [resolveArt23NotarizedWill, hord, h3, hd, h1, h2]

theorem art23_pre2021_death_uses_old_law
    (finalBefore : Bool) (notarizedDay laterDay deathDay : CnLaw.DatedReference.Day)
    (hord1 : notarizedDay ≤ laterDay) (hord2 : laterDay ≤ deathDay)
    (hdead : deathDay < commencementDay) :
    resolveArt23NotarizedWill finalBefore notarizedDay laterDay deathDay = .oldLawNotarizedWins := by
  simp [resolveArt23NotarizedWill, hord1, hord2, hdead]

theorem art23_both_pre2021_death_post2021_gap_iff
    (notarizedDay laterDay deathDay : CnLaw.DatedReference.Day)
    (hord1 : notarizedDay ≤ laterDay) (hord2 : laterDay ≤ deathDay) :
    resolveArt23NotarizedWill false notarizedDay laterDay deathDay = .bothPre2021DeathPost2021Gap ↔
      notarizedDay < commencementDay ∧ laterDay < commencementDay ∧ commencementDay ≤ deathDay := by
  by_cases hd : deathDay < commencementDay
  · have hnot : ¬ commencementDay ≤ deathDay := Nat.not_le.mpr hd
    simp [resolveArt23NotarizedWill, hord1, hord2, hd, hnot]
  · have hdle : commencementDay ≤ deathDay := Nat.le_of_not_lt hd
    by_cases hn : notarizedDay < commencementDay
    · by_cases hl : laterDay < commencementDay
      · have hnotl : ¬ commencementDay ≤ laterDay := Nat.not_le.mpr hl
        simp [resolveArt23NotarizedWill, hord1, hord2, hd, hdle, hn, hl, hnotl]
      · have hlle : commencementDay ≤ laterDay := Nat.le_of_not_lt hl
        simp [resolveArt23NotarizedWill, hord1, hord2, hd, hn, hl, hlle]
    · simp [resolveArt23NotarizedWill, hord1, hord2, hd, hn]

/-- 第 25 条输入前提：显式校验全部四项法定适用前提与第 5 条终审红线。 -/
structure Art25Case where
  finalBeforeCommencement : Bool
  contractFormedBeforeCommencement : Bool
  noOldLawPeriod : Bool
  noAgreedPeriod : Bool
  noCounterpartyDemand : Bool
  knowledgeDay : CnLaw.DatedReference.Day
  deriving DecidableEq, Repr

/-- 第 25 条：无规定、无约定且对方未催告时解除权期间起算规则。
- `art564Para2Rule` 指向民法典第 564 条第 2 款完整规则（自知道或应当知道解除事由之日起一年内不行使，
  或者经对方催告后在合理期限内不行使的，该权利消灭）。 -/
inductive Art25TerminationWindow where
  | preCommencementFinalOldLaw -- 第5条：施行前已终审，不适用民法典与本规定
  | outsideArt25Scope          -- 不满足第25条四项前提之一（如非施行前合同、有法定/约定期限或已催告）
  | oneYearFromCommencement    -- 施行前知悉：自 2021-01-01 起一年内不行使消灭
  | art564Para2Rule            -- 施行后知悉：适用民法典第 564 条第 2 款（一年或催告后合理期限）
  deriving DecidableEq, Repr

def resolveArt25TerminationWindow (c : Art25Case) : Art25TerminationWindow :=
  if c.finalBeforeCommencement then
    .preCommencementFinalOldLaw
  else if !(c.contractFormedBeforeCommencement && c.noOldLawPeriod && c.noAgreedPeriod && c.noCounterpartyDemand) then
    .outsideArt25Scope
  else if c.knowledgeDay < commencementDay then
    .oneYearFromCommencement
  else
    .art564Para2Rule

theorem art25_one_year_from_commencement_iff (c : Art25Case) :
    resolveArt25TerminationWindow c = .oneYearFromCommencement ↔
      c.finalBeforeCommencement = false ∧
      c.contractFormedBeforeCommencement = true ∧
      c.noOldLawPeriod = true ∧
      c.noAgreedPeriod = true ∧
      c.noCounterpartyDemand = true ∧
      c.knowledgeDay < commencementDay := by
  cases hf : c.finalBeforeCommencement <;>
  cases hc : c.contractFormedBeforeCommencement <;>
  cases ho : c.noOldLawPeriod <;>
  cases ha : c.noAgreedPeriod <;>
  cases hd : c.noCounterpartyDemand <;>
  by_cases hk : c.knowledgeDay < commencementDay <;>
  simp [resolveArt25TerminationWindow, hf, hc, ho, ha, hd, hk]

theorem art25_post_commencement_uses_art564_iff (c : Art25Case) :
    resolveArt25TerminationWindow c = .art564Para2Rule ↔
      c.finalBeforeCommencement = false ∧
      c.contractFormedBeforeCommencement = true ∧
      c.noOldLawPeriod = true ∧
      c.noAgreedPeriod = true ∧
      c.noCounterpartyDemand = true ∧
      commencementDay ≤ c.knowledgeDay := by
  cases hf : c.finalBeforeCommencement <;>
  cases hc : c.contractFormedBeforeCommencement <;>
  cases ho : c.noOldLawPeriod <;>
  cases ha : c.noAgreedPeriod <;>
  cases hd : c.noCounterpartyDemand <;>
  by_cases hk : c.knowledgeDay < commencementDay <;>
  have hle : (commencementDay ≤ c.knowledgeDay) ↔ ¬ (c.knowledgeDay < commencementDay) := Nat.not_lt.symm <;>
  simp [resolveArt25TerminationWindow, hf, hc, ho, ha, hd, hk, hle]

/-- 第 27 条：施行前保证合同的保证期间过渡衔接。
注意：民法典第 692 条第 2 款将没有约定与约定不明统一规定为 6 个月；
第 27 条针对“施行前成立且主债务履行期限在施行前届满”的保证合同，在对应旧法保证期间至 `2021-01-01`
尚未届满时，依法继续支持当事人主张原担保法体系下的过渡保证期间（约定不明 24 个月 / 无约定 6 个月）。 -/
inductive SuretyClauseKind where
  | ambiguous   -- 约定不明确（原担保法司法解释第 32 条第 2 款：2 年）
  | omitted     -- 没有约定（原担保法第 25、26 条：6 个月）
  deriving DecidableEq, Repr

structure Art27Case where
  finalBeforeCommencement : Bool
  contractFormedBeforeCommencement : Bool
  debtMaturedBeforeCommencement : Bool
  kind : SuretyClauseKind
  /-- 主债务履行期限届满日至 `2021-01-01` 已满整月数（向下取整，故 `< 24` 即“不满二年”，`< 6` 即“不满六个月”）。 -/
  elapsedFullMonthsAtCommencement : Nat
  deriving DecidableEq, Repr

/-- 返回第 27 条支持继续适用的旧法过渡保证期间（月）；不符合前提或已届满者不在第 27 条支持范围内（`none`）。 -/
def art27SupportedTransitionalMonths (c : Art27Case) : Option Nat :=
  if c.finalBeforeCommencement || !c.contractFormedBeforeCommencement || !c.debtMaturedBeforeCommencement then
    none
  else
    match c.kind with
    | .ambiguous => if c.elapsedFullMonthsAtCommencement < 24 then some 24 else none
    | .omitted => if c.elapsedFullMonthsAtCommencement < 6 then some 6 else none

theorem art27_ambiguous_supported_iff (c : Art27Case) (hk : c.kind = .ambiguous) :
    art27SupportedTransitionalMonths c = some 24 ↔
      c.finalBeforeCommencement = false ∧
      c.contractFormedBeforeCommencement = true ∧
      c.debtMaturedBeforeCommencement = true ∧
      c.elapsedFullMonthsAtCommencement < 24 := by
  cases hf : c.finalBeforeCommencement <;>
  cases hc : c.contractFormedBeforeCommencement <;>
  cases hm : c.debtMaturedBeforeCommencement <;>
  by_cases he : c.elapsedFullMonthsAtCommencement < 24 <;>
  simp [art27SupportedTransitionalMonths, hk, hf, hc, hm, he]

theorem art27_omitted_supported_iff (c : Art27Case) (hk : c.kind = .omitted) :
    art27SupportedTransitionalMonths c = some 6 ↔
      c.finalBeforeCommencement = false ∧
      c.contractFormedBeforeCommencement = true ∧
      c.debtMaturedBeforeCommencement = true ∧
      c.elapsedFullMonthsAtCommencement < 6 := by
  cases hf : c.finalBeforeCommencement <;>
  cases hc : c.contractFormedBeforeCommencement <;>
  cases hm : c.debtMaturedBeforeCommencement <;>
  by_cases he : c.elapsedFullMonthsAtCommencement < 6 <;>
  simp [art27SupportedTransitionalMonths, hk, hf, hc, hm, he]

end CnLaw.Semantics.CivilCodeTimeEffect
