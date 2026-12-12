import Init

/-!
# CnLaw.Semantics.OnlineInfringeNoticeLoop — 《民法典》第 1195、1196、1197 条网络侵权通知与反通知闭环语义建模与守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）侵权责任编
第一千一百九十五条、第一千一百九十六条、第一千一百九十七条（语料 `corpus/civil_code_tort.md` 第 99–109 行）
及总则编第二百零一条第一款（语料 `corpus/civil_code_general.md` 第 803 行），对网络侵权通知必要措施、
损害扩大部分连带责任、错误通知责任、不存在侵权行为的声明（反通知）转送与期限届满终止措施，以及知道或应当知道
未采取必要措施的全部损害连带责任进行 Lean 4 正面核验。语料汉字条号在本模块注释中以阿拉伯数字第 1195、1196、
1197、201 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；日期以日序号自然数表示；期间口径与
`CivilTimeLimits.lean` 一致（第 201 条第 1 款次日起算、闭区间）；《民法典》第 1196 条第 2 款原文规定
“合理期限内”，本模块将期限日数参数化为 `windowDays` 并提供实务及《电子商务法》第 43 条通行的 15 日默认口径
（自转送声明到达权利人之次日 `forwardDay + 1` 起算至 `forwardDay + 15` 届满）；损害扩大部分数额
`expandedDamageFen` 与收到投诉或起诉通知之日 `complaintOrSuitNotifyDay` 均以 `Option Nat` 承载
（`none` 表示尚未核定或未收到，不静默归零）。

1. **有效通知、必要措施与损害扩大部分连带责任**（第 1195 条第 1、2 款）：“网络用户利用网络服务实施侵权行为的，
   权利人有权通知网络服务提供者采取删除、屏蔽、断开链接等必要措施。通知应当包括构成侵权的初步证据及权利人的真实
   身份信息。”“网络服务提供者接到通知后，应当及时将该通知转送相关网络用户，并根据构成侵权的初步证据和服务类型
   采取必要措施；未及时采取必要措施的，对损害的扩大部分与该网络用户承担连带责任。”经证明有效通知须同时具备初步
   证据与真实身份信息（`art1195_valid_notice_iff`），及时采取必要措施则不就扩大部分承担连带责任
   （`art1195_timely_measures_exempts_expansion_joint`），原有损害与扩大损害之和恒等于全部损害总额
   （`art1195_damage_conservation`），扩大损害未核定（`none`）时连带数额保持 `none`
   （`art1195_expanded_none_preserved`）。

2. **错误通知侵权责任**（第 1195 条第 3 款）：“权利人因错误通知造成网络用户或者网络服务提供者损害的，应当承担
   侵权责任。法律另有规定的，依照其规定。”经证明权利人承担错误通知侵权责任当且仅当错误通知造成网络用户或者网络
   服务提供者损害（`art1195_wrongful_notice_liable_iff`）。

3. **反通知转送与第 201 条次日起算的 15 日终止措施闭环**（第 1196 条、第 201 条第 1 款）：“网络用户接到转送的通知
   后，可以向网络服务提供者提交不存在侵权行为的声明。声明应当包括不存在侵权行为的初步证据及网络用户的真实身份信息。”
   “网络服务提供者接到声明后，应当将该声明转送发出通知的权利人，并告知其可以向有关部门投诉或者向人民法院提起诉讼。
   网络服务提供者在转送声明到达权利人后的合理期限内，未收到权利人已经投诉或者提起诉讼通知的，应当及时终止所采取的
   措施。”依第 201 条第 1 款“按照年、月、日计算期间的，开始的当日不计入，自下一日开始计算”，转送声明到达当日
   `forwardDay` 不计入，自 `forwardDay + 1` 起算至 `forwardDay + 15` 届满，期间长度恒等于 15 日
   （`art1196_art201_window_excludes_forward_day`、`art1196_art201_window_start_and_end_in`、
   `art1196_window_length_conserved`）；期限届满未收到投诉或起诉通知（`none`）时须及时终止措施
   （`art1196_none_complaint_after_window_terminates`），期限内收到通知或尚未届满则不触发届满终止义务
   （`art1196_timely_complaint_blocks_termination`、`art1196_within_window_not_yet_terminate`）。

4. **知道或应当知道的全部损害连带责任**（第 1197 条）：“网络服务提供者知道或者应当知道网络用户利用其网络服务侵害
   他人民事权益，未采取必要措施的，与该网络用户承担连带责任。”经证明该情形下网络服务提供者对原有损害与扩大损害
   合计之全部损害承担连带责任（`art1197_full_joint_liability_iff`）。

5. **具体算例**（第 1195–1197 条、第 201 条）：原有损害 30,000 元（3,000,000 分）、扩大损害 20,000 元
   （2,000,000 分）、总额 50,000 元（5,000,000 分）时，及时采取措施连带额为 0 分，接到有效通知未及时采取措施仅
   连带扩大损害 2,000,000 分，知道或应当知道未采取措施连带全部 5,000,000 分；第 100 日转送声明到达权利人，
   第 100 日不计入、第 101 日起算、第 115 日为第 15 日末日仍属期内（当日收到投诉或起诉通知阻止终止），第 116 日
   已届满且未收到通知（`none`）或迟至第 116 日收到通知均触发及时终止措施义务
   （`art1195_1197_damage_and_notice_concrete`、`art1196_fifteen_day_window_concrete`）。

建模边界：本模块不建模“初步证据”“及时”“必要措施”“知道或者应当知道”的个案事实认定，不建模第 203 条末日遇法定
休假日顺延（由 `CivilTimeLimits.lean` 参数化 `Calendar` 另行核验，个案适用的末日调整须另行核定），亦不建模
第 1195 条第 3 款“法律另有规定的，依照其规定”所涉《电子商务法》恶意错误通知加倍赔偿。与既有
`LiabilityBoundaries.lean`、`MultipleTortfeasors.lean`、`PersonalInjuryDamages.lean` 及
`TrafficCompensationOrder.lean` 条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.OnlineInfringeNoticeLoop

/-! ## 一、侵权通知、损害守恒与连带责任（第 1195、1197 条） -/

/-- 第 1195 条第 1 款：“通知应当包括构成侵权的初步证据及权利人的真实身份信息。” -/
structure InfringeNotice where
  hasPreliminaryEvidence : Bool
  hasRealIdentity : Bool
  deriving Repr, DecidableEq

/-- 第 1195 条第 1 款：判定权利人发出的通知是否具备法定两项必备要素。 -/
def isValidNotice (n : InfringeNotice) : Bool :=
  n.hasPreliminaryEvidence && n.hasRealIdentity

/-- 第 1195、1197 条：网络服务提供者侵权责任与错误通知案件输入。
`initialDamageFen` 为接到通知前已发生的原有损害（单位：分）；
`expandedDamageFen` 为未及时采取必要措施所致的损害扩大部分（单位：分，`none` 表示尚未核定扩大部分数额）。 -/
structure PlatformLiabilityCase where
  userInfringed : Bool
  notice : InfringeNotice
  noticeReceived : Bool
  timelyNecessaryMeasures : Bool
  wrongfulNoticeCausedHarm : Bool
  platformKnewOrShouldKnow : Bool
  initialDamageFen : Nat
  expandedDamageFen : Option Nat
  deriving Repr, DecidableEq

/-- 损害总额（单位：分）：原有损害与已核定扩大损害之和。 -/
def totalDamageFen (c : PlatformLiabilityCase) : Nat :=
  c.initialDamageFen + c.expandedDamageFen.getD 0

/-- 第 1195 条第 2 款：“未及时采取必要措施的，对损害的扩大部分与该网络用户承担连带责任。” -/
def art1195JointLiabilityOnExpansion (c : PlatformLiabilityCase) : Bool :=
  c.userInfringed && c.noticeReceived && isValidNotice c.notice && !c.timelyNecessaryMeasures

/-- 第 1195 条第 3 款：“权利人因错误通知造成网络用户或者网络服务提供者损害的，应当承担侵权责任。” -/
def rightHolderWrongfulNoticeLiable (c : PlatformLiabilityCase) : Bool :=
  c.wrongfulNoticeCausedHarm

/-- 第 1197 条：“网络服务提供者知道或者应当知道网络用户利用其网络服务侵害他人民事权益，未采取必要措施的，与该网络用户承担连带责任。” -/
def art1197FullJointLiability (c : PlatformLiabilityCase) : Bool :=
  c.userInfringed && c.platformKnewOrShouldKnow && !c.timelyNecessaryMeasures

/-- 第 1195、1197 条：网络服务提供者连带责任数额上限（单位：分）。
符合第 1197 条知道或应当知道未采取必要措施时对全部损害承担连带责任；仅符合第 1195 条第 2 款时仅就损害扩大部分承担连带责任；
若扩大部分数额尚未核定（`none`）则保持 `none`，不静默归零；均不承担连带责任时返回 `some 0`。 -/
def platformJointLiabilityAmountFen (c : PlatformLiabilityCase) : Option Nat :=
  if art1197FullJointLiability c then
    match c.expandedDamageFen with
    | some exp => some (c.initialDamageFen + exp)
    | none => none
  else if art1195JointLiabilityOnExpansion c then
    c.expandedDamageFen
  else
    some 0

/-! ## 二、不存在侵权行为的声明与第 201 条次日起算期间（第 1196 条、第 201 条） -/

/-- 第 1196 条第 1 款：“声明应当包括不存在侵权行为的初步证据及网络用户的真实身份信息。” -/
structure CounterNotice where
  hasNonInfringementEvidence : Bool
  hasRealIdentity : Bool
  deriving Repr, DecidableEq

/-- 第 1196 条第 1 款：判定网络用户提交的不存在侵权行为的声明是否具备法定两项必备要素。 -/
def isValidCounterNotice (cn : CounterNotice) : Bool :=
  cn.hasNonInfringementEvidence && cn.hasRealIdentity

/-- 第 1196 条第 2 款合理期限的通行默认日数（15 日）。 -/
def defaultCounterNoticeWindowDays : Nat := 15

/-- 第 201 条第 1 款：“按照年、月、日计算期间的，开始的当日不计入，自下一日开始计算。”
转送声明到达权利人之次日为期间起算日。 -/
def counterNoticeWindowStartDay (forwardDay : Nat) : Nat :=
  forwardDay + 1

/-- 第 201 条第 1 款：自 `forwardDay + 1` 起算 `windowDays` 日的期间届满日（闭区间末日）。 -/
def counterNoticeWindowEndDay (forwardDay windowDays : Nat) : Nat :=
  forwardDay + windowDays

/-- 第 1196 条第 2 款、第 201 条第 1 款：判定某日是否落入合理期限闭区间 `[forwardDay + 1, forwardDay + windowDays]` 内。 -/
def isWithinCounterNoticeWindow (forwardDay windowDays checkDay : Nat) : Bool :=
  decide (counterNoticeWindowStartDay forwardDay ≤ checkDay ∧
    checkDay ≤ counterNoticeWindowEndDay forwardDay windowDays)

/-- 闭区间 `[forwardDay + 1, forwardDay + windowDays]` 包含的自然日数。 -/
def counterNoticeWindowLength (forwardDay windowDays : Nat) : Nat :=
  if windowDays = 0 then 0
  else counterNoticeWindowEndDay forwardDay windowDays - counterNoticeWindowStartDay forwardDay + 1

/-- 第 1196 条第 2 款：反通知转送与终止措施闭环案件输入。
`complaintOrSuitNotifyDay` 为网络服务提供者收到权利人已经投诉或者提起诉讼通知之日（`none` 表示未收到）。 -/
structure CounterNoticeLoopCase where
  counterNotice : CounterNotice
  forwardedToRightHolder : Bool
  forwardDay : Nat
  windowDays : Nat
  checkDay : Nat
  complaintOrSuitNotifyDay : Option Nat
  deriving Repr, DecidableEq

/-- 第 1196 条第 2 款：判定网络服务提供者是否在转送声明到达权利人后的合理期限届满前（含末日）收到权利人投诉或起诉通知。 -/
def receivedTimelyComplaintOrSuit (c : CounterNoticeLoopCase) : Bool :=
  match c.complaintOrSuitNotifyDay with
  | none => false
  | some notifyDay =>
      decide (c.forwardDay ≤ notifyDay ∧ notifyDay ≤ counterNoticeWindowEndDay c.forwardDay c.windowDays)

/-- 第 1196 条第 2 款：“网络服务提供者在转送声明到达权利人后的合理期限内，未收到权利人已经投诉或者提起诉讼通知的，
应当及时终止所采取的措施。” -/
def mustTerminateMeasures (c : CounterNoticeLoopCase) : Bool :=
  isValidCounterNotice c.counterNotice &&
  c.forwardedToRightHolder &&
  decide (counterNoticeWindowEndDay c.forwardDay c.windowDays < c.checkDay) &&
  !receivedTimelyComplaintOrSuit c

/-! ## 三、第 1195、1197 条规则与金额守恒证明 -/

/-- 第 1195 条第 1 款：有效通知当且仅当同时包括构成侵权的初步证据及权利人的真实身份信息。 -/
theorem art1195_valid_notice_iff (n : InfringeNotice) :
    isValidNotice n = true ↔ n.hasPreliminaryEvidence = true ∧ n.hasRealIdentity = true := by
  simp [isValidNotice]

/-- 第 1195 条第 2 款：网络服务提供者及时采取必要措施的，不就损害扩大部分承担连带责任。 -/
theorem art1195_timely_measures_exempts_expansion_joint (c : PlatformLiabilityCase)
    (hTimely : c.timelyNecessaryMeasures = true) :
    art1195JointLiabilityOnExpansion c = false ∧ art1197FullJointLiability c = false := by
  simp [art1195JointLiabilityOnExpansion, art1197FullJointLiability, hTimely]

/-- 第 1195 条第 2 款：网络服务提供者对损害扩大部分承担连带责任，当且仅当用户侵权、接到有效通知且未及时采取必要措施。 -/
theorem art1195_untimely_measures_expansion_joint_iff (c : PlatformLiabilityCase) :
    art1195JointLiabilityOnExpansion c = true ↔
      c.userInfringed = true ∧
      c.noticeReceived = true ∧
      isValidNotice c.notice = true ∧
      c.timelyNecessaryMeasures = false := by
  simp [art1195JointLiabilityOnExpansion, Bool.and_assoc]

/-- 第 1195 条金额守恒定理：扩大损害数额已核定（`some exp`）时，原有损害与扩大损害之和恒等于全部损害总额。 -/
theorem art1195_damage_conservation (c : PlatformLiabilityCase) (exp : Nat)
    (hExp : c.expandedDamageFen = some exp) :
    c.initialDamageFen + exp = totalDamageFen c := by
  simp [totalDamageFen, hExp]

/-- 第 1195、1197 条 `none` 分支：扩大损害数额尚未核定（`expandedDamageFen = none`）且触发连带责任时，
连带责任数额上限保持 `none`，不静默归零。 -/
theorem art1195_expanded_none_preserved (c : PlatformLiabilityCase)
    (hNone : c.expandedDamageFen = none)
    (hLiable : art1197FullJointLiability c = true ∨ art1195JointLiabilityOnExpansion c = true) :
    platformJointLiabilityAmountFen c = none := by
  rcases hLiable with h1197 | h1195
  · simp [platformJointLiabilityAmountFen, h1197, hNone]
  · cases h1197 : art1197FullJointLiability c <;>
      simp [platformJointLiabilityAmountFen, h1197, h1195, hNone]

/-- 第 1195 条第 3 款：权利人承担错误通知侵权责任，当且仅当错误通知造成网络用户或者网络服务提供者损害。 -/
theorem art1195_wrongful_notice_liable_iff (c : PlatformLiabilityCase) :
    rightHolderWrongfulNoticeLiable c = true ↔ c.wrongfulNoticeCausedHarm = true := by
  simp [rightHolderWrongfulNoticeLiable]

/-- 第 1197 条：网络服务提供者知道或者应当知道用户侵权且未采取必要措施的，承担全部损害连带责任。 -/
theorem art1197_full_joint_liability_iff (c : PlatformLiabilityCase) :
    art1197FullJointLiability c = true ↔
      c.userInfringed = true ∧
      c.platformKnewOrShouldKnow = true ∧
      c.timelyNecessaryMeasures = false := by
  simp [art1197FullJointLiability, Bool.and_assoc]

/-! ## 四、第 1196 条反通知闭环与第 201 条期间证明 -/

/-- 第 1196 条第 1 款：有效的不存在侵权行为声明，当且仅当同时包括不存在侵权行为的初步证据及网络用户的真实身份信息。 -/
theorem art1196_valid_counter_notice_iff (cn : CounterNotice) :
    isValidCounterNotice cn = true ↔ cn.hasNonInfringementEvidence = true ∧ cn.hasRealIdentity = true := by
  simp [isValidCounterNotice]

/-- 第 1196 条、第 201 条第 1 款：转送声明到达权利人当日不计入合理期限期间。 -/
theorem art1196_art201_window_excludes_forward_day (forwardDay windowDays : Nat) :
    isWithinCounterNoticeWindow forwardDay windowDays forwardDay = false := by
  have h : ¬ (forwardDay + 1 ≤ forwardDay ∧ forwardDay ≤ counterNoticeWindowEndDay forwardDay windowDays) := by omega
  simp [isWithinCounterNoticeWindow, counterNoticeWindowStartDay, h]

/-- 第 1196 条、第 201 条第 1 款：15 日口径下，次日 `forwardDay + 1` 与末日 `forwardDay + 15` 均落入期内，
第 `forwardDay + 16` 日已届满。 -/
theorem art1196_art201_window_start_and_end_in (forwardDay : Nat) :
    isWithinCounterNoticeWindow forwardDay defaultCounterNoticeWindowDays (forwardDay + 1) = true ∧
    isWithinCounterNoticeWindow forwardDay defaultCounterNoticeWindowDays (forwardDay + 15) = true ∧
    isWithinCounterNoticeWindow forwardDay defaultCounterNoticeWindowDays (forwardDay + 16) = false := by
  simp [isWithinCounterNoticeWindow, counterNoticeWindowStartDay, counterNoticeWindowEndDay,
    defaultCounterNoticeWindowDays]

/-- 第 1196 条、第 201 条第 1 款期间长度守恒定理：闭区间 `[forwardDay + 1, forwardDay + windowDays]` 包含的日数恒等于 `windowDays`。 -/
theorem art1196_window_length_conserved (forwardDay windowDays : Nat) :
    counterNoticeWindowLength forwardDay windowDays = windowDays := by
  cases windowDays with
  | zero =>
    simp [counterNoticeWindowLength]
  | succ n =>
    simp [counterNoticeWindowLength, counterNoticeWindowStartDay, counterNoticeWindowEndDay]
    omega

/-- 第 1196 条第 2 款 `none` 分支：有效声明已转送、合理期限届满且未收到投诉或起诉通知（`none`）的，应当及时终止所采取的措施。 -/
theorem art1196_none_complaint_after_window_terminates (c : CounterNoticeLoopCase)
    (hValid : isValidCounterNotice c.counterNotice = true)
    (hFwd : c.forwardedToRightHolder = true)
    (hAfter : counterNoticeWindowEndDay c.forwardDay c.windowDays < c.checkDay)
    (hNone : c.complaintOrSuitNotifyDay = none) :
    mustTerminateMeasures c = true := by
  simp [mustTerminateMeasures, receivedTimelyComplaintOrSuit, hValid, hFwd, hAfter, hNone]

/-- 第 1196 条第 2 款：在合理期限届满前（含末日）收到权利人投诉或起诉通知的，不得仅因期限终止所采取的措施。 -/
theorem art1196_timely_complaint_blocks_termination (c : CounterNoticeLoopCase) (d : Nat)
    (hNotify : c.complaintOrSuitNotifyDay = some d)
    (hGe : c.forwardDay ≤ d)
    (hLe : d ≤ counterNoticeWindowEndDay c.forwardDay c.windowDays) :
    mustTerminateMeasures c = false := by
  simp [mustTerminateMeasures, receivedTimelyComplaintOrSuit, hNotify, hGe, hLe]

/-- 第 1196 条第 2 款：合理期限尚未届满（含届满当日）时，尚未触发届满终止措施义务。 -/
theorem art1196_within_window_not_yet_terminate (c : CounterNoticeLoopCase)
    (hNotAfter : c.checkDay ≤ counterNoticeWindowEndDay c.forwardDay c.windowDays) :
    mustTerminateMeasures c = false := by
  have hFalse : ¬ (counterNoticeWindowEndDay c.forwardDay c.windowDays < c.checkDay) := by omega
  simp [mustTerminateMeasures, hFalse]

/-! ## 五、具体算例核验（第 1195–1197 条、第 201 条） -/

/-- 第 1195、1197 条具体算例：原有损害 30,000 元（3,000,000 分）、扩大损害 20,000 元（2,000,000 分）、
总额 50,000 元（5,000,000 分），核验及时采取措施（0 分）、接到通知未及时采取措施（仅连带 2,000,000 分）、
知道或应当知道未采取措施（连带全部 5,000,000 分）及扩大损害未核定 `none` 分支。 -/
theorem art1195_1197_damage_and_notice_concrete :
    let validN : InfringeNotice := { hasPreliminaryEvidence := true, hasRealIdentity := true }
    let timely : PlatformLiabilityCase :=
      { userInfringed := true
      , notice := validN
      , noticeReceived := true
      , timelyNecessaryMeasures := true
      , wrongfulNoticeCausedHarm := false
      , platformKnewOrShouldKnow := false
      , initialDamageFen := 3000000
      , expandedDamageFen := some 2000000
      }
    let untimelyNotice := { timely with timelyNecessaryMeasures := false }
    let knewUntimely := { untimelyNotice with platformKnewOrShouldKnow := true }
    let untimelyUnknownExp := { untimelyNotice with expandedDamageFen := none }
    let wrongful := { timely with userInfringed := false, wrongfulNoticeCausedHarm := true }
    totalDamageFen timely = 5000000 ∧
    platformJointLiabilityAmountFen timely = some 0 ∧
    art1195JointLiabilityOnExpansion untimelyNotice = true ∧
    platformJointLiabilityAmountFen untimelyNotice = some 2000000 ∧
    art1197FullJointLiability knewUntimely = true ∧
    platformJointLiabilityAmountFen knewUntimely = some 5000000 ∧
    platformJointLiabilityAmountFen untimelyUnknownExp = none ∧
    rightHolderWrongfulNoticeLiable wrongful = true := by
  decide

/-- 第 1196 条、第 201 条第 1 款具体算例：第 100 日转送声明到达权利人，15 日口径下第 100 日不计入、
第 101 日起算、第 115 日为末日（当日不终止，且当日收到投诉通知阻止终止），第 116 日届满（未收到通知 `none` 或
第 116 日迟到通知均须及时终止所采取的措施）。 -/
theorem art1196_fifteen_day_window_concrete :
    let validCN : CounterNotice := { hasNonInfringementEvidence := true, hasRealIdentity := true }
    let day115None : CounterNoticeLoopCase :=
      { counterNotice := validCN
      , forwardedToRightHolder := true
      , forwardDay := 100
      , windowDays := defaultCounterNoticeWindowDays
      , checkDay := 115
      , complaintOrSuitNotifyDay := none
      }
    let day116None := { day115None with checkDay := 116 }
    let day116Timely115 := { day116None with complaintOrSuitNotifyDay := some 115 }
    let day116Late116 := { day116None with complaintOrSuitNotifyDay := some 116 }
    isWithinCounterNoticeWindow 100 15 100 = false ∧
    isWithinCounterNoticeWindow 100 15 101 = true ∧
    isWithinCounterNoticeWindow 100 15 115 = true ∧
    isWithinCounterNoticeWindow 100 15 116 = false ∧
    counterNoticeWindowLength 100 15 = 15 ∧
    mustTerminateMeasures day115None = false ∧
    mustTerminateMeasures day116None = true ∧
    mustTerminateMeasures day116Timely115 = false ∧
    mustTerminateMeasures day116Late116 = true := by
  decide

/-! ## 六、命令行演示输出 -/

/-- 输出第 1195–1197 条网络侵权通知与反通知闭环核验摘要。 -/
def demoOutput : IO Unit := do
  IO.println "=== 《民法典》第 1195–1197 条网络侵权通知与反通知闭环核验 ==="
  IO.println "1. 原有损害 30,000 元 + 扩大损害 20,000 元 = 50,000 元：及时采取措施连带 0 元；通知后未及时采取措施连带 20,000 元；明知/应知未采取措施连带 50,000 元。"
  IO.println "2. 反通知 15 日期间（第 201 条次日起算）：第 100 日送达，第 101 日起算至第 115 日届满；第 115 日收到通知阻止终止，第 116 日未收到通知须终止措施。"

end CnLaw.Semantics.OnlineInfringeNoticeLoop
