import Init

/-!
# CnLaw.Semantics.PrescriptionSuspensionWindow — 《民法典》第 194 条诉讼时效中止门槛与满六个月宽限语义建模、守恒证明

本模块基于仓库已收录的 `corpus/civil_code_general.md`（第 194 条，语料第 757–769 行，第九章 诉讼时效），
对《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）诉讼时效中止规则进行 Lean 4
正面核验。计量口径：日期以“日序号”自然数表示；六个月按 `180` 日（每月 `30` 日）近似，期间口径与
`CivilTimeLimits.lean` 一致（第 201 条次日起算、闭区间）；第 200–204 条末日（节假日顺延）规则已被
`CivilTimeLimits.lean` 参数化为 `Calendar` 输入，本模块不重复建模，声明互补。

**语料位置说明**：第 194 条位于《民法典》总则编第九章诉讼时效，原文收录于 `corpus/civil_code_general.md`
第 757–769 行；本模块逐字引用该条全文，并已与聚法现行版《中华人民共和国民法典》（2020 年，law_uuid
`b21469a7f5cdcf82352d3b4eefc4804f`）第 194 条交叉核对一致（2026-12-12）。

规范内容：第 194 条规定“在诉讼时效期间的最后六个月内，因下列障碍，不能行使请求权的，诉讼时效中止”，
并以五项法定障碍（不可抗力；无民事行为能力人或者限制民事行为能力人没有法定代理人，或者法定代理人死亡、
丧失民事行为能力、丧失代理权；继承开始后未确定继承人或者遗产管理人；权利人被义务人或者其他人控制；
其他导致权利人不能行使请求权的障碍）为例示；同条第 2 句规定“自中止时效的原因消除之日起满六个月，
诉讼时效期间届满”。由此形成本模块的核心双悬崖：其一为中止门槛——障碍须发生于时效期间的最后六个月内，
其剩余期间不超过六个月（含六个月）的，中止成立；剩余期间超过六个月的，中止不成立。其二为满六个月宽限——
中止原因消除之日决定届满日，自该日起满六个月时效期间届满，消除日每后移一日，届满日随之顺延一日。

## 编号发现列表

1. **中止门槛的充要刻画**（第 194 条第 1 句）：障碍发生日须不早于期间起算日、不晚于原届满日，且原届满日
   减障碍发生日不超过 `180` 日。证明 `art194_within_last_six_months_iff`。
2. **中止门槛双向悬崖**（第 194 条第 1 句）：时效剩 5 个月（150 日）发生障碍的，中止成立；剩 7 个月
   （210 日）发生障碍的，中止不成立；剩 6 个月（180 日，含边界）成立而剩 181 日不成立。证明
   `art194_threshold_cliffs_concrete`。
3. **无障碍与障碍先于门槛**（第 194 条第 1 句）：无障碍的，期间按原届满日届满；障碍发生于最后六个月
   之前的，中止不成立，届满日不受影响。证明 `art194_no_obstacle_no_suspension`、
   `art194_obstacle_before_window_no_suspension`、`art194_no_suspension_expiry_unchanged`。
4. **满六个月宽限的届满日**（第 194 条第 2 句）：中止原因消除之日决定届满日，届满日 = 消除日 + `180` 日。
   证明 `art194_expiry_after_clearing`。
5. **宽限悬崖的算例**（第 194 条第 2 句）：同一障碍（第 50 日发生、原届满日第 230 日、剩余 180 日），
   原因第 100 日消除的届满日为第 280 日，第 200 日消除的届满日为第 380 日——消除日相差 100 日，届满日
   相差 100 日。证明 `art194_grace_cliff_concrete`。
6. **宽限长度守恒**（第 194 条第 2 句）：无论消除日为何，届满日减消除日恒等于 `180` 日。证明
   `art194_suspension_window_conserved`。
7. **宽限不早于原届满日**（第 194 条第 1、2 句）：障碍于最后六个月内发生且消除日不早于障碍发生日的，
   宽限届满日不早于原届满日。证明 `art194_extension_not_earlier`。
8. **中止原因未消除的 `Option Nat` 兜底**（第 194 条第 2 句）：原因尚未消除（`none`）的，期间暂停，
   届满日尚不确定（`none`），不静默归于原届满日。证明 `art194_not_cleared_expiry_none`。
9. **届满日判定的一致性**（第 194 条）：届满日或者为原届满日（中止不成立），或者为 `none`（中止成立而
   原因未消除），或者为消除日加 `180` 日（中止成立且原因已消除），三者互斥且穷尽。证明
   `art194_effective_expiry_consistency`。
10. **中止状态三态划分与一致性**（第 194 条）：状态恰为「未中止」「中止待消除」「中止已消除（宽限）」三者
    之一且两两互斥，状态判定与届满日判定一致。证明 `art194_suspension_active_iff`、
    `art194_status_trichotomy`、`art194_status_mutex`、`art194_status_consistency`。

## 具体算例（悬崖两侧）

- **门槛两侧（剩 5 个月 vs 7 个月）**：时效期间第 0 日起算、第 365 日届满。第 215 日发生障碍的，剩余 150 日
  （5 个月），落在最后六个月内，中止成立；第 155 日发生障碍的，剩余 210 日（7 个月），落在最后六个月之外，
  中止不成立——障碍发生日相差 60 日，中止一个成立、一个不成立。边界上，剩 180 日（6 个月，含）成立而剩
  181 日不成立。
- **宽限两侧（消除日第 100 日 vs 第 200 日）**：时效期间第 0 日起算、第 230 日届满，障碍第 50 日发生（剩余
  180 日，恰在最后六个月边界）。原因第 100 日消除的，届满日为第 280 日；原因第 200 日消除的，届满日为
  第 380 日——消除日晚 100 日，届满日顺延 100 日。
- **原因未消除**：同一障碍若原因尚未消除（`none`），届满日恒为 `none`，期间一直处于中止状态，不因时间经过
  而届满。

建模边界：本模块不建模中止障碍的事实认定（不可抗力等五项障碍的构成、不能行使请求权的因果关系、障碍持续
期间的事实核定），仅以障碍发生日与原因消除日作为输入；不建模第 188 条三年普通期间与二十年最长期间、
第 189 条分期履行起算、第 190–191 条特殊起算、第 192 条抗辩、第 193 条法院不得主动适用、第 195 条中断、
第 196–197 条不适用时效与约定无效、第 198 条仲裁时效、第 199 条除斥期间不适用中止（`CivilTimeLimits.lean`
已建模第 188、192、195(1)、199 条，本模块仅建模第 194 条中止规则，两者互补）；不建模第 200–204 条末日
（节假日顺延）日历规则（已被 `CivilTimeLimits.lean` 参数化为 `Calendar` 输入）；六个月按 `180` 日（每月
`30` 日）近似，个案的闰年与自然月日历核算属外部核定。裁量事实由审理者认定。
-/

namespace CnLaw.Semantics.PrescriptionSuspensionWindow

/-- 六个月的近似日数：按每月 `30` 日计，`6 × 30 = 180` 日。 -/
def sixMonthsDays : Nat := 180

/-- 第 194 条第 1 句中止门槛输入：期间起算日、原届满日与障碍发生日（均为日序号）。 -/
structure Window where
  periodStart : Nat
  originalExpiry : Nat
  obstacleDay : Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 194 条第 1 句：“在诉讼时效期间的最后六个月内，因下列障碍，不能行使请求权的，诉讼时效中止”。
障碍发生日落在最后六个月内的，中止门槛成立：障碍发生日不早于期间起算日、不晚于原届满日，且原届满日减
障碍发生日不超过 `180` 日。 -/
def withinLastSixMonths (w : Window) : Bool :=
  w.periodStart ≤ w.obstacleDay && w.obstacleDay ≤ w.originalExpiry &&
    w.originalExpiry ≤ sixMonthsDays + w.obstacleDay

/-- 第 194 条中止事件输入：障碍发生日与中止原因消除日（`none` 表示尚未消除）。 -/
structure SuspensionEvent where
  obstacleDay : Nat
  causeClearedDay : Option Nat
  deriving Repr, DecidableEq

/-- 第 194 条时效窗口输入：期间起算日、原届满日与中止事件（`none` 表示无障碍）。 -/
structure PrescriptionWindow where
  periodStart : Nat
  originalExpiry : Nat
  obstacle : Option SuspensionEvent
  deriving Repr, DecidableEq

/-- 第 194 条第 1 句中止成立判定：存在障碍且障碍发生日落在最后六个月内的，中止成立。 -/
def suspensionTriggered (w : PrescriptionWindow) : Bool :=
  match w.obstacle with
  | none => false
  | some ev => withinLastSixMonths ⟨w.periodStart, w.originalExpiry, ev.obstacleDay⟩

/-- 第 194 条第 2 句届满日判定：无障碍或者中止不成立的，按原届满日届满；中止成立而原因尚未消除的，期间
暂停、届满日不确定（`none`）；中止成立且原因已于某日消除的，自该日起满六个月届满。 -/
def effectiveExpiry (w : PrescriptionWindow) : Option Nat :=
  match w.obstacle with
  | none => some w.originalExpiry
  | some ev =>
      if suspensionTriggered w then
        match ev.causeClearedDay with
        | none => none
        | some c => some (c + sixMonthsDays)
      else some w.originalExpiry

/-- 第 194 条中止状态：未中止（按原期间届满）、中止待消除（期间暂停）、中止已消除（自消除日满六个月届满）。 -/
inductive SuspensionStatus where
  | normal
  | pending
  | extended
  deriving Repr, DecidableEq

/-- 第 194 条中止状态判定。 -/
def suspensionStatus (w : PrescriptionWindow) : SuspensionStatus :=
  match w.obstacle with
  | none => .normal
  | some ev =>
      if suspensionTriggered w then
        match ev.causeClearedDay with
        | none => .pending
        | some _ => .extended
      else .normal

/-- 第 194 条中止持续状态判定：中止成立且原因尚未消除的，期间处于中止（暂停）状态。 -/
def suspensionActive (w : PrescriptionWindow) : Bool :=
  suspensionTriggered w && (match w.obstacle with
    | none => false
    | some ev => ev.causeClearedDay = none)

/-- 接口与边界规格定理：第 194 条第 1 句中止门槛的充要刻画——障碍发生日落在最后六个月内。 -/
theorem art194_within_last_six_months_iff (w : Window) :
    withinLastSixMonths w = true ↔
      w.periodStart ≤ w.obstacleDay ∧ w.obstacleDay ≤ w.originalExpiry ∧
        w.originalExpiry ≤ sixMonthsDays + w.obstacleDay := by
  simp [withinLastSixMonths, and_assoc]

/-- 反空洞锚定理（`decide` 数字锚 #1）：第 194 条第 1 句中止门槛双向悬崖——时效第 0 日起算、第 365 日
届满，第 215 日（剩 150 日 = 5 个月）发生障碍中止成立，第 155 日（剩 210 日 = 7 个月）不成立；
第 185 日（剩 180 日 = 6 个月，含边界）成立而第 184 日（剩 181 日）不成立。 -/
theorem art194_threshold_cliffs_concrete :
    withinLastSixMonths ⟨0, 365, 215⟩ = true ∧
    withinLastSixMonths ⟨0, 365, 155⟩ = false ∧
    withinLastSixMonths ⟨0, 365, 185⟩ = true ∧
    withinLastSixMonths ⟨0, 365, 184⟩ = false := by
  decide

/-- 反空洞锚定理（`decide` 数字锚 #2）：第 194 条第 2 句宽限悬崖——同一障碍（第 50 日发生、原届满日
第 230 日、剩 180 日），原因第 100 日消除的届满日为第 280 日，第 200 日消除的届满日为第 380 日，
两者相差 100 日。 -/
theorem art194_grace_cliff_concrete :
    effectiveExpiry ⟨0, 230, some ⟨50, some 100⟩⟩ = some 280 ∧
    effectiveExpiry ⟨0, 230, some ⟨50, some 200⟩⟩ = some 380 ∧
    380 - 280 = 100 := by
  decide

/-- 接口与边界规格定理：无障碍的，中止不成立，期间按原届满日届满。 -/
theorem art194_no_obstacle_no_suspension (s e : Nat) :
    suspensionTriggered ⟨s, e, none⟩ = false ∧
      effectiveExpiry ⟨s, e, none⟩ = some e := by
  simp [suspensionTriggered, effectiveExpiry]

/-- 反空洞锚定理（`decide` 数字锚 #3）：障碍先于最后六个月的，中止不成立，届满日不受影响——第 0 日起算、
第 365 日届满，第 155 日（剩 210 日 = 7 个月）发生障碍，届满日仍为第 365 日。 -/
theorem art194_obstacle_before_window_no_suspension :
    suspensionTriggered ⟨0, 365, some ⟨155, none⟩⟩ = false ∧
      effectiveExpiry ⟨0, 365, some ⟨155, none⟩⟩ = some 365 := by
  decide

/-- 接口与边界规格定理：中止门槛不成立的，无论原因是否消除，届满日恒为原届满日。 -/
theorem art194_no_suspension_expiry_unchanged (s e d : Nat) (cleared : Option Nat)
    (h : withinLastSixMonths ⟨s, e, d⟩ = false) :
    effectiveExpiry ⟨s, e, some ⟨d, cleared⟩⟩ = some e := by
  cases cleared <;> simp [effectiveExpiry, suspensionTriggered, h]

/-- 接口与边界规格定理：第 194 条第 2 句——中止成立的，原因于第 `c` 日消除的，届满日为第 `c + 180` 日。 -/
theorem art194_expiry_after_clearing (s e d c : Nat)
    (h : withinLastSixMonths ⟨s, e, d⟩ = true) :
    effectiveExpiry ⟨s, e, some ⟨d, some c⟩⟩ = some (c + sixMonthsDays) := by
  simp [effectiveExpiry, suspensionTriggered, h]

/-- 接口与边界规格定理：第 194 条第 2 句——中止成立而原因尚未消除（`none`）的，届满日恒为 `none`。 -/
theorem art194_not_cleared_expiry_none (s e d : Nat)
    (h : withinLastSixMonths ⟨s, e, d⟩ = true) :
    effectiveExpiry ⟨s, e, some ⟨d, none⟩⟩ = none := by
  simp [effectiveExpiry, suspensionTriggered, h]

/-- 守恒定理：第 194 条第 2 句宽限长度守恒——无论原因消除日为何，届满日减消除日恒等于 `180` 日。 -/
theorem art194_suspension_window_conserved (c : Nat) :
    (c + sixMonthsDays) - c = sixMonthsDays := by
  omega

/-- 接口与边界规格定理：宽限届满日不早于原届满日——障碍于最后六个月内发生且消除日不早于障碍发生日的，
原届满日不晚于消除日加 `180` 日。 -/
theorem art194_extension_not_earlier (s e d c : Nat)
    (h : withinLastSixMonths ⟨s, e, d⟩ = true) (hdc : d ≤ c) :
    e ≤ c + sixMonthsDays := by
  simp [withinLastSixMonths] at h
  omega

/-- 一致性定理：届满日判定与状态判定一致——届满日为 `none` 当且仅当状态为中止待消除；状态为未中止的
届满日恒为原届满日；状态为中止已消除的，届满日为原因消除日加 `180` 日。 -/
theorem art194_effective_expiry_consistency (s e d : Nat) (cleared : Option Nat) :
    (effectiveExpiry ⟨s, e, some ⟨d, cleared⟩⟩ = none ↔
      suspensionStatus ⟨s, e, some ⟨d, cleared⟩⟩ = .pending) ∧
    (suspensionStatus ⟨s, e, some ⟨d, cleared⟩⟩ = .normal →
      effectiveExpiry ⟨s, e, some ⟨d, cleared⟩⟩ = some e) ∧
    (suspensionStatus ⟨s, e, some ⟨d, cleared⟩⟩ = .extended →
      ∃ c, cleared = some c ∧
        effectiveExpiry ⟨s, e, some ⟨d, cleared⟩⟩ = some (c + sixMonthsDays)) := by
  cases cleared <;> by_cases h : withinLastSixMonths ⟨s, e, d⟩ <;>
    simp [effectiveExpiry, suspensionTriggered, suspensionStatus, h]

/-- 接口与边界规格定理：中止持续状态的充要刻画——中止成立且原因尚未消除。 -/
theorem art194_suspension_active_iff (w : PrescriptionWindow) :
    suspensionActive w = true ↔ suspensionTriggered w = true ∧
      ∃ ev, w.obstacle = some ev ∧ ev.causeClearedDay = none := by
  cases w with
  | mk s e o =>
    cases o with
    | none => simp [suspensionActive, suspensionTriggered]
    | some ev =>
      cases ev with
      | mk d c =>
        cases c <;> simp [suspensionActive, suspensionTriggered]

/-- 接口与边界规格定理：中止状态三态划分——任何窗口的状态必为未中止、中止待消除、中止已消除三者之一。 -/
theorem art194_status_trichotomy (w : PrescriptionWindow) :
    suspensionStatus w = .normal ∨ suspensionStatus w = .pending ∨
      suspensionStatus w = .extended := by
  cases w with
  | mk s e o =>
    cases o with
    | none => simp [suspensionStatus]
    | some ev =>
      cases ev with
      | mk d c =>
        cases c <;> by_cases h : withinLastSixMonths ⟨s, e, d⟩ <;>
          simp [suspensionStatus, suspensionTriggered, h]

/-- 接口与边界规格定理：中止状态两两互斥——未中止、中止待消除、中止已消除三者不可能同时成立。 -/
theorem art194_status_mutex (w : PrescriptionWindow) :
    (suspensionStatus w = .normal → suspensionStatus w ≠ .pending) ∧
    (suspensionStatus w = .normal → suspensionStatus w ≠ .extended) ∧
    (suspensionStatus w = .pending → suspensionStatus w ≠ .extended) := by
  cases w with
  | mk s e o =>
    cases o with
    | none => simp [suspensionStatus]
    | some ev =>
      cases ev with
      | mk d c =>
        cases c <;> by_cases h : withinLastSixMonths ⟨s, e, d⟩ <;>
          simp [suspensionStatus, suspensionTriggered, h]

/-- 一致性定理：状态判定与届满日判定一致——状态为未中止当且仅当中止门槛不成立；状态为中止待消除当且仅当
中止门槛成立且原因尚未消除。 -/
theorem art194_status_consistency (s e d : Nat) (cleared : Option Nat) :
    (suspensionStatus ⟨s, e, some ⟨d, cleared⟩⟩ = .normal ↔
      withinLastSixMonths ⟨s, e, d⟩ = false) ∧
    (suspensionStatus ⟨s, e, some ⟨d, cleared⟩⟩ = .pending ↔
      withinLastSixMonths ⟨s, e, d⟩ = true ∧ cleared = none) := by
  cases cleared <;> by_cases h : withinLastSixMonths ⟨s, e, d⟩ <;>
    simp [suspensionStatus, suspensionTriggered, h]

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第 194 条中止
门槛与满六个月宽限锚点算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第194条诉讼时效中止门槛与满六个月宽限"
  IO.println s!"    - 门槛两侧(剩5个月 vs 剩7个月): {repr (CnLaw.Semantics.PrescriptionSuspensionWindow.withinLastSixMonths ⟨0, 365, 215⟩)} / {repr (CnLaw.Semantics.PrescriptionSuspensionWindow.withinLastSixMonths ⟨0, 365, 155⟩)} | 边界(剩180日 vs 剩181日): {repr (CnLaw.Semantics.PrescriptionSuspensionWindow.withinLastSixMonths ⟨0, 365, 185⟩)} / {repr (CnLaw.Semantics.PrescriptionSuspensionWindow.withinLastSixMonths ⟨0, 365, 184⟩)}"
  IO.println s!"    - 宽限两侧(消除第100日 vs 第200日): 届满 {repr (CnLaw.Semantics.PrescriptionSuspensionWindow.effectiveExpiry ⟨0, 230, some ⟨50, some 100⟩⟩)} / {repr (CnLaw.Semantics.PrescriptionSuspensionWindow.effectiveExpiry ⟨0, 230, some ⟨50, some 200⟩⟩)} | 差 {380 - 280}"
  IO.println s!"    - 原因未消除(none): 届满 {repr (CnLaw.Semantics.PrescriptionSuspensionWindow.effectiveExpiry ⟨0, 230, some ⟨50, none⟩⟩)} 状态 {repr (CnLaw.Semantics.PrescriptionSuspensionWindow.suspensionStatus ⟨0, 230, some ⟨50, none⟩⟩)} 中止中 {CnLaw.Semantics.PrescriptionSuspensionWindow.suspensionActive ⟨0, 230, some ⟨50, none⟩⟩}"
  IO.println s!"    - 障碍先于门槛(第155日发生,剩210日): 届满 {repr (CnLaw.Semantics.PrescriptionSuspensionWindow.effectiveExpiry ⟨0, 365, some ⟨155, none⟩⟩)} 状态 {repr (CnLaw.Semantics.PrescriptionSuspensionWindow.suspensionStatus ⟨0, 365, some ⟨155, none⟩⟩)}"

end CnLaw.Semantics.PrescriptionSuspensionWindow
