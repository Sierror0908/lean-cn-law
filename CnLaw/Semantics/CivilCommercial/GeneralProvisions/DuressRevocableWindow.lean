import Init

/-!
# CnLaw.Semantics.DuressRevocableWindow — 《民法典》第 150 条胁迫撤销权除斥期间起算点与一年窗口语义建模、守恒证明

本模块基于仓库已收录的 `corpus/civil_code_general.md`（第 150 条、第 152 条第 1 款第（二）项、第 201 条），
对《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）胁迫撤销权的除斥期间起算点
悬崖进行 Lean 4 正面核验。计量口径：日期以“日序号”自然数表示；一年除斥期间按 `365` 日平年整日近似建模，
依第 201 条第 1 款“按照年、月、日计算期间的，开始的当日不计入，自下一日开始计算。”自胁迫行为终止之日
次日起算、按闭区间算至届满日；第 200–204 条末日（节假日顺延）规则已被 `CivilTimeLimits.lean` 参数化为
`Calendar` 输入，本模块不重复建模，声明互补。

规范内容：第 150 条规定，一方或者第三人以胁迫手段，使对方在违背真实意思的情况下实施的民事法律行为，
受胁迫方有权请求人民法院或者仲裁机构予以撤销。第 152 条第 1 款第（二）项规定，当事人受胁迫，自胁迫行为
终止之日起一年内没有行使撤销权的，撤销权消灭。由此形成本模块的核心悬崖：一年除斥期间的起算点是胁迫行为
终止之日，而非民事法律行为实施之日，亦非知道撤销事由之日。

## 编号发现列表

1. **胁迫撤销权的构成要件**（第 150 条）：以一方或者第三人之一为胁迫行为人、且使对方违背真实意思实施
   民事法律行为为要件；证明 `hasDuressGround` 的充要刻画，并以真值组合算例核验“一方”与“第三人”在撤销权
   成立上的等价性（`art150_duress_ground_cliffs_concrete`、`art150_duress_ground_iff`、
   `art150_third_party_ground_iff`）。
2. **一年除斥期间的起算点悬崖**（第 150 条、第 152 条第 1 款第（二）项）：起算点为胁迫行为终止之日；
   证明届满日仅由终止日决定，与行为实施日、知道日、请求日无关（`art150_deadline_determined_by_termination`），
   且届满日不早于以行为日或知道日起算的届满日（`art150_correct_anchor_not_earlier`）；具体算例：行为第 50 日
   实施、知道第 60 日、胁迫第 100 日终止，第 420 日请求依行为日起算（届满第 415 日）即告消灭、第 465 日请求
   依知道日起算（届满第 425 日）即告消灭，而依终止日起算（届满第 465 日）均存续（`art150_act_anchor_wrong_concrete`、
   `art150_knowledge_anchor_wrong_concrete`）。
3. **一年除斥期间的双向悬崖**（第 152 条第 1 款第（二）项）：终止日第 100 日时，第 464 日、第 465 日请求
   存续而第 466 日请求消灭；终止日第 0 日时，第 365 日存续而第 366 日消灭（`art150_one_year_cliff_concrete`）。
4. **撤销权状态的三态划分与守恒**（第 152 条）：撤销权状态恰为“存续”“消灭”与「胁迫未终止、期间未起算」三者
   之一且两两互斥（`art150_status_trichotomy`、`art150_status_mutex`）；证明存续与消灭互补、状态判定与届满日
   判定一致（`art150_alive_extinguished_conserved`、`art150_status_consistency`）。
5. **期间长度守恒**（第 152 条第 1 款第（二）项）：无论终止日为何，届满日减终止日恒等于 `365` 日
   （`art150_window_length_conserved`）。
6. **`Option Nat` 终止日兜底**（第 150 条、第 152 条）：胁迫行为终止日缺失（`none`，即胁迫尚未终止或终止日
   不明）时，一年期间尚未起算，撤销权不消灭；证明 `none` 分支恒为“未起算”状态、恒存续且不消灭
   （`art150_unterminated_alive_iff`、`art150_unterminated_not_extinguished`）。

## 具体算例

- **一年除斥两侧**：胁迫第 100 日终止，受胁迫方第 465 日请求撤销的，撤销权存续；第 466 日请求的，撤销权
  消灭——届满日第 465 日一侧与第 466 日一侧各 1 日之差，撤销权一个存续、一个消灭。
- **起算点悬崖**：民事法律行为第 50 日实施、受胁迫方第 60 日知道撤销事由、胁迫第 100 日终止。以行为日起算
  （届满第 415 日）或知道日起算（届满第 425 日），第 420 日、第 465 日请求均告消灭；以胁迫终止日起算
  （届满第 465 日），第 420 日、第 465 日请求均存续——起算点晚 50 日，同一请求日由消灭翻转为存续。

## 建模边界

建模边界：本模块不建模撤销裁决的实体审查（胁迫手段的认定、违背真实意思的举证、撤销程序的管辖与仲裁机构
选择）、撤销效力（被撤销的行为自始没有法律约束力，第 155 条由外部核验）、五年绝对除斥上限（第 152 条第 2 句
由 `CivilTimeLimits.lean` 参数化建模）、第 152 条第 1 款第（一）（三）项事由（知道或者应当知道撤销事由之日起
一年、重大误解的当事人自知道或者应当知道撤销事由之日起九十日、明确表示或者以自己的行为表明放弃撤销权），
以及第 148 条欺诈与第 149 条第三人欺诈（第 149 条由同批 `third-party-fraud-voidable` 建模）——裁量事实由
审理者认定。本模块仅建模第 150 条的起算点“自胁迫行为终止之日”与第 152 条第 1 款第（二）项的一年期间长度
口径；期间长度援引第 152 条一年除斥口径，与 `CivilTimeLimits.lean` 的 `Calendar` 参数化期间计算互补。
-/

namespace CnLaw.Semantics.DuressRevocableWindow

/-- 一年除斥期间长度（日）：按 `365` 日平年整日近似，自终止日次日起算、闭区间算至届满日。 -/
def oneYearDays : Nat := 365

/-- 第 150 条胁迫撤销权构成要件输入：胁迫行为人是否为一方、是否为第三人，以及是否使对方违背真实意思。 -/
structure DuressGround where
  byParty : Bool
  byThirdParty : Bool
  againstTrueIntention : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 150 条：“一方或者第三人以胁迫手段，使对方在违背真实意思的情况下实施的民事法律行为，受胁迫方有权请求人民法院或者仲裁机构予以撤销。”
一方或者第三人之一以胁迫手段使对方违背真实意思实施民事法律行为的，受胁迫方取得撤销权；两者均未实施胁迫或者
未违背真实意思的，撤销权不成立。 -/
def hasDuressGround (g : DuressGround) : Bool :=
  (g.byParty || g.byThirdParty) && g.againstTrueIntention

/-- 撤销权行使窗口输入：民事法律行为实施日、胁迫行为终止日（`none` 表示尚未终止或者终止日不明）、
知道撤销事由之日与请求撤销之日（均为日序号）。 -/
structure RevocationWindow where
  actDay : Nat
  coercionEndDay : Option Nat
  knownDay : Nat
  requestDay : Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 152 条第 1 款第（二）项：“当事人受胁迫，自胁迫行为终止之日起一年内没有行使撤销权”，
撤销权消灭。一年除斥期间自胁迫行为终止之日起算：依第 201 条第 1 款开始的当日不计入、自次日起算，按闭区间
算至届满日，故届满日 = 终止日 + `365`。 -/
def revocationDeadline (coercionEndDay : Nat) : Nat := coercionEndDay + oneYearDays

/-- 撤销权状态：存续（请求在一年除斥期间内，含届满日）、消灭（一年期间届满未行使）、未起算（胁迫尚未终止）。 -/
inductive RevocationStatus where
  | timely
  | extinguished
  | unterminated
  deriving Repr, DecidableEq

/-- 撤销权状态判定：终止日缺失的，一年期间尚未起算；终止日存在的，请求日不晚于届满日的存续，晚于届满日的消灭。 -/
def evaluateRevocation (w : RevocationWindow) : RevocationStatus :=
  match w.coercionEndDay with
  | none => .unterminated
  | some endDay => if w.requestDay ≤ revocationDeadline endDay then .timely else .extinguished

/-- 撤销权已消灭的判定：终止日缺失的，一年期间尚未起算，撤销权不消灭；终止日存在的，请求日晚于届满日的消灭。 -/
def revocationExtinguished (w : RevocationWindow) : Bool :=
  match w.coercionEndDay with
  | none => false
  | some endDay => decide (revocationDeadline endDay < w.requestDay)

/-- 撤销权存续（尚未消灭）判定：撤销权未消灭即存续。 -/
def revocationAlive (w : RevocationWindow) : Bool := !revocationExtinguished w

/-- 届满日提取：仅由胁迫行为终止日决定，与行为实施日、知道日、请求日无关。 -/
def revocationDeadlineAt (w : RevocationWindow) : Option Nat :=
  w.coercionEndDay.map revocationDeadline

/-- 反空洞锚定理（`decide` 枚举锚 #1）：第 150 条“一方或者第三人”行为人与“违背真实意思”要件的真值组合。
一方或者第三人以胁迫手段且违背真实意思的，撤销权成立；两者均未实施胁迫或者未违背真实意思的，撤销权不成立。 -/
theorem art150_duress_ground_cliffs_concrete :
    hasDuressGround ⟨true, false, true⟩ = true ∧
    hasDuressGround ⟨false, true, true⟩ = true ∧
    hasDuressGround ⟨false, false, true⟩ = false ∧
    hasDuressGround ⟨true, true, true⟩ = true ∧
    hasDuressGround ⟨true, false, false⟩ = false ∧
    hasDuressGround ⟨false, true, false⟩ = false ∧
    hasDuressGround ⟨false, false, false⟩ = false := by
  decide

/-- 接口与边界规格定理：第 150 条撤销权成立的充要条件为存在一方或者第三人的胁迫行为且使对方违背真实意思。 -/
theorem art150_duress_ground_iff (g : DuressGround) :
    hasDuressGround g = true ↔
      (g.byParty = true ∨ g.byThirdParty = true) ∧ g.againstTrueIntention = true := by
  cases g with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

/-- 接口与边界规格定理：第 150 条未区分胁迫行为人是合同一方还是第三人——第三人实施胁迫且违背真实意思的，
撤销权同样成立。 -/
theorem art150_third_party_ground_iff (byThirdParty againstTrueIntention : Bool) :
    hasDuressGround ⟨false, byThirdParty, againstTrueIntention⟩ = true ↔
      byThirdParty = true ∧ againstTrueIntention = true := by
  cases byThirdParty <;> cases againstTrueIntention <;> decide

/-- 反空洞锚定理（`decide` 数字锚 #1）：第 152 条第 1 款第（二）项一年除斥期间的双向悬崖。
胁迫第 100 日终止时，第 464 日、第 465 日请求撤销的存续，第 466 日及第 1000 日请求的消灭；胁迫第 0 日
终止时，第 365 日请求的存续、第 366 日请求的消灭。 -/
theorem art150_one_year_cliff_concrete :
    evaluateRevocation ⟨0, some 100, 60, 464⟩ = .timely ∧
    evaluateRevocation ⟨0, some 100, 60, 465⟩ = .timely ∧
    evaluateRevocation ⟨0, some 100, 60, 466⟩ = .extinguished ∧
    evaluateRevocation ⟨0, some 100, 60, 1000⟩ = .extinguished ∧
    evaluateRevocation ⟨0, some 0, 0, 365⟩ = .timely ∧
    evaluateRevocation ⟨0, some 0, 0, 366⟩ = .extinguished := by
  decide

/-- 接口与边界规格定理：一年除斥期间届满日仅由胁迫行为终止日决定，与行为实施日、知道日、请求日无关。 -/
theorem art150_deadline_determined_by_termination
    (act₁ act₂ known₁ known₂ request₁ request₂ endDay : Nat) :
    revocationDeadlineAt ⟨act₁, some endDay, known₁, request₁⟩ =
      revocationDeadlineAt ⟨act₂, some endDay, known₂, request₂⟩ := by
  simp [revocationDeadlineAt, revocationDeadline]

/-- 接口与边界规格定理：以胁迫终止日起算的届满日不早于以行为日或知道日起算的届满日——起算点越晚，
撤销权存续越久，故起算点的选择直接决定撤销权的生死。 -/
theorem art150_correct_anchor_not_earlier (actDay knownDay endDay : Nat)
    (ha : actDay ≤ endDay) (hk : knownDay ≤ endDay) :
    actDay + oneYearDays ≤ revocationDeadline endDay ∧
      knownDay + oneYearDays ≤ revocationDeadline endDay := by
  simp only [revocationDeadline, oneYearDays]
  omega

/-- 反空洞锚定理（`decide` 数字锚 #2）：起算点悬崖——行为日第 50 日、知道日第 60 日、胁迫第 100 日终止，
第 420 日请求依终止日起算存续，而依行为日起算（届满第 415 日）已消灭。 -/
theorem art150_act_anchor_wrong_concrete :
    evaluateRevocation ⟨50, some 100, 60, 420⟩ = .timely ∧
      revocationDeadline 50 < 420 := by
  decide

/-- 反空洞锚定理（`decide` 数字锚 #3）：起算点悬崖——行为日第 50 日、知道日第 60 日、胁迫第 100 日终止，
第 465 日请求依终止日起算存续，而依知道日起算（届满第 425 日）已消灭。 -/
theorem art150_knowledge_anchor_wrong_concrete :
    evaluateRevocation ⟨50, some 100, 60, 465⟩ = .timely ∧
      revocationDeadline 60 < 465 := by
  decide

/-- 接口与边界规格定理：撤销权状态三态划分——任何窗口的状态必为存续、消灭、未起算三者之一。 -/
theorem art150_status_trichotomy (w : RevocationWindow) :
    evaluateRevocation w = .timely ∨ evaluateRevocation w = .extinguished ∨
      evaluateRevocation w = .unterminated := by
  cases w with
  | mk _ e _ r =>
    cases e with
    | none => simp [evaluateRevocation]
    | some endDay =>
      simp only [evaluateRevocation]
      by_cases h : r ≤ revocationDeadline endDay <;> simp [h]

/-- 接口与边界规格定理：撤销权状态两两互斥——存续、消灭、未起算三者不可能同时成立。 -/
theorem art150_status_mutex (w : RevocationWindow) :
    (evaluateRevocation w = .timely → evaluateRevocation w ≠ .extinguished) ∧
    (evaluateRevocation w = .timely → evaluateRevocation w ≠ .unterminated) ∧
    (evaluateRevocation w = .extinguished → evaluateRevocation w ≠ .unterminated) := by
  cases w with
  | mk _ e _ r =>
    cases e with
    | none => simp [evaluateRevocation]
    | some endDay =>
      simp only [evaluateRevocation]
      by_cases h : r ≤ revocationDeadline endDay <;> simp [h]

/-- 守恒定理：撤销权存续与消灭互补——存续当且仅当未消灭，二者恒为该窗口的一体两面。 -/
theorem art150_alive_extinguished_conserved (w : RevocationWindow) :
    revocationAlive w = ! revocationExtinguished w := by
  simp [revocationAlive]

/-- 一致性定理：状态判定与存续/消灭判定一致——存续等价于状态非消灭，消灭等价于消灭判定成立，
未起算等价于终止日缺失。 -/
theorem art150_status_consistency (w : RevocationWindow) :
    (evaluateRevocation w = .timely ↔ revocationAlive w = true ∧ w.coercionEndDay.isSome) ∧
    (evaluateRevocation w = .extinguished ↔ revocationExtinguished w = true) ∧
    (evaluateRevocation w = .unterminated ↔ w.coercionEndDay = none) := by
  cases w with
  | mk _ e _ r =>
    cases e with
    | none => simp [evaluateRevocation, revocationAlive, revocationExtinguished]
    | some endDay =>
      simp only [evaluateRevocation, revocationExtinguished, revocationAlive]
      by_cases h : r ≤ revocationDeadline endDay
      · have hn : ¬ revocationDeadline endDay < r := by omega
        simp [h, hn]
      · have hl : revocationDeadline endDay < r := by omega
        simp [h, hl]

/-- 守恒定理：期间长度守恒——无论胁迫行为终止日为何，届满日减终止日恒等于 `365` 日。 -/
theorem art150_window_length_conserved (endDay : Nat) :
    revocationDeadline endDay - endDay = oneYearDays := by
  simp [revocationDeadline, oneYearDays]

/-- 反空洞锚定理（`decide` 数字锚 #4）：`Option Nat` 终止日兜底——胁迫尚未终止（`none`）时，一年期间
尚未起算，状态恒为未起算且撤销权恒存续，不因请求日遥远而消灭。 -/
theorem art150_unterminated_alive_iff (actDay knownDay requestDay : Nat) :
    evaluateRevocation ⟨actDay, none, knownDay, requestDay⟩ = .unterminated ∧
      revocationAlive ⟨actDay, none, knownDay, requestDay⟩ = true := by
  simp [evaluateRevocation, revocationAlive, revocationExtinguished]

/-- 接口与边界规格定理：`Option Nat` 终止日兜底——胁迫尚未终止（`none`）时，撤销权恒不消灭。 -/
theorem art150_unterminated_not_extinguished (actDay knownDay requestDay : Nat) :
    revocationExtinguished ⟨actDay, none, knownDay, requestDay⟩ = false := by
  simp [revocationExtinguished]

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第 150 条起算点悬崖与一年除斥窗口锚点算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第150条胁迫撤销权起算点与一年除斥窗口"
  IO.println s!"    - 第150条构成(一方/第三人/违背真意): {repr (CnLaw.Semantics.DuressRevocableWindow.hasDuressGround ⟨true, false, true⟩)} / {repr (CnLaw.Semantics.DuressRevocableWindow.hasDuressGround ⟨false, true, true⟩)} / {repr (CnLaw.Semantics.DuressRevocableWindow.hasDuressGround ⟨false, false, true⟩)}"
  IO.println s!"    - 一年除斥(终止第100日; 第464/465/466日请求): {repr (CnLaw.Semantics.DuressRevocableWindow.evaluateRevocation ⟨0, some 100, 60, 464⟩)} / {repr (CnLaw.Semantics.DuressRevocableWindow.evaluateRevocation ⟨0, some 100, 60, 465⟩)} / {repr (CnLaw.Semantics.DuressRevocableWindow.evaluateRevocation ⟨0, some 100, 60, 466⟩)}"
  IO.println s!"    - 起算点悬崖(行为50/知道60/终止100): 第420日正确起算 {repr (CnLaw.Semantics.DuressRevocableWindow.evaluateRevocation ⟨50, some 100, 60, 420⟩)} vs 行为日届满 {CnLaw.Semantics.DuressRevocableWindow.revocationDeadline 50} | 第465日正确起算 {repr (CnLaw.Semantics.DuressRevocableWindow.evaluateRevocation ⟨50, some 100, 60, 465⟩)} vs 知道日届满 {CnLaw.Semantics.DuressRevocableWindow.revocationDeadline 60} | 终止日届满 {CnLaw.Semantics.DuressRevocableWindow.revocationDeadline 100}"
  IO.println s!"    - 胁迫未终止(none)第1000日: 状态 {repr (CnLaw.Semantics.DuressRevocableWindow.evaluateRevocation ⟨0, none, 0, 1000⟩)} / 存续 {CnLaw.Semantics.DuressRevocableWindow.revocationAlive ⟨0, none, 0, 1000⟩} / 消灭 {CnLaw.Semantics.DuressRevocableWindow.revocationExtinguished ⟨0, none, 0, 1000⟩}"

end CnLaw.Semantics.DuressRevocableWindow
