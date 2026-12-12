import Init

/-!
# CnLaw.Semantics.ConcealedIllnessMarriage — 《民法典》隐瞒重大疾病可撤销婚姻与一年除斥期间语义建模与守恒证明

本模块依据《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）婚姻家庭编第 1053 条
（语料来源：`corpus/civil_code_family.md` 第 67–69 行）及总则编第 201 条第 1 款（语料来源：`corpus/civil_code_general.md` 第 803 行）
进行正面语义核验；条款编号以阿拉伯数字简称指代语料汉字条号。

计量口径：日期以自然数日序号表示；期间计算与 `CivilTimeLimits.lean` 口径一致，依《民法典》第 201 条第 1 款
“按照年、月、日计算期间的，开始的当日不计入，自下一日开始计算。”（次日起算、闭区间）。
第 1053 条第 2 款所称一年期间按平年整日算术近似 365 日建模，即自知道或者应当知道撤销事由之日 `knowDay` 的次日
`knowDay + 1` 起至 `knowDay + 365` 日止（闭区间）。知道之日 `knowDay` 与提出请求之日 `requestDay` 均以 `Option Nat` 承载，
`none` 分别表示尚未知道且不应当知道（一年期间尚未起算）与尚未向人民法院提出请求，不作静默归零。

## 核验要点

1. **隐瞒重大疾病的撤销事由**（第 1053 条第 1 款）：“一方患有重大疾病的，应当在结婚登记前如实告知另一方；不如实告知的，另一方可以向人民法院请求撤销婚姻。”经证明，撤销事由成立当且仅当一方患有重大疾病且未在结婚登记前如实告知另一方；未患重大疾病或已在结婚登记前如实告知的，均不产生撤销权。
2. **一年除斥期间的起算与届满**（第 1053 条第 2 款、第 201 条第 1 款）：“请求撤销婚姻的，应当自知道或者应当知道撤销事由之日起一年内提出。”结合第 201 条第 1 款，知道当日不计入，次日为期间第 1 日，第 365 日为期间最后一日，第 366 日起期间届满、撤销权消灭。经证明，任意起算日对应的一年内闭区间长度恒为 365 日，且提出日相对于知道日必然且唯一落入当日及之前、一年期间内或期间届满后三类情形之一。
3. **未知道与未提出请求的显式分支**（`Option Nat`）：经证明，即便具备撤销事由，当 `knowDay = none` 时一年期间尚未起算、撤销请求不成立；当 `knowDay = some k` 而 `requestDay = none` 时属尚未提出请求、撤销请求不成立。
4. **具体算例**：设另一方于第 100 日知道对方婚前隐瞒重大疾病，则第 100 日（知道当日）尚未进入次日起算期间，不成立有效请求；第 101 日（次日）起有效成立；第 465 日（第 365 日）仍有效成立；第 466 日（第 366 日）仅晚 1 日即因一年期间届满而丧失撤销权。

## 建模边界与分工声明

建模边界：本模块不建模重大疾病的医学范围认定、是否属于应当知道的事实认定、结婚登记前如实告知的举证责任、
期间最后一日遇法定节假日顺延（《民法典》第 203 条）及自然年闰年对应日核定（个案适用的末日调整须另行核定），
亦不建模第 1052 条因胁迫结婚的撤销与第 1054 条婚姻被撤销后的财产分割、无过错方损害赔偿及子女抚养后果——上述裁量事实由审理者认定。

分工声明：与既有 `CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilTimeLimits.lean`（第 148、152、188、192、195(1)、199 条一般除斥期间与诉讼时效）
条文不重叠、功能互补，本模块专注婚姻家庭编第 1053 条隐瞒重大疾病撤销权；与既有 `CnLaw/Semantics/CivilCommercial/Family/MarriageInvalidity.lean`（第 1047、1051 条无效婚姻）
及 `CnLaw/Semantics/CivilCommercial/Family/DivorceCoolingOff.lean`（第 1077 条离婚冷静期）、`DivorceRegistration.lean`、`DivorceLitigation.lean`（第 1076–1082 条离婚规则）
制度分属可撤销婚姻、无效婚姻与离婚，彼此独立互补。
-/

namespace CnLaw.Semantics.ConcealedIllnessMarriage

/-! ## 一、核心数据结构与判定规则（第 1053 条、第 201 条第 1 款） -/

/-- 第 1053 条第 2 款一年除斥期间的平年整日算术近似（365 日）。 -/
def oneYearDays : Nat := 365

/-- 第 1053 条隐瞒重大疾病撤销婚姻案情输入（知道之日与请求之日均采用 `Option Nat`）。 -/
structure ConcealedIllnessCase where
  hasMajorIllness : Bool
  disclosedBeforeReg : Bool
  knowDay : Option Nat
  requestDay : Option Nat
  deriving Repr, DecidableEq

/-- 第 1053 条撤销婚姻请求的状态分类。 -/
inductive AnnulmentStatus where
  | noGround
  | periodNotStarted
  | notRequested
  | prematureOnKnowDay
  | validAnnulmentRequest
  | periodExpired
  deriving Repr, DecidableEq

/-- 撤销事由要件（第 1053 条第 1 款）：“一方患有重大疾病的，应当在结婚登记前如实告知另一方；不如实告知的，另一方可以向人民法院请求撤销婚姻。” -/
def hasAnnulmentGround (c : ConcealedIllnessCase) : Bool :=
  c.hasMajorIllness && !c.disclosedBeforeReg

/-- 一年期间闭区间判定（第 1053 条第 2 款、第 201 条第 1 款）：“请求撤销婚姻的，应当自知道或者应当知道撤销事由之日起一年内提出。”且“按照年、月、日计算期间的，开始的当日不计入，自下一日开始计算。” -/
def withinOneYearWindow (knowDay requestDay : Nat) : Bool :=
  decide (knowDay < requestDay ∧ requestDay ≤ knowDay + oneYearDays)

/-- 结合可选知道之日与可选请求之日的期间符合性判定；任一日期为 `none` 时返回 `false`。 -/
def isTimelyRequest (knowDay requestDay : Option Nat) : Bool :=
  match knowDay, requestDay with
  | some k, some r => withinOneYearWindow k r
  | _, _ => false

/-- 第 1053 条可撤销婚姻请求是否依法成立的综合判定。 -/
def canAnnulMarriage (c : ConcealedIllnessCase) : Bool :=
  hasAnnulmentGround c && isTimelyRequest c.knowDay c.requestDay

/-- 第 1053 条撤销婚姻请求六态结果判定。 -/
def evaluateAnnulment (c : ConcealedIllnessCase) : AnnulmentStatus :=
  if !hasAnnulmentGround c then
    .noGround
  else
    match c.knowDay, c.requestDay with
    | none, _ => .periodNotStarted
    | some _, none => .notRequested
    | some k, some r =>
      if r ≤ k then
        .prematureOnKnowDay
      else if r ≤ k + oneYearDays then
        .validAnnulmentRequest
      else
        .periodExpired

/-! ## 二、撤销事由与未起算/未请求分支定理（第 1053 条第 1 款） -/

/-- 撤销事由充要条件（第 1053 条第 1 款）：撤销事由成立当且仅当一方患有重大疾病且未在结婚登记前如实告知。 -/
theorem art1053_ground_iff (c : ConcealedIllnessCase) :
    hasAnnulmentGround c = true ↔ c.hasMajorIllness = true ∧ c.disclosedBeforeReg = false := by
  cases c with
  | mk ill disc k r =>
    cases ill <;> cases disc <;> simp [hasAnnulmentGround]

/-- 未患重大疾病排除撤销（第 1053 条第 1 款）：一方未患有重大疾病的，另一方不得依本条请求撤销婚姻。 -/
theorem art1053_no_illness_no_ground (c : ConcealedIllnessCase)
    (h : c.hasMajorIllness = false) :
    canAnnulMarriage c = false := by
  simp [canAnnulMarriage, hasAnnulmentGround, h]

/-- 婚前如实告知排除撤销（第 1053 条第 1 款）：一方已在结婚登记前如实告知的，另一方不得依本条请求撤销婚姻。 -/
theorem art1053_disclosed_no_ground (c : ConcealedIllnessCase)
    (h : c.disclosedBeforeReg = true) :
    canAnnulMarriage c = false := by
  simp [canAnnulMarriage, hasAnnulmentGround, h]

/-- 尚未知道撤销事由分支（`knowDay = none`）：具备撤销事由但尚未知道且不应当知道的，一年期间尚未起算且不构成有效请求。 -/
theorem art1053_knowDay_none_not_started (c : ConcealedIllnessCase)
    (hg : hasAnnulmentGround c = true) (hk : c.knowDay = none) :
    evaluateAnnulment c = .periodNotStarted ∧ canAnnulMarriage c = false := by
  simp [evaluateAnnulment, canAnnulMarriage, isTimelyRequest, hg, hk]

/-- 尚未提出请求分支（`requestDay = none`）：期间已起算但尚未向人民法院提出请求的，不构成有效请求。 -/
theorem art1053_requestDay_none_not_requested (c : ConcealedIllnessCase) (k : Nat)
    (hg : hasAnnulmentGround c = true) (hk : c.knowDay = some k) (hr : c.requestDay = none) :
    evaluateAnnulment c = .notRequested ∧ canAnnulMarriage c = false := by
  simp [evaluateAnnulment, canAnnulMarriage, isTimelyRequest, hg, hk, hr]

/-! ## 三、一年除斥期间起算、届满与守恒不变量（第 1053 条第 2 款、第 201 条第 1 款） -/

/-- 开始当日不计入（第 201 条第 1 款）：知道或者应当知道撤销事由当日不计入一年期间。 -/
theorem art1053_art201_know_day_excluded (k : Nat) :
    withinOneYearWindow k k = false := by
  simp [withinOneYearWindow]

/-- 次日起算（第 201 条第 1 款）：知道或者应当知道撤销事由之日的次日计入一年期间。 -/
theorem art1053_art201_next_day_included (k : Nat) :
    withinOneYearWindow k (k + 1) = true := by
  simp [withinOneYearWindow, oneYearDays]

/-- 届满当日有效（第 1053 条第 2 款）：自知道次日起第 365 日仍在一年期间内。 -/
theorem art1053_last_day_included (k : Nat) :
    withinOneYearWindow k (k + oneYearDays) = true := by
  simp [withinOneYearWindow, oneYearDays]

/-- 届满次日消灭（第 1053 条第 2 款）：超过自知道次日起 365 日的，第 366 日不在一年期间内。 -/
theorem art1053_after_expiry_excluded (k : Nat) :
    withinOneYearWindow k (k + oneYearDays + 1) = false := by
  simp [withinOneYearWindow, oneYearDays]

/-- 期间长度守恒定理：对任意起算日 `k`，闭区间 `[k + 1, k + 365]` 所含整日数恒等于 `oneYearDays`（365 日）。 -/
theorem art1053_window_span_conserved (k : Nat) :
    (k + oneYearDays) - (k + 1) + 1 = oneYearDays := by
  simp [oneYearDays]

/-- 时点三分互斥穷尽守恒定理：对任意知道日 `k` 与请求日 `r`，当日及之前、一年期间内与期间届满后三类情形互斥且穷尽。 -/
theorem art1053_temporal_partition_conserved (k r : Nat) :
    (r ≤ k ∧ withinOneYearWindow k r = false ∧ ¬(k + oneYearDays < r)) ∨
    (¬(r ≤ k) ∧ withinOneYearWindow k r = true ∧ ¬(k + oneYearDays < r)) ∨
    (¬(r ≤ k) ∧ withinOneYearWindow k r = false ∧ k + oneYearDays < r) := by
  by_cases h1 : r ≤ k
  · left
    refine ⟨h1, ?_, ?_⟩
    · simp [withinOneYearWindow]; omega
    · simp [oneYearDays]; omega
  · by_cases h2 : r ≤ k + oneYearDays
    · right; left
      refine ⟨h1, ?_, ?_⟩
      · simp [withinOneYearWindow]; omega
      · omega
    · right; right
      refine ⟨h1, ?_, ?_⟩
      · simp [withinOneYearWindow]; omega
      · omega

/-- 状态分类与综合判定一致性不变量：状态分类为有效撤销请求当且仅当综合判定为真。 -/
theorem art1053_status_valid_iff_can_annul (c : ConcealedIllnessCase) :
    evaluateAnnulment c = .validAnnulmentRequest ↔ canAnnulMarriage c = true := by
  cases c with
  | mk ill disc k r =>
    cases ill <;> cases disc <;> cases k <;> cases r <;>
      simp [evaluateAnnulment, canAnnulMarriage, hasAnnulmentGround, isTimelyRequest, withinOneYearWindow]
    · rename_i kv rv
      by_cases h1 : rv ≤ kv
      · simp [h1]; omega
      · by_cases h2 : rv ≤ kv + oneYearDays
        · simp [h1, h2]; try omega
        · simp [h1, h2]; try omega

/-- 期间届满状态充要条件：状态为期间届满当且仅当具备撤销事由且请求日晚于 `k + 365`。 -/
theorem art1053_status_expired_iff (c : ConcealedIllnessCase) :
    evaluateAnnulment c = .periodExpired ↔
      hasAnnulmentGround c = true ∧
        ∃ k r, c.knowDay = some k ∧ c.requestDay = some r ∧ k + oneYearDays < r := by
  cases c with
  | mk ill disc k r =>
    cases ill <;> cases disc <;> cases k <;> cases r <;>
      simp [evaluateAnnulment, hasAnnulmentGround]
    · rename_i kv rv
      by_cases h1 : rv ≤ kv
      · simp [h1]; omega
      · by_cases h2 : rv ≤ kv + oneYearDays
        · simp [h1, h2]; try omega
        · simp [h1, h2]; try omega

/-! ## 四、法定起算与届满两侧的具体算例 -/

/-- 具体算例一（起算与届满两侧）：第 100 日知道隐瞒重大疾病，第 100 日不计入、第 101 日有效、第 465 日有效、第 466 日届满消灭。 -/
theorem art1053_start_and_end_concrete :
    let cDay100 : ConcealedIllnessCase := ⟨true, false, some 100, some 100⟩
    let cDay101 : ConcealedIllnessCase := ⟨true, false, some 100, some 101⟩
    let cDay465 : ConcealedIllnessCase := ⟨true, false, some 100, some 465⟩
    let cDay466 : ConcealedIllnessCase := ⟨true, false, some 100, some 466⟩
    canAnnulMarriage cDay100 = false ∧ evaluateAnnulment cDay100 = .prematureOnKnowDay ∧
    canAnnulMarriage cDay101 = true ∧ evaluateAnnulment cDay101 = .validAnnulmentRequest ∧
    canAnnulMarriage cDay465 = true ∧ evaluateAnnulment cDay465 = .validAnnulmentRequest ∧
    canAnnulMarriage cDay466 = false ∧ evaluateAnnulment cDay466 = .periodExpired := by
  decide

/-- 具体算例二（事由要件与空值分支）：未知道、未请求、婚前已如实告知与未患重大疾病四类情形均不成立有效撤销请求。 -/
theorem art1053_ground_and_none_concrete :
    let cNoKnow : ConcealedIllnessCase := ⟨true, false, none, some 101⟩
    let cNoReq : ConcealedIllnessCase := ⟨true, false, some 100, none⟩
    let cDisclosed : ConcealedIllnessCase := ⟨true, true, some 100, some 101⟩
    let cHealthy : ConcealedIllnessCase := ⟨false, false, some 100, some 101⟩
    canAnnulMarriage cNoKnow = false ∧ evaluateAnnulment cNoKnow = .periodNotStarted ∧
    canAnnulMarriage cNoReq = false ∧ evaluateAnnulment cNoReq = .notRequested ∧
    canAnnulMarriage cDisclosed = false ∧ evaluateAnnulment cDisclosed = .noGround ∧
    canAnnulMarriage cHealthy = false ∧ evaluateAnnulment cHealthy = .noGround := by
  decide

/-- 演示输出。 -/
def demoOutput : IO Unit := do
  let c100 : ConcealedIllnessCase := ⟨true, false, some 100, some 100⟩
  let c101 : ConcealedIllnessCase := ⟨true, false, some 100, some 101⟩
  let c465 : ConcealedIllnessCase := ⟨true, false, some 100, some 465⟩
  let c466 : ConcealedIllnessCase := ⟨true, false, some 100, some 466⟩
  IO.println "=== 《民法典》第 1053 条隐瞒重大疾病撤销婚姻一年除斥期间 ==="
  IO.println s!"第 100 日（知道当日）: {repr (evaluateAnnulment c100)} / 成立={canAnnulMarriage c100}"
  IO.println s!"第 101 日（次日起算）: {repr (evaluateAnnulment c101)} / 成立={canAnnulMarriage c101}"
  IO.println s!"第 465 日（届满当日）: {repr (evaluateAnnulment c465)} / 成立={canAnnulMarriage c465}"
  IO.println s!"第 466 日（届满次日）: {repr (evaluateAnnulment c466)} / 成立={canAnnulMarriage c466}"

end CnLaw.Semantics.ConcealedIllnessMarriage
