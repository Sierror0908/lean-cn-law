import Init

/-!
# CnLaw.Semantics.OfferWithdrawalPriority — 《民法典》要约撤回时序语义建模、撤回优先顺序守恒证明与建模边界

本模块基于仓库已收录的 `corpus/civil_code_general.md`（第 141 条）与 `corpus/civil_code_contracts.md`
（第 475 条），对《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）意思表示撤回的
生效时点规则进行 Lean 4 正面核验。计量口径：本专题不涉货币金额（如涉金额则统一以分（fen）为单位，
1 元 = 100 分）；日期以“日序号”自然数表示；可选到达日均以 `Option Nat` 承载；期间口径与
`CivilTimeLimits.lean` 一致（第 201 条次日起算、闭区间），本模块仅比较既定的到达日，不计算期间。

规范内容：第 141 条规定“行为人可以撤回意思表示。撤回意思表示的通知应当在意思表示到达相对人前或者与意思表示
同时到达相对人。”据此，撤回意思表示的效力取决于撤回通知与意思表示到达相对人的先后顺序：撤回通知先于意思
表示到达，或者与意思表示同时到达的，撤回有效，意思表示自始不发生效力（要约因撤回而失效）；撤回通知后于
意思表示到达的，撤回无效，意思表示的效力依其自身生效规则确定（要约不因该撤回而消灭）。第 475 条并规定
“要约可以撤回。要约的撤回适用本法第一百四十一条的规定。”——本模块以要约为适用场景，撤回对象为要约这一
意思表示。

## 编号发现列表

1. **撤回生效的时点悬崖**（第 141 条、第 475 条）：设要约到达受要约人之日为 `D`、撤回通知到达受要约人之日为
   `W`，则以 `W ≤ D` 为撤回有效的充要条件——`W = D − 1`（先于到达）与 `W = D`（同时到达）撤回均有效，要约
   失效；`W = D + 1`（后于到达）撤回无效，要约不因该撤回而消灭。证明具体算例 `D = 100` 时
   `W = 99 / 100 / 101` 三态双向悬崖（`art141_withdrawal_cliff_concrete`）。
2. **撤回有效与要约存活的互斥穷尽（守恒）**（第 141 条）：对任意到达日 `(D, W)`，撤回有效与要约存活必居其一
   且仅居其一，二者是撤回通知是否晚于要约到达的一枚硬币之两面。证明 `art141_priority_partition`、
   `art141_mutual_exclusion`。
3. **同时到达的独立地位**（第 141 条）：文义将“到达相对人前”与“同时到达”并列，`W = D` 与 `W < D` 同属撤回
   有效；证明 `art141_simultaneous_arrival_succeeds` 与分类定理 `art141_class_simultaneous_iff`。
4. **后于到达即阻断撤回**（第 141 条）：`D < W` 时撤回通知不发生撤回效力，要约存活；证明
   `art141_after_arrival_bars_withdrawal` 与 `art141_class_after_iff`。
5. **到达日缺失不作认定（`none` 兜底）**（第 141 条）：任一到达日未到时（`Option Nat` 为 `none`），本模块既不
   认定撤回有效亦不认定要约存活，统一返回 `none`，不静默归零；证明 `art141_option_unknown_none`。
6. **到达日平移不变性**（第 141 条）：先后关系仅取决于两到达日之差，整体平移同一日数 `k` 不改变撤回效力与
   要约存活结论；证明 `art141_translation_invariant`。
7. **先于到达的具体算例**（第 141 条、第 475 条）：要约第 100 日到达，撤回通知第 99 日到达（先于一日）与第
   100 日到达（同时）均使撤回有效、要约失效；第 101 日到达（后于一日）则撤回无效、要约存活——一日之差即
   跨越撤回生效时点悬崖的两侧。

建模边界：本模块不建模第 137 条意思表示生效时点本身（同批 `ContractFormationTiming` 模块核验对话方式、非
对话方式与数据电文的到达与生效规则；本模块仅以到达日为输入，两者互补不重叠）；不建模第 477 条要约撤销
（revocation）与撤回（withdrawal）的区分及撤销规则；不建模撤回通知的形式、到达的举证与事实认定、数据电文
进入指定系统的时点核算（第 137 条范围），以及撤回意思表示后当事人之间的返还与损害赔偿（衔接
`Contracts/Termination.lean` 第 563–566 条合同权利义务终止的一般规则，本模块不重复建模）。期间起算
（第 200–201 条）与节假日顺延（第 203 条）属外部核定，不在本模块计算。
-/

namespace CnLaw.Semantics.OfferWithdrawalPriority

/-- 第 141 条撤回时点输入：要约到达受要约人之日与撤回通知到达受要约人之日（均可缺省为 `none`，表示到达
事实尚未确定）。 -/
structure WithdrawalTiming where
  offerArrivalDay : Option Nat
  withdrawalArrivalDay : Option Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 141 条：
“行为人可以撤回意思表示。撤回意思表示的通知应当在意思表示到达相对人前或者与意思表示同时到达相对人。”
撤回通知到达日不晚于意思表示到达日的，撤回有效。 -/
def withdrawalSucceedsOn (offerDay withdrawalDay : Nat) : Bool :=
  withdrawalDay ≤ offerDay

/-- 《民法典》第 141 条反面：撤回通知到达日严格晚于意思表示到达日的，撤回不发生效力，要约不因该撤回而
消灭（其自身生效问题由第 137 条外部核定）。 -/
def offerSurvivesWithdrawalOn (offerDay withdrawalDay : Nat) : Bool :=
  offerDay < withdrawalDay

/-- 两个到达日均已知（均非 `none`）时，方为本模块可作认定的情形。 -/
def bothArrivalsKnown (t : WithdrawalTiming) : Bool :=
  t.offerArrivalDay.isSome && t.withdrawalArrivalDay.isSome

/-- 第 141 条撤回效力判定：两到达日均已知时返回 `some (W ≤ D)`；任一到达日缺省时返回 `none`，不作认定。 -/
def withdrawalEffective (t : WithdrawalTiming) : Option Bool :=
  match t.offerArrivalDay, t.withdrawalArrivalDay with
  | some d, some w => some (withdrawalSucceedsOn d w)
  | _, _ => none

/-- 第 141 条要约因撤回而失效：与撤回效力同义，撤回有效即要约失效。 -/
def offerWithdrawn (t : WithdrawalTiming) : Option Bool :=
  withdrawalEffective t

/-- 第 141 条要约不因撤回而消灭：两到达日均已知时返回 `some (D < W)`；任一到达日缺省时返回 `none`。 -/
def offerNotWithdrawn (t : WithdrawalTiming) : Option Bool :=
  match t.offerArrivalDay, t.withdrawalArrivalDay with
  | some d, some w => some (offerSurvivesWithdrawalOn d w)
  | _, _ => none

/-- 第 141 条撤回优先顺序分类：先于到达、同时到达、后于到达与不能认定四态。 -/
inductive WithdrawalClass where
  | before
  | simultaneous
  | after
  | undetermined
  deriving Repr, DecidableEq

/-- 第 141 条分类函数：`W < D` 为先于到达，`W = D` 为同时到达，`D < W` 为后于到达；任一到达日缺省为不能
认定。 -/
def classifyWithdrawal (t : WithdrawalTiming) : WithdrawalClass :=
  match t.offerArrivalDay, t.withdrawalArrivalDay with
  | some d, some w =>
      if w < d then WithdrawalClass.before
      else if w = d then WithdrawalClass.simultaneous
      else WithdrawalClass.after
  | _, _ => WithdrawalClass.undetermined

/-- 反空洞锚定理（`decide` 数字锚 #1）：第 141 条撤回时点悬崖两侧算例。
要约第 100 日到达时，撤回通知第 99 日（先于一日）与第 100 日（同时）到达的，撤回有效、要约不存活；
第 101 日（后于一日）到达的，撤回无效、要约存活。另以第 200 日算例核验平移位置上的同一悬崖。 -/
theorem art141_withdrawal_cliff_concrete :
    withdrawalSucceedsOn 100 99 = true ∧
    withdrawalSucceedsOn 100 100 = true ∧
    withdrawalSucceedsOn 100 101 = false ∧
    offerSurvivesWithdrawalOn 100 99 = false ∧
    offerSurvivesWithdrawalOn 100 100 = false ∧
    offerSurvivesWithdrawalOn 100 101 = true ∧
    withdrawalSucceedsOn 200 199 = true ∧
    withdrawalSucceedsOn 200 201 = false := by
  decide

/-- 反空洞锚定理（`decide` 枚举锚 #2）：第 141 条 `Option Nat` 口径全分支。
两到达日均已知时，撤回效力与要约失效均返回 `some (W ≤ D)`，要约不失效返回 `some (D < W)`；任一到达日
缺省时三项均返回 `none`，不作认定。 -/
theorem art141_option_branches_concrete :
    withdrawalEffective ⟨some 100, some 99⟩ = some true ∧
    withdrawalEffective ⟨some 100, some 100⟩ = some true ∧
    withdrawalEffective ⟨some 100, some 101⟩ = some false ∧
    withdrawalEffective ⟨none, some 100⟩ = none ∧
    withdrawalEffective ⟨some 100, none⟩ = none ∧
    withdrawalEffective ⟨none, none⟩ = none ∧
    offerWithdrawn ⟨some 100, some 100⟩ = some true ∧
    offerNotWithdrawn ⟨some 100, some 101⟩ = some true ∧
    offerNotWithdrawn ⟨some 100, some 99⟩ = some false ∧
    offerNotWithdrawn ⟨none, some 100⟩ = none := by
  decide

/-- 反空洞锚定理（`decide` 枚举锚 #3）：第 141 条优先顺序分类全分支。
第 99 / 100 / 101 日到达分别归入先于到达、同时到达、后于到达；任一到达日缺省均归入不能认定。 -/
theorem art141_class_decide_concrete :
    classifyWithdrawal ⟨some 100, some 99⟩ = WithdrawalClass.before ∧
    classifyWithdrawal ⟨some 100, some 100⟩ = WithdrawalClass.simultaneous ∧
    classifyWithdrawal ⟨some 100, some 101⟩ = WithdrawalClass.after ∧
    classifyWithdrawal ⟨none, some 100⟩ = WithdrawalClass.undetermined ∧
    classifyWithdrawal ⟨some 100, none⟩ = WithdrawalClass.undetermined ∧
    classifyWithdrawal ⟨none, none⟩ = WithdrawalClass.undetermined := by
  decide

/-- 接口与边界规格定理：第 141 条撤回有效的充要刻画——撤回通知到达日不晚于要约到达日。 -/
theorem art141_succeeds_iff_not_after (offerDay withdrawalDay : Nat) :
    withdrawalSucceedsOn offerDay withdrawalDay = true ↔ withdrawalDay ≤ offerDay := by
  simp [withdrawalSucceedsOn]

/-- 接口与边界规格定理：第 141 条要约存活的充要刻画——撤回通知到达日严格晚于要约到达日。 -/
theorem art141_survives_iff_strictly_after (offerDay withdrawalDay : Nat) :
    offerSurvivesWithdrawalOn offerDay withdrawalDay = true ↔ offerDay < withdrawalDay := by
  simp [offerSurvivesWithdrawalOn]

/-- 一致性/守恒定理（撤回有效与要约存活的互斥穷尽）：对任意到达日，恰居其一——要么撤回有效且要约不存活，
要么撤回无效且要约存活。 -/
theorem art141_priority_partition (offerDay withdrawalDay : Nat) :
    (withdrawalSucceedsOn offerDay withdrawalDay = true ∧
        offerSurvivesWithdrawalOn offerDay withdrawalDay = false) ∨
    (withdrawalSucceedsOn offerDay withdrawalDay = false ∧
        offerSurvivesWithdrawalOn offerDay withdrawalDay = true) := by
  unfold withdrawalSucceedsOn offerSurvivesWithdrawalOn
  by_cases h : withdrawalDay ≤ offerDay
  · left
    have hw : ¬ offerDay < withdrawalDay := by omega
    simp [h, hw]
  · right
    have hw : offerDay < withdrawalDay := by omega
    simp [h, hw]

/-- 一致性定理（撤回有效与要约存活互斥）：二者不得同时成立。 -/
theorem art141_mutual_exclusion (offerDay withdrawalDay : Nat) :
    ¬ (withdrawalSucceedsOn offerDay withdrawalDay = true ∧
        offerSurvivesWithdrawalOn offerDay withdrawalDay = true) := by
  intro h
  have h1 : withdrawalDay ≤ offerDay := by simpa [withdrawalSucceedsOn] using h.1
  have h2 : offerDay < withdrawalDay := by simpa [offerSurvivesWithdrawalOn] using h.2
  omega

/-- 规则定理（先于到达）：撤回通知先于要约到达的，撤回有效且要约不存活。 -/
theorem art141_before_arrival_succeeds (offerDay withdrawalDay : Nat)
    (h : withdrawalDay < offerDay) :
    withdrawalSucceedsOn offerDay withdrawalDay = true ∧
      offerSurvivesWithdrawalOn offerDay withdrawalDay = false := by
  have hle : withdrawalDay ≤ offerDay := by omega
  have hnlt : ¬ offerDay < withdrawalDay := by omega
  simp [withdrawalSucceedsOn, offerSurvivesWithdrawalOn, hle, hnlt]

/-- 规则定理（同时到达）：撤回通知与要约同时到达的，撤回有效且要约不存活——同时到达与先于到达同属
撤回有效。 -/
theorem art141_simultaneous_arrival_succeeds (offerDay : Nat) :
    withdrawalSucceedsOn offerDay offerDay = true ∧
      offerSurvivesWithdrawalOn offerDay offerDay = false := by
  simp [withdrawalSucceedsOn, offerSurvivesWithdrawalOn]

/-- 规则定理（后于到达）：撤回通知后于要约到达的，撤回无效且要约存活。 -/
theorem art141_after_arrival_bars_withdrawal (offerDay withdrawalDay : Nat)
    (h : offerDay < withdrawalDay) :
    withdrawalSucceedsOn offerDay withdrawalDay = false ∧
      offerSurvivesWithdrawalOn offerDay withdrawalDay = true := by
  have hle : ¬ withdrawalDay ≤ offerDay := by omega
  simp [withdrawalSucceedsOn, offerSurvivesWithdrawalOn, hle, h]

/-- 一致性/守恒定理（到达日平移不变性）：两到达日整体平移同一日数，撤回效力与要约存活结论不变——先后
关系仅取决于差值。 -/
theorem art141_translation_invariant (offerDay withdrawalDay shift : Nat) :
    withdrawalSucceedsOn (offerDay + shift) (withdrawalDay + shift) =
        withdrawalSucceedsOn offerDay withdrawalDay ∧
    offerSurvivesWithdrawalOn (offerDay + shift) (withdrawalDay + shift) =
        offerSurvivesWithdrawalOn offerDay withdrawalDay := by
  unfold withdrawalSucceedsOn offerSurvivesWithdrawalOn
  simp [Nat.add_le_add_iff_right, Nat.add_lt_add_iff_right]

/-- 接口与边界规格定理：两到达日均已知时，撤回效力、要约失效与要约不失效均返回 `some`，且分别等于
`W ≤ D` 与 `D < W` 的判定。 -/
theorem art141_option_known_some_iff (offerDay withdrawalDay : Nat) :
    withdrawalEffective ⟨some offerDay, some withdrawalDay⟩ =
        some (withdrawalSucceedsOn offerDay withdrawalDay) ∧
    offerWithdrawn ⟨some offerDay, some withdrawalDay⟩ =
        some (withdrawalSucceedsOn offerDay withdrawalDay) ∧
    offerNotWithdrawn ⟨some offerDay, some withdrawalDay⟩ =
        some (offerSurvivesWithdrawalOn offerDay withdrawalDay) := by
  simp [withdrawalEffective, offerWithdrawn, offerNotWithdrawn]

/-- 接口与边界规格定理（`none` 兜底）：任一到达日缺省时，撤回效力、要约失效、要约不失效均返回 `none`，
优先顺序分类为不能认定——不静默归零。 -/
theorem art141_option_unknown_none (t : WithdrawalTiming)
    (h : bothArrivalsKnown t = false) :
    withdrawalEffective t = none ∧ offerWithdrawn t = none ∧
      offerNotWithdrawn t = none ∧
      classifyWithdrawal t = WithdrawalClass.undetermined := by
  cases t with
  | mk o w =>
    cases o <;> cases w <;>
      simp [bothArrivalsKnown, withdrawalEffective, offerWithdrawn, offerNotWithdrawn,
        classifyWithdrawal] at h ⊢

/-- 接口与边界规格定理：先于到达分类的充要刻画。 -/
theorem art141_class_before_iff (offerDay withdrawalDay : Nat) :
    classifyWithdrawal ⟨some offerDay, some withdrawalDay⟩ = WithdrawalClass.before ↔
      withdrawalDay < offerDay := by
  simp only [classifyWithdrawal]
  by_cases h : withdrawalDay < offerDay <;> by_cases he : withdrawalDay = offerDay <;>
    simp [h, he] <;> omega

/-- 接口与边界规格定理：同时到达分类的充要刻画。 -/
theorem art141_class_simultaneous_iff (offerDay withdrawalDay : Nat) :
    classifyWithdrawal ⟨some offerDay, some withdrawalDay⟩ = WithdrawalClass.simultaneous ↔
      withdrawalDay = offerDay := by
  simp only [classifyWithdrawal]
  by_cases h : withdrawalDay < offerDay <;> by_cases he : withdrawalDay = offerDay <;>
    simp [h, he] <;> omega

/-- 接口与边界规格定理：后于到达分类的充要刻画。 -/
theorem art141_class_after_iff (offerDay withdrawalDay : Nat) :
    classifyWithdrawal ⟨some offerDay, some withdrawalDay⟩ = WithdrawalClass.after ↔
      offerDay < withdrawalDay := by
  simp only [classifyWithdrawal]
  by_cases h : withdrawalDay < offerDay <;> by_cases he : withdrawalDay = offerDay <;>
    simp [h, he] <;> omega

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第 141 / 475 条
要约撤回时序悬崖算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第141条/第475条要约撤回时序悬崖与撤回优先顺序"
  IO.println s!"    - 第141条撤回效力(要约第100日到达): 撤回通知第99/100/101日到达 → 有效/有效/无效: {CnLaw.Semantics.OfferWithdrawalPriority.withdrawalSucceedsOn 100 99} / {CnLaw.Semantics.OfferWithdrawalPriority.withdrawalSucceedsOn 100 100} / {CnLaw.Semantics.OfferWithdrawalPriority.withdrawalSucceedsOn 100 101}"
  IO.println s!"    - 第141条要约存活: 第99/100/101日到达 → 不存活/不存活/存活: {CnLaw.Semantics.OfferWithdrawalPriority.offerSurvivesWithdrawalOn 100 99} / {CnLaw.Semantics.OfferWithdrawalPriority.offerSurvivesWithdrawalOn 100 100} / {CnLaw.Semantics.OfferWithdrawalPriority.offerSurvivesWithdrawalOn 100 101}"
  IO.println s!"    - 第141条Option口径(⟨some 100, some 99⟩ / ⟨some 100, some 101⟩ / ⟨none, some 100⟩): {repr (CnLaw.Semantics.OfferWithdrawalPriority.withdrawalEffective ⟨some 100, some 99⟩)} / {repr (CnLaw.Semantics.OfferWithdrawalPriority.withdrawalEffective ⟨some 100, some 101⟩)} / {repr (CnLaw.Semantics.OfferWithdrawalPriority.withdrawalEffective ⟨none, some 100⟩)}"
  IO.println s!"    - 第141条优先顺序分类(before/simultaneous/after/undetermined): {repr (CnLaw.Semantics.OfferWithdrawalPriority.classifyWithdrawal ⟨some 100, some 99⟩)} / {repr (CnLaw.Semantics.OfferWithdrawalPriority.classifyWithdrawal ⟨some 100, some 100⟩)} / {repr (CnLaw.Semantics.OfferWithdrawalPriority.classifyWithdrawal ⟨some 100, some 101⟩)} / {repr (CnLaw.Semantics.OfferWithdrawalPriority.classifyWithdrawal ⟨none, some 100⟩)}"

end CnLaw.Semantics.OfferWithdrawalPriority
