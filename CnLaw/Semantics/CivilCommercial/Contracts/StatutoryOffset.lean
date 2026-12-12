import Init

/-!
# 《民法典》法定抵销与约定抵销核验（第 568、569 条）

本模块基于仓库已收录的 `corpus/civil_code_contracts.md`（第 568、569 条），对《民法典》合同编通则中的
法定抵销与约定抵销规则进行 Lean 4 正面核验。

规范内容：第 568 条第 1 款确立了法定抵销制度——当事人互负债务，且该债务的标的物种类、品质相同的，
任何一方可以将自己的债务与对方的到期债务抵销；但根据债务性质、按照当事人约定或者依照法律规定
不得抵销的除外。据此，法定抵销以四项要件全部齐备为前提：其一，双方互负债务；其二，双方债务的
标的物种类、品质相同；其三，双方债务均已届履行期，任何一方债务未届期的，法定抵销均不成立；
其四，不属于依债务性质、按照当事人约定或者依照法律规定不得抵销的债务。第 568 条第 2 款规定了
抵销的行使方法与生效时点：当事人主张抵销的，应当通知对方；抵销通知自到达对方时生效——通知到达
之前，双方债务各自独立存在，互不发生消灭的效果；到达之日，双方债务在等额范围内同时消灭，超出
等额范围的余额部分不受影响；且抵销的意思表示不得附条件或者附期限，附条件或者附期限的抵销通知
不发生抵销的效力。第 569 条规定了约定抵销：当事人互负债务而标的物种类、品质不相同的，经协商一致，
也可以抵销——约定抵销不受标的物种类品质相同要件的约束，但以双方协商一致为要件，未经协商一致的，
不得抵销。

## 建模口径与未建模范围声明
- 日期统一以绝对整日（`Nat`）在同一时间轴上比较：双方债务届期日与抵销通知到达日均取同一绝对日次。
  第 568 条第 2 款项下通知自到达对方时生效，按到达当日（含当日及其后）发生等额消灭效果建模；到达
  当日之前双方债务独立存在。本模块仅比较既定的届期日与到达日，不计算期间；与既有 `CivilTimeLimits.lean`
  （总则编第 200–204 条）及 `DivorceCoolingOff.lean`（第 201 条第 1 款）的绝对整日口径一致，期间的起算
  （第 200–201 条）与节假日顺延（第 203 条）属外部核定，不在本模块重复建模。
- 债务金额以非负整数元（`Nat`）计量；等额消灭额为双方债务中的较小者，任一方剩余债务为其原债务减去
  消灭额，超出消灭额的余额不受影响。
- 第 568 条第 1 款文义表述为将自己的债务与“对方的到期债务”抵销，本专题认领口径以双方债务均已届履行期
  为四项要件之一（任一债务未届期的法定抵销即不成立），本模块据此按双方债务届期日均不晚于抵销通知
  到达日建模。
- 注释中的条文编号以阿拉伯数字简称指代语料原文的汉字条号（如第 568 条即语料第五百六十八条），条文
  内容引文逐字取自 `corpus/civil_code_contracts.md` 第 455–459 行。
- 与既有模块的分工边界：`AssignedClaimSetoff.lean` 建模第 549 条债权转让场景下债务人向受让人主张
  抵销的依据判断，并明示一般抵销要件由外部核定，该等一般要件由本模块第 568、569 条的核验补足，两者
  条文不重叠；同批 `DebtAssignmentNotice.lean`（第 546–549 条）建模债权转让通知效力链条并在事实已定
  前提下刻画第 549 条转让场景特别抵销权，与本模块第 568、569 条一般抵销条文不重叠、互为边界；
  `InsolvencySetoff.lean` 建模《企业破产法》第 40 条及破产程序中抵销的特别限制，属特别法
  规则，与本模块一般规则互补；`Contracts/DebtAllocation.lean` 与 `Contracts/Payment.lean` 头部均声明不覆盖
  抵销，由本模块填补；`SuretyshipContract.lean` 第 702 条为保证人援引债务人抵销权拒绝承担保证责任的
  规则，不涉及本模块条文。
- 抵销通知应采取的形式、通知效力争议的举证分配、超过诉讼时效或自然债务的抵销限制、约定抵销中协商
  一致的个案认定，以及法定抵销与约定抵销竞合时的选择，均属外部范围，不在本模块建模。
-/

namespace CnLaw.Semantics.StatutoryOffset

/-- 第 568 条法定抵销要件核验输入：双方是否互负债务、标的物是否种类品质相同、双方债务届期日与
抵销通知到达日（绝对整日）、以及是否属于依债务性质、当事人约定或者依照法律规定不得抵销的债务。 -/
structure OffsetElements where
  mutualDebts : Bool
  sameKindQuality : Bool
  myDebtDueDay : Nat
  counterDebtDueDay : Nat
  noticeArrivalDay : Nat
  barredByNatureLawOrAgreement : Bool
  deriving Repr, DecidableEq

/-- 第 568 条届期要件：双方债务届期日均不晚于抵销通知到达日，任何一方债务未届期的即不满足。 -/
def bothDebtsDue (e : OffsetElements) : Bool :=
  e.myDebtDueDay ≤ e.noticeArrivalDay && e.counterDebtDueDay ≤ e.noticeArrivalDay

/-- 《民法典》第 568 条第 1 款：
“当事人互负债务，该债务的标的物种类、品质相同的，任何一方可以将自己的债务与对方的到期债务抵销；但是，根据债务性质、按照当事人约定或者依照法律规定不得抵销的除外。”
四项要件全部齐备（互负债务、标的物种类品质相同、双方债务均届期、不属于不得抵销情形）时，法定抵销成立。 -/
def statutoryOffsetAvailable (e : OffsetElements) : Bool :=
  e.mutualDebts && e.sameKindQuality && bothDebtsDue e && !e.barredByNatureLawOrAgreement

/-- 抵销通知生效前后双方债务的状态：主张方剩余债务、对方剩余债务与已在等额范围内消灭的数额
（单位：元）。 -/
structure DebtState where
  myRemaining : Nat
  counterRemaining : Nat
  extinct : Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 568 条第 2 款：
“当事人主张抵销的，应当通知对方。通知自到达对方时生效。抵销不得附条件或者附期限。”
`conditional` 表示抵销通知附条件或者附期限：附条件或者附期限的通知不发生抵销的效力；通知到达当日
之前双方债务独立存在；到达当日（含当日及其后）双方债务在等额范围内同时消灭，消灭额为双方债务中的
较小者。 -/
def setoffEffect (noticeArrivalDay effectDay : Nat) (conditional : Bool)
    (myDebt counterDebt : Nat) : DebtState :=
  if conditional then ⟨myDebt, counterDebt, 0⟩
  else if effectDay < noticeArrivalDay then ⟨myDebt, counterDebt, 0⟩
  else
    let m := min myDebt counterDebt
    ⟨myDebt - m, counterDebt - m, m⟩

/-- 《民法典》第 569 条：
“当事人互负债务，标的物种类、品质不相同的，经协商一致，也可以抵销。”
标的物种类品质不相同时，约定抵销不受第 568 条种类品质相同要件的约束，经双方协商一致即可抵销；
未经协商一致的不得抵销。 -/
def consensualOffsetAvailable (mutualDebts consensus : Bool) : Bool :=
  mutualDebts && consensus

/-- 第 568 条四要件齐备性核验：双方债务届期日均为第 100 日时，抵销通知第 99 日到达的，因届期要件
不满足而法定抵销不成立，第 100 日及第 101 日到达的成立；对方债务第 101 日才届期而通知第 100 日
到达的同样不成立，第 101 日到达的成立；互负债务、种类品质相同、不属于不得抵销情形任一缺失的，
均不成立。 -/
theorem art568_availability_cliffs_concrete :
    statutoryOffsetAvailable ⟨true, true, 100, 100, 99, false⟩ = false ∧
    statutoryOffsetAvailable ⟨true, true, 100, 100, 100, false⟩ = true ∧
    statutoryOffsetAvailable ⟨true, true, 100, 100, 101, false⟩ = true ∧
    statutoryOffsetAvailable ⟨true, true, 100, 101, 100, false⟩ = false ∧
    statutoryOffsetAvailable ⟨true, true, 100, 101, 101, false⟩ = true ∧
    statutoryOffsetAvailable ⟨false, true, 100, 100, 100, false⟩ = false ∧
    statutoryOffsetAvailable ⟨true, false, 100, 100, 100, false⟩ = false ∧
    statutoryOffsetAvailable ⟨true, true, 100, 100, 100, true⟩ = false := by
  decide

/-- 第 568 条全称充要条件：法定抵销成立，当且仅当双方互负债务、标的物种类品质相同、双方债务届期日
均不晚于抵销通知到达日、且不属于依债务性质、按照当事人约定或者依照法律规定不得抵销的债务。 -/
theorem art568_availability_iff (e : OffsetElements) :
    statutoryOffsetAvailable e = true ↔
      e.mutualDebts = true ∧ e.sameKindQuality = true ∧
        e.myDebtDueDay ≤ e.noticeArrivalDay ∧ e.counterDebtDueDay ≤ e.noticeArrivalDay ∧
        !e.barredByNatureLawOrAgreement = true := by
  simp [statutoryOffsetAvailable, bothDebtsDue, Bool.and_eq_true, and_assoc]

/-- 第 568 条全称边界：任何一方债务届期日晚于抵销通知到达日的，届期要件不满足，法定抵销不成立。 -/
theorem art568_any_undue_debt_bars (e : OffsetElements)
    (h : e.noticeArrivalDay < e.myDebtDueDay ∨ e.noticeArrivalDay < e.counterDebtDueDay) :
    statutoryOffsetAvailable e = false := by
  rcases h with h | h
  · have hb : ¬ (e.myDebtDueDay ≤ e.noticeArrivalDay) := by omega
    simp [statutoryOffsetAvailable, bothDebtsDue, hb]
  · have hb : ¬ (e.counterDebtDueDay ≤ e.noticeArrivalDay) := by omega
    simp [statutoryOffsetAvailable, bothDebtsDue, hb]

/-- 第 568 条但书全称边界：属于依债务性质、按照当事人约定或者依照法律规定不得抵销的债务的，
法定抵销不成立。 -/
theorem art568_proviso_bars (e : OffsetElements)
    (h : e.barredByNatureLawOrAgreement = true) :
    statutoryOffsetAvailable e = false := by
  simp [statutoryOffsetAvailable, bothDebtsDue, h]

/-- 第 568 条第 2 款等额消灭与金额守恒核验：主张方债务 500000 元、对方债务 300000 元时，通知到达
当日双方债务各消灭 300000 元，主张方剩余 200000 元、对方剩余 0 元；债务数额对调后消灭额不变，双方
剩余 0 元与 200000 元；双方债务相等时全部消灭；通知到达前一日及附条件或者附期限的通知均不发生
消灭效果。 -/
theorem art568_equal_extinction_concrete :
    setoffEffect 100 100 false 500000 300000 = ⟨200000, 0, 300000⟩ ∧
    setoffEffect 100 100 false 300000 500000 = ⟨0, 200000, 300000⟩ ∧
    setoffEffect 100 100 false 300000 300000 = ⟨0, 0, 300000⟩ ∧
    setoffEffect 100 99 false 500000 300000 = ⟨500000, 300000, 0⟩ ∧
    setoffEffect 100 100 true 500000 300000 = ⟨500000, 300000, 0⟩ := by
  decide

/-- 第 568 条第 2 款生效时点全称边界：抵销通知到达当日之前，通知尚未生效，双方债务各自独立存在，
互不发生消灭效果。 -/
theorem art568_notice_before_arrival_no_effect (arrivalDay effectDay myDebt counterDebt : Nat)
    (h : effectDay < arrivalDay) :
    setoffEffect arrivalDay effectDay false myDebt counterDebt = ⟨myDebt, counterDebt, 0⟩ := by
  simp [setoffEffect, h]

/-- 第 568 条第 2 款附条件附期限禁止全称定理：附条件或者附期限的抵销通知不发生抵销的效力，双方
债务均不消灭。 -/
theorem art568_conditional_notice_invalid (arrivalDay effectDay myDebt counterDebt : Nat) :
    setoffEffect arrivalDay effectDay true myDebt counterDebt = ⟨myDebt, counterDebt, 0⟩ := by
  rfl

/-- 第 568 条第 2 款生效时点全称定理：不附条件亦不附期限的抵销通知，自到达对方当日（含当日及其后）
起生效，双方债务在等额范围内同时消灭，消灭额为双方债务中的较小者。 -/
theorem art568_notice_effect_at_arrival (arrivalDay effectDay myDebt counterDebt : Nat)
    (h : arrivalDay ≤ effectDay) :
    setoffEffect arrivalDay effectDay false myDebt counterDebt =
      ⟨myDebt - min myDebt counterDebt, counterDebt - min myDebt counterDebt,
        min myDebt counterDebt⟩ := by
  simp [setoffEffect, Nat.not_lt.mpr h]

/-- 第 568 条第 2 款金额守恒全称定理：抵销通知生效后，双方债务在等额范围内同时消灭——任何一方
的剩余债务加消灭额恒等于其原债务额，超出等额范围的部分不受影响。 -/
theorem art568_extinction_conserved (arrivalDay effectDay myDebt counterDebt : Nat)
    (h : arrivalDay ≤ effectDay) :
    ∃ s, setoffEffect arrivalDay effectDay false myDebt counterDebt = s ∧
      s.extinct + s.myRemaining = myDebt ∧
      s.extinct + s.counterRemaining = counterDebt := by
  refine ⟨⟨myDebt - min myDebt counterDebt, counterDebt - min myDebt counterDebt,
    min myDebt counterDebt⟩, art568_notice_effect_at_arrival arrivalDay effectDay myDebt counterDebt h,
    ?_, ?_⟩ <;> (simp only <;> omega)

/-- 第 568 条第 2 款余额归属全称定理：对方债务不多于主张方债务时，等额消灭后主张方仅余差额，
对方债务全部消灭。 -/
theorem art568_surplus_unaffected (arrivalDay effectDay myDebt counterDebt : Nat)
    (h : arrivalDay ≤ effectDay) (hle : counterDebt ≤ myDebt) :
    ∃ s, setoffEffect arrivalDay effectDay false myDebt counterDebt = s ∧
      s.myRemaining = myDebt - counterDebt ∧ s.counterRemaining = 0 := by
  refine ⟨⟨myDebt - min myDebt counterDebt, counterDebt - min myDebt counterDebt,
    min myDebt counterDebt⟩, art568_notice_effect_at_arrival arrivalDay effectDay myDebt counterDebt h,
    ?_, ?_⟩ <;> (simp only <;> omega)

/-- 第 569 条全称充要条件：约定抵销成立，当且仅当双方互负债务且经协商一致；标的物种类品质是否
相同不影响其成立。 -/
theorem art569_consensual_offset_iff (mutualDebts consensus : Bool) :
    consensualOffsetAvailable mutualDebts consensus = true ↔
      mutualDebts = true ∧ consensus = true := by
  cases mutualDebts <;> cases consensus <;> simp [consensualOffsetAvailable]

/-- 第 569 条全称边界：未经协商一致的，不得抵销。 -/
theorem art569_no_consensus_no_offset (mutualDebts : Bool) :
    consensualOffsetAvailable mutualDebts false = false := by
  cases mutualDebts <;> rfl

/-- 第 568 条与第 569 条衔接全称定理：标的物种类品质不相同时，法定抵销不成立，但经协商一致的，
约定抵销成立——约定抵销不受种类品质相同要件的约束。 -/
theorem art569_different_kind_consensus_enables (e : OffsetElements) (consensus : Bool)
    (hDiff : e.sameKindQuality = false) (hm : e.mutualDebts = true) (hc : consensus = true) :
    statutoryOffsetAvailable e = false ∧ consensualOffsetAvailable e.mutualDebts consensus = true := by
  refine ⟨?_, ?_⟩
  · simp [statutoryOffsetAvailable, bothDebtsDue, hDiff]
  · simp [consensualOffsetAvailable, hm, hc]

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第 568/569 条锚点算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第568/569条法定抵销四要件、通知到达生效与约定抵销"
  IO.println s!"    - 第568条四要件(届期100日、通知99/100日到达; 对方届期101日、通知100日到达): {repr (CnLaw.Semantics.StatutoryOffset.statutoryOffsetAvailable ⟨true, true, 100, 100, 99, false⟩)} / {repr (CnLaw.Semantics.StatutoryOffset.statutoryOffsetAvailable ⟨true, true, 100, 100, 100, false⟩)} / {repr (CnLaw.Semantics.StatutoryOffset.statutoryOffsetAvailable ⟨true, true, 100, 101, 100, false⟩)}"
  IO.println s!"    - 第568条等额消灭(50万/30万到达日→余20万/0/30万; 到达前一日→50万/30万/0; 附条件→50万/30万/0): {repr (CnLaw.Semantics.StatutoryOffset.setoffEffect 100 100 false 500000 300000)} / {repr (CnLaw.Semantics.StatutoryOffset.setoffEffect 100 99 false 500000 300000)} / {repr (CnLaw.Semantics.StatutoryOffset.setoffEffect 100 100 true 500000 300000)}"
  IO.println s!"    - 第569条约定抵销(协商一致 vs 未协商一致): {repr (CnLaw.Semantics.StatutoryOffset.consensualOffsetAvailable true true)} / {repr (CnLaw.Semantics.StatutoryOffset.consensualOffsetAvailable true false)}"

end CnLaw.Semantics.StatutoryOffset
