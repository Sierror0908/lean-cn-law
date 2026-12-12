import Init

/-!
# CnLaw.Semantics.PeriodEndDayAdjust — 《民法典》期间末日对应日规则与法定休假日顺延语义建模与一致性证明

版本与口径：本模块依据《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）总则编第十章「期间计算」
第二百零二条与第二百零三条（语料 `corpus/civil_code_general.md` 第 807 行、第 809 行、第 811 行），对按照年、月
计算期间的到期日规则与期间最后一日遇法定休假日的顺延规则进行 Lean 4 正面核验。

条号更正（三处声明之一）：第四批菜单与任务书将该主题标注为民法典 202/204，并把“期间的最后一日是法定休假日的，
以法定休假日结束的次日为期间的最后一日”描述为第 204 条。经逐字核对语料，该末日顺延规则实际位于**第二百零三条**；
**第二百零四条**为“期间的计算方法依照本法的规定，但是法律另有规定或者当事人另有约定的除外”之转致条款
（法律另有规定或当事人另有约定优先）。本模块按语料实际位置逐字引用并建模第 202 条与第 203 条，不重复建模
第 200 条（期间计量单位）、第 201 条（开始的当日不计入、自下一日起算）与第 204 条（转致条款）。

计量口径：日期以公历年、月、日的自然数三元组表示；期间的最后一日为一日序，不涉金额；业务时间截止以
`Option Nat`（分钟）承载，`none` 表示无业务时间、适用二十四时（第 203 条第 2 款）。

互补关系（边界声明）：`CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilTimeLimits.lean` 已将第 200–204 条期间日历规则
参数化为 `Calendar := Nat → Duration → Option Nat` 输入（`lastDay` 直接消费该参数），本模块正是该抽象接口在
第 202/203 条上的**具体实现**：以显式 `Date` 与休假日判定计算对应日、月末日与顺延日。两模块互补——
`CivilTimeLimits` 不实现任何具体日历，本模块不重复其第 148/152/188/192/195/199 条期间参数化结构。

## 编号发现列表

1. **对应日规则**（第 202 条）：“按照年、月计算期间的，到期月的对应日为期间的最后一日；没有对应日的，
   月末日为期间的最后一日。” 经证明，自 1 年 1 月 31 日起 1 个月的最后一日为 1 年 2 月 28 日月末（2 月无 31 日），
   而自 1 年 12 月 31 日起 1 个月的最后一日为 2 年 1 月 31 日对应日（1 月有 31 日）；
   并全称证明对应日存在则取对应日、对应日不存在则取月末日（`art202_corresponding_day_iff`、
   `art202_no_clamp_when_corresponding_exists`、`art202_clamp_when_no_corresponding_day`）。

2. **闰年与非闰年对应日规则**（第 202 条）：自 2020 年 2 月 29 日起 1 年的最后一日为 2021 年 2 月 28 日月末（2021 年非闰年
   无 2 月 29 日），自 2020 年 2 月 29 日起 4 年的最后一日为 2024 年 2 月 29 日对应日（2024 年闰年）
   （`art202_leap_day_cliff_concrete`）。

3. **末日顺延规则**（第 203 条第 1 款）：“期间的最后一日是法定休假日的，以法定休假日结束的次日为期间的最后一日。”
   经证明，末日为法定休假日时顺延至该休假日结束之次日，非休假日时不顺延；并以连续休假日算例验证「休假日结束」
   （`art203_holiday_shift_cliff_concrete`、`art203_holiday_shift_iff`、`art203_no_holiday_no_shift`）。

4. **期间末日整链一致性**（第 202 条 + 第 203 条）：第 203 条适用于第 202 条算出的最后一日；非休假日时
   整链结果等于第 202 条结果，休假日时等于休假日结束之次日，二者必居其一（`art202_203_consistency`、
   `art202_203_pipeline_no_holiday`、`art202_203_pipeline_holiday`）。

5. **业务时间截止与 `Option Nat`**（第 203 条第 2 款）：“期间的最后一日的截止时间为二十四时；有业务时间的，
   停止业务活动的时间为截止时间。” 以 `Option Nat`（分钟）承载业务时间，`none` → 1440（二十四时），
   `some t` → t，不静默归零（`art203_cutoff_none_midnight`、`art203_cutoff_some_business`、
   `art203_cutoff_within_day`）。

6. **月序算术与合并计算**（第 202 条）：证明到期月的月序按「月序减一加月数」对 12 取模、年份按商进位
   （`art202_month_arithmetic`），以及年、月合并计算与总月数一次计算一致（`art202_years_months_combined`）。

## 具体算例

- **对应日与月末日**：自 1 年 1 月 31 日起 1 个月，2 月无 31 日，期间最后一日为 1 年 2 月 28 日月末；自 1 年
  12 月 31 日起 1 个月，1 月有 31 日，期间最后一日为 2 年 1 月 31 日对应日。
- **闰年与非闰年**：自 2020 年 2 月 29 日起 1 年，2021 年非闰年无 2 月 29 日，末日为 2021 年 2 月 28 日；起 4 年至
  2024 年闰年，末日为 2024 年 2 月 29 日对应日。
- **法定休假日顺延**：2024 年 1 月 6 日（周六）为单日休假日时，末日 1 月 6 日顺延至次日 1 月 7 日，而末日 1 月 7 日
  非休假日则不顺延；连续休假日 1 月 6 日至 1 月 7 日（结束日 1 月 7 日），末日 1 月 6 日顺延至 1 月 8 日。

建模边界：本模块不建模第 200 条期间计量单位（小时）、第 201 条开始的当日不计入与次日起算、第 204 条
“法律另有规定或者当事人另有约定的除外”的转致与约定优先（该条属法律适用条款，非日历计算规则）；不建模
法定休假日的具体认定（国务院放假通知、调休与补班）与有业务时间的具体业务活动停止时点，二者分别以
`Date → Bool` 判定函数与 `Option Nat` 参数由调用方提供，裁量事实由审理者认定；不建模期间最后一日二十四时的
时针比较（`CivilTimeLimits.afterClosing` 已参数化建模）。本模块与 `DivorceRegistration.lean`（第 1076–1078 条，
以 `coolingHolidayExtension` 参数承载第 203 条顺延）、`LegacyAcceptance.lean`（第 201/203 条，以
`ClosingCalendar` 参数承载第 203 条顺延）分工互补——上述模块将末日调整作为外部参数消费，本模块提供其
具体日历实现，条文与参数各司其职、互不重叠。
-/

namespace CnLaw.Semantics.PeriodEndDayAdjust

/-! ## 一、公历日期与月末日（第 202 条） -/

/-- 公历日期：年、月、日。 -/
structure Date where
  year : Nat
  month : Nat
  day : Nat
  deriving Repr, DecidableEq

/-- 公历闰年判定：四年一闰、百年不闰、四百年再闰。 -/
def isLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- 年 y 月 m 的日数：二月依闰年 29 或 28 日，小月 30 日，大月 31 日。 -/
def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 2 => if isLeapYear y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | _ => 0

/-- 第 202 条：按照月数 n 计算期间的最后一日——到期月的对应日为最后一日；没有对应日的，月末日为最后一日。 -/
def periodEndMonths (start : Date) (n : Nat) : Date :=
  let total := start.month + n
  let y := start.year + (total - 1) / 12
  let m := (total - 1) % 12 + 1
  { year := y, month := m, day := min start.day (daysInMonth y m) }

/-- 第 202 条：按照年数 n 计算期间的最后一日——到期年的对应日为最后一日；没有对应日的，月末日为最后一日。 -/
def periodEndYears (start : Date) (n : Nat) : Date :=
  let y := start.year + n
  { year := y, month := start.month, day := min start.day (daysInMonth y start.month) }

/-- 第 202 条：按照年数 years 与月数 months 合并计算期间的最后一日——总月数 12·years + months 按对应日规则一次算出。 -/
def periodEnd (start : Date) (years months : Nat) : Date :=
  periodEndMonths start (12 * years + months)

/-! ## 二、法定休假日顺延（第 203 条第 1 款） -/

/-- 公历日的次日：日序进位，月末进月、年末进年。 -/
def nextDate (d : Date) : Date :=
  if d.day < daysInMonth d.year d.month then
    { d with day := d.day + 1 }
  else if d.month < 12 then
    { d with month := d.month + 1, day := 1 }
  else
    { year := d.year + 1, month := 1, day := 1 }

/-- 法定休假日清单判定：日期 d 是否属于调用方提供的法定休假日清单。 -/
def isHolidayOf (holidays : List Date) (d : Date) : Bool :=
  holidays.any (fun h => decide (h = d))

/-- 第 203 条第 1 款：期间的最后一日为 d、d 所处法定休假日之结束日为 holidayEnd 时，以 holidayEnd 的次日为
期间的最后一日；d 非法定休假日时不顺延。 -/
def adjustLastDay (isHoliday : Date → Bool) (d holidayEnd : Date) : Date :=
  if isHoliday d then nextDate holidayEnd else d

/-- 第 202 条 + 第 203 条整链：先按第 202 条算出最后一日，再按第 203 条顺延。 -/
def periodLastDay (start : Date) (years months : Nat) (isHoliday : Date → Bool) (holidayEnd : Date) : Date :=
  adjustLastDay isHoliday (periodEnd start years months) holidayEnd

/-! ## 三、业务时间截止（第 203 条第 2 款） -/

/-- 第 203 条第 2 款：期间的最后一日的截止时间为二十四时；有业务时间的，停止业务活动的时间为截止时间。
以分钟计，`none` 表示无业务时间（适用二十四时 1440 分），`some t` 表示业务停止时间 t 分。 -/
def deadlineMinute (businessClose : Option Nat) : Nat :=
  match businessClose with
  | none => 1440
  | some t => t

/-! ## 四、反空洞具体算例定理（`decide` 具体算例） -/

/-- 具体算例（算例 #1，对应日与月末日）：自 1 年 1 月 31 日起 1 个月，2 月无 31 日，最后一日为
1 年 2 月 28 日月末；自 1 年 12 月 31 日起 1 个月，1 月有 31 日，最后一日为 2 年 1 月 31 日对应日；
自 1 年 1 月 15 日起 1 个月为 2 月 15 日对应日；自 1 年 1 月 31 日起 2 个月为 3 月 31 日对应日。 -/
theorem art202_corresponding_day_cliff_concrete :
    periodEndMonths ⟨1, 1, 31⟩ 1 = ⟨1, 2, 28⟩ ∧
    periodEndMonths ⟨1, 12, 31⟩ 1 = ⟨2, 1, 31⟩ ∧
    periodEndMonths ⟨1, 1, 15⟩ 1 = ⟨1, 2, 15⟩ ∧
    periodEndMonths ⟨1, 1, 31⟩ 2 = ⟨1, 3, 31⟩ ∧
    periodEnd ⟨1, 1, 31⟩ 0 1 = ⟨1, 2, 28⟩ ∧
    periodEnd ⟨1, 12, 31⟩ 0 1 = ⟨2, 1, 31⟩ := by
  decide

/-- 具体算例（算例 #2，闰年与非闰年）：自 2020 年 2 月 29 日起 1 年，2021 年非闰年无 2 月 29 日，
最后一日为 2021 年 2 月 28 日月末；自 2020 年 2 月 29 日起 4 年，2024 年闰年有 2 月 29 日，最后一日为
2024 年 2 月 29 日对应日。 -/
theorem art202_leap_day_cliff_concrete :
    periodEndYears ⟨2020, 2, 29⟩ 1 = ⟨2021, 2, 28⟩ ∧
    periodEndYears ⟨2020, 2, 29⟩ 4 = ⟨2024, 2, 29⟩ ∧
    periodEnd ⟨2020, 2, 29⟩ 1 0 = ⟨2021, 2, 28⟩ ∧
    periodEnd ⟨2020, 2, 29⟩ 0 12 = ⟨2021, 2, 28⟩ := by
  decide

/-- 具体算例（算例 #3，法定休假日顺延两态）：末日为法定休假日时顺延至休假日结束之次日，非休假日时
不顺延。以 2024 年 1 月 6 日（周六）为法定休假日、其结束日为当日为例：末日 1 月 6 日顺延至 1 月 7 日，
末日 1 月 7 日（非休假日）不顺延；以连续休假日 1 月 6 日、1 月 7 日（结束日 1 月 7 日）为例，末日 1 月 6 日
顺延至 1 月 8 日。 -/
theorem art203_holiday_shift_cliff_concrete :
    adjustLastDay (isHolidayOf [⟨2024, 1, 6⟩]) ⟨2024, 1, 6⟩ ⟨2024, 1, 6⟩ = ⟨2024, 1, 7⟩ ∧
    adjustLastDay (isHolidayOf [⟨2024, 1, 6⟩]) ⟨2024, 1, 7⟩ ⟨2024, 1, 6⟩ = ⟨2024, 1, 7⟩ ∧
    adjustLastDay (isHolidayOf [⟨2024, 1, 6⟩, ⟨2024, 1, 7⟩]) ⟨2024, 1, 6⟩ ⟨2024, 1, 7⟩ = ⟨2024, 1, 8⟩ ∧
    adjustLastDay (fun _ => false) ⟨2024, 1, 6⟩ ⟨2024, 1, 6⟩ = ⟨2024, 1, 6⟩ := by
  decide

/-- 具体算例（算例 #4，整链末日顺延）：自 2023 年 12 月 31 日起 1 个月，第 202 条最后一日为
2024 年 1 月 31 日；若该日为法定休假日且休假日结束日为当日，则整链最后一日顺延至 2024 年 2 月 1 日。 -/
theorem art202_203_pipeline_cliff_concrete :
    periodLastDay ⟨2023, 12, 31⟩ 0 1 (isHolidayOf [⟨2024, 1, 31⟩]) ⟨2024, 1, 31⟩ = ⟨2024, 2, 1⟩ ∧
    periodLastDay ⟨2023, 12, 31⟩ 0 1 (fun _ => false) ⟨2024, 1, 31⟩ = ⟨2024, 1, 31⟩ := by
  decide

/-! ## 五、规格定理（全称） -/

/-- 规格定理（全称）：第 202 条对应日规则的代数刻画——最后一日日号等于起始日号与到期月日数的较小者。 -/
theorem art202_corresponding_day_iff (start : Date) (n : Nat) :
    (periodEndMonths start n).day =
      min start.day (daysInMonth (periodEndMonths start n).year (periodEndMonths start n).month) := by
  simp [periodEndMonths]

/-- 规格定理（全称）：对应日存在（起始日号不超过到期月日数）时，最后一日即对应日，不发生月末钳制。 -/
theorem art202_no_clamp_when_corresponding_exists (start : Date) (n : Nat)
    (h : start.day ≤ daysInMonth (periodEndMonths start n).year (periodEndMonths start n).month) :
    (periodEndMonths start n).day = start.day := by
  rw [art202_corresponding_day_iff, Nat.min_eq_left h]

/-- 规格定理（全称）：无对应日（起始日号超过到期月日数）时，最后一日为月末日。 -/
theorem art202_clamp_when_no_corresponding_day (start : Date) (n : Nat)
    (h : daysInMonth (periodEndMonths start n).year (periodEndMonths start n).month < start.day) :
    (periodEndMonths start n).day =
      daysInMonth (periodEndMonths start n).year (periodEndMonths start n).month := by
  rw [art202_corresponding_day_iff, Nat.min_eq_right]
  omega

/-- 规格定理（全称）：第 202 条到期月的月序与年序算术——月序 = (起始月序 - 1 + n) mod 12 + 1，
年序 = 起始年 + (起始月序 - 1 + n) / 12。 -/
theorem art202_month_arithmetic (start : Date) (n : Nat) (hm : 1 ≤ start.month) :
    (periodEndMonths start n).month = (start.month - 1 + n) % 12 + 1 ∧
    (periodEndMonths start n).year = start.year + (start.month - 1 + n) / 12 := by
  simp only [periodEndMonths]
  have h : start.month + n - 1 = start.month - 1 + n := by omega
  rw [h]
  exact ⟨rfl, rfl⟩

/-- 规格定理（全称）：第 202 条年、月合并计算与总月数一次计算一致。 -/
theorem art202_years_months_combined (start : Date) (years months : Nat) :
    periodEnd start years months = periodEndMonths start (12 * years + months) := rfl

/-- 规格定理（全称）：第 203 条第 1 款法定休假日顺延——末日为法定休假日时等于休假日结束之次日。 -/
theorem art203_holiday_shift_iff (isHoliday : Date → Bool) (d holidayEnd : Date)
    (hd : isHoliday d = true) : adjustLastDay isHoliday d holidayEnd = nextDate holidayEnd := by
  simp [adjustLastDay, hd]

/-- 规格定理（全称）：第 203 条第 1 款非休假日不顺延——末日非法定休假日时顺延不发生。 -/
theorem art203_no_holiday_no_shift (isHoliday : Date → Bool) (d holidayEnd : Date)
    (hd : isHoliday d = false) : adjustLastDay isHoliday d holidayEnd = d := by
  simp [adjustLastDay, hd]

/-- 一致性定理（全称）：第 203 条整链结果必为第 202 条结果或休假日结束之次日二者之一。 -/
theorem art202_203_consistency (start : Date) (years months : Nat)
    (isHoliday : Date → Bool) (holidayEnd : Date) :
    periodLastDay start years months isHoliday holidayEnd = periodEnd start years months ∨
    periodLastDay start years months isHoliday holidayEnd = nextDate holidayEnd := by
  simp only [periodLastDay, adjustLastDay]
  by_cases hd : isHoliday (periodEnd start years months) = true <;> simp [hd]

/-- 一致性定理（全称）：末日非休假日时，整链结果等于第 202 条结果（顺延不发生）。 -/
theorem art202_203_pipeline_no_holiday (start : Date) (years months : Nat) (holidayEnd : Date) :
    periodLastDay start years months (fun _ => false) holidayEnd = periodEnd start years months := by
  simp [periodLastDay, adjustLastDay]

/-- 一致性定理（全称）：末日为法定休假日时，整链结果等于休假日结束之次日。 -/
theorem art202_203_pipeline_holiday (start : Date) (years months : Nat)
    (isHoliday : Date → Bool) (holidayEnd : Date)
    (hd : isHoliday (periodEnd start years months) = true) :
    periodLastDay start years months isHoliday holidayEnd = nextDate holidayEnd := by
  simp [periodLastDay, adjustLastDay, hd]

/-- 规格定理（全称）：第 203 条第 2 款无业务时间时，截止时间为二十四时（1440 分）。 -/
theorem art203_cutoff_none_midnight : deadlineMinute none = 1440 := rfl

/-- 规格定理（全称）：第 203 条第 2 款有业务时间时，截止时间为业务停止活动时间。 -/
theorem art203_cutoff_some_business (t : Nat) : deadlineMinute (some t) = t := rfl

/-- 规格定理（全称）：第 203 条第 2 款有业务时间时，截止时刻在一日之内（不超过 1440 分）。 -/
theorem art203_cutoff_within_day (t : Nat) (h : t ≤ 1440) : deadlineMinute (some t) ≤ 1440 := by
  simp [deadlineMinute]
  exact h

/-- 演示用：期间末日对应日与月末日、闰年与非闰年及法定休假日顺延整链输出。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第202-203条期间末日：对应日与月末日、闰年与非闰年及法定休假日顺延"
  IO.println s!"    - 对应日与月末日(1/31起1个月→2/28月末 vs 12/31起1个月→1/31对应日): {repr (periodEndMonths ⟨1, 1, 31⟩ 1)} / {repr (periodEndMonths ⟨1, 12, 31⟩ 1)}"
  IO.println s!"    - 闰年与非闰年(2020/2/29起1年→2021/2/28月末 vs 起4年→2024/2/29对应日): {repr (periodEndYears ⟨2020, 2, 29⟩ 1)} / {repr (periodEndYears ⟨2020, 2, 29⟩ 4)}"
  IO.println s!"    - 法定休假日顺延(2024/1/6周六休假日→1/7 vs 非休假日1/7不变): {repr (adjustLastDay (isHolidayOf [⟨2024, 1, 6⟩]) ⟨2024, 1, 6⟩ ⟨2024, 1, 6⟩)} / {repr (adjustLastDay (isHolidayOf [⟨2024, 1, 6⟩]) ⟨2024, 1, 7⟩ ⟨2024, 1, 6⟩)}"
  IO.println s!"    - 连续休假日(1/6-1/7结束日1/7→1/8): {repr (adjustLastDay (isHolidayOf [⟨2024, 1, 6⟩, ⟨2024, 1, 7⟩]) ⟨2024, 1, 6⟩ ⟨2024, 1, 7⟩)}"
  IO.println s!"    - 整链(2023/12/31起1个月=2024/1/31, 该日休假日→2024/2/1; 非休假日不变): {repr (periodLastDay ⟨2023, 12, 31⟩ 0 1 (isHolidayOf [⟨2024, 1, 31⟩]) ⟨2024, 1, 31⟩)} / {repr (periodLastDay ⟨2023, 12, 31⟩ 0 1 (fun _ => false) ⟨2024, 1, 31⟩)}"
  IO.println s!"    - 截止时刻(无业务时间→1440; 业务停止17:30=1050): {repr (deadlineMinute none)} / {repr (deadlineMinute (some 1050))}"

end CnLaw.Semantics.PeriodEndDayAdjust
