import Init

/-!
# CnLaw.Semantics.PrescriptionSpecialStart — 《民法典》第 190/191 条特殊起算点语义建模与期间守恒证明

版本与口径：本模块依据《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）总则编
第一百八十八条、第一百九十条、第一百九十一条、第二百零一条第 1 款（语料 `corpus/civil_code_general.md`），
对诉讼时效的两个特殊起算点进行 Lean 4 正面核验。计量口径：日期以「日序号」自然数表示；三年期间按
`1095` 日（3 × 365 平年整日近似）建模，依第 201 条第 1 款“按照年、月、日计算期间的，开始的当日不计入，
自下一日开始计算。”自起算日的次日起算、按闭区间算至届满日，故届满日 = 起算日 + 1095；第 200–204 条末日
（节假日顺延）规则已被 `CivilTimeLimits.lean` 参数化为 `Calendar` 输入，本模块不重复建模，声明互补。

规范内容：第 188 条第 2 句确立普通起算点——“诉讼时效期间自权利人知道或者应当知道权利受到损害以及义务人之日起计算。”
第 190 条与第 191 条分别对两类请求权规定特殊起算点：无民事行为能力人或者限制民事行为能力人对其法定代理人的
请求权，“自该法定代理终止之日起计算”；未成年人遭受性侵害的损害赔偿请求权，“自受害人年满十八周岁之日起计算”。
由此确立本模块的核心起算规则：第 190 条以法定代理终止日取代行为发生日（与知道日），第 191 条以年满十八周岁之日
取代性侵害行为发生日；起算时点不同，同一请求日的时效存续与届满状态随之不同。

## 编号发现列表

1. **第 190 条特殊起算点（法定代理终止日与行为发生日）**（第 190 条）：无/限制民事行为能力人对其法定代理人的
   请求权，诉讼时效期间自该法定代理终止之日起算；经证明，起算日等于法定代理终止日，以行为发生日不晚于终止日为其
   适用要件，行为发生于终止日之后的返回 `none`（属第 188 条普通起算范畴）；具体算例：行为第 0 日、终止第 50 日
   与第 100 日的起算日分别为第 50 日与第 100 日（`art190_start_some_iff`、`art190_start_none_iff`、
   `art190_start_cliffs_concrete`）。
2. **第 190 条起算日的终止日唯一性**（第 190 条）：届满日仅由法定代理终止日决定，与行为发生日、知道日、
   请求日无关（`art190_deadline_determined_by_termination`）；以终止日起算的届满日不早于以行为日起算的届满日
   （`art190_correct_anchor_not_earlier_than_harm`）。
3. **第 190 条终止日第 50 日与第 100 日的起算差异**（第 190 条）：终止第 50 日的届满日第 1145 日，终止第 100 日的
   届满日第 1195 日；同一请求日第 1150 日，前一情形已届满、后一情形仍存续，届满日第 1145 日与次日第 1146 日
   仅差 1 日而存续与否截然相反（`art190_termination_cliff_concrete`、`art190_harm_anchor_wrong_concrete`）。
4. **第 191 条特殊起算点（年满十八周岁之日与行为发生日）**（第 191 条）：未成年人遭受性侵害的损害赔偿请求权，
   诉讼时效期间自受害人年满十八周岁之日起算；经证明，起算日等于十八周岁生日，以性侵害行为发生于生日之前为其适用
   要件，行为发生于生日当天或者之后的返回 `none`（`art191_start_iff`、`art191_start_none_iff`、
   `art191_start_cliffs_concrete`）。
5. **第 191 条起算三态：受害人次第 99/100/101 月满十八周岁**（第 191 条）：受害人于第 99、100、101 个月满十八
   周岁（按每月 30 日近似为第 2970、3000、3030 日），起算日与届满日随之逐月顺延 30 日（第 2970/3000/3030 日起算、
   第 4065/4095/4125 日届满）；届满日仅由生日决定，与行为日、请求日无关，且严格晚于以行为日起算的届满日
   （`art191_birthday_cliff_concrete`、`art191_deadline_determined_by_birthday`、
   `art191_correct_anchor_not_earlier_than_harm`）。
6. **期间长度守恒与状态一致性**（第 190 条、第 191 条）：无论起算日为何，届满日减起算日恒等于 `1095` 日
   （`art190_window_length_conserved`、`art191_window_length_conserved`）；状态判定与存续/届满判定一致，
   特殊起算点缺失时状态恒为未起算且不届满（`art190_status_consistency`、`art191_status_consistency`、
   `art190_unstarted_none_iff`、`art190_unstarted_not_extinguished`、`art191_inapplicable_none_iff`）。

## 具体算例

- **第 190 条两态算例**：损害行为第 0 日发生、权利人第 10 日知道、法定代理第 50 日终止的，起算日第 50 日、届满日
  第 1145 日，第 1145 日请求存续而次日第 1146 日请求已届满；法定代理第 100 日终止的，起算日第 100 日、届满日
  第 1195 日。同一请求日第 1150 日，前一情形已届满，后一情形尚未届满而存续——起算时点相差 50 日，同一请求日的
  时效结果由届满转为存续。
- **第 191 条三态算例**：性侵害行为第 0 日发生，受害人于第 99、100、101 个月满十八周岁（按每月 30 日近似为第 2970、
  3000、3030 日），起算日分别为第 2970、3000、3030 日，届满日分别为第 4065、4095、4125 日——起算时点随生日逐月
  顺延 30 日，各届满日当日与次日仅差 1 日而存续与否相反；若误以行为日起算，届满日恒为第 1095 日，第 2000 日
  请求即已届满，而依生日届满日尚未届至，同一请求日状态相反。

## 建模边界

建模边界：本模块不建模第 188 条普通起算（知道或者应当知道权利受到损害以及义务人之日）与二十年最长保护期间、
第 192 条时效届满抗辩、第 193 条法院不得主动适用、第 194 条中止、第 195 条中断与第 199 条除斥期间（均由
`CivilTimeLimits.lean` 及同批模块建模），亦不重复建模第 200–204 条末日规则（`CivilTimeLimits.lean` 已参数化为 `Calendar`
输入）——本模块仅建模第 190、191 条的两个特殊起算点，与 `CivilTimeLimits.lean` 互补。不建模法定代理终止事由的
事实认定（成年、撤销监护人资格、丧失代理权等）、性侵害事实认定与损害赔偿数额、以及各请求权本身的成立与抗辩——
裁量事实由审理者认定。第 190 条仅适用于损害行为发生于代理存续期间（行为日不晚于终止日）的请求，行为发生于代理终止后的
返回 `none`，属第 188 条普通起算范畴；第 191 条仅适用于受害于性侵害时未满十八周岁（行为日早于十八周岁生日）的请求，
已满十八周岁的返回 `none`。三年按 `1095` 日平年整日近似，具体个案的闰年日历核算与节假日顺延属外部核定，
不替代第 200–204 条日历规则。
-/

namespace CnLaw.Semantics.PrescriptionSpecialStart

/-- 三年普通诉讼时效期间长度（日）：按 `1095` 日（3 × 365 平年整日近似）建模，自起算日的次日起算、闭区间算至届满日。 -/
def threeYearDays : Nat := 1095

/-- 月折算日数（日）：算例中月按 30 日近似折算为日序号，实际生日以日序号输入。 -/
def monthDays : Nat := 30

/-- 特殊起算点输入（第 190 条）：损害行为发生日、权利人知道或者应当知道权利受到损害及义务人之日、
法定代理终止之日（`none` 表示代理尚未终止或者终止日不明）与请求日（均为日序号）。 -/
structure RepresentationClaim where
  harmDay : Nat
  knowledgeDay : Nat
  representationEndDay : Option Nat
  requestDay : Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 190 条：“无民事行为能力人或者限制民事行为能力人对其法定代理人的请求权的诉讼时效期间，
自该法定代理终止之日起计算。”
特殊起算点为法定代理终止之日：法定代理终止日存在的，起算日即该终止日；行为发生日不晚于终止日的，本条适用，
行为发生日晚于终止日的（行为实施时已非该人的法定代理人），本条不适用，返回 `none`，属第 188 条普通起算范畴。
法定代理终止日缺失（`none`）的，特殊起算点尚未确定，返回 `none`。 -/
def representationStart (harmDay : Nat) (representationEndDay : Option Nat) : Option Nat :=
  match representationEndDay with
  | none => none
  | some endDay => if harmDay ≤ endDay then some endDay else none

/-- 三年期间届满日：起算日 + `1095` 日（依第 201 条第 1 款开始的当日不计入、自次日起算，闭区间）。 -/
def specialPeriodDeadline (start : Nat) : Nat := start + threeYearDays

/-- 第 190 条三年期间届满日：法定代理终止日 + `1095` 日。 -/
def representationDeadline (start : Nat) : Nat := specialPeriodDeadline start

/-- 第 190 条请求权的届满日：起算日存在时为其加 `1095` 日，起算日缺失时为 `none`。 -/
def representationDeadlineOf (harmDay : Nat) (representationEndDay : Option Nat) : Option Nat :=
  (representationStart harmDay representationEndDay).map representationDeadline

/-- 特殊起算点输入（第 191 条）：性侵害行为发生日、受害人年满十八周岁之日（十八周岁生日，日序号）与请求日。 -/
structure MinorAssaultClaim where
  harmDay : Nat
  eighteenthBirthday : Nat
  requestDay : Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 191 条：“未成年人遭受性侵害的损害赔偿请求权的诉讼时效期间，自受害人年满十八周岁之日起计算。”
特殊起算点为受害人年满十八周岁之日：性侵害行为发生于十八周岁生日之前的（受害时为未成年人），起算日即该生日；
行为发生于生日当天或者之后的（受害时已年满十八周岁），本条不适用，返回 `none`，属第 188 条普通起算范畴。 -/
def minorAssaultStart (harmDay eighteenthBirthday : Nat) : Option Nat :=
  if harmDay < eighteenthBirthday then some eighteenthBirthday else none

/-- 第 191 条三年期间届满日：十八周岁生日 + `1095` 日。 -/
def minorAssaultDeadline (start : Nat) : Nat := specialPeriodDeadline start

/-- 第 191 条请求权的届满日：起算日存在时为其加 `1095` 日，起算日缺失时为 `none`。 -/
def minorAssaultDeadlineOf (harmDay eighteenthBirthday : Nat) : Option Nat :=
  (minorAssaultStart harmDay eighteenthBirthday).map minorAssaultDeadline

/-- 特殊期间状态：存续（请求日不晚于届满日，含届满日）、届满（请求日晚于届满日）、未起算（特殊起算点缺失）。 -/
inductive SpecialPeriodStatus where
  | timely
  | barred
  | notStarted
  deriving Repr, DecidableEq

/-- 特殊期间状态判定：起算日缺失的为未起算；起算日存在的，请求日不晚于届满日（起算日 + 1095）的存续，
晚于届满日的届满。 -/
def specialPeriodStatus (start : Option Nat) (requestDay : Nat) : SpecialPeriodStatus :=
  match start with
  | none => .notStarted
  | some s => if requestDay ≤ specialPeriodDeadline s then .timely else .barred

/-- 特殊期间届满判定：起算日缺失的，期间未起算，未届满；起算日存在的，请求日晚于届满日的届满。 -/
def specialPeriodBarred (start : Option Nat) (requestDay : Nat) : Bool :=
  match start with
  | none => false
  | some s => decide (specialPeriodDeadline s < requestDay)

/-- 特殊期间存续（尚未届满）判定：未届满即存续。 -/
def specialPeriodAlive (start : Option Nat) (requestDay : Nat) : Bool := !specialPeriodBarred start requestDay

/-- 第 190 条请求权状态：由特殊起算点（法定代理终止日）与请求日判定。 -/
def representationStatus (c : RepresentationClaim) : SpecialPeriodStatus :=
  specialPeriodStatus (representationStart c.harmDay c.representationEndDay) c.requestDay

/-- 第 190 条请求权届满判定：由特殊起算点（法定代理终止日）与请求日判定。 -/
def representationBarred (c : RepresentationClaim) : Bool :=
  specialPeriodBarred (representationStart c.harmDay c.representationEndDay) c.requestDay

/-- 第 190 条请求权存续（尚未届满）判定：未届满即存续。 -/
def representationAlive (c : RepresentationClaim) : Bool := !representationBarred c

/-- 第 191 条请求权状态：由特殊起算点（十八周岁生日）与请求日判定。 -/
def minorAssaultStatus (c : MinorAssaultClaim) : SpecialPeriodStatus :=
  specialPeriodStatus (minorAssaultStart c.harmDay c.eighteenthBirthday) c.requestDay

/-- 第 191 条请求权届满判定：由特殊起算点（十八周岁生日）与请求日判定。 -/
def minorAssaultBarred (c : MinorAssaultClaim) : Bool :=
  specialPeriodBarred (minorAssaultStart c.harmDay c.eighteenthBirthday) c.requestDay

/-- 第 191 条请求权存续（尚未届满）判定：未届满即存续。 -/
def minorAssaultAlive (c : MinorAssaultClaim) : Bool := !minorAssaultBarred c

/-- 一致性定理（通用）：状态判定与存续/届满判定一致——存续等价于未届满且起算日存在，届满等价于届满判定成立，
未起算等价于起算日缺失。 -/
private theorem special_period_status_consistency (start : Option Nat) (requestDay : Nat) :
    (specialPeriodStatus start requestDay = .timely ↔
      specialPeriodAlive start requestDay = true ∧ start.isSome) ∧
    (specialPeriodStatus start requestDay = .barred ↔
      specialPeriodBarred start requestDay = true) ∧
    (specialPeriodStatus start requestDay = .notStarted ↔ start = none) := by
  cases start with
  | none =>
    simp [specialPeriodStatus, specialPeriodBarred, specialPeriodAlive]
  | some s =>
    simp only [specialPeriodStatus, specialPeriodBarred, specialPeriodAlive, Option.isSome]
    by_cases h : requestDay ≤ specialPeriodDeadline s
    · have hn : ¬ specialPeriodDeadline s < requestDay := by omega
      simp [h, hn]
    · have hl : specialPeriodDeadline s < requestDay := by omega
      simp [h, hl]

/-- 守恒定理（通用）：期间长度守恒——无论起算日为何，届满日减起算日恒等于 `1095` 日。 -/
private theorem special_period_length_conserved (start : Nat) :
    specialPeriodDeadline start - start = threeYearDays := by
  simp [specialPeriodDeadline, threeYearDays]

/-- 规格定理（第 190 条）：法定代理终止日缺失时，特殊起算点为 `none`，期间尚未起算。 -/
theorem art190_start_none_iff (harmDay : Nat) :
    representationStart harmDay none = none := by
  simp [representationStart]

/-- 规格定理（第 190 条）：特殊起算日等于法定代理终止日，当且仅当行为发生日不晚于该终止日。 -/
theorem art190_start_some_iff (harmDay endDay : Nat) :
    representationStart harmDay (some endDay) = some endDay ↔ harmDay ≤ endDay := by
  by_cases h : harmDay ≤ endDay <;> simp [representationStart, h]

/-- 具体算例（第 190 条，算例 #1）：行为第 0 日、法定代理第 50 日与第 100 日终止的
起算日分别为第 50 日与第 100 日；行为第 100 日、代理第 50 日终止的，行为发生于代理终止之后，起算点缺失；
行为日与终止日同为第 100 日的，以该日为起算日；终止日缺失的，起算点缺失。 -/
theorem art190_start_cliffs_concrete :
    representationStart 0 (some 50) = some 50 ∧
    representationStart 0 (some 100) = some 100 ∧
    representationStart 100 (some 50) = none ∧
    representationStart 100 (some 100) = some 100 ∧
    representationStart 101 (some 100) = none ∧
    representationStart 50 none = none := by
  decide

/-- 规格定理（第 190 条）：届满日仅由法定代理终止日决定，与行为发生日、知道日、请求日无关。 -/
theorem art190_deadline_determined_by_termination
    (harm₁ harm₂ _knowledge₁ _knowledge₂ _request₁ _request₂ endDay : Nat)
    (h₁ : harm₁ ≤ endDay) (h₂ : harm₂ ≤ endDay) :
    representationDeadlineOf harm₁ (some endDay) = representationDeadlineOf harm₂ (some endDay) := by
  simp [representationDeadlineOf, representationStart, h₁, h₂]

/-- 规格定理（第 190 条）：以法定代理终止日起算的届满日不早于以行为日起算的届满日——起算点越晚，时效届满越晚。 -/
theorem art190_correct_anchor_not_earlier_than_harm (harmDay endDay : Nat)
    (h : harmDay ≤ endDay) :
    harmDay + threeYearDays ≤ representationDeadline endDay := by
  simp only [representationDeadline, specialPeriodDeadline, threeYearDays]
  omega

/-- 具体算例（第 190 条，算例 #2）：终止日第 50 日与第 100 日的起算差异——
终止第 50 日的届满日第 1145 日，终止第 100 日的届满日第 1195 日；同一请求日第 1150 日，前一情形已届满、
后一情形仍存续；终止第 50 日时，第 1145 日请求存续而次日第 1146 日请求已届满。 -/
theorem art190_termination_cliff_concrete :
    representationDeadlineOf 0 (some 50) = some 1145 ∧
    representationDeadlineOf 0 (some 100) = some 1195 ∧
    representationStatus ⟨0, 10, some 50, 1150⟩ = .barred ∧
    representationStatus ⟨0, 10, some 100, 1150⟩ = .timely ∧
    representationStatus ⟨0, 10, some 50, 1145⟩ = .timely ∧
    representationStatus ⟨0, 10, some 50, 1146⟩ = .barred := by
  decide

/-- 具体算例（第 190 条，算例 #3）：起算点差异——行为第 0 日、代理第 100 日终止，
第 1150 日请求依终止日起算存续，而依行为日起算（届满第 1095 日）已届满。 -/
theorem art190_harm_anchor_wrong_concrete :
    representationStatus ⟨0, 10, some 100, 1150⟩ = .timely ∧
      0 + threeYearDays < 1150 := by
  decide

/-- 规格定理（第 190 条）：`Option Nat` 兜底——法定代理尚未终止（`none`）时，特殊起算点缺失，状态恒为未起算。 -/
theorem art190_unstarted_none_iff (harmDay knowledgeDay requestDay : Nat) :
    representationStatus ⟨harmDay, knowledgeDay, none, requestDay⟩ = .notStarted := by
  simp [representationStatus, specialPeriodStatus, representationStart]

/-- 规格定理（第 190 条）：`Option Nat` 兜底——法定代理尚未终止（`none`）时，期间尚未起算，请求权恒未届满。 -/
theorem art190_unstarted_not_extinguished (harmDay knowledgeDay requestDay : Nat) :
    representationBarred ⟨harmDay, knowledgeDay, none, requestDay⟩ = false := by
  simp [representationBarred, specialPeriodBarred, representationStart]

/-- 一致性定理（第 190 条）：状态判定与存续/届满判定一致——存续等价于未届满且起算日存在，届满等价于届满判定
成立，未起算等价于特殊起算点缺失。 -/
theorem art190_status_consistency (c : RepresentationClaim) :
    (representationStatus c = .timely ↔
      representationAlive c = true ∧ (representationStart c.harmDay c.representationEndDay).isSome) ∧
    (representationStatus c = .barred ↔ representationBarred c = true) ∧
    (representationStatus c = .notStarted ↔
      representationStart c.harmDay c.representationEndDay = none) :=
  special_period_status_consistency (representationStart c.harmDay c.representationEndDay) c.requestDay

/-- 守恒定理（第 190 条）：期间长度守恒——无论法定代理终止日为何，届满日减起算日恒等于 `1095` 日。 -/
theorem art190_window_length_conserved (start : Nat) :
    representationDeadline start - start = threeYearDays :=
  special_period_length_conserved start

/-- 规格定理（第 191 条）：特殊起算日等于受害人年满十八周岁之日，当且仅当性侵害行为发生于该生日之前。 -/
theorem art191_start_iff (harmDay eighteenthBirthday : Nat) :
    minorAssaultStart harmDay eighteenthBirthday = some eighteenthBirthday ↔
      harmDay < eighteenthBirthday := by
  by_cases h : harmDay < eighteenthBirthday <;> simp [minorAssaultStart, h]

/-- 规格定理（第 191 条）：特殊起算点缺失，当且仅当性侵害行为发生于十八周岁生日当天或者之后
（受害时已年满十八周岁）。 -/
theorem art191_start_none_iff (harmDay eighteenthBirthday : Nat) :
    minorAssaultStart harmDay eighteenthBirthday = none ↔ eighteenthBirthday ≤ harmDay := by
  by_cases h : harmDay < eighteenthBirthday
  · have hn : ¬ eighteenthBirthday ≤ harmDay := by omega
    simp [minorAssaultStart, h, hn]
  · have hle : eighteenthBirthday ≤ harmDay := by omega
    simp [minorAssaultStart, h, hle]

/-- 具体算例（第 191 条，算例 #4）：行为第 0 日、生日第 2970 日与第 3000 日的
起算日分别为第 2970 日与第 3000 日；行为日与生日同为第 3000 日的，起算点缺失；行为日晚于生日的，起算点缺失；
行为第 2970 日、生日第 3000 日的，以生日为起算日。 -/
theorem art191_start_cliffs_concrete :
    minorAssaultStart 0 2970 = some 2970 ∧
    minorAssaultStart 0 3000 = some 3000 ∧
    minorAssaultStart 3000 3000 = none ∧
    minorAssaultStart 3030 3000 = none ∧
    minorAssaultStart 2970 3000 = some 3000 := by
  decide

/-- 规格定理（第 191 条）：届满日仅由十八周岁生日决定，与行为发生日、请求日无关。 -/
theorem art191_deadline_determined_by_birthday
    (harm₁ harm₂ _request₁ _request₂ eighteenthBirthday : Nat)
    (h₁ : harm₁ < eighteenthBirthday) (h₂ : harm₂ < eighteenthBirthday) :
    minorAssaultDeadlineOf harm₁ eighteenthBirthday =
      minorAssaultDeadlineOf harm₂ eighteenthBirthday := by
  simp [minorAssaultDeadlineOf, minorAssaultStart, h₁, h₂]

/-- 规格定理（第 191 条）：以十八周岁生日为起算日的届满日严格晚于以行为日为起算日的届满日——起算点越晚，
时效届满越晚。 -/
theorem art191_correct_anchor_not_earlier_than_harm (harmDay eighteenthBirthday : Nat)
    (h : harmDay < eighteenthBirthday) :
    harmDay + threeYearDays < minorAssaultDeadline eighteenthBirthday := by
  simp only [minorAssaultDeadline, specialPeriodDeadline, threeYearDays]
  omega

/-- 具体算例（第 191 条，算例 #5）：起算三态——受害人于第 99、100、101 个月满十八周岁
（第 2970、3000、3030 日），届满日分别为第 4065、4095、4125 日；各届满日当日请求存续、次日请求已届满。 -/
theorem art191_birthday_cliff_concrete :
    minorAssaultDeadlineOf 0 2970 = some 4065 ∧
    minorAssaultDeadlineOf 0 3000 = some 4095 ∧
    minorAssaultDeadlineOf 0 3030 = some 4125 ∧
    minorAssaultStatus ⟨0, 2970, 4065⟩ = .timely ∧
    minorAssaultStatus ⟨0, 2970, 4066⟩ = .barred ∧
    minorAssaultStatus ⟨0, 3000, 4095⟩ = .timely ∧
    minorAssaultStatus ⟨0, 3000, 4096⟩ = .barred ∧
    minorAssaultStatus ⟨0, 3030, 4125⟩ = .timely ∧
    minorAssaultStatus ⟨0, 3030, 4126⟩ = .barred := by
  decide

/-- 具体算例（第 191 条，算例 #6）：起算点差异——行为第 0 日、生日第 3000 日，
第 2000 日请求依生日届满日（第 4095 日）尚未届至而存续，而依行为日起算（届满第 1095 日）已届满。 -/
theorem art191_harm_anchor_wrong_concrete :
    minorAssaultStatus ⟨0, 3000, 2000⟩ = .timely ∧
      0 + threeYearDays < 2000 := by
  decide

/-- 规格定理（第 191 条）：适用要件缺失——受害于性侵害时已年满十八周岁的，本条不适用，
特殊起算点缺失，状态恒为未起算。 -/
theorem art191_inapplicable_none_iff (harmDay eighteenthBirthday requestDay : Nat)
    (h : eighteenthBirthday ≤ harmDay) :
    minorAssaultStatus ⟨harmDay, eighteenthBirthday, requestDay⟩ = .notStarted := by
  have hn : ¬ harmDay < eighteenthBirthday := by omega
  simp [minorAssaultStatus, specialPeriodStatus, minorAssaultStart, hn]

/-- 一致性定理（第 191 条）：状态判定与存续/届满判定一致——存续等价于未届满且起算日存在，届满等价于届满判定
成立，未起算等价于特殊起算点缺失。 -/
theorem art191_status_consistency (c : MinorAssaultClaim) :
    (minorAssaultStatus c = .timely ↔
      minorAssaultAlive c = true ∧ (minorAssaultStart c.harmDay c.eighteenthBirthday).isSome) ∧
    (minorAssaultStatus c = .barred ↔ minorAssaultBarred c = true) ∧
    (minorAssaultStatus c = .notStarted ↔
      minorAssaultStart c.harmDay c.eighteenthBirthday = none) :=
  special_period_status_consistency (minorAssaultStart c.harmDay c.eighteenthBirthday) c.requestDay

/-- 守恒定理（第 191 条）：期间长度守恒——无论十八周岁生日为何，届满日减起算日恒等于 `1095` 日。 -/
theorem art191_window_length_conserved (start : Nat) :
    minorAssaultDeadline start - start = threeYearDays :=
  special_period_length_conserved start

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：
第 190/191 条特殊起算点具体算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第190/191条特殊起算点：法定代理终止日与年满十八周岁之日"
  IO.println s!"    - 第190条起算(行为0; 代理终止第50日 vs 第100日): {repr (CnLaw.Semantics.PrescriptionSpecialStart.representationStart 0 (some 50))} / {repr (CnLaw.Semantics.PrescriptionSpecialStart.representationStart 0 (some 100))}; 届满日 {repr (CnLaw.Semantics.PrescriptionSpecialStart.representationDeadlineOf 0 (some 50))} / {repr (CnLaw.Semantics.PrescriptionSpecialStart.representationDeadlineOf 0 (some 100))}"
  IO.println s!"    - 第190条起算差异(请求第1150日: 终止50 已届满 vs 终止100 存续): {repr (CnLaw.Semantics.PrescriptionSpecialStart.representationStatus ⟨0, 10, some 50, 1150⟩)} / {repr (CnLaw.Semantics.PrescriptionSpecialStart.representationStatus ⟨0, 10, some 100, 1150⟩)}"
  IO.println s!"    - 第191条起算三态(99/100/101月满18周岁): {repr (CnLaw.Semantics.PrescriptionSpecialStart.minorAssaultStart 0 2970)} / {repr (CnLaw.Semantics.PrescriptionSpecialStart.minorAssaultStart 0 3000)} / {repr (CnLaw.Semantics.PrescriptionSpecialStart.minorAssaultStart 0 3030)}"
  IO.println s!"    - 第191条届满三态(4065/4095/4125): {repr (CnLaw.Semantics.PrescriptionSpecialStart.minorAssaultDeadlineOf 0 2970)} / {repr (CnLaw.Semantics.PrescriptionSpecialStart.minorAssaultDeadlineOf 0 3000)} / {repr (CnLaw.Semantics.PrescriptionSpecialStart.minorAssaultDeadlineOf 0 3030)}"
  IO.println s!"    - 第191条适用要件(行为日不早于生日→缺失): {repr (CnLaw.Semantics.PrescriptionSpecialStart.minorAssaultStart 3000 3000)} / {repr (CnLaw.Semantics.PrescriptionSpecialStart.minorAssaultStart 3030 3000)}"

end CnLaw.Semantics.PrescriptionSpecialStart
