import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国药品管理法》（未认领条款专题）共用辅助工具

本文件仅存放 `CnLaw/Semantics/Administrative/DrugAdministrationDisjoint/` 各章语义模块共用的
纯技术辅助定义与三值强克林逻辑、精确公历期限、整数“分”罚款区间与货值倍数核验引理。
全部定义与引理均显式标记 `@[legal_auxiliary]`，不包含任何无绑定的独立法律判断。
-/

namespace CnLaw.Semantics.Administrative.DrugAdministrationDisjoint

open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 2019 年修订《中华人民共和国药品管理法》施行基准公历日期（2019 年 12 月 1 日，第 155 条）。 -/
@[legal_auxiliary "2019-12-01 施行基准公历日期，供第 155 条施行时间边界核验使用"]
def drugLawEffectiveDate : Ymd := ⟨2019, 12, 1⟩

/-- 将可选自然数与下界阈值转为三态 `FactStatus`，`none` 保持 `.undetermined`。 -/
@[legal_auxiliary "可选自然数下界阈值三态判定，未查明值保持 undetermined"]
def geNatStatus (v : Option Nat) (bound : Nat) : FactStatus :=
  match v with
  | none => .undetermined
  | some n => FactStatus.ofBool (decide (bound ≤ n))

/-- 精确公历加日（起算日不计入，即 `actionDate ≤ startDate + days`），日期无效或倒序保持 `.undetermined`。 -/
@[legal_auxiliary "公历加日（不含起算日）截止日以内三态判定，底层调用 CnLaw.Kernel.TimePeriod.Ymd.addDays?"]
def withinCalendarDays (startDate actionDate : Ymd) (days : Nat) : FactStatus :=
  if !startDate.valid || !actionDate.valid || actionDate.lt startDate then
    .undetermined
  else
    match startDate.addDays? days with
    | none => .undetermined
    | some cutoff => FactStatus.ofBool (actionDate.le cutoff)

/-- 精确公历加日（含起算当日，即 `days ≥ 1` 时 `actionDate ≤ startDate + (days - 1)`），日期无效、倒序或 `days = 0` 保持 `.undetermined`。 -/
@[legal_auxiliary "公历加日（含起算日）截止日以内三态判定，供第 102 条七日复验期双读法对照"]
def withinCalendarDaysInclusive (startDate actionDate : Ymd) (days : Nat) : FactStatus :=
  if !startDate.valid || !actionDate.valid || actionDate.lt startDate || days == 0 then
    .undetermined
  else
    match startDate.addDays? (days - 1) with
    | none => .undetermined
    | some cutoff => FactStatus.ofBool (actionDate.le cutoff)

/-- 精确公历加年（不含起算日）满期判定（`actionDate < startDate + years` 为期内禁止），日期无效或倒序保持 `.undetermined`。 -/
@[legal_auxiliary "公历加年禁业/不受理期内判定，底层调用 CnLaw.Kernel.TimePeriod.Ymd.addYearsClamped?"]
def withinCalendarYears (startDate checkDate : Ymd) (years : Nat) : FactStatus :=
  if !startDate.valid || !checkDate.valid || checkDate.lt startDate then
    .undetermined
  else
    match startDate.addYearsClamped? years with
    | none => .undetermined
    | some cutoff => FactStatus.ofBool (checkDate.lt cutoff)

/-- 精确整数“分”定额罚款闭区间判定（`lowerFen ≤ fineFen ≤ upperFen`），未查明罚款额或无效区间保持 `.undetermined`。 -/
@[legal_auxiliary "整数分定额罚款闭区间三态判定，零浮点误差且未查明值保持 undetermined"]
def inFineRangeFen (fineFen : Option Nat) (lowerFen upperFen : Nat) : FactStatus :=
  if upperFen < lowerFen then
    .undetermined
  else
    match fineFen with
    | none => .undetermined
    | some f => FactStatus.ofBool (decide (lowerFen ≤ f ∧ f ≤ upperFen))

/-- 精确整数“分”单上限罚款判定（`fineFen ≤ upperFen`），未查明罚款额保持 `.undetermined`。 -/
@[legal_auxiliary "整数分罚款上限三态判定（如第 138 条五万元以下罚款）"]
def atMostFineFen (fineFen : Option Nat) (upperFen : Nat) : FactStatus :=
  match fineFen with
  | none => .undetermined
  | some f => FactStatus.ofBool (decide (f ≤ upperFen))

/-- 法定货值金额保底换算（整数“分”）：不足 `floorFen` 的按 `floorFen` 计算。 -/
@[legal_auxiliary "法定货值金额不足保底额按保底额计算的纯整数分辅助函数"]
def effectiveGoodsValueFen (actualFen floorFen : Nat) : Nat :=
  if actualFen < floorFen then floorFen else actualFen

/-- 精确整数“分”货值倍数罚款闭区间判定（含法定货值保底），任一输入未查明或无效倍数区间保持 `.undetermined`。 -/
@[legal_auxiliary "整数分货值倍数罚款闭区间三态判定，先按保底额折算计罚基数再精确整数相乘"]
def inGoodsValueMultiplierRangeFen
    (fineFen goodsValueFen : Option Nat) (floorFen minMult maxMult : Nat) : FactStatus :=
  if maxMult < minMult then
    .undetermined
  else
    match fineFen, goodsValueFen with
    | some f, some g =>
      let base := effectiveGoodsValueFen g floorFen
      FactStatus.ofBool (decide (minMult * base ≤ f ∧ f ≤ maxMult * base))
    | _, _ => .undetermined

/-- 精确整数“分”百分比收入罚款闭区间判定（采用整数交叉相乘 `minPct * income ≤ 100 * fine ≤ maxPct * income`），
彻底消除除法截断误差；任一输入未查明或区间无效保持 `.undetermined`。 -/
@[legal_auxiliary "整数分收入百分比罚款交叉相乘闭区间三态判定（如第 126 条 10% 至 50%）"]
def inIncomePercentRangeFen
    (fineFen incomeFen : Option Nat) (minPct maxPct : Nat) : FactStatus :=
  if maxPct < minPct then
    .undetermined
  else
    match fineFen, incomeFen with
    | some f, some inc =>
      FactStatus.ofBool (decide (minPct * inc ≤ 100 * f ∧ 100 * f ≤ maxPct * inc))
    | _, _ => .undetermined

/-! ## 三值强克林逻辑与精确数值/公历辅助引理 -/

@[legal_auxiliary "三值强克林逻辑恒等引理：否定成立当且仅当原值为 negated"]
theorem fs_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：否定不成立当且仅当原值为 established"]
theorem fs_not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：合取成立当且仅当双方均为 established"]
theorem fs_and_eq_established_iff (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：合取不成立当且仅当任一方为 negated"]
theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：析取成立当且仅当任一方为 established"]
theorem fs_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：析取不成立当且仅当双方均为 negated"]
theorem fs_or_eq_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：ofBool 成立当且仅当布尔值为 true"]
theorem fs_ofBool_eq_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三值强克林逻辑恒等引理：ofBool 否定当且仅当布尔值为 false"]
theorem fs_ofBool_eq_negated_iff (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide

@[legal_auxiliary "三值列表合取展开引理：头尾成立等价"]
theorem fs_all_cons_established_iff (a : FactStatus) (rest : List FactStatus) :
    FactStatus.all (a :: rest) = .established ↔
      a = .established ∧ FactStatus.all rest = .established := by
  simp [FactStatus.all, fs_and_eq_established_iff]

@[legal_auxiliary "三值列表合取展开引理：头尾否定等价"]
theorem fs_all_cons_negated_iff (a : FactStatus) (rest : List FactStatus) :
    FactStatus.all (a :: rest) = .negated ↔
      a = .negated ∨ FactStatus.all rest = .negated := by
  simp [FactStatus.all, fs_and_eq_negated_iff]

@[legal_auxiliary "三值列表合取基例：空列表为 established"]
theorem fs_all_nil : FactStatus.all [] = .established := rfl

@[legal_auxiliary "三值列表合取基例：空列表成立为真"]
theorem fs_all_nil_established : (FactStatus.all [] = .established) ↔ True := by decide

@[legal_auxiliary "三值列表合取基例：空列表否定为假"]
theorem fs_all_nil_negated : (FactStatus.all [] = .negated) ↔ False := by decide

/-- 三值强克林列表析取：任一元素为 `.established` 则为 `.established`，全部为 `.negated` 则为 `.negated`，其余保持 `.undetermined`。 -/
@[legal_auxiliary "三值强克林列表析取纯逻辑辅助函数"]
def anyFactStatus : List FactStatus → FactStatus
  | [] => .negated
  | a :: rest => a.or (anyFactStatus rest)

@[legal_auxiliary "三值列表析取展开引理：头尾成立等价"]
theorem fs_any_cons_established_iff (a : FactStatus) (rest : List FactStatus) :
    anyFactStatus (a :: rest) = .established ↔
      a = .established ∨ anyFactStatus rest = .established := by
  simp [anyFactStatus, fs_or_eq_established_iff]

@[legal_auxiliary "三值列表析取展开引理：头尾否定等价"]
theorem fs_any_cons_negated_iff (a : FactStatus) (rest : List FactStatus) :
    anyFactStatus (a :: rest) = .negated ↔
      a = .negated ∧ anyFactStatus rest = .negated := by
  simp [anyFactStatus, fs_or_eq_negated_iff]

@[legal_auxiliary "三值列表析取基例：空列表为 negated"]
theorem fs_any_nil : anyFactStatus [] = .negated := rfl

@[legal_auxiliary "三值列表析取基例：空列表成立为假"]
theorem fs_any_nil_established : (anyFactStatus [] = .established) ↔ False := by decide

@[legal_auxiliary "三值列表析取基例：空列表否定为真"]
theorem fs_any_nil_negated : (anyFactStatus [] = .negated) ↔ True := by decide

@[legal_auxiliary "三值公历加日（不含起算日）完整刻画引理"]
theorem withinCalendarDays_spec (s a : Ymd) (d : Nat) :
    (withinCalendarDays s a d = .established ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addDays? d = some c ∧ a.le c = true) ∧
    (withinCalendarDays s a d = .negated ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addDays? d = some c ∧ a.le c = false) := by
  unfold withinCalendarDays
  by_cases hs : s.valid = true
  · by_cases ha : a.valid = true
    · by_cases hlt : a.lt s = false
      · simp only [hs, ha, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hadd : s.addDays? d with
        | none => simp
        | some c =>
          simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
            Option.some.injEq, exists_eq_left']
          exact ⟨trivial, trivial⟩
      · have hlt' : a.lt s = true := by cases h : a.lt s <;> simp_all
        simp [hs, ha, hlt']
    · have ha' : a.valid = false := by cases h : a.valid <;> simp_all
      simp [hs, ha']
  · have hs' : s.valid = false := by cases h : s.valid <;> simp_all
    simp [hs']

@[legal_auxiliary "三值公历加日（含起算日）完整刻画引理"]
theorem withinCalendarDaysInclusive_spec (s a : Ymd) (d : Nat) :
    (withinCalendarDaysInclusive s a d = .established ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧ d ≠ 0 ∧
      ∃ c, s.addDays? (d - 1) = some c ∧ a.le c = true) ∧
    (withinCalendarDaysInclusive s a d = .negated ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧ d ≠ 0 ∧
      ∃ c, s.addDays? (d - 1) = some c ∧ a.le c = false) := by
  unfold withinCalendarDaysInclusive
  by_cases hs : s.valid = true
  · by_cases ha : a.valid = true
    · by_cases hlt : a.lt s = false
      · by_cases hd : d = 0
        · simp [hs, ha, hlt, hd]
        · have hbeq : (d == 0) = false := by
            cases d with
            | zero => contradiction
            | succ _ => rfl
          simp only [hs, ha, hlt, hbeq, Bool.not_true, Bool.false_or, Bool.false_eq_true,
            ↓reduceIte, true_and]
          cases hadd : s.addDays? (d - 1) with
          | none => simp
          | some c =>
            simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
              Option.some.injEq, exists_eq_left']
            exact ⟨⟨fun h => ⟨hd, h⟩, fun h => h.2⟩, ⟨fun h => ⟨hd, h⟩, fun h => h.2⟩⟩
      · have hlt' : a.lt s = true := by cases h : a.lt s <;> simp_all
        simp [hs, ha, hlt']
    · have ha' : a.valid = false := by cases h : a.valid <;> simp_all
      simp [hs, ha']
  · have hs' : s.valid = false := by cases h : s.valid <;> simp_all
    simp [hs']

@[legal_auxiliary "三值公历加年期内判定完整刻画引理"]
theorem withinCalendarYears_spec (s a : Ymd) (y : Nat) :
    (withinCalendarYears s a y = .established ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addYearsClamped? y = some c ∧ a.lt c = true) ∧
    (withinCalendarYears s a y = .negated ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ c, s.addYearsClamped? y = some c ∧ a.lt c = false) := by
  unfold withinCalendarYears
  by_cases hs : s.valid = true
  · by_cases ha : a.valid = true
    · by_cases hlt : a.lt s = false
      · simp only [hs, ha, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          true_and]
        cases hadd : s.addYearsClamped? y with
        | none => simp
        | some c =>
          simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
            Option.some.injEq, exists_eq_left']
          exact ⟨trivial, trivial⟩
      · have hlt' : a.lt s = true := by cases h : a.lt s <;> simp_all
        simp [hs, ha, hlt']
    · have ha' : a.valid = false := by cases h : a.valid <;> simp_all
      simp [hs, ha']
  · have hs' : s.valid = false := by cases h : s.valid <;> simp_all
    simp [hs']

@[legal_auxiliary "整数分定额罚款闭区间完整刻画引理"]
theorem inFineRangeFen_spec (fineFen : Option Nat) (lo hi : Nat) (hle : lo ≤ hi) :
    (inFineRangeFen fineFen lo hi = .established ↔ ∃ f, fineFen = some f ∧ lo ≤ f ∧ f ≤ hi) ∧
    (inFineRangeFen fineFen lo hi = .negated ↔ ∃ f, fineFen = some f ∧ (f < lo ∨ hi < f)) := by
  have hnot : ¬ hi < lo := by omega
  unfold inFineRangeFen
  simp only [hnot, ↓reduceIte]
  cases fineFen with
  | none => simp
  | some f =>
    simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff, decide_eq_true_eq,
      decide_eq_false_iff_not, Option.some.injEq, exists_eq_left']
    exact ⟨trivial, by omega⟩

@[legal_auxiliary "整数分罚款上限完整刻画引理"]
theorem atMostFineFen_spec (fineFen : Option Nat) (hi : Nat) :
    (atMostFineFen fineFen hi = .established ↔ ∃ f, fineFen = some f ∧ f ≤ hi) ∧
    (atMostFineFen fineFen hi = .negated ↔ ∃ f, fineFen = some f ∧ hi < f) := by
  unfold atMostFineFen
  cases fineFen with
  | none => simp
  | some f =>
    simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff, decide_eq_true_eq,
      decide_eq_false_iff_not, Option.some.injEq, exists_eq_left']
    exact ⟨trivial, by omega⟩

@[legal_auxiliary "整数分货值倍数罚款闭区间完整刻画引理"]
theorem inGoodsValueMultiplierRangeFen_spec
    (fineFen goodsValueFen : Option Nat) (floorFen minMult maxMult : Nat) (hle : minMult ≤ maxMult) :
    (inGoodsValueMultiplierRangeFen fineFen goodsValueFen floorFen minMult maxMult = .established ↔
      ∃ f g, fineFen = some f ∧ goodsValueFen = some g ∧
        minMult * effectiveGoodsValueFen g floorFen ≤ f ∧
        f ≤ maxMult * effectiveGoodsValueFen g floorFen) ∧
    (inGoodsValueMultiplierRangeFen fineFen goodsValueFen floorFen minMult maxMult = .negated ↔
      ∃ f g, fineFen = some f ∧ goodsValueFen = some g ∧
        (f < minMult * effectiveGoodsValueFen g floorFen ∨
         maxMult * effectiveGoodsValueFen g floorFen < f)) := by
  have hnot : ¬ maxMult < minMult := by omega
  unfold inGoodsValueMultiplierRangeFen
  simp only [hnot, ↓reduceIte]
  cases fineFen with
  | none => simp
  | some f =>
    cases goodsValueFen with
    | none => simp
    | some g =>
      simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff, decide_eq_true_eq,
        decide_eq_false_iff_not, Option.some.injEq]
      refine ⟨⟨fun h => ⟨f, g, rfl, rfl, h⟩, fun ⟨_, _, hf, hg, h⟩ => hf ▸ hg ▸ h⟩,
              ⟨fun h => ⟨f, g, rfl, rfl, by omega⟩, fun ⟨_, _, hf, hg, h⟩ => by subst hf; subst hg; omega⟩⟩

@[legal_auxiliary "整数分收入百分比罚款交叉相乘闭区间完整刻画引理"]
theorem inIncomePercentRangeFen_spec
    (fineFen incomeFen : Option Nat) (minPct maxPct : Nat) (hle : minPct ≤ maxPct) :
    (inIncomePercentRangeFen fineFen incomeFen minPct maxPct = .established ↔
      ∃ f inc, fineFen = some f ∧ incomeFen = some inc ∧
        minPct * inc ≤ 100 * f ∧ 100 * f ≤ maxPct * inc) ∧
    (inIncomePercentRangeFen fineFen incomeFen minPct maxPct = .negated ↔
      ∃ f inc, fineFen = some f ∧ incomeFen = some inc ∧
        (100 * f < minPct * inc ∨ maxPct * inc < 100 * f)) := by
  have hnot : ¬ maxPct < minPct := by omega
  unfold inIncomePercentRangeFen
  simp only [hnot, ↓reduceIte]
  cases fineFen with
  | none => simp
  | some f =>
    cases incomeFen with
    | none => simp
    | some inc =>
      simp only [fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff, decide_eq_true_eq,
        decide_eq_false_iff_not, Option.some.injEq]
      refine ⟨⟨fun h => ⟨f, inc, rfl, rfl, h⟩, fun ⟨_, _, hf, hi, h⟩ => hf ▸ hi ▸ h⟩,
              ⟨fun h => ⟨f, inc, rfl, rfl, by omega⟩, fun ⟨_, _, hf, hi, h⟩ => by subst hf; subst hi; omega⟩⟩

end CnLaw.Semantics.Administrative.DrugAdministrationDisjoint
