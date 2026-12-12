import Init

/-!
# 《行政处罚法》追责时效分档、一事不再罚款与从旧兼从轻核验（第 29、36、37 条）

本模块基于仓库已收录的 `corpus/administrative_penalty_law/`（2021 年修订《中华人民共和国行政处罚法》，
下文条文简称《行政处罚法》），对行政处罚追责时效的两档期间与起算规则（第 36 条）、同一违法行为
不得重复罚款并按罚款数额高者处罚的规则（第 29 条），以及新旧规定衔接的从旧兼从轻规则（第 37 条）
进行 Lean 4 正面核验。

与既有模块的分工：`CnLaw/Generated/AdministrativePenaltyLaw.lean` 为该法 86 条的自动生成结构骨架
（仅含条文结构、状态与开放性标记，无规则语义），本模块在其上补充第 29、36、37 条的语义建模；
`CnLaw/Semantics/StateCompensationDiscretion.lean` 属《国家赔偿法》范畴，与本模块条文不重叠。
全库此前无行政处罚法语义模块，本模块为该法首个语义核验。

## 建模口径与未建模范围声明
- 期间按日历序数日的整日算术近似建模：二年按平年口径计 730 个整日（365 × 2），五年计 1825 个整日
  （365 × 5）；闰日及按年、月计算的历法差异未建模，作为整日近似显式声明。
- 期间起算依《民法典》第 201 条第 1 款确立的起算日当日不计入、自次日起算口径（与仓库既有 `CivilTimeLimits.lean`、`DivorceCoolingOff.lean` 期间建模先例一致；
  见 `CivilTimeLimits.lean`、`DivorceCoolingOff.lean`）：起算日当日不计入期间。故第 36 条第 1 款
  普通情形的期间自发生日次日起算、至发生日后第 730 日（五年档第 1825 日）当日届满，期间末日
  当日仍在时效内；连续或继续违法则自行为终了之日起算，窗口相应位移。
- "发现"以外部分立事实参数（发现日）输入；"涉及公民生命健康安全、金融安全"与"有危害后果"
  以外部分立事实布尔承载，其具体认定属外部范围。
- "法律另有规定的除外"以布尔参数承载：成立时本条期间不予适用，返回"由其他规范调整"
  （不作出本条项下的可罚性判断），不静默归零。
- 发现日不晚于违法行为发生日的情形（同日发现或时序倒置）不属于"二年内未被发现"的规范情形，
  本条悬崖不予判断，返回"不适用"留待外部判断。
- 罚款数额以非负整数元（`Nat`）计量；违反的法律规范以两个为限参数化，两个以上的竞合以及
  罚款以外处罚种类的比较属外部范围。
- 第 37 条新旧规定的轻重比较以罚款数额承载：新规定不认为是违法的，以"无罚款规定"的可选输入
  表示并显式覆盖；处罚种类的轻重排序未建模。

## 定理分层声明（反空洞锚定理 vs 接口与边界规格定理）
- **反空洞锚定理（模型定义若出错则必然编译失败）**：
  1. `art36_two_year_discovery_cliff_concrete`（第 36 条第 1 款二年期间双向断崖：期间末日仍在时效内、
     期次日起不再给予行政处罚，并覆盖五年档要件任缺其一不延长、"法律另有规定"除外与同日发现
     不适用本条悬崖的分支）；
  2. `art36_five_year_tier_discovery_cliff_concrete`（五年档双向断崖：第 1825 日仍在时效内、
     第 1826 日超出，期间内发现均在时效内）；
  3. `art36_continuous_start_shift_cliff_concrete`（第 36 条第 2 款起算位移断崖：连续违法自行为
     终了之日起算，终了后第 730 日（第 830 日）仍在时效内、已越过按发生日起算窗口的第 781 日
     亦在时效内、终了后第 731 日（第 831 日）超出，违法进行中发现自属在时效内）；
  4. `art29_higher_norm_single_fine_concrete`（第 29 条按罚款数额高者处罚且只作一次罚款的具体
     数额锚，覆盖孰高、孰低与数额相等三种情形）；
  5. `art37_from_old_plus_lighter_new_concrete`（第 37 条从旧兼从轻全分支具体锚：新规定较轻或
     新规定不认为是违法时适用新规定，规定未变动或新规定不较轻时适用行为时规定）。
- **接口与边界规格定理**：
  `art36_two_year_in_time_iff`、`art36_continuous_in_time_iff`、`art36_out_of_scope_none`、
  `art29_single_fine_conservation`、`art37_apply_new_iff`。
-/

namespace CnLaw.Semantics.AdministrativePenaltyLimitation

/-- 《行政处罚法》第 36 条第 1 款：
“违法行为在二年内未被发现的，不再给予行政处罚；涉及公民生命健康安全、金融安全且有危害后果的，上述期限延长至五年。法律另有规定的除外。”
构成要件与法律效果：违法行为自发生之日起二年内未被行政机关发现的，处罚权因时效经过而消灭，不再给予行政处罚；
涉及公民生命健康安全、金融安全且确有危害后果的——领域要件与后果要件须同时具备——期间延长至五年。
法律另有规定的，从其规定，本条期间不予适用。
参数：`otherLawProvides` 表示法律另有规定（成立时返回 `none`）；`involvesLifeHealthFinanceSafety` 与
`hasHarmfulConsequence` 分别承载领域要件与后果要件；结论为 `some true`（仍在时效内、可给予行政处罚）、
`some false`（已不再给予行政处罚）或 `none`（本条期间不予适用，交由其他规范或外部判断，不静默归零）；
期间按平年整日近似以 730 / 1825 个整日计，起算日当日不计入（次日起算口径）。 -/
def limitationVerdict (otherLawProvides involvesLifeHealthFinanceSafety hasHarmfulConsequence : Bool)
    (occurrenceDay discoveryDay : Nat) : Option Bool :=
  if otherLawProvides then none
  else if discoveryDay ≤ occurrenceDay then none
  else if discoveryDay ≤
      occurrenceDay + (if involvesLifeHealthFinanceSafety && hasHarmfulConsequence then 1825 else 730) then
    some true
  else some false

/-- 《行政处罚法》第 36 条第 2 款：
“前款规定的期限，从违法行为发生之日起计算；违法行为有连续或者继续状态的，从行为终了之日起计算。”
构成要件与法律效果：第一款期间的起算点原则上为违法行为发生之日；违法行为有连续或者继续状态的，
起算点后移至行为终了之日，期间末日随之位移。
参数：`occurrenceDay` 为违法行为发生日，`endDay` 为行为终了日（不得早于发生日，否则输入时序异常
返回 `none`）；发现日晚于发生日而仍在违法行为进行中发现的，自属"已被发现"、在时效内；
发现日不晚于发生日的情形返回 `none`。五年档要件与整日近似口径同第 1 款。 -/
def limitationVerdictContinuous (otherLawProvides involvesLifeHealthFinanceSafety hasHarmfulConsequence : Bool)
    (occurrenceDay endDay discoveryDay : Nat) : Option Bool :=
  if otherLawProvides then none
  else if endDay < occurrenceDay then none
  else if discoveryDay ≤ occurrenceDay then none
  else if discoveryDay ≤
      endDay + (if involvesLifeHealthFinanceSafety && hasHarmfulConsequence then 1825 else 730) then
    some true
  else some false

/-- 第 29 条同一违法行为竞合罚款的处理结果：罚款数额与罚款次数。罚款次数恒为一次，
体现"不得给予两次以上罚款"；罚款数额按竞合规范中较高者确定，体现"按照罚款数额高的规定处罚"。 -/
structure SingleFine where
  fineAmount : Nat
  fineCount : Nat
  deriving Repr, DecidableEq

/-- 《行政处罚法》第 29 条：
“对当事人的同一个违法行为，不得给予两次以上罚款的行政处罚。同一个违法行为违反多个法律规范应当给予罚款处罚的，按照罚款数额高的规定处罚。”
构成要件与法律效果：以同一个违法行为为限，罚款处罚不得重复给予；同一行为违反多个法律规范、
依数个规范均应罚款的，不作罚款叠加，只作一次罚款，数额按较高规范确定。
参数：以两个规范为例参数化（`fineOfNormA`、`fineOfNormB` 为两规范下的应罚款数额），
两个以上的竞合属外部范围。 -/
def highestFine (fineOfNormA fineOfNormB : Nat) : SingleFine :=
  { fineAmount := max fineOfNormA fineOfNormB, fineCount := 1 }

/-- 第 37 条新旧规定适用结论：`old` 表示适用违法行为发生时的规定，`new` 表示适用
作出行政处罚决定时的规定。 -/
inductive ApplicableRule where
  | old | new
  deriving Repr, DecidableEq

/-- 第 37 条"新规定更宽"的可选判定：新规定不认为是违法的（`none`，无罚款规定）视为满足；
新规定设有罚款的，以其数额低于行为时规定的罚款数额为"处罚较轻"。数额相同或更高的，
不属"处罚较轻"。 -/
def newRuleLenient (oldFine : Nat) (newFine : Option Nat) : Bool :=
  match newFine with
  | none => true
  | some newPenalty => newPenalty < oldFine

/-- 《行政处罚法》第 37 条：
“实施行政处罚，适用违法行为发生时的法律、法规、规章的规定。但是，作出行政处罚决定时，法律、法规、规章已被修改或者废止，且新的规定处罚较轻或者不认为是违法的，适用新的规定。”
构成要件与法律效果：实施行政处罚原则上适用违法行为发生时的规定；但作出处罚决定时规定已被
修改或者废止，且新的规定处罚较轻或者不认为是违法的，适用新的规定。例外须"规定变动"与
"新法更宽"两项要件同时具备，新旧规定轻重相同或新规定更重的，仍适用行为时的规定。
参数：`modifiedOrRepealed` 表示决定时规定已被修改或者废止；轻重以罚款数额承载，
`newFine = none` 表示新规定不认为该行为违法。 -/
def applicableRule (modifiedOrRepealed : Bool) (oldFine : Nat) (newFine : Option Nat) : ApplicableRule :=
  if modifiedOrRepealed && newRuleLenient oldFine newFine then .new else .old

/-- 反空洞锚定理：第 36 条第 1 款二年期间双向断崖与除外情形。发生日为第 100 日时，普通违法行为
于第 830 日（期间末日，即发生日后第 730 日）发现仍在时效内，第 831 日起不再给予行政处罚；
第 1000 日发现虽在五年之内，但普通违法不适用五年档，仍不再给予行政处罚；五年档领域要件与
后果要件任缺其一的，期间仍为二年，第 1000 日发现不再给予行政处罚；法律另有规定的，本条期间
不予适用；同日发现不属于"二年内未被发现"的规范情形，本条悬崖不予判断。 -/
theorem art36_two_year_discovery_cliff_concrete :
    limitationVerdict false false false 100 830 = some true ∧
    limitationVerdict false false false 100 831 = some false ∧
    limitationVerdict false false false 100 1000 = some false ∧
    limitationVerdict false true false 100 1000 = some false ∧
    limitationVerdict false false true 100 1000 = some false ∧
    limitationVerdict true false false 100 830 = none ∧
    limitationVerdict false false false 100 100 = none := by
  decide

/-- 反空洞锚定理：第 36 条第 1 款五年档双向断崖。涉及公民生命健康安全、金融安全且有危害后果的
违法行为（发生日为第 100 日）于第 1925 日（期间末日，即发生日后第 1825 日）发现仍在时效内，
第 1926 日发现不再给予行政处罚；期间内的第 829、830 日（二年期末前后）发现亦均在时效内。 -/
theorem art36_five_year_tier_discovery_cliff_concrete :
    limitationVerdict false true true 100 1925 = some true ∧
    limitationVerdict false true true 100 1926 = some false ∧
    limitationVerdict false true true 100 829 = some true ∧
    limitationVerdict false true true 100 830 = some true := by
  decide

/-- 反空洞锚定理：第 36 条第 2 款连续（继续）违法的起算位移断崖。违法行为自第 50 日发生、
至第 100 日终了，期限自行为终了之日起算：终了后第 730 日（第 830 日）发现仍在时效内；
第 781 日发现虽已越过按发生日起算的二年窗口（第 780 日末日），仍在时效内，体现起算点自
发生日位移至终了日；第 831 日发现不再给予行政处罚；违法行为进行中发现（第 80 日）自属在
时效内。五年档同理：第 1925 日在时效内、第 1926 日超出。 -/
theorem art36_continuous_start_shift_cliff_concrete :
    limitationVerdictContinuous false false false 50 100 830 = some true ∧
    limitationVerdictContinuous false false false 50 100 831 = some false ∧
    limitationVerdictContinuous false false false 50 100 781 = some true ∧
    limitationVerdictContinuous false false false 50 100 80 = some true ∧
    limitationVerdictContinuous false true true 50 100 1925 = some true ∧
    limitationVerdictContinuous false true true 50 100 1926 = some false := by
  decide

/-- 反空洞锚定理：第 29 条按罚款数额高者处罚且只作一次罚款。规范甲罚款数额高于规范乙的，
按甲的规定罚款；规范乙较高的，按乙的规定罚款；两规范数额相同的，按该数额罚款。
三种情形下罚款次数均为一次。 -/
theorem art29_higher_norm_single_fine_concrete :
    highestFine 3000 1000 = ⟨3000, 1⟩ ∧
    highestFine 1000 3000 = ⟨3000, 1⟩ ∧
    highestFine 2000 2000 = ⟨2000, 1⟩ := by
  decide

/-- 反空洞锚定理：第 37 条从旧兼从轻全分支。决定时规定已被修改或废止的：新规定处罚较轻的，
适用新规定；新旧罚款数额相同的，新规定不属"处罚较轻"，仍适用行为时规定；新规定不认为是
违法的，适用新规定。决定时规定未被修改或废止的，无论新规定轻重与否，均适用行为时的规定。 -/
theorem art37_from_old_plus_lighter_new_concrete :
    applicableRule true 3000 (some 1000) = ApplicableRule.new ∧
    applicableRule true 3000 (some 3000) = ApplicableRule.old ∧
    applicableRule true 3000 none = ApplicableRule.new ∧
    applicableRule false 3000 (some 1000) = ApplicableRule.old ∧
    applicableRule false 3000 none = ApplicableRule.old := by
  decide

/-- 规格定理：第 36 条第 1 款普通情形（领域与后果要件不齐备）下，违法行为仍在追责时效内的
充要条件——发现日晚于发生日，且不晚于发生日后第 730 日（期间末日，按平年整日近似）。
期间末日当日仍在时效内；同日发现不属于本条悬崖情形（返回"不适用"）。 -/
theorem art36_two_year_in_time_iff (occurrenceDay discoveryDay : Nat) :
    limitationVerdict false false false occurrenceDay discoveryDay = some true ↔
      occurrenceDay < discoveryDay ∧ discoveryDay ≤ occurrenceDay + 730 := by
  by_cases h1 : discoveryDay ≤ occurrenceDay
  · simp [limitationVerdict, h1, Nat.not_lt.mpr h1]
  · have hlt : occurrenceDay < discoveryDay := Nat.not_le.mp h1
    by_cases h2 : discoveryDay ≤ occurrenceDay + 730
    · simp [limitationVerdict, h1, hlt, h2]
    · simp [limitationVerdict, h1, hlt, h2]

/-- 规格定理：第 36 条第 2 款连续（继续）违法普通情形下，违法行为仍在追责时效内的充要条件——
发现日晚于发生日，且不晚于行为终了日后第 730 日（按平年整日近似）。该充要条件同时覆盖
违法行为进行中发现（终了日之前发现自属在时效内）与终了后二年内的发现，
起算点自发生日位移至终了日的效果由此全称成立。 -/
theorem art36_continuous_in_time_iff (occurrenceDay endDay discoveryDay : Nat)
    (hOrd : occurrenceDay ≤ endDay) :
    limitationVerdictContinuous false false false occurrenceDay endDay discoveryDay = some true ↔
      occurrenceDay < discoveryDay ∧ discoveryDay ≤ endDay + 730 := by
  have h1 : ¬(endDay < occurrenceDay) := Nat.not_lt.mpr hOrd
  by_cases h2 : discoveryDay ≤ occurrenceDay
  · simp [limitationVerdictContinuous, h1, h2, Nat.not_lt.mpr h2]
  · have hlt : occurrenceDay < discoveryDay := Nat.not_le.mp h2
    by_cases h3 : discoveryDay ≤ endDay + 730
    · simp [limitationVerdictContinuous, h1, h2, hlt, h3]
    · simp [limitationVerdictContinuous, h1, h2, hlt, h3]

/-- 规格定理：第 36 条本条期间不予适用的两种情形——法律另有规定的（无论要件与日期如何，
本条期间均不予适用，交由其他规范调整）；以及发现日不晚于发生日的（同日发现或时序倒置，
不属于"二年内未被发现"的规范情形，本条悬崖不作判断）。两种情形均返回"不适用"，不静默归零。 -/
theorem art36_out_of_scope_none (otherLawProvides involvesLifeHealthFinanceSafety hasHarmfulConsequence : Bool)
    (occurrenceDay discoveryDay : Nat)
    (h : otherLawProvides = true ∨ discoveryDay ≤ occurrenceDay) :
    limitationVerdict otherLawProvides involvesLifeHealthFinanceSafety hasHarmfulConsequence
      occurrenceDay discoveryDay = none := by
  rcases h with h | h
  · subst h; simp [limitationVerdict]
  · cases otherLawProvides <;> simp [limitationVerdict, h]

/-- 规格定理：第 29 条一事不再罚款的守恒性质——同一违法行为违反两个法律规范均应罚款的，
罚款次数恒为一次，罚款数额恒按两规范中较高者确定。罚款不因规范竞合而叠加，
也不因竞合规范的具体数额高低关系而改变次数。 -/
theorem art29_single_fine_conservation (fineOfNormA fineOfNormB : Nat) :
    highestFine fineOfNormA fineOfNormB = ⟨max fineOfNormA fineOfNormB, 1⟩ := by
  rfl

/-- 规格定理：第 37 条适用新规定的充要条件——作出行政处罚决定时规定已被修改或者废止，
且新规定更宽（处罚较轻，或者不认为是违法）；两项要件缺一不可。规定未被修改或废止的，
即使新规定更宽，仍适用违法行为发生时的规定；新旧规定轻重相同或新规定更重的，亦适用
行为时的规定。新规定不认为是违法的情形（无罚款规定）作为"新规定更宽"的一支显式纳入。 -/
theorem art37_apply_new_iff (modifiedOrRepealed : Bool) (oldFine : Nat) (newFine : Option Nat) :
    applicableRule modifiedOrRepealed oldFine newFine = ApplicableRule.new ↔
      modifiedOrRepealed = true ∧ newRuleLenient oldFine newFine = true := by
  cases modifiedOrRepealed <;> cases newFine <;>
    simp [applicableRule, newRuleLenient] <;> (try split) <;> simp_all

end CnLaw.Semantics.AdministrativePenaltyLimitation
