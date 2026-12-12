import Init

/-!
# 《人身损害赔偿解释》残疾赔偿金、死亡赔偿金、丧葬费与被扶养人生活费计算核验（第 12、14、15、17 条）

本模块基于仓库已收录的 `corpus/personal_injury_interp.md`（《最高人民法院关于审理人身损害赔偿案件适用法律若干问题的解释》，2022 修正，法释〔2022〕14 号），
对人身损害赔偿的四项法定计算规则进行 Lean 4 正面核验：残疾赔偿金与死亡赔偿金的二十年分段及年龄递减（第 12 条第 1 款、第 15 条）、
丧葬费的六个月总额口径（第 14 条）、被扶养人生活费的未成年人十八周岁截断与成年被扶养人同构分段（第 16 条、第 17 条第 1 款、第 2 款前句）。

与既有模块的分工：全库此前无人身损害赔偿计算模块（查重干净，见认领 Issue #425）；本模块与 `TrafficVictimReservation.lean`、
`TrafficCompensationOrder.lean` 等交通事故类模块分工互补，前者处理交强险份额分流与三层赔偿顺位，本模块处理司法解释项下的赔偿金额计算规则。

## 建模口径与未建模范围声明
- 第 22 条明确“城镇居民人均可支配收入”“城镇居民人均消费支出”“职工平均工资”按政府统计部门公布的省级上一年度统计数据确定，
  该等统计数据不属于仓库语料，故本模块将收入、消费支出与月平均工资作为显式数值参数输入（算例采用说明性整数），不硬编码任何年度统计值。
- 年龄分档仅核验周岁年龄到赔偿年限的函数关系；第 12 条自定残之日起算、第 15 条死亡时点等年龄评估时点的事实认定属外部范围，不在本模块建模。
- 本模块仅涉及整年与整月口径（二十年、五年、六个月、十八周岁），不涉及日级期间计算，故无需平年整日近似声明。
- 第 12 条第 2 款的酌情调整、第 17 条第 2 款后两句的扶养份额分担与年赔偿总额上限、第 18 条住所地或经常居住地标准的选择，
  以及第 19 条至第 21 条的继续给付与定期金给付方式，均属裁量或程序事项，不在本模块建模。
- 被扶养人以受害人依法应当承担扶养义务为前提，该前提与近亲属身份由输入承载，不在本模块建模。

## 定理分层声明（反空洞锚定理 vs 接口与边界规格定理）
- **反空洞锚定理（模型定义若出错则必然编译失败）**：
  1. `interp12_15_17_years_age_cliffs_concrete`（`decide` 具体数字锚 #1：五十九、六十、六十一、七十四、七十五、七十六及百岁高龄全部年龄悬崖两侧的精确年限）；
  2. `interp12_15_tiered_amounts_concrete`（`decide` 具体数字锚 #2：说明性收入 40,000 元代入后死亡赔偿金与残疾赔偿金在悬崖两侧的精确金额）；
  3. `interp14_funeral_expenses_six_months_concrete`（`decide` 具体数字锚 #3：丧葬费六个月总额的三组精确金额）；
  4. `interp17_dependent_amounts_concrete`（`decide` 具体数字锚 #4：被扶养人生活费未成年人截断、成年分段与不符合要件分支的精确金额）。
- **接口与边界规格定理**：
  `interp12_15_17_years_bounded_5_to_20`（年限恒介于五年与二十年之间）、`interp12_disability_compensation_both_branches`（未定残不产生本项金额）、
  `interp15_death_compensation_capped_at_20_year_income`（死亡赔偿金不超过收入标准二十倍）、`interp17_dependent_minor_years_to_eighteen`、
  `interp17_dependent_adult_qualified_years`、`interp17_dependent_adult_unqualified_none`。
-/

namespace CnLaw.Semantics.PersonalInjuryDamages

/-- 赔偿年限分段函数：残疾赔偿金（第 12 条第 1 款）、死亡赔偿金（第 15 条）与成年被扶养人生活费（第 17 条第 1 款后段）
共用同一年龄梯度。第 15 条规定：
“死亡赔偿金按照受诉法院所在地上一年度城镇居民人均可支配收入标准，按二十年计算。但六十周岁以上的，年龄每增加一岁减少一年；七十五周岁以上的，按五年计算。”
据此，年满六十周岁当年仍按二十年计，自六十一周岁起逐年递减一年，至七十四周岁为六年，七十五周岁起固定按五年计；
递减公式与五年上限在七十五周岁处相互衔接，年限最低五年、最高二十年。 -/
def compensationYears (age : Nat) : Nat :=
  if age < 60 then 20
  else if age < 75 then 20 - (age - 60)
  else 5

/-- 残疾赔偿金计算：第 12 条第 1 款规定
“残疾赔偿金根据受害人丧失劳动能力程度或者伤残等级，按照受诉法院所在地上一年度城镇居民人均可支配收入标准，自定残之日起按二十年计算。但六十周岁以上的，年龄每增加一岁减少一年；七十五周岁以上的，按五年计算。”
残疾赔偿金以定残为前提，自定残之日起按二十年并结合年龄梯度计算；尚未定残的，本项金额尚不发生，以 `none` 表达，不静默计零。
第 12 条第 2 款规定的酌情调整属裁量事项，不在本模块建模。 -/
def disabilityCompensation (income age : Nat) (determined : Bool) : Option Nat :=
  if determined then some (income * compensationYears age) else none

/-- 死亡赔偿金计算：第 15 条规定
“死亡赔偿金按照受诉法院所在地上一年度城镇居民人均可支配收入标准，按二十年计算。但六十周岁以上的，年龄每增加一岁减少一年；七十五周岁以上的，按五年计算。”
死亡赔偿金为上一年度城镇居民人均可支配收入与按年龄分段的赔偿年限之积；
收入标准依第 22 条由政府统计部门公布的省级上一年度数据确定，本模块以显式参数 `income` 承载。 -/
def deathCompensation (income age : Nat) : Nat :=
  income * compensationYears age

/-- 丧葬费计算：第 14 条规定
“丧葬费按照受诉法院所在地上一年度职工月平均工资标准，以六个月总额计算。”
丧葬费为上一年度职工月平均工资与六个月之积，口径悬崖在整六个月；月平均工资依第 22 条属统计数据，以显式参数 `monthlyWage` 承载。 -/
def funeralExpenses (monthlyWage : Nat) : Nat :=
  monthlyWage * 6

/-- 被扶养人生活费年限计算：第 17 条第 1 款规定
“被扶养人生活费根据扶养人丧失劳动能力程度，按照受诉法院所在地上一年度城镇居民人均消费支出标准计算。被扶养人为未成年人的，计算至十八周岁；被扶养人无劳动能力又无其他生活来源的，计算二十年。但六十周岁以上的，年龄每增加一岁减少一年；七十五周岁以上的，按五年计算。”
第 17 条第 2 款前句界定被扶养人范围：
“被扶养人是指受害人依法应当承担扶养义务的未成年人或者丧失劳动能力又无其他生活来源的成年近亲属。”
据此，未成年人计算至十八周岁；成年近亲属以无劳动能力且无其他生活来源为要件（以布尔参数承载该构成要件），
符合者与赔偿金年限同构分段（二十年起步、六十周岁以上递减、七十五周岁以上五年），
不符合者不属于本条被扶养人，以 `none` 表达，不静默计零。 -/
def dependentSupportYears (adultNoCapacityNoSource : Bool) (age : Nat) : Option Nat :=
  if age < 18 then some (18 - age)
  else if adultNoCapacityNoSource then some (compensationYears age)
  else none

/-- 被扶养人生活费金额：第 16 条规定
“被扶养人生活费计入残疾赔偿金或者死亡赔偿金。”
系对本项费用制度定位的规定（本模块单列其计算，不建模计入聚合）；本项金额的计算标准依第 17 条第 1 款，
为受诉法院所在地上一年度城镇居民人均消费支出与被扶养人年限之积；不属于被扶养人的（`none`）不产生本项金额。
消费支出标准依第 22 条属统计数据，以显式参数 `consumption` 承载。 -/
def dependentLifeSupportAmount (consumption : Nat) (adultNoCapacityNoSource : Bool) (age : Nat) : Option Nat :=
  match dependentSupportYears adultNoCapacityNoSource age with
  | some ys => some (consumption * ys)
  | none => none

/-- 反空洞锚定理（`decide` 数字锚 #1）：赔偿年限分段在全部年龄悬崖两侧的精确取值——
五十九与六十周岁均为二十年，六十一周岁十九年（首次递减），七十四周岁六年，七十五周岁五年，七十六周岁起维持五年。
该锚将六十周岁与六十一周岁、七十四周岁与七十五周岁的双向边界全部钉死于具体数字。 -/
theorem interp12_15_17_years_age_cliffs_concrete :
    compensationYears 45 = 20 ∧
    compensationYears 59 = 20 ∧
    compensationYears 60 = 20 ∧
    compensationYears 61 = 19 ∧
    compensationYears 74 = 6 ∧
    compensationYears 75 = 5 ∧
    compensationYears 76 = 5 ∧
    compensationYears 100 = 5 := by
  decide

/-- 全称边界定理：无论周岁年龄为何，赔偿年限恒不低于五年、不超过二十年
（不足六十周岁二十年；六十至七十四周岁六年至二十年；七十五周岁以上五年）。 -/
theorem interp12_15_17_years_bounded_5_to_20 (age : Nat) :
    5 ≤ compensationYears age ∧ compensationYears age ≤ 20 := by
  unfold compensationYears
  split
  · omega
  · split
    · omega
    · omega

/-- 规格定理：残疾赔偿金已定残与未定残双分支——已定残时为收入标准与分段年限之积，
未定残时本项金额尚不发生（`none`），不静默计零。 -/
theorem interp12_disability_compensation_both_branches (income age : Nat) :
    disabilityCompensation income age true = some (income * compensationYears age) ∧
      disabilityCompensation income age false = none := by
  constructor <;> rfl

/-- 反空洞锚定理（`decide` 数字锚 #2）：以说明性收入 40,000 元/年代入，死亡赔偿金与残疾赔偿金在年龄悬崖两侧的精确金额——
五十九、六十周岁各 800,000 元，六十一周岁 760,000 元，七十四周岁 240,000 元，七十五周岁起 200,000 元；
已定残的七十四周岁残疾赔偿金同额，未定残为 `none`。 -/
theorem interp12_15_tiered_amounts_concrete :
    deathCompensation 40000 59 = 800000 ∧
    deathCompensation 40000 60 = 800000 ∧
    deathCompensation 40000 61 = 760000 ∧
    deathCompensation 40000 74 = 240000 ∧
    deathCompensation 40000 75 = 200000 ∧
    deathCompensation 40000 80 = 200000 ∧
    disabilityCompensation 40000 74 true = some 240000 ∧
    disabilityCompensation 40000 74 false = none := by
  decide

/-- 全称上限定理：死亡赔偿金恒不超过上一年度收入标准的二十倍（分段年限以二十年为上限）。 -/
theorem interp15_death_compensation_capped_at_20_year_income (income age : Nat) :
    deathCompensation income age ≤ income * 20 := by
  have h := interp12_15_17_years_bounded_5_to_20 age
  exact Nat.mul_le_mul (Nat.le_refl income) h.2

/-- 反空洞锚定理（`decide` 数字锚 #3）：丧葬费六个月总额口径的精确金额——
月平均工资 5,000 元时 30,000 元，8,333 元时 49,998 元，零工资时 0 元。 -/
theorem interp14_funeral_expenses_six_months_concrete :
    funeralExpenses 5000 = 30000 ∧ funeralExpenses 8333 = 49998 ∧ funeralExpenses 0 = 0 := by
  decide

/-- 全称定理：被扶养人为未成年人的，生活费计算至十八周岁——未满十八周岁者的年限为十八周岁与其实际周岁之差，
该结论不因成年要件参数取值而改变。 -/
theorem interp17_dependent_minor_years_to_eighteen (age : Nat) (q : Bool) (h : age < 18) :
    dependentSupportYears q age = some (18 - age) := by
  unfold dependentSupportYears
  split
  · rfl
  · rename_i hm
    exact absurd h hm

/-- 全称定理：无劳动能力又无其他生活来源的成年被扶养人，年限与赔偿金年限同构分段
（二十年起步、六十周岁以上递减、七十五周岁以上五年）。 -/
theorem interp17_dependent_adult_qualified_years (age : Nat) (h : 18 ≤ age) :
    dependentSupportYears true age = some (compensationYears age) := by
  unfold dependentSupportYears
  split
  · rename_i hm
    exact absurd hm (by omega)
  · rfl

/-- 全称定理（`none` 分支显式化）：有劳动能力或有其他生活来源的成年近亲属不属于第 17 条被扶养人，
不产生被扶养人生活费年限，不静默计零。 -/
theorem interp17_dependent_adult_unqualified_none (age : Nat) (h : 18 ≤ age) :
    dependentSupportYears false age = none := by
  unfold dependentSupportYears
  split
  · rename_i hm
    exact absurd hm (by omega)
  · rfl

/-- 反空洞锚定理（`decide` 数字锚 #4）：以说明性消费支出 25,000 元/年代入，被扶养人生活费在未成年人截断、
成年分段与不符合要件分支的精确金额——十周岁 8 年 200,000 元，十七周岁 1 年 25,000 元，
六十八周岁 12 年 300,000 元，七十四周岁 6 年 150,000 元，七十五周岁 5 年 125,000 元，
不符合成年要件的六十八周岁近亲属为 `none`。 -/
theorem interp17_dependent_amounts_concrete :
    dependentLifeSupportAmount 25000 false 10 = some 200000 ∧
    dependentLifeSupportAmount 25000 false 17 = some 25000 ∧
    dependentLifeSupportAmount 25000 true 68 = some 300000 ∧
    dependentLifeSupportAmount 25000 true 74 = some 150000 ∧
    dependentLifeSupportAmount 25000 true 75 = some 125000 ∧
    dependentLifeSupportAmount 25000 false 68 = none := by
  decide

end CnLaw.Semantics.PersonalInjuryDamages
