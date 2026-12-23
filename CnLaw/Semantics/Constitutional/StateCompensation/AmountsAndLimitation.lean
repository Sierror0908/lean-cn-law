import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国家赔偿法》第33条、第34条、
第39条第1款 · 人身自由与生命健康赔偿金额、
被扶养人生活费与请求时效

2012-10-26 第二次修正，2013-01-01 施行。原文逐字
核对仓库固定镜像的逐条规范层
（CnLawNational.N.Constitutional.S025），全法共42条。

本专题只核三处：第33条侵犯公民人身自由的每日
赔偿金按国家上年度职工日平均工资计算；第34条
侵犯公民生命健康权的赔偿金计算中，因误工减少
收入的每日赔偿金与五倍年平均工资最高额、残疾
赔偿金不超过二十倍年平均工资、全部丧失劳动能力
时对其扶养的无劳动能力的人支付生活费、死亡
赔偿金与丧葬费总额为二十倍年平均工资，以及
第2款被扶养的未成年人生活费给付至十八周岁止；
第39条第1款请求国家赔偿的时效为两年、被羁押等
限制人身自由期间不计算在内。

既有登记第13、14、23、24、25、29、36条不重证；
第32条赔偿方式、第34条医疗费等其他项目与生活费
发放标准、第35条精神损害、第39条第1款后段
行政复议或者行政诉讼时一并提出赔偿请求的时效、
第39条第2款时效中止均不在本专题内，其余条款
不在本专题内。

资格类判断一律三态（强克莱尼语义）：未定只在可能
影响结果时传播，任一合取要件被否定时合取即被否定。
金额、工资与年数用有理数表示，可表示分数工资与
分数年；非法输入（负工资、负金额、负年数、限制
人身自由期间超过总期间）显式返回 none 或者未定，
不落入否定分支。前提不成立时金额类函数不产生
结果，不把本条不适用编码为零金额。
-/

namespace CnLaw.Semantics.Constitutional.StateCompensation.AmountsAndLimitation
open CnLaw CnLaw.Organization

/-- 第33条人身自由赔偿金：侵犯公民人身自由的，
每日赔偿金按照国家上年度职工日平均工资计算。
本模型给出侵权天数对应的赔偿金总额，即每日
赔偿金乘以天数；侵权未成立或者未定时本条不适用
或未定，不产生金额，不编码为零；日平均工资为负
属非法输入，不产生结果。 -/
@[legal_model] def libertyCompensationTotal :
    LegalModel (FactStatus → Rat → Nat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_02_025", "2013-01-01", 33, "1"⟩,
        "侵犯公民人身自由的，每日赔偿金按照国家上年度职工日平均工资计算。"⟩
     methods := [.literal]
     conclusion := "侵犯公民人身自由的，每日赔偿金按照国家上年度职工日平均工资计算，赔偿金总额为每日赔偿金乘以侵权天数。"
     scopeNote := "只给出人身自由赔偿金总额，金额单位与入参日平均工资相同；侵权天数的起止日历法认定与国家上年度职工日平均工资的具体数值不在本模型内。"
     externalFacts := ["是否侵犯公民人身自由",
       "国家上年度职工日平均工资",
       "侵犯公民人身自由的天数"] },
   fun citizenLibertyInfringed dailyAverageWage days =>
     if citizenLibertyInfringed = .established ∧
         0 ≤ dailyAverageWage then
       some (days * dailyAverageWage)
     else
       none⟩

theorem libertyCompensationTotal_formula
    (dailyAverageWage : Rat) (days : Nat)
    (h : 0 ≤ dailyAverageWage) :
    libertyCompensationTotal.expected .established
        dailyAverageWage days =
      some (days * dailyAverageWage) := by
  simp [libertyCompensationTotal, h]

theorem libertyCompensationTotal_none_cases
    (a : FactStatus) (dailyAverageWage : Rat) (days : Nat)
    (h : a ≠ .established ∨ dailyAverageWage < 0) :
    libertyCompensationTotal.expected a dailyAverageWage
        days = none := by
  simp only [libertyCompensationTotal]
  rw [ite_eq_right]
  rintro ⟨ha, hw⟩
  rcases h with h | h
  · exact h ha
  · exact absurd hw (Rat.not_le.mpr h)

theorem libertyCompensationTotal_result_nonneg
    (a : FactStatus) (dailyAverageWage : Rat) (days : Nat)
    (result : Rat)
    (h : libertyCompensationTotal.expected a dailyAverageWage
      days = some result) :
    a = .established ∧ 0 ≤ result ∧
      result = days * dailyAverageWage := by
  simp only [libertyCompensationTotal] at h
  split at h
  · rename_i hv
    simp only [Option.some.injEq] at h
    refine ⟨hv.1, ?_, h.symm⟩
    rw [← h]
    have hDays : (0 : Rat) ≤ days := by
      exact_mod_cast Nat.zero_le days
    exact Rat.mul_nonneg hDays hv.2
  · simp at h

theorem libertyCompensationTotal_boundary :
    libertyCompensationTotal.expected .established (601 / 2) 2 =
        some 601 ∧
      libertyCompensationTotal.expected .established (601 / 2) 0 =
        some 0 ∧
      libertyCompensationTotal.expected .negated (601 / 2) 2 =
        none ∧
      libertyCompensationTotal.expected .undetermined (601 / 2) 2 =
        none ∧
      libertyCompensationTotal.expected .established (-1) 2 =
        none := by
  decide +kernel

/-- 第34条第1款第1项因误工减少收入的赔偿金：
侵犯公民生命健康权造成身体伤害的，应当支付
医疗费、护理费，以及赔偿因误工减少的收入；
减少的收入每日的赔偿金按照国家上年度职工
日平均工资计算，最高额为国家上年度职工
年平均工资的五倍。本模型只给出因误工减少收入
的赔偿金：未达最高额时为误工天数乘以日平均
工资，达到或者超过最高额时为五倍年平均工资。 -/
@[legal_model] def lostIncomeCompensation :
    LegalModel (FactStatus → Rat → Rat → Nat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_02_025", "2013-01-01", 34, "1"⟩,
        "造成身体伤害的，应当支付医疗费、护理费，以及赔偿因误工减少的收入。减少的收入每日的赔偿金按照国家上年度职工日平均工资计算，最高额为国家上年度职工年平均工资的五倍；"⟩
     methods := [.literal]
     conclusion := "侵犯公民生命健康权造成身体伤害的，因误工减少收入的赔偿金每日按照国家上年度职工日平均工资计算，最高额为国家上年度职工年平均工资的五倍。"
     scopeNote := "只给出因误工减少收入的赔偿金，金额单位与入参工资相同；医疗费、护理费不在本模型内。身体伤害这一入参已编码第34条第1款引言的侵犯公民生命健康权限定。误工天数的认定与工资具体数值不在本模型内。"
     externalFacts := ["是否侵犯公民生命健康权造成身体伤害",
       "国家上年度职工日平均工资",
       "国家上年度职工年平均工资",
       "因误工减少收入的天数"] },
   fun bodilyInjury dailyAverageWage annualAverageWage days =>
     if bodilyInjury = .established ∧
         0 ≤ dailyAverageWage ∧ 0 ≤ annualAverageWage then
       if days * dailyAverageWage ≤ 5 * annualAverageWage then
         some (days * dailyAverageWage)
       else
         some (5 * annualAverageWage)
     else
       none⟩

theorem lostIncomeCompensation_below_cap
    (dailyAverageWage annualAverageWage : Rat) (days : Nat)
    (hDaily : 0 ≤ dailyAverageWage)
    (hAnnual : 0 ≤ annualAverageWage)
    (hCap : days * dailyAverageWage ≤ 5 * annualAverageWage) :
    lostIncomeCompensation.expected .established
        dailyAverageWage annualAverageWage days =
      some (days * dailyAverageWage) := by
  simp [lostIncomeCompensation, hDaily, hAnnual, hCap]

theorem lostIncomeCompensation_above_cap
    (dailyAverageWage annualAverageWage : Rat) (days : Nat)
    (hDaily : 0 ≤ dailyAverageWage)
    (hAnnual : 0 ≤ annualAverageWage)
    (hCap : 5 * annualAverageWage < days * dailyAverageWage) :
    lostIncomeCompensation.expected .established
        dailyAverageWage annualAverageWage days =
      some (5 * annualAverageWage) := by
  simp [lostIncomeCompensation, hDaily, hAnnual,
    Rat.not_le.mpr hCap]

theorem lostIncomeCompensation_result_bounds
    (a : FactStatus) (dailyAverageWage annualAverageWage : Rat)
    (days : Nat) (result : Rat)
    (h : lostIncomeCompensation.expected a dailyAverageWage
      annualAverageWage days = some result) :
    a = .established ∧ 0 ≤ result ∧
      result ≤ days * dailyAverageWage ∧
      result ≤ 5 * annualAverageWage := by
  simp only [lostIncomeCompensation] at h
  split at h
  · rename_i hv
    split at h
    · rename_i hCap
      simp only [Option.some.injEq] at h
      have hDays : (0 : Rat) ≤ days := by
        exact_mod_cast Nat.zero_le days
      exact ⟨hv.1, h ▸ Rat.mul_nonneg hDays hv.2.1,
        h ▸ Rat.le_refl, h ▸ hCap⟩
    · rename_i hCap
      simp only [Option.some.injEq] at h
      have hFive : (0 : Rat) ≤ 5 := by decide +kernel
      exact ⟨hv.1, h ▸ Rat.mul_nonneg hFive hv.2.2,
        h ▸ Rat.le_of_lt (Rat.not_le.mp hCap),
        h ▸ Rat.le_refl⟩
  · simp at h

theorem lostIncomeCompensation_none_cases
    (a : FactStatus) (dailyAverageWage annualAverageWage : Rat)
    (days : Nat)
    (h : a ≠ .established ∨ dailyAverageWage < 0 ∨
      annualAverageWage < 0) :
    lostIncomeCompensation.expected a dailyAverageWage
        annualAverageWage days = none := by
  simp only [lostIncomeCompensation]
  rw [ite_eq_right]
  rintro ⟨ha, hDaily, hAnnual⟩
  rcases h with h | h | h
  · exact h ha
  · exact absurd hDaily (Rat.not_le.mpr h)
  · exact absurd hAnnual (Rat.not_le.mpr h)

theorem lostIncomeCompensation_boundary :
    lostIncomeCompensation.expected .established 100 1000 50 =
        some 5000 ∧
      lostIncomeCompensation.expected .established 100 1000 51 =
        some 5000 ∧
      lostIncomeCompensation.expected .established (201 / 2)
          1000 10 = some 1005 ∧
      lostIncomeCompensation.expected .established 100 1000 0 =
        some 0 ∧
      lostIncomeCompensation.expected .undetermined 100 1000 10 =
        none := by
  decide +kernel

/-- 第34条第1款第2项残疾赔偿金上限：侵犯公民
生命健康权造成部分或者全部丧失劳动能力的，
应当支付医疗费、护理费、残疾生活辅助具费、
康复费等因残疾而增加的必要支出和继续治疗所
必需的费用，以及残疾赔偿金；残疾赔偿金根据
丧失劳动能力的程度，按照国家规定的伤残等级
确定，最高不超过国家上年度职工年平均工资的
二十倍。本模型给出按伤残等级确定的残疾赔偿金
与二十倍上限二者中的较小者：未超过上限时为
确定金额本身，超过上限时钳制为上限金额，
不把超过上限编码为赔偿整体不成立。 -/
@[legal_model] def disabilityCompensationWithinCap :
    LegalModel (FactStatus → Rat → Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_02_025", "2013-01-01", 34, "1"⟩,
        "造成部分或者全部丧失劳动能力的，应当支付医疗费、护理费、残疾生活辅助具费、康复费等因残疾而增加的必要支出和继续治疗所必需的费用，以及残疾赔偿金。残疾赔偿金根据丧失劳动能力的程度，按照国家规定的伤残等级确定，最高不超过国家上年度职工年平均工资的二十倍。"⟩
     methods := [.literal]
     conclusion := "侵犯公民生命健康权造成部分或者全部丧失劳动能力的，残疾赔偿金根据丧失劳动能力的程度按照国家规定的伤残等级确定，最高不超过国家上年度职工年平均工资的二十倍。"
     scopeNote := "只给出残疾赔偿金本身（确定金额与二十倍年平均工资上限的较小者，超过上限钳制为上限），金额单位与入参相同；医疗费、护理费、残疾生活辅助具费、康复费等其他项目不在本模型内。丧失劳动能力这一入参已编码第34条第1款引言的侵犯公民生命健康权限定；伤残等级与具体金额的确定不在本模型内。"
     externalFacts := ["是否侵犯公民生命健康权造成部分或者全部丧失劳动能力",
       "国家上年度职工年平均工资",
       "根据丧失劳动能力的程度按照国家规定的伤残等级确定的残疾赔偿金"] },
   fun lossOfLaborCapacity annualAverageWage assessedAmount =>
     if lossOfLaborCapacity = .established ∧
         0 ≤ annualAverageWage ∧ 0 ≤ assessedAmount then
       if assessedAmount ≤ 20 * annualAverageWage then
         some assessedAmount
       else
         some (20 * annualAverageWage)
     else
       none⟩

theorem disabilityCompensationWithinCap_within
    (annualAverageWage assessedAmount : Rat)
    (hAnnual : 0 ≤ annualAverageWage)
    (hAssessed : 0 ≤ assessedAmount)
    (hCap : assessedAmount ≤ 20 * annualAverageWage) :
    disabilityCompensationWithinCap.expected .established
        annualAverageWage assessedAmount =
      some assessedAmount := by
  simp [disabilityCompensationWithinCap, hAnnual, hAssessed, hCap]

theorem disabilityCompensationWithinCap_exceeds_clamped
    (annualAverageWage assessedAmount : Rat)
    (hAnnual : 0 ≤ annualAverageWage)
    (hAssessed : 0 ≤ assessedAmount)
    (h : 20 * annualAverageWage < assessedAmount) :
    disabilityCompensationWithinCap.expected .established
        annualAverageWage assessedAmount =
      some (20 * annualAverageWage) := by
  simp [disabilityCompensationWithinCap, hAnnual, hAssessed,
    Rat.not_le.mpr h]

theorem disabilityCompensationWithinCap_result_bounds
    (a : FactStatus) (annualAverageWage assessedAmount result : Rat)
    (h : disabilityCompensationWithinCap.expected a
      annualAverageWage assessedAmount = some result) :
    a = .established ∧ 0 ≤ result ∧
      result ≤ assessedAmount ∧
      result ≤ 20 * annualAverageWage ∧
      (result = assessedAmount ∨
        result = 20 * annualAverageWage) := by
  simp only [disabilityCompensationWithinCap] at h
  split at h
  · rename_i hv
    split at h
    · rename_i hCap
      simp only [Option.some.injEq] at h
      exact ⟨hv.1, h ▸ hv.2.2, h ▸ Rat.le_refl, h ▸ hCap,
        Or.inl h.symm⟩
    · rename_i hCap
      simp only [Option.some.injEq] at h
      have hTwenty : (0 : Rat) ≤ 20 := by decide +kernel
      exact ⟨hv.1, h ▸ Rat.mul_nonneg hTwenty hv.2.1,
        h ▸ Rat.le_of_lt (Rat.not_le.mp hCap), h ▸ Rat.le_refl,
        Or.inr h.symm⟩
  · simp at h

theorem disabilityCompensationWithinCap_boundary :
    disabilityCompensationWithinCap.expected .established
        1000 20000 = some 20000 ∧
      disabilityCompensationWithinCap.expected .established
        1000 (40001 / 2) = some 20000 ∧
      disabilityCompensationWithinCap.expected .established
        (10001 / 2) 100010 = some 100010 ∧
      disabilityCompensationWithinCap.expected .negated
        1000 10000 = none ∧
      disabilityCompensationWithinCap.expected .established
        1000 (-1) = none := by
  decide +kernel

/-- 第34条第1款第2项全部丧失劳动能力时被扶养人
生活费：造成全部丧失劳动能力的，对其扶养的
无劳动能力的人，还应当支付生活费。全部丧失
劳动能力与被扶养人无劳动能力两要件须同时成立。 -/
@[legal_model] def totalLossDependentLivingExpense :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_025", "2013-01-01", 34, "1"⟩,
        "造成全部丧失劳动能力的，对其扶养的无劳动能力的人，还应当支付生活费；"⟩
     methods := [.literal]
     conclusion := "侵犯公民生命健康权造成全部丧失劳动能力的，对其扶养的无劳动能力的人还应当支付生活费。"
     scopeNote := "只判定依本项支付生活费的资格，生活费的具体金额与发放标准不在本模型内。全部丧失劳动能力这一入参已编码第34条第1款引言的侵犯公民生命健康权限定。任一要件被否定只表示不依本项支付，不判断其他规定下的生活费。"
     externalFacts := ["是否侵犯公民生命健康权造成全部丧失劳动能力",
       "被扶养人是否为受害人扶养的无劳动能力的人"] },
   fun totalLossOfLaborCapacity dependentWithoutLaborCapacity =>
     totalLossOfLaborCapacity.and
       dependentWithoutLaborCapacity⟩

theorem totalLossDependentLivingExpense_established_iff
    (a b : FactStatus) :
    totalLossDependentLivingExpense.expected a b =
        .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem totalLossDependentLivingExpense_negated_iff
    (a b : FactStatus) :
    totalLossDependentLivingExpense.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem totalLossDependentLivingExpense_undetermined_cases :
    totalLossDependentLivingExpense.expected .established
        .undetermined = .undetermined ∧
      totalLossDependentLivingExpense.expected .undetermined
        .established = .undetermined ∧
      totalLossDependentLivingExpense.expected .negated
        .undetermined = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第34条第1款第3项死亡赔偿金与丧葬费总额：
侵犯公民生命健康权造成死亡的，应当支付死亡
赔偿金、丧葬费，总额为国家上年度职工年平均
工资的二十倍。本模型给出该总额，不拆分死亡
赔偿金与丧葬费各自的数额。 -/
@[legal_model] def deathCompensationAndFuneralTotal :
    LegalModel (FactStatus → Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_02_025", "2013-01-01", 34, "1"⟩,
        "造成死亡的，应当支付死亡赔偿金、丧葬费，总额为国家上年度职工年平均工资的二十倍。"⟩
     methods := [.literal]
     conclusion := "侵犯公民生命健康权造成死亡的，应当支付死亡赔偿金、丧葬费，总额为国家上年度职工年平均工资的二十倍。"
     scopeNote := "只给出死亡赔偿金与丧葬费的总额，金额单位与入参年平均工资相同，不拆分两项各自数额；对死者生前扶养的无劳动能力的人支付生活费不在本模型内。死亡这一入参已编码第34条第1款引言的侵犯公民生命健康权限定。"
     externalFacts := ["是否侵犯公民生命健康权造成死亡",
       "国家上年度职工年平均工资"] },
   fun deathCaused annualAverageWage =>
     if deathCaused = .established ∧
         0 ≤ annualAverageWage then
       some (20 * annualAverageWage)
     else
       none⟩

theorem deathCompensationAndFuneralTotal_formula
    (annualAverageWage : Rat) (h : 0 ≤ annualAverageWage) :
    deathCompensationAndFuneralTotal.expected .established
        annualAverageWage = some (20 * annualAverageWage) := by
  simp [deathCompensationAndFuneralTotal, h]

theorem deathCompensationAndFuneralTotal_none_cases
    (a : FactStatus) (annualAverageWage : Rat)
    (h : a ≠ .established ∨ annualAverageWage < 0) :
    deathCompensationAndFuneralTotal.expected a
        annualAverageWage = none := by
  simp only [deathCompensationAndFuneralTotal]
  rw [ite_eq_right]
  rintro ⟨ha, hw⟩
  rcases h with h | h
  · exact h ha
  · exact absurd hw (Rat.not_le.mpr h)

theorem deathCompensationAndFuneralTotal_monotone
    (annualA annualB totalA totalB : Rat)
    (hWage : annualA ≤ annualB)
    (hA : deathCompensationAndFuneralTotal.expected
      .established annualA = some totalA)
    (hB : deathCompensationAndFuneralTotal.expected
      .established annualB = some totalB) :
    totalA ≤ totalB ∧ totalA = 20 * annualA ∧
      totalB = 20 * annualB := by
  simp only [deathCompensationAndFuneralTotal] at hA hB
  split at hA
  · split at hB
    · simp only [Option.some.injEq] at hA hB
      have hTwenty : (0 : Rat) ≤ 20 := by decide +kernel
      exact ⟨hA ▸ hB ▸
        Rat.mul_le_mul_of_nonneg_left hWage hTwenty,
        hA.symm, hB.symm⟩
    · simp at hB
  · simp at hA

theorem deathCompensationAndFuneralTotal_boundary :
    deathCompensationAndFuneralTotal.expected .established
        1000 = some 20000 ∧
      deathCompensationAndFuneralTotal.expected .established
        (10001 / 2) = some 100010 ∧
      deathCompensationAndFuneralTotal.expected .established
        0 = some 0 ∧
      deathCompensationAndFuneralTotal.expected .undetermined
        1000 = none ∧
      deathCompensationAndFuneralTotal.expected .established
        (-1) = none := by
  decide +kernel

/-- 第34条第2款被扶养未成年人生活费的给付终点：
被扶养的人是未成年人的，生活费给付至十八周岁
止。本模型判定在当前年龄是否仍在给付至十八
周岁的区间内：被扶养人为未成年人且年龄大于等于
零、小于十八周岁时成立；年龄达到十八周岁时
不再依本句给付；年龄为负属非法输入，保留未定，
不落入否定分支。 -/
@[legal_model] def minorDependentLivingExpenseUntil18 :
    LegalModel (FactStatus → Rat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_025", "2013-01-01", 34, "2"⟩,
        "被扶养的人是未成年人的，生活费给付至十八周岁止；"⟩
     methods := [.literal]
     conclusion := "被扶养的人是未成年人的，生活费给付至十八周岁止。"
     scopeNote := "只判定当前年龄是否仍在给付至十八周岁的区间内，生活费金额、参照当地最低生活保障标准的发放标准与其他无劳动能力的人给付至死亡时止不在本模型内。年龄以周岁有理数编码，可表示十七周岁半等分数年龄。"
     externalFacts := ["被扶养的人是否为未成年人",
       "被扶养人的年龄（周岁）"] },
   fun dependentMinor ageYears =>
     if ageYears < 0 then
       .undetermined
     else if dependentMinor = .negated then
       .negated
     else if 18 ≤ ageYears then
       .negated
     else
       dependentMinor⟩

theorem minorDependentLivingExpenseUntil18_established_iff
    (a : FactStatus) (ageYears : Rat) :
    minorDependentLivingExpenseUntil18.expected a ageYears =
        .established ↔
      a = .established ∧ 0 ≤ ageYears ∧ ageYears < 18 := by
  by_cases hNeg : ageYears < 0
  · cases a <;> simp [minorDependentLivingExpenseUntil18, hNeg,
      Rat.not_le.mpr hNeg]
  · by_cases h18 : 18 ≤ ageYears
    · cases a <;> simp [minorDependentLivingExpenseUntil18, hNeg, h18,
        Rat.not_lt.mpr h18]
    · cases a <;> simp [minorDependentLivingExpenseUntil18, hNeg, h18,
        Rat.not_lt.mp hNeg, Rat.not_le.mp h18]

theorem minorDependentLivingExpenseUntil18_negated_cases
    (a : FactStatus) (ageYears : Rat) :
    (a = .negated → 0 ≤ ageYears →
      minorDependentLivingExpenseUntil18.expected a ageYears =
        .negated) ∧
    (a ≠ .negated → 18 ≤ ageYears →
      minorDependentLivingExpenseUntil18.expected a ageYears =
        .negated) := by
  constructor
  · intro ha hNonneg
    simp [minorDependentLivingExpenseUntil18, ha,
      Rat.not_lt.mpr hNonneg]
  · intro ha hAge
    have hNeg : ¬ ageYears < 0 := by
      intro h
      exact absurd (Rat.le_trans hAge (Rat.le_of_lt h))
        (by decide +kernel)
    simp [minorDependentLivingExpenseUntil18, ha, hNeg, hAge]

theorem minorDependentLivingExpenseUntil18_undetermined_iff
    (a : FactStatus) (ageYears : Rat) :
    minorDependentLivingExpenseUntil18.expected a ageYears =
        .undetermined ↔
      ageYears < 0 ∨
        (a = .undetermined ∧ 0 ≤ ageYears ∧ ageYears < 18) := by
  by_cases hNeg : ageYears < 0
  · cases a <;> simp [minorDependentLivingExpenseUntil18, hNeg]
  · by_cases h18 : 18 ≤ ageYears
    · cases a <;> simp [minorDependentLivingExpenseUntil18, hNeg, h18,
        Rat.not_lt.mpr h18]
    · cases a <;> simp [minorDependentLivingExpenseUntil18, hNeg, h18,
        Rat.not_lt.mp hNeg, Rat.not_le.mp h18]

theorem minorDependentLivingExpenseUntil18_invalid_age
    (a : FactStatus) (ageYears : Rat)
    (hAge : ageYears < 0) :
    minorDependentLivingExpenseUntil18.expected a ageYears =
      .undetermined := by
  simp [minorDependentLivingExpenseUntil18, hAge]

theorem minorDependentLivingExpenseUntil18_boundary :
    minorDependentLivingExpenseUntil18.expected .established
        (35 / 2) = .established ∧
      minorDependentLivingExpenseUntil18.expected .established
        18 = .negated ∧
      minorDependentLivingExpenseUntil18.expected .established
        (37 / 2) = .negated ∧
      minorDependentLivingExpenseUntil18.expected .undetermined
        10 = .undetermined ∧
      minorDependentLivingExpenseUntil18.expected .undetermined
        18 = .negated ∧
      minorDependentLivingExpenseUntil18.expected .established
        (-1) = .undetermined ∧
      minorDependentLivingExpenseUntil18.expected .negated
        (-1) = .undetermined := by
  decide +kernel

/-- 第39条第1款请求国家赔偿的时效：赔偿请求人
请求国家赔偿的时效为两年，自其知道或者应当
知道国家机关及其工作人员行使职权时的行为侵犯
其人身权、财产权之日起计算，但被羁押等限制
人身自由期间不计算在内。本模型以自知道或者
应当知道之日起的总年数减去被羁押等限制人身
自由期间的年数得到计入时效的年数，不超过两年
时仍在时效内；年数为负或者限制人身自由期间
超过总期间属非法输入，保留未定。 -/
@[legal_model] def limitationWithinTwoYears :
    LegalModel (Rat → Rat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_025", "2013-01-01", 39, "1"⟩,
        "赔偿请求人请求国家赔偿的时效为两年，自其知道或者应当知道国家机关及其工作人员行使职权时的行为侵犯其人身权、财产权之日起计算，但被羁押等限制人身自由期间不计算在内。"⟩
     methods := [.literal]
     conclusion := "赔偿请求人请求国家赔偿的时效为两年，自其知道或者应当知道侵权之日起计算，被羁押等限制人身自由期间不计算在内。"
     scopeNote := "只判定计入时效的年数是否不超过两年，年数以有理数编码，可表示两年半等分数年；知道或者应当知道之日的认定、历法起算与届满日计算不在本模型内。在申请行政复议或者提起行政诉讼时一并提出赔偿请求的时效与第39条第2款时效中止不在本模型内。"
     externalFacts := ["自知道或者应当知道侵权之日起的总年数",
       "其中被羁押等限制人身自由期间的年数"] },
   fun yearsSinceKnowledge detentionYears =>
     if yearsSinceKnowledge < 0 ∨ detentionYears < 0 ∨
         yearsSinceKnowledge < detentionYears then
       .undetermined
     else if yearsSinceKnowledge - detentionYears ≤ 2 then
       .established
     else
       .negated⟩

theorem limitationWithinTwoYears_established_iff
    (yearsSinceKnowledge detentionYears : Rat) :
    limitationWithinTwoYears.expected yearsSinceKnowledge
        detentionYears = .established ↔
      0 ≤ yearsSinceKnowledge ∧ 0 ≤ detentionYears ∧
        detentionYears ≤ yearsSinceKnowledge ∧
        yearsSinceKnowledge - detentionYears ≤ 2 := by
  simp only [limitationWithinTwoYears]
  split
  · rename_i hInvalid
    simp only [reduceCtorEq, false_iff]
    rintro ⟨h1, h2, h3, -⟩
    rcases hInvalid with h | h | h
    · exact absurd h1 (Rat.not_le.mpr h)
    · exact absurd h2 (Rat.not_le.mpr h)
    · exact absurd h3 (Rat.not_le.mpr h)
  · rename_i hValid
    have h1 : 0 ≤ yearsSinceKnowledge :=
      Rat.not_lt.mp (fun h => hValid (Or.inl h))
    have h2 : 0 ≤ detentionYears :=
      Rat.not_lt.mp (fun h => hValid (Or.inr (Or.inl h)))
    have h3 : detentionYears ≤ yearsSinceKnowledge :=
      Rat.not_lt.mp (fun h => hValid (Or.inr (Or.inr h)))
    split
    · rename_i hWithin
      simp [h1, h2, h3, hWithin]
    · rename_i hWithin
      simp [hWithin]

theorem limitationWithinTwoYears_negated_iff
    (yearsSinceKnowledge detentionYears : Rat) :
    limitationWithinTwoYears.expected yearsSinceKnowledge
        detentionYears = .negated ↔
      0 ≤ yearsSinceKnowledge ∧ 0 ≤ detentionYears ∧
        detentionYears ≤ yearsSinceKnowledge ∧
        2 < yearsSinceKnowledge - detentionYears := by
  simp only [limitationWithinTwoYears]
  split
  · rename_i hInvalid
    simp only [reduceCtorEq, false_iff]
    rintro ⟨h1, h2, h3, -⟩
    rcases hInvalid with h | h | h
    · exact absurd h1 (Rat.not_le.mpr h)
    · exact absurd h2 (Rat.not_le.mpr h)
    · exact absurd h3 (Rat.not_le.mpr h)
  · rename_i hValid
    have h1 : 0 ≤ yearsSinceKnowledge :=
      Rat.not_lt.mp (fun h => hValid (Or.inl h))
    have h2 : 0 ≤ detentionYears :=
      Rat.not_lt.mp (fun h => hValid (Or.inr (Or.inl h)))
    have h3 : detentionYears ≤ yearsSinceKnowledge :=
      Rat.not_lt.mp (fun h => hValid (Or.inr (Or.inr h)))
    split
    · rename_i hWithin
      simp only [reduceCtorEq, false_iff]
      rintro ⟨-, -, -, hOver⟩
      exact absurd hWithin (Rat.not_le.mpr hOver)
    · rename_i hWithin
      simp [h1, h2, h3, Rat.not_le.mp hWithin]

theorem limitationWithinTwoYears_detention_excluded :
    limitationWithinTwoYears.expected (5 / 2) (1 / 2) =
        .established ∧
      limitationWithinTwoYears.expected (5 / 2) 0 = .negated ∧
      limitationWithinTwoYears.expected 5 3 = .established ∧
      limitationWithinTwoYears.expected 5 2 = .negated := by
  decide +kernel

theorem limitationWithinTwoYears_invalid_undetermined
    (yearsSinceKnowledge detentionYears : Rat)
    (h : yearsSinceKnowledge < 0 ∨ detentionYears < 0 ∨
      yearsSinceKnowledge < detentionYears) :
    limitationWithinTwoYears.expected yearsSinceKnowledge
        detentionYears = .undetermined := by
  simp [limitationWithinTwoYears, h]

theorem limitationWithinTwoYears_boundary :
    limitationWithinTwoYears.expected 2 0 = .established ∧
      limitationWithinTwoYears.expected (5 / 2) (1 / 2) =
        .established ∧
      limitationWithinTwoYears.expected (21 / 10) 0 =
        .negated ∧
      limitationWithinTwoYears.expected 2 2 = .established ∧
      limitationWithinTwoYears.expected 1 2 = .undetermined ∧
      limitationWithinTwoYears.expected (-1) 0 =
        .undetermined := by
  decide +kernel

end CnLaw.Semantics.Constitutional.StateCompensation.AmountsAndLimitation
