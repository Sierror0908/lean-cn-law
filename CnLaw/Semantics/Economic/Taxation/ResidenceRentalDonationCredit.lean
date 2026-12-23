import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国个人所得税法》第1条、第6条第1款第（四）项、
第6条第3款、第7条、第17条 · 居民个人判定、财产租赁所得
应纳税所得额、公益慈善捐赠扣除、境外所得抵免与扣缴手续费

1980-09-10 通过，2018-08-31 第七次修正，2019-01-01 起全面施行，
全法共22条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S002，施行日期标注2019-01-01），
并与仓库语料 corpus/income_tax_law.md 对照。

本专题只核五处：第1条居民个人与非居民个人的住所、居住天数
判定；第6条第1款第（四）项财产租赁所得每次收入不超过四千元
减除八百元、四千元以上减除百分之二十；第6条第3款公益慈善
捐赠未超过申报应纳税所得额百分之三十部分可扣除、国务院规定
全额税前扣除的从其规定；第7条居民个人境外所得抵免额不得
超过境外所得依照本法计算的应纳税额；第17条对扣缴义务人
按照所扣缴的税款付给百分之二的手续费。

既有登记仅第4条（免征清单）不重证；第3条税率表与年终奖
单独计税已有既有模块与在审专题，不在本专题内；第6条其余
各项应纳税所得额计算亦不在本专题内。

金额输入以整数分计；百分之二十、百分之三十、百分之二的
计算结果以有理数分给出，为舍入前的精确值，条文未在本专题
所引条款规定舍入办法，不擅自取整。居住天数以有理数表示，
恰满一百八十三天与阈值两侧分数值均可核对；负天数、超过
一个纳税年度三百六十六天的天数、负金额属非法输入，不产生
确定结论。事实未定时按强克莱尼三值语义传播：未定只在可能
影响结果时使结果未定或者无结果，已有分支恒定结果时不污染
结果；只校验实际参与所选分支计算的输入。条文不适用的情形
返回无结果，不编码为零金额或者结论否定。
-/

namespace CnLaw.Semantics.Economic.Taxation.ResidenceRentalDonationCredit
open CnLaw CnLaw.Organization

/-- 第1条居民个人判定：在中国境内有住所，或者无住所而一个
纳税年度内在中国境内居住累计满一百八十三天，为居民个人；
无住所又不居住，或者无住所而累计不满一百八十三天，为非居民
个人。住所确立时居民身份成立，居住天数不再参与判定；
住所未定而天数已满一百八十三天时居民身份仍成立；住所被
否定且天数未满时居民身份不成立。负天数或者超过三百六十六天
属非法输入，住所未确立时结果未定。 -/
@[legal_model] def residentStatus :
    LegalModel (FactStatus → Rat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_002", "2019-01-01", (.ordinary 1), "1"⟩,
        "在中国境内有住所，或者无住所而一个纳税年度内在中国境内居住累计满一百八十三天的个人，为居民个人"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_002", "2019-01-01", (.ordinary 1), "2"⟩,
       "在中国境内无住所又不居住，或者无住所而一个纳税年度内在中国境内居住累计不满一百八十三天的个人，为非居民个人"⟩,
       .relatedProvision, "无住所而一个纳税年度内在中国境内居住累计不满一百八十三天的个人，为非居民个人，与居民个人判定互为补集。"⟩,
       ⟨⟨⟨.registered "cn_05_002", "2019-01-01", (.ordinary 1), "3"⟩,
       "纳税年度，自公历一月一日起至十二月三十一日止"⟩,
       .relatedProvision, "纳税年度为公历一月一日至十二月三十一日，一个纳税年度内居住天数不超过三百六十六天。"⟩]
     conclusion := "在中国境内有住所，或者无住所而一个纳税年度内在中国境内居住累计满一百八十三天的个人，为居民个人；无住所而累计不满一百八十三天的个人，为非居民个人。"
     scopeNote := "只核第1条居民个人身份判定；居民个人境内外所得与非居民个人境内所得的纳税范围、住所与居住天数的事实认定不在本模型内，待法学复核天数计算口径。"
     externalFacts := ["该个人是否在中国境内有住所",
       "该个人一个纳税年度内在中国境内居住的累计天数"] },
   fun domicile days =>
     match domicile with
     | .established => .established
     | _ =>
       if days < 0 ∨ 366 < days then .undetermined
       else domicile.or (if 183 ≤ days then .established else .negated)⟩

theorem residentStatus_established_iff (domicile : FactStatus)
    (days : Rat) (h0 : 0 ≤ days) (h366 : days ≤ 366) :
    residentStatus.expected domicile days = .established ↔
      domicile = .established ∨ 183 ≤ days := by
  cases domicile
  · simp [residentStatus]
  · simp only [residentStatus]
    rw [ite_eq_right (by grind)]
    by_cases h : 183 ≤ days <;> simp [h, FactStatus.or]
  · simp only [residentStatus]
    rw [ite_eq_right (by grind)]
    by_cases h : 183 ≤ days <;> simp [h, FactStatus.or]

theorem residentStatus_negated_iff (domicile : FactStatus)
    (days : Rat) (h0 : 0 ≤ days) (h366 : days ≤ 366) :
    residentStatus.expected domicile days = .negated ↔
      domicile = .negated ∧ days < 183 := by
  cases domicile
  · simp [residentStatus]
  · simp only [residentStatus]
    rw [ite_eq_right (by grind)]
    by_cases h : 183 ≤ days <;> simp [h, FactStatus.or] <;> grind
  · simp only [residentStatus]
    rw [ite_eq_right (by grind)]
    by_cases h : 183 ≤ days <;> simp [h, FactStatus.or] <;> grind

theorem residentStatus_boundary :
    residentStatus.expected .negated 183 = .established ∧
      residentStatus.expected .negated (365 / 2) = .negated ∧
      residentStatus.expected .undetermined 183 = .established ∧
      residentStatus.expected .undetermined 100 = .undetermined := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;>
    simp only [residentStatus] <;>
    rw [ite_eq_right (by grind)] <;>
    split <;> simp only [FactStatus.or] <;> grind

theorem residentStatus_domicile_established_any_days (days : Rat) :
    residentStatus.expected .established days = .established := rfl

theorem residentStatus_invalid_days_undetermined :
    residentStatus.expected .negated (-1) = .undetermined ∧
      residentStatus.expected .negated 367 = .undetermined ∧
      residentStatus.expected .undetermined (-1) = .undetermined := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [residentStatus] <;>
    rw [ite_eq_left (by grind)]

theorem residentStatus_invalid_days_undetermined_all
    (domicile : FactStatus) (days : Rat)
    (hdom : domicile ≠ .established)
    (hinvalid : days < 0 ∨ 366 < days) :
    residentStatus.expected domicile days = .undetermined := by
  cases domicile
  · exact absurd rfl hdom
  · simp only [residentStatus]
    rw [ite_eq_left hinvalid]
  · simp only [residentStatus]
    rw [ite_eq_left hinvalid]

/-- 第6条第1款第（四）项财产租赁所得应纳税所得额：每次收入
不超过四千元的减除费用八百元，四千元以上的减除百分之二十
的费用，余额为应纳税所得额。输入为整数分，结果为有理数分
的舍入前精确值；恰为四千元时两档公式同为三千二百元，无断崖；
收入低于八百元时余额为负，条文未规定钳制为零，如实给出；
负收入属非法输入，不产生结果。 -/
@[legal_model] def rentalTaxableIncome :
    LegalModel (Int → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_002", "2019-01-01", (.ordinary 6), "1"⟩,
        "财产租赁所得，每次收入不超过四千元的，减除费用八百元；四千元以上的，减除百分之二十的费用，其余额为应纳税所得额"⟩
     methods := [.literal]
     conclusion := "财产租赁所得每次收入不超过四千元的，减除费用八百元；四千元以上的，减除百分之二十的费用，其余额为应纳税所得额。"
     scopeNote := "只核第6条第1款第（四）项财产租赁所得应纳税所得额，输出为应纳税所得额而非应纳税额，税率适用不在本模型内；收入低于八百元时负余额的征管处理待法学复核。"
     externalFacts := ["财产租赁所得每次收入的金额（整数分）"] },
   fun incomeFen =>
     if incomeFen < 0 then none
     else if incomeFen ≤ 400000 then some ((incomeFen : Rat) - 80000)
     else some ((incomeFen : Rat) * 4 / 5)⟩

theorem rentalTaxableIncome_low_formula (incomeFen : Int)
    (h0 : 0 ≤ incomeFen) (hle : incomeFen ≤ 400000) :
    rentalTaxableIncome.expected incomeFen =
      some ((incomeFen : Rat) - 80000) := by
  simp only [rentalTaxableIncome]
  rw [ite_eq_right (by grind), ite_eq_left hle]

theorem rentalTaxableIncome_high_formula (incomeFen : Int)
    (hgt : 400000 < incomeFen) :
    rentalTaxableIncome.expected incomeFen =
      some ((incomeFen : Rat) * 4 / 5) := by
  simp only [rentalTaxableIncome]
  rw [ite_eq_right (by grind), ite_eq_right (by grind)]

theorem rentalTaxableIncome_at_threshold :
    rentalTaxableIncome.expected 400000 = some 320000 ∧
      (400000 : Rat) * 4 / 5 = 320000 ∧
      rentalTaxableIncome.expected 399999 = some 319999 ∧
      rentalTaxableIncome.expected 400001 = some (1600004 / 5) := by
  refine ⟨?_, by grind, ?_, ?_⟩ <;> simp only [rentalTaxableIncome] <;>
    rw [ite_eq_right (by grind)] <;> split <;> grind

theorem rentalTaxableIncome_below_expense_negative :
    rentalTaxableIncome.expected 0 = some (-80000) ∧
      rentalTaxableIncome.expected 80000 = some 0 ∧
      rentalTaxableIncome.expected (-1) = none := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rentalTaxableIncome] <;>
    split <;> grind

theorem rentalTaxableIncome_monotone (a b : Int) (x y : Rat)
    (ha : rentalTaxableIncome.expected a = some x)
    (hb : rentalTaxableIncome.expected b = some y)
    (hle : a ≤ b) : x ≤ y := by
  have hab : (a : Rat) ≤ (b : Rat) := by exact_mod_cast hle
  by_cases ha0 : 0 ≤ a
  · by_cases hb0 : 0 ≤ b
    · by_cases ha400 : a ≤ 400000 <;> by_cases hb400 : b ≤ 400000
      · rw [rentalTaxableIncome_low_formula a ha0 ha400] at ha
        rw [rentalTaxableIncome_low_formula b hb0 hb400] at hb
        injection ha with ha'; injection hb with hb'
        rw [← ha', ← hb']; grind
      · rw [rentalTaxableIncome_low_formula a ha0 ha400] at ha
        rw [rentalTaxableIncome_high_formula b (by grind)] at hb
        injection ha with ha'; injection hb with hb'
        rw [← ha', ← hb']
        have ha400' : (a : Rat) ≤ 400000 := Rat.intCast_le_intCast.mpr ha400
        have hb400' : (400001 : Rat) ≤ (b : Rat) :=
          Rat.intCast_le_intCast.mpr (by grind : 400001 ≤ b)
        grind
      · grind
      · rw [rentalTaxableIncome_high_formula a (by grind)] at ha
        rw [rentalTaxableIncome_high_formula b (by grind)] at hb
        injection ha with ha'; injection hb with hb'
        rw [← ha', ← hb']; grind
    · exfalso
      simp only [rentalTaxableIncome] at hb
      rw [ite_eq_left (by grind : b < 0)] at hb
      cases hb
  · exfalso
    simp only [rentalTaxableIncome] at ha
    rw [ite_eq_left (by grind : a < 0)] at ha
    cases ha

theorem rentalTaxableIncome_negative_none (incomeFen : Int)
    (hneg : incomeFen < 0) :
    rentalTaxableIncome.expected incomeFen = none := by
  simp only [rentalTaxableIncome]
  rw [ite_eq_left hneg]

/-- 第6条第3款公益慈善捐赠扣除：个人将其所得对教育、扶贫、
济困等公益慈善事业进行捐赠，捐赠额未超过纳税人申报的应纳税
所得额百分之三十的部分，可以从其应纳税所得额中扣除；国务院
规定对公益慈善事业捐赠实行全额税前扣除的，从其规定。全额
扣除确立时扣除额为捐赠额全额，申报应纳税所得额不再参与
判定；全额扣除未定而捐赠额未超过百分之三十上限时，两种情形
扣除额相同，结果恒定；超过上限时结果取决于全额扣除是否
成立，不产生结果。非公益慈善捐赠或者性质未定时本条不适用，
不编码为零扣除。金额为整数分，结果为有理数分的舍入前精确值。 -/
@[legal_model] def donationDeduction :
    LegalModel (FactStatus → FactStatus → Int → Int → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_002", "2019-01-01", (.ordinary 6), "3"⟩,
        "个人将其所得对教育、扶贫、济困等公益慈善事业进行捐赠，捐赠额未超过纳税人申报的应纳税所得额百分之三十的部分，可以从其应纳税所得额中扣除；国务院规定对公益慈善事业捐赠实行全额税前扣除的，从其规定"⟩
     methods := [.literal]
     conclusion := "公益慈善捐赠额未超过纳税人申报的应纳税所得额百分之三十的部分，可以从其应纳税所得额中扣除；国务院规定实行全额税前扣除的，从其规定。"
     scopeNote := "只核第6条第3款可扣除捐赠额的上限与全额扣除例外，输出为可扣除金额而非应纳税额；公益慈善事业范围与全额扣除规定的具体目录属外部事实，不在本模型内。"
     externalFacts := ["捐赠是否对教育、扶贫、济困等公益慈善事业进行",
       "国务院是否规定该公益慈善事业捐赠实行全额税前扣除",
       "捐赠额（整数分）",
       "纳税人申报的应纳税所得额（整数分）"] },
   fun charitable fullDeduction donationFen declaredFen =>
     match charitable with
     | .established =>
       if donationFen < 0 then none
       else match fullDeduction with
       | .established => some (donationFen : Rat)
       | .negated =>
         if declaredFen < 0 then none
         else some (min (donationFen : Rat) (3 / 10 * declaredFen))
       | .undetermined =>
         if declaredFen < 0 then none
         else if (donationFen : Rat) ≤ 3 / 10 * declaredFen then
           some (donationFen : Rat)
         else none
     | _ => none⟩

theorem donationDeduction_capped_formula (donationFen declaredFen : Int)
    (hd : 0 ≤ donationFen) (hdeclared : 0 ≤ declaredFen) :
    donationDeduction.expected .established .negated donationFen
        declaredFen =
      some (min (donationFen : Rat) (3 / 10 * declaredFen)) := by
  simp only [donationDeduction]
  rw [ite_eq_right (by grind), ite_eq_right (by grind)]

theorem donationDeduction_at_cap_boundary :
    donationDeduction.expected .established .negated 30000 100000 =
        some 30000 ∧
      donationDeduction.expected .established .negated 30001 100000 =
        some 30000 ∧
      donationDeduction.expected .established .negated 29999 100000 =
        some 29999 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [donationDeduction] <;>
    rw [ite_eq_right (by grind), ite_eq_right (by grind)] <;> grind

theorem donationDeduction_full_overrides_cap (donationFen declaredFen : Int)
    (hd : 0 ≤ donationFen) :
    donationDeduction.expected .established .established donationFen
        declaredFen = some (donationFen : Rat) := by
  simp only [donationDeduction]
  rw [ite_eq_right (by grind)]

theorem donationDeduction_undetermined_under_cap_determined :
    donationDeduction.expected .established .undetermined 30000
        100000 = some 30000 ∧
      donationDeduction.expected .established .undetermined 30001
        100000 = none := by
  constructor <;> simp only [donationDeduction] <;>
    rw [ite_eq_right (by grind), ite_eq_right (by grind)] <;>
    split <;> grind

theorem donationDeduction_not_charitable_none
    (fullDeduction : FactStatus) (donationFen declaredFen : Int) :
    donationDeduction.expected .negated fullDeduction donationFen
        declaredFen = none ∧
      donationDeduction.expected .undetermined fullDeduction donationFen
        declaredFen = none := ⟨rfl, rfl⟩

theorem donationDeduction_invalid_none :
    donationDeduction.expected .established .negated (-1) 100000 =
        none ∧
      donationDeduction.expected .established .negated 1000 (-1) =
        none ∧
      donationDeduction.expected .established .established 1000 (-1) =
        some 1000 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [donationDeduction] <;>
    split <;> grind

theorem donationDeduction_undetermined_iff
    (donationFen declaredFen : Int) (hd : 0 ≤ donationFen) :
    (donationDeduction.expected .established .undetermined donationFen
        declaredFen = some (donationFen : Rat) ↔
      10 * (donationFen : Rat) ≤ 3 * (declaredFen : Rat)) ∧
    (donationDeduction.expected .established .undetermined donationFen
        declaredFen = none ↔
      ¬ 10 * (donationFen : Rat) ≤ 3 * (declaredFen : Rat)) := by
  have hd' : (0 : Rat) ≤ (donationFen : Rat) := by exact_mod_cast hd
  simp only [donationDeduction]
  rw [ite_eq_right (by grind : ¬ donationFen < 0)]
  by_cases hdeclared : declaredFen < 0
  · rw [ite_eq_left hdeclared]
    have hdeclared' : (declaredFen : Rat) < 0 := by exact_mod_cast hdeclared
    constructor <;> simp <;> grind
  · rw [ite_eq_right hdeclared]
    by_cases hcap : (donationFen : Rat) ≤ 3 / 10 * (declaredFen : Rat)
    · rw [ite_eq_left hcap]
      constructor <;> simp <;> grind
    · rw [ite_eq_right hcap]
      constructor <;> simp <;> grind

theorem donationDeduction_undetermined_declared_200000 :
    donationDeduction.expected .established .undetermined 50000
        200000 = some 50000 ∧
      donationDeduction.expected .established .undetermined 60001
        200000 = none ∧
      donationDeduction.expected .established .established 50000
        (-1) = some 50000 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [donationDeduction] <;>
    split <;> grind

theorem donationDeduction_negative_donation_none
    (fullDeduction : FactStatus) (donationFen declaredFen : Int)
    (hneg : donationFen < 0) :
    donationDeduction.expected .established fullDeduction donationFen
        declaredFen = none := by
  simp only [donationDeduction]
  rw [ite_eq_left hneg]

theorem donationDeduction_negative_declared_none_without_full
    (fullDeduction : FactStatus) (donationFen declaredFen : Int)
    (hfull : fullDeduction ≠ .established)
    (hneg : declaredFen < 0) :
    donationDeduction.expected .established fullDeduction donationFen
        declaredFen = none := by
  cases fullDeduction
  · exact absurd rfl hfull
  · simp only [donationDeduction]
    split <;> rfl
  · simp only [donationDeduction]
    split <;> rfl

/-- 第7条境外所得抵免：居民个人从中国境外取得的所得，可以
从其应纳税额中抵免已在境外缴纳的个人所得税税额，但抵免额
不得超过该纳税人境外所得依照本法规定计算的应纳税额。抵免额
为境外已缴税额与境外所得依照本法计算的应纳税额两者较小者；
境外已缴超过上限的部分不予抵免。非居民个人或者居民身份
未定时本条不适用，不编码为零抵免。金额为整数分。 -/
@[legal_model] def foreignTaxCredit :
    LegalModel (FactStatus → Int → Int → Option Int) :=
  ⟨{ source := ⟨⟨.registered "cn_05_002", "2019-01-01", (.ordinary 7), "1"⟩,
        "居民个人从中国境外取得的所得，可以从其应纳税额中抵免已在境外缴纳的个人所得税税额，但抵免额不得超过该纳税人境外所得依照本法规定计算的应纳税额"⟩
     methods := [.literal]
     conclusion := "居民个人境外所得可以抵免已在境外缴纳的个人所得税税额，但抵免额不得超过该纳税人境外所得依照本法规定计算的应纳税额。"
     scopeNote := "只核第7条抵免额上限，输出为可抵免金额；境外所得依照本法计算的应纳税额须先按本法规定算出后作为外部事实输入，超过上限部分的结转条文未在本条规定，不在本模型内，待法学复核。"
     externalFacts := ["纳税人是否为居民个人",
       "已在境外缴纳的个人所得税税额（整数分）",
       "境外所得依照本法规定计算的应纳税额（整数分）"] },
   fun resident foreignTaxPaidFen domesticTaxOnForeignFen =>
     match resident with
     | .established =>
       if foreignTaxPaidFen < 0 ∨ domesticTaxOnForeignFen < 0 then none
       else some (min foreignTaxPaidFen domesticTaxOnForeignFen)
     | _ => none⟩

theorem foreignTaxCredit_formula (paidFen capFen : Int)
    (hp : 0 ≤ paidFen) (hc : 0 ≤ capFen) :
    foreignTaxCredit.expected .established paidFen capFen =
      some (min paidFen capFen) := by
  simp only [foreignTaxCredit]
  rw [ite_eq_right (by grind)]

theorem foreignTaxCredit_over_cap_not_credited (paidFen capFen : Int)
    (hc : 0 ≤ capFen) (hover : capFen < paidFen) :
    foreignTaxCredit.expected .established paidFen capFen =
        some capFen ∧
      capFen < paidFen := by
  constructor
  · simp only [foreignTaxCredit]
    rw [ite_eq_right (by grind)]
    grind
  · exact hover

theorem foreignTaxCredit_under_and_at_cap :
    foreignTaxCredit.expected .established 9999 10000 = some 9999 ∧
      foreignTaxCredit.expected .established 10000 10000 = some 10000 ∧
      foreignTaxCredit.expected .established 10001 10000 = some 10000 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [foreignTaxCredit] <;>
    rw [ite_eq_right (by grind)] <;> grind

theorem foreignTaxCredit_not_resident_none (paidFen capFen : Int) :
    foreignTaxCredit.expected .negated paidFen capFen = none ∧
      foreignTaxCredit.expected .undetermined paidFen capFen = none :=
  ⟨rfl, rfl⟩

theorem foreignTaxCredit_invalid_none :
    foreignTaxCredit.expected .established (-1) 10000 = none ∧
      foreignTaxCredit.expected .established 10000 (-1) = none := by
  constructor <;> simp only [foreignTaxCredit] <;>
    rw [ite_eq_left (by grind)]

theorem foreignTaxCredit_monotone_paid (a b capFen x y : Int)
    (ha : foreignTaxCredit.expected .established a capFen = some x)
    (hb : foreignTaxCredit.expected .established b capFen = some y)
    (hle : a ≤ b) : x ≤ y := by
  simp only [foreignTaxCredit] at ha hb
  split at ha <;> split at hb <;> simp_all <;> grind

theorem foreignTaxCredit_negative_none (paidFen capFen : Int)
    (hneg : paidFen < 0 ∨ capFen < 0) :
    foreignTaxCredit.expected .established paidFen capFen = none := by
  simp only [foreignTaxCredit]
  rw [ite_eq_left hneg]

/-- 第17条扣缴手续费：对扣缴义务人按照所扣缴的税款，付给
百分之二的手续费。手续费为所扣缴税款的百分之二，输入为
整数分，结果为有理数分的舍入前精确值；非扣缴义务人或者
身份未定时本条不适用，不编码为零手续费；负税款属非法输入。 -/
@[legal_model] def withholdingFee :
    LegalModel (FactStatus → Int → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_002", "2019-01-01", (.ordinary 17), "1"⟩,
        "对扣缴义务人按照所扣缴的税款，付给百分之二的手续费"⟩
     methods := [.literal]
     conclusion := "对扣缴义务人按照所扣缴的税款，付给百分之二的手续费。"
     scopeNote := "只核第17条手续费比例，输出为手续费金额的舍入前精确值；手续费的支付程序与期限条文未在本条规定，不在本模型内。"
     externalFacts := ["受付人是否为扣缴义务人",
       "扣缴义务人所扣缴的税款（整数分）"] },
   fun withholdingAgent withheldFen =>
     match withholdingAgent with
     | .established =>
       if withheldFen < 0 then none
       else some ((withheldFen : Rat) / 50)
     | _ => none⟩

theorem withholdingFee_formula (withheldFen : Int)
    (h0 : 0 ≤ withheldFen) :
    withholdingFee.expected .established withheldFen =
      some ((withheldFen : Rat) / 50) := by
  simp only [withholdingFee]
  rw [ite_eq_right (by grind)]

theorem withholdingFee_concrete :
    withholdingFee.expected .established 5000 = some 100 ∧
      withholdingFee.expected .established 0 = some 0 ∧
      withholdingFee.expected .established 1 = some (1 / 50) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [withholdingFee] <;>
    rw [ite_eq_right (by grind)] <;> grind

theorem withholdingFee_not_agent_none (withheldFen : Int) :
    withholdingFee.expected .negated withheldFen = none ∧
      withholdingFee.expected .undetermined withheldFen = none ∧
      withholdingFee.expected .established (-1) = none := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [withholdingFee]
  rw [ite_eq_left (by grind)]

theorem withholdingFee_lt_withheld (withheldFen : Int) (fee : Rat)
    (hpos : 0 < withheldFen)
    (hfee : withholdingFee.expected .established withheldFen = some fee) :
    fee < withheldFen := by
  simp only [withholdingFee] at hfee
  rw [ite_eq_right (by grind)] at hfee
  injection hfee with hfee'
  rw [← hfee']
  have hpos' : (0 : Rat) < (withheldFen : Rat) := by exact_mod_cast hpos
  grind

theorem withholdingFee_monotone (a b : Int) (x y : Rat)
    (ha : withholdingFee.expected .established a = some x)
    (hb : withholdingFee.expected .established b = some y)
    (hle : a ≤ b) : x ≤ y := by
  have hab : (a : Rat) ≤ (b : Rat) := by exact_mod_cast hle
  simp only [withholdingFee] at ha hb
  split at ha <;> split at hb <;> simp_all <;> grind

theorem withholdingFee_negative_none (withheldFen : Int)
    (hneg : withheldFen < 0) :
    withholdingFee.expected .established withheldFen = none := by
  simp only [withholdingFee]
  rw [ite_eq_left hneg]

end CnLaw.Semantics.Economic.Taxation.ResidenceRentalDonationCredit
