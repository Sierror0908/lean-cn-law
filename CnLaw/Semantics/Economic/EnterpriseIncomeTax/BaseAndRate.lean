import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国企业所得税法》第4条、第5条、第6条、第7条、
第8条、第22条 · 税率、应纳税所得额与应纳税额

2018-12-29 第二次修正施行。原文逐字核对仓库固定镜像的逐条
规范层（CnLawNational.N.Economic.S040）。

本专题只核六条：第4条两档税率（一般25％、非居民企业取得
第3条第3款所得20％）；第5条应纳税所得额为收入总额减除
不征税收入、免税收入、各项扣除与允许弥补的以前年度亏损后
的余额；第6条收入总额九项列举的合计；第7条不征税收入
三项列举；第8条实际发生、与取得收入有关且合理的支出准予
扣除；第22条应纳税额为应纳税所得额乘以适用税率减除减免
和抵免税额后的余额。第2、3、9、10、18、37、54、55条已有
既有登记，第28条等税收优惠税率不在本专题内，本专题不重证。

金额以人民币元精确有理数计。收入、扣除、亏损弥补与减免
抵免等金额入参为负属非法输入，不产生结果；应纳税所得额与
应纳税额的余额本身可为负（亏损或减免抵免超过乘积），本
专题按条文公式如实给出负余额，不擅自钳制为零，负余额的
征管处理留待法学复核。第4条税率只核本条两档，是否落入
第3条第3款所得未定时不给出税率。
-/

namespace CnLaw.Semantics.Economic.EnterpriseIncomeTax.BaseAndRate
open CnLaw CnLaw.Organization

/-- 第4条税率：非居民企业取得本法第3条第3款规定的所得，
适用税率20％；不属于该情形的，适用第1款一般税率25％；
是否属于该情形未定的，不给出税率。第28条等优惠税率不在
本模型内。 -/
@[legal_model] def article4Rate :
    LegalModel (FactStatus → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_040", "2018-12-29", 4, "2"⟩,
        "非居民企业取得本法第三条第三款规定的所得，适用税率为20％。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_040", "2018-12-29", 4, "1"⟩,
       "企业所得税的税率为25％。"⟩, .relatedProvision,
       "不属于第2款情形时适用第1款一般税率。"⟩]
     conclusion := "属于第3条第3款所得的税率为20％，不属于的为25％，未定的不给出税率。"
     scopeNote := "只核第4条两档税率；第28条等优惠税率与协定税率不在本模型内，所得是否属于第3条第3款由外部核定。"
     externalFacts := ["所得是否属于本法第3条第3款规定的非居民企业所得"] },
   fun article3Para3Income =>
     match article3Para3Income with
     | .established => some (20 / 100)
     | .negated => some (25 / 100)
     | .undetermined => none⟩

theorem article4Rate_established :
    article4Rate.expected .established = some (1 / 5) := by
  simp [article4Rate]; grind

theorem article4Rate_negated :
    article4Rate.expected .negated = some (1 / 4) := by
  simp [article4Rate]; grind

theorem article4Rate_undetermined :
    article4Rate.expected .undetermined = none := rfl

theorem article4Rate_special_below_general :
    ∃ special general, article4Rate.expected .established =
        some special ∧
      article4Rate.expected .negated = some general ∧
      special < general := by
  refine ⟨20 / 100, 25 / 100, rfl, rfl, by grind⟩

/-- 第5条应纳税所得额：每一纳税年度收入总额减除不征税
收入、免税收入、各项扣除以及允许弥补的以前年度亏损后的
余额。五项金额入参任一为负不产生结果；余额可为负。 -/
@[legal_model] def taxableIncome :
    LegalModel (Rat → Rat → Rat → Rat → Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_040", "2018-12-29", 5, "1"⟩,
        "企业每一纳税年度的收入总额，减除不征税收入、免税收入、各项扣除以及允许弥补的以前年度亏损后的余额，为应纳税所得额。"⟩
     methods := [.literal]
     conclusion := "应纳税所得额等于收入总额减除不征税收入、免税收入、各项扣除与允许弥补的以前年度亏损。"
     scopeNote := "各项金额的核定（包括免税收入范围、扣除限额与亏损弥补年限）不在本模型内；余额为负时如实给出，不钳制为零。"
     externalFacts := ["每一纳税年度收入总额（人民币元，精确有理数）",
       "不征税收入、免税收入、各项扣除、允许弥补的以前年度亏损（人民币元，精确有理数）"] },
   fun total nontaxable exempt deductions lossCarryforward =>
     if 0 ≤ total ∧ 0 ≤ nontaxable ∧ 0 ≤ exempt ∧
         0 ≤ deductions ∧ 0 ≤ lossCarryforward then
       some (total - nontaxable - exempt - deductions - lossCarryforward)
     else
       none⟩

theorem taxableIncome_formula (total nontaxable exempt deductions
    lossCarryforward : Rat)
    (h : 0 ≤ total ∧ 0 ≤ nontaxable ∧ 0 ≤ exempt ∧
      0 ≤ deductions ∧ 0 ≤ lossCarryforward) :
    taxableIncome.expected total nontaxable exempt deductions
        lossCarryforward =
      some (total - nontaxable - exempt - deductions -
        lossCarryforward) := by
  simp [taxableIncome, h]

theorem taxableIncome_conservation (total nontaxable exempt
    deductions lossCarryforward result : Rat)
    (h : taxableIncome.expected total nontaxable exempt deductions
      lossCarryforward = some result) :
    result + nontaxable + exempt + deductions + lossCarryforward =
      total := by
  simp only [taxableIncome] at h
  split at h
  · simp only [Option.some.injEq] at h; grind
  · simp at h

theorem taxableIncome_negative_iff (total nontaxable exempt
    deductions lossCarryforward : Rat)
    (h : 0 ≤ total ∧ 0 ≤ nontaxable ∧ 0 ≤ exempt ∧
      0 ≤ deductions ∧ 0 ≤ lossCarryforward) :
    (∃ result, taxableIncome.expected total nontaxable exempt
        deductions lossCarryforward = some result ∧ result < 0) ↔
      total < nontaxable + exempt + deductions + lossCarryforward := by
  rw [taxableIncome_formula _ _ _ _ _ h]
  constructor
  · rintro ⟨result, hr, hneg⟩
    simp only [Option.some.injEq] at hr; grind
  · intro hlt
    exact ⟨_, rfl, by grind⟩

theorem taxableIncome_zero_boundary (total nontaxable exempt
    deductions lossCarryforward : Rat)
    (h : 0 ≤ total ∧ 0 ≤ nontaxable ∧ 0 ≤ exempt ∧
      0 ≤ deductions ∧ 0 ≤ lossCarryforward)
    (heq : total = nontaxable + exempt + deductions +
      lossCarryforward) :
    taxableIncome.expected total nontaxable exempt deductions
        lossCarryforward = some 0 := by
  rw [taxableIncome_formula _ _ _ _ _ h]; grind

theorem taxableIncome_monotonic_in_total (t1 t2 nontaxable exempt
    deductions lossCarryforward : Rat)
    (h1 : 0 ≤ t1 ∧ 0 ≤ nontaxable ∧ 0 ≤ exempt ∧
      0 ≤ deductions ∧ 0 ≤ lossCarryforward)
    (hle : t1 ≤ t2) :
    ∃ r1 r2, taxableIncome.expected t1 nontaxable exempt deductions
        lossCarryforward = some r1 ∧
      taxableIncome.expected t2 nontaxable exempt deductions
        lossCarryforward = some r2 ∧ r1 ≤ r2 := by
  have h2 : 0 ≤ t2 ∧ 0 ≤ nontaxable ∧ 0 ≤ exempt ∧
      0 ≤ deductions ∧ 0 ≤ lossCarryforward := by grind
  rw [taxableIncome_formula _ _ _ _ _ h1,
    taxableIncome_formula _ _ _ _ _ h2]
  exact ⟨_, _, rfl, rfl, by grind⟩

theorem taxableIncome_negative_input_none (total nontaxable exempt
    deductions lossCarryforward : Rat)
    (h : total < 0 ∨ nontaxable < 0 ∨ exempt < 0 ∨
      deductions < 0 ∨ lossCarryforward < 0) :
    taxableIncome.expected total nontaxable exempt deductions
        lossCarryforward = none := by
  simp only [taxableIncome]
  rw [ite_eq_right (by grind)]

/-- 第6条收入总额：以货币形式和非货币形式从各种来源取得
的收入，包括九项列举。九项金额任一为负不产生合计；其他
收入为第九项兜底，列举之外的收入经其他收入归入。 -/
@[legal_model] def incomeTotal :
    LegalModel (Rat → Rat → Rat → Rat → Rat → Rat → Rat → Rat →
      Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_040", "2018-12-29", 6, "1"⟩,
        "企业以货币形式和非货币形式从各种来源取得的收入，为收入总额。包括：（一）销售货物收入；（二）提供劳务收入；（三）转让财产收入；（四）股息、红利等权益性投资收益；（五）利息收入；（六）租金收入；（七）特许权使用费收入；（八）接受捐赠收入；（九）其他收入。"⟩
     methods := [.literal]
     conclusion := "收入总额等于销售货物、提供劳务、转让财产、股息红利等权益性投资收益、利息、租金、特许权使用费、接受捐赠与其他收入九项之和。"
     scopeNote := "每项收入的归类与金额核定（包括非货币形式收入的计价）不在本模型内；九项之外经其他收入归入，不另设第十项。"
     externalFacts := ["九项收入各自的金额（人民币元，精确有理数）"] },
   fun goods services property dividends interest rent royalties
       donations other =>
     if 0 ≤ goods ∧ 0 ≤ services ∧ 0 ≤ property ∧ 0 ≤ dividends ∧
         0 ≤ interest ∧ 0 ≤ rent ∧ 0 ≤ royalties ∧ 0 ≤ donations ∧
         0 ≤ other then
       some (goods + services + property + dividends + interest +
         rent + royalties + donations + other)
     else
       none⟩

theorem incomeTotal_formula (goods services property dividends
    interest rent royalties donations other : Rat)
    (h : 0 ≤ goods ∧ 0 ≤ services ∧ 0 ≤ property ∧ 0 ≤ dividends ∧
      0 ≤ interest ∧ 0 ≤ rent ∧ 0 ≤ royalties ∧ 0 ≤ donations ∧
      0 ≤ other) :
    incomeTotal.expected goods services property dividends interest
        rent royalties donations other =
      some (goods + services + property + dividends + interest +
        rent + royalties + donations + other) := by
  simp [incomeTotal, h]

theorem incomeTotal_each_le_total (goods services property dividends
    interest rent royalties donations other result : Rat)
    (h : incomeTotal.expected goods services property dividends
      interest rent royalties donations other = some result) :
    goods ≤ result ∧ services ≤ result ∧ property ≤ result ∧
      dividends ≤ result ∧ interest ≤ result ∧ rent ≤ result ∧
      royalties ≤ result ∧ donations ≤ result ∧ other ≤ result := by
  simp only [incomeTotal] at h
  split at h
  · rename_i hv
    simp only [Option.some.injEq] at h
    grind
  · simp at h

theorem incomeTotal_zero_iff (goods services property dividends
    interest rent royalties donations other : Rat)
    (h : 0 ≤ goods ∧ 0 ≤ services ∧ 0 ≤ property ∧ 0 ≤ dividends ∧
      0 ≤ interest ∧ 0 ≤ rent ∧ 0 ≤ royalties ∧ 0 ≤ donations ∧
      0 ≤ other) :
    incomeTotal.expected goods services property dividends interest
        rent royalties donations other = some 0 ↔
      goods = 0 ∧ services = 0 ∧ property = 0 ∧ dividends = 0 ∧
        interest = 0 ∧ rent = 0 ∧ royalties = 0 ∧ donations = 0 ∧
        other = 0 := by
  rw [incomeTotal_formula _ _ _ _ _ _ _ _ _ h]
  simp only [Option.some.injEq]
  constructor <;> intro hh <;> grind

theorem incomeTotal_negative_input_none (goods services property
    dividends interest rent royalties donations other : Rat)
    (h : goods < 0 ∨ services < 0 ∨ property < 0 ∨ dividends < 0 ∨
      interest < 0 ∨ rent < 0 ∨ royalties < 0 ∨ donations < 0 ∨
      other < 0) :
    incomeTotal.expected goods services property dividends interest
        rent royalties donations other = none := by
  simp only [incomeTotal]
  rw [ite_eq_right (by grind)]

/-- 第7条不征税收入：财政拨款、依法收取并纳入财政管理的
行政事业性收费和政府性基金、国务院规定的其他不征税收入，
任一成立即为不征税收入；三项均被否定时不是不征税收入；
未定只在可能影响结果时传播。 -/
@[legal_model] def nontaxableIncome :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_040", "2018-12-29", 7, "1"⟩,
        "收入总额中的下列收入为不征税收入：（一）财政拨款；（二）依法收取并纳入财政管理的行政事业性收费、政府性基金；（三）国务院规定的其他不征税收入。"⟩
     methods := [.literal]
     conclusion := "属于财政拨款、依法收取并纳入财政管理的行政事业性收费或政府性基金、国务院规定的其他不征税收入任一项的，为不征税收入。"
     scopeNote := "国务院规定的其他不征税收入的具体范围由外部核定；不征税收入的金额与对应支出处理不在本模型内。"
     externalFacts := ["是否财政拨款",
       "是否依法收取并纳入财政管理的行政事业性收费、政府性基金",
       "是否国务院规定的其他不征税收入"] },
   fun fiscalAppropriation managedFees stateCouncilOther =>
     (fiscalAppropriation.or managedFees).or stateCouncilOther⟩

theorem nontaxableIncome_established_iff (a b c : FactStatus) :
    nontaxableIncome.expected a b c = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem nontaxableIncome_negated_iff (a b c : FactStatus) :
    nontaxableIncome.expected a b c = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem nontaxableIncome_undetermined_cases :
    nontaxableIncome.expected .established .undetermined
        .undetermined = .established ∧
      nontaxableIncome.expected .negated .undetermined .negated =
        .undetermined ∧
      nontaxableIncome.expected .negated .negated .undetermined =
        .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第8条扣除：实际发生的与取得收入有关的、合理的支出，
包括成本、费用、税金、损失和其他支出，准予在计算应纳税
所得额时扣除。实际发生、与取得收入有关、合理三要件须
同时成立；任一被否定时不准予扣除，未定只在可能影响结果
时传播。 -/
@[legal_model] def deductibleExpense :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_040", "2018-12-29", 8, "1"⟩,
        "企业实际发生的与取得收入有关的、合理的支出，包括成本、费用、税金、损失和其他支出，准予在计算应纳税所得额时扣除。"⟩
     methods := [.literal]
     conclusion := "支出实际发生、与取得收入有关且合理的，准予在计算应纳税所得额时扣除。"
     scopeNote := "第9至17条各项扣除的限额与不得扣除情形不在本模型内；合理性的具体标准由外部核定。"
     externalFacts := ["支出是否实际发生", "支出是否与取得收入有关",
       "支出是否合理"] },
   fun actuallyIncurred relatedToIncome reasonable =>
     (actuallyIncurred.and relatedToIncome).and reasonable⟩

theorem deductibleExpense_established_iff (a b c : FactStatus) :
    deductibleExpense.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem deductibleExpense_negated_iff (a b c : FactStatus) :
    deductibleExpense.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem deductibleExpense_undetermined_iff (a b c : FactStatus) :
    deductibleExpense.expected a b c = .undetermined ↔
      (a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated) ∧
        (a = .undetermined ∨ b = .undetermined ∨
          c = .undetermined) := by
  cases a <;> cases b <;> cases c <;> decide

theorem deductibleExpense_negated_cases :
    deductibleExpense.expected .negated .undetermined
        .undetermined = .negated ∧
      deductibleExpense.expected .undetermined .negated
        .undetermined = .negated ∧
      deductibleExpense.expected .undetermined .undetermined
        .negated = .negated ∧
      deductibleExpense.expected .established .undetermined
        .established = .undetermined ∧
      deductibleExpense.expected .established .established
        .undetermined = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 第22条应纳税额：应纳税所得额乘以适用税率，减除依照
税收优惠规定减免和抵免的税额后的余额。适用税率为负或
超过百分之百、减免抵免税额为负属非法输入，不产生结果；
余额可为负，按公式如实给出。 -/
@[legal_model] def taxPayable :
    LegalModel (Rat → Rat → Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_040", "2018-12-29", 22, "1"⟩,
        "企业的应纳税所得额乘以适用税率，减除依照本法关于税收优惠的规定减免和抵免的税额后的余额，为应纳税额。"⟩
     methods := [.literal]
     conclusion := "应纳税额等于应纳税所得额乘以适用税率减除减免和抵免税额。"
     scopeNote := "适用税率的确定（第4条两档及优惠税率）与减免抵免税额的核定不在本模型内；余额为负时如实给出，不钳制为零。"
     externalFacts := ["应纳税所得额（人民币元，精确有理数）",
       "适用税率（精确有理数）",
       "减免和抵免的税额（人民币元，精确有理数）"] },
   fun taxable rate reliefCredit =>
     if 0 ≤ rate ∧ rate ≤ 1 ∧ 0 ≤ reliefCredit then
       some (taxable * rate - reliefCredit)
     else
       none⟩

theorem taxPayable_formula (taxable rate reliefCredit : Rat)
    (h : 0 ≤ rate ∧ rate ≤ 1 ∧ 0 ≤ reliefCredit) :
    taxPayable.expected taxable rate reliefCredit =
      some (taxable * rate - reliefCredit) := by
  simp [taxPayable, h]

theorem taxPayable_general_rate (taxable reliefCredit : Rat)
    (h : 0 ≤ reliefCredit) :
    taxPayable.expected taxable (25 / 100) reliefCredit =
      some (taxable / 4 - reliefCredit) := by
  rw [taxPayable_formula _ _ _ (by grind)]; grind

theorem taxPayable_special_rate (taxable reliefCredit : Rat)
    (h : 0 ≤ reliefCredit) :
    taxPayable.expected taxable (20 / 100) reliefCredit =
      some (taxable / 5 - reliefCredit) := by
  rw [taxPayable_formula _ _ _ (by grind)]; grind

theorem taxPayable_monotonic_in_taxable (t1 t2 rate reliefCredit : Rat)
    (h : 0 ≤ rate ∧ rate ≤ 1 ∧ 0 ≤ reliefCredit) (hle : t1 ≤ t2) :
    ∃ r1 r2, taxPayable.expected t1 rate reliefCredit = some r1 ∧
      taxPayable.expected t2 rate reliefCredit = some r2 ∧ r1 ≤ r2 := by
  rw [taxPayable_formula _ _ _ h, taxPayable_formula _ _ _ h]
  refine ⟨_, _, rfl, rfl, ?_⟩
  have hprod : 0 ≤ (t2 - t1) * rate := Rat.mul_nonneg (by grind) h.1
  grind

theorem taxPayable_relief_exceeds_negative (taxable rate
    reliefCredit : Rat)
    (h : 0 ≤ rate ∧ rate ≤ 1 ∧ 0 ≤ reliefCredit)
    (hlt : taxable * rate < reliefCredit) :
    ∃ result, taxPayable.expected taxable rate reliefCredit =
      some result ∧ result < 0 := by
  rw [taxPayable_formula _ _ _ h]
  exact ⟨_, rfl, by grind⟩

theorem taxPayable_invalid_none (taxable rate reliefCredit : Rat)
    (h : rate < 0 ∨ 1 < rate ∨ reliefCredit < 0) :
    taxPayable.expected taxable rate reliefCredit = none := by
  simp only [taxPayable]
  rw [ite_eq_right (by grind)]

end CnLaw.Semantics.Economic.EnterpriseIncomeTax.BaseAndRate
