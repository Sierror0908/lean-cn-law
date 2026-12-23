import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国车船税法》第1条、第3条、第6条、第8条、
第9条、第10条第1款 · 纳税人、法定免征、代收代缴、
纳税义务发生时间、按年申报与协助征收管理

2019-04-23 修正施行。原文逐字核对仓库固定镜像的逐条
规范层（CnLawNational.N.Economic.S044），全法共13条。

本专题只核六处：第1条纳税人（境内、附表税目、所有人
或者管理人）；第3条五类法定免征车船；第6条从事机动车
第三者责任强制保险业务的保险机构在收取保险费时代收
车船税并出具代收税款凭证；第8条纳税义务发生时间为
取得车船所有权或者管理权的当月；第9条按年申报缴纳、
具体申报纳税期限由省、自治区、直辖市人民政府规定；
第10条第1款车船登记管理部门、船舶检验机构与扣缴
义务人行业主管部门协助税务机关加强征收管理。

第2条已有既有登记，第4、5、7条与第10条第2款已有
减免权限、纳税地点与车辆手续专题登记，本专题不重证；
第11、12、13条不在本专题内。附表税目与具体适用税额、
减免目录与认定、应代收金额的计算均不在本专题内。

资格类判断一律三态：未定只在可能影响结果时传播，
任一并列分支已成立时析取即成立，任一合取要件被否定
时合取即被否定。第9条省级具体期限是外部配置：以
申报年度内的日序数（1月1日为1）编码该期限的最后一日，
不同省、自治区、直辖市可以规定相同期限，本模型不
假定省份与期限一一对应；配置按地区与申报年度给出，
条文未要求同一地区各年度期限不变，本模型亦不假定
同一地区各申报年度期限相同。
-/

namespace CnLaw.Semantics.Economic.VehicleVesselTax.TaxpayerAndFiling
open CnLaw CnLaw.Organization

/-- 第1条纳税人：在中华人民共和国境内属于附表税目
规定的车辆、船舶的所有人或者管理人，为车船税的
纳税人。所有人与管理人是并列身份，任一成立即可；
境内与附表税目两要件须同时成立。 -/
@[legal_model] def taxpayerStatus :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_044", "2019-04-23", 1, "1"⟩,
        "在中华人民共和国境内属于本法所附《车船税税目税额表》规定的车辆、船舶（以下简称车船）的所有人或者管理人，为车船税的纳税人，应当依照本法缴纳车船税。"⟩
     methods := [.literal]
     conclusion := "境内附表税目车船的所有人或者管理人为车船税纳税人；所有人与管理人任一身份成立即可。"
     scopeNote := "只判定纳税人身份；附表税目范围、具体适用税额与免征减征不在本模型内。不在本条纳税人范围不判断其他法律下的纳税义务。"
     externalFacts := ["车船是否在中华人民共和国境内",
       "车船是否属于本法所附《车船税税目税额表》规定的车辆、船舶",
       "该主体是否为该车船的所有人",
       "该主体是否为该车船的管理人"] },
   fun withinPrc inSchedule owner manager =>
     (withinPrc.and inSchedule).and (owner.or manager)⟩

theorem taxpayerStatus_established_iff (a b c d : FactStatus) :
    taxpayerStatus.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧
        (c = .established ∨ d = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem taxpayerStatus_negated_iff (a b c d : FactStatus) :
    taxpayerStatus.expected a b c d = .negated ↔
      a = .negated ∨ b = .negated ∨
        (c = .negated ∧ d = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem taxpayerStatus_role_alone_suffices :
    taxpayerStatus.expected .established .established
        .established .undetermined = .established ∧
      taxpayerStatus.expected .established .established
        .undetermined .established = .established := by
  exact ⟨rfl, rfl⟩

theorem taxpayerStatus_undetermined_cases :
    taxpayerStatus.expected .established .established
        .undetermined .undetermined = .undetermined ∧
      taxpayerStatus.expected .undetermined .established
        .established .negated = .undetermined ∧
      taxpayerStatus.expected .established .undetermined
        .established .established = .undetermined ∧
      taxpayerStatus.expected .negated .undetermined
        .undetermined .undetermined = .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第3条法定免征：捕捞、养殖渔船，军队、武装警察
部队专用的车船，警用车船，悬挂应急救援专用号牌的
国家综合性消防救援车辆和国家综合性消防救援专用
船舶，依照法律规定应当予以免税的外国驻华使领馆、
国际组织驻华代表机构及其有关人员的车船，五类任一
成立即免征。每项入参均含条文的法定限定语。 -/
@[legal_model] def statutoryExemption :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_044", "2019-04-23", 3, "1"⟩,
        "下列车船免征车船税：（一）捕捞、养殖渔船；（二）军队、武装警察部队专用的车船；（三）警用车船；（四）悬挂应急救援专用号牌的国家综合性消防救援车辆和国家综合性消防救援专用船舶；（五）依照法律规定应当予以免税的外国驻华使领馆、国际组织驻华代表机构及其有关人员的车船。"⟩
     methods := [.literal]
     conclusion := "属于五类法定免征车船任一类的，免征车船税；五类均不属于的，不依本条免征。"
     scopeNote := "只判定第3条法定免征资格；第4、5条减征或者免征的授权与认定不在本模型内，五类均被否定不排除依第4、5条减免。"
     externalFacts := ["是否为捕捞、养殖渔船",
       "是否为军队、武装警察部队专用的车船",
       "是否为警用车船",
       "是否为悬挂应急救援专用号牌的国家综合性消防救援车辆或者国家综合性消防救援专用船舶",
       "是否为依照法律规定应当予以免税的外国驻华使领馆、国际组织驻华代表机构及其有关人员的车船"] },
   fun fishingAquaculture militaryArmedPoliceDedicated policeUse
       fireRescue diplomaticLegallyExempt =>
     (((fishingAquaculture.or militaryArmedPoliceDedicated).or
       policeUse).or fireRescue).or diplomaticLegallyExempt⟩

theorem statutoryExemption_established_iff
    (a b c d e : FactStatus) :
    statutoryExemption.expected a b c d e = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨
        d = .established ∨ e = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem statutoryExemption_negated_iff (a b c d e : FactStatus) :
    statutoryExemption.expected a b c d e = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated ∧
        d = .negated ∧ e = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem statutoryExemption_undetermined_cases :
    statutoryExemption.expected .negated .negated .undetermined
        .negated .negated = .undetermined ∧
      statutoryExemption.expected .undetermined .undetermined
        .established .undetermined .undetermined = .established ∧
      statutoryExemption.expected .undetermined .negated .negated
        .negated .negated = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第6条代收代缴：从事机动车第三者责任强制保险
业务的保险机构为机动车车船税的扣缴义务人，应当在
收取保险费时依法代收车船税，并出具代收税款凭证。
保险机构身份与收取保险费时点两要件同时成立时，
代收并出具凭证的义务在该时点成立。 -/
@[legal_model] def withholdingDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_044", "2019-04-23", 6, "1"⟩,
        "从事机动车第三者责任强制保险业务的保险机构为机动车车船税的扣缴义务人，应当在收取保险费时依法代收车船税，并出具代收税款凭证。"⟩
     methods := [.literal]
     conclusion := "从事机动车第三者责任强制保险业务的保险机构在收取保险费时，应当依法代收车船税并出具代收税款凭证。"
     scopeNote := "只判定代收并出具凭证义务的触发时点；应代收的税额、免征车船的代收金额与凭证形式不在本模型内。非收取保险费时点不触发本条该时点义务，不判断其他时点或其他法律下的义务。"
     externalFacts := ["是否为从事机动车第三者责任强制保险业务的保险机构",
       "是否正处于收取保险费时"] },
   fun compulsoryMotorInsurer collectingPremium =>
     compulsoryMotorInsurer.and collectingPremium⟩

theorem withholdingDuty_established_iff (a b : FactStatus) :
    withholdingDuty.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem withholdingDuty_negated_iff (a b : FactStatus) :
    withholdingDuty.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem withholdingDuty_undetermined_cases :
    withholdingDuty.expected .established .undetermined =
        .undetermined ∧
      withholdingDuty.expected .undetermined .established =
        .undetermined ∧
      withholdingDuty.expected .negated .undetermined = .negated ∧
      withholdingDuty.expected .undetermined .negated = .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第8条纳税义务发生时间：取得车船所有权或者
管理权的当月。入参为取得所有权或者管理权的月份
序号，合法月份1至12原样给出义务发生月，0或大于12
属非法输入，不产生结果。本条只定发生月，不定
当年应纳税额的折算办法。 -/
@[legal_model] def obligationMonth :
    LegalModel (Nat → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_044", "2019-04-23", 8, "1"⟩,
        "车船税纳税义务发生时间为取得车船所有权或者管理权的当月。"⟩
     methods := [.literal]
     conclusion := "纳税义务发生月即取得车船所有权或者管理权的当月。"
     scopeNote := "只给出义务发生月的月份序号；取得所有权与取得管理权发生在不同月份时以何者为准、当年税额如何折算，不在本模型内。月份序号以1月为1、12月为12编码。"
     externalFacts := ["取得车船所有权或者管理权的月份序号（1至12）"] },
   fun acquisitionMonth =>
     if 1 ≤ acquisitionMonth ∧ acquisitionMonth ≤ 12 then
       some acquisitionMonth
     else
       none⟩

theorem obligationMonth_some_iff (m : Nat) :
    obligationMonth.expected m = some m ↔
      1 ≤ m ∧ m ≤ 12 := by
  simp only [obligationMonth]
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

theorem obligationMonth_result_bounds (m r : Nat)
    (h : obligationMonth.expected m = some r) :
    r = m ∧ 1 ≤ r ∧ r ≤ 12 := by
  simp only [obligationMonth] at h
  split at h
  · rename_i hv
    simp only [Option.some.injEq] at h
    exact ⟨h.symm, h ▸ hv.1, h ▸ hv.2⟩
  · simp at h

theorem obligationMonth_invalid_none (m : Nat)
    (h : m = 0 ∨ 12 < m) :
    obligationMonth.expected m = none := by
  simp only [obligationMonth]
  rw [ite_eq_right (by omega)]

theorem obligationMonth_january_december :
    obligationMonth.expected 1 = some 1 ∧
      obligationMonth.expected 12 = some 12 ∧
      obligationMonth.expected 0 = none ∧
      obligationMonth.expected 13 = none := by
  decide

/-- 公历每年至少365天（平年365天、闰年366天）。 -/
@[legal_auxiliary "公历每年天数的下界"]
private theorem daysInYear_ge_365 (y : Nat) :
    365 ≤ CnLaw.TimePeriod.daysInYear y := by
  unfold CnLaw.TimePeriod.daysInYear
  split <;> omega

/-- 第9条按年申报缴纳与省级期限：车船税按年申报缴纳，具体申报纳税期限由省、自治区、直辖市人民政府规定。省级期限是外部配置映射：入参函数按地区与申报年度给出该地区该年度规定的期限最后一日在申报年度内的日序数，条文未要求同一地区各年度期限不变，故配置键含申报年度；未规定或期限日序数超出该年度天数的，不产生结果；结果为申报年度与期限日序数二元组。不同地区可以规定相同期限，同一地区不同年度亦可规定不同期限。 -/
@[legal_model] def annualFilingDeadline :
    LegalModel ((Nat → Nat → Option Nat) → Nat → Nat →
      Option (Nat × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_044", "2019-04-23", 9, "1"⟩,
        "车船税按年申报缴纳。具体申报纳税期限由省、自治区、直辖市人民政府规定。"⟩
     methods := [.literal]
     conclusion := "车船税按年申报缴纳，每一申报年度的期限最后一日由所在省、自治区、直辖市人民政府规定。"
     scopeNote := "省级期限以申报年度内的日序数编码其最后一日（1月1日为1），期限的起止期间、顺延与节假日处理不在本模型内；地区与申报年度到期限的对应由外部配置给出，本模型不假定不同地区期限不同，也不假定同一地区各申报年度期限相同。申报年度以公元年份编码。"
     externalFacts := ["各省、自治区、直辖市人民政府对该申报年度规定的具体申报纳税期限最后一日在申报年度内的日序数（未规定时无值）",
       "车船所在省、自治区、直辖市的标识",
       "申报年度（公元年份）"] },
   fun deadlineOrdinalOf province filingYear =>
     match deadlineOrdinalOf province filingYear with
     | none => none
     | some deadlineOrdinal =>
       if 1 ≤ filingYear ∧ 1 ≤ deadlineOrdinal ∧
           deadlineOrdinal ≤
             CnLaw.TimePeriod.daysInYear filingYear then
         some (filingYear, deadlineOrdinal)
       else
         none⟩

theorem annualFilingDeadline_resolves
    (deadlineOrdinalOf : Nat → Nat → Option Nat) (province year d : Nat)
    (hDeadline : deadlineOrdinalOf province year = some d)
    (hValid : 1 ≤ year ∧ 1 ≤ d ∧
      d ≤ CnLaw.TimePeriod.daysInYear year) :
    annualFilingDeadline.expected deadlineOrdinalOf province year =
      some (year, d) := by
  simp [annualFilingDeadline, hDeadline, hValid]

theorem annualFilingDeadline_missing_none
    (deadlineOrdinalOf : Nat → Nat → Option Nat) (province year : Nat)
    (hDeadline : deadlineOrdinalOf province year = none) :
    annualFilingDeadline.expected deadlineOrdinalOf province year =
      none := by
  simp [annualFilingDeadline, hDeadline]

theorem annualFilingDeadline_invalid_none
    (deadlineOrdinalOf : Nat → Nat → Option Nat) (province year d : Nat)
    (hDeadline : deadlineOrdinalOf province year = some d)
    (hInvalid : year = 0 ∨ d = 0 ∨
      CnLaw.TimePeriod.daysInYear year < d) :
    annualFilingDeadline.expected deadlineOrdinalOf province year =
      none := by
  simp only [annualFilingDeadline, hDeadline]
  rw [ite_eq_right (by omega)]

theorem annualFilingDeadline_result_bounds
    (deadlineOrdinalOf : Nat → Nat → Option Nat) (province year y d : Nat)
    (h : annualFilingDeadline.expected deadlineOrdinalOf province
      year = some (y, d)) :
    y = year ∧ deadlineOrdinalOf province year = some d ∧
      1 ≤ y ∧ 1 ≤ d ∧ d ≤ CnLaw.TimePeriod.daysInYear y := by
  simp only [annualFilingDeadline] at h
  cases hDeadline : deadlineOrdinalOf province year with
  | none => simp [hDeadline] at h
  | some d' =>
    simp only [hDeadline] at h
    split at h
    · rename_i hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, hv.1, hv.2.1, hv.2.2⟩
    · simp at h

theorem annualFilingDeadline_same_deadline_allowed
    (deadlineOrdinalOf : Nat → Nat → Option Nat)
    (provinceA provinceB year d : Nat)
    (hA : deadlineOrdinalOf provinceA year = some d)
    (hB : deadlineOrdinalOf provinceB year = some d)
    (hValid : 1 ≤ year ∧ 1 ≤ d ∧
      d ≤ CnLaw.TimePeriod.daysInYear year) :
    annualFilingDeadline.expected deadlineOrdinalOf provinceA year =
        some (year, d) ∧
      annualFilingDeadline.expected deadlineOrdinalOf provinceB year =
        some (year, d) :=
  ⟨annualFilingDeadline_resolves _ _ _ _ hA hValid,
   annualFilingDeadline_resolves _ _ _ _ hB hValid⟩

theorem annualFilingDeadline_annual_recurrence
    (deadlineOrdinalOf : Nat → Nat → Option Nat)
    (province yearA yearB d : Nat)
    (hDeadlineA : deadlineOrdinalOf province yearA = some d)
    (hDeadlineB : deadlineOrdinalOf province yearB = some d)
    (hYearA : 1 ≤ yearA) (hYearB : 1 ≤ yearB)
    (hd : 1 ≤ d ∧ d ≤ 365) :
    annualFilingDeadline.expected deadlineOrdinalOf province yearA =
        some (yearA, d) ∧
      annualFilingDeadline.expected deadlineOrdinalOf province yearB =
        some (yearB, d) := by
  constructor
  · exact annualFilingDeadline_resolves _ _ _ _ hDeadlineA
      ⟨hYearA, hd.1, by have h := daysInYear_ge_365 yearA; omega⟩
  · exact annualFilingDeadline_resolves _ _ _ _ hDeadlineB
      ⟨hYearB, hd.1, by have h := daysInYear_ge_365 yearB; omega⟩

theorem annualFilingDeadline_years_may_differ
    (province : Nat) :
    annualFilingDeadline.expected
        (fun _ y => if y = 2024 then some 100 else some 200)
        province 2024 = some (2024, 100) ∧
      annualFilingDeadline.expected
        (fun _ y => if y = 2024 then some 100 else some 200)
        province 2025 = some (2025, 200) := by
  exact ⟨annualFilingDeadline_resolves _ _ _ _ rfl (by decide),
    annualFilingDeadline_resolves _ _ _ _ rfl (by decide)⟩

theorem annualFilingDeadline_leap_boundary
    (deadlineOrdinalOf : Nat → Nat → Option Nat) (province : Nat)
    (h2024 : deadlineOrdinalOf province 2024 = some 366)
    (h2023 : deadlineOrdinalOf province 2023 = some 366) :
    annualFilingDeadline.expected deadlineOrdinalOf province 2024 =
        some (2024, 366) ∧
      annualFilingDeadline.expected deadlineOrdinalOf province 2023 =
        none := by
  constructor
  · exact annualFilingDeadline_resolves _ _ _ _ h2024 (by decide)
  · exact annualFilingDeadline_invalid_none _ _ _ _ h2023
      (by decide)

/-- 第10条第1款协助征收管理：公安、交通运输、农业、
渔业等车船登记管理部门、船舶检验机构和车船税扣缴
义务人的行业主管部门，应当在提供车船有关信息等
方面，协助税务机关加强车船税的征收管理。三类主体
任一成立即负本款协助义务；登记管理部门一类含条文
列举的公安、交通运输、农业、渔业等部门。 -/
@[legal_model] def assistanceDuty :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_044", "2019-04-23", 10, "1"⟩,
        "公安、交通运输、农业、渔业等车船登记管理部门、船舶检验机构和车船税扣缴义务人的行业主管部门应当在提供车船有关信息等方面，协助税务机关加强车船税的征收管理。"⟩
     methods := [.literal]
     conclusion := "车船登记管理部门、船舶检验机构与车船税扣缴义务人的行业主管部门，应当在提供车船有关信息等方面协助税务机关加强车船税的征收管理。"
     scopeNote := "只判定本款协助义务的主体范围；协助的具体方式、信息范围与时限不在本模型内。不属于三类主体的，不依本款负协助义务，不判断其他法律下的协助义务。"
     externalFacts := ["是否为公安、交通运输、农业、渔业等车船登记管理部门",
       "是否为船舶检验机构",
       "是否为车船税扣缴义务人的行业主管部门"] },
   fun registrationAuthority vesselInspection
       withholdingIndustryAuthority =>
     (registrationAuthority.or vesselInspection).or
       withholdingIndustryAuthority⟩

theorem assistanceDuty_established_iff (a b c : FactStatus) :
    assistanceDuty.expected a b c = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem assistanceDuty_negated_iff (a b c : FactStatus) :
    assistanceDuty.expected a b c = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem assistanceDuty_undetermined_cases :
    assistanceDuty.expected .negated .undetermined .negated =
        .undetermined ∧
      assistanceDuty.expected .undetermined .undetermined
        .established = .established ∧
      assistanceDuty.expected .undetermined .negated .negated =
        .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.Economic.VehicleVesselTax.TaxpayerAndFiling
