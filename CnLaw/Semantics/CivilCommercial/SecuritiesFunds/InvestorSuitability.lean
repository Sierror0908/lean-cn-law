import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation

/-!
# 证券期货投资者适当性：分类、类别转化与不匹配销售的出口边界

《证券期货投资者适当性管理办法》（证监会令第 130 号，2017-07-01 施行；经证监会令第 177 号、
第 202 号两次修正）第七条至第十三条、第十五条至第二十二条、第三十六条第二款、第三十九条至
第四十一条。本模块证明五组结论：

1. 普通投资者与专业投资者是按第八条数值条件互补划分的，"专业"不看身份就看数字，
   而两套数值口径（法人及其他组织 / 自然人）互不借用；
2. 类别转化是单向不对称的：专业转普通只要书面告知，普通转专业要申请、要评估、还要经营机构
   同意；仅凭第八条第（一）至（三）项身份而不满足第（四）（五）项数值条件的专业投资者不能
   按第十一条第二款选择转普通，但身份与第（四）（五）项数值条件同时满足的重叠输入保留，
   仍可依第（四）（五）项书面告知降级；仅凭身份者也不适用第十一条第三款的转化申请；
3. 自然人"从业资格"这一支只补投资经历、不补资产收入，而第十一条第三款没有这一支，
   所以靠注册会计师、律师身份进来的专业投资者，反而不满足转化申请的年限要件；
4. 第三十六条第二款的名录等级是下限，机构自评低于名录等级会把"必须先警示"看成"可以直接卖"；
5. 第十九条、第二十二条第（一）（三）（五）项把不匹配销售切成"可以卖 / 警示后可以卖 / 禁止"
   不匹配销售区分特定禁止、第十九条完整程序后的法定许可，以及仅未命中特定禁令但尚无许可
   的边界；主动推介与投资者主动要求走不同出口，准入不达标与最低类别投资者没有出口。

版本提示：分类与销售规则在 2016 年公布、2020 年第一次修正（证监会令第 177 号）和
2022 年第二次修正（证监会令第 202 号）文本中相同；罚则模型逐版登记 2020 与 2022 两个文本。
第 202 号令（2022-08-12）修改第一条、第二条第二款、第三十八条至第四十条、第四十一条第（十）项，
其中本模块建模的第三十九、四十、四十一条第（十）项在 2022 年文本中均增加了《期货和衍生品法》
第一百三十五条作为处理依据，罚则覆盖的义务条文清单本身不变。经核对第 202 号令附件 1.1 第 89 页
影像及 2022 年合并文本，第四十条均写“第二十二条第（一）项至第（二）项”，未把疑似的“第二十三条”
印文静默写入模型；如另有文本异文，交法学复核。

金额一律为整数元，经历按完整年计。零 `sorry`、零 `native_decide`、零自定义公理。
-/

namespace CnLaw.Semantics.SecuritiesFunds.InvestorSuitability

open CnLaw

/-! ## 一、门槛常量（单位：元） -/

/-- 第八条第（四）项：法人或者其他组织最近 1 年末净资产不低于 2000 万元。 -/
@[legal_model] def proEntityNetAssets : Nat := 20000000

/-- 第八条第（四）项：最近 1 年末金融资产不低于 1000 万元。 -/
@[legal_model] def proEntityFinAssets : Nat := 10000000

/-- 第八条第（四）（五）项：投资经历 2 年以上。 -/
@[legal_model] def proExperienceYears : Nat := 2

/-- 第八条第（五）项：自然人金融资产不低于 500 万元。 -/
@[legal_model] def proIndividualFinAssets : Nat := 5000000

/-- 第八条第（五）项：自然人最近 3 年个人年均收入不低于 50 万元。 -/
@[legal_model] def proIndividualIncome : Nat := 500000

/-- 第十一条第三款第（一）项：转化申请要求净资产不低于 1000 万元。 -/
@[legal_model] def convEntityNetAssets : Nat := 10000000

/-- 第十一条第三款第（一）项：转化申请要求金融资产不低于 500 万元。 -/
@[legal_model] def convEntityFinAssets : Nat := 5000000

/-- 第十一条第三款：转化申请要求投资经历 1 年以上。 -/
@[legal_model] def convExperienceYears : Nat := 1

/-- 第十一条第三款第（二）项：自然人转化申请要求金融资产不低于 300 万元。 -/
@[legal_model] def convIndividualFinAssets : Nat := 3000000

/-- 第十一条第三款第（二）项：自然人转化申请要求最近 3 年年均收入不低于 30 万元。 -/
@[legal_model] def convIndividualIncome : Nat := 300000

/-! ## 二、身份与可核对事实 -/

/-- 投资者身份。第八条对法人或者其他组织、自然人设不同数值口径。 -/
@[legal_auxiliary "投资者为法人或其他组织或自然人的输入身份编码，具体资格判断由 professional 等模型承担"]
inductive Kind where
  /-- 法人或者其他组织。 -/
  | entity
  /-- 自然人。 -/
  | individual
  deriving DecidableEq, Repr

/-- 第八条第（一）至（三）项：不看数值、按身份直接构成专业投资者的三类主体。 -/
@[legal_auxiliary "第八条第（一）至（三）项身份型专业投资者的输入分类编码，具体资格判断由 professional 承担"]
inductive StatusClass where
  /-- 第（一）项：经金融监管部门批准设立的金融机构、备案或登记的子公司与私募基金管理人。 -/
  | licensedInstitution
  /-- 第（二）项：上述机构面向投资者发行的理财产品。 -/
  | issuedProduct
  /-- 第（三）项：养老基金、社会公益基金、合格境外机构投资者。 -/
  | pensionOrQualifiedForeign
  deriving DecidableEq, Repr

/-- 一名投资者的可核对事实。金额、收入与年限由外部核实，模型不判断其真实性；
第八条第二款对"金融资产"的范围（银行存款、股票、债券、基金份额、资产管理计划、
银行理财产品、信托计划、保险产品、期货及其他衍生产品等）也不在本模块内展开。 -/
@[legal_model] structure Investor where
  /-- 最近 1 年末净资产。 -/
  netAssets : Nat
  /-- 最近 1 年末金融资产。 -/
  finAssets : Nat
  /-- 最近 3 年个人年均收入。 -/
  avg3Income : Nat
  /-- 证券、基金、期货、黄金、外汇等投资经历年数。 -/
  investYears : Nat
  /-- 金融产品设计、投资、风险管理及相关工作经历年数。 -/
  financeWorkYears : Nat
  /-- 第（五）项第 2 目后段：第（一）项机构的高级管理人员、注册会计师、律师。 -/
  seniorOrCertified : Bool
  /-- 第（一）至（三）项的身份情形；`none` 表示不属于这三项。 -/
  status : Option StatusClass
  deriving DecidableEq, Repr

/-! ## 三、第八条与第十条：两类投资者 -/

/-- 第八条第（四）项：三个条件同时满足。 -/
@[legal_model] def entityNumeric (i : Investor) : Bool :=
  decide (proEntityNetAssets ≤ i.netAssets ∧ proEntityFinAssets ≤ i.finAssets ∧
    proExperienceYears ≤ i.investYears)

/-- 第八条第（五）项第 1 目：金融资产或者年均收入，二者取一。 -/
@[legal_model] def individualFinancial (i : Investor) : Bool :=
  decide (proIndividualFinAssets ≤ i.finAssets ∨ proIndividualIncome ≤ i.avg3Income)

/-- 第八条第（五）项第 2 目：投资经历、金融相关工作经历、从业资格三选一。 -/
@[legal_model] def individualExperience (i : Investor) : Bool :=
  decide (proExperienceYears ≤ i.investYears ∨ proExperienceYears ≤ i.financeWorkYears) ||
    i.seniorOrCertified

/-- 第八条第（四）（五）项的数值型专业投资者。 -/
@[legal_model] def numericProfessional (k : Kind) (i : Investor) : Bool :=
  match k with
  | .entity => entityNumeric i
  | .individual => individualFinancial i && individualExperience i

/-- 第八条：符合下列条件之一的是专业投资者。身份型与数值型是"或"的关系。 -/
@[legal_model] def professional (k : Kind) (i : Investor) : Bool :=
  i.status.isSome || numericProfessional k i

/-- 第十条第一款：专业投资者之外的投资者为普通投资者。 -/
@[legal_model] def ordinary (k : Kind) (i : Investor) : Bool := !professional k i

theorem professional_or_ordinary (k : Kind) (i : Investor) :
    professional k i = true ∨ ordinary k i = true := by
  unfold ordinary
  cases professional k i <;> simp

theorem not_both (k : Kind) (i : Investor) :
    ¬ (professional k i = true ∧ ordinary k i = true) := by
  unfold ordinary
  intro h
  cases professional k i <;> simp at h

theorem ordinary_iff (k : Kind) (i : Investor) :
    ordinary k i = true ↔ professional k i = false := by
  unfold ordinary
  cases professional k i <;> simp

/-- 第八条第（一）至（三）项：身份成立即为专业投资者，不看任何数值。 -/
theorem status_professional (k : Kind) (i : Investor) (h : i.status.isSome = true) :
    professional k i = true := by
  unfold professional
  simp [h]

/-- 第八条第（四）项不看收入：同一法人换一个年均收入，判定不变。 -/
theorem entity_income_irrelevant (i : Investor) (x : Nat) :
    numericProfessional .entity { i with avg3Income := x } = numericProfessional .entity i := by
  simp [numericProfessional, entityNumeric]

/-- 第八条第（五）项不看净资产：同一自然人换一个净资产，判定不变。 -/
theorem individual_net_assets_irrelevant (i : Investor) (x : Nat) :
    numericProfessional .individual { i with netAssets := x } =
      numericProfessional .individual i := by
  simp [numericProfessional, individualFinancial, individualExperience]

/-- 第八条第（四）项只认投资经历，金融相关工作经历不能替代。 -/
theorem entity_finance_work_irrelevant (i : Investor) (x : Nat) :
    numericProfessional .entity { i with financeWorkYears := x } = numericProfessional .entity i := by
  simp [numericProfessional, entityNumeric]

/-- 从业资格这一支只在第（五）项，法人口径里没有。 -/
theorem entity_senior_irrelevant (i : Investor) (b : Bool) :
    numericProfessional .entity { i with seniorOrCertified := b } = numericProfessional .entity i := by
  simp [numericProfessional, entityNumeric]

/-- 恰好满足第（四）项三个条件的法人。 -/
@[legal_auxiliary "构造刚好满足第八条第（四）项法人门槛的测试辅助实例"]
def entityAtFloor : Investor :=
  ⟨proEntityNetAssets, proEntityFinAssets, 0, proExperienceYears, 0, false, none⟩

/-- 只看金融资产就够的自然人。 -/
@[legal_auxiliary "构造仅金融资产达标的自然人测试辅助实例"]
def individualByAssets : Investor :=
  ⟨0, proIndividualFinAssets, 0, proExperienceYears, 0, false, none⟩

theorem entity_at_floor : numericProfessional .entity entityAtFloor = true := by decide

/-- "不低于"含本数：净资产少一元就不成立。 -/
theorem entity_net_assets_one_yuan_short :
    numericProfessional .entity { entityAtFloor with netAssets := 19999999 } = false := by decide

theorem entity_fin_assets_one_yuan_short :
    numericProfessional .entity { entityAtFloor with finAssets := 9999999 } = false := by decide

theorem entity_experience_short :
    numericProfessional .entity { entityAtFloor with investYears := 1 } = false := by decide

theorem individual_assets_at_floor :
    numericProfessional .individual individualByAssets = true := by decide

/-- 金融资产差一元、收入差一元、经历够：仍不成立。 -/
theorem individual_one_yuan_short :
    numericProfessional .individual ⟨0, 4999999, 499999, 2, 0, false, none⟩ = false := by
  decide

/-- 净资产五千万、金融资产差一元、收入差一元：口径错，判定就不成立。 -/
theorem individual_net_worth_irrelevant_witness :
    numericProfessional .individual ⟨50000000, 4999999, 499999, 2, 0, false, none⟩ = false := by
  decide

/-- 金融资产五千万、净资产差一元：同样不成立，第（四）项要的是净资产与金融资产同时达标。 -/
theorem entity_fin_assets_irrelevant_witness :
    numericProfessional .entity ⟨19999999, 50000000, 100000000, 2, 50, true, none⟩ = false := by
  decide

theorem individual_income_path :
    numericProfessional .individual ⟨0, 0, 500000, 2, 0, false, none⟩ = true := by decide

theorem individual_neither_path :
    numericProfessional .individual ⟨0, 4999999, 499999, 2, 0, false, none⟩ = false := by
  decide

/-- 财务条件不达标时，年限再长、身份再多也不算。 -/
theorem individual_experience_not_enough_alone :
    numericProfessional .individual ⟨0, 0, 0, 30, 30, true, none⟩ = false := by decide

/-- 第（五）项第 2 目后段：注册会计师、律师经身份认定后可以补上经历这一支。 -/
theorem individual_senior_substitutes_experience :
    numericProfessional .individual ⟨0, 5000000, 0, 0, 0, true, none⟩ = true := by decide

/-- 但替代不了财务条件。 -/
theorem individual_senior_needs_financial :
    numericProfessional .individual ⟨0, 4999999, 0, 0, 0, true, none⟩ = false := by decide

/-- 第（一）项金融机构：数值全为零也仍是专业投资者。 -/
@[legal_auxiliary "构造第八条第（一）项身份型专业投资者的测试辅助实例"]
def licensedPro : Investor := ⟨0, 0, 0, 0, 0, false, some .licensedInstitution⟩

theorem status_ignores_numbers : professional .entity licensedPro = true := by decide

theorem status_only_not_numeric : numericProfessional .entity licensedPro = false := by decide

/-! ## 四、第十一条至第十二条：类别转化的不对称 -/

/-- 第十一条第二款：符合第八条第（四）（五）项的专业投资者可以书面告知转为普通投资者。
判断标准只是第（四）（五）项数值条件是否满足；仅凭第（一）至（三）项身份且不满足数值条件
者不在其中，但身份与数值条件同时满足的重叠输入仍可依第（四）（五）项降级。 -/
@[legal_model] def canDowngrade (k : Kind) (i : Investor) : Bool := numericProfessional k i

/-- 降级资格只取决于第（四）（五）项数值条件，不因身份标记而扩张或剥夺重叠输入。 -/
theorem canDowngrade_iff_numeric (k : Kind) (i : Investor) :
    canDowngrade k i = true ↔ numericProfessional k i = true := Iff.rfl

/-- 第十一条第二款的转化：只有书面告知，条文没有给经营机构同意权。 -/
@[legal_model] def downgraded (k : Kind) (i : Investor) (notice : Bool) : Bool := canDowngrade k i && notice

/-- 第十一条第三款第（一）项：法人或者其他组织的转化申请门槛。 -/
@[legal_model] def conversionEntity (i : Investor) : Bool :=
  decide (convEntityNetAssets ≤ i.netAssets ∧ convEntityFinAssets ≤ i.finAssets ∧
    convExperienceYears ≤ i.investYears)

/-- 第十一条第三款第（二）项：自然人的转化申请门槛。 -/
@[legal_model] def conversionIndividual (i : Investor) : Bool :=
  decide (convIndividualFinAssets ≤ i.finAssets ∨ convIndividualIncome ≤ i.avg3Income) &&
    decide (convExperienceYears ≤ i.investYears ∨ convExperienceYears ≤ i.financeWorkYears)

/-- 第十一条第三款的数值门槛：只判断资产与经历要件是否达标，不含普通投资者身份、申请或同意。 -/
@[legal_model] def conversionApplication (k : Kind) (i : Investor) : Bool :=
  match k with
  | .entity => conversionEntity i
  | .individual => conversionIndividual i

theorem conversionApplication_entity (i : Investor) :
    conversionApplication .entity i = conversionEntity i := rfl

theorem conversionApplication_individual (i : Investor) :
    conversionApplication .individual i = conversionIndividual i := rfl

/-- 类别转化程序状态：升级申请、机构同意与降级书面告知分别记录。 -/
@[legal_model] structure ConversionState where
  /-- 第十二条：普通投资者以书面形式提出申请。 -/
  applied : Bool
  /-- 第十一条第三款：经营机构有权自主决定是否同意其转化。 -/
  approved : Bool
  /-- 第十一条第二款：专业投资者书面告知经营机构选择成为普通投资者。 -/
  notice : Bool
  deriving DecidableEq, Repr

/-- 转化是否完成：普通投资者身份、数值门槛达标、书面申请、机构同意四项同时成立。
`conversionApplication` 只表示数值门槛达标，`ordinary` 只表示普通投资者身份。 -/
@[legal_model] def converted (k : Kind) (i : Investor) (s : ConversionState) : Bool :=
  ordinary k i && conversionApplication k i && s.applied && s.approved

/-- 第八条第（四）项的门槛严于第十一条第三款第（一）项，所以已有的专业资格足以支撑申请。 -/
theorem entity_professional_implies_application (i : Investor)
    (h : numericProfessional .entity i = true) : conversionApplication .entity i = true := by
  rw [conversionApplication_entity]
  unfold numericProfessional entityNumeric at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [proEntityNetAssets, proEntityFinAssets, proExperienceYears] at h1 h2 h3
  unfold conversionEntity convEntityNetAssets convEntityFinAssets convExperienceYears
  simp only [decide_eq_true_eq]
  exact ⟨by omega, by omega, by omega⟩

/-- 自然人的数值型专业资格（按年限走的这一支）也足以支撑转化申请。 -/
theorem individual_professional_years_imply_application (i : Investor)
    (hf : individualFinancial i = true)
    (hy : proExperienceYears ≤ i.investYears ∨ proExperienceYears ≤ i.financeWorkYears) :
    conversionApplication .individual i = true := by
  rw [conversionApplication_individual]
  unfold individualFinancial at hf
  simp only [decide_eq_true_eq] at hf
  unfold proIndividualFinAssets proIndividualIncome at hf
  unfold proExperienceYears at hy
  unfold conversionIndividual convIndividualFinAssets convIndividualIncome convExperienceYears
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  exact ⟨by omega, by omega⟩
/-- 但第十一条第三款没有"从业资格"这一支：靠注册会计师、律师身份进来的专业投资者，
虽符合第八条第（五）项，却不满足转化申请的年限要件。 -/
theorem senior_professional_cannot_apply :
    numericProfessional .individual ⟨0, 5000000, 0, 0, 0, true, none⟩ = true ∧
      conversionApplication .individual ⟨0, 5000000, 0, 0, 0, true, none⟩ = false := by
  decide

/-- 反向不成立：净资产一千万、金融资产五百万、经历一年的法人，可以申请，但还不是专业投资者。 -/
@[legal_auxiliary "构造仅满足转化申请门槛的法人测试辅助实例"]
def convEntityWitness : Investor := ⟨10000000, 5000000, 0, 1, 0, false, none⟩

theorem application_not_professional :
    conversionApplication .entity convEntityWitness = true ∧
      numericProfessional .entity convEntityWitness = false := by decide

theorem conversion_needs_application_and_approval (k : Kind) (i : Investor) (s : ConversionState) :
    converted k i s = true ↔
      ordinary k i = true ∧ conversionApplication k i = true ∧
        s.applied = true ∧ s.approved = true := by
  simp [converted, and_assoc]

theorem no_approval_no_conversion (k : Kind) (i : Investor) (s : ConversionState)
    (h : s.approved = false) : converted k i s = false := by
  simp [converted, h]

/-- 已经是专业投资者的人，即使提交申请并获同意，也不能被算作完成“普通转专业”。 -/
theorem professional_never_converted (k : Kind) (i : Investor) (s : ConversionState)
    (h : ordinary k i = false) : converted k i s = false := by
  simp [converted, h]

theorem professional_with_application_not_converted :
    ordinary .entity entityAtFloor = false ∧
      converted .entity entityAtFloor ⟨true, true, true⟩ = false := by
  decide

/-- 普通投资者 `convEntityWitness` 数值达标、书面申请且获同意，才是完成升级。 -/
theorem ordinary_witness_can_convert :
    ordinary .entity convEntityWitness = true ∧
      conversionApplication .entity convEntityWitness = true ∧
        converted .entity convEntityWitness ⟨true, true, false⟩ = true := by
  decide

/-- 同一名符合第（四）项的法人：告知即降级；原本已是专业投资者，不能再被计为完成升级。
普通投资者 `convEntityWitness` 申请但未获同意不升级，申请且获同意才升级。 -/
theorem conversion_asymmetric :
    downgraded .entity entityAtFloor true = true ∧
      converted .entity entityAtFloor ⟨true, true, true⟩ = false ∧
        converted .entity convEntityWitness ⟨true, false, false⟩ = false ∧
          converted .entity convEntityWitness ⟨true, true, false⟩ = true := by
  decide

/-- 仅凭第（一）项金融机构身份、数值条件不满足者，不能按第十一条第二款选择成为普通投资者。 -/
theorem institutional_cannot_choose_ordinary :
    canDowngrade .entity licensedPro = false := by decide

/-- 重叠输入：既具备金融机构身份又达到第（四）项数值门槛的法人，仍可依第（四）项书面告知降级。 -/
theorem status_and_numeric_can_downgrade :
    canDowngrade .entity { entityAtFloor with status := some .licensedInstitution } = true ∧
      downgraded .entity { entityAtFloor with status := some .licensedInstitution } true = true := by
  decide

/-- 仅凭身份者不满足普通身份前提，不能走第十一条第三款升级申请。 -/
theorem professional_cannot_apply_upgrade : ordinary .entity licensedPro = false := by decide

/-! ## 五、第三十六条第二款：名录等级是下限 -/

/-- 产品或者服务的风险等级。数值越大风险越高，具体档位由自律规则与经营机构确定。 -/
@[legal_auxiliary "风险承受能力与产品风险等级的数值刻度类型别名，具体比较由 exceeds 与 verdict 承担"]
abbrev Level := Nat

/-- 第三十六条第二款末句：经营机构评估的风险等级不得低于名录规定的等级。 -/
@[legal_model] def catalogueFloor (assessed catalog : Level) : Level := max assessed catalog

theorem catalogue_floor_binds (a c : Level) (h : a < c) : catalogueFloor a c = c := by
  simp [catalogueFloor, Nat.max_eq_right (Nat.le_of_lt h)]

/-- 一次销售的可核对状态。 -/
@[legal_model] structure Sale where
  /-- 投资者的风险承受能力等级。 -/
  capacity : Level
  /-- 是否属于第三十六条第二款所指风险承受能力最低类别的投资者。 -/
  lowest : Bool
  /-- 是否普通投资者。 -/
  ordinary : Bool
  /-- 第十四条的投资者准入要求是否满足。 -/
  admitted : Bool
  /-- 是否符合投资者的投资目标。 -/
  objective : Bool
  /-- 产品或者服务的风险等级（已按第三十六条第二款取名录下限）。 -/
  level : Level
  deriving DecidableEq, Repr

/-- 风险等级高于风险承受能力。 -/
@[legal_model] def exceeds (s : Sale) : Bool := decide (s.capacity < s.level)

theorem exceeds_iff (s : Sale) : exceeds s = true ↔ s.capacity < s.level := by
  simp [exceeds]

theorem matched_iff (s : Sale) : exceeds s = false ↔ s.level ≤ s.capacity := by
  simp [exceeds]

/-! ## 六、第十九条与第二十二条：不匹配销售的出口与边界 -/

/-- 销售情形：经营机构主动推介，或者投资者主动要求。 -/
@[legal_auxiliary "将主动推介与投资者主动要求区分为两个销售渠道输入的枚举编码，具体出口由 verdict 承担"]
inductive Channel where
  /-- 经营机构主动推介（第二十二条第（三）（四）项）。 -/
  | recommend
  /-- 投资者主动要求购买（第十九条）。 -/
  | request
  deriving DecidableEq, Repr

/-- 结论四个出口：匹配范围内可售、经第十九条完整程序后可以卖、禁止，以及仅未命中特定禁令但
尚未取得法定许可（不得表述为可直接销售）。 -/
@[legal_auxiliary "不匹配销售核验结果的四值出口编码，具体规则由 verdict 模型承担"]
inductive Verdict where
  | allowed
  | allowedAfterWarning
  | forbidden
  | noSpecificProhibition
  deriving DecidableEq, Repr

/-- 第十九条投资者主动要求的完整程序状态。先行告知先于投资者主动要求，特别书面警示在确认
不属于最低类别之后、投资者坚持购买之前；三者分别记录，不由模型猜测。 -/
@[legal_model] structure RequestProcedure where
  /-- 第十九条先行告知：经营机构已告知投资者不适合购买相关产品或者接受相关服务。 -/
  priorNotice : Bool
  /-- 第十九条特别书面风险警示：就风险高于承受能力作出特别书面风险警示。 -/
  specialWrittenWarning : Bool
  /-- 投资者在特别书面警示后仍坚持购买。 -/
  insisted : Bool
  deriving DecidableEq, Repr

/-- 第二十二条第（一）项的准入要求、第（三）项的主动推介、第（五）项的最低类别，
以及第十九条的完整程序。`p.priorNotice` 是先行告知不适合，`p.specialWrittenWarning` 是
特别书面风险警示，`p.insisted` 是仍坚持购买。风险等级超标时，只有投资者主动要求且三项
程序状态全部满足才走第十九条出口；其余未命中第二十二条特定禁令的情形单列为
`.noSpecificProhibition`，不冒充法定许可。 -/
@[legal_model] def verdict (s : Sale) (c : Channel) (p : RequestProcedure) : Verdict :=
  if !s.admitted then .forbidden
  else if !exceeds s then
    (if (c == .recommend) && s.ordinary && !s.objective then .forbidden else .allowed)
  else if (c == .recommend) && s.ordinary then .forbidden
  else if s.lowest then .forbidden
  else if c == .request then
    if p.priorNotice && p.specialWrittenWarning && p.insisted then .allowedAfterWarning
    else .noSpecificProhibition
  else .noSpecificProhibition

/-- 投资者分类与类别转化综合解释模型：覆盖专业/普通二分、两套数值口径、降级与升级条件及转换结果。
申请、同意与书面告知由调用方按实际状态传入，模型不写死。 -/
@[legal_model] def suitabilityRule :
    LegalModel (Kind → Investor → ConversionState →
      Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  ⟨{ source := ⟨⟨.pending "securities_futures_investor_suitability_measures" "证券期货投资者适当性管理办法",
         "2017-07-01", ArticleId.ordinary 8, "0"⟩,
       "第八条 符合下列条件之一的是专业投资者：\n（一）经有关金融监管部门批准设立的金融机构，包括证券公司、期货公司、基金管理公司及其子公司、商业银行、保险公司、信托公司、财务公司等；经行业协会备案或者登记的证券公司子公司、期货公司子公司、私募基金管理人。\n（二）上述机构面向投资者发行的理财产品，包括但不限于证券公司资产管理产品、基金管理公司及其子公司产品、期货公司资产管理产品、银行理财产品、保险产品、信托产品、经行业协会备案的私募基金。\n（三）社会保障基金、企业年金等养老基金，慈善基金等社会公益基金，合格境外机构投资者（QFII）、人民币合格境外机构投资者（RQFII）。\n（四）同时符合下列条件的法人或者其他组织：1.最近1年末净资产不低于2000万元；2.最近1年末金融资产不低于1000万元；3.具有2年以上证券、基金、期货、黄金、外汇等投资经历。\n（五）同时符合下列条件的自然人：1.金融资产不低于500万元，或者最近3年个人年均收入不低于50万元；2.具有2年以上证券、基金、期货、黄金、外汇等投资经历，或者具有2年以上金融产品设计、投资、风险管理及相关工作经历，或者属于本条第（一）项规定的专业投资者的高级管理人员、获得职业资格认证的从事金融相关业务的注册会计师和律师。\n前款所称金融资产，是指银行存款、股票、债券、基金份额、资产管理计划、银行理财产品、信托计划、保险产品、期货及其他衍生产品等。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "securities_futures_investor_suitability_measures" "证券期货投资者适当性管理办法",
         "2017-07-01", ArticleId.ordinary 10, "0"⟩,
       "第十条 专业投资者之外的投资者为普通投资者。\n经营机构应当按照有效维护投资者合法权益的要求，综合考虑收入来源、资产状况、债务、投资知识和经验、风险偏好、诚信状况等因素，确定普通投资者的风险承受能力，对其进行细化分类和管理。"⟩,
       .relatedProvision, "第十条把专业投资者之外的投资者界定为普通投资者，两类互补。"⟩]
     conclusion := "专业投资者包括第八条第（一）至（三）项身份型与第（四）（五）项数值型，数值口径按法人或其他组织与自然人分别适用；第十条把其余投资者划为普通投资者；类别转化中，仅凭身份而不满足第（四）（五）项数值条件者不可书面告知降级，同时满足第（四）（五）项数值条件的重叠输入可以书面告知降级；普通投资者升格须同时具备普通身份、第十一条第三款数值门槛、书面申请与经营机构同意，原本已是专业投资者的不能计为完成升级。"
     scopeNote := "只核验分类、类别转化及转化申请条件，不展开风险测评问卷、录音录像、适当性匹配意见或处罚幅度。"
     assumptions := ["金额、收入与投资经历年限均由外部核实，经历按完整年计。",
       "第八条身份型专业投资者不看数值；第十一条第二款降级按第（四）（五）项数值条件判断，仅凭身份而不满足数值条件者不适用，身份与数值条件同时满足的重叠输入保留可降级。",
       "第十一条第三款转化申请未列从业资格一支，仅以投资经历或金融相关工作经历年限判断。",
       "申请、机构同意与降级书面告知均为外部传入的实际状态，不把数值达标当作完成转化。"]
     externalFacts := ["投资者身份类型、净资产、金融资产、最近三年年均收入、投资经历年数、金融工作经历年数、是否高管或持证专业人士、是否属于第八条第（一）至（三）项身份，以及类别转化的申请、机构同意与书面告知状态。"] },
   fun k i s => (numericProfessional k i, professional k i, ordinary k i,
     canDowngrade k i, downgraded k i s.notice, conversionApplication k i,
     converted k i s, entityNumeric i, individualFinancial i,
     individualExperience i, conversionEntity i, conversionIndividual i)⟩

/-- 分类与转化综合入口的降级完成态分量等于独立 `downgraded` 函数，且读取书面告知状态。 -/
theorem suitabilityRule_downgraded_component (k : Kind) (i : Investor) (s : ConversionState) :
    (suitabilityRule.expected k i s).2.2.2.2.1 = downgraded k i s.notice := rfl

/-- 综合入口降级完成态对任意输入成立，当且仅当数值条件满足且已书面告知。 -/
theorem suitabilityRule_downgraded_iff (k : Kind) (i : Investor) (s : ConversionState) :
    (suitabilityRule.expected k i s).2.2.2.2.1 = true ↔
      numericProfessional k i = true ∧ s.notice = true := by
  rw [suitabilityRule_downgraded_component]
  simp [downgraded, canDowngrade, Bool.and_eq_true]

/-- 仅达数值条件但没有书面告知时，综合入口不标为已降级；仅身份者同样不能降级。 -/
theorem suitabilityRule_downgrade_requires_notice :
    canDowngrade .entity entityAtFloor = true ∧
      downgraded .entity entityAtFloor false = false ∧
      (suitabilityRule.expected .entity entityAtFloor ⟨false, false, false⟩).2.2.2.2.1 = false ∧
      (suitabilityRule.expected .entity licensedPro ⟨false, false, true⟩).2.2.2.2.1 = false := by
  decide

/-- 不匹配销售与名录下限综合解释模型：覆盖风险比较、名录下限与三个销售出口。 -/
@[legal_model] def saleRule :
    LegalModel (Sale → Channel → RequestProcedure → Verdict × Nat × Bool) :=
  ⟨{ source := ⟨⟨.pending "securities_futures_investor_suitability_measures" "证券期货投资者适当性管理办法",
         "2017-07-01", ArticleId.ordinary 22, "0"⟩,
       "第二十二条 禁止经营机构进行下列销售产品或者提供服务的活动：\n（一）向不符合准入要求的投资者销售产品或者提供服务；\n（二）向投资者就不确定事项提供确定性的判断，或者告知投资者有可能使其误认为具有确定性的意见；\n（三）向普通投资者主动推介风险等级高于其风险承受能力的产品或者服务；\n（四）向普通投资者主动推介不符合其投资目标的产品或者服务；\n（五）向风险承受能力最低类别的投资者销售或者提供风险等级高于其风险承受能力的产品或者服务；\n（六）其他违背适当性要求，损害投资者合法权益的行为。"⟩
     methods := [.literal, .systematic, .purposive]
     supporting := [⟨⟨⟨.pending "securities_futures_investor_suitability_measures" "证券期货投资者适当性管理办法",
         "2017-07-01", ArticleId.ordinary 19, "0"⟩,
       "第十九条 经营机构告知投资者不适合购买相关产品或者接受相关服务后，投资者主动要求购买风险等级高于其风险承受能力的产品或者接受相关服务的，经营机构在确认其不属于风险承受能力最低类别的投资者后，应当就产品或者服务风险高于其承受能力进行特别的书面风险警示，投资者仍坚持购买的，可以向其销售相关产品或者提供相关服务。"⟩,
       .relatedProvision, "第十九条要求先行告知不适合、确认不属于最低类别、特别书面风险警示与仍坚持购买，依次作为投资者主动要求出口的程序前提。"⟩,
       ⟨⟨⟨.pending "securities_futures_investor_suitability_measures" "证券期货投资者适当性管理办法",
         "2017-07-01", ArticleId.ordinary 36, "2"⟩,
       "经营机构评估相关产品或者服务的风险等级不得低于名录规定的风险等级。"⟩,
       .relatedProvision, "第三十六条第二款末句规定名录等级是风险等级评估的下限。"⟩]
     conclusion := "风险等级高于投资者承受能力时，普通投资者被主动推介、属于最低类别投资者或不符合准入要求的销售禁止；仅投资者主动要求、经营机构先行告知不适合、确认不属于最低类别、作出特别书面风险警示且投资者仍坚持购买时，才走第十九条出口；向专业投资者主动推介超标产品或其他未走完第十九条程序的情形只表示未命中第二十二条特定禁令，不表示取得可直接销售的法定许可；名录等级构成评估等级下限。"
     scopeNote := "只核验销售渠道、风险等级匹配、特定禁止与第十九条程序出口，不判断风险测评程序、告知留痕、其他法律义务或处罚幅度。"
     assumptions := ["风险承受能力与产品风险等级均以整数刻度表示，等级越高风险越高。",
       "最低类别投资者的认定由行业协会名录与经营机构确认，模型只接收布尔标记。",
       "第十九条先行告知、特别书面风险警示与坚持购买状态由外部按实际顺序传入，先行告知先于投资者主动要求；缺任一状态不能走 allowedAfterWarning 出口。",
       "不满足第十四条准入要求或属于风险承受能力最低类别的投资者不适用第十九条出口。"]
     externalFacts := ["投资者承受能力等级、是否最低类别、是否普通投资者、准入要求是否满足、投资目标是否匹配、产品风险等级、销售渠道及第十九条先行告知、特别书面警示、坚持购买状态。"] },
   fun s c p => (verdict s c p, catalogueFloor s.level 0, exceeds s)⟩

/-- 综合入口与独立判定入口使用同一 `verdict`。 -/
theorem saleRule_matches_verdict (s : Sale) (c : Channel) (p : RequestProcedure) :
    (saleRule.expected s c p).1 = verdict s c p := rfl

/-- 第二十二条第（一）项没有例外：准入不达标，警示与坚持都不改变结论。 -/
theorem admission_blocks (s : Sale) (c : Channel) (p : RequestProcedure)
    (h : s.admitted = false) : verdict s c p = .forbidden := by
  simp [verdict, h]

/-- 第二十二条第（五）项没有例外：最低类别投资者，风险等级高于承受能力即禁止，
第十九条的特别程序救不回来。 -/
theorem lowest_blocks (s : Sale) (c : Channel) (p : RequestProcedure)
    (hadm : s.admitted = true) (hx : exceeds s = true) (hl : s.lowest = true) :
    verdict s c p = .forbidden := by
  cases hc : c
  · simp [verdict, hadm, hx, hl]
  · simp [verdict, hadm, hx, hl]

/-- 同一人、同一产品：主动推介禁止，即使程序状态齐全也不能走第十九条；投资者主动要求且
先行告知、特别书面警示、仍坚持购买三项齐全时才可走警示后销售出口。 -/
theorem recommend_forbidden_request_saved :
    verdict ⟨2, false, true, true, true, 3⟩ .recommend ⟨true, true, true⟩ = .forbidden ∧
      verdict ⟨2, false, true, true, true, 3⟩ .request ⟨true, true, true⟩ =
        .allowedAfterWarning := by
  decide

/-- 只看第十九条会以为"主动要求就能买"，最低类别是它的例外。 -/
theorem lowest_never_saved :
    verdict ⟨2, true, true, true, true, 3⟩ .request ⟨true, true, true⟩ = .forbidden := by decide

/-- 缺少先行告知不适合，即使有特别书面警示且投资者坚持，也不能走第十九条出口。 -/
theorem request_without_prior_notice :
    verdict ⟨2, false, true, true, true, 3⟩ .request ⟨false, true, true⟩ =
        .noSpecificProhibition ∧
      verdict ⟨2, false, true, true, true, 3⟩ .request ⟨false, true, true⟩ ≠
        .allowedAfterWarning := by
  decide

/-- 主动要求且有先行告知，但没有特别书面风险警示，不能走第十九条出口。 -/
theorem request_without_warning :
    verdict ⟨2, false, true, true, true, 3⟩ .request ⟨true, false, true⟩ =
      .noSpecificProhibition := by decide

/-- 有先行告知与特别警示，但投资者没有坚持购买，同样不能走该出口。 -/
theorem request_without_insistence :
    verdict ⟨2, false, true, true, true, 3⟩ .request ⟨true, true, false⟩ =
      .noSpecificProhibition := by decide

/-- 第十九条完整程序的正例：先行告知、特别警示与坚持购买齐全。 -/
theorem request_full_procedure_allowed :
    verdict ⟨2, false, true, true, true, 3⟩ .request ⟨true, true, true⟩ =
      .allowedAfterWarning := by decide

/-- 准入不达标时，第十九条的门槛条件全部满足也没有出口。 -/
theorem admission_short_witness :
    verdict ⟨2, false, true, false, true, 3⟩ .request ⟨true, true, true⟩ = .forbidden := by decide

/-- 第二十二条第（三）项限的是普通投资者：同一超标产品推介给专业投资者，只是未命中该项
特定禁令，不等于取得可直接销售的法定许可。 -/
theorem professional_recommend_no_specific_prohibition :
    verdict ⟨2, false, false, true, true, 3⟩ .recommend ⟨false, false, false⟩ =
        .noSpecificProhibition ∧
      verdict ⟨2, false, false, true, true, 3⟩ .recommend ⟨false, false, false⟩ ≠ .allowed := by
  decide

/-- 综合销售入口对同一专业推介情形给出同一结论。 -/
theorem professional_recommend_sale_rule_no_specific_prohibition :
    (saleRule.expected ⟨2, false, false, true, true, 3⟩ .recommend
      ⟨false, false, false⟩).1 = .noSpecificProhibition := by
  decide

/-- 第二十二条第（四）项：风险等级匹配但不符合投资目标的主动推介，仍然禁止。 -/
theorem objective_mismatch_forbidden :
    verdict ⟨5, false, true, true, false, 3⟩ .recommend ⟨false, false, false⟩ =
      .forbidden := by decide

/-- 机构自评二级、名录三级：按自评可以直接卖，按名录下限必须先走第十九条。 -/
theorem catalogue_floor_flips_verdict :
    verdict ⟨2, false, true, true, true, 2⟩ .request ⟨true, true, true⟩ = .allowed ∧
      verdict ⟨2, false, true, true, true, catalogueFloor 2 3⟩ .request
        ⟨true, true, true⟩ = .allowedAfterWarning := by
  decide

/-! ## 七、第三十九条至第四十一条：罚则对义务条文的覆盖 -/

/-- 第三十九条点名的条文（第二十二条按项另计）。 -/
@[legal_model] def art39Articles : List Nat := [6, 18, 19, 20, 21, 23, 24, 33]

/-- 第三十九条覆盖的第二十二条款项：第（三）项至第（六）项。 -/
@[legal_model] def art39Art22Items : List Nat := [3, 4, 5, 6]

/-- 第四十条点名的条文。 -/
@[legal_model] def art40Articles : List Nat := [26, 27]

/-- 第四十条覆盖的第二十二条款项：第（一）项至第（二）项。 -/
@[legal_model] def art40Art22Items : List Nat := [1, 2]

/-- 第四十一条第（十）项的兜底清单：第六条、第十八条至第二十四条、第二十六条、第二十七条、第三十三条。 -/
@[legal_model] def art41ResidualArticles : List Nat := [6, 18, 19, 20, 21, 22, 23, 24, 26, 27, 33]

/-- 第四十一条第（一）至（九）项点名的条文。 -/
@[legal_model] def art41ItemisedArticles : List Nat := [10, 11, 12, 13, 15, 16, 17, 25, 29, 30, 32]

/-- 罚则逐版登记使用的两个修正文本版别。 -/
@[legal_auxiliary "罚则清单按证监会令第177号、第202号两个修正文本分别登记"]
inductive PenaltyEdition where
  | v2020
  | v2022
  deriving DecidableEq, Repr

/-- 罚则条文援引的处理依据中的法律、行政法规。 -/
@[legal_auxiliary "罚则条文援引的处理依据编码，仅用于逐版清单比对"]
inductive EnforcementStatute where
  | securitiesLaw
  | securitiesInvestmentFundLaw
  | futuresAndDerivativesLaw
  | securitiesCompanyRegulation
  | futuresTradingRegulation
  deriving DecidableEq, Repr

/-- 一条处理依据：法律或行政法规及其具体条号。 -/
@[legal_model] structure EnforcementBasis where
  statute : EnforcementStatute
  article : Nat
  deriving DecidableEq, Repr

/-- 2020 年第一次修正文本第三十九条的处理依据。 -/
@[legal_model] def art39Bases2020 : List EnforcementBasis :=
  [⟨.securitiesLaw, 198⟩, ⟨.securitiesInvestmentFundLaw, 137⟩,
    ⟨.securitiesCompanyRegulation, 84⟩, ⟨.futuresTradingRegulation, 67⟩]

/-- 2022 年第二次修正文本第三十九条的处理依据。 -/
@[legal_model] def art39Bases2022 : List EnforcementBasis :=
  [⟨.securitiesLaw, 198⟩, ⟨.securitiesInvestmentFundLaw, 137⟩,
    ⟨.futuresAndDerivativesLaw, 135⟩, ⟨.securitiesCompanyRegulation, 84⟩,
    ⟨.futuresTradingRegulation, 67⟩]

/-- 2020 年第一次修正文本第四十条的处理依据。 -/
@[legal_model] def art40Bases2020 : List EnforcementBasis :=
  [⟨.securitiesInvestmentFundLaw, 135⟩, ⟨.securitiesCompanyRegulation, 83⟩,
    ⟨.futuresTradingRegulation, 66⟩]

/-- 2022 年第二次修正文本第四十条的处理依据。 -/
@[legal_model] def art40Bases2022 : List EnforcementBasis :=
  [⟨.securitiesInvestmentFundLaw, 135⟩, ⟨.futuresAndDerivativesLaw, 135⟩,
    ⟨.securitiesCompanyRegulation, 83⟩, ⟨.futuresTradingRegulation, 66⟩]

/-- 2020 年第一次修正文本第四十一条第（十）项“未构成”条款所列处理依据。 -/
@[legal_model] def art41Item10Bases2020 : List EnforcementBasis :=
  [⟨.securitiesLaw, 198⟩, ⟨.securitiesInvestmentFundLaw, 135⟩,
    ⟨.securitiesInvestmentFundLaw, 137⟩, ⟨.securitiesCompanyRegulation, 83⟩,
    ⟨.securitiesCompanyRegulation, 84⟩, ⟨.futuresTradingRegulation, 66⟩,
    ⟨.futuresTradingRegulation, 67⟩]

/-- 2022 年第二次修正文本第四十一条第（十）项“未构成”条款所列处理依据。 -/
@[legal_model] def art41Item10Bases2022 : List EnforcementBasis :=
  [⟨.securitiesLaw, 198⟩, ⟨.securitiesInvestmentFundLaw, 135⟩,
    ⟨.securitiesInvestmentFundLaw, 137⟩, ⟨.futuresAndDerivativesLaw, 135⟩,
    ⟨.securitiesCompanyRegulation, 83⟩, ⟨.securitiesCompanyRegulation, 84⟩,
    ⟨.futuresTradingRegulation, 66⟩, ⟨.futuresTradingRegulation, 67⟩]

/-- 某一版罚则的条文清单与处理依据。 -/
@[legal_model] structure PenaltyCoverage where
  art39Articles : List Nat
  art39Art22Items : List Nat
  art40Articles : List Nat
  art40Art22Items : List Nat
  art41ResidualArticles : List Nat
  art41ItemisedArticles : List Nat
  art39Bases : List EnforcementBasis
  art40Bases : List EnforcementBasis
  art41Item10Bases : List EnforcementBasis
  deriving DecidableEq, Repr

/-- 2020 年第一次修正文本的罚则覆盖。 -/
@[legal_model] def penaltyCoverage2020 : PenaltyCoverage :=
  { art39Articles := art39Articles, art39Art22Items := art39Art22Items,
    art40Articles := art40Articles, art40Art22Items := art40Art22Items,
    art41ResidualArticles := art41ResidualArticles,
    art41ItemisedArticles := art41ItemisedArticles,
    art39Bases := art39Bases2020, art40Bases := art40Bases2020,
    art41Item10Bases := art41Item10Bases2020 }

/-- 2022 年第二次修正文本的罚则覆盖。 -/
@[legal_model] def penaltyCoverage2022 : PenaltyCoverage :=
  { art39Articles := art39Articles, art39Art22Items := art39Art22Items,
    art40Articles := art40Articles, art40Art22Items := art40Art22Items,
    art41ResidualArticles := art41ResidualArticles,
    art41ItemisedArticles := art41ItemisedArticles,
    art39Bases := art39Bases2022, art40Bases := art40Bases2022,
    art41Item10Bases := art41Item10Bases2022 }

/-- 第三十九条至第四十一条罚则条文覆盖与处理依据模型：按 2020、2022 两个修正文本逐版登记。 -/
@[legal_model] def penaltyRule :
    LegalModel (PenaltyEdition → PenaltyCoverage) :=
  ⟨{ source := ⟨⟨.pending "securities_futures_investor_suitability_measures" "证券期货投资者适当性管理办法",
         "2022-08-12", ArticleId.ordinary 39, "0"⟩,
       "第三十九条 违反本办法第六条、第十八条、第十九条、第二十条、第二十一条、第二十二条第（三）项至第（六）项、第二十三条、第二十四条、第三十三条规定的，按照《证券法》第一百九十八条、《证券投资基金法》第一百三十七条、《期货和衍生品法》第一百三十五条、《证券公司监督管理条例》第八十四条、《期货交易管理条例》第六十七条予以处理。"⟩
     methods := [.literal, .systematic, .historical]
     supporting := [
       ⟨⟨⟨.pending "securities_futures_investor_suitability_measures" "证券期货投资者适当性管理办法",
         "2022-08-12", ArticleId.ordinary 40, "0"⟩,
       "第四十条 违反本办法第二十二条第（一）项至第（二）项、第二十六条、第二十七条规定的，按照《证券投资基金法》第一百三十五条、《期货和衍生品法》第一百三十五条、《证券公司监督管理条例》第八十三条、《期货交易管理条例》第六十六条予以处理。"⟩,
       .relatedProvision, "2022 年修正文本第四十条增加《期货和衍生品法》第一百三十五条，仍援引第二十二条第（一）至（二）项。"⟩,
       ⟨⟨⟨.pending "securities_futures_investor_suitability_measures" "证券期货投资者适当性管理办法",
         "2022-08-12", ArticleId.ordinary 41, "0"⟩,
       "第四十一条第（十）项：违反本办法第六条、第十八条至第二十四条、第二十六条、第二十七条、第三十三条规定，未构成《证券法》第一百九十八条，《证券投资基金法》第一百三十五条、第一百三十七条，《期货和衍生品法》第一百三十五条，《证券公司监督管理条例》第八十三条、第八十四条，《期货交易管理条例》第六十六条、第六十七条规定情形的。"⟩,
       .relatedProvision, "2022 年修正文本第四十一条第（十）项增加《期货和衍生品法》第一百三十五条，兜底条文清单不变。"⟩,
       ⟨⟨⟨.pending "securities_futures_investor_suitability_measures" "证券期货投资者适当性管理办法",
         "2020-10-30", ArticleId.ordinary 39, "0"⟩,
       "第三十九条 违反本办法第六条、第十八条、第十九条、第二十条、第二十一条、第二十二条第（三）项至第（六）项、第二十三条、第二十四条、第三十三条规定的，按照《证券法》第一百九十八条、《证券投资基金法》第一百三十七条、《证券公司监督管理条例》第八十四条、《期货交易管理条例》第六十七条予以处理。"⟩,
       .historicalText, "2020 年第一次修正文本第三十九条，处理依据未列《期货和衍生品法》。"⟩,
       ⟨⟨⟨.pending "securities_futures_investor_suitability_measures" "证券期货投资者适当性管理办法",
         "2020-10-30", ArticleId.ordinary 40, "0"⟩,
       "第四十条 违反本办法第二十二条第（一）项至第（二）项、第二十六条、第二十七条规定的，按照《证券投资基金法》第一百三十五条、《证券公司监督管理条例》第八十三条、《期货交易管理条例》第六十六条予以处理。"⟩,
       .historicalText, "2020 年第一次修正文本第四十条，处理依据未列《期货和衍生品法》。"⟩,
       ⟨⟨⟨.pending "securities_futures_investor_suitability_measures" "证券期货投资者适当性管理办法",
         "2020-10-30", ArticleId.ordinary 41, "0"⟩,
       "第四十一条第（十）项：违反本办法第六条、第十八条至第二十四条、第二十六条、第二十七条、第三十三条规定，未构成《证券法》第一百九十八条，《证券投资基金法》第一百三十五条、第一百三十七条，《证券公司监督管理条例》第八十三条、第八十四条，《期货交易管理条例》第六十六条、第六十七条规定情形的。"⟩,
       .historicalText, "2020 年第一次修正文本第四十一条第（十）项，处理依据未列《期货和衍生品法》。"⟩]
     conclusion := "2020 与 2022 两个修正文本的第三十九、四十、四十一条第（十）项覆盖的义务条文和项次相同；2022 年文本在三条的处理依据中均增加《期货和衍生品法》第一百三十五条。第四十条在两个文本中均援引第二十二条第（一）项至第（二）项。"
     scopeNote := "只逐版核对罚则条文覆盖与处理依据，不判断具体处罚幅度、责任主体或程序；如另有印制文本差异，保留原文交法学复核，不静默改字。"
     assumptions := ["2020 版据证监会令第177号修正文本；2022 版据证监会令第202号修改决定及证监会规章库 2022 年修正合并文本。",
       "两版第二十二条均按第（一）（二）项与第（三）至（六）项拆分，第四十一条第（十）项均写“第十八条至第二十四条”。",
       "证监会令第202号附件 1.1 第 89 页影像经核对，第四十条为“第二十二条第（一）项至第（二）项”，未见“第二十三条”印文；该点不作为版本异文写入模型。"]
     externalFacts := ["违规行为对应的义务条文编号、第二十二条具体项次及所适用的修正文本版别。"] },
   fun
     | .v2020 => penaltyCoverage2020
     | .v2022 => penaltyCoverage2022⟩

/-- 第二十二条六个款项分别由第三十九条、第四十条覆盖，没有重叠。 -/
theorem art22_items_split :
    art39Art22Items ++ art40Art22Items = [3, 4, 5, 6, 1, 2] ∧
      art40Art22Items.all (fun n => !art39Art22Items.contains n) = true := by
  unfold art39Art22Items art40Art22Items
  decide

/-- 两个修正文本的罚则覆盖条文清单与第二十二条项次拆分相同。 -/
theorem penalty_articles_same_across_editions :
    (penaltyRule.expected .v2020).art39Articles = (penaltyRule.expected .v2022).art39Articles ∧
      (penaltyRule.expected .v2020).art39Art22Items = (penaltyRule.expected .v2022).art39Art22Items ∧
        (penaltyRule.expected .v2020).art40Articles = (penaltyRule.expected .v2022).art40Articles ∧
          (penaltyRule.expected .v2020).art40Art22Items = (penaltyRule.expected .v2022).art40Art22Items ∧
            (penaltyRule.expected .v2020).art41ResidualArticles = (penaltyRule.expected .v2022).art41ResidualArticles ∧
              (penaltyRule.expected .v2020).art41ItemisedArticles = (penaltyRule.expected .v2022).art41ItemisedArticles := by
  decide

/-- 2022 年文本在第三十九、四十、四十一条第（十）项均增加《期货和衍生品法》第一百三十五条，2020 年文本没有。 -/
theorem penalty_2022_adds_futures_law :
    (⟨.futuresAndDerivativesLaw, 135⟩ ∈ (penaltyRule.expected .v2022).art39Bases) ∧
      (⟨.futuresAndDerivativesLaw, 135⟩ ∉ (penaltyRule.expected .v2020).art39Bases) ∧
        (⟨.futuresAndDerivativesLaw, 135⟩ ∈ (penaltyRule.expected .v2022).art40Bases) ∧
          (⟨.futuresAndDerivativesLaw, 135⟩ ∉ (penaltyRule.expected .v2020).art40Bases) ∧
            (⟨.futuresAndDerivativesLaw, 135⟩ ∈ (penaltyRule.expected .v2022).art41Item10Bases) ∧
              (⟨.futuresAndDerivativesLaw, 135⟩ ∉ (penaltyRule.expected .v2020).art41Item10Bases) := by
  decide

/-- 第四十条在两个修正文本中都援引第二十二条第（一）项至第（二）项。 -/
theorem art40_cross_reference_stable :
    (penaltyRule.expected .v2020).art40Art22Items = [1, 2] ∧
      (penaltyRule.expected .v2022).art40Art22Items = [1, 2] := by
  decide

/-- 2020 年修正文本三条罚则的处理依据法名与条号逐项固定。 -/
theorem penaltyRule_2020_bases_exact :
    (penaltyRule.expected .v2020).art39Bases =
      [⟨.securitiesLaw, 198⟩, ⟨.securitiesInvestmentFundLaw, 137⟩,
        ⟨.securitiesCompanyRegulation, 84⟩, ⟨.futuresTradingRegulation, 67⟩] ∧
    (penaltyRule.expected .v2020).art40Bases =
      [⟨.securitiesInvestmentFundLaw, 135⟩, ⟨.securitiesCompanyRegulation, 83⟩,
        ⟨.futuresTradingRegulation, 66⟩] ∧
    (penaltyRule.expected .v2020).art41Item10Bases =
      [⟨.securitiesLaw, 198⟩, ⟨.securitiesInvestmentFundLaw, 135⟩,
        ⟨.securitiesInvestmentFundLaw, 137⟩, ⟨.securitiesCompanyRegulation, 83⟩,
        ⟨.securitiesCompanyRegulation, 84⟩, ⟨.futuresTradingRegulation, 66⟩,
        ⟨.futuresTradingRegulation, 67⟩] := by
  decide

/-- 2022 年修正文本三条罚则的处理依据法名与条号逐项固定；第 39 条基金法依据固定为第 137 条，不能改成第 135 条。 -/
theorem penaltyRule_2022_bases_exact :
    (penaltyRule.expected .v2022).art39Bases =
      [⟨.securitiesLaw, 198⟩, ⟨.securitiesInvestmentFundLaw, 137⟩,
        ⟨.futuresAndDerivativesLaw, 135⟩, ⟨.securitiesCompanyRegulation, 84⟩,
        ⟨.futuresTradingRegulation, 67⟩] ∧
    (penaltyRule.expected .v2022).art40Bases =
      [⟨.securitiesInvestmentFundLaw, 135⟩, ⟨.futuresAndDerivativesLaw, 135⟩,
        ⟨.securitiesCompanyRegulation, 83⟩, ⟨.futuresTradingRegulation, 66⟩] ∧
    (penaltyRule.expected .v2022).art41Item10Bases =
      [⟨.securitiesLaw, 198⟩, ⟨.securitiesInvestmentFundLaw, 135⟩,
        ⟨.securitiesInvestmentFundLaw, 137⟩, ⟨.futuresAndDerivativesLaw, 135⟩,
        ⟨.securitiesCompanyRegulation, 83⟩, ⟨.securitiesCompanyRegulation, 84⟩,
        ⟨.futuresTradingRegulation, 66⟩, ⟨.futuresTradingRegulation, 67⟩] := by
  decide

/-- 2022 年第 39 条同时保留基金法第 137 条与新增期货和衍生品法第 135 条，两者不能混并。 -/
theorem penaltyRule_2022_art39_keeps_fund_law_137 :
    (penaltyRule.expected .v2022).art39Bases =
      [⟨.securitiesLaw, 198⟩, ⟨.securitiesInvestmentFundLaw, 137⟩,
        ⟨.futuresAndDerivativesLaw, 135⟩, ⟨.securitiesCompanyRegulation, 84⟩,
        ⟨.futuresTradingRegulation, 67⟩] ∧
      (⟨.futuresAndDerivativesLaw, 135⟩ ∈ (penaltyRule.expected .v2022).art39Bases) ∧
      (⟨.securitiesInvestmentFundLaw, 135⟩ ∉ (penaltyRule.expected .v2022).art39Bases) := by
  decide

/-- 第四十一条第（十）项的兜底清单正好等于第三十九条与第四十条点名条文的并集加上第二十二条。 -/
theorem residual_covers_union :
    art41ResidualArticles.all (fun n => (art39Articles ++ art40Articles ++ [22]).contains n) = true ∧
      (art39Articles ++ art40Articles ++ [22]).all
        (fun n => art41ResidualArticles.contains n) = true := by
  unfold art41ResidualArticles art39Articles art40Articles
  decide

/-- 第六条至第三十三条里，没有被任何一档罚则点名的条文只有六条。 -/
theorem articles_without_penalty :
    ([6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
        29, 30, 31, 32, 33].filter fun n =>
        !(art39Articles.contains n) && !(art40Articles.contains n) &&
          !(art41ResidualArticles.contains n) && !(art41ItemisedArticles.contains n)) =
      [7, 8, 9, 14, 28, 31] := by
  unfold art39Articles art40Articles art41ResidualArticles art41ItemisedArticles
  decide

/-! ## 八、边界例 -/

example : numericProfessional .entity entityAtFloor = true := by decide
example : numericProfessional .entity { entityAtFloor with netAssets := 19999999 } = false := by
  decide
example : professional .individual { individualByAssets with status := some .issuedProduct } =
    true := by decide
example : ordinary .individual individualByAssets = false := by decide
example : ordinary .individual ⟨0, 0, 0, 0, 0, false, none⟩ = true := by decide
example : converted .individual ⟨0, 3000000, 0, 1, 0, false, none⟩ ⟨true, true, false⟩ = true := by
  decide
example : converted .individual ⟨0, 2999999, 0, 1, 0, false, none⟩ ⟨true, true, false⟩ = false := by
  decide
example : converted .entity entityAtFloor ⟨true, true, true⟩ = false := by decide
example : converted .entity convEntityWitness ⟨true, true, false⟩ = true := by decide
example : catalogueFloor 4 2 = 4 := by decide
example : verdict ⟨3, false, true, true, true, 3⟩ .recommend ⟨false, false, false⟩ = .allowed := by decide
example : verdict ⟨1, false, false, true, true, 3⟩ .request ⟨true, true, true⟩ = .allowedAfterWarning := by
  decide
example : verdict ⟨2, false, true, true, true, 3⟩ .request ⟨false, true, true⟩ =
    .noSpecificProhibition := by decide
example : verdict ⟨2, false, false, true, true, 3⟩ .recommend ⟨false, false, false⟩ =
    .noSpecificProhibition := by decide

end CnLaw.Semantics.SecuritiesFunds.InvestorSuitability