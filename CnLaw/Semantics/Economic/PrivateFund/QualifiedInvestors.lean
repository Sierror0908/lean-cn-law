import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation

/-!
# 私募基金合格投资者：三要件、二百人上限与穿透合并

本模块对私募基金合格投资者与人数上限作精确建模，证明六件事：第一百万元只是三要件之一，
不是全部；单位与个人的资产口径不对称，且个人有两条并列路径；"近三年年均收入"不等于
任何单一年度收入；二百人只是契约型基金的口径，合伙型与公司型是五十人；穿透合并计算把
名义人数与实际人数拉开两个数量级；"为单一融资项目设立多只基金"的禁令是拆分的主要拦阻，
而不是计数器。

规范依据（官方公布文本，逐字核对见 `docs/topics/economic/private-fund-qualified-investors.md`）：

1. 《中华人民共和国证券投资基金法》（2015 年修正）第八十七条：非公开募集基金应当向合格
   投资者募集，合格投资者累计不得超过二百人；合格投资者指达到规定资产规模或者收入水平、
   具备相应风险识别能力和风险承担能力、认购金额不低于规定限额的单位和个人；具体标准由
   国务院证券监督管理机构规定；
2. 《私募投资基金监督管理条例》（国务院令第 762 号，2023-09-01 施行）第十八条：向合格
   投资者募集或者转让，单只基金投资者累计不得超过法律规定人数，不得为单一融资项目设立
   多只基金突破人数限制，不得拆分份额或者收益权降低合格投资者标准；
3. 《私募投资基金监督管理暂行办法》（证监会令第 105 号，2014-08-21 施行）第十一条、
   第十二条、第十三条：人数与转让、三要件与两条个人路径、四类视为合格投资者与穿透合并；
4. 《中华人民共和国合伙企业法》（2006 年修订，2007-06-01 施行）第六十一条：有限合伙企业
   由二个以上五十个以下合伙人设立；《中华人民共和国公司法》（2023 年修订，2024-07-01
   施行）第四十二条：有限责任公司由一个以上五十个以下股东出资设立。

金额一律为整数元。零 `sorry`、零 `native_decide`、零自定义公理。
-/

namespace CnLaw.Semantics.PrivateFund

open CnLaw

/-! ## 一、门槛常量（单位：元） -/

/-- 第十二条：投资于单只私募基金的金额不低于一百万元。 -/
@[legal_model] def subscriptionFloor : Nat := 1000000

/-- 第十二条第一项：单位净资产不低于一千万元。 -/
@[legal_model] def entityNetWorthFloor : Nat := 10000000

/-- 第十二条第二项：个人金融资产不低于三百万元。 -/
@[legal_model] def individualFinAssetsFloor : Nat := 3000000

/-- 第十二条第二项：个人最近三年年均收入不低于五十万元。 -/
@[legal_model] def individualIncomeFloor : Nat := 500000

/-- 第八十七条：合格投资者累计不得超过二百人。 -/
@[legal_model] def investorCeiling : Nat := 200

/-! ## 二、投资者与合格性判定 -/

/-- 投资者身份。《暂行办法》对单位与个人设不同口径。 -/
@[legal_auxiliary "投资者为单位或个人的输入身份二分编码，具体法律判断由 statutory 等模型承担"]
inductive Kind where
  | entity
  | individual
  deriving DecidableEq, Repr

/-- 第十三条列举的四类"视为合格投资者"。 -/
@[legal_model, legal_non_action] inductive DeemedKind where
  /-- 第（一）项：社会保障基金、企业年金等养老基金，慈善基金等社会公益基金。 -/
  | pensionOrCharity
  /-- 第（二）项：依法设立并在基金业协会备案的投资计划。 -/
  | filedPlan
  /-- 第（三）项：投资于所管理私募基金的私募基金管理人及其从业人员。 -/
  | managerAndStaff
  /-- 第（四）项：中国证监会规定的其他投资者。 -/
  | otherByCSRC
  deriving DecidableEq, Repr

/-- 第十三条第一款四类视为合格投资者的原文词项与构造子映射。 -/
@[legal_model] def deemedScope : LegalModel (List DeemedKind) :=
  ⟨{ source := ⟨⟨.pending "private_fund_interim_measures" "私募投资基金监督管理暂行办法",
         "2014-08-21", ArticleId.ordinary 13, "0"⟩,
       "第十三条 下列投资者视为合格投资者：\n（一）社会保障基金、企业年金等养老基金，慈善基金等社会公益基金；\n（二）依法设立并在基金业协会备案的投资计划；\n（三）投资于所管理私募基金的私募基金管理人及其从业人员；\n（四）中国证监会规定的其他投资者。\n以合伙企业、契约等非法人形式，通过汇集多数投资者的资金直接或者间接投资于私募基金的，私募基金管理人或者私募基金销售机构应当穿透核查最终投资者是否为合格投资者，并合并计算投资者人数。\n但是，符合本条第（一）、（二）、（四）项规定的投资者投资私募基金的，不再穿透核查最终投资者是否为合格投资者和合并计算投资者人数。"⟩
     methods := [.literal, .systematic]
     conclusion := "第十三条第一款列举四类视为合格投资者的主体。"
     scopeNote := "只映射四类列举投资者，不判断个案是否满足各项实质条件。"
     assumptions := ["第十三条第二款仅豁免第（一）（二）（四）项的穿透核查与合并计算。"]
     externalFacts := ["投资者是否属于所列养老基金、公益基金、备案投资计划、管理人及其从业人员或证监会规定的其他投资者。"] },
   [.pensionOrCharity, .filedPlan, .managerAndStaff, .otherByCSRC]⟩

@[legal_model] def deemedMapping : LegalModel.EnumerationMapping deemedScope :=
  { entries := [("社会保障基金、企业年金等养老基金，慈善基金等社会公益基金", [.pensionOrCharity]),
                ("依法设立并在基金业协会备案的投资计划", [.filedPlan]),
                ("投资于所管理私募基金的私募基金管理人及其从业人员", [.managerAndStaff]),
                ("中国证监会规定的其他投资者", [.otherByCSRC])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 匿名主体标识：同一主体在不同记录中保持相同，财务资料变化不改变身份。 -/
@[legal_auxiliary "匿名主体标识，仅用于区分不同投资者，不承载财务或资格事实"]
abbrev SubjectId := Nat

/-- 一名投资者在单只基金上的身份标识与可核对事实。金额、净资产、金融资产、年均收入都由外部
核实，模型不负责判断它们的真实性（第十六条至第十八条的问卷与承诺程序不在本模块内）。
主体身份与财务事实分开：人数按 `subjectId` 统计，资格只看财务与身份字段。 -/
@[legal_model] structure Investor where
  /-- 匿名主体标识；同一主体不同财务记录共用同一标识。 -/
  subjectId : SubjectId
  /-- 单位还是个人。 -/
  kind : Kind
  /-- 投资于单只私募基金的金额。 -/
  amount : Nat
  /-- 单位净资产。 -/
  netWorth : Nat
  /-- 个人金融资产（不含房产等非金融资产）。 -/
  finAssets : Nat
  /-- 个人最近三年年均收入。 -/
  income3yAvg : Nat
  /-- 是否落入第十三条的列举；落入则"视为"合格投资者。 -/
  deemed : Option DeemedKind
  deriving DecidableEq, Repr

/-- 单位要件：净资产不低于一千万元。 -/
@[legal_model] abbrev entityStandard (i : Investor) : Prop :=
  i.kind = Kind.entity ∧ entityNetWorthFloor ≤ i.netWorth

/-- 个人要件：金融资产不低于三百万元，**或者**最近三年年均收入不低于五十万元。 -/
@[legal_model] abbrev individualStandard (i : Investor) : Prop :=
  i.kind = Kind.individual ∧
    (individualFinAssetsFloor ≤ i.finAssets ∨ individualIncomeFloor ≤ i.income3yAvg)

/-- 第十二条的三要件：认购金额不低于一百万元，**且**满足单位或个人资产口径。 -/
@[legal_model] abbrev statutory (i : Investor) : Prop :=
  subscriptionFloor ≤ i.amount ∧ (entityStandard i ∨ individualStandard i)

/-- 第八十七条的三要件与第十二条的对应：金额、资产或收入两项落到可计算的门槛上，风险识别
与承担能力由第十六条的问卷与书面承诺程序处理，不是数值门槛，故不进入本判定。 -/
theorem statutory_iff_numeric (i : Investor) : statutory i ↔
    subscriptionFloor ≤ i.amount ∧ (entityStandard i ∨ individualStandard i) :=
  Iff.rfl

@[legal_auxiliary "法定三个数值要件的可判定性实例"]
instance statutoryDecidable (i : Investor) : Decidable (statutory i) := by
  unfold statutory entityStandard individualStandard
  infer_instance

/-- 金额要件是必要的：资产再厚，认购金额不够仍不合格。 -/
theorem subscription_necessary (i : Investor) (h : statutory i) : subscriptionFloor ≤ i.amount :=
  h.1

/-- 单位与个人的资产口径互斥，不会同时成立。 -/
theorem standards_exclusive (i : Investor) : ¬ (entityStandard i ∧ individualStandard i) := by
  intro h
  exact Kind.noConfusion (h.1.1.symm.trans h.2.1)

/-- 净资产充足的单位。 -/
@[legal_auxiliary "构造净资产充足单位的测试辅助构造器"]
def richEntity (subjectId : SubjectId) (amount : Nat) : Investor :=
  { subjectId := subjectId, kind := Kind.entity, amount := amount, netWorth := 50000000
    finAssets := 0, income3yAvg := 0, deemed := none }

/-- 给定匿名主体标识、金额、金融资产与年均收入的个人。 -/
@[legal_auxiliary "按主体标识、金额、金融资产与年均收入构造个人投资者的测试辅助构造器"]
def person (subjectId : SubjectId) (amount finAssets income3yAvg : Nat) : Investor :=
  { subjectId := subjectId, kind := Kind.individual, amount := amount, netWorth := 0
    finAssets := finAssets, income3yAvg := income3yAvg, deemed := none }

/-! ## 三、一百万元只是三要件之一 -/

/-- 匿名主体标识不影响资格判定：同一财务事实换一个主体标识，法定合格结果不变。 -/
theorem statutory_ignores_subject_id (i : Investor) (id : SubjectId) :
    statutory { i with subjectId := id } ↔ statutory i :=
  Iff.rfl

/-- 认购九十九万九千九百九十九元：净资产五千万也不合格。 -/
theorem subscription_999999_not_qualified : ¬ statutory (richEntity 1 999999) := by
  decide

/-- 认购一百万元：同一单位合格。 -/
theorem subscription_1000000_qualified : statutory (richEntity 1 1000000) := by
  decide

/-- 一元之差就是合格与不合格的分界。 -/
theorem one_yuan_cliff :
    ¬ statutory (richEntity 1 999999) ∧ statutory (richEntity 1 1000000) := by
  decide

/-- 个人走金融资产路径：三百万元达标。 -/
theorem individual_asset_path : statutory (person 1 1000000 3000000 0) := by
  decide

/-- 金融资产差一元，但年均收入五十万元达标，仍然合格（两条路径是"或"）。 -/
theorem individual_income_path : statutory (person 1 1000000 2999999 500000) := by
  decide

/-- 金融资产与收入都不达标：不合格。 -/
theorem individual_neither_path : ¬ statutory (person 1 1000000 2999999 499999) := by
  decide

/-- 金融资产一千万元，但只认购九十九万元：不合格。 -/
theorem individual_amount_short : ¬ statutory (person 1 999999 10000000 1000000) := by
  decide

/-- 名下房产五千万不计入金融资产：个人口径看金融资产，不看净资产。 -/
theorem individual_net_worth_irrelevant :
    ¬ statutory { subjectId := 1, kind := Kind.individual, amount := 1000000, netWorth := 50000000
                  finAssets := 2999999, income3yAvg := 499999, deemed := none } := by
  decide

/-- 金融资产五千万但净资产差一元：单位口径只看净资产。 -/
theorem entity_fin_assets_irrelevant :
    ¬ statutory { subjectId := 1, kind := Kind.entity, amount := 1000000, netWorth := 9999999
                  finAssets := 50000000, income3yAvg := 0, deemed := none } := by
  decide

/-! ## 四、"近三年年均"不是任何单一年度 -/

/-- 三年收入分别八十万、二十万、二十万，年均四十万元。 -/
@[legal_auxiliary "三年收入算术平均的技术计算辅助函数"]
def avg3 (a b c : Nat) : Nat := (a + b + c) / 3

@[legal_auxiliary "纯算术等式，不单独构成法律判断"]
theorem avg3_lumpy : avg3 800000 200000 200000 = 400000 := by
  decide

/-- 有一年收入八十万元（超过五十万），但三年年均只有四十万元：不合格。 -/
theorem single_year_high_not_enough :
    ¬ statutory (person 1 1000000 0 (avg3 800000 200000 200000)) := by
  decide

/-- 三年收入六十万、五十万、四十万，年均恰好五十万元：合格。 -/
theorem avg3_even_ok : statutory (person 1 1000000 0 (avg3 600000 500000 400000)) := by
  decide

/-! ## 五、二百人是单只基金口径 -/

/-- 人数上限：不超过二百人。 -/
@[legal_model] abbrev withinCeiling (n : Nat) : Prop := n ≤ investorCeiling

theorem ceiling_iff (n : Nat) : withinCeiling n ↔ n ≤ 200 :=
  Iff.rfl

/-- 二百人合规。 -/
theorem ceiling_200_ok : withinCeiling 200 := by
  decide

/-- 二百零一人超限。 -/
theorem ceiling_201_not : ¬ withinCeiling 201 := by
  decide

/-- 第十三条只解决"资格"，不解决"人数"：全体视为合格投资者，二百零一人仍超限。 -/
theorem deemed_not_exempt_from_ceiling : ¬ withinCeiling 201 := by
  decide

/-! ## 六、二百人不是所有组织形式的上限 -/

/-- 私募基金的组织形式。 -/
@[legal_auxiliary "按契约型、有限合伙型、有限责任公司型选择适用人数上限的输入编码，具体人数判断由 ceilingFor 承担"]
inductive FundForm where
  /-- 契约型：适用《证券投资基金法》第八十七条。 -/
  | contractual
  /-- 有限合伙型：适用《合伙企业法》第六十一条。 -/
  | limitedPartnership
  /-- 有限责任公司型：适用《公司法》第四十二条。 -/
  | limitedLiabilityCompany
  deriving DecidableEq, Repr

/-- 第十一条所谓"法律规定的特定数量"随组织形式变化：契约型二百人，有限合伙与有限责任公司
都是五十人。 -/
@[legal_model] def ceilingFor : FundForm → Nat
  | FundForm.contractual => 200
  | FundForm.limitedPartnership => 50
  | FundForm.limitedLiabilityCompany => 50

/-- 按组织形式适用的人数上限。 -/
@[legal_model] abbrev withinForm (f : FundForm) (n : Nat) : Prop := n ≤ ceilingFor f

theorem contractual_ceiling : ceilingFor FundForm.contractual = 200 := rfl

theorem partnership_ceiling : ceilingFor FundForm.limitedPartnership = 50 := rfl

theorem company_ceiling : ceilingFor FundForm.limitedLiabilityCompany = 50 := rfl

/-- 同一百名投资者：契约型合规，有限合伙型超限。人数上限取决于组织形式，不是"一律二百"。 -/
theorem form_changes_verdict :
    withinForm FundForm.contractual 100 ∧
      ¬ withinForm FundForm.limitedPartnership 100 := by
  decide

/-- 二百人的口径只对契约型成立。 -/
theorem ceiling_is_form_relative :
    ceilingFor FundForm.contractual ≠ ceilingFor FundForm.limitedPartnership := by
  decide

/-! ## 七、穿透核查与合并计算的人数差 -/

/-- 一个非法人载体汇集 `m` 名最终投资者。穿透核查并合并计算时人数按 `m` 计，不穿透时按一名
投资者计（第十三条第二款）。 -/
@[legal_model] def pooledCount (m : Nat) (penetrate : Bool) : Nat :=
  if penetrate then m else 1

theorem pooled_fifty : pooledCount 50 true = 50 := by
  decide

theorem pooled_one : pooledCount 50 false = 1 := by
  decide

/-- 只要载体里不止一人，不穿透就必然少算。 -/
theorem non_penetration_hides (m : Nat) (h : 1 < m) :
    pooledCount m false < pooledCount m true := by
  unfold pooledCount
  simp
  exact h

/-- 二百个各汇集五十人的载体：名义上一只基金只算二百名投资者，穿透合并后是一万人。 -/
theorem penetration_capacity : ¬ withinCeiling (investorCeiling * 50) := by
  decide

/-- 同一融资项目下设 `fundCount` 只基金、每只二百人时的合计人数。 -/
@[legal_auxiliary "计算多只基金合计人数的算术辅助函数"]
def splitTotal (fundCount perFund : Nat) : Nat := fundCount * perFund

@[legal_auxiliary "纯算术等式，不单独构成法律判断"]
theorem split_two_funds : splitTotal 2 200 = 400 := by
  decide

/-- 每只基金各自合规，合计必然越线：计数规则本身管不住拆分。 -/
theorem split_breaks_ceiling (n : Nat) (h : 2 ≤ n) : ¬ withinCeiling (splitTotal n 200) := by
  unfold splitTotal withinCeiling investorCeiling
  omega

/-- 同一组事实的两种结论：单只二百人合规，两只基金合计四百人超限。第十八条第二款正是为此
设禁令，而不是靠计数器。 -/
theorem per_fund_ok_total_bad :
    withinCeiling 200 ∧ ¬ withinCeiling (splitTotal 2 200) := by
  decide

/-- 把一百万元份额均分十份后的每份金额。 -/
@[legal_auxiliary "计算份额均分数的算术辅助函数"]
def splitShare (total parts : Nat) : Nat := total / parts

@[legal_auxiliary "纯算术等式，不单独构成法律判断"]
theorem split_ten : splitShare 1000000 10 = 100000 := by
  decide

/-- 拆份额救不了资格：金融资产五千万的人，只买十万元一份，仍不合格（第十八条第三款）。 -/
theorem split_share_below_floor : ¬ statutory (person 1 (splitShare 1000000 10) 50000000 0) := by
  decide

/-- 新增受让人名单按匿名主体标识去重后的计数：同一主体重复出现或资料变化只计一人。 -/
@[legal_auxiliary "对受让人名单按匿名主体标识去重计数的辅助函数"]
def uniqueCount : List Investor → Nat
  | [] => 0
  | b :: rest =>
      (if rest.any (fun c => c.subjectId == b.subjectId) then 0 else 1) + uniqueCount rest

/-- 转让后人数：转让人完整退出（减一），再加上按匿名主体标识去重后的新增受让人人数。 -/
@[legal_auxiliary "计算转让后投资者人数的算术辅助函数，转让人完整退出且新增受让人按主体标识去重"]
def transferCount (n : Nat) (buyers : List Investor) : Nat :=
  n - 1 + uniqueCount buyers

/-- 转让须有真实双方：至少一名原投资者（转让人）和至少一名受让人。 -/
@[legal_auxiliary "表述转让双方存在性的辅助谓词"]
abbrev transferPartiesPresent (n : Nat) (buyers : List Investor) : Prop :=
  1 ≤ n ∧ 0 < buyers.length

/-- 按给定受让人资格布尔谓词核验转让：双方存在、逐名受让人合格、转让后人数符合组织形式上限。 -/
@[legal_auxiliary "按传入资格谓词统一核验转让条件的参数化辅助函数"]
abbrev transferOKWith (eligible : Investor → Bool) (form : FundForm)
    (n : Nat) (buyers : List Investor) : Prop :=
  transferPartiesPresent n buyers ∧
    buyers.all eligible = true ∧
    withinForm form (transferCount n buyers)

/-- 第十一条第二款的转让条件（法定合格口径）：受让人须逐名为法定合格投资者，且转让人完整退出、
新增受让人去重后的人数符合组织形式对应的上限。 -/
@[legal_model] abbrev transferOK (form : FundForm) (n : Nat) (buyers : List Investor) : Prop :=
  transferOKWith (fun b => decide (statutory b)) form n buyers

/-- 无转让人：原投资者人数为零，转让不成立（不靠截断减法把空输入算成合规）。 -/
theorem transfer_no_transferor_rejected (form : FundForm) (buyers : List Investor) :
    ¬ transferOK form 0 buyers := by
  intro h
  have hpos : 1 ≤ 0 := h.1.1
  omega

/-- 无受让人：受让人名单为空，转让不成立。 -/
theorem transfer_no_transferee_rejected (form : FundForm) (n : Nat) :
    ¬ transferOK form n [] := by
  intro h
  have hlen : 0 < ([] : List Investor).length := h.1.2
  simp at hlen

/-- 一名持有人退出、另一名去重后仅计一人的受让人进入，人数不变。 -/
theorem transfer_one_keeps_count (n : Nat) (h : 1 ≤ n) (b : Investor) :
    transferCount n [b] = n := by
  unfold transferCount uniqueCount
  simp
  exact Nat.sub_add_cancel h

/-- 同一受让人重复列入名单时去重，只计一人。 -/
theorem transfer_duplicate_buyer_count (n : Nat) (h : 1 ≤ n) (b : Investor) :
    transferCount n [b, b] = n := by
  unfold transferCount uniqueCount
  simp
  exact Nat.sub_add_cancel h

/-- 主体标识相同而财务资料变化，仍按同一主体只计一人。 -/
theorem transfer_same_subject_changed_facts_count_once :
    uniqueCount [person 1 1000000 3000000 0, person 1 1100000 5000000 0] = 1 ∧
      transferCount 50 [person 1 1000000 3000000 0, person 1 1100000 5000000 0] = 50 := by
  decide

/-- 两名不同主体即使认购额、金融资产和收入完全相同，也按两人计数。 -/
theorem distinct_subjects_same_financials_count_two :
    uniqueCount [person 1 1000000 3000000 0, person 2 1000000 3000000 0] = 2 ∧
      transferCount 50 [person 1 1000000 3000000 0, person 2 1000000 3000000 0] = 51 := by
  decide

/-- 合伙型基金满五十人时，一名退出、两名不同但财务资料完全相同的合格受让人加入，
按两人计数后变五十一人，转让不成立。 -/
theorem transfer_partnership_two_at_cap_not_ok :
    ¬ transferOK .limitedPartnership 50
      [person 1 1000000 3000000 0, person 2 1000000 3000000 0] := by
  decide

/-- 两名不同主体财务资料完全相同的情形在上限二百人的契约型基金上则成立。 -/
theorem transfer_distinct_same_financials_contractual_ok :
    transferOK .contractual 50
      [person 1 1000000 3000000 0, person 2 1000000 3000000 0] := by
  decide

/-- 相同人数与受让人放在上限二百人的契约型基金上则成立。 -/
theorem transfer_contractual_two_at_cap_ok :
    transferOK .contractual 50
      [person 1 1000000 3000000 0, person 2 1100000 3000000 0] := by
  decide

/-- 两名不同主体中第一名合格、第二名不合格：即便人数未超限，转让也拒绝。 -/
theorem transfer_second_buyer_unqualified_rejected :
    ¬ transferOK .contractual 50
      [person 1 1000000 3000000 0, person 2 500000 5000000 0] := by
  decide

/-- 同一名受让人重复出现按主体标识只计一人，五十人合伙型基金一对一转让仍合规。 -/
theorem transfer_duplicate_buyer_at_partnership_cap_ok :
    transferOK .limitedPartnership 50
      [person 1 1000000 3000000 0, person 1 1000000 3000000 0] := by
  decide

/-- 同一主体资料变化仍只计一人，满员合伙型基金一对一转让仍合规。 -/
theorem transfer_same_subject_changed_facts_partnership_ok :
    transferOK .limitedPartnership 50
      [person 1 1000000 3000000 0, person 1 1100000 5000000 0] := by
  decide

/-- 同一主体重复出现时，每条记录仍逐条核验资格；其中一条不合格即拒绝。 -/
theorem transfer_duplicate_subject_unqualified_record_rejected :
    ¬ transferOK .contractual 50
      [person 1 1000000 3000000 0, person 1 500000 5000000 0] := by
  decide

/-- 合格的受让人、契约型基金一对一转让：成立。 -/
theorem transfer_ok_example :
    transferOK .contractual 200 [person 1 1000000 3000000 0] := by
  decide

/-- 受让人只认购五十万元：即使人数不变，转让也不成立。 -/
theorem transfer_below_floor_not_ok :
    ¬ transferOK .contractual 200 [person 1 500000 5000000 0] := by
  decide

/-! ## 八、视为合格投资者的两处解释空间 -/

/-- 落入第十三条列举的投资者。 -/
@[legal_auxiliary "按主体标识构造第十三条列举投资者的测试辅助构造器"]
def deemedInvestor (subjectId : SubjectId) (k : DeemedKind) (amount : Nat) : Investor :=
  { subjectId := subjectId, kind := Kind.entity, amount := amount, netWorth := 0
    finAssets := 0, income3yAvg := 0, deemed := some k }

/-- 第十三条第二款明文豁免穿透核查与合并计算人数的三类。 -/
@[legal_model] def penetrationExempt (k : DeemedKind) : Bool :=
  match k with
  | DeemedKind.pensionOrCharity => true
  | DeemedKind.filedPlan => true
  | DeemedKind.otherByCSRC => true
  | DeemedKind.managerAndStaff => false

theorem exempt_three :
    penetrationExempt DeemedKind.pensionOrCharity = true ∧
      penetrationExempt DeemedKind.filedPlan = true ∧
        penetrationExempt DeemedKind.otherByCSRC = true := by
  decide

/-- 第（三）项不在豁免列举内，这是第一款与第二款的接口处。 -/
theorem manager_staff_not_exempt : penetrationExempt DeemedKind.managerAndStaff = false := by
  decide

/-- 读法 A：视为合格投资者免掉资产与收入要件，但"认购金额不低于规定限额"仍要满足。 -/
@[legal_model] abbrev qualifiedA (i : Investor) : Prop :=
  match i.deemed with
  | some _ => subscriptionFloor ≤ i.amount
  | none => statutory i

/-- 读法 B：视为合格投资者整体视为合格，金额要件一并免除。 -/
@[legal_model] abbrev qualifiedB (i : Investor) : Prop :=
  match i.deemed with
  | some _ => True
  | none => statutory i

private theorem match_qualifiedA (d : Option DeemedKind) (i : Investor) (h : statutory i) :
    (match d with
      | some _ => subscriptionFloor ≤ i.amount
      | none => statutory i) := by
  cases d with
  | none => exact h
  | some _ => exact h.1

/-- 读法 A 比第十二条宽：法定合格必然读法 A 合格。 -/
theorem statutory_imp_qualifiedA (i : Investor) (h : statutory i) : qualifiedA i :=
  match_qualifiedA i.deemed i h

private theorem match_imp_qualifiedB (d : Option DeemedKind) (i : Investor) :
    (match d with
      | some _ => subscriptionFloor ≤ i.amount
      | none => statutory i) →
    (match d with
      | some _ => True
      | none => statutory i) := by
  cases d with
  | none => intro h; exact h
  | some _ => intro _; trivial

/-- 读法 B 比读法 A 宽。 -/
theorem qualifiedA_imp_qualifiedB (i : Investor) (h : qualifiedA i) :
    qualifiedB i := by
  show (match i.deemed with
    | some _ => True
    | none => statutory i)
  exact match_imp_qualifiedB i.deemed i h

@[legal_auxiliary "读法 A 的可判定性实例"]
instance qualifiedADecidable (i : Investor) : Decidable (qualifiedA i) := by
  unfold qualifiedA
  split <;> infer_instance

@[legal_auxiliary "读法 B 的可判定性实例"]
instance qualifiedBDecidable (i : Investor) : Decidable (qualifiedB i) := by
  unfold qualifiedB
  split <;> infer_instance

/-- 读法 A 下的转让核验：逐名受让人须符合 `qualifiedA`。 -/
@[legal_model] abbrev transferOKA (form : FundForm) (n : Nat)
    (buyers : List Investor) : Prop :=
  transferOKWith (fun b => decide (qualifiedA b)) form n buyers

/-- 读法 B 下的转让核验：逐名受让人须符合 `qualifiedB`。 -/
@[legal_model] abbrev transferOKB (form : FundForm) (n : Nat)
    (buyers : List Investor) : Prop :=
  transferOKWith (fun b => decide (qualifiedB b)) form n buyers

/-- 管理人从业人员认购一百万元：按法定口径仍不具备合格投资者资格，十五人一对一转让被拒。 -/
theorem deemed_transfer_statutory_rejected :
    ¬ transferOK .contractual 15 [deemedInvestor 1 DeemedKind.managerAndStaff 1000000] := by
  decide

/-- 同一视为合格投资者事实在两种读法下均可作为受让人通过十五人一对一转让。 -/
theorem deemed_transfer_readings_accept :
    transferOKA .contractual 15 [deemedInvestor 1 DeemedKind.managerAndStaff 1000000] ∧
      transferOKB .contractual 15 [deemedInvestor 1 DeemedKind.managerAndStaff 1000000] := by
  decide

/-- 综合入口输入：单名投资者事实、组织形式、转让前人数、受让人名单、穿透汇集人数与是否穿透、
穿透豁免类别。 -/
@[legal_model] structure QualifiedCase where
  /-- 用于核验三要件及两种视为合格读法的投资者事实。 -/
  investor : Investor
  /-- 基金组织形式，决定人数上限。 -/
  form : FundForm
  /-- 转让前投资者人数。 -/
  investorCount : Nat
  /-- 新增受让人名单，按匿名主体标识去重，每条记录仍逐名核验资格。 -/
  transferees : List Investor
  /-- 非法人载体汇集的最终投资者人数。 -/
  pooledMembers : Nat
  /-- 是否穿透核查并合并计算人数。 -/
  penetrate : Bool
  /-- 用于核对第十三条第二款穿透豁免名单的类别。 -/
  exemptionKind : DeemedKind
  deriving DecidableEq, Repr

/-- 综合入口输出：各项资格、转让、组织形式上限、穿透人数及豁免结果。 -/
@[legal_model] structure QualifiedAssessment where
  statutoryOK : Bool
  generalCeiling : Nat
  withinCeilingOK : Bool
  formCeiling : Nat
  withinFormOK : Bool
  transfereeCount : Nat
  transferStatutoryOK : Bool
  transferReadingAOK : Bool
  transferReadingBOK : Bool
  pooledInvestors : Nat
  readingAOK : Bool
  readingBOK : Bool
  exemption : Bool
  deriving DecidableEq, Repr

/-- 综合评估函数：把组织形式、转让参与者与穿透事实接入同一入口。 -/
@[legal_model] def assessQualified (c : QualifiedCase) : QualifiedAssessment :=
  { statutoryOK := decide (statutory c.investor)
    generalCeiling := investorCeiling
    withinCeilingOK := decide (withinCeiling c.investorCount)
    formCeiling := ceilingFor c.form
    withinFormOK := decide (withinForm c.form c.investorCount)
    transfereeCount := transferCount c.investorCount c.transferees
    transferStatutoryOK := decide (transferOK c.form c.investorCount c.transferees)
    transferReadingAOK := decide (transferOKA c.form c.investorCount c.transferees)
    transferReadingBOK := decide (transferOKB c.form c.investorCount c.transferees)
    pooledInvestors := pooledCount c.pooledMembers c.penetrate
    readingAOK := decide (qualifiedA c.investor)
    readingBOK := decide (qualifiedB c.investor)
    exemption := penetrationExempt c.exemptionKind }

/-- 私募合格投资者综合解释模型：覆盖三要件数值门槛、人数上限与组织形式差异、
穿透合并、转让双方与逐名受让人核验、视为合格投资者的两处解释分歧及穿透豁免名单，
并接收组织形式、受让人名单、穿透事实与豁免类别作为输入。 -/
@[legal_model] def qualifiedRule : LegalModel (QualifiedCase → QualifiedAssessment) :=
  ⟨{ source := ⟨⟨.pending "private_fund_interim_measures" "私募投资基金监督管理暂行办法",
         "2014-08-21", ArticleId.ordinary 12, "0"⟩,
       "第十二条 私募基金的合格投资者是指具备相应风险识别能力和风险承担能力，投资于单只私募基金的金额不低于100万元且符合下列相关标准的单位和个人：\n（一）净资产不低于1000万元的单位；\n（二）金融资产不低于300万元或者最近三年个人年均收入不低于50万元的个人。\n前款所称金融资产包括银行存款、股票、债券、基金份额、资产管理计划、银行理财产品、信托计划、保险产品、期货权益等。"⟩
     methods := [.literal, .systematic, .purposive]
     supporting := [⟨⟨⟨.pending "private_fund_interim_measures" "私募投资基金监督管理暂行办法",
         "2014-08-21", ArticleId.ordinary 13, "0"⟩,
       "第十三条 下列投资者视为合格投资者：\n（一）社会保障基金、企业年金等养老基金，慈善基金等社会公益基金；\n（二）依法设立并在基金业协会备案的投资计划；\n（三）投资于所管理私募基金的私募基金管理人及其从业人员；\n（四）中国证监会规定的其他投资者。\n以合伙企业、契约等非法人形式，通过汇集多数投资者的资金直接或者间接投资于私募基金的，私募基金管理人或者私募基金销售机构应当穿透核查最终投资者是否为合格投资者，并合并计算投资者人数。\n但是，符合本条第（一）、（二）、（四）项规定的投资者投资私募基金的，不再穿透核查最终投资者是否为合格投资者和合并计算投资者人数。"⟩,
       .relatedProvision, "第十三条第一款列举视为合格投资者的四类主体，第二款规定穿透合并及豁免名单。"⟩,
       ⟨⟨⟨.pending "private_fund_interim_measures" "私募投资基金监督管理暂行办法",
         "2014-08-21", ArticleId.ordinary 11, "0"⟩,
       "第十一条 私募基金应当向合格投资者募集，单只私募基金的投资者人数累计不得超过《证券投资基金法》、《公司法》、《合伙企业法》等法律规定的特定数量。\n投资者转让基金份额的，受让人应当为合格投资者且基金份额受让后投资者人数应当符合前款规定。"⟩,
       .relatedProvision, "第十一条规定单只基金人数上限与转让的双重要求。"⟩,
       ⟨⟨⟨.registered "cn_03_018", "2015-04-24", ArticleId.ordinary 87, "1"⟩,
       "第八十七条 非公开募集基金应当向合格投资者募集，合格投资者累计不得超过二百人。"⟩,
       .relatedProvision, "证券投资基金法第八十七条规定契约型基金合格投资者累计不得超过二百人并授权具体标准。"⟩]
     conclusion := "合格投资者须同时满足单只基金认购金额不低于一百万元及单位净资产一千万元，或个人金融资产三百万元或最近三年年均收入五十万元；人数上限依组织形式分别为契约型二百人、有限合伙型与有限责任公司型五十人；第十三条四类主体视为合格投资者，其是否仍受金额要件约束及第（三）项是否穿透仅列待复核的文字讨论，模型不由第（三）项推出穿透义务，实际穿透计数由外部输入 penetrate 决定；转让按组织形式、按匿名主体标识去重后的新增受让人名单及三种资格口径分别核验。"
     scopeNote := "只核验金额、资产收入门槛、人数上限、逐名受让人资格、穿透计数、转让后人数与豁免类别，不判断风险测评问卷、备案、托管、代持或罚则。"
     assumptions := ["金额、净资产、金融资产与年均收入均由外部核实，模型只作整数比较。",
       "第十三条第一款视为合格投资者是否一并免除金额要件有两种文义读法，模型并列保留且展示分歧实例。",
       "第十三条第二款仅明文豁免第（一）（二）（四）项的穿透核查；第（三）项是否具有可穿透结构仅作待复核的文字讨论，模型不据此推出穿透义务，合并计数由外部输入 penetrate 决定。",
       "转让按一名转让人完整退出计算人数；受让人名单按稳定的匿名主体标识去重，同一主体资料变化仍只计一人，每条记录仍逐条核验资格；受让人视作新增投资者，是否已属原有其他投资者由外部核实。",
       "组织形式人数上限：契约型二百人，有限合伙型与有限责任公司型各五十人；转让后人数不得超过该上限。"]
     externalFacts := ["投资者匿名主体标识、单位或个人身份与单只基金认购金额、净资产、金融资产、最近三年年均收入、是否属于第十三条列举；基金组织形式、转让前人数与新增受让人名单、非法人载体汇集人数与是否穿透、豁免类别。"] },
   assessQualified⟩

/-- 合伙型基金满员且两名不同合格受让人加入的综合入口测试案例。 -/
@[legal_auxiliary "构造合伙型满员转让案例的测试辅助构造器"]
def partnershipTransferCase : QualifiedCase :=
  { investor := person 1 1000000 3000000 0
    form := FundForm.limitedPartnership
    investorCount := 50
    transferees := [person 1 1000000 3000000 0, person 2 1100000 3000000 0]
    pooledMembers := 50
    penetrate := true
    exemptionKind := DeemedKind.managerAndStaff }

/-- 契约型基金中第二名受让人不合格的综合入口测试案例。 -/
@[legal_auxiliary "构造第二名受让人不合格案例的测试辅助构造器"]
def secondBuyerBadCase : QualifiedCase :=
  { partnershipTransferCase with
    form := FundForm.contractual
    transferees := [person 1 1000000 3000000 0, person 2 500000 5000000 0] }

/-- 管理人从业人员认购一百万元、十五人一对一转让的综合入口测试案例。 -/
@[legal_auxiliary "构造视为合格投资者转让案例的测试辅助构造器"]
def deemedTransferCase : QualifiedCase :=
  { investor := deemedInvestor 1 DeemedKind.managerAndStaff 1000000
    form := FundForm.contractual
    investorCount := 15
    transferees := [deemedInvestor 1 DeemedKind.managerAndStaff 1000000]
    pooledMembers := 1
    penetrate := false
    exemptionKind := DeemedKind.managerAndStaff }

/-- 管理人从业人员认购五十万元、十五人一对一转让的综合入口测试案例：保留管理人从业人员
身份、十五人契约型基金与转让人完整退出，仅把唯一受让人的认购额改为五十万元。 -/
@[legal_auxiliary "构造视为合格投资者五十万元认购转让案例的测试辅助构造器"]
def deemedTransferHalfCase : QualifiedCase :=
  { deemedTransferCase with
    transferees := [deemedInvestor 1 DeemedKind.managerAndStaff 500000] }

/-- 从综合入口回归：合伙型基金满员时两名受让人导致五十一人，转让判定为假。 -/
theorem qualified_entry_partnership_transfer_rejected :
    (qualifiedRule.expected partnershipTransferCase).transfereeCount = 51 ∧
      (qualifiedRule.expected partnershipTransferCase).transferStatutoryOK = false := by
  decide

/-- 从综合入口回归：第二名受让人不合格，转让判定为假。 -/
theorem qualified_entry_second_buyer_rejected :
    (qualifiedRule.expected secondBuyerBadCase).transferStatutoryOK = false := by
  decide

/-- 从综合入口回归：视为合格投资者在法定口径下转让被拒，在读法 A、B 下均通过。 -/
theorem qualified_entry_deemed_transfer_readings :
    (qualifiedRule.expected deemedTransferCase).transferStatutoryOK = false ∧
      (qualifiedRule.expected deemedTransferCase).transferReadingAOK = true ∧
      (qualifiedRule.expected deemedTransferCase).transferReadingBOK = true := by
  decide

/-- 对任意已满足转让双方存在和转让后人数上限的受让人名单，综合入口的读法 A、B 转让结果
分别等价于逐名受让人满足 `qualifiedA`、`qualifiedB`；因此把读法 B 接到 `transferOKA` 或
交换两列断言都会被排除。 -/
theorem qualifiedRule_transfer_readings_bound
    (c : QualifiedCase)
    (hparty : 1 ≤ c.investorCount ∧ 0 < c.transferees.length)
    (hform : withinForm c.form (transferCount c.investorCount c.transferees) = true) :
    ((qualifiedRule.expected c).transferReadingAOK = true ↔
        c.transferees.all (fun b => decide (qualifiedA b)) = true) ∧
      ((qualifiedRule.expected c).transferReadingBOK = true ↔
        c.transferees.all (fun b => decide (qualifiedB b)) = true) := by
  constructor
  · simp [qualifiedRule, assessQualified, transferOKA, transferOKWith, hparty.1, hparty.2, hform]
  · simp [qualifiedRule, assessQualified, transferOKB, transferOKWith, hparty.1, hparty.2, hform]

/-- 固定累计人数与身份，仅把管理人从业人员受让人的认购额从一百万元降到五十万元：
读法 A 下的综合入口转让结果为假，读法 B 下为真；满额一百万元时两列同真。 -/
theorem qualified_entry_deemed_half_amount_readings :
    (qualifiedRule.expected deemedTransferHalfCase).transferStatutoryOK = false ∧
      (qualifiedRule.expected deemedTransferHalfCase).transferReadingAOK = false ∧
      (qualifiedRule.expected deemedTransferHalfCase).transferReadingBOK = true ∧
      (qualifiedRule.expected deemedTransferCase).transferReadingAOK = true ∧
      (qualifiedRule.expected deemedTransferCase).transferReadingBOK = true := by
  decide

/-- 从综合入口回归：组织形式上限与穿透计数均来自输入而非写死常数。 -/
theorem qualified_entry_form_and_penetration_inputs :
    (qualifiedRule.expected partnershipTransferCase).formCeiling = 50 ∧
      (qualifiedRule.expected partnershipTransferCase).pooledInvestors = 50 ∧
      (qualifiedRule.expected { partnershipTransferCase with penetrate := false }).pooledInvestors = 1 := by
  decide

/-- 解释差异示例：管理人从业人员认购五十万元。读法 B 合格，读法 A 不合格。两种读法均为条文解释空间，不构成合规或者违法结论，不作为立法漏洞入库。 -/
theorem deemed_amount_readings_diverge :
    qualifiedB (deemedInvestor 1 DeemedKind.managerAndStaff 500000) ∧
      ¬ qualifiedA (deemedInvestor 1 DeemedKind.managerAndStaff 500000) := by
  refine ⟨trivial, ?_⟩
  intro h
  have h' : 1000000 ≤ 500000 := h
  omega

end CnLaw.Semantics.PrivateFund