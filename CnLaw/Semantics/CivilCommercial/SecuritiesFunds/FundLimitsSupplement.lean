import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 公募基金投资范围、发行申购上限、基金类别与罚则衔接

《中华人民共和国证券投资基金法》（2015 年修正，`cn_03_018`）第 72 条、第 73 条第 1 款第（六）项、第 130 条，
《公开募集证券投资基金运作管理办法》（证监会令第 104 号，2014-08-08 施行）第 30 条、第 31 条、
第 32 条第 1 款第（三）项、第 54 条、第 56 条第（八）（九）项。

比例限制、持有其他基金、杠杆与流动性下限由 `InvestmentLimits` 覆盖，建仓期与被动超限调整由
`AdjustmentPeriods` 覆盖；本模块只补充旧草稿中主干尚未覆盖的部分：

1. 基金法第 72 条的投资标的范围；
2. 第 32 条第 1 款第（三）项股票发行申购的双上限，以及第 30、31 条基金类别与投资方向比例；
3. 第 54 条、第 56 条第（八）（九）项与基金法第 130 条的罚则通道。

金额与市值按人民币分计，比例用交叉相乘的整数比较，不用浮点。
-/

namespace CnLaw.Semantics.SecuritiesFunds.FundLimitsSupplement

open CnLaw

/-! ## 法源 -/

@[legal_source] def fundLawArt72 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_018", "2015-04-24", ArticleId.ordinary 72, "1"⟩
  quotation := "基金财产应当用于下列投资：（一）上市交易的股票、债券；（二）国务院证券监督管理机构规定的其他证券及其衍生品种。"

@[legal_source] def measuresArt30 : LawSource.SourceText where
  provision := ⟨.registered "public_fund_operation_measures", "2014-08-08", ArticleId.ordinary 30, "0"⟩
  quotation := "基金合同和基金招募说明书应当按照下列规定载明基金的类别：（一）百分之八十以上的基金资产投资于股票的，为股票基金；（二）百分之八十以上的基金资产投资于债券的，为债券基金；（三）仅投资于货币市场工具的，为货币市场基金；（四）百分之八十以上的基金资产投资于其他基金份额的，为基金中基金；（五）投资于股票、债券、货币市场工具或其他基金份额，并且股票投资、债券投资、基金投资的比例不符合第（一）项、第（二）项、第（四）项规定的，为混合基金；（六）中国证监会规定的其他基金类别。"

@[legal_source] def measuresArt31 : LawSource.SourceText where
  provision := ⟨.registered "public_fund_operation_measures", "2014-08-08", ArticleId.ordinary 31, "0"⟩
  quotation := "基金名称显示投资方向的，应当有百分之八十以上的非现金基金资产属于投资方向确定的内容。"

@[legal_source] def measuresArt32p1 : LawSource.SourceText where
  provision := ⟨.registered "public_fund_operation_measures", "2014-08-08", ArticleId.ordinary 32, "1"⟩
  quotation := "基金管理人运用基金财产进行证券投资，不得有下列情形：（一）一只基金持有一家公司发行的证券，其市值超过基金资产净值的百分之十；（二）同一基金管理人管理的全部基金持有一家公司发行的证券，超过该证券的百分之十；（三）基金财产参与股票发行申购，单只基金所申报的金额超过该基金的总资产，单只基金所申报的股票数量超过拟发行股票公司本次发行股票的总量；（四）一只基金持有其他基金（不含货币市场基金），其市值超过基金资产净值的百分之十，但基金中基金除外；（五）基金中基金持有其他单只基金，其市值超过基金资产净值的百分之二十，或者投资于其他基金中基金；（六）基金总资产超过基金净资产的百分之一百四十；（七）违反基金合同关于投资范围、投资策略和投资比例等约定；（八）中国证监会规定禁止的其他情形。"

@[legal_source] def measuresArt54 : LawSource.SourceText where
  provision := ⟨.registered "public_fund_operation_measures", "2014-08-08", ArticleId.ordinary 54, "0"⟩
  quotation := "基金管理人违反本办法第三十二条的规定运用基金财产进行证券投资、情节严重的，或者违反本办法第三十三条的规定从事关联交易的，依照《证券投资基金法》第一百三十条的规定处罚。"

@[legal_source] def measuresArt56 : LawSource.SourceText where
  provision := ⟨.registered "public_fund_operation_measures", "2014-08-08", ArticleId.ordinary 56, "0"⟩
  quotation := "基金管理人从事基金运作活动，有下列情形之一的，中国证监会可以对基金管理人及其直接负责的主管人员和其他直接责任人员，采取相关行政监管措施并记入诚信档案；情节严重的，可单处或者并处警告、三万元以下罚款：（一）未按照本办法第十一条规定发售基金份额；（二）未按照本办法第十二条规定及时办理验资和基金备案手续；（三）未按照本办法第十五条规定办理申购、赎回业务，涉及损害基金财产和基金份额持有人利益的；（四）未按照本办法第十七条的规定计算基金份额申购、赎回价格；（五）基金管理人违反本办法第十八条的规定，在基金合同约定之外的日期或者时间办理基金份额的申购、赎回或者转换的；（六）未按照本办法第二十条的规定确认申购、赎回的有效性，并支付赎回款项；（七）未按照本办法第二十三条第二款、第二十四条第一款的规定办理赎回申请；（八）未按照本办法第二十八条的规定保持现金或者政府债券；（九）未按照本办法第三十四条、第三十五条的规定调整投资比例；（十）未按照本办法第三十七条、第三十八条的规定进行收益分配；（十一）未按照本办法第三十九条的规定办理基金转换运作方式或者合并；（十二）未按照本办法第四十一条的规定报告、说明有关情况，报送解决方案，或者召开基金份额持有人大会；（十三）技术系统出现故障，影响基金正常运作，损害持有人利益的。"

@[legal_source] def fundLawArt129 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_018", "2015-04-24", ArticleId.ordinary 129, "1"⟩
  quotation := "基金管理人、基金托管人有本法第七十三条第一款第一项至第五项和第七项所列行为之一，或者违反本法第七十三条第二款规定的，责令改正，处十万元以上一百万元以下罚款；对直接负责的主管人员和其他直接责任人员给予警告，暂停或者撤销基金从业资格，并处三万元以上三十万元以下罚款。"

@[legal_source] def fundLawArt130 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_018", "2015-04-24", ArticleId.ordinary 130, "1"⟩
  quotation := "基金管理人、基金托管人有本法第七十三条第一款第六项规定行为的，除依照《中华人民共和国证券法》的有关规定处罚外，对直接负责的主管人员和其他直接责任人员暂停或者撤销基金从业资格。"

@[legal_source] def measuresArt51 : LawSource.SourceText where
  provision := ⟨.registered "public_fund_operation_measures", "2014-08-08", ArticleId.ordinary 51, "0"⟩
  quotation := "基金管理人、基金托管人及其直接负责的主管人员和其他直接责任人员违反本办法规定从事基金运作活动，依法应予以行政处罚的，依照法律、行政法规的规定进行行政处罚；法律、行政法规未做规定的，依照本办法的规定进行行政处罚；涉嫌犯罪的，依法移送司法机关，追究其刑事责任。"

@[legal_source] def measuresArt52 : LawSource.SourceText where
  provision := ⟨.registered "public_fund_operation_measures", "2014-08-08", ArticleId.ordinary 52, "0"⟩
  quotation := "基金管理人、基金托管人违反本办法规定的，中国证监会及其派出机构可以采取监管谈话、出具警示函、责令限期整改，整改期间暂停受理及审查基金产品募集申请或者其他业务申请等行政监管措施，记入诚信档案；对直接负责的主管人员和其他直接责任人员，可以采取监管谈话、出具警示函、暂停履行职务、认定为不适宜担任相关职务者等行政监管措施，记入诚信档案。"

/-! ## 一、基金法第 72 条投资标的范围 -/

/-- 第 72 条列举的投资标的类别，不表示行动。 -/
@[legal_auxiliary "将基金法第 72 条列举的标的与列举外其他标的分开的输入分类，具体范围判定由 art72Scope 承担"]
inductive AssetClass where
  | listedStock
  | listedBond
  | csrcDesignated
  | derivative
  | unlistedOther
  deriving DecidableEq, Repr

/-- 第 72 条范围内的标的返回 `true`，列举外其他标的返回 `false`。 -/
@[legal_model] def art72Scope : AssetClass → Bool
  | .listedStock => true
  | .listedBond => true
  | .csrcDesignated => true
  | .derivative => true
  | .unlistedOther => false

@[legal_model] def assetScopeRule : LegalModel (AssetClass → Bool) :=
  ⟨{ source := fundLawArt72
     methods := [.literal]
     conclusion := "基金财产应当投资于上市交易的股票、债券，或者国务院证券监督管理机构规定的其他证券及其衍生品种；列举之外的未上市其他标的不在允许范围。"
     scopeNote := "只核验第 72 条列举的投资标的范围，不判断具体品种是否属于证监会规定范围。"
     assumptions := ["具体标的分类由外部依据上市状态与证监会规定核实。"]
     externalFacts := ["拟投资标的是否属于上市交易股票、上市交易债券、证监会规定的其他证券或其衍生品种。"] },
   art72Scope⟩

theorem art72_excludes_unlisted : art72Scope .unlistedOther = false := rfl

theorem art72_covers_listed :
    art72Scope .listedStock = true ∧ art72Scope .listedBond = true :=
  ⟨rfl, rfl⟩

/-- 指定证券与衍生品种两个被允许的正例分别固定，不能被合并省略。 -/
theorem art72_covers_designated_and_derivative :
    art72Scope .csrcDesignated = true ∧ art72Scope .derivative = true :=
  ⟨rfl, rfl⟩

/-- 五类输入与第 72 条允许范围的完整对应：为真当且仅当属于四类列举内标的。 -/
theorem art72_scope_iff (x : AssetClass) :
    art72Scope x = true ↔
      x = .listedStock ∨ x = .listedBond ∨ x = .csrcDesignated ∨ x = .derivative := by
  cases x <;> simp [art72Scope]

/-- 列举外标的是唯一返回 false 的类别。 -/
theorem art72_only_excludes_unlisted (x : AssetClass) :
    art72Scope x = false ↔ x = .unlistedOther := by
  cases x <;> simp [art72Scope]

/-! ## 二、股票发行申购上限（第 32 条第 1 款第（三）项） -/

/-- 一只基金参与股票发行申购的申报数据。 -/
@[legal_model] structure Subscription where
  /-- 单只基金申报金额（分）。 -/
  amount : Nat
  /-- 该基金总资产（分）。 -/
  fundTotal : Nat
  /-- 单只基金申报股票数量。 -/
  shares : Nat
  /-- 拟发行股票公司本次发行总量。 -/
  offered : Nat
  deriving DecidableEq, Repr

/-- 申报金额不超过基金总资产，且申报数量不超过本次发行总量。 -/
@[legal_model] def subscriptionCap (s : Subscription) : Bool :=
  decide (s.amount ≤ s.fundTotal ∧ s.shares ≤ s.offered)

@[legal_model] def subscriptionRule : LegalModel (Subscription → Bool) :=
  ⟨{ source := measuresArt32p1
     methods := [.literal]
     conclusion := "基金财产参与股票发行申购，单只基金申报金额不得超过该基金总资产，申报股票数量不得超过拟发行公司本次发行总量。"
     scopeNote := "只核验第（三）项两个申购上限，不核验第（一）（二）（四）（五）（六）项比例。"
     assumptions := ["金额以人民币分计，股票数量以同一最小单位计；「超过」不含本数，等于上限仍合规。"]
     externalFacts := ["申报金额、基金总资产、申报数量与本次发行总量。"] },
   subscriptionCap⟩

/-- 对任意申报输入，通过当且仅当金额与数量两项均未超限。 -/
theorem subscription_cap_iff (s : Subscription) :
    subscriptionCap s = true ↔ s.amount ≤ s.fundTotal ∧ s.shares ≤ s.offered := by
  simp [subscriptionCap]

theorem subscription_amount_over_rejected :
    subscriptionCap ⟨100, 100, 10, 10⟩ = true ∧
      subscriptionCap ⟨101, 100, 10, 10⟩ = false := by decide

theorem subscription_shares_over_rejected :
    subscriptionCap ⟨100, 100, 11, 10⟩ = false := by decide

theorem subscription_both_over_rejected :
    subscriptionCap ⟨101, 100, 11, 10⟩ = false := by decide

theorem subscription_cap_uses_total_assets :
    subscriptionCap ⟨130_000_000, 140_000_000, 1_000_000, 1_000_000⟩ = true ∧
      (130_000_000 ≤ 100_000_000) = false := by decide

@[legal_auxiliary "总资产不小于净值时的纯算术传递引理，不单独表达法律判断"]
theorem subscription_nav_implies_total {a nav total : Nat} (h : nav ≤ total) (ha : a ≤ nav) :
    a ≤ total := by omega

/-! ## 三、基金类别与投资方向（第 30、31 条） -/

/-- 比例是否达到百分之八十；分母为零时返回无法计算。 -/
@[legal_auxiliary "股票、债券、基金份额和投资方向共用的比例门槛算术辅助，分母为零时显式返回 none"]
def ratioAtLeast80 (part whole : Nat) : Option Bool :=
  if whole = 0 then none else some (decide (4 * whole ≤ 5 * part))

/-- 零分母无法计算，正分母时按交叉相乘判定。 -/
@[legal_auxiliary "百分之八十比例辅助函数的零分母与正分母算术引理，不单独表达法律判断"]
theorem ratioAtLeast80_none_iff (part whole : Nat) :
    ratioAtLeast80 part whole = none ↔ whole = 0 := by
  unfold ratioAtLeast80
  by_cases h : whole = 0 <;> simp [h]

@[legal_auxiliary "百分之八十比例辅助函数在正分母下的计算式，不单独表达法律判断"]
theorem ratioAtLeast80_some_of_pos (part whole : Nat) (h : 0 < whole) :
    ratioAtLeast80 part whole = some (decide (4 * whole ≤ 5 * part)) := by
  have hne : whole ≠ 0 := by omega
  simp [ratioAtLeast80, hne]

/-- 第 30 条第（一）项：百分之八十以上的基金资产投资于股票的，为股票基金；资产为零时无法计算。 -/
@[legal_model] def stockFund (stock assets : Nat) : Option Bool :=
  ratioAtLeast80 stock assets

/-- 第 30 条第（二）项：百分之八十以上的基金资产投资于债券的，为债券基金；资产为零时无法计算。 -/
@[legal_model] def bondFund (bond assets : Nat) : Option Bool :=
  ratioAtLeast80 bond assets

/-- 第 30 条第（四）项：百分之八十以上的基金资产投资于其他基金份额的，为基金中基金；资产为零时无法计算。 -/
@[legal_model] def fofFund (fundShares assets : Nat) : Option Bool :=
  ratioAtLeast80 fundShares assets

/-- 第 30 条第（一）（二）（四）项三项比例条件均未达到；仅在资产总额为正且三项均有确定结果时给出结果。 -/
@[legal_model] def threeRatiosUnmet (stock bond fundShares assets : Nat) : Option Bool :=
  match stockFund stock assets, bondFund bond assets, fofFund fundShares assets with
  | some s, some b, some f => some (!s && !b && !f)
  | _, _, _ => none

/-- 第 31 条：名称显示投资方向的，百分之八十以上非现金基金资产属于该方向；非现金资产为零时无法计算。 -/
@[legal_model] def directionFloor (directed nonCash : Nat) : Option Bool :=
  ratioAtLeast80 directed nonCash

@[legal_model] def fundCategoryRule :
    LegalModel (Nat × Nat × Nat × Nat → Option Bool × Option Bool × Option Bool) :=
  ⟨{ source := measuresArt30
     methods := [.literal]
     conclusion := "按第 30 条第（一）（二）（四）项分别判断股票、债券、基金份额是否达到基金资产百分之八十；基金资产总额为零时返回无法计算。"
     scopeNote := "只核验第 30 条股票基金、债券基金、基金中基金三项比例门槛，不判断货币市场基金、第（五）项实际投向及证监会规定的其他类别。"
     assumptions := ["同一资产口径下股票、债券、基金份额合计不超过基金资产；比例门槛为百分之八十含本数；资产总额为零时无法计算。"]
     externalFacts := ["基金资产总额及股票、债券、其他基金份额的投资金额；若需完整分类还须实际投向、货币市场工具占比及证监会规定的其他类别。"] },
   fun p => (stockFund p.1 p.2.2.2, bondFund p.2.1 p.2.2.2, fofFund p.2.2.1 p.2.2.2)⟩

@[legal_model] def threeRatiosUnmetRule : LegalModel (Nat × Nat × Nat × Nat → Option Bool) :=
  ⟨{ source := measuresArt30
     methods := [.literal]
     conclusion := "第 30 条第（一）（二）（四）项三项比例条件均未达到时返回 true；仅表示三项比例均未达到，不单独认定第（五）项混合基金，也不排除第（三）项货币市场基金或第（六）项其他类别。"
     scopeNote := "只作三项比例条件的筛查，不把结果当作完整基金类别结论；实际投向构成、货币市场工具占比或条项重叠时仍须另行核对。"
     assumptions := ["基金资产总额为零时无法计算并返回 none。"]
     externalFacts := ["基金资产总额及股票、债券、其他基金份额的投资金额；实际投向构成及货币市场工具占比。"] },
   fun p => threeRatiosUnmet p.1 p.2.1 p.2.2.1 p.2.2.2⟩

@[legal_model] def directionRule : LegalModel (Nat × Nat → Option Bool) :=
  ⟨{ source := measuresArt31
     methods := [.literal]
     conclusion := "基金名称显示投资方向的，非现金基金资产中属于该方向的比例不得低于百分之八十；非现金基金资产为零时无法计算。"
     scopeNote := "只核验第 31 条比例下限，分母为非现金基金资产而非基金总资产或净值。"
     assumptions := ["「百分之八十以上」含本数；分母为非现金基金资产；分母为零时返回无法计算。"]
     externalFacts := ["基金名称显示的投资方向及归属于该方向的非现金基金资产金额、非现金基金资产总额。"] },
   fun p => directionFloor p.1 p.2⟩

theorem zero_assets_categories_unavailable (stock bond fundShares : Nat) :
    stockFund stock 0 = none ∧ bondFund bond 0 = none ∧ fofFund fundShares 0 = none := by
  simp [stockFund, bondFund, fofFund, ratioAtLeast80]

theorem stock_bond_exclusive {stock bond assets : Nat} (hpos : 0 < assets)
    (hs : stockFund stock assets = some true) (hb : bondFund bond assets = some true)
    (h : stock + bond ≤ assets) : False := by
  have hne : assets ≠ 0 := by omega
  simp [stockFund, bondFund, ratioAtLeast80, hne] at hs hb
  omega

theorem stock_fof_exclusive {stock fundShares assets : Nat} (hpos : 0 < assets)
    (hs : stockFund stock assets = some true) (hf : fofFund fundShares assets = some true)
    (h : stock + fundShares ≤ assets) : False := by
  have hne : assets ≠ 0 := by omega
  simp [stockFund, fofFund, ratioAtLeast80, hne] at hs hf
  omega

theorem bond_fof_exclusive {bond fundShares assets : Nat} (hpos : 0 < assets)
    (hb : bondFund bond assets = some true) (hf : fofFund fundShares assets = some true)
    (h : bond + fundShares ≤ assets) : False := by
  have hne : assets ≠ 0 := by omega
  simp [bondFund, fofFund, ratioAtLeast80, hne] at hb hf
  omega

theorem three_ratios_unmet_witness :
    threeRatiosUnmet 45 55 0 100 = some true := by decide

theorem three_ratios_unmet_zero_assets_unavailable :
    threeRatiosUnmet 0 0 0 0 = none := rfl

/-- 三项筛查返回 none 当且仅当资产总额为零。 -/
theorem threeRatiosUnmet_none_iff (stock bond fundShares assets : Nat) :
    threeRatiosUnmet stock bond fundShares assets = none ↔ assets = 0 := by
  unfold threeRatiosUnmet stockFund bondFund fofFund ratioAtLeast80
  by_cases h : assets = 0 <;> simp [h]

/-- 股票基金入口对任意正分母直接绑定到独立交叉相乘式。 -/
theorem stockFund_pos_eq (stock assets : Nat) (h : 0 < assets) :
    stockFund stock assets = some (decide (4 * assets ≤ 5 * stock)) := by
  unfold stockFund
  exact ratioAtLeast80_some_of_pos stock assets h

/-- 债券基金入口对任意正分母直接绑定到独立交叉相乘式。 -/
theorem bondFund_pos_eq (bond assets : Nat) (h : 0 < assets) :
    bondFund bond assets = some (decide (4 * assets ≤ 5 * bond)) := by
  unfold bondFund
  exact ratioAtLeast80_some_of_pos bond assets h

/-- 基金中基金入口对任意正分母直接绑定到独立交叉相乘式。 -/
theorem fofFund_pos_eq (fundShares assets : Nat) (h : 0 < assets) :
    fofFund fundShares assets = some (decide (4 * assets ≤ 5 * fundShares)) := by
  unfold fofFund
  exact ratioAtLeast80_some_of_pos fundShares assets h

/-- 综合类别入口对任意输入的三个分量分别等于三项已证比例函数。 -/
theorem fundCategoryRule_expected_eq_components (stock bond fundShares assets : Nat) :
    fundCategoryRule.expected (stock, bond, fundShares, assets) =
      (stockFund stock assets, bondFund bond assets, fofFund fundShares assets) := rfl

/-- 综合类别入口第一分量只读取股票金额，不会与债券金额互换。 -/
theorem fundCategoryRule_stock_component (stock bond fundShares assets : Nat) :
    (fundCategoryRule.expected (stock, bond, fundShares, assets)).1 =
      stockFund stock assets := rfl

/-- 综合类别入口第二分量只读取债券金额，不会与股票金额互换。 -/
theorem fundCategoryRule_bond_component (stock bond fundShares assets : Nat) :
    (fundCategoryRule.expected (stock, bond, fundShares, assets)).2.1 =
      bondFund bond assets := rfl

/-- 三项筛查公开入口等于独立筛查函数的直接结果。 -/
theorem threeRatiosUnmetRule_expected_eq (stock bond fundShares assets : Nat) :
    threeRatiosUnmetRule.expected (stock, bond, fundShares, assets) =
      threeRatiosUnmet stock bond fundShares assets := rfl

/-- 三项筛查返回 true 当且仅当资产总额为正，且股票、债券、基金份额三项比例均低于 80%。 -/
theorem threeRatiosUnmet_some_true_iff (stock bond fundShares assets : Nat) :
    threeRatiosUnmet stock bond fundShares assets = some true ↔
      0 < assets ∧
        ¬ 4 * assets ≤ 5 * stock ∧
        ¬ 4 * assets ≤ 5 * bond ∧
        ¬ 4 * assets ≤ 5 * fundShares := by
  unfold threeRatiosUnmet stockFund bondFund fofFund ratioAtLeast80
  by_cases h : assets = 0
  · simp [h]
  · have hpos : 0 < assets := Nat.pos_of_ne_zero h
    by_cases hs : 4 * assets ≤ 5 * stock <;>
      by_cases hb : 4 * assets ≤ 5 * bond <;>
        by_cases hf : 4 * assets ≤ 5 * fundShares <;>
          simp [h, hpos, hs, hb, hf]

/-- 三项筛查返回 false 当且仅当资产总额为正，且三项中至少一项达到 80%。任一单项被省略都会破坏此充要条件。 -/
theorem threeRatiosUnmet_some_false_iff (stock bond fundShares assets : Nat) :
    threeRatiosUnmet stock bond fundShares assets = some false ↔
      0 < assets ∧
        (4 * assets ≤ 5 * stock ∨ 4 * assets ≤ 5 * bond ∨ 4 * assets ≤ 5 * fundShares) := by
  unfold threeRatiosUnmet stockFund bondFund fofFund ratioAtLeast80
  by_cases h : assets = 0
  · simp [h]
  · have hpos : 0 < assets := Nat.pos_of_ne_zero h
    by_cases hs : 4 * assets ≤ 5 * stock <;>
      by_cases hb : 4 * assets ≤ 5 * bond <;>
        by_cases hf : 4 * assets ≤ 5 * fundShares <;>
          simp [h, hpos, hs, hb, hf]

/-- 基金份额达到 80% 时不能误报为三项均未达标。 -/
theorem three_ratios_unmet_fund_share_blocks :
    threeRatiosUnmet 0 0 80 100 = some false := by decide

/-- 方向比例入口对任意正非现金资产直接绑定到独立交叉相乘式，不含严格大于的变体。 -/
theorem directionFloor_pos_eq (directed nonCash : Nat) (h : 0 < nonCash) :
    directionFloor directed nonCash = some (decide (4 * nonCash ≤ 5 * directed)) := by
  unfold directionFloor
  exact ratioAtLeast80_some_of_pos directed nonCash h

/-- 方向比例入口在正分母下返回达标当且仅当至少达到百分之八十。 -/
theorem directionFloor_pos_true_iff (directed nonCash : Nat) (h : 0 < nonCash) :
    directionFloor directed nonCash = some true ↔ 4 * nonCash ≤ 5 * directed := by
  rw [directionFloor_pos_eq directed nonCash h]
  simp

/-- 正分母比例恰好为五分之四（百分之八十）时，方向入口判为达标。 -/
theorem direction_floor_four_fifths_meets_floor :
    directionFloor 4 5 = some true ∧ directionFloor 3 5 = some false := by decide

/-- 股票独达百分之八十时，类别入口只有股票分量为真，筛查入口返回假。 -/
theorem stock_alone_at_eighty_excludes_unmet :
    (fundCategoryRule.expected (80, 0, 0, 100)).1 = some true ∧
      (fundCategoryRule.expected (80, 0, 0, 100)).2.1 = some false ∧
      threeRatiosUnmetRule.expected (80, 0, 0, 100) = some false := by decide

/-- 第 31 条的分母是非现金基金资产：总资产一亿、现金两千万、方向资产六千四百万时，
非现金资产八千万的八成恰好达标，但按总资产仅六成四。 -/
theorem direction_floor_ignores_cash :
    directionFloor 64_000_000 80_000_000 = some true ∧
      (4 * 100_000_000 ≤ 5 * 64_000_000) = false := by decide

/-- 方向比例差一分钱即不达标。 -/
theorem direction_one_fen_short :
    directionFloor 63_999_999 80_000_000 = some false := by decide

/-- 非现金资产为零时无法计算，不把空分母判为达标。 -/
theorem direction_zero_denominator_unavailable (directed : Nat) :
    directionFloor directed 0 = none := by
  simp [directionFloor, ratioAtLeast80]

/-! ## 四、罚则衔接（办法第 54、56 条与基金法第 130 条） -/

/-- 本模块处理的违规类型，仅作通道映射的输入分类。 -/
@[legal_auxiliary "按被违反的基金法或运作办法条文划分的违规类型输入编码，具体罚则通道由 sanctionRoute 承担"]
inductive Violation where
  | art32Serious
  | art32Minor
  | art33RelatedParty
  | art73Item6
  | art28Liquidity
  | art34Build
  | art35Adjust
  deriving DecidableEq, Repr

/-- 办法第 54 条原文写出的引用编号：2014 年制定时指向当时基金法第 130 条（对应当时
第 74 条第 1 款第 1 至 5、7 项及第 2 款）。保留原文编号，不改写规章条号。 -/
@[legal_auxiliary "记录办法第 54 条原文所引旧法条号与无引用两种状态的分类，具体对应由 sanctionRoute 承担"]
inductive Measure54Citation where
  | none
  | fundLaw130AsOf2014
  deriving DecidableEq, Repr

/-- 按 2015 年修正后基金法文本及其与办法第 54 条衔接的通道编码。 -/
@[legal_auxiliary "将现行基金法第 129、130 条、办法第 56 条第（八）（九）项、跨版待复核及未被点名通道编码的输出分类，具体规则由 sanctionRoute 承担"]
inductive SanctionRoute where
  | fundLaw129Current
  | fundLaw130Current
  | crossVersionReviewPending
  | measure56_8
  | measure56_9
  | noNamedRoute
  deriving DecidableEq, Repr

/-- 把“办法原文引用”与“现行法对应后果”分列，避免把 2014 年旧法第 130 条与 2015 年
修正后第 130 条仅凭条号相同合并。 -/
@[legal_auxiliary "罚则通道映射结果结构，分别保存办法原文引用与现行法对应通道，不单独表达法律判断"]
structure SanctionMapping where
  measure54Citation : Measure54Citation
  currentRoute : SanctionRoute
  deriving DecidableEq, Repr

/-- 第 54 条原文引用旧法第 130 条；第 33 条关联交易在现行法第 73 条第 2 款及第 129 条
有直接对应，而第 32 条严重违规经由旧法条号跨版转致到现行法的后果留待法学复核。第 73 条
第 1 款第 6 项直接走现行法第 130 条；第 56 条第（八）（九）项分别对应流动性与建仓、调整
义务；普通第 32 条违规未被特定罚则或监管措施条文点名，但不排除第 51、52 条的一般规定。 -/
@[legal_model] def sanctionRoute : Violation → SanctionMapping
  | .art32Serious => ⟨.fundLaw130AsOf2014, .crossVersionReviewPending⟩
  | .art33RelatedParty => ⟨.fundLaw130AsOf2014, .fundLaw129Current⟩
  | .art73Item6 => ⟨.none, .fundLaw130Current⟩
  | .art28Liquidity => ⟨.none, .measure56_8⟩
  | .art34Build => ⟨.none, .measure56_9⟩
  | .art35Adjust => ⟨.none, .measure56_9⟩
  | .art32Minor => ⟨.none, .noNamedRoute⟩

@[legal_model] def sanctionRouteRule : LegalModel (Violation → SanctionMapping) :=
  ⟨{ source := measuresArt54
     methods := [.literal, .systematic]
     supporting :=
       [⟨measuresArt51, .relatedProvision,
         "第 51 条保留依法律、行政法规或本办法给予一般行政处罚的空间，未被特定条文点名不等于免责。"⟩,
        ⟨measuresArt52, .relatedProvision,
         "第 52 条保留一般行政监管措施的适用空间，第 56 条第（八）（九）项只是其中特定列举。"⟩,
        ⟨measuresArt56, .relatedProvision,
         "第 56 条第（八）项将未按第 28 条保持现金或政府债券列入行政监管措施；第（九）项将未按第 34、35 条调整投资比例列入同一通道。"⟩,
        ⟨fundLawArt129, .relatedProvision,
         "2015 年修正后第 129 条直接覆盖违反第 73 条第 2 款关联交易，并承接原第 130 条的一般违规内容。"⟩,
        ⟨fundLawArt130, .relatedProvision,
         "2015 年修正后第 130 条只对应第 73 条第 1 款第（六）项行为。"⟩]
     conclusion := "区分办法第 54 条原文所引旧法第 130 条与现行法对应通道：第 33 条关联交易在现行法第 129 条有直接对应；第 32 条严重违规的跨版转致留待法学复核；第 73 条第 1 款第（六）项走现行法第 130 条；第 28 条流动性义务走办法第 56 条第（八）项；第 34、35 条建仓或调整义务走第（九）项；普通第 32 条违规未被上述特定条文点名，但仍保留第 51、52 条一般行政处罚与行政监管措施的适用空间。"
     scopeNote := "只核对违规类型对应的特定通道与跨版标记，不判断情节严重认定、不判断跨版转致争议的最终结论，也不计算具体处罚幅度。"
     assumptions := ["违规行为已被认定，且第 32 条是否情节严重由外部执法认定。", "第 33 条关联交易仅按现行基金法第 73 条第 2 款评价；若同时构成第 73 条第 1 款第（六）项，应另归入该违规类型。", "第 54 条原文条号保持 2014 年文本，不替换成 2015 年修正后的条号；第 32 条严重违规的跨版适用留待法学复核。"]
     externalFacts := ["被违反的义务条文、是否构成情节严重、行为是否属于现行第 73 条第 2 款关联交易或第 73 条第 1 款第（六）项。"] },
   sanctionRoute⟩

theorem art32_severity_split :
    (sanctionRoute .art32Serious).currentRoute ≠
      (sanctionRoute .art32Minor).currentRoute := by decide

theorem art32_serious_keeps_measure54_citation_and_cross_version_pending :
    (sanctionRoute .art32Serious).measure54Citation = .fundLaw130AsOf2014 ∧
      (sanctionRoute .art32Serious).currentRoute = .crossVersionReviewPending :=
  ⟨rfl, rfl⟩

theorem art33_related_party_citation_and_current_law_129 :
    (sanctionRoute .art33RelatedParty).measure54Citation = .fundLaw130AsOf2014 ∧
      (sanctionRoute .art33RelatedParty).currentRoute = .fundLaw129Current :=
  ⟨rfl, rfl⟩

theorem art32_ordinary_breach_has_no_named_route :
    (sanctionRoute .art32Minor).currentRoute = .noNamedRoute := rfl

theorem adjustment_route_not_art32_route :
    (sanctionRoute .art35Adjust).currentRoute ≠
      (sanctionRoute .art32Minor).currentRoute := by decide

theorem liquidity_route_is_administrative_measure :
    (sanctionRoute .art28Liquidity).currentRoute = .measure56_8 := rfl

theorem build_and_adjust_routes_are_56_9 :
    (sanctionRoute .art34Build).currentRoute = .measure56_9 ∧
      (sanctionRoute .art35Adjust).currentRoute = .measure56_9 :=
  ⟨rfl, rfl⟩

theorem art73_item6_route_is_fund_law_130 :
    (sanctionRoute .art73Item6).measure54Citation = .none ∧
      (sanctionRoute .art73Item6).currentRoute = .fundLaw130Current :=
  ⟨rfl, rfl⟩

/-- 按现行法语义穷举七类违规的当前通道，逐项排除跨接到流动性、建仓调整或第 130 条。 -/
theorem current_routes_exhaustive :
    (sanctionRoute .art32Serious).currentRoute = .crossVersionReviewPending ∧
      (sanctionRoute .art33RelatedParty).currentRoute = .fundLaw129Current ∧
      (sanctionRoute .art73Item6).currentRoute = .fundLaw130Current ∧
      (sanctionRoute .art28Liquidity).currentRoute = .measure56_8 ∧
      (sanctionRoute .art34Build).currentRoute = .measure56_9 ∧
      (sanctionRoute .art35Adjust).currentRoute = .measure56_9 ∧
      (sanctionRoute .art32Minor).currentRoute = .noNamedRoute := by
  decide

theorem only_minor_art32_is_unaddressed :
    ∀ v, (sanctionRoute v).currentRoute = .noNamedRoute → v = .art32Minor := by
  intro v h
  cases v <;> simp [sanctionRoute] at h ⊢

end CnLaw.Semantics.SecuritiesFunds.FundLimitsSupplement