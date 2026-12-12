import Init

/-!
# CnLaw.Semantics.ComprehensiveIncomeReconciliation — 《个人所得税法》第 11、12 条年度汇算清缴窗口与补退税守恒语义建模

版本与口径：本模块依据《中华人民共和国个人所得税法》（1980 年 9 月 10 日通过，2018 年 8 月 31 日第七次修正，
2019 年 1 月 1 日起全面施行）第十一条、第十二条（语料 `corpus/income_tax_law.md` 第 143–150 行），
对居民个人综合所得与经营所得年度汇算清缴的法定办理窗口、非居民个人四项所得不办理汇算清缴规则，
以及年度应纳税额与已预缴税额之间的多退少补精确守恒进行 Lean 4 正面核验。
语料汉字条号在本模块注释中以阿拉伯数字第 11 条、第 12 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；申报办理日期以次年公历月日 `Option MonthDay`
承载（`none` 表示尚未办理申报，不静默归零），年度应纳税额与已预缴税额亦以 `Option Nat` 承载
（`none` 表示尚未核定，不静默归零）。

1. **汇算清缴适用主体与法定办理窗口**（第 11 条、第 12 条）：“居民个人取得综合所得，按年计算个人所得税；有扣缴义务人的，由扣缴义务人按月或者按次预扣预缴税款；需要办理汇算清缴的，应当在取得所得的次年三月一日至六月三十日内办理汇算清缴。”
   “非居民个人取得工资、薪金所得，劳务报酬所得，稿酬所得和特许权使用费所得，有扣缴义务人的，由扣缴义务人按月或者按次代扣代缴税款，不办理汇算清缴。”
   “纳税人取得经营所得，按年计算个人所得税，由纳税人在月度或者季度终了后十五日内向税务机关报送纳税申报表，并预缴税款；在取得所得的次年三月三十一日前办理汇算清缴。”
   经证明非居民个人四项所得有扣缴义务人不办理汇算清缴（`art11_nonresident_no_reconciliation`），
   经营所得均须办理汇算清缴（`art12_business_always_requires_reconciliation`）；有效公历日期落入综合所得窗口
   当且仅当月份在 3 至 6 月之间（`art11_comprehensive_window_iff`），落入经营所得窗口当且仅当月份在 1 至 3 月之间
   （`art12_business_window_iff`），次年 3 月份同时满足两项窗口（`art12_business_window_subsumes_march`）；
   日期缺失或非法公历日期均返回 `none`（`art11_comprehensive_missing_date_none`、`art11_comprehensive_invalid_date_none`、
   `art12_business_missing_date_none`）。

2. **多退少补精确守恒**（第 11 条、第 12 条）：对任意核定的年度应纳税额与已预缴税额（单位：分），
   `已预缴税额 + 应补缴税额 = 年度应纳税额 + 应退还税额` 恒成立（`reconciliation_tax_balance_conserved`），
   且应补缴税额与应退还税额互斥、不同时大于 0（`reconciliation_supplement_refund_exclusive`）；
   少缴时精确补缴差额、多缴时精确退还差额、等额时补退均为 0（`reconciliation_underpaid_yields_supplement`、
   `reconciliation_overpaid_yields_refund`、`reconciliation_exact_prepaid_balanced`）；
   年度应纳税额或已预缴税额任一未核定（`none`）时，汇算清缴补退结论保持 `none`（`reconciliation_missing_due_or_prepaid_none`）。

3. **具体算例**（第 11 条、第 12 条）：其一，次年平年 2 月 28 日尚未进入综合所得汇算清缴期（`false`），
   3 月 1 日首日与 6 月 30 日末日合规（`true`），7 月 1 日已届满逾期（`false`）；经营所得次年 3 月 31 日末日合规（`true`），
   4 月 1 日逾期（`false`）；平年 2 月 29 日为非法日期返回 `none`，闰年 2 月 29 日落入经营所得窗口（`true`）
   （`art11_art12_window_concrete`）；其二，年度应纳税额 12,000 元（1,200,000 分），已预缴 9,500 元（950,000 分）时
   应补税 250,000 分，已预缴 15,000 元（1,500,000 分）时应退税 300,000 分，等额预缴时补退均为 0 分
   （`art11_art12_settlement_concrete`）。

建模边界：本模块将年度应纳税额与已预缴税额作为外部核定输入（单位：分），不重复建模综合所得七级超额累进税率表、
全年一次性奖金单独计税、专项附加扣除细则以及汇算清缴豁免标准（如年收入不超过 12 万元或补税金额不超过 400 元的部门规章规则），
亦不建模法定节假日顺延末日调整——个案适用的末日顺延与税额核定须另行确认。
本模块与既有 `Economic/Taxation/IncomeTax.lean`（七级税率表、年终奖单独计税、专项附加扣除）正交互补、条文不重叠。
-/

namespace CnLaw.Semantics.ComprehensiveIncomeReconciliation

/-! ## 一、次年公历月日与汇算清缴法定窗口（第 11 条、第 12 条） -/

/-- 次年公历月日表示。 -/
structure MonthDay where
  month : Nat
  day : Nat
  deriving Repr, DecidableEq

/-- 判定给定月份在平年或闰年的最大天数；月份不在 1 至 12 之间时返回 0。 -/
def daysInMonth (month : Nat) (isLeapYear : Bool) : Nat :=
  match month with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear then 29 else 28
  | _ => 0

/-- 判定次年公历月日是否合法。 -/
def isValidMonthDay (d : MonthDay) (isLeapYear : Bool) : Bool :=
  let maxD := daysInMonth d.month isLeapYear
  maxD > 0 && 1 ≤ d.day && d.day ≤ maxD

/-- 第 11 条、第 12 条：所得与纳税人汇算清缴类别。 -/
inductive IncomeReconciliationType where
  | residentComprehensive
  | nonresidentFourItems
  | businessIncome
  deriving Repr, DecidableEq

/-- 第 11 条、第 12 条：判定是否需要办理年度汇算清缴。
非居民个人取得四项所得有扣缴义务人的，不办理汇算清缴；经营所得按年计算并办理汇算清缴；
居民个人综合所得在具备需要办理汇算清缴的情形时办理。 -/
def requiresReconciliation (t : IncomeReconciliationType) (needsSettlement : Bool) : Bool :=
  match t with
  | .residentComprehensive => needsSettlement
  | .nonresidentFourItems => false
  | .businessIncome => true

/-- 《个人所得税法》第 11 条第 1 款：“需要办理汇算清缴的，应当在取得所得的次年三月一日至六月三十日内办理汇算清缴。”
判定申报日期是否位于综合所得汇算清缴法定期间内；未申报或非法日期返回 `none`。 -/
def inComprehensiveWindow (d : Option MonthDay) (isLeapYear : Bool) : Option Bool :=
  match d with
  | none => none
  | some md =>
      if !isValidMonthDay md isLeapYear then
        none
      else
        some (3 ≤ md.month && md.month ≤ 6)

/-- 《个人所得税法》第 12 条第 1 款：“在取得所得的次年三月三十一日前办理汇算清缴。”
判定申报日期是否位于经营所得汇算清缴法定期间内（次年 1 月 1 日至 3 月 31 日）；未申报或非法日期返回 `none`。 -/
def inBusinessWindow (d : Option MonthDay) (isLeapYear : Bool) : Option Bool :=
  match d with
  | none => none
  | some md =>
      if !isValidMonthDay md isLeapYear then
        none
      else
        some (1 ≤ md.month && md.month ≤ 3)

/-- 第 11 条第 3 款：“非居民个人取得工资、薪金所得，劳务报酬所得，稿酬所得和特许权使用费所得，有扣缴义务人的，由扣缴义务人按月或者按次代扣代缴税款，不办理汇算清缴。” -/
theorem art11_nonresident_no_reconciliation (needsSettlement : Bool) :
    requiresReconciliation .nonresidentFourItems needsSettlement = false := by
  rfl

/-- 第 12 条第 1 款：纳税人取得经营所得，按年计算并须在次年三月三十一日前办理汇算清缴。 -/
theorem art12_business_always_requires_reconciliation (needsSettlement : Bool) :
    requiresReconciliation .businessIncome needsSettlement = true := by
  rfl

/-- 第 11 条第 1 款：有效公历日期落入综合所得汇算清缴期，当且仅当月份在 3 月至 6 月之间。 -/
theorem art11_comprehensive_window_iff (md : MonthDay) (leap : Bool)
    (hvalid : isValidMonthDay md leap = true) :
    inComprehensiveWindow (some md) leap = some true ↔ (3 ≤ md.month ∧ md.month ≤ 6) := by
  simp [inComprehensiveWindow, hvalid]

/-- 第 11 条第 1 款：综合所得未填报办理日期（`none`）时返回 `none`。 -/
theorem art11_comprehensive_missing_date_none (leap : Bool) :
    inComprehensiveWindow none leap = none := by
  rfl

/-- 第 11 条第 1 款：综合所得填报非法公历日期时返回 `none`。 -/
theorem art11_comprehensive_invalid_date_none (md : MonthDay) (leap : Bool)
    (hinv : isValidMonthDay md leap = false) :
    inComprehensiveWindow (some md) leap = none := by
  simp [inComprehensiveWindow, hinv]

/-- 第 12 条第 1 款：有效公历日期落入经营所得汇算清缴期，当且仅当月份在 1 月至 3 月之间。 -/
theorem art12_business_window_iff (md : MonthDay) (leap : Bool)
    (hvalid : isValidMonthDay md leap = true) :
    inBusinessWindow (some md) leap = some true ↔ (1 ≤ md.month ∧ md.month ≤ 3) := by
  simp [inBusinessWindow, hvalid]

/-- 第 12 条第 1 款：经营所得未填报办理日期（`none`）时返回 `none`。 -/
theorem art12_business_missing_date_none (leap : Bool) :
    inBusinessWindow none leap = none := by
  rfl

/-- 第 11 条、第 12 条交集性质：次年 3 月任意有效日期同时满足综合所得与经营所得汇算清缴窗口。 -/
theorem art12_business_window_subsumes_march (day : Nat) (leap : Bool)
    (hday : 1 ≤ day ∧ day ≤ 31) :
    inComprehensiveWindow (some { month := 3, day := day }) leap = some true ∧
    inBusinessWindow (some { month := 3, day := day }) leap = some true := by
  have hv : isValidMonthDay { month := 3, day := day } leap = true := by
    simp [isValidMonthDay, daysInMonth]
    omega
  simp [inComprehensiveWindow, inBusinessWindow, hv]

/-! ## 二、年度汇算清缴多退少补精确守恒（第 11 条、第 12 条） -/

/-- 汇算清缴补退税方向。 -/
inductive SettlementDirection where
  | supplementTax
  | refundTax
  | balanced
  deriving Repr, DecidableEq

/-- 汇算清缴案件输入：所得类别、是否需汇算、外部核定的年度应纳税额（分）、
已预缴税额（分）、实际办理日期与次年是否闰年。 -/
structure SettlementInput where
  incomeType : IncomeReconciliationType
  needsSettlement : Bool
  annualTaxDueFen : Option Nat
  prepaidTaxFen : Option Nat
  filingDate : Option MonthDay
  nextYearIsLeap : Bool
  deriving Repr, DecidableEq

/-- 计算少缴应补税额（单位：分）。 -/
def supplementFen (annualTaxDueFen prepaidTaxFen : Nat) : Nat :=
  annualTaxDueFen - prepaidTaxFen

/-- 计算多缴应退税额（单位：分）。 -/
def refundFen (annualTaxDueFen prepaidTaxFen : Nat) : Nat :=
  prepaidTaxFen - annualTaxDueFen

/-- 判定补退税方向与金额（单位：分）；年度应纳税额或已预缴税额任一未核定（`none`）时返回 `none`。 -/
def evalSettlementAmount (s : SettlementInput) : Option (SettlementDirection × Nat) :=
  match s.annualTaxDueFen, s.prepaidTaxFen with
  | some due, some prepaid =>
      if due > prepaid then
        some (.supplementTax, supplementFen due prepaid)
      else if prepaid > due then
        some (.refundTax, refundFen due prepaid)
      else
        some (.balanced, 0)
  | _, _ => none

/-- 综合判定汇算清缴是否按期办理：非居民四项所得无需办理返回 `none`，其余按对应法定窗口核验。 -/
def evalFilingTimeliness (s : SettlementInput) : Option Bool :=
  match s.incomeType with
  | .nonresidentFourItems => none
  | .residentComprehensive =>
      if s.needsSettlement then inComprehensiveWindow s.filingDate s.nextYearIsLeap else none
  | .businessIncome => inBusinessWindow s.filingDate s.nextYearIsLeap

/-- 多退少补精确守恒定理：已预缴税额与应补缴税额之和，恒等于年度应纳税额与应退还税额之和。 -/
theorem reconciliation_tax_balance_conserved (due prepaid : Nat) :
    prepaid + supplementFen due prepaid = due + refundFen due prepaid := by
  unfold supplementFen refundFen
  omega

/-- 补退互斥定理：应补缴税额与应退还税额至少有一项为 0，不会同时大于 0。 -/
theorem reconciliation_supplement_refund_exclusive (due prepaid : Nat) :
    supplementFen due prepaid = 0 ∨ refundFen due prepaid = 0 := by
  unfold supplementFen refundFen
  omega

/-- 少缴补税定理：年度应纳税额大于已预缴税额时，应补缴差额大于 0、应退税额为 0 且已预缴加补税等于年度应纳税额。 -/
theorem reconciliation_underpaid_yields_supplement (due prepaid : Nat)
    (h : due > prepaid) :
    supplementFen due prepaid > 0 ∧
    refundFen due prepaid = 0 ∧
    prepaid + supplementFen due prepaid = due := by
  unfold supplementFen refundFen
  omega

/-- 多缴退税定理：已预缴税额大于年度应纳税额时，应退税额大于 0、应补税额为 0 且已预缴减退税等于年度应纳税额。 -/
theorem reconciliation_overpaid_yields_refund (due prepaid : Nat)
    (h : prepaid > due) :
    refundFen due prepaid > 0 ∧
    supplementFen due prepaid = 0 ∧
    prepaid - refundFen due prepaid = due := by
  unfold supplementFen refundFen
  omega

/-- 等额平衡定理：已预缴税额等于年度应纳税额时，应补税额与应退税额均为 0。 -/
theorem reconciliation_exact_prepaid_balanced (due prepaid : Nat)
    (h : due = prepaid) :
    supplementFen due prepaid = 0 ∧ refundFen due prepaid = 0 := by
  unfold supplementFen refundFen
  omega

/-- 缺失核定保留定理：年度应纳税额或已预缴税额任一为 `none` 时，汇算补退结论保持 `none`。 -/
theorem reconciliation_missing_due_or_prepaid_none (s : SettlementInput)
    (h : s.annualTaxDueFen = none ∨ s.prepaidTaxFen = none) :
    evalSettlementAmount s = none := by
  rcases h with h1 | h2
  · simp [evalSettlementAmount, h1]
  · cases s.annualTaxDueFen <;> simp [evalSettlementAmount, h2]

/-! ## 三、具体算例（第 11 条、第 12 条） -/

/-- 第 11 条、第 12 条窗口具体算例：核验综合所得 3 月 1 日至 6 月 30 日起止两侧、
经营所得 3 月 31 日止期两侧、平年与闰年 2 月 29 日区分以及 `none` 分支。 -/
theorem art11_art12_window_concrete :
    inComprehensiveWindow (some { month := 2, day := 28 }) false = some false ∧
    inComprehensiveWindow (some { month := 3, day := 1 }) false = some true ∧
    inComprehensiveWindow (some { month := 6, day := 30 }) false = some true ∧
    inComprehensiveWindow (some { month := 7, day := 1 }) false = some false ∧
    inBusinessWindow (some { month := 3, day := 31 }) false = some true ∧
    inBusinessWindow (some { month := 4, day := 1 }) false = some false ∧
    inBusinessWindow (some { month := 2, day := 29 }) false = none ∧
    inBusinessWindow (some { month := 2, day := 29 }) true = some true ∧
    inComprehensiveWindow none false = none := by
  decide

/-- 第 11 条、第 12 条补退税具体算例：以年度应纳税额 12,000 元（1,200,000 分）为基准，
核验预缴 9,500 元补税 2,500 元、预缴 15,000 元退税 3,000 元、等额预缴平衡及缺失输入返回 `none`。 -/
theorem art11_art12_settlement_concrete :
    let base : SettlementInput :=
      { incomeType := .residentComprehensive
      , needsSettlement := true
      , annualTaxDueFen := some 1200000
      , prepaidTaxFen := some 950000
      , filingDate := some { month := 5, day := 15 }
      , nextYearIsLeap := false
      }
    let overpaid : SettlementInput := { base with prepaidTaxFen := some 1500000 }
    let exactPaid : SettlementInput := { base with prepaidTaxFen := some 1200000 }
    let missingPrepaid : SettlementInput := { base with prepaidTaxFen := none }
    evalSettlementAmount base = some (.supplementTax, 250000) ∧
    evalFilingTimeliness base = some true ∧
    evalSettlementAmount overpaid = some (.refundTax, 300000) ∧
    evalSettlementAmount exactPaid = some (.balanced, 0) ∧
    evalSettlementAmount missingPrepaid = none := by
  decide

/-- Main.lean 演示输出入口：展示第 11、12 条年度汇算清缴窗口与多退少补守恒算例。 -/
def demoOutput : IO Unit := do
  let underpaid : SettlementInput :=
    { incomeType := .residentComprehensive
    , needsSettlement := true
    , annualTaxDueFen := some 1200000
    , prepaidTaxFen := some 950000
    , filingDate := some { month := 5, day := 15 }
    , nextYearIsLeap := false
    }
  let overpaid : SettlementInput := { underpaid with prepaidTaxFen := some 1500000 }
  let bizLate : SettlementInput :=
    { incomeType := .businessIncome
    , needsSettlement := true
    , annualTaxDueFen := some 1200000
    , prepaidTaxFen := some 1200000
    , filingDate := some { month := 4, day := 1 }
    , nextYearIsLeap := false
    }
  IO.println ""
  IO.println "《个人所得税法》第11、12条年度汇算清缴窗口与补退税守恒"
  IO.println s!"    - 综合所得(应纳12000元/已预缴9500元/5月15日): 补退={repr (evalSettlementAmount underpaid)} 按期={repr (evalFilingTimeliness underpaid)}"
  IO.println s!"    - 综合所得(应纳12000元/已预缴15000元): 补退={repr (evalSettlementAmount overpaid)}"
  IO.println s!"    - 经营所得(次年4月1日办理): 按期={repr (evalFilingTimeliness bizLate)}"

end CnLaw.Semantics.ComprehensiveIncomeReconciliation
