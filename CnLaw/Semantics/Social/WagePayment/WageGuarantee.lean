import Lean
import CnLaw.Generated.Social.ConstructionWageGuarantee

/-!
《工程建设领域农民工工资保证金规定》（人社部发〔2021〕65号）第20条。
仅评估施工总承包单位一次实际使用后的完整履行记录（至少观察至期限届满）。
第19条支付事实及第29条适用分类由外部核实。金额为分，工作日从使用起
按外部核实的口径计数，0 可表示当即履行。未提供记录表示截至届满未履行。
-/

namespace CnLaw.Semantics.WageGuarantee

inductive Regime where
  | newProject
  | ongoingWithoutDeposit
  | legacy
  deriving DecidableEq

/-- 现金原已足额，期间无其他本金变动。paid 为截至该日累计补入本金。 -/
structure Payment where
  day : Nat
  paid : Nat

/-- 范围以外部已核实的等价类编码，同码当且仅当担保范围相同。 -/
structure Letter where
  scope : Nat
  amount : Nat

/-- 记录已核实的新银行保函。开立在先，提供可缺失。 -/
structure Issue where
  opened : Nat
  letter : Letter
  delivered : Option Nat

inductive Record where
  | cash (required : Nat) (payment : Option Payment)
  | bank (original : Letter) (replacement : Option Issue)

def Record.base : Record → Nat
  | .cash required _ => required
  | .bank original _ => original.amount

/-- 数据矛盾与逾期履行分开。 -/
def coherent : Record → Bool
  | .bank _ (some i) =>
    decide (0 < i.letter.amount) && (i.delivered.all fun d => decide (i.opened ≤ d))
  | _ => true

/-- 第20条第2款末句，仅判断因开立新函而失效这一事由。 -/
def superseded (replacement : Option Issue) (asOf : Nat) : Bool :=
  replacement.any fun i => decide (i.opened ≤ asOf)

def fulfilled (used : Nat) : Record → Bool
  | .cash required payment => payment.any fun p =>
    decide (p.day ≤ 10 ∧ required ≤ required - used + p.paid)
  | .bank original replacement => replacement.any fun i =>
    i.delivered.any fun d =>
      decide (d ≤ 10 ∧ i.letter.scope = original.scope ∧ i.letter.amount = original.amount)

/-- none 表示旧制、未使用或输入无效。some 仅评价第20条的按期履行。 -/
def assess (r : Regime) (used : Nat) (record : Record) : Option Bool :=
  if r ≠ .legacy ∧ 0 < used ∧ used ≤ record.base ∧ coherent record = true then
    some (fulfilled used record)
  else none

theorem invalid_issue_iff (o n : Letter) (a d : Nat) :
    coherent (.bank o (some ⟨a, n, some d⟩)) = false ↔ n.amount = 0 ∨ d < a := by
  simp [coherent]
  grind

theorem excluded_iff (r : Regime) (u : Nat) (x : Record) :
    assess r u x = none ↔ r = .legacy ∨ u = 0 ∨ x.base < u ∨ coherent x = false := by
  simp [assess, ite_eq_right_iff]
  grind

theorem cash_iff (r : Regime) (u b : Nat) (p : Payment) :
    assess r u (.cash b (some p)) = some true ↔
      r ≠ .legacy ∧ 0 < u ∧ u ≤ b ∧ p.day ≤ 10 ∧ u ≤ p.paid := by
  simp [assess, Record.base, coherent, fulfilled]
  grind

theorem cash_missing (r : Regime) (u b : Nat) (hr : r ≠ .legacy) (hu : 0 < u) (hb : u ≤ b) :
    assess r u (.cash b none) = some false := by
  simp [assess, hr, hu, hb, Record.base, coherent, fulfilled]

theorem bank_iff (r : Regime) (u : Nat) (o n : Letter) (a d : Nat) :
    assess r u (.bank o (some ⟨a, n, some d⟩)) = some true ↔
      r ≠ .legacy ∧ 0 < u ∧ u ≤ o.amount ∧ a ≤ d ∧ d ≤ 10 ∧
        n.scope = o.scope ∧ n.amount = o.amount := by
  simp [assess, Record.base, coherent, fulfilled]
  grind

theorem bank_missing (r : Regime) (u : Nat) (o : Letter)
    (hr : r ≠ .legacy) (hu : 0 < u) (hb : u ≤ o.amount) :
    assess r u (.bank o none) = some false := by
  simp [assess, hr, hu, hb, Record.base, coherent, fulfilled]

theorem opened_only (r : Regime) (u : Nat) (o n : Letter) (a : Nat)
    (hr : r ≠ .legacy) (hu : 0 < u) (hb : u ≤ o.amount) (hn : 0 < n.amount) :
    assess r u (.bank o (some ⟨a, n, none⟩)) = some false := by
  simp [assess, hr, hu, hb, hn, Record.base, coherent, fulfilled]

theorem superseded_iff (i : Issue) (t : Nat) :
    superseded (some i) t = true ↔ i.opened ≤ t := by
  simp [superseded]

theorem no_opening (t : Nat) : superseded none t = false := by rfl

theorem residual_fails (r : Regime) (u : Nat) (o : Letter) (a d scope : Nat)
    (hr : r ≠ .legacy) (hu : 0 < u) (hb : u < o.amount) (had : a ≤ d) :
    assess r u (.bank o (some ⟨a, ⟨scope, o.amount - u⟩, some d⟩)) = some false := by
  simp [assess, hr, hu, Nat.le_of_lt hb, had, Record.base, coherent, fulfilled]
  grind

example : assess .newProject 8000000
    (.bank ⟨1, 30000000⟩ (some ⟨10, ⟨1, 22000000⟩, some 10⟩)) = some false := by decide

example : assess .newProject 8000000
    (.bank ⟨1, 30000000⟩ (some ⟨10, ⟨1, 30000000⟩, some 10⟩)) = some true := by decide

end CnLaw.Semantics.WageGuarantee

/-!
《工程建设领域农民工工资保证金规定》第 12、13 条（人社部发〔2021〕65号）。
限已核定适用本规定的施工总承包单位。两款分别核验，不推断地方浮动办法。
-/

namespace CnLaw.Semantics.WageGuarantee

/-- 仅计总包存储或提交银行保函后，在对应管理地区承建工程连续无欠薪的完整年数。 -/
inductive RecordAfter where
  | neither
  | deposited (years : Nat)
  | bankGuarantee (years : Nat)
  deriving DecidableEq, Repr

def cleanYears : RecordAfter → Nat
  | .neither => 0
  | .deposited n | .bankGuarantee n => n

inductive Relief where
  | noTrigger
  | reduce
  | reduceOrExempt
  deriving DecidableEq, Repr

/-- 第 12 条第 1 款。两项制度均指按要求落实。免存未获采用时仍须降低比例。 -/
def relief (record : RecordAfter) (newProject realName dedicatedAccount : Bool) : Relief :=
  if newProject && decide (2 ≤ cleanYears record) then
    if decide (3 ≤ cleanYears record) && realName && dedicatedAccount then .reduceOrExempt
    else .reduce
  else .noTrigger

inductive Increase where
  | noTrigger
  | half
  | doubleRate
  deriving DecidableEq, Repr

/-- 第 12 条第 2 款。前项限办理前两年内在管理地区承建工程发生工资拖欠；
后项专指因拖欠农民工工资被纳入严重失信主体名单。两项并见时取较强下限。 -/
def increase (localArrearsInPriorTwoYears listedForMigrantWageArrears : Bool) : Increase :=
  if listedForMigrantWageArrears then .doubleRate
  else if localArrearsInPriorTwoYears then .half
  else .noTrigger

/-- 第 13 条的适用基准由外部提供。两比例预先通分，分母为任意正整数。
零存储另走免存判断，不作为普通调整比例通过。 -/
structure Rates where
  denominator : Nat
  positive : 0 < denominator
  base : Nat
  proposed : Nat

inductive Limit where
  | atMostHalf
  | atLeastOneAndHalf
  | atLeastDouble
  deriving DecidableEq, Repr

def Relief.limit : Relief → Option Limit
  | .noTrigger => none
  | .reduce | .reduceOrExempt => some .atMostHalf

def Increase.limit : Increase → Option Limit
  | .noTrigger => none
  | .half => some .atLeastOneAndHalf
  | .doubleRate => some .atLeastDouble

/-- 仅检验触发的相对幅度。通分后交叉相乘，不舍入半个单位。 -/
def meets (l : Limit) (r : Rates) : Bool :=
  decide (0 < r.base ∧ 0 < r.proposed) && match l with
    | .atMostHalf => decide (2 * r.proposed ≤ r.base)
    | .atLeastOneAndHalf => decide (3 * r.base ≤ 2 * r.proposed)
    | .atLeastDouble => decide (2 * r.base ≤ r.proposed)

theorem relief_none_iff (r : RecordAfter) (n i a : Bool) :
    (relief r n i a).limit = none ↔ n = false ∨ cleanYears r < 2 := by
  cases n <;> simp [relief] <;> (repeat' split) <;> simp_all [Relief.limit] <;> omega

theorem relief_limit_iff (r : RecordAfter) (n i a : Bool) :
    (relief r n i a).limit = some .atMostHalf ↔ n = true ∧ 2 ≤ cleanYears r := by
  unfold relief
  split <;> (try split) <;> simp_all [Relief.limit]

theorem exemption_iff (r : RecordAfter) (n i a : Bool) :
    relief r n i a = .reduceOrExempt ↔
      n = true ∧ 3 ≤ cleanYears r ∧ i = true ∧ a = true := by
  cases n <;> simp [relief] <;> (repeat' split) <;> simp_all [and_assoc] <;> omega

theorem neither_no_relief (n i a : Bool) : relief .neither n i a = .noTrigger := by
  simp [relief, cleanYears]

theorem two_years (i a : Bool) :
    relief (.deposited 2) true i a = .reduce ∧
    relief (.bankGuarantee 2) true i a = .reduce := by
  simp [relief, cleanYears]

theorem three_years (k : Nat) :
    relief (.deposited (k+3)) true true true = .reduceOrExempt ∧
    relief (.bankGuarantee (k+3)) true true true = .reduceOrExempt := by
  simp [relief, cleanYears]

theorem increase_none_iff (p s : Bool) :
    (increase p s).limit = none ↔ p = false ∧ s = false := by
  cases p <;> cases s <;> decide

theorem increase_half_iff (p s : Bool) :
    (increase p s).limit = some .atLeastOneAndHalf ↔ p = true ∧ s = false := by
  cases p <;> cases s <;> decide

theorem increase_double_iff (p s : Bool) :
    (increase p s).limit = some .atLeastDouble ↔ s = true := by
  cases p <;> cases s <;> decide

theorem zero_rejected (l : Limit) (r : Rates) (h : r.base = 0 ∨ r.proposed = 0) :
    meets l r = false := by
  rcases h with h | h <;> simp [meets, h]

theorem reduction_iff (r : Rates) (hb : 0 < r.base) (hp : 0 < r.proposed) :
    meets .atMostHalf r = true ↔ r.proposed + r.proposed ≤ r.base := by
  simp [meets, hb, hp, Nat.two_mul]

theorem half_increase_iff (r : Rates) (hb : 0 < r.base) (hp : 0 < r.proposed) :
    meets .atLeastOneAndHalf r = true ↔ 2 * (r.proposed - r.base) ≥ r.base := by
  simp [meets, hb, hp]
  omega

theorem double_iff (r : Rates) (hb : 0 < r.base) (hp : 0 < r.proposed) :
    meets .atLeastDouble r = true ↔ r.proposed - r.base ≥ r.base := by
  simp [meets, hb, hp]
  omega

theorem doubled_implies_half_increase (r : Rates) (h : meets .atLeastDouble r = true) :
    meets .atLeastOneAndHalf r = true := by
  simp [meets] at *
  omega

/-- 任意正基准通分到两倍分母后，三个临界点均可达，向违规方向移动一单位均失败。 -/
theorem sharp_limits (d b : Nat) (hd : 0 < d) (hb : 0 < b) :
    let rates := fun p => Rates.mk (2*d) (by omega) (2*b) p
    meets .atMostHalf (rates b) = true ∧ meets .atMostHalf (rates (b+1)) = false ∧
    meets .atLeastOneAndHalf (rates (3*b)) = true ∧
    meets .atLeastOneAndHalf (rates (3*b-1)) = false ∧
    meets .atLeastDouble (rates (4*b)) = true ∧
    meets .atLeastDouble (rates (4*b-1)) = false := by
  simp [meets]
  omega

end CnLaw.Semantics.WageGuarantee
