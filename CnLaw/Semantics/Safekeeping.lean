import CnLaw.Kernel.Organization

/-!
《中华人民共和国民法典》（2021-01-01 施行）第889、897、898条。
限有效保管合同，排除第893条未告知致损等独立事由。事实及证据评价由外部提供。
-/

namespace CnLaw.Semantics.Safekeeping

open CnLaw.Organization

/-- 依次输入约定、补充协议、相关条款或交易习惯确定的保管费（分）。
首项 none 表示没有约定或约定不明，后两项 none 表示该步骤已穷尽而无结果。 -/
structure Fees where
  agreed : Option Nat
  supplement : Option Nat
  termsOrUsage : Option Nat

/-- 第889条第2款衔接第510条。零表示明确无偿，三步皆无结果才依法视为无偿。 -/
def feeFen (f : Fees) : Nat :=
  f.agreed.getD (f.supplement.getD (f.termsOrUsage.getD 0))

theorem agreed_priority (n : Nat) (s t : Option Nat) :
    feeFen ⟨some n, s, t⟩ = n := rfl

theorem supplement_priority (n : Nat) (t : Option Nat) :
    feeFen ⟨none, some n, t⟩ = n := rfl

theorem terms_or_default (t : Option Nat) :
    feeFen ⟨none, none, t⟩ = t.getD 0 := rfl

theorem gratuitous_iff (f : Fees) :
    feeFen f = 0 ↔ f.agreed = some 0 ∨
      (f.agreed = none ∧ (f.supplement = some 0 ∨
        (f.supplement = none ∧ (f.termsOrUsage = some 0 ∨ f.termsOrUsage = none)))) := by
  obtain ⟨a, s, t⟩ := f
  cases a <;> cases s <;> cases t <;> simp [feeFen]

structure Incident where
  during : Bool
  damagedOrLost : Bool
  causedByPoorCare : Bool

def inScope (i : Incident) : Bool :=
  i.during && i.damagedOrLost && i.causedByPoorCare

/-- 举证终结时，保管人就两项消极事实的证明结果。 -/
structure Evidence where
  noIntent : FactStatus
  noGrossNegligence : FactStatus

inductive Liability where
  | outside
  | exempt
  | liable
  deriving DecidableEq, Repr

def liability (i : Incident) (f : Fees) (e : Evidence) : Liability :=
  if inScope i then
    if feeFen f = 0 ∧ e.noIntent.and e.noGrossNegligence = .established then
      .exempt
    else .liable
  else .outside

theorem outside_iff (i : Incident) (f : Fees) (e : Evidence) :
    liability i f e = .outside ↔
      i.during = false ∨ i.damagedOrLost = false ∨ i.causedByPoorCare = false := by
  unfold liability inScope
  split <;> simp_all <;> grind

theorem exempt_iff (i : Incident) (f : Fees) (e : Evidence) :
    liability i f e = .exempt ↔ inScope i = true ∧ feeFen f = 0 ∧
      e.noIntent = .established ∧ e.noGrossNegligence = .established := by
  simp [liability, FactStatus.and_eq_established_iff] <;> grind

theorem liable_iff (i : Incident) (f : Fees) (e : Evidence) :
    liability i f e = .liable ↔ inScope i = true ∧
      (0 < feeFen f ∨ e.noIntent ≠ .established ∨ e.noGrossNegligence ≠ .established) := by
  simp [liability, FactStatus.and_eq_established_iff, Nat.pos_iff_ne_zero] <;> grind

/-- 货币、有价证券和其他贵重物品合并为同一类，声明状态由外部认定。 -/
inductive Item where
  | ordinary
  | valuable (declared : Bool)
  deriving DecidableEq

/-- 第二项只标记第898条的一般物品赔偿选择权，不计算赔偿额。 -/
def assess (i : Incident) (f : Fees) (e : Evidence) (item : Item) : Liability × Bool :=
  let l := liability i f e
  (l, decide (l = .liable ∧ item = .valuable false))

theorem item_independent (i : Incident) (f : Fees) (e : Evidence) (x y : Item) :
    (assess i f e x).1 = (assess i f e y).1 := rfl

theorem ordinary_option_iff (i : Incident) (f : Fees) (e : Evidence) (x : Item) :
    (assess i f e x).2 = true ↔ liability i f e = .liable ∧ x = .valuable false := by
  simp [assess]

/-- 同一事故和证据下，从法定无偿改为任意正额约定，何时改变责任？ -/
theorem fee_switch_iff (i : Incident) (e : Evidence) (n : Nat) (hn : 0 < n) :
    liability i ⟨none, none, none⟩ e ≠ liability i ⟨some n, none, none⟩ e ↔
      inScope i = true ∧ e.noIntent = .established ∧ e.noGrossNegligence = .established := by
  cases h : inScope i <;>
    simp [liability, h, feeFen, Nat.ne_of_gt hn, FactStatus.and_eq_established_iff]

def exampleCase (fee : Option Nat) : Liability × Bool :=
  assess ⟨true, true, true⟩ ⟨fee, none, none⟩ ⟨.established, .established⟩ (.valuable false)

theorem ordinary_negligence_example :
    exampleCase none = (.exempt, false) ∧ exampleCase (some 5000) = (.liable, true) := by
  decide

def demoOutput : IO Unit := do
  IO.println "《民法典》第889、897、898条：已证明仅一般过失，贵重物品未声明（责任，可按一般物品赔偿）"
  IO.println s!"    视为无偿 {repr (exampleCase none)}，约定50元 {repr (exampleCase (some 5000))}"

end CnLaw.Semantics.Safekeeping
