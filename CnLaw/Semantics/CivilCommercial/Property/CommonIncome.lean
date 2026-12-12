import Init.Omega

/-!
# 共有部分经营收益（《民法典》第282、283条，区分所有权司法解释第14条第2款）

限已确认属于相关业主共有的部分及其经营收入。金额以分为单位。先核算归属，再由外部
依法确定可分配额。另行核对擅自经营时的民事用途请求，不从共有或请求权推导现金分配。
-/

namespace CnLaw.Semantics.CommonIncome

/-- 第282条。支出及合理性未核定，或成本超过收入，均留待审查。 -/
def netIncome (gross : Nat) (cost : Option Nat) : Option Nat :=
  match cost with
  | none => none
  | some c => if c ≤ gross then some (gross - c) else none

theorem net_income_iff (gross net : Nat) (cost : Option Nat) :
    netIncome gross cost = some net ↔ ∃ c, cost = some c ∧ c + net = gross := by
  cases cost with
  | none => simp [netIncome]
  | some c =>
    simp [netIncome]
    omega

theorem net_review_iff (gross : Nat) (cost : Option Nat) :
    netIncome gross cost = none ↔ cost = none ∨ ∃ c, cost = some c ∧ gross < c := by
  cases cost <;> simp [netIncome]

theorem cost_boundaries (gross : Nat) :
    netIncome gross (some 0) = some gross ∧ netIncome gross (some gross) = some 0 ∧
    netIncome gross (some (gross + 1)) = none := by
  simp [netIncome]

/-- 第283条。明确有效且可用比例表达的约定直接给出权重。仅在确认无约定或内容
不明确时输入同一单位的专有部分面积。待查或本模型无法表示的约定走 pending。 -/
inductive Basis where
  | pending
  | agreed (weights : List Nat)
  | absent (areas : List Nat)
  | unclear (areas : List Nat)

def Basis.weights : Basis → Option (List Nat)
  | .pending => none
  | .agreed ws => some ws
  | .absent areas | .unclear areas => if 0 ∈ areas then none else some areas

/-- 第 i 位业主的精确份额为 numerators[i] / denominator 分。 -/
structure Allocation where
  denominator : Nat
  numerators : List Nat
  deriving DecidableEq, Repr

/-- 名册完整性、身份编号、顺序对应和用途决定效力须事先核实。 -/
def allocate (gross : Nat) (cost amount : Option Nat) (owners : List Nat) (basis : Basis) :
    Option Allocation := do
  let net ← netIncome gross cost
  let a ← amount
  let ws ← basis.weights
  if a ≤ net ∧ owners.Nodup ∧ ws.length = owners.length ∧ 0 < ws.sum then
    some ⟨ws.sum, ws.map (a * ·)⟩
  else none

/-- 接受分配的充要条件与按原名册顺序的每项计算式。 -/
theorem allocation_iff (gross : Nat) (cost amount : Option Nat) (owners : List Nat)
    (basis : Basis) (out : Allocation) :
    allocate gross cost amount owners basis = some out ↔
      ∃ net a ws, netIncome gross cost = some net ∧ amount = some a ∧
        basis.weights = some ws ∧ a ≤ net ∧ owners.Nodup ∧ ws.length = owners.length ∧
        0 < ws.sum ∧ out = ⟨ws.sum, ws.map (a * ·)⟩ := by
  unfold allocate
  cases netIncome gross cost <;> cases amount <;> cases basis.weights <;> simp
  simp only [and_assoc, eq_comm]

theorem agreed_allocation (gross c a : Nat) (owners ws : List Nat)
    (budget : c + a ≤ gross) (unique : owners.Nodup) (size : ws.length = owners.length)
    (positive : 0 < ws.sum) :
    allocate gross (some c) (some a) owners (.agreed ws) =
      some ⟨ws.sum, ws.map (a * ·)⟩ := by
  exact (allocation_iff ..).2 ⟨gross - c, a, ws,
    (net_income_iff ..).2 ⟨c, rfl, by omega⟩, rfl, rfl, by omega, unique, size, positive, rfl⟩

theorem area_fallback (gross : Nat) (cost amount : Option Nat) (owners areas : List Nat) :
    allocate gross cost amount owners (.absent areas) =
      allocate gross cost amount owners (.unclear areas) ∧
    allocate gross cost amount owners (.absent areas) =
      if 0 ∈ areas then none else allocate gross cost amount owners (.agreed areas) := by
  constructor
  · rfl
  · by_cases h : 0 ∈ areas <;> simp [allocate, Basis.weights, h] <;>
      cases netIncome gross cost <;> cases amount <;> rfl

theorem pending_blocks (gross : Nat) (cost amount : Option Nat) (owners : List Nat)
    (basis : Basis) :
    allocate gross none amount owners basis = none ∧
    allocate gross cost none owners basis = none ∧
    allocate gross cost amount owners .pending = none := by
  unfold allocate
  cases netIncome gross cost <;> cases amount <;> simp [Basis.weights, netIncome]

theorem invalid_inputs_block (gross : Nat) (cost amount : Option Nat) (owners : List Nat)
    (basis : Basis) (bad : owners = [] ∨ ¬ owners.Nodup ∨ basis.weights = none ∨
      (∃ ws, basis.weights = some ws ∧ (ws.length ≠ owners.length ∨ ws.sum = 0)) ∨
      (∃ net a, netIncome gross cost = some net ∧ amount = some a ∧ net < a)) :
    allocate gross cost amount owners basis = none := by
  cases h : allocate gross cost amount owners basis with
  | none => rfl
  | some out =>
    obtain ⟨net, a, ws, hn, ha, hw, le, unique, size, pos, _⟩ := (allocation_iff ..).1 h
    rcases bad with rfl | dup | missing | ⟨ws', hw', invalid⟩ | ⟨net', a', hn', ha', over⟩
    · simp at size
      simp [size] at pos
    · exact (dup unique).elim
    · simp [hw] at missing
    · have : ws' = ws := Option.some.inj (hw'.symm.trans hw)
      subst ws'
      omega
    · have : net' = net := Option.some.inj (hn'.symm.trans hn)
      have : a' = a := Option.some.inj (ha'.symm.trans ha)
      omega

/-- 即使净额为零，也能区分合法的零分配和超出净额一分的输入。 -/
theorem full_allocation_boundary (gross c : Nat) (owners ws : List Nat)
    (within : c ≤ gross) (unique : owners.Nodup) (size : ws.length = owners.length)
    (positive : 0 < ws.sum) :
    allocate gross (some c) (some (gross - c)) owners (.agreed ws) =
      some ⟨ws.sum, ws.map ((gross - c) * ·)⟩ ∧
    allocate gross (some c) (some (gross - c + 1)) owners (.agreed ws) = none := by
  constructor
  · exact agreed_allocation _ _ _ _ _ (by omega) unique size positive
  · simp [allocate, netIncome, within, Nat.not_succ_le_self]

private theorem sum_scaled (a : Nat) (ws : List Nat) :
    (ws.map (a * ·)).sum = a * ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [ih, Nat.mul_add]

private theorem member_le_sum (n : Nat) (ns : List Nat) (h : n ∈ ns) : n ≤ ns.sum := by
  induction ns with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rw [List.sum_cons]
    rcases h with rfl | h
    · omega
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- 任意获准分配的非空名册：分母为正，每人一份，合计恰为可分配额，每份不超额。
未分配余额与成本加回后，恰好还原经营收入。 -/
theorem conservation (gross : Nat) (cost amount : Option Nat) (owners : List Nat)
    (basis : Basis) (out : Allocation) (ok : allocate gross cost amount owners basis = some out) :
    owners ≠ [] ∧ 0 < out.denominator ∧ out.numerators.length = owners.length ∧
    ∃ c a balance, cost = some c ∧ amount = some a ∧ c + a + balance = gross ∧
      out.numerators.sum = a * out.denominator ∧
      ∀ n ∈ out.numerators, n ≤ a * out.denominator := by
  obtain ⟨net, a, ws, hn, ha, _, le, _, size, pos, rfl⟩ := (allocation_iff ..).1 ok
  obtain ⟨c, hc, eq⟩ := (net_income_iff ..).1 hn
  refine ⟨?_, pos, by simpa using size, c, a, net - a, hc, ha, by omega, sum_scaled a ws, ?_⟩
  · intro empty
    simp [empty] at size
    simp [size] at pos
  · intro n h
    rw [← sum_scaled a ws]
    exact member_le_sum n _ h

inductive Use where
  | maintenanceFund
  | other (jointlyDecided : Bool)

/-- 仅表示第14条第2款的请求及成本举证责任。金额待核时保留举证责任。
outside 表示前提未齐，不推断其他救济的成败。 -/
inductive Claim where
  | outside
  | operatorMustProveOutlayAndReasonableness (netFen : Option Nat)
  deriving DecidableEq, Repr

def useClaim (unauthorizedBusiness rightHolderRequest : Bool) (use : Use)
    (gross : Nat) (cost : Option Nat) : Claim :=
  let permitted := match use with
    | .maintenanceFund => true
    | .other decided => decided
  if unauthorizedBusiness && rightHolderRequest && permitted then
    .operatorMustProveOutlayAndReasonableness (netIncome gross cost)
  else .outside

theorem use_claim_iff (unauthorized request : Bool) (use : Use) (gross : Nat)
    (cost net : Option Nat) :
    useClaim unauthorized request use gross cost = .operatorMustProveOutlayAndReasonableness net ↔
    unauthorized = true ∧ request = true ∧
    (use = .maintenanceFund ∨ use = .other true) ∧ netIncome gross cost = net := by
  cases use with
  | maintenanceFund => cases unauthorized <;> cases request <;> simp [useClaim]
  | other d => cases d <;> cases unauthorized <;> cases request <;> simp [useClaim]

theorem unassessed_cost_claim (gross : Nat) :
    useClaim true true .maintenanceFund gross none = .operatorMustProveOutlayAndReasonableness none ∧
    useClaim true true (.other false) gross none = .outside := by
  exact ⟨rfl, rfl⟩

theorem elevator_example :
    netIncome 10000000 (some 2000000) = some 8000000 ∧
    allocate 10000000 (some 2000000) (some 8000000) [1,2] (.absent [1,3]) =
      some ⟨4, [8000000,24000000]⟩ ∧
    allocate 10000000 (some 2000000) (some 8000000) [1,2] (.agreed [1,1]) =
      some ⟨2, [8000000,8000000]⟩ := by decide

theorem one_fen_example :
    allocate 1 (some 0) (some 1) [1,2] (.unclear [1,2]) = some ⟨3, [1,2]⟩ ∧
    allocate 1 (some 0) (some 1) [1,2] (.agreed [0,1]) = some ⟨1, [0,1]⟩ ∧
    allocate 1 (some 0) (some 1) [1,2] (.absent [0,1]) = none := by decide

private def displayFen : Option Nat → String
  | none => "待核"
  | some n => s!"{n}分"

private def display : Option Allocation → String
  | none => "待核"
  | some out => String.intercalate "、" (out.numerators.map fun n =>
      if n % out.denominator = 0 then s!"{n / out.denominator}分"
      else s!"{n}/{out.denominator}分")

def demoOutput : IO Unit := do
  let gross := 10000000
  let cost := some 2000000
  let split := allocate gross cost (some 8000000) [1,2]
  IO.println s!"共有部分经营收益（第282、283条）净额 {displayFen (netIncome gross cost)}"
  IO.println s!"  全额可分配时，按面积 {display (split (.absent [1,3]))}，按等分约定 {display (split (.agreed [1,1]))}"
  IO.println s!"  一分钱按面积 {display (allocate 1 (some 0) (some 1) [1,2] (.unclear [1,2]))}"
  match useClaim true true .maintenanceFund gross none with
  | .outside => IO.println "  本项用途请求的前提未齐"
  | .operatorMustProveOutlayAndReasonableness net =>
    IO.println s!"  擅自经营，请求补充专项维修资金。行为人须证明成本支出及合理性，金额{displayFen net}"

end CnLaw.Semantics.CommonIncome
