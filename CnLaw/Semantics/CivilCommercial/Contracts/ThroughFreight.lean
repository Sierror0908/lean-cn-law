import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part004

/-! 《民法典》第832、834、835条。限运输中已经发生的同一货损，
赔偿适用普通货运规则，免责证明结论对相关承运人一致。 -/
namespace CnLaw.Semantics.ThroughFreight

open CnLaw.Generated.CivilCodeContracts in
theorem articles_live :
    sec_832.live "" = true ∧ sec_834.live "" = true ∧ sec_835.live "" = true := by
  decide

inductive Harm where
  | damage | loss
  deriving DecidableEq, Repr

/-- 事实认定已结束。不可抗力因果事实与承运人完成举证分列。
其余四项均指承运人已证明该原因足以免责。 -/
inductive Cause where
  | noDefense
  | forceMajeure (carrierProved : Bool)
  | inherentNature | reasonableWastage | consignorFault | consigneeFault
  deriving DecidableEq, Repr

def Cause.exempts : Cause → Bool
  | .noDefense => false
  | .forceMajeure proved => proved
  | _ => true

/-- n 个不同承运人，一人可以承运多段。none 表示无法定位损失区段。
两人名单表示对同一损失承担连带责任。 -/
def liable {n : Nat} (contract : Fin n) (segment : Option (Fin n)) (cause : Cause) :
    List (Fin n) :=
  if cause.exempts then []
  else match segment with
    | none => [contract]
    | some s => if s = contract then [contract] else [contract, s]

inductive Freight where
  | outside835
  | otherStatute
  | noAmount
  | paymentBarred (fen : Nat)
  | consignorMayRecover (fen : Nat)
  deriving DecidableEq, Repr

/-- 一笔全收或全未收的运费，金额为分。特别法结论交外部核定。 -/
def freight (harm : Harm) (cause : Cause) (special paid : Bool) (fen : Nat) : Freight :=
  match harm, cause with
  | .loss, .forceMajeure _ =>
    if special then .otherStatute
    else if fen = 0 then .noAmount
    else if paid then .consignorMayRecover fen else .paymentBarred fen
  | _, _ => .outside835

/-- 专题入口。范围外不据此判断任一请求权。 -/
def assess {n : Nat} (sameModeThrough : Bool) (contract : Fin n) (segment : Option (Fin n))
    (harm : Harm) (cause : Cause) (special paid : Bool) (fen : Nat) :=
  if sameModeThrough && 2 ≤ n then
    some (liable contract segment cause, freight harm cause special paid fen)
  else none

variable {n : Nat} (a : Fin n) (s : Option (Fin n)) (h : Harm) (c : Cause)
  (special paid : Bool) (fen : Nat)

theorem outside_iff (same : Bool) :
    assess same a s h c special paid fen = none ↔ same = false ∨ n < 2 := by
  cases same <;> simp [assess]

theorem in_scope (two : 2 ≤ n) :
    assess true a s h c special paid fen =
      some (liable a s c, freight h c special paid fen) := by
  simp [assess, two]

theorem liable_iff (x : Fin n) :
    x ∈ liable a s c ↔ c.exempts = false ∧ (x = a ∨ s = some x) := by
  cases s with
  | none => cases hc : c.exempts <;> simp [liable, hc]
  | some b =>
    by_cases hb : b = a <;> cases hc : c.exempts <;> simp [liable, hc, hb, eq_comm]

theorem segment_preserves (b x : Fin n) (hx : x ∈ liable a none c) :
    x ∈ liable a (some b) c := by
  rw [liable_iff] at hx ⊢
  exact ⟨hx.1, Or.inl (hx.2.resolve_right (by simp))⟩

theorem no_duplicate : (liable a s c).Nodup := by
  cases s <;> simp [liable] <;> split <;> simp_all
  split <;> simp <;> grind

theorem joint_iff (b : Fin n) :
    liable a s c = [a, b] ↔ c.exempts = false ∧ s = some b ∧ b ≠ a := by
  cases s with
  | none => simp [liable]; split <;> simp
  | some d =>
    by_cases hd : d = a <;> cases hc : c.exempts <;> simp [liable, hc, hd] <;> grind

theorem exempt_iff :
    liable a s c = [] ↔ c ≠ .noDefense ∧ c ≠ .forceMajeure false := by
  have empty : liable a s c = [] ↔ c.exempts = true := by
    cases s <;> cases hc : c.exempts <;> simp [liable, hc]
    split <;> simp
  rw [empty]
  cases c <;> simp [Cause.exempts]

theorem freight_scope :
    freight h c special paid fen ≠ .outside835 ↔
      h = .loss ∧ ∃ proof, c = .forceMajeure proof := by
  cases h <;> cases c <;> simp [freight]
  cases special <;> cases paid <;> by_cases hz : fen = 0 <;> simp [hz]

theorem special_controls (proof : Bool) :
    freight .loss (.forceMajeure proof) true paid fen = .otherStatute := rfl

theorem zero_freight (proof : Bool) :
    freight .loss (.forceMajeure proof) false paid 0 = .noAmount := rfl

/-- 包括一分钱。举证状态不改变第835条的两种请求权结论。 -/
theorem payment_alternatives (proof : Bool) (positive : 0 < fen) :
    freight .loss (.forceMajeure proof) false false fen = .paymentBarred fen ∧
    freight .loss (.forceMajeure proof) false true fen = .consignorMayRecover fen := by
  simp [freight, Nat.ne_of_gt positive]

theorem force_loss (two : 2 ≤ n) (positive : 0 < fen) :
    assess true a s .loss (.forceMajeure true) false paid fen =
      some ([], if paid then .consignorMayRecover fen else .paymentBarred fen) := by
  rw [in_scope a s _ _ _ _ _ two]
  simp [liable, Cause.exempts, freight, Nat.ne_of_gt positive]

theorem located_loss (b : Fin n) (different : b ≠ a) (positive : 0 < fen) :
    assess true a (some b) .loss .noDefense false true fen =
      some ([a, b], .outside835) ∧
    assess true a (some b) .loss (.forceMajeure true) false true fen =
      some ([], .consignorMayRecover fen) := by
  have two : 2 ≤ n := by
    have : b.val ≠ a.val := fun e => different (Fin.ext e)
    omega
  simp [assess, two, liable, different, Cause.exempts, freight, Nat.ne_of_gt positive]

def demoOutput : IO Unit := do
  let run := fun c => assess true (0 : Fin 2) (some 1) .loss c false true 6000
  IO.println s!"同方式货物联运（甲0签约、乙1段灭失，已收6000分）一般情形 {repr (run .noDefense)}，不可抗力已证明 {repr (run (.forceMajeure true))}"

end CnLaw.Semantics.ThroughFreight
