import CnLaw.Semantics.Shared.LookupProvisionGenerated

/-!
《社会保险法》第 30 条。按同一笔尚未先付的费用评估，金额均为分。
适用法释〔2026〕1号（2026-02-01 起），不推定地方支付标准或侵权责任比例。
-/
namespace CnLaw.Semantics.MedicalAdvance

/-- 仅计依法应由侵权第三人负担的部分。部分支付时须另行核实剩余部分确属不支付。
无法确定第三人是已核实的事实，不等于缺资料。 -/
inductive Liability where
  | outsideShare
  | paidInFull
  | nonpayment (unpaid : Nat)
  | unidentified (unpaid : Nat)
  | unresolved

structure Claim where
  /-- 已核实为基本医保参保人因第三人侵权伤病，费用符合第 28 条。 -/
  coveredTort : Bool
  workInjury : Bool
  workFundDue : Bool
  publicHealthDue : Bool
  abroad : Bool
  liability : Liability
  /-- 已收参保地书面申请、必要告知和票据等证据，依法审核通过。 -/
  procedureComplete : Bool
  /-- 按统筹地区规定对未付部分核定的相应金额。 -/
  assessed : Option Nat
  selfPaidAtSettlement : Bool

def inScope (c : Claim) : Bool :=
  c.coveredTort && !c.workInjury && !c.workFundDue && !c.publicHealthDue && !c.abroad

/-- none 表示待核或手续未齐。零为本路径无须先付，不判断普通待遇。 -/
def advance (c : Claim) : Option Nat :=
  if inScope c then
    match c.liability with
    | .outsideShare | .paidInFull => some 0
    | .unresolved => none
    | .nonpayment u | .unidentified u =>
      if c.procedureComplete && u > 0 then c.assessed.filter (· ≤ u) else none
  else some 0

/-- 实付后的同笔事实，先核实个人是否已从侵权第三人处取得相应赔偿。 -/
inductive Outcome where
  /-- 个人未获相应赔偿，有关部门尚未定责。 -/
  | pendingLiability
  /-- 个人未获相应赔偿，有关部门已定责，金额为实付中按责任应偿还的部分。 -/
  | determined (share : Nat)
  /-- 个人已从侵权第三人处取得相应赔偿，金额为核实应退部分，无须以有关部门定责为前提。 -/
  | compensated (share : Nat)
  /-- 获赔事实或对应份额未核清。 -/
  | unresolved

inductive Recovery where
  | review
  | noDisbursement
  | awaitLiability
  | noShare
  | demandThirdParty (fen : Nat)
  | personalRefund (fen : Nat)
  deriving Repr, DecidableEq

/-- 首次追偿分流，尚无退还或清偿。不得将核定数当作实付数。 -/
def recovery (c : Claim) (actual : Option Nat) (o : Outcome) : Recovery :=
  match actual with
  | none => .review
  | some 0 => .noDisbursement
  | some (n+1) =>
    if (advance c).any (n+1 ≤ ·) then
      match o with
      | .unresolved => .review
      | .pendingLiability => .awaitLiability
      | .determined s =>
        if s = 0 then .noShare else if s ≤ n+1 then .demandThirdParty s else .review
      | .compensated s =>
        if s = 0 then .noShare else if s ≤ n+1 then .personalRefund s else .review
    else .review

theorem scope_iff (c : Claim) :
    inScope c = true ↔ c.coveredTort = true ∧ c.workInjury = false ∧
      c.workFundDue = false ∧ c.publicHealthDue = false ∧ c.abroad = false := by
  simp [inScope, and_assoc]

theorem excluded (c : Claim) (h : inScope c = false) : advance c = some 0 := by
  simp [advance, h]

theorem no_duplicate (c : Claim)
    (h : c.liability = .paidInFull ∨ c.liability = .outsideShare) :
    advance c = some 0 := by
  rcases h with h | h <;> simp [advance, h]

theorem self_payment_irrelevant (c : Claim) (b : Bool) :
    advance { c with selfPaidAtSettlement := b } = advance c := rfl

theorem unpaid_branches (c : Claim) (u : Nat) (h : inScope c = true)
    (hu : c.liability = .nonpayment u ∨ c.liability = .unidentified u) :
    advance c = if c.procedureComplete && u > 0 then c.assessed.filter (· ≤ u) else none := by
  rcases hu with hu | hu <;> simp [advance, h, hu]

theorem review_iff (c : Claim) :
    advance c = none ↔ inScope c = true ∧ (c.liability = .unresolved ∨
      ∃ u, (c.liability = .nonpayment u ∨ c.liability = .unidentified u) ∧
        (c.procedureComplete = false ∨ u = 0 ∨ c.assessed = none ∨
          ∃ a, c.assessed = some a ∧ u < a)) := by
  cases hs : inScope c <;> cases hl : c.liability <;>
    simp [advance, hs, hl] <;> cases hp : c.procedureComplete <;>
    cases ha : c.assessed <;> simp <;> omega

theorem advance_iff (c : Claim) (a : Nat) (ha : 0 < a) :
    advance c = some a ↔ inScope c = true ∧ c.procedureComplete = true ∧
      c.assessed = some a ∧ ∃ u, (c.liability = .nonpayment u ∨
        c.liability = .unidentified u) ∧ a ≤ u := by
  cases hs : inScope c <;> cases hl : c.liability <;>
    simp [advance, hs, hl, Ne.symm (Nat.ne_of_gt ha)] <;>
    cases hp : c.procedureComplete <;> cases hx : c.assessed <;>
    simp <;> omega

theorem zero_assessment (c : Claim) (u : Nat) (hu : 0 < u)
    (h : inScope c = true) (hp : c.procedureComplete = true)
    (hl : c.liability = .nonpayment u ∨ c.liability = .unidentified u)
    (ha : c.assessed = some 0) : advance c = some 0 := by
  rw [unpaid_branches c u h hl]
  simp [hp, hu, ha, Option.filter]

theorem zero_and_one_fen (c : Claim) (h : inScope c = true)
    (hp : c.procedureComplete = true)
    (hu : c.liability = .nonpayment 1 ∨ c.liability = .unidentified 1) :
    advance { c with assessed := some 0 } = some 0 ∧
    advance { c with assessed := some 1 } = some 1 ∧
    advance { c with assessed := some 2 } = none := by
  unfold inScope at h
  rcases hu with hu | hu <;> simp [advance, inScope, h, hu, hp, Option.filter]

theorem actual_boundary (c : Claim) (o : Outcome) (n : Nat) :
    recovery c none o = .review ∧ recovery c (some 0) o = .noDisbursement ∧
    ((advance c).any (n+1 ≤ ·) = false → recovery c (some (n+1)) o = .review) := by
  exact ⟨rfl, rfl, fun h => by simp [recovery, h]⟩

theorem demand_iff (c : Claim) (actual : Option Nat) (o : Outcome) (s : Nat) :
    recovery c actual o = .demandThirdParty s ↔ o = .determined s ∧ 0 < s ∧
      ∃ p a, actual = some p ∧ advance c = some a ∧ s ≤ p ∧ p ≤ a := by
  cases actual with
  | none => simp [recovery]
  | some p =>
    cases p <;> cases o <;> simp [recovery] <;>
      cases h : advance c <;> simp [Option.any] <;> (repeat' split) <;> (try simp_all) <;> omega

theorem after_payment (c : Claim) (n a s : Nat)
    (h : advance c = some a) (hp : n+1 ≤ a) :
    recovery c (some (n+1)) .pendingLiability = .awaitLiability ∧
    recovery c (some (n+1)) .unresolved = .review ∧
    recovery c (some (n+1)) (.compensated s) =
      (if s = 0 then .noShare else if s ≤ n+1 then .personalRefund s else .review) ∧
    recovery c (some (n+1)) (.determined 0) = .noShare ∧
    (n+1 < s → recovery c (some (n+1)) (.determined s) = .review) := by
  simp [recovery, h, Option.any, hp]
  intro hs
  simp [Nat.ne_of_gt (by omega : s > 0), Nat.not_le.mpr hs]

theorem provisions_pinned :
    (CorpusPosition.pinPath "social_insurance_law" ⟨28, 0⟩ []).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law" ⟨30, 0⟩ [1, 1]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law" ⟨30, 0⟩ [1, 2]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law" ⟨30, 0⟩ [1, 3]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law" ⟨30, 0⟩ [1, 4]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law" ⟨30, 0⟩ [2]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" ⟨2, 0⟩ [1]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" ⟨2, 0⟩ [2]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" ⟨3, 0⟩ []).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" ⟨10, 0⟩ [1]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" ⟨11, 0⟩ [1]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" ⟨12, 0⟩ []).isSome := by
  decide

private def sample (l : Liability) : Claim :=
  match l with
  | .paidInFull => ⟨true, false, false, false, false, l, false, none, false⟩
  | _ => ⟨true, false, false, false, false, l, true, some 300000, true⟩

theorem acceptance :
    advance (sample (.nonpayment 300000)) = some 300000 ∧
    advance (sample .paidInFull) = some 0 ∧
    advance (sample (.unidentified 300000)) = some 300000 ∧
    recovery (sample (.nonpayment 300000)) (some 300000) (.determined 300000) =
      .demandThirdParty 300000 ∧
    recovery (sample (.unidentified 300000)) (some 300000) .pendingLiability =
      .awaitLiability ∧
    recovery (sample (.nonpayment 300000)) (some 300000) (.compensated 300000) =
      .personalRefund 300000 := by decide

def demoOutput : IO Unit := do
  let c := sample (.nonpayment 300000)
  IO.println s!"《社会保险法》第30条（分）拒付时核定 {repr (advance c)}，第三人付清 {repr (advance (sample .paidInFull))}，基金实付后 {repr (recovery c (some 300000) (.determined 300000))}"

end CnLaw.Semantics.MedicalAdvance
