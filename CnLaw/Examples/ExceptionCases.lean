import CnLaw.Kernel.RulePair
import CnLaw.Semantics.CivilCommercial.Succession.Basic

namespace CnLaw.Semantics.ExceptionCases

open CnLaw.RulePair

/-! Labour Contract Law (2012 amendment, effective 2013-07-01), Arts. 42(4), 44(1), 45.
Consider one fixed-term contract and its expiry date. Pregnancy is the only Art. 42
ground under consideration. Assume no independent ground for ending the contract. -/
structure ExpiryFacts where
  termReached : Bool
  pregnant : Bool
  deriving Repr, DecidableEq

inductive ContractEffect where | endsAtExpiry | continuesAtExpiry
  deriving Repr, DecidableEq

def expiryRule : Rule ExpiryFacts ContractEffect :=
  ⟨(·.termReached), (·.pregnant), .endsAtExpiry⟩

def extensionRule : Rule ExpiryFacts ContractEffect :=
  ⟨fun f => f.termReached && f.pregnant, fun _ => false, .continuesAtExpiry⟩

def expiryCheck (f : ExpiryFacts) : Result :=
  assess expiryRule extensionRule f (· != ·) .neither

/-- Translation fixture: apply each article alone and vary the priority of Art. 45.
Both raw effects refer to the status of the very same contract at the expiry date. -/
def unlinkedExpiry (f : ExpiryFacts) (priority : Priority) : Result :=
  assess { expiryRule with blocked := fun _ => false } extensionRule f (· != ·) priority

theorem priority_restores_expiry (f : ExpiryFacts) :
    unlinkedExpiry f .right = expiryCheck f := by
  cases f with
  | mk t p => cases t <;> cases p <;> rfl

theorem expiry_routes (t p : Bool) :
    expiryCheck ⟨t, p⟩ = if t then (if p then .onlyRight else .onlyLeft) else .noEffect := by
  cases t <;> cases p <;> rfl

theorem extension_has_own_premises (f : ExpiryFacts) :
    extensionRule.active f = true ↔ f.termReached = true ∧ f.pregnant = true := by
  simp [Rule.active, extensionRule]

/-! Positive control from the archived phase-one Art. 1121(2) translation.
The two rule instances concern opposite directions for one pair. When both are
active, neither direction has priority. Require two distinct persons who could
inherit from each other, died in one event and have no established order of death. -/
open CnLaw.Semantics.Succession

structure DisasterFacts where
  first : DisasterPerson
  second : DisasterPerson
  mutualHeirs : Bool
  sameEvent : Bool
  orderUnknown : Bool
  deriving Repr, DecidableEq

def jointPremises (f : DisasterFacts) : Bool :=
  f.first.id != f.second.id && f.mutualHeirs && f.sameEvent && f.orderUnknown

inductive StrictOrder where | firstBeforeSecond | secondBeforeFirst
  deriving Repr, DecidableEq

def earlierRules (before : DisasterPerson → DisasterPerson → Bool) :
    Rule DisasterFacts StrictOrder × Rule DisasterFacts StrictOrder :=
  (⟨fun f => jointPremises f && before f.first f.second, fun _ => false, .firstBeforeSecond⟩,
   ⟨fun f => jointPremises f && before f.second f.first, fun _ => false, .secondBeforeFirst⟩)

def orderCheck (before : DisasterPerson → DisasterPerson → Bool) (f : DisasterFacts) : Result :=
  let rules := earlierRules before
  assess rules.1 rules.2 f (· != ·) .neither

theorem historical_conflict_iff (f : DisasterFacts) :
    orderCheck diesBeforeLiteral f = .conflict ↔
      jointPremises f = true ∧ f.first.hasOtherHeirs = false ∧ f.second.hasOtherHeirs = false := by
  simp [orderCheck, earlierRules, conflict_iff, Rule.active, diesBeforeLiteral, and_assoc,
    and_left_comm, and_comm]

def pairedEarlier (a b : DisasterPerson) : Bool :=
  decide (resolveDeathOrderLiteral a b = some .firstDiesEarlier)

theorem corrected_pair_consistent (f : DisasterFacts) : orderCheck pairedEarlier f ≠ .conflict := by
  intro h
  simp [orderCheck, conflict_iff, earlierRules, Rule.active, pairedEarlier] at h
  exact art1121_literal_never_mutual_predecease f.first f.second ⟨h.1.2, h.2.2⟩

/--
**制度反例（《民法典》第1121条第2款 + 第1127条 + 第1152条：“离异父子同亡导致前夫遗产流向前妻”）**：
假定父母已离异、均未再婚、无有效遗嘱或遗赠扶养协议（第1123条）、无丧失或放弃继承权情形（第1124—1125条），
父亲与未婚无子女的儿子在同一事件中死亡且难以确定死亡先后顺序：
- 情形 A（父亲无其他继承人，儿子有生母即前妻）：推定父亲先死，儿子继承 100% 后依第1152条由前妻转继承；
- 情形 B（父亲仅有第二顺位亲兄弟姐妹）：虽触发“都有其他继承人、辈份不同长辈先死”，
  但因儿子作为第一顺位优先继承并直接排除第二顺位，父亲 100% 遗产依然经儿子转继承归前妻；
- 情形 C（父亲仍有一位第一顺位父母即祖父/祖母）：前妻仍通过儿子转继承分走父亲遗产的 1/2。
-/
theorem art1121_divorced_father_son_estate_to_ex_wife :
    let fatherNoHeir : DisasterPerson :=
      { id := "父亲(无其他继承人)", hasOtherHeirs := false, generation := 1 }
    let fatherWithSiblings : DisasterPerson :=
      { id := "父亲(仅有亲兄弟姐妹)", hasOtherHeirs := true, generation := 1 }
    let fatherWithParent : DisasterPerson :=
      { id := "父亲(仍有祖父)", hasOtherHeirs := true, generation := 1 }
    let son : DisasterPerson :=
      { id := "儿子(生母为前妻)", hasOtherHeirs := true, generation := 2 }
    let fatherCaseNoHeir : FamilyCase :=
      { spouseId := none
        children := [.mk "儿子" true []]
        livingParentIds := []
        widowedInLawIds := []
        hasFetus := false
        siblings := []
        grandparentIds := [] }
    let fatherCaseWithSiblings : FamilyCase :=
      { spouseId := none
        children := [.mk "儿子" true []]
        livingParentIds := []
        widowedInLawIds := []
        hasFetus := false
        siblings := [{ personId := "父亲亲弟", aliveAndEligible := true, nephewNieceIds := [] }]
        grandparentIds := [] }
    let fatherCaseWithParent : FamilyCase :=
      { spouseId := none
        children := [.mk "儿子" true []]
        livingParentIds := ["祖父"]
        widowedInLawIds := []
        hasFetus := false
        siblings := []
        grandparentIds := [] }
    let sonCase : FamilyCase :=
      { spouseId := none
        children := []
        livingParentIds := ["前妻(儿子生母)"]
        widowedInLawIds := []
        hasFetus := false
        siblings := []
        grandparentIds := [] }
    let outNoHeir := statutoryDistribute fatherCaseNoHeir
    let outSib := statutoryDistribute fatherCaseWithSiblings
    let outPar := statutoryDistribute fatherCaseWithParent
    let outSon := statutoryDistribute sonCase
    resolveDeathOrderLiteral fatherNoHeir son = some .firstDiesEarlier ∧
    resolveDeathOrderLiteral fatherWithSiblings son = some .firstDiesEarlier ∧
    resolveDeathOrderLiteral fatherWithParent son = some .firstDiesEarlier ∧
    outNoHeir.secondOrderShares = [] ∧
    outSib.secondOrderShares = [] ∧
    outPar.secondOrderShares = [] ∧
    outSon.secondOrderShares = [] ∧
    (outNoHeir.firstOrderShares.map (fun (k, s) => (k, Frac.eqv s Frac.one))) = [("儿子", true)] ∧
    (outSib.firstOrderShares.map (fun (k, s) => (k, Frac.eqv s Frac.one))) = [("儿子", true)] ∧
    (outPar.firstOrderShares.map (fun (k, s) => (k, Frac.eqv s ⟨1, 2, by omega⟩))) = [("祖父", true), ("儿子", true)] ∧
    (outSon.firstOrderShares.map (fun (k, s) => (k, Frac.eqv s Frac.one))) = [("前妻(儿子生母)", true)] := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [statutoryDistribute, directBranchPersons, countEffective, fetusSlot,
      distributeLinealList, distributeLinealListWeights,
      distributeLinealWeights, LinealDescendant.hasEffectiveLeaf,
      fetusReserveShare, Frac.eqv, Frac.one, Frac.divNat, Frac.mul]

end CnLaw.Semantics.ExceptionCases
