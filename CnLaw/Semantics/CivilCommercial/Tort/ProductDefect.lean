import CnLaw.Generated.CivilCommercial.CivilCodeTort

/-!
民法典第1202至1206条（2021年1月1日起施行）。
已认定产品存在缺陷。损害、危险及其因果关系分别由外部认定。
限于单一缺陷成因和一方实际赔偿，不计算多因分摊、重复受偿或惩罚性赔偿。
-/

namespace CnLaw.Semantics.ProductDefect

theorem source_paragraphs_live :
    Generated.CivilCodeTort.sec_1202.live "1" = true ∧
    Generated.CivilCodeTort.sec_1203.live "1" = true ∧
    Generated.CivilCodeTort.sec_1203.live "2" = true ∧
    Generated.CivilCodeTort.sec_1204.live "1" = true ∧
    Generated.CivilCodeTort.sec_1205.live "1" = true ∧
    Generated.CivilCodeTort.sec_1206.live "1" = true ∧
    Generated.CivilCodeTort.sec_1206.live "2" = true := by decide

inductive Party where
  | producer
  | seller
  deriving DecidableEq, Repr

/-- 已确认缺陷致损时，缺陷的成因可以尚未查明。 -/
inductive Cause where
  | producerCaused
  | sellerFault
  | thirdPartyFault
  | unresolved
  deriving DecidableEq, Repr

inductive Injury where
  | none
  | caused (cause : Cause)
  deriving DecidableEq, Repr

inductive Request where
  | compensate
  | avertDanger
  deriving DecidableEq, Repr

/-- 初次对外请求的对象。第1202、1203条的赔偿与第1205条的预防请求可并存。 -/
def initialClaim (injury : Injury) (danger : Bool) (_target : Party) : Request → Bool
  | .compensate => match injury with
    | .none => false
    | .caused _ => true
  | .avertDanger => danger

theorem compensation_iff (i : Injury) (danger : Bool) (target : Party) :
    initialClaim i danger target .compensate = true ↔ i ≠ .none := by
  cases i <;> simp [initialClaim]

theorem both_targets (i : Injury) (danger : Bool) (req : Request) :
    initialClaim i danger .producer req = initialClaim i danger .seller req := by
  cases req <;> rfl

theorem danger_only (target : Party) :
    initialClaim .none true target .avertDanger = true ∧
    initialClaim .none true target .compensate = false := ⟨rfl, rfl⟩

theorem coexist (c : Cause) (target : Party) :
    initialClaim (.caused c) true target .compensate = true ∧
    initialClaim (.caused c) true target .avertDanger = true := ⟨rfl, rfl⟩

inductive Recovery where
  | noRoute
  | againstProducer
  | againstSeller
  | againstThirdParty
  | checkCause
  | inconsistentPayment
  deriving DecidableEq, Repr

/-- 第1203条第2款、第1204条。paidBy 记录实际赔偿方，不能用被请求方代替。 -/
def recourse (injury : Injury) (paidBy : Option Party) : Recovery :=
  match injury, paidBy with
  | _, none => .noRoute
  | .none, some _ => .inconsistentPayment
  | .caused .unresolved, some _ => .checkCause
  | .caused .thirdPartyFault, some _ => .againstThirdParty
  | .caused .producerCaused, some .seller => .againstProducer
  | .caused .sellerFault, some .producer => .againstSeller
  | .caused _, some _ => .noRoute

theorem before_payment (i : Injury) : recourse i none = .noRoute := by cases i <;> rfl

theorem producer_iff (i : Injury) (p : Option Party) :
    recourse i p = .againstProducer ↔ i = .caused .producerCaused ∧ p = some .seller := by
  cases i with
  | none => cases p <;> simp [recourse]
  | caused c => cases c <;> cases p with
    | none => simp [recourse]
    | some a => cases a <;> simp [recourse]

theorem seller_iff (i : Injury) (p : Option Party) :
    recourse i p = .againstSeller ↔ i = .caused .sellerFault ∧ p = some .producer := by
  cases i with
  | none => cases p <;> simp [recourse]
  | caused c => cases c <;> cases p with
    | none => simp [recourse]
    | some a => cases a <;> simp [recourse]

theorem third_party_iff (i : Injury) (p : Option Party) :
    recourse i p = .againstThirdParty ↔ i = .caused .thirdPartyFault ∧ p ≠ none := by
  cases i with
  | none => cases p <;> simp [recourse]
  | caused c => cases c <;> cases p with
    | none => simp [recourse]
    | some a => cases a <;> simp [recourse]

theorem payment_review (a : Party) :
    recourse .none (some a) = .inconsistentPayment ∧
    recourse (.caused .unresolved) (some a) = .checkCause := ⟨rfl, rfl⟩

/-- 召回措施引起、由被侵权人支出的必要费用。待核金额与已核零分分开。 -/
inductive Recall where
  | noRecall
  | pendingCost
  | verified (fen : Nat)
  deriving DecidableEq, Repr

structure Response where
  timely : Bool
  effective : Bool
  /-- 已认定延误或措施不力导致损害扩大。 -/
  expansionCaused : Bool
  recallStatus : Recall
  deriving DecidableEq, Repr

/-- none 表示未发生投入流通后发现缺陷的情形。下列补救、扩损及费用规则同时适用于生产者、销售者。 -/
def duty (discovery : Option Response) : Bool := discovery.isSome

def expandedLiability : Option Response → Bool
  | none => false
  | some r => (!r.timely || !r.effective) && r.expansionCaused

def recallCosts : Option Response → Recall
  | none => .noRecall
  | some r => r.recallStatus

theorem duty_iff (d : Option Response) : duty d = true ↔ d ≠ none := by
  cases d <;> simp [duty]

theorem expanded_iff (r : Response) :
    expandedLiability (some r) = true ↔
      (r.timely = false ∨ r.effective = false) ∧ r.expansionCaused = true := by
  simp [expandedLiability]

theorem necessary_cost_iff (d : Option Response) (n : Nat) :
    recallCosts d = .verified n ↔ ∃ r, d = some r ∧ r.recallStatus = .verified n := by
  cases d <;> simp [recallCosts]

theorem prompt_recall (n : Nat) :
    let d := some (Response.mk true true false (.verified n))
    duty d = true ∧ expandedLiability d = false ∧ recallCosts d = .verified n := by
  exact ⟨rfl, rfl, rfl⟩

theorem recall_boundaries :
    recallCosts none = .noRecall ∧
    recallCosts (some ⟨false, false, false, .pendingCost⟩) ≠ .verified 0 ∧
    recallCosts (some ⟨true, true, false, .verified 0⟩) = .verified 0 ∧
    recallCosts (some ⟨true, true, false, .verified 1⟩) = .verified 1 := by decide

theorem carrier_fault :
    let i := Injury.caused .thirdPartyFault
    initialClaim i false .producer .compensate = true ∧
    initialClaim i false .seller .compensate = true ∧
    recourse i none = .noRoute ∧
    recourse i (some .seller) = .againstThirdParty := by decide

def demoOutput : IO Unit := do
  let i := Injury.caused .thirdPartyFault
  IO.println s!"缺陷产品（第1203至1206条）可向销售者索赔 {initialClaim i false .seller .compensate}，销售者赔偿后 {repr (recourse i (some .seller))}，及时召回必要费用（分）{repr (recallCosts (some ⟨true, true, false, .verified 1⟩))}"

end CnLaw.Semantics.ProductDefect
