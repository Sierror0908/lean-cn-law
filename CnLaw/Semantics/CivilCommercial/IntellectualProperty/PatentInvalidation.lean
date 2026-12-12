import CnLawNational.S.CivilCommercial.S003

/-!
《中华人民共和国专利法》（2020 年修正，2021-06-01 施行）第四十七条。
https://www.cnipa.gov.cn/art/2020/11/23/art_524_171347.html
以涉案专利权已被宣告无效为前提。事实均已查明，时点是事件序号。
-/
namespace CnLaw.Semantics.PatentInvalidation

open CnLawNational.S.CivilCommercial.S003

theorem article47_in_force :
    [Loc.mk s_47 "1" (some 0), Loc.mk s_47 "2" (some 1),
      Loc.mk s_47 "3" (some 2)].all Loc.inForce = true := by decide

inductive CourtInstrument where
  | judgment | mediationStatement
  deriving Repr

inductive Contract where
  | implementationLicence | patentAssignment
  deriving Repr

/-- 侵权裁判、侵权纠纷处理决定或合同。none 表示未完成。
裁判用作出时点加执行用时，排除先执行后作出。其余时点为完成时点。 -/
inductive Matter where
  | court (kind : CourtInstrument) (issued : Nat) (executionDelay : Option Nat)
  | decision (performed enforced : Option Nat)
  | contract (kind : Contract) (performed : Option Nat)
  deriving Repr

def completedBefore (declaration : Nat) (completion : Option Nat) : Bool :=
  completion.any (· < declaration)

def protectedBy47 (d : Nat) : Matter → Bool
  | .court _ issued delay => completedBefore d (delay.map (issued + ·))
  | .decision voluntary forced => completedBefore d voluntary || completedBefore d forced
  | .contract _ completion => completedBefore d completion

theorem court_iff (k : CourtInstrument) (issued d : Nat) (delay : Option Nat) :
    protectedBy47 d (.court k issued delay) = true ↔
      issued < d ∧ ∃ n, delay = some n ∧ issued + n < d := by
  cases delay <;> simp [protectedBy47, completedBefore] <;> omega

theorem decision_iff (d : Nat) (v f : Option Nat) :
    protectedBy47 d (.decision v f) = true ↔
      (∃ t, v = some t ∧ t < d) ∨ (∃ t, f = some t ∧ t < d) := by
  cases v <;> cases f <;> simp [protectedBy47, completedBefore]

theorem contract_iff (k : Contract) (d : Nat) (c : Option Nat) :
    protectedBy47 d (.contract k c) = true ↔ ∃ t, c = some t ∧ t < d := by
  cases c <;> simp [protectedBy47, completedBefore]

/-- 第三款仅核验对应的已付侵权赔偿金、许可使用费或转让费（分）。
零表示没有该项给付。未获第二款保护时不推断返还义务。 -/
inductive Refund where
  | outsideProtection
  | noPayment
  | noAutomaticRefund
  | fullOrPartial (paid : Nat)
  deriving DecidableEq, Repr

structure Effects where
  absentFromStart : Bool
  nonretroactive : Bool
  compensate : Bool
  refund : Refund
  deriving DecidableEq, Repr

/-- badFaith 为专利权人恶意，causedLoss 为所核验行为（有恶意时即该恶意行为）给他人造成损失且因果关系成立，
unfair 为依第二款不返还明显违反公平原则。赔偿与返还分别核验。 -/
def assess (d : Nat) (m : Matter) (paid : Nat) (badFaith causedLoss unfair : Bool) : Effects :=
  let protectedPayment := protectedBy47 d m
  ⟨true, protectedPayment, badFaith && causedLoss,
    if !protectedPayment then .outsideProtection
    else if paid = 0 then .noPayment
    else if unfair then .fullOrPartial paid else .noAutomaticRefund⟩

/-- 只核验第三款候选返还额的数值范围，不代作公平裁量。 -/
def Refund.inRange (amount : Nat) : Refund → Bool
  | .fullOrPartial paid => decide (0 < amount ∧ amount ≤ paid)
  | _ => false

variable (d : Nat) (m : Matter) (paid : Nat) (b l u : Bool)

theorem invalidity_and_protection :
    (assess d m paid b l u).absentFromStart = true ∧
    (assess d m paid b l u).nonretroactive = protectedBy47 d m := ⟨rfl, rfl⟩

theorem compensation_iff :
    (assess d m paid b l u).compensate = true ↔ b = true ∧ l = true := by
  simp [assess]

theorem ordinary_payment (h : protectedBy47 d m = true) (hp : 0 < paid) :
    assess d m paid false l false = ⟨true, true, false, .noAutomaticRefund⟩ := by
  simp [assess, h, Nat.ne_of_gt hp]

theorem performed_contract (k : Contract) (t : Nat) (ht : t < d) (hp : 0 < paid) :
    assess d (.contract k (some t)) paid false l false =
      ⟨true, true, false, .noAutomaticRefund⟩ :=
  ordinary_payment d _ paid l ((contract_iff k d _).2 ⟨t, rfl, ht⟩) hp

theorem outside_iff :
    (assess d m paid b l u).refund = .outsideProtection ↔ protectedBy47 d m = false := by
  cases h : protectedBy47 d m <;> cases paid <;> cases u <;> simp [assess, h]

theorem no_payment (h : protectedBy47 d m = true) :
    (assess d m 0 b l u).refund = .noPayment := by simp [assess, h]

theorem fairness_iff :
    (assess d m paid b l u).refund = .fullOrPartial paid ↔
      protectedBy47 d m = true ∧ 0 < paid ∧ u = true := by
  cases h : protectedBy47 d m <;> cases paid <;> cases u <;> simp [assess, h]

theorem refund_range_iff (amount : Nat) :
    (assess d m paid b l u).refund.inRange amount = true ↔
      protectedBy47 d m = true ∧ u = true ∧ 0 < amount ∧ amount ≤ paid := by
  cases h : protectedBy47 d m <;> cases paid <;> cases u <;>
    simp [assess, h, Refund.inRange] <;> omega

theorem concurrent_remedies (h : protectedBy47 d m = true) (hp : 0 < paid) :
    assess d m paid true true true = ⟨true, true, true, .fullOrPartial paid⟩ := by
  simp [assess, h, Nat.ne_of_gt hp]

def licenceExample (unfair : Bool) : Effects :=
  assess 2 (.contract .implementationLicence (some 1)) 10000000 false false unfair

theorem licence_example :
    licenceExample false = ⟨true, true, false, .noAutomaticRefund⟩ ∧
    licenceExample true = ⟨true, true, false, .fullOrPartial 10000000⟩ := by decide

end CnLaw.Semantics.PatentInvalidation
