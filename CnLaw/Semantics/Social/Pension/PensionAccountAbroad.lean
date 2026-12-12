import CnLaw.Generated.Social.SocialInsuranceLaw
import CnLaw.Generated.Social.SocialInsuranceLawImplementation

/-!
# 离境定居后的职工基本养老保险个人账户

《社会保险法》（2018 年修正）第 14 条与人社部令第 13 号第 6 条第 1 款。
输入为经核实的事实，不从年龄、居留许可、户籍、文书名称或材料上传时间推定。
-/
namespace CnLaw.Semantics.PensionAccountAbroad

def sources : List Loc :=
  [⟨Generated.SocialInsuranceLaw.sec_14, "", none⟩,
   ⟨Generated.SocialInsuranceLawImplementation.sec_6, "1", some 0⟩]

theorem sources_valid : sources.all Loc.valid = true := by decide

/-- `none` 表示未核实，`some false` 表示已核实不成立。文书字段只记合格且顺序正确的文书。 -/
structure Case where
  employeeBasicPension : Option Bool := none
  settledAbroad : Option Bool := none
  /-- 离境定居时尚未达到法定领取基本养老金的条件，不以未到法定退休年龄代替。 -/
  beforeEligibilityAtDeparture : Option Bool := none
  /-- 本次核验时尚未达到法定领取条件且未开始领取待遇。此为模型范围，不为第 6 条增设条件。 -/
  preBenefitAtAssessment : Option Bool := none
  lostChineseNationality : Option Bool := none
  /-- 丧失国籍后，本人在离境时或离境后书面申请终止职工基本养老保险关系。 -/
  writtenApplicationAtOrAfterDeparture : Option Bool := none
  /-- 经办机构收件后书面告知保留账户的权利及终止关系的后果，两项内容均须具备。 -/
  writtenNoticeAfterReceipt : Option Bool := none
  /-- 本人在收到上述告知后书面确认，不以原申请代替。 -/
  personalWrittenConfirmationAfterNotice : Option Bool := none
  /-- 经办核定的个人账户储存额，单位为分。不是统筹基金余额。 -/
  balanceFen : Option Nat := none
  deriving Repr

inductive Outcome where
  /-- 已核实不适用本模型，不判断其他待遇或支取路径。 -/
  | outOfScope
  | needsReview
  | retain
  /-- 终止关系并向本人一次性支付，作为同一个结果，不另作部分支付。 -/
  | terminateAndPay (fen : Nat)
  deriving DecidableEq, Repr

private def requireFact (fact : Option Bool) (negative positive : Outcome) : Outcome :=
  match fact with
  | none => .needsReview
  | some false => negative
  | some true => positive

private def payBalance (balance : Option Nat) : Outcome :=
  match balance with
  | none => .needsReview
  | some fen => .terminateAndPay fen

/-- 按范围、国籍及法定文书顺序判断。此前一步已核实不成立时，不使用后续材料补足。 -/
def assess (c : Case) : Outcome :=
  requireFact c.employeeBasicPension .outOfScope <|
  requireFact c.settledAbroad .outOfScope <|
  requireFact c.beforeEligibilityAtDeparture .outOfScope <|
  requireFact c.preBenefitAtAssessment .outOfScope <|
  requireFact c.lostChineseNationality .retain <|
  requireFact c.writtenApplicationAtOrAfterDeparture .retain <|
  requireFact c.writtenNoticeAfterReceipt .retain <|
  requireFact c.personalWrittenConfirmationAfterNotice .retain <|
  payBalance c.balanceFen

private theorem requireFact_pay_iff (fact : Option Bool) (negative positive : Outcome)
    (fen : Nat) (h : negative ≠ .terminateAndPay fen) :
    requireFact fact negative positive = .terminateAndPay fen ↔
      fact = some true ∧ positive = .terminateAndPay fen := by
  cases fact with
  | none => simp [requireFact]
  | some b => cases b <;> simp [requireFact, h]

private theorem requireFact_review_iff (fact : Option Bool) (negative positive : Outcome)
    (h : negative ≠ .needsReview) :
    requireFact fact negative positive = .needsReview ↔
      fact = none ∨ fact = some true ∧ positive = .needsReview := by
  cases fact with
  | none => simp [requireFact]
  | some b => cases b <;> simp [requireFact, h]

private theorem payBalance_pay_iff (balance : Option Nat) (fen : Nat) :
    payBalance balance = .terminateAndPay fen ↔ balance = some fen := by
  cases balance <;> simp [payBalance]

private theorem payBalance_review_iff (balance : Option Nat) :
    payBalance balance = .needsReview ↔ balance = none := by
  cases balance <;> simp [payBalance]

/-- 本模型只处理在达到法定领取条件前离境定居、且当前仍处于领取条件达成前的职工参保账户。 -/
def InScope (c : Case) : Prop :=
  c.employeeBasicPension = some true ∧ c.settledAbroad = some true ∧
  c.beforeEligibilityAtDeparture = some true ∧ c.preBenefitAtAssessment = some true

/-- 国籍及三道文书条件全部核实。 -/
def Completed (c : Case) : Prop :=
  c.lostChineseNationality = some true ∧ c.writtenApplicationAtOrAfterDeparture = some true ∧
  c.writtenNoticeAfterReceipt = some true ∧ c.personalWrittenConfirmationAfterNotice = some true

theorem terminate_and_pay_iff (c : Case) (fen : Nat) :
    assess c = .terminateAndPay fen ↔ InScope c ∧ Completed c ∧ c.balanceFen = some fen := by
  simp [assess, requireFact_pay_iff, payBalance_pay_iff, InScope, Completed, and_assoc]

theorem needs_review_iff (c : Case) : assess c = .needsReview ↔
    c.employeeBasicPension = none ∨ c.employeeBasicPension = some true ∧
    (c.settledAbroad = none ∨ c.settledAbroad = some true ∧
    (c.beforeEligibilityAtDeparture = none ∨ c.beforeEligibilityAtDeparture = some true ∧
    (c.preBenefitAtAssessment = none ∨ c.preBenefitAtAssessment = some true ∧
    (c.lostChineseNationality = none ∨ c.lostChineseNationality = some true ∧
    (c.writtenApplicationAtOrAfterDeparture = none ∨ c.writtenApplicationAtOrAfterDeparture = some true ∧
    (c.writtenNoticeAfterReceipt = none ∨ c.writtenNoticeAfterReceipt = some true ∧
    (c.personalWrittenConfirmationAfterNotice = none ∨
      c.personalWrittenConfirmationAfterNotice = some true ∧ c.balanceFen = none))))))) := by
  simp [assess, requireFact_review_iff, payBalance_review_iff]

theorem out_of_scope (c : Case) :
    (c.employeeBasicPension = some false → assess c = .outOfScope) ∧
    (c.employeeBasicPension = some true → c.settledAbroad = some false → assess c = .outOfScope) ∧
    (c.employeeBasicPension = some true → c.settledAbroad = some true →
      c.beforeEligibilityAtDeparture = some false → assess c = .outOfScope) ∧
    (c.employeeBasicPension = some true → c.settledAbroad = some true →
      c.beforeEligibilityAtDeparture = some true → c.preBenefitAtAssessment = some false →
      assess c = .outOfScope) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    simp [assess, requireFact, h]
  · intro h₁ h₂
    simp [assess, requireFact, h₁, h₂]
  · intro h₁ h₂ h₃
    simp [assess, requireFact, h₁, h₂, h₃]
  · intro h₁ h₂ h₃ h₄
    simp [assess, requireFact, h₁, h₂, h₃, h₄]

theorem retain_if_nationality_kept (c : Case) (scope : InScope c)
    (h : c.lostChineseNationality = some false) : assess c = .retain := by
  rcases scope with ⟨h₁, h₂, h₃, h₄⟩
  simp [assess, requireFact, h₁, h₂, h₃, h₄, h]

theorem retain_if_no_application (c : Case) (scope : InScope c)
    (lost : c.lostChineseNationality = some true)
    (h : c.writtenApplicationAtOrAfterDeparture = some false) : assess c = .retain := by
  rcases scope with ⟨h₁, h₂, h₃, h₄⟩
  simp [assess, requireFact, h₁, h₂, h₃, h₄, lost, h]

theorem retain_if_no_notice (c : Case) (scope : InScope c)
    (lost : c.lostChineseNationality = some true)
    (applied : c.writtenApplicationAtOrAfterDeparture = some true)
    (h : c.writtenNoticeAfterReceipt = some false) : assess c = .retain := by
  rcases scope with ⟨h₁, h₂, h₃, h₄⟩
  simp [assess, requireFact, h₁, h₂, h₃, h₄, lost, applied, h]

theorem retain_if_no_confirmation (c : Case) (scope : InScope c)
    (lost : c.lostChineseNationality = some true)
    (applied : c.writtenApplicationAtOrAfterDeparture = some true)
    (notified : c.writtenNoticeAfterReceipt = some true)
    (h : c.personalWrittenConfirmationAfterNotice = some false) : assess c = .retain := by
  rcases scope with ⟨h₁, h₂, h₃, h₄⟩
  simp [assess, requireFact, h₁, h₂, h₃, h₄, lost, applied, notified, h]

theorem zero_or_one_fen (c : Case) (scope : InScope c) (completed : Completed c) :
    (c.balanceFen = some 0 → assess c = .terminateAndPay 0) ∧
    (c.balanceFen = some 1 → assess c = .terminateAndPay 1) :=
  ⟨fun h => (terminate_and_pay_iff c 0).mpr ⟨scope, completed, h⟩,
   fun h => (terminate_and_pay_iff c 1).mpr ⟨scope, completed, h⟩⟩

def applicationOnlyExample : Case where
  employeeBasicPension := some true
  settledAbroad := some true
  beforeEligibilityAtDeparture := some true
  preBenefitAtAssessment := some true
  lostChineseNationality := some true
  writtenApplicationAtOrAfterDeparture := some true
  writtenNoticeAfterReceipt := some false
  personalWrittenConfirmationAfterNotice := some false
  balanceFen := some (80_000 * 100)

def completedExample : Case :=
  { applicationOnlyExample with
    writtenNoticeAfterReceipt := some true
    personalWrittenConfirmationAfterNotice := some true }

theorem application_only_retains_80000_yuan : assess applicationOnlyExample = .retain := rfl

theorem notified_and_confirmed_pays_80000_yuan :
    assess completedExample = .terminateAndPay 8_000_000 := rfl

example : assess { completedExample with preBenefitAtAssessment := some false } = .outOfScope := rfl

end CnLaw.Semantics.PensionAccountAbroad
