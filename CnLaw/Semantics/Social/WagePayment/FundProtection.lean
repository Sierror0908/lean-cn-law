import CnLaw.Generated.Social.MigrantWorkerWagePaymentRegulation
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-!
《保障农民工工资支付条例》（国务院令第724号，2020年5月1日起施行）第33条。
仅核验本条禁令。资金性质、项目归属、执行目的和法律例外须经外部核定。
-/
namespace CnLaw.Semantics.WageFundProtection

def source : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest?
    Generated.MigrantWorkerWagePaymentRegulation.sec_33 [1]

theorem source_exists : source.isSome = true := by decide

inductive ProtectedKind where
  | specialAccount
  | wageDeposit
  deriving Repr, DecidableEq

/-- 项目编号在同一核验范围内唯一。保函兑付不在输入范围内。 -/
inductive Fund where
  /-- 仅指已核定的专项资金，不能仅凭账户名称推定全额受保护。 -/
  | protectedFunds (kind : ProtectedKind) (project : Nat)
  | ordinary
  deriving Repr, DecidableEq

inductive Purpose where
  /-- 工资对应的实际提供劳动项目，不能仅按雇主识别。 -/
  | migrantWages (workProject : Nat)
  | other
  deriving Repr, DecidableEq

/-- 划拨金额按整数分记录。第33条不审查余额是否足够，也不计算可执行额。 -/
inductive Measure where
  | seal
  | freeze
  | transfer (balanceFen requestedFen : Nat)
  deriving Repr, DecidableEq

inductive Decision where
  | prohibited
  | outsideBan
  | referToOtherLaw
  | needsReview
  deriving Repr, DecidableEq

/-- 三种措施适用相同限制。none 表示待核，some true 仅指已核定另有法律规定
适用于该措施与该笔资金。转由其他法律判断或本条未禁止均不构成执行授权。 -/
def assess (_measure : Measure) (fund : Option Fund) (purpose : Option Purpose)
    (otherLaw : Option Bool) : Decision :=
  match fund with
  | none => .needsReview
  | some .ordinary => .outsideBan
  | some (.protectedFunds _ project) =>
    match otherLaw with
    | some true => .referToOtherLaw
    | _ =>
      match purpose with
      | none => .needsReview
      | some (.migrantWages work) =>
        if project = work then .outsideBan
        else if otherLaw = some false then .prohibited else .needsReview
      | some .other => if otherLaw = some false then .prohibited else .needsReview

variable (m : Measure) (k : ProtectedKind) (p q : Nat) (purpose : Option Purpose)
  (law : Option Bool)

theorem prohibition_iff (fund : Option Fund) :
    assess m fund purpose law = .prohibited ↔
      law = some false ∧ ∃ kind project, fund = some (.protectedFunds kind project) ∧
        (purpose = some .other ∨
          ∃ work, purpose = some (.migrantWages work) ∧ project ≠ work) := by
  rcases fund with _ | (_ | _) <;> simp [assess]
  rcases law with _ | (_ | _) <;> rcases purpose with _ | (_ | _) <;>
    simp [and_assoc] <;> grind

theorem cross_project (hne : p ≠ q) :
    assess m (some (.protectedFunds k p)) (some (.migrantWages q)) (some false) =
      .prohibited := by
  simp [assess, hne]

theorem same_project (b : Option Bool) (h : b ≠ some true) :
    assess m (some (.protectedFunds k p)) (some (.migrantWages p)) b = .outsideBan := by
  rcases b with _ | (_ | _) <;> simp_all [assess]

theorem other_purpose :
    assess m (some (.protectedFunds k p)) (some .other) (some false) = .prohibited := rfl

theorem applicable_other_law :
    assess m (some (.protectedFunds k p)) purpose (some true) = .referToOtherLaw := rfl

theorem ordinary_fund : assess m (some .ordinary) purpose law = .outsideBan := rfl

theorem unknown_fund : assess m none purpose law = .needsReview := rfl

theorem pending_iff :
    assess m (some (.protectedFunds k p)) purpose law = .needsReview ↔
      law ≠ some true ∧
        (purpose = none ∨ (law = none ∧ purpose ≠ some (.migrantWages p))) := by
  rcases law with _ | (_ | _) <;> rcases purpose with _ | (_ | _) <;>
    simp [assess] <;> grind

example : assess (.transfer 20000000 5000000) (some (.protectedFunds .specialAccount 1))
    (some (.migrantWages 2)) (some false) = .prohibited := by decide

end CnLaw.Semantics.WageFundProtection
