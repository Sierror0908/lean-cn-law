import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国可再生能源法》电网企业购电与接网费用

2009-12-26 修正，修正决定自 2010-04-01 施行。原文见国家能源局
https://www.nea.gov.cn/2011-11/21/c_131260380.htm

先算第20条同量购电的正差额（整数分），再逐笔判断第21条费用回收及
第24条第3款申请资格。各条独立判断，不以购电有正差额作为接网费用回收条件。
仅刻画本法条文，具体项目适用的定价、结算及补助办法另核。
-/

namespace CnLaw.Semantics.RenewableEnergy
open CnLaw CnLaw.Organization

/-- 区分交易不适用、资格未核定及已算出的差额（可为零）。 -/
@[legal_model] inductive PurchaseResult where
  | outside
  | pending
  | difference (fen : Nat)
  deriving DecidableEq, Repr

/-- 输入已核算的同量费用总额。即使两金额相等，也保留交易资格的核定状态。 -/
@[legal_model] def purchaseGap (gridBuyer renewable art19Price : FactStatus)
    (paidFen conventionalFen : Nat) : PurchaseResult :=
  match gridBuyer.and (renewable.and art19Price) with
  | .negated => .outside
  | .undetermined => .pending
  | .established => .difference (paidFen - conventionalFen)

@[legal_source] def art20 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_014", "2009-12-26", ⟨20, 0⟩, "1"⟩
  quotation := "电网企业依照本法第十九条规定确定的上网电价收购可再生能源电量所发生的费用，高于按照常规能源发电平均上网电价计算所发生费用之间的差额，由在全国范围对销售电量征收可再生能源电价附加补偿。"

@[legal_model] def purchaseRule :
    LegalModel (FactStatus → FactStatus → FactStatus → Nat → Nat → PurchaseResult) :=
  ⟨{ source := art20
     methods := [.literal]
     conclusion := "高于限定电价附加补偿的方向，相等或较低时没有正差额。"
     scopeNote := "仅计算第20条差额，不判断实际拨款或第19条如何定价。"
     assumptions := ["两额以同一电量、同一结算口径核定为非负整数分。"]
     externalFacts := ["买方是否为电网企业、电量是否属可再生能源、购价是否依第19条确定。",
                       "实际购电费用及按常规能源发电平均上网电价核算的费用。"] },
   purchaseGap⟩

/-- 正差额的完整条件和数额，避免把低价购电反向计入。 -/
theorem positive_gap_iff (g r p : FactStatus) (a b d : Nat) :
    (purchaseGap g r p a b = .difference d ∧ 0 < d) ↔
    (g = .established ∧ r = .established ∧ p = .established) ∧ b < a ∧ a = b + d := by
  have facts : g.and (r.and p) = .established ↔
      g = .established ∧ r = .established ∧ p = .established := by
    simp only [FactStatus.and_eq_established_iff]
  rw [← facts]
  unfold purchaseGap
  cases g.and (r.and p) <;> simp <;> omega

theorem zero_gap_iff (a b : Nat) :
    purchaseGap .established .established .established a b = .difference 0 ↔ a ≤ b := by
  change PurchaseResult.difference (a - b) = .difference 0 ↔ _
  simp [Nat.sub_eq_zero_iff_le]

/-- 未核定与已否定分开；任一必要条件被否定即可排除。 -/
theorem purchase_status (g r p : FactStatus) (a b : Nat) :
    (purchaseGap g r p a b = .outside ↔
      g = .negated ∨ r = .negated ∨ p = .negated) ∧
    (purchaseGap g r p a b = .pending ↔
      g ≠ .negated ∧ r ≠ .negated ∧ p ≠ .negated ∧
      (g = .undetermined ∨ r = .undetermined ∨ p = .undetermined)) := by
  cases g <;> cases r <;> cases p <;> simp [purchaseGap, FactStatus.and]

example : purchaseRule.expected .established .established .established 0 1 = .difference 0 ∧
    purchaseRule.expected .established .established .established 1 1 = .difference 0 ∧
    purchaseRule.expected .established .established .established 2 1 = .difference 1 ∧
    purchaseRule.expected .established .established .negated 2 1 = .outside := by decide

/-- 每笔费用分别判断。接网与其他相关费用均须合理。 -/
@[legal_model] structure Expense where
  gridEnterprise : FactStatus
  paidForRenewablePurchase : FactStatus
  connection : FactStatus
  otherRelated : FactStatus
  reasonable : FactStatus

/-- 可计入输电成本并从销售电价回收，不推定已实际回收。 -/
@[legal_model] def mayRecover (e : Expense) : FactStatus :=
  e.gridEnterprise.and (e.paidForRenewablePurchase.and
    ((e.connection.or e.otherRelated).and e.reasonable))

@[legal_source] def art21 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_014", "2009-12-26", ⟨21, 0⟩, "1"⟩
  quotation := "电网企业为收购可再生能源电量而支付的合理的接网费用以及其他合理的相关费用，可以计入电网企业输电成本，并从销售电价中回收。"

@[legal_model] def recoveryRule : LegalModel (Expense → FactStatus) :=
  ⟨{ source := art21
     methods := [.literal]
     conclusion := "两类费用任选其一，合理性和收购目的同时约束两类。"
     scopeNote := "仅第21条许可，不推定企业必须计入或一定回收。"
     assumptions := ["以单笔费用为单位。"]
     externalFacts := ["电网企业身份、为收购可再生能源电量支付、费用类别与合理性。"] },
   mayRecover⟩

theorem recovery_iff (e : Expense) :
    mayRecover e = .established ↔
    e.gridEnterprise = .established ∧ e.paidForRenewablePurchase = .established ∧
    (e.connection = .established ∨ e.otherRelated = .established) ∧
    e.reasonable = .established := by
  simp only [mayRecover, FactStatus.and_eq_established_iff]
  cases e.connection <;> cases e.otherRelated <;> simp [FactStatus.or]

/-- 能否通过销售电价回收须另核；尚未收到款项不能直接作为“不能”的证据。 -/
@[legal_model] def mayApply (e : Expense) (recoverable : FactStatus) : FactStatus :=
  (mayRecover e).and recoverable.not

@[legal_source] def art24p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_014", "2009-12-26", ⟨24, 0⟩, "3"⟩
  quotation := "本法第二十一条规定的接网费用以及其他相关费用，电网企业不能通过销售电价回收的，可以申请可再生能源发展基金补助。"

@[legal_model] def applicationRule : LegalModel (Expense → FactStatus → FactStatus) :=
  ⟨{ source := art24p3
     methods := [.literal, .systematic]
     supporting := [⟨art21, .relatedProvision, "同版第21条限定申请所涉费用范围及合理性。"⟩]
     conclusion := "转引保留第21条费用条件，另须不能通过销售电价回收。"
     scopeNote := "仅申请许可，不决定获批、金额或部分回收时如何分拆。"
     assumptions := ["回收能力与费用判断针对同一笔费用。"]
     externalFacts := ["第21条费用事实、能否通过销售电价回收。"] },
   mayApply⟩

theorem application_iff (e : Expense) (r : FactStatus) :
    mayApply e r = .established ↔
    mayRecover e = .established ∧ r = .negated := by
  rw [mayApply, FactStatus.and_eq_established_iff]
  cases r <;> simp [FactStatus.not]

/-- 即使费用合格，回收能力未明也只能待定；能回收则排除本款申请。 -/
theorem application_boundary (e : Expense) :
    mayApply e .established = .negated ∧
    mayApply e .negated = mayRecover e ∧
    (mayApply e .undetermined = .undetermined ↔ mayRecover e ≠ .negated) := by
  unfold mayApply
  cases mayRecover e <;> decide

example : applicationRule.expected
    ⟨.established, .established, .negated, .established, .established⟩ .negated = .established ∧
    applicationRule.expected
    ⟨.established, .established, .established, .negated, .negated⟩ .negated = .negated ∧
    applicationRule.expected
    ⟨.established, .established, .established, .negated, .established⟩ .undetermined =
      .undetermined := by decide

end CnLaw.Semantics.RenewableEnergy
