import CnLaw.Semantics.Social.WorkInjury.ThirdPartyRecognitionAndBenefits

/-! 工伤保险行政案件规定第八条第三款的两件裁判回放。
在仓库根目录运行 `lake env lean --run scripts/judgments/third_party_work_injury.lean`。 -/

open CnLaw.Semantics.ThirdPartyWorkInjury

private def compareResult {α : Type} [DecidableEq α] [Repr α]
    (label : String) (actual expected : α) : IO Bool := do
  let agrees := decide (actual = expected)
  let status := if agrees then "一致" else "差异"
  IO.println s!"[{status}] {label}  实际={repr actual}  预期={repr expected}"
  return agrees

-- 枣庄市市中区法院行政庭公开的工伤医疗费用案。公开稿未列行政案号。
-- 家属已起诉第三人，经办机构援引该诉讼拒付。部分医疗费已实际支付，案情未给出
-- 审核后的逐笔账单分配。法院责令在60日内审核并支付，未直接判给主张的具体金额。
-- 对任意账单数额验证“实付分配待核”这一项；程序判令超出模型输出范围。
-- https://www.sdcourt.gov.cn/lymyfy/402927/402917/8654149/2022071909190033451.pdf
private def zaozhuang (billFen : Nat) (receipt : Option Bool) : PaymentRefusalReview :=
  reviewPaymentRefusal true true ⟨some true, receipt⟩ (.medical billFen none)

example (billFen : Nat) (receipt : Option Bool) : zaozhuang billFen receipt = .needsPaymentEvidence := rfl

-- 金川县法院2021年工伤待遇行政一审案。经办机构依据已获民事赔偿对伤残待遇补差，
-- 其核定理由与“已经起诉第三人”不同。法院撤销核定表并责令重新核定、支付。
-- https://zh.wikisource.org/w/index.php?oldid=4025224
private def jinchuan (suit : Option Bool) : PaymentRefusalReview :=
  reviewPaymentRefusal true false ⟨suit, some true⟩ .nonmedical

example (suit : Option Bool) : jinchuan suit = .outsideParagraph := rfl

def main : IO UInt32 := do
  -- 以原告所举医疗费用总额作一例。部分费用确已支付，各笔分配仍待审核。
  let zaozhuangOk ← compareResult "枣庄：医疗费实际支付的分配待核（法院责令60日内审核并支付）"
    (zaozhuang 25_708_373 (some true)) .needsPaymentEvidence
  let jinchuanOk ← compareResult "金川：按民事赔偿补差超出本款模型范围（法院撤销核定表并责令重核）"
    (jinchuan none) .outsideParagraph
  return if zaozhuangOk && jinchuanOk then 0 else 1
