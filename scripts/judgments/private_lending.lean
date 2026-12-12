import CnLaw.Semantics.CivilCommercial.Contracts.PrivateLending

/-!
肃州与长乐两件公开裁判的借贷利息争点。运行
`lake env lean --run scripts/judgments/private_lending.lean`。
金额用分，利率用基点，日期用 YYYYMMDD 比较先后。
-/

open CnLaw.Semantics.PrivateLending

private def compareResult {α : Type} [DecidableEq α] [Repr α]
    (label : String) (actual expected : α) : IO Bool := do
  let agrees := decide (actual = expected)
  let status := if agrees then "一致" else "差异"
  IO.println s!"[{status}] {label}  实际={repr actual}  预期={repr expected}"
  return agrees

-- 肃州区法院 2023 年民间借贷案。判决给出本金、起止日、364天和年利率。
-- https://zh.wikisource.org/wiki/Special:PermanentLink/7599045
private def suzhou : IO Bool := do
  let outcome := overdueInterest true .absent .absent 20220911 20230909 365 365 (some true)
  let ruleMatches ← compareResult "肃州：起算日、利率" outcome (.contemporaneousLpr 20220911 365)
  let .contemporaneousLpr _ bps := outcome | return false
  -- 将模型给出的利率代入判决采用的365天年基准。交叉相乘保留精度。
  let principalFen := 2_500_000
  let amountMatches := principalFen * bps * 364 == 91_000 * 10_000 * 365
  IO.println s!"    按判决日数独立复算 910 元：{amountMatches}"
  return ruleMatches && amountMatches

-- 长乐区法院 2022 年民间借贷案。欠条写有数值但未写计息单位。
-- 两次均保留欠条原始事实。第二次另录法院对两名自然人借期内利息约定的认定。
-- https://zh.wikisource.org/wiki/Special:PermanentLink/7725034
private def changle (finding : Option TermRateFinding) (formationLpr : Nat) :
    TermInterestDecision × OverdueDecision :=
  let lprOn := fun day => if day = 20220702 then 370 else formationLpr
  (termInterestWithFinding true true .rateUnresolved finding formationLpr,
   overdueInterestAtWithFinding true .rateUnresolved .absent finding
     20211231 20220702 20221024 lprOn (some true))

example (formationLpr : Nat) :
    changle none formationLpr = (.determineFromEvidence, .determineTermAgreement) ∧
    changle (some .noEnforceableTermRate) formationLpr =
      (.unsupported, .contemporaneousLpr 20220702 370) := ⟨rfl, rfl⟩

def main : IO UInt32 := do
  let suzhouOk ← suzhou
  let changleRaw ← compareResult "长乐：仅凭欠条，借期内利息及逾期计息依据均待认定"
    (changle none 380) (.determineFromEvidence, .determineTermAgreement)
  let changleJudged ← compareResult "长乐：录入法院对借期内利率的认定后核对两项请求"
    (changle (some .noEnforceableTermRate) 380)
    (.unsupported, .contemporaneousLpr 20220702 370)
  return if suzhouOk && changleRaw && changleJudged then 0 else 1
