import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic

/-!
# 企业破产法修订草案二次审议稿 · 第81条第1款一般决议

依据2026年8月28日全国人大常委会法工委公布的征求意见稿。
对每个事项，先按草案第76条等核实每名债权人的表决权以及可计入的债权额。
以下处理一项无特别表决规则的一般决议。每人一行，出席、赞成和债权额使用现有模型。
-/
namespace CnLaw.Research.BankruptcyDraft20260828

open CnLaw.Semantics.Bankruptcy

structure Ballot where
  eligibleForMotion : Bool
  vote : Voter

def electorate (ballots : List Ballot) : List Voter :=
  (ballots.filter (·.eligibleForMotion)).map (·.vote)

/-- 人数分母为出席且有权者，金额分母为对该事项有权的全部债权额。 -/
def art81Passes (ballots : List Ballot) : Bool :=
  art64PatchedPasses (electorate ballots)

theorem art81_amount_within_electorate (ballots : List Ballot) :
    amountWhere presentYes (electorate ballots) ≤ amountWhere (fun _ => true) (electorate ballots) :=
  art64_patched_ratio_le_one _

theorem art81_ineligible_excluded (vote : Voter) (ballots : List Ballot) :
    art81Passes (⟨false, vote⟩ :: ballots) = art81Passes ballots := by
  simp [art81Passes, electorate]

/-- 三名赞成的担保债权人各500万，两名反对的无担保债权人为600万、400万。
假定五人均有权表决，五人均出席。分子1500万，分母2500万。另有1名债权人
拥有1000万债权且缺席：若其有权，该金额仍计入分母并改变结果，若无权则排除。 -/
theorem art81_absent_eligible_amount_boundary :
    let ballots : List Ballot := [
      ⟨true, ⟨500_000_000, true, true, true⟩⟩, ⟨true, ⟨500_000_000, true, true, true⟩⟩,
      ⟨true, ⟨500_000_000, true, true, true⟩⟩, ⟨true, ⟨600_000_000, false, true, false⟩⟩,
      ⟨true, ⟨400_000_000, false, true, false⟩⟩]
    let absent : Voter := ⟨1_000_000_000, false, false, false⟩
    amountWhere presentYes (electorate ballots) = 1_500_000_000 ∧
    amountWhere (fun _ => true) (electorate ballots) = 2_500_000_000 ∧
    art81Passes ballots = true ∧
    art81Passes (⟨true, absent⟩ :: ballots) = false ∧
    art81Passes (⟨false, absent⟩ :: ballots) = true := by decide

end CnLaw.Research.BankruptcyDraft20260828
