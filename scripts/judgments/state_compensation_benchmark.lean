import CnLaw.Semantics.Constitutional.StateCompensation.StateCompensationDiscretion

open CnLaw.Semantics.StateCompensationDiscretion

def main : IO Unit := do
  -- Henan High Court (2020) 豫法赔1号 and SPC (2020) 最高法委赔25号.
  let initial : AwardCase := ⟨194596100, 0, 68000000, some true, none, none, none⟩
  let final : AwardCase := { initial with assessedAwardFen := 120000000, particularlySeriousFound := some true }
  unless regime 20200805 .unconfirmed true == some .guidance2014 &&
      reviewAward .guidance2014 initial == some .withinOrdinaryBand do
    throw (IO.userError "Henan: expected a recorded award within the 2014 benchmark")
  unless regime 20210423 .committeeAcceptedAndPending false == some .interpretation2021 &&
      reviewAward .interpretation2021 final == some .aboveBandWithEstablishedGround do
    throw (IO.userError "SPC: expected the new interpretation and the established above-band ground")
  unless reviewAward .interpretation2021 { final with particularlySeriousFound := none } ==
      some .aboveBandEvidenceOpen do
    throw (IO.userError "SPC comparison: an above-band amount alone does not establish grounds")
  unless final.libertyCompensationFen / 2 == 97298050 &&
      final.assessedAwardFen - final.libertyCompensationFen / 2 == 22701950 &&
      final.assessedAwardFen - initial.assessedAwardFen == 52000000 do
    throw (IO.userError "Expected the half benchmark, excess, and change in the recorded award")
  IO.println "State compensation benchmark replay passed"
