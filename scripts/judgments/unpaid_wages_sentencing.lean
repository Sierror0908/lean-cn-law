import CnLaw.Semantics.Criminal.WageOffences.UnpaidWagesSentencing

open CnLaw.Semantics.UnpaidWagesSentencing

def main : IO Unit := do
  -- Shenzhen (2018) 粤03刑终608号. The court's discussion records payment and compensation
  -- after indictment, acceptance of surrender, and exemption under Criminal Law Arts. 37 and 67.
  let shenzhenSpecial : SpecialFacts :=
    ⟨true, some .afterProsecutionBeforeFirstJudgment, some false, none⟩
  let shenzhenGeneral : GeneralFacts := ⟨some true, some true, some true⟩
  unless specialRoute 20190820 shenzhenSpecial == some .mayPunishMoreLeniently &&
      mayExemptUnderArt67 shenzhenGeneral == some true &&
      mayExemptUnderArt37 shenzhenGeneral == some true do
    throw (IO.userError "Shenzhen: the special and general grounds must be evaluated separately")
  -- SPC case 5, published 2025-01-22. Payment of wages alone does not verify payment
  -- of any legally required compensation. The published reasoning leaves other findings open.
  let shaoxingSpecial : SpecialFacts := ⟨true, none, none, none⟩
  let shaoxingGeneral : GeneralFacts := ⟨some true, none, none⟩
  unless specialRoute 20250122 shaoxingSpecial == none &&
      mayExemptUnderArt67 shaoxingGeneral == none &&
      mayExemptUnderArt37 shaoxingGeneral == none do
    throw (IO.userError "Shaoxing: public facts alone do not determine either exemption ground")
  IO.println "Unpaid-wage sentencing comparison passed"
