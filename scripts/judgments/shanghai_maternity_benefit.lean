import CnLaw.Semantics.Social.MaternityInsurance.ShanghaiMaternityBenefit

open CnLaw.Semantics.ShanghaiMaternityBenefit

def main : IO Unit := do
  -- Zhang Meng's 2018 application, upheld by (2018) 沪03行终786号.
  unless historicalCertificateGate (some false) == .missingRequiredRecord do
    throw (IO.userError "The historical application lacked the certificate the court required")
  -- A fresh application in 2021 no longer went through the separate audit.
  unless !separateAuditAcceptsNewRequest 20210101 .childbirthPortal do
    throw (IO.userError "The childbirth portal should have closed new separate audit requests")
  -- Hypothetical covered employee, same documentary facts, checked under the 2026 notice.
  let current : Claim :=
    ⟨true, some true, .verifiedRetrieval, .verifiedCommitment, .verifiedSubmission, false, some false, true⟩
  unless currentCheck 20260701 current == some .qualificationsAndEvidenceVerified &&
      currentCheck 20270701 current == none do
    throw (IO.userError "The current gate follows the notice's material rules and effective window")
  unless currentCheck 20260701 { current with substantiveConditions := none } == none do
    throw (IO.userError "A missing substantive finding is not an approved application")
  IO.println "Shanghai maternity benefit case comparison passed"
