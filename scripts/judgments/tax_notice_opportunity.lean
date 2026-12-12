import CnLaw.Semantics.Economic.Taxation.PersonalNotice

open CnLaw.Semantics.PersonalNotice

-- SPC retrial typical case 5, (2020) Su 0813 Xing Zai 1 and
-- (2022) Su 08 Xing Zai 1. The company received the decision in 2012.
-- The retrial found that the person in custody did not receive or know it.
private def noPersonalKnowledge : Evidence := ⟨some true, some false, none, none⟩

-- Case repository reference 2024-05-1-142-001, (2023) Yue 20 Xing Zhong 481.
-- The record describes a copy and requests for cooperation. This exercise
-- records personal knowledge separately from the legally sufficient period.
private def copyAndRequests : Evidence := ⟨some true, some true, none, none⟩

def main : IO Unit := do
  unless personalOpportunity noPersonalKnowledge == some false do
    throw (IO.userError "Retrial case: company receipt cannot substitute for personal knowledge")
  unless personalOpportunity copyAndRequests == none do
    throw (IO.userError "Comparator: a copy alone does not establish a sufficient period")
  unless personalOpportunity { copyAndRequests with timelyKnowledge := some true, practicalOpportunity := some true } == some true do
    throw (IO.userError "Confirmed knowledge and opportunity must both support the finding")
  IO.println "Tax notice evidence replay passed"
