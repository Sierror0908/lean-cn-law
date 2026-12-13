import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteePersonnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeDecisions
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeDistinctions
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeReview
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeWork
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.DeputyMandate
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.DeputyProtection
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.MotionsAndQuestions
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.LocalLegislation
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.DeputiesAndPowers
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Establishment
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilTimeLimits
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.PrescriptionSuspensionWindow
import CnLaw.Semantics.Shared.ComparisonConditions
import CnLaw.Semantics.Shared.StatutoryTimePeriodBridge
import CnLaw.Semantics.Constitution.StateInstitutions.Presidency
import CnLaw.Semantics.Constitution.StateInstitutions.CentralMilitaryCommission
import CnLaw.Kernel.InterpretiveAuthority
import CnLaw.Semantics.Constitutional.Organization.Authority
import CnLaw.Semantics.Shared.OpenEnumeration
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLegislation
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.ListedPowers
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.LegislativePowers
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm
import CnLaw.Semantics.Constitution.StateInstitutions.SupervisionCommissions

/-! 人工核对的具体法源证明与回归。生成入口保留这些审查过的原始证明。 -/

section
/-! Local #1023 pilot. Only this test imports both libraries.
The edition is explicitly declared by the caller's checked dataset adapter, not inferred
from Sec.id. A shared position retrieves candidates; it never asserts equivalent meaning.
-/
namespace NormSemanticsPilot

open CnLaw

def defenseEvidence : CnLawNormVerify.EvidenceRow Bool :=
  ⟨{kind := .right, who := "义务人", what := "可以提出不履行义务的抗辩", cond := ["诉讼时效期间届满"],
    quote := "诉讼时效期间届满的，义务人可以提出不履行义务的抗辩。"}, true⟩


#guard civilCode.edition == "2020-05-28"

def art192p1 : CnLaw.LawSource.Provision := ⟨.registered civilCode.law, civilCode.edition, ⟨192, 0⟩, "1"⟩
def art192p2 : CnLaw.LawSource.Provision := ⟨.registered civilCode.law, civilCode.edition, ⟨192, 0⟩, "2"⟩
def art194p1 : CnLaw.LawSource.Provision := ⟨.registered civilCode.law, civilCode.edition, ⟨194, 0⟩, "1"⟩
def art194p2 : CnLaw.LawSource.Provision := ⟨.registered civilCode.law, civilCode.edition, ⟨194, 0⟩, "2"⟩
def kinds : Lookup → Option (List NKind)
  | .found rs => some (rs.map Norm.kind)
  | _ => none

private def decodeBaselineDefense := CnLawNormVerify.decodeReviewed [defenseEvidence]

#guard CnLawNormVerify.decodeReviewed [defenseEvidence,defenseEvidence] [defenseEvidence.record] == none
#guard decodeBaselineDefense [{defenseEvidence.record with exc := ["待核例外"]}] == none

example : (lookup art192p1 civilCode).agreesWith decodeBaselineDefense
    (decide (CnLaw.Semantics.CivilTimeLimits.afterExpiry false false = .defenseAvailable)) = some true := by
  simp only [art192p1, lookup, civilCode, CnLawNational.N.CivilCommercial.S001.items, List.filter_append]
  rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- These tests search by the provision, never by generated item number.
example : kinds (lookup art192p1 civilCode) = some [.right] := by decide
example : kinds (lookup art192p2 civilCode) = some [.prohibition, .prohibition] := by decide
example : kinds (lookup art194p2 civilCode) = some [.procedure] := by decide
example : lookup { art192p1 with edition := "missing-edition" } civilCode =
    .unavailableEdition := by decide
example : lookup { art192p1 with paragraph := "222" } civilCode =
    .missingPosition := by decide

-- Preserving an open-list marker in text does not make it a typed condition.
example : (match lookup art194p1 civilCode with
  | .found [r] => r.cond.contains "因不可抗力等障碍不能行使请求权"
  | _ => false) = true := by decide

-- Use the actual after-expiry model directly; do not define a second general Rule.
open CnLaw.Semantics.CivilTimeLimits (afterExpiry)

theorem baselineDefense_certified : afterExpiry false false = .defenseAvailable :=
  rfl

theorem barRecovery_certified (agreed : Bool) :
    afterExpiry agreed true = .noRecoveryOfPerformance := rfl

theorem barDefense_under_case_split : afterExpiry true false = .agreementBarsDefense := rfl

theorem noLimitationsDefense_certified (performed : Bool) :
    afterExpiry true performed ≠ .defenseAvailable := by
  cases performed <;> decide

-- The one-outcome enum prioritizes recovery when both facts hold.
theorem barDefense_not_certified_by_outcome_alone :
    afterExpiry true true ≠ .agreementBarsDefense := by decide

-- Art. 194(2): reuse the actual theorem; a 180-day offset does not model every
-- six-calendar-month interval (e.g. 11 March to 11 September totals 184 days).
example : CnLaw.Semantics.PrescriptionSuspensionWindow.effectiveExpiry ⟨0, 210, some ⟨100, some 1000⟩⟩ =
    some (1000 + 180) := CnLaw.Semantics.PrescriptionSuspensionWindow.art194_expiry_after_clearing 0 210 100 1000 (by decide)

example : (31 + 30 + 31 + 30 + 31 + 31 : Nat) ≠ CnLaw.Semantics.PrescriptionSuspensionWindow.sixMonthsDays := by decide

end NormSemanticsPilot
end

section
/-! One cross-provision fixture, not a global Norm-to-theorem registry.
A source match and a manually reviewed proof scope are deliberately distinct. -/
namespace NormSemanticsPilot.CrossProvision

open CnLaw
open CnLaw.Semantics.CivilTimeLimits (Calendar lastDay ordinaryClaimDeadline timely_demand_restarts)

inductive Facet where
  | ordinaryThreeYearPeriod
  | knowledgeDate
  | twentyYearCeiling
  | timelyHolderDemand
  | specialLimitationRule
  | courtGrantedExtension
  | otherInterruptionGrounds
  deriving DecidableEq, Repr

structure ReviewedScope where
  anchor : CnLaw.LawSource.Provision
  covered : List Facet
  outsideProof : List Facet

def demandScope : List ReviewedScope :=
  [⟨⟨.registered civilCode.law, civilCode.edition, ⟨188, 0⟩, "1"⟩,
      [.ordinaryThreeYearPeriod], [.specialLimitationRule]⟩,
   ⟨⟨.registered civilCode.law, civilCode.edition, ⟨188, 0⟩, "2"⟩,
      [.knowledgeDate, .twentyYearCeiling], [.courtGrantedExtension]⟩,
   ⟨⟨.registered civilCode.law, civilCode.edition, ⟨195, 0⟩, "1"⟩,
      [.timelyHolderDemand], [.otherInterruptionGrounds]⟩]

-- These three real anchors each contribute one extracted procedural rule.
-- Filter each generated chunk before concatenating the matches. This still
-- checks every chunk for duplicates without reducing the full list at once.
example : demandScope.map (fun s => kinds (lookup s.anchor civilCode)) =
    [some [.procedure], some [.procedure], some [.procedure]] := by
  simp only [demandScope, List.map_cons, List.map_nil, lookup, civilCode,
    CnLawNational.N.CivilCommercial.S001.items, List.filter_append]
  decide

def outsideProof (scope : List ReviewedScope) : List Facet :=
  scope.flatMap ReviewedScope.outsideProof

example : outsideProof demandScope =
    [.specialLimitationRule, .courtGrantedExtension, .otherInterruptionGrounds] := by decide

-- An existing production theorem supplies the result. These are synthetic,
-- caller-certified last days, not a new interpretation of the legal calendar.
private def fixtureCalendar : Calendar
  | 0, .twentyYears => some 20
  | 1, .threeYears => some 10
  | 8, .threeYears => some 24
  | _, _ => none

-- A request on day 8 is timely; the restarted ordinary end (32) is capped at 20.
theorem timely_demand_respects_original_ceiling :
    ordinaryClaimDeadline fixtureCalendar 0 1 (some 8) = some 20 := by
  have h := timely_demand_restarts (cal := fixtureCalendar) (injury := 0)
    (known := 1) (demand := 8) (ceiling := 20) (original := 11) (restarted := 32)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa using h

end NormSemanticsPilot.CrossProvision
end

section
/-! Advisory Norm–Semantics alignment for PRC Civil Code Art. 194(1)–(2) using the
exact Gregorian calendar engine (`CnLaw.Kernel.TimePeriod`, #1311) via
`CnLaw.Semantics.StatutoryTimePeriodBridge` (tracking #1641).

Anchors directly to `NormSemanticsPilot.art194p1` and `NormSemanticsPilot.art194p2`
in `civilCode` (`CnLawNational.N.CivilCommercial.S001.items`, edition `2020-05-28`):
- Verifies that the extracted Art. 194(2) `Norm` carries the statutory 6-month clause
  (`满六个月`) and Art. 194(1) carries the open-list obstacle clause;
- Contrasts the legacy 180-day `calendarDay` bound (returning `none` unit mismatch under
  `Bound.disagreesAt`) with the exact 6-calendar-month bound derived from the source `Norm`
  (returning `some false` unit alignment), while `evaluateArt194Exact` proves
  `2024-03-11 → 2024-09-11 = 184 days` and preserves `.undeterminedObstacle` on unassessed
  item-(5) residuals. -/
namespace NormSemanticsPilot.ExactTimePeriod

open CnLaw
open CnLaw.TimePeriod
open CnLaw.Organization
open CnLaw.Semantics.ComparisonConditions
open CnLaw.Semantics.CivilCommercial.GeneralProvisions.StatutoryTimePeriod
open CnLaw.Semantics.StatutoryTimePeriodBridge
open CnLaw.Semantics.PrescriptionSuspensionWindow (sixMonthsDays)

private def exactSuspensionBasis : Basis :=
  ⟨"Art. 194(2), post-suspension deadline", "exact Gregorian calendar months (TimePeriod #1311)"⟩

/-- Extract the statutory 6-calendar-month bound directly from the compiled `Norm` record
at `NormSemanticsPilot.art194p2` in `civilCode` (`CnLawNational.N.CivilCommercial.S001`),
requiring exact verbatim quotation match on `自中止时效的原因消除之日起满六个月，诉讼时效期间届满。`. -/
private def art194p2NormBound : Option Bound :=
  match lookup art194p2 civilCode with
  | .found [r] =>
    if r.kind == .procedure &&
       r.quote == "自中止时效的原因消除之日起满六个月，诉讼时效期间届满。" then
      some ⟨.ge, 6, .calendarMonth, exactSuspensionBasis⟩
    else none
  | _ => none

/-- The compiled `Norm` at `NormSemanticsPilot.art194p2` in `civilCode` (`S001`) extracts
the statutory 6-calendar-month bound (`满六个月`). -/
private theorem art194p2_norm_bound_extracted :
    art194p2NormBound = some ⟨.ge, 6, .calendarMonth, exactSuspensionBasis⟩ := by
  dsimp only [art194p2NormBound, lookup, art194p2, civilCode]
  simp only [CnLawNational.N.CivilCommercial.S001.items, List.filter_append]
  rfl

/-- Comparing the source `Norm` bound extracted from `art194p2` against the legacy 180-day
`calendarDay` model returns `none` (unit mismatch), whereas comparing it against the exact
Gregorian 6-calendar-month model returns `some false` (aligned unit and threshold). -/
theorem art194p2_exact_bound_unit_aligned :
    art194p2NormBound.bind (fun src =>
      Bound.disagreesAt src ⟨.ge, sixMonthsDays, .calendarDay, exactSuspensionBasis⟩ sixMonthsDays) =
        none ∧
    art194p2NormBound.bind (fun src =>
      Bound.disagreesAt src ⟨.ge, 6, .calendarMonth, exactSuspensionBasis⟩ 6) =
        some false := by
  rw [art194p2_norm_bound_extracted]
  decide

/-- Universal divergence proof inherited directly from the shared bridge: for every valid
clearing date `c`, exact Gregorian Art. 194(2) grace expiry strictly exceeds the legacy
`c + 180` approximation. -/
theorem art194p2_exact_strictly_exceeds_legacy_180
    {sched : DaySchedule} {inp : Art194ExactInput} {c eff : Ymd}
    (hc : inp.causeCleared = some c)
    (heval : evaluateArt194Exact sched inp = .determined (.extended eff)) :
    c.toOrdinal + sixMonthsDays < eff.toOrdinal :=
  art194_exact_grace_strictly_exceeds_180_days hc heval

/-- Concrete #1641 witness anchored to `art194p1` & `art194p2`: clearing on `2024-03-11`
yields exact 6-calendar-month expiry `2024-09-11` (184 days, matching the #1641 diagnostic),
while Art. 194(1) items (1)–(4) and item (5) explicit residual remain strictly separated
(`none → .undeterminedObstacle`, `some .negated → .normal`,
`some .established → .extended ⟨2024, 9, 11⟩`). -/
theorem art194_exact_calendar_and_residual_witness :
    let sched := ReplayFixtures.weekdayFixture2000To2045.classify
    let base (listed : FactStatus) (other : Option FactStatus) : Art194ExactInput :=
      ⟨⟨2021, 5, 1⟩, ⟨2024, 5, 1⟩, ⟨2024, 5, 1⟩, ⟨2024, 2, 1⟩, some ⟨2024, 3, 11⟩,
        listed, other, .noRollover⟩
    ((⟨2024, 9, 11⟩ : Ymd).toOrdinal - (⟨2024, 3, 11⟩ : Ymd).toOrdinal = 184) ∧
    evaluateArt194Exact sched (base .established none) = .determined (.extended ⟨2024, 9, 11⟩) ∧
    evaluateArt194Exact sched (base .negated none) = .determined .undeterminedObstacle ∧
    evaluateArt194Exact sched (base .negated (some .negated)) = .determined (.normal ⟨2024, 5, 1⟩) ∧
    evaluateArt194Exact sched (base .negated (some .established)) = .determined (.extended ⟨2024, 9, 11⟩) := by
  decide

end NormSemanticsPilot.ExactTimePeriod
end

section
/-! Advisory witnesses for the Constitution as amended on 2018-03-11. The snapshot stores
enumerated powers in one paragraph; each reviewed item's full quotation identifies it. -/
namespace NormSemanticsPilot.ConstitutionAuthority

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.ComparisonConditions (Residual)

private def itemPower (article : Nat) (index : Nat) : Option (String × String × String) :=
  let p : CnLaw.LawSource.Provision := ⟨.registered "cn_01_001", "2018-03-11", ⟨article, 0⟩, "1"⟩
  match lookup p constitution with
  | .found rules => do
    let r ← rules[index]?
    guard (r.kind == .power)
    pure (r.who, r.what, r.quote)
  | _ => none

private def constitutionPower := itemPower 67 0
private def statutePower := itemPower 67 3
private def additionalPower := itemPower 89 17

private theorem identifiedPowers :
    constitutionPower = some ("全国人民代表大会常务委员会", "解释宪法，监督宪法的实施", "（一）解释宪法，监督宪法的实施；") ∧
    statutePower = some ("全国人民代表大会常务委员会", "解释法律", "（四）解释法律；") ∧
    additionalPower = some ("国务院", "全国人民代表大会和全国人民代表大会常务委员会授予的其他职权", "（十八）全国人民代表大会和全国人民代表大会常务委员会授予的其他职权。") := by
  simp only [constitutionPower, statutePower, additionalPower, itemPower, lookup, constitution,
    CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl, rfl⟩

-- Only item 4 maps to the kernel's statutory-interpretation matter. Item 1 also includes
-- constitutional supervision; keep its source meaning intact.
private def statutoryMatter : Option (String × String × String) → Option InterpretiveAuthority.InterpretiveMatter
  | some ("全国人民代表大会常务委员会", "解释法律", _) => some .statuteMeaning
  | _ => none

example : statutoryMatter constitutionPower = none ∧ statutoryMatter statutePower = some .statuteMeaning := by
  rw [identifiedPowers.1, identifiedPowers.2.1]
  decide

example (a : InterpretiveAuthority.InterpretiveAuthorization) :
    (statutoryMatter statutePower).map (fun matter =>
      InterpretiveAuthority.competentOn { a with issuer := .npcStanding, matter := matter }) =
      some .established := by
  rw [identifiedPowers.2.1]
  rfl

-- Art. 89(18): the separately recorded 2021-04-29 NPCSC decision supplies the grant for this
-- particular matter, territory and term. The constitutional clause alone supplies none of them.
private def adjustmentEvidence (inZone : FactStatus) : FactStatus :=
  match evaluateProvisionWithAdjustments (fun _ => false) [] accountingLawEmpiricalWindows
      empiricalOrgs empiricalTerritories empiricalTerritoryRelations
      [(ftzAccounting2017Adj, ⟨20220501, "bookkeeping_agency_approval", inZone, []⟩)]
      "accounting_law_2017" ⟨36, 0⟩ [1] 20220501 with
  | .temporarilyAdjusted adj false =>
    if adj.adjustmentId == ftzAccounting2017Adj.adjustmentId && adj.grantor == npcscOrgId && adj.grantee == stateCouncilOrgId
    then .established else .undetermined
  | _ => .undetermined

private def otherPower (evidence : Option FactStatus) : FactStatus :=
  let residual : Residual (Option FactStatus) := .explicit (fun e => e.getD .undetermined)
  match additionalPower, resolveOrgAt empiricalOrgs ftzAccounting2017Adj.grantee 20220501 with
  | some (who, _, _), .active org =>
    if who == org.name then residual.assess .negated evidence else .undetermined
  | _, _ => .undetermined

example : otherPower (some (adjustmentEvidence .established)) = .established := by
  unfold otherPower
  rw [identifiedPowers.2.2]
  unfold adjustmentEvidence
  rw [ftz_2021_empirical_accounting_two_editions_and_isolation.2.2.2.2.2.1]
  rfl
example : otherPower (some (adjustmentEvidence .undetermined)) = .undetermined := by
  unfold otherPower
  rw [identifiedPowers.2.2]
  decide
example : otherPower none = .undetermined := by
  unfold otherPower
  rw [identifiedPowers.2.2]
  rfl

end NormSemanticsPilot.ConstitutionAuthority
end

section
/-! Advisory witnesses for the Constitution as amended on 2018-03-11. The snapshot stores
enumerated powers in one paragraph; each reviewed item's full quotation identifies it. -/
namespace NormSemanticsPilot.ConstitutionSemantics

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution

def art34 : CnLaw.LawSource.Provision := ⟨.registered constitution.law, constitution.edition, ⟨34, 0⟩, "1"⟩

#guard (lookup art34 constitution).decode (fun rs => some (rs.map Norm.kind)) == some [.right]

-- 同一自定义键即使恰与真实 ID 相同，也不得静默转成已经登记。
#guard lookup {art34 with law := .pending "cn_01_001" "中华人民共和国宪法"} constitution == .unregisteredLaw
#guard (lookup {art34 with law := .pending "cn_01_001" "中华人民共和国宪法"} constitution).decode some == none
#guard (lookup {art34 with law := .registered "cn_01_001"} constitution).decode (fun rs => some (rs.map Norm.kind)) == some [.right]


private def itemPower (article : Nat) (index : Nat) : Option (String × String × String) :=
  let p : CnLaw.LawSource.Provision := ⟨.registered "cn_01_001", "2018-03-11", ⟨article, 0⟩, "1"⟩
  match lookup p constitution with
  | .found rules => do
    let r ← rules[index]?
    guard (r.kind == .power)
    pure (r.who, r.what, r.quote)
  | _ => none

/-- 第57、58条的不同记录与有方向的机关关系。通用适配器负责选取唯一吻合的证据。 -/
def legislatureRecords : List (CnLawNormVerify.EvidenceRow (OrgId × OrgId)) :=
  [⟨{kind := .definition, who := "中华人民共和国全国人民代表大会",
      what := "是最高国家权力机关；它的常设机关是全国人民代表大会常务委员会",
      quote := "中华人民共和国全国人民代表大会是最高国家权力机关。它的常设机关是全国人民代表大会常务委员会。"},
    (npcscOrgId, npcOrgId)⟩,
   ⟨{kind := .power, who := "全国人民代表大会和全国人民代表大会常务委员会", what := "行使国家立法权",
      quote := "全国人民代表大会和全国人民代表大会常务委员会行使国家立法权。"}, (npcOrgId, npcscOrgId)⟩]


private def decodeLegislature := CnLawNormVerify.decodeReviewed legislatureRecords

private def legislatureSource (article : Nat) :=
  lookup ⟨.registered constitution.law, constitution.edition, ⟨article, 0⟩, "1"⟩ constitution

private def legislatureEvidence (article : Nat) :=
  (legislatureSource article).decode decodeLegislature

example : (legislatureSource 57).agreesWith decodeLegislature
    (npcOrgId, npcscOrgId) = some false ∧
    (legislatureSource 58).agreesWith decodeLegislature
    (npcOrgId, npcscOrgId) = some true := by
  simp only [legislatureSource, lookup, constitution, CnLawNational.N.Constitution.S001.items,
    List.filter_append]
  exact ⟨rfl, rfl⟩

private theorem legislatureEvidence_at :
    legislatureEvidence 57 = some (npcscOrgId, npcOrgId) ∧
    legislatureEvidence 58 = some (npcOrgId, npcscOrgId) := by
  simp only [legislatureEvidence, legislatureSource, lookup, constitution, CnLawNational.N.Constitution.S001.items,
    List.filter_append]
  exact ⟨rfl, rfl⟩

-- Relate the decoded Norm directly to the public model. Article 57 has directed
-- roles; Article 58 specifies both holders without distinguishing their order.
example : (∀ s p, legislatureEvidence 57 = some (s, p) ↔ isStandingOrganOf s p) ∧
    (∀ actor, (legislatureEvidence 58).any (fun (a, b) => actor == a || actor == b) = true ↔
      exercisesStateLegislativePower actor) := by
  rw [legislatureEvidence_at.1, legislatureEvidence_at.2]
  change (∀ s p, some (npcscOrgId, npcOrgId) = some (s, p) ↔ _) ∧
    (∀ actor, (actor == npcOrgId || actor == npcscOrgId) = true ↔ _)
  constructor
  · intro s p
    simp only [Option.some.injEq, Prod.mk.injEq, isStandingOrganOf, highestOrganOfStatePower, orgIdOfBody]
    exact and_congr eq_comm eq_comm
  · intro actor
    simp [stateLegislativePower_iff]

private def constitutionPower := itemPower 67 (StandingCommitteeFunction.interpretConstitution.item - 1)
private def statutePower := itemPower 67 (StandingCommitteeFunction.interpretStatute.item - 1)
private def additionalPower := itemPower 89 17

private theorem identifiedPowers :
    constitutionPower = some ("全国人民代表大会常务委员会", "解释宪法，监督宪法的实施", "（一）解释宪法，监督宪法的实施；") ∧
    statutePower = some ("全国人民代表大会常务委员会", "解释法律", "（四）解释法律；") ∧
    additionalPower = some ("国务院", "全国人民代表大会和全国人民代表大会常务委员会授予的其他职权", "（十八）全国人民代表大会和全国人民代表大会常务委员会授予的其他职权。") := by
  simp only [constitutionPower, statutePower, additionalPower, itemPower, lookup, constitution,
    CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl, rfl⟩

-- Exact date-specific organization record for a reviewed candidate; an unrecognized name
-- requires review. The source alone supplies neither the legal grant nor the case facts.
private def actorEvidence (power : Option (String × String × String)) (candidate : OrgId)
    (day : Nat) : FactStatus :=
  match power, resolveOrgAt empiricalOrgs candidate day with
  | some (who, _, _), .active record =>
    match empiricalOrgs.filter (fun r => r.name == who && r.activeOn day) with
    | [identified] => FactStatus.ofBool (identified.org == record.org)
    | _ => .undetermined
  | _, _ => .undetermined

example : actorEvidence (some ("未核实的机关名称", "", "")) npcscOrgId 20180311 = .undetermined := by
  decide

private def compareArt67 (power : Option (String × String × String)) (actor : OrgId)
    (f : StandingCommitteeFunction) : FactStatus :=
  let scope := match power with
    | some (_, what, _) => FactStatus.ofBool (what == match f with
      | .interpretStatute => "解释法律"
      | .interpretConstitution | .superviseImplementation => "解释宪法，监督宪法的实施")
    | none => .undetermined
  letI : Decidable (holdsArt67Function actor f) := by unfold holdsArt67Function; infer_instance
  (actorEvidence power actor 20180311).and
    ((FactStatus.ofBool (decide (holdsArt67Function actor f))).and scope)

example : compareArt67 statutePower npcscOrgId .interpretStatute = .established ∧
    compareArt67 constitutionPower npcscOrgId .interpretConstitution = .established ∧
    compareArt67 constitutionPower npcscOrgId .superviseImplementation = .established ∧
    compareArt67 constitutionPower npcscOrgId .interpretStatute = .negated ∧
    compareArt67 statutePower stateCouncilOrgId .interpretStatute = .negated ∧
    compareArt67 none npcscOrgId .interpretStatute = .undetermined := by
  rw [identifiedPowers.1, identifiedPowers.2.1]
  decide

example : holdsArt67Function npcscOrgId .interpretStatute ∧
    ¬ holdsArt67Function stateCouncilOrgId .interpretStatute := by
  simp only [holdsArt67Function_iff]
  decide

private def caseResult (inZone : FactStatus) (matter := "bookkeeping_agency_approval") : CaseApplicability :=
  evaluateProvisionWithAdjustments (fun _ => false) [] accountingLawEmpiricalWindows
      empiricalOrgs empiricalTerritories empiricalTerritoryRelations
      [(ftzAccounting2017Adj, ⟨20220501, matter, inZone, []⟩)]
      "accounting_law_2017" ⟨36, 0⟩ [1] 20220501

private def compareArt89 (power : Option (String × String × String))
    (evidence : Option FactStatus) : FactStatus :=
  let scope := match power with
    | some (_, what, _) => FactStatus.ofBool (what == "全国人民代表大会和全国人民代表大会常务委员会授予的其他职权")
    | none => .undetermined
  (actorEvidence power stateCouncilOrgId 20220501).and (scope.and (art89OtherPower evidence))

example : compareArt89 additionalPower (some (art89AdjustmentEvidence (caseResult .established))) =
    .established := by
  rw [identifiedPowers.2.2]
  unfold caseResult
  rw [ftz_2021_empirical_accounting_two_editions_and_isolation.2.2.2.2.2.1]
  rfl

example : compareArt89 additionalPower (some (art89AdjustmentEvidence (caseResult .undetermined))) =
    .undetermined := by
  rw [identifiedPowers.2.2]
  unfold caseResult
  rw [ftz_2021_empirical_accounting_two_editions_and_isolation.2.2.2.2.2.2.2.1]
  rfl

example : compareArt89 additionalPower none = .undetermined ∧
    compareArt89 additionalPower (some (art89AdjustmentEvidence (caseResult .established "other"))) =
      .undetermined ∧
    compareArt89 statutePower (some .established) = .negated := by
  rw [identifiedPowers.2.2, identifiedPowers.2.1]
  decide

-- Item (17) also identifies the State Council, but concerns a different power.
example : compareArt89 (itemPower 89 16) (some .established) = .negated := by
  simp only [itemPower, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

end NormSemanticsPilot.ConstitutionSemantics
end

section
namespace NormSemanticsPilot.CommitteeLegislationFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CommitteeLegislation

private def lines67 := ["（一）解释宪法，监督宪法的实施；",
  "（二）制定和修改除应当由全国人民代表大会制定的法律以外的其他法律；",
  "（三）在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触；",
  "（四）解释法律；"]

private def firstFour (text : String) :=
  (((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop 1).take 4
#guard firstFour (include_str "../corpus/constitution-history/edition-2018.txt") == lines67
#guard firstFour (include_str "../corpus/constitution-history/edition-2004.txt") == lines67

private def record (index : Nat) (edit : Norm → Norm) : Option Norm := do
  let line ← lines67[index]?
  let rs ← (lookup ⟨.registered constitution.law, constitution.edition, ⟨67,0⟩, "1"⟩ constitution).decode some
  let [n] := rs.filter (·.quote == line) | none
  let r := edit n
  guard (r.kind == .power && r.quote == line && r.refs.isEmpty && r.scope.isEmpty &&
    r.amt.isEmpty && r.when.isEmpty)
  return r

private def actor (s : String) : Option OrgId :=
  if s == "全国人民代表大会常务委员会" then some npcscOrgId
  else if s == "全国人民代表大会" then some npcOrgId else none

open CnLaw.Semantics.Constitution in
private def interpreted (index : Nat) (edit : Norm → Norm) : Option Bool := do
  let r ← record index edit
  let who ← actor r.who
  guard (r.exc.isEmpty && r.cond.isEmpty)
  let fs : List StandingCommitteeFunction ←
    if r.what == "解释宪法，监督宪法的实施" || r.what == "监督宪法的实施，解释宪法"
    then some [.interpretConstitution,.superviseImplementation]
    else if r.what == "解释法律" then some [.interpretStatute]
    else none
  return fs.all fun f => who == npcscOrgId && f.item == index + 1

#guard interpreted 0 id == some true
#guard interpreted 3 id == some true
#guard interpreted 0 (fun r => {r with what := "监督宪法的实施，解释宪法"}) == some true
#guard interpreted 3 (fun r => {r with what := "解释宪法，监督宪法的实施"}) == some false
#guard interpreted 0 (fun r => {r with who := ""}) == none

private def second (edit : Norm → Norm) : Option Bool := do
  let r ← record 1 edit
  let who ← actor r.who
  guard (r.exc.isEmpty && r.cond.isEmpty)
  let isOther ← if r.what == "制定和修改除应当由全国人民代表大会制定的法律以外的其他法律" then some true
    else if r.what == "制定和修改应当由全国人民代表大会制定的法律" then some false else none
  return [true,false].all fun reserved => [Action.enact,.amend,.supplement].all fun a =>
    FactStatus.ofBool (who == npcscOrgId && a != .supplement && reserved != isOther) ==
      otherLaw npcscOrgId a (.ofBool reserved)

private def third (edit : Norm → Norm) : Option Bool := do
  let r ← record 2 edit
  let who ← actor r.who
  guard (r.what == "在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改" &&
    r.exc == ["不得同该法律的基本原则相抵触"])
  let requiresRecess ← if r.cond == ["在全国人民代表大会闭会期间"] then some true
    else if r.cond == ["在全国人民代表大会开会期间"] then some false else none
  let bs := [true,false]
  return bs.all fun enacted => bs.all fun part => bs.all fun recess => bs.all fun conflict =>
    [Action.enact,.amend,.supplement].all fun a =>
      FactStatus.ofBool (who == npcscOrgId && a != .enact && enacted && part &&
        recess == requiresRecess && !conflict) ==
        npcLawChange npcscOrgId a (.ofBool enacted) (.ofBool part) (.ofBool recess) (.ofBool conflict)

#guard second id == some true
#guard second (fun r => {r with what := "制定和修改应当由全国人民代表大会制定的法律"}) == some false
#guard second (fun r => {r with who := "全国人民代表大会"}) == some false
#guard third id == some true
#guard third (fun r => {r with cond := ["在全国人民代表大会开会期间"]}) == some false
#guard third (fun r => {r with cond := []}) == none
#guard third (fun r => {r with exc := []}) == none
#guard npcLawChange npcscOrgId .supplement .established .established .established .undetermined == .undetermined
#guard otherLaw npcscOrgId .enact .undetermined == .undetermined

open CnLaw.Semantics.Constitution in
private def compareStandingItem (model : CnLaw.LegalModel (List StandingCommitteeFunction))
    (snapshot : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
  let rs ← (lookup model.provision snapshot).decode some
  let [n] := rs.filter (·.quote == model.quotation) | none
  let r := edit n
  guard (r.quote == model.quotation && r.kind == .power && r.cond.isEmpty &&
    r.exc.isEmpty && r.scope.isEmpty && r.refs.isEmpty && r.amt.isEmpty && r.when.isEmpty)
  let who ← actor r.who
  let fs : List StandingCommitteeFunction ← match r.what with
    | "解释宪法，监督宪法的实施" | "监督宪法的实施，解释宪法" =>
      some [.interpretConstitution,.superviseImplementation]
    | "解释宪法" => some [.interpretConstitution]
    | "监督宪法的实施" => some [.superviseImplementation]
    | "解释法律" => some [.interpretStatute]
    | "解释宪法，解释法律" => some [.interpretConstitution,.interpretStatute]
    | _ => none
  return who == npcscOrgId && decide (fs.Perm model.expected)

open CnLaw.Semantics.Constitution in
def _root_.CnLaw.Semantics.Constitution.standingItem1BindingReview
    (model : CnLaw.LegalModel (List StandingCommitteeFunction))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let check := compareStandingItem model snapshot
  [check id == some true,
   check (fun r => {r with what := "监督宪法的实施，解释宪法"}) == some true,
   check (fun r => {r with what := "解释宪法"}) == some false,
   check (fun r => {r with what := "监督宪法的实施"}) == some false,
   check (fun r => {r with what := "解释宪法，解释法律"}) == some false,
   check (fun r => {r with who := "全国人民代表大会"}) == some false,
   check (fun r => {r with what := ""}) == none,
   check (fun r => {r with cond := ["另有条件"]}) == none,
   compareStandingItem model {snapshot with items := []} id == none]

open CnLaw.Semantics.Constitution in
def _root_.CnLaw.Semantics.Constitution.standingItem4BindingReview
    (model : CnLaw.LegalModel (List StandingCommitteeFunction))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let check := compareStandingItem model snapshot
  [check id == some true,
   check (fun r => {r with what := "解释宪法"}) == some false,
   check (fun r => {r with what := "解释宪法，监督宪法的实施"}) == some false,
   check (fun r => {r with who := ""}) == none,
   compareStandingItem model {snapshot with items := []} id == none]

private def reviewedLegislationRow (anchor : CnLaw.LawSource.Provision) (quote : String)
    (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Norm := do
  let rs ← (lookup anchor data).decode some
  let [n] := rs.filter (·.quote == quote) | none
  let r := edit n
  guard (r.quote == quote && r.kind == .power && r.scope.isEmpty && r.refs.isEmpty &&
    r.amt.isEmpty && r.when.isEmpty)
  return r

/-- Independent three-valued oracle: false absorbs unknown, and unknown is not a negative fact. -/
private def reviewedConjunction (facts : List FactStatus) : FactStatus :=
  if facts.contains .negated then .negated
  else if facts.contains .undetermined then .undetermined else .established

def _root_.CnLaw.Semantics.Constitution.CommitteeLegislation.otherLawsModelBindingReview
    (model : CnLaw.LegalModel (OrgId → Action → FactStatus → FactStatus))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let r ← reviewedLegislationRow model.provision model.quotation data edit
    let who ← actor r.who
    guard (r.cond.isEmpty && r.exc.isEmpty)
    let other ← match r.what with
      | "制定和修改除应当由全国人民代表大会制定的法律以外的其他法律"
      | "修改和制定除应当由全国人民代表大会制定的法律以外的其他法律" => some true
      | "制定和修改应当由全国人民代表大会制定的法律" => some false
      | _ => none
    return [npcOrgId,npcscOrgId].all fun organ => [Action.enact,.amend,.supplement].all fun action =>
      [FactStatus.established,.negated,.undetermined].all fun reserved =>
        let category := if reserved == .undetermined then .undetermined
          else FactStatus.ofBool ((reserved == .established) != other)
        model.expected organ action reserved ==
          reviewedConjunction [.ofBool (organ == who && action != .supplement), category]
  let check := compare snapshot
  [check id == some true,
   check (fun r => {r with what := r.what.replace "制定和修改" "修改和制定"}) == some true,
   check (fun r => {r with what := "制定和修改应当由全国人民代表大会制定的法律"}) == some false,
   check (fun r => {r with who := "全国人民代表大会"}) == some false,
   check (fun r => {r with who := ""}) == none,
   check (fun r => {r with cond := ["在全国人民代表大会闭会期间"]}) == none,
   compare {snapshot with items := []} id == none,
   compare {snapshot with edition := "2004-03-14"} id == none]

def _root_.CnLaw.Semantics.Constitution.CommitteeLegislation.partialNpcLawAmendmentModelBindingReview
    (model : CnLaw.LegalModel (OrgId → Action → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let r ← reviewedLegislationRow model.provision model.quotation data edit
    let org ← actor r.who
    let recess ← match r.cond with
      | ["在全国人民代表大会闭会期间"] => some true
      | ["在全国人民代表大会开会期间"] => some false
      | _ => none
    let recessText := if recess then "在全国人民代表大会闭会期间，" else "在全国人民代表大会开会期间，"
    guard (r.what.startsWith recessText)
    let (enacted,part) ← match (r.what.drop recessText.length).toString with
      | "对全国人民代表大会制定的法律进行部分补充和修改"
      | "对全国人民代表大会制定的法律进行部分修改和补充" => some (true,true)
      | "对全国人民代表大会制定的法律进行补充和修改" => some (true,false)
      | "对全国人民代表大会常务委员会制定的法律进行部分补充和修改" => some (false,true)
      | _ => none
    let forbidsConflict ← match r.exc with
      | ["不得同该法律的基本原则相抵触"] => some true
      | ["必须同该法律的基本原则相抵触"] => some false
      | _ => none
    let require (positive : Bool) (fact : FactStatus) :=
      if fact == .undetermined then .undetermined else FactStatus.ofBool ((fact == .established) == positive)
    let ts := [FactStatus.established,.negated,.undetermined]
    return [npcOrgId,npcscOrgId].all fun who => [Action.enact,.amend,.supplement].all fun action =>
      ts.all fun e => ts.all fun p => ts.all fun r => ts.all fun c =>
        model.expected who action e p r c ==
          reviewedConjunction [.ofBool (who == org && action != .enact), require enacted e,
            if part then p else .established, require recess r, require (!forbidsConflict) c]
  let check := compare snapshot
  [check id == some true,
   check (fun r => {r with what := r.what.replace "补充和修改" "修改和补充"}) == some true,
   check (fun r => {r with what := r.what.replace "部分补充" "补充"}) == some false,
   check (fun r => {r with what := r.what.replace "对全国人民代表大会制定" "对全国人民代表大会常务委员会制定"}) == some false,
   check (fun r => {r with cond := ["在全国人民代表大会开会期间"], what := r.what.replace "闭会期间" "开会期间"}) == some false,
   check (fun r => {r with exc := ["必须同该法律的基本原则相抵触"]}) == some false,
   check (fun r => {r with who := "全国人民代表大会"}) == some false,
   check (fun r => {r with cond := []}) == none,
   check (fun r => {r with exc := []}) == none,
   check (fun r => {r with what := r.what.replace "闭会期间" "开会期间"}) == none,
   compare {snapshot with items := []} id == none,
   compare {snapshot with edition := "2004-03-14"} id == none]

end NormSemanticsPilot.CommitteeLegislationFixtures
end

section
namespace NormSemanticsPilot.CongressFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Constitution.Congress

private def source (article : Nat) (path : String) :=
  lookup ⟨.registered constitution.law, constitution.edition, ⟨article, 0⟩, path⟩ constitution

private def readUnit : String → Option ElectingUnit
  | "省" => some .province
  | "自治区" => some .autonomousRegion
  | "直辖市" => some .municipality
  | "特别行政区" => some .specialAdministrativeRegion
  | "军队" => some .armedForces
  | _ => none

private def composition (rules : List Norm) : Option (List ElectingUnit) := do
  let [r] := rules.filter (fun r => r.kind == .definition) | none
  guard (r.who == "全国人民代表大会" && r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty &&
    r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let some body := r.what.dropPrefix? "由" | none
  let some units := body.dropSuffix? "选出的代表组成" | none
  let names := (units.toString.splitOn "、").flatMap (fun name => name.splitOn "和")
  let parsed ← names.mapM readUnit
  guard (parsed.eraseDups.length == parsed.length)
  return parsed

-- Compare membership independently of presentation order. Both directions matter.
private def compositionAgrees (edit : List Norm → List Norm) : Option Bool := do
  let units ← (source 59 "1").decode (fun rules => composition (edit rules))
  return units.all electingUnits.contains && electingUnits.all units.contains

#guard compositionAgrees id = some true
private def replaceUnits (text : String) (rs : List Norm) :=
  rs.map fun r => if r.kind == .definition then {r with what := text} else r

#guard compositionAgrees (replaceUnits "由自治区、省、直辖市、特别行政区和军队选出的代表组成") = some true
#guard compositionAgrees (replaceUnits "由省、自治区、直辖市和军队选出的代表组成") = some false
#guard compositionAgrees (fun rs => rs ++ (replaceUnits "由省选出的代表组成" rs).filter
    (fun r => r.kind == .definition)) = none

private def officer (index : Nat) (kind : NKind) (action : String) (rules : List Norm) : Option OrgId := do
  let r ← rules[index]?
  guard (r.kind == kind && r.what == action)
  match r.who with
  | "全国人民代表大会" => some npcOrgId
  | "全国人民代表大会常务委员会" => some npcscOrgId
  | _ => none

example :
    (source 59 "2").agreesWith (officer 0 .procedure "主持全国人民代表大会代表的选举")
      Function.presideDeputyElection.holder = some true ∧
    (source 61 "1").agreesWith (officer 0 .procedure "召集全国人民代表大会会议")
      Function.conveneSession.holder = some true ∧
    (source 62 "1").agreesWith (officer 6 .power "选举国家监察委员会主任")
      Function.electSupervisionDirector.holder = some true ∧
    (source 62 "1").agreesWith (officer 6 .power "选举国家监察委员会主任")
      Function.conveneSession.holder = some false := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl, rfl, rfl⟩

private def termYears : List Norm → Option Nat
  | [r] => if r.kind == .procedure && r.who == "全国人民代表大会" && r.what == "每届任期五年"
    then some 5 else none
  | _ => none

example : (source 60 "1").agreesWith termYears ordinaryTermYears = some true ∧
    (source 59 "2").agreesWith termYears ordinaryTermYears = none := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl⟩

private def proposalEvidence (necessary : Bool) (n total : Nat) (rules : List Norm) : Option Bool := do
  let [r] := rules.filter (fun x => x.kind == .procedure && x.what == "临时召集全国人民代表大会会议") | none
  guard (r.who == "全国人民代表大会常务委员会" &&
    r.cond == ["全国人民代表大会常务委员会认为必要", "或者有五分之一以上的全国人民代表大会代表提议"])
  guard (total > 0 && n ≤ total)
  return necessary || n * 5 ≥ total

example (necessary : Bool) (n total : Nat) (h : 0 < total) (le : n ≤ total) :
    (source 61 "1").decode (proposalEvidence necessary n total) =
      some (@decide (extraordinaryGround necessary n total) (by unfold extraordinaryGround; infer_instance)) := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  change (do
    guard (total > 0 && n ≤ total)
    pure (necessary || decide (total ≤ n * 5)) : Option Bool) = _
  simp [h, le, Nat.mul_comm, extraordinaryGround, guard]

example : extraordinaryGround false 20 100 ∧ ¬ extraordinaryGround false 19 100 ∧
    extraordinaryGround true 0 100 := by simp [extraordinaryGround]

-- Audit the connective independently of condition count. These are the two
-- reviewed grounds of 61(1); an unreviewed expression has no projection.
private def sessionConnective (conditions : List String) : Option (Bool → Bool → Bool) :=
  let necessity := "全国人民代表大会常务委员会认为必要"
  let proposal := "有五分之一以上的全国人民代表大会代表提议"
  match conditions with
  | [a, b] =>
    if (a == necessity && b == "或者" ++ proposal) || (a == proposal && b == "或者" ++ necessity)
    then some (· || ·)
    else if (a == necessity && b == "并且" ++ proposal) || (a == proposal && b == "并且" ++ necessity)
    then some (· && ·)
    else none
  | _ => none

private def compareSessionGrounds (edit : List String → List String) : Option Bool :=
  (source 61 "1").decode fun rules => do
    let [r] := rules.filter (fun x => x.kind == .procedure &&
      x.what == "临时召集全国人民代表大会会议") | none
    guard (r.who == "全国人民代表大会常务委员会")
    let op ← sessionConnective (edit r.cond)
    return [false, true].all fun necessary => [false, true].all fun qualifies =>
      let count := if qualifies then 1 else 0
      op necessary qualifies == @decide (extraordinaryGround necessary count 5) (by unfold extraordinaryGround; infer_instance)

#guard compareSessionGrounds id == some true
#guard compareSessionGrounds (fun xs => xs.map (·.replace "或者" "并且")) == some false
#guard compareSessionGrounds (fun xs => match xs with
  | [a, b] => [(b.dropPrefix "或者").toString, "或者" ++ a]
  | _ => xs) == some true
#guard compareSessionGrounds (·.take 1) == none
#guard compareSessionGrounds (· ++ ["另有条件"]) == none

-- The extractor preserved the vote in the quotation but omitted it from cond/amt.
-- Only the reviewed quotation can supply this missing component.
private def extensionEvidence (readQuote : Bool) (rules : List Norm) : Option (OrgId × Bool × Nat × Nat) := do
  let r ← rules[1]?
  guard (r.kind == .procedure && r.who == "全国人民代表大会常务委员会" &&
    r.what == "可以推迟选举，延长本届全国人民代表大会的任期" && r.cond == ["遇到不能进行选举的非常情况"] &&
    r.amt == "")
  guard (readQuote && r.quote == "如果遇到不能进行选举的非常情况，由全国人民代表大会常务委员会以全体组成人员的三分之二以上的多数通过，可以推迟选举，延长本届全国人民代表大会的任期。")
  return (npcscOrgId, true, 2, 3)

private theorem termParagraph :
    source 60 "2" = .found CnLawNational.N.Constitution.S001.i_131.rules := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

private theorem extension_at :
    (source 60 "2").decode (extensionEvidence true) = some (npcscOrgId, true, 2, 3) ∧
    (source 60 "2").decode (extensionEvidence false) = none := by
  rw [termParagraph]
  simp [Lookup.decode, CnLawNational.N.Constitution.S001.i_131, extensionEvidence, guard]

example (actor : OrgId) (blocked : Bool) (yes members : Nat) :
    ((source 60 "2").decode (extensionEvidence true)).any (fun (holder, needsEmergency, num, den) =>
      actor == holder && blocked == needsEmergency && members > 0 && yes ≤ members &&
        num * members ≤ den * yes) = mayExtendTerm actor blocked yes members := by
  rw [extension_at.1]
  cases blocked <;> rfl

example : mayExtendTerm npcscOrgId true 4 6 ∧ !mayExtendTerm npcscOrgId true 3 6 ∧
    !mayExtendTerm npcOrgId true 4 6 ∧ !mayExtendTerm npcscOrgId false 4 6 := by decide

private def postEndYears (rules : List Norm) : Option Nat := do
  let r ← rules[2]?
  guard (r.kind == .procedure && r.who == "全国人民代表大会常务委员会" &&
    r.what == "必须完成下届全国人民代表大会代表的选举" && r.cond == ["非常情况结束后一年内"] &&
    r.when == "非常情况结束后一年内")
  return 1

example (ended elected : CnLaw.TimePeriod.Ymd) :
    (do
      let years ← (source 60 "2").decode postEndYears
      let last ← ended.addYearsClamped? years
      guard elected.valid
      return ended.lt elected && elected.le last) = electionAfterEmergency ended elected := by
  rw [termParagraph]
  rfl

example : electionAfterEmergency ⟨2024,2,29⟩ ⟨2024,2,28⟩ = some false ∧
    electionAfterEmergency ⟨2024,2,29⟩ ⟨2024,2,29⟩ = some false ∧
    electionAfterEmergency ⟨2024,2,29⟩ ⟨2025,2,28⟩ = some true ∧
    electionAfterEmergency ⟨2024,2,29⟩ ⟨2025,3,1⟩ = some false ∧
    electionAfterEmergency ⟨2024,2,29⟩ ⟨2025,2,29⟩ = none := by decide

private def presidiumSelection (rules : List Norm) : Option OrgId := do
  let [r] := rules | none
  guard (r.cond == ["全国人民代表大会举行会议的时候"])
  officer 0 .procedure "选举主席团主持会议" [r]

example : (source 61 "2").agreesWith presidiumSelection Function.electSessionPresidium.holder =
    some true ∧ presidiumMayChair npcOrgId true true ∧
    !presidiumMayChair npcscOrgId true true ∧ !presidiumMayChair npcOrgId true false := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl, rfl, rfl⟩

private def advanceMonths (rules : List Norm) : Option Nat := do
  let r ← rules[0]?
  guard (r.kind == .procedure && r.who == "全国人民代表大会常务委员会" &&
    r.what == "必须完成下届全国人民代表大会代表的选举" &&
    r.cond == ["全国人民代表大会任期届满的两个月以前"] && r.when == "任期届满的两个月以前")
  return 2

example (expiry completed : CnLaw.TimePeriod.Ymd) :
    (do
      let months ← (source 60 "2").decode advanceMonths
      let cutoff ← expiry.subMonthsClamped? months
      guard completed.valid
      return completed.le cutoff) = ordinaryElectionTimely expiry completed := by
  rw [termParagraph]
  rfl

example : ordinaryElectionTimely ⟨2024,4,30⟩ ⟨2024,2,29⟩ = some true ∧
    ordinaryElectionTimely ⟨2024,4,30⟩ ⟨2024,3,1⟩ = some false ∧
    ordinaryElectionTimely ⟨2023,4,30⟩ ⟨2023,2,29⟩ = none := by decide

private def minorityRequirement {Group : Type} (assessment : Group → FactStatus)
    (rules : List Norm) : Option Prop := do
  let r ← rules[1]?
  guard (r.kind == .duty && r.who == "各少数民族" && r.what == "应当有适当名额的代表" &&
    r.amt == "" && r.quote == "各少数民族都应当有适当名额的代表。")
  return ∀ g, assessment g = .established

example {Group : Type} (assessment : Group → FactStatus) :
    (source 59 "1").decode (minorityRequirement assessment) =
      some (minorityRepresentationSupported assessment) := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

-- Omit the denominator from the actual rule's quotation, preserving its
-- structured fields and the words “三分之二以上”. The evidence is now incomplete.
example : ((source 60 "2").decode fun rules => extensionEvidence true
    (rules.modify 1 fun r => {r with quote := "如果遇到不能进行选举的非常情况，由全国人民代表大会常务委员会以三分之二以上的多数通过，可以推迟选举，延长本届全国人民代表大会的任期。"})) = none := by
  rw [termParagraph]
  simp [Lookup.decode, CnLawNational.N.Constitution.S001.i_131, extensionEvidence, guard, List.modify]

/-- 实际抽取保留开放用语“适当”，未规定数额。单一抽象组只用于模型反向审计。 -/
def _root_.CnLaw.Semantics.Constitution.Congress.minorityRepresentationBindingReview
    (binding : CnLaw.LegalModel (FactStatus → Prop)) (snapshot electoralSnapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (input : CnLawNormVerify.Lookup) (edit : Norm → Norm) : Option Bool := input.decode fun rs => do
    let [original] := rs.filter (fun r => r.quote == binding.quotation) | none
    let r := edit original
    guard (r.kind == .duty && r.who == "各少数民族" && r.what == "应当有适当名额的代表" &&
      r.quote == binding.quotation && r.cond.isEmpty && r.exc.isEmpty && r.refs.isEmpty && r.scope.isEmpty)
    if r.amt == "" then return true
    else if r.amt == "一名" then return false else none
  let input := lookup binding.provision snapshot
  let floor (model : CnLaw.LegalModel (FactStatus → Prop)) (s : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Nat := do
    let [support] := model.supporting | none
    (lookup support.provision s).decode fun rs => do
      let [original] := rs.filter (fun r => r.quote == support.quotation) | none
      let r := edit original
      guard (r.kind == .right && r.who == "人口特少的民族" &&
        r.what == "至少应有代表一人" && r.amt == "至少一人" &&
        r.quote == "人口特少的民族，至少应有代表一人。" &&
        r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty)
      return 1
  [compare input id == some true,
   compare input (fun r => {r with amt := "一名"}) == some false,
   compare input (fun r => {r with amt := "待核数额"}) == none,
   compare input (fun r => {r with quote := ""}) == none,
   compare (lookup binding.provision {snapshot with items := []}) id == none,
   compare (lookup binding.provision {snapshot with edition := "missing-edition"}) id == none,
   binding.readingCompleteness == some true,
   ({binding with reading := {binding.reading with methods := []}}).readingCompleteness == some false,
   floor {binding with reading := {binding.reading with supporting := []}} electoralSnapshot id == none,
   floor binding electoralSnapshot id == some 1,
   floor binding electoralSnapshot (fun r => {r with who := "各少数民族"}) == none,
   floor binding electoralSnapshot (fun r => {r with amt := "两人"}) == none,
   floor binding {electoralSnapshot with edition := "other"} id == none,
   floor binding {electoralSnapshot with items := []} id == none]

-- 独立的审计证明：未认定或否定不能自动支持合规；充分认定才支持。
-- 若作者将绑定换成常量 true / false，这个等价性即无法通过。
example (status : FactStatus) : minorityRepresentationBinding.expected status ↔ status = .established :=
  ⟨fun h => h (), fun h _ => h⟩

/-- 独立从真实结构化期间字段解码；同数而单位不同不能通过模型对照。 -/
def _root_.CnLaw.Semantics.Constitution.Congress.ordinaryElectionBindingReview
    (binding : CnLaw.LegalModel (CnLaw.TimePeriod.Ymd → CnLaw.TimePeriod.Ymd → Option Bool))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (input : CnLawNormVerify.Lookup) (edit : Norm → Norm) : Option Bool := input.decode fun rs => do
    let [base] := rs.filter (·.quote == binding.quotation) | none
    let r := edit base
    guard (r.quote == binding.quotation && r.kind == .procedure && r.who == "全国人民代表大会常务委员会" &&
      r.what == "必须完成下届全国人民代表大会代表的选举" && r.exc.isEmpty && r.refs.isEmpty && r.scope.isEmpty && r.amt.isEmpty)
    let period ← if r.cond == ["全国人民代表大会任期届满的两个月以前"] && r.when == "任期届满的两个月以前" then some true
      else if r.cond == ["全国人民代表大会任期届满的两日以前"] && r.when == "任期届满的两日以前" then some false else none
    let dates : List (CnLaw.TimePeriod.Ymd × CnLaw.TimePeriod.Ymd) :=
      [(⟨2024,4,30⟩,⟨2024,2,29⟩),(⟨2024,4,30⟩,⟨2024,3,1⟩),(⟨2023,4,30⟩,⟨2023,2,29⟩)]
    return dates.all fun (expiry, completed) =>
      binding.expected expiry completed == (do
        let cutoff ← if period then expiry.subMonthsClamped? 2 else expiry.subDays? 2
        guard completed.valid
        return completed.le cutoff)
  let input := lookup binding.provision snapshot
  [compare input id == some true,
   compare input (fun r => {r with cond := ["全国人民代表大会任期届满的两日以前"], when := "任期届满的两日以前"}) == some false,
   compare input (fun r => {r with cond := ["非常情况结束后两个月以前"], when := "非常情况结束后两个月以前"}) == none,
   compare input (fun r => {r with cond := ["全国人民代表大会任期届满的两个工作日以前"], when := "任期届满的两个工作日以前"}) == none,
   compare input (fun r => {r with when := ""}) == none,
   compare (lookup binding.provision {snapshot with items := []}) id == none,
   compare (lookup binding.provision {snapshot with edition := "missing-edition"}) id == none,
   binding.expected ⟨2024,4,30⟩ ⟨2024,2,29⟩ == some true,
   binding.expected ⟨2024,4,30⟩ ⟨2024,3,1⟩ == some false,
   binding.expected ⟨2023,4,30⟩ ⟨2023,2,29⟩ == none]

end NormSemanticsPilot.CongressFixtures
end

section
namespace NormSemanticsPilot.LegislativeFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LegislativePowers

private def src (article : Nat) (paragraph := "1") :=
  lookup ⟨.registered constitution.law, constitution.edition, ⟨article, 0⟩, paragraph⟩ constitution

private def clean (r : Norm) := r.exc.isEmpty && r.cond.isEmpty && r.scope.isEmpty &&
  r.when.isEmpty && r.refs.isEmpty

private def grant (label : String) (rs : List Norm) : Option (OrgId × List Function) := do
  let [r] := rs.filter (fun n => n.quote.startsWith label) | none
  guard (clean r && r.amt.isEmpty && r.kind == .power)
  let actor ← match r.who with
    | "全国人民代表大会" => some npcOrgId
    | "全国人民代表大会常务委员会" => some npcscOrgId
    | _ => none
  let actions ← match r.what with
    | "修改宪法" => some [.amendConstitution]
    | "监督宪法的实施" => some [.superviseImplementation]
    | "制定和修改刑事、民事、国家机构的和其他的基本法律" => some [.enactBasicLaw, .amendBasicLaw]
    | _ => none
  return (actor, actions)

private def agrees (label : String) (actions : List Function) : Bool := Id.run do
  let some (actor, extracted) := (src 62).decode (grant label) | return false
  return decide (actions = extracted) && actions.all (fun f => holder f == some actor)

#guard agrees "（一）" [.amendConstitution] && agrees "（二）" [.superviseImplementation] &&
  agrees "（三）" [.enactBasicLaw, .amendBasicLaw]
#guard !agrees "（二）" [.amendConstitution]
#guard !agrees "（三）" [.enactBasicLaw]

private def proposal (byCommittee : Bool) (n total : Nat) : List Norm → Option Bool
  | [r] => do
    guard (clean r && r.kind == .procedure && r.what == "提议修改宪法" &&
      r.who == "全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表" &&
      r.amt == "五分之一以上")
    return byCommittee || (total > 0 && n ≤ total && total ≤ n * 5)
  | _ => none

example (committee : Bool) (n total : Nat) :
    (src 64).decode (proposal committee n total) = some (amendmentProposal committee n total) := by
  simp only [src, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  unfold amendmentProposal
  rw [Nat.mul_comm 5 n]
  rfl

private def vote (readQuote : Bool) (yes total : Nat) : List Norm → Option Bool
  | [r] => do
    guard (clean r && r.kind == .procedure)
    let valid := total > 0 && yes ≤ total
    if r.who == "全国人民代表大会" && r.what == "以全体代表的过半数通过法律和其他议案" &&
        r.amt == "过半数" then return valid && 2 * yes > total
    guard (readQuote && r.quote == "宪法的修改，由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表提议，并由全国人民代表大会以全体代表的三分之二以上的多数通过。")
    return valid && 3 * yes ≥ 2 * total
  | _ => none

#guard (src 64).decode (vote false 4 6) = none
#guard (src 64).agreesWith (vote true 4 6) (adoptedByVote .constitutionalAmendment npcOrgId 4 6) = some true
#guard (src 64).decode (vote true 3 6) = some false
#guard (src 64 "2").agreesWith (vote false 3 6) (adoptedByVote .lawOrOtherBill npcOrgId 3 6) = some true
#guard (src 64 "2").decode (vote false 4 6) = some true
#guard adoptedByVote .constitutionalAmendment npcscOrgId 4 6 = false

private def articleLines (heading nextHeading : String) : Option (List String) := do
  let text := include_str "../corpus/constitution-history/edition-2018.txt"
  let [_, tail] := text.splitOn heading | none
  let [body, _] := tail.splitOn nextHeading | none
  return (body.trimAscii.toString.splitOn "\n").filter (!·.isEmpty)

private def grantQuote (label : String) : Option Bool := do
  let lines ← articleLines "第六十二条" "第六十三条"
  let [line] := lines.filter (·.startsWith label) | none
  let rules ← (src 62).decode some
  let [r] := rules.filter (fun n => n.quote.startsWith label) | none
  return r.quote == line

#guard ["（一）", "（二）", "（三）"].all (fun label => grantQuote label == some true)
#guard (do
  let lines ← articleLines "第六十四条　" "第六十五条"
  let [a] ← (src 64).decode some | none
  let [b] ← (src 64 "2").decode some | none
  return lines == [a.quote, b.quote]) = some true

namespace Listed
open CnLaw.Semantics.Constitution.ListedPowers

private def record (label : String) (rules : List Norm) : Option Norm := do
  let [r] := rules.filter (fun n => n.quote.startsWith label) | none
  guard (clean r && r.amt.isEmpty && r.kind == .power && r.who == "全国人民代表大会")
  return r

#guard listed npcOrgId .approve .sarEstablishment .established = .negated
#guard listed npcOrgId .change .standingCommitteeDecision .undetermined = .undetermined
#guard listed npcscOrgId .revoke .standingCommitteeDecision .established = .negated

private def completeQuotes (edit : List Norm → List Norm) : Option Bool := do
  let _ :: items ← articleLines "第六十二条" "第六十三条" | none
  let rs ← (src 62).decode some
  return (edit rs).map Norm.quote == items

#guard completeQuotes id = some true
#guard completeQuotes (fun rs => rs.filter (fun r => !r.quote.startsWith "（十三）")) = some false
#guard completeQuotes (fun rs => rs ++ rs.filter (fun r => r.quote.startsWith "（十三）")) = some false

#guard (src 62).decode (fun rs => (record "（十六）" rs).map Norm.what) =
    some "应当由最高国家权力机关行使的其他职权"
-- Synthetic assessment applies to one named matter only; the residual text grants
-- no answer about either test matter on its own.
private def assessed (m : String) : FactStatus :=
  if m == "fixture-A" then .established else .undetermined
#guard otherPower npcOrgId "fixture-A" none = .undetermined
#guard otherPower npcOrgId "fixture-A" (some assessed) = .established
#guard otherPower npcOrgId "fixture-B" (some assessed) = .undetermined
#guard otherPower npcscOrgId "fixture-A" (some assessed) = .negated

end Listed
/-- 第64条第1款提议条件：实际结构字段与独立计数模型比较，不借引句填充通过条件。 -/
def _root_.CnLaw.Semantics.Constitution.LegislativePowers.amendmentProposalModelBindingReview
    (model : CnLaw.LegalModel (Bool → Nat → Nat → Bool))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let [n] ← (lookup model.provision data).decode some | none
    let r := edit n
    guard (r.quote == model.quotation && clean r && r.kind == .procedure && r.what == "提议修改宪法")
    let disjunction ← match r.who with
      | "全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表" => some true
      | "全国人民代表大会常务委员会并且五分之一以上的全国人民代表大会代表" => some false
      | "全国人民代表大会常务委员会或者四分之一以上的全国人民代表大会代表" => some true
      | _ => none
    let divisor ← if r.amt == "五分之一以上" && !(r.who.contains "四分之一") then some 5
      else if r.amt == "四分之一以上" && r.who.contains "四分之一" then some 4 else none
    return [true,false].all fun committee => [0,1,4,5,6,10,20,21].all fun n =>
      [0,5,10,20].all fun total =>
        let deputy := total > 0 && n ≤ total && total ≤ n * divisor
        model.expected committee n total == (if disjunction then committee || deputy else committee && deputy)
  let check := compare snapshot
  [check id == some true,
   check (fun r => {r with who := r.who.replace "或者" "并且"}) == some false,
   check (fun r => {r with who := r.who.replace "五分之一" "四分之一", amt := "四分之一以上"}) == some false,
   check (fun r => {r with amt := ""}) == none,
   check (fun r => {r with who := ""}) == none,
   compare {snapshot with items := []} id == none,
   compare {snapshot with edition := "2004-03-14"} id == none]

/-- 第64条表决：区分第一款仅引句保留的通过规则与第二款的完整结构字段。 -/
def _root_.CnLaw.Semantics.Constitution.LegislativePowers.adoptionVoteModelBindingReview
    (model : CnLaw.LegalModel (Motion → CnLaw.Organization.OrgId → Nat → Nat → Bool))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let [companion] := model.supporting | none
    let [n] ← (lookup companion.provision data).decode some | none
    let r := edit n
    guard (r.quote == companion.quotation && clean r && r.kind == .procedure)
    let actor ← if r.who == "全国人民代表大会" then some npcOrgId
      else if r.who == "全国人民代表大会常务委员会" then some npcscOrgId else none
    let inclusive ← if r.what == "以全体代表的过半数通过法律和其他议案" && r.amt == "过半数" then some false
      else if r.what == "以全体代表的半数以上通过法律和其他议案" && r.amt == "半数以上" then some true else none
    return [npcOrgId,npcscOrgId].all fun who => [0,1,3,4,5,6,7].all fun yes =>
      [0,5,6].all fun total => model.expected .lawOrOtherBill who yes total ==
        (who == actor && total > 0 && yes ≤ total && (if inclusive then yes + yes ≥ total else yes + yes > total))
  let quoted (data : CnLawNormVerify.Snapshot) : Option Bool := do
    let [n] ← (lookup model.provision data).decode some | none
    guard (n.quote == model.quotation && clean n && n.kind == .procedure &&
      n.what == "提议修改宪法" && n.amt == "五分之一以上")
    -- 通过门槛不在该记录结构字段中：只验证引句明确保留的数学判断。
    let text := "并由全国人民代表大会以全体代表的三分之二以上的多数通过。"
    guard (n.quote.endsWith text)
    return [npcOrgId,npcscOrgId].all fun who => [0,1,3,4,5,6,7].all fun yes =>
      [0,5,6].all fun total => model.expected .constitutionalAmendment who yes total ==
        (who == npcOrgId && total > 0 && yes ≤ total && yes + yes + yes ≥ total + total)
  let check := compare snapshot
  [check id == some true,
   check (fun r => {r with what := "以全体代表的半数以上通过法律和其他议案", amt := "半数以上"}) == some false,
   check (fun r => {r with who := "全国人民代表大会常务委员会"}) == some false,
   check (fun r => {r with what := "以出席代表的过半数通过法律和其他议案"}) == none,
   check (fun r => {r with amt := ""}) == none,
   compare {snapshot with items := []} id == none,
   compare {snapshot with edition := "2004-03-14"} id == none,
   quoted snapshot == some true,
   (lookup model.provision snapshot).decode (vote false 4 6) == none,
   quoted {snapshot with items := []} == none]

end NormSemanticsPilot.LegislativeFixtures
end

section
/-! Reviewed 2018 personnel clauses. Item labels in the source quotation identify the
record independently of generated list order. Decode the extracted fields separately. -/
namespace NormSemanticsPilot.PersonnelFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.Personnel

private def actorId : String → Option OrgId
  | "全国人民代表大会" => some npcOrgId
  | "全国人民代表大会常务委员会" => some npcscOrgId
  | _ => none

private def nominator : String → Option Nominator
  | "中华人民共和国主席" => some .president
  | "国务院总理" => some .premier
  | "中央军事委员会主席" => some .militaryChair
  | _ => none

private def readOffice : String → Option Office
  | "中华人民共和国主席" => some .president
  | "副主席" => some .vicePresident
  | "国务院总理" => some .premier
  | "国务院副总理" | "副总理" => some .vicePremier
  | "国务委员" => some .stateCouncillor
  | "各部部长" => some .minister
  | "各委员会主任" => some .commissionDirector
  | "审计长" => some .auditorGeneral
  | "秘书长" => some .secretaryGeneral
  | "中央军事委员会主席" => some .militaryChair
  | "中央军事委员会其他组成人员" => some .militaryMember
  | "国家监察委员会主任" => some .supervisionDirector
  | "最高人民法院院长" => some .courtPresident
  | "最高人民检察院检察长" => some .procuratorGeneral
  | _ => none

private def officeList (actor : OrgId) (action : Action) (who : Option Nominator)
    (text : String) : Option (List Power) := do
  -- Prefer a complete office name (including the 和 in 中华人民共和国).
  -- Interpret a conjunction only if each member is itself a recognized office.
  let groups ← (text.splitOn "、").mapM fun name => do
    if let some office := readOffice name then return [office]
    (name.splitOn "和").mapM readOffice
  let offices := groups.flatten
  return offices.map (fun office => ⟨actor, action, office, who⟩)

private def clause (actor : OrgId) (s : String) : Option (List Power) := do
  if let some offices := s.dropPrefix? "选举" then return ← officeList actor .elect none offices.toString
  if let some offices := s.dropPrefix? "罢免" then return ← officeList actor .remove none offices.toString
  let some rest := s.dropPrefix? "根据" | none
  let [who, object] := rest.toString.splitOn "的提名，决定" | none
  let some offices := object.dropSuffix? "的人选" | none
  officeList actor .decideNominee (some (← nominator who)) offices.toString

private def powers (label : String) (rules : List Norm) : Option (List Power) := do
  let [r] := rules.filter (fun r => r.quote.startsWith label) | none
  guard (r.kind == .power && r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty &&
    r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let actor ← actorId r.who
  return (← (r.what.splitOn "；").mapM (clause actor)).flatten

private def project (label : String) (office : Office) (rules : List Norm) : Option Power := do
  let [p] := (← powers label rules).filter (fun p => decide (p.office = office)) | none
  return p

private def source (article : Nat) :=
  lookup ⟨.registered constitution.law, constitution.edition, ⟨article, 0⟩, "1"⟩ constitution

-- The complete lists are checked, so losing or adding any office changes the result.
private def families : List (String × String × List Office) :=
  [("（四）", "（一）", [.president, .vicePresident]),
   ("（五）", "（二）", [.premier, .vicePremier, .stateCouncillor, .minister,
     .commissionDirector, .auditorGeneral, .secretaryGeneral]),
   ("（六）", "（三）", [.militaryChair, .militaryMember]),
   ("（七）", "（四）", [.supervisionDirector]),
   ("（八）", "（五）", [.courtPresident]),
   ("（九）", "（六）", [.procuratorGeneral])]

#guard families.all fun (pick, dismiss, offices) =>
  (source 62).agreesWith (powers pick) (offices.map selection) == some true &&
  (source 63).agreesWith (powers dismiss) (offices.map removal) == some true

#guard (source 62).agreesWith (project "（五）" .premier) (selection .premier) = some true ∧
    (source 62).agreesWith (project "（七）" .supervisionDirector) (selection .supervisionDirector) = some true ∧
    (source 63).agreesWith (project "（二）" .premier) (removal .premier) = some true ∧
    (source 63).agreesWith (project "（四）" .supervisionDirector) (removal .supervisionDirector) = some true

#guard (source 62).agreesWith (project "（五）" .premier)
    {selection .premier with nomination := some .premier} = some false ∧
    (source 62).agreesWith (project "（五）" .premier) {selection .premier with action := .elect} = some false ∧
    (source 63).agreesWith (project "（四）" .supervisionDirector)
      {removal .supervisionDirector with actor := npcscOrgId} = some false ∧
    (source 62).agreesWith (project "（七）" .premier) (selection .premier) = none

-- Item 5 retains the nomination inside what. Its separate condition list is empty.
#guard (source 62).decode (fun rules => do
  let [r] := rules.filter (fun r => r.quote.startsWith "（五）") | none
  return r.cond) = some []

-- Change only the data under test. The common verifier must follow the new
-- nominator and refuse an unqualified decision when the nomination is omitted.
private def withDecisionText (text : String) (rules : List Norm) :=
  rules.map (fun r => if r.quote.startsWith "（五）" then { r with what := text } else r)

#guard (source 62).decode (fun rs => project "（五）" .premier
    (withDecisionText "根据国务院总理的提名，决定国务院总理的人选" rs)) =
      some {selection .premier with nomination := some .premier}
#guard (source 62).decode (fun rs => project "（五）" .premier
    (withDecisionText "决定国务院总理的人选" rs)) = none

private def changedPremierAgrees (edit : Norm → Norm) : Option Bool := do
  let actual ← (source 62).decode fun rules => project "（五）" .premier
    (rules.map fun r => if r.quote.startsWith "（五）" then edit r else r)
  return decide (actual = selection .premier)

#guard changedPremierAgrees id = some true
#guard changedPremierAgrees (fun r => {r with cond := ["新增前提"]}) = none
#guard changedPremierAgrees (fun r => {r with exc := ["新增例外"]}) = none
#guard changedPremierAgrees (fun r => {r with scope := "新增范围"}) = none

private def wrongEdition := lookup ⟨.registered constitution.law, "2004-03-14", ⟨62, 0⟩, "1"⟩ constitution
example : wrongEdition = .unavailableEdition := rfl
example : wrongEdition.agreesWith (project "（五）" .premier) (selection .premier) = none := rfl

example : (selection .premier).nominationEvidence (fun _ => .undetermined) = .undetermined := rfl

#guard (source 62).decode (fun rs => powers "（五）"
    (withDecisionText "根据中华人民共和国主席的提名，决定国务院总理的人选；未解析的另一项职权" rs)) = none
#guard (source 63).decode (powers "（七）") = none

-- Independent source channel: use article boundaries and the item label to
-- read each edition's actual line from the digest-checked corpus.
private def seventh (text : String) : Option String := do
  let [_, rest] := text.splitOn "第六十二条" | none
  let [body, _] := rest.splitOn "第六十三条" | none
  let [line] := (body.splitOn "\n").filter (·.startsWith "（七）") | none
  return line

private def oldLine := seventh (include_str "../corpus/constitution-history/edition-2004.txt")
private def currentLine := seventh (include_str "../corpus/constitution-history/edition-2018.txt")

private def quoteTrial (replacement : Option String) : Option (Bool × Bool) := do
  let expected ← currentLine
  let rules ← (source 62).decode some
  let updated := rules.map fun r =>
    if r.quote.startsWith "（七）" then {r with quote := replacement.getD r.quote} else r
  let [r] := updated.filter (fun n => n.quote.startsWith "（七）") | none
  let p ← project "（七）" .supervisionDirector updated
  return (decide (p = selection .supervisionDirector), r.quote == expected)

#guard oldLine = some "（七）选举最高人民法院院长；"
#guard currentLine = some "（七）选举国家监察委员会主任；"
#guard quoteTrial none = some (true, true)
#guard quoteTrial oldLine = some (true, false)

end NormSemanticsPilot.PersonnelFixtures
end

section
/-! Dated evidence audit. The 2018 Constitution and the Electoral Law as amended
on 2020-10-17 are examined together on 2020-10-18, its first effective day. -/
namespace NormSemanticsPilot.RepresentationEvidence
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.Congress
open CnLaw.Interpretation

private def representation := lookup ⟨.registered constitution.law, constitution.edition, ⟨59,0⟩, "1"⟩ constitution
#guard representation.decode (fun rules => do
  let [r] := rules.filter (fun r => r.kind == .duty && r.who == "各少数民族") | none
  return (r.what, r.amt, r.quote)) =
    some ("应当有适当名额的代表", "", "各少数民族都应当有适当名额的代表。")

private def minimum (rules : List Norm) : Option Nat := do
  let [r] := rules.filter (fun r => r.who == "人口特少的民族") | none
  guard (r.kind == .right && r.what == "至少应有代表一人" && r.amt == "至少一人" &&
    r.quote == "人口特少的民族，至少应有代表一人。" &&
    r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty)
  return 1

#guard electoral.edition == "2020-10-17"

private def floorOnReviewedDay (day : Nat) : Option Nat := do
  guard (day == 20201018)
  (lookup ⟨.registered electoral.law, electoral.edition, ⟨18,0⟩, "1"⟩ electoral).decode minimum

-- This predicate evaluates only the applicable statutory floor. Qualification
-- as a very small population is externally established, as is the seat count.
private def meetsFloor (floor : Option Nat) (qualifies : FactStatus) (seats : Option Nat) : FactStatus :=
  match floor, qualifies, seats with
  | some n, .established, some k => FactStatus.ofBool (n ≤ k)
  | _, _, _ => .undetermined

#guard floorOnReviewedDay 20201018 = some 1
#guard meetsFloor (floorOnReviewedDay 20201017) .established (some 1) = .undetermined
#guard meetsFloor (floorOnReviewedDay 20201018) .undetermined (some 1) = .undetermined
#guard meetsFloor (floorOnReviewedDay 20201018) .established none = .undetermined
#guard meetsFloor (floorOnReviewedDay 20201018) .established (some 0) = .negated
#guard meetsFloor (floorOnReviewedDay 20201018) .established (some 1) = .established
#guard meetsFloor (floorOnReviewedDay 20201018) .established (some 2) = .established

-- Reverse audit of the actual public Art. 59 model. An established floor alone
-- supplies no all-things-considered assessment of appropriateness for every group.
example : ¬ minorityRepresentationSupported (fun _ : Unit => .undetermined) := by
  intro h
  cases h ()
example : minorityRepresentationSupported (fun _ : Unit => .established) := fun _ => rfl

-- The National People's Congress is the institution receiving the deputies.
-- Its Standing Committee distributes seats. The qualification for the floor
-- remains an external fact. Read the two sentences together.
open CnLaw.Semantics.OrganizationAuthority in
private def scopedFloor (edition : String) (target : Option OrgId)
    (edit : List Norm → List Norm) : Option Bool := do
  let recipient ← target
  let organ ← representation.decode fun rs => do
    let [r] := rs.filter (fun r => r.kind == .definition) | none
    guard (r.who == "全国人民代表大会" && r.what == "由省、自治区、直辖市、特别行政区和军队选出的代表组成")
    return npcOrgId
  let rules ← (lookup ⟨.registered electoral.law, edition, ⟨18,0⟩, "1"⟩ electoral).decode (some ∘ edit)
  let [allocation] := rules.filter (fun r => r.kind == .duty) | none
  guard (rules.length == 2 && allocation.scope == "全国少数民族" &&
    allocation.who == "全国人民代表大会常务委员会" && allocation.exc.isEmpty &&
    allocation.cond.isEmpty && allocation.refs.isEmpty && allocation.when.isEmpty && allocation.amt.isEmpty &&
    allocation.what == "参照各少数民族的人口数和分布等情况，分配给各省、自治区、直辖市的人民代表大会选出全国少数民族应选全国人民代表大会代表" &&
    allocation.quote == "全国少数民族应选全国人民代表大会代表，由全国人民代表大会常务委员会参照各少数民族的人口数和分布等情况，分配给各省、自治区、直辖市的人民代表大会选出。")
  let bound ← minimum rules
  guard (bound == 1)
  return organ == recipient

open CnLaw.Semantics.OrganizationAuthority in
#guard scopedFloor electoral.edition (some npcOrgId) id == some true
open CnLaw.Semantics.OrganizationAuthority in
#guard scopedFloor electoral.edition (some npcOrgId) List.reverse == some true
open CnLaw.Semantics.OrganizationAuthority in
#guard scopedFloor electoral.edition (some npcscOrgId) id == some false
open CnLaw.Semantics.OrganizationAuthority in
#guard scopedFloor "" (some npcOrgId) id == none
#guard scopedFloor electoral.edition none id == none
open CnLaw.Semantics.OrganizationAuthority in
#guard scopedFloor electoral.edition (some npcOrgId) (List.filter (fun r => r.kind != .duty)) == none

-- Art. 59(2) supplies a second actor anchor. Presiding over elections
-- and allocating seats are different functions of the same committee.
private def presiding := lookup ⟨.registered constitution.law, constitution.edition, ⟨59,0⟩, "2"⟩ constitution

private def sameCommittee (edit : Norm → Norm) : Option Bool := do
  let [chair] ← presiding.decode some | none
  guard (chair.kind == .procedure && chair.what == "主持全国人民代表大会代表的选举" &&
    chair.quote == "全国人民代表大会代表的选举由全国人民代表大会常务委员会主持。")
  let rules ← (lookup ⟨.registered electoral.law, electoral.edition, ⟨18,0⟩, "1"⟩ electoral).decode some
  let [alloc] := rules.filter (fun r => r.kind == .duty) | none
  let identify := fun name =>
    if name == "全国人民代表大会常务委员会" then some CnLaw.Semantics.OrganizationAuthority.npcscOrgId
    else if name == "全国人民代表大会" then some CnLaw.Semantics.OrganizationAuthority.npcOrgId
    else none
  let presidingActor ← identify chair.who
  let allocatingActor ← identify (edit alloc).who
  return presidingActor == Function.presideDeputyElection.holder && allocatingActor == presidingActor

#guard sameCommittee id == some true
#guard sameCommittee (fun r => {r with who := "全国人民代表大会"}) == some false
#guard sameCommittee (fun r => {r with who := ""}) == none

-- Combined projection, with the identical edited allocation record used by
-- both checks. Unreviewed duties and scope strings have no supported decoding.
open CnLaw.Semantics.OrganizationAuthority in
private def allocationRole (edition : String) (target : Option OrgId)
    (edit : Norm → Norm) : Option Bool := do
  let scopeMatches ← scopedFloor edition target (List.map (fun r => if r.kind == .duty then edit r else r))
  let sharedActor ← sameCommittee edit
  return scopeMatches && sharedActor

open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole electoral.edition (some npcOrgId) id == some true
open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole electoral.edition (some npcOrgId)
  (fun r => {r with what := "全国人民代表大会常务委员会组成人员的名额"}) == none
open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole electoral.edition (some npcOrgId)
  (fun r => {r with scope := "全国人民代表大会常务委员会"}) == none
open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole electoral.edition (some npcOrgId)
  (fun r => {r with what := "全国人民代表大会常务委员会组成人员的名额", scope := "全国人民代表大会常务委员会"}) == none
open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole "" (some npcOrgId) id == none
open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole electoral.edition (some npcscOrgId) id == some false

-- Synthetic only: two expressly stipulated, equally admissible readings, with
-- distinct fixture source tags. Neither is asserted as an interpretation of Art. 59.
private def reading (tag : String) (threshold : Nat) : Candidate Nat :=
  { id := tag, provisionId := "fixture:threshold", methods := [.literal],
    basis := {kind := .doctrinalOpinion, sourceTitle := tag, effectiveDate := some 20200101,
              scopeNote := "synthetic only"}, status := .admissibleOpen,
    applies := fun _ => True, holds := fun seats => threshold ≤ seats }

private def loose := reading "synthetic-source-A" 1
private def strict := reading "synthetic-source-B" 2

private theorem diverge : loose.holds 1 ∧ ¬ strict.holds 1 := by
  simp [loose, strict, reading]
example (outcome : Prop) : ¬ ConclusionAt [loose, strict] 20201018 1 outcome := by
  intro h
  have a := h.2 loose (by simp) (by exact ⟨rfl, rfl, trivial⟩)
  have b := h.2 strict (by simp) (by exact ⟨rfl, rfl, trivial⟩)
  exact diverge.2 (b.mpr (a.mp diverge.1))

-- Separate synthetic statute, not authority for constitutional representation quotas.
open CnLaw.InterpretiveAuthority
private def instrument : InterpretiveAuthorization :=
  { basis := {kind := .legislativeInterpretation, sourceTitle := "synthetic statute instrument",
              documentNumber := "fixture-A", effectiveDate := some 20201018}
    issuer := .npcStanding, matter := .statuteMeaning
    procedure := {publishedAsOfficialGazette := true, formIsRecognized := true, documentNumber := "fixture-A", documentNumberIssuer := some .npcStanding, numberMatchesForm := true}
    publication := ⟨20201018, 20201018, 20201018, none⟩
    issuerVerified := .established, textVerified := .established, factsVerified := .established }

private def bindingChoices (proof : Option InterpretiveAuthorization) (day : Nat) : List String := Id.run do
  let some a := proof | return []
  let bound := {loose with basis := instrument.basis}
  return ([bound, strict].filter fun c =>
    (AuthorizedCandidate.mk a c).authorizedForConclusion day).map Candidate.id

#guard bindingChoices (some instrument) 20201018 = [loose.id]
#guard bindingChoices none 20201018 = []
#guard bindingChoices (some {instrument with issuerVerified := .undetermined}) 20201018 = []
#guard bindingChoices (some instrument) 20201017 = []

private def boundReading : AuthorizedCandidate Nat :=
  ⟨instrument, {loose with basis := instrument.basis}⟩
private def otherReading : AuthorizedCandidate Nat := ⟨instrument, strict⟩

-- The authorized-conclusion API also checks eligibility in this case.
example : AuthorizedConclusionAt [boundReading, otherReading] 20201018 1 True := by
  constructor
  · exact ⟨boundReading, by simp, rfl, ⟨rfl, rfl, trivial⟩⟩
  · intro ac hmem hbinding _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨fun _ => trivial, fun _ => diverge.1⟩
    · contradiction

end NormSemanticsPilot.RepresentationEvidence
end

section
namespace NormSemanticsPilot.CommitteeTermFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.StandingCommitteeTerm

private def src (article : Nat) (path : String) :=
  lookup ⟨.registered constitution.law, constitution.edition, ⟨article, 0⟩, path⟩ constitution

private def title : String → Option Office
  | "委员长" => some .chair
  | "副委员长" => some .viceChair
  | "秘书长" => some .secretaryGeneral
  | "委员" => some .member
  | _ => none

-- The snapshot separates each Art. 65 office onto its own path.
private def officeAt (path : String) : Option Office := (src 65 path).decode fun rs => do
  let [r] := rs | none
  guard (r.kind == .definition && r.who == "全国人民代表大会常务委员会" &&
    r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty)
  let some office := r.what.dropPrefix? "组成人员包括" | none
  title ((office.dropSuffix? "若干人").getD office).toString

#guard ["2","3","4","5"].mapM officeAt =
    some [.chair,.viceChair,.secretaryGeneral,.member]
#guard officeAt "6" = none

private def termLimit (o : Office) (n : Nat) : List Norm → Option Bool
  | [r] => do
    guard (r.kind == .prohibition && r.what == "连续任职不得超过两届" &&
      r.when == "连续任职" && r.amt == "两届" && r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty)
    let covered ← (r.who.splitOn "、").mapM title
    guard (covered.contains o)
    return n ≤ 2
  | _ => none

#guard [Office.chair,.viceChair,.secretaryGeneral,.member].all fun o =>
  [2,3].all fun n => (src 66 "2").decode (termLimit o n) == withinConsecutiveLimit o n

private def continuation (elected : FactStatus) (committee congress : Nat) : List Norm → Option (Bool × FactStatus)
  | [r] => do
    guard (r.kind == .procedure && r.who == "全国人民代表大会常务委员会" &&
      r.what == "每届任期同全国人民代表大会每届任期相同，行使职权到下届全国人民代表大会选出新的常务委员会为止" &&
      r.when == "每届" && r.exc.isEmpty && r.cond.isEmpty && r.scope.isEmpty)
    return (committee == congress, elected.not)
  | _ => none

private theorem termAnchor : src 66 "1" = .found CnLawNational.N.Constitution.S001.i_146.rules := by
  simp only [src, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

example (e : FactStatus) (a b : Nat) : (src 66 "1").decode (continuation e a b) =
    some (sameTerm a b, outgoingContinues e) := by
  rw [termAnchor]
  simp [Lookup.decode, CnLawNational.N.Constitution.S001.i_146, continuation, guard,
    sameTerm, outgoingContinues]

#guard outgoingContinues .undetermined = .undetermined
#guard outgoingContinues .established = .negated
#guard outgoingContinues .negated = .established

-- Only the duty, actor, allocation criterion and absence of qualifications
-- are projected. Neither a seat count nor an assessment is extracted here.
private def allocationDuty (edit : Norm → Norm) : Option Bool :=
  (src 65 "6").decode fun rs => do
    let [n] := rs | none
    let r := edit n
    guard (r.who == "全国人民代表大会常务委员会" &&
      r.what == "组成人员中应当有适当名额的少数民族代表" && r.amt == "适当名额" &&
      r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty && r.refs.isEmpty && r.when.isEmpty)
    return r.kind == .duty

#guard allocationDuty id == some true
#guard allocationDuty (fun r => {r with kind := .prohibition}) == some false
#guard allocationDuty (fun r => {r with amt := "一名"}) == none
#guard minorityAllocationCompliance .undetermined == .undetermined
#guard minorityAllocationCompliance .established == .established
#guard minorityAllocationCompliance .negated == .negated

open CnLaw.Semantics.OrganizationAuthority in
private def memberPower (edit : Norm → Norm) : Option Bool := (src 65 "7").decode fun rs => do
  let [n] := rs | none
  let r := edit n
  guard (r.kind == .power && r.what == "选举并有权罢免全国人民代表大会常务委员会的组成人员" &&
    r.exc.isEmpty && r.cond.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let who ← if r.who == "全国人民代表大会" then some npcOrgId
    else if r.who == "全国人民代表大会常务委员会" then some npcscOrgId else none
  return electsOrMayRemoveMembers who npcscOrgId

#guard memberPower id == some true
#guard memberPower (fun r => {r with who := "全国人民代表大会常务委员会"}) == some false
#guard memberPower (fun r => {r with who := ""}) == none


/-- 真实条文条件与个案选举事实分开；直接的 LegalModel 声明即为发现入口。 -/
def _root_.CnLaw.Semantics.Constitution.StandingCommitteeTerm.committeeTermModelBindingReview
    (model : CnLaw.LegalModel ((Nat → Nat → Bool) × (FactStatus → FactStatus)))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let check (s : CnLawNormVerify.Snapshot) (edit : Norm → Norm)
      (elected : FactStatus) (a b : Nat) : Option (Bool × FactStatus) :=
    (lookup model.provision s).decode fun rs => do
      let [original] := rs | none
      let r := edit original
      guard (r.quote == model.quotation)
      continuation elected a b [r]
  [model.readingCompleteness == some true,
   [FactStatus.established,.negated,.undetermined].all (fun e =>
     [(5,5),(5,6),(6,6)].all fun (a,b) => check snapshot id e a b ==
       some (model.expected.1 a b, model.expected.2 e)),
   check snapshot id .undetermined 5 5 == some (true,.undetermined),
   check snapshot (fun r => {r with what := r.what.replace "选出新的常务委员会为止" "届满为止"}) .undetermined 5 5 == none,
   check {snapshot with edition := "wrong-edition"} id .undetermined 5 5 == none,
   check {snapshot with items := []} id .undetermined 5 5 == none]


/-- 类型建模本身也给出真实明列类别的独立对照；不由构造子数推断人员数量。 -/
def _root_.CnLaw.Semantics.Constitution.StandingCommitteeTerm.committeeOfficeTypeModelReview
    (model : CnLaw.LegalModel (List Office)) (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let sources := model.reading.source :: model.supporting
  let decode (source : CnLaw.LawSource.SourceText) (s : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Office :=
    (lookup source.provision s).decode fun rs => do
      let [original] := rs | none
      let r := edit original
      guard (r.quote == source.quotation && r.kind == .definition &&
        r.who == "全国人民代表大会常务委员会" && r.cond.isEmpty && r.exc.isEmpty &&
        r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
      let text ← r.what.dropPrefix? "组成人员包括"
      title ((text.dropSuffix? "若干人").getD text).toString
  let compare (ss : List CnLaw.LawSource.SourceText) (s : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let actual ← ss.mapM (fun source => decode source s edit)
    return decide (actual.Perm model.expected)
  [model.readingCompleteness == some true,
   sources.length == 4,
   compare sources snapshot id == some true,
   compare sources.reverse snapshot id == some true,
   compare (sources.drop 1) snapshot id == some false,
   compare (sources ++ [model.reading.source]) snapshot id == some false,
   compare sources snapshot (fun r => {r with who := "全国人民代表大会"}) == none,
   compare sources {snapshot with edition := "wrong-edition"} id == none,
   compare sources {snapshot with items := []} id == none,
   compare sources snapshot (fun r => if r.what == "组成人员包括秘书长" then
     {r with what := "组成人员包括委员长"} else r) == some false]

end NormSemanticsPilot.CommitteeTermFixtures
end

section
/-! 2018年宪法修正案第52条的局部条号沿革。旧版以已固定历史正文的版本和摘要标注；
2018年版另从全国抽取数据回读。法源、手工核对范围及未决问题见专题说明。 -/
namespace NormSemanticsPilot.SupervisionCommissionHistory

open CnLaw CnLaw.Semantics.Constitution.SupervisionCommissions

-- An empty predecessor lookup also succeeds when the addition record is missing.
example : ⟨[], [CnLaw.Semantics.Constitution.edition2018.position ⟨124,0⟩ [1]]⟩ ∈ amendment.changes := by decide

private def sourceText (article : Nat) (path : String) : Option String :=
  match lookup ⟨.registered "cn_01_001", "2018-03-11", ⟨article, 0⟩, path⟩ constitution with
  | .found [r] => some r.quote
  | _ => none

-- 路径 "7" 是全国数据的定位键，包含逐项拆分的列表行。
example : sourceText 124 "1" = some "中华人民共和国设立国家监察委员会和地方各级监察委员会。" ∧
    sourceText 124 "7" = some "监察委员会的组织和职权由法律规定。" ∧
    sourceText 129 "1" = some "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。" := by
  simp only [sourceText, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl, rfl⟩

example : sourceText 124 "6" = some
    "监察委员会主任每届任期同本级人民代表大会每届任期相同。国家监察委员会主任连续任职不得超过两届。" := by
  simp only [sourceText, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

example : ¬ directorTermWithinArt124 .national 5 5 3 ∧ directorTermWithinArt124 .local 5 5 3 := by
  rw [nationalTerm_iff, localTerm_iff]
  decide

end NormSemanticsPilot.SupervisionCommissionHistory
end

section
/-! 2023年《立法法》第105条第1款。全国性法律就同一事项的新一般规定与旧特别规定不一致且
不能确定如何适用时的裁决权限。此为法定职权，无委托或地方辖区要件。
固定核查日为本版施行日；个案事实由调用者提供。 -/
namespace NormSemanticsPilot.OrganizationAuthority

open CnLaw CnLaw.Organization CnLaw.Semantics.Legislation CnLaw.Semantics.OrganizationAuthority

private def legislationEffectiveDay : Nat := 20230315

private def provision : CnLaw.LawSource.Provision := ⟨.registered "cn_02_035", "2023-03-13", ⟨105, 0⟩, "1"⟩

#guard !CnLawNormVerify.snapshotMatchesSource {legislation2023 with items := []}
  CnLawNational.S.Constitutional.S035.statute "2023-03-15"
#guard !CnLawNormVerify.snapshotMatchesSource {legislation2023 with items := electoral.items}
  CnLawNational.S.Constitutional.S035.statute "2023-03-15"
#guard lookup {provision with edition := "2000-03-15"} legislation2023 == .unavailableEdition

private def extractedWho : Option String :=
  match lookup provision legislation2023 with
  | .found [r] => if r.kind == .power then some r.who else none
  | _ => none

private theorem source_actor : extractedWho = some "全国人民代表大会常务委员会" := by
  simp only [extractedWho, lookup, provision, legislation2023, CnLawNational.N.Constitutional.S035.items,
    List.filter_append]
  decide

-- The source-side identification is specific to this reviewed paragraph and edition.
-- Require the exact actor on the active official record; no alias or substring search.
private def sourceActor : Option OrgId :=
  match resolveOrgAt empiricalOrgs npcscOrgId legislationEffectiveDay, extractedWho with
  | .active rec, some who => if rec.name == who then some rec.org else none
  | _, _ => none

private theorem source_identified : sourceActor = some npcscOrgId := by
  unfold sourceActor
  rw [source_actor]
  decide

private def modelActor (route : Outcome) : Option OrgId :=
  match route with
  | .refer a => orgIdOfConflictAuthority a
  | _ => none

private def expectedActor := modelActor (referral (some .oldSpecialNewGeneralLaws))

private inductive Finding where
  | supported | authorityUnresolved | differentActors | actorUnresolved
  deriving DecidableEq

-- Identity compares the two identified actors. Authority evidence comes independently
-- from the existing referral model on supplied facts; missing facts remain open.
private def compareActors (source modeled : Option OrgId) (evidence : Outcome) : Finding :=
  match source, modeled with
  | some a, some b =>
    if a != b then .differentActors
    else if modelActor evidence == some b then .supported else .authorityUnresolved
  | _, _ => .actorUnresolved

private def establishedRoute :=
  art105Laws true true true ⟨some .left, some .right⟩

example : compareActors sourceActor expectedActor establishedRoute = .supported := by
  rw [source_identified]
  decide

example : compareActors sourceActor expectedActor (referral none) = .authorityUnresolved := by
  rw [source_identified]
  decide

-- Negative control: substitute the State Council from the existing administrative-regulation
-- route for the actor of paragraph 1. This tests distinct IDs, not a reported extraction error.
example : compareActors sourceActor (modelActor (referral (some .oldSpecialNewGeneralAdmin)))
    establishedRoute = .differentActors := by
  rw [source_identified]
  decide

end NormSemanticsPilot.OrganizationAuthority
end

section
/-! 第95条原有核验及第96条第二款的审核词项。模型作者不操作 Norm 字段。 -/
namespace CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw CnLaw.Organization
/-! ## Norm–Semantics 对照接口
输入为调用方按版本、条款定位的记录；这里仅核验其字段及语义。 -/

def compareUnits (autonomous : Bool) (base r : CnLaw.Norm) : Option Bool := do
  guard (r == {base with who := r.who} && r.kind == .other &&
    r.what == (if autonomous then "设立自治机关；自治机关的组织和工作根据宪法第三章第五节、第六节规定的基本原则由法律规定"
      else "设立人民代表大会和人民政府"))
  CnLawNormVerify.compareEnumeration (r.who.splitOn "、") unitFromText
    (if autonomous then autonomousUnits else unitsInFirstParagraph)

def compareReferencedPrinciples (base r : CnLaw.Norm) : Option Bool := do
  guard (r == {base with what := r.what} && r.kind == .other)
  let sections ← match r.what with
    | "设立自治机关；自治机关的组织和工作根据宪法第三章第五节、第六节规定的基本原则由法律规定" => some [5,6]
    | "设立自治机关；自治机关的组织和工作根据宪法第三章第五节规定的基本原则由法律规定" => some [5]
    | _ => none
  return decide (sections.Perm autonomousPrincipleSections)

private def standingTemplate : Norm :=
  {kind := .other, who := "县级以上的地方各级人民代表大会", what := "设立常务委员会",
    quote := "县级以上的地方各级人民代表大会设立常务委员会。"}

private def standingPhrases : List (String × List Level) :=
  [("县级以上的地方各级人民代表大会", [.county,.aboveCounty]),
   ("高于县级的地方各级人民代表大会", [.aboveCounty]),
   ("地方各级人民代表大会", [.belowCounty,.county,.aboveCounty])]

/-- 审核侧，仅对已核定表述比较，不把抽取结构交给模型作者。 -/
def standingCommitteeScopeReview (model : CnLaw.LegalModel (List Level))
    (source : CnLawNormVerify.Snapshot) : List Bool :=
  let binding := model
  let compare := CnLawNormVerify.compareReviewedScope binding standingTemplate standingPhrases
  let input := CnLawNormVerify.lookup binding.provision source
  let edit (f : Norm → Norm) : Option Bool := do
    let [r] ← input.decode some | none
    compare (.found [f r])
  [compare input == some true,
   edit id == some true,
   edit (fun r => {r with who := "高于县级的地方各级人民代表大会"}) == some false,
   edit (fun r => {r with who := "地方各级人民代表大会"}) == some false,
   edit (fun r => {r with who := "待核层级"}) == none,
   edit (fun r => {r with exc := ["待核例外"]}) == none,
   edit (fun r => {r with scope := "待核范围"}) == none,
   compare (CnLawNormVerify.lookup binding.provision {source with items := []}) == none,
   compare .unreadPosition == none,
   compare (CnLawNormVerify.lookup binding.provision {source with edition := "missing-edition"}) == none,
   binding.readingCompleteness == some true,
   ({binding with reading := {binding.reading with methods := []}}).readingCompleteness == some false,
   ({binding with reading := {binding.reading with source := {binding.reading.source with quotation := ""}}}).readingCompleteness == some false,
   ({binding with reading := {binding.reading with conclusion := ""}}).readingCompleteness == some false]

def compareRoles (r p : CnLaw.Norm) : Option Bool := do
  guard (r.what == "组织由法律规定" && r.who == "地方各级人民代表大会和地方各级人民政府" &&
    p.kind == .definition && p.who == "地方各级人民代表大会" && p.what == "是地方国家权力机关")
  return organOfLocalStatePower == .congress && statutoryMatters .congress == [.organization] &&
    statutoryMatters .government == [.organization] && statutoryMatters .autonomousOrgan == [.organization,.work]

/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

def establishmentRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 : String) : List Bool :=
  let row (a : Nat) (p : String) : Option Norm := do
    let [r] ← (lookup ⟨.registered constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution).decode some | none
    return r
  let anchored (text sep : String) := Id.run do
    let mut expected := []
    for (a,p,h) in [(95,"1","第九十五条"),(95,"2",""),(95,"3",""),(96,"1","第九十六条"),(96,"2","")] do
      let some r := row a p | return false
      expected := expected ++ [(if h.isEmpty then "" else h ++ sep) ++ r.quote]
    return ((text.splitOn "\n").dropWhile (!·.startsWith "第九十五条")).take 5 == expected
  let units (autonomous : Bool) (edit : Norm → Norm) : Option Bool := do
    let base ← row 95 (if autonomous then "3" else "1")
    compareUnits autonomous base (edit base)
  let referencedPrinciples (edit : Norm → Norm) : Option Bool := do
    let base ← row 95 "3"
    compareReferencedPrinciples base (edit base)
  let roles : Option Bool := do
    let r ← row 95 "2"
    let p ← row 96 "1"
    compareRoles r p
  [anchored edition_1982 "　",
   anchored edition_2004 " ",
   anchored edition_2018 "　",
   units false id == some true && units true id == some true,
   units true (fun r => {r with who := "自治县、自治区、自治州"}) == some true,
   units true (fun r => {r with who := "自治区、自治州、民族乡"}) == some false,
   units false (fun r => {r with who := r.who.replace "民族乡、" ""}) == some false,
   units false (fun r => {r with who := "待核地域"}) == none,
   requiredByArt95 .ethnicTownship .government && !requiredByArt95 .ethnicTownship .autonomousOrgan,
   referencedPrinciples id == some true,
   referencedPrinciples (fun r => {r with what := r.what.replace "、第六节" ""}) == some false,
   referencedPrinciples (fun r => {r with what := ""}) == none,
   requiresStandingCommittee .congress none == .undetermined,
   requiresStandingCommittee .government (some .county) == .negated,
   roles == some true,
   lookup ⟨.registered constitution.law,"2004-03-14",⟨96,0⟩,"2"⟩ constitution == .unavailableEdition]

end CnLaw.Semantics.Constitution.LocalOrgans
end

section
namespace CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers
open CnLaw CnLaw.Organization
/-! ## 原文术语映射 -/
private def districtFromText : String → Option District
  | "省" => some .province
  | "直辖市" => some .municipality
  | "设区的市" => some .dividedCity
  | "县" => some .county
  | "不设区的市" => some .undividedCity
  | "市辖区" => some .municipalDistrict
  | "乡" => some .township
  | "民族乡" => some .ethnicTownship
  | "镇" => some .town
  | _ => none

/-! ## Norm–Semantics 对照接口 -/
private def compareElection (r : Norm) : Option Bool := do
  guard (r.kind == .procedure && r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty &&
    r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty && r.who.endsWith "的人民代表大会代表")
  let method ← match r.what with
    | "由下一级的人民代表大会选举" => some Election.lowerCongress
    | "由选民直接选举" => some .direct
    | _ => none
  let tokens := (r.who.dropEnd "的人民代表大会代表".length).toString.splitOn "、"
  let binding ← if r.quote == indirectElectionScope.quotation then some (indirectElectionScope, Election.lowerCongress)
    else if r.quote == directElectionScope.quotation then some (directElectionScope, Election.direct) else none
  let agrees ← CnLawNormVerify.compareEnumeration tokens districtFromText binding.1.expected
  return method == binding.2 && agrees

private def compareElectionMatters (r : Norm) : Option Bool := do
  guard (r.kind == .other && r.who == "地方各级人民代表大会代表" && r.cond.isEmpty &&
    r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let matters ← match r.what with
    | "代表名额和代表产生办法由法律规定" => some [ElectionMatter.allocation,.method]
    | "代表名额由法律规定" => some [.allocation]
    | _ => none
  guard (r.quote == electionMattersScope.quotation)
  return decide (matters.Perm electionMattersScope.expected)

private def termTemplate : Norm :=
  {kind := .other, who := "地方各级人民代表大会", what := "每届任期五年",
    when := "每届任期五年", amt := "五年", quote := "地方各级人民代表大会每届任期五年。"}

/-- 届期对照：独立核定的数量和法定期间表述。 -/
def currentTermBindingReview (model : CnLaw.LegalModel Nat)
    (source : CnLawNormVerify.Snapshot) : List Bool :=
  let binding := model
  let input := CnLawNormVerify.lookup binding.provision source
  let compare (r : Norm) : Option Bool := do
    let comparison ← CnLawNormVerify.compareReviewedValue binding
      [⟨termTemplate,5⟩,
       ⟨{termTemplate with what := "每届任期三年", when := "每届任期三年", amt := "三年"},3⟩]
      (.found [r])
    return comparison && (directDistricts ++ indirectDistricts).all fun d =>
      termYears .amended2018 d == binding.expected
  let edit (f : Norm → Norm) : Option Bool := do
    let rs ← input.decode some
    let r ← rs[0]?
    compare (f r)
  [edit id == some true,
   CnLawNormVerify.compareReviewedValue binding [⟨termTemplate,5⟩] input == some true,
   CnLawNormVerify.compareReviewedValue binding [⟨termTemplate,5⟩]
     (CnLawNormVerify.lookup binding.provision {source with items := []}) == none,
   edit (fun r => {r with what := "每届任期三年", when := "每届任期三年", amt := "三年"}) == some false,
   edit (fun r => {r with amt := ""}) == none,
   CnLawNormVerify.compareReviewedValue binding [⟨termTemplate,5⟩]
     (CnLawNormVerify.lookup binding.provision {source with edition := "missing-edition"}) == none,
   binding.readingCompleteness == some true,
   ({binding with reading := {binding.reading with methods := []}}).readingCompleteness == some false,
   CnLawNormVerify.compareReviewedValue binding [⟨termTemplate,5⟩]
     (CnLawNormVerify.lookup {binding.provision with edition := "2004-03-14"} source) == none,
   decide (currentTermScope.expected.Perm [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town])]

/-- 第99条第二款的审查批准权限。以各层级、地域输入核验范围。 -/
private def compareBudgetScope (r : Norm) : Option Bool := do
  guard (r.quote == budgetScope.quotation && r.kind == .power && r.what == "审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告" &&
    r.cond.isEmpty && r.exc.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let levels ← match r.who with
    | "县级以上的地方各级人民代表大会" => some [Level.county,.aboveCounty]
    | "地方各级人民代表大会" => some [.belowCounty,.county,.aboveCounty]
    | "高于县级的地方各级人民代表大会" => some [.aboveCounty]
    | _ => none
  let regional ← match r.scope with
    | "本行政区域内" => some true
    | "" => some false
    | _ => none
  return decide (levels.Perm budgetScope.expected) && [Level.belowCounty,.county,.aboveCounty].all fun l => [true,false].all fun inside =>
    [Function.reviewDevelopmentPlan,.approveDevelopmentPlan,.reviewBudget,.approveBudget,.reviewExecutionReport,.approveExecutionReport].all fun f =>
      competence f (some l) none (.ofBool inside) .undetermined .undetermined .undetermined .undetermined ==
        .ofBool (levels.contains l && (!regional || inside))

/-- 第99条第一款和第三款的限定，按实际被修饰的权限核验。 -/
private def compareConditionalPower (r : Norm) : Option Bool := do
  guard (r.exc.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let (functions, district, condition, fact) ←
    match r.kind,r.who,r.what with
    | .duty,"地方各级人民代表大会","保证宪法、法律、行政法规的遵守和执行" =>
      some ([Function.ensureCompliance],none,"在本行政区域内",true)
    | .power,"地方各级人民代表大会","通过和发布决议，审查和决定地方的经济建设、文化建设和公共事业建设的计划" =>
      some ([Function.passResolution,.publishResolution,.reviewLocalPlan,.decideLocalPlan],none,"依照法律规定的权限",false)
    | .permission,"民族乡的人民代表大会","采取适合民族特点的具体措施" =>
      some ([Function.ethnicMeasure],some District.ethnicTownship,"依照法律规定的权限",false)
    | _,_,_ => none
  guard (r.scope == (if fact then "本行政区域内" else "") && (r.cond == [condition] || r.cond.isEmpty))
  return [true,false].all fun b => functions.all fun f =>
    competence f (some .county) district (.ofBool b) (.ofBool b) .undetermined .undetermined .established ==
      .ofBool (r.cond.isEmpty || b)

/-- 本级与不适当两项事实须分别具备。 -/
private def compareCommitteeReview (r : Norm) : Option Bool := do
  guard (r.kind == .power && r.who == "县级以上的地方各级人民代表大会" &&
    r.cond.isEmpty && r.exc.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.scope.isEmpty && r.refs.isEmpty)
  let same ← match r.what with
    | "改变或者撤销本级人民代表大会常务委员会不适当的决定" => some true
    | "改变或者撤销人民代表大会常务委员会不适当的决定" => some false
    | _ => none
  return [true,false].all fun sameLevel => [true,false].all fun bad =>
    [Function.alterCommitteeDecision,.revokeCommitteeDecision].all fun f =>
      competence f (some .county) none .undetermined .undetermined (.ofBool sameLevel) (.ofBool bad) .undetermined ==
        .ofBool ((!same || sameLevel) && bad)

/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

def deputiesRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 amendment_1993 amendment_2004 : String) : List Bool :=
  let rows (a : Nat) (p : String) :=
    (lookup ⟨.registered constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution).decode some
  let check (a : Nat) (p : String) (i : Nat) (f : Norm → Option Bool) (edit : Norm → Norm) : Option Bool := do
    let rs ← rows a p
    let r ← rs[i]?
    f (edit r)
  let anchored (text sep term : String) := Id.run do
    let mut expected := []
    for (a,p,h) in [(97,"1","第九十七条"),(97,"2",""),(98,"1","第九十八条"),(99,"1","第九十九条"),(99,"2",""),(99,"3","")] do
      let some rs := rows a p | return false
      expected := expected ++ [(if h.isEmpty then "" else h ++ sep) ++ (if a == 98 then term else String.join (rs.map Norm.quote))]
    return ((text.splitOn "\n").dropWhile (!·.startsWith "第九十七条")).take 6 == expected
  let original := "省、直辖市、设区的市的人民代表大会每届任期五年。县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会每届任期三年。"
  let middle := "省、直辖市、县、市、市辖区的人民代表大会每届任期五年。乡、民族乡、镇的人民代表大会每届任期三年。"
  let current := "地方各级人民代表大会每届任期五年。"
  [(rows 97 "1").map List.length == some 2,
   check 97 "1" 0 compareElection id == some true,
   check 97 "1" 1 compareElection id == some true,
   check 97 "1" 0 compareElection (fun r => {r with who := "设区的市、省、直辖市的人民代表大会代表"}) == some true,
   check 97 "1" 0 compareElection (fun r => {r with who := r.who.replace "设区的市" "不设区的市"}) == some false,
   check 97 "1" 0 compareElection (fun r => {r with what := "由选民直接选举"}) == some false,
   check 97 "1" 1 compareElection (fun r => {r with who := r.who.replace "民族乡、" ""}) == some false,
   check 97 "1" 1 compareElection (fun r => {r with who := "待核层级的人民代表大会代表"}) == none,
   check 97 "2" 0 compareElectionMatters id == some true,
   check 97 "2" 0 compareElectionMatters (fun r => {r with what := "代表名额由法律规定"}) == some false,
   (rows 99 "1").map List.length == some 2 && (rows 99 "2").map List.length == some 2,
   check 99 "1" 0 compareConditionalPower id == some true,
   check 99 "1" 1 compareConditionalPower id == some true,
   check 99 "1" 1 compareConditionalPower (fun r => {r with cond := []}) == some false,
   check 99 "2" 0 compareBudgetScope id == some true,
   check 99 "2" 0 compareBudgetScope (fun r => {r with who := "地方各级人民代表大会"}) == some false,
   check 99 "2" 0 compareBudgetScope (fun r => {r with who := "高于县级的地方各级人民代表大会"}) == some false,
   check 99 "2" 0 compareBudgetScope (fun r => {r with scope := ""}) == some false,
   check 99 "2" 1 compareCommitteeReview id == some true,
   check 99 "2" 1 compareCommitteeReview (fun r => {r with what := r.what.replace "本级" ""}) == some false,
   check 99 "3" 0 compareConditionalPower id == some true,
   check 99 "3" 0 compareConditionalPower (fun r => {r with cond := []}) == some false,
   anchored edition_1982 "　" enactedTermBinding.quotation,
   anchored edition_2004 " " amended2004TermBinding.quotation,
   anchored edition_2018 "　" currentTermBinding.quotation,
   enactedTermBinding.quotation == original,
   amended1993TermBinding.quotation == middle,
   amended2004TermBinding.quotation == current,
   currentTermBinding.quotation == current,
   enactedTermBinding.provision.edition == "1982-12-04",
   amended1993TermBinding.provision.edition == "1993-03-29",
   amended2004TermBinding.provision.edition == "2004-03-14",
   currentTermBinding.provision.edition == "2018-03-11",
   -- 逐行政层级核对正文所列届期，不调用选举方式或模型的五年范围作为预期。
   [District.province,.municipality,.dividedCity].all (fun d => enactedTermBinding.expected d == 5 && amended1993TermBinding.expected d == 5),
   [District.county,.undividedCity,.municipalDistrict].all (fun d => enactedTermBinding.expected d == 3 && amended1993TermBinding.expected d == 5),
   [District.township,.ethnicTownship,.town].all (fun d => enactedTermBinding.expected d == 3 && amended1993TermBinding.expected d == 3),
   [District.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town].all
     (fun d => amended2004TermBinding.expected d == 5 && termYears .amended2018 d == 5),
   decide (enactedTermScope.expected.Perm [.province,.municipality,.dividedCity]),
   decide (amended1993TermScope.expected.Perm [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict]),
   decide (amended2004TermScope.expected.Perm [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town]),
   enactedTermScope.provision.edition == "1982-12-04",
   amended1993TermScope.provision.edition == "1993-03-29",
   amended2004TermScope.provision.edition == "2004-03-14",
   enactedTermScope.readingCompleteness == some true && amended1993TermScope.readingCompleteness == some true &&
     amended2004TermScope.readingCompleteness == some true,
   lookup enactedTermBinding.provision constitution == .unavailableEdition,
   lookup amended1993TermBinding.provision constitution == .unavailableEdition,
   lookup amended2004TermBinding.provision constitution == .unavailableEdition,
   amendment_1993.contains (original ++ "\"修改为：\"" ++ middle),
   amendment_2004.contains (middle ++ "\"修改为：\"" ++ current),
   lookup ⟨.registered constitution.law,"2004-03-14",⟨98,0⟩,"1"⟩ constitution == .unavailableEdition]

end CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers
end

section
namespace CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation
open CnLaw CnLaw.Organization
open DeputiesAndPowers (Edition)
/-! ## 原文术语映射 -/
private def sourceFromText : String → Option HigherSource
  | "宪法" => some .constitution
  | "法律" => some .statute
  | "行政法规" => some .administrativeRegulation
  | "本省、自治区的地方性法规" => some .provincialRegulation
  | _ => none

/-! ## Norm–Semantics 对照接口 -/
private def compare (expected : Procedure) (r : Norm) : Option Bool := do
  guard (r.kind == .permission && r.exc.isEmpty && r.when.isEmpty && r.amt.isEmpty &&
    r.scope.isEmpty && r.refs.isEmpty)
  let (regions,bodies) ← match r.who with
    | "省、直辖市的人民代表大会和它们的常务委员会" => some ([Region.province,.municipality],[Body.congress,.standingCommittee])
    | "设区的市的人民代表大会和它们的常务委员会" => some ([Region.dividedCity],[Body.congress,.standingCommittee])
    | "设区的市的人民代表大会" => some ([Region.dividedCity],[Body.congress])
    | _ => none
  let procedure ← match r.what with
    | "制定地方性法规，报全国人民代表大会常务委员会备案" => some Procedure.fileWithNationalSC
    | "依照法律规定制定地方性法规，报本省、自治区人民代表大会常务委员会批准后施行" => some .provincialApprovalBeforeEffect
    | _ => none
  let sources ← match r.cond with
    | ["在不同宪法、法律、行政法规相抵触的前提下"] => ["宪法","法律","行政法规"].mapM sourceFromText
    | ["在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下"] =>
      ["宪法","法律","行政法规","本省、自治区的地方性法规"].mapM sourceFromText
    | ["在不同法律、宪法、行政法规和本省、自治区的地方性法规相抵触的前提下"] =>
      ["法律","宪法","行政法规","本省、自治区的地方性法规"].mapM sourceFromText
    | _ => none
  let binding := if expected == .fileWithNationalSC then provincialLegislationScope else cityLegislationScope
  guard (r.quote == binding.quotation)
  let expectedRegions := binding.expected
  return procedure == expected && decide (regions.Perm expectedRegions) && decide (bodies.Perm expressBodies) &&
    regions.all (fun a => decide (sources.Perm (superiorSources a)))

/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

def localLegislationRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 amendment_2018 : String) : List Bool :=
  let lookupRow (p : String) :=
    (lookup ⟨.registered constitution.law,constitution.edition,⟨100,0⟩,p⟩ constitution).decode some
  let trial (p : String) (expected : Procedure) (edit : Norm → Norm) : Option Bool := do
    let [r] ← lookupRow p | none
    let changed := edit r
    guard (changed.quote == r.quote)
    compare expected changed
  let firstQuote := (lookupRow "1").bind fun rs => (rs.head?).map Norm.quote
  let secondQuote := (lookupRow "2").bind fun rs => (rs.head?).map Norm.quote
  let lines (text : String) :=
    (text.splitOn "\n").dropWhile (!·.startsWith "第一百条")
  [trial "1" .fileWithNationalSC id == some true,
   trial "2" .provincialApprovalBeforeEffect id == some true,
   trial "2" .provincialApprovalBeforeEffect (fun r => {r with cond := ["在不同法律、宪法、行政法规和本省、自治区的地方性法规相抵触的前提下"]}) == some true,
   trial "2" .provincialApprovalBeforeEffect (fun r => {r with who := "设区的市的人民代表大会"}) == some false,
   trial "2" .provincialApprovalBeforeEffect (fun r => {r with cond := ["在不同宪法、法律、行政法规相抵触的前提下"]}) == some false,
   trial "2" .provincialApprovalBeforeEffect (fun r => {r with what := "制定地方性法规，报全国人民代表大会常务委员会备案"}) == some false,
   trial "2" .provincialApprovalBeforeEffect (fun r => {r with cond := []}) == none,
   (lookup cityLegislationScope.provision {constitution with items := []}).decode (fun rs => do
     let [r] := rs | none
     compare .provincialApprovalBeforeEffect r) == none,
   competence .amended2018 .dividedCity .congress (fun s => if s == .provincialRegulation then .negated else .established) .established == .negated,
   ((lines edition_1982).head?).map (fun s => (s.drop "第一百条　".length).toString) == firstQuote,
   ((lines edition_2004).head?).map (fun s => (s.drop "第一百条 ".length).toString) == firstQuote,
   ((lines edition_2018)[1]?) == secondQuote,
   secondQuote.any (fun q => amendment_2018.contains q),
   ((lines edition_2004)[1]?).any (·.startsWith "第一百零一条")]


/-- 真实两法证据，与已核定的布尔事实输入分离。仅核验命名的立法权限方面，不认定实际授权。 -/
def ordinaryLocalLawBridgeModelBindingReview
    (binding : CnLaw.LegalModel (Region → CnLaw.Semantics.Legislation.LocalLegislation.LocalFacts → Bool))
    (constitution legislation : CnLawNormVerify.Snapshot) : List Bool :=
  let find (source : CnLaw.LawSource.SourceText) (snapshot : CnLawNormVerify.Snapshot) : Option Norm := do
    let rs ← (lookup source.provision snapshot).decode some
    let [r] := rs.filter (fun r => r.quote == source.quotation) | none
    return r
  let combined (edit : Norm → Norm) (snapshot : CnLawNormVerify.Snapshot) : Option Bool := do
    let c ← find cityLegislationScopeSource constitution
    let p ← find provincialLegislationScopeSource constitution
    let l ← find legislationCityCompetence snapshot
    let l := edit l
    let first ← compare .fileWithNationalSC p
    let second ← compare .provincialApprovalBeforeEffect c
    guard (l.kind == .power && l.quote == legislationCityCompetence.quotation &&
      l.who == "设区的市的人民代表大会及其常务委员会" &&
      l.what == "对城乡建设与管理、生态文明建设、历史文化保护、基层治理等方面的事项制定地方性法规" &&
      l.cond == ["根据本市的具体情况和实际需要","在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下"] &&
      l.exc == ["法律对设区的市制定地方性法规的事项另有规定的，从其规定"])
    return first && second
  let facts : CnLaw.Semantics.Legislation.LocalLegislation.LocalFacts :=
    { actualLocalNeed := true, compatibleWithConstitutionLawAdmin := true,
      compatibleWithProvincialLegislation := true, cityMatter := true, specialStatute := none,
      startAuthorized := true, implementsNationalNormForLocalConditions := false,
      localAffairRequiringLegislation := true, art11Reserved := false,
      nationalLawOrAdminAlreadyMade := true }
  let supports (m : CnLaw.LegalModel (Region → CnLaw.Semantics.Legislation.LocalLegislation.LocalFacts → Bool)) :=
    m.supporting.length == 8 && m.supporting.all (fun source => (find source
      (if source.provision.law == .registered constitution.law then constitution else legislation)).isSome)
  [binding.readingCompleteness == some true,
   !supports {binding with reading := {binding.reading with supporting := []}},
   binding.supporting.length == 8,
   supports binding,
   combined id legislation == some true,
   combined (fun r => {r with exc := []}) legislation == none,
   combined (fun r => {r with cond := r.cond.take 1}) legislation == none,
   combined id {legislation with items := []} == none,
   combined id {legislation with edition := "wrong-edition"} == none,
   binding.expected .dividedCity facts,
   !(binding.expected .dividedCity {facts with startAuthorized := false}),
   !(binding.expected .dividedCity {facts with specialStatute := some false}),
   !(binding.expected .dividedCity {facts with art11Reserved := true}),
   !(binding.expected .dividedCity {facts with compatibleWithProvincialLegislation := false}),
   -- 已确定机关及全部兼容条件，并不能填补未知的依法权限。
   (combined id legislation == some true &&
    competence .amended2018 .dividedCity .congress (fun _ => .established) .undetermined == .undetermined),
   competence .amended2018 .dividedCity .congress (fun _ => .established) .negated == .negated,
   competence .amended2018 .dividedCity .congress (fun _ => .established) .established == .established]

end CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation
end

section
namespace CnLaw.Semantics.Constitution.StateCouncil
open CnLaw CnLaw.Semantics.OrganizationAuthority
/-! ## 原文术语映射 -/

private def officeFromText : String → Option Personnel.Office
  | "总理" => some .premier
  | "副总理" | "副总理若干人" => some .vicePremier
  | "国务委员" | "国务委员若干人" => some .stateCouncillor
  | "各部部长" => some .minister
  | "各委员会主任" => some .commissionDirector
  | "审计长" => some .auditorGeneral
  | "秘书长" => some .secretaryGeneral
  | _ => none

/-! ## Norm–Semantics 对照接口
输入为调用方定位的记录。人数和实际任职另查。 -/

private def compareMembers (executive : Bool) (original r : Norm) : Option Bool := do
  guard (r == {original with what := r.what} && r.kind == .definition &&
    r.who == (if executive then "国务院常务会议" else "国务院") &&
    r.what.startsWith "由" && r.what.endsWith "组成")
  let binding := if executive then executiveCompositionBinding else councilCompositionBinding
  guard (r.quote == binding.quotation)
  let names := (((r.what.drop 1).dropEnd 2).toString).splitOn "、"
  CnLawNormVerify.compareEnumeration names officeFromText binding.expected


private def compareResponsibility (base r : Norm) : Option Bool := do
  guard (r == {base with what := r.what, kind := r.kind} && r.who == "国务院")
  let (ministry, commission) ← match r.what with
    | "实行总理负责制；各部、各委员会实行部长、主任负责制" =>
      some (Personnel.Office.minister, Personnel.Office.commissionDirector)
    | "实行总理负责制；各部、各委员会实行主任、部长负责制" =>
      some (Personnel.Office.commissionDirector, Personnel.Office.minister)
    | _ => none
  match r.kind with
  | .other => return responsibleOffice .council == .premier && responsibleOffice .ministry == ministry &&
      responsibleOffice .commission == commission
  | .power => return false
  | _ => none

private def compareTerm (t base r : Norm) : Option Bool := do
  guard (r == {base with who := r.who})
  guard (t.who == "国务院" && t.what == "每届任期同全国人民代表大会每届任期相同" &&
    r.kind == .prohibition && r.what == "连续任职不得超过两届" && r.when == "连续任职" && r.amt == "两届")
  let offices ← (r.who.splitOn "、").mapM officeFromText
  guard (r.quote == consecutiveLimitBinding.quotation)
  return decide (offices.Perm consecutiveLimitBinding.expected) && sameTerm 5 5 && !sameTerm 5 4 && offices.all (fun o =>
    consecutiveTermsAllowed o 2 == some true && consecutiveTermsAllowed o 3 == some false) &&
    consecutiveTermsAllowed .minister 3 == none

private def compareMeeting (leader base helpers meeting : Norm) : Option Bool := do
  guard (helpers == {base with who := helpers.who})
  guard (helpers.quote == assistanceBinding.quotation)
  let actors ← (helpers.who.splitOn "、").mapM officeFromText
  return leader.kind == .power && leader.who == "总理" && leader.what == "领导国务院的工作" &&
    helpers.kind == .duty && helpers.what == "协助总理工作" && decide (actors.Perm assistanceBinding.expected) && actors.all assistsPremier &&
    meeting.kind == .power && meeting.what == "召集和主持国务院常务会议和国务院全体会议" &&
    officeFromText meeting.who == some (convenesAndPresides .executive) &&
    officeFromText meeting.who == some (convenesAndPresides .plenary)
/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

private def rows (constitution : CnLawNormVerify.Snapshot) (a : Nat) (p : String) :=
  lookup ⟨.registered constitution.law, constitution.edition, ⟨a,0⟩, p⟩ constitution

private def one (constitution : CnLawNormVerify.Snapshot) (a : Nat) (p : String) : Option Norm := do
  let [r] ← (rows constitution a p).decode some | none
  return r

private def unchangedQuote (constitution : CnLawNormVerify.Snapshot) (text sep : String) := Id.run do
  let mut expected := []
  for (a,h,count) in [(85,"第八十五条",1),(86,"第八十六条",10),(87,"第八十七条",2),(88,"第八十八条",3)] do
    for i in List.range count do
      let some q := (rows constitution a (toString (i+1))).decode (fun rs => some (String.join (rs.map Norm.quote))) | return false
      expected := expected ++ [(if i == 0 then h ++ sep else "") ++ q]
  return ((text.splitOn "\n").dropWhile (!·.startsWith "第八十五条")).take expected.length == expected


/-- 真实版本数据注入；名单数量和身份比较由公开模型提供。 -/
private def members (constitution : CnLawNormVerify.Snapshot) (executive : Bool) (edit : Norm → Norm) : Option Bool := do
  let original ← if executive then one constitution 88 "2" else one constitution 86 "1"
  compareMembers executive original (edit original)

private def responsibility (constitution : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
  let base ← one constitution 86 "9"
  compareResponsibility base (edit base)

private def termCheck (constitution : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
  let t ← one constitution 87 "1"
  let base ← one constitution 87 "2"
  compareTerm t base (edit base)

private def meetingCheck (constitution : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
  let [leader,base] ← (rows constitution 88 "1").decode some | none
  let meeting ← one constitution 88 "3"
  compareMeeting leader base (edit base) meeting

/-- 第86条援引法律；2024年组织法的全体会议规则须按版别核验。 -/

private def plenary (constitution : CnLawNormVerify.Snapshot) (organic : CnLawNormVerify.Snapshot) (edition : String) : Option Bool := do
  let r ← one constitution 86 "10"
  guard (r.who == "国务院" && r.what == "组织由法律规定")
  let [s] ← (lookup ⟨.registered organic.law,edition,⟨7,0⟩,"1"⟩ organic).decode some | none
  return (s.quote.splitOn "。").contains "国务院全体会议由国务院全体成员组成" &&
    (s.what.splitOn "。").contains "国务院全体会议由国务院全体成员组成"
/-- 每项返回独立的布尔结果；统一核验入口传入真实快照与版本正文。 -/
def organizationNormRegressions (constitution organic : CnLawNormVerify.Snapshot)
    (text1982 text2004 text2018 : String) : List Bool :=
  [unchangedQuote constitution text1982 "　",
   unchangedQuote constitution text2004 " ",
   unchangedQuote constitution text2018 "　",
   lookup ⟨.registered constitution.law,"2004-03-14",⟨86,0⟩,"9"⟩ constitution == .unavailableEdition,
   members constitution false id == some true && members constitution true id == some true,
   members constitution true (fun r => {r with what := "由秘书长、国务委员、副总理、总理组成"}) == some true,
   members constitution false (fun r => {r with what := r.what.replace "审计长、" ""}) == some false,
   members constitution true (fun r => {r with what := r.what.replace "秘书长" "审计长"}) == some false,
   members constitution true (fun r => {r with scope := "国务院全体会议"}) == none,
   responsibility constitution id == some true,
   responsibility constitution (fun r => {r with kind := .power}) == some false,
   responsibility constitution (fun r => {r with what := r.what.replace "部长、主任" "主任、部长"}) == some false,
   responsibility constitution (fun r => {r with what := ""}) == none,
   termCheck constitution id == some true,
   termCheck constitution (fun r => {r with who := "国务委员、总理、副总理"}) == some true,
   termCheck constitution (fun r => {r with who := "总理、副总理"}) == some false,
   termCheck constitution (fun r => {r with who := "总理、副总理、副总理"}) == some false,
   termCheck constitution (fun r => {r with who := "待核身份"}) == none,
   meetingCheck constitution id == some true,
   meetingCheck constitution (fun r => {r with who := "国务委员、副总理"}) == some true,
   meetingCheck constitution (fun r => {r with who := "国务委员"}) == some false,
   meetingCheck constitution (fun r => {r with who := "国务委员、国务委员"}) == some false,
   meetingCheck constitution (fun r => {r with who := "待核身份"}) == none,
   plenary constitution organic "2024-03-11" == some true,
   plenary constitution organic "2004-03-14" == none]


/-- 真实第86条的标题与七段内联来源独立核对，不把 Office 类型全集当组成。 -/
def councilCompositionBindingReview (model : CnLaw.LegalModel (List Personnel.Office))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let fromSource (source : CnLaw.LawSource.SourceText) (snap : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Personnel.Office := do
    (lookup source.provision snap).decode fun rs => do
      let [r] := rs | none
      let r := edit r
      guard (r.quote == source.quotation && r.kind == .definition && r.who == "国务院组成人员" &&
        r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
      officeFromText r.what
  let compare (sources : List CnLaw.LawSource.SourceText) (snap : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let [r] ← (lookup model.provision snap).decode some | none
    guard (r.quote == model.quotation && r.kind == .definition && r.who == "国务院" &&
      r.what.startsWith "由" && r.what.endsWith "组成")
    let categories ← (((r.what.drop 1).dropEnd 2).toString.splitOn "、").mapM officeFromText
    let individual ← sources.mapM (fun source => fromSource source snap edit)
    return decide (categories.Perm model.expected) && decide (individual.Perm model.expected)
  [model.readingCompleteness == some true,
   model.supporting.length == 7,
   compare model.supporting constitution id == some true,
   compare model.supporting.reverse constitution id == some true,
   compare (model.supporting.drop 1) constitution id == some false,
   compare (model.supporting ++ model.supporting.take 1) constitution id == some false,
   compare model.supporting constitution (fun r => if r.what == "秘书长" then {r with what := "审计长"} else r) == some false,
   compare model.supporting constitution (fun r => {r with who := "全国人民代表大会"}) == none,
   compare model.supporting {constitution with items := []} id == none,
   compare model.supporting {constitution with edition := "2004-03-14"} id == none,
   !model.expected.contains .president,
   model.expected.contains .auditorGeneral]

end CnLaw.Semantics.Constitution.StateCouncil
end

section
namespace CnLaw.Semantics.Constitution.CouncilFunctions
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
/-! ## 原文术语映射 -/

private def readActions : String → Option (List Function)
  | "根据宪法和法律，规定行政措施，制定行政法规，发布决定和命令" =>
    some [.prescribeMeasures,.makeAdministrativeRegulations,.issueDecisions,.issueOrders]
  | "向全国人民代表大会或者全国人民代表大会常务委员会提出议案" =>
    some [.submitBill npcOrgId,.submitBill npcscOrgId]
  | "向全国人民代表大会常务委员会或者全国人民代表大会提出议案" =>
    some [.submitBill npcscOrgId,.submitBill npcOrgId]
  | "规定各部和各委员会的任务和职责，统一领导各部和各委员会的工作，并且领导不属于各部和各委员会的全国性的行政工作" =>
    some [.assignMinistryAndCommissionDuties,.leadMinistriesAndCommissions,.leadNationalAdministrationOutsideDepartments]
  | "统一领导全国地方各级国家行政机关的工作，规定中央和省、自治区、直辖市的国家行政机关的职权的具体划分" =>
    some [.leadLocalAdministrativeOrgans,.divideCentralAndProvincialAdministrativePowers]
  | "编制和执行国民经济和社会发展计划和国家预算" =>
    some [.prepareDevelopmentPlan,.implementDevelopmentPlan,.prepareBudget,.executeBudget]
  | "领导和管理经济工作和城乡建设、生态文明建设" =>
    some [.leadAndManageEconomy,.leadAndManageUrbanRuralConstruction,.leadAndManageEcologicalCivilization]
  | "统一领导全国地方各级国家行政机关的工作" => some [.leadLocalAdministrativeOrgans]
  | "领导和管理经济工作和城乡建设" => some [.leadAndManageEconomy,.leadAndManageUrbanRuralConstruction]
  | "领导和管理教育、科学、文化、卫生、体育和计划生育工作" =>
    some [.leadManageEducation,.leadManageScience,.leadManageCulture,.leadManageHealth,.leadManageSports,.leadManageFamilyPlanning]
  | "领导和管理民政、公安、司法行政等工作" => some [.leadManageCivilAffairs,.leadManagePublicSecurity,.leadManageJudicialAdministration]
  | "领导和管理民政、公安、司法行政和监察等工作" =>
    some [.leadManageCivilAffairs,.leadManagePublicSecurity,.leadManageJudicialAdministration,.leadManageSupervision]
  | "管理对外事务，同外国缔结条约和协定" => some [.manageForeignAffairs,.concludeTreatiesWithForeignStates,.concludeAgreementsWithForeignStates]
  | "同外国缔结条约和协定，管理对外事务" => some [.concludeTreatiesWithForeignStates,.concludeAgreementsWithForeignStates,.manageForeignAffairs]
  | "领导和管理国防建设事业" => some [.leadManageDefenseConstruction]
  | "领导和管理民族事务，保障少数民族的平等权利和民族自治地方的自治权利" =>
    some [.leadManageEthnicAffairs,.safeguardMinorityEquality,.safeguardRegionalAutonomy]
  | "保护华侨的正当的权利和利益，保护归侨和侨眷的合法的权利和利益" =>
    some [.protectOverseasChineseLegitimateInterests,.protectReturneeLawfulInterests,.protectRelativesLawfulInterests]
  | "保护华侨的正当的权利和利益，保护归侨的合法的权利和利益" =>
    some [.protectOverseasChineseLegitimateInterests,.protectReturneeLawfulInterests]
  | _ => none

/-- 将经核对的表述解码为动作，项号只用于查询模型。未知表述保留待定。 -/
private inductive ObservedAction where
  | council (action : Function)
  | enactLaw | ratifyForeignInstrument | commandArmedForces
  deriving DecidableEq

private def observed : String → Option (List ObservedAction)
  | "最终制定法律" => some [.enactLaw]
  | "管理对外事务，批准同外国缔结的条约和重要协定" => some [.council .manageForeignAffairs,.ratifyForeignInstrument]
  | "领导全国武装力量" => some [.commandArmedForces]
  | s => (readActions s).map (List.map .council)

/-! ## Norm–Semantics 对照接口
输入为指定版本锚定记录及待比较记录。 -/

private def compareExtracted (edition : Edition) (i : Nat) (base r : Norm) : Option Bool := do
  guard (r == {base with who := r.who, what := r.what} && r.kind == .power)
  guard (["国务院","中华人民共和国主席","全国人民代表大会"].contains r.who)
  if r.who != "国务院" then return false
  let actions ← observed r.what
  let binding ← councilFunctionBinding i
  guard (edition == .amended2018 && r.quote == binding.quotation)
  let expected := binding.expected
  return decide (actions.Perm (expected.map ObservedAction.council))

/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

def councilFunctionRegressions (constitution legislation2023 : CnLawNormVerify.Snapshot)
    (text1982 text2004 text2018 amendment2018 : String) : List Bool :=
  let art := lookup ⟨.registered constitution.law,constitution.edition,⟨89,0⟩,"1"⟩ constitution
  let lines89 (text : String) :=
    (((text.splitOn "\n").dropWhile (!·.startsWith "第八十九条")).drop 1).take 12
  let current := lines89 text2018
  let history (text : String) :=
    (lines89 text).take 6 == current.take 5 ++ ["（六）领导和管理经济工作和城乡建设；"]
  let oldMiddle (text : String) :=
    (lines89 text).drop 6 == (current.drop 6).set 1 "（八）领导和管理民政、公安、司法行政和监察等工作；"
  let selected (i : Nat) : Option Norm := do
    let q ← current[i]?
    let [r] ← art.decode (fun rs => some (rs.filter (·.quote == q))) | none
    return r
  let comparison (i : Nat) (edit : Norm → Norm) : Option Bool := do
    let base ← selected i
    compareExtracted .amended2018 i base (edit base)
  let corroborates (edition : String) : Option Bool := do
    let [r] ← (lookup ⟨.registered legislation2023.law,edition,⟨72,0⟩,"1"⟩ legislation2023).decode some | none
    return r.kind == .power && r.who == "国务院" && r.what == "根据宪法和法律，制定行政法规" &&
      r.quote == "国务院根据宪法和法律，制定行政法规。" && comparison 0 id == some true
  [history text1982,
   history text2004,
   current[5]? == some "（六）领导和管理经济工作和城乡建设、生态文明建设；",
   amendment2018.contains "中第六项“（六）领导和管理经济工作和城乡建设”修改为“（六）领导和管理经济工作和城乡建设、生态文明建设”",
   oldMiddle text1982,
   oldMiddle text2004,
   amendment2018.contains "第八项“（八）领导和管理民政、公安、司法行政和监察等工作”修改为“（八）领导和管理民政、公安、司法行政等工作”",
   (List.range 12).all (fun i => comparison i id == some true),
   comparison 1 (fun r => {r with what := "向全国人民代表大会常务委员会或者全国人民代表大会提出议案"}) == some true,
   comparison 1 (fun r => {r with what := "最终制定法律"}) == some false,
   comparison 1 (fun r => {r with who := "中华人民共和国主席"}) == some false,
   comparison 0 (fun r => {r with who := "全国人民代表大会"}) == some false,
   comparison 3 (fun r => {r with what := "统一领导全国地方各级国家行政机关的工作"}) == some false,
   comparison 5 (fun r => {r with what := "领导和管理经济工作和城乡建设"}) == some false,
   comparison 0 (fun r => {r with cond := ["未经核验的依据"]}) == none,
   comparison 1 (fun r => {r with who := ""}) == none,
   item .amended2004 stateCouncilOrgId .leadAndManageEcologicalCivilization == none,
   item .amended2018 npcOrgId .makeAdministrativeRegulations == none,
   item .amended2018 stateCouncilOrgId (.submitBill stateCouncilOrgId) == none,
   firstItemBasis stateCouncilOrgId .makeAdministrativeRegulations .undetermined == .undetermined,
   comparison 7 (fun r => {r with what := r.what.replace "司法行政等" "司法行政和监察等"}) == some false,
   comparison 8 (fun r => {r with what := "同外国缔结条约和协定，管理对外事务"}) == some true,
   comparison 8 (fun r => {r with what := "管理对外事务，批准同外国缔结的条约和重要协定"}) == some false,
   comparison 9 (fun r => {r with what := "领导全国武装力量"}) == some false,
   comparison 11 (fun r => {r with what := r.what.replace "归侨和侨眷" "归侨"}) == some false,
   comparison 7 (fun r => {r with what := "领导和管理其他工作"}) == none,
   eighthItemScope .amended2004 .leadManageSupervision (fun _ _ => .undetermined) == .established,
   eighthItemScope .amended2018 .leadManageSupervision (fun _ _ => .undetermined) == .undetermined,
   eighthItemScope .amended2018 .leadManageEducation (fun _ _ => .undetermined) == .undetermined,
   lookup ⟨.registered constitution.law,"2004-03-14",⟨89,0⟩,"1"⟩ constitution == .unavailableEdition,
   corroborates "2023-03-13" == some true,
   corroborates "2023-03-15" == none,
   corroborates "2004-03-14" == none]


/-- 同一 Function 建模全集按版本及条文解释过滤；真实2018抽取不得读入旧版监察。 -/
def functionBinding8Review (model : CnLaw.LegalModel (List Function))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (snapshot : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool :=
    (lookup model.provision snapshot).decode fun rs => do
      let [base] := rs.filter (·.quote == model.quotation) | none
      let r := edit base
      guard (r == {base with who := r.who, what := r.what} && r.kind == .power)
      guard (["国务院","全国人民代表大会"].contains r.who)
      if r.who != "国务院" then return false
      let actions ← readActions r.what
      return decide (actions.Perm model.expected)
  [model.readingCompleteness == some true,
   compare constitution id == some true,
   compare constitution (fun r => {r with what := r.what.replace "司法行政等" "司法行政和监察等"}) == some false,
   compare constitution (fun r => {r with who := "全国人民代表大会"}) == some false,
   compare {constitution with edition := "2004-03-14"} id == none,
   compare {constitution with items := []} id == none,
   !model.expected.contains .leadManageSupervision,
   functionUniverse.contains .leadManageSupervision,
   historicFunctions2004.expected.1 stateCouncilOrgId .leadManageSupervision == some 8,
   historicFunctions1982.expected.1 stateCouncilOrgId .leadManageSupervision == some 8,
   lookup historicFunctions2004.provision constitution == .unavailableEdition,
   eighthItemScopeBinding.expected .leadManageSupervision (fun _ _ => .undetermined) == .undetermined]

/-- 同一第一项原文的职权与具体依据是独立方面；配套法内联来源实际核对。 -/
def firstItemBasisBindingReview (model : CnLaw.LegalModel (OrgId → Function → FactStatus → FactStatus))
    (constitution legislation : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (snapshot : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let [support] := model.supporting | none
    let [l] ← (lookup support.provision snapshot).decode some | none
    let l := edit l
    guard (l.quote == support.quotation && l.kind == .power && l.who == "国务院" &&
      l.what == "根据宪法和法律，制定行政法规")
    let [r] ← (lookup model.provision constitution).decode (fun rs =>
      some (rs.filter (·.quote == model.quotation))) | none
    guard (r.kind == .power && r.who == "国务院" &&
      r.what == "根据宪法和法律，规定行政措施，制定行政法规，发布决定和命令")
    return [FactStatus.established,.negated,.undetermined].all fun basis =>
      model.expected stateCouncilOrgId .makeAdministrativeRegulations basis == basis
  [model.readingCompleteness == some true,
   model.provision == functionBinding1.provision && model.quotation == functionBinding1.quotation,
   compare legislation id == some true,
   compare legislation (fun r => {r with what := "制定行政法规"}) == none,
   compare {legislation with edition := "wrong-edition"} id == none,
   compare {legislation with items := []} id == none,
   model.expected stateCouncilOrgId .makeAdministrativeRegulations .undetermined == .undetermined,
   model.expected npcOrgId .makeAdministrativeRegulations .established == .negated]

end CnLaw.Semantics.Constitution.CouncilFunctions
end

section
namespace CnLaw.Semantics.Constitution.CouncilAdministration
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
/-! ## 真实抽取回归（参数化） -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.CouncilAdministration
open NormSemanticsPilot (lookup)


def councilAdministrationNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 edition_1982 amendment_2004 : String) : List Bool :=
  let lines89 (text : String) :=
    (((text.splitOn "\n").dropWhile (!·.startsWith "第八十九条")).drop 13).take 5
  let current := lines89 edition_2018
  let old := "（十六）决定省、自治区、直辖市的范围内部分地区的戒严"
  let modern := "（十六）依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态"
  let row (i : Nat) (edit : Norm → Norm) : Option Norm := do
    let quote ← current[i]?
    let rs ← (lookup ⟨.registered constitution.law,constitution.edition,⟨89,0⟩,"1"⟩ constitution).decode some
    let [base] := rs.filter (·.quote == quote) | none
    let r := edit base
    guard (r == {base with what := r.what, cond := r.cond} && r.kind == .power && r.who == "国务院")
    return r
  let oversight (localOrg : Bool) (edit : Norm → Norm) : Option Bool := do
    let r ← row (if localOrg then 1 else 0) edit
    guard r.cond.isEmpty
    let prefixText := if localOrg then "改变或者撤销地方各级国家行政机关的不适当的" else "改变或者撤销各部、各委员会发布的不适当的"
    guard (r.what.startsWith prefixText)
    let docs ← match (r.what.drop prefixText.length).toString with
      | "命令、指示和规章" => some [Instrument.order,.instruction,.rule]
      | "决定和命令" | "命令和决定" => some [.decision,.order]
      | _ => none
    let issuers := if localOrg then [Issuer.localAdministrativeOrgan] else [.ministry,.commission]
    return issuers.all fun issuer => [ReviewAction.alter,.revoke].all fun a =>
      [Instrument.order,.instruction,.rule,.decision].all fun doc =>
        review stateCouncilOrgId a issuer doc .established == .ofBool (docs.contains doc)
  let division (edit : Norm → Norm) : Option Bool := do
    let r ← row 2 edit
    guard (r.cond.isEmpty && r.quote == provincialDivisionBinding.quotation)
    let [upper,lower] := r.what.splitOn "，" | none
    guard (lower == "批准自治州、县、自治县、市的建置和区域划分")
    let establish ← if upper == "批准省、自治区、直辖市的区域划分" then some false else
      if upper == "批准省、自治区、直辖市的建置和区域划分" then some true else none
    return decide (provincialDivisionBinding.expected.1.Perm [Division.province,.municipality,.autonomousRegion,.autonomousPrefecture,.county,.autonomousCounty,.city]) &&
      [Division.province,.autonomousRegion,.municipality].all (fun u =>
      approves stateCouncilOrgId .establishment u == establish && approves stateCouncilOrgId .territorialDivision u) &&
      [Division.autonomousPrefecture,.county,.autonomousCounty,.city].all (fun u =>
        approves stateCouncilOrgId .establishment u && approves stateCouncilOrgId .territorialDivision u)
  let emergencyArea (edit : Norm → Norm) : Option Bool := do
    let r ← row 3 edit
    guard (r.cond == ["依照法律规定"])
    let area ← match r.what with
      | "依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态" => some CommitteeDecisions.Area.subprovincial
      | "依照法律规定决定全国进入紧急状态" => some .nationwide
      | _ => none
    return emergency stateCouncilOrgId (some area) .established == .established &&
      CommitteeDecisions.authority npcscOrgId (.emergency area) .undetermined .undetermined .undetermined == .negated
  let personnelScope (edit : Norm → Norm) : Option Bool := do
    let r ← row 4 edit
    guard (r.cond.isEmpty || r.cond == ["依照法律规定"])
    let [staff,people] := r.what.splitOn "，" | none
    guard (staff == "审定行政机构的编制")
    let qualified ← match people with
      | "依照法律规定任免、培训、考核和奖惩行政人员" => some true
      | "无需法律依据即可任免、培训、考核和奖惩行政人员" => some false
      | _ => none
    guard (r.cond == (if qualified then ["依照法律规定"] else []))
    return approvesStaffing stateCouncilOrgId .established == .established &&
      [PersonnelAction.appoint,.remove,.train,.assess,.reward,.discipline].all fun a =>
        personnel stateCouncilOrgId a .established (fun _ => .undetermined) ==
          (if qualified then .undetermined else .established)
  [current[3]? == some (modern ++ "；"),
   lines89 edition_2004 == current,
   lines89 edition_1982 == current.set 3 (old ++ "；"),
   amendment_2004.contains ("第十六项\"" ++ old ++ "\"修改为\"" ++ modern ++ "\""),
   namedRegime .enacted1982 == .martialLaw && namedRegime .amended2004 == .emergency,
   oversight false id == some true && oversight true id == some true,
   oversight true (fun r => {r with what := r.what.replace "决定和命令" "命令和决定"}) == some true,
   oversight false (fun r => {r with what := r.what.replace "命令、指示和规章" "决定和命令"}) == some false,
   review stateCouncilOrgId .revoke .commission .rule .undetermined == .undetermined,
   division id == some true,
   division (fun r => {r with what := r.what.replace "直辖市的区域" "直辖市的建置和区域"}) == some false,
   emergencyArea id == some true,
   emergencyArea (fun r => {r with what := "依照法律规定决定全国进入紧急状态"}) == some false,
   emergencyArea (fun r => {r with cond := []}) == none,
   emergency stateCouncilOrgId (some .subprovincial) .undetermined == .undetermined,
   emergency stateCouncilOrgId none .established == .undetermined,
   emergency stateCouncilOrgId (some .individualProvince) .established == .negated,
   CommitteeDecisions.authority npcscOrgId (.emergency .individualProvince) .undetermined .undetermined .undetermined == .established,
   personnelScope id == some true,
   personnelScope (fun r => {r with what := r.what.replace "依照法律规定" ""}) == none,
   personnelScope (fun r => {r with what := r.what.replace "依照法律规定" "无需法律依据即可", cond := []}) == some false,
   personnelScope (fun r => {r with cond := []}) == none,
   personnel stateCouncilOrgId .assess .established (fun a => if a == .train then .established else .undetermined) == .undetermined]

/-- 同一法源的列举与批准行为联合核验。 -/
def provincialDivisionBindingReview
    (model : CnLaw.LegalModel (List Division × (CnLaw.Organization.OrgId → Approval → Division → Bool)))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let decode : String → Option Division
    | "省" => some .province | "自治区" => some .autonomousRegion | "直辖市" => some .municipality
    | "自治州" => some .autonomousPrefecture | "县" => some .county | "自治县" => some .autonomousCounty
    | "市" => some .city | _ => none
  let compare (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let rs ← (lookup model.provision data).decode some
    let [n] := rs.filter (·.quote == model.quotation) | none
    let r := edit n
    guard (r == {n with what := r.what, who := r.who} && r.kind == .power && r.cond.isEmpty)
    let actor ← if r.who == "国务院" then some stateCouncilOrgId
      else if r.who == "全国人民代表大会" then some npcOrgId else none
    let [upper,lower] := r.what.splitOn "，" | none
    let parse (clause : String) : Option (List Division × Bool) := do
      guard (clause.startsWith "批准")
      let suffix ← if clause.endsWith "的建置和区域划分" then some ("的建置和区域划分",true)
        else if clause.endsWith "的区域划分" then some ("的区域划分",false) else none
      let names := ((clause.drop 2 |>.dropEnd suffix.1.length).toString).splitOn "、"
      return (← names.mapM decode, suffix.2)
    let (a,ae) ← parse upper
    let (b,be) ← parse lower
    let units := [Division.province,.autonomousRegion,.municipality,.autonomousPrefecture,.county,.autonomousCounty,.city]
    return decide ((a ++ b).Perm model.expected.1) && [stateCouncilOrgId,npcOrgId].all fun who =>
      units.all fun d => [Approval.territorialDivision,.establishment].all fun action =>
        model.expected.2 who action d == (who == actor &&
          ((a.contains d && (action == .territorialDivision || ae)) ||
           (b.contains d && (action == .territorialDivision || be))))
  let check := compare snapshot
  [check id == some true,
   check (fun r => {r with what := r.what.replace "省、自治区、直辖市" "直辖市、省、自治区"}) == some true,
   check (fun r => {r with what := r.what.replace "自治州、县、自治县、市" "自治州、县、市"}) == some false,
   check (fun r => {r with what := r.what.replace "自治州、县、自治县、市" "自治州、县、县、市"}) == some false,
   check (fun r => {r with what := r.what.replace "省、自治区、直辖市的区域划分" "省、自治区、直辖市的建置和区域划分"}) == some false,
   check (fun r => {r with who := "全国人民代表大会"}) == some false,
   check (fun r => {r with what := ""}) == none,
   compare {snapshot with items := []} id == none,
   compare {snapshot with edition := "2004-03-14"} id == none]

end CnLaw.Semantics.Constitution.CouncilAdministration
end

section
namespace CnLaw.Semantics.Constitution.DepartmentalWork
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
/-! ## 真实抽取回归（参数化） -/
open CnLaw CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Constitution
open DepartmentalWork
open NormSemanticsPilot (lookup)
-- 2023年立法法第91条列有更多制定规章的主体。仅就各部、委员会和两项限制交叉核对。

/-- 两法的重合范围，而非把立法法所有规章主体归入宪法明列的部门。 -/
def departmentIssuingBindingReview (binding : CnLaw.LegalModel (StateCouncil.Body → CouncilAdministration.Instrument → FactStatus → FactStatus → FactStatus))
    (constitution legislation2023 : CnLawNormVerify.Snapshot) : List Bool :=
  let basis := "根据法律和国务院的行政法规、决定、命令"
  let within := "在本部门的权限内"
  let issuing (edit : Norm → Norm) : Option Bool := do
    let [base] ← (lookup binding.provision constitution).decode some | none
    let r := edit base
    guard (r == {base with cond := r.cond} && r.quote == binding.quotation && r.kind == .power && r.who == "各部、各委员会" &&
      r.what == basis ++ "，" ++ within ++ "，发布命令、指示和规章")
    guard (decide (r.cond.Perm [basis,within]) || r.cond == [basis] || r.cond == [within])
    return [true,false].all fun b => [true,false].all fun w =>
      binding.expected .ministry .rule (.ofBool b) (.ofBool w) == .ofBool ((!r.cond.contains basis || b) && (!r.cond.contains within || w))
  let companion (snapshot : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let [support] := binding.supporting | none
    let [base] ← (lookup support.provision snapshot).decode some | none
    let r := edit base
    guard (r.quote == support.quotation && r.kind == .power && r.exc.isEmpty && r.refs.isEmpty &&
      r.when.isEmpty && r.amt.isEmpty && r.scope == "本部门权限范围内")
    let rest := "中国人民银行、审计署和具有行政管理职能的直属机构以及法律规定的机构"
    let overlap ← if r.who == "国务院各部、委员会、" ++ rest || r.who == "国务院委员会、各部、" ++ rest then some true
      else if r.who == "国务院" then some false else none
    let rule ← if r.what == "制定规章" then some true else if r.what == "制定行政法规" then some false else none
    guard (decide (r.cond.Perm [basis,"在本部门的权限范围内"]))
    return overlap && rule && (issuing id == some true) &&
      [StateCouncil.Body.ministry,.commission].all fun body =>
        [true,false].all fun b => [true,false].all fun w =>
          binding.expected body .rule (.ofBool b) (.ofBool w) == .ofBool (b && w)
  [issuing id == some true,
   issuing (fun r => {r with cond := r.cond.reverse}) == some true,
   issuing (fun r => {r with cond := [basis]}) == some false,
   issuing (fun r => {r with cond := []}) == none,
   binding.expected .commission .order .established .undetermined == .undetermined,
   binding.expected .council .rule .established .established == .negated,
   companion legislation2023 id == some true,
   companion {legislation2023 with edition := "2023-03-15"} id == none,
   companion {legislation2023 with edition := "2004-03-14"} id == none,
   companion legislation2023 (fun r => {r with who := r.who.replace "各部、委员会" "委员会、各部"}) == some true,
   companion legislation2023 (fun r => {r with who := "国务院"}) == some false,
   companion legislation2023 (fun r => {r with what := "制定行政法规"}) == some false,
   companion legislation2023 (fun r => {r with scope := ""}) == none,
   companion legislation2023 (fun r => {r with quote := ""}) == none,
   companion {legislation2023 with items := []} id == none]

def departmentalWorkNormRegressions (constitution _legislation2023 : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 : String) : List Bool :=
  let row (a : Nat) (p : String) : Option Norm := do
    let [r] ← (lookup ⟨.registered constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution).decode some | none
    return r
  let anchored (text sep : String) := Id.run do
    let mut expected := []
    for (a,p,h) in [(90,"1","第九十条"),(90,"2",""),(91,"1","第九十一条"),(91,"2",""),(92,"1","第九十二条")] do
      let some r := row a p | return false
      expected := expected ++ [(if h.isEmpty then "" else h ++ sep) ++ r.quote]
    return ((text.splitOn "\n").dropWhile (!·.startsWith "第九十条")).take 5 == expected
  let auditing (edit : Norm → Norm) : Option Bool := do
    let base ← row 91 "2"
    let r := edit base
    guard (r == {base with what := r.what} && r.kind == .power && r.who == "审计机关" &&
      decide (r.cond.Perm ["在国务院总理领导下","依照法律规定"]))
    let independent ← match r.what with
      | "在国务院总理领导下，依照法律规定独立行使审计监督权，不受其他行政机关、社会团体和个人的干涉" => some true
      | "在国务院总理领导下，依照法律规定经总理逐案批准行使审计监督权，不受其他行政机关、社会团体和个人的干涉" => some false
      | _ => none
    return auditLeader == .premier && independentExercise naoOrgId .established == .ofBool independent
  let accounts (edit : Norm → Norm) : Option Bool := do
    let base ← row 91 "1"
    let r := edit base
    guard (r == {base with what := r.what} && r.kind == .power && r.who == "国务院审计机关")
    let [first, second, act] := r.what.splitOn "，" | none
    guard (act == "进行审计监督")
    let decode (clause subject : String) : Option Accounts :=
      if clause == subject ++ "的财政收支" then some .budgetary
      else if clause == subject ++ "的财务收支" then some .financial else none
    let publicAccounts ← decode first "对国务院各部门和地方各级政府"
    let institutionalAccounts ← decode second "对国家的财政金融机构和企业事业组织"
    return [AuditSubject.councilDepartment,.localGovernment].all (fun s => auditedAccounts s == publicAccounts) &&
      [AuditSubject.stateFinancialInstitution,.enterpriseOrInstitution].all (fun s => auditedAccounts s == institutionalAccounts)
  let heads (edit : Norm → Norm) : Option Bool := do
    let base ← row 90 "1"
    let r := edit base
    guard (r == {base with who := r.who} && r.quote == departmentalHeadsBinding.quotation && r.kind == .duty &&
      r.what == "负责本部门的工作；召集和主持部务会议或者委员会会议、委务会议，讨论决定本部门工作的重大问题")
    let decode : String → Option Personnel.Office
      | "国务院各部部长" => some .minister
      | "各委员会主任" => some .commissionDirector
      | _ => none
    CnLawNormVerify.compareEnumeration (r.who.splitOn "、") decode
      departmentalHeadsBinding.expected
  let recessText := "全国人民代表大会闭会期间"
  let reporting (edit : Norm → Norm) : Option Bool := do
    let base ← row 92 "1"
    let r := edit base
    guard (r == {base with what := r.what} && r.kind == .duty && r.who == "国务院" && r.when == recessText)
    let qualifier := "在" ++ recessText ++ "，"
    let first := "对全国人民代表大会负责并报告工作"
    let second := "对全国人民代表大会常务委员会负责并报告工作"
    let appliesToFirst ← if r.what == first ++ "；" ++ qualifier ++ second then some false
      else if r.what == qualifier ++ first ++ "；" ++ second then some true else none
    return [Accountability.beResponsible,.reportWork].all fun duty => [true,false].all fun recess =>
      owes stateCouncilOrgId npcOrgId duty (.ofBool recess) == .ofBool (!appliesToFirst || recess) &&
      owes stateCouncilOrgId npcscOrgId duty (.ofBool recess) == .ofBool (appliesToFirst || recess)
  [anchored edition_1982 "　",
   anchored edition_2004 " ",
   anchored edition_2018 "　",
   departmentMeeting .ministry .minister .ministry .established == .established,
   departmentMeeting .commission .minister .commission .established == .negated,
   auditing id == some true,
   auditing (fun r => {r with what := r.what.replace "独立" "经总理逐案批准"}) == some false,
   auditing (fun r => {r with what := ""}) == none,
   independentExercise naoOrgId .undetermined == .undetermined,
   auditedAccounts .localGovernment == .budgetary && auditedAccounts .stateFinancialInstitution == .financial,
   accounts id == some true,
   accounts (fun r => {r with what := r.what.replace "财政收支" "财务收支"}) == some false,
   accounts (fun r => {r with what := ""}) == none,
   heads id == some true,
   heads (fun r => {r with who := "国务院各部部长"}) == some false,
   reporting id == some true,
   reporting (fun r => {r with what := "在全国人民代表大会闭会期间，对全国人民代表大会负责并报告工作；对全国人民代表大会常务委员会负责并报告工作"}) == some false,
   owes stateCouncilOrgId npcscOrgId .reportWork .undetermined == .undetermined]

end CnLaw.Semantics.Constitution.DepartmentalWork
end

section
namespace CnLaw.Semantics.Constitution.Presidency
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Presidency
open NormSemanticsPilot (lookup)
-- 同一届数下，由正文独立给出预期；注入沿用旧限额的模型应在新版失配。

def presidencyNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 amendment_2018 : String) : List Bool :=
  let src (edition : String) (a : Nat) (p : String) :=
    lookup ⟨.registered constitution.law,edition,⟨a,0⟩,p⟩ constitution
  let row (a : Nat) (p : String) (edit : Norm → Norm) : Option Norm := do
    let [n] ← (src constitution.edition a p).decode some | none
    let r := edit n
    guard (r.quote == n.quote && r.scope.isEmpty && r.exc.isEmpty && (a == 83 || r.when.isEmpty) && r.refs.isEmpty)
    return r
  let term := "中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同"
  let previous := term ++ "，连续任职不得超过两届。"
  let termLine (text : String) :=
    (((text.splitOn "\n").dropWhile (!·.startsWith "第七十九条"))[2]?)
  let termAmendment (evaluate : Edition → Nat → Option Bool) (edition : Edition)
      (text : String) (terms : Nat) : Option Bool := do
    let clause ← termLine text
    let expected : Option Bool ← if clause == previous then some (some (decide (terms ≤ 2)))
      else if clause == term ++ "。" then some none else none
    return evaluate edition terms == expected
  let eligibility (edit : Norm → Norm) : Option Bool := do
    let r ← row 79 "2" edit
    guard (r.quote == eligibilityBinding.quotation && r.kind == .permission && r.who == "有选举权和被选举权的年满四十五周岁的中华人民共和国公民" &&
      r.what == "可以被选为中华人民共和国主席、副主席" && r.amt == "年满四十五周岁")
    let conditions := ["有选举权和被选举权","年满四十五周岁","中华人民共和国公民"]
    let alternatives ← if decide (r.cond.Perm conditions) then some false
      else if decide (r.cond.Perm ["有选举权或者被选举权","年满四十五周岁","中华人民共和国公民"]) then some true else none
    return [true,false].all fun citizen => [true,false].all fun vote => [true,false].all fun stand =>
      [44,45,46].all fun age => eligibilityBinding.expected.holds age == (age ≥ 45) && candidate (.ofBool citizen) (.ofBool vote) (.ofBool stand) (some age) ==
        .ofBool (citizen && (if alternatives then vote || stand else vote && stand) && age ≥ 45)
  let actText := "公布法律，任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长，授予国家的勋章和荣誉称号，发布特赦令，宣布进入紧急状态，宣布战争状态，发布动员令"
  let basis := "根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定"
  let promulgation (edit : Norm → Norm) : Option Bool := do
    let r ← row 80 "1" edit
    guard (r.kind == .power && r.who == "中华人民共和国主席" && r.what == actText && r.amt.isEmpty)
    let independent ← if r.cond == [basis] then some false else if r.cond == ["主席自行决定"] then some true else none
    return [npcOrgId,npcscOrgId].all fun org => [false,true].all fun evidence =>
      exercise .president .promulgate org (fun _ _ => .ofBool evidence) == .ofBool (independent || evidence)
  let historical (text sep third : String) := Id.run do
    let ls := ((text.splitOn "\n").dropWhile (!·.startsWith "第七十九条")).take 4
    return ls == ["第七十九条" ++ sep ++ "中华人民共和国主席、副主席由全国人民代表大会选举。",
      "有选举权和被选举权的年满四十五周岁的中华人民共和国公民可以被选为中华人民共和国主席、副主席。",
      third, "第八十条" ++ sep ++ "中华人民共和国主席" ++ basis ++ "，" ++ actText ++ "。"]
  let institutional : Option Bool := do
    let e ← row 79 "1" id
    let t ← row 79 "3" id
    guard (e.kind == .procedure && e.what == "选举中华人民共和国主席、副主席" && e.cond.isEmpty &&
      t.kind == .other && t.who == "中华人民共和国主席、副主席" && t.cond.isEmpty &&
      t.what == "每届任期同全国人民代表大会每届任期相同" && t.quote == termCeilingBinding.quotation && termCeilingBinding.expected == none)
    return e.who == "全国人民代表大会" && [Personnel.Office.president,.vicePresident].all fun o =>
      (Personnel.selection o).actor == npcOrgId && (Personnel.selection o).action == .elect
  let continuingText (text sep : String) := Id.run do
    let paths := [(81,"1","第八十一条"),(82,"1","第八十二条"),(82,"2",""),(83,"1","第八十三条"),
      (84,"1","第八十四条"),(84,"2",""),(84,"3","")]
    let ls := ((text.splitOn "\n").dropWhile (!·.startsWith "第八十一条")).take paths.length
    return ls.length == paths.length && (ls.zip paths).all fun (line,(a,p,h)) =>
      ((src constitution.edition a p).decode fun rs =>
        if a == 84 && p == "3" then (rs.head?).map Norm.quote else some (String.join (rs.map Norm.quote))).any fun q =>
        line == (if h.isEmpty then "" else h ++ sep) ++ q
  let foreignScope (edit : Norm → Norm) : Option Bool := do
    let r ← row 81 "1" edit
    guard (r.kind == .power && r.who == "中华人民共和国主席" &&
      r.what == "代表中华人民共和国，进行国事活动，接受外国使节；派遣和召回驻外全权代表，批准和废除同外国缔结的条约和重要协定")
    let whole ← if r.cond == ["根据全国人民代表大会常务委员会的决定（派遣和召回驻外全权代表、批准和废除条约和重要协定）"] then some false
      else if r.cond == ["所有行为均须根据全国人民代表大会常务委员会的决定"] then some true else none
    return [true,false].all fun d =>
      foreignPower .president .receiveEnvoy (.ofBool d) .established .established .established == .ofBool (!whole || d) &&
      foreignPower .president .dispatchEnvoy (.ofBool d) .established .established .established == .ofBool d
  let deputy (edit : Norm → Norm) : Option Bool := do
    let assistance ← row 82 "1" id
    let r ← row 82 "2" edit
    guard (assistance.kind == .duty && assistance.what == "协助主席工作" && assistance.cond.isEmpty &&
      r.kind == .permission && r.who == assistance.who && r.who == "中华人民共和国副主席" && r.cond == ["受主席的委托"])
    let limited ← if r.what == "代行主席的部分职权" then some true else if r.what == "代行主席的全部职权" then some false else none
    return assistsPresident .vicePresident .president && [true,false].all fun inside => entrustedExercise .vicePresident .president .established (.ofBool inside) ==
      .ofBool (!limited || inside)
  let continuity (edit : Norm → Norm) : Option Bool := do
    let r ← row 83 "1" edit
    guard (r.kind == .other && r.who == "中华人民共和国主席、副主席" && r.cond.isEmpty &&
      r.what == "行使职权到下届全国人民代表大会选出的主席、副主席就职为止")
    let inauguration ← if r.when == "到下届全国人民代表大会选出的主席、副主席就职为止" then some true
      else if r.when == "到选出继任者时为止" then some false else none
    return [true,false].all fun sworn => continuesUntilInauguration (.ofBool sworn) == .ofBool (inauguration && !sworn)
  let vacancies (editChair : Norm → Norm) : Option Bool := do
    let v ← row 84 "1" id
    let n ← row 84 "2" id
    let [both,original] ← (src constitution.edition 84 "3").decode some | none
    let chair := editChair original
    guard ([v,n,both,chair].all (·.kind == .procedure) && v.who == "中华人民共和国副主席" &&
      v.what == "继任主席的职位" && v.cond == ["中华人民共和国主席缺位"] &&
      n.who == "全国人民代表大会" && n.what == "补选副主席" && n.cond == ["中华人民共和国副主席缺位"] &&
      both.who == n.who && both.what == "补选主席、副主席" && both.cond == ["中华人民共和国主席、副主席都缺位"] &&
      chair.who == "全国人民代表大会常务委员会委员长" && chair.what == "暂时代理主席职位" &&
      chair.cond == ["主席、副主席都缺位","在补选以前"] && chair.when == "在补选以前")
    return vacancyStep .viceSucceeds .established .negated .undetermined == .established &&
      vacancyStep .electVice .negated .established .undetermined == .established &&
      vacancyStep .electBoth .established .established .negated == .established &&
      vacancyStep .chairActsTemporarily .established .established .negated == .negated
  [termLine edition_1982 == some previous,
   termLine edition_2004 == some previous,
   termLine edition_2018 == some (term ++ "。"),
   amendment_2018.contains ("宪法第七十九条第三款“" ++ previous ++ "”修改为：“" ++ term ++ "。”"),
   satisfiesExpressCeiling .enacted1982 2 == some true,
   satisfiesExpressCeiling .amended2004 3 == some false,
   satisfiesExpressCeiling .amended2018 3 == none,
   src "2004-03-14" 79 "3" == .unavailableEdition,
   termAmendment satisfiesExpressCeiling .amended2004 edition_2004 3 == some true,
   termAmendment satisfiesExpressCeiling .amended2018 edition_2018 3 == some true,
   termAmendment (fun _ => satisfiesExpressCeiling .amended2004) .amended2018 edition_2018 3 == some false,
   termAmendment satisfiesExpressCeiling .amended2018 "" 3 == none,
   eligibility id == some true,
   eligibility (fun r => {r with cond := r.cond.reverse}) == some true,
   eligibility (fun r => {r with cond := r.cond.map (·.replace "权和被" "权或者被")}) == some false,
   eligibility (fun r => {r with cond := r.cond.take 2}) == none,
   candidate .established .established .established none == .undetermined,
   promulgation id == some true,
   promulgation (fun r => {r with cond := ["主席自行决定"]}) == some false,
   promulgation (fun r => {r with cond := []}) == none,
   exercise .president .promulgate npcOrgId (fun _ _ => .undetermined) == .undetermined,
   exercise .president .promulgate npcOrgId (fun _ a => if a == .issuePardon then .established else .undetermined) == .undetermined,
   exercise .vicePresident .promulgate npcOrgId (fun _ _ => .established) == .negated,
   historical edition_2004 " " previous,
   historical edition_2018 "　" (term ++ "。"),
   institutional == some true,
   sameTerm 5 5 && !sameTerm 4 5,
   continuingText edition_2004 " ",
   continuingText edition_2018 "　",
   foreignScope id == some true,
   foreignScope (fun r => {r with cond := ["所有行为均须根据全国人民代表大会常务委员会的决定"]}) == some false,
   foreignPower .president .ratifyAgreement .established .established .established .undetermined == .undetermined,
   deputy id == some true,
   deputy (fun r => {r with what := "代行主席的全部职权"}) == some false,
   deputy (fun r => {r with cond := []}) == none,
   continuity id == some true,
   continuity (fun r => {r with when := "到选出继任者时为止"}) == some false,
   vacancies id == some true,
   vacancies (fun r => {r with cond := r.cond.take 1}) == none,
   vacancyStep .chairActsTemporarily .established .undetermined .established == .undetermined,
   assistsPresident .vicePresident .president && !assistsPresident .president .vicePresident,
   exercise .president (.appointOrRemove .courtPresident) npcOrgId (fun _ _ => .established) == .negated,
   exercise .president (.appointOrRemove .premier) npcOrgId (fun _ _ => .established) == .established,
   exercise .president .promulgate stateCouncilOrgId (fun _ _ => .established) == .negated,
   candidate .undetermined .negated .established (some 45) == .negated,
   continuesUntilInauguration .undetermined == .undetermined,
   entrustedExercise .vicePresident .president .undetermined .established == .undetermined]
end CnLaw.Semantics.Constitution.Presidency
end

section
namespace CnLaw.Semantics.Constitution.CentralMilitaryCommission
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Constitution
open CentralMilitaryCommission
open NormSemanticsPilot (lookup)


def centralMilitaryCommissionNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 : String) : List Bool :=
  let row (a : Nat) (p : String) : Option Norm := do
    let [r] ← (lookup ⟨.registered constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution).decode some | none
    return r
  let anchored (text sep : String) := Id.run do
    let mut expected := []
    for i in List.range 8 do
      let some r := row (if i == 7 then 94 else 93) (if i == 7 then "1" else toString (i+1)) | return false
      let header := if i == 0 then "第九十三条" ++ sep else if i == 7 then "第九十四条" ++ sep else ""
      expected := expected ++ [header ++ r.quote]
    return ((text.splitOn "\n").dropWhile (!·.startsWith "第九十三条")).take 8 == expected
  let institutions (editChair : Norm → Norm) : Option Bool := do
    let leader ← row 93 "1"
    let base ← row 93 "6"
    let chair := editChair base
    let term ← row 93 "7"
    guard (leader.kind == .power && leader.what == "领导全国武装力量" && leader.who == "中华人民共和国中央军事委员会" &&
      chair == {base with what := chair.what} && chair.kind == .other && chair.who == "中央军事委员会" &&
      term.who == "中央军事委员会" && term.what == "每届任期同全国人民代表大会每届任期相同")
    let office ← match chair.what with
      | "实行主席负责制" => some Personnel.Office.militaryChair
      | "实行总理负责制" => some .premier
      | _ => none
    return leadershipHolder == .militaryCommission && responsibleOffice == office && sameTerm 5 5 && !sameTerm 4 5
  let accountable (edit : Norm → Norm) : Option Bool := do
    let base ← row 94 "1"
    let r := edit base
    guard (r == {base with what := r.what} && r.quote == responsibilityBinding.quotation && r.kind == .duty && r.who == "中央军事委员会主席" && r.what.startsWith "对")
    let (reports,suffixLength) ← if r.what.endsWith "负责并报告工作" then some (true,"负责并报告工作".length)
      else if r.what.endsWith "负责" then some (false,"负责".length) else none
    let names := ((r.what.drop 1 |>.dropEnd suffixLength).toString).splitOn "和"
    let recipients ← CnLawNormVerify.compareEnumeration names (fun s =>
      if s == "全国人民代表大会" then some npcOrgId else if s == "全国人民代表大会常务委员会" then some npcscOrgId else none)
      responsibilityBinding.expected
    let duties := if reports then [Duty.responsibility,.reporting] else [.responsibility]
    return recipients && (answerableTo .militaryChair).all fun recipient =>
      decide (duties.Perm (expressDuties .militaryChair recipient))
  [anchored edition_1982 "　",
   anchored edition_2004 " ",
   anchored edition_2018 "　",
   lookup ⟨.registered constitution.law,"2004-03-14",⟨94,0⟩,"1"⟩ constitution == .unavailableEdition,
   institutions id == some true,
   institutions (fun r => {r with what := "实行总理负责制"}) == some false,
   accountable id == some true,
   accountable (fun r => {r with what := "对全国人民代表大会常务委员会和全国人民代表大会负责"}) == some true,
   accountable (fun r => {r with what := "对全国人民代表大会负责"}) == some false,
   accountable (fun r => {r with what := r.what ++ "并报告工作"}) == some false,
   accountable (fun r => {r with what := "对某机关负责"}) == none]
/-- 第94条明列对象及义务的独立检查，核对直接模型而不是机关名称字符串的相等。 -/
def responsibilityBindingReview (model : CnLaw.LegalModel (List CnLaw.Organization.OrgId))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let duties := militaryAccountabilityModelBinding
  let compare (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let rs ← (lookup model.provision data).decode some
    let [n] := rs.filter (·.quote == model.quotation) | none
    let r := edit n
    guard (r == {n with what := r.what} && r.kind == .duty && r.who == "中央军事委员会主席")
    guard (r.what.startsWith "对")
    let (reporting, suffix) ← if r.what.endsWith "负责并报告工作" then some (true, "负责并报告工作")
      else if r.what.endsWith "负责" then some (false, "负责") else none
    let names := ((r.what.drop 1 |>.dropEnd suffix.length).toString).splitOn "和"
    let same ← CnLawNormVerify.compareEnumeration names (fun name =>
      if name == "全国人民代表大会" then some npcOrgId
      else if name == "全国人民代表大会常务委员会" then some npcscOrgId else none) model.expected
    let expected := if reporting then [Duty.responsibility,.reporting] else [.responsibility]
    return same && model.provision == duties.provision && model.quotation == duties.quotation &&
      model.expected.all (fun recipient => decide (expected.Perm (duties.expected .militaryChair recipient)))
  [compare snapshot id == some true,
   compare snapshot (fun r => {r with what := "对全国人民代表大会常务委员会和全国人民代表大会负责"}) == some true,
   compare snapshot (fun r => {r with what := "对全国人民代表大会负责"}) == some false,
   compare snapshot (fun r => {r with what := "对全国人民代表大会和全国人民代表大会负责"}) == some false,
   compare snapshot (fun r => {r with what := r.what ++ "并报告工作"}) == some false,
   compare snapshot (fun r => {r with what := "对某机关负责"}) == none,
   compare {snapshot with items := []} id == none,
   compare {snapshot with edition := "2004-03-14"} id == none]

end CnLaw.Semantics.Constitution.CentralMilitaryCommission
end

section
namespace CnLaw.Semantics.Constitution.CommitteeLists
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.CommitteeLists
open CnLaw.Semantics.OrganizationAuthority
open NormSemanticsPilot (lookup)
-- Read only between neighboring article headings; both paragraphs are compared
-- against the model lists without substituting the 2018 Norm for a historical one.
-- Control for the neighboring provision retained between the two editions.
-- Normalize only the separator following the article number.

private def readOffice : String → Option OfficeClass
  | "国家行政机关" => some .administration
  | "监察机关" => some .supervision
  | "审判机关" => some .adjudication
  | "检察机关" => some .prosecution
  | _ => none
private def readTarget : String → Option OversightTarget
  | "国务院" => some .stateCouncil
  | "中央军事委员会" => some .militaryCommission
  | "国家监察委员会" => some .supervisionCommission
  | "最高人民法院" => some .supremeCourt
  | "最高人民检察院" => some .supremeProcuratorate
  | _ => none
private def items {α : Type} (pre post s : String) (read : String → Option α) : Option (List α) := do
  guard (s.startsWith pre && s.endsWith post)
  let body := ((s.dropPrefix pre).dropSuffix post).toString
  ((body.replace "和" "、").splitOn "、").mapM read
private def offices (s : String) := items "不得担任" "的职务" s readOffice
private def targets (s : String) := items "监督" "的工作" s readTarget
private def same {α : Type} [DecidableEq α] (a b : List α) := decide (a.Perm b)
private def clean (r : Norm) := r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty &&
  r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty

def incompatibilityBindingReview (binding : CnLaw.LegalModel (List OfficeClass))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (source : CnLawNormVerify.Lookup) (edit : Norm → Norm) : Option Bool :=
    source.decode fun rs => do
      let [original] := rs | none
      let r := edit original
      guard (clean r && r.quote == binding.quotation && r.kind == .prohibition)
      let xs ← offices r.what
      guard (r.who == "全国人民代表大会常务委员会的组成人员" || r.who == "全国人民代表大会代表")
      return r.who == "全国人民代表大会常务委员会的组成人员" && same xs binding.expected
  let input := lookup binding.provision constitution
  let check := compare input
  [check id == some true,
   check (fun r => {r with who := "全国人民代表大会代表"}) == some false,
   check (fun r => {r with what := r.what.replace "监察机关、" ""}) == some false,
   check (fun r => {r with what := r.what.replace "监察机关、审判机关" "审判机关、监察机关"}) == some true,
   check (fun r => {r with what := r.what.replace "监察机关" "某机关"}) == none,
   check (fun r => {r with what := r.what.replace "监察机关" "审判机关"}) == some false,
   check (fun r => {r with quote := ""}) == none,
   check (fun r => {r with kind := .power}) == none,
   compare (lookup binding.provision {constitution with edition := "missing-edition"}) id == none,
   compare (lookup binding.provision {constitution with items := []}) id == none,
   expressIncompatibility .amended2018 (some .supervision) .established .undetermined == .undetermined,
   expressIncompatibility .amended2004 (some .supervision) .established .established == .negated]


/-- 同一份第65条原文独立支持兼职清单及实际条件模型；共享出处不等于事实成立。 -/
def incompatibilityConditionsModelBindingReview
    (model : CnLaw.LegalModel (Option OfficeClass → FactStatus → FactStatus → FactStatus))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let decoded (snapshot : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option (List OfficeClass) := do
    (lookup model.provision snapshot).decode fun rs => do
      let [original] := rs | none
      let r := edit original
      guard (r.quote == model.quotation && r.kind == .prohibition &&
        r.who == "全国人民代表大会常务委员会的组成人员" && clean r)
      offices r.what
  let agrees := (decoded constitution id).map fun xs =>
    [OfficeClass.administration,.supervision,.adjudication,.prosecution].all fun office =>
      model.expected (some office) .established .established == .ofBool (xs.contains office)
  [model.readingCompleteness == some true,
   model.provision == incompatibilityBinding.provision && model.quotation == incompatibilityBinding.quotation,
   agrees == some true,
   decoded constitution (fun r => {r with what := "不得担任国家行政机关、审判机关和检察机关的职务"}) ==
     some [.administration,.adjudication,.prosecution],
   (decoded constitution (fun r => {r with what := "不得担任国家行政机关、审判机关和检察机关的职务"})).map
      (fun xs => model.expected (some .supervision) .established .established == .ofBool (xs.contains .supervision)) == some false,
   decoded constitution (fun r => {r with who := "全国人民代表大会代表"}) == none,
   decoded {constitution with edition := "wrong-edition"} id == none,
   model.expected (some .supervision) .undetermined .established == .undetermined,
   model.expected (some .supervision) .established .undetermined == .undetermined,
   model.expected none .established .established == .undetermined,
   historicIncompatibilityConditionsModelBinding.provision == historicIncompatibilityBinding.provision,
   lookup historicIncompatibilityConditionsModelBinding.provision constitution == .unavailableEdition,
   historicIncompatibilityConditionsModelBinding.expected (some .supervision) .established .established == .negated,
   lookup ({model with reading := incompatibilityReading .amended2004}).provision constitution == .unavailableEdition]

def oversightBindingReview (binding : CnLaw.LegalModel (List OversightTarget))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (source : CnLawNormVerify.Lookup) (edit : Norm → Norm) : Option Bool :=
    source.decode fun rs => do
      let [original] := rs.filter (·.quote.startsWith "（六）") | none
      let r := edit original
      guard (r.quote == binding.quotation && r.kind == .power && r.who == "全国人民代表大会常务委员会" && clean r)
      return same (← targets r.what) binding.expected
  let input := lookup binding.provision constitution
  let check := compare input
  [check id == some true,
   check (fun r => {r with what := r.what.replace "国家监察委员会、" ""}) == some false,
   check (fun r => {r with what := r.what.replace "国务院、中央军事委员会" "中央军事委员会、国务院"}) == some true,
   check (fun r => {r with what := r.what.replace "国家监察委员会" "国务院"}) == some false,
   check (fun r => {r with what := r.what.replace "国家监察委员会" "某机关"}) == none,
   check (fun r => {r with who := "全国人民代表大会"}) == none,
   check (fun r => {r with kind := .prohibition}) == none,
   compare (lookup binding.provision {constitution with items := []}) id == none,
   (input.decode fun rs => compare (.found (rs ++ rs)) id) == none,
   hasListedOversight .amended2018 npcOrgId .supervisionCommission == false]

def committeeListsNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2004 edition_2018 : String) : List Bool :=
  let historical (edition : Edition) (text : String) : Option Bool := do
    let lines := text.splitOn "\n"
    let articleBody := fun (start stop : String) =>
      ((lines.dropWhile (!·.startsWith start)).drop 1).takeWhile (!·.startsWith stop)
    let [a] := (articleBody "第六十五条" "第六十六条").filter (·.startsWith "全国人民代表大会常务委员会的组成人员不得") | none
    let [b] := (articleBody "第六十七条" "第六十八条").filter (·.startsWith "（六）") | none
    let xs ← offices ((a.dropPrefix "全国人民代表大会常务委员会的组成人员").dropSuffix "。").toString
    let ys ← targets ((b.dropPrefix "（六）").dropSuffix "；").toString
    return same xs (incompatibleOffices edition) && same ys (oversightTargets edition)
  let oldText := edition_2004
  let newText := edition_2018
  let termParagraphs (text : String) : List String :=
    let lines := (text.splitOn "\n").dropWhile (!·.startsWith "第六十六条")
    (lines.takeWhile (!·.startsWith "第六十七条")).map fun s =>
      ((s.dropPrefix "第六十六条").dropPrefix "　").toString.trimAscii.toString
  let termText := ["全国人民代表大会常务委员会每届任期同全国人民代表大会每届任期相同，它行使职权到下届全国人民代表大会选出新的常务委员会为止。",
    "委员长、副委员长连续任职不得超过两届。"]
  [termParagraphs oldText == termText,
   termParagraphs newText == termText,
   termParagraphs (oldText.replace "委员长、副委员长连续任职" "委员长连续任职") != termText,
   historical .amended2004 oldText == some true,
   historical .amended2018 newText == some true,
   historical .amended2018 oldText == some false,
   historical .amended2004 newText == some false,
   lookup ⟨.registered constitution.law, "2004-03-14", ⟨65,0⟩, "8"⟩ constitution == .unavailableEdition]
end CnLaw.Semantics.Constitution.CommitteeLists
end

section
namespace CnLaw.Semantics.Constitution.CommitteePersonnel
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CommitteePersonnel
open NormSemanticsPilot (lookup)
-- Office names are reviewed in the context of their own clause; e.g. 委员
-- in item 11 denotes a member of the supervision commission.
-- A submission for a different path supplies no evidence of the underlying
-- provincial appointment/removal. The clause does not specify personal qualifications.

private def decodeBasis (name : String) : Option Basis :=
  match name with
  | "国务院总理的提名" => some (.nomination .premier)
  | "中央军事委员会主席的提名" => some (.nomination .militaryChair)
  | "国家监察委员会主任的提请" => some (.submission .supervisionDirector)
  | "最高人民法院院长的提请" => some (.submission .courtPresident)
  | "最高人民检察院检察长的提请" => some (.submission .procuratorGeneral)
  | _ => none
private def officeNames (i : Nat) : List String :=
  match i with
  | 0 => ["部长","委员会主任","审计长","秘书长"]
  | 1 => ["中央军事委员会其他组成人员"]
  | 2 => ["国家监察委员会副主任","委员"]
  | 3 => ["最高人民法院副院长","审判员","审判委员会委员","军事法院院长"]
  | 4 => ["最高人民检察院副检察长","检察员","检察委员会委员","军事检察院检察长"]
  | _ => []
private def comparePersonnelRoute (i : Nat) (offices : List Office) (quote : String)
    (expectedRoute : Office → Option Route) (r : Norm) : Option Bool := do
  let recess := "在全国人民代表大会闭会期间"
  guard (r.kind == .power && r.who == "全国人民代表大会常务委员会" && r.quote == quote &&
    r.exc.isEmpty && r.amt.isEmpty && r.when.isEmpty && r.refs.isEmpty && r.scope.isEmpty)
  let hasRecess ← if r.cond == [recess] then some true else if r.cond.isEmpty then some false else none
  let clause := r.what.dropPrefix (recess ++ "，")
  guard (clause.startsWith "根据")
  let stem := (clause.dropPrefix "根据").toString
  let name :: tail := stem.splitOn "，" | none
  let content := String.intercalate "，" tail
  let basis ← decodeBasis name
  let verb ← if content.startsWith "决定" then some Action.decideCandidate
    else if content.startsWith "任免" then some .appointOrRemove else none
  let limbs := (content.drop 2).toString.splitOn "，并且"
  let main ← limbs.head?
  let names ← if i < 2 then do
      guard (main.endsWith "的人选")
      pure (main.dropSuffix "的人选").toString
    else pure main
  guard (if i == 4 then limbs.tail == ["批准省、自治区、直辖市的人民检察院检察长的任免"] else limbs.tail.isEmpty)
  let decoded ← ((names.replace "和" "、").splitOn "、").mapM fun n =>
    ((officeNames i).zip offices).lookup n
  let expectedOffices := if i == 4 then offices.filter (· != .provincialProcuratorHead) else offices
  if !(decide (decoded.Perm expectedOffices)) then return false
  return offices.all fun o =>
    let provincial := o == .provincialProcuratorHead
    expectedRoute o == some ⟨i + 9, if provincial then .approveAppointmentOrRemoval else verb,
      if provincial then .provincialAppointmentOrRemoval else basis, hasRecess⟩ &&
    r.what.startsWith (recess ++ "，") == hasRecess

def cabinetRouteBindingReview (binding : CnLaw.LegalModel (Office → Option Route))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let offices : List Office := [.cabinet .minister,.cabinet .commissionDirector,.cabinet .auditorGeneral,.cabinet .secretaryGeneral]
  let check (source : CnLawNormVerify.Lookup) (edit : Norm → Norm) : Option Bool := do
    let rs ← source.decode some
    let [r] := rs.filter (·.quote == binding.quotation) | none
    comparePersonnelRoute 0 offices binding.quotation binding.expected (edit r)
  let input := lookup binding.provision constitution
  [check input id == some true,
   check input (fun r => {r with what := r.what.replace "部长、委员会主任" "委员会主任、部长"}) == some true,
   check input (fun r => {r with what := r.what.replace "国务院总理" "中央军事委员会主席"}) == some false,
   check input (fun r => {r with what := r.what.replace "部长、" ""}) == some false,
   check input (fun r => {r with who := "全国人民代表大会"}) == none,
   check input (fun r => {r with what := r.what.replace "国务院总理的提名" "提名"}) == none,
   check (lookup binding.provision {constitution with items := []}) id == none,
   supported .amended2018 npcscOrgId (.cabinet .minister) .decideCandidate .negated (fun _ => .established) == some .negated,
   supported .amended2018 npcscOrgId (.cabinet .minister) .decideCandidate .established (fun _ => .undetermined) == some .undetermined]

def committeePersonnelNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 : String) : List Bool :=
  let recess := "在全国人民代表大会闭会期间"
  let chairText := "根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选"
  let cabinetText := "根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选"
  let supervision := "根据国家监察委员会主任的提请，任免国家监察委员会副主任、委员"
  let court := "根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长"
  let prosecution := "根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免"
  let labels := ["（九）","（十）","（十一）","（十二）","（十三）"]
  let texts := [recess ++ "，" ++ cabinetText,recess ++ "，" ++ chairText,supervision,court,prosecution]
  let groups : List (List Office) := [[.cabinet .minister,.cabinet .commissionDirector,.cabinet .auditorGeneral,.cabinet .secretaryGeneral],
    [.militaryOtherMember],[.supervisionDeputy,.supervisionMember],[.courtDeputy,.judge,.judicialCommittee,.militaryCourtHead],
    [.procuratorDeputy,.procurator,.procuratorialCommittee,.militaryProcuratorHead,.provincialProcuratorHead]]
  let passage (text : String) := (((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop 9).take 5
  let numbered (xs : List String) := labels.zipWith (fun n body => n ++ body ++ "；") xs
  let agrees (i : Nat) (edit : Norm → Norm) : Option Bool := do
    let quote ← (numbered texts)[i]?
    let offices ← groups[i]?
    let rs ← (lookup cabinetRouteBinding.provision constitution).decode some
    let [n] := rs.filter (·.quote == quote) | none
    let r := edit n
    comparePersonnelRoute i offices quote (route .amended2018) r
  [passage edition_2018 == numbered texts,
   passage edition_2004 == numbered ([recess ++ "，" ++ cabinetText,recess ++ "，" ++ chairText,court,prosecution,"决定驻外全权代表的任免"]),
   route .amended2004 .supervisionDeputy == none,
   ((route .amended2004 .judge).map Route.item, (route .amended2004 .procurator).map Route.item) == (some 11,some 12),
   [1,2,3,4].all fun i => agrees i id == some true,
   agrees 3 (fun r => {r with what := r.what.replace "审判员、" ""}) == some false,
   agrees 2 (fun r => {r with cond := [recess]}) == some false,
   agrees 2 (fun r => {r with what := r.what.replace "任免" "决定"}) == some false,
   agrees 3 (fun r => {r with what := r.what.replace "最高人民法院院长的提请" "提请"}) == none,
   agrees 4 (fun r => {r with what := r.what.replace "并且批准" "并且任免"}) == none,
   supported .amended2018 npcscOrgId .judge .appointOrRemove .negated (fun _ => .undetermined) == some .undetermined,
   supported .amended2018 npcscOrgId .supervisionMember .appointOrRemove .negated (fun _ => .established) == some .established,
   supported .amended2018 npcscOrgId .provincialProcuratorHead .appointOrRemove .established (fun _ => .established) == some .negated,
   supported .amended2018 npcscOrgId .provincialProcuratorHead .approveAppointmentOrRemoval .negated (fun b => if b == .submission .procuratorGeneral then .established else .undetermined) == some .undetermined,
   supported .amended2018 npcscOrgId .provincialProcuratorHead .approveAppointmentOrRemoval .negated (fun b => if b == .provincialAppointmentOrRemoval then .established else .undetermined) == some .established]
end CnLaw.Semantics.Constitution.CommitteePersonnel
end

section
namespace CnLaw.Semantics.Constitution.CommitteeDecisions
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CommitteeDecisions
open NormSemanticsPilot (lookup)
-- Check ordering, omissions, duplications and the complete set of quotations.
-- Synthetic grant to test the reference mechanism, not evidence of an actual exercise.

private def actor (s : String) : Option OrgId :=
  if s == "全国人民代表大会常务委员会" then some npcscOrgId
  else if s == "全国人民代表大会" then some npcOrgId else none

private def readDecisionRow {α : Type} (binding : CnLaw.LegalModel α)
    (source : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Norm := do
  let rs ← (lookup binding.provision source).decode some
  let [n] := rs.filter (·.quote == binding.quotation) | none
  let r := edit n
  guard (r.quote == binding.quotation && r.kind == .power && r.amt.isEmpty && r.scope.isEmpty &&
    r.when.isEmpty && r.exc.isEmpty && r.refs.isEmpty)
  return r

def warDecisionBindingReview (binding : CnLaw.LegalModel (OrgId → Decision → FactStatus → FactStatus → FactStatus → FactStatus))
    (source : CnLawNormVerify.Snapshot) : List Bool :=
  let recess := "在全国人民代表大会闭会期间"
  let invasion := "国家遭受武装侵犯"
  let obligation := "必须履行国际间共同防止侵略的条约"
  let war (edit : Norm → Norm) : Option Bool := do
    let r ← readDecisionRow binding source edit
    let who ← actor r.who
    guard (r.quote == binding.quotation && r.what == "在全国人民代表大会闭会期间，如果遇到国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况，决定战争状态的宣布")
    let [closed, grounds] := r.cond | none
    guard (closed == recess)
    let alternatives ← if grounds == invasion ++ "或者" ++ obligation ||
        grounds == obligation ++ "或者" ++ invasion then some true
      else if grounds == invasion ++ "并且" ++ obligation then some false else none
    let bs := [true,false]
    return bs.all fun c => bs.all fun a => bs.all fun t =>
      binding.expected npcscOrgId .declarationOfWarState (.ofBool c) (.ofBool a) (.ofBool t) ==
        .ofBool (who == npcscOrgId && c && (if alternatives then a || t else a && t))
  [war id == some true,
   war (fun r => {r with cond := [recess,obligation ++ "或者" ++ invasion]}) == some true,
   war (fun r => {r with cond := [recess,invasion ++ "并且" ++ obligation]}) == some false,
   war (fun r => {r with cond := r.cond.drop 1}) == none,
   binding.expected npcscOrgId .declarationOfWarState .established .negated .undetermined == .undetermined,
   war (fun r => {r with who := "全国人民代表大会"}) == some false,
   readDecisionRow binding {source with items := []} id == none,
   readDecisionRow binding {source with edition := "missing-edition"} id == none,
   binding.expected npcscOrgId .declarationOfWarState .negated .established .established == .negated,
   binding.expected npcscOrgId .declarationOfWarState .established .undetermined .established == .established]

def otherPowerBindingReview (binding : CnLaw.LegalModel (List AuthorityGrant → List OrgRecord → String → AuthorityRequest → Option AuthorityDecision))
    (source : CnLawNormVerify.Snapshot) : List Bool :=
  let residual (edit : Norm → Norm) : Option Bool := do
    let r ← readDecisionRow binding source edit
    let who ← actor r.who
    guard r.cond.isEmpty
    let grantor ← actor (r.what.dropSuffix "授予的其他职权").toString
    guard (r.what.endsWith "授予的其他职权")
    return who == npcscOrgId && grantor == npcOrgId
  let grant : AuthorityGrant :=
    {grantId := "test-only-67", source := .specificDelegation, grantor := some npcOrgId,
     grantee := npcscOrgId, allowedGranteeTypes := [orgTypeStandingCommittee], matters := ["example"],
     territory := .dynamicDivision cnNationalTerritoryId, begins := 20200101, ending := none,
     basis := {sourceKind := "synthetic", title := "fixture", citation := "fixture-only"}}
  let request : AuthorityRequest :=
    ⟨npcscOrgId,"example",20200102,.established,.established,.negated,false⟩
  [residual id == some true,
   residual (fun r => {r with what := "全国人民代表大会常务委员会授予的其他职权"}) == some false,
   binding.expected [] empiricalOrgs grant.grantId request == none,
   binding.expected [{grant with grantor := some npcscOrgId}] empiricalOrgs grant.grantId request == none,
   (binding.expected [grant] empiricalOrgs grant.grantId request).any fun | .authorized .. => true | _ => false,
   binding.expected [grant] empiricalOrgs grant.grantId {request with matter := "other"} == some (.denied .outsideMatterScope),
   binding.expected [grant,grant] empiricalOrgs grant.grantId request == none,
   (binding.expected [grant] empiricalOrgs grant.grantId {request with inTerritory := .undetermined}).any fun | .undetermined .. => true | _ => false,
   residual (fun r => {r with what := "决定特赦"}) == none,
   readDecisionRow binding {source with items := []} id == none,
   readDecisionRow binding {source with edition := "missing-edition"} id == none]

def committeeDecisionsNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 : String) : List Bool :=
  let recess := "在全国人民代表大会闭会期间"
  let invasion := "国家遭受武装侵犯"
  let obligation := "必须履行国际间共同防止侵略的条约"
  let bodies := ["决定特赦",recess ++ "，如果遇到" ++ invasion ++ "或者" ++ obligation ++ "的情况，决定战争状态的宣布",
    "决定全国总动员或者局部动员","决定全国或者个别省、自治区、直辖市进入紧急状态","全国人民代表大会授予的其他职权"]
  let labels := ["（十七）","（十八）","（十九）","（二十）","（二十一）","（二十二）"]
  let numbered (offset : Nat) := (labels.drop offset).zipWith (fun n t => n ++ t ++ (if t == bodies.getLast! then "。" else "；")) bodies
  let article (text : String) := (((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop 1).takeWhile (!·.startsWith "第六十八条")
  let current := article edition_2018
  let source := lookup warDecisionBinding.provision constitution
  let row (i : Nat) (edit : Norm → Norm) : Option Norm := do
    let q ← (numbered 1)[i]?
    let rs ← source.decode some
    let [n] := rs.filter (·.quote == q) | none
    let r := edit n
    guard (r.quote == q && r.kind == .power && r.amt.isEmpty && r.scope.isEmpty &&
      r.when.isEmpty && r.exc.isEmpty && r.refs.isEmpty)
    return r
  let actor (s : String) : Option OrgId :=
    if s == "全国人民代表大会常务委员会" then some npcscOrgId
    else if s == "全国人民代表大会" then some npcOrgId else none
  let explicit (i : Nat) (edit : Norm → Norm) : Option Bool := do
    let r ← row i edit
    let who ← actor r.who
    guard r.cond.isEmpty
    let ds : List Decision ← match r.what with
      | "决定特赦" => some [.specialPardon]
      | "决定全国总动员或者局部动员" => some [.generalMobilization,.partialMobilization]
      | "决定局部动员" => some [.partialMobilization]
      | "决定全国或者个别省、自治区、直辖市进入紧急状态" =>
        some [.emergency .nationwide,.emergency .individualProvince,.emergency .individualAutonomousRegion,.emergency .individualMunicipality]
      | "决定县进入紧急状态" => some [.emergency .subprovincial]
      | _ => none
    let expected : List Decision ← match i with
      | 0 => some [.specialPardon]
      | 2 => some [.generalMobilization,.partialMobilization]
      | 3 => some [.emergency .nationwide,.emergency .individualProvince,.emergency .individualAutonomousRegion,.emergency .individualMunicipality]
      | _ => none
    return decide (ds.Perm expected) && ds.all fun d =>
      authority who d .undetermined .undetermined .undetermined == .established
  [current.drop 17 == numbered 1,
   (article edition_2004).drop 16 == numbered 0,
   source.decode (some ∘ List.map Norm.quote) == some current,
   [0,2,3].all fun i => explicit i id == some true,
   explicit 0 (fun r => {r with who := "全国人民代表大会"}) == some false,
   explicit 2 (fun r => {r with what := "决定局部动员"}) == some false,
   explicit 3 (fun r => {r with what := "决定县进入紧急状态"}) == some false,
   authority npcscOrgId (.emergency .subprovincial) .undetermined .undetermined .undetermined == .negated]
end CnLaw.Semantics.Constitution.CommitteeDecisions
end

section
namespace CnLaw.Semantics.Constitution.CommitteeDistinctions
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CommitteeDistinctions
open NormSemanticsPilot (lookup)


def committeeDistinctionsNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2004 edition_2018 : String) : List Bool :=
  let bodies := ["决定驻外全权代表的任免","决定同外国缔结的条约和重要协定的批准和废除",
    "规定军人和外交人员的衔级制度和其他专门衔级制度","规定和决定授予国家的勋章和荣誉称号"]
  let labels := ["（十三）","（十四）","（十五）","（十六）","（十七）"]
  let numbered (offset : Nat) := (labels.drop offset).zipWith (fun n t => n ++ t ++ "；") bodies
  let anchored (text : String) (offset : Nat) :=
    ((((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop (13 + offset)).take 4) == numbered offset
  let actions : List Action := [.decideAppointment,.decideRemoval,.decideRatification,
    .decideAbrogation,.prescribeSystem,.prescribeAward,.decideAward]
  let subjects : List (List Subject) := [[.representativeAbroad],[.treaty,.agreement],
    [.militaryRanks,.diplomaticRanks,.otherSpecialRanks],[.nationalMedal,.nationalHonor]]
  let decode (s : String) : Option (List Action × List Subject) :=
    match s with
    | "决定驻外全权代表的任免" => some ([.decideAppointment,.decideRemoval],[.representativeAbroad])
    | "决定同外国缔结的条约和重要协定的批准和废除" =>
      some ([.decideRatification,.decideAbrogation],[.treaty,.agreement])
    | "规定军人和外交人员的衔级制度和其他专门衔级制度" =>
      some ([.prescribeSystem],[.militaryRanks,.diplomaticRanks,.otherSpecialRanks])
    | "规定和决定授予国家的勋章和荣誉称号" | "规定和决定授予国家的荣誉称号和勋章" =>
      some ([.prescribeAward,.decideAward],[.nationalMedal,.nationalHonor])
    | "决定授予国家的勋章和荣誉称号" => some ([.decideAward],[.nationalMedal,.nationalHonor])
    | _ => none
  let agrees (i : Nat) (edit : Norm → Norm) : Option Bool := do
    let quote ← (numbered 1)[i]?
    let expected ← subjects[i]?
    let rs ← (lookup representativeBinding.provision constitution).decode some
    let [n] := rs.filter (·.quote == quote) | none
    let r := edit n
    guard (r.quote == quote && r.kind == .power && r.cond.isEmpty && r.scope.isEmpty &&
      r.exc.isEmpty && r.refs.isEmpty && r.amt.isEmpty && r.when.isEmpty)
    let who ← if r.who == "全国人民代表大会常务委员会" then some npcscOrgId
      else if r.who == "全国人民代表大会" then some npcOrgId else none
    let (verbs, objects) ← decode r.what
    guard (i != 0 || r.quote == representativeBinding.quotation)
    let e : Evidence := ⟨.established,.established,.established,.established⟩
    return who == npcscOrgId && decide (objects.Perm expected) && expected.all fun s =>
      actions.all fun a => (if i == 0 then representativeBinding.expected else authority) who a s e == .ofBool (verbs.contains a)
  let findings := [FactStatus.established,.negated,.undetermined]
  [anchored edition_2004 0,
   anchored edition_2018 1,
   !anchored edition_2004 1,
   [0,1,2,3].all fun i => agrees i id == some true,
   agrees 3 (fun r => {r with what := "规定和决定授予国家的荣誉称号和勋章"}) == some true,
   agrees 3 (fun r => {r with what := "决定授予国家的勋章和荣誉称号"}) == some false,
   agrees 2 (fun r => {r with what := "决定驻外全权代表的任免"}) == some false,
   agrees 0 (fun r => {r with who := "全国人民代表大会"}) == some false,
   agrees 1 (fun r => {r with what := r.what.replace "重要协定" "协定"}) == none,
   representativeBinding.expected npcscOrgId .decideRatification .agreement {concludedWithForeignState := .established} == .undetermined,
   authority npcscOrgId .decideRatification .treaty {concludedWithForeignState := .established} == .established,
   authority npcscOrgId .prescribeSystem .otherSpecialRanks {} == .undetermined,
   authority npcscOrgId .decideRemoval .representativeAbroad {} == .undetermined,
   findings.all fun foreignState => findings.all fun important => let e : Evidence := {concludedWithForeignState := foreignState, importantAgreement := important}
     [Action.decideRatification,.decideAbrogation].all fun a =>   authority npcscOrgId a .treaty e == foreignState &&   authority npcscOrgId a .agreement e == foreignState.and important,
   agrees 0 (fun r => {r with what := r.what.replace "全权" ""}) == none,
   agrees 2 (fun r => {r with what := r.what.replace "专门" ""}) == none]
end CnLaw.Semantics.Constitution.CommitteeDistinctions
end

section
namespace CnLaw.Semantics.Constitution.CommitteeReview
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Legislation
open CnLaw.Semantics.Constitution.CommitteeReview
open CnLaw.Semantics.Constitution
open NormSemanticsPilot (lookup)
-- An independently evaluated OR over every admissible comparator, with
-- inapplicable ranks set to established to expose accidental rank leakage.

private def historicallyAnchored (index : Nat) (quote text : String) : Bool :=
  let lines := (((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop 1).takeWhile
    (!·.startsWith "第六十八条")
  lines[index]? == some quote

private def readReviewedRow {α : Type} (binding : CnLaw.LegalModel α)
    (source : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Norm := do
  let rs ← (lookup binding.provision source).decode some
  let [n] := rs.filter (·.quote == binding.quotation) | none
  let r := edit n
  guard (r.quote == binding.quotation && r.kind == .power && r.who == "全国人民代表大会常务委员会" &&
    r.scope.isEmpty && r.refs.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.exc.isEmpty)
  return r

private def factualValues := [FactStatus.established,.negated,.undetermined]

/-- 结构化 cond 只记录闭会；其余三项仍由 what 与原句支持，不能说成已抽取完整条件树。 -/
def adjustmentBindingReview (binding : CnLaw.LegalModel (OrgId → ListedPowers.Action → ListedPowers.Subject → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus))
    (source : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (edit : Norm → Norm) (model : OrgId → ListedPowers.Action → ListedPowers.Subject → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus := binding.expected) : Option Bool := do
    let r ← readReviewedRow binding source edit
    guard (r.what == "在全国人民代表大会闭会期间，审查和批准国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案")
    let recess ← if r.cond == ["在全国人民代表大会闭会期间"] then some true
      else if r.cond == ["在全国人民代表大会开会期间"] then some false else none
    return factualValues.all fun closed => factualValues.all fun executing => factualValues.all fun necessary => factualValues.all fun part =>
      [ListedPowers.Action.examine,.approve].all fun a =>
        [ListedPowers.Subject.developmentPlan,.stateBudget].all fun s =>
          model npcscOrgId a s closed executing necessary part ==
          FactStatus.all [if recess then closed else closed.not, executing,necessary,part]
  [historicallyAnchored 4 binding.quotation (include_str "../corpus/constitution-history/edition-2004.txt"),
   historicallyAnchored 4 binding.quotation (include_str "../corpus/constitution-history/edition-2018.txt"),
   compare id == some true,
   compare (fun r => {r with cond := []}) == none,
   compare (fun r => {r with who := "全国人民代表大会"}) == none,
   binding.expected npcOrgId .approve .stateBudget .established .established .established .established == .negated,
   binding.expected npcscOrgId .change .stateBudget .established .established .established .established == .negated,
   compare (fun r => {r with cond := ["在全国人民代表大会开会期间"]}) == some false,
   ["在执行过程中","必须","部分"].all fun word => compare (fun r => {r with what := r.what.replace word ""}) == none,
   binding.expected npcscOrgId .approve .budgetExecutionReport .established .established .established .established == .negated,
   binding.expected npcscOrgId .approve .stateBudget .established .established .undetermined .established == .undetermined,
   compare id (fun _ _ _ _ _ _ _ => .established) == some false,
   compare id (fun a v s c e _ p => binding.expected a v s c e .established p) == some false,
   compare id (fun a v s c e n _ => binding.expected a v s c e n .established) == some false,
   compare (fun r => {r with exc := ["待核例外"]}) == none,
   readReviewedRow binding {source with items := []} id == none,
   readReviewedRow binding {source with edition := "missing-edition"} id == none]

private def parseKind : String → Option Kind
  | "宪法" => some .constitution
  | "法律" => some .law
  | "行政法规" => some .administrativeRegulation
  | _ => none

private def parseInstrument : String → Option CommitteeReview.Instrument
  | "行政法规" => some (.regulation .administrativeRegulation)
  | "地方性法规" => some (.regulation .localRegulation)
  | "决定" => some .decision
  | "命令" => some .order
  | "决议" => some .resolution
  | _ => none

private def enumWords (s : String) := (s.replace "和" "、").splitOn "、"

/-- 真值表由经审核的抽取机关、文种和上位法集合单独构造。
不因同为“决定”就混同国务院决定与省级权力机关决议；未识别的文种/上位法留待核实。 -/
private def revokeAgrees (binding : CnLaw.LegalModel (OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus))
    (source : CnLawNormVerify.Snapshot) (expectedIssuer : Issuer) (edit : Norm → Norm)
    (model : OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus := binding.expected) : Option Bool := do
  let r ← readReviewedRow binding source edit
  guard r.cond.isEmpty
  let [first, rest] := r.what.splitOn "制定的同" | none
  let issuer ← if first == "撤销国务院" then some Issuer.stateCouncil
    else if first == "撤销省、自治区、直辖市国家权力机关" then some .provincialLevelStatePowerOrgan else none
  let [standards, objects] := rest.splitOn "相抵触的" | none
  let ks ← (enumWords standards).mapM parseKind
  let os ← (enumWords objects).mapM parseInstrument
  guard (ks.Nodup && os.Nodup)
  return issuer == expectedIssuer && [CommitteeReview.Instrument.regulation .administrativeRegulation,
    .regulation .localRegulation,.decision,.order,.resolution].all fun o =>
      decide ((if os.contains o then ks else []).Perm (grounds issuer o)) &&
      [npcOrgId,npcscOrgId].all fun actor =>
        factualValues.all fun c => factualValues.all fun l => factualValues.all fun a =>
          let evidence := fun (k : Kind) => match k with
            | .constitution => c | .law => l | .administrativeRegulation => a | _ => .established
          let decoded := (FactStatus.ofBool (actor == npcscOrgId && os.contains o)).and
            (ks.foldl (fun acc k => acc.or (evidence k)) .negated)
          model actor expectedIssuer o evidence == decoded

def councilRevocationBindingReview (binding : CnLaw.LegalModel (OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus))
    (source : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (edit : Norm → Norm) (model : OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus := binding.expected) :=
    revokeAgrees binding source .stateCouncil edit model
  [historicallyAnchored 6 binding.quotation (include_str "../corpus/constitution-history/edition-2004.txt"),
   historicallyAnchored 6 binding.quotation (include_str "../corpus/constitution-history/edition-2018.txt"),
   compare id == some true,
   compare (fun r => {r with what := r.what.replace "宪法、法律" "法律和宪法"}) == some true,
   compare (fun r => {r with what := r.what.replace "宪法、法律" "宪法、法律和行政法规"}) == some false,
   compare (fun r => {r with what := r.what.replace "决定" "决议"}) == some false,
   compare (fun r => {r with what := r.what.replace "决定" "待核文种"}) == none,
   compare (fun r => {r with what := r.what.replace "法律" "待核依据"}) == none,
   binding.expected npcscOrgId .stateCouncil .order (fun _ => .undetermined) == .undetermined,
   binding.expected npcscOrgId .stateCouncil .order (fun k => if k == .administrativeRegulation then .established else .negated) == .negated,
   binding.expected npcOrgId .stateCouncil .order (fun _ => .established) == .negated,
   compare id (fun _ _ _ _ => .established) == some false,
   compare id (fun a i o e => binding.expected a i o (fun k => if e k == .undetermined then .negated else e k)) == some false,
   readReviewedRow binding {source with items := []} id == none]

def provincialRevocationBindingReview (binding : CnLaw.LegalModel (OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus))
    (source : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (edit : Norm → Norm) (model : OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus := binding.expected) :=
    revokeAgrees binding source .provincialLevelStatePowerOrgan edit model
  [historicallyAnchored 7 binding.quotation (include_str "../corpus/constitution-history/edition-2004.txt"),
   historicallyAnchored 7 binding.quotation (include_str "../corpus/constitution-history/edition-2018.txt"),
   compare id == some true,
   compare (fun r => {r with what := r.what.replace "和决议" "和决定"}) == some false,
   compare (fun r => {r with what := r.what.replace "省、自治区、直辖市国家权力机关" "国务院"}) == some false,
   compare (fun r => {r with what := r.what.replace "宪法、法律和行政法规" "行政法规、宪法和法律"}) == some true,
   compare (fun r => {r with what := r.what.replace "和行政法规" ""}) == some false,
   compare (fun r => {r with what := r.what.replace "和决议" "和待核文种"}) == none,
   binding.expected npcscOrgId .provincialLevelStatePowerOrgan .resolution (fun k => if k == .administrativeRegulation then .established else .undetermined) == .established,
   factualValues.all fun c => factualValues.all fun l => factualValues.all fun a => let evidence := fun (k : Kind) => match k with
     | .constitution => c | .law => l | .administrativeRegulation => a | _ => .established
     revocation npcscOrgId .stateCouncil .decision evidence == c.or l && binding.expected npcscOrgId .provincialLevelStatePowerOrgan .resolution evidence == (c.or l).or a,
   compare id (fun a i o e => binding.expected a i o (fun k => if k == .administrativeRegulation then .negated else e k)) == some false,
   compare id (fun _ _ _ _ => .established) == some false,
   readReviewedRow binding {source with edition := "missing-edition"} id == none]

end CnLaw.Semantics.Constitution.CommitteeReview
end

section
namespace CnLaw.Semantics.Constitution.CommitteeWork
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution CnLaw.Semantics.OrganizationAuthority CommitteeWork
open NormSemanticsPilot (lookup)
-- Each of these input pairs is assessed for one transaction; either negative
-- premise blocks the express route, and a missing premise alone never grants it.

def committeeWorkNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 : String) : List Bool :=
  let src (a : Nat) (p : String) := lookup ⟨.registered constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution
  let quotes (a : Nat) (p : String) := (src a p).decode fun rs => some (String.join (rs.map Norm.quote))
  let paragraphs := [(68,"1","第六十八条"),(68,"2",""),(69,"1","第六十九条"),(70,"1","第七十条"),
    (70,"2",""),(71,"1","第七十一条"),(71,"2","")]
  let checkedText (text : String) (old : Bool) :=
    let ls := (((text.splitOn "\n").dropWhile (!·.startsWith "第六十八条")).takeWhile (!·.startsWith "第七十二条"))
    ls.length == paragraphs.length && (ls.zip paragraphs).all fun (line,(a,p,h)) =>
      (quotes a p).any fun q =>
        let q := if old && a == 70 && p == "1" then q.replace "宪法和法律委员会" "法律委员会" else q
        line == (if h.isEmpty then "" else h ++ (if old then " " else "　")) ++ q
  let row (a : Nat) (p : String) (i : Nat) (edit : Norm → Norm) : Option Norm := do
    let rs ← (src a p).decode some
    let n ← rs[i]?
    let r := edit n
    guard (r.quote == n.quote && r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.refs.isEmpty && r.amt.isEmpty)
    return r
  let office : String → Option StandingCommitteeTerm.Office
    | "全国人民代表大会常务委员会委员长" | "委员长" => some .chair
    | "副委员长" => some .viceChair
    | "秘书长" => some .secretaryGeneral
    | _ => none
  let officers (edit : Norm → Norm) : Option Bool := do
    let leader ← row 68 "1" 0 edit
    let assistants ← row 68 "1" 1 id
    let meeting ← row 68 "2" 0 id
    guard (leader.kind == .power && assistants.kind == .duty && meeting.kind == .procedure && meeting.quote == chairMeetingBinding.quotation &&
      [leader,assistants,meeting].all (·.cond.isEmpty) &&
      leader.what == "主持全国人民代表大会常务委员会的工作，召集全国人民代表大会常务委员会会议" &&
      assistants.what == "协助委员长工作" && meeting.what == "组成委员长会议，处理全国人民代表大会常务委员会的重要日常工作")
    let head ← office leader.who
    let aides ← (assistants.who.splitOn "、").mapM office
    let members ← (meeting.who.splitOn "、").mapM office
    return officerTask head .preside && officerTask head .convene && aides.all (officerTask · .assist) &&
      decide (members.Perm chairMeetingBinding.expected)
  let specialty (edit : Norm → Norm) : Option Bool := do
    let r ← row 70 "1" 0 edit
    guard (r.kind == .power && r.who == "全国人民代表大会" && r.cond.isEmpty)
    let pre := "设立民族委员会、"
    let post := "、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会"
    guard (r.what.startsWith pre && r.what.endsWith post)
    let name := ((r.what.dropPrefix pre).dropSuffix post).toString
    let committee ← if name == "宪法和法律委员会" then some Specialty.constitutionAndLaw
      else if name == "法律委员会" then some .law else none
    return establish .amended2018 npcOrgId committee .undetermined == .established
  let proposalWork (edit : Norm → Norm) : Option Bool := do
    let leader ← row 70 "1" 1 id
    let r ← row 70 "2" 0 edit
    guard (leader.kind == .procedure && leader.who == "各专门委员会" &&
      leader.what == "受全国人民代表大会常务委员会的领导" && leader.cond == ["在全国人民代表大会闭会期间"] &&
      r.kind == .duty && r.who == "各专门委员会" && r.cond == ["在全国人民代表大会和全国人民代表大会常务委员会领导下"])
    let relatedOnly ← if r.what == "研究、审议和拟订有关议案" then some true
      else if r.what == "研究、审议和拟订所有议案" then some false else none
    return recessLeadership npcscOrgId .established == .established &&
      [ProposalTask.research,.deliberate,.draft].all fun t => [true,false].all fun related =>
        committeeProposalTask t (.ofBool related) .established == .ofBool (!relatedOnly || related)
  let accountability (edit : Norm → Norm) : Option Bool := do
    let r ← row 69 "1" 0 edit
    guard (r.who == "全国人民代表大会常务委员会" && r.cond.isEmpty)
    guard (r.kind == .power || r.kind == .duty)
    let target ← if r.what == "对全国人民代表大会负责并报告工作" then some npcOrgId
      else if r.what == "对国务院负责并报告工作" then some stateCouncilOrgId else none
    return r.kind == .duty && [Accountability.beResponsible,.reportWork].all (owes npcscOrgId target)
  let inquiry (edit : Norm → Norm) : Option Bool := do
    let r ← row 71 "1" 0 edit
    guard (r.kind == .power && r.cond == ["认为必要的时候"] &&
      r.what == "组织关于特定问题的调查委员会，并且根据调查委员会的报告，作出相应的决议")
    let actors ← (r.who.splitOn "和").mapM fun name =>
      if name == "全国人民代表大会" then some npcOrgId
      else if name == "全国人民代表大会常务委员会" then some npcscOrgId
      else if name == "国务院" then some stateCouncilOrgId else none
    return [npcOrgId,npcscOrgId,stateCouncilOrgId].all fun actor =>
      mayOrganizeInquiry actor .established .established == .ofBool (actors.contains actor) &&
        inquiryResolution actor .established .established == .ofBool (actors.contains actor)
  let material (edit : Norm → Norm) : Option Bool := do
    let r ← row 71 "2" 0 edit
    guard (r.kind == .duty && r.cond == ["调查委员会进行调查的时候"] &&
      r.what == "有义务向调查委员会提供必要的材料")
    let relatedOnly ← if r.who == "一切有关的国家机关、社会团体和公民" then some true
      else if r.who == "一切国家机关、社会团体和公民" then some false else none
    return [Supplier.stateOrgan,.socialGroup,.citizen].all fun s => [true,false].all fun related =>
      owesMaterial s .established (.ofBool related) .established .established == .ofBool (!relatedOnly || related)
  let statuses := [FactStatus.established,.negated,.undetermined]
  [checkedText edition_2018 false,
   checkedText edition_2004 true,
   officers id == some true,
   officers (fun r => {r with who := "副委员长"}) == some false,
   chairMeetingWork .undetermined .established == .undetermined,
   specialty id == some true,
   specialty (fun r => {r with what := r.what.replace "宪法和法律委员会" "法律委员会"}) == some false,
   establish .amended2004 npcOrgId .law .undetermined == .established,
   establish .amended2018 npcOrgId .other .undetermined == .undetermined,
   proposalWork id == some true,
   proposalWork (fun r => {r with what := r.what.replace "有关" "所有"}) == some false,
   proposalWork (fun r => {r with cond := []}) == none,
   accountability id == some true,
   accountability (fun r => {r with kind := .power}) == some false,
   accountability (fun r => {r with what := r.what.replace "全国人民代表大会" "国务院"}) == some false,
   inquiry id == some true,
   inquiry (fun r => {r with who := "全国人民代表大会常务委员会和全国人民代表大会"}) == some true,
   inquiry (fun r => {r with who := r.who ++ "和国务院"}) == some false,
   inquiry (fun r => {r with cond := []}) == none,
   inquiry (fun r => {r with what := r.what.replace "根据调查委员会的报告，" ""}) == none,
   inquiryResolution npcOrgId .undetermined .established == .undetermined,
   material id == some true,
   material (fun r => {r with who := r.who.replace "有关的" ""}) == some false,
   material (fun r => {r with what := r.what.replace "必要的" ""}) == none,
   owesMaterial .citizen .established .established .undetermined .established == .undetermined,
   statuses.all fun necessity => statuses.all fun specific => mayOrganizeInquiry npcscOrgId necessity specific == necessity.and specific,
   statuses.all fun report => statuses.all fun corresponding => inquiryResolution npcOrgId report corresponding == report.and corresponding,
   owesMaterial .stateOrgan .established .established .established .negated == .negated,
   owesMaterial .socialGroup .negated .established .established .established == .negated,
   owesMaterial .other .established .established .established .established == .negated,
   committeeProposalTask .deliberate .established .undetermined == .undetermined,
   recessLeadership npcOrgId .established == .negated]
end CnLaw.Semantics.Constitution.CommitteeWork
end

section
namespace CnLaw.Semantics.Constitution.DeputyMandate
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.DeputyMandate
open NormSemanticsPilot (lookup)


def deputyMandateNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 : String) : List Bool :=
  let src (a : Nat) (p : String) := lookup ⟨.registered constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution
  let paths := [(75,"1","第七十五条"),(76,"1","第七十六条"),(76,"2",""),(77,"1","第七十七条"),(78,"1","第七十八条")]
  let anchored (text sep : String) :=
    let lines := ((text.splitOn "\n").dropWhile (!·.startsWith "第七十五条")).take 5
    lines.length == paths.length && (lines.zip paths).all fun (line,(a,p,h)) =>
      ((src a p).decode (some ∘ String.join ∘ List.map Norm.quote)).any fun q =>
        line == (if h.isEmpty then "" else h ++ sep) ++ q
  let row (a : Nat) (p : String) (i : Nat) (edit : Norm → Norm) : Option Norm := do
    let rs ← (src a p).decode some
    let n ← rs[i]?
    let r := edit n
    guard (r.quote == n.quote && r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
    return r
  let protection (edit : Norm → Norm) : Option Bool := do
    let r ← row 75 "1" 0 edit
    guard (r.quote == speechVoteBinding.quotation && r.kind == .exemption && r.who == "全国人民代表大会代表" && r.what == "发言和表决不受法律追究")
    let restricted ← if r.cond == ["在全国人民代表大会各种会议上"] then some true
      else if r.cond == ["在任何场合"] then some false else none
    return [true,false].all fun inside => [Conduct.speech,.vote].all fun c =>
      speechVoteBinding.expected .established (.ofBool inside) c == .ofBool (!restricted || inside)
  let duties (readQuote : Bool) (edit : Norm → Norm) (editPublic : Norm → Norm := id) : Option Bool := do
    let r ← row 76 "1" 0 edit
    let publicWork ← row 76 "2" 0 editPublic
    guard (r.kind == .duty && publicWork.kind == .duty && r.who == "全国人民代表大会代表" &&
      publicWork.who == r.who && publicWork.cond.isEmpty &&
      publicWork.what == "同原选举单位和人民保持密切的联系，听取和反映人民的意见和要求，努力为人民服务" &&
      r.what == "模范地遵守宪法和法律，保守国家秘密，协助宪法和法律的实施" &&
      r.cond == ["在自己参加的生产、工作和社会活动中"])
    guard (readQuote && r.quote == "全国人民代表大会代表必须模范地遵守宪法和法律，保守国家秘密，并且在自己参加的生产、工作和社会活动中，协助宪法和法律的实施。")
    return [false,true].all fun active =>
      dutyApplies .assistImplementation .established (.ofBool active) == .ofBool active &&
      [Duty.observeConstitutionAndLaw,.preserveStateSecrets,.contactElectingUnit,.contactPeople,
        .hearViewsAndRequests,.conveyViewsAndRequests,.striveToServe].all fun d =>
          dutyApplies d .established (.ofBool active) == .established
  let recallScope (edit : Norm → Norm) : Option Bool := do
    let s ← row 77 "1" 0 id
    let r ← row 77 "1" 1 edit
    guard (s.kind == .duty && s.who == "全国人民代表大会代表" && s.what == "受原选举单位的监督" &&
      s.cond.isEmpty && r.kind == .power && r.cond.isEmpty)
    let original ← if r.who == "原选举单位" && r.what == "依照法律规定的程序罢免本单位选出的代表" then some true
      else if r.who == "任一选举单位" && r.what == "依照法律规定的程序罢免任何代表" then some false else none
    return [false,true].all fun elected => [false,true].all fun lawful =>
      supervision .established (.ofBool elected) == .ofBool elected &&
      mayRecall .established (.ofBool elected) (.ofBool lawful) == .ofBool ((!original || elected) && lawful)
  let basis (edit : Norm → Norm) : Option Bool := do
    let r ← row 78 "1" 0 edit
    guard (r.kind == .other && r.cond.isEmpty && r.who == "全国人民代表大会和全国人民代表大会常务委员会")
    let statutory ← if r.what == "组织和工作程序由法律规定" then some true
      else if r.what == "组织和工作程序由内部通知规定" then some false else none
    return [npcOrgId,npcscOrgId].all fun org => [StatutorySubject.organization,.workingProcedure].all fun s =>
      statutoryBasis org s (.ofBool statutory) == .established
  [anchored edition_2018 "　",
   anchored edition_2004 " ",
   protection id == some true,
   protection (fun r => {r with cond := ["在任何场合"]}) == some false,
   protection (fun r => {r with cond := []}) == none,
   meetingProtection .established .established .other == .negated,
   duties true id == some true,
   duties false id == none,
   duties true (fun r => {r with what := r.what.replace "保守国家秘密，" ""}) == none,
   duties true id (fun r => {r with what := r.what.replace "听取和反映" "听取"}) == none,
   duties true id (fun r => {r with cond := ["仅在会议期间"]}) == none,
   protection (fun r => {r with exc := ["另有例外"]}) == none,
   dutyApplies .assistImplementation .established .undetermined == .undetermined,
   dutyApplies .preserveStateSecrets .established .undetermined == .established,
   recallScope id == some true,
   recallScope (fun r => {r with who := "任一选举单位", what := "依照法律规定的程序罢免任何代表"}) == some false,
   recallScope (fun r => {r with what := r.what.replace "依照法律规定的程序" ""}) == none,
   mayRecall .established .established .undetermined == .undetermined,
   basis id == some true,
   basis (fun r => {r with what := "组织和工作程序由内部通知规定"}) == some false,
   statutoryBasis npcscOrgId .workingProcedure .undetermined == .undetermined,
   statutoryBasis stateCouncilOrgId .organization .established == .negated]
end CnLaw.Semantics.Constitution.DeputyMandate
end

section
namespace CnLaw.Semantics.Constitution.DeputyProtection
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.DeputyProtection
open NormSemanticsPilot (lookup)
-- The extracted conditions are positive permission phrases. The negative
-- polarity attaching them to the immunity is recoverable from the quotation.
-- Equivalent reading: neither applicable permission route is established.
-- A phase mismatch disables that route, even if the other body gave permission.
-- Incorrect scope: either body's permission defeats the protection in both phases.
-- Incorrect polarity: treat the positive permission fields as the immunity trigger.

def protectionBindingReview (binding : CnLaw.LegalModel (Session → FactStatus → FactStatus → FactStatus))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let src := lookup binding.provision constitution
  let sitting := "经全国人民代表大会会议主席团许可（开会期间）"
  let recess := "经全国人民代表大会常务委员会许可（闭会期间）"
  let statuses := [FactStatus.established, .negated, .undetermined]
  let line := binding.quotation
  let authority (session : Session) (conditions : List String) : Option Bool := do
    let tags ← conditions.mapM fun s =>
      if s == sitting then some (Session.sitting, true)
      else if s == recess then some (.recess, false)
      else if s == "经全国人民代表大会会议主席团许可（闭会期间）" then some (.recess, true)
      else none
    guard (tags.length == 2)
    let [(_, presidium)] := tags.filter (·.1 == session) | none
    return presidium
  let agrees (edit : Norm → Norm)
      (model : Session → FactStatus → FactStatus → FactStatus := binding.expected) : Option Bool := src.decode fun rs => do
    let [original] := rs | none
    let r := edit original
    guard (r.who == "全国人民代表大会代表" && r.kind == .exemption &&
      r.what == "不受逮捕或者刑事审判" && r.quote == line && r.exc.isEmpty &&
      r.amt.isEmpty && r.scope.isEmpty && r.refs.isEmpty && r.when.isEmpty)
    let results ← [Session.sitting, .recess].mapM fun session => do
      let presidium ← authority session r.cond
      return statuses.all fun p => statuses.all fun c =>
        (if presidium then p else c).not == model session p c
    return results.all id
  let neitherRoute (session : Session) (p c : FactStatus) : FactStatus :=
    let sittingRoute := (FactStatus.ofBool (session == .sitting)).and p
    let recessRoute := (FactStatus.ofBool (session == .recess)).and c
    sittingRoute.not.and recessRoute.not
  [agrees id == some true,
   agrees id neitherRoute == some true,
   agrees id (fun _ p c => (p.or c).not) == some false,
   agrees id (fun session p c => if session == .sitting then p else c) == some false,
   agrees (fun r => {r with cond := r.cond.reverse}) == some true,
   agrees (fun r => {r with cond := r.cond.map (·.replace recess "经全国人民代表大会会议主席团许可（闭会期间）")}) == some false,
   agrees (fun r => {r with cond := r.cond.take 1}) == none,
   agrees (fun r => {r with quote := ""}) == none,
   agrees (fun r => {r with kind := .power}) == none,
   agrees (fun r => {r with exc := ["待核例外"]}) == none,
   (lookup binding.provision {constitution with items := []}).decode some == none,
   lookup binding.provision {constitution with edition := "missing-edition"} == .unavailableEdition,
   protectionApplies .sitting .undetermined .established == .undetermined,
   protectionApplies .recess .established .negated == .established]

def deputyProtectionNormRegressions (_constitution : CnLawNormVerify.Snapshot)
    (edition_2018 : String) : List Bool :=
  [edition_2018.splitOn "\n" |>.contains ("第七十四条　" ++ protectionBinding.quotation)]
end CnLaw.Semantics.Constitution.DeputyProtection
end

section
namespace CnLaw.Semantics.Constitution.MotionsAndQuestions
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.MotionsAndQuestions
open NormSemanticsPilot (lookup)


def motionsAndQuestionsNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2004 edition_2018 : String) : List Bool :=
  let motion := proposalBinding.quotation
  let question := "全国人民代表大会代表在全国人民代表大会开会期间，全国人民代表大会常务委员会组成人员在常务委员会开会期间，有权依照法律规定的程序提出对国务院或者国务院各部、各委员会的质询案。"
  let reply := "受质询的机关必须负责答复。"
  let anchored (text : String) (sep : String) :=
    let ls := text.splitOn "\n"
    ls.contains ("第七十二条" ++ sep ++ motion) && ls.contains ("第七十三条" ++ sep ++ question ++ reply)
  let row (article : Nat) (q : String) (edit : Norm → Norm) : Option Norm := do
    let rs ← (lookup ⟨.registered constitution.law,constitution.edition,⟨article,0⟩,"1"⟩ constitution).decode some
    let [n] := rs.filter (·.quote == q) | none
    let r := edit n
    guard (r.quote == q && r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
    return r
  let proposal (edit : Norm → Norm) : Option Bool := do
    let r ← row 72 motion edit
    guard (r.kind == .right && r.who == "全国人民代表大会代表和全国人民代表大会常务委员会组成人员" && r.cond.isEmpty)
    let respective ← match r.what with
      | "有权依照法律规定的程序分别提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案" => some true
      | "有权依照法律规定的程序向任一机关提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案" => some false
      | _ => none
    return [(Capacity.deputy,npcOrgId),(.committeeMember,npcscOrgId)].all fun (role, own) =>
      [npcOrgId,npcscOrgId].all fun body =>
        proposalBinding.expected role body .established .established == .ofBool (!respective || own == body)
  let interpellation (edit : Norm → Norm) : Option Bool := do
    let r ← row 73 question edit
    guard (r.kind == .right && r.who == "全国人民代表大会代表、全国人民代表大会常务委员会组成人员")
    let terms := ["在全国人民代表大会开会期间（代表）","在常务委员会开会期间（组成人员）"]
    guard (decide (terms.Perm r.cond))
    let allOrgans ← match r.what with
      | "依照法律规定的程序提出对国务院或者国务院各部、各委员会的质询案" => some false
      | "依照法律规定的程序提出对所有国家机关的质询案" => some true
      | _ => none
    return [false,true].all fun n => [false,true].all fun c =>
      [(Capacity.deputy,n),(.committeeMember,c)].all fun (role,inSession) =>
        [Respondent.stateCouncil,.councilMinistry,.councilCommission,.other].all fun target =>
          let sitting := fun body => FactStatus.ofBool (if body == npcOrgId then n else c)
          mayInterpellate role sitting target .established ==
            .ofBool (inSession && (allOrgans || target != .other))
  let answer (edit : Norm → Norm) : Option Bool := do
    let r ← row 73 reply edit
    guard (r.kind == .duty && r.what == "负责答复" && r.cond == ["收到质询案"])
    let anyone ← match r.who with
      | "受质询的机关" => some false
      | "任何机关" => some true
      | _ => none
    return [npcOrgId,stateCouncilOrgId].all fun body =>
      mustAnswer stateCouncilOrgId body .established == .ofBool (anyone || body == stateCouncilOrgId)
  [anchored edition_2004 " ",
   anchored edition_2018 "　",
   proposal id == some true,
   proposal (fun r => {r with what := r.what.replace "分别提出" "向任一机关提出"}) == some false,
   proposal (fun r => {r with what := r.what.replace "依照法律规定的程序" ""}) == none,
   interpellation id == some true,
   interpellation (fun r => {r with cond := r.cond.reverse}) == some true,
   interpellation (fun r => {r with cond := r.cond.take 1}) == none,
   interpellation (fun r => {r with what := r.what.replace "国务院或者国务院各部、各委员会" "所有国家机关"}) == some false,
   answer id == some true,
   answer (fun r => {r with who := "任何机关"}) == some false,
   mayPropose .deputy npcOrgId .undetermined .established == .undetermined,
   mayInterpellate .deputy (fun _ => .established) .councilMinistry .undetermined == .undetermined,
   mustAnswer stateCouncilOrgId stateCouncilOrgId .undetermined == .undetermined,
   interpellation (fun r => {r with what := r.what.replace "依照法律规定的程序" ""}) == none,
   answer (fun r => {r with cond := []}) == none,
   mayPropose .committeeMember npcscOrgId .established .negated == .negated,
   mayInterpellate .committeeMember (fun body => if body == npcOrgId then .established else .negated) .councilMinistry .established == .negated]
end CnLaw.Semantics.Constitution.MotionsAndQuestions
end
