"""Regression checks for Technology Transfer Law Art. 40(1) default-rights projection.

Verifies that `art40p1DefaultProjection` independently decodes each component of the
upstream summary into typed `ResultRightsNormClause` values:
1. The real `snapshot_cn_04_028` record passes all regressions.
2. Synchronously miswiring item 3 from `.art40p1Item3ImplementAndTransferConsent` to
   `.art40p1ContractOwnershipDuty` in both the model and the enumeration mapping
   (while keeping upstream summary, actor, prerequisites, quote, and mapping terms
   unchanged, so `EnumerationMapping` completeness still holds) is rejected.
3. Component-level mutations (reordering items 1–2, omitting item 3, or substituting
   the first sentence's contract-duty text for item 3) behave as expected.
"""

from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]

LEAN_PROBE = """\
import CnLaw.Semantics.Administrative.ResearchCollaboration.ResultRights
import CnLawNormVerify.Adapter
import CnLaw.Generated.Administrative.S028.NormVerify

open CnLaw CnLaw.LegalModel CnLaw.Semantics.ResearchCollaboration.ResultRights

-- 1. Valid snapshot passes all enumeration projection regressions (including variants).
#guard (fun results : List Bool => !results.isEmpty && results.all id)
  (CnLawNormVerify.enumerationProjectionRegressions
    art40p1DefaultModel art40p1DefaultProjection NormSemanticsPilot.snapshot_cn_04_028)

-- 2. Independent component decoding produces the exact four typed clauses regardless of model.expected.
private def realArt40Summary : String :=
  "合同未作约定时科技成果权益归属原则：无新发明创造的权益归完成单位；产生新发明创造的权益归合作各方共有；各方都有实施权，转让需经合作各方同意"

#guard art40p1DefaultProjection.decode realArt40Summary == some [
  .art40p1DefaultOwnershipIntro,
  .art40p1Item1NoNewInvention,
  .art40p1Item2NewInventionJoint,
  .art40p1Item3ImplementAndTransferConsent]

-- 3. Synchronized miswiring negative control: replace item 3 with `art40p1ContractOwnershipDuty`
-- in BOTH model and mapping while keeping summary, actor, prerequisites, quote, and terms unchanged.
private def miswiredArt40Model : LegalModel (List ResultRightsNormClause) :=
  LegalModel.literal
    art40p1DefaultModel.reading.source
    art40p1DefaultModel.reading.conclusion
    art40p1DefaultModel.reading.scopeNote
    [.art40p1DefaultOwnershipIntro, .art40p1Item1NoNewInvention,
     .art40p1Item2NewInventionJoint, .art40p1ContractOwnershipDuty]
    (supporting := defaults.reading.supporting)

private def miswiredArt40Mapping : LegalModel.EnumerationMapping miswiredArt40Model :=
  miswiredArt40Model.mapAtoms [
    ("合同未作约定的，按照下列原则办理", .art40p1DefaultOwnershipIntro),
    ("在合作转化中无新的发明创造的，该科技成果的权益，归该科技成果完成单位", .art40p1Item1NoNewInvention),
    ("在合作转化中产生新的发明创造的，该新发明创造的权益归合作各方共有", .art40p1Item2NewInventionJoint),
    ("对合作转化中产生的科技成果，各方都有实施该项科技成果的权利，转让该科技成果应经合作各方同意", .art40p1ContractOwnershipDuty)]

private def miswiredArt40Projection : LegalModel.EnumerationProjection miswiredArt40Model :=
  miswiredArt40Mapping.statement .composition "合作各方"
    (decode := art40p1DefaultProjection.decode)
    (prerequisites := ["合同未作约定"])
    (joinPrintedLines := true)

#guard !(CnLawNormVerify.enumerationProjectionRegressions
  miswiredArt40Model miswiredArt40Projection NormSemanticsPilot.snapshot_cn_04_028).all id

-- 4. Direct permutation check against the decoded real summary rejects the miswired expected list.
#guard (art40p1DefaultProjection.decode realArt40Summary).map (fun actual =>
  decide (actual.Perm miswiredArt40Model.expected)) == some false
"""


class ResearchCollaborationArt40Tests(unittest.TestCase):
    def test_art40_default_projection_rejects_synchronized_miswiring(self):
        subprocess.run(
            [
                "lake",
                "build",
                "CnLaw.Semantics.Administrative.ResearchCollaboration.ResultRights",
                "CnLawNormVerify.Adapter",
                "CnLaw.Generated.Administrative.S028.NormVerify",
            ],
            cwd=ROOT,
            check=True,
        )
        with tempfile.TemporaryDirectory() as tmpdir:
            probe = Path(tmpdir) / "ProbeArt40.lean"
            probe.write_bytes(LEAN_PROBE.encode("utf-8"))
            res = subprocess.run(
                ["lake", "env", "lean", str(probe)],
                cwd=ROOT,
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
            self.assertEqual(
                res.returncode,
                0,
                f"Lean probe failed:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}",
            )


if __name__ == "__main__":
    unittest.main()
