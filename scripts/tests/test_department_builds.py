"""Regression tests for the department build artifact checks."""

import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from check_department_builds import check_department_artifacts  # noqa: E402


class DepartmentArtifactTests(unittest.TestCase):
    def setUp(self) -> None:
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.oleans = Path(directory.name) / ".lake/build/lib/lean"
        for required in ("CnLaw/Generated/Social/LaborContractLaw.olean", "CnLaw/Kernel/Basic.olean"):
            artifact = self.oleans / required
            artifact.parent.mkdir(parents=True, exist_ok=True)
            artifact.touch()

    def test_accepts_pilot_and_shared_kernel(self) -> None:
        check_department_artifacts(self.oleans, "CnLawSocialLaw")

    def test_rejects_foreign_shard_without_its_root(self) -> None:
        shard = Path("CnLaw/Generated/CivilCommercial/CivilCodeContracts/Part001.olean")
        artifact = self.oleans / shard
        artifact.parent.mkdir(parents=True)
        artifact.touch()

        with self.assertRaises(RuntimeError) as raised:
            check_department_artifacts(self.oleans, "CnLawSocialLaw")

        self.assertEqual(str(raised.exception), f"CnLawSocialLaw: unexpected .olean at {shard}")
