#!/usr/bin/env python3
"""Verify that each department target builds its own pilot and the shared kernel."""

import os
from pathlib import Path
import shlex
import shutil
import sys
from tempfile import TemporaryDirectory

from verify import ROOT, lean_cmd, lean_file_path, run_cmd


PILOTS = {
    "CnLawSocialLaw": "CnLaw/Generated/Social/LaborContractLaw.olean",
    "CnLawCivilCommercialLaw": "CnLaw/Generated/CivilCommercial/CivilCodeContracts.olean",
    "CnLawCriminalLaw": "CnLaw/Generated/Criminal/CriminalLawGeneral.olean",
    "CnLawEconomicLaw": "CnLaw/Generated/Economic/IncomeTaxLaw.olean",
}
KERNEL = "CnLaw/Kernel/Basic.olean"


def check_department_artifacts(oleans: Path, target: str) -> None:
    pilot = PILOTS[target]
    for required in (pilot, KERNEL):
        if not (oleans / required).is_file():
            raise RuntimeError(f"{target}: expected an .olean file at {required}")
    for other in PILOTS.values():
        if other == pilot:
            continue
        artifact = oleans / other
        if not os.path.lexists(artifact):
            artifact = next(artifact.with_suffix("").rglob("*.olean"), None)
        if artifact is not None:
            raise RuntimeError(f"{target}: unexpected .olean at {artifact.relative_to(oleans)}")


def main() -> None:
    package_files = (
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "CnLaw.lean", "Main.lean"
    )
    sources = [ROOT / name for name in package_files]
    sources.extend((ROOT / "CnLaw").rglob("*.lean"))

    for target in PILOTS:
        with TemporaryDirectory(prefix=f"{target}-") as scratch:
            project = Path(scratch)
            for source in sources:
                destination = project / source.relative_to(ROOT)
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, destination)

            build_dir = project / ".lake/build"
            if os.path.lexists(build_dir):
                raise RuntimeError(f"{target}: build directory already exists")

            project_dir = shlex.quote(lean_file_path(project))
            run_cmd(lean_cmd(
                f"cd {project_dir} && "
                "env -u LEAN_PATH -u LEAN_SRC_PATH LAKE_ARTIFACT_CACHE=false "
                f"lake build --no-cache {target}"
            ))

            check_department_artifacts(build_dir / "lib/lean", target)
            print(f"{target}: pilot and kernel built in isolation.")


if __name__ == "__main__":
    # Lake's status symbols may be outside the terminal's output encoding.
    sys.stdout.reconfigure(errors="backslashreplace")
    main()
