#!/usr/bin/env python3
"""Compatibility entrypoint; implementation lives in scripts/reporting/national_norm_gaps.py."""
import sys
from reporting import national_norm_gaps as _implementation

if __name__ == "__main__":
    raise SystemExit(_implementation.main())
else:
    sys.modules[__name__] = _implementation
