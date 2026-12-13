#!/usr/bin/env python3
"""Compatibility entrypoint; implementation lives in scripts/verification/check_semantics_conformance.py."""
import sys
from verification import check_semantics_conformance as _implementation

if __name__ == "__main__":
    raise SystemExit(_implementation.main())
else:
    sys.modules[__name__] = _implementation
