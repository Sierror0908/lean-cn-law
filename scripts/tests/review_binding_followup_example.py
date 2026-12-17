#!/usr/bin/env python3
"""Run on main: an explicitly synthetic composition example, without Lean."""
from test_review_binding_followup import fixture, simulated_report
import build_review
import review_impact
import review_binding_followup

pair, rows, packets = fixture()
material = review_impact.compare(*pair)
combined = review_binding_followup.combine(material, simulated_report(pair))
try:
    review_binding_followup.dependencies()
    availability = "available; this example still uses synthetic evidence"
except review_binding_followup.BindingUnavailable as exc:
    availability = "incomplete: " + str(exc)
print(build_review.canonical(dict(
    execution="real Python composition; synthetic binding report and declaration graph; no Lean",
    integration=availability, old_affected=material["affected"],
    combined_affected=combined["affected"])))
