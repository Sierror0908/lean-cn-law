# Documentation Index

Central navigation map for the `lean-cn-law` documentation system, strictly separating timeless governance rules from auto-synced live state. [简体中文索引](../README.md)

> **Zero-Coding 3-Minute Participation**: Practicing lawyers, judges, and law students can participate with zero code—start with the [**3-Minute Human-in-the-Loop Guide**](../../CONTRIBUTING_EN.md) · [**`legal-review` Queue**](https://github.com/lean-cn-law/lean-cn-law/issues?q=is%3Aissue+is%3Aopen+label%3Alegal-review) · [**GitHub Projects Board**](https://github.com/orgs/lean-cn-law/projects/1) · [**GitHub Discussions**](https://github.com/lean-cn-law/lean-cn-law/discussions).

---

## 1. Constitution & Governance (Timeless)
- [`AGENTS.md`](../../AGENTS.md) — Supreme constitution: statutory fidelity, pure-kernel rules, axiom audit, batch PR granularity, hotspot isolation, archive immutability, and independent review.
- [`GOVERNANCE.md`](../../GOVERNANCE.md) — Open-source governance roles, zero-conflict topic PRs, Stacked PR workflow, copyright/DMCA firewall (`local_refs/`), and pure-core vs. derivative sub-repo boundary.
- [`docs/decisions.md`](../decisions.md) — Human-maintainer decision log (including three-tier mission metrics, Layer-2 closure, and collaboration upgrades).

## 2. Engineering & Contributor Manuals (Timeless)
- [`CONTRIBUTING_EN.md`](../../CONTRIBUTING_EN.md) — **3-Minute No-Code Lawyer/Student Guide (Human-in-the-Loop)**, collaboration rules, and Lean 4 / Python PR verification.
- [`docs/architecture.md`](../architecture.md) — Formal kernel, departmental layout (`CnLaw/Semantics/<Dept>/`), multi-interpretation, interpretive authority, and spatiotemporal validity overview.
- [`developer-guide.md`](developer-guide.md) — Toolchain setup, verification pipeline, sharded builds, offline citation index, and statute onboarding.
- [`maintainer-playbook.md`](maintainer-playbook.md) — PR triage, consolidated 3-track audit, fork CI approval, CODEOWNERS routing, and release management.
- [`docs/external-identifiers.md`](../external-identifiers.md) — Cross-jurisdiction identifiers (`/cn/...`) and `awesome-formal-law` schema alignment.

## 3. Roadmap & Auto-Synced Status (Dynamic)
- [`ROADMAP.md`](ROADMAP.md) — Three-tier mission framework, four-stage strategic roadmap, M3.1–M3.6 four-pillar milestones, and durable claimable queues.
- [`STATUS.md`](STATUS.md) — Auto-synced live verification dashboard (regenerated via `python scripts/sync_registry.py --sync-status`).

## 4. Core Verification Reports & Internal Technical Audits
- **Internal Technical Reports & Review Queues**: [`reports/national_310_static_audit.md`](../../reports/national_310_static_audit.md) · [`reports/national_300_semantic_audit/README.md`](../../reports/national_300_semantic_audit/README.md) · [`reports/national_300_norm_coverage.md`](../../reports/national_300_norm_coverage.md) · [`reports/national_300_z3_audit.md`](../../reports/national_300_z3_audit.md) · [`reports/legislative_predictive_power.md`](../../reports/legislative_predictive_power.md) · [`reports/china_law_upstream_errata.md`](../../reports/china_law_upstream_errata.md) · [`reports/expert_review_packets/`](../../reports/expert_review_packets/)
- **Core Verification Reports**: [`findings-for-public.md`](findings-for-public.md) · [`legal-mapping.md`](legal-mapping.md) (place topic increments in [`docs/en/mapping/`](mapping/README.md)) · [`amendment-proposals.md`](amendment-proposals.md) · [`interpretation-crosscheck.md`](interpretation-crosscheck.md) · [`rule-pairs.md`](rule-pairs.md) · [`audit-log.md`](audit-log.md)

## 5. Sharded Mappings & Domain Case-Study Notes
> **Convention**: Write topic-PR provision mappings under [`docs/en/mapping/<dept>/`](mapping/README.md) (and [`docs/mapping/<dept>/`](../mapping/README.md)). Place all standalone domain case studies under `docs/en/topics/<department>/` (and `docs/topics/<department>/`) rather than flat in `docs/`.

- **Core Judicial-Interpretation & Commercial Summaries**: [`civil-judicial-interpretations.md`](civil-judicial-interpretations.md), [`labor-judicial-interpretations.md`](labor-judicial-interpretations.md), [`commercial-rules.md`](commercial-rules.md)
- **Constitutional & Legislation (pinned v0.2.0 archive paths)**: [`legislation-law.md`](legislation-law.md), [`legislation-foundations.md`](legislation-foundations.md), [`legislation-npc.md`](legislation-npc.md), [`legislation-local.md`](legislation-local.md), [`legislation-review.md`](legislation-review.md)
- **Civil & Commercial (`docs/en/topics/civil-commercial/`)**: [`company-audit-committee.md`](topics/civil-commercial/company-audit-committee.md), [`continuation-loan.md`](topics/civil-commercial/continuation-loan.md), [`death-insurance-consent.md`](topics/civil-commercial/death-insurance-consent.md), [`protection-order.md`](topics/civil-commercial/protection-order.md), [`submandate.md`](topics/civil-commercial/submandate.md)
- **Economic & Tax (`docs/en/topics/economic/`)**: [`tax-recovery.md`](topics/economic/tax-recovery.md) (plus Chinese CIT/VAT working notes under [`docs/topics/economic/`](../README.md))
- **Criminal (`docs/en/topics/criminal/`)**: [`criminal-fine.md`](topics/criminal/criminal-fine.md), [`criminal-recidivism.md`](topics/criminal/criminal-recidivism.md)
- **Procedural (`docs/en/topics/procedural/`)**: [`admin-appeal-hearing.md`](topics/procedural/admin-appeal-hearing.md), [`civil-appeal-panel.md`](topics/procedural/civil-appeal-panel.md), [`civil-income-execution.md`](topics/procedural/civil-income-execution.md)
