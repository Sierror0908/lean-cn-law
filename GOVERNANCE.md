# Governance & Open-Source Collaboration Model

**LEAN-CHINA-LAW** (`lean-cn-law`) is an open-source, community-driven research organization building machine-checked Lean 4 formalizations of PRC statutory law. This document defines our lightweight governance roles, engineering norms, copyright hygiene, and decision-making process.

For our technical and academic red lines (pure Lean kernel, statutory fidelity, and zero `sorry` / zero custom axioms), see [`AGENTS.md`](AGENTS.md).

---

## 1. Community Roles

All contributors are equal members of the open-source community; role titles reflect operational stewardship rather than hierarchy:

- **Contributors**: Anyone submitting statutory corpora, Lean 4 models, compiler tooling, doctrinal reviews, bug reports, or documentation improvements under the [Apache License 2.0](LICENSE).
- **Domain Reviewers**: Legal scholars, practitioners, and formal-methods contributors who review pull requests within specific legal departments or kernel subsystems (routed via [`.github/CODEOWNERS`](.github/CODEOWNERS)).
- **Maintainers**: Trusted active contributors with triage, review, and merge permissions on `lean-cn-law/lean-cn-law`, responsible for enforcing CI gates, independent review convergence (`VERDICT: CONVERGED`), and release hygiene.
- **Organization Owners**: Stewards of the `lean-cn-law` GitHub organization responsible for long-term repository continuity, licensing integrity, and strategic decisions recorded in [`docs/decisions.md`](docs/decisions.md).

---

## 2. Decision-Making & Public Record

- **Routine technical & doctrinal PRs**: Reviewed by at least one independent reviewer (or consolidated 3-track audit) and merged once CI (`verify`) and all statutory/kernel checks pass.
- **Strategic, architectural, or taxonomy decisions**: Changes affecting repository architecture, defect taxonomy boundaries (`legislativeDefect` / `interpretiveGap` / `constructiveLeave`), release tags, or external standard interoperability are decided collaboratively by human maintainers and permanently recorded in [`docs/decisions.md`](docs/decisions.md).

---

## 3. Scaling Collaboration Without Merge-Conflict Churn

As community participation scales across the PRC statutory system, contributors and maintainers follow four modern open-source practices:

1. **Zero-Conflict Topic PR Isolation**: Never hand-edit global generated registries or volatile dashboard blocks (`CnLaw.lean`, `CnLaw/AxiomAudit.lean`, `docs/{,en/}legal-mapping.md`, `docs/{,en/}STATUS.md`, `README*.md` auto-synced blocks, or `site/{,en/}research/phase-3.html`) in topic PRs. Place new semantic modules under `CnLaw/Semantics/<Dept>/` and sharded bilingual mappings under `docs/mapping/<dept>/` (and `docs/en/mapping/<dept>/`), verify locally with `python scripts/sync_registry.py --check-topic` and `python scripts/build_site.py --check-topic`, and let post-merge automation refresh all global registries centrally.
2. **Thematic Batching & Stacked PRs**: When formalizing multiple provisions of the same statute, chapter, or legal topic, group related provisions into a single thematic PR or a **Stacked PR** chain rather than opening fragmented single-article PRs (except when proving an independent statutory defect or fixing a targeted bug).
3. **Projects & Discussions Over Single-Article Claim Issues**: Use [GitHub Projects](https://github.com/orgs/lean-cn-law/projects/1) to claim work and track review queues, [GitHub Discussions](https://github.com/lean-cn-law/lean-cn-law/discussions) for architecture proposals and doctrinal debates, and durable Issue labels (`legal-review`, `defect-lead`, `statute-track`, `architecture`) for structured intake—never open single-article claim Issues.
4. **Directory Hygiene & Pure Core Boundary**: Place standalone domain case-study notes under `docs/topics/<department>/` (and `docs/en/topics/<department>/`) rather than flat in `docs/` root, keeping `docs/README.md` updated as the central index. Keep `lean-cn-law/lean-cn-law` strictly pure and research-grade; incubate practical lawyer or public-facing tools (MCP servers, skills, drafting apps) in separate derivative repositories under the `lean-cn-law` GitHub organization.

---

## 4. Copyright, Public-Domain Corpus & DMCA Firewall

- **Public-domain statutory text only**: Files committed under `corpus/` and pinned mirror inputs MUST strictly consist of official PRC laws, administrative regulations, judicial interpretations, and public official decisions qualifying under **Article 5(1) of the PRC Copyright Law** (see [`NOTICE`](NOTICE)).
- **No copyrighted books or commercial databases in Git**: Copyrighted legal monographs, textbooks, commercial commentary series (such as publisher-copyrighted *Understanding and Application* / 《理解与适用》 editions), or scraped proprietary databases MUST NEVER be uploaded or committed to GitHub.
- **Offline doctrinal reference (`local_refs/`)**: Researchers and contributors may consult lawful offline scholarly commentaries locally (the `local_refs/` directory is gitignored) to verify legislative intent and catch false positives, committing only **original Lean 4 models, original doctrinal analysis, and official public-domain citations** to the repository.

---

## 5. International Interoperability

`lean-cn-law` actively aligns its machine-readable fault exports (`results/faults.csv`, `results/summary.json`), precision sampling, mutation testing, and git-history evaluation metrics with the cross-jurisdiction open standards drafted in [`lexifina/awesome-formal-law`](https://github.com/lexifina/awesome-formal-law) (`STANDARDS.md`) and pins upstream statutory snapshots to [`lexifina/china-law`](https://github.com/lexifina/china-law).
