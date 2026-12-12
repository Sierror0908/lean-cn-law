# Contributing to LEAN-CHINA-LAW

We warmly welcome legal scholars, lawmakers, judges, practicing lawyers, law students, tax and HR practitioners, Lean 4 / software engineers, and readers interested in public computational law to help build LEAN-CHINA-LAW. This project is **co-built equally by the open-source community**. People who contribute commits, open pull requests or issues, take part in issue or PR conversations, or leave inline code review comments appear alphabetically by handle on the [`README`](README_EN.md) and website footer contributor wall.

---

## 1. No Coding Needed? Join in 3 Minutes with Plain Language + AI (Human-in-the-Loop)

**You do not need to know Lean 4 or write a single line of code.** The scarcest resource in formalizing statutory law is doctrinal expertise from lawyers, judges, legal scholars, and law students—your AI assistant or engineering collaborators can handle all formal coding and verification.

### Path A: Zero Code — Leave a Doctrinal Review Comment in 3 Minutes

1. Open the durable [**`legal-review` Queue**](https://github.com/lean-cn-law/lean-cn-law/issues?q=is%3Aissue+is%3Aopen+label%3Alegal-review) (or browse the [300-Statute Semantic Audit Dossiers](reports/national_300_semantic_audit/README.md)).
2. Pick any flagged provision in your practice area and post a plain-language legal comment checking three things:
   - **Statutory & regulatory context**: Has an active judicial interpretation, administrative regulation, ministerial rule, or Guiding Case already resolved or clarified this edge case?
   - **Three-way classification**: Is the issue a genuine **technical legislative defect** (`legislativeDefect`), an **interpretive gap** needing clarification (`interpretiveGap`), or intentional **legislative discretion** (`constructiveLeave`)?
   - **Drafting quality**: If a candidate amendment is proposed, does it align with PRC legislative drafting norms and avoid unintended side effects?
3. Every substantive review comment directly calibrates our Lean 4 models and automatically earns equal recognition on the Contributor Wall.

### Path B: One Natural-Language Prompt — Lawyer-Led, AI-Executed Batch Formalization

If you want to formalize a statute, chapter, or practical calculation rule (ideal for law-firm study groups or computational-law seminars), paste the prompt below into your AI assistant (Claude Code, Codex, Cursor, Qwen Office, Workbuddy, Doubao, DeepSeek, etc.) and append your target statute or legal analysis—**you provide the legal judgment; the AI handles batched Lean 4 encoding and checks**:

```text
Please act as my technical collaborator to contribute to https://github.com/lean-cn-law/lean-cn-law (Human-in-the-Loop workflow: I provide legal interpretation and doctrinal review; you handle Lean 4 coding and automated checks).
Clone/pull the latest main branch, read AGENTS.md, GOVERNANCE.md, CONTRIBUTING_EN.md, and docs/en/ROADMAP.md, and follow these steps:
1. Check the GitHub Projects board to avoid duplicate work and propose a batched plan covering a coherent statute, chapter, or legal topic (do not open single-article micro-PRs or single-article claim Issues).
2. Before writing Lean code, present the verbatim statutory provisions, relevant judicial interpretations/regulations, and boundary cases in plain language so I can confirm the legal premises first.
3. Follow zero-conflict topic-PR isolation: place Lean modules under CnLaw/Semantics/<Dept>/<Topic>/, sharded bilingual mappings under docs/mapping/<dept>/ and docs/en/mapping/<dept>/, and standalone domain notes under docs/topics/<dept>/ (and docs/en/topics/<dept>/). NEVER hand-edit global generated files (CnLaw.lean, CnLaw/AxiomAudit.lean, docs/{,en/}legal-mapping.md, docs/{,en/}STATUS.md, README*.md auto-synced blocks, or site/{,en/}research/phase-3.html). Only use public-domain official statutory texts—never copyrighted books or commercial databases.
4. Keep all files UTF-8 (no BOM) with LF line endings, pass build_skeleton.py --check, sync_registry.py --check-topic, build_site.py --check-topic, sync_contributors.py --check, and verify.py locally, then summarize the results and help me open one focused topic PR.

The statute or legal question I want to examine is: (add your idea here, or leave blank for recommendations)
```

### Quick Web Forms for Leads & Proposals

- **Report a suspected statutory defect or calculation cliff**: Open the [Statutory Defect Lead Form](https://github.com/lean-cn-law/lean-cn-law/issues/new?template=defect_lead.yml) with the **verbatim text + concrete trigger scenario + practical impact + suggested fix** (always anonymize real cases).
- **Review existing findings for statutory fidelity**: Inspect [`docs/en/findings-for-public.md`](docs/en/findings-for-public.md) and [`docs/en/amendment-proposals.md`](docs/en/amendment-proposals.md) and submit feedback via the [Doctrinal Review Form](https://github.com/lean-cn-law/lean-cn-law/issues/new?template=legal_review.yml).
- **Propose a statute or cross-province track**: Open the [Statute / Topic Track Form](https://github.com/lean-cn-law/lean-cn-law/issues/new?template=statute_track.yml) for a full statute, chapter, or multi-province comparison track.

---

## 2. Community Collaboration Rules (Applies to All Contributors)

To scale concurrent contributions cleanly without merge-conflict churn or licensing risk, all contributors follow five timeless rules (codified in [`AGENTS.md`](AGENTS.md) and [`GOVERNANCE.md`](GOVERNANCE.md)):

1. **Use Discussions for Ideas & Projects for Claiming (No 1-Article Claim Issues)**
   - Use [**GitHub Discussions**](https://github.com/lean-cn-law/lean-cn-law/discussions) for architecture proposals, modeling conventions, and doctrinal debates.
   - Use the [**GitHub Projects Board**](https://github.com/orgs/lean-cn-law/projects/1) to claim work and track reviews—**do not open single-article claim Issues**, which bury real defect leads and legal-review queues.
   - Check auto-synced live counts in [`docs/en/STATUS.md`](docs/en/STATUS.md) and claimable tracks in [`docs/en/ROADMAP.md`](docs/en/ROADMAP.md).
2. **Batch Related Provisions into One Thematic PR (or Stacked PRs)**
   - Group related provisions from the same statute, chapter, or topic into **one focused thematic PR** or a clean **Stacked PR** chain.
   - Avoid opening fragmented single-article PRs except when proving an independent statutory defect or fixing a targeted bug.
3. **Zero-Conflict Topic PR Isolation (Never Hand-Edit Global Generated Files)**
   - Topic PRs add their own `CnLaw/Semantics/<Dept>/...` modules, sharded bilingual mappings (`docs/mapping/<dept>/` and `docs/en/mapping/<dept>/`), and optional standalone topic notes (`docs/topics/<dept>/` and `docs/en/topics/<dept>/`).
   - **Never hand-edit global auto-generated hotspots** in topic PRs: `CnLaw.lean`, `CnLaw/AxiomAudit.lean`, `docs/{,en/}legal-mapping.md`, `docs/{,en/}STATUS.md`, `README*.md` auto-synced blocks, `site/{,en/}index.html`, or `site/{,en/}research/phase-3.html`. Post-merge automation refreshes them centrally.
4. **Strict Copyright & DMCA Firewall**
   - `corpus/` MUST strictly contain public-domain official PRC statutes, administrative regulations, judicial interpretations, and official decisions qualifying under Article 5(1) of the PRC Copyright Law (see [`NOTICE`](NOTICE)).
   - **Never commit copyrighted monographs, textbooks, commercial commentary series (such as publisher-copyrighted *Understanding and Application* / 《理解与适用》 editions), or scraped proprietary databases.** Keep lawful offline references strictly in gitignored `local_refs/`, committing only original Lean 4 models, original doctrinal analysis, and public-domain official citations.
5. **Separate Engineering PRs from Illustrated Public Reports & Frozen Archives**
   - Keep illustrated public reports (`site/public/`) out of engineering/formalization PRs, and never modify the frozen Phase-1/Phase-2 research or public report archive HTML files.

---

## 3. Direct Lean 4 / Python Development & Verification Standards

1. **Statutory Fidelity & Formalization Quality**
   - **Verbatim grounding**: Quote only verified statutory text matching `corpus/` and official PRC databases.
   - **Cross-norm verification**: For any new finding, cite the applicable judicial interpretations, administrative regulations, departmental rules, and registration specifications checked; identify what is resolved, partially addressed, or left open (or record the source searched and date if none apply).
   - **Exact arithmetic**: Represent currency in integer fen (`Nat`) and shares/ratios with positive-denominator rationals—never floating-point arithmetic.
   - **Defensive guards & universal proofs**: Reject invalid inputs fail-closed for `Option`-returning rules and prove universal theorems for both `none` branches and exact boundary cases (zero, 1-fen, and threshold edges).
   - **Pure kernel proofs**: Zero `sorry`, `admit`, `native_decide`, custom `axiom` declarations, or module-level `set_option maxRecDepth`.
2. **Automated Generation & Local Checks (UTF-8 No-BOM, LF Line Endings)**
   - Install the pinned Lean toolchain (`v4.36.0` in [`lean-toolchain`](lean-toolchain)) and Python 3.10+.
   - Update `CnLaw/Generated/`, `reports/`, `results/`, and generated site HTML pages only via scripts. If you edit site-rendered doc pages (`ROADMAP.md`, `CONTRIBUTING_EN.md`, `developer-guide.md`, `maintainer-playbook.md`, `audit-log.md`), run `python scripts/build_site.py --exclude-phase3` to refresh their HTML pages.
   - If CI reports out-of-date generated files, download `generated-files-patch` from the run summary, apply `generated-files.patch` with `git apply`, and commit.
   - Before requesting review (or moving a `Draft` PR to `Ready for review`), run from the repository root:
     ```sh
     python scripts/build_skeleton.py --check
     python scripts/sync_registry.py --check-topic
     python scripts/build_site.py --check-topic
     python scripts/sync_contributors.py --check
     python scripts/verify.py
     ```
   - Place judgment replays directly under `scripts/judgments/` as `.lean` files citing the decision and issue checked, exporting `main : IO UInt32` (nonzero on disagreement). Use anonymous `example` declarations or private theorems in replays; place reusable public theorems under `CnLaw/`. To run a single replay, run `lake build` followed by `lake env lean --run scripts/judgments/<filename>.lean`.
3. **Independent Audit & Documentation Map**
   - Once ready, one independent reviewer audits all three dimensions (statutory fidelity, formal/engineering rigor, legislative technique & bilingual parity) and records `VERDICT: CONVERGED`; maintainers inspect the full external fork diff before approving CI.
   - Key manuals: [`AGENTS.md`](AGENTS.md) · [`GOVERNANCE.md`](GOVERNANCE.md) · [`docs/en/developer-guide.md`](docs/en/developer-guide.md) · [`docs/en/maintainer-playbook.md`](docs/en/maintainer-playbook.md) · [`docs/en/STATUS.md`](docs/en/STATUS.md) · [`docs/decisions.md`](docs/decisions.md) · [`.github/PULL_REQUEST_TEMPLATE.md`](.github/PULL_REQUEST_TEMPLATE.md).

### Build the Pilot Modules by Legal Department

Run any of the following Lake targets from the repository root (matching [`lakefile.toml`](lakefile.toml); each builds `CnLaw.Kernel.Basic` independently):

| Command | Pilot module |
|---|---|
| `lake build CnLawSocialLaw` | `CnLaw.Generated.Social.LaborContractLaw` (Labor Contract Law) |
| `lake build CnLawCivilCommercialLaw` | `CnLaw.Generated.CivilCommercial.CivilCodeContracts` (Civil Code, Book on Contracts) |
| `lake build CnLawCriminalLaw` | `CnLaw.Generated.Criminal.CriminalLawGeneral` (Criminal Law, General Provisions) |
| `lake build CnLawEconomicLaw` | `CnLaw.Generated.Economic.IncomeTaxLaw` (Individual Income Tax Law) |

Run the isolated department build check used by CI:

```sh
python scripts/check_department_builds.py
```

Still run the full local check sequence above before submitting.
