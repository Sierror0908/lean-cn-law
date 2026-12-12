# Contributing to LEAN-CHINA-LAW

We warmly welcome legal scholars, lawmakers, judges, lawyers, tax and HR practitioners, Lean 4 / software engineers, and readers interested in public computational law to help build LEAN-CHINA-LAW. This project is **co-built equally by the open-source community**. People who contribute commits, open pull requests or issues, take part in issue or PR conversations, or leave inline code review comments appear alphabetically by handle on the [`README`](README_EN.md) and website footer contributor wall.

---

Before claiming a provision on the [roadmap](docs/en/ROADMAP.md), check [project status](docs/en/STATUS.md) for related work under review.

## Option 1: Submit Leads and Doctrinal Reviews via GitHub (No Coding Needed)

1. **Report a Suspected Legal Loophole or Calculation Conflict**
   - Open the [Legal Loophole / Conflict Lead Template](https://github.com/lean-cn-law/lean-cn-law/issues/new?template=legal-loophole.md) to submit a lead.
   - Describe in plain language: **relevant statutory text + concrete trigger scenario (specific salary, tenure, priority rank, or family relationship) + practical impact + your suggested fix**.
   - If your example draws from a real case, please thoroughly anonymize all personal and confidential details (names, employers, case numbers, etc.).
2. **Conduct Adversarial "Statutory Fidelity" Reviews of Existing Findings**
   - Review [`docs/en/findings-for-public.md`](docs/en/findings-for-public.md) and [`docs/en/amendment-proposals.md`](docs/en/amendment-proposals.md) (or the Chinese originals under [`docs/`](docs/)).
   - Use the [Statutory Check & Doctrinal Review Template](https://github.com/lean-cn-law/lean-cn-law/issues/new?template=legal-review.md) to point out issues already addressed by newer judicial interpretations, areas of intentional legislative discretion, or refinements needed for alignment with PRC legislative drafting specifications.
3. **Nominate the Next PRC Statutes for Formal Verification**
   - Use the [New Statute Proposal Template](https://github.com/lean-cn-law/lean-cn-law/issues/new?template=new-statute.md) to suggest high-impact statutes or regulations with intricate calculations or priority rules (such as the *Company Law*, *Social Insurance Law*, or *Criminal Law* General Provisions).

---

## Option 2: Contribute with an AI Assistant

Copy and paste the prompt below to your AI assistant (such as Qwen Office, Workbuddy, Doubao, DeepSeek, Claude Code, Codex, or Cursor)—if you already have a specific statute or idea in mind, just append it at the end:

```text
Please help me contribute to https://github.com/lean-cn-law/lean-cn-law. Clone the repository and read AGENTS.md, docs/en/STATUS.md, and docs/en/ROADMAP.md first. Avoid overlapping with work already under review, pick one high-value, concrete incremental contribution from the roadmap (such as formalizing a new statute, checking a provision's boundary logic, or reviewing an existing finding), confirm the choice with me briefly, then implement it following repository standards, pass all verification checks, and open a focused PR (do not mix illustrated public reports into a development PR).
```

---

## Option 3: Direct Lean 4 / Python Development & PR Guidelines

As our contributor base and statutory corpus grow, please follow these standards so your PR reviews quickly and cleanly:

1. **Keep PRs Focused & Separate Dev Work from Public Reports**
   - Keep each PR scoped to one clear goal (a Stage III M3.1–M3.4 batch-compiler/scanner slice, a focused Lean 4 statutory model, a judicial-interpretation or case-law calibration review, or tooling/docs improvements).
   - **Do not include illustrated public reports (`site/public/`) inside development PRs**; handle public-facing visual articles in dedicated PRs or issues.
   - Add Stage III findings, amendment proposals and provision mappings below `<!-- phase:v0.3 -->` in `docs/findings-for-public.md`, `docs/amendment-proposals.md` and `docs/legal-mapping.md` and their English counterparts. The `v0.2.0` tag pins both published research reports.
2. **Statutory Fidelity & Formalization Quality**
   - **Verbatim grounding**: Quote only verified statutory text matching `corpus/*.md` and official PRC databases.
   - For a new finding, cite the applicable judicial interpretations and implementing rules checked, including the provisions. Identify which part of the scenario they resolve or leave open. If you find no applicable provision, record the source searched and the date.
   - **Exact arithmetic**: Represent currency in integer fen (`Nat`) and inheritance shares/ratios with explicit denominators—no floating-point arithmetic.
   - **Defensive preconditions & universal proofs**: Validate inputs fail-closed (for example, excluding unwaived secured creditors or zero-claim rows from ordinary creditor voting groups) and prove universal theorems for both `none` branches and boundary cases (such as `0` and 1-fen edges).
   - **Pure kernel proofs**: Zero `sorry`, `admit`, `native_decide`, custom `axiom` declarations, or global `set_option maxRecDepth` overrides; register every public theorem in `CnLaw/AxiomAudit.lean`.
3. **Automated Generation and Required Local Checks (Use LF Line Endings)**
   - GitHub Actions regenerates the Lean skeleton, reports, and bilingual site in that order. If CI reports out-of-date files, download `generated-files-patch` from the run summary, extract it, and use `git apply` to apply `generated-files.patch` from the repository root on your PR branch. Commit the generated changes. If the patch fails to apply, update your branch from `main` and download the patch from the new CI run.
   - Update `CnLaw/Generated/`, `reports/`, `results/`, and generated HTML pages only through the generators.
   - Ensure the pinned Lean toolchain (`v4.36.0` in [`lean-toolchain`](lean-toolchain)) and Python 3.10+ are installed.
   - Regenerate `CnLaw.lean` with `python scripts/sync_registry.py --sync-imports`. Leave global dashboard counters to the scheduled snapshot workflow.
   - Run all checks cleanly before requesting review:
     ```sh
     python scripts/build_skeleton.py --check
     python scripts/sync_registry.py --check-topic
     python scripts/build_site.py --check
     python scripts/sync_contributors.py --check
     python scripts/verify.py
     ```
   - Place judgment replays directly under `scripts/judgments/` as `.lean` files. Cite the decision and the issue being checked. Each script provides `main : IO UInt32` and returns a nonzero exit code on disagreement. Use anonymous `example` declarations or private theorems in replays. Put reusable public theorems in `CnLaw/` and register them in the axiom audit. After the axiom audit, the verifier runs replays in filename order, reports the first failing file, and stops. To rerun one from the repository root, run `lake build` followed by `lake env lean --run scripts/judgments/<filename>.lean`.
4. **Review Process & Documentation System**
   - Claim a scope and acceptance example in the linked issue. Once ready, one independent reviewer covers statutory fidelity, formal and engineering quality, and legislative technique and bilingual communication. The author addresses findings. Maintainers inspect the entire external fork diff before approving CI.
   - Read [`AGENTS.md`](AGENTS.md) for supreme principles, [`docs/en/developer-guide.md`](docs/en/developer-guide.md) for architecture, the 5-step statute recipe, and Stage III batch-pipeline rules, [`docs/en/maintainer-playbook.md`](docs/en/maintainer-playbook.md) for maintainer protocols, [`docs/en/STATUS.md`](docs/en/STATUS.md) and [`docs/decisions.md`](docs/decisions.md) for current status and recorded choices, and [`.github/PULL_REQUEST_TEMPLATE.md`](.github/PULL_REQUEST_TEMPLATE.md) for the PR checklist.

### Build the pilot modules by legal department

Run any of the following Lake targets from the repository root. The table lists the current pilot module for each legal department. Each target builds the shared `CnLaw.Kernel.Basic` dependency and uses the existing Lean import paths.

| Command | Pilot module |
|---|---|
| `lake build CnLawSocialLaw` | `CnLaw.Generated.LaborContractLaw` (Labor Contract Law) |
| `lake build CnLawCivilCommercialLaw` | `CnLaw.Generated.CivilCodeContracts` (Civil Code, Book on Contracts) |
| `lake build CnLawCriminalLaw` | `CnLaw.Generated.CriminalLawGeneral` (Criminal Law, General Provisions) |
| `lake build CnLawEconomicLaw` | `CnLaw.Generated.IncomeTaxLaw` (Individual Income Tax Law) |

Run the same build isolation check as CI from the repository root. The script uses the current working tree's sources and starts each target in its own empty build directory. It checks that the target module and shared kernel produce `.olean` files and that no `.olean` files were produced for the other three pilot modules or their submodules, such as the Civil Code contracts shards.

```sh
python scripts/check_department_builds.py
```

Before submitting a change, still run the default `lake build`, `lake exe cnlaw-audit`, and the four checks above.
