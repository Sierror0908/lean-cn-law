# Department-Sharded Statutory & Lean 4 Declaration Mappings (`docs/en/mapping/`)

To eliminate merge conflicts on the monolithic [`docs/en/legal-mapping.md`](../legal-mapping.md), add new Stage III statutory mappings under the matching department shard:

- Preferred (zero-conflict across concurrent PRs in the same department): add a per-topic shard `docs/en/mapping/<dept>/<topic>.md` paired with `docs/mapping/<dept>/<topic>.md`;
- Alternatively, append to the department shard `docs/en/mapping/<dept>.md` listed below.
- Topic PRs do **not** need to hand-edit `docs/en/legal-mapping.md`, `docs/legal-mapping.md`, or `site/{,en/}research/phase-3.html`; after merge, automation deterministically assembles all shards via `python scripts/sync_registry.py --sync-mapping` and `python scripts/build_site.py`.

| Legal Department | Shard Path | Lean Source Directory |
|---|---|---|
| Constitutional & Constitution-Related Law | [`constitutional.md`](constitutional.md) / `constitutional/<topic>.md` | `CnLaw/Semantics/Constitutional/` |
| Civil & Commercial Law | [`civil-commercial.md`](civil-commercial.md) / `civil-commercial/<topic>.md` | `CnLaw/Semantics/CivilCommercial/` |
| Administrative Law | [`administrative.md`](administrative.md) / `administrative/<topic>.md` | `CnLaw/Semantics/Administrative/` |
| Economic Law | [`economic.md`](economic.md) / `economic/<topic>.md` | `CnLaw/Semantics/Economic/` |
| Social Law | [`social.md`](social.md) / `social/<topic>.md` | `CnLaw/Semantics/Social/` |
| Ecological & Environmental Law | [`ecology.md`](ecology.md) / `ecology/<topic>.md` | `CnLaw/Generated/Ecology/` |
| Criminal Law | [`criminal.md`](criminal.md) / `criminal/<topic>.md` | `CnLaw/Semantics/Criminal/` |
| Procedural & Non-Litigation Procedural Law | [`procedural.md`](procedural.md) / `procedural/<topic>.md` | `CnLaw/Semantics/Procedural/` |
| Cross-Department & Shared Infrastructure | [`cross-department.md`](cross-department.md) / `cross-department/<topic>.md` | `CnLaw/Semantics/Shared/ & CnLaw/Findings/` |
