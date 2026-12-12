## 变更摘要 / Summary
请简要说明本 PR 的目标与涉及的法规条款或基建范围（如新增法规骨架、某条款 Lean 4 边界建模、法学复核修订或基建改进）。
Briefly describe the scope of this PR (e.g., statute skeleton addition, bounded Lean 4 rule model, doctrinal fix, or infrastructure update).

## PR 类型 / PR Category
- [ ] 新增法规 / 司法解释语料骨架（Corpus & Skeleton）
- [ ] Lean 4 语义建模与全称定理证明（Formal Semantics & Proofs）
- [ ] 法学复核、立法技术与双语研究文档（Doctrinal Review & Bilingual Docs）
- [ ] 仓库基建、自动化脚本与测试（Tooling, CI & Tests）

## 合入前核查清单 / Pre-Review Checklist
- [ ] **法条原文逐字核对**：所有法条引文均逐字核对自 `corpus/*.md` 或权威官方数据源，无编造或篡改；诚实区分立法瑕疵（`legislativeDefect`）、解释空白（`interpretiveGap`）与有意留白（`constructiveLeave`）
- [ ] **新增发现适用 / For new findings**：列明已核对的配套解释、实施细则及条款，说明已填补、部分回应或仍待明确的场景；未查到时注明检索来源和日期。List the provisions checked and what they resolve or leave open, or note the source and date of an unsuccessful search.
- [ ] **生成文件与研究报告归档**：通过脚本更新生成文件，第三阶段研究增量位于 `<!-- phase:v0.3 -->` 分区，一、二期研究报告与 `v0.2.0` 归档一致。
- [ ] **职责分离（Dev vs Public）**：若为工程/形式化开发 PR，**未混入**图文公众报告（`site/public/`）
- [ ] **纯内核与公理审计**：`CnLaw/` 与 `Main.lean` 不包含 `sorry`、`admit`、`native_decide`、自定义 `axiom` 或全局 `maxRecDepth`；全部公开定理均已登记至 `CnLaw/AxiomAudit.lean`
- [ ] **版权与 DMCA 红线 / Copyright Hygiene**：`corpus/` 仅收录公有领域官方原文（《著作权法》第 5 条第（一）项）；未提交商业出版社专著（如《理解与适用》OCR 文件）或第三方商业数据库文本（离线参考资料仅保留在本地 `local_refs/`）
- [ ] **专题合批 / Stacked PR**：同一部法律或同一专题的多项规则优先合并为专题 PR 或 Stacked PR，避免平行单条微 PR 互相制造合并冲突
- [ ] **换行与本地全量核验（LF）**：文件均为 LF (`\n`) 换行；以下命令已在本地全部通过：
  - `python scripts/build_skeleton.py --check`
  - `python scripts/build_site.py --check`
  - `python scripts/sync_registry.py --check-topic`（专题保留统计块，快照 PR 另跑 `--all --check` / Keep counters unchanged for topic work. Snapshot PRs also run `--all --check`.)
  - `python scripts/sync_contributors.py --check`
  - `python scripts/verify.py`
- [ ] **文档与审计日志同步**：涉及新增模型或规则边界时，已同步更新 `docs/findings-for-public.md`、`docs/legal-mapping.md`（及 `docs/en/` 英文版）并纳入同步生成的 HTML（审查收敛后将一并计入 `docs/audit-log.md`）
