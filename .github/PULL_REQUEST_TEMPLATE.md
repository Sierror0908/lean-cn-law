## 变更摘要 / Summary
请简要说明本 PR 的目标、涉及的法规章节或基建范围，以及对应的 [GitHub Projects 看板](https://github.com/orgs/lean-cn-law/projects/1) 或关联 Issue（如有）。
Briefly describe the scope of this PR (statute/chapter batch, doctrinal calibration, or tooling update) and link the tracking Project item or Issue if applicable.

## PR 类型 / PR Category
- [ ] 新增法规 / 司法解释语料骨架（Corpus & Skeleton）
- [ ] Lean 4 语义建模与全称定理证明（Batched Formal Semantics & Proofs）
- [ ] 法学复核、立法技术与双语研究文档（Doctrinal Review & Bilingual Docs）
- [ ] 仓库基建、自动化脚本与测试（Tooling, CI & Tests）

## 批量粒度与零冲突热点隔离 / Batch Granularity & Zero-Conflict Isolation
- [ ] **按法/按章合批（Batch Granularity）**：同一部法律、同一章节或同一专题的规则已合并至本专题 PR 或清晰拆分为 Stacked PR 链（非单条微 PR 刷屏；独立缺陷证明或定向修补除外）
- [ ] **专题 PR 零冲突隔离（Topic-PR Isolation）**：新语义模块置于 `CnLaw/Semantics/<Dept>/`，双语映射写入 `docs/mapping/<dept>/` 与 `docs/en/mapping/<dept>/`，独立专题笔记置于 `docs/topics/<dept>/`；**未手改**全仓自动生成热点文件（`CnLaw.lean`、`CnLaw/AxiomAudit.lean`、`docs/{,en/}legal-mapping.md`、`docs/{,en/}STATUS.md`、`README*.md` 自动同步区块、`site/{,en/}index.html`、`site/{,en/}research/phase-3.html`）
- [ ] **职责分离与归档纯度（Dev vs Public & Frozen Archives）**：若为工程/形式化开发 PR，**未混入**图文公众报告（`site/public/`）；已冻结的第一、二期研究与公众报告归档 HTML 零改动

## 法条忠实度、版权合规与纯内核检查 / Fidelity, Copyright & Pure Kernel
- [ ] **版权与 DMCA 红线 / Public-Domain Corpus Only**：`corpus/` 仅收录依据《中华人民共和国著作权法》第 5 条第（一）项属于公有领域的官方规范文本（见 `NOTICE`）；**未提交**受著作权保护的商业出版专著（如《理解与适用》OCR/摘录）或第三方商业数据库文本（离线参考资料仅保留在本地 `.gitignore` 隔离的 `local_refs/`）
- [ ] **法条原文逐字核对与三类诚实定性**：所有引文逐字核对自 `corpus/` 或权威官方数据源；诚实区分立法瑕疵（`legislativeDefect`）、解释空白（`interpretiveGap`）与有意留白（`constructiveLeave`）
- [ ] **新增发现跨规范核验 / Cross-Norm Check (for new findings)**：已列明核对过的生效司法解释、行政法规、部门规章及登记规范与条款，说明已填补、部分回应或待明确场景（未查到时注明检索来源与日期）
- [ ] **纯内核与零依赖公理审计**：`CnLaw/` 与 `Main.lean` 不包含 `sorry`、`admit`、`native_decide`、自定义 `axiom` 或模块顶层 `set_option maxRecDepth`
- [ ] **UTF-8 无 BOM + LF 换行与本地核验**：已全部通过以下检查（如修改了 `build_site.py` 渲染文档页，先运行 `python scripts/build_site.py --exclude-phase3`）：
  - `python scripts/build_skeleton.py --check`
  - `python scripts/sync_registry.py --check-topic`
  - `python scripts/build_site.py --check-topic`
  - `python scripts/sync_contributors.py --check`
  - `python scripts/verify.py`

---

## 独立三维审查收敛区 / Independent 3-Track Audit (`VERDICT: CONVERGED`)
> 由一名**未参与撰写**的独立审查者完成只读审查后填写或于 PR 评论区留档（详见 `docs/maintainer-playbook.md`）。

- **Reviewed Commit SHA**: `<!-- fill reviewed HEAD SHA -->`
- **Track 1 — Statutory Fidelity & Doctrinal Honesty**: `PASS / CHANGES_REQUIRED`
- **Track 2 — Pure-Kernel & Engineering Purity**: `PASS / CHANGES_REQUIRED`
- **Track 3 — Bilingual Editorial & UX Hygiene**: `PASS / CHANGES_REQUIRED`
- **Final Verdict**: `VERDICT: CONVERGED` <!-- or VERDICT: CHANGES_REQUIRED -->
