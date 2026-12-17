# 工具目录 / Tooling layout

本目录仅负责工程驱动与数据处理，不是法律语义库。新的法源、解释、术语及法律模型归入对应 Semantics，普通模型不导入核验或工程工具。

| 目录 | 本次已归位的实现 |
| --- | --- |
| `generation/` | NormVerify 生成器、静态站点文件输出与 Pages 发布目录检查 |
| `verification/` | 架构门禁、全量及全国库核验驱动、独立验证层覆盖与公理审计（`verify_coverage.py`） |
| `reporting/` | 全国 Norm 位置缺口与张力证据查询 |
| `tests/` | 工具回归测试与数据夹具 |

根目录对应同名 Python 文件是薄兼容入口，原调用命令和外部集成暂不改变。不再并行维护两份实现。其余历史 Python 工具按职责逐步迁移；不要因批量重命名扰动无关专题。

通用 Lean 元编程和编译后读数工具已放进 `CnLawNormVerify/` 下的显式工具模块，Python 编译并调用正式模块。历史 `norm_verify_witnesses.lean` 与判断回放 `judgments/` 属于既有审核证据，继续保留真实回归并分批迁出；新或改写的 scripts Lean 文件由增量门禁拒绝。不得把法律判断改名为工程辅助函数以绕过审阅。

### Lean 工具模块一览

- `CnLawNormVerify/Conformance.lean`：架构、法源、解释、明列覆盖及定理命题依赖的增量核验。
- `Discovery.lean`：编译模型属性及绑定元数据发现。
- `Inventory.lean`：显式公开定理、声明位置和公理审计清单读取。
- `NationalNormPositions.lean`：编译后全国条文、款位置及抽取记录覆盖查询。
- `NationalTensionEvidence.lean`：读取张力候选对应的实际抽取规则并保留来源位置，不判定法律冲突。

这些模块不被普通 `CnLawNormVerify.lean` 根入口导入；具体需要时才显式构建。

### CI 回归并行

本地 `python scripts/verify_all.py --no-base`（专题使用 `--base`）仍执行完整验证。
CI 将 `scripts/tests` 的 unittest 发现结果按测试标识确定性分成由 CI matrix 决定的互斥分片，每片独立 checkout、顺序运行，禁止共享可写 Lake 目录。无需手工维护测试名单；导入失败、重复标识、空分片、测试失败均返回非零。各分片输出慢测试耗时。

`verify-core` 保留正式模型构建、全量公理审计、生成一致性和架构门禁，存量盘点和独立 NormVerify 在独立 PR advisory 任务中按原有方式报告，实际报告失败仍为建议性诊断。原有必需检查 `verify` 等待核心、全部回归分片及 PR advisory 任务；核心/回归或 advisory 基础设施失败不算成功，非 PR 事件按预期跳过 advisory。`verify-national` 与同步机器人的状态语义保持不变。

### 独立验证层覆盖与公理审计（`verify_coverage.py`）

- `--audit-independent`（按 `--layer core|national|all` 分层）：在固定提交隔离目录中构建独立验证层全部模块（含 `Pairing` 与零定理工具模块），收集公开定理清单，并重新执行 `#print axioms` 白名单审计；配合 `--write-evidence` 写出结构化 JSON 证据。
- 单独运行 `--verify-evidence <path>`：在固定提交隔离目录中重建独立层目标以核对预期定理清单，并校验已记录 JSON 的 `commit_sha`、`tree_oid`、模块 `blob_sha` / `path` / `layer`、计数、豁免与执行状态，**不会**重新执行 `#print axioms` 公理审计；如需同时重做公理审计，请联用 `--audit-independent`。
- 显式 E2E 测试仅在同时传入 `--run-triggered`（配合 `--base`）或 `--run-all-explicit` 时执行，否则在证据中记为 `not_run`。
