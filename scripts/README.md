# 工具目录 / Tooling layout

本目录仅负责工程驱动与数据处理，不是法律语义库。新的法源、解释、术语及法律模型归入对应 Semantics，普通模型不导入核验或工程工具。

| 目录 | 本次已归位的实现 |
| --- | --- |
| `generation/` | NormVerify 生成器 |
| `verification/` | 架构门禁、全量及全国库核验驱动 |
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
