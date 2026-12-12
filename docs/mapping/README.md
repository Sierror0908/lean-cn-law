# 按法律部门分片的法条与 Lean 4 声明映射（`docs/mapping/`）

为消除并发专题 PR 在单文件 [`docs/legal-mapping.md`](../legal-mapping.md) 尾部的合并冲突，新增第三阶段法条映射请写入对应法律部门的分片文件：

- 推荐为独立专题新建 `docs/mapping/<dept>/<topic>.md`（并在 `docs/en/mapping/<dept>/<topic>.md` 放置英文对应分片），实现并发 PR 零冲突；
- 也可直接追加到下表对应的 `docs/mapping/<dept>.md` 部门分片文件中。
- 专题 PR **无需**手工编辑总表 `docs/legal-mapping.md`、`docs/en/legal-mapping.md` 或 `site/{,en/}research/phase-3.html`；合并到 `main` 后，自动化流水线会通过 `python scripts/sync_registry.py --sync-mapping` 与 `python scripts/build_site.py` 确定性汇总到总表与第三期在线研究报告。

| 法律部门 | 分片路径 | 对应 Lean 目录 |
|---|---|---|
| 宪法与宪法相关法 | [`constitutional.md`](constitutional.md) / `constitutional/<topic>.md` | `CnLaw/Semantics/Constitutional/` |
| 民法商法 | [`civil-commercial.md`](civil-commercial.md) / `civil-commercial/<topic>.md` | `CnLaw/Semantics/CivilCommercial/` |
| 行政法 | [`administrative.md`](administrative.md) / `administrative/<topic>.md` | `CnLaw/Semantics/Administrative/` |
| 经济法 | [`economic.md`](economic.md) / `economic/<topic>.md` | `CnLaw/Semantics/Economic/` |
| 社会法 | [`social.md`](social.md) / `social/<topic>.md` | `CnLaw/Semantics/Social/` |
| 生态环境法 | [`ecology.md`](ecology.md) / `ecology/<topic>.md` | `CnLaw/Generated/Ecology/` |
| 刑法 | [`criminal.md`](criminal.md) / `criminal/<topic>.md` | `CnLaw/Semantics/Criminal/` |
| 诉讼与非诉讼程序法 | [`procedural.md`](procedural.md) / `procedural/<topic>.md` | `CnLaw/Semantics/Procedural/` |
| 跨部门与共享基础设施 | [`cross-department.md`](cross-department.md) / `cross-department/<topic>.md` | `CnLaw/Semantics/Shared/ & CnLaw/Findings/` |
