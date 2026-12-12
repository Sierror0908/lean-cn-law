# 项目状态与文档分工

**当前阶段**：第三阶段（自动化批量编译与全网体检进行中，第二阶段已完成） · [第二阶段里程碑](https://github.com/lean-cn-law/lean-cn-law/milestone/1) · [文档总导航](README.md) · [English](en/STATUS.md)

> 本页「主干核验快照」由 `python scripts/sync_registry.py --sync-status` 自动计算生成，请勿手工修改数字。

---

## 一、主干核验快照

<!-- status:start -->
| 指标 | 数值 | 数据源 |
|---|---:|---|
| 现行语料条目（民法典分编、单条节录分列）/ 另存历史版本 | **129 份（对应 103 部法律法规：含 16 部全国性法律、35 件司法解释、14 部行政法规、38 件部门规章与地方细则）/ 2 个历史版本** | [语料清单](../corpus/manifest.json) |
| 现行编号条文 / 款 / 项 | **4,842 条 + 10 处无条号正文节点 / 7,315 款 / 2,538 项** | [结构核验](../reports/skeleton_audit.json) |
| 库内已解析条号互引 / 历史定位 / 库外 | **1,199 / 0 / 1**（0 编号错误、0 括号失衡、0 未解析体内互引） | [引用证明](../CnLaw/Generated/SkeletonProofs.lean) |
| 核心精证库 Lean 源文件 / 公开定理（`CnLaw`，零 `sorry` / 零自定义公理） | **665 个 / 6,492 条** | [公理审计](../CnLaw/AxiomAudit.lean) |
| 深度精证登记发现与法学定性 | **22 项（16 项沿用定性、6 项待复核；沿用定性中含 4 项立法技术瑕疵）** | [现行分类统计](../results/summary.json) |
| 300 部全国性法律静态体检（零大模型） | **300/300 部现行法 · 23,257 条 · 137 处高信号发现（24 项 Lean 证成）** | [全网静态体检报告](../reports/national_310_static_audit.md) |
| 300 部全国性法律双模型语义扫雷与盲审 | **300 部 / 854 单元 · 盲审留存 393 项（高优 148 项，已筛除 799 项）· 首批 Lean 新证成 10 项** | [全量语义扫雷总览](../reports/national_300_semantic_audit/README.md) |
| 300 部全国性法律 Layer-1 全量 Lean 4 骨架（`CnLawNational.S`） | **300/300 部 · 23,258 条/正文单元 · 37,894 款 · 376 个文件 · 1,235 条定理** | [Layer-1 骨架索引](../CnLawNational/S/Index.lean) |
| 300 部全国性法律 Layer-2 `Norm` IR 全量 Lean 4 编译（`CnLawNational.N`） | **300/300 部 · 23,256/23,257 条（100.00%）· 48,546 条原文校验规范 · 543 个文件 · 922 条定理（另导出 6,937 条数值/罚则、2,079 组张力候选）** | [Layer-2 覆盖报告](../reports/national_300_norm_coverage.md) |
<!-- status:end -->

## 二、近期交付

| 工作方向 | 已核验成果 |
|---|---|
| 法学复核与多解释内核 | 同时死亡推定模型比较双方有无其他继承人，三人情形另列两种解释；32 件配套司法文本已与全库登记逐项对照；回应 [#160](https://github.com/lean-cn-law/lean-cn-law/issues/160) 与 [#169](https://github.com/lean-cn-law/lean-cn-law/issues/169)，新增通用多解释内核 `CnLaw/Kernel/Interpretation.lean`，对照国市监注发〔2026〕5号（2026-05-01 施行）修正公司法失权减资表决模型并将 `98879a7ec5f6` 移入待复核。[模型修订](https://github.com/lean-cn-law/lean-cn-law/pull/25) · [司法解释复核清单](interpretation-crosscheck.md) · [现行勘误](https://github.com/lean-cn-law/lean-cn-law/pull/49) · [项目决策](decisions.md) |
| 破产与公司 | 公司法核验六类股份回购、存量出资期限及多类别减资表决。破产法第 87 条的六项强批条件已连到同一现金重整草案，另核反对者的个别清算利益、职工债权分层和撤销期间起点。2026 年二审稿另有四组对照。[商事专题](commercial-rules.md) · [二审稿对照](amendment-proposals.md) |
| 民法典 | 七编及附则第 1–1260 条连续入库，条号引用可跨编定位，正文的编号编章节引用可查到具体条文区间。代表性证明包括宣告死亡与继承开始、担保顺位、合同清偿、肖像许可、协议离婚期间、数人侵权及诉讼时效与撤销权。[法条映射](legal-mapping.md) · [编章节引用](../reports/civil_structure_refs.json) |
| 刑法总则 | 核验刑责年龄、从旧兼从轻、追诉时效的起算与中断、不受追诉期限限制的条件、同种与异种刑并罚，以及减刑、假释专题。[刑法总则专题](https://github.com/lean-cn-law/lean-cn-law/pull/71) |
| 边界搜索与跨条文例外 | Z3 搜索表决门槛和奖金税后倒挂的候选，Lean 复核具体输入。第三阶段首组用例复现劳动合同保护性续延、受控误译及一期继承模型的双向先死，并验证修订模型排除了后者。[开发指南](developer-guide.md) · [两组冲突检验](rule-pairs.md) |
| 税务与备案 | 个税法两张税率附表已收录，可逐档核对综合所得模型。受益所有人信息管理办法第 3 条已核验全部免报条件，包括资本恰为 1,000 万元与高出 1 分的边界。[税率表](https://github.com/lean-cn-law/lean-cn-law/pull/43) · [承诺免报](https://github.com/lean-cn-law/lean-cn-law/pull/46) |
| 版本与立法权限 | 劳动合同法两版正文可按生效日和条文位置核对。2023 年修正的《立法法》已逐条核对 120 条。可按条查阅法源、规则和需要有权机关认定的事实。[逐条核验表](legislation-law.md)。[版本沿革](https://github.com/lean-cn-law/lean-cn-law/pull/54) · [立法法核验](https://github.com/lean-cn-law/lean-cn-law/pull/57) |

可认领工作见[四阶段路线图](ROADMAP.md)，最新讨论与贡献见 [Issues](https://github.com/lean-cn-law/lean-cn-law/issues) 和 [Pull Requests](https://github.com/lean-cn-law/lean-cn-law/pulls)。**第三阶段优先招募认领**：① **300 部现行法律语义扫雷分部门法学复核（[`reports/national_300_semantic_audit/`](../reports/national_300_semantic_audit/README.md)）与静态定义评审包（[`reports/expert_review_packets/`](../reports/expert_review_packets/)）**；② **M3.5 两高司法解释深度形式化与指导性案例/裁判文书反演校准（[`scripts/judgments/`](../scripts/judgments/)）**；③ **M3.6 高频部门规章与跨省市地方性法规专题对照**及 **M3.3–M3.4 全量 `Norm` IR / Z3 数值断崖扩展**。

第三阶段财税专题：[税款追征期限与十万元边界](topics/economic/tax-recovery.md)。

## 三、仓库文档体系分工

为避免长期规范与阶段性数字混杂，仓库文档按职责严格分层：

| 文档 | 定位与更新频率 |
|---|---|
| [`AGENTS.md`](../AGENTS.md) | **最高宪法与红线**（长期稳定，不写临时数字） |
| [`README.md`](../README.md) / [`README_EN.md`](../README_EN.md) | **公众门户、核心示范与 Q&A**（面向所有读者） |
| [`CONTRIBUTING.md`](../CONTRIBUTING.md) / [`docs/developer-guide.md`](developer-guide.md) / [`docs/maintainer-playbook.md`](maintainer-playbook.md) | **长期操作手册**（贡献流程、架构开发、审查与发版） |
| [`docs/ROADMAP.md`](ROADMAP.md) | **四阶段愿景与可认领任务清单**（随里程碑推进勾选） |
| [`docs/STATUS.md`](STATUS.md)（本页） | **阶段状态快照**（在里程碑交付、勘误或发版时刷新） |
| [`docs/decisions.md`](decisions.md) | **人类维护者决策记录**（沉淀架构、定性与兼容性取舍） |
| `site/research/phase-1.html` / [`docs/audit-log.md`](audit-log.md) | **已归档研究报告与历史审查日志**（归档快照不可篡改） |

## 四、版本发布与复现说明

- **版本控制**：里程碑交付使用 GitHub Milestone 聚合验收项，在已核验的 `main` 提交上打语义化标签——`v0.x.0` 标记新法域或新能力增量，`v0.x.y` 标记勘误或模型修正，待底座成熟后发布 `v1.0.0`（首个正式标签与兼容性承诺由人类维护者决定）。
- **学术复现**：引用或复现研究结论时，请同时注明对应的 Git 提交哈希与语料版本。
