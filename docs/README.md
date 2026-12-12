# 文档系统总导航（Documentation Index）

本页为 `lean-cn-law` 文档体系的唯一入口索引，按“长期宪法 → 协作手册 → 动态路线图与状态 → 核心验证报告 → 部门法分片与专题笔记”五层组织，严格隔离长期准则与动态阶段数据。[English Index](en/README.md)

> **零代码 3 分钟参与法学复核**：律师、法官与法学院师生无需编程，直接查看 [**3 分钟自然语言 + AI 参与指南**](../CONTRIBUTING.md) · [**`legal-review` 待复核队列**](https://github.com/lean-cn-law/lean-cn-law/issues?q=is%3Aissue+is%3Aopen+label%3Alegal-review) · [**GitHub Projects 认领看板**](https://github.com/orgs/lean-cn-law/projects/1) · [**GitHub Discussions 讨论区**](https://github.com/lean-cn-law/lean-cn-law/discussions)。

---

## 一、最高宪法与治理决策（长期稳定）

| 文档 | 定位 |
|---|---|
| [`AGENTS.md`](../AGENTS.md) | **仓库最高宪法与红线**：法条忠实度、纯内核零 `sorry`、公理审计、批量 PR 粒度、热点隔离、归档纯度与独立审查原则 |
| [`GOVERNANCE.md`](../GOVERNANCE.md) | **开源治理与合规规范**：角色分工、零冲突专题 PR、Stacked PR 协作、版权与 DMCA 防火墙（`local_refs/` 隔离规则） |
| [`docs/decisions.md`](decisions.md) | **项目决策日志**：历次由人类维护者确认的架构、三层使命、定性、版本与兼容性决策 |

## 二、贡献者与工程操作手册（长期稳定）

| 文档 | 定位 |
|---|---|
| [`CONTRIBUTING.md`](../CONTRIBUTING.md) | **3 分钟零代码律师/法学生参与指南（Human-in-the-Loop）**、社区协作规范与 Lean 4 / Python PR 核验流程 |
| [`docs/architecture.md`](architecture.md) | 形式化内核、按部门分层目录（`CnLaw/Semantics/<Dept>/`）与多解释/权限/时空效力架构总览 |
| [`docs/developer-guide.md`](developer-guide.md) | 环境配置、全量校验流水线、分片构建、离线引用反查与新增法规操作指南 |
| [`docs/maintainer-playbook.md`](maintainer-playbook.md) | 维护者实操手册：PR 分流、三向独立审查、Fork CI 核准、CODEOWNERS 分工与发版规范 |
| [`docs/external-identifiers.md`](external-identifiers.md) | 跨法域法条标识（`/cn/...`）与 `lexifina/awesome-formal-law` 互操作字段说明 |

## 三、演进路线图与实时状态（动态更新）

| 文档 | 定位 |
|---|---|
| [`docs/ROADMAP.md`](ROADMAP.md) | 三层使命评估框架、四阶段战略演进蓝图、M3.1–M3.6 四轨纵深里程碑与长期认领入口 |
| [`docs/STATUS.md`](STATUS.md) | **自动同步的实时仪表盘**（由 `scripts/sync_registry.py --sync-status` 生成，勿手改数字） |

## 四、核心研究报告、内部技术报告与跨法复核记录

| 文档 | 定位 |
|---|---|
| [`reports/national_310_static_audit.md`](../reports/national_310_static_audit.md) | **内部技术报告**：全国 300 部现行法律零大模型确定性静态体检（附[九大部门法定义评审包](../reports/expert_review_packets/)） |
| [`reports/national_300_semantic_audit/README.md`](../reports/national_300_semantic_audit/README.md) | **内部技术报告与认领队列**：全国 300 部现行法律双推理模型全量语义扫雷与对抗盲审分部门核查清单 |
| [`reports/national_300_norm_coverage.md`](../reports/national_300_norm_coverage.md) | **内部技术报告**：全国 300 部现行法律 Layer-2 `Norm` IR 全量编译覆盖报告 |
| [`reports/national_300_z3_audit.md`](../reports/national_300_z3_audit.md) | **内部技术报告**：全国 300 部现行法律全网 Z3 数值与边界求解扫描报告（附 [`NationalZ3Discoveries.lean`](../CnLaw/Findings/NationalZ3Discoveries.lean)） |
| [`reports/legislative_predictive_power.md`](../reports/legislative_predictive_power.md) | **内部技术报告**：基于 `lexifina/china-law` 立法史的修法预测力实证回测 |
| [`reports/china_law_upstream_errata.md`](../reports/china_law_upstream_errata.md) | 上游 `lexifina/china-law` 对账与勘误清单 |
| [`docs/findings-for-public.md`](findings-for-public.md) | 现行登记发现与法学三类定性总表（同步渲染至在线站点） |
| [`docs/legal-mapping.md`](legal-mapping.md) | 法条条文 ↔ Lean 4 定理全量双向映射索引（专题增量请写入 [`docs/mapping/`](mapping/README.md) 分片目录） |
| [`docs/amendment-proposals.md`](amendment-proposals.md) | 候选修法补丁与 2026 年《企业破产法》二审稿事前压力测试对照 |
| [`docs/interpretation-crosscheck.md`](interpretation-crosscheck.md) | 配套司法解释与登记发现的双向复核清单 |
| [`docs/rule-pairs.md`](rule-pairs.md) | 跨法条逻辑冲突与 Z3 + Lean 自动反例见证记录 |
| [`docs/audit-log.md`](audit-log.md) | 历次独立交叉审查与收敛归档日志 |

## 五、分片映射目录与部门法专题笔记索引

> **归档规范**：专题 PR 的法条与定理映射统一写入 [`docs/mapping/<dept>/`](mapping/README.md)（及 [`docs/en/mapping/<dept>/`](en/mapping/README.md)）；**所有独立的部门法单题研究笔记统一归档在 `docs/topics/<dept>/`**（及 `docs/en/topics/<dept>/`），保持 `docs/` 根目录整洁清晰。

- **司法解释与商事综合专题（根目录主索引）**：[`civil-judicial-interpretations.md`](civil-judicial-interpretations.md)、[`labor-judicial-interpretations.md`](labor-judicial-interpretations.md)、[`commercial-rules.md`](commercial-rules.md)
- **宪法与立法法（v0.2.0 已归档固定路径）**：[`legislation-law.md`](legislation-law.md)（2023 年《立法法》120 条逐条索引）、[`legislation-foundations.md`](legislation-foundations.md)、[`legislation-npc.md`](legislation-npc.md)、[`legislation-local.md`](legislation-local.md)、[`legislation-review.md`](legislation-review.md)
- **民法商法专题（`docs/topics/civil-commercial/`）**：[`company-audit-committee.md`](topics/civil-commercial/company-audit-committee.md)、[`continuation-loan.md`](topics/civil-commercial/continuation-loan.md)、[`death-insurance-consent.md`](topics/civil-commercial/death-insurance-consent.md)、[`protection-order.md`](topics/civil-commercial/protection-order.md)、[`submandate.md`](topics/civil-commercial/submandate.md)
- **经济法与财税专题（`docs/topics/economic/`）**：[`tax-recovery.md`](topics/economic/tax-recovery.md)、[`small-low-profit-cit.md`](topics/economic/small-low-profit-cit.md)、[`domestic-annual-tax-base.md`](topics/economic/domestic-annual-tax-base.md)、[`domestic-annual-final-tax.md`](topics/economic/domestic-annual-final-tax.md)、[`domestic-annual-settlement.md`](topics/economic/domestic-annual-settlement.md)、[`domestic-annual-tax-acceptance.md`](topics/economic/domestic-annual-tax-acceptance.md)、[`domestic-annual-tax-rows.md`](topics/economic/domestic-annual-tax-rows.md)、[`five-year-loss-carryforward.md`](topics/economic/five-year-loss-carryforward.md)、[`nonresident-equity-installments.md`](topics/economic/nonresident-equity-installments.md)、[`advertising-carryforward.md`](topics/economic/advertising-carryforward.md)、[`business-entertainment-adjustment.md`](topics/economic/business-entertainment-adjustment.md)、[`production-machine-depreciation.md`](topics/economic/production-machine-depreciation.md)、[`public-benefit-donation.md`](topics/economic/public-benefit-donation.md)、[`wage-and-welfare-adjustment.md`](topics/economic/wage-and-welfare-adjustment.md)、[`vat-rate-edges.md`](topics/economic/vat-rate-edges.md)、[`vat-domestic-output.md`](topics/economic/vat-domestic-output.md)、[`vat-current-settlement.md`](topics/economic/vat-current-settlement.md)、[`vat-additional-credit.md`](topics/economic/vat-additional-credit.md)、[`vat-credit-transition.md`](topics/economic/vat-credit-transition.md)、[`vat-credit-carryforward.md`](topics/economic/vat-credit-carryforward.md)
- **刑法专题（`docs/topics/criminal/`）**：[`criminal-fine.md`](topics/criminal/criminal-fine.md)、[`criminal-recidivism.md`](topics/criminal/criminal-recidivism.md)
- **诉讼程序法专题（`docs/topics/procedural/`）**：[`admin-appeal-hearing.md`](topics/procedural/admin-appeal-hearing.md)、[`civil-appeal-panel.md`](topics/procedural/civil-appeal-panel.md)、[`civil-income-execution.md`](topics/procedural/civil-income-execution.md)
