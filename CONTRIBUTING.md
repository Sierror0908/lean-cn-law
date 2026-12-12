# 参与贡献指南（Contributing to LEAN-CHINA-LAW）

欢迎法学研究者、立法工作者、法官、律师、财税与人力从业者、Lean 4 / 软件工程师，以及关注公共法学的读者共同参与 LEAN-CHINA-LAW 的建设。本项目由开源社区**平等共建**。提交 Commit、发起 Pull Request 或 Issue、在 Issue 或 PR 下参与讨论、在代码行上留下审查意见的贡献者，都会按账号字母顺序列入中英 [`README`](README.md) 与在线门户页脚的贡献者墙。

---

选题前先看[项目状态](docs/STATUS.md)中的在审工作，再从[路线图](docs/ROADMAP.md)认领尚待完成的条款。

## 方式一：通过网页提交线索与法学复核（无需编程）

1. **提交疑似法律逻辑漏洞或算例冲突线索**
   - 直接打开 [法律漏洞 / 冲突线索模板](https://github.com/lean-cn-law/lean-cn-law/issues/new?template=legal-loophole.md) 提交一条反馈；
   - 只需用自然语言写清：**相关法条原文 + 触发场景（具体工资金额、工龄、顺位或亲属关系）+ 实务影响 + 您的修改建议**；
   - 如果事例来源于真实案件，请务必做好姓名、公司名、案号等个人隐私与涉密信息脱敏。
2. **对现有结论做“法条忠实性”对抗复核**
   - 审阅 [`docs/findings-for-public.md`](docs/findings-for-public.md) 与 [`docs/amendment-proposals.md`](docs/amendment-proposals.md)；
   - 使用 [法条核对与法学复核模板](https://github.com/lean-cn-law/lean-cn-law/issues/new?template=legal-review.md) 指出：哪些情形已被最新司法解释解决、哪些属于立法有意留白、以及修法草案是否符合我国立法技术规范。
3. **提名下一批需要“数学体检”的中国法律法规**
   - 使用 [新增法规建议模板](https://github.com/lean-cn-law/lean-cn-law/issues/new?template=new-statute.md)，推荐社会关注度高或计算/顺位复杂的法规（如《公司法》《社会保险法》《刑法》总则等）。

---

## 方式二：借助 AI 助手参与共建

直接复制下方提示词发给您的 AI 助手（如千问办公、Workbuddy、豆包、DeepSeek、Claude Code、Codex 或 Cursor）即可；如果您已有想补充的具体法条或想法，直接附在后面就行：

```text
请帮我参与开源项目 https://github.com/lean-cn-law/lean-cn-law 的共建。请先拉取仓库并阅读 AGENTS.md、docs/STATUS.md 和 docs/ROADMAP.md，避开已在审的工作，结合路线图主动为我挑一个高价值、可落地的增量贡献方向（例如补齐一部新法规的形式化验证、排查某条法条的边界逻辑，或复核已有发现），向我简单确认后按仓库规范完成修改、跑通全部核验并帮我提交 PR（注意不要在开发 PR 中混写图文公众报告）。
```

---

## 方式三：直接开发与 Pull Request 规范（面向 Lean 4 / Python 贡献者）

为了适应社区并行共建并在规模扩大时保持零 `sorry` 与归档严谨性，提交 PR 时请遵循以下约定：

1. **聚焦范围、与公众报告分离**
   - **一个 PR 只聚焦一个明确目标**（例如推进第三阶段 M3.1–M3.4 批量编译/扫描基建、为一个特定条款编写 Lean 4 深度边界模型、开展司法解释/案例反演复核，或改进测试与文档）。
   - **不要在开发 PR 中混入图文公众报告**（`site/public/`）；通俗图文长文请另开专门 PR 或 Issue 协同完成。
   - 第三阶段的研究发现、修法建议和法条映射分别更新到 `docs/findings-for-public.md`、`docs/amendment-proposals.md`、`docs/legal-mapping.md` 及英文版的 `<!-- phase:v0.3 -->` 分区。第一、二期研究报告以 `v0.2.0` 标签中的文件为归档基准。
2. **法条忠实度与形式化质量要求**
   - **逐字核对原文**：所有新增或修订条文引用必须以 `corpus/*.md` 与国家官方数据库原文为准，禁止编造或删改。
   - 提交新发现时，写明核对过的生效司法解释、实施条例或细则及对应条款，说明它们已解决、部分回应或尚未回应哪个具体场景。未查到适用条款时，注明检索来源与日期。
   - **精确算术表达**：金额统一使用整数“分”（`Nat`），比例/继承份额采用正分母有理数，杜绝浮点近似。
   - **防御性校验与全称定理**：对外公开的函数（尤其是返回 `Option` 的规则判定）应拦截非法输入（如混入不应属于该表决组的担保债权人、零债权条目等），并为 `none` 分支与零值/一分钱边界补充全称量化定理（避免空真与遗漏分支）。
   - **纯内核零妥协**：严禁出现 `sorry`、`admit`、`native_decide`、自定义 `axiom` 或全局 `set_option maxRecDepth`；所有新增公开定理必须逐一登记到 `CnLaw/AxiomAudit.lean`。
3. **自动生成与本地核验（Windows 请保持 LF 换行）**
   - GitHub Actions 会依次重新生成 Lean 骨架、报表和双语站点。若 CI 提示生成文件未同步，从该次运行的摘要下载 `generated-files-patch`，解压后在 PR 分支的仓库根目录用 `git apply` 应用 `generated-files.patch`，再提交生成的变更。若补丁无法应用，先同步 `main`，再下载新一轮 CI 生成的补丁。
   - `CnLaw/Generated/`、`reports/`、`results/` 与自动生成的 HTML 页面只通过生成脚本更新。
   - 确保已安装与 [`lean-toolchain`](lean-toolchain) 一致的 Lean `v4.36.0` 与 Python 3.10+。
   - 使用 `python scripts/sync_registry.py --sync-imports` 更新模块注册。专题 PR 保留全仓统计块，交由定时快照流程统一刷新。
   - 在提交审查或由 `Draft` 转为 `Ready for review` 前，请在本地依次跑通：
     ```sh
     python scripts/build_skeleton.py --check
     python scripts/sync_registry.py --check-topic
     python scripts/build_site.py --check
     python scripts/sync_contributors.py --check
     python scripts/verify.py
     ```
   - 判例回放放在 `scripts/judgments/` 目录直属的 `.lean` 文件中，注明裁判来源和要核对的争点。每个脚本提供 `main : IO UInt32`，以非零退出码表示核对失败。回放可用匿名 `example` 或私有定理；可复用的公开定理放在 `CnLaw/` 并登记到公理审计。统一核验在完成公理审计后按文件名运行回放，报告首个失败文件并停止。单独复测时，在仓库根目录执行 `lake build`，再执行 `lake env lean --run scripts/judgments/<文件名>.lean`。
4. **PR 审查流程与文档体系**
   - 先在关联 issue 写下认领范围和验收例。PR 就绪后，由一名独立审查者覆盖法条、形式化与工程、立法技术与双语表达三个维度，作者按反馈修订；维护者完整审阅外部 Fork 的差异后核准 CI。
   - 项目最高准则见 [`AGENTS.md`](AGENTS.md)；完整目录架构、单部法规 5 步指南与第三阶段批量流水线规范见 [`docs/developer-guide.md`](docs/developer-guide.md)；维护者审查规范见 [`docs/maintainer-playbook.md`](docs/maintainer-playbook.md)；阶段状态与决策记录见 [`docs/STATUS.md`](docs/STATUS.md) 与 [`docs/decisions.md`](docs/decisions.md)；PR 清单见 [`.github/PULL_REQUEST_TEMPLATE.md`](.github/PULL_REQUEST_TEMPLATE.md)。

### 按法律部门构建试点模块

在仓库根目录可单独指定以下 Lake 目标。表中列出各法律部门当前的试点模块。各目标均复用 `CnLaw.Kernel.Basic`，并沿用现有 Lean 导入路径。

| 命令 | 试点模块 |
|---|---|
| `lake build CnLawSocialLaw` | `CnLaw.Generated.LaborContractLaw`（《劳动合同法》） |
| `lake build CnLawCivilCommercialLaw` | `CnLaw.Generated.CivilCodeContracts`（《民法典》合同编） |
| `lake build CnLawCriminalLaw` | `CnLaw.Generated.CriminalLawGeneral`（《刑法》总则） |
| `lake build CnLawEconomicLaw` | `CnLaw.Generated.IncomeTaxLaw`（《个人所得税法》） |

在仓库根目录运行与 CI 相同的独立构建检查。脚本根据当前工作树的源码为四个目标分别创建空构建目录，检查本组试点模块和共用内核的 `.olean` 是否生成，同时确认其余三组的试点模块及其子模块（如合同编分片）均未生成 `.olean`。

```sh
python scripts/check_department_builds.py
```

提交前仍须运行默认的 `lake build`、`lake exe cnlaw-audit` 和上述四项检查。
