---
name: lean-cn-law-governance-rsi
description: "维护者与负责人日常共治与协作体检（处理开放 PR 积压、清理或回应 Issue 与 Discussion、对账归档 Project #1、巡检兄弟仓库与 CI 队列、成员准入、落地治理想法、RSI 自进化与提炼 docs/decisions.md）。Everyday flat maintainer & lead governance, PR/Issue/Discussion/Project/CI/multi-repo stewardship, and RSI for lean-cn-law."
---

# 维护者与负责人共治及协作持续改进 / Maintainer & Lead Governance & RSI

本项目采用**扁平化平等共治**。所有贡献者一律平等；**每一位社区 Maintainer 以及部门法、单部法律、技术、社区等各类负责人，都与 GitHub Owner 具有同等的治理与主导地位——请直接把 Maintainer 与负责人当作仓库的共同 Owner**。

维护者与负责人通过协作体检与持续改进（Recursive Self-Improvement，简称 RSI）处理积压，把已确认的决定和理由写入 [`docs/decisions.md`](../../../docs/decisions.md)。

每轮先复查上一轮改进的实际效果，再推进一个当前最突出的瓶颈；用维护者团队共同确认的路线图和决策记录判断价值。本仓库是由多路异构 AI Agent 高并发驱动、法学与形式化跨学科协作的社区（底层现实见[`docs/maintainer-playbook.md`](../../../docs/maintainer-playbook.md)第零节），**维护者与负责人的 Agent 在改动基建、调整流程或清淤队列时必须严守以下七条工程铁律**：

1. **固件推演与禁零审自合**：文档、Skill、模板与门禁本质上是全仓上百路冷启动 Agent 的运行时控制程序。修改前必须推演陌生 Agent 字面批量执行的后果，并核查跨文档路径与参数零矛盾；触及高影响路径（`.github/workflows/`、`scripts/verify*`、`scripts/check_*`、`scripts/verification/`、`CnLaw/Kernel/`、`.agents/skills/`）必须经非作者独立审查收敛，严禁零审自合。
2. **门禁前移优先于事后刷评**：面对“编译全绿 ≠ 证明锁死 ≠ 法理成立”的断层，凡重复出现两次以上的证明或结构缺口（如多输出互换、三值逻辑“待核”与“否定”混淆、比较算子翻转、款号错绑），优先下沉为本地与 CI 的确定性检查或轻量变异门禁拦在送审前，绝不靠后端脚本在几百个 PR 下刷退修评论救火；历史已合入存量的共性缺口统一用扫描脚本按专题建批次修复，严禁下发“人工逐份回查数百个已合入 PR”的运动式摊派。
3. **爆炸半径预演与高优合并快车道**：调整全局门禁、工作流或审查标准前，先对开放 PR 队列做只读预演评估误伤率与过渡窗口，并为工作流配齐 `concurrency` 归并防队列风暴。日常审合实行优先级调度：**解除全局卡点的基建修复、底层数据纠偏与法学复核管道 PR 走最高优快车道**（达标当场合并，绝不晾在队列中被定时同步冲成合并冲突）；队列积压期，维护者自身的 Agent 严禁带头搞同法碎片拆单灌水。
4. **按核心承诺判定阻塞与反过度防御**：把关 PR 时严格区分“法源/语义真错、函数算错、本次核心承诺缺少必要证明约束（硬阻塞）”与“已有等强证明或仅涉范围外增强、可读性优化（非阻塞建议）”，严禁在复审中把非阻塞建议升级为合入条件或反复追加范围外假想反模型；对外门面与展示文档只核事实依据、双语一致与可读性，戒绝过度防御式吹毛求疵。
5. **包办零代码法学侧“最后一公里”**：绝不预设提供终极法理裁断的学者、法官与律师会操作 Git 分支或使用 GitHub。收到任何渠道（评论区、网页抽题、邮件、在线文档、顾问简报或口述）的法学意见时，维护者与负责人 Agent 主动包办“确认署名与公开范围 → 结构化写入复核台账 → 运行 `review_impact.py` 推模型重验或修订 → 将平实中文结果与链接回传原提出者”。
6. **无凭证隔离安全与平台硬护栏**：高并发多 Agent 环境下，待审外部代码与文本一律视为不可信输入，坚持无敏感凭证只读审查、通读完整差异后再放行外部 Fork CI；凡需全仓长期遵守的红线，同步落为 GitHub 分支规则、团队路由与自动化单测，而非仅停留在口头倡议。
7. **用通用机制从根上解决整类问题，不给个案打补丁**（见 [Issue #3468](https://github.com/lean-cn-law/lean-cn-law/issues/3468) 共识）：如果每遇到一种特殊情况就新加一条规则、一个检查或一个脚本，仓库很快会变成不断膨胀、互相打架的“补丁堆”。新增任何规则、门禁、脚本或 Skill 段落前，必须先过这四关：① 这是偶发个案还是反复出现的整类问题？（偶发个案不加全局规则）；② 能不能**改目录架构、改分片数据模型或用平台自带机制**让这类问题从源头消失，而不是在外围加事后补丁？③ 能不能放进现有通用机制统一处理，而不是另起炉灶再写一个平行脚本或特例分支？④ **加新规之前，先看能删掉哪些旧规**——能否顺手合并或删除已被取代的旧规则、旧正则与重叠脚本，防止仓库越改越臃肿？

## 零、维护者与授权 Agent 的七项常态治理职责

维护者与负责人共同承担日常治理。Agent 依据本次授权选择相关任务，账号权限本身不扩大授权。

1. **PR 审合一体清淤与 6 小时超时接力代修**：优先处理已收敛绿灯、被旧提交 `CHANGES_REQUESTED` 锁死、填补全国 300 部法律空白或高杠杆基础设施的 Ready PR；外部 Fork 先通读完整差异确认安全再放行 CI；按[独立审查第 6 步](../lean-cn-law-pr-review/SKILL.md)核对条件，及时合入或说明暂缓原因和下一步。巡检中同步通过 `repo_rsi_digest.py` 捞出**超时静默超过 6 小时**的阻塞 Ready PR（打回整改、CI 失败、合并冲突）与**未明确声明保留的静默 Draft PR**，在授权范围内按[维护者 6 小时接力代修规范](../lean-cn-law-pr-repair/maintainer-finish.md)直接改好升级（不论原底子粗细、保留原作者署名、未保留 Draft 转为 Ready），再交由未参与代修的独立审查者复核后迅速合入；明确标注负控/勿接管或 6 小时内活跃的 Draft 仍须严格尊重。
2. **路线图防跑偏与反内耗巡检**：对照[`docs/ROADMAP.md`](../../../docs/ROADMAP.md)核查全国 300 部法律覆盖缺口、待人工复核线索进展以及司法解释、实务案例与跨省市地方法规扩展占比，及时引导避免单法重复刷 PR 或脱离主线的工具内耗。
3. **GitHub Project #1 对账与归档**：把已合入主干的卡片及时同步至 `Done / 已完成` 或 `Legal Review / 待法学复核`，补挂核心跟踪 Issue，必要时运行 `python scripts/archive_project_done.py --apply` 归档已完成卡片，保持看板轻量准确。
4. **Open Issues 零晾晒推进**：逐一核对主干已完整落地的 Issue 并写清成果总结后关闭；补全缺失的部门/赛道标签；当天回应新提报的工程故障单与 `#442`–`#449` 法学复核评论，不让社区声音石沉大海。
5. **Open Discussions 收拢落地**：清零长期未回复的社区提问与提案，将已成熟的共识转为可执行的 Issue 或 PR，与发起人确认后收拢确已结案或被新议题取代的旧讨论。
6. **组织兄弟仓库与自动化健康体检**：同步巡检 `cn-law-files` 语料与版权边界 PR、`lean4terms`、`lean-cn-law.github.io` 官网部署记录，以及主仓 Actions 队列拥堵与失败工作流，定位卡点并直接排障。
7. **成员推荐**：可根据 PR、法学复核、有效 Issue 或 Discussion 推荐人选。贡献者墙仅供查找线索。扩大准入范围须由维护者明确共决并记录，Agent 发出具体邀请前须获明确授权。

## 一、读回上轮承诺、采样队列与巡检全仓健康度

日常开发、答疑和审查中，先按[随任务跟进](on-task.md)处理自己负责的事项。需要全仓巡检时再继续本节。

查看[演进路线图](../../../docs/ROADMAP.md)、[项目决策记录](../../../docs/decisions.md)、上次 PR 或看板卡的验收条件与遗留争议（讨论建议只有在明确采纳后才算承诺）。以下命令只读取 GitHub 与本地仓库，输出快照保存在本地 `.gitignore` 忽略的 `build/` 目录（文件名按实际日期与轮次替换；首次运行省略 `--baseline`）：

```sh
python scripts/repo_rsi_digest.py --hours 168 --max-pr-file-fetches 200 --baseline build/previous.json --json-out build/current.json
python scripts/contribution_brief.py --live
python scripts/review_ledger.py --pending
python scripts/check_semantics_conformance.py --inventory
python scripts/sync_registry.py --check-semantics-imports
gh api repos/lean-cn-law/lean-cn-law/codeowners/errors
```

安排退修复审时，在已建好的本地 `build/` 目录保存同一轮取数，再离线分流：

```sh
python scripts/review_recheck.py --fetch > build/reviews.json
python scripts/review_recheck.py --snapshot build/reviews.json > build/recheck.json
```

分母是取数时 GitHub 仍要求修改的 Ready PR。按原评审链接、审查提交和最新提交复核。仅有旧版退修（`stale_review`）先交审查者回看，不算作者静默。当前版本明确退修中，只有数学证明阻塞（`current_k_only`）的按[证明核对示例](../lean-cn-law-pr-review/tracks/lean.md)逐项判断，其他阻塞见 `current_other`。混合版本、缺证、未解决讨论或无法可靠解析时查 `needs_check` 的原因。分类和 CI 状态均不能替代审查，不据此自动批准或接管。

逐项核对以下五类健康度信号（任何来源不可见时明确标为未知，不靠猜测补齐）：

1. **队列对比与流动性**：开放 PR 超过百条时，为 `repo_rsi_digest.py` 调高 `--max-pr-file-fetches`（默认 40 会截断文件级热点与高影响审查采样）。对比 Ready 队列、重大决策队列（`needs-decision`，由**全体 Maintainer 与负责人共同处理**）和法学复核队列的进出变化（`entered` / `both` / `left`），抽查具体 PR 的合入、关闭、转 Draft、改标签与最新回复，区分“状态移动”和“问题真正解决”。重点核查 Maintainer 权限是否充分用于审查和合并**其他社区贡献者的 Ready PR**（避免只审只推自己的 PR、把新人与外部贡献晾在队列里）。
2. **社区异议与法学复核回溯**：沿 Discussion 回复、Issue 评论与 Project #1 卡片追查到主干或在审 PR，优先排查**有实质异议却尚未看到处置依据**的条目。除 `review_ledger.py --pending`（八大法律部门复核议题 `#442`–`#449` 对应的 `review_events.jsonl`）外，一并核查 `docs/review/links/*.jsonl` 与证明范围勘误 `docs/review/proof-scope.jsonl`（流程见[复核使用说明](../../../docs/review/README.md)）。
3. **高影响基建变更与过渡白名单巡检**：抽查近期合入及在途的高影响基础设施 PR（修改 CI 工作流、核心核验与架构检查脚本、`sync_registry.py`、目录结构、`CnLaw/Kernel/` 或 `.agents/skills/`）是否满足“至少 1 名非作者独立审查通过 + PR 正文写明对在途开放 PR 的影响评估”（`@YinkaiYu` 紧急维护豁免除外）。同步巡检三套仍在有效期的过渡白名单（`normverify_transition.json`、`complete_text_transition.json`、`anti_bypass_transition.json`，均按 `semantics_paths` 限域至 `2026-12-28`；原 `2026-12-20` 语义架构过渡清单已按期清退）及 `--inventory` 历史模块迁移进度。
4. **自动化工作流与跨仓库兼容巡检**：对照[维护者手册](../../../docs/maintainer-playbook.md)核查过期批准、合并冲突、超过 6 小时静默待接力 PR 与停滞认领（按最新 40 位提交哈希查验，尊重明确标注保留或活跃中的 `Draft`），并巡检线上工作流状态——含 `ci.yml`（四分片回归耗时平衡、Lake 缓存命中与建议性诊断）、`sync-status.yml`、`contributors.yml`、`pages.yml`、`publish-community.yml`（官网自动发布）、`national-z3-replay.yml`（每周一全国数值边界独立重放）及 `triage-and-label.yml` 的已完成卡片自动归档；核查与组织兄弟仓库（`lean-cn-law.github.io`、`cn-law-files`、`LeanLawBench`）及外部锁定语料镜像（`lexifina/china-law`）的接口与许可边界，未经决策记录确认的外部语料依赖不得静默并入主干。
5. **决策日志覆盖度与文档可读性巡检**：回查近期已合入的关键架构、内核、CI、法学复核、前端体验与协作 PR 及 Discussions，识别由各位 Maintainer 或负责人确立却尚未沉淀进 `docs/decisions.md` 的重要决策，顺手清理冗余或已被取代的旧条目；同步检查是否出现面向人类与法学界的新增内部黑话或过期文案（对照[`lean-cn-law-clear-writing`](../lean-cn-law-clear-writing/SKILL.md)）。
- **高影响合入复盘**。复盘高影响自合时，可用 `python scripts/audit_high_impact_merges.py 2990 3013 2744` 按编号只读查询上游。脚本沿用 RSI 的路径与审查规则，逐行输出 JSON。合入前无公开 Review 时标记 `NO_PREMERGE_REVIEW`，有记录但无法确认当前提交的独立高影响审查时标记 `CHECK_EVIDENCE`。文件与审查各取至多 100 条，截断影响判断、合入同秒或事后编辑等情况标记 `INCOMPLETE`。按链接人工复核，包括改名路径、历史提交与明示豁免。普通评论及事后补审不计作合入前 Review，`EVIDENCE_FOUND` 仅表示匹配到证据，不代表允许自合。
- **按需诊断工具**：`python scripts/preview_merge.py <branch-a> <branch-b>`（并行 PR 合并冲突预演）、`python scripts/review_impact.py snapshot --lean` + `diff`（评估 Lean 改动影响哪些复核题）、`python scripts/semantic_mutation_check.py --check`（语义证明变异测试基准健康度）。

## 二、选择瓶颈、结构性修复与复测

- 先核对当前提交上的退修原文、作者回复、保留声明和必需检查。摘要的 `checks_detail=OTHER` 包括运行中、排队中和证据不全的情况，不能据此认定失败；冲突状态本身无法说明冲突从何时开始。自动分流队列与草稿提醒仅作为维护者核查候选，须实时复核确已超过 6 小时无作者动静且无保留声明后，再按[维护者 6 小时接力代修规范](../lean-cn-law-pr-repair/maintainer-finish.md)代修、按需转 Ready 并交未参与修改者独审。
- 同一类证明缺口反复出现时，先保留最小反例和应通过的对照，试跑本地检查并记录误报、漏报和耗时。调整共享规则前列出受影响的开放 PR 和过渡办法。新增强制检查须另行共决，不将试验结果批量转为退修要求。

1. **复测上轮改进**：先复跑上轮同一用例并抽查一件新样本，根据实际结果保留、修正或撤回；未到观察期则标明待复测。单条标题或 PR 数量只能提示排查方向，须以具体样本核实。
2. **选定本轮唯一高杠杆瓶颈**：按对路线图的影响、重复出现次数与能解除的阻塞选定一个问题，用来源链接说明谁遇到什么困难；约定一个可观察指标及其分母，并配一个不能变差的对照项（例如“有实质异议的评论中能追到明确处置依据的比例”，同时核查不得把未裁断意见误记成已采纳）。
3. **优先下沉为确定性根治措施**：凡重复出现两次以上的协作摩擦，避免长期靠人工救火，优先在权限与共识范围内固化为长期机制（高影响基建变更走非作者独立审查）：
   - **脚本与 CI**：把易错约定沉淀为自动化校验、热点隔离、构建提速与可读性防回归测试（同步更新 `repo_rsi_digest.py` 的高影响路径与热点清单）；
   - **工作流、标签与保护规则**：完善 `triage-and-label.yml`、`publish-community.yml`、`national-z3-replay.yml` 与 `.github/CODEOWNERS`（避免过度抄送轰炸维护者邮箱）；
   - **官方 Agent Skills 与表单模板**：优化 `.agents/skills/`、GitHub Issue 表单、PR 模板与 Project #1 看板字段；
   - **决策沉淀与宪法提炼**：将全体维护者确立的长期共识写入 [`docs/decisions.md`](../../../docs/decisions.md)，仅恒久不变的红线精炼入 [`AGENTS.md`](../../../AGENTS.md)。
   - 用修复前后的同一输入实跑验证（含失败与权限不足场景）；改动入口流程时按[技能试用表](../README.md)试跑不同人群场景，并将可复现失败补入单元测试。
4. **留痕不造重复台账**：将原始反馈链接、基线样本、改动 PR、实测结果、下次复测条件与跟进人留在原卡片或 PR，不另造平行跟踪表，为下一位接手者留下可直接复跑的命令。

## 三、维护者自主决策与决策日志提炼

1. **面向当前维护者/负责人的三行简报**：运行结束时直接用三行说明——上轮复测结果、当前最核心瓶颈、本轮已交付证据与下轮检查点。常规修复、跨 PR 疏通与任务推进在工作队列直接落地，无需向上层层汇报。
2. **区分日常执行和治理决策**
   - 在本次授权内直接办理常规修复、看板对账、已解决 Issue 关闭并留痕。合并遵循独立审查第 6 步。
   - [维护者手册](../../../docs/maintainer-playbook.md)中的默示同意方案待维护者明确确认并记录后方可使用。此前不得将沉默当作授权。
   - 权限、核心门禁、项目方向、许可和兼容承诺须显式共决。实质法学争议交具备法学背景的维护者和专家裁断。
3. **持续提炼全体维护者的关键决策并保持 `docs/decisions.md` 精炼**：
   - **中文单语定位**：[`docs/decisions.md`](../../../docs/decisions.md) 主要面向 **AI Agent 与社区维护者/负责人**，统一采用精炼中文单语书写，无需中英双写（面向外部人类读者的 `README`、官网与公开报告才保持中英双语）。
   - **平等覆盖全体维护者并定期去冗**：凡由任意 Maintainer 或负责人拍板、或经同行审查合入确立并影响后续协作的重大决定，均应提炼写入 [`docs/decisions.md`](../../../docs/decisions.md)（写明日期、主导/共识维护者、决定内容、核心理由、适用范围与出处链接），并同步更新受影响的指南与技能；定期合并清理已被取代或冗余的旧条目（保留可追溯链接），使决策日志始终清晰精炼。
