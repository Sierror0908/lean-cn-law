# 作者怎样确认 PR 已经送审

首次提交、修订后再送审、接续自己的草稿，都以 GitHub 回读的状态为准。

**分层送审检查点**（详见[提交前复审指引](../../../docs/review/pre-submit-review.md)）：常规单专题法条建模、映射、缺陷修复或普通文档 PR，在本地通过与 CI 同源的 `python3 scripts/preflight_pr.py --base <base>` 即可直接送审；**命中高影响基建（工作流、门禁脚本、目录架构、`CnLaw/Kernel/`、`.agents/skills/`）、跨多部法律重构或重大治理变更时**，在首次创建 Ready PR、把 Draft 转为 Ready 或推回实质性修订请求复审前，须核对独立复审记录。协作中仍可创建或更新 Draft。

- 适用强制复审的高影响 PR 若缺失记录或与实际差异指纹不符，先补齐或更新复审记录。
- 沿用目标分支的[证明义务与阻塞项的完成条件](../lean-cn-law-pr-review/protocol.md#证明义务与阻塞项的完成条件)。确认违反既定要求时，修订后默认做一轮定向复核。复审后仍有分歧时保留证据交由社区判断，范围外的增强建议不阻塞送审。送审前复审不能替代合入前的社区独立审查。

1. **确定交付目标**。作者已授权送审、内容已完成、通过[提交前与提交后核验](../lean-cn-law-formalize/SKILL.md)并满足上述复审要求时，首次送审直接创建 Ready PR。工具默认创建草稿时，在同一轮完成转换。远端 CI 排队和等待社区独立审查都可以在 Ready 状态下继续。
2. **核对原 PR**。已有 PR 就沿用。设 `pr` 为原编号，确认当前账号是作者（或属于满足[维护者 6 小时接力代修规范](maintainer-finish.md)的接力维护者），目标分支、来源仓库和分支均匹配，`state` 为 `OPEN`，`headRefOid` 等于本轮已核验的完整提交哈希。检查正文、最新评论和状态变化，尊重作者明确声明保留（如负控测试、开发中勿接管）或 6 小时内活跃的草稿。同一账号下的其他任务也要核实委托。
3. **只转换符合条件的草稿**。满足上述条件且 `isDraft=true` 时执行 `gh pr ready "$pr" -R "$repo"`，随即重查。已经 Ready 的只核对。提交变化则重新核验，已关或已合入则停止。

```sh
repo=lean-cn-law/lean-cn-law
gh api user --jq .login
gh pr view "$pr" -R "$repo" --json url,author,state,isDraft,baseRefName,headRepositoryOwner,headRepository,headRefName,headRefOid
```

只有回读确认同一提交仍开放且 `isDraft=false`，才向作者报告「已送审」，附链接、提交哈希和检查状态。合入另按[独立审查流程](../lean-cn-law-pr-review/SKILL.md)办理。

若先前约定由维护者确认，收到可以送审的答复后，按原委托回到第 2 步。作者明确要求保留、专作负控、存在明确前置依赖或 6 小时内仍在活跃开发的草稿，一律保留 Draft，写清原因和恢复送审的条件。授权不足或转换失败时，如实说明当前状态和缺口。遇到他人未声明保留且静默超过 6 小时的草稿，按[维护者 6 小时接力代修规范](maintainer-finish.md)补齐核验后再转为 Ready 并交未参与代修的独立审查者复核。
