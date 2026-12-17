# 法条中的关系写反了，为什么 Lean 证明仍可能通过？

Lean 只检查给定定义下的命题。首轮法律规则变异测试仅限两个模块副本中人为注入的三个样本。作者报告原证明检出 0/3，补充断言检出 3/3。由此无法推算全仓错误率。

## 证明可能漏掉什么？

以自治机关的职权为例。证明可以核对行使职权需要哪些依据，却没有核对条件满足后对应哪个动作。即使把行使自治权和贯彻执行法律、政策的动作标签互换，原命题仍可能成立。

变异测试在隔离副本里故意改错一处，再看已有检查能否拒绝它。原样和语义等价的改写也要跑，才能看出新增检查是否误拒正确表达。

## 首轮究竟改了哪三处？

[首轮实验记录](https://github.com/lean-cn-law/lean-cn-law/issues/2252#issuecomment-7736075726)以[《宪法》2018 年修正文本](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_175349a7be7e4765a8bbe77b6d161232.html)第 1 条第 1 款和第 115 条为对照。表中的行号指向临时加入断言后的副本。每行只计一次人为注入。

| 样本 | 保留原文，只改模型 | 原证明 | 补充断言首次拒绝处 |
| --- | --- | --- | --- |
| A · WrongSubject | 把领导关系修饰的国家换成另一个组织 | 通过 | 第 232 行，修饰对象不符 |
| A · WrongCoordinate | 把并列右项的基础属性换成另一项性质 | 通过 | 第 234 行，并列右项不符 |
| B · WrongAction | 互换行使自治权和当地执行的动作 | 通过 | 第 138 行，分支动作不符 |

例如，下面的临时断言明确要求前两支对应行使职权，第三支对应贯彻执行。交换后两支动作就会失败。三个失败都是对注入错误的检出，不能据此认定原模型有三处错误。

```lean
example : functionActions.expected .ordinaryLocalPowers = [.exerciseAuthority] ∧
    functionActions.expected .statutoryAutonomy = [.exerciseAuthority] ∧
    functionActions.expected .localImplementation = [.implement] := by decide
```

## 如何复现？

1. 在可信仓库中取得两个固定提交。对照 [A · StateOrgans.lean](https://github.com/lean-cn-law/lean-cn-law/blob/591eae8afd59029d085d9ee37f1c4b4937f2f6ff/CnLaw/Semantics/Constitution/GeneralPrinciples/StateOrgans.lean#L195-L225) 和 [B · AutonomousPowers.lean](https://github.com/lean-cn-law/lean-cn-law/blob/a83ddadbe5418735a3fd7fd201bff6bd0ce4d3e6/CnLaw/Semantics/Constitution/StateInstitutions/LocalOrgans/AutonomousPowers.lean#L45-L54)，不要把后续版本的结果计入这三个样本。
2. 从[脚本与诊断日志](https://github.com/lean-cn-law/lean-cn-law/issues/2252#issuecomment-7736077034)的 A/B 部分核对并保存 `prep.py` 和 `run.py` 到同一空目录。从仓库根目录用脚本的绝对路径运行下列命令，把 `<scripts>` 换成脚本所在目录，`<Lean-bin>` 换成 Lean 4.36.0 的可执行文件目录。原脚本使用 Python 3.12 和 Windows。在 macOS 或 Linux 上移除脚本中 `lake.exe` 和 `lean.exe` 的扩展名。
3. 逐个读日志。原样、等价改写及未加断言的错误改写都应通过。只有三个 `Wrong…Guard` 文件应在上表的断言处失败。构建失败或导入错误不能算作检出。

```sh
git fetch origin 591eae8afd59029d085d9ee37f1c4b4937f2f6ff a83ddadbe5418735a3fd7fd201bff6bd0ce4d3e6
python -B -X utf8 "<scripts>/prep.py"
python -B -X utf8 "<scripts>/run.py" "<Lean-bin>" A B
```

## 怎样报告不同的结果？

请在[法律规则变异测试讨论](https://github.com/lean-cn-law/lean-cn-law/issues/2252)附上提交号、Lean 版本、改动、首条拒绝错误的断言和可复查输出。保留正确样本的结果。[LeanLawBench](https://github.com/lean-cn-law/lean-cn-law/issues/2000)仍在讨论评测设计，这三例是公开的开发样本。

- **法源核对（2026-12-16）**　限于 2018 年 3 月 11 日修正的上述两条。版本变更后按[依赖追踪讨论](https://github.com/lean-cn-law/lean-cn-law/issues/2147)分开复查引文、预期关系与相关证明。
- **证明核验**　2026-12-15 作者报告首轮结果。2026-12-16 用 Lean 4.36.0 在 macOS 隔离副本中重放，三处拒绝位置与日志一致。
- **人工复核（2026-12-16）**　断言与法条的对应关系及复现说明仍待法学和 Lean 贡献者独立核对。
