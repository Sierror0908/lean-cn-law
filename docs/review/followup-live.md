# 显式双端绑定执行

`run-bindings` 是手动 opt-in 入口。它接受两个完整 Git SHA 和两份独立的
`review_bindings.encode` 原始编译证据，经过可信执行边界验证后，复用既有
`replay-bindings`、`review_binding_followup`、`review_queue` 与 `recompute`。
默认 `plan` / `run` 的纯同步、零构建与一次声明复用优化不变。本入口不改事件、
认领、意见或结论，不接入 Actions，不上传产物。

## 固定前置与运行条件

绑定执行需要与端点一致的官方编译采集器、绑定比较器和
[#2063](https://github.com/lean-cn-law/lean-cn-law/pull/2063) 提供的公开题包与队列协议。
缺队列时仍可在本地准备比较输入，不能生成复查题包。隔离试合的提交与上游 main 要分别记录。
不得替换端点脚本、放松 hash 检查或改写输入 head 来使历史提交通过。

执行要求 Python 3.12、POSIX 或 WSL 内的 Linux Python/Git/Bash、与端点 pin
一致的已安装 Lean 工具链。原生 Windows 在创建子进程前返回
`unsupported_execution_platform`；离线重放和复算仍可在原生 Windows 使用。
工具链目录可以复用受信任的已安装版本；各端 `.lake`、Git 对象副本和输出目录
独立，不引入可写的共享编译缓存。工具链安装耗时须另记，不混入采集耗时。

## 从本地可信事件准备输入

仅处理已独立核实的仓库和提交。采集会运行端点代码，事件文件本身不证明
来源或授权。不要传入未经审查的 PR。用完整历史、已安装的工具链和两个
符合当前协议的提交，在仓库根执行（输出目录须不存在，父目录须可写）：

```sh
# BEFORE、AFTER 为已核实的完整提交 SHA
printf '{"ref":"refs/heads/main","before":"%s","after":"%s"}\n' "$BEFORE" "$AFTER" > ../push.json
python3 scripts/review_binding_auto.py --repo . --event ../push.json --output ../pair --prepare-only
python3 scripts/review_binding_impact.py ../pair/before.json ../pair/after.json
```

`prepared` 仅说明两个端点各自独立采集并通过编解码与材料核对。原始文件仅供
本地比较，未经过公开题包过滤，不上传。未归题变化和未覆盖项仍需复核。
队列前置齐全且两端同协议时，可用另一个新目录直接执行完整路径：

```sh
python3 scripts/review_binding_auto.py --repo . --event ../push.json --output ../review
```

此命令先准备两份证据，再经原 `run-bindings` 实现独立重采两端并复算
（共四次采集）。缺前置、协议不符、执行失败、复算不一致或覆盖不完整均退出 2，
不会自动降级成仅准备。即使执行已核实，也须单独看覆盖状态。相同输入重放可
比对产物键，已有输出不覆盖。题包内按题归并，不提供跨事件投递去重、
通知或人工采纳。两种命令都不改变默认工作流。

## 执行顺序与可信边界

1. 读取 Git 对象，运行原有双端 SHA、历史完整性、工具链与协议预检。
   再核对官方绑定 collector、Discovery/ReviewReadings 及所达 Python 导入闭包。
   两端全部通过后才导入可选绑定协议、读取输入并运行任一端点脚本。
2. 要求两个不同的普通输入文件；同一路径、硬链接、符号链接，以及颠倒的 SHA
   均拒绝。输入 SHA 必须与对应完整 Git SHA 相等，`+local` 不冒充固定提交。
   文件读取一次并冻结，后续只使用该副本；原文件不被修改。
3. 经现有 `prepare_endpoint` 与 worker 分别收集材料、状态和公开题包。
   **筛选影响题之前**检查两端全部可领题包的公开契约、唯一主编号、完整性、
   原 key、材料及状态。无变化区间里的错误或缺失题包也不能变成“零影响”。
4. 在两个独立干净检出中分别调用官方 `review_bindings.collect()`，先核实际 Lean
   版本，再比较输入与采集结果的完整快照、完整声明图和所有绑定行。只对照根名、
   SHA 标签或行数不算通过；外部输入重新封装 checksum 也不能替代采集结果。
5. 确认采集没有改变检出、双侧运行版本一致后，才合并影响和过滤题包。
   同一主编号只输出一次；`binding_dependency` 和 `model_candidate` 保留原含义。
   调用现有离线重放序列化，再用同一 `recompute` 检查整个公开产物。

以上是**已审阅代码的执行边界，不是任意 fork、Lake 配置或 Lean 元程序的沙箱**。
维护者仍须先审阅端点及其外部输入契约。协议相等只说明与当前可信执行器一致，
不证明提交作者或法源真实性。未验证的依赖不能靠环境注入或替换导入补齐。

官方 collector 对脏检出使用 `+local`。若临时注册同步改变了 `CnLaw.lean`，本入口
明确返回 `binding_registry_requires_committed_endpoint`，不改写 head 或摘要。
应提供已按项目流程同步并提交的独立受信任端点和各自新采集的输入；这不是对
原历史区间的等价替代。默认不带绑定的 `run` 仍保留原有注册派生比较能力。

## 手动调用

两个输入应分别来自已审阅、干净、自包含且协议匹配的固定端点，由官方
`python3 scripts/review_bindings.py -o <新文件>` 各自采集；不要用受控回执代替输入。
采集本身会编译，须先完成同样的依赖审阅和工具链预检。不要在未审阅端点执行
该命令来试探其是否兼容。

从含完整前置的可信执行器检出运行，所有占位符须换成自己的已审阅输入：

```sh
python3 scripts/review_followup.py run-bindings \
  --repo /path/to/objects \
  --before '<完整40位before SHA>' --after '<完整40位after SHA>' \
  --before-bindings /path/to/before-bindings.json \
  --after-bindings /path/to/after-bindings.json \
  --output /path/to/new-public-directory --timeout 1200
python3 scripts/review_followup.py recompute /path/to/new-public-directory
```

目录已存在时拒绝覆盖。成功采集仍可因覆盖或分发局限退出 2：必须同时读
`execution_status`、`status`、`binding_status.incomplete_reasons`、覆盖和题包。
`execution_status=verified` 仅说明本次输入与该可信执行边界的采集一致。
`status` 原样采用 #2063 的 `review_required` / `no_observed_change` / `incomplete`。
仅未关联变化、缺根、缺少精确绑定或有题包排除时，空队列不升级为完整无变化。

## 公开性与复算

对通过双端协议预检的本机采集结果，沿用 `build_review.review_changes` 区分展示链接与证据。
`work`、`opinion`、`objection` 仅在符合已知字段结构时从公开副本移除，
原始账本不变。执行回执以两端各自的 `projected_packet_ids` 明列这些题目。
每题保留原始 key、状态和全部 `revision`、`reopened` 记录，必须与原始材料和可领集合逐一相符。
未知链接、额外字段、含非公开信息的证据变更、非法来源及不匹配的题目键均拒绝。
外部提供的 JSONL 和绑定快照不适用展示链接投影，整份输入必须符合公开协议。
旧 `run` 的匿名提示不能作为绑定输入。

隐私错误不输出原始 payload、调用者路径或异常正文。运行版本正文仅保留数字
版本与 SHA-256，诊断日志不公开。

同一公开性检查也用于离线 `replay-bindings` / `recompute`：未选中的不合规题包和
历史来源不能随筛选静默消失。合法公开输入的原型输出保持兼容；更严格的拒绝
只针对不合规输入，不将其改报为“无影响”。

公开包沿用十个必需文件，并增加 `binding-inputs.json`；执行模式还必须包含
`binding-execution.json`。两者须列入 checksum。后者记录投影题号、固定 SHA、树与输入
摘要、原/派生注册摘要、协议文件摘要、执行器摘要、Python 版本/二进制摘要及
Lean pin/实际版本摘要。完整双侧绑定输入、执行信息、覆盖、状态判断、分发输入
和输出都进入 `artifact_key`；执行信息也进入 `evidence_sha256`。
修改成本或目标目录不改变证据身份。不增加共享产物缓存读写。

复算先核完整文件集合与 checksum，再重算原比较、队列、两端绑定路径、状态、
覆盖、题包、摘要和两种身份。JSONL 仅以 LF/CRLF 分行，字符串中的 U+2028 不拆行。
它验证公开文件之间的一致性，**不证明实际执行次数或来源真实性**；没有签名。
只有失败报告的输出不含可比较快照，不能宣称完整复算通过。

## 当前验收边界与成本

若任一端点的协议文件与执行器不一致，执行停在 `NOT_RUN`。
兼容端点的验收应分别核对双端采集、单主编号去重、公开包筛选、离线复算、
同版控制及仅未关联变化控制。受控版别变化不能解释为真实法规修订。

`cost.json` 的 `binding_collections` / `lean_builds` 表示尝试完整采集的端点次数，
不是 Lake 命令次数。一次官方采集包含 Discovery、可选 ReviewReadings 和声明
提取等构建步骤；`before_bindings` / `after_bindings` 合并记录其耗时。
`before_prepare` / `after_prepare` 包含隔离检出、注册检查和材料读取。
成本不参与证据身份；缓存命中、工具链安装、等待和人工核验须另记。

定向回归：

```sh
python3 -B -m unittest discover -s scripts/tests -p test_review_followup_live.py -v
python3 -B -m unittest discover -s scripts/tests -p test_review_followup.py -v
python3 -B -m unittest discover -s scripts/tests -p test_review_followup_integrity.py -v
REVIEW_BINDING_PREDECESSOR_SCRIPTS=/absolute/trusted/scripts \
  python3 -B -m unittest discover -s scripts/tests -p 'test_review_binding_followup*.py' -v
```

Live 单测使用真实临时 Git、真实预检和同步脚本，但 worker 的 Lean 输出是夹具。
未安装 main / #2063 前置时，新专项测试显式跳过，不破坏旧入口的默认发现；
跳过不代表已验证绑定功能。上述前置脚本目录须指向已核对的原协议实现。
单独 worker 测试核官方 collector 调用顺序，也不执行 Lean。便携复算用例明确使用
合成执行回执。必须分别报告这些测试、真实固定端点预检、真实 Lean 双端采集、
第97条最小库与全仓核验的已跑/未跑状态，不把单测或附件回执当作生产验收。

## English boundary

This opt-in adapter requires the fixed main binding implementation and #2063.
It preserves the existing strict preflight, validates both complete public input
envelopes, independently invokes the official collector in clean checkouts, and
compares full graphs and binding rows before queue filtering. It reuses offline
replay and recomputation. Unmatched changes and coverage gaps remain incomplete.
The recorded hashes are consistency checks, not signatures or legal verification.
Only the pinned local producer may omit display-only links, with projected IDs
recorded per side. All original keys, evidence changes and states must match. No Actions trigger, formal review state, remote publication or shared
writable build cache is added.
