# 逐题证明版本与意见沿用（v5）

本功能只判断个人记录是否仍与同题的可核实编译依据对应，不更改正式复核事件，不作法律判断或作者身份认证。

## 编译与默认兼容

仓库内的 `review_proof_bindings` 适配器使用现有绑定解码器与关联投影。具体采集、示例和分编校验见[证明依据接线](proof-wiring.md)。只采集图而未采集绑定时，绑定覆盖仍为未知。

`scripts/build_review.py` 与 `review_queue.build_bundle` 保持原接口和行为。
默认队列题包不追加 proofVersion，仍可直接进入默认五字段交换。
显式证明队列使用另一个命令 `review_proof_queue.py`，不会与 B 的可选 `binding_pair` 参数冲突。

## 当前检出与采集来源

可信输入必须由新入口重新编译采集，要求开始和结束时 HEAD/tree 一致，且没有已跟踪或未跟踪改动。
生成时再次检查当前真实检出。没有来源、旧格式、`+local`、脏状态、不同提交、无法检查的路径均降级。
旧图不能通过一个“重新盖章”命令转为可信图。Git 提交及 tree 只用于输入校验，绝不进入逐题摘要。

输出必须放在检出目录之外的新文件中：

```bash
export PATH="$HOME/.elan/bin:$PATH"
python3 scripts/review_proof_version.py --root /clean/checkout -o /outside/graph.json
# 使用真实主辅法源及解释：
python3 scripts/review_proof_version.py --root /clean/checkout --bindings -o /outside/bindings.json
python3 scripts/build_review_proof.py --proof-evidence /outside/bindings.json --portable /outside/pages
```

`--verify-public` 显式从该公开 GitHub 仓库核实精确提交，才能在页面中使用保留的固定源码链接。
离线或未核实公共来源时，不把 main 浮动链接标为历史证据。
校验和不是认证：调用方仍应保护采集产物和编译工具链，不应把自行拼造的 JSON 当成采集结果。

## 正常 Pages 与未知版草稿

默认 Pages 的 `build` / `render_outputs` 不增加隐式 Lean 构建。整个页面没有 `proofReview` 标记、所有题目都没有 `proofVersion` 字段时，保持原有按材料标识保存、回查和交换的流程。页面和复制材料明确提示未启用证明版本核验：记录数量和本机进度只代表材料判断，不能当作当期证明已核验。此模式的有证明题导出不生成 proof basis；同 id、key、edition 的原无版本材料意见可由用户主动导入恢复，导入带 known/unknown proof basis 的旧意见仍须核对依据，不能降格冒充当前材料判断。
显式 `build_review_proof.py` 总是输出 `proofReview: "review-proof/2"`，包括未传编译图的情况。页面只要有该标记或任一题目的 `proofVersion` 字段，就按显式模式处理全部有证明题；部分行缺版本、字段为 null、模式标记异常等不能退回宽松模式。只有同题、同材料、同版别且可核实的同一证明版本才能恢复证明完成状态；缺证时只能“保存未核草稿”，不计完成。
这类未核草稿仅保留在当前页面，用户须主动点击“导出我的记录”保存文件；刷新后通过“导入记录”只读回查，不会从新的页面补签。默认材料模式生成的无版本意见进入显式证明模式时同样只能历史回查。
保存或取消只增删目标材料键，或目标 id/key/edition/proof 凭据；不以当前页面的可识别题目重建存储列表。其它题、历史键、不同证明版本及未识别格式的数组成员保持原状。不可解析或非数组的既有存储不覆盖；禁用、损坏或写入失败时可主动导出当前文件，不能承诺刷新后仍有新进度。缺图或换版不会删除旧凭据，也不会把旧材料键补签成证明凭据。
输入、记下答案和加载页面都不会自动保存或读回个人笔记。旧 v2 页面可能留下明文草稿，只有用户点击“读取旧版草稿（只读）”才读回，也可直接点击清除；完成凭据不受影响。
无证明题保留原完成与导入流程。自动本机状态仍只有原有题目已见标识和完成关联，不含个人意见文本。

需要严格禁止发布未知证明题时使用显式门禁：

```bash
python3 scripts/build_review_proof.py --proof-evidence /outside/bindings.json --require-known --portable /outside/pages
```

未核实题存在时该命令失败且不写页面。当前正式账本零绑定命中不能被例子或工具成功掩盖。

## 摘要及覆盖

摘要包含根定理命题、实际可达项目声明 type/value、稳定去重排序的依赖边以及可达主辅法源、解释和模型来源。
逐根缓存闭包，逐根集合及证据子项缓存结果；不散列整个仓库，不使用提交号作版本。
定理策略重写不改变命题/依赖时不改变版本；改变同名前提、共享定义或相关来源会改变版本。

主项、辅助项、引用额外项分别检查证明根；不能用主证明根替缺根的补充文件背书。
每个被声明的证明文件须真实存在、不是路径逃逸或符号链接，明确声明该公开定理，并与 Lean 环境返回的编译模块归属一致；import 或同名伪装文件不能替代归属。`CnLawNormVerify/ReviewProofOrigins.lean` 复用已构建模块，只额外启动一次 Lean 查询，不修改上游图提取器。
测试夹具位于独立的 `tests/fixtures/review-proof/`，由测试显式读取；本功能不在 `scripts/` 下新增或改写 Lean 文件，不修改聚合注册或生成文件。采集入口从其自身代码检出定位上述查询程序，不要求被采集的旧公开检出也包含新增程序。
采集信封仍兼容读取旧格式，但没有编译归属的旧信封不能得到 known，须重新采集，不能给旧图补签。
未归属的证明文件、未解析根、缺图、缺绑定、候选歧义、缺解释及未完成登记均不能得到 known。
`.pending` 是待登记，不是 `.registered`；非空法源键不足以证明已登记。
组合接线再按实际全国登记映射、现有 corpus manifest 的版别及校验和核对主、辅来源。版别必须精确匹配 `amended_date`，条号、增补号、款项路径须存在，引文必须出自相应原文区段；不以生效日替代版别，不创造新版别，不把 Norm 摘录当作已核实原文。
实际核对的款项区段以正文内容摘要进入 `sourceEvidence`，按绑定声明、主/辅角色、法源与条款定位稳定去重排序。短引文外的同款正文变化会改变逐题版本；其它款、其它条或文件中行号偏移不会因此改变版本。原文件校验和仍用于输入校验，但不进入逐题摘要。新增此证据后，旧 v3 已核绑定的摘要可能改变，旧意见保持只读，不补签。
`coverage.graph/files/sources` 分层记录当前输入是否可核。法源无法核对时仍可回查已取得的编译摘要和固定源码，但总状态为 unknown，不能记为完成。这不是法律效力或事实适用性的认定。
历史辅助来源保持辅助角色，不能推断为当前适用版本。版别与效力仍沿用 #2049 的模型规则。

## 意见和历史

题目版本与意见关联分开保存。显式证明模式恢复当前完成意见需要同 id、key、edition 和可核实证明版本；该模式下旧格式或 unknown 的 choice/reason/finished 不会自动恢复。默认未启用模式只沿用材料判断，不能生成当期证明已核的结论。
同题、同材料、同 edition 的无版本未完成 AI 备料可以作为未核备料打开，只取 preparation；不补签，也不恢复旧人工判断。
同一记录里的旧人工草稿仍可在历史中回查。导入这种备料不会删除已有的完成凭据。
同版带 known basis 的纯 AI 备料也只更新 preparation，不替换 choice/reason/finished，不撤销已完成凭据。混合导入时保留仍未导出的人工内容及离页提醒。

五字段输出仍校验整个公开题包。只有两个题包的其余所有字段完全相同、依据均为 known、来源字段格式有效时，允许仅 `proofSource.revision` 不同；实际关联 `proofSource` 取当前可信题包，外部所列版本保留为 `sourceClaims` 并明确标记 `status: unverified`。40 位字符串的语法不能证明提交公开存在或含有旧依据。任何材料、证明摘要、覆盖、文件或其它证据差异都继续拒绝。来源提交号及外部所列版本都不进入逐题摘要。

已关闭题也能导入旧意见作只读历史，不恢复编辑、进度或正式事件。
原主编号若已变成别名或被删除，仅在显式导入后显示于“原编号历史”；不映射至新主编号，不混入当前可领题或当前判断。
历史记录保留自己的 edition、proof basis 和原记录所列 revision 的固定定位链接，但明确标为来源未核，不声称已重新核对该提交。页面导入也把文件所列来源一律视为未核声明；只有同版可沿用时才关联当前页面的核实来源，没有当前来源就不保留外部来源为实际关联。不使用当前 main 冒充旧证明。
历史内容不混入当前公开 AI 提问。重复 JSON 成员、重复记录或矛盾关联原子拒绝。

## 可执行真实公共样例

样例使用现有 `CnLaw.Semantics.BlackSoil.ban_iff`，其命题实际引用已登记的 `ban` 模型绑定。
题卡只是可执行接口样例，不加入正式账本，不是合成的编译图。

```bash
python3 scripts/review_proof_version.py --root /clean/checkout --sample --bindings --verify-public -o /outside/sample.json
python3 scripts/review_proof_sample.py --root /clean/checkout --proof-evidence /outside/sample.json --portable /outside/sample-pages
```

在固定 #1924 公开检出上，BlackSoil 编译图、定理归属和绑定关联可核；该固定 corpus 没有黑土地保护法原文，因此 `source_corpus_unavailable:cn_07_021`，总状态 unknown。此样例验证真实编译与部分证据接线，不声称完整法源核验。加 `--require-known` 应拒绝并且不写页面。
绑定测试另外读取固定上游社会保险法原文及其真实版别做正常与异常核对；这些测试的声明图明确是合成夹具，不冒充实际法学结论。
裸 main 没有绑定适配器时可去掉 `--bindings` 运行相同图样例，结果应明确降级。
正向例子不能代替真实账本的覆盖统计。

## 定向测试

v5 的独立真实 Chromium 回归不接入自动执行器，也不编译 Lean。题目和摘要是合成测试输入；生产 JS、文件导入导出、刷新、历史展开及 localStorage 使用真实浏览器执行。上游入口测试只以合成题库替代 collect 输入，实际运行锁定前件的 build、render_outputs 和写入器；不代替全账本采集。

```bash
REVIEW_CHROMIUM=/absolute/path/to/chrome \
  python3 scripts/tests/review_progress_e2e.py BrowserProgress -v
REVIEW_CHROMIUM=/absolute/path/to/chrome REVIEW_UPSTREAM_ROOT=/clean/3ba66d0-checkout \
  python3 scripts/tests/review_progress_e2e.py UpstreamDefaults -v
```

以下为补充定向测试，交付仍按仓库门禁执行。

```bash
python3 -m unittest discover -s scripts/tests -p test_review_proof_version.py -v
python3 -m unittest discover -s scripts/tests -p test_review_queue.py -v
python3 -m unittest discover -s scripts/tests -p test_review_exchange.py -v
python3 scripts/tests/review_proof_e2e.py -v
# 显式 DOM 模拟；须安装 jsdom，不纳入自动执行器：
python3 scripts/tests/test_review_proof_version.py --browser-fixture /outside/fixture.json
node scripts/tests/review_proof_dom.cjs /outside/fixture.json
python3 scripts/tests/review_pages_dom.py .
# 组合树：真实解码器 + 真实上游语料，合成声明图
python3 -m unittest discover -s scripts/tests -p test_review_proof_bindings.py -v
# 重新采集后：真实公开编译样例和陈旧检出对照
PROOF_PUBLIC_CHECKOUT=/clean/checkout PROOF_PUBLIC_EVIDENCE=/outside/sample.json python3 scripts/tests/review_proof_public_e2e.py -v
```

真实浏览器需 Python Playwright 与可运行的 Chromium，可通过 `REVIEW_CHROMIUM=/absolute/path/to/chrome` 指定。
历史内容测试先点击展开 details，再检查可见意见，不能用折叠内容的 textContent 冒充可见性检查。
独立 jsdom 模拟必须明确标为模拟。没有改自动复查执行器。
Windows 请保持 LF；#1853 的归档 SHA 按原字节核对，不能用改归档或宽松校验来掩盖 autocrlf 换行变化。
