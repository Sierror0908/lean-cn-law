# 逐题证明依据的编译与法源核对

在干净的检出目录执行下列命令，证据文件与新输出目录均放在仓库外。默认站点构建不触发 Lean。

```sh
python3 scripts/review_proof_version.py --bindings -o ../ledger.json
python3 scripts/build_review_proof.py --proof-evidence ../ledger.json --portable ../review-pages
python3 scripts/review_proof_version.py --bindings --bound-sample -o ../bound.json
python3 scripts/review_proof_sample.py --bound-sample --proof-evidence ../bound.json --require-known --portable ../bound-pages
```

最后两条单独编译现有定理 `FixedPriceAdjustment.hardship_substantive_iff`。命题使用 `hardshipModel.expected`，主辅依据来自民法典第 533 条。示例不写入正式账本，不代表其他题已有同样覆盖。原有 `--sample` 仍用于缺证检查。

按登记法源的镜像路径和修订日期确定同版语料，逐一校验文件并解析全部分编。仅在条号与附号唯一定位后核对款项与逐字引文。任一分编损坏、跨编重号、版别不明或仅有模型候选，均不签发可沿用凭据。相同文字不证明依赖。版别族与历史投影保留诊断，未核实的观察摘要变化本身不触发复查派发。

生成器显式传递逐题依据。可选交叉复核工作台声明 `PROOF_REVIEW_SCHEMA = "review-proof/2"` 时接收逐题依据。旧工作台只接收原材料，维持归档批次可见，不显示证明已核。默认复核页与试点页不依赖该工作台。详见[意见保存与回查](proof-versions.md)。
