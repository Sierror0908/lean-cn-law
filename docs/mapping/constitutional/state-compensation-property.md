## 国家赔偿法第三十六条第二至第五项的财产救济

[中华人民共和国国家赔偿法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_c51fa794e71343f2b1ff9f42502df99a.html)采用 2012 年 10 月 26 日第二次修正、[2013 年 1 月 1 日起施行](https://www.audit.gov.cn/n7/n34/n58/c109673/content.html)的版本。全国库定位为 `cn_02_025#art36`。模块 `CnLaw.Semantics.StateCompensationProperty` 的入口 `decideRelief` 仅在已认定侵犯财产权造成损害时输出结果（`result_iff`、`excluded_iff`）。每次输入一件财产的一条路径，因果关系和应否返还由外部认定。

| 项次 | 输入与结果 | 核验定理 |
|---|---|---|
| 第二项 | 解除相应的查封、扣押或冻结。未造成损坏或灭失时本项仅解除措施，造成时另按第三、四项处理。 | `release_iff`、`release_only`、`release_and_remedy` |
| 第三、四项 | 应返财产损坏且能恢复原状时恢复原状，不能时按损害程度确定相应赔偿金，能否恢复待查时保留判断。灭失则给付相应赔偿金。 | `restore_iff`、`damage_outcomes`、`loss_iff` |
| 第五项 | 拍卖或已排除明显低价的变卖，按所得价款给付。变卖价款明显低于财产价值时转相应赔偿金认定，事实未定时待查。 | `proceeds_iff`、`sale_findings`、`ordinary_prices` |

价款以整数分输入。原额给付路径接受一分及以上，零值退回复核仅为输入保护。明显低价由外部认定，模型不设比例，不计算赔偿金或第七项利息，也不裁断多种处置先后发生时的竞合。
