## 管理人取回质物、留置物的金额上限

[《企业破产法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html)（2006 年通过，2007 年 6 月 1 日施行）第三十七条第一、二款对应 `CnLaw/Semantics/CivilCommercial/Bankruptcy/BankruptcyRedemption.lean`。仅讨论管理人取回债务人的质物或留置物。法院尚未受理、担保物权无效、被担保债权为零或当时市价未核定时，`assess` 返回 `none`（`outside_iff`）。

金额按分计算。市价低于债权额时，两种方式均以市价为限，增加债权额不改变同一方案的结果（`below_claim`、`increase_invariant`）。市价等于或高于债权额时，第二款的特别限制不触发，模型以全部被担保债权为计算基准（`at_or_above_claim`）。仅复用 `securedRecoveryFen` 的取小运算，不适用变价分配逻辑。

`payment_iff` 核对按正数限额实际清偿的充分情形。`substitute_iff` 核对已提供、金额为正且在限额内、债权人接受用于取回的替代担保。未接受单列，其他金额另核，包括较低清偿额、超额与零额。上限不产生法定最低额。

程序另核。第二十六条涉及首次债权人会议召开前的法院许可。第六十九条第一款第九项、第二款及[破产法解释（二）](https://www.court.gov.cn/zixun/xiangqing/5681.html)第二十五条要求及时报告债权人委员会，未设委员会时报告法院。涉及重大财产处分还须核查[解释（三）](https://www.court.gov.cn/zixun/xiangqing/148662.html)第十五条的方案表决与提前十日书面报告要求（[2020 年修正决定](https://www.court.gov.cn/fabu/xiangqing/282631.html)，2021 年 1 月 1 日施行）。
