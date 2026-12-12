## 刑事上诉撤回与一审裁判生效

[最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释](https://www.court.gov.cn/zixun/xiangqing/286491.html)（法释〔2021〕1号，第 655 条规定自 2021 年 3 月 1 日起施行，法释〔2012〕21号同时废止）。[CriminalAppealWithdrawal](../../../CnLaw/Semantics/Procedural/CriminalProcedure/CriminalAppealWithdrawal.lean) 限唯一有效上诉、无抗诉、二审宣告裁判前。第 380 条规定判决十日、裁定五日，自接到文书次日起算。输入已核定的共同届满日和同一日历上的日序号，不处理异日届满、期限调整或第 385 条撤回抗诉。

- 第 383 条第 1 至 3 款。以申请日分流，二审对事实认定、适用法律和量刑的综合结论由外部提供。未确定不等于确有错误。死刑立即执行被告人本人上诉且二审已开庭的特别限制优先，死缓不触发该限制。见 `duty`、`timely_iff`、`grant_iff`、`refusal_iff`、`pending_iff`。
- 第 386 条。`effectiveDay` 要求期内已实际撤回，或期满后申请并经二审裁定准许且裁定书已送达上诉人。仅申请、跨期完成撤回而期内申请、记录倒序或不符上述路径均不推算。死刑及死缓另涉核准（参见第 423、424 条），不输出最终生效日。`none` 仅表示本模型不能确定。见 `withdrawal_iff`、`service_iff`、`missing_evidence`、`invalid_record_iff`、`refusal_blocks`、`never_early`、`last_day`、`judgment_examples`。
