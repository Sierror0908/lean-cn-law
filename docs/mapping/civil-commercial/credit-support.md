## 增信承诺文件的四种处理路径

[担保制度解释](https://www.court.gov.cn/zixun/xiangqing/282721.html)（法释〔2020〕28号）第36条与[民法典](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2020年5月28日通过）第552、686条均自2021年1月1日起施行。对应语料为 `corpus/civil_code_security_interp.md` 和 `corpus/civil_code_contracts.md`。

`CnLaw.Semantics.CreditSupport` 只处理第三人向债权人提供的差额补足、流动性支持等增信文件中的单一承诺。解释后记录保证、加入两种理解是否仍成立。两者都保留限于仅在两者间难辨，两者都排除须经确认。证据待核、复合承诺、效力与公司权限（解释第12条）另审。`unique_route` 证明恰有一款匹配，`title_independent` 证明解释结果固定后改名不改变分流。

| 第36条 | 经解释的意思 | 处理与证明 |
|---|---|---|
| 第1款 | 明确提供担保 | 债权人请求承担保证责任时依保证规则处理（`suretyClaim_iff`） |
| 第2款 | 明确加入或共同负债 | 定为债务加入。第552条仅核验直接向债权人表示路径，须在合理期限内未明确拒绝且限自愿范围。待核时不输出肯定结论（`jointDebtClaim_iff`） |
| 第3款 | 仅两者难辨 | 认定为保证，排除从该承诺直接推出加入（`ambiguity`） |
| 第4款 | 均不符合 | 不支持保证或连带责任请求，保留履约或相应民事责任请求（`residual_iff`、`residual_claims`） |

第1、3款的保证方式由外部结合解释第25条另行查明，再调用 `SuretyshipContract.resolveGuaranteeMode`。模型不判定最终给付，也不处理第三人与债务人约定加入并通知债权人的路径。
