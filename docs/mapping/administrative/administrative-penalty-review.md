## 行政处罚的集体讨论与法制审核

[《中华人民共和国行政处罚法》](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_76d37c09bd594d67b80ec2aa6fababcc.html)（2021 年修订，2021 年 7 月 15 日施行）第 57 条第二款、第 58 条。模块 `CnLaw/Semantics/Administrative/AdministrativePenalty/AdministrativePenaltyReview.lean` 限于普通程序调查终结后拟给予行政处罚的情形。

| 依据 | 核验条件 | 定理 |
|---|---|---|
| 第 57 条第二款 | 情节复杂或违法行为重大，须由行政机关负责人集体讨论决定 | `collective_iff`、`collective_required` |
| 第 58 条第一款 | ① 涉及重大公共利益；② 直接关系当事人或第三人重大权益且经过听证程序；③ 案件情况疑难复杂且涉及多个法律关系；④ 法律、法规规定的其他应当审核情形。任一项成立即须由从事行政处罚决定法制审核的人员在负责人决定前审核通过 | `review_iff`、`review_required` |
| 第 58 条第二款 | 行政机关中初次从事该项审核的人员须通过国家统一法律职业资格考试取得法律职业资格 | `qualification_violation_iff` |

`hearing_changes_review_iff` 证明，其他事实固定时，经过听证恰在直接关系上述重大权益且第①③④项均不成立时新增审核义务。`third_party_hearing_boundary` 只保留第三人重大权益这一因素，覆盖任意集体讨论事由及三种审核状态。听证权告知或提出申请本身不代表已经过听证。

重大性、复杂性、听证程序是否已经过及其他法律法规的适用由外部认定。`procedures_iff` 只检查两项程序各自满足与否。人员资格另行核验，不推断资格欠缺的效力后果、其他程序是否履行或处罚整体是否合法。
