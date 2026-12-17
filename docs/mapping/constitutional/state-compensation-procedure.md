---

## 国家赔偿决定迟到时，救济期限从哪一天算？

[《中华人民共和国国家赔偿法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_c51fa794e71343f2b1ff9f42502df99a.html)（cn_02_025）于2012-10-26第二次修正，[本版自2013-01-01施行](https://www.audit.gov.cn/n7/n34/n58/c109673/content.html)。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf)列于宪法相关法第25项。2026-12-17核对，所选六条与市场监管总局文本一致。[全国人大常委会公报](https://wb.flk.npc.gov.cn/flfg/PDF/6340c96158934c2b96ec250f2af09ddc.pdf)第13条第1款首个“决定”后为句号，固定镜像及总局文本为逗号。模型节录止于该词，标点不影响期限。

模块 `CnLaw.Semantics.Constitutional.StateCompensationProcedure.Remedies`，命名空间 `CnLaw.Semantics.StateCompensationProcedure`。

| 条款 | 核验问题与边界 | 证明 |
|---|---|---|
| 13、23 各第1至3款 | 行政和刑事赔偿均自收件起2个月内决定。决定赔偿须制书并在决定后10日内送达。拒赔须在10日内书面通知，另须说明理由。 | `decision_limits`、`refusal_requirements`、`notice_edges` |
| 14.1、14.2 | 单独起诉。未按期决定，从届满起另算3个月。拒赔或对方式、项目、数额任一有异议，从作出决定起算3个月。2024-12-31收件，首段到2025-02-28，下一段到2025-05-28。 | `separate_months`、`suit_deadline` |
| 24.1至24.3 | 刑事赔偿同样区分届满与决定，通常为30日。向上一级机关申请复议。义务机关为法院时直接向上一级法院赔偿委员会申请。法院身份未核定时不选去向。 | `challenge_iff`、`court_fork`、`late_refusal` |
| 24.2、24.3 与[两高刑事赔偿解释第4条](https://www.court.gov.cn/zixun/xiangqing/16409.html) | 法释〔2015〕24号自2016-01-01施行。适用该条且未依法告知时，另核收到赔偿决定起2年内申请的特别受理条件，赔偿委员会处理申请亦适用。 | `advice_exception` |
| 25.1、25.2 | 复议机关收件另起2个月。不服时自收到复议决定起，逾期未决定时自复议期届满起，均在30日内向复议机关所在地同级法院赔偿委员会申请。 | `silence_window`、`review_receipt` |
| 29.1、29.2 | 中级以上法院的委员会至少3名审判员且为单数。仅对最高法院，联读[2014-12-04修订的工作规则第3、7条](https://www.court.gov.cn/fabu/xiangqing/13611.html)，出席须过半，赞成至少达到全体半数。5人中3人出席、2人同意不足。票数矛盾或出席不足，表决结果未定。 | `judges_iff`、`vote_iff`、`majority_edges`、`inconsistent_vote` |

**待法学复核。** 刑事赔偿在决定期届满次日拒赔，届满后第31日申请，距拒赔决定恰好30日。两项通常期间的判断不同。模型分别输出两项结果，不裁定迟作决定是否改变已起算的期限，不据此认定立法缺陷。

**输入与限制。** 分段核验适格主体。外部核定异议、告知、是否按期决定和各段日差，缺证或逆序用未知值。起算日差为0，末日计入，按日历月对应日、无对应日取月末，2年按24个月。届满后路径须超过首段末日。无效起算日不能确定月跨度。参见 `last_day`、`missing_calendar`、`month_missing`、`silence_missing`、`vote_missing`。不计算节假日顺延、期间扣除或最终失权。

[行政赔偿司法解释第15至17条](https://www.court.gov.cn/zixun/xiangqing/351941.html)涉及先行请求、一并起诉和经行政复议的情形。第14条模型不处理一并起诉、仅争议行政复议决定中赔偿部分的15日期限或[起诉期限解释](https://www.court.gov.cn/fabu/xiangqing/498801.html)的个案适用。第29条未判提交审判委员会等程序。配套文件使用待登记标识。独立原文对照与法学复核待开展。
