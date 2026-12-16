## 人身安全保护令的申请方式、管辖、裁定期限与复议

[《中华人民共和国反家庭暴力法》](https://www.szgm.gov.cn/xxgk/qbmbscxxgkml/qtgzb_118011/xxgk/zcfg_118017/gjsszcfg_118018/content/post_4536164.html)（2015-12-27 通过，2016-03-01 施行，`cn_06_023`）。模块及命名空间 `CnLaw.Semantics.Social.ProtectionOrders.FilingAndReview`。

| 法条 | 事实、结论及边界 | 定理 |
| --- | --- | --- |
| 第24条 | 书面可直接满足方式要求。确有困难时口头提出也符合，法院漏记产生独立问题。困难待定则口头路径待定。 | `oral_route`、`omission_iff`、`written_suffices` |
| 第25条 | 基层法院须与任一方居住地或事件发生地相连。发生地已核实，双方住处待定也不影响该连接点。 | `venue_iff`、`occurrence_alone` |
| 第28条 | 受理后作出保护令或驳回，紧急时限24小时，普通72小时，均含本数。紧急性待查只在超过24且不超过72小时影响判断。 | `timely_iff`、`late_iff`、`urgency_matters` |
| 第26条 | 已发令时还须采用裁定形式。超过72小时，即使形式待定也不能同时符合两项要求。 | `order_iff`、`late_regardless_of_form` |
| 第31条 | 申请人不服驳回，被申请人不服发令，均限原法院一次、生效起五日内。被申请人反对驳回不在该路径内。 | `reconsider_iff`、`spent_right`、`respondent_against_rejection`、`applicant_against_rejection` |
| 第31条 | 复议权成立不等于复议已开始。依法作出保护令且处于复议期间，复议不停止执行。 | `non_suspension_iff`、`review_and_execution` |

一次核对同一案件、法院、裁定和异议人。外部认定受理和决定时点，按适用期间规则确定计入秒数。24小时对应86400秒，72小时对应259200秒，分别再过一秒即越过相应端点。不得截去不足一小时的部分。五日以生效为起点，由外部核定末日及顺延，输入是否在法定期间内，不推断送达日。事实未核定保留待定。未触发第31条的不停止执行规则也不能反推应停止。

另核[最高法程序批复说明](https://www.court.gov.cn/zixun/xiangqing/23441.html)和[2022年规定](https://www.court.gov.cn/fabu/xiangqing/366021.html)第1、6、7条。此处不处理代申请、证据、多个管辖法院的选择、是否发令或裁定效力。边界试算均为合成输入，未做独立 Norm 对照。
