## 直播营销与网络餐饮中，消费者向谁主张责任？

模块 `CnLaw.Semantics.CivilCommercial.ConsumerProtection.OnlinePlatformLiability`，命名空间 `CnLaw.Semantics.OnlinePlatformLiability`。

[《最高人民法院关于审理网络消费纠纷案件适用法律若干问题的规定（一）》](https://www.court.gov.cn/zixun/xiangqing/348031.html)第15至19条，法释〔2022〕8号，2022年2月15日通过，2022年3月15日起施行。第12至14条的披露、自营与追偿另见[直播间标明义务](livestream-disclosure.md)。

同一笔消费中，先区分直播营销平台、直播间运营者和供货经营者，再逐项核对行为和因果。第15至18条都要求消费者针对相应双方提出连带责任请求。第19条只回答一个抗辩能否被排除。

| 条款 | 改变结果的事实 | 证明 |
| --- | --- | --- |
| 第15条 | 直播间依法需取得食品经营许可，平台未尽法定资质审核义务并因此致损。仅有无证事实不能推知平台审核过程。 | `food_review_iff`、`food_review_negated_iff` |
| 第16条 | 在同一记录内核实商品安全问题或其他侵害，平台知道或应知且未采取必要措施。对第一项知情却已采取措施，第二项未采取措施但不知且不应知，不能拼成平台与直播间运营者的连带责任事由。 | `platform_iff`、`platform_negated_iff`、`common_witness`、`no_borrowed_knowledge` |
| 第17条 | 对供货经营者的行为，直播间运营者知道或应知仍推广并因此致损。推广因果待核只影响本项，不自动改变第16条。 | `promotion_iff`、`promotion_negated_iff`、`promotion_causation_separate` |
| 第18条 | 对实名登记、许可证审查、报告、停止服务及其他依法确定的义务，分别核对是否触发、是否履行和遗漏是否致损。已报告不能代替依法应当停止服务。任一项违反致损可支持对平台与入网餐饮服务提供者的请求。 | `omission_iff`、`omission_negated_iff`、`catering_iff`、`catering_negated_iff`、`reporting_does_not_replace_stopping` |
| 第19条 | 食品致损，消费者向入网餐饮服务提供者主张经营者责任，即使平台未违反前条义务，提供者仍不能以委托他人加工制作抗辩。 | `defence_rejected_iff`、`defence_not_rejected_here_iff`、`catering_independent` |
| 法源定位 | 五项判断逐一核对条款。 | `provision_locations` |

法律适用、各条转引规范的具体要求、认知、损害与因果均由外部查明。合取有一项否定即否定，析取有一项成立即成立，证据不足以决定时保留未定。未满足某条的要件不排除其他请求。模型不分配赔偿数额，也不判断受托加工者的责任。
