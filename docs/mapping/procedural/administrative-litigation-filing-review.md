---

## 行政诉讼中的复议后起诉、立案补正与上一级救济

[《中华人民共和国行政诉讼法》](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_58ff765df1624075b6da5507fe438b38.html)（cn_09_002），[2017-06-27 修正，2017-07-01 施行](https://neris.csrc.gov.cn/falvfagui/rdqsHeader/mainbody?navbarId=3&secFutrsLawId=746126805381630242)。2026-12-17 核对，所用六条与仓库固定镜像一致。

模块 `CnLaw.Semantics.Procedural.AdministrativeLitigation.FilingReview`，命名空间 `CnLaw.Semantics.AdministrativeLitigation.FilingReview`。

| 条款 | 事实、结果与边界 | 定理 |
| --- | --- | --- |
| 44.1–2 | 属受案范围、尚未申请复议时，无前置可直接起诉。有前置却径诉触发不予立案事由。前置依据待查时两项均未决。 | `prerequisite_switch`, `bypass_iff`, `firstChoice_status` |
| 45 | 不服复议决定从决定书送达算，申请人诉逾期不决定从复议期满算。通常计入14、15日合限，16日超出。两种事由同时输入、所需日数未知、特别法适用不明或另有规定时未决。决定应告未告或告知情况待查也不套用通常起算。 | `service_days`, `expiry_days`, `missing_clocks`, `conflicting_trigger` |
| 49.1.1–1.4 | 逐项核对原告资格、明确的被告、具体请求、事实根据、受案范围和本院管辖。缺一不满足，仅有待核项则未定。 | `all_required` |
| 50.1–2 | 有 n 名被告且 n 为正时，副本 n−1 份不足，n 或 n+1 份无短缺。人数为零或数据缺失未决。书写确有困难可口诉，另核笔录、注明日期的书面凭证及通知对方。 | `copies_boundary`, `copies_unknown`, `oral_steps`, `oral_status` |
| 51.1, 51.3 | 即时登记还要核实合限与其余法定条件。诉状内容或材料欠缺、其他错误触发指导释明和一次全面告知，仅指导仍欠手续。 | `registration_iff`, `guidance_alone`, `correction_status` |
| 51.2 | 当场不能判断须收状出具注明收件日期的凭证。按期补正改从收到补正材料算。完整经过6日尚未届满，满7日仍不能判断应先予立案，8日已过期末。补正时间不明不能沿用原计日。 | `initial_days`, `correction_restarts`, `no_fallback`, `deferred_status` |
| 51.4 | 拒收、收状未出书面凭证、应一次告知补正内容却未做到，任一可向上级法院投诉。收状待核且无其他已确认事由时，仅缺凭证仍待核。 | `without_receipt`、`complaint_status` |
| 52 | 分别查既未立案又无不予立案裁定、应处理时点已到时的上一级起诉依据、上一级认定符合条件后的办理责任。相斥记录未决。已立案却未出凭证仍可投诉。 | `neither_iff`, `upper_duty`, `incompatible_records`, `complaint_without_silence` |

[最高人民法院行政诉讼法解释](https://www.court.gov.cn/zixun/xiangqing/80342.html)（2018-02-08 施行）第53、55–57、64、67条区分尚不能判断、补正、复议程序与被告识别。[登记立案规定](https://www.court.gov.cn/fabu/xiangqing/14175.html)（2015-05-01 施行）第7条明确按期补正的起算点。[起诉期限解释](https://www.court.gov.cn/zixun/xiangqing/498801.html)（2026-05-01 施行）第1、6条要求另核期限。应告未告转查前述解释第64条第1款的知悉起算与1年上限，本专题不计算该期限。

按同一当事人和同一轮审查输入依法计入日数，外部核实起算、扣除、顺延及主体资格。复议进行中、拒绝补正、补正后仍不符合条件及不予立案裁定的上诉另核。第52条未另设统一天数，应处理时点按具体程序核定。上一级可自行立案审理或指定其他下级法院，模型不替法院选择。未发现足以主张立法缺陷的依据，逐条原文与规则的独立对照及法学复核待开展。
