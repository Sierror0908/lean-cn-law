## 辩护律师何时能在会见中核实证据？ (`CnLaw/Semantics/Procedural/CriminalProcedure/DefenseMeeting.lean`)

依据[《中华人民共和国刑事诉讼法》第三十九条第一至五款](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_48b3b0c3f954448e996602a71fc6f878.html)，采用 2018 年 10 月 26 日第三次修正、[同日施行](https://www.spp.gov.cn/spp/zdgz/201810/t20181026_396789.shtml)的文本。模型复用全国法骨架 `cn_09_001#art39`，只讨论辩护律师会见犯罪嫌疑人、被告人，不处理其他辩护人或通信。

- **核实证据**。在会见中，自案件移送审查起诉当日起可以向犯罪嫌疑人、被告人核实有关证据。此前尚未达到第四款的时间条件，律师仍可了解案情、提供法律咨询。会见不被监听。`evidence_boundary` 采用通常单向流程，不判定退回补充侦查。
- **在押会见**。律师执业证书和律师事务所证明均必需，委托书、法律援助公函至少持有一项。危害国家安全犯罪、恐怖活动犯罪案件，在侦查期间会见在押犯罪嫌疑人另须侦查机关许可。公函不能替代许可。侦查机关事先通知看守所的义务独立于律师材料。
- **安排上限**。`assess` 先报材料不全，再查必要许可。仅对手续齐备的请求输入经外部核定计入第二款上限的整数秒数。模型不处理第一百零五条的适用、起算与节假日换算。普通案件在 48 小时（172800 秒）安排未超上限，再过 1 秒或到 49 小时均超限。未超限不能单独证明已及时安排。模型不判定补件或待许可期间如何计时，也不处理尚未安排的请求。
- **监视居住**。第五款援引第一、三、四款。`needsPermission` 和 `mayVerifyEvidence` 仍分别判断许可与核实证据的条件。`assess` 仅返回第二款不适用，不能据此推断会见无需批准。其他条款下的执行机关审批另论。

这些证明核对规则边界，不作漏洞认定。

各款对应证明

| § | Lean |
|---|---|
| 1–5 | `article39_live` |
| 2 | `complete_iff`, `aid_substitution`, `missing_papers_iff`, `within_iff`, `over_iff`, `ordinary_boundaries` |
| 3 | `permission_iff`, `aid_still_needs_permission`, `missing_permission_iff` |
| 4 | `evidence_boundary` |
| 5 | `surveillance_excluded` |
