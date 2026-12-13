---

## 外国船舶通过领海的义务与违法后果

[《中华人民共和国领海及毗连区法》](https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019569.shtml)（`cn_02_022`，1992-02-25 通过、公布，依第十七条当日施行）。
模块 `CnLaw.Semantics.Constitutional.TerritorialSea.Passage`，定理前缀 `CnLaw.Semantics.TerritorialSea.Passage`。
同一外国船舶、同一航次分别核定各项事实。三值中，未核定不能当作否定，否定也仅针对该条依据。

| 条款 | 可执行判断与边界 | 公开定理 |
| --- | --- | --- |
| 第六条第一、二款 | 非军用船舶是依法无害通过权主体。军用船舶进入须经中国政府批准。军用属性未知且拟进入时，两项均未定。 | `entry_partition` |
| 第八条第二款 | 通过领海时，核动力或载运核物质、有毒物质、其他危险物质任一即触发。持证和特别预防缺一即违反。 | `specialDuty_iff`、`specialBreach_iff` |
| 第十条 | 军用船舶或用于非商业目的的政府船舶通过时违法，有关主管机关有权令其立即离开领海。第八条第二款违反与其他违法均可提供依据。 | `mayOrderExit_iff`、`specialBreach_exit` |
| 第十条 | 船旗国国际责任另须有所造成的损失或损害，无须先实际下令。 | `flagResponsibility_iff`、`harm_status` |

**合成对照。** 非军用、非核动力的外国政府船舶仅载有毒物质，通过时持证但未采取特别预防措施。非商业用途时有责令权，改作商业用途则本条责令权不成立，特别义务仍在。前者损害及因果未核时责任待定，确认无所致损害则本条责任不成立。若预防措施也已采取，仅排除本款违反，仍须另查其他违法。

**复核范围。** 需外核证书、特别预防措施、用途及因果关系。未判断具体通过是否无害，不将[《海上交通安全法》2021 年修订第五十四条](https://www.js.msa.gov.cn/art/2021/9/9/art_842_842.html)的进出报告等同于持证或批准。待独立 Norm 对照及法学复核。

**第十四条第二、三款补登记。** [全国审计 PR #1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716)（`6a27ed37a8e2`），模块及命名空间 `CnLaw.Findings.NationalAudit.Constitutional`。
`territorialSea_art14_boat_only_bypasses_art13_restriction` 仅展示小艇在毗连区、母船不在时的字面触发差异，未证明完整紧追权成立。
`territorialSea_art14_patched_closes_boat_gap` 是候选补丁证明，不能作为现行法结论。第三款限制是否及于该情形仍待复核。
