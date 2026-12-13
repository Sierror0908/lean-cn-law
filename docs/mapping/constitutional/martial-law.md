---

## 戒严的解除程序与临时征用物归还

[《中华人民共和国戒严法》全文](https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3512088.html)（1996年3月1日通过、公布并施行，[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf)）。
模块 `CnLaw.Semantics.Constitutional.MartialLaw.Lifting`，命名空间 `CnLaw.Semantics.Constitutional.MartialLaw`。以下仅核对本法明列条件。事实分已证实、已否定、未核定。

| 条款 | 判断与边界 | 定理 |
| --- | --- | --- |
| 第3条第1、2款 | 全国或个别省级行政区域全域须国务院提请、全国人大常委会决定、主席据此发布。省级行政区域内部分地区须国务院决定、总理发布。 | `procedure_iff` |
| 第12条第1、2款 | 依第2条实行戒严的紧急状态消除后须及时解除。按相应地域另核解除程序，范围未核定则保留未定。 | `mustLift_iff`、`lifting_routes` |
| 第17条第1款末句、第2款 | 实施征用须开单。使用完毕或戒严解除有一项成立即应及时归还。因征用致损由县级以上人民政府按国家有关规定相应补偿。 | `returnDue_iff`、`either_event`、`return_pending`、`compensationDue_iff`、`lifting_duty_before_return` |

合成对照中，紧急状态已消除、尚未解除、仍在使用且征用致损时，开单与补偿条件已具备，归还尚未触发。只改变使用完毕或实际解除任一事实即可触发归还。若仍在使用且解除未核定，归还待定。未量化“及时”，未判断征用权限、具体补偿机关或金额。

**补登记与待复核**　[PR #1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) 的 `CnLaw.Findings.NationalAudit.Constitutional.martialLaw_art31_non_martial_detention_lacks_art27_safeguard` 仅以第31条登记一次。该布尔见证对照第21、27条，未穷尽拘留要件及其他程序保障。原线索 `0f594a205803` 仍待复核。另请核对第12条第2款的程序同一是否涵盖发布环节。
