## 国家级代表性项目推荐、评审与公示

[《中华人民共和国非物质文化遗产法》](https://zwfw.mct.gov.cn/flagship/zcfg/zcfgDetail?uuid=4)（2011-06-01 施行，`cn_04_056`）。模块 `CnLaw.Semantics.Administrative.IntangibleHeritage.NationalList`，命名空间 `CnLaw.Semantics.IntangibleHeritage.NationalList`。

| 条款 | 事实与法律效果 | 证明 |
| --- | --- | --- |
| 19 | 本省级名录内的项目可推荐，仍须提交四类材料，缺传承情况介绍则材料不齐。 | `file_iff`、`missing_transmission` |
| 20 | 公民、法人或其他组织具备条文所述认识即可向省级政府或国务院文化主管部门建议，未要求先入地方名录。 | `suggestion_iff`、`separate_initiators` |
| 21 | 同一项目拟同时列入的地区至少2个。每地须形式、内涵均完整，不能跨地区拼合。 | `region_pair`、`no_pooling` |
| 22(1) | 推荐或建议任一路径实际成立，触发组织初评和审议义务。 | `suggestion_suffices` |
| 22(2) | 专家评审小组按全体成员过半数。7人中3票不够、4票通过，8票、空组或缺数均待核。 | `majority_iff`、`tie_fails`、`vote_controls` |
| 23 | 公示19日不足，20日到线，仍须征求公众意见。 | `consultation_iff`、`public_controls` |
| 24 | 部门据委员会意见和公示结果拟订上报。国务院批准与公布另查。 | `report_iff`、`submission_not_publication` |

每轮就同一项目取证。第19条逐项核对项目、传承、保护要求及有助说明的材料，具体内容由外部核验。第20条的认识属于建议人。第21条只查指定地区组，组外地区不影响本组。公示按已核定日数计，未预设起止日、顺延或公众意见必须一致。

[国务院第五批国家级名录通知](https://zwgk.mct.gov.cn/zfxxgkml/fwzwhyc/202106/t20210610_925136.html)可用于核对批准、公布主体。模型不以初评票数替代委员会审议，不评价具体项目价值、程序瑕疵的效力或保护单位资格。
