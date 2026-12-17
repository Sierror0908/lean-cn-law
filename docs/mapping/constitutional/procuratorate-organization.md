## 检察院的设置、监督与办案决定由谁负责

[《中华人民共和国人民检察院组织法》全文](https://www.luzhounx.jcy.gov.cn/fzxc/202011/t20201115_3027390.shtml)（2018-10-26 修订，2019-01-01 施行，`cn_02_004`）。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=2)列明该版。所引条文与固定镜像一致。范围外第10条第2款两分句之间，官网用中文逗号，镜像用半角逗号。

模块 `CnLaw.Semantics.Constitutional.Procuratorate.Organization`，命名空间 `CnLaw.Semantics.Procuratorate.Organization`。

| 条款 | 条件与结论 | 证明 |
| --- | --- | --- |
| 16 | 省级或设区的市级检察院派出设院，须有工作需要、辖区内特定区域、最高检和省级有关部门同意，并提请本级人大常委会批准。仅提请未获批不够。 | `branch_iff`、`unverified_founder` |
| 21(1)–(2) | 第20条法律监督场景下可调查核实。依法提出文书的范围和程序另核。有关单位须配合，纠正意见和检察建议还须及时向检察院书面回复采纳情况。单有抗诉不触发本句回复义务。 | `reply_iff`、`recommendation_pending`、`protest_cooperation` |
| 24(1)(1)–(4) | 认为下级决定错误才进入指令纠正或依法撤销、变更分支。指定管辖和上级办理均看下级管辖，统一调用看辖区人员和办案用途。上下级关系未成立或未核时不判权限。 | `correction_limits`、`independent_powers`、`outside_hierarchy` |
| 24(2)、25 | 上级决定应采用书面形式。对下级适用的决定应执行，有异议可在执行同时报告。适用性未核时仍能检查形式。 | `simultaneous_report`、`disputed_application` |
| 28(1)–(2) | 0 人两种形式均不满足，1 人可独任，2、3 人均达到组办下限。组内由检察长指定主办 1 人，0 或 2 人均不符。人数未知或指定人数超过组员数时，指定结论待核。 | `staffing_split`、`team_iff`、`missing_counts`、`inconsistent_roster`、`team_boundaries` |
| 29 | 重大办案事项由检察长决定。重大性与实际决定分别取证，非重大事项也不能据此抹去实际决定的责任。 | `chief_distinction` |
| 33(2) | 检察官对汇报事实负责，委员对本人意见、表决分别负责。发言不推出投票。检察官应执行检察委员会决定。 | `opinion_without_vote` |
| 34 | 检察官的决定责任须本人在职权内决定。检察长和委员会各对所作案件决定承担相应责任。仅汇报并执行可与未作决定并存。未讨论与已有委员会决定的记录相冲突时，委员会决定责任和执行义务待核。 | `decision_scope`、`report_without_deciding`、`conflicting_records` |

每次核对同一申请、文书、决定或案件。身份和职权按相应角色核实。未核事实保留未定。第21条不设统一回复天数，不要求实际采纳。文书程序存疑时不判断回复义务。第24条的形式瑕疵是否影响执行另核。第28条仅核人数，案件是否适宜组办另核。第29条限重大事项决定环节，委托与签发效力另核。第34条不判断越权后果或处分。

第32条沿用 `PublicOffice.Deliberation` 的 `higher_only_iff`、`major_routes` 和 `half_attendance`。出席须超过全体组成人员的一半。地方院检察长不同意多数意见时，仅属办案的可报上一级院，属重大事项的可报上一级院或本级人大常委会。两类独立输入。[检察委员会工作规则第22条](https://wb.flk.npc.gov.cn/sfjs/PDF/55e2e1fcba9e48a1a03f7883b2ccf43f.pdf)还规定报本级人大常委会时同时抄报上一级院。此处只说明衔接，未建模抄报程序。
