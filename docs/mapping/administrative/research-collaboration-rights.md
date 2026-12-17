## 职务成果与合作转化中，谁可以实施、谁可以转让？

[《中华人民共和国促进科技成果转化法》](https://www.most.gov.cn/xxgk/xinxifenlei/fdzdgknr/fgzc/flfg/201512/t20151204_122621.html)（2015 年修正，2015-10-01 施行，`cn_04_028`）。9 处引文与科技部全文及固定镜像逐字一致。模块 `CnLaw.Semantics.Administrative.ResearchCollaboration.ResultRights`，命名空间 `CnLaw.Semantics.ResearchCollaboration.ResultRights`。

| 条款 | 事实与法律效果 | 证明 |
| --- | --- | --- |
| 2(1) | 须有研发来源和实用价值。执行单位任务、主要利用单位物质技术条件满足其一即可。未承担任务且资源利用程度待查时，职务属性待定。 | `service_iff`、`unverified_resources` |
| 19(1) | 国家设立的研发机构或高校取得职务成果后，完成人或参加人依约转化且不改变权属，单位应予支持。改变权属时本款不再提供依据。 | `support_iff`、`change_blocks_support` |
| 19(2) | 阻碍转化的禁令另查完成人或课题负责人身份。仅为参加人不能据此认定违反该禁令。 | `obstruction_iff`、`lead_without_authorship` |
| 40 | 完成单位与其他单位合作转化时应以合同约定归属。已有约定时不套用该事项的补充规则，未约定也不解除约定义务。 | `silence_does_not_waive_duty`、`contract_priority` |
| 40(1)–(2) | 未约定且无新发明创造时，原成果权益归完成单位。有新发明创造时，共有指向新发明创造，不能据此把原成果一并划归共有。 | `allocation_split` |
| 40(3) | 未约定时，各方均可实施合作中产生的成果，转让须各方同意。即使没有新发明创造，这两个判断仍可同时成立。约定是否存在待查时不预设合同沉默。 | `consent_missing_iff`、`implementation_without_consent`、`uncertain_contract` |
| 41 | 合作各方应订保密协议。披露或允许他人使用技术时，违反协议或权利人的保密要求均可触发禁令。即使未订约，仍须核对权利人要求。 | `secrecy_agreement_pending`、`prohibition_iff`、`implementation_not_release`、`pending_holder_requirement` |
| 42(3) | 职工擅自转让或变相转让职务成果均受禁止。先前依约转化不豁免另一次变相转让。 | `transfer_iff`、`agreement_no_immunity` |

第 40 条括号内为项号。合同仅约定部分权益时，按事项分别核对。例如合同只写明归属，未明说转让，须先解释约定是否涵盖转让。未核清时保留待定，每次只读取所查事项对应的结果。

即使第 40 条允许合作一方自行实施，若该方违反权利人的保密要求允许他人使用技术，仍可触发第 41 条的禁令。两条针对不同的行为，据此不能认定存在法律缺陷。

身份、资源利用是否为主、协议范围、各方同意和变相转让均须外部取证。未核定与已否定分开记录。未判断第 19 条第 2 款的侵占行为、第 42 条第 1–2 款的内部保密制度及离职后限制，也未判断专利权、交易效力或赔偿责任。
