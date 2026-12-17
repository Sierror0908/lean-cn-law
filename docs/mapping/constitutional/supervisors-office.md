## 监察官任职条件、亲属回避与免职

[《中华人民共和国监察官法》](https://jjw.bjmtg.gov.cn/jjw/c101692/202603/496ccfc1032c40b58db32f2b5e358717.shtml) · cn_02_049 · 2021-08-20 通过，2022-01-01 施行。[截至2026-08-28的现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)列为2021年通过。2026-12-17 核对官方网页，本专题所引文字与固定镜像一致。

模块 `CnLaw.Semantics.Constitutional.Supervisors.Office` · 命名空间 `CnLaw.Semantics.Supervisors.Office`

| 条款（21、24括号内为项号） | 事实与边界 | 证明 |
| --- | --- | --- |
| 12(1–2) | 第1款七项须全部具备，本科达标。施行前的监察人员学历不足须接受培训和考核，少一项仍欠履行。完成两项不改变学历事实，能否任职另核。 | `requirements`、`training_pending`、`training_does_not_supply_degree` |
| 13 | 六项禁止事由任一即足。轻微犯罪依法不起诉或免予刑罚不以受刑罚为前提。配偶未移居时，子女均移居本身不足。无配偶时才查子女是否均已移居。 | `family_switch`、`minor_crime_bar` |
| 24(1–4) | 夫妻、直系血亲、三代以内旁系血亲、近姻亲均须再核同时任职。仅旁系按代数判断，2、3代在内，4代在外。同委至少一方为主任、副主任或委员，上下相邻两级须双方均属这三职。同一机关部门或同一派驻、派出或其他监察机构可独立满足岗位条件。 | `generation_limit`、`missing_generation`、`mixed_posts`、`unknown_post`、`agency_collateral` |
| 21(4–5) | 辞职或依法应予辞退各自触发免职。另一路须因违纪违法被调离或开除。仅调离不足。 | `disciplinary_removal` |
| 34 | 对辞职申请，分别核本人书面提出和依权限批准，再查是否在批准后按程序免职。否认批准却称批准后免职时，两项均待核。 | `resignation_order`、`contradictory_sequence` |
| 53 | 涉嫌违纪违法、已立案审查或调查或侦查、不宜继续履职须同时成立。停职执行另核管理权限和程序。即使触发停职，第21条第4、5项也可能均不成立。 | `suspension_trigger`、`suspension_process`、`suspension_without_removal` |
| 54(2) | 涉嫌严重职务违法、涉嫌职务犯罪或案件处置重大失误任一成立，再分别核领导责任、直接责任。仅有重大失误也可触发，不推定具体人员有责。 | `handling_error`、`responsibility_required` |

决定性事实未核时保留未定。无子女时，“子女均已移居”输入未定。无配偶却报配偶已移居，结果待核。旁系代数由外部认定，按自身为1代计，低于2代或否认旁系却填代数的资料待核。未报代数本身不能证成亲属关系。近姻亲、责任归属也由外部核定。免职、辞职、停职和追责程序遇监察官身份未明或已排除，返回未定（`unverified_officer`）。

第12条未设最低工作年限，第27条涉及等级确定。第53、54条没有列举调查结论种类。本专题不移用《法官法》《检察官法》的同名制度，不决定处分种类，也不认定立法缺陷。

第49条沿用 `CnLaw.Semantics.Constitutional.PublicOffice.Restrictions`。既有模型将离任三年内作为输入，第2、3款的监护人或近亲属例外针对代理和辩护，第1款的职业限制另核。本次不计算届满日，不重复登记。
