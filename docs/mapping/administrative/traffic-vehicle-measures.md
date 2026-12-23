## 扣车后何时应退还，哪些处罚可以当场决定？

模块 `CnLaw.Semantics.Administrative.RoadTraffic.VehicleMeasures`，命名空间 `CnLaw.Semantics.RoadTraffic.VehicleMeasures`。

[《中华人民共和国道路交通安全法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_79dc72ea621f4a9b8adec327abf5d0e1.html)（`cn_04_044`）第三次修正由[主席令第81号](https://yjglj.beijing.gov.cn/art/2021/4/29/art_9858_27506.html)于2021-04-29公布，当日施行。 引文依据仓内固定镜像 `CnLawNational/N/Administrative/S044/Part002.lean`。

| 条款 | 核验条件与边界 | 定理 |
| --- | --- | --- |
| 92(1)–(3) | 同一车次，公路客运超员或违规载货、货运超载或违规载客，任一成立且违法状态尚未消除，公安交管部门扣留机动车。已消除或两款行为均否，本依据不成立。行为成立但消除情况不明，待核。 | `load_hold_until_clearance` |
| 95(1) | 机动车上路，缺牌或其余标志、随车证件缺失事由任一成立，公安机关交通管理部门应扣车并通知。检验合格标志、保险标志、行驶证、驾驶证四项缺失按三值或合并。实际依本条扣车后，提供相应牌证、标志或补办手续即可触发及时退还义务。 | `traffic_hold_notice_test`, `traffic_return_95_test` |
| 96(4) | 实际依本条扣车后，提供相应合法证明或补办相应手续即可。对照两案均未补办，若一案材料齐备、另一案待核，前者应及时退还，后者待核。 | `traffic_return_96_test`, `traffic_distinct_release_evidence` |
| 97(1) | 非法安装警报器或标志灯具，任一成立即触发公安机关交通管理部门强制拆除、收缴并处罚款。以上、以下均含本数，金额为200至2000元。 | `traffic_equipment_measures`, `traffic_equipment_fine_bounds` |
| 97(1) | 分别核实警报器、标志灯具是否安装及是否合法。只拆除并收缴已装且安装违法的设备。警报器违法不消除标志灯具合法性待核的状态。逐类结果作为上一行的两项输入。 | `traffic_device_independence` |
| 98(1) | 所有人或管理人未按规定投保机动车第三者责任强制保险，公安机关交通管理部门扣车。复查时已依规投保，原扣车依据不再支持继续扣留。原未投保已确定而补投不明，继续扣留依据待核。 | `traffic_insurance_subject`, `traffic_insurance_recheck` |
| 100(1)–(2) | 驾驶拼装或已达报废标准的机动车上路，公安机关交通管理部门应收缴并强制报废。对该次驾驶人并处罚款和吊销驾驶证。身份待核不改变车辆判断。 | `traffic_scrapping_ground`, `traffic_driver_link` |
| 100(3) | 按第三款转引第一款处置方式的读法，出售时已达报废标准即收缴并强制报废，即使未上路。仅拼装不足。转引范围待法学复核。 | `traffic_sale_scrap_grounds`, `traffic_sale_without_road_use` |
| 107(1) | 只查交通警察对道路交通违法行为人单处罚款的情形。200元以下含本数，可当场决定并出具决定书。19999、20000、20001分依次符合、符合、超限。零值或缺值待核。 | `traffic_spot_amount_domain`, `traffic_spot_scope`, `traffic_spot_missing`, `traffic_spot_positive`, `traffic_spot_complete` |
| 97(1) / 107(1) | 两项金额条件仅在20000分相交。能否单处罚款须另核，不能由交点推定。 | `traffic_equipment_spot_intersection` |

每次只查一个依据。否定仅表示该条件不成立。扣车依据不符或未明时，退车判断待核。主体不符或未明时，投保扣车、驾驶人处罚和当场决定各自待核。模型不判断其他扣留依据、实际执行、保险罚款、出售所得没收及罚款、警告或决定书内容。

单处罚款是程序核验的场景约定。参照[《道路交通安全违法行为处理程序规定》第43条](https://www.gov.cn/gbgl/55a6e5a654ef414fa29fc5042dc3dd2a/files/5de4ee8170ae41958b5ae75f27734948.pdf#page=46)，吊销驾驶证应适用一般程序。因此第100条即使拟罚200元，也不能只看金额。模型独立核算金额，对并处情形返回未决，未实现一般程序判断。
