## 食品重点液态食品道路散装运输许可、三方核验与无证罚款

[《中华人民共和国食品安全法》](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202603/t20260325_4565776.html)（`cn_04_052`）于2025-09-12第三次修正，[自2025-12-01施行](https://www.moe.gov.cn/jyb_xwfb/s6052/moe_838/202509/t20250916_1413570.html)。模块 `CnLaw.Semantics.Administrative.FoodSafety.LiquidFoodTransport`，命名空间 `CnLaw.Semantics.FoodSafety.LiquidFoodTransport`。下表仅列建模部分。全部7处引文均与官方网页、仓库固定镜像逐字核对一致。

| 条款 | 核验问题与边界 | 证明 |
| --- | --- | --- |
| 41(2) | 道路运输经营者从事重点液态食品道路散装运输，须同时具备专用运输容器、作业人员和管理制度等条件，并取得县级以上地方食品安全监管部门核发的准运证。目录依第41条第5款另行制定；“等”保留其他法定要求，不把明列三项当作全部条件。 | `permit_condition_iff`、`permit_missing_edges` |
| 41(3) | 发货方须实际查验承运人的准运证并实际实施运输容器核验；收货方须实际查验准运证、运输记录并实际实施铅封核验；承运人须在容器显著位置喷涂食品专用标识、按规定使用并及时清洗，且不得装运食品以外的其他物质。`containerChecked`、`sealChecked` 记录核验行为，`containerMeets`、`sealIntact` 分列客观状态：未核验不因容器合格或铅封完好而视为已核验，核验发现不合格或破损也不等于未核验。三类角色分别核验。 | `shipper_check_iff`、`shipper_unchecked_ne_established`、`shipper_check_edges`、`receiver_check_iff`、`receiver_unchecked_seal_ne_established`、`receiver_check_edges`、`carrier_practice_iff`、`carrier_nonfood_edge` |
| 41(4) | 任何单位和个人不得伪造、变造或者使用伪造、变造的重点液态食品道路散装运输记录、运输容器清洗凭证等单据。本款明列运输记录、运输容器清洗凭证；“等”按同类解释仅指向与道路散装运输直接相关的同类单据。四项中任一确证成立即不符合，四项均否定才符合，无确证但有未知则为未定。 | `document_compliance_iff`、`document_compliance_negated_iff`、`document_compliance_undetermined_iff` |
| 132(3) | 未取得准运证从事重点液态食品道路散装运输，须责令停止经营、没收违法所得，并处五万元以上五十万元以下罚款。罚款两端含本数，按分计为 5,000,000 至 50,000,000 分。违法事实和执法机关均确证时，缺少责令停止经营或没收违法所得，或罚款金额越界，即判不符合；违法事实或执法机关未确证时才为未定。 | `unlicensed_penalty_iff`、`unlicensed_penalty_negated_iff`、`unlicensed_penalty_edges` |

每次核对同一批运输。主体身份、货物是否列入重点液态食品目录、容器和人员是否符合要求、其他法定条件及证件真实性须外部核实。否定只否定所查条件，不能直接推出处罚成立或者免责。模型只核第41条第2至4款与第132条第3款，不涵盖第41条第1款食品相关产品许可、第5款目录制定程序及其他法律责任。