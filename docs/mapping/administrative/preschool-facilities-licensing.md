---

## 学前教育法第25、26、29至31条 · 配套园建设、法人登记与变更终止

[法律原文](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_f87d2d6e02044a51a8298ef377cbe81b.html)（cn_04_080），2024-11-08 通过，2025-06-01 施行，2026-12-16 核对。

模块与命名空间 `CnLaw.Semantics.Administrative.Preschool.FacilitiesLicensing`。

| 条文与证明 | 前提、结论与边界 | 定理 |
| --- | --- | --- |
| [25](../../../CnLaw/Semantics/Administrative/Preschool/FacilitiesLicensing.lean#L42) | 县级以上地方政府按县域编制布局规划，普惠性幼儿园建设纳入统一规划，依法按非营利性教育用地供地，未擅自改变用途，合理确定普惠覆盖率。供地方式包括划拨等。其他条件齐备、是否擅改用途待查时，结果待定。 | `planning_iff`、`use_change_matters` |
| [26](../../../CnLaw/Semantics/Administrative/Preschool/FacilitiesLicensing.lean#L72) | 新建居住区等依法须配建的项目逐项对照首期建设的居住区。即使规划、设计、建设、验收四项同步，交付使用未同步仍不通过。 | `synchronization_iff`、`acceptance_without_delivery` |
| [26](../../../CnLaw/Semantics/Administrative/Preschool/FacilitiesLicensing.lean#L94) | 建设单位还须按规划标准配建，按规定作为公共服务设施移交地方政府并用于举办普惠性幼儿园。同步交付使用不证明已移交政府。 | `facility_iff`、`handover_still_needed` |
| [26](../../../CnLaw/Semantics/Administrative/Preschool/FacilitiesLicensing.lean#L117) | 第2款独立检查区域供给。现有普惠园不能满足适龄儿童需求而县政府未统筹解决，即使某个配建项目合规也能识别遗漏。新建、扩建、利用公共设施改建等可因地选择。 | `unmet_need_iff`、`project_and_region` |
| [29](../../../CnLaw/Semantics/Administrative/Preschool/FacilitiesLicensing.lean#L170) | 八项基本条件并列核查。第五项的卫生室、保健室可择一，不能取代园舍、安全设施设备、户外场地或第七项卫生评价。第八项保留其他法定条件。 | `conditions_iff`、`room_alternatives`、`room_cannot_replace_evaluation`、`neither_room` |
| [30](../../../CnLaw/Semantics/Administrative/Preschool/FacilitiesLicensing.lean#L207) | 以已核实事件序号核对法人登记在县级教育行政部门依法审批及取得办学许可证之后。登记顺序与较晚事件相同不满足严格在后，紧随其后即可。 | `CnLaw.Semantics.Administrative.Preschool.FacilitiesLicensing.registration_iff`、`registration_boundary`、`approval_alone_insufficient` |
| [31](../../../CnLaw/Semantics/Administrative/Preschool/FacilitiesLicensing.lean#L235) | 幼儿园变更或终止均查提前报告、向社会公告、依法办手续、妥善安置在园儿童。漏公告和安置待查得到不同结果。 | `transition_iff`、`notice_and_placement_distinct` |

核验以各阶段适用对象已确定为前提，合并字段须满足该项全部要求。同步、普惠性、当地覆盖率、人员及设施达标、有关规定要求的时间和全部安置情况由外部核定。已查明无其他适用设立条件时，第29条第八项满足，尚未核实时则待定。

第30条只核三件事都有记录时的顺序，事件序号须区分同日先后。顺序不清应补证，不从条件满足推定许可或登记有效。第31条不设全国统一提前天数。不含军队幼儿园和附设幼儿班的特殊适用问题。另参照[国务院办公厅配套幼儿园治理通知](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/201901/t20190122_367640.html)区分建设、移交与办园环节，未引入专项治理时限。
