---

## 《中华人民共和国民办教育促进法》终止事由、学生安置与清偿顺位

[法条原文](https://www.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620261.html)（`cn_04_040`，本版 2018-12-29 施行，2026-12-15 核对）。

模块 `CnLaw.Semantics.Administrative.PrivateEducation.SchoolClosure` · 命名空间 `CnLaw.Semantics.PrivateEducation.SchoolClosure`

先核查学校是否应当终止，再以实际终止的证据判断后果。第58条的三项组织者输出相互独立。若原因并存，保留各自结果，不裁定优先权。证据缺失保留未定。

[实施条例第50条](https://mzj.gz.gov.cn/attachment/7/7018/7018251/8876872.pdf#page=18)另列提前六个月发布拟终止公告、终止方案、许可证自然废止、申请破产清算及公告注销等事项，按具体情形另核。第59条仅对已核定适用该顺位的可分配财产算账，整数分一次分配至各档债权上限。担保、清算费用和同档分摊另核。非营利学校的剩余财产继续用于其他非营利性学校办学，营利学校适用公司法，此处只算余额。

| 条款 | 事实与前提 | 结论与边界 | 公开定理 |
|---|---|---|---|
| 第56条 | 依章程申请、审批、吊证、资不抵债及其影响 | 依章程申请须获批。吊证独立触发。资不抵债尚能继续办学时该项不触发。 | `grounds_iff`, `pending_request`, `revocation_suffices` |
| 第57条 | 有在校学生的学校终止 | 均须安置。实施义务教育时另须审批机关协助，学段未明仍须安置。 | `assistance_requires_placement`, `placement_without_assistance` |
| 第58条第2款 | 终止及原因已分别核实 | 自行要求、依法撤销、因资债原因不能继续办学分别对应学校、审批机关、法院。仅吊证不补足撤销证据。 | `cause_controls_organizer`, `unverified_annulment`, `debt_termination` |
| 第59条第1款 | 核定资金、退费、工资社保、其他债务 | 三档所得加余额等于资金。资金不超过应退费用时，后两档均为零。 | `funds_conserved`, `refund_shortfall` |
| 第59条第1款 | 其他债务为正 | 资金严格超过前两档才有第三档支付。只多一分则第三档得一分。 | `other_debt_positive`, `one_fen_for_other` |
| 第59条第2款 | 核对清偿后三档总额与资金 | 资金严格超过三档总额才有剩余财产。 | `surplus_iff` |
| 第60条 | 已注销，另查收证与销毁印章 | 两者缺一不可，已收证但销毁情况未知仍未定。 | `cancellation_alone`, `seal_evidence` |
