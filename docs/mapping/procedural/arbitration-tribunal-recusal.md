---

## 仲裁法第42–49条 · 组庭、披露与回避

[法律原文](https://legalinfo.moj.gov.cn/pub/sfbzhfx/zt/2025nzt0120/xcgvxxddzcf/202509/t20250915_525094.html) · `cn_09_004` · 核对日期 2026-12-16

模块 `CnLaw.Semantics.Procedural.Arbitration.TribunalAndRecusal`，命名空间 `CnLaw.Semantics.Arbitration.TribunalAndRecusal`。

2025-09-12修订，2026-03-01施行。限同一境内普通机构仲裁的双方当事人和同一回避事由，不含第82、93、94条所涉特别情形。按适用仲裁规则另核选任程序、期限及约定效力。另参[司法部智慧普法平台所载披露制度说明](https://legalinfo.moj.gov.cn/pub/sfbzhfx/zt/2025nzt0120/xcgvxxddzcf/202509/t20250926_525580.html)。

事实未明时保留待定。第43条三人庭示例已核实双方各自选定一人或各自委托主任按规则指定一人，特别约定限双方各自选定仲裁员的情况。第47条只核对已开庭或确定开庭案件，申请时已经知道所述事由，事件顺序另核。第50条除名和第71条撤销裁决均另审。

| 条文与证明 | 结论和边界 | 定理 |
| --- | --- | --- |
| [42](../../../CnLaw/Semantics/Procedural/Arbitration/TribunalAndRecusal.lean#L33) | 独任或三人，三人另须有首席。人数合格不证明选法合格。 | `size_iff`、`count_edges` |
| [43](../../../CnLaw/Semantics/Procedural/Arbitration/TribunalAndRecusal.lean#L73) | 独任或普通第三名由双方共同选定或共同委托主任依规则指定。特别约定由两名仲裁员共同选定时从约定，第三名须任首席。已任首席时，约定待查且两条路径结果不同则待定。第三名未任首席时，即使约定待查也不符合。 | `CnLaw.Semantics.Arbitration.TribunalAndRecusal.sole_iff`、`third_special_iff`、`third_usual_iff`、`agreement_switch` |
| [44](../../../CnLaw/Semantics/Procedural/Arbitration/TribunalAndRecusal.lean#L107) | 规则期限内没有约定组成方式或选定人选，分别触发主任按规则确定或指定。未到期且未完成保留待定。 | `CnLaw.Semantics.Arbitration.TribunalAndRecusal.fallback_iff`、`vacancy_only` |
| [45](../../../CnLaw/Semantics/Procedural/Arbitration/TribunalAndRecusal.lean#L132) | 可能引发对独立性、公正性的合理怀疑时应及时向机构书面披露。另查机构有无书面通知当事人披露及组庭两项情况。 | `CnLaw.Semantics.Arbitration.TribunalAndRecusal.disclosure_iff`、`incomplete_forwarding` |
| [46](../../../CnLaw/Semantics/Procedural/Arbitration/TribunalAndRecusal.lean#L178) | 本人是当事人、代理人或其近亲属，有本案利害关系，其他关系可能影响公正，或私会、接受请客送礼，任一足以触发回避和申请权。披露不消除事由。 | `CnLaw.Semantics.Arbitration.TribunalAndRecusal.recusal_iff`、`private_meeting_suffices`、`disclosure_and_recusal` |
| [47](../../../CnLaw/Semantics/Procedural/Arbitration/TribunalAndRecusal.lean#L208) | 须说明理由，首次开庭前提出。首次开庭后才知可在末次开庭终结前提出，恰在终结时不在内。首次开庭中才知的归类如待核则保留待定。 | `challenge_iff`、`later_knowledge` |
| [48](../../../CnLaw/Semantics/Procedural/Arbitration/TribunalAndRecusal.lean#L229) | 已查明唯一决定主体。通常由机构主任决定，主任本人任仲裁员时，其回避由其他组成人员集体决定。 | `self_decision_excluded` |
| [49](../../../CnLaw/Semantics/Procedural/Arbitration/TribunalAndRecusal.lean#L249) | 因回避或其他原因不能履职均须补位。第2款限回避后已补位。当事人可请求重行，仲裁庭可准许或自行决定，请求和补位均不自动重启。 | `CnLaw.Semantics.Arbitration.TribunalAndRecusal.replacement_iff`、`no_automatic_restart` |
