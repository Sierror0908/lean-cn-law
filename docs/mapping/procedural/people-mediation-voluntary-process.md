---

## 人民调解法第3、17、18、23、26条 · 调解意愿、权利保障与调解不成后的告知

[法律原文](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201101/t20110101_781290.html)（cn_09_009），2010-08-28 通过、公布，2011-01-01 施行，2026-12-15 核对。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.VoluntaryProcess`，命名空间 `CnLaw.Semantics.PeopleMediation.VoluntaryProcess`。

| 条文 | 前提、结论与边界 | 定理 |
| --- | --- | --- |
| 18 | 适宜人民调解的纠纷，基层法院或公安机关可在受理前告知当事人向委员会申请。受理后不满足本条时点，适宜性未知则待定。有告知权限不能推导已有申请或主动启动。 | `referral_iff`、`before_acceptance`、`guidance_alone` |
| 17 | 先查申请或委员会主动提出，再依第3条第1项查各方自愿、平等。任一方明确拒绝即阻断。无明确拒绝、意愿待查时仍未定，委员会主动提出也须平等。 | `start_iff`、`refusal_prevails`、`silence_not_consent` |
| 23 | 核对能否选择或接受调解员，能否接受、拒绝、要求终止，能否要求公开或不公开，能否自主表达、自愿达成协议。不能要求终止或只能要求公开均不足以证明权利全受保障。 | `rights_iff`、`ending_protected`、`private_request_distinct` |
| 26 | 调解不成须终止并依法告知维权途径。分别识别已终止未告知、已告知未终止。调解不成尚待查、两事未做时，两项遗漏均未定。 | `pending_end_iff`、`pending_advice_iff`、`independent_duties` |
| 3 | 因调解阻止当事人依法维权可独立识别，即使未发生调解不成。 | `access_before_failure` |

仅核对同一民间纠纷各阶段的事实。未行使一项选择权不等于被剥夺，权利保障合取不要求同时作相反选择。保留提出公开或不公开要求的权利，不裁定相反要求如何协调。拒绝或要求终止不会自动把“调解不成”的证据补齐。

第26条所列仲裁、行政、司法等路径按争议适用的法律法规另核，不认定任一事项均可仲裁。未核组织、协议效力、特定行业程序或具体调解方案。
