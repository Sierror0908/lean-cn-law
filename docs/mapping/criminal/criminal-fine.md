## 罚金分期执行与困难救济

[模型](../../../CnLaw/Semantics/Criminal/Sentencing/CriminalFine.lean) · [法源和输入边界](../../topics/criminal/criminal-fine.md)

| 条款 | 核验内容 | 定理 |
|---|---|---|
| 刑法第53条第1款、刑诉法解释第523条第1款 | 逐期到期与强制缴纳，同一执行阶段分别计算 | `due_positive_iff`、`expired_accounting`、`no_acceleration`、`compel_iff`、`no_arrears_iff` |
| 同上 | 强制后余额、主刑结束与多次追缴上限 | `follow_up`、`collect_exact`、`collect_conservation`、`completion_and_application` |
| 刑法第53条第2款、刑诉法解释第524条 | 申请举证、收件后一个月以内裁定、延期和减免的不同效果 | `review_duties`、`timely_iff`、`extension_preserves_debt`、`credit_exact` |
