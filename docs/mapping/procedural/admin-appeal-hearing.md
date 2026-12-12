## 行政诉讼法第八十六、八十七条的二审程序

[AdminAppealHearing](../../../CnLaw/Semantics/Procedural/AdministrativeLitigation/AdminAppealHearing.lean) 复用三值事实状态，限于依法受理的行政上诉。[法源和适用边界](../../topics/procedural/admin-appeal-hearing.md)

| 条款与核验内容 | 函数 | 定理 |
|---|---|---|
| 第八十六条的不开庭许可、任一新增事项阻断与仅新增理由 | `mayOmit` | `mayOmit_iff`、`hearingRequired_iff`、`newMatter_requires_hearing`、`groundsOnly` |
| 第八十六、八十七条的合议、全面审查与两种审理方式 | `check` | `check_iff`、`missingDuty_rejected`、`bothModes_iff`、`unresolved_iff` |
