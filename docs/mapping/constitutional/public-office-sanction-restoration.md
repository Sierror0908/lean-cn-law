---

## 公职人员政务处分法 · 第四十九条改判纠错与第六十条恢复、补偿

[《中华人民共和国公职人员政务处分法》](https://flk.npc.gov.cn/)（施行日期 2020-07-01，现行有效文本 `cn_02_046`，核对日期 2026-12-15）。
模块 `CnLaw.Semantics.Constitutional.PublicOffice.SanctionRestoration`，命名空间 `CnLaw.Semantics.PublicOfficeRestoration`。关联[法学复核认领 #442](https://github.com/lean-cn-law/lean-cn-law/issues/442)。未修改既有 `PublicOffice/Restrictions.lean`。

| 条款 | 规则和证明范围 | 公开定理 |
|---|---|---|
| 第49条第1款 | 依法受到刑事责任追究触发给予政务处分的义务。 | `criminalSanction_iff` |
| 第49条第2款 | 依法受到行政处罚、应当给予政务处分并经立案调查核实后才具备处分依据。 | `adminSanction_iff` |
| 第49条第3款 | 已依前两款作出处分后，原生效裁判被依法改变且影响原处分时，应重新作出相应处理。 | `correctionRedetermination_iff` |
| 第60条第1款 | 处分变更且需调整时调整；撤销时恢复级别、薪酬待遇并安排职务、恢复名誉；错误没收追缴时返还、赔偿。 | `generalRemedy_iff`、`restorationDuty_iff`、`propertyReturn_iff` |
| 第60条第2款 | 薪酬待遇损失补偿限于第五十七条、第五十八条情形且处分被撤销或减轻。 | `remunerationCompensation_iff` |
| 第49、60条 | 第四十九条第三款纠错撤销、不属于第五十七或五十八条时，恢复义务成立而补偿触发条件否定；补发工资口径并列候选均标 `unverified`。 | `correction_revocation_without_57_58_compensation`、`remedy_boundaries`、`backPay_candidates_unverified_and_disagree` |

**合成对照**　仅依第四十九条第三款纠错撤销、不属于第五十七或第五十八条时，第六十条第一款的恢复义务成立，但第二款的薪酬损失补偿条件不成立；若同时属于第五十七或第五十八条并减轻处分，则补偿成立；未定情形保留未定。补发口径两个候选在第四十九条第三款纠错撤销时产生分歧。

**待复核**　第五十七条、第五十八条的具体事由未在本专题法源文本中展开，仅作外部事实输入。第六十条第一款“恢复薪酬待遇”是否当然包含补发被开除期间工资，与第二款补偿限定之间关系以两个 `Interpretation.Candidate` 并列记录，均标 `unverified`，不进入现行规则集；不擅自定性为立法瑕疵、解释空白或有意留白。防误报；不作为缺陷入库；待法学复核。
