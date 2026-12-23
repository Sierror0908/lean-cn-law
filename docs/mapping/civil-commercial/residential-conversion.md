## 住宅改经营性用房时，哪些业主须同意？

模块 `CnLaw.Semantics.CivilCommercial.Property.ResidentialConversion`，命名空间 `CnLaw.Semantics.ResidentialConversion`。

[民法典第279条](https://www.court.gov.cn/zixun/xiangqing/233181.html)（2020年5月28日通过）与[最高人民法院建筑物区分所有权司法解释](https://www.court.gov.cn/zixun/xiangqing/282621.html)第10、11条（2020年12月23日修正），上述文本自2021年1月1日起施行。限业主将住宅改为经营性用房，个案时间效力另核。

| 条款 | 核验范围与边界 | 定理 |
| --- | --- | --- |
| 解释第11条 | 本栋其他业主直接认定为有利害关系。区划内其他楼栋业主主张利害关系，须证明房屋价值、生活质量受到或可能受到不利影响。负有举证责任与举证充分分别核对。此路径未获证明时保留待核，不因此排除该业主。 | `interest_iff`、`same_building`、`outside_proof`、`unproven_interest` |
| 民法典第279条 | 完整非空名册中，每人须明确无利害关系或已有效同意，方可确认一致同意。一名有利害关系者明确反对即足以排除一致同意。名册缺漏而无明确反对时待核。 | `unanimity_iff`、`opposition_iff`、`empty_roll`、`incomplete_without_opposition` |
| 第279条其他条件 | 一致同意不能补足对法律、法规或管理规约的违反。 | `conditions_iff`、`covenant_still_binds` |
| 解释第10条 | 欠缺一致同意时，对利害关系业主提出的排除妨害、消除危险、恢复原状、赔偿损失逐项判断。多数同意抗辩不获支持。某人的同意状态待核不能直接当作反对。 | `remedies_iff`、`one_dissenter`、`missing_consent` |
| 法源定位 | 区分第10条两款的法律效果及第11条的举证问题。 | `provision_locations` |

名册完整性与非空是模型出具肯定结论的核证条件。空名册时保留未定，不裁断确实没有其他利害关系人时的法律效果。第11条的一条认定路径未满足，不当然排除其他证据。实际利害关系、有效同意、具体请求及损害额另核。
