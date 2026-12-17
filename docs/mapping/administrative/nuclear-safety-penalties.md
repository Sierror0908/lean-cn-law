## 《核安全法》第 77–89 条罚款数额专题（CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyPenalties.lean）

定位与认领：本模块与 `CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyCore.lean` 分工互补，同属认领 [#1249](https://github.com/lean-cn-law/lean-cn-law/issues/1249)，文本来源为仓内骨架 `CnLawNational/N/Administrative/S066/Part002.lean`（i_152–i_164），并与 `results/national_300_norms/numeric_penalty_catalog.jsonl` 中 `law_id = cn_04_066` 各行 `amt` 字段逐字交叉核对：单位罚款区间与责任人员个人区间三方一致、无偏差（偏差清单为空）。分类为 POSITIVE verification（正向核验），共 16 条公开定理。

| 法定条款项 / 问题组 | 建模符号 | 证明定理 |
|---|---|---|
| 单位罚款固定区间（分，1 万元 = 1,000,000 分）：标准档七条（第 78、81、84、85、87、88、89 条）同为 10 万–50 万元；第 77 条情节严重档 20 万–100 万元；第 79 条 100 万–500 万元为本章最高档；第 80 条情节严重档 50 万–200 万元；第 82 条 20 万–100 万元；第 83 条 50 万–100 万元。全章 sweep 结论：**无按营业额、违法所得或货值倍数计罚的倍数型罚款**，全部为固定金额区间（no multiplier fines） | `fineRangeFen` | `penalty_standard_tier_concrete`, `art77_fine_range_concrete`, `penalty_art79_unit_range_concrete`, `penalty_art80_range_concrete` |
| 第 86 条分档（第 77–89 条中唯一把罚款区间按「情节严重」分成上下限不同两档者）：非严重档 10 万–50 万元（即标准档，与 `fineRangeFen 86` 一致），严重档 50 万–200 万元；两档共享 50 万元（50000000 分）端点相接、构成连续阶梯，严重档上下限均高于非严重档，其两端数值与第 80 条区间一致（由 `art86_severe_raises_both_bounds` 与 `penalty_art80_range_concrete` 两条算例共同读出，不再单列「与第 80 条匹配」定理）。`severe`（情节严重）为外部认定事实 | `art86FineRangeFen` | `art86_nonsevere_standard_tier`, `art86_tier_shared_endpoint`, `art86_severe_raises_both_bounds` |
| 双轨个人罚款（仅第 79、82、83、84、87 条设有）：79 条 5 万–20 万元、82 条 10 万–20 万元、83 条 2 万–10 万元、84 条 2 万–10 万元、87 条 2 万–5 万元；五条个人上限均不超过单位下限（personal ≤ unit-min），其中第 82 条（20 万 = 20 万）与第 84 条（10 万 = 10 万）端点相接。无个人双轨的条文为第 77、78、80、81、85、86、88、89 条（`none`） | `responsiblePersonRangeFen` | `penalty_responsible_person_ranges_concrete`, `dual_track_personal_le_unit_min`, `penalty_art82_art84_endpoint_touch`, `penalty_no_personal_track_concrete` |
| 良构与章界：第 77–89 条单位区间及两档、五条个人区间均下限 ≤ 上限；本表只及第 77–89 条，第 75 条（处分）、第 76 条（治安管理处罚）、第 90 条均不在表内（`none`） | `fineRangeFen`, `responsiblePersonRangeFen` | `penalty_range_wellformed`, `penalty_out_of_chapter_none`, `penalty_art75_out_of_table`, `penalty_table_scope`, `responsible_track_requires_unit_track` |

**建模边界：**金额一律以「分」为整数，只固定法定上下限、不选择具体罚款额。触发与裁量条件不在本模块建模：第 77、80 条原触发语为「情节严重的」、第 88 条为「拒不改正的」、第 89 条为「可以处」裁量罚款，均为外部认定事实。
