## 价格法禁止行为、政府定价、两级价格干预与处罚结构（`CnLaw/Semantics/Economic/Price/Conduct.lean`）

模块 `CnLaw.Semantics.Economic.Price.Conduct`，命名空间 `CnLaw.Semantics.PriceConduct`

[形式化模型](../../../CnLaw/Semantics/Economic/Price/Conduct.lean)

本专题依据《中华人民共和国价格法》（1998 年 5 月 1 日施行，`cn_05_030`）第 14 条、第 18 条、第 23 条、第 30 条、第 31 条、第 39 条、第 40 条、第 41 条，把"哪些行为被禁止""什么情况下政府能定价""涨价时能用什么手段""罚到什么程度"四件事分开建。全部 57 条公开定理通过 Lean 4.36.0 内核编译，金额以人民币元为整数单位，倍数关系以 `Nat` 精确表达；条文引文、枚举与模型分别按 `@[legal_source]`、`@[legal_auxiliary]`、`@[legal_model]` 分类绑定。第 42 条（明码标价）已由 `FixedFines.Economic` 建模，本模块不重复。

| 条文 | 待澄清之处 | 核心定理 |
|---|---|---|
| 第 14 条第 1 款 | 八项列举中第（八）项是开放转致，援引"法律、行政法规禁止的其他不正当价格行为"，所以八项之和并不封闭；认定第（八）项必须先找到被援引的规定 | `all_eight_items_prohibited`、`item_eight_is_open_reference` |
| 第 14 条第（二）项 | 低价倾销带一项法定除外，只覆盖依法降价处理鲜活、季节性、积压商品；正常促销不当然享有除外。法定除外之外还要具备为排挤竞争对手或者独占市场、低价倾销、扰乱正常生产经营秩序并造成法定损害等要件，不凭低价本身直接认定 | `clearance_sale_is_not_dumping`、`non_clearance_below_cost_is_dumping`、`below_cost_without_statutory_effects_left_open`、`exception_is_clearance_only`、`three_clearance_kinds_covered` |
| 第 18 条 | 政府定价要两个条件同时成立：属于五类之一，并且"必要时"；"必要时"不是对五类的修饰，是独立启动条件。五类之外的暴涨不落入本条 | `listed_and_necessary_enables_government_price`、`necessity_is_separate_condition`、`outside_five_categories_never_government_priced` |
| 第 23 条 | 听证义务明文列举三类关系群众切身利益的政府价格，且发生在"制定"环节；可政府定价的稀缺商品未被明文列入，是否落入「等」字留为未定 | `hearing_scope_inside_government_scope`、`scarce_goods_priced_hearing_question_open`、`market_price_needs_no_hearing` |
| 第 30 条 | 触发条件含"有可能显著上涨"，预防性干预不需要等到价格上涨；主体是国务院和省级，省级要报备案，备案是事后程序而非批准 | `expected_rise_triggers_intervention`、`no_rise_no_intervention`、`province_may_intervene`、`city_level_may_not_intervene`、`filing_is_not_approval` |
| 第 31 条 | 紧急措施只有两项且无"等"字，属封闭列举；主体只有国务院，省级无权冻结价格；触发条件是价格总水平剧烈波动，单个商品暴涨不够 | `only_state_council_may_freeze`、`province_may_not_freeze`、`intervention_open_emergency_closed`、`single_goods_surge_is_not_emergency` |
| 第 39 条与第 40 条 | 两条处罚工具箱不同：第 39 条没有吊销营业执照，第 40 条有且由工商机关作出；第 40 条对无违法所得明文含警告；罚款均以违法所得五倍为上限，"五倍以下"含五倍，`fine_cap_positive_exact` 对任意正基数与任意拟罚额给出完整返回，`fine_cap_zero_undetermined` 对任意拟罚额固定零基数待定；第 40 条第 1 款后半段是处罚竞合让位条款，第 39 条没有 | `article39_cannot_revoke`、`article40_can_revoke`、`article40_has_warning_article39_not`、`article39_toolbox_has_no_warning_or_revocation`、`fine_cap_positive_exact`、`fine_cap_zero_undetermined`、`fine_at_five_times_allowed`、`fine_above_five_times_rejected`、`fine_cap_other_base_rejected`、`article40_may_defer` |
| 第 40 条第 2 款 | "全国性"与"省及省以下区域性"的认定分工只针对第（一）（二）项，其余各项不适用 | `collusion_needs_national_finding`、`only_first_two_items_have_scope_finding` |
| 第 41 条 | 退还多付价款与赔偿损失独立于行政处罚；没收、罚款不消灭退款义务，多付价款与损害是两笔；`refund_overcharge_exact` 与 `compensate_damage_exact` 对任意布尔事实给出完整返回，`refund_and_compensation_four_cases` 分别核验仅退款、仅损害、两者均无、两者并存 | `refund_overcharge_exact`、`compensate_damage_exact`、`refund_overcharge_follows_fact`、`compensate_damage_follows_fact`、`refund_and_compensation_four_cases`、`refund_survives_confiscation`、`overcharge_and_damage_are_additive`、`penalty_does_not_replace_refund` |

**规范边界与算例**：

- **第 30 条与第 31 条不是同一档权力。** 面对"某地蔬菜价格显著上涨"，省级政府可以限定差价率或利润率、规定限价、要求提价申报和调价备案，但只能采取这些干预措施，且须报国务院备案；它不能冻结价格。冻结价格要求"价格总水平出现剧烈波动等异常状态"，并且只能由国务院决定。条文里"等干预措施"留了开放端，"临时集中定价权限、部分或者全面冻结价格"没有留，因此两层工具箱的封闭程度不同。模型把这一点表达为 `intervention_open_emergency_closed`。
- **五倍上限的边界。** 违法所得 1,000 元时，罚款 5,000 元未逾本条五倍上限，5,001 元超出上限；`fine_cap_positive_exact` 证明任意正数违法所得都按五倍上限判断，`fine_cap_other_base_rejected` 固定违法所得 2 元、罚款 11 元被拒；没有违法所得时不存在基数，第 39 条改为可以处以罚款，第 40 条改为警告加可以并处罚款，倍数规则让位于定额裁量（`fine_cap_zero_undetermined` 对任意拟罚额保持未定，`no_gain_no_multiplier` 给出一例，不把零基数代入乘法）。
- **建模边界。** 第 14 条第（七）项"牟取暴利"的具体标准由部门规章和地方规定确定，第 23 条"等"字覆盖的价格范围也留给目录，模型只固化条文列举的部分，不推定这些开放端的内容。明码标价（第 42 条）与专项价格监督检查程序不在本模块范围。