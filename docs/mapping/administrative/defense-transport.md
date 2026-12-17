## 国防交通资源管控、储备调用报废、运输定价与法律责任

[《中华人民共和国国防交通法》](http://www.npc.gov.cn/npc/c2/c12435/c12488/201905/t20190521_270150.html)（全国目录 `cn_04_061`，2016 年 9 月 3 日第十二届全国人民代表大会常务委员会第二十二次会议通过、主席令第五十号公布，自 2017 年 1 月 1 日起施行，未作修正；经对照中国人大网公布文本与仓库固定镜像 `lexifina/china-law@8cfb75cf`，所引条文无异文）。[ReservesAndLiability.lean](../../../CnLaw/Semantics/Administrative/DefenseTransport/ReservesAndLiability.lean) 对该法八条核心可执行规则进行首次形式化建模与全称证明，见[条文登记](../../../data/semantic_coverage/defense-transport.json)。

| 依据 | 核验内容 | 代表定理 |
|---|---|---|
| 第 23 条第 2 款 | 国防交通工程设施改变用途或报废须由管理单位逐级上报，并经国家国防交通主管机构或其授权的国防交通主管机构批准；其他无权机关批准直接为否定 | `facility_disposal_authorized_iff`、`facility_disposal_other_agency_negated` |
| 第 39 条 | 公民和组织完成国防运输任务发生的费用，由使用单位按不低于市场价格（`marketPriceCents ≤ paidCents`，以分精确计量）支付；恰好等于市场价合规，少付 1 分即不合规 | `transport_fee_compliant_iff`、`transport_fee_exact_market_compliant`、`transport_fee_below_market_noncompliant` |
| 第 45 条第 2 款 | 占用作为国防交通控制范围的土地须同时取得县级以上国土资源、城乡规划与国防交通三部门批准；三项合取缺一不可，未知事实保持 `.undetermined` | `control_zone_occupation_authorized_iff`、`control_zone_any_negated_bars_occupation` |
| 第 53 条 | 中央储备由国家国防交通主管机构批准调用，地方储备由省级人民政府国防交通主管机构批准调用，不得跨级互代且省级以下无权批准；储存管理单位不得拒绝或者拖延执行调用指令 | `reserve_mobilization_tier_matched_iff`、`reserve_mobilization_cross_tier_and_lower_barred` |
| 第 54 条 | 储备物资改变用途或报废须同时具备三类法定事由之一且丧失储备价值；程序上须经同层级国防交通主管机构技术鉴定并审核，再报同层级财政部门审批，收益上缴本级国库 | `reserve_disposal_substantive_iff`、`reserve_disposal_approved_iff`、`reserve_disposal_cross_tier_finance_rejected` |
| 第 55 条 | 七类违法行为由县级以上交通主管部门或国防交通主管机构责令限期改正、对直接责任人员依法给予处分；有违法所得（`> 0`）时没收并处 1 倍至 5 倍罚款（闭区间）；造成财产损失的承担赔偿责任 | `art55_authority_competent_iff`、`art55_fine_band_positive_gain_iff`、`art55_positive_gain_boundary_cliff`、`art55_property_damage_compensation_iff` |
| 第 58 条第 2 款 | 政府或军队为国防目的运用军民交通运输资源运送人员、装备或物资。符合上述定义时，军队仅运用自身资源运输的，按中央军委有关规定执行。排除该例外后适用本法国防运输规则。 | `defense_transport_regime_law_iff`、`defense_transport_regime_cmc_carveout`、`defense_transport_regime_outside_iff`、`defense_transport_regime_undetermined_iff` |
| 第 59 条 | 与国防交通密切相关的信息设施、设备和专业保障队伍适用本法；国家对信息动员另有规定的，从其规定 | `info_facility_law_applies_iff`、`info_facility_special_rule_prevails` |

### 边界算例与如实揭示的规范张力

1. **金额临界边界（第 39 条、第 55 条）**：市场价格为 100.00 元（`10000` 分）时，支付 `10000` 分合规，支付 `9999` 分不合规；违法所得为 `1` 分时，罚款 `1` 分与 `5` 分均在法定闭区间内，`0` 分与 `6` 分均越界。
2. **无违法所得时的没收与罚款（第 55 条）**。当 `illegalGainCents = 0` 时，`art55_zero_illegal_gain_no_fine` 仅证明本条不触发没收违法所得和倍数罚款，也无替代性定额罚款。模型记录依法给予处分的要求，具体人员是否适用须另行核定，不能据此推断非公职人员免受处分。该情形属于立法技术瑕疵还是有意留白，留待法学复核。
3. **行为规范与处罚要件的主观不对称（第 53 条第 3 款 vs 第 55 条第 4 项）**：`reserve_negligent_delay_duty_sanction_gap` 证明储存管理单位非故意拖延执行储备物资调用指令时，已违反第 53 条第 3 款“不得拒绝或者拖延”的法定义务，但不落入第 55 条第 4 项“拒绝或者故意拖延”的行政处罚要件。
4. **控制范围土地擅自占用的罚则衔接（第 45 条第 2 款 vs 第 55 条）**：未经三部门批准擅自占用国防交通控制范围土地违反第 45 条第 2 款，但未被列入第 55 条七项行政违法清单；实践中是否转致《土地管理法》《城乡规划法》处理，留待法学复核。
5. **运输主体与未决事实（第 58 条第 2 款）**。民间组织为国防目的自行运送捐赠物资，未受政府或军队组织调度，不符合主体要件。同一运输由政府组织时，民间承运不影响主体要件成立。首句四要件中任一已核定为否即排除该定义。否则，要件或军队自运例外尚未核定时返回 `.undetermined`。

### 建模边界与配套规范核查说明

所有需外部认定的事实与批准状态均使用三值 `FactStatus`，不以否定代替未知。第 45 条第 2 款按原条文保留“国土资源主管部门”与“城乡规划主管部门”两项输入，2018 年国务院机构改革后相关职能整合至自然资源主管部门的实务承继由个案外部核定。第 39 条所指三部门具体费用支付办法、第 57 条治安管理处罚与刑事责任衔接以及《国防法》《国防动员法》特别动员程序均不在本模块内自动推定。
