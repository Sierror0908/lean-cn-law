## 涉农两部商事组织法在治理、收益分配、清算与救济上有哪些核心规则与边界分歧？

本专题补齐两部现行涉农商事组织法的全部剩余条文语义建模，并与既有农村集体经济组织与农民专业合作社专题形成全法闭合（两部法律合计新覆盖 103 条，覆盖后均达全法 100%）：

- [《中华人民共和国农村集体经济组织法》](http://www.npc.gov.cn/npc/c2/c30834/202406/t20240628_437883.html)（`cn_03_024`，2024 年 6 月 28 日通过，2025 年 5 月 1 日施行）：本次新增建模第 1–10、13–14、21、25、33–35、37–39、41–56、58–60、62–67 条（共 45 条；结合既有已覆盖的 22 条，合计 67/67 条）。
- [《中华人民共和国农民专业合作社法》](http://www.npc.gov.cn/npc/c2/c12435/201905/t20190521_275660.html)（`cn_03_021`，2017 年 12 月 27 日修订，2018 年 7 月 1 日施行）：本次新增建模第 1–11、13–19、21、23–24、29、32–35、37–43、45、48–50、52–55、57–59、61–74 条（共 58 条；结合既有已覆盖的 16 条，合计 74/74 条）。

全部法条引文逐字核对自固定镜像 `lexifina/china-law@8cfb75cf`，金额以整数“分”精确表示，涉及自然月与自然年的法定期限（联合社退社六个月、连续两年未经营吊销执照及施行日边界）全部采用 `CnLaw.Kernel.TimePeriod` 精确公历运算，不使用固定天数近似。未查明的外部事实统一保留三值状态（已证实、已否定、未核定），全部八个语义模块的三态规则出口均已补齐独立推导的否定充要或完整三态刻画定理（含《农民专业合作社法》第 17 条年度报告公示 `art17_annual_report_negated_iff`、`art17_annual_report_tristate_iff` 及各模块文末 `*_negated_iff` / `*_tristate_iff` 定理），防止待核事实被静默归入明确否定。

### 一、《中华人民共和国农村集体经济组织法》新增语义映射

模块命名空间前缀：`CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives`。

| 模块 | 条款 | 核验问题及改变结果的事实 | 核心证明 |
| --- | --- | --- | --- |
| `CollectiveFoundationAndMembers` | 第 1–10、13–14、21、25 条 | 乡镇/村/组三级区域组织要件、四项基本原则、十二项法定职能；特别法人登记与绝对不适用破产法、对外出资以出资额为限；集体财产保护与妇女平等权益五类禁止歧视事由；三级农业农村/乡镇监管与登记管辖分界；十项成员权利（仅第 7、9、10 项可依第 15 条授予非成员）与六项成员义务；法定名称字样与主要办事机构住所；变更登记与注销登记终止节点。 | `qualifiesAsCollectiveOrg_iff`、`collectiveFunctions_complete`、`art6_bankruptcy_always_excluded`、`art6_invested_liability_bounded`、`art8_listed_pretext_violates`、`art10_registration_competence_unique`、`art13_art15_core_member_rights_exclusive`、`art21_name_and_domicile_iff`、`art25_deregistration_required_for_termination` |
| `CollectiveGovernanceIntegrity` | 第 33–35、58 条 | 四类机构会议记录制作与保存；村党组织/村委会交叉任职许可与理事/财务/会计及其近亲属禁任监事回避；十项职务禁止行为及分层行政/民事/刑事责任；集体财产对外担保绝对无效。 | `art33_minutes_required_when_held`、`art34_barred_iff`、`art34_seniorManager_omission_gap`、`art35_fiduciary_iff`、`art58_guarantee_unconditionally_invalid`、`art58p2_vs_art57p1_bonaFide_divergence` |
| `CollectivePropertyAndDistribution` | 第 37–39、41–48 条 | 四类集体财产分类管理准据、非家庭承包土地经营、集体经营性建设用地优先保障与有偿流转、新型集体经济四类途径；第 42 条提取公积公益金后按量化份额精确有理数守恒分配；集体财产五项管理制度、严禁集体资金存入个人账户、财务定期及重大事项公布与理事会真实性保证、会前 10 日提供三类年度文件查阅、农业农村/乡镇审计与审计机关财政资金审计二元分界。 | `art37_regime_distinctions`、`art42_allocation_exact_conservation`、`art42_unquantified_zero_denominator_gap`、`art44_personal_account_always_violates`、`art46_ten_day_boundary`、`art47_audit_office_requires_fiscal_funds` |
| `CollectiveSupportAndRemedies` | 第 49–56、59–60、62–67 条 | 财政项目优先与四类重点扶助地区、税收优惠与公益村务支出成本列支、四类金融扶持、用地与耕地指标收益、人才培养与基础设施支持；第 56 条内部争议调解/农村土地承包仲裁/直接诉讼多轨救济与检察公益诉讼；第 60 条十人门槛与 15 日等待期双计日候选口径（计入首日 `15 ≤ d` 与不含首日 `15 < d` 在 `d = 15` 处分歧，对任意 `d` 与 `supervisoryStillNotSued` 三态全称锁定等待支两项输出并保留明确拒绝支，不裁断法定起算）的成员派生诉讼；地方政府非法干预上级责令改正、行政复议与行政诉讼；未设立时村委会/村民小组代行职能；施行前登记延续、产权改革已确认成员免重确认与 2025-05-01 施行边界。 | `art49_priority_project_iff`、`art56p1_arbitration_and_litigation_iff`、`art56p2_vs_art8p3_scope_asymmetry`、`art60_small_org_deadlock`、`art60_fifteen_day_boundary`、`art60_wait_branch_tri_state_iff`、`art60_refusal_branch_preserved`、`art60_supervisor_defendant_self_petition_gap`、`art64_reference_application_iff`、`art65_transitional_boundaries`、`art66_reform_member_exempt_boundary`、`art67_effective_date_boundary` |

### 二、《中华人民共和国农民专业合作社法》新增语义映射

| 模块 | 条款 | 核验问题及改变结果的事实 | 核心证明 |
| --- | --- | --- | --- |
| `CooperativeFoundationAndRegistration` | 第 1–11、13–18 条 | 互助性经济组织定义、四类业务范围、五项原则、五类法人责任财产、成员以“出资额 + 公积金份额”为限担责、禁止超章程无关活动、自愿设立或加入联合社、综合协调机制；货币与可估价可转让非货币出资及“禁债权充抵出资/禁出资抵销债务”双向禁令；设立大会全体设立人一致通过章程、十二项章程必备事项；七项登记材料、20 日办结、零登记收费与机构名称沿革；年度报告报送与社会公示完整三态刻画及对外投资有限责任。 | `art1_to_3_definition_iff`、`art4_principles_iff`、`art6_member_liability_bounded`、`art13_dual_setoff_prohibited`、`art14_charter_unanimity_iff`、`art15_charter_complete_iff`、`art16_twenty_day_and_zero_fee_boundaries`、`art16_agency_name_reform_divergence`、`art17_annual_report_iff`、`art17_annual_report_negated_iff`、`art17_annual_report_tristate_iff`、`art18_investment_liability_bounded` |
| `CooperativeMembersAndGovernance` | 第 19、21、23–24、29、32–35、37–38 条 | 公民与直接相关企事业单位/社会组织入社资格、禁止公共事务管理单位加入、已成立社入社复核第 20 条 80% 农民与单位上限；五项成员权利、五项义务与九项成员大会职权；超过 150 人设立成员代表大会时区分法定最低 51 人底线、10% 向下取整一般参考人数与取大值严格参考口径（对任意成员数 `n` 与代表数 `k` 全称证明上游规格与两个末端判定充要条件，复验 520/600/609 人对照与 151–509 人覆盖区间）；理事长/理事可兼经理但理事/经理/财务人员均不得兼监事、会议记录签名、同业竞业兼职禁止与执行相关公务人员全面禁任。 | `art19_public_affairs_unit_always_barred`、`art19_limitedCapacity_citizen_divergence`、`art24_admission_blocks_unit_cap_breach`、`art32_floor_overrides_ten_percent_band`、`art32_delegate_count_assessment_iff`、`art32_600_and_609_floor_vs_guideline_verification`、`art33_supervisor_incompatibility_barred`、`art33_art35_chair_may_be_manager_not_supervisor`、`art37_competingCoopDualOfficeBarred_tri_state_iff`、`art38_disqualifies_all_five_roles` |
| `CooperativeFinanceAndLiquidation` | 第 39–43、45、48–50、52–55 条 | 国务院财政部门财务会计制度、会前 15 日置备四类年度文件供查阅、成员与非成员交易分别核算（联动第 44 条零成员交易盈余分母为零空白）、公积金提取与量化、三项成员账户记载、内部与外部审计；四类解散事由（合并分立免清算）、15 日组建清算组与逾期申请法院指定、清算组职责、10 日通知/60 日公告及全员通知免公告例外、30/45 日债权申报与申报期禁清偿；资不抵债强制破产、国家财政直接补助财产清算锁定不得分给成员、清算成员故意或重大过失赔偿；破产财产在破产费用与共益债务后优先清偿农民成员破产前未结清交易款项。 | `art40_fifteen_day_boundary`、`art41_art44_separate_accounting_enables_zero_member_trade_surplus`、`art42_reserve_over_surplus_rejected`、`art48_merger_exempt_and_fifteen_day_boundary`、`art50_deadlines_waiver_and_moratorium`、`art52_insolvency_mandates_bankruptcy`、`art53_fiscal_subsidy_excluded_from_member_distribution`、`art55_waterfall_conserves_estate`、`art55_farmer_trade_claims_strict_priority` |
| `CooperativeFederationAndLiability` | 第 57–59、61–74 条 | 联合社法人登记类型、成员社仅以出资额担责（严格低于普通社“出资额 + 公积金份额”上限）、禁设成员代表大会、理事长与理事须由成员社选派且理事会可选设立、盈余分配与兜底适用；联合社退社“会计年度终了的六个月前”精确公历历月倒推及未设理事会时的受领机关空白；项目委托、四类优先扶助地区、政策/商业金融与农业互助保险、税收优惠、初加工农业用电与配套设施农用地管理、四类禁止侵害追责；虚假登记 5,000 元罚款上限与情节严重撤销吊销、连续两年未经营精确公历闰年吊销边界、虚假财务报告追责；国有农林牧渔场职工适用与 2018-07-01 施行边界。 | `art58_federation_cap_strictly_below_art6_when_reserve_positive`、`art59_representative_assembly_strictly_barred`、`art62_exact_calendar_six_months_boundary`、`art62_optional_board_recipient_gap`、`art68_electricity_and_land_iff`、`art70_fine_cap_and_escalation_boundaries`、`art71_exact_two_calendar_years_leap_boundaries`、`art73_state_farm_worker_iff`、`art74_effective_date_boundary` |

### 三、已证明的规范断裂、边界现象与待法学复核的解释分歧

所有机器证成的规范断裂与候选分歧均严格遵循反隐藏冲突原则，不擅自定性为终局法学结论，留待具备法学背景的复核者结合司法解释、部门规章与实务裁判作最终定性：

1. **《农村集体经济组织法》第 40 条与第 42 条未量化组织分配断裂**（`art42_unquantified_zero_denominator_gap`、`art42_literal_vs_patched_disagree`）：第 40 条仅授权“可以”量化经营性财产收益权，第 42 条却将剩余可分配收益分配系于量化份额。对任意正可分配收益且总量化份额为零的组织，字面分配因分母为零无法计算；模块另证均分兜底补丁的守恒性供修法对照。
2. **《农村集体经济组织法》第 60 条小规模组织派生诉讼死锁、监事自审分流空白与 15 日等待期计日候选分歧**（`art60_small_org_deadlock`、`art60_supervisor_defendant_self_petition_gap`、`art60_fifteen_day_boundary`、`art60_wait_branch_tri_state_iff`、`art60_refusal_branch_preserved`）：（a）完全民事行为能力成员总数少于 10 人时，任何合法子集均无法达到“十名以上”前置请求门槛；（b）第 1 款将监事列为潜在被告，第 2 款却只规定向“监事会或者监事”提交书面请求，未像《公司法》第 189 条设置向理事会交叉请求的通道；（c）第 3 款未明文规定收到书面请求当日是否计入十五日，并列计入首日（`15 ≤ d`）与不含首日相对日序（`15 < d`）两项 `unverified` 候选读法，在 `d = 15` 处形成非空真 `DisagreeOn` 留待法学复核，同时在等待支对任意整日差 `d` 与 `supervisoryStillNotSued` 三态（已起诉双否、未查明双未定、仍未起诉双肯定）全称锁定两项输出并保留明确拒绝即时起诉支。
3. **《农村集体经济组织法》第 34 条第 2 款主要经营管理人员回避遗漏**（`art34_seniorManager_omission_gap`）：第 35、58、60 条均并列规制理事会成员、监事与主要经营管理人员，第 34 条第 2 款禁任监事名单却仅列理事会成员、财务人员、会计人员及其近亲属，未列非理事的主要经营管理人员（待复核解释空白）。
4. **《农村集体经济组织法》第 58 条第 2 款担保无效与第 57 条第 1 款善意相对人保护张力**（`art58p2_vs_art57p1_bonaFide_divergence`）：负责人违规以集体财产提供担保且相对人善意时，第 58 条第 2 款字面宣告担保绝对无效，与第 57 条第 1 款但书保护善意相对人民事法律关系形成特别法优先边界对照。
5. **《农村集体经济组织法》第 56 条第 2 款与第 8 条第 3 款妇女权益救济范围不对称**（`art56p2_vs_art8p3_scope_asymmetry`）：第 8 条第 3 款禁止在“各项权益”中歧视妇女，第 56 条第 2 款检察公益诉讼触发条件字面仅写“确认农村集体经济组织成员身份时”，未明文涵盖成员确认后的收益或土地补偿费分配歧视（待复核解释空白）。
6. **《农民专业合作社法》第 16 条机构名称改革滞后**（`art16_agency_name_reform_divergence`）：条文仍沿用 2018 年机构改革前名称“工商行政管理部门”，现行登记职能已由市场监督管理部门承继。
7. **《农民专业合作社法》第 19 条限制民事行为能力公民资格分歧**（`art19_limitedCapacity_citizen_divergence`）：条文表述为“具有民事行为能力的公民”而非“完全民事行为能力”，对限制民事行为能力公民能否入社存在字面与体系限缩两种读法。
8. **《农民专业合作社法》第 32 条成员代表大会法定 51 人底线与 10% 一般比例口径区分及覆盖区间**（`art32_floor_overrides_ten_percent_band`、`art32_delegate_count_assessment_iff`、`art32_151_member_exceeds_one_third`、`art32_600_and_609_floor_vs_guideline_verification`）：超过 150 人即可设立代表大会，无例外法定最低人数恒为 51 人（与按总人数 10% 向下取整的一般参考人数及取大值严格参考口径分列输出，并对任意成员数 `n`、代表数 `k` 分别全称证明文字底线支等价于 `150 < n ∧ 51 ≤ k`、严格参考支等价于 `150 < n ∧ max 51 (n / 10) ≤ k`，复验 520 人选 52/50 人双真/双否及 600/609 人选 59 人分歧）；在 151 至 509 人整个区间内，法定 51 人底线恒严格高于 10% 向下取整一般比例（151 人时达 33.77%），且第 32 条未对代表大会独立规定表决门槛或附加表决权处理规则。
9. **《农民专业合作社法》第 37 条同业竞业兼职单向不对称**（`art37_incumbent_supervisor_compete_asymmetry`）：理事长、理事、经理不得兼任同业社的理事长、理事、监事、经理，但本社现任监事兼任同业社理事长或经理未落入前项字面受限主体。
10. **《农民专业合作社法》第 41 条与第 44 条零成员交易盈余衔接空白**（`art41_art44_separate_accounting_enables_zero_member_trade_surplus`）：第 41 条分别核算允许非成员服务产生正可分配盈余，全体成员交易量为零时第 44 条 60% 按成员交易量比例返还面临分母为零空白。
11. **《农民专业合作社法》第 59 条第 2 款与第 62 条联合社可选理事会退社受领空白**（`art62_optional_board_recipient_gap`）：第 59 条第 2 款允许联合社不设理事会，而第 62 条退社申请字面仅写“向理事会提出”且无章程例外条款，未设理事会时须依第 63 条转致第 25 条解释补缺。

**适用边界**　本专题所有模型均以现行有效成文法逐字原文为锚点，不代替行政机关登记审查、司法个案裁判或有权机关的正式法律解释；具体章程细则、地方性法规与配套财政税务规范需按个案另行核实。
