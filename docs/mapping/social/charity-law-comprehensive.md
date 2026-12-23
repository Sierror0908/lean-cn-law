## 中华人民共和国慈善法全法语义建模与反例证明

[《中华人民共和国慈善法》](https://mzt.fj.gov.cn/mgj/flfg/202409/t20240906_6513071.htm) · `cn_06_024` · 2023-12-29 修正，[2024-09-05 施行](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=99528)

本专题在既有四个慈善法模块（`Charity.Governance`、`Charity.Fundraising`、`Charity.DonationAgreement`、`Charity.FoundationSpending`，已覆盖 19 条）之外，于独立目录 `CnLaw/Semantics/Social/CharityLaw/` 下按章分设八个纯内核 Lean 4 模块，补齐全部剩余 106 条并深化 12 条的关键款项与边界争议（全法 125 条全覆盖），统一复用既有版别家族 `CnLaw.Semantics.CharityFundraising.family`（`.v2023`）。全部按月或按年计期的法定期间均调用 `CnLaw.Kernel.TimePeriod` 精确公历计算，金额均采用人民币整数“分”，无跳步占位（0 `sorry`）且不依赖外部数学库。

### 一、总则与慈善组织（`GeneralScope`）

模块 `CnLaw.Semantics.Social.CharityLaw.GeneralScope` · 覆盖第 1–8、10.2–3、11–13、14.1、15–20 条

| 条款项 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 1–2 | 明列慈善组织、捐赠人、志愿者、受益人四类受保护参与主体；自然人、法人和非法人组织开展慈善或相关活动适用本法，其他法律有特别规定时优先适用特别法。 | `participant_protection_iff`, `lex_specialis_overrides_general`, `special_law_triggers_deference` |
| 3–5 | 枚举六类法定慈善活动并标出第 41 条（第 1–3 项）与第 93 条（第 1–2 项）的转引分层；合法、自愿、诚信、非营利四项原则与四项禁止性红线须同时满足。 | `charity_activity_iff`, `charity_category_tier_split`, `conduct_compliance_iff`, `national_encouragement_iff` |
| 6–8 | 区分国务院民政部门全国主管、县级以上地方民政部门辖区主管、部门协同及仅在设有业务主管单位时触发的指导监督义务；每年 9 月 5 日“中华慈善日”经公历有效性校验；枚举基金会、社会团体、社会服务机构三类组织形式。 | `authority_supervising_unit_conditional`, `local_mca_requires_jurisdiction`, `china_charity_day_iff`, `charity_org_status_iff` |
| 10.2–3, 11–13 | 既设非营利组织申请认定为慈善组织基期为 20 日，经国务院民政部门批准最多延长 60 日（总计不超 80 日）；十项章程必备事项全称校核；内部治理与国家统一会计制度；年度双报告六项必备内容（含募捐成本与境外合作）。 | `recognition_ordinary_and_cap`, `recognition_extension_iff`, `charter_compliance_iff`, `governance_accounting_iff`, `annual_report_compliance_iff` |
| 14.1, 15, 16 | 关联方禁害三类法益、第 15 条三项活动红线；第 16 条以公历五年精确计算负责人禁任期，并列建模“自刑罚执行完毕之日起未逾五年”的字面口径与目的扩张口径，证成缓刑考验期/服刑期内的跨解释分歧（待法学复核线索 `0eeff64a2626`）。 | `related_party_harm_iff`, `art15_violation_iff`, `art16_probation_divergence_and_leap_calendar` |
| 17–20 | 五项应当终止事由（第 3 项“连续二年未从事慈善活动”经公历二年闰年边界证明：2023-03-01 至 2025-02-28 满 730 日仍未满二年）；终止后 30 日内成立清算组与法院指定兜底；证成第 18 条第 3 款在合格受让慈善组织集合为空时字面处置无解（待法学复核线索 `e7129b60f5b0`），并与《民法典》第 95 条近似公益兜底对照；行业组织职责与国务院制定具体办法授权。 | `art17_two_year_leap_calendar_boundary`, `liquidation_30day_and_court_fallback`, `art18_empty_recipient_deadlock`, `industry_assoc_duties_iff`, `state_council_rulemaking_iff` |

### 二、慈善募捐与慈善捐赠（`FundraisingAndDonations`）

模块 `CnLaw.Semantics.Social.CharityLaw.FundraisingAndDonations` · 覆盖第 21、22.2、23–25、27.2、28、31–38、39.2、40.2、41.2、42.1、43 条

| 条款项 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 21, 22.2, 23 | 区分公开募捐与定向募捐，双向刻画慈善组织与慈善宗旨双要件的成立与否定三态语义（保留待核态）；其他法律、行政法规授权公开募捐的非营利组织由县级以上民政部门直接发证；募捐箱与线下义演义卖跨原登记辖区须“确有必要”并报活动地县级以上民政部门备案，媒体发布及捐赠人捐赠不受地域限制。 | `fundraising_definition_iff`, `direct_cert_issuance_iff`, `territorial_offline_vs_media` |
| 24–25, 27.2, 28 | 募捐方案九项要素与事前备案（或第 73 条应急补办）；现场/载体显著位置五项公示；指定互联网公开募捐服务平台三项服务与三项禁令（不得无正当理由拒绝、不得收费、不得插播商业广告及链接）；媒体、网络服务商与电信运营商须同时验证登记证书与公募资格证书。 | `fundraising_plan_iff`, `onsite_publicity_iff`, `internet_platform_compliance_iff`, `media_verification_requires_both_certs` |
| 31–33 | 分别刻画第 31 条知情权与禁虚构欺诈、第 32 条禁摊派与禁妨碍公共秩序、第 33 条绝对禁止假借慈善名义或假冒慈善组织骗取财产。 | `art31_anti_deception_iff`, `art32_anti_apportionment_and_order_iff`, `art33_fake_charity_fraud_iff` |
| 34–38, 39.2, 40.2 | 自愿无偿赠与定义与双渠道捐赠；六类合法财产、实物使用价值与安全卫生环保标准、企业自有产品责任；经营性活动公益承诺三步义务（事前协议、事后履约、社会公开）；财政统一监（印）制票据与匿名/放弃记录；书面协议六项要素及禁止借慈善捐赠违规宣传烟草或禁宣产品。 | `art34_donation_voluntary_gratuitous_iff`, `donation_definition_and_channel_iff`, `physical_goods_require_standards`, `commercial_pledge_iff`, `receipt_branch_iff`, `written_agreement_contents_iff`, `prohibited_promotion_iff` |
| 41.2, 42.1, 43 | 针对互联网公开承诺捐赠后的经济恶化免除程序，并列建模捐赠人住所地、受赠慈善组织登记地、平台运营地三种“公开承诺捐赠地”解释，证成跨城场景下任意两解释存在分歧且无单一地点达成跨解释一致结论（待法学复核线索 `2cf832569d27`）；捐赠人查询复制权与慈善组织主动反馈义务；国有企业捐赠须经国资批准与备案。 | `art41_internet_venue_divergence`, `donor_feedback_independent_of_query`, `soe_donation_iff` |

### 三、慈善信托与慈善财产（`TrustsAndProperty`）

模块 `CnLaw.Semantics.Social.CharityLaw.TrustsAndProperty` · 覆盖第 44、45.2、46–47、49–55、57–61 条及民发〔2024〕76 号配套标准

| 条款项 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 44–47, 49–51 | 慈善信托四要件；未按第 45 条七日备案明确不享受税收优惠；委托人与受托人（含工作人员）利害关系人回避；受托人严格限定为慈善组织或信托公司；受托人至少每年一次向备案民政部门报告并公开；信托监察人以自己名义起诉权；第五章→慈善法其他条款→《信托法》三级适用顺位。 | `charity_trust_def_iff`, `trust_tax_gate_requires_timely_filing`, `trust_beneficiary_compliance_iff`, `non_statutory_trustee_rejected`, `trustee_annual_report_at_least_once`, `supervisor_independent_standing_iff`, `trust_cascade_partition` |
| 52–55, 57 | 三类慈善组织财产来源及全部用于慈善、严禁内部分配与侵占红线；不易储运实物拍卖变卖净收入核算（毛收入减必要费用）；复用内核表决原语精确刻画重大投资经决策机构全体组成人员三分之二以上同意（4 人机构 2 票未过、3 票通过，总人数为 0 失败关闭），排除政府资助财产、协议禁投财产及人员在被投企业兼职取酬；项目设计与跟踪监督。 | `art52_all_three_property_sources_covered`, `property_exclusivity_iff`, `inkind_auction_net_proceeds_iff`, `art55_major_investment_two_thirds_iff`, `project_management_iff` |
| 58–60 | 完整法源绑定下对比第 58 条项目结余“未规定或者未约定”字面析取与体系合取两种读法，证成单方有约定时直接分歧（待法学复核线索 `ef5a6e5e51ca`）；受益人选择公开公平公正与管理人员关联回避；受益人违约两阶救济（要求改正→拒不改正时解除协议并要求返还）。 | `art58_disjunctive_vs_conjunctive_divergence`, `art59_beneficiary_selection_iff`, `beneficiary_remedy_two_stage_iff` |
| 61 及民发〔2024〕76 号 | 补全第 61 条第 1 款特殊情况难以符合规定时向原登记民政部门报告并向社会公开说明的程序义务（不直接等同于自动实体豁免）与第 3 款单项捐赠协议优先路径（无单项协议约定时仅表示第 3 款路径未触发而非违约，存在单项协议约定时保留遵循/违约/待定三态）；精确建模民发〔2024〕76 号第 5、9、10 条四档全额比例标准，证成资金类慈善信托净资产在 100 万、500 万、1000 万元临界点增加 1 分时，最低年度支出分别骤降 1 万、5 万、10 万元，管理费用上限分别骤降 1 万、2.5 万、5 万元，且 1 万元以下管理费用豁免存在 1 分断崖（待法学复核）。 | `art61_escape_requires_both_report_and_public_notice`, `art61_escape_and_override_complete_iff`, `art61_single_agreement_three_states`, `art61_trust_spending_and_fee_cliffs`, `art61_trust_cash_schedule_complete` |

### 四、慈善服务与应急慈善（`ServicesAndEmergency`）

模块 `CnLaw.Semantics.Social.CharityLaw.ServicesAndEmergency` · 覆盖第 62–72、74 条

| 条款项 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 62–66 | 三类慈善服务提供模式（自行、志愿者、委托专长组织）；受益人与志愿者双重人格尊严与隐私保护；专门技能服务触发国家/行业标准及志愿者培训；招募信息全量公示与风险告知；实名登记与应志愿者要求无偿、如实出具志愿服务记录证明。 | `charity_service_def_iff`, `service_dignity_privacy_iff`, `specialized_skill_triggers_standards_and_training`, `volunteer_recruitment_mandatory_iff`, `volunteer_certificate_triggered_by_request` |
| 67–69 | 慈善组织按年龄、文化程度、技能和身体状况适配安排与志愿者服从管理培训双向义务；安排志愿者参与可能发生人身危险的服务前须先行购买人身意外伤害保险。 | `volunteer_fitness_and_discipline_iff`, `art68_volunteer_management_and_training_iff`, `hazardous_service_requires_prior_insurance` |
| 70–72, 74 | 重大突发事件政府协调机制四要素与社会力量有序参与；应急公开募捐在应急处置与救援阶段至少每五日公开一次接收情况（第 5 日合规、第 6 日超期，非应急阶段不触发五日频率）；县级以上便利条件与乡/村/居力所能及协助两级分工。 | `emergency_coord_iff`, `art71_charity_guided_participation_iff`, `art72_five_day_disclosure_iff`, `logistics_two_tier_iff` |

### 五、信息公开（`InformationDisclosure`）

模块 `CnLaw.Semantics.Social.CharityLaw.InformationDisclosure` · 覆盖第 75–82 条及《慈善组织信息公开办法》第 12–13 条

| 条款项 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 75–78 | 统一慈善信息平台四款体制；政府九类法定公开事项全称枚举；真实、完整、及时三要素；慈善组织基础信息与年报公开，证成财务会计报告强制审计仅适用于具有公开募捐资格的慈善组织。 | `unified_platform_duties_iff`, `gov_disclosure_all_nine_iff`, `disclosure_quality_iff`, `art78_audit_only_for_public_fundraising_charities` |
| 79 | 采用精确公历月计算六个月与三个月周期，证成 2025-01-01 至 2025-07-01 虽达 181 天仍未超过六个公历月（固定 180 天近似会误触发阶段公开），2025-07-02 方超过六个月；并列对比第 79 条逗号作用域字面读法与《慈善组织信息公开办法》第 12–13 条（所有公开募捐与项目结束后三个月内均须公开）。 | `art79_calendar_six_months_and_companion_resolution` |
| 80–82 | 定向募捐向捐赠人及时告知；向受益人告知资助标准、流程与规范；第 82 条涉国家秘密、商业秘密、个人隐私及捐赠人/信托委托人不同意公开的识别联系信息绝对禁止公开，优先阻断一般公开义务。 | `art80_targeted_notice_iff`, `art81_beneficiary_notice_iff`, `art82_confidentiality_overrides_general_disclosure` |

### 六、促进措施（`PromotionMeasures`）

模块 `CnLaw.Semantics.Social.CharityLaw.PromotionMeasures` · 覆盖第 83–102 条

| 条款项 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 83–90 | 发展规划、需求信息与跨部门共享机制；慈善组织、慈善信托（受第 45 条七日备案门禁制约）与受益人税收优惠及部门及时办理；企业公益捐赠超当年限额部分顺次结转以后三个纳税年度并全称证成总额守恒与第 4 年失效；境外捐赠物资减免关税和进口环节增值税。 | `gov_planning_sharing_iff`, `art84_cross_dept_info_sharing_required`, `art85_unfiled_trust_does_not_trigger_tax_handling`, `art86_charity_org_tax_preference_iff`, `art87_carryforward_conservation`, `art87_overseas_goods_iff`, `trust_tax_preference_gated_by_art45`, `art89_beneficiary_tax_preference_iff`, `art90_timely_tax_procedure_iff` |
| 91–93 | 四类非货币财产权利转让免征行政事业性费用仅限“向慈善组织捐赠”（排除直接向受益人捐赠）；三类特殊优惠领域枚举；慈善服务设施用地严格限定于第 3 条第 1–2 项（排除第 3–6 项）且非经法定程序不得改变用途。 | `art91_direct_donation_not_fee_exempt`, `art92_special_incentive_iff`, `art93_land_strictly_limited_to_art3_items_1_and_2` |
| 94–102 | 金融支持、政府购买服务须对象合格且依法公开、社区慈善、学校教学与媒体公益宣传、社会场所支持；捐赠人冠名权须经受益人同意且法定需批准的从其规定；表彰、信用激励与涉外捐赠合作批准备案程序。 | `art94_financial_service_support_iff`, `art95_gov_purchase_requires_procurement_disclosure`, `art96_community_charity_support_iff`, `art97_school_and_media_obligations`, `art98_venue_facilitation_iff`, `art99_naming_requires_beneficiary_consent_and_approval`, `art100_commendation_eligibility_iff`, `art101_credit_incentive_inclusion_iff`, `art102_overseas_requires_approval_and_filing` |

### 七、监督管理与附则（`SupervisionAndEnforcement`）

模块 `CnLaw.Semantics.Social.CharityLaw.SupervisionAndEnforcement` · 覆盖第 103–108、122–125 条

| 条款项 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 103–105 | 县级以上民政部门五项监管措施枚举、约谈与联合调查；第 104 条第 1 款第 4 项查询金融账户须经本级政府批准，且字面仅列慈善组织而未列慈善信托受托人（待法学复核）；第 105 条检查调查人员不得少于二人且须出示合法证件与通知书。 | `art103_supervision_iff`, `art104_account_query_approval_and_trustee_asymmetry`, `art105_at_least_two_officers_iff` |
| 106–108 | 信用记录覆盖慈善组织、负责人与慈善信托受托人并公开，第三方评估四维度并公开；行业自律规范；普遍投诉举报及时调查处理与社会舆论监督。 | `art106_credit_and_eval_iff`, `art107_self_regulation_iff`, `art108_complaint_channel_iff` |
| 122–125 | 城乡社区组织、单位互助互济严格限于本社区、本单位内部；非慈善组织开展力所能及慈善活动；第 124 条个人求助真实性义务与国务院民政部门指定求助平台查验公开义务（明示不直接适用第 114 条互联网公募平台罚则，属授权另行制定具体管理办法的有意留白）；第 125 条 2016 原施行日与 2024-09-05 修正施行日分期边界。 | `art122_mutual_aid_strictly_internal`, `art123_other_org_charity_iff`, `art124_platform_duties_and_art114_separation`, `art125_temporal_phases_boundary` |

### 八、法律责任（`LegalLiability`）

模块 `CnLaw.Semantics.Social.CharityLaw.LegalLiability` · 覆盖第 109–121 条

| 条款项 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 109–110 | 第 109 条三类严重违法及情节严重吊销；第 110 条第 1 款九项违法及逾期停业整改、第 2 款涉密转致；针对第 110 条第 3 款“有前两款规定的情形，经依法处理后一年内再出现前款规定的情形”中的“前两款”与“前款”跨款指代不对称，结合精确公历一年窗口证成字面读法与体系读法在第 1 款一年内再犯时直接分歧（待法学复核）。 | `art109_serious_triggers_revocation`, `art110_para3_qiankuan_vs_qianliangkuan_divergence` |
| 111–113 | 六项违法募捐退还收缴及吊销公募证后精确公历五年禁申期；第 112 条直接责任人员 2–20 万元罚款与情节严重 1–5 年管理人员禁任期（并证成第 110 条第 1 款首违时组织无罚款而个人字面即处 2–20 万元罚款的裁量不对称）；第 113 条擅自公募情节严重罚款与假冒慈善骗财归公安机关查处。 | `art111_five_year_reapply_bar_calendar`, `art112_fine_bounds_and_org_personal_asymmetry`, `art113_fine_requires_serious` |
| 114–118 | 第 114 条指定平台责令改正限省级以上民政、取消指定专属国务院民政，未经指定平台由县级以上民政会同网信与工信处理；第 115–117 条对比骗税须情节严重吊销与危安直接强制吊销；第 118 条慈善信托五项封闭罚则与 2–20 万元个人罚款（同时证成第 48 条受托人变更七日重备未列入第 118 条封闭清单）。 | `art114_provincial_and_state_council_competence`, `art115_overdue_stop_activity_iff`, `art116_vs_art117_revocation_threshold`, `art117_national_security_mandatory_revocation_iff`, `art118_closed_list_and_fine_bounds` |
| 119–121 | 慈善服务致第三人损害时慈善组织对外担责且仅对志愿者故意或重大过失享有追偿权（一般过失不得追偿），志愿者因不可抗力受损触发适当补偿；公职人员六类失职追责；治安管理处罚与刑事责任衔接。 | `art119_ordinary_negligence_no_recourse_and_force_majeure`, `art120_official_sanction_iff`, `art121_bridge_iff` |

### 模型边界与复核说明

本专题全部模型均属单部法律静态规则与多解释对照形式化，不替代个案事实认定、行政处罚裁量权基准（如民发〔2025〕61 号）或有权机关正式解释。文中涉及的第 16 条第 2 项缓刑期空档、第 18 条第 3 款无合格受让人空白、第 41 条第 2 款互联网承诺报告地连接点分歧、第 58 条“或者”德摩根冲突、第 61 条第 4 款配套民发〔2024〕76 号全额阶梯断崖、第 104 条第 1 款第 4 项金融账户查询主体不对称、第 110 条第 3 款“前两款/前款”跨款指代不对称、以及第 118 条未涵摄第 48 条变更重备义务，均诚实保留为待人工法学复核线索，区分立法技术瑕疵、待补解释空白与立法有意留白。独立的 `corpus/` 逐条语料入库、逐条原文—规则机器核验（NormVerify）与专家法学复核待后续开展；本批全部 255 处已登记法律引文与 5 处 `.pending` 配套规范引文的仓内基线对照与固定镜像锚点详列于第九节。

### 九、全量法源引文程序化对读台账（118 条登记条款 + 跨条/跨法引证 / 260 处引文）

以下台账由程序遍历本 PR 全部新增 `.lean` 模块中的法源引文构造项生成（口径可复现：按源码非注释区法源引文出现次数计，共 **255 处**已登记成文法引文，对应 **251 组**去重条款项锚点与本 PR 全部 **118 条**新登记条款；另含 **5 处**明确隔离的 `.pending` 配套规范背景引文），并与仓库既有 `CnLawNational/N/` 逐款规范文本、`results/national_300_norms/numeric_penalty_catalog.jsonl`、`reports/national_300_skeleton_index.json` 及 `corpus/catalog/mirror_8cfb75c.json` 固定镜像哈希（提交 `8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`）逐一比对：**仓内既有基线范围内零字符实质偏差（0 处误引）**。

#### 1. 仓内基线与固定镜像哈希锚点

| 法律编号 | 法律名称 | 仓内规范文本路径 | 骨架索引锚点 | 固定镜像目录锚点与全文 SHA-256（`8cfb75cfc5`） |
|---|---|---|---|---|
| `cn_06_024` | 慈善法 | `CnLawNational/N/Social/S024/Part001.lean`、`Part002.lean` | `reports/national_300_skeleton_index.json:4126` | `corpus/catalog/mirror_8cfb75c.json:2842` · `567dcc395e59dcbc4db0b4ee76f979d691b7f807b50e3d22fe398f7c1855d61a` |
| `cn_03_001` | 民法典（跨法对照） | `CnLawNational/N/CivilCommercial/S001/Part002.lean` | `reports/national_300_skeleton_index.json:990` | `corpus/catalog/mirror_8cfb75c.json:3098` · `326230a203be22abd8c7f14235a117b80018bbdb9f97288c69f5c0345b9cdbe5` |

#### 2. 分类统计汇总（按核验层级）

| 核验分级 | 处数 | 占比（已登记引文） | 口径说明 |
|---|---:|---:|---|
| 仓内逐字一致（`in-repo verbatim exact`） | 145 | 56.9% | 引文与仓内 `CnLawNational/N/` 对应款引文字符串逐字一致（含完整条款或精确子句摘录） |
| 仓内标点/分句归一一致（`in-repo punctuation/split normalized`） | 29 | 11.4% | 仓内 `CnLawNational/N/` 将同款拆为多条规范或省略末句号/换行，合并后全部汉字与数字零偏差 |
| 仓内骨架引导句/结构化字段一致（`in-repo skeleton lead/structured field`） | 41 | 16.1% | 仓内 `CnLawNational/N/` 原文引证列存引导句，各分项全文已结构化收载于同条 `content`/`conditions` 字段且零偏差 |
| 仓内引导句 + 固定镜像分项全文（`skeleton lead + pinned mirror`） | 35 | 13.7% | 仓内 `CnLawNational/N/` 精确收载该款引导句（以冒号结尾），分项全文锚定至固定镜像 `lexifina/china-law@8cfb75cfc5`（无仓内第二副本） |
| 仓内核心句 + 固定镜像全款全文（`skeleton partial + pinned mirror`） | 5 | 2.0% | 仓内 `CnLawNational/N/` 精确收载该款核心规范句，同款其余句子锚定至固定镜像 `lexifina/china-law@8cfb75cfc5` |
| **已登记成文法引文小计** | **255** | **100.0%** | **仓内直接验证闭合 215/255 处，固定镜像补全 40/255 处，仓内基线实质误引 0 处** |
| 配套行政法规/规章引文（`.pending`） | 5 | 另计 | 显式标注 `.pending` 未登记键，仅作外部背景对照，不计入上述已登记全国法律引文口径 |

按模块可复现计数：`GeneralScope.lean`（54）、`FundraisingAndDonations.lean`（32）、`TrustsAndProperty.lean`（34）、`ServicesAndEmergency.lean`（18）、`InformationDisclosure.lean`（25）、`PromotionMeasures.lean`（28）、`SupervisionAndEnforcement.lean`（20）、`LegalLiability.lean`（49）；合计 260 处（已登记 255 处 + 配套 `.pending` 5 处）。

- **语料载体与未登记配套键透明披露**：仓库 `corpus/` 目录与 `scripts/norm_verify_registrations.json` 目前尚未收录 `cn_06_024` 逐条 Markdown 正文与 `complete_text` 机器核验登记（留待后续语料入库专票推进）。但在本 PR 固定头树内，已可对 `255` 处已登记全国法律引文（`254` 处 `cn_06_024` + `1` 处 `cn_03_001` 民法典第 95 条）完成全量程序化对照：`215/255` 处在仓内 `CnLawNational/N/Social/S024/Part001–002.lean` 与 `CnLawNational/N/CivilCommercial/S001/Part002.lean` 直接闭合（145 处逐字一致 + 29 处分句/标点归一 + 41 处骨架引导句/结构化字段，0 处误引），同时 `results/national_300_norms/numeric_penalty_catalog.jsonl` 另交叉覆盖本批 118 条中的 `27` 条（共 `41` 行）；余 `40/255` 处（35 处分项与 5 处多句款）仓内已核引导句或核心句、分项/同款余文锚定至固定镜像 `lexifina/china-law@8cfb75cfc5`（`corpus/catalog/mirror_8cfb75c.json:2842`，SHA-256 `567dcc395e59dcbc4db0b4ee76f979d691b7f807b50e3d22fe398f7c1855d61a`）。另有 `5` 处配套规范引文（`TrustsAndProperty.lean:805,735,738` 民发〔2024〕76 号第 5、9、10 条；`InformationDisclosure.lean:318,285` 民政部令第 61 号第 12、13 条）显式以未登记 `.pending` 键承载，仅作外部配套背景对照。

#### 3. 固定镜像补全项及外部配套引文明细

| 模块与行号 | 法律与条款项 | 核验分级 | 仓内部分锚点 | 固定镜像锚点与说明 |
|---|---|---|---|---|
| `FundraisingAndDonations.lean:133` | `cn_06_024` 第 23 条第 1.2 款/项 | 引导句+镜像分项 | `S024/Part001.lean:43` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `FundraisingAndDonations.lean:134` | `cn_06_024` 第 23 条第 1.3 款/项 | 引导句+镜像分项 | `S024/Part001.lean:43` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `FundraisingAndDonations.lean:135` | `cn_06_024` 第 23 条第 1.4 款/项 | 引导句+镜像分项 | `S024/Part001.lean:43` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `FundraisingAndDonations.lean:217` | `cn_06_024` 第 24 条第 1 款/项 | 核心句+镜像全款 | `S024/Part001.lean:45` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `FundraisingAndDonations.lean:223` | `cn_06_024` 第 73 条第 1 款/项 | 核心句+镜像全款 | `S024/Part001.lean:121` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `FundraisingAndDonations.lean:528` | `cn_06_024` 第 36 条第 1 款/项 | 核心句+镜像全款 | `S024/Part001.lean:61` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `PromotionMeasures.lean:117` | `cn_06_024` 第 85 条第 2 款/项 | 核心句+镜像全款 | `S024/Part002.lean:13` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `SupervisionAndEnforcement.lean:92` | `cn_06_024` 第 104 条第 1.1 款/项 | 引导句+镜像分项 | `S024/Part002.lean:37` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `SupervisionAndEnforcement.lean:94` | `cn_06_024` 第 104 条第 1.2 款/项 | 引导句+镜像分项 | `S024/Part002.lean:37` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `SupervisionAndEnforcement.lean:96` | `cn_06_024` 第 104 条第 1.3 款/项 | 引导句+镜像分项 | `S024/Part002.lean:37` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `SupervisionAndEnforcement.lean:98` | `cn_06_024` 第 104 条第 1.4 款/项 | 引导句+镜像分项 | `S024/Part002.lean:37` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `SupervisionAndEnforcement.lean:100` | `cn_06_024` 第 104 条第 1.5 款/项 | 引导句+镜像分项 | `S024/Part002.lean:37` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `SupervisionAndEnforcement.lean:408` | `cn_06_024` 第 124 条第 1 款/项 | 核心句+镜像全款 | `S024/Part002.lean:67` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:85` | `cn_06_024` 第 109 条第 1.1 款/项 | 引导句+镜像分项 | `S024/Part002.lean:46` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:86` | `cn_06_024` 第 109 条第 1.2 款/项 | 引导句+镜像分项 | `S024/Part002.lean:46` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:158` | `cn_06_024` 第 110 条第 1.1 款/项 | 引导句+镜像分项 | `S024/Part002.lean:47` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:159` | `cn_06_024` 第 110 条第 1.2 款/项 | 引导句+镜像分项 | `S024/Part002.lean:47` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:160` | `cn_06_024` 第 110 条第 1.3 款/项 | 引导句+镜像分项 | `S024/Part002.lean:47` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:161` | `cn_06_024` 第 110 条第 1.4 款/项 | 引导句+镜像分项 | `S024/Part002.lean:47` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:162` | `cn_06_024` 第 110 条第 1.5 款/项 | 引导句+镜像分项 | `S024/Part002.lean:47` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:163` | `cn_06_024` 第 110 条第 1.6 款/项 | 引导句+镜像分项 | `S024/Part002.lean:47` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:164` | `cn_06_024` 第 110 条第 1.7 款/项 | 引导句+镜像分项 | `S024/Part002.lean:47` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:165` | `cn_06_024` 第 110 条第 1.8 款/项 | 引导句+镜像分项 | `S024/Part002.lean:47` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:166` | `cn_06_024` 第 110 条第 1.9 款/项 | 引导句+镜像分项 | `S024/Part002.lean:47` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:301` | `cn_06_024` 第 111 条第 1.1 款/项 | 引导句+镜像分项 | `S024/Part002.lean:50` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:302` | `cn_06_024` 第 111 条第 1.2 款/项 | 引导句+镜像分项 | `S024/Part002.lean:50` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:303` | `cn_06_024` 第 111 条第 1.3 款/项 | 引导句+镜像分项 | `S024/Part002.lean:50` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:304` | `cn_06_024` 第 111 条第 1.4 款/项 | 引导句+镜像分项 | `S024/Part002.lean:50` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:305` | `cn_06_024` 第 111 条第 1.5 款/项 | 引导句+镜像分项 | `S024/Part002.lean:50` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:306` | `cn_06_024` 第 111 条第 1.6 款/项 | 引导句+镜像分项 | `S024/Part002.lean:50` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:632` | `cn_06_024` 第 118 条第 1.1 款/项 | 引导句+镜像分项 | `S024/Part002.lean:60` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:633` | `cn_06_024` 第 118 条第 1.2 款/项 | 引导句+镜像分项 | `S024/Part002.lean:60` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:634` | `cn_06_024` 第 118 条第 1.3 款/项 | 引导句+镜像分项 | `S024/Part002.lean:60` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:635` | `cn_06_024` 第 118 条第 1.4 款/项 | 引导句+镜像分项 | `S024/Part002.lean:60` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:636` | `cn_06_024` 第 118 条第 1.5 款/项 | 引导句+镜像分项 | `S024/Part002.lean:60` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:770` | `cn_06_024` 第 120 条第 1.1 款/项 | 引导句+镜像分项 | `S024/Part002.lean:63` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:771` | `cn_06_024` 第 120 条第 1.2 款/项 | 引导句+镜像分项 | `S024/Part002.lean:63` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:772` | `cn_06_024` 第 120 条第 1.3 款/项 | 引导句+镜像分项 | `S024/Part002.lean:63` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:773` | `cn_06_024` 第 120 条第 1.4 款/项 | 引导句+镜像分项 | `S024/Part002.lean:63` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `LegalLiability.lean:774` | `cn_06_024` 第 120 条第 1.5 款/项 | 引导句+镜像分项 | `S024/Part002.lean:63` | `mirror_8cfb75c.json:2842`（`567dcc395e59...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `TrustsAndProperty.lean:805` | `.pending mca_2024_76` 第 5 条第 1 款 | 配套 `.pending` | 无（未入国家目录） | 外部配套规范《关于慈善信托年度支出和管理费用的规定》（2024-12-18），仅作辅助对照 |
| `TrustsAndProperty.lean:808` | `.pending mca_2024_76` 第 9 条第 1 款 | 配套 `.pending` | 无（未入国家目录） | 外部配套规范《关于慈善信托年度支出和管理费用的规定》（2024-12-18），仅作辅助对照 |
| `TrustsAndProperty.lean:811` | `.pending mca_2024_76` 第 10 条第 1 款 | 配套 `.pending` | 无（未入国家目录） | 外部配套规范《关于慈善信托年度支出和管理费用的规定》（2024-12-18），仅作辅助对照 |
| `InformationDisclosure.lean:318` | `.pending mca_order_61` 第 12 条第 1 款 | 配套 `.pending` | 无（未入国家目录） | 外部配套规范《慈善组织信息公开办法》（2018-08-06），仅作辅助对照 |
| `InformationDisclosure.lean:321` | `.pending mca_order_61` 第 13 条第 1 款 | 配套 `.pending` | 无（未入国家目录） | 外部配套规范《慈善组织信息公开办法》（2018-08-06），仅作辅助对照 |

#### 4. 逐条引文对读总表（覆盖全部新登记条款及跨条引证）

| 法律与条号 | 源码引文位置与款项 | 核验分级 | 仓内规范锚点（`CnLawNational/N`） | 罚则语料对照（`numeric_penalty_catalog.jsonl`） | 登记定理 / 说明 |
|---|---|---|---|---|---|
| `cn_06_024` 第 1 条 | `GeneralScope.lean:70` (p.1) | 逐字一致 | `S024/Part001.lean:8` | — | `participant_protection_iff` |
| `cn_06_024` 第 2 条 | `GeneralScope.lean:113` (p.1) | 逐字一致 | `S024/Part001.lean:9` | — | `lex_specialis_overrides_general` |
| `cn_06_024` 第 3 条 | `GeneralScope.lean:172` (p.1), `GeneralScope.lean:176` (p.1.1), `GeneralScope.lean:177` (p.1.2), `GeneralScope.lean:178` (p.1.3), `GeneralScope.lean:179` (p.1.4), `GeneralScope.lean:180` (p.1.5), `GeneralScope.lean:181` (p.1.6) | 逐字一致 / 引导句/结构化字段 | `S024/Part001.lean:10` | — | `charity_activity_iff` |
| `cn_06_024` 第 4 条 | `GeneralScope.lean:274` (p.2), `GeneralScope.lean:277` (p.1) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:12`, `S024/Part001.lean:11` | — | `conduct_compliance_iff` |
| `cn_06_024` 第 5 条 | `GeneralScope.lean:307` (p.1) | 逐字一致 | `S024/Part001.lean:13` | — | `national_encouragement_iff` |
| `cn_06_024` 第 6 条 | `GeneralScope.lean:341` (p.2), `GeneralScope.lean:344` (p.1) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:15`, `S024/Part001.lean:14` | — | `authority_supervising_unit_conditional` |
| `cn_06_024` 第 7 条 | `GeneralScope.lean:391` (p.1) | 逐字一致 | `S024/Part001.lean:16` | `:4985` | `china_charity_day_iff` |
| `cn_06_024` 第 8 条 | `GeneralScope.lean:415` (p.2), `GeneralScope.lean:440` (p.1) | 逐字一致 | `S024/Part001.lean:18`, `S024/Part001.lean:17` | — | `charity_org_status_iff` |
| `cn_06_024` 第 10 条 | `GeneralScope.lean:469` (p.2), `GeneralScope.lean:472` (p.3) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:21`, `S024/Part001.lean:22` | `:4946`, `:4947`, `:4948` | `recognition_ordinary_and_cap` |
| `cn_06_024` 第 11 条 | `GeneralScope.lean:603` (p.1), `GeneralScope.lean:606` (p.1.1), `GeneralScope.lean:607` (p.1.2), `GeneralScope.lean:608` (p.1.3), `GeneralScope.lean:609` (p.1.4), `GeneralScope.lean:610` (p.1.5), `GeneralScope.lean:611` (p.1.6), `GeneralScope.lean:612` (p.1.7), `GeneralScope.lean:613` (p.1.8), `GeneralScope.lean:614` (p.1.9), `GeneralScope.lean:615` (p.1.10) | 逐字一致 / 引导句/结构化字段 | `S024/Part001.lean:23` | — | `charter_compliance_iff` |
| `cn_06_024` 第 12 条 | `GeneralScope.lean:684` (p.1), `GeneralScope.lean:687` (p.2) | 逐字一致 | `S024/Part001.lean:24`, `S024/Part001.lean:25` | — | `governance_accounting_iff` |
| `cn_06_024` 第 13 条 | `GeneralScope.lean:721` (p.1) | 分句/标点归一 | `S024/Part001.lean:26` | — | `annual_report_compliance_iff` |
| `cn_06_024` 第 14 条 | `GeneralScope.lean:786` (p.1) | 逐字一致 | `S024/Part001.lean:27` | — | `related_party_harm_iff` |
| `cn_06_024` 第 15 条 | `GeneralScope.lean:813` (p.1) | 分句/标点归一 | `S024/Part001.lean:29` | — | `art15_violation_iff` |
| `cn_06_024` 第 16 条 | `GeneralScope.lean:843` (p.1), `GeneralScope.lean:846` (p.1.1), `GeneralScope.lean:847` (p.1.2), `GeneralScope.lean:848` (p.1.3), `GeneralScope.lean:849` (p.1.4) | 逐字一致 / 引导句/结构化字段 | `S024/Part001.lean:30` | `:4957` | `art16_probation_divergence_and_leap_calendar` |
| `cn_06_024` 第 17 条 | `GeneralScope.lean:969` (p.1), `GeneralScope.lean:972` (p.1.1), `GeneralScope.lean:973` (p.1.2), `GeneralScope.lean:974` (p.1.3), `GeneralScope.lean:975` (p.1.4), `GeneralScope.lean:976` (p.1.5) | 逐字一致 / 引导句/结构化字段 | `S024/Part001.lean:31` | `:4958` | `art17_two_year_leap_calendar_boundary` |
| `cn_06_024` 第 18 条 | `GeneralScope.lean:1046` (p.2), `GeneralScope.lean:1049` (p.1), `GeneralScope.lean:1050` (p.4), `GeneralScope.lean:1098` (p.3) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:33`, `S024/Part001.lean:32`, `S024/Part001.lean:35`, `S024/Part001.lean:34` | `:4959` | `art18_empty_recipient_deadlock` |
| `cn_06_024` 第 19 条 | `GeneralScope.lean:1143` (p.2), `GeneralScope.lean:1146` (p.1) | 逐字一致 | `S024/Part001.lean:37`, `S024/Part001.lean:36` | — | `industry_assoc_duties_iff` |
| `cn_06_024` 第 20 条 | `GeneralScope.lean:1170` (p.1) | 逐字一致 | `S024/Part001.lean:38` | — | `state_council_rulemaking_iff` |
| `cn_06_024` 第 21 条 | `FundraisingAndDonations.lean:65` (p.2), `FundraisingAndDonations.lean:68` (p.1), `FundraisingAndDonations.lean:83` (p.1) | 逐字一致 | `S024/Part001.lean:40`, `S024/Part001.lean:39` | — | `fundraising_definition_iff` |
| `cn_06_024` 第 22 条 | `FundraisingAndDonations.lean:103` (p.2) | 逐字一致 | `S024/Part001.lean:42` | `:4960`, `:4961` | `direct_cert_issuance_iff` |
| `cn_06_024` 第 23 条 | `FundraisingAndDonations.lean:129` (p.1), `FundraisingAndDonations.lean:132` (p.1.1), `FundraisingAndDonations.lean:133` (p.1.2), `FundraisingAndDonations.lean:134` (p.1.3), `FundraisingAndDonations.lean:135` (p.1.4), `FundraisingAndDonations.lean:162` (p.2) | 逐字一致 / 引导句/结构化字段 / 引导句+镜像分项 / 分句/标点归一 | `S024/Part001.lean:43`, `S024/Part001.lean:44` | — | `territorial_offline_vs_media` |
| `cn_06_024` 第 24 条 | `FundraisingAndDonations.lean:217` (p.1), `FundraisingAndDonations.lean:220` (p.2) | 核心句+镜像全款 / 逐字一致 | `S024/Part001.lean:45`, `S024/Part001.lean:46` | — | `fundraising_plan_iff` |
| `cn_06_024` 第 25 条 | `FundraisingAndDonations.lean:304` (p.1) | 逐字一致 | `S024/Part001.lean:47` | — | `onsite_publicity_iff` |
| `cn_06_024` 第 27 条 | `FundraisingAndDonations.lean:335` (p.2) | 分句/标点归一 | `S024/Part001.lean:51` | — | `internet_platform_compliance_iff` |
| `cn_06_024` 第 28 条 | `FundraisingAndDonations.lean:361` (p.1) | 逐字一致 | `S024/Part001.lean:52` | — | `media_verification_requires_both_certs` |
| `cn_06_024` 第 31 条 | `FundraisingAndDonations.lean:402` (p.1) | 分句/标点归一 | `S024/Part001.lean:56` | — | `art31_anti_deception_iff` |
| `cn_06_024` 第 32 条 | `FundraisingAndDonations.lean:405` (p.1) | 逐字一致 | `S024/Part001.lean:57` | — | `art32_anti_apportionment_and_order_iff` |
| `cn_06_024` 第 33 条 | `FundraisingAndDonations.lean:408` (p.1) | 逐字一致 | `S024/Part001.lean:58` | — | `art33_fake_charity_fraud_iff` |
| `cn_06_024` 第 34 条 | `FundraisingAndDonations.lean:475` (p.1) | 逐字一致 | `S024/Part001.lean:59` | — | `art34_donation_voluntary_gratuitous_iff` |
| `cn_06_024` 第 35 条 | `FundraisingAndDonations.lean:478` (p.1) | 逐字一致 | `S024/Part001.lean:60` | — | `donation_definition_and_channel_iff` |
| `cn_06_024` 第 36 条 | `FundraisingAndDonations.lean:528` (p.1), `FundraisingAndDonations.lean:555` (p.2), `FundraisingAndDonations.lean:558` (p.3) | 核心句+镜像全款 / 逐字一致 | `S024/Part001.lean:61`, `S024/Part001.lean:62`, `S024/Part001.lean:63` | — | `physical_goods_require_standards` |
| `cn_06_024` 第 37 条 | `FundraisingAndDonations.lean:602` (p.1) | 逐字一致 | `S024/Part001.lean:64` | — | `commercial_pledge_iff` |
| `cn_06_024` 第 38 条 | `FundraisingAndDonations.lean:633` (p.1) | 分句/标点归一 | `S024/Part001.lean:65` | — | `receipt_branch_iff` |
| `cn_06_024` 第 39 条 | `FundraisingAndDonations.lean:672` (p.2) | 逐字一致 | `S024/Part001.lean:67` | — | `written_agreement_contents_iff` |
| `cn_06_024` 第 40 条 | `FundraisingAndDonations.lean:696` (p.2) | 逐字一致 | `S024/Part001.lean:69` | — | `prohibited_promotion_iff` |
| `cn_06_024` 第 41 条 | `FundraisingAndDonations.lean:732` (p.2), `FundraisingAndDonations.lean:735` (p.1.1) | 逐字一致 / 引导句/结构化字段 | `S024/Part001.lean:71`, `S024/Part001.lean:70` | — | `art41_internet_venue_divergence` |
| `cn_06_024` 第 42 条 | `FundraisingAndDonations.lean:834` (p.1) | 逐字一致 | `S024/Part001.lean:72` | — | `donor_feedback_independent_of_query` |
| `cn_06_024` 第 43 条 | `FundraisingAndDonations.lean:855` (p.1) | 逐字一致 | `S024/Part001.lean:74` | — | `soe_donation_iff` |
| `cn_06_024` 第 44 条 | `TrustsAndProperty.lean:68` (p.1) | 逐字一致 | `S024/Part001.lean:75` | — | `charity_trust_def_iff` |
| `cn_06_024` 第 45 条 | `TrustsAndProperty.lean:100` (p.2), `TrustsAndProperty.lean:103` (p.1), `PromotionMeasures.lean:128` (p.2) | 逐字一致 | `S024/Part001.lean:77`, `S024/Part001.lean:76` | `:4982`, `:4984` | `trust_tax_gate_requires_timely_filing` |
| `cn_06_024` 第 46 条 | `TrustsAndProperty.lean:155` (p.2), `TrustsAndProperty.lean:158` (p.1) | 逐字一致 | `S024/Part001.lean:79`, `S024/Part001.lean:78` | — | `trust_beneficiary_compliance_iff` |
| `cn_06_024` 第 47 条 | `TrustsAndProperty.lean:188` (p.1) | 逐字一致 | `S024/Part001.lean:80` | — | `non_statutory_trustee_rejected` |
| `cn_06_024` 第 49 条 | `TrustsAndProperty.lean:233` (p.2), `TrustsAndProperty.lean:236` (p.1) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:83`, `S024/Part001.lean:82` | — | `trustee_annual_report_at_least_once` |
| `cn_06_024` 第 50 条 | `TrustsAndProperty.lean:294` (p.2), `TrustsAndProperty.lean:297` (p.1) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:85`, `S024/Part001.lean:84` | — | `supervisor_independent_standing_iff` |
| `cn_06_024` 第 51 条 | `TrustsAndProperty.lean:342` (p.1) | 逐字一致 | `S024/Part001.lean:86` | — | `trust_cascade_partition` |
| `cn_06_024` 第 52 条 | `TrustsAndProperty.lean:376` (p.1), `TrustsAndProperty.lean:379` (p.1.1), `TrustsAndProperty.lean:380` (p.1.2), `TrustsAndProperty.lean:381` (p.1.3) | 逐字一致 / 引导句/结构化字段 | `S024/Part001.lean:87` | — | `art52_all_three_property_sources_covered` |
| `cn_06_024` 第 53 条 | `TrustsAndProperty.lean:403` (p.1), `TrustsAndProperty.lean:406` (p.2) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:88`, `S024/Part001.lean:89` | — | `property_exclusivity_iff` |
| `cn_06_024` 第 54 条 | `TrustsAndProperty.lean:449` (p.2), `TrustsAndProperty.lean:452` (p.1) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:91`, `S024/Part001.lean:90` | — | `inkind_auction_net_proceeds_iff` |
| `cn_06_024` 第 55 条 | `TrustsAndProperty.lean:499` (p.1), `TrustsAndProperty.lean:502` (p.2) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:92`, `S024/Part001.lean:93` | `:4962` | `art55_major_investment_two_thirds_iff` |
| `cn_06_024` 第 57 条 | `TrustsAndProperty.lean:571` (p.1), `TrustsAndProperty.lean:574` (p.2) | 逐字一致 | `S024/Part001.lean:95`, `S024/Part001.lean:96` | — | `project_management_iff` |
| `cn_06_024` 第 58 条 | `TrustsAndProperty.lean:608` (p.1) | 分句/标点归一 | `S024/Part001.lean:97` | — | `art58_disjunctive_vs_conjunctive_divergence` |
| `cn_06_024` 第 59 条 | `TrustsAndProperty.lean:634` (p.1) | 分句/标点归一 | `S024/Part001.lean:98` | — | `art59_beneficiary_selection_iff` |
| `cn_06_024` 第 60 条 | `TrustsAndProperty.lean:661` (p.2), `TrustsAndProperty.lean:664` (p.1) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:100`, `S024/Part001.lean:99` | — | `beneficiary_remedy_two_stage_iff` |
| `cn_06_024` 第 61 条 | `TrustsAndProperty.lean:730` (p.1), `TrustsAndProperty.lean:733` (p.2), `TrustsAndProperty.lean:736` (p.3), `TrustsAndProperty.lean:802` (p.4) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:101`, `S024/Part001.lean:102`, `S024/Part001.lean:103`, `S024/Part001.lean:104` | `:4954`, `:4955` | `art61_trust_spending_and_fee_cliffs` |
| `cn_06_024` 第 62 条 | `ServicesAndEmergency.lean:60` (p.2), `ServicesAndEmergency.lean:63` (p.1), `ServicesAndEmergency.lean:80` (p.1) | 逐字一致 | `S024/Part001.lean:106`, `S024/Part001.lean:105` | — | `charity_service_def_iff` |
| `cn_06_024` 第 63 条 | `ServicesAndEmergency.lean:108` (p.1) | 分句/标点归一 | `S024/Part001.lean:107` | — | `service_dignity_privacy_iff` |
| `cn_06_024` 第 64 条 | `ServicesAndEmergency.lean:141` (p.1), `ServicesAndEmergency.lean:144` (p.2) | 逐字一致 | `S024/Part001.lean:108`, `S024/Part001.lean:109` | — | `specialized_skill_triggers_standards_and_training` |
| `cn_06_024` 第 65 条 | `ServicesAndEmergency.lean:192` (p.1), `ServicesAndEmergency.lean:195` (p.2) | 逐字一致 | `S024/Part001.lean:110`, `S024/Part001.lean:111` | — | `volunteer_recruitment_mandatory_iff` |
| `cn_06_024` 第 66 条 | `ServicesAndEmergency.lean:234` (p.1) | 分句/标点归一 | `S024/Part001.lean:112` | — | `volunteer_certificate_triggered_by_request` |
| `cn_06_024` 第 67 条 | `ServicesAndEmergency.lean:275` (p.1) | 逐字一致 | `S024/Part001.lean:113` | — | `volunteer_fitness_and_discipline_iff` |
| `cn_06_024` 第 68 条 | `ServicesAndEmergency.lean:278` (p.1) | 逐字一致 | `S024/Part001.lean:114` | — | `art68_volunteer_management_and_training_iff` |
| `cn_06_024` 第 69 条 | `ServicesAndEmergency.lean:318` (p.2), `ServicesAndEmergency.lean:321` (p.1) | 逐字一致 | `S024/Part001.lean:116`, `S024/Part001.lean:115` | — | `hazardous_service_requires_prior_insurance` |
| `cn_06_024` 第 70 条 | `ServicesAndEmergency.lean:363` (p.1) | 逐字一致 | `S024/Part001.lean:117` | — | `emergency_coord_iff` |
| `cn_06_024` 第 71 条 | `ServicesAndEmergency.lean:366` (p.1), `ServicesAndEmergency.lean:369` (p.2) | 逐字一致 | `S024/Part001.lean:118`, `S024/Part001.lean:119` | — | `art71_charity_guided_participation_iff` |
| `cn_06_024` 第 72 条 | `ServicesAndEmergency.lean:416` (p.1) | 分句/标点归一 | `S024/Part001.lean:120` | `:4956` | `art72_five_day_disclosure_iff` |
| `cn_06_024` 第 73 条 | `FundraisingAndDonations.lean:223` (p.1) | 核心句+镜像全款 | `S024/Part001.lean:121` | `:4950` | 跨条/跨法引证（不重复登记） |
| `cn_06_024` 第 74 条 | `ServicesAndEmergency.lean:487` (p.1) | 分句/标点归一 | `S024/Part001.lean:122` | — | `logistics_two_tier_iff` |
| `cn_06_024` 第 75 条 | `InformationDisclosure.lean:69` (p.4), `InformationDisclosure.lean:72` (p.1), `InformationDisclosure.lean:74` (p.2), `InformationDisclosure.lean:77` (p.3) | 逐字一致 | `S024/Part001.lean:126`, `S024/Part001.lean:123`, `S024/Part001.lean:124`, `S024/Part001.lean:125` | — | `unified_platform_duties_iff` |
| `cn_06_024` 第 76 条 | `InformationDisclosure.lean:118` (p.1), `InformationDisclosure.lean:121` (p.1.1), `InformationDisclosure.lean:122` (p.1.2), `InformationDisclosure.lean:123` (p.1.3), `InformationDisclosure.lean:124` (p.1.4), `InformationDisclosure.lean:125` (p.1.5), `InformationDisclosure.lean:126` (p.1.6), `InformationDisclosure.lean:127` (p.1.7), `InformationDisclosure.lean:128` (p.1.8), `InformationDisclosure.lean:129` (p.1.9) | 逐字一致 / 引导句/结构化字段 | `S024/Part001.lean:127` | — | `gov_disclosure_all_nine_iff` |
| `cn_06_024` 第 77 条 | `InformationDisclosure.lean:185` (p.1) | 逐字一致 | `S024/Part001.lean:128` | — | `disclosure_quality_iff` |
| `cn_06_024` 第 78 条 | `InformationDisclosure.lean:212` (p.2), `InformationDisclosure.lean:215` (p.1) | 逐字一致 | `S024/Part001.lean:130`, `S024/Part001.lean:129` | — | `art78_audit_only_for_public_fundraising_charities` |
| `cn_06_024` 第 79 条 | `InformationDisclosure.lean:286` (p.2), `InformationDisclosure.lean:289` (p.1), `InformationDisclosure.lean:292` (p.3) | 逐字一致 | `S024/Part001.lean:132`, `S024/Part001.lean:131`, `S024/Part001.lean:133` | `:4951`, `:4952` | `art79_calendar_six_months_and_companion_resolution` |
| `cn_06_024` 第 80 条 | `InformationDisclosure.lean:358` (p.1) | 逐字一致 | `S024/Part001.lean:134` | — | `art80_targeted_notice_iff` |
| `cn_06_024` 第 81 条 | `InformationDisclosure.lean:387` (p.1) | 逐字一致 | `S024/Part001.lean:135` | — | `art81_beneficiary_notice_iff` |
| `cn_06_024` 第 82 条 | `InformationDisclosure.lean:419` (p.1) | 逐字一致 | `S024/Part002.lean:8` | — | `art82_confidentiality_overrides_general_disclosure` |
| `cn_06_024` 第 83 条 | `PromotionMeasures.lean:68` (p.1), `PromotionMeasures.lean:71` (p.2) | 逐字一致 | `S024/Part002.lean:9`, `S024/Part002.lean:10` | — | `gov_planning_sharing_iff` |
| `cn_06_024` 第 84 条 | `PromotionMeasures.lean:74` (p.1) | 逐字一致 | `S024/Part002.lean:11` | — | `art84_cross_dept_info_sharing_required` |
| `cn_06_024` 第 85 条 | `PromotionMeasures.lean:117` (p.2), `PromotionMeasures.lean:120` (p.1) | 核心句+镜像全款 / 逐字一致 | `S024/Part002.lean:13`, `S024/Part002.lean:12` | — | `art85_unfiled_trust_does_not_trigger_tax_handling` |
| `cn_06_024` 第 86 条 | `PromotionMeasures.lean:123` (p.1) | 逐字一致 | `S024/Part002.lean:14` | — | `art86_charity_org_tax_preference_iff` |
| `cn_06_024` 第 87 条 | `PromotionMeasures.lean:209` (p.1), `PromotionMeasures.lean:241` (p.2) | 分句/标点归一 / 逐字一致 | `S024/Part002.lean:15`, `S024/Part002.lean:16` | `:4981` | `art87_carryforward_conservation` |
| `cn_06_024` 第 88 条 | `PromotionMeasures.lean:125` (p.1) | 逐字一致 | `S024/Part002.lean:17` | — | `trust_tax_preference_gated_by_art45` |
| `cn_06_024` 第 89 条 | `PromotionMeasures.lean:131` (p.1) | 逐字一致 | `S024/Part002.lean:18` | — | `art89_beneficiary_tax_preference_iff` |
| `cn_06_024` 第 90 条 | `PromotionMeasures.lean:133` (p.1) | 逐字一致 | `S024/Part002.lean:19` | — | `art90_timely_tax_procedure_iff` |
| `cn_06_024` 第 91 条 | `PromotionMeasures.lean:267` (p.1) | 逐字一致 | `S024/Part002.lean:20` | — | `art91_direct_donation_not_fee_exempt` |
| `cn_06_024` 第 92 条 | `PromotionMeasures.lean:314` (p.1) | 逐字一致 | `S024/Part002.lean:21` | — | `art92_special_incentive_iff` |
| `cn_06_024` 第 93 条 | `PromotionMeasures.lean:366` (p.1) | 分句/标点归一 | `S024/Part002.lean:22` | — | `art93_land_strictly_limited_to_art3_items_1_and_2` |
| `cn_06_024` 第 94 条 | `PromotionMeasures.lean:431` (p.1) | 逐字一致 | `S024/Part002.lean:23` | — | `art94_financial_service_support_iff` |
| `cn_06_024` 第 95 条 | `PromotionMeasures.lean:428` (p.1), `PromotionMeasures.lean:434` (p.2) | 逐字一致 | `S024/Part002.lean:24`, `S024/Part002.lean:25` | — | `art95_gov_purchase_requires_procurement_disclosure` |
| `cn_06_024` 第 96 条 | `PromotionMeasures.lean:437` (p.1) | 逐字一致 | `S024/Part002.lean:26` | — | `art96_community_charity_support_iff` |
| `cn_06_024` 第 97 条 | `PromotionMeasures.lean:492` (p.2), `PromotionMeasures.lean:495` (p.1), `PromotionMeasures.lean:497` (p.3) | 分句/标点归一 / 逐字一致 | `S024/Part002.lean:28`, `S024/Part002.lean:27`, `S024/Part002.lean:29` | — | `art97_school_and_media_obligations` |
| `cn_06_024` 第 98 条 | `PromotionMeasures.lean:500` (p.1) | 逐字一致 | `S024/Part002.lean:30` | — | `art98_venue_facilitation_iff` |
| `cn_06_024` 第 99 条 | `PromotionMeasures.lean:525` (p.1) | 逐字一致 | `S024/Part002.lean:31` | — | `art99_naming_requires_beneficiary_consent_and_approval` |
| `cn_06_024` 第 100 条 | `PromotionMeasures.lean:568` (p.1) | 逐字一致 | `S024/Part002.lean:32` | — | `art100_commendation_eligibility_iff` |
| `cn_06_024` 第 101 条 | `PromotionMeasures.lean:571` (p.1) | 逐字一致 | `S024/Part002.lean:33` | — | `art101_credit_incentive_inclusion_iff` |
| `cn_06_024` 第 102 条 | `PromotionMeasures.lean:565` (p.2), `PromotionMeasures.lean:574` (p.1) | 逐字一致 | `S024/Part002.lean:35`, `S024/Part002.lean:34` | — | `art102_overseas_requires_approval_and_filing` |
| `cn_06_024` 第 103 条 | `SupervisionAndEnforcement.lean:62` (p.1) | 逐字一致 | `S024/Part002.lean:36` | — | `art103_supervision_iff` |
| `cn_06_024` 第 104 条 | `SupervisionAndEnforcement.lean:89` (p.1), `SupervisionAndEnforcement.lean:92` (p.1.1), `SupervisionAndEnforcement.lean:94` (p.1.2), `SupervisionAndEnforcement.lean:96` (p.1.3), `SupervisionAndEnforcement.lean:98` (p.1.4), `SupervisionAndEnforcement.lean:100` (p.1.5), `SupervisionAndEnforcement.lean:137` (p.2), `SupervisionAndEnforcement.lean:140` (p.3) | 逐字一致 / 引导句+镜像分项 | `S024/Part002.lean:37`, `S024/Part002.lean:38`, `S024/Part002.lean:39` | — | `art104_account_query_approval_and_trustee_asymmetry` |
| `cn_06_024` 第 105 条 | `SupervisionAndEnforcement.lean:220` (p.1) | 逐字一致 | `S024/Part002.lean:40` | `:4953` | `art105_at_least_two_officers_iff` |
| `cn_06_024` 第 106 条 | `SupervisionAndEnforcement.lean:256` (p.1), `SupervisionAndEnforcement.lean:259` (p.2) | 逐字一致 | `S024/Part002.lean:41`, `S024/Part002.lean:42` | — | `art106_credit_and_eval_iff` |
| `cn_06_024` 第 107 条 | `SupervisionAndEnforcement.lean:285` (p.1) | 逐字一致 | `S024/Part002.lean:43` | — | `art107_self_regulation_iff` |
| `cn_06_024` 第 108 条 | `SupervisionAndEnforcement.lean:310` (p.1), `SupervisionAndEnforcement.lean:313` (p.2) | 分句/标点归一 / 逐字一致 | `S024/Part002.lean:44`, `S024/Part002.lean:45` | — | `art108_complaint_channel_iff` |
| `cn_06_024` 第 109 条 | `LegalLiability.lean:82` (p.1), `LegalLiability.lean:85` (p.1.1), `LegalLiability.lean:86` (p.1.2), `LegalLiability.lean:87` (p.1.3) | 逐字一致 / 引导句+镜像分项 / 引导句/结构化字段 | `S024/Part002.lean:46` | `:4963` | `art109_serious_triggers_revocation` |
| `cn_06_024` 第 110 条 | `LegalLiability.lean:155` (p.1), `LegalLiability.lean:158` (p.1.1), `LegalLiability.lean:159` (p.1.2), `LegalLiability.lean:160` (p.1.3), `LegalLiability.lean:161` (p.1.4), `LegalLiability.lean:162` (p.1.5), `LegalLiability.lean:163` (p.1.6), `LegalLiability.lean:164` (p.1.7), `LegalLiability.lean:165` (p.1.8), `LegalLiability.lean:166` (p.1.9), `LegalLiability.lean:198` (p.2), `LegalLiability.lean:247` (p.3), `LegalLiability.lean:251` (p.2) | 逐字一致 / 引导句+镜像分项 | `S024/Part002.lean:47`, `S024/Part002.lean:48`, `S024/Part002.lean:49` | `:4964`, `:4965`, `:4966` | `art110_para3_qiankuan_vs_qianliangkuan_divergence` |
| `cn_06_024` 第 111 条 | `LegalLiability.lean:298` (p.1), `LegalLiability.lean:301` (p.1.1), `LegalLiability.lean:302` (p.1.2), `LegalLiability.lean:303` (p.1.3), `LegalLiability.lean:304` (p.1.4), `LegalLiability.lean:305` (p.1.5), `LegalLiability.lean:306` (p.1.6) | 逐字一致 / 引导句+镜像分项 | `S024/Part002.lean:50` | `:4967` | `art111_five_year_reapply_bar_calendar` |
| `cn_06_024` 第 112 条 | `LegalLiability.lean:383` (p.1) | 逐字一致 | `S024/Part002.lean:51` | `:4968` | `art112_fine_bounds_and_org_personal_asymmetry` |
| `cn_06_024` 第 113 条 | `LegalLiability.lean:442` (p.1), `LegalLiability.lean:445` (p.2) | 逐字一致 | `S024/Part002.lean:52`, `S024/Part002.lean:53` | `:4969`, `:4970` | `art113_fine_requires_serious` |
| `cn_06_024` 第 114 条 | `LegalLiability.lean:495` (p.1), `LegalLiability.lean:498` (p.2), `LegalLiability.lean:501` (p.3) | 逐字一致 | `S024/Part002.lean:54`, `S024/Part002.lean:55`, `S024/Part002.lean:56` | `:4971`, `:4972`, `:4973` | `art114_provincial_and_state_council_competence` |
| `cn_06_024` 第 115 条 | `LegalLiability.lean:565` (p.1) | 逐字一致 | `S024/Part002.lean:57` | `:4974` | `art115_overdue_stop_activity_iff` |
| `cn_06_024` 第 116 条 | `LegalLiability.lean:568` (p.1) | 逐字一致 | `S024/Part002.lean:58` | `:4975` | `art116_vs_art117_revocation_threshold` |
| `cn_06_024` 第 117 条 | `LegalLiability.lean:571` (p.1) | 逐字一致 | `S024/Part002.lean:59` | `:4976` | `art117_national_security_mandatory_revocation_iff` |
| `cn_06_024` 第 118 条 | `LegalLiability.lean:629` (p.1), `LegalLiability.lean:632` (p.1.1), `LegalLiability.lean:633` (p.1.2), `LegalLiability.lean:634` (p.1.3), `LegalLiability.lean:635` (p.1.4), `LegalLiability.lean:636` (p.1.5) | 逐字一致 / 引导句+镜像分项 | `S024/Part002.lean:60` | `:4977` | `art118_closed_list_and_fine_bounds` |
| `cn_06_024` 第 119 条 | `LegalLiability.lean:703` (p.1), `LegalLiability.lean:706` (p.2) | 逐字一致 | `S024/Part002.lean:61`, `S024/Part002.lean:62` | `:4978`, `:4979` | `art119_ordinary_negligence_no_recourse_and_force_majeure` |
| `cn_06_024` 第 120 条 | `LegalLiability.lean:767` (p.1), `LegalLiability.lean:770` (p.1.1), `LegalLiability.lean:771` (p.1.2), `LegalLiability.lean:772` (p.1.3), `LegalLiability.lean:773` (p.1.4), `LegalLiability.lean:774` (p.1.5), `LegalLiability.lean:775` (p.1.6) | 逐字一致 / 引导句+镜像分项 / 引导句/结构化字段 | `S024/Part002.lean:63` | `:4980` | `art120_official_sanction_iff` |
| `cn_06_024` 第 121 条 | `LegalLiability.lean:823` (p.1) | 逐字一致 | `S024/Part002.lean:64` | `:4949` | `art121_bridge_iff` |
| `cn_06_024` 第 122 条 | `SupervisionAndEnforcement.lean:354` (p.1) | 逐字一致 | `S024/Part002.lean:65` | — | `art122_mutual_aid_strictly_internal` |
| `cn_06_024` 第 123 条 | `SupervisionAndEnforcement.lean:372` (p.1) | 逐字一致 | `S024/Part002.lean:66` | — | `art123_other_org_charity_iff` |
| `cn_06_024` 第 124 条 | `SupervisionAndEnforcement.lean:405` (p.2), `SupervisionAndEnforcement.lean:408` (p.1) | 分句/标点归一 / 核心句+镜像全款 | `S024/Part002.lean:68`, `S024/Part002.lean:67` | — | `art124_platform_duties_and_art114_separation` |
| `cn_06_024` 第 125 条 | `SupervisionAndEnforcement.lean:461` (p.1) | 逐字一致 | `S024/Part002.lean:69` | `:4986` | `art125_temporal_phases_boundary` |
| `cn_03_001` 第 95 条 | `GeneralScope.lean:1115` (p.1) | 分句/标点归一 | `S001/Part002.lean:25` | — | 跨条/跨法引证（不重复登记） |
