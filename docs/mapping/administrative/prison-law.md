## 中华人民共和国监狱法全法实质规则建模（补齐 110 条至 121/121 全覆盖）

[《中华人民共和国监狱法》](http://www.npc.gov.cn/npc/c2/c30834/202604/t20260430_454309.html)（2026 年 4 月 30 日十四届全国人大常委会第二十二次会议修订，自 2026 年 11 月 1 日起施行，全国目录 `cn_04_022`）。全部 176 处法源引文逐字核对自固定镜像 `lexifina/china-law@8cfb75cfc5/法律/监狱法` 与《全国人民代表大会常务委员会公报》2026 年第 3 号，零异文。本专题新增 6 个独立模块覆盖其余全部 110 条未建模条款，与主分支既有 [`prison-intake.md`](prison-intake.md)（第 31–34、36–37、39–40 条）及 [`prison-leave.md`](prison-leave.md)（第 85–86、111 条）无缝衔接，完成全法 121/121 条覆盖。

### 一、总则、监狱设置保障与安全警戒（第 1–18 条）

模块：`CnLaw.Semantics.Administrative.PrisonLaw.GeneralAndGovernance`

| 条款 | 改变结论的关键事实与边界 | 公开证明 |
| --- | --- | --- |
| 第 1–4 条 | 第 2 条限定在监狱内执行刑罚的刑种为死刑缓期二年执行、无期徒刑、有期徒刑，排除非监狱刑种及看守所代执行例外；第 3、4 条分别核验五项执行体制特征及惩罚改造、教育劳动两结合与人权保障。 | `art1_purpose_iff` `art2_execution_scope_iff` `art3_system_iff` `art4_policy_iff` |
| 第 5–7 条 | 第 5 条精确区分国务院司法行政部门（全国主管）、省级司法行政部门（本辖区主管并管理监狱管理机关）与监狱管理机关（本辖区具体管理）三级职权；第 6 条核验检察监督主体与范围；第 7 条分列预算保障与劳动设施保障。 | `art5_governance_iff` `art6_supervision_iff` `art7_budget_iff` |
| 第 8–10 条 | 第 8 条对执行刑罚法律依据、程序、结果公开义务与国家秘密、个人隐私及危及国家安全、社会稳定、监狱秩序五类不予公开例外实行互斥双输出；第 9–10 条分列科研交流与表彰奖励要件。 | `art8_openness_iff` `art9_encouragement_iff` `art10_commendation_iff` |
| 第 11–14 条 | 第 11 条锁定监狱设置、撤销、迁移唯一审批主体为国务院司法行政部门（省级机关单方批准恒否定）；第 12 条按性别年龄、戒备等级、功能类型三轴对应核验；第 13 条区分依法使用自然资源与监狱财产保护；第 14 条核验信息化建设。 | `art11_approval_iff` `art12_construction_iff` `art13_asset_protection_iff` `art14_informatization_iff` |
| 第 15–18 条 | 第 15 条外围武装警戒专属武警部队；第 16 条警戒隔离带未经准许禁入与获准进入互斥；第 17 条分列周边四类组织协助义务，及未经批准摄录勘测与管制空域无人机违规飞行双支禁令（直接衔接第 118 条第 6 项）；第 18 条核验地方安全体系纳入与六单位四领域协同处置。 | `art15_perimeter_guard_iff` `art16_cordon_iff` `art17_assist_duty_iff` `art17_prohibition_iff` `art18_safety_coop_iff` |

### 二、监狱人民警察、罪犯权利义务与收监申诉补齐（第 19–30、35、38、41–43 条）

模块：`CnLaw.Semantics.Administrative.PrisonLaw.PoliceAndRights`

| 条款 | 改变结论的关键事实与边界 | 公开证明 |
| --- | --- | --- |
| 第 19–21 条 | 第 19 条核定监狱长 1 人、政治委员 1 人职数及管理人员的人民警察身份；第 20–21 条核验依法履职保护与有计划培训保障。 | `art19_staffing_iff` `art20_police_standard_iff` `art21_training_iff` |
| 第 22–25 条 | 第 22 条明列九项法定职责（第 9 项须另有法律依据）；第 23 条明列十四项禁止行为（第 7–12、14 项须核定“违反规定”，直接衔接第 117 条）；第 24 条分列警务督察与国家赔偿/补偿；第 25 条分列履职维护、反打击报复与不实举报澄清机制。 | `art22_duty_authority_iff` `art23_violation_iff` `art24_inspection_and_comp_iff` `art25_protection_iff` |
| 第 26–30 条 | 第 26 条区分核心权利无条件保护与其他未被依法剥夺限制权利；第 27 条核验患病治疗义务；第 28 条仅对有劳动能力者科以劳动义务；第 29–30 条核验权利义务双告知与法律援助申请及时转交。 | `art26_right_protection_iff` `art27_health_iff` `art28_prisoner_duty_iff` `art29_rights_notice_iff` `art30_legal_aid_iff` |
| 第 35、38 条 | 第 35 条按收监前是否在看守所羁押分轨核验羁押表现及健康档案或健康检查材料；第 38 条禁止携带子女在监狱内服刑。 | `art35_dossier_iff` `art38_no_child_iff` |
| 第 41–43 条 | 第 41 条以强三态刻画 5 个工作日转递不得扣压及转递后 5 个工作日告知（特殊延长合计不超 10 个工作日，6–10 日视特殊情况而定）；第 42 条以 `TimePeriod.Ymd` 精确计算 3 个自然月加延长 3 个自然月，并列登记排除/计入起算日两项待复核候选解释并证出 `DisagreeOn` 见证；第 43 条禁止三机关将依法申诉控告检举作不利认定依据。 | `art41_forwarding_iff` `art42_error_referral_iff` `art42_start_day_disagree_domain_iff` `art42_start_day_disagreeOn` `art43_non_retaliation_iff` |

### 三、暂予监外执行、释放和安置帮教（第 44–48、58–62 条）

模块：`CnLaw.Semantics.Administrative.PrisonLaw.TemporaryExecutionAndRelease`

| 条款 | 改变结论的关键事实与边界 | 公开证明 |
| --- | --- | --- |
| 第 44–45 条 | 第 44 条限定无期/有期徒刑适用（排除死缓）并触发三类医学鉴别；第 45 条核验 3 个工作日公示与异议复核、病情严重必须立即执行免事前公示但须事后 3 个工作日以内公告例外，及省级评审与疑难复杂重大集体讨论。 | `art44_outside_execution_iff` `art45_approval_procedure_iff` |
| 第 46–48 条 | 第 46 条核验五类机关送达抄送及检察院 1 个自然月递交书面意见、省级机关 1 个自然月重新核查处理（附起算日精确分歧域与 `DisagreeOn` 见证）；第 47 条 10 日以内移送社区矫正机构；第 48 条分列收监建议、期满释放、死亡通知与四类文书同时抄送检察院。 | `art46_review_and_service_iff` `art46_start_day_disagree_domain_iff` `art46_start_day_disagreeOn` `art47_transfer_iff` `art48_termination_iff` |
| 第 58–62 条 | 第 58 条期满或假释前出监教育；第 59 条按期释放发证、县级安置帮教衔接、剥政释放前通知公安与凭释放证明书办户籍；第 60–62 条地方政府教育引导与困难救助、社会力量参与及就业就学社保反歧视。 | `art58_pre_release_education_iff` `art59_release_iff` `art60_resettlement_iff` `art61_social_support_iff` `art62_non_discrimination_iff` |

### 四、减刑、假释（第 49–57 条）

模块：`CnLaw.Semantics.Administrative.PrisonLaw.CommutationAndParole`

| 条款 | 改变结论的关键事实与边界 | 公开证明 |
| --- | --- | --- |
| 第 49–50 条 | 第 49 条区分无期/有期徒刑可以减刑与六项重大立功应当减刑（第 2 项检举须经查证属实，死缓排除适用）；第 50 条核验 5 个工作日公示与异议复核、负责人集体讨论及省级机关审核程序。 | `art49_commutation_iff` `art50_review_procedure_iff` |
| 第 51–54 条 | 第 51、53 条精确核验有期（中院，不额外引入省级审批）与无期（省级审核同意与高院管辖分别判定并合取，省级不同意时独立于院级缺失即否定）两级法院管辖及 1 个自然月（复杂特殊可延 1 个自然月）裁定期限；第 52 条死缓期满经省级审核报高院裁定；第 54 条按期假释发证、考验期违规未构罪撤销假释 1 个自然月裁定及公安送监。 | `art51_commutation_jurisdiction_iff` `art51_provincial_denial_and_fixed_term_contrasts` `art52_death_reprieve_commutation_iff` `art53_parole_jurisdiction_iff` `art54_parole_execution_iff` |
| 第 55–57 条 | 第 55 条调整减刑幅度或不予减刑假释强制裁定书说理；第 56 条完整覆盖不得减刑假释、裁定前撤回并通报检察院、法院自纠重审、检察纠正触发重审与监狱转请纠错五款机制；第 57 条三机关依法及时公正办理。 | `art55_reasoned_ruling_iff` `art56_correction_iff` `art57_timely_impartial_iff` |

### 五、狱政管理（第 63–84、87–91 条）

模块：`CnLaw.Semantics.Administrative.PrisonLaw.PrisonAdministration`

| 条款 | 改变结论的关键事实与边界 | 公开证明 |
| --- | --- | --- |
| 第 63–64 条 | 第 63 条男女犯与成年/未成年犯分开关押、分类分级处遇动态调整与省级调监；第 64 条五类特殊群体身心照顾与女犯强制由女性人民警察直接管理。 | `art63_segregation_iff` `art64_special_management_iff` |
| 第 65–67 条 | 第 65 条分列约束性警械三情形与驱逐/制服性警械（须警告无效）；第 66 条武器使用紧急暴力+警告无效+最后手段五要件与及时报告；第 67 条情形消失或不适宜即停、致伤救治与全程录音录像。 | `art65_implements_iff` `art66_weapons_iff` `art67_limit_and_record_iff` |
| 第 68–71 条 | 第 68 条普通信件安检扣留与致上级/监察/司法等国家机关信件免检互斥；第 69 条亲属监护人与经批准其他人员通话会见分轨及视频会见；第 70 条律师会见权与辩护律师不被监听；第 71 条违规制止警告与不听劝阻或情节严重终止。 | `art68_correspondence_iff` `art69_visit_and_call_iff` `art70_lawyer_visit_iff` `art71_visit_violation_iff` |
| 第 72–81 条 | 第 72–76 条医疗生活设施、实物量标准、配发被服、钱物审批检查并重、风俗习惯照顾；第 77 条监舍六项强制条件；第 78–80 条天气允许每日户外活动、基本医疗三目录参照医保与社保接续；第 81 条死亡双通知、一般死亡可委托鉴定与非正常死亡强制立即检验司法鉴定、死因确定后处理尸体遗物。 | `art72_facilities_iff` `art73_living_standard_iff` `art74_bedding_supply_iff` `art75_parcel_money_iff` `art76_customs_care_iff` `art77_dormitory_iff` `art78_outdoor_activity_iff` `art79_basic_medical_iff` `art80_social_insurance_iff` `art81_prisoner_death_iff` |
| 第 82–84 条 | 第 82 条日常考核、异议及时处理与检察监督；第 83 条八项奖励情形（第 2 项须查证属实）；第 84 条十二项惩处情形（第 5 项须有劳动能力且经教育不改）、禁闭 1–15 日上限（15 日合法、0 日与 16 日以上否定）及构罪追刑责。 | `art82_assessment_iff` `art83_reward_iff` `art84_penalty_iff` |
| 第 87–91 条 | 第 87 条五类办案机关解回罪犯须省级监狱管理机关批准；第 88 条服刑期间故意犯罪依法从重（过失犯罪否定）；第 89–91 条狱内犯罪立案侦查移送、脱逃即时抓获与通知公安追捕、狱外侦查协助。 | `art87_case_transfer_iff` `art88_intentional_crime_iff` `art89_prison_investigation_iff` `art90_escape_pursuit_iff` `art91_external_assist_iff` |

### 六、教育改造、未成年犯特别规定、法律责任与附则（第 92–110、112–121 条）

模块：`CnLaw.Semantics.Administrative.PrisonLaw.EducationJuvenileAndLiability`

| 条款 | 改变结论的关键事实与边界 | 公开证明 |
| --- | --- | --- |
| 第 92–101 条 | 覆盖教育改造科学化专业化社会化、因人施教分类评估调整、行为规范/思想/心理健康教育、扫盲义务职业继续教育颁证与地方规划、教学文体设施、社会各界及社工志愿者帮教、法治宣传与高校科研支持。 | `art92_education_goal_iff` `art93_reform_plan_iff` `art94_behavior_ed_iff` `art95_ideological_ed_iff` `art96_mental_health_iff` `art97_cultural_ed_iff` `art98_vocational_training_iff` `art99_ed_facilities_iff` `art100_social_coop_ed_iff` `art101_legal_publicity_iff` |
| 第 102–105 条 | 第 102 条按劳动能力健康确定劳动任务；第 103 条工时参照国家规定、法定节假日休息日特殊占用必须补休；第 104 条劳动报酬与劳动保护并重；第 105 条劳动伤亡处理与三部门联合制定办法。 | `art102_labor_assignment_iff` `art103_labor_hours_iff` `art104_remuneration_iff` `art105_work_injury_iff` |
| 第 106–110、112–116 条 | 第 106 条未成年犯管教所执行；第 107 条用 `Ymd.addYearsClamped?` 精确刻画年满 18 周岁时剩余刑期不超过 2 个公历年仍可留所执行；第 108–110、112–114 条权益保障、专业警力、教育为主方针、心理矫治、学籍档案衔接与五类组织联动；第 115 条犯罪记录封存与司法办案/国家规定查询双例外；第 116 条特别法优先与一般规定兜底互斥。 | `art106_juvenile_facility_iff` `art107_retention_iff` `art108_juvenile_rights_iff` `art109_juvenile_police_iff` `art110_juvenile_policy_iff` `art112_juvenile_psych_iff` `art113_juvenile_ed_transition_iff` `art114_juvenile_linkage_iff` `art115_record_sealing_iff` `art116_fallback_iff` |
| 第 117–121 条 | 第 117 条直接调用第 23 条模型衔接警察处分/刑责、其他公职人员追责与第 3 款四因素综合考量；第 118 条七项第三人行为（第 6 项直接调用第 17 条第 2 款模型）分轨公安治安处罚与刑责；第 119 条外国籍罪犯权益、探视与移管；第 120 条“以上、以下、以内，包括本数”全法准则；第 121 条 2026-11-01 精确公历施行日期边界。 | `art117_official_liability_iff` `art118_third_party_liability_iff` `art119_foreign_prisoner_iff` `art120_inclusive_bound_iff` `art121_commencement_iff` |

**期间口径与待复核边界说明。** 第 42、46、51、53、54 条中“自收到/接到之日起 X 个月以内”与第 107 条“年满十八周岁时剩余刑期不超过二年”全部采用 `CnLaw.Kernel.TimePeriod` 精确公历月/年算术，未作固定天数近似。就“自收到/接到之日起”是否排除起算日的问题，主模型参照刑事诉讼法期间通则采用排除起算日对应日规则，同时在第 42 条、第 46 条并列登记含起算日候选解释并证出 `DisagreeOn` 精确分歧见证，供法学复核确认，不构成对立法瑕疵的断言。
