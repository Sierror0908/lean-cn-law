---

## 人民警察法、国家情报法与人民警察警衔条例全法实质语义补全

本分片在不修改既有模块与覆盖分片（`people-police.json`、`peoples-police-powers.json`、`national-intelligence.json`、`police-rank.json`、`police-rank-progression.json`）的前提下，补齐三部行政法全部剩余 **76 条**未覆盖条文，使三部法律均达到 **100%** 全法实质多要件形式化覆盖：

- 《中华人民共和国人民警察法》（`cn_04_023`，1995-02-28 通过并施行，2012-10-26 修正，2013-01-01 施行）：补齐 42 条，与既有 10 条合并达 **52 / 52（100%）**；
- 《中华人民共和国国家情报法》（`cn_04_065`，2017-06-27 通过，2017-06-28 施行，2018-04-27 修正并施行）：补齐 19 条，与既有 13 条合并达 **32 / 32（100%）**；
- 《中华人民共和国人民警察警衔条例》（`cn_04_017`，1992-07-01 通过并施行，2009-08-27 修正并施行）：补齐 15 条，与既有 11 条合并达 **26 / 26（100%）**。

全部模块采用 `CnLaw.Organization.FactStatus` 三值逻辑（缺证保持 `.undetermined`，绝不静默折叠为肯定或否定）、精确整数分（`Nat`）与 `CnLaw.TimePeriod.Ymd.ofDay?` 公历校验，无任何 `sorry`、`admit`、`native_decide` 或自定义公理，91 条公开定理公理依赖严格限于 `{propext, Classical.choice, Quot.sound}`。

### 一、《中华人民共和国人民警察法》（`cn_04_023`，42 条新增）

| 模块 | 覆盖条款 | 核心机制、关键边界与公开定理 |
| --- | --- | --- |
| `CnLaw.Semantics.Administrative.PeoplePolice.GeneralAndPowers` | 第 1、3–8、10–12、14–18 条（15 条） | 立法目的与合宪性（`art1_purpose_alignment_iff`）；群众监督与执纪准则（`art3_public_support_iff`、`art3_reject_supervision_negates`、`art4_conduct_standard_iff`）；依法履职受法律保护（`art5_lawful_protection_iff`、`art5_unlawful_negates_protection`）；14 项职责及兜底防自扩权（`art6_duty_count`、`art6_catchall_requires_external_statute`）；行政强制与处罚及现场处置（`art7_admin_enforcement_iff`、`art8_measures_iff`）；使用武器 vs 警械非暴力门槛分离（`art10_weapon_use_iff`、`art11_equipment_use_iff`、`art10_vs_art11_nonviolent_asymmetry`）；刑侦强制措施（`art12_investigation_iff`）；精神病人两层约束与县级以上批准送监护及通知监护人（`art14_two_tier_custody_iff`）；交通管制与现场管制双批准审批不对称（`art15_requires_county_plus_organ`、`art16_tech_recon_iff`、`art17_dual_approval_and_disobedience_iff`、`art15_vs_art17_approval_asymmetry`）；其余五类分支转致（`art18_referral_iff`、`art18_five_other_branches`）。 |
| `CnLaw.Semantics.Administrative.PeoplePolice.DutiesOrgAndGuarantees` | 第 20–25、29–31、34–41 条（17 条） | 职业道德与四类独立触发义务（`art20_ethics_iff`、`art21_duties_iff`）；12 项禁止行为红线（`art22_violation_iff`、`art22_prohibition_count`）；着装与“标志或者证件”析取（`art23_uniform_iff`）；组织序列、警衔衔接、培训、服务年限与最高任职年龄（`art24_org_setup_iff`、`art25_rank_system_iff`、`art29_training_iff`、`art30_tenure_and_age_iff`）；五级奖励及个人提前晋衔（`art31_reward_and_order_iff`）；公民协助保障与拒绝阻碍职务（`art34_assistance_relief_iff`、`art35_obstruction_iff`）；第 36 条警用专管物品罚则全字段刻画、无违法所得罚款上限归零与“证件”非法制售双读分歧（`art36_full_sanction_fields_iff`、`art36p3_zero_gain_fine_cap_zero`、`art36p3_detention_day_bounds`、`art36_credentials_manufacture_disagree`）；经费、双规划、装备、薪酬与因公致残/牺牲病故同现役军人优抚（`art37_funding_iff`、`art38_planning_iff`、`art39_modernization_iff`、`art40_salary_benefits_iff`、`art41_military_parity_iff`）。 |
| `CnLaw.Semantics.Administrative.PeoplePolice.SupervisionAndLiability` | 第 42–47、49–52 条（10 条） | 检察院与行政监察外部监督、层级纠错与涉公众利益规定公开（`art42_supervision_iff`、`art43_correction_iff`、`art44_transparency_iff`）；治安案件与刑事案件回避分轨（`art45_case_track_bifurcation`）；检举控告及时查处与结果告知双义务及反报复（`art46_handling_requires_notification`）；公安机关督察制度分支限定（`art47_inspectorate_iff`）；违规使用武器警械构罪与尚不构成犯罪三值保真二分（`art49_misuse_bifurcation_and_tristate`）；职务侵权国家赔偿与武警部队定位（`art50_state_comp_iff`、`art51_armed_police_iff`）；1995-02-28 施行并同步废止 1957 条例与 2013-01-01 修正施行精确公历时间轴（`art52_effective_and_repeal_iff`）。 |

### 二、《中华人民共和国国家情报法》（`cn_04_065`，19 条新增）

| 模块 | 覆盖条款 | 核心机制、关键边界与公开定理 |
| --- | --- | --- |
| `CnLaw.Semantics.Administrative.NationalIntelligence.GovernanceAndDuties` | 第 1–4、6–14、20–22、26–27、32 条（19 条） | 立法宗旨与总体国家安全观六大维护客体（`art1_purpose_iff`、`art2_mission_iff`）；中央国家安全领导机构六项职权与中央军委领导军队情报工作分工（`art3_leadership_division`）；三结合原则与七项准则（`art4_principles_iff`、`art6_staff_ethics_iff`）；第 7 条全字段刻画（严格分立第 1 款“组织和公民”义务主体与第 2 款“个人和组织”保护主体，不限公民子域；将第 29 条“与国家情报工作有关的国家秘密”罚则客体判定独立于第 7 条义务主体身份，仅依据情报工作关联、国家秘密属性与泄露事实推导；并在第 23 条对照项显式纳入“因协助国家情报工作”因果关系与“本人或者近亲属”受威胁对象）及与第 29 条保密客体口径差异、第 23 条普通协助公民保护主体落差（`art7_duties_and_boundaries_iff`、`art7_vs_art29_secret_scope_tension`、`art29_object_independent_of_art7_subject`、`art7_vs_art23_ordinary_citizen_protection_asymmetry`、`art7_art23_subject_causation_and_target_matrix`）；依法与人权保障、重大贡献奖励、境内外作业、三类涉外/勾结情报搜集义务、合作委托、对外交流、请求必要协助（`art8_legality_rights_iff`、`art9_reward_iff`、`art10_operations_iff`、`art11_collection_iff`、`art12_cooperation_iff`、`art13_foreign_exchange_iff`、`art14_request_assist_iff`）；依法保护、五项特殊保障与六环节人员管理、科技研判四环节、内部监督与定期/不定期安全审查、三款检举控告渠道与保密保障及 2017/2018 精确公历分期（`art20_protection_iff`、`art21_institutional_iff`、`art22_capability_iff`、`art26_internal_review_iff`、`art27_reporting_three_paras_iff`、`art32_calendar_partition_iff`）。 |

### 三、《中华人民共和国人民警察警衔条例》（`cn_04_017`，15 条新增）

| 模块 | 覆盖条款 | 核心机制、关键边界与公开定理 |
| --- | --- | --- |
| `CnLaw.Semantics.Administrative.PoliceRank.GovernanceAndApproval` | 第 1–6、10–13、18、23–26 条（15 条） | 立法宗旨、警衔制度确立、三重法律属性、职务等级编制原则与公安部主管定位（`art1_purpose_iff`、`art2_system_iff`、`art3_nature_iff`、`art4_post_rank_band_iff`、`art6_mps_authority_iff`）；警衔高低与职务隶属反超严格反对称定理（`art5_hierarchy_asymmetric_and_override`）；按编制授衔、四项依据、三类新进人员按确定职务授衔（`art10_grant_band_iff`、`art11_grant_criteria_iff`、`art12_intake_grant_iff`）；第 13 条地方与公安部机关直属机构管辖分界（`art13_local_vs_mps_hq_divergence`）；第 18 条警司/警员等内提前晋升提级与一级警司跨等提前晋升三级警督双解释分歧（`art18_early_promotion_escalates_local_si_and_yuan`、`art18_cross_tier_early_promotion_disagree`）；第 23 条三轨批准权限划分与三行政部门非警职务排除（`art23_three_tracks_and_para4_exclusion`）；国务院标志办法与实施办法授权及 1992/2009 精确公历分期（`art24_insignia_rule_iff`、`art25_impl_measure_iff`、`art26_calendar_partition_iff`）。 |

### 跨规范核查与待法学复核边界

1. **历史文本与机构沿革**：《人民警察法》第 6 条（消防监督）、第 18 条（劳动教养管理机关）、第 42/46 条（行政监察机关）与《人民警察警衔条例》第 23 条（劳动改造劳动教养管理部门）在现行修正本中保留了机构改革前称谓（分别衔接 1994 年《监狱法》、2013 年废止劳动教养决定、2018 年《监察法》与消防救援体制改革）。各模型忠实按现行成文文本建模，不静默改写条文。
2. **第 36 条（《人民警察法》）双项待复核线索**：第 1 款禁造禁卖列举未含“证件”而第 3 款没收列举含“证件”的分歧（`art36_credentials_manufacture_disagree`，实务可衔接《治安管理处罚法》第 52 条与《刑法》伪造、买卖国家机关证件罪）；无违法所得时“违法所得五倍以下罚款”上限归零的精确算术边界（`art36p3_zero_gain_fine_cap_zero`）。
3. **第 7 条与第 23、29 条（《国家情报法》）跨条文口径张力**：一般“国家情报工作秘密”与法定“国家秘密”的罚则客体落差（第 29 条罚则客体判定按情报工作关联、国家秘密属性与泄露事实独立推导，独立于第 7 条第 1 款公民义务主体身份，不因当事人为非中国公民自然人而否定其客体属性，具体主体可否被制裁另行判断），以及普通协助个人与第 12 条合作人员在人身安全营救条款中的主体落差（第 7 条第 2 款保护主体独立于第 1 款公民义务主体，涵盖非公民自然人；第 23 条对照范围严格限定为因协助国家情报工作致本人或近亲属人身安全受威胁，排除私人债务等无因果纠纷并保留因果待核未定态），均标注为待法学复核线索，不擅自定性为无条件立法漏洞。
4. **第 18 条（《人民警察警衔条例》）跨等提前晋升双读分歧**：一级警司提前晋升三级警督时“按目标警衔由公安部部长批准”与“按现衔字面由公安部政治部主任批准”的 `.unverified` 双候选对照（`art18_cross_tier_early_promotion_disagree`），交由法学复核者结合国务院实施办法审定。
