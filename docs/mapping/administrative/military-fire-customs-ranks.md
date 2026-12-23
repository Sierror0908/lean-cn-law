---

## 军官军衔、消防救援衔与海关关衔三部条例全法语义建模与跨条款对照

本分片面向三部行政法衔级条例的全部未覆盖条文（共 76 条），在不修改既有三个专题模块的前提下新增五个语义模块，使三部法律合并后均达到 **100%** 全法实质规则覆盖：

- [《中国人民解放军军官军衔条例》](https://xzfy.moj.gov.cn/c/2021-01-06/487602.shtml)（`cn_04_012`，1994-05-12 修正并公布施行，共 35 条；既有 `PlaOfficerRank.RankLoss` 覆盖第 27、28 条，本次补齐其余 33 条，合并达 35/35 条）。注：[全国人大常委会关于军官制度改革期间暂时调整适用相关法律规定的决定](https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3523309.html)自 2017-01-01 起施行，改革期间具体调整适用须另核军委配套办法，本模型忠实核验现行 1994 版条例正文。
- [《中华人民共和国消防救援衔条例》](https://www.mem.gov.cn/fw/flfgbz/201810/t20181026_231786.shtml)（`cn_04_068`，2018-10-26 通过，依第 28 条自 2018-10-27 起施行，共 28 条；既有 `FireRescueRank.Approval` 覆盖消防员序列第 9、17、21、25 条，本次补齐其余 24 条，合并达 28/28 条）。
- [《中华人民共和国海关关衔条例》](https://www.shanghai.gov.cn/nw9771/20200906/0001-9771_681.html)（`cn_04_041`，2003-02-28 主席令第八十五号公布并施行，共 23 条；既有 `CustomsRank.Adjustment` 覆盖第 7、8、15、19 条，本次补齐其余 19 条，合并达 23/23 条）。

全部待证事实采用三态 `FactStatus`（成立 / 否定 / 未决），不将未核定事实塌缩为否定；全部法定年数期限采用 `CnLaw.Kernel.TimePeriod.Ymd.addYearsClamped?` 精确公历周年计算，零固定天数近似。

### 一、《中国人民解放军军官军衔条例》（`cn_04_012`，第 1–26、29–35 条）

模块：`CnLaw.Semantics.Administrative.PlaOfficerRank.PlaOfficerGradesAndPosts`、`PlaOfficerLifecycle`。

| 条款 | 模型与可核验边界 | 公开定理 |
| --- | --- | --- |
| 第 1–4、6 条 | 宪法与兵役法双依据、三化建设目标、三重法律属性、现役/预备役分流及转预备役/退役冠名保留。 | `art1_legal_basis_conjunction`、`art2_purpose_conjunction`、`art3_rank_nature_iff`、`art4_active_chapters_partition`、`art6_reserve_and_retired_prefixes` |
| 第 5 条 | 军衔高者一般为上级；军衔高者在职务上隶属于军衔低者时职务高者为上级；同衔无职务隶属正文未规定（`unspecified`），隶属事实未决保持 `undetermined`。 | `art5_duty_override_and_equal_rank_silence` |
| 第 7–8 条 | 三等十级与整数 1..10 一一对应；专业技术军官冠以“专业技术”且仅设九级（排除上将），海军/空军分别冠名。 | `art7_ten_ranks_bijection_and_tiers`、`art8_technical_officer_excludes_shangjiang_only` |
| 第 9–12 条 | 职务等级编制军衔；**中央军委主席不授予军衔**、副主席与委员为上将；第 11 条 14 个职务中，副大军区职与正军职共享 `{少将, 中将}`、正连职与副连职共享 `{中尉, 上尉}` 仅主次顺位互换；第 12 条专业技术高/中/初三档共同交集恰为 `中校`、`少校`。 | `art9_post_establishment_iff`、`art10_cmc_chairman_no_rank_others_shangjiang`、`art11_band_properties`、`art12_tech_band_triple_overlap_and_no_shangjiang` |
| 第 13–16 条 | 按编制授衔、五项授衔依据、六类学历初授（仅大学专科总政治部裁量替代衔上浮一级，本科/硕士/博士均下浮一级）、战时士兵/文职/非军事人员渠道及三级首次授予批准权限。 | `art13_division_full_band_boundary`、`art14_five_bases_iff`、`art15_associate_only_upward_discretion`、`art15_wartime_soldier_requires_wartime`、`art16_initial_grant_authority_partition` |
| 第 17–23 条 | 平时 2/3/4 年精确公历晋级期限（闰日 `2024-02-29` 加 2 年截断至 `2026-02-28`、加 4 年为 `2028-02-29`）、院校学习计入期限、大校以上选升、逐级晋升、违纪延期或退役、职务提升提前晋至下限、立功提前、军委副主席/委员晋上将；第 23 条证明专业技术上校/中校/少校与副营职少校晋升权限低于第 16 条首授权限。 | `art17_calendar_leap_day_and_selection_boundary`、`art18_step_promotion_exact`、`art19_delay_or_retire_iff`、`art20_floor_promotion_boundaries`、`art21_merit_disjunction_and_top_bound`、`art22_cmc_vice_and_member_only`、`art23_vs_art16_authority_downgrade` |
| 第 24–26 条 | 不胜任下调至上限（副大军区职中将调正军职因上限相同不降衔）；第 24 条“原军衔批准权限”在经第 23 条晋升的专业技术上校处出现第 16 条 vs 第 23 条双读分歧；第 25 条少尉豁免降级，“该级军衔”指原衔还是降后衔在 `上校→中校` 处产生双读分歧；第 26 条降后公历重算及改正加显著成绩缩短期限。 | `art24_prior_authority_disagreement`、`art24_corps_full_same_ceiling_no_reduction`、`art25_shaowei_exempt_and_authority_disagreement`、`art26_reset_and_shortening_conjunction` |
| 第 29–35 条 | 军委颁布标志办法、佩带相符义务、预备役/士兵/武警另行或共同规定、两总部制订并报军委批准实施办法及 1994-05-12 修正施行边界。 | `art29_cmc_promulgation_iff`、`art30_insignia_must_match_held_rank`、`art31_reserve_separate_iff`、`art32_soldier_joint_rulemaking_iff`、`art33_pap_joint_rulemaking_iff`、`art34_implementing_requires_cmc_approval`、`art35_effective_date_boundary` |

### 二、《中华人民共和国消防救援衔条例》（`cn_04_068`，第 1–8、10–16、18–20、22–24、26–28 条）

模块：`CnLaw.Semantics.Administrative.FireRescueRank.FireRescueGradesAndPosts`、`FireRescueLifecycle`。

| 条款 | 模型与可核验边界 | 公开定理 |
| --- | --- | --- |
| 第 1–6 条 | 宪法依据与三化目标、国家行政编制在职人员三要件、含“相应待遇依据”的四重性质、逆向职务隶属反转（含领导职务优先）、应急管理部主管及三轨人员设置。 | `art1_purpose_conjunction`、`art2_scope_three_elements_iff`、`art3_nature_four_elements_iff`、`art4_superiority_override_and_silence`、`art5_competent_authority_iff`、`art6_track_counts` |
| 第 7–8、10–11 条 | 管理指挥三等十一级与 11 个管理指挥职务构成严格一一双射；专业技术二等八级冠以“专业技术”并排除总监层三衔；第 11 条三档技术职务的唯一三重交点为 `三级指挥长`。 | `art7_eleven_commander_ranks_bijection`、`art8_technical_excludes_commissioner_tier`、`art10_commander_post_rank_bijection`、`art11_unique_triple_overlap_sanji_zhihuizhang` |
| 第 12 条 | 消防员工作年限八档采用 `TimePeriod.Ymd` 精确公历周年计算；显性证出第（七）项“满二年”（`≥ 2`）与第（八）项“二年以下”在恰好满 2 周年（含闰日截断 `2020-02-29 → 2022-02-28`）处的字面含本数重叠 vs 体系互斥双读分歧。 | `art12_two_year_boundary_disagreement_and_calendar_exact` |
| 第 13–16 条 | 五项授衔依据；第 14 条高校毕业生初授中专科/本科同授四级指挥员、**博士直接授一级指挥员跳过二级指挥员**；第 15 条消防员三类初授渠道（退役士兵仅计实际服役年限或经核准合并计入的工作时间区间，显式扣除退役后无其他可计工作的空档）；第 16 条四档首次授予权限（支队级不参与首次授予，三级指挥长/一级指挥员含森林消防分流）。 | `art13_five_bases_iff`、`art14_doctorate_skips_erji_zhihuiyuan`、`art15_channels_boundary`、`art15_retired_soldier_post_discharge_gap_invariant`、`art16_initial_no_detachment_and_forest_split` |
| 第 18–20、22 条 | 逐级/四项品行/培训合格六要件刚性门控；第 19 条第 2 款证明仅当消防员同时满足高考统招、全日制大专以上学历与规定学制三要件时，高校学习时间**视同晋衔工作时间且由本款明确排除计入工龄**，而在要件待核或明确域外时将“未获本款视同”与“本款明确排除工龄”严格分立（工龄分量保持 `undetermined`，既不越域排除亦不推定应计）；第 20 条精准证明恰有 5 个管理指挥衔（`二级指挥长`至`三级指挥员`）的晋升批准权限与第 16 条首授不同，四级指挥员无晋升项；第 22 条重大贡献与德才突出并立提前晋升。 | `art18_training_and_conduct_gate_iff`、`art19_college_time_counts_for_rank_never_seniority`、`art20_vs_art16_five_ranks_shift`、`art22_merit_requires_both` |
| 第 23–24、26–28 条 | 仅退休保留衔级而退出/调离/辞职/辞退不予保留；第 24 条不胜任下调“原衔级批准权限”在普通队伍 `二级指挥长` 处证出第 16 条 vs 第 20 条双读分歧；第 26 条开除或判处剥夺政治权利/有期徒刑以上刑罚（含退休后犯罪）相应取消；第 27 条国务院制定标志办法及第 28 条 `2018-10-27` 施行边界（区别于 10-26 通过日）。 | `art23_only_retirement_retains`、`art24_erji_zhihuizhang_authority_disagreement`、`art26_cancellation_active_and_retired`、`art27_state_council_rulemaking_iff`、`art28_effective_date_boundary` |

### 三、《中华人民共和国海关关衔条例》（`cn_04_041`，第 1–6、9–14、16–18、20–23 条）

模块：`CnLaw.Semantics.Administrative.CustomsRank.CustomsRankLifecycle`。

| 条款 | 模型与可核验边界 | 公开定理 |
| --- | --- | --- |
| 第 1–6 条 | 宪法依据与队伍建设目标、六类海关机构国家公务员资格及**海关缉私警察排除至人民警察警衔制度**、三重关衔性质、职务等级编制原则、逆向职务隶属反转（同衔未规定）及海关总署主管。 | `art1_purpose_conjunction`、`art2_anti_smuggling_police_excluded`、`art3_nature_conjunction`、`art4_post_establishment_iff`、`art5_duty_override_and_equal_silence`、`art6_competent_authority_iff` |
| 第 9–11、17 条 | 四项授衔依据、招考录用与调任须确定职务后授衔；第 11 条四档批准权限中证出“一级关务督办以下”含本数读法无缝覆盖全部 13 级，而不含本数读法恰在 `一级关务督办` 处产生权限真空；第 17 条明示晋级批准权限与第 11 条完全一致。 | `art9_four_bases_iff`、`art10_post_determination_required`、`art11_complete_under_inclusive_and_disagreement_at_yiji_duban`、`art17_promotion_equals_art11_initial` |
| 第 12–14、16 条 | 第 12 条（1–4 级每 3 年、5–7 级每 4 年精确公历晋升）与第 14 条（8–12 级选升）在全部 12 个可晋升关衔上构成零重叠、零空白划分；第 13 条区分期满考核合格晋升、期满不合格延期晋升、尚未期满不构成延期（`notYetDue`）、明确未期满且具突出功绩并经批准提前晋升，且期满状态未核定时保持 `undetermined`；第 16 条跨等培训合格门控覆盖三道跨等边界而**未将 `关务监督→海关副总监/总监` 列入**。 | `art12_calendar_step_and_leap_day_boundary`、`art12_and_art14_exact_partition_of_promotable_ranks`、`art13_appraisal_and_early_promotion_cases`、`art13_interval_undetermined_stays_undetermined_regression`、`art14_selection_promotion_iff`、`art16_three_boundaries_and_top_tier_asymmetry` |
| 第 18、20–23 条 | 第 18 条退休保留关衔但**明文禁止佩带标志**，调离/辞职/辞退不予保留；第 20 条处分降级随原关衔权限、按降后等级公历重算期限且**二级关务员豁免**；第 21 条开除或判处剥夺政治权利/有期徒刑以上刑罚（含退休犯罪）取消关衔且**不再履行批准手续**；第 22 条国务院标志办法及第 23 条 `2003-02-28` 施行边界。 | `art18_retired_retains_rank_but_cannot_wear_insignia`、`art20_exemption_original_authority_and_reset`、`art21_automatic_cancellation_no_approval_procedure`、`art22_state_council_rulemaking_iff`、`art23_effective_date_boundary` |

### 四、待法学复核边界与跨规范核验说明

1. **三类诚实边界（交由法学复核定性，不擅自宣称无条件漏洞）**：
   - **待补解释空白线索**：军官军衔条例第 24 条“原军衔批准权限”在经第 23 条晋升专业技术上校处的归属、第 25 条“该级军衔”指代原衔还是降后衔；消防救援衔条例第 24 条在 5 个首授与晋升权限偏移衔级处的归属；三部条例同衔无职务隶属时的上下级顺位；海关关衔条例第 16 条跨等培训与第 15 条职务提升补足下限的衔接。
   - **立法技术措辞边界线索**：消防救援衔条例第 12 条第（七）项“满二年”与第（八）项“二年以下”在恰好满 2 周年当日的边界措辞重叠；海关关衔条例第 11 条第（三）（四）项“一级关务督办以下”须采含本数理解方消除第 5 级权限空白，以及第 2 条列出的“办事处”在第 11 条中的归口依赖组织隶属事实。
   - **政策性制度阶梯设计**：军官军衔条例第 15 条学历初授裁量方向不对称、消防救援衔条例第 14 条博士初授跳过二级指挥员、第 19 条高校学制视同晋衔工作时间不计入工龄、海关关衔条例第 16 条不要求关务监督晋升副总监/总监参加跨等培训、第 18 条退休保留但禁佩标志、第 21 条免办批准手续自动取消以及三法刑事取消门槛差异（军官 3 年以上有期徒刑 vs 消防与海关有期徒刑以上刑罚）。
2. **配套规范核查**：已核对仓库官方镜像中的《海关关衔标志式样和佩带办法》（国务院令，8 条）与《消防救援衔标志式样和佩带办法》（国务院令，8 条），两部行政法规仅规范标志式样与佩带细节，未对上述授权权限归属、消防员 2 年临界措辞或海关第 15/16 条衔接作出额外解释。
