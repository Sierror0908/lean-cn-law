## 《反间谍法》与《反有组织犯罪法》全法实质规则形式化映射

本分片汇集两部刑法部门国家法律的补全形式化模型，与仓库既有模块衔接后分别达到全法逐条覆盖：

- [《中华人民共和国反间谍法》](http://www.npc.gov.cn/npc/c2/c30834/202304/t20230426_429064.html)（全国目录 `cn_08_002`，2023-04-26 修订，2023-07-01 施行，共 71 条）：补全第 1–24、28–29、32、34、36–71 条（共 64 条，含对第 62 条的三值语义升级），衔接既有 `CnLaw.Semantics.Criminal.Counterespionage.Measures`（第 25–27、30–31、33、35 条），实现 71/71 全法覆盖。
- [《中华人民共和国反有组织犯罪法》](http://www.npc.gov.cn/npc/c2/c30834/202112/t20211224_315575.html)（全国目录 `cn_08_003`，2021-12-24 通过，2022-05-01 施行，共 77 条）：补全第 1、2(3)、3–10、11(1)、12–14、15(1)、16–18、20–22、23(2)、24–26、27(1)、28–44、45(1–2)、46–48、50–70、72–77 条（共 74 条，含既有已覆盖条款之未覆盖款项及第 37 条三值矩阵升级），衔接既有 `AntiOrganizedCrime/Emergency.lean`（第 27(2)、71 条）与 `AntiOrganizedCrime/Prevention.lean`（第 2(1–2)、11(2)、15(2)、19、23(1)、45(3)、49 条），实现 77/77 全法覆盖。

所用引文均逐字核对自全国人大公布有效文本及仓库固定镜像，金额统一采用精确整数“分”，自然年与公历日计算全部调用 `CnLaw.Kernel.TimePeriod`，事实状态采用三值 `FactStatus`（已核实、否定、未决），且全部 6 个模块中的三态规则均配有完整等式或成立/否定双分支充要刻画定理（`*_eq` / `*_negated_iff` / `*_tristate_iff`）。

### 一、《中华人民共和国反间谍法》（`cn_08_002`）

模块前缀：`CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.`

| 模块 | 条款范围 | 核心规则与关键边界 | 代表性证明 |
| --- | --- | --- | --- |
| `CounterEspionageScopeAndPrevention` | 第 1–22 条 | 间谍行为六项法定情形与第三国间谍活动须危害我国国家安全方适用本法；第 11 条执法信息用途限定与五类保密义务；第 14–15 条国家秘密载体与国务院国家安全主管部门确认的专用间谍器材禁令；第 16 条举报与他机关立即移送；第 17–20 条重点单位制度、脱密期监管与物防技防；第 21–22 条安全控制区域省级批准划定、建设项目许可及隐患检查严格审批。 | `espionage_and_third_country_iff`、`third_country_requires_prc_harm`、`art11_conduct_and_info_iff`、`art14_secret_acquisition_breach_iff`、`art15_spy_equipment_breach_iff`、`art18_key_unit_declass_duty_iff`、`art21_control_zone_licensing_iff`、`art22_tech_inspection_iff` |
| `CounterEspionageInvestigationAndSafeguards` | 第 23–24、28–29、32、34、36–52 条 | 第 24 条分列查验身份问询与查看随带物品两项许可输出：依合取读法查看物品另须身份不明且有间谍行为嫌疑，并全称证明依法执行任务未核（`.undetermined`）及非本条任务（`.negated`）时对任意其余三态均恒返回未决（`(.undetermined, .undetermined)`，属本条作用域输出约定，不判断其他法律依据能否授权）、已核任务下两项各自的否定充要条件，以及 `(0,1,1,1)` 与“身份已明但有嫌疑”的对照场景；第 28 条女性身体检查须由女性工作人员进行；第 34 条境外人员不准入境专属国务院国家安全主管部门（含三态完整刻画）；第 36 条常规通报七项网络处置措施与紧急直令仅限三项措施（修复漏洞、停止相关传输、暂停相关服务）的真子集边界及风险消除后恢复义务；第 43 条限制进入区域须叠加批准；第 46 条依职权保护营救与依请求保护；第 52 条检举控告受理与对支持协助者及检举控告人同等反压制打击报复保护。 | `art24_baggage_check_conjunctive`、`art24_unverified_assignment_undetermined`、`art24_out_of_scope_assignment_undetermined`、`art24_verified_assignment_negated_iff`、`art28_female_body_requires_female_staff`、`art34_foreign_entry_ban_iff`、`art34_foreign_entry_ban_negated_iff`、`art34_foreign_entry_ban_tristate_iff`、`art36_emergency_scope_strict_subset`、`art36_emergency_rejects_unlisted_measure`、`art43_restricted_area_requires_approval`、`art46_safety_protection_iff`、`art52_protects_complainants_and_assistants` |
| `CounterEspionageLiabilityAndRemedies` | 第 53–71 条 | 第 54 条个人 5 万元与单位 50 万元阈值处的全称低档封顶与高档 1 至 5 倍罚款区间公式及双罚制责任人员基数分歧；第 55 条自首立功、重大立功奖励及境外受胁迫诱骗如实说明且有悔改表现不予追究三分量全称等式；第 56–59 条防范义务四级递进追责、违建升级与数据调取转致；第 60–61 条妨害行为与涉密器材罚则边界；第 62–65 条涉案财物三项处置与境外利益追缴；第 66 条驱逐出境自被驱逐之日起十年自然年不准入境（闰日 2024-02-29 精确收束至 2034-02-28）全称双分量等式与最终决定；第 67–68 条告知听证、60 日复议前置与 15 日起诉期；第 69–71 条工作人员追责、准用及施行日（2023-07-01）。 | `art54_fine_ranges_eq`、`art54_threshold_fivefold_ceiling_cliff`、`art54_dual_penalty_gain_basis_divergence`、`art55_leniency_and_exemption_eq`、`art56_to_art58_full_components_eq`、`art32_art60_noncriminal_refusal_gap`、`art52_art60_whistleblower_retaliation_asymmetry`、`art14_art15_art61_organization_no_fine_asymmetry`、`art62_art63_nonconfiscable_related_property_gap`、`art66_deportation_expulsion_eq`、`art66_ten_year_ban_exact_calendar`、`art66_art68_finality_tension_and_reconsideration_first` |

### 二、《中华人民共和国反有组织犯罪法》（`cn_08_003`）

模块前缀：`CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.`

| 模块 | 条款范围 | 核心规则与关键边界 | 代表性证明 |
| --- | --- | --- | --- |
| `OrganizedCrimeGovernanceAndPrevention` | 第 1、2(3)、3–10、11(1)、12–14、15(1)、16–18、20–21 条 | 第 2 条第 3 款境外黑社会组织境内发展犯罪或境外侵害我国国家/公民四类连结点；第 6–10 条五机关分工制约、协助保护、举报奖励、政府考评与三层宣传；第 12 条村居委会候选人前科与线索联审；第 14 条书面意见建议与书面反馈；第 16 条五类网络处置命令与电信主管部门阻断境外来源信息；第 17–18 条反洗钱报案与矫正安置帮教；第 20 条涉黑涉恶核心人员开办企业及任高管审查监管；第 21 条境外黑社会人员出入境三项决定及发现入境扣留通知。 | `art2p3_overseas_triad_iff`、`art5_legality_rights_iff`、`art12_grassroots_vetting_iff`、`art14_written_suggestions_iff`、`art16_online_governance_iff`、`art17_aml_report_iff`、`art20_enterprise_scrutiny_iff`、`art21_border_control_iff` |
| `OrganizedCrimeProcedureAndAssets` | 第 22、23(2)、24–26、27(1)、28–44、45(1–2)、46–48 条 | 第 23 条第 2 款软暴力四要件；第 27 条第 1 款县级以上公安机关负责人批准查询金融财产信息；第 30 条异地羁押强制通知家属与辩护人；第 33 条五项配合立功从宽及组织者领导者严格适用；第 34–38 条财产刑强制与任意分层、跨省异地执行、减刑假释省级复核与强制开庭通知双向主体对照；第 41 条无关财物三日以内解除退还精确公历日及必需生活费用物品保留；第 43 条债券股票基金份额先行变现须经权利人申请且无损国家被害人利益和诉讼；第 45–46 条混合财产等值追缴整数分守恒与家庭财产实际用于犯罪限额；第 47 条黑社会性质组织犯罪逃匿通缉满一年自然年次日起不能到案（不计起算日，跨闰年 366 日与闰日收束至 2 月 28 日，严格晚于届满日触发）或死亡特别没收全称双分量等式。 | `art23p2_soft_violence_iff`、`art27p1_property_query_iff`、`art30_remote_custody_notice_iff`、`art33_org_leader_strict_leniency`、`art36_parole_broader_than_commutation`、`art36_art37_double_subject_asymmetry`、`art41_three_day_release_calendar`、`art43_securities_require_rightholder_application`、`art45_commingled_fen_conservation`、`art46_family_property_cap`、`art47_fugitive_confiscation_eq`、`art47_exact_calendar_year_and_evil_force_asymmetry` |
| `OrganizedCrimeOfficialLiabilityAndCooperation` | 第 50–70、72–77 条 | 第 50–53 条国家工作人员六项涉黑涉恶情形、仅第（一）项组织领导参加强制从重处罚、办案人员五项禁令及防诬告澄清；第 54–57 条国际合作及境外合作材料因条约或我方承诺排除作为证据的例外；第 61–62 条证人保护六项措施与三级权限分工（第 3、4 项公安机关专属执行，第 5 项变更身份须国务院公安部门批准组织实施）；第 66–68 条刑责、涉未成年人从重及从业禁止通报；第 69 条一般档（5–10 日，可以并处 1 万元以下）与较重档（10–15 日，并处 1–3 万元）交界、被害人返还优先于没收及“司法机关”口径分歧；第 70 条衔接第 19 条五年自然年报告期效验与拒不改正处罚三分量全称等式；第 72–77 条转致追责、第 76 条复议诉讼自由选择（与《反间谍法》第 68 条复议前置跨法对照）与施行日（2022-05-01）。 | `art50_official_aggravation_iff`、`art57_intl_evidence_exclusion_iff`、`art62_identity_change_requires_mps`、`art62_contact_ban_requires_police_execution`、`art69_tiers_restitution_and_judicial_organ_divergence`、`art70_reporting_violation_penalty_eq`、`art70_five_year_calendar_and_refusal_bounds`、`art76_vs_counterespionage_art68_remedy_contrast`、`art77_effective_date_boundaries` |

### 三、已证明的条文边界、解释分歧与跨规范对照（待法学复核）

以下结论均严格依据现行有效成文法原文由纯内核机器证明，并已核查配套行政法规与部门规章；具体属于立法技术瑕疵、待补解释空白抑或立法有意留白，均保留给法学专家独立定性：

1. **《反间谍法》第 54 条五倍上限断崖与单位双罚制基数分歧**：个人违法所得由 49,999.99 元增至 50,000.00 元时，罚款上限由 5 万元骤增至 25 万元（单位在 50 万元处由 50 万元骤增至 250 万元）；第 3 款对直接责任人员“依照第一款的规定处罚”未明示以个人违法所得抑或单位违法所得作为倍比基数，两种读法在单位获利高而个人无直接获利时得出严格不相交的处罚区间。
2. **《反间谍法》第 32 条与第 60 条第（二）项口径差异**：第 32 条如实提供义务覆盖全部“间谍行为”（含尚不构成犯罪者），而第 60 条第（二）项罚则字面限“明知他人有间谍犯罪行为”。经核查，2017 年国务院《反间谍法实施细则》第 21 条曾就 2014 年旧法第 29 条补充“知道他人有间谍行为”情形，但 2023 年修法后正文仍沿用“间谍犯罪行为”表述且实施细则尚未对应修订。
3. **《反间谍法》第 52 条第 2 款与第 60 条第（六）项及第 14–15 条与第 61 条主体不对称**：第 52 条第 2 款同时禁止对支持协助者及“依法检举、控告”人压制与打击报复，而第 60 条第（六）项行政罚则字面仅列“依法支持、协助国家安全机关工作的个人和组织”；第 14、15 条同等约束“任何个人和组织”，但第 61 条仅授权警告或 10 日以下行政拘留、未授权罚款，使组织非罪违反第 14、15 条时在本条下既无法适用行政拘留也无罚款可罚。
4. **《反间谍法》第 62 条涉案财物处置空白与第 66 条第 2 款/第 68 条救济张力**：第 62 条第（二）（三）项字面未明示“非罪、有违法事实、与案有关但不属第 63 条等应没收销毁对象”的财物解除返还规则（待结合《行政强制法》第 28 条一般法兜底复核）；第 66 条第 2 款规定驱逐出境处罚决定为“最终决定”，而第 68 条对“行政处罚决定”普遍赋予 60 日复议与 15 日诉讼权且未加除外但书，形成特别法与一般条款的字面张力。
5. **《反有组织犯罪法》第 36 条与第 37 条双向主体不对称、第 47 条组织范围差异及第 69 条第（五）项“司法机关”分歧**：第 36 条第 2 款假释省级复核较第 1 款减刑复核少了“十年以上有期徒刑”门槛；恶势力组织首要分子受第 36 条严格复核却漏于第 37 条强制开庭通知，而黑社会性质组织普通成员相反；第 47 条逃匿通缉一年或死亡特别没收程序仅列明黑社会性质组织犯罪案件（与《公安机关反有组织犯罪工作规定》第 51 条一致），窄于第 45、46 条；第 69 条第（五）项“司法机关”是否涵盖依第 26 条核查线索的公安机关存在狭义与广义两种合理读法。
6. **两部法律行政救济模式对照**：对本法下的行政处罚决定不服且未经复议时，《反间谍法》第 68 条实行复议前置而排除直接起诉，《反有组织犯罪法》第 76 条则允许当事人自由选择行政复议或直接提起行政诉讼。

### 四、结果边界与使用说明

所有模型均仅刻画所引法条明文构成要件与法定边界，不替代个案事实认定、其他法律依据或有权机关解释。涉及公历自然年与自然日（第 66 条 10 年、第 68 条 60 日/15 日、第 41 条 3 日、第 47 条 1 年、第 70 条衔接第 19 条 5 年）的期限计算均未包含法定节假日顺延，遇节假日须结合法定节假日表另行核验。
