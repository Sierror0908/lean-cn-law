## 《水法》与《防沙治沙法》全法条文建模、边界核验与责任衔接

本专题补齐两部生态环境领域基础法律尚未覆盖的全部条文，并与既有模型严格隔离、不重复改写既有文件：

- [《中华人民共和国水法》](https://www.mee.gov.cn/ywgz/fgbz/fl/201610/t20161008_365107.shtml)（`cn_07_007`）：采用 2016-07-02 修正施行文本（共 82 条）。既有专题已覆盖第 53、67、71 条，本次新增覆盖其余全部 79 条（第 1–52、54–66、68–70、72–82 条），共 7 个模块、167 条公开定理（覆盖分片登记 86 条代表定理）。
- [《中华人民共和国防沙治沙法》](https://www.mee.gov.cn/ywgz/fgbz/fl/201811/t20181114_673626.shtml)（`cn_07_012`）：采用 2018-10-26 修正施行文本（共 47 条）。既有专题已覆盖第 10、15–17、20–22、24–29、34–35、37–44 条，本次新增覆盖其余全部 24 条（第 1–9、11–14、18–19、23、30–33、36、45–47 条），共 2 个模块、52 条公开定理（覆盖分片登记 24 条代表定理）。

所有法条引文均逐字核对自仓库固定官方镜像（`lexifina/china-law@8cfb75cfc5`）。事实条件统一采用 `FactStatus` 三值语义，未查明或存在冲突的事实保留未定，不推定为合规或否定，且全部 9 个模块中的三态规则均配有完整等式或成立/否定双分支充要刻画定理（`*_eq` / `*_negated_iff` / `*_tristate_iff`）；金额统一以非负整数「分」表示，比例与滞纳金采用整数交叉相乘精确计算（不引入舍入规则）；跨法废止临界日期与留存施行日采用公历 `Ymd` 精确比较，杜绝固定天数近似。

### 一、《中华人民共和国水法》模块与关键边界（79 条）

| 模块 | 覆盖条款 | 核心规则与关键边界 | 代表定理 |
| --- | --- | --- | --- |
| `CnLaw.Semantics.Ecology.WaterLaw.GeneralAndGovernance` | 第 1–13 条 | 领域与地表水/地下水范围；国家所有权与农村集体水塘、自建自管水库使用权（须同时满足修建和管理两项要件）；第 5 条县级以上水利基建与纳入计划全称三态等式（计划未查时保持未定）；取水许可与农村集体水塘水库但书；流域管理与行政区域管理分级职权 | `art2_scope_iff`, `art3_reservoir_requires_both_built_and_managed`, `art5_infrastructure_duty_eq`, `art7_permit_and_exemption_iff`, `art12_competence_eq` |
| `CnLaw.Semantics.Ecology.WaterLaw.Planning` | 第 14–19 条 | 四类流域/区域规划分类；第 15 条全五类服从顺位及综合规划/涉土专业规划多规协调全称等式；第 17 条全部五条编制审核批准备案路线与未明分支全称等式；第 18 条严格执行与原批准机关修改锁全称等式；第 19 条按重要/跨省江河湖泊（流域机构同意书）、其他江河湖泊（地方水行政部门同意书）、非江河湖泊水工程（如第 79 条地下水源调配工程，保留流域综合规划要求但不适用江河湖泊同意书禁开工门槛，且不据此推定整体开工许可）及选址未明四分支与跨区行业征询全称等式 | `art15_compliance_eq`, `art17_approval_check_eq`, `art18_binding_and_modification_eq`, `art19_project_commencement_eq`, `art19_local_consent_insufficient_on_cross_provincial` |
| `CnLaw.Semantics.Ecology.WaterLaw.Development` | 第 20–31 条 | 城乡居民生活用水优先及干旱半干旱地区生态用水；跨流域调水四要件；缺水地区限制城市规模与高耗水项目；农村集体修建水库审批；第 27 条永久拦河闸坝通行设施/获准补救、施工蓄水安排与费用承担及建坝后通航预留双分量全称等式；第 30 条生态流量、水位与自然净化能力调度义务完整三态刻画；违反规划治理责任与疏干排水补救补偿 | `art21_priority_iff`, `art25_rural_water_spec`, `art27_dam_compliance_eq`, `art30_flow_duty_iff`, `art30_flow_duty_negated_iff`, `art30_flow_duty_tristate_iff`, `art31_liability_spec` |
| `CnLaw.Semantics.Ecology.WaterLaw.Protection` | 第 32–43 条 | 第 32 条三分量全称等式：水功能区划分级审批（对照 2018 年机构改革前后称谓）、第 3 款水域纳污能力核定与限制排污总量意见（独立于日常是否超标）及第 4 款水质超标双线报告通报；第 34 条饮用水水源保护区排污口禁令、江河湖泊新改扩排污口双部门同意与环评审批全称等式及双候选分歧；第 38 条涉河建设审查合规与损坏补偿（含「违法工程除外」但书）双分量全称等式；第 40 条围湖造地绝对禁止、退地还湖与围垦河道四步审批例外三分量全称等式；第 42 条明确区分安全保障触发、限期除险触发与地方政府履行状态（水行政部门监督职责与具体期限另标范围）；第 43 条保护范围划定与四类危害活动禁令双分量全称等式（仅影响运行或仅危害安全可否单独触发待法学复核） | `art32_zoning_capacity_and_monitoring_eq`, `art32_agency_name_candidates_disagree`, `art34_outlet_rules_eq`, `art38_river_works_eq`, `art40_reclamation_eq`, `art42_safety_duty_eq`, `art43_protection_rules_eq` |
| `CnLaw.Semantics.Ecology.WaterLaw.AllocationAndConservation` | 第 44–52、54–55 条 | 两级水中长期供求规划；跨省/省内水量分配与旱情预案及边界河流项目批准；年度用水总量控制边界；第 48 条直接取水许可与水资源费义务及合规双分量全称等式、候选分歧与普通独立塘库无分歧对照；超定额累进加价精确边界；第 50 条农业节水防渗与效率提升；淘汰名录经营性使用停止义务；第 52 条城市人民政府四项节水义务域内外全称等式；供水四项定价原则 | `art47_total_and_quota_eq`, `art48_withdrawal_permit_eq`, `art48_art7_exemption_divergence`, `art49_metering_and_surcharge_eq`, `art51_industrial_and_phaseout_eq`, `art52_urban_saving_out_of_scope_eq`, `art52_urban_saving_in_scope_eq`, `art55_water_fee_and_pricing_iff` |
| `CnLaw.Semantics.Ecology.WaterLaw.DisputesAndSupervision` | 第 56–63 条 | 第 56 条跨行政区域水事纠纷裁决强制执行与交界禁建/现状冻结双分量全称等式；第 57 条单位与个人水事纠纷可调解、可直接民事诉讼（非调解前置）及单方改现状违法三分量全称等式；临时处置措施服从义务；第 60 条四项水政监督检查措施与措施未明返回未定全称等式、配合义务、亮证义务与上级责令改正 | `art56_inter_regional_dispute_eq`, `art57_private_dispute_eq`, `art60_power_authorized_eq`, `art62_credential_duty_iff` |
| `CnLaw.Semantics.Ecology.WaterLaw.LiabilityAndSupplementary` | 第 64–66、68–70、72–82 条 | 第 64 条公职渎职刑责与处分分流（严重后果作为共同门槛之适用待法学复核）；第 65 条三款触发与 1 万至 10 万元全区间内外边界全称等式（含第 1 款触发、±1 分边界、补办未准但按期拆除对照与第 2/3 款轻重倒挂）；第 66、68、69、72 条各分量全称等式及第 69 条独立无证前提下吊销许可证错配；第 70 条任意正欠费 `m > 0` 与任意天数 `d` 之分子临界等价、`d ≥ 501` 精确整分滞纳金分歧（含 `m = 500, d = 502` 对照）、部分滞纳 `0 < m ≤ T` 时两罚款区间不交充要条件 `T > 5m` 及 `T = 5m` 共端点证明与双候选分歧；第 73 条单纯字面沉默全称等式；第 75 条跨区限域与域内四类违法触发全称等式；第 78 条国际条约优先与保留条款；第 81 条防洪转致与 2026-08-15 废止切换双分量全称等式及第 82 条原施行日留存全称等式 | `art65_fine_assessment_eq`, `art65_p2_vs_p3_penalty_inversion_under_chained_reading`, `art66_sanction_eq`, `art69_withdrawal_sanction_eq`, `art70_fee_default_sanction_eq`, `art70_general_late_fee_crossing`, `art70_fine_base_interval_and_candidates_spec`, `art72_liability_eq`, `art73_embezzlement_eq`, `art75_sanction_eq`, `art81_referrals_eq`, `art82_effective_date_boundary_eq` |

### 二、《中华人民共和国防沙治沙法》模块与关键边界（24 条）

| 模块 | 覆盖条款 | 核心规则与关键边界 | 代表定理 |
| --- | --- | --- | --- |
| `CnLaw.Semantics.Ecology.DesertificationControl.GovernanceAndPlanning` | 第 1–9、11–14、18–19 条 | 立法目的与第 2 条四项输出全称等式及肯定/否定/未定对照（第 2 款广义标记属外部输入，不反推纯气候情形之法理涵摄）；七项工作原则；第 4 条按国务院（第 1 款计划义务）、沙化区县级以上地方政府（计划、措施与第 3 款人大报告三项义务）、沙化区乡级地方政府（不负计划与报告义务，但负第 2 款采取有效措施义务，措施取 0/?/1 时首项依次为 0/?/1）及层级未明四类主体之双分量全称等式；土地使用人防沙与治沙双层义务；表彰与重奖两档；第 11 条三级规划编制审批与修改锁双分量全称等式；第 12 条应划封禁保护区触发与全国/省级规划专属权限双分量全称等式；第 14 条双线监测报告全称等式；第 18 条任意实际载畜量与上限（含严格小于上限）全称等式与区间定理；流域水资源规划兼顾植被保护用水 | `art2_p1_applicability_eq`, `art2_p3_statutory_narrowing_eq`, `art2_p4_planned_land_scope_eq`, `art4_government_duties_eq`, `art11_planning_and_modification_eq`, `art12_closed_protection_zone_eq`, `art14_local_monitoring_eq`, `art18_carrying_capacity_eq`, `art18_carrying_capacity_range_spec`, `art19_water_vegetation_iff` |
| `CnLaw.Semantics.Ecology.DesertificationControl.MeasuresAndLiability` | 第 23、30–33、36、45–47 条 | 四类植被恢复开放措施；已沙化土地八类沿线周边区域单位治理责任制全称等式；农村集体集中治理自愿前提与补偿全称等式；财政项目预算与七类项目子项目；第 33 条第 3 款投资防沙治沙两阶段税收优惠不对称全称等式（投资阶段强制免征各种税收 vs 取得一定收益后裁量免征或减征；**投资者**阶段未明时两项均未定，非投资主体阶段未明仍返回双否）；六大科研优惠领域；第 45 条监督管理人员非罪渎职字面空白全称等式与候选解释分歧（外部处分候选以具体人员身份及外部处分法条依据由外部核定为前提）；第 46 条六部有关法律闭合枚举与 2026-08-15《环境保护法》废止切换全称等式；第 47 条原施行日留存全称等式 | `art23_restoration_iff`, `art30_unit_responsibility_eq`, `art31_collective_centralized_treatment_eq`, `art33_tax_preference_eq`, `art45_oversight_liability_eq`, `art45_non_criminal_gap_and_candidate_disagreement`, `art46_cited_statute_in_force_eq`, `art47_effective_date_boundary_eq` |

### 三、显性证明的规范张力、待复核分歧与跨法线索

全部候选解释（`art32AgencySuccessionCandidate`、`art34OutletAgencyCandidate`、`art48ExemptionCandidate`、`art65P2FineCandidate`、`art70LateFeeCandidate`、`art70FineBaseCandidate`、`art45Candidate`）均按解释内核绑定适用域、依据、实际分量并保持 `.unverified` 状态，仅以纯内核严格证成前提与分歧条件，不预判定为立法缺陷，交由法学复核定性：

1. **《水法》第 65 条第 2 款与第 3 款的「并处」作用域分歧与轻重倒挂**：第 2 款（未经同意擅自修建）将「并处一万元以上十万元以下罚款」置于两段「逾期不补办→逾期不拆除→强行拆除」之后；而第 3 款（虽经同意但未按要求修建）直接触发强制罚款。按链式字面读法，未经同意但按期补办或补办未准后按期拆除者均不触发第 2 款罚款，反轻于获同意但施工偏差者（`art65_fine_assessment_eq`、`art65_p2_vs_p3_penalty_inversion_under_chained_reading`、`art65_p2_candidates_disagree`）。
2. **《水法》第 70 条按日千分之二无封顶滞纳金与《行政强制法》第 45 条第 2 款冲突及部分滞纳计罚悬崖**：
   - **已证算术域与前提限定**：对任意正滞纳额 `m > 0` 与任意滞纳天数 `d`，`art70_general_late_fee_crossing` 证明 `2md ≤ 1000m ↔ d ≤ 500`、`2md = 1000m ↔ d = 500`、`1000m < 2md ↔ d ≥ 501`，并对任意 `d ≥ 501` 与精确整分字面滞纳金 `1000p = 2md`（含 `m = 500, d = 502, p = 502`）证成字面校验与封顶校验分歧（`m = 1, d = 501` 字面值 1.002 分无整分解，模型不引入舍入）。须注意《行政强制法》第 45 条第 1 款先有行政决定及逾期不履行前提、第 2 款上限对应金钱给付义务，而本条滞纳金基数为滞纳部分；上述算术比较以假定二者基数相等为前提，不据此断言现实存在违法收费；且水资源费改税试点已自 2024 年 12 月 1 日全面实施，旧水资源费与水资源税须分开适用。
   - **部分滞纳罚款区间条件**：对任意 `0 < m ≤ T`，`art70_fine_base_interval_and_candidates_spec` 证明按滞纳部分计罚区间 `[m, 5m]` 与按应缴全额计罚区间 `[T, 5T]` 不相交当且仅当 `T > 5m`，且当 `T = 5m` 时两区间恰在端点 `5m = T` 相接（具体债务上限与部分补缴计罚基数留待法学复核）。
3. **《水法》第 69 条第（一）项与吊销许可证作用域错配及第 48 条与第 7 条但书衔接**：
   - 第 69 条「未经批准擅自取水」本身并不在逻辑上推出主体未持有任何其他取水许可证，故模型以 `holdsExistingPermit` 为独立事实输入；在给定无证（`holdsExistingPermit = .negated`）前提下，即便情节严重亦无可执行吊销标的（`art69_withdrawal_sanction_eq`、`art69_unapproved_serious_revocation_mismatch`）。
   - 第 48 条第 1 款未重述第 7 条农村集体水塘水库但书，且须结合《取水许可和水资源费征收管理条例》第 4 条第（一）项理解；`art48_withdrawal_permit_eq` 与 `art48_art7_exemption_divergence` 的分歧见证建立在外部认定农村集体河道拦蓄水库属直接江河取水之假设上（该归类待法学复核），若属普通独立塘库且三类直接自然水源均否，两读法一致返回免证合规而不分歧。
4. **《水法》第 32、34 条机构改革旧称沿用与第 81 条第 2 款、《防沙治沙法》第 46 条跨法废止切换**：
   - 第 32、34 条仍称「环境保护行政主管部门」，模型已建立对应 `Interpretation.Candidate` 证成名称承继开关导致的分歧（`art32_agency_name_candidates_disagree`、`art34_outlet_rules_eq`）；因 2018 年国务院机构改革方案同时整合了水功能区划与入河排污口设置管理职责，名称承继开关本身不独自证明现行部委职权配置。
   - 《水法》第 81 条第 2 款援引《水污染防治法》、《防沙治沙法》第 46 条援引《环境保护法》，二法均自 2026-08-15 起依《生态环境法典》第 1242 条废止（`art81_referrals_eq`、`art46_cited_statute_in_force_eq`）；模型仅核查 2026-08-15 这一次废止切换，不据此确定任意历史日期的有效性或新法典具体承接结果。
5. **非罪字面沉默对照**：《水法》第 73 条与《防沙治沙法》第 45 条均仅规定「构成犯罪的，依法追究刑事责任」。其中《水法》第 73 条模型仅刻画本条字面沉默（`art73_embezzlement_eq`、`art73_non_criminal_literal_silence`），**不主张内置第二种候选解释**，亦不推论外法免责；《防沙治沙法》第 45 条另在给定外部处分法条依据与具体人员身份前提下提供双候选分歧对照（`art45_oversight_liability_eq`、`art45_non_criminal_gap_and_candidate_disagreement`），相关外部处分适用留待法学复核。

### 四、适用边界与既有专题衔接

- 《水法》第 53、67、71 条沿用既有模块 `CnLaw.Semantics.Ecology.Water.Facilities`、`CnLaw.Semantics.Administrative.FixedFines.Ecology` 与 `WaterOutlet`。
- 《防沙治沙法》第 10、15–17、20–22、24–29、34–35、37–44 条沿用既有模块 `CnLaw.Semantics.Ecology.Desertification.{Treatment,Project,Remedies}`（其中第 37、43、44 条私营主体非罪责任衔接已由 `Desertification.Remedies` 证成）。
- 配套行政法规（如《取水许可和水资源费征收管理条例》《河道采砂管理条例》）、水资源费改税试点税法规范及 2026 年修订后文本差异不在本专题现行骨架版别范围内，留待配套专题另行建模。
