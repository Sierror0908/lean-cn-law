## 《资产评估法》与《审计法》全法规则补齐、期限边界与责任阶梯

本专题补齐两部经济法核心法律此前尚未形式化的全部 90 条条款，并集中核验两部法律在资格禁业、公历期限、机构改革旧称、零违法所得罚款边界、职责禁止授权与财政/财务收支责任分流等处的确定性逻辑：

- [《中华人民共和国资产评估法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4a57124de6414b9eb2db48bfcdaef0c3.html)（全国目录编号 `cn_05_047`）：2016-07-02 通过，2016-12-01 施行。与既有 `AssetAppraisal.Practice`、`AssetAppraisal.ReportSafeguards` 及 `MarketDuties.Organizations` 互补，补齐第 1–4、6–7、9–13、16–17、21–23、25、31–43、44–55 条（42 条），使全法 55 条实现完整覆盖。
- [《中华人民共和国审计法》](https://www.audit.gov.cn/n10018889/n10137162/n10137201/c10191187/content.html)（全国目录编号 `cn_05_021`）：2021-10-23 修正，2022-01-01 施行。复用既有 `Audit.Organization` 版本家族与组织身份及 `Audit.Procedure` 救济模型，补齐第 1–33、39–41、46、48–50、52、54–60 条（48 条），使全法 60 条实现完整覆盖。

所有引文均逐字核对自固定官方镜像（`lexifina/china-law@8cfb75cfc5`）。事实输入采用三值核验状态（成立、否定、未定），未查明事实绝不静默推定成立或否定，且全部 7 个模块中的三态规则均配有成立与否定分支的充要或完整三态刻画定理（`*_negated_iff` / `*_tristate_iff`）；凡法条规定公历月、年期间的，统一调用精确公历内核 `CnLaw.Kernel.TimePeriod`，不使用固定 365 日或 1825 日近似；罚款金额统一以整数“分”精确计算。

### 一、《中华人民共和国资产评估法》规则与边界证明

命名空间前缀：`CnLaw.Semantics.Economic.AssetAppraisalAndAudit`

| 模块 | 条款 | 核心要件、临界边界与反例发现 | 代表定理 |
| --- | --- | --- | --- |
| `AppraisalGeneral` | 第 1–4、6–7 条 | 资产评估六类客体与出具报告要件；自愿委托与须具备“涉国有资产/公共利益 + 法律行政法规规定”双要件的法定评估；设区的市级以上监管层级门槛（县级与乡级不具本条监管权）。 | `art2_definition_iff`、`art3_statutory_appraisal_iff`、`art7_county_lacks_supervision_competence` |
| `AppraisalGeneral` | 第 9–13 条 | 全国统一考试“专科以上学历 + 公民”门槛（含三态完整刻画）与官网实时名单；第 11 条刑罚执行完毕后不满五年禁业（区分任意故意犯罪与仅限评估/财务/会计/审计活动的过失犯罪），并证出跨闰年 1826 日与 1825 日近似的精确分歧；五项权利与八项义务（含利害关系回避与三类保密）。 | `art9_exam_eligibility_iff`、`art9_exam_eligibility_negated_iff`、`art9_exam_eligibility_tristate_iff`、`art11_calendar_five_year_leap_divergence`、`art13_recusal_iff` |
| `AppraisalInstitutions` | 第 16–17、21–23、25、31–32 条 | 领照后 30 日内备案（第 30 日及时、第 31 日逾期）与“工商行政管理部门”旧称多解释对照；质量控制/内控/供档三义务；风险基金或职业责任保险二选一；第 22 条对任意人数（含两人、三人及以上）全称刻画共同协商义务与履行状态，并独立证明法定评估、非法定评估及未确定三支选聘输出（复验三人未协商及法定选聘不合法/待查）；禁止回扣；投诉调查与答复缺一不可；超范围违法使用报告的法定免责。 | `art16_filing_thirty_day_boundary`、`art16_stale_agency_name_divergence`、`art22_two_parties_requires_consultation`、`art22_joint_consultation_any_party_count`、`art22_statutory_selection_three_branches`、`art22_three_parties_and_statutory_regression`、`art32_exemption_iff` |
| `AppraisalGovernance` | 第 33–43 条 | 行业协会分级设立、章程制定/核准/备案三步流程、九项法定职责、跨协会协作；会费标准公开及禁止以缴费数额作为任职条件；国务院部门专属基本准则制定权；设区的市级以上处罚通报与公开；禁止监管部门人员资金关联或利用职权招揽业务。 | `art34_charter_procedure_iff`、`art38_pay_to_play_breach`、`art39_only_state_council_formulates_basic_standards`、`art43_integrity_breach_iff` |
| `AppraisalLiability` | 第 44–55 条 | 第 44 条 1 年与第 45 条 5 年共享端点均存在裁量升必处或上限翻倍，属立法阶梯衔接而非处罚倒挂；第 45 条对任意情节、所得与构罪事实全称锁定一般/严重停止从业区间，并证明本条终身禁业与刑事移送恰在构罪时触发（构罪时严格压倒第 11 条满五年解除，未构罪不加本条终身禁业）；第 46、47 条第 1 款、第 48 条在零违法所得时依法无罚款区间（第 46 条全称锁定零与正数所得）；第 49 条对任意有效起算日与历史记录列表全称证成进入 12–60 月可裁量区间当且仅当公历一年闭区间内符合本法及非停业条件的记录至少三次（附跨闰年末日、越窗次日及停业排除例）；第 50 条一般过失不触发机构追偿；第 8/27(3)/52(1)(3) 条既保留非评估师串通的存在性字面分歧，又全称按对象身份与法定评估属性独立锁定禁令与罚则两项输出（不由此推定体系性免责或立法错误）。 | `art44_shared_one_year_boundary_no_inversion`、`art45_shared_five_year_boundary`、`art45_lifetime_ban_overrides_art11_five_year_expiry`、`art48_zero_gain_fine_cliff_and_six_month_boundary`、`art49_suspension_excluded_and_leap_year_window`、`art50_ordinary_negligence_bars_recourse`、`art52_narrowing_vs_art27_counterexample` |

### 二、《中华人民共和国审计法》规则与边界证明

命名空间前缀：`CnLaw.Semantics.Economic.AssetAppraisalAndAudit`

| 模块 | 条款 | 核心要件、临界边界与反例发现 | 代表定理 |
| --- | --- | --- | --- |
| `AuditInstitutions` | 第 1–17 条 | 县级以上地方人民政府设立审计机关（乡级不设）与真实/合法/效益三标准；每年向本级人大常委会报告工作与整改结果；审计署全国主管地位与九类地方审计机关双重领导及业务上级为主；派出机构审批授权；利害关系强制回避；五类信息（国家秘密、工作秘密、商业秘密、个人隐私、个人信息）保密；审计机关负责人无故不得撤换且地方任免须事先征求上一级审计机关意见。 | `art2_township_has_no_audit_organ`、`art7_national_audit_leadership_iff`、`art15_recusal_iff`、`art16_confidentiality_breach_iff`、`art17_arbitrary_removal_and_missing_consultation_barred` |
| `AuditMandate` | 第 18–33 条 | 预算执行与中央/地方双轨结果报告；审计署对中央银行的排他性审计职权；第 22 条第 2 款非国有金融机构特别审计的四重硬门控（审计署专属 + 重大财政金融利益 + 维护国家经济安全 + 国务院批准）；四类公共资金；重大政策审计须有经批准项目计划；第 31 条对任意管辖依据、争议指定、事项类型及提级条件全称锁定四项输出（第 18–20 条一律不得下授、其余第 21–27 条按属上级管辖三态保真、直接提级锁定下级重大事项及避免不必要重复审计两条件）；内审指导与社会审计报告核查。 | `art20_central_bank_exclusive_to_nao`、`art22_extraordinary_audit_requires_nao_and_state_council`、`art31_non_delegation_hard_bar` |
| `AuditPowersAndLiability` | 第 39–41、46、48–50、52、54–60 条 | 第 39 条规范冲突须先建议纠正、不予纠正方可提请有权机关的两步顺序；第 40 条结果公开受五类保密约束；第 41 条七类协助机关及跨条文证明第 37 条第三方拒绝协助不触发第 47 条仅面向被审计单位的直接处罚（属法定职权边界划分，可走第 41 条跨机关协助）；第 49 条财政收支五类处理措施不含处罚授权，与第 50 条财务收支可并处处罚形成不对称并衔接第 53 条救济分流；第 52 条整改三层闭环；第 59 条中央军委军队审计与军地联合审计；第 60 条保留 1995-01-01 原施行日与 2021 修正版 2022-01-01 施行日的清晰界分。 | `art39_cannot_skip_first_step`、`art37_art47_third_party_asymmetry_theorem`、`art49_art50_asymmetry_and_art53_remedy_split`、`art52_rectification_iff`、`art60_historical_retention_vs_2021_amendment_boundary` |

### 三、待法学复核事项与边界说明

1. **《资产评估法》第 16、46、47、48 条沿用“工商行政管理部门”旧称**：2018 年国务院机构改革与 2021 年《市场主体登记管理条例》已明确市场主体登记由市场监督管理部门承接，故第 16 条登记渠道并不受阻；第 46–48 条的跨部门查处与吊销营业执照具体移送衔接仍待结合实务规范进一步法学复核。
2. **《资产评估法》第 46、47 条第 1 款、第 48 条零违法所得无罚款区间，以及第 27 条第 3 款与第 52 条第 1 款第 3 项主体口径差**：两项发现均已在纯内核中证出确定性边界反例，现作为待法学专家复核线索保留，不做单方面立法瑕疵定性。
3. **《资产评估法》第 44、45 条共享端点与《审计法》第 37/47/41 条第三方协助权限分工**：经形式化核验均属于立法阶梯衔接或机关职权配置留白，不构成罚则倒挂或逻辑死锁。
4. 逐条原文与规则的独立机器对照以及后续法学复核将在配套核验队列中继续推进。
