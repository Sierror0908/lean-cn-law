## 职工探亲待遇批准决议与法定资格、假期及路费分担边界

[《第五届全国人民代表大会常务委员会关于批准〈国务院关于职工探亲待遇的规定〉的决议》](https://flk.npc.gov.cn/detail?id=2c909fdd678bf17901678bf5acd40087)（全国目录 `cn_06_002`，1981 年 3 月 6 日通过）批准[《国务院关于职工探亲待遇的规定》](https://www.beijing.gov.cn/zhengce/zfwj/zfwj/szfwj/201905/t20190523_70552.html)（国发〔1981〕36号，1981 年 3 月 14 日国务院公布并自发布之日起施行）。决议正文与固定镜像 `lexifina/china-law@8cfb75cfc5`（`决定/1981/第五届全国人民代表大会常务委员会关于批准《国务院关于职工探亲待遇的规定》的决议.md`）逐字核对一致（全国人大 2026 年 3 月 12 日现行有效法律目录简称省略“第五届”届次，正文无异文）；被批准规定的条文引文逐字以北京市人民政府门户网站转发的国发〔1981〕36号官方全文（`https://www.beijing.gov.cn/zhengce/zfwj/zfwj/szfwj/201905/t20190523_70552.html`）为准。对应 [Lean 模块](../../../CnLaw/Semantics/Social/HomeLeave/Entitlement.lean) 与 [专题证据](../../../data/semantic_coverage/home-leave.json)。

| 依据 | 输入、边界与结论 | 代表定理 |
|---|---|---|
| 决议正文、第 9 条 | 1981-03-06 之前（含回归用例 1957-01-01、1958-02-08），`beforeApproval` 仅表示尚未批准，不判断当日旧规效力。1981-03-06 批准日与 1981-03-14 国务院公布施行日分离；仅自 `19810314` 起 1981 年规定施行且 1958-02-09 暂行规定同时废止，1981-03-06 至 1981-03-13 仍属待公布状态 | `before_approval_iff`、`provisions_in_force_iff`、`resolution_approval_not_yet_in_force` |
| 第 2 条、第 8 条 | 直接适用限于国家机关、人民团体、全民所有制企事业单位工作满 12 个月的固定职工（11 个月范围外，12 个月达标）；探望配偶须已婚、不同住且不能在公休假日团聚；探望父母须与父母双方均不同住且均不能在公休假日团聚（与任一方能团聚即依但书排除）；集体所有制企事业单位交省级人民政府自行规定 | `spouse_eligibility_iff`、`parents_eligibility_iff`、`parents_proviso_single_parent_bars`、`service_months_below_one_year_outside`、`collective_delegated_iff` |
| 第 3 条 | 探望配偶每年限夫妻一方 1 次、30 天；未婚探望父母每年 20 天或因工作需要/自愿两年合并 45 天（较两年各 20 天累计 40 天多出 5 天政策阶梯）；已婚探望父母每 4 年 1 次、20 天；另按实际需要给路程假，上述假期均包含公休假日和法定节日 | `unmarried_biennial_exceeds_two_annual`、`married_parents_cycle_quadruples`、`spouse_leave_restricted_to_one_spouse`、`selectSchedule_boundary` |
| 第 4 条 | 实行休假制度的职工应在休假期间探亲，休假期较短时补足天数；文义口径仅对标团聚天数（`reunionDays - vacationDays`），体系对照口径并计路程假（`(reunionDays + travelDays) - vacationDays`） | `art4_supplement_exact`、`art4_readings_disagree_iff`、`art4_travel_inclusion_disagreement` |
| 第 5 条、第 6 条 | 探亲假期与路程假期内均按本人标准工资发给工资；探望配偶与未婚探望父母往返路费由单位全额负担；已婚探望父母往返路费在本人月标准工资 30% 以内（精确不等式 `10 × fareFen ≤ 3 × monthlyStdWageFen`）由本人自理，超过部分由单位负担；月标准工资非整角（不能被 10 分整除）时上下取整自理上限相差 1 分 | `wage_paid_days_eq_total_leave`、`fare_split_conservation`、`spouse_and_unmarried_employer_pays_all`、`married_parents_within_30pct_iff`、`married_parents_threshold_plus_one`、`married_parents_cap_rounding_boundary` |
| 第 7 条 | 省、直辖市人民政府制定实施细则并抄送国家劳动总局备案；自治区根据本规定精神制定探亲规定，须报国务院批准执行 | `autonomous_region_requires_state_council_approval` |

### 第 4 条“补足其探亲假的天数”是否包含路程假？

第 3 条第 2 款将“探亲假期”界定为团聚时间，并规定“另外，根据实际需要给予路程假”。第 4 条仅要求休假期较短时“补足其探亲假的天数”，未明言补足基准是否并计路程假。模型按反隐藏冲突原则将两项待复核候选解释（`art4CandidateReunionOnly` 与 `art4CandidateIncludeTravel`）并列建模且均标为 `unverified`。

`art4_readings_disagree_iff` 证明两口径在“是否需要补足”上产生分歧，当且仅当 `reunionDays ≤ vacationDays < reunionDays + travelDays`。例如探望配偶团聚假 30 天、路程假 4 天、职工原有休假期 30 天时，文义口径补足 0 天，体系口径补足 4 天（`art4_travel_inclusion_disagreement`）。该分歧属待法学与地方细则复核的 `interpretiveGap`，不作立法缺陷定性。

### 关键算例与配套规范边界

- **路费 30% 边界（整数分）**：已婚职工月标准工资 10000 分（100.00 元）时，往返路费 3000 分全额自理（单位负担 0 分），3001 分时本人自理 3000 分、单位负担 1 分。月标准工资 10001 分（100.01 元）时，30% 为 3000.3 分，向下取整上限 3000 分、向上取整上限 3001 分，差额 1 分由 `married_parents_cap_rounding_boundary` 显性刻画。
- **已核查配套规范（核查日期 2026-12-14）**：国家劳动总局《关于制定〈国务院关于职工探亲待遇的规定〉实施细则的若干问题的意见》（〔81〕劳总险字12号，1981-03-26）细化了“父母”不含岳父母/公婆、“不能在公休假日团聚”指不能在家居住一夜和休息半个白天、学徒/见习/实习生不享受等口径；财政部《关于职工探亲路费的规定》（〔81〕财事字第113号）细化车船席别与中转住宿费报销标准；仓库既有语料 `corpus/wage_payment.md`（《工资支付暂行规定》第 11 条）与 `corpus/annual_leave_measures.md`（《企业职工带薪年休假实施办法》第 6 条）分别涉及探亲期间工资支付与探亲假不计入年休假假期。本模块不替代上述配套规范或各地实施细则，亦不对历史体制下“固定职工”“全民所有制”“标准工资”在现行劳动法体制下的演变口径作单方推定。
