## 高温津贴、岗位津贴与饮料药品保障

气象台发布的日最高气温恰为 35℃，单位安排劳动者露天作业，但有能力把工作场所降到 33℃ 以下。高温津贴是否还要求单位无力降温？[HeatBenefits](../../../CnLaw/Semantics/Social/LaborContract/HeatBenefits.lean) 对照[《防暑降温措施管理办法》](https://www.bjdch.gov.cn/zwgk/tzgg/202208/t20220802_3000518.html)（安监总安健〔2012〕89号，[四部门于 2012 年 6 月 29 日印发](https://dzj.hubei.gov.cn/bd/xxzx/tz/202007/t20200707_2570970.shtml)，第二十五条规定自发布之日起施行），只讨论已确认适用该文本的作业。

- 第三、二十四条。输入地市级以上气象主管部门所属气象台站向公众发布的日最高气温，以十分之一摄氏度计。35℃ 达标。对工作场所，最低可达 33℃ 仍未降到目标，32.9℃ 则达到目标。单次读数不能证明最低可达温度。可直接核实有效降温能力，资料不足时保留待查（`published_iff`、`cooling_boundary`、`pending_cooling`）。
- 第十七条第二款。若“以及”并列两类情形，开头的劳动者符合发放高温津贴并计入工资总额的条件。若要求累积，则不符合。反过来，非露天作业且单位无法有效降温，两种读法也给出相反结论（`opposite_results_iff`）。[深圳人社关于临时安排工作的答复](https://hrss.sz.gov.cn/zmhd/cjwt/cjwt/ldgx/content/post_11449725.html)可佐证地方分列处理。累积读法仅供复核。模型不裁断全国口径，也不推算各省标准。
- [湖南省政府的公开说明](https://www.hunan.gov.cn/topic/ldzs/202507/t20250709_33735108.html)分列两种情形。[天津市政策问答第一问](https://www.tj.gov.cn/zmhd/hygqx/202506/t20250605_6947286.html)把高温天气作为共同前提，再看露天安排或降温能力。两处说明只用于对照读法。若发布的日最高气温为 34.9℃，劳动者未在露天作业，单位确实不能有效降温，独立并列读法给出肯定，共用天气前提的读法给出否定。若气温缺失，后者待核（`shared_weather_iff`、`weather_scope_difference`）。
- 第三条、第十七条第一款。异常作业条件与湿球黑球温度指数（WBGT）超出适用限值均已核实，才沿高温作业路径确认岗位津贴（`post_iff`）。指数测量与限值另核。
- 第十一条。高温作业，或单位在高温天气期间安排在高温自然气象环境下作业，都触发供给义务。饮料不足、不符合卫生标准、缺少必需药品，任一项即可确认供给有缺（`supply_breach_iff`）。钱物替代饮料、饮料充抵高温津贴分别核查。这里仅处理本条两项禁令，[2016 年防暑降温通知](https://www.mem.gov.cn/gk/gwgg/201606/t20160608_241540.shtml)另提及药品。

三种候选在 `Interpretation.Candidate` 中均标为 `unverified`。同一组事实下，累积读法确认的义务在共用天气前提的读法下也成立，后者确认的义务在独立并列读法下也成立（`candidate_chain`）。开头的 35℃ 和上文的 34.9℃ 分别说明两个逆命题不成立。候选只记录能否确认义务，事实待核时须对照 `allowance` 的三值结果。

## 候选和供给义务的核对方法

模块 `CnLaw.Semantics.Social.LaborContract.HeatBenefits`，命名空间 `CnLaw.Semantics.HeatBenefits`。

| 依据 | 核对内容 | 定理 |
| --- | --- | --- |
| 第十七条第二款 | 逐一核对公开候选是否按所选读法判断原始事实。适用范围另核，三种读法的单向蕴含关系在公开入口同样成立 | `candidate_expected`、`public_candidate_chain` |
| 第十一条第一款 | 先判断实物是否有缺，再结合供给义务判断是否违反。若已排除高温作业且已确认高温自然气象环境下的作业安排，缺少公告气温时，即便实物有缺，供给义务和违反判断仍待核 | `shortage_iff`、`supply_breach_iff`、`missing_report` |
| 第十一条第二款 | 替代饮料和充抵津贴分别保留各自的核查结果 | `prohibitions_substitution`、`prohibitions_offset` |
