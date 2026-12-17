## 物业服务合同终止后的预收物业费返还

- 模块：`CnLaw.Semantics.CivilCommercial.Contracts.PropertyPrepayment`
- 命名空间：`CnLaw.Semantics.PropertyPrepayment`
- 法源 ID：`property_service_interp`
- 覆盖条款：第3条

### 一、法源与效力

《最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释》
第3条。

- 修改决定：法释〔2020〕17号。
- 修正版本日期：2020-12-23。
- 修正版本施行日期：2021-01-01。
- 官方来源：https://www.court.gov.cn/zixun/xiangqing/282621.html
- 仓库语料：`corpus/property_service_interp.md`。

原2009年司法解释第9条经2020年修改决定修正并重新编号为第3条。
本模块仅建模修正版本。第5条所载2009年10月1日是原解释施行日。
个案适用版本与再审排除条件另核。
[法院公布的修正文本](https://www.smfyw.gov.cn/UpFiles/file/20220830/P020220830080431585937.pdf)

关联主法：《中华人民共和国民法典》，2020-05-28通过，
2021-01-01施行。

官方来源：

- https://www.court.gov.cn/zixun/xiangqing/233181.html
- https://ipc.court.gov.cn/zh-cn/news/view-371.html

民法典第944条处理物业费支付与催缴；
第948条处理期限届满后的不定期继续履行；
第949条处理终止后的退出移交义务与收费阻却；
第950条处理接管前的继续服务及物业费请求。

本模块将合同有效终止、949条收费阻却及950条初步收费资格
作为外部认定。依第948条，期限届满不能单独证明合同终止。
依第944条，业主个人未使用不等于物业服务人未提供服务。
履行情况不同时须分段，履行事实有争议时保留待核，不评价服务质量。

### 二、S1：终止、预收款与返还请求

中性问题：

物业服务合同的权利义务是否已经终止？
业主是否提出返还请求？
争议期间的物业费是否已经预收？
相应期间是否实际提供物业服务？

模型：

- `Context.ended`：合同权利义务是否已经终止。
- `Context.ownerClaim`：业主是否提出返还请求。
- `Segment.advanceFen`：该区间已经预收的确定金额。
- `Segment.provided`：该区间是否实际提供物业服务。

`Option Bool` 区分已确认成立、已确认不成立及证据未知。
`Option Nat` 区分已确认金额与无法确定金额。

`some 0` 表示所选路径没有正额返还结论，
并不表示所有其他返还、违约或损害赔偿请求均不成立。

`none` 表示证据尚不能支持确定结果，或者区间及账目输入无效。

场景矩阵：

| 已终止 | 业主请求 | 预收金额（分） | 实际服务 | 文义路径结果 |
|---|---|---:|---|---:|
| 是 | 是 | 6000 | 否 | 6000 |
| 否 | 是 | 6000 | 否 | 0 |
| 是 | 是 | 0 | 否 | 0 |
| 是 | 是 | 1 | 否 | 1 |
| 是 | 否 | 6000 | 否 | 0 |
| 是 | 是 | 6000 | 是 | 0 |
| 未知 | 是 | 6000 | 否 | 待核 |
| 是 | 未知 | 6000 | 否 | 待核 |
| 是 | 是 | 未知 | 否 | 待核 |
| 是 | 是 | 6000 | 未知 | 待核 |

以上涉及正额返还的场景均假定区间边界已经确定。

代表定理：`art3_unserved_refund`。

该定理对任意正整数分金额、有效区间和已确认的法定要件成立，
并非仅对6000分示例成立。

单变量反例：

1. 仅将有效终止改为尚未终止，返还结果由6000分变为0。
2. 仅将预收金额改为0，返还结果变为0。
3. 仅将实际未服务改为已服务，文义路径结果变为0。
4. 将上述事实改为未知，保留待核分支，不将未知当作否定。

其他合理解释：

尚未终止时发生服务缺失，可能涉及继续履行、违约责任、
解除合同或者其他返还依据。本模块不因第3条路径未成立，
而否定这些其他救济。

### 三、S2：区间分段及主法一致性

中性问题：

预收款对应哪些服务区间？
每个区间是否实际提供服务？
合同终止后的服务属于依法继续处理物业事务，
还是存在第949条所规定的退出移交义务违反？

区间采用半开区间 `[startDay, endDay)`。

- 区间终点等于终止时点：归入终止前区间。
- 区间起点等于终止时点：归入终止后区间。
- 跨越终止时点：要求拆分，不自动推定金额比例。
- 空区间、倒置区间：不形成有效结算输入。
- 两区间汇总：要求非空、首尾相接且预收款分配守恒。

示例（全部为合成事实，不是裁判案例）：

| 区间 | 已分配预收金额（分） | 实际服务 | 返还（分） |
|---|---:|---|---:|
| [0,10) | 4000 | 是 | 0 |
| [10,20) | 6000 | 否 | 6000 |
| 合计 | 10000 | 分段判断 | 6000 |

本例中的4000分和6000分为外部已经确定的金额，
不是按日期、天数或日费率计算所得。

第949、950条接口：

- `bar949`：第949条收费阻却是否成立。
- `eligible950`：外部模型认定的950条初步收费资格。
- `netTransitionEligibility`：应用949条阻却后的资格。

第949条阻却成立时，不允许初步950条资格覆盖该阻却。
949条阻却尚未确定时，不自动认定为合规交接。

正常过渡场景：

实际提供服务、第949条阻却不成立且第950条初步资格成立，
两种返还模型均不因合同终止而产生正额返还。

### 四、解释分歧及复核事项

#### 4.1 已实际服务但违反第949条

中性问题：

原物业服务人违反退出移交义务，但此前已经预收费用，
且在争议区间确实提供了物业服务，
是否应返还对应的预收费用？

解释A：第3条文义路径。

`literalRefund` 依据未提供服务期间的预收款返还规则。
已实际提供服务的区间不直接产生本条正额返还结论。

解释B：第3条与民法典第949条体系解释。

`integratedRefund` 将已经确认的949条收费阻却
扩展至已预收费用的返还，以防预收形式架空法定阻却。

该解释属于待核候选。第949条明示的是收费请求阻却，
不能未经法学复核直接断言其同时创设预收款返还请求权。

单变量分歧见证：

| 输入 | 正常过渡 | 拒不履行移交义务 |
|---|---:|---:|
| 已预收（分） | 6000 | 6000 |
| 实际服务 | 是 | 是 |
| 第949条阻却 | 否 | 是 |
| 第950条初步资格 | 是 | 是 |
| 最终过渡收费资格 | 是 | 否 |
| 文义路径返还（分） | 0 | 0 |
| 体系路径返还（分） | 0 | 6000 |

定理：`art949_prepaid_served_disagreement`。

复核性质：`interpretiveGap` 候选，尚未经法学复核，
不认定为已经证成的立法缺陷。

#### 4.2 终止前已预收但未提供服务的期间

第3条要求合同权利义务已经终止，
但没有明确将所有可返还期间限定为终止之后。

解释A：终止后提出请求时，也可以审查终止前的未服务区间。
解释B：将第3条作为终止后的预收款清算规则，
对终止前的未履行部分另行核验违约和返还依据。

`literalEarlierCandidate` 与 `prospectiveEarlierCandidate`
分别表达上述范围候选。

`prospectiveRefund` 在第二种解释下返回待核，
而不是推断终止前未服务费用绝对不得返还。

定理：`earlier_unserved_scope_disagreement`。

复核性质：适用范围解释问题，待法学复核。

两组待核解释使用 `CnLaw.Interpretation.Candidate`
登记。四个候选在争议问题上均为 `unverified`，不影响原条文的效力。
两项 `DisagreeOn` 见证检验的是该路径能否直接证成正额返还。
对终止前期间，限缩路径保留待核，分歧在于能否直接支持该请求，并非否定其他救济。

### 五、公开定理映射

以下名称均位于 `CnLaw.Semantics.PropertyPrepayment`。

| 定理 | 核验内容 |
|---|---|
| `phase_before` | 非空区间终点不晚于终止时点 |
| `phase_after` | 非空区间起点不早于终止时点 |
| `phase_crossing` | 跨终止时点区间须拆分 |
| `phase_invalid` | 空区间及倒置区间无效 |
| `art3_not_terminated` | 未终止不成立本条返还路径 |
| `art3_missing_termination` | 终止事实未知 |
| `art3_no_owner_claim` | 未提出返还请求 |
| `art3_missing_owner_claim` | 请求事实未知 |
| `art3_no_advance` | 无预收款不得产生正额返还 |
| `run_known` | 已知事实及区间的统一计算接口 |
| `art3_unserved_refund` | 任意正额未服务预收款返还 |
| `art3_missing_advance` | 预收款金额未知 |
| `art3_missing_service` | 实际履行事实未知 |
| `art3_missing_termination_day` | 缺少终止时点不能完成分段 |
| `art3_served_no_literal_refund` | 已服务不直接产生第3条返还 |
| `art949_bar_prevails` | 第949条收费阻却优先 |
| `art950_no_bar_preserves_input` | 无949条阻却保留外部资格结果 |
| `transition_missing_bar` | 阻却未知不推定为合规 |
| `art950_normal_transition_no_refund` | 正常过渡服务不当然返还 |
| `art949_prepaid_served_disagreement` | 拒不退场且已服务的解释分歧 |
| `art3_unserved_independent_of_949` | 已证未服务不依赖949条争议 |
| `art949_missing_bar_requires_review` | 已服务且阻却未知须复核 |
| `earlier_unserved_scope_disagreement` | 终止前未服务期间的范围分歧 |
| `post_refund_witness` | 同一终止后事实，0 分与 6000 分 |
| `earlier_refund_witness` | 同一终止前事实，4000 分与待核 |
| `combine_known` | 已知金额精确相加 |
| `combine_missing_left` | 第一段金额未知传递 |
| `combine_missing_right` | 第二段金额未知传递 |
| `split_reconciled` | 合法分段及账目守恒 |
| `split_invalid_partition` | 非法分段不自动结算 |
| `split_unreconciled` | 分配金额不守恒时拒绝结算 |

### 六、案例校准

最高人民法院2025-12-08发布的物业服务合同纠纷典型案例：
https://www.court.gov.cn/zixun/xiangqing/483521.html

案例三：某物业公司诉何某某物业服务合同纠纷案。

该案可以校准民法典第949条的收费请求阻却，
但并未裁判本模块所处理的未服务期间预收款返还请求。

最高人民法院2026-12-04发布的第二批涉物业纠纷典型案例：
https://www.court.gov.cn/zixun/xiangqing/519391.html

案例一涉及司法解释第2条违规提高收费标准后的返还，
不应当登记为第3条直接案例。

这两个案例均未提供可直接回放的第3条预收款返还样本。
不从裁判结果反推未披露的预收金额或服务区间。
不创建虚构的判例回放脚本。

### 七、覆盖边界

`CoOwnerTerminatePropertyMgmt` 已覆盖第946、949条，
并明确排除第3条预收物业费返还清算。

`PropertyFeeCollection` 已覆盖第944条普通物业费催缴。
本模块不重复登记上述主法条款，也不实现950条资格模型。

预收金额以整数分输入，不推算日费率，不量化赔偿，
不判断终止程序、诉讼时效、费用减免或抵销请求。

### 八、版本化法源及实质模型绑定（#1864）

司法解释的真实语料键为 `property_service_interp`（`corpus/manifest.json`），
2020-12-23 修正、2021-01-01 施行。`art3Source` 采用
`.pending "property_service_interp"` 和完整正式法名：尚未核实该解释的国家库
登记编号，不把语料键冒充国家库编号。民法典使用已登记 `cn_03_001`、
2020-05-28 版，2021-01-01 施行。下表均保存所指款的逐字正文。

| 法源对象 | 条款 | 用途 |
|---|---|---|
| `art3Source` | 司法解释第3条第1款 | 终止、请求、预收、未服务的直接返还 |
| `art944Source` | 民法典第944条第1款 | 提供服务不等于业主个人使用 |
| `art948Source` | 民法典第948条第1款 | 届满不当然等于终止 |
| `art949DutySource` | 民法典第949条第1款 | 外部认定的退出移交义务 |
| `art949BarSource` | 民法典第949条第2款 | 收费阻却，不直接创设预收返还依据 |
| `art950Source` | 民法典第950条第1款 | 接管前正常继续服务的外部收费资格 |

`Reading` 分别说明解释方法、结论、范围、配套法源及其用途、建模约定与外部事实。
`LegalModel.expected` 指向原计算函数、候选解释实际值或可由原定理证明的命题，
不以说明文字、类型名名单或独立重写的计算替代原模型。

| 绑定 | 实际模型及证明关系 |
|---|---|
| `phaseBinding` | `classify`、`Phase`；`phase_before`、`phase_after`、`phase_crossing`、`phase_invalid` |
| `postPhaseBinding`、`postPhaseMapping` | 第3条明示时间词“终止后”对应 `Phase.after` |
| `evidenceGateBinding`、`refundRunBinding` | `gate`、`run`、`Context`、`Segment`、`SegmentRule`；终止、请求及预收证据分支 |
| `sliceAlternativesBinding` | 同一 `Phase`、`Segment` 的三项实际结果 `SliceOutcomes.literal`、`.integrated`、`.prospective`；分别调用三种原 `Slice` 函数 |
| `literalRefundBinding` | `literalRefund`；未服务返还与已服务、零预收、缺证对照 |
| `integratedRefundBinding` | 原949条体系解释路径 |
| `prospectiveRefundBinding` | 原终止前范围限缩路径 |
| `transitionBinding` | `netTransitionEligibility`；949条阻却与950条初步资格的联动 |
| `combineBinding`、`splitRefundBinding` | `combine`、`splitRefund`；金额相加、分段核对与未知传递 |
| `refundQuestionBinding` | `phaseDomain`、`positiveRefund`、`Case`；共同适用域内的正额返还问题 |
| `refundCandidatesBinding` | `RefundCandidates.literalPost`、`.integratedPost`、`.literalEarlier`、`.prospectiveEarlier` 分别保存原四个完整 `Candidate` 值 |
| `refundBoundaryJudgments` | `RefundBoundaryJudgments.unservedRefund` 为 `art3_unserved_refund` 的完整全称命题；`.terminationBoundary` 为原四个边界定理的终止当日合取 |
| `splitRefundJudgment` | `split_reconciled` 的完整全称命题 |
| `refundDisagreementJudgments` | `RefundDisagreementJudgments.post`、`.earlier` 分别是原 `post_refund_witness`、`earlier_refund_witness` 的完整命题，使用四候选的实际投影 |

#### 同一法源的成组判断与投影（发现器重叠返修）

发现器对同一法源、规范化判断类型及相交的实质模型引用报告重叠，故不再对
同一比较的各解释分别登记同类型 `LegalModel`。四个原候选合并为带时间范围和解释
标签的候选组；三种原区间判断合并为同一输入的并列结果；直接返还与终止边界、
两项解释分歧分别作为两组成组命题。字段标识模型比较的不同问题或解释，
不是新造法定枚举，也不是以不同版别或类型别名规避判重。原独立的三种完整退款
函数绑定、证据门控、分段清算及主法资格联动仍保留。

| 投影证明 | 原模型一致性 |
|---|---|
| `slice_literal_projection`、`slice_integrated_projection`、`slice_prospective_projection` | 任意 `Phase`、`Segment` 上每个结果与相应原函数完全相等（含未知） |
| `slice_refund_projections`、`slice_split_projections` | 任意原证据门控或分段输入上，将各投影代入原接口，等于使用原解释函数的结果 |
| `candidate_literal_post_projection`、`candidate_integrated_post_projection`、`candidate_literal_earlier_projection`、`candidate_prospective_earlier_projection` | 每个完整候选值定义相等，保留 ID、法源依据、方法、状态、适用域和判断 |
| `candidate_projections_on_case` | 任意 `Case` 上四个候选的适用域及正额返还命题逐项等价 |
| `unserved_refund_judgment_projection`、`termination_boundary_judgment_projection` | 逐项等价于原完整全称命题，仍由原定理及原边界合取证明 |
| `post_disagreement_judgment_projection`、`earlier_disagreement_judgment_projection` | 逐项等价于原两个 `DisagreeOn` 命题，仍由原见证定理证明 |

合成对照直接读取成组结果：终止后未服务的6000分三种路径均返还6000分；已服务且
949条阻却成立的三项结果依次为0、6000、0分；终止前未服务4000分的广义文义结果
为4000分、限缩结果为未知；阻却证据缺失和预收金额缺失仍保留未知。原解释候选的
`unverified` 状态均通过实际投影保留。终止边界和分段总额差1分的原回归继续运行
实际绑定，不把比较组折叠为单一裁判结论。

`Phase` 为非动作时间类别（`legal_non_action`）。`postPhaseMapping` 的正面词项仅
为原文“终止后”；其值恰好覆盖 `postPhaseBinding.expected`，不构造不存在的
二项法定枚举。“终止前”是原半开区间划分的互补技术状态，因此仅该非明列构造子
说明辅助分类理由，仍保留两个终止前法律解释的完整模型与分歧。第3条未列举独立
动作类别；第949条义务列表及第950条接管主体只作为配套法源，不在此重新建模。
其他辅助分类仅限原法源元数据、合成输入与演示输出，证据门控、清算函数和所有
原证明命题均不以辅助分类规避绑定。

四个原解释 ID 与 `unverified` 状态均不变：
`property-prepayment-literal-post`、`property-prepayment-systematic-949`、
`property-prepayment-earlier-literal`、`property-prepayment-earlier-prospective`。
绑定不增加解释采纳结论，不改变原模型的法律效果。

终止当日回归采用同一个已确认终止边界10：`[9,10)` 为终止前、`[10,11)` 为
终止后、`[9,11)` 为跨界待拆分、`[10,10)` 为无效空段。终止日从已确认的模型边界
起计，不推定自然日内的具体时刻；若日内实际终止时点有争议，仍须先核定区间边界。
通过绑定直接复测终止后未服务的6000分预收款、零预收、未终止、4000+6000分分段
及总额差1分、正常过渡与收费阻却的对照。原合成事实、原定理及原分歧证明全部保留。

#### 统一候选账本登记

候选 `13633492a6cb` 将第3条的终止后已服务预收返还与终止前未服务范围两项争点
成组登记，关联 `post_refund_witness`、`earlier_refund_witness`。补充来源注释，
未改变命题、证明或候选状态；`candidate_to_review` 不代表立法瑕疵已确认。
配套民法典第949条的收费阻却不被误标为司法解释第949条。
