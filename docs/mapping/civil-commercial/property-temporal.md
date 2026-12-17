## 物业服务纠纷司法解释：时间效力与再审排除

### 1. 法源与版本

- 语料键／待登记法源键：`property_service_interp`（非全国库已登记 ID）
- 法律名称：《最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释》
- 覆盖条文：第5条第1、2款。
- 原解释：《最高人民法院关于审理物业服务纠纷案件具体应用法律若干问题的解释》，
  法释〔2009〕8号，2009-04-20通过，2009-10-01施行，原第13条。
- 修改决定：法释〔2020〕17号，2020-12-23通过，
  2020-12-29公布，2021-01-01施行。
- 固定语料：`corpus/property_service_interp.md`。
- Lean 模块：
  `CnLaw.Semantics.CivilCommercial.Contracts.PropertyTemporal`
- 定理命名空间：`CnLaw.Semantics.PropertyTemporal`

官方来源：

1. 原司法解释：
   https://www.court.gov.cn/zixun/xiangqing/67.html
2. 2020年修改决定：
   https://www.court.gov.cn/zixun/xiangqing/282621.html
3. 《中华人民共和国民法典》：
   https://www.court.gov.cn/zixun/xiangqing/233181.html
4. 法释〔2020〕15号《最高人民法院关于适用
   〈中华人民共和国民法典〉时间效力的若干规定》：
   https://www.court.gov.cn/shenpan/xiangqing/282051.html

语料清单将2020修正版本标记为2021-01-01生效。
原第13条经条文顺序调整成为第5条，保留2009-10-01
这一原始施行日期。

未将版本生效日期替换为第5条的排除界限。

### 2. 法条与模型映射

| 条款 | 规范内容摘要 | Lean 定义 | 代表定理 |
|---|---|---|---|
| 第5条第1款 | 原解释自2009-10-01施行 | `originalEffective` | `effective_dates_distinct` |
| 第5条第2款 | 施行前已终审且施行后发生指定再审程序的案件，排除适用本解释 | `qualifies`, `routeAt`, `art5` | `art5_excluded_iff` |
| 修改决定施行条款 | 修正文本自2021-01-01施行 | `revisedEffective`, `textPeriodAt` | `revised_period_iff` |
| 主法时间效力衔接 | 不触发物业解释排除规则，不等于具有主法及版本适用依据 | `preCodeFinalFlag`, `meritsGate` | `merits_gate_iff` |

以上为规范摘要，非逐字引文。原文以官方文本和固定语料为准。

### 3. S1：终审日期的临界边界

#### 中性问题

终审日期分别为2009-09-30和2009-10-01，
当事人均于2009-10-02申请再审时，
第5条第2款的排除规则是否触发？

#### 场景

| 终审 | 申请再审 | 审监决定再审 | 输出 |
|---|---|---|---|
| 2009-09-30 | 2009-10-02 | 已知无 | `excluded` |
| 2009-10-01 | 2009-10-02 | 已知无 | `notTriggered` |

单变量反例：只将终审日期从2009-09-30改为2009-10-01。

“施行前”采用严格小于关系。
当日终审不满足施行前已终审这一构成要件。

`notTriggered`仅表示该排除规则不触发，
不能反向推导司法解释当然适用。

#### 定理

- `CnLaw.Semantics.PropertyTemporal.art5_excluded_iff`
- `CnLaw.Semantics.PropertyTemporal.final_on_or_after_not_triggered`
- `CnLaw.Semantics.PropertyTemporal.s1_finality_boundary`

#### 其他合理解释

终审时间可能取决于裁判实际发生法律效力的时间，
而非裁判文书落款日。

本模型采用经外部核实的法律意义上的终审日期。
不从文书制作、宣判、送达或执行日期自行认定终审。

### 4. S2：两类再审程序及修正版本

#### 中性问题

2009-10-01前已经终审的案件，
当事人申请再审或者法院按照审判监督程序决定再审，
各自发生于施行日之前、当日或者之后时，
第5条的排除规则是否触发？

#### 当事人申请再审

终审日期固定为2009-09-29。

| 申请再审 | 审监决定再审 | 输出 |
|---|---|---|
| 2009-09-30 | 已知无 | `notTriggered` |
| 2009-10-01 | 已知无 | `excluded` |
| 2009-10-02 | 已知无 | `excluded` |

#### 按照审判监督程序决定再审

终审日期固定为2009-09-29。

| 申请再审 | 审监决定再审 | 输出 |
|---|---|---|
| 已知无 | 2009-09-30 | `notTriggered` |
| 已知无 | 2009-10-01 | `excluded` |
| 已知无 | 2009-10-02 | `excluded` |

两组分别仅改变相应程序行为的日期。

申请再审与审判监督程序决定再审为独立的充分路径，
不要求二者同时存在。

申请再审日期不是再审裁定日期；
审判监督程序决定再审日期不是再审判决日期。

#### 定理

- `CnLaw.Semantics.PropertyTemporal.application_sufficient`
- `CnLaw.Semantics.PropertyTemporal.supervision_sufficient`
- `CnLaw.Semantics.PropertyTemporal.event_before_not_triggered`
- `CnLaw.Semantics.PropertyTemporal.s2_application_boundary`
- `CnLaw.Semantics.PropertyTemporal.s2_supervision_boundary`
- `CnLaw.Semantics.PropertyTemporal.s2_independent_routes`

### 5. 并列解释与可区分反例

#### 5.1 施行当日是否纳入

主模型采用自施行日开始即进入有效期间的解释：
程序行为日期大于或等于2009-10-01。

另保留严格文义比较模型 `strictAfterDiagnostic`：
将施行后理解为严格晚于施行日。

固定终审日期2009-09-30，固定无审监再审决定。

| 申请再审日期 | 主模型 | 严格晚于模型 |
|---|---|---|
| 2009-10-01 | `excluded` | `notTriggered` |
| 2009-10-02 | `excluded` | `excluded` |

该比较仅用于明确语言边界，第8节两批案例不能证实
现实裁判口径存在分歧，不登记为已证实的法律漏洞。

定理：

- `CnLaw.Semantics.PropertyTemporal.strict_after_disagreement_iff`
- `CnLaw.Semantics.PropertyTemporal.strict_after_counterexamples`

法学复核队列。通过 `CnLaw.Kernel.Interpretation` 并列
`inclusiveCandidate` 和 `strictAfterCandidate`，均为 `unverified`。
两者在 `comparisonDomain` 内使用同一份终审日期已知的
`RetrialRecord`，只比较第5条排除是否已经成立。
`art5_commencement_interpretation_divergence` 复用上表首行的申请再审事实
证明 `DisagreeOn`。聚合前的单路径分歧不保证改变最终输出，
因为另一条路径也可能独立满足排除条件。

#### 5.2 是否以修正版本生效日重置排除界限

主模型沿用第5条明定的2009-10-01。

`amendmentResetDiagnostic`仅用于比较将排除界限
错误重置为2021-01-01会造成的结果差异。

| 终审 | 申请再审 | 主模型 | 重置界限模型 |
|---|---|---|---|
| 2020-12-31 | 2021-01-02 | `notTriggered` | `excluded` |
| 2009-09-30 | 2009-10-02 | `excluded` | `notTriggered` |

每行比较仅改变采用的时间界限，
不改变案件事实。

2021重置口径不是本模块认可的等价法律解释。
原条文与修改决定支持保留2009年的日期。

定理：

- `CnLaw.Semantics.PropertyTemporal.effective_dates_distinct`
- `CnLaw.Semantics.PropertyTemporal.version_boundaries`
- `CnLaw.Semantics.PropertyTemporal.amendment_reset_counterexamples`

`resetCandidate` 仅为 `counterfactual`。
`amendment_reset_disagreement` 在上述共同域用表中第一行
证明重置日期会改变排除结果。`comparison_candidates_not_current`
证明三个比较候选均未进入现行可接受规则集。

### 6. 证据缺失和程序矛盾

`DayEvidence`具有三种状态：

- `missing`：事实证据缺失；
- `absent`：已经确认该事实不存在；
- `known day`：已核实日期。

| 场景 | 输出 |
|---|---|
| 终审日期证据缺失 | `needsReview` |
| 申请再审证据缺失，已知无审监再审决定 | `needsReview` |
| 审监再审决定证据缺失，已知无申请再审 | `needsReview` |
| 两种再审程序均已知不存在，终审日期已知 | `notTriggered` |
| 已知没有终审，却提供再审程序日期 | `needsReview` |
| 再审程序日期早于终审日期 | `needsReview` |
| 一条程序路径已证明排除，另一条缺少证据 | `excluded` |
| 版本观察日期缺失 | `needsReview` |

两类程序路径采用三值聚合：
存在独立有效的排除证据即触发排除；
否则存在未决证据时要求复核；
仅在两条路径均不触发时返回不触发。

该聚合仅针对当前条文排除条件，
并非对案件全部程序事实作出认定。

日期输入采用经验证的YYYYMMDD整数键。
不进行日期加减运算，不使用浮点数。
同日内的具体时序如有争议，应由外部核实。

定理：

- `CnLaw.Semantics.PropertyTemporal.route_excluded_iff`
- `CnLaw.Semantics.PropertyTemporal.merge_excluded_iff`
- `CnLaw.Semantics.PropertyTemporal.merge_not_triggered_iff`
- `CnLaw.Semantics.PropertyTemporal.missing_finality_needs_review`
- `CnLaw.Semantics.PropertyTemporal.missing_application_needs_review`
- `CnLaw.Semantics.PropertyTemporal.missing_supervision_needs_review`
- `CnLaw.Semantics.PropertyTemporal.no_retrial_not_triggered`
- `CnLaw.Semantics.PropertyTemporal.invalid_chronology_needs_review`
- `CnLaw.Semantics.PropertyTemporal.missing_version_date_needs_review`
- `CnLaw.Semantics.PropertyTemporal.evidence_examples`

### 7. 主法及跨条一致性

#### 7.1 民法典时间效力

民法典第1260条及法释〔2020〕15号的施行界限
为2021-01-01。

法释〔2020〕15号第5条针对民法典施行前已经终审，
当事人申请再审或者按照审判监督程序决定再审的案件，
排除民法典的适用。该条未明文要求程序行为发生在施行后。

该限制与物业服务解释第5条并非同一规则。

例如：

- 终审：2020-12-31。
- 申请再审：2021-01-02。
- 物业解释第5条：`notTriggered`。
- 民法典施行前终审这一事实前提：`some true`。

`preCodeFinalFlag`只输出日期事实前提，
不重复实施民法典时间效力司法解释。

主法规则应继续由既有模块处理：

- `CnLaw.Semantics.CivilCodeTimeEffect.resolveGeneral`
- `CnLaw.Semantics.CivilProcedureAndCompensation.ordinaryTimeBasis`

不得将未知再审事实强制转换为已知程序阶段，
不得将未知终审日期转换为布尔值false。

#### 7.2 与物业解释第1—4条衔接

第5条作为时间效力排除层：

| 第5条输出 | 已核实的法律及版本适用依据 | 下游处理 |
|---|---|---|
| `excluded` | 任意 | `blockedByArt5` |
| `needsReview` | 任意 | `needsReview` |
| `notTriggered` | 缺失 | `needsReview` |
| `notTriggered` | 不具备 | `legalBasisUnavailable` |
| `notTriggered` | 已具备 | `reviewMerits` |

`reviewMerits`仅允许进入实体构成要件审查，
不表示请求权成立，也不表示诉讼请求应获支持。

第5条的排除仅及于本物业服务司法解释，其他法源另核。

定理：

- `CnLaw.Semantics.PropertyTemporal.pre_code_final_flag_iff`
- `CnLaw.Semantics.PropertyTemporal.cross_law_examples`
- `CnLaw.Semantics.PropertyTemporal.merits_gate_iff`
- `CnLaw.Semantics.PropertyTemporal.exclusion_blocks_merits`
- `CnLaw.Semantics.PropertyTemporal.no_reverse_inference_examples`

### 8. 公开案例校准

2026-12-13 核查下列来源：

1. 最高人民法院发布物业服务合同纠纷典型案例，
   2025-12-08：
   https://www.court.gov.cn/zixun/xiangqing/483521.html

2. 最高人民法院发布第二批涉物业纠纷典型案例，
   2026-12-04：
   https://www.court.gov.cn/zixun/xiangqing/519391.html

上述两批共10个公开案例。

未发现能够直接验证2009-10-01前终审以及施行后
申请再审或审监决定再审这一组构成要件的案例。

不将服务期间、缴费日期、起诉日期、
案例发布日期或者实体裁判结果反推为终审及再审日期。

本模块的边界算例均为合成规范测试，
不标记为真实案例回放。

### 9. 版本化法源、解释和实际模型绑定（架构返修）

本节仅迁移法源与模型的关联，不改变既有排除结果、证据分支、定理、
比较域或解释候选状态。现行条号为第5条，历史条号为第13条。

| 法源对象 | 版本定位（版本日，不是生效日） | 原文位置 |
|---|---|---|
| `art5CommencementSource` | 待登记 `property_service_interp` / 2020-12-23 | 第5条第1款 |
| `art5ExclusionSource` | 待登记 `property_service_interp` / 2020-12-23 | 第5条第2款 |
| `formerArt13CommencementSource` | 待登记 `property_service_interp` / 2009-04-20 | 原第13条第1款 |
| `formerArt13ExclusionSource` | 待登记 `property_service_interp` / 2009-04-20 | 原第13条第2款 |
| `amendmentCommencementSource` | 待登记 `spc_2020_amendment_17` / 2020-12-23 | 修改决定末尾无条号施行句 |
| `codeFinalitySource` | 待登记 `civil_code_time_effect` / 2020-12-14 | 第5条第1款 |
| `codeCommencementSource` | 已登记 `cn_03_001` / 2020-05-28 | 第1260条第1款首句 |

全国抽取登记与 `corpus/manifest.json` 的语料键不是同一概念；
`scripts/generation/build_norm_verify.py` 使用 `reports/national_300_skeleton_index.json`。
本解释尚未在该全国索引登记，四个物业解释法源统一使用
`.pending "property_service_interp" "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释"`。
此共同身份键与修正后的正式法名不合并版别：修正第5条为2020-12-23，
原第13条为2009-04-20，后者原正式法名含“具体应用”。待登记不代表规范失效，
也不改变解释候选的原 ID、适用域、状态或排除效果。

修改决定是独立法源，使用待登记身份 `spc_2020_amendment_17` 与真实法名，
不假造已登记编号；无条号施行句采用 `ArticleId` 基号0、款定位 `body`，
这不是“第0条”。原第13条仅作为历史依据，不参与现行第5条的条号替换。
两版条文与修改决定施行句逐字核对；修正文本亦见山东法院转载的官方修正文本：
https://www.sdcourt.gov.cn/bzzhfy/373858/373864/6722096/index.html 。
民法典时间效力规定（法释〔2020〕15号）第5条第1款保留独立版别2020-12-14，
使用待登记语料键 `civil_code_time_effect` 与真实法名；没有全国索引登记证据时
不声称其已登记。民法典以全国库键 `.registered "cn_03_001"`、版别2020-05-28
定位第1260条第1款首句，不使用附则分片语料键冒充全国库法源 ID，
也不把后续废止法律名单纳入本模块。

| `LegalModel` 实际绑定 | 主要解释及边界 |
|---|---|
| `originalCommencementModel` → `originalEffective` | 第5条第1款保留2009年界限，原第13条佐证 |
| `textPeriodModel` → `revisedEffective`, `textPeriodAt` | 修正决定2021年施行；只划分文本观察区间 |
| `routeConditionsModel` → `qualifies`, `routeAt` | 两个时间条件与已核实日期；未知、矛盾证据保留 |
| `art5Model` → `art5`, `retrialActionScreen` | 两条路径择一；实际 `merge` 聚合不变 |
| `mainLawFinalityModel` → `preCodeFinalFlag` | 主法独立2021年终审前提，不判再审资格 |
| `meritsGateModel` → `meritsGate` | 不触发不等于当然适用；外部依据独立审查 |
| `inclusiveReadingModel` → `inclusiveCandidate` | 原未核验候选，施行当日纳入 |
| `strictAfterReadingModel` → `routeStrictAfter`, `strictAfterDiagnostic`, `strictAfterCandidate` | 原未核验候选，施行当日严格晚于对照 |
| `resetReadingModel` → `amendmentResetDiagnostic`, `resetCandidate` | 原反事实候选，2021年重置并非现行解释 |
| `retrialActionsModel`, `retrialActionAdapter` | 两种明列动作及共享抽象动作，不授予程序权限 |
| `exclusionEffectModel` | 明文排除效果在筛查与下游入口的对应值 |

所有绑定的 `expected` 是实际判断函数、候选解释、日期或类型化原文切片，
不是字符串版的平行判断。`RetrialRecord`、`comparisonDomain`、候选构造函数
经上述真实候选解释关联；日期、证据、筛查和下游入口类型及中间函数保留
`legal_model` 分类。原定理的命题仍直接引用实际函数或类型化候选，未以证明体
中加入无关绑定代替命题关联。

#### 9.1 法定动作明列与非动作

| 第5条第2款原文词组 | `RetrialAction` | 共享动作 |
|---|---|---|
| 当事人申请再审 | `partyApplication` | `request` |
| 按照审判监督程序决定再审 | `supervisoryDecision` | `decide` |

`retrialActionsMapping` 逐项对应 `retrialActionsModel.expected`；
`retrialActionAdapter` 引用完全相同的第5条第2款法源。审判监督程序是后者的
程序语境，不额外解释为独立监督权。`retrialActionScreen` 使用原有 `routeAt`；
全称定理 `retrial_action_screen_aggregate` 证明两条类型化路径的聚合等于
原 `art5`，未新增平行规则引擎。

`DayEvidence`、`Screen`、`TextPeriod`、`MeritsGate` 为非动作实质类型。
`exclusionEffectMapping` 将“不适用本解释”对应到 `Screen.excluded` 和
`MeritsGate.blockedByArt5` 的同一排除效果；并非另造法定列举。
其余构造子仅为证据状态、计算派生的时间区间及复核流程状态，逐项说明
`legal_auxiliary` 分类理由；不把整个实质类型、规则函数或原证明标为辅助。

#### 9.2 原反例及解释分歧保持

S1：固定2009-10-02申请再审、无审监决定，2009-09-30终审为排除，
2009-10-01终审为不触发；通过绑定 `art5Model.expected.1` 再检查同一对照。
S2：两类再审行为分别在2009-10-01触发排除；通过 `art5Model.expected.2`
分别检查两个类型化路径。主法日期前提单独检查2020-12-31及2021-01-01。
施行当日分歧定理现命名为 `art5_commencement_interpretation_divergence`；
`amendment_reset_disagreement`、
`comparison_candidates_not_current` 以及原候选 ID `property-temporal-inclusive`、
`property-temporal-strict-after`、`property-temporal-reset` 均保留。
本次不变更法学采纳状态，不将合成测试标作真实案例。

#### 统一候选账本登记

候选 `be3f68113452` 对应第5条第二款的施行当日边界，状态为 `candidate_to_review`。
原 `commencement_day_disagreement` 更名为
`art5_commencement_interpretation_divergence`，命题及证明不变，避免被正向 `agree`
名称过滤误排。重置为2021年生效日的模型仍仅为反事实，不另登记为现行解释分歧。
