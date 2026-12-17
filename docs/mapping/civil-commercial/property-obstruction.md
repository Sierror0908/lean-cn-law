---

## 物业服务妨碍与相应民事责任（PropertyObstruction）

### 1. 法源、版本及作用域

- 法律标识：`property_service_interp`（语料键；全国库待登记，`pending`）
- 条款：第1条。
- 名称：《最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释》。
- 原解释于2009年4月20日通过，2009年10月1日起施行。
- 修正版本：2020年12月23日通过修改决定，
  2020年12月29日公布，2021年1月1日起施行。
- 修改决定：法释〔2020〕17号。
- 官方来源：https://www.court.gov.cn/zixun/xiangqing/282621.html
- 固定基线语料：`corpus/property_service_interp.md`
- 主法：《民法典》第179、937、939、942条，
  2020年5月28日通过，2021年1月1日起施行。
- 主法来源：https://www.court.gov.cn/zixun/xiangqing/233181.html
- 主法语义补充：第1167条，仅用于讨论预防性救济边界。
- 核对日期：2026年12月13日。

第1条：

> 业主违反物业服务合同或者法律、法规、管理规约，实施妨碍物业服务与管理的行为，物业服务人请求业主承担停止侵害、排除妨碍、恢复原状等相应民事责任的，人民法院应予支持。

本模块仅实现修正后第1条。
不混用2009年原解释第1条的合同约束力规则。

Lean模块：
`CnLaw.Semantics.CivilCommercial.Contracts.PropertyObstruction`

定理命名空间：
`CnLaw.Semantics.PropertyObstruction`

### 2. S1：违反依据与实际妨碍

**中性复核问题：**

业主违反具有约束力的物业服务合同、法律法规或管理规约，
但未实施实际妨碍物业服务与管理的行为时，
司法解释第1条是否已经具备支持相应责任请求的全部条件？

#### 模型

共同要件包括：

1. 修正版本及主法适用性。
2. 请求人的相关物业服务人资格。
3. 行为人的业主身份。
4. 至少一项适用的违反依据。
5. 同一行为实际妨碍物业服务与管理。

合同违反路径须确认相关合同义务具有法律约束力。
依法成立的其他违反路径独立判断。

物业服务人的资格不以其已全面履行所有服务义务为额外条件。

#### 正反例

| 场景 | 违反依据 | 实际妨碍 | 共同要件 |
|---|---|---|---|
| S1-A | 成立 | 成立 | yes |
| S1-B | 成立 | 明确不存在 | no |
| S1-C | 成立 | 证据不足 | unknown |
| S1-D | 不成立 | 成立 | no |
| S1-E | 仅有不具约束力的合同条款 | 成立 | no |

S1-A与S1-B、S1-C仅改变实际妨碍状态。

S1-D保持妨碍事实不变，仅改变合同违反事实，
其他违反路径均不存在。

#### 其他合理解释

实际妨碍不必等同于财产损失或物理障碍。
已经发生的管理秩序干扰亦可能构成实际妨碍，
应由审理者依具体事实认定。

不得把本模型理解为要求物业服务完全中断，
亦不得把任何违反行为自动认定为实际妨碍。

尚未形成实际妨碍的危险行为，可能涉及民法典其他规定；
本模块不据此否定其他法律依据下的请求权。

#### 全称定理

- `art1_gate_iff`
- `art1_no_obstruction`
- `art1_no_violation`
- `art1_obstruction_evidence_missing`
- `art1_legal_route_independent`
- `art1_unbinding_contract_insufficient`

### 3. S2：责任方式及对应性

**中性复核问题：**

实际妨碍已经成立时，是否应当分别判断每项请求
与行为、持续状态及相关后果之间的对应关系？

#### 模型

每项责任请求独立检查：

- 第1条共同要件。
- 是否提出该项请求。
- 该项具体请求的内容与范围是否具有对应性。
- 该责任方式自身的相关事实。

| 责任方式 | 对应事实 |
|---|---|
| 停止侵害 | 侵害行为持续；预防性候选另考虑具体再次发生危险 |
| 排除妨碍 | 仍存在需要排除的障碍 |
| 恢复原状 | 状态已经改变且恢复具有适当性 |

具体对应性及恢复适当性是外部法律事实判断，
而非本模块自行创设的固定法定门槛。

民法典第179条允许不同责任方式单独或合并适用。
本模块逐项输出，不规定三种责任互斥，
也不从某一责任成立推导全部责任成立。

#### 单变量反例

共同要件、具体请求及对应性均成立时：

| 改变事实 | 停止侵害（严格说） | 排除妨碍 | 恢复原状 |
|---|---|---|---|
| 基准场景 | yes | yes | yes |
| 侵害行为停止 | no | yes | yes |
| 持续障碍消失 | yes | no | yes |
| 恢复不适当 | yes | yes | no |

对于某项请求：

- 未提出该请求：该项支持输出为no。
- 已确定请求不具有对应性：no。
- 其他条件成立但对应性证据不足：unknown。
- 其他条件成立但该责任方式的事实证据不足：unknown。

以上输出仅针对第1条所模型化的实体请求，
不替代程序法、举证责任及其他法律依据。

#### 其他合理解释

对于侵害行为已经停止但有具体再次发生危险的情形：

- 严格停止说：本项停止侵害请求不满足持续行为条件。
- 预防性扩张说：结合民法典第179、1167条，
  可能支持预防性救济。

两种候选均保留已经发生实际妨碍的共同要件。
尚未发生实际妨碍时，不由本条自动产生预防性请求权。

是否应通过第1条支持停止侵害，
或者另循消除危险等独立请求权基础，仍待法学复核。

分歧见证：

| 事实 | 状态 |
|---|---|
| 第1条共同要件 | yes |
| 侵害行为持续 | no |
| 具体再次发生危险 | yes |
| 请求与对应性 | yes |
| 严格停止说 | no |
| 预防性扩张说 | yes |

两个候选均标记为`unverified`，
不进入已确认的现行解释规则集合。

复核分类：待核验的解释边界；
可能属于interpretiveGap或constructiveLeave，
未定性，不宣称legislativeDefect。

[法学复核](https://github.com/orgs/lean-cn-law/projects/1/views/1?pane=issue&itemId=339810547)

#### 全称及分歧定理

- `art1_support_iff`
- `art1_stop_strict_iff`
- `art1_stop_preventive_iff`
- `art1_remove_iff`
- `art1_restore_iff`
- `art1_support_no_obstruction`
- `art1_unrequested_remedy`
- `art1_noncorresponding_remedy`
- `art1_correspondence_evidence_missing`
- `art1_remedy_evidence_missing`
- `art1_remove_policy_invariant`
- `art1_restore_policy_invariant`
- `art1_stop_interpretation_divergence`
- `art1_candidates_not_current`

### 4. 主法第942条跨条一致性

**中性复核问题：**

物业服务人已经负有及时合理制止违法行为的法定义务，
是否必然具备依据解释第1条向业主请求承担民事责任的条件？

第942条第2款与解释第1条作用不同：

- 第942条第2款：物业服务区域内相关法律法规违反行为，
  触发物业服务人的制止、报告、协助处理义务。
- 解释第1条：业主实施违反依据并实际妨碍物业服务与管理
  的行为时，对应的民事责任请求获得司法支持。

第942条第2款不要求行为人必须是业主，
也不要求已经造成实际妨碍或损失。

反过来，仅违反具有约束力的合同义务并实际妨碍物业服务，
亦不当然属于第942条第2款所指的法律法规违反行为。

合理制止的判断与报告、协助义务的履行分别核验。
合理制止不等于全部义务已经履行，
也不等于取得行政强制或强制拆除权限。

本模块不登记第942条的独立新增覆盖，
仅用于第1条跨条一致性检查。

#### 定理

- `art942_scope_iff`
- `art942_restraint_iff`
- `art942_performance_iff`
- `art942_without_art1_obstruction`
- `art942_report_evidence_missing`
- `art1_does_not_imply_art942`

### 5. 官方典型案例校准

#### 第二批涉物业纠纷典型案例

最高人民法院，2026年12月4日发布。

https://www.court.gov.cn/zixun/xiangqing/519391.html

案例三：罗某、陈某诉某物业公司排除妨害纠纷案。

该案涉及业主违法搭建、物业服务人报告并采取合理制止措施。
法院依据民法典第942条第2款确认相关措施未超过合理必要限度，
驳回业主针对物业服务人的诉讼请求。

校准意义：合理制止存在法律依据与合理性边界；
不能仅由违法行为推断任何制止措施均合法。

该案的原告、请求方向和裁判依据不同于解释第1条。
不作为第1条停止侵害、排除妨碍或恢复原状请求的直接回放。

案例四涉及消防通道阻碍及损失赔偿，
仅用于说明责任与因果关系的独立性，不回放赔偿比例。

#### 物业服务合同纠纷典型案例

最高人民法院，2025年12月8日发布。

https://www.court.gov.cn/zixun/xiangqing/483521.html

案例一涉及限制业主使用门禁、电梯的物业费催收方式。

校准意义：物业服务人的权利行使存在合法、合理边界，
不能将第1条或第942条解释为一般性私力强制授权。

该案不是解释第1条请求的直接适用样本。

#### 样本结论

两个指定来源中未发现直接验证本模块三个责任方式的裁判样本。

模块中的合成算例不是裁判事实。
不据公开案例补造未披露的事实、请求或裁判理由。

### 6. 证据状态及范围排除

`yes`：模型中的条件已确认成立。

`no`：至少一个必要条件已确认不成立。

`unknown`：没有已确认的否定条件，但仍有必要证据缺失。

不决定：

- 解释第4条对承租人、借用人等的参照适用。
- 第2、3条物业收费及退费。
- 民事损失数额、赔偿比例及连带责任。
- 行政处罚及强制执行权限。
- 完整举证责任、诉讼程序及时间效力争议。

### 7. 版本化法源、解释与实际模型绑定

架构返修以 PR #1834 原头 `6ad881028a8f407e5bd6614fb5f0b2cb5760b735`
为准，按 main `b87ece69ba37b53ddc4fd0ae3b78a38a76542f92` 的
`LegalModel` / `EnumerationMapping` 接口补足关联，不改变本条原有实体判断。

| 法源对象 | 法律标识、版别日、条款 | 用途 |
|---|---|---|
| `art1Source` | `pending`：`property_service_interp`，2020-12-23，第1条第1款 | 共同要件、四类违反依据及三类责任请求 |
| `art937ProviderSource` | `registered`：`cn_03_001`，2020-05-28，第937条第2款 | 物业服务人主体范围 |
| `art939BindingSource` | 同上，第939条第1款 | 合同约束力 |
| `art179CombinationSource` | 同上，第179条第3款 | 责任方式单独或合并适用 |
| `art942Source` | 同上，第942条第2款 | 制止、报告、协助处理义务 |
| `art1167Source` | 同上，第1167条第1款 | 预防性救济解释边界 |

`art1Source` 使用 `.pending "property_service_interp" "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释"`。
`corpus/manifest.json` 的语料键不等于 `scripts/generation/build_norm_verify.py` 所用
`reports/national_300_skeleton_index.json` 的全国库登记；按本轮基线登记核验结论，该解释仍待登记。
`pending` 仅说明库登记状态，不是对法律效力、原候选解释复核状态的判断；不修改登记、生成物或账本。
民法典五个配套法源继续使用 `registered`，键和版别日不变。
版别日与2021-01-01施行日分开，法释〔2020〕17号仅为修改决定文号。
原文及官方链接见第1节；配套条款在 Reading 中逐项说明用途，不把引用等同于适用结论。

| 实际 LegalModel | 解释及实际 expected |
|---|---|
| `violationModel`、`gateModel` | `art1GateReading`；原 `violation`、`gate` |
| `violationBasisModel`、`violationBasisBridgeModel` | `violationBasisReading`；四类违反依据及回接原 `Facts` 的实际证据桥接 `withViolationBasisEvidence` |
| `remedyModel` | `remedyReading`；第1条三项明列责任方式 |
| `fitModel` | `art1SupportReading`；原 `fit` |
| `supportModel` | `art1SupportReading`；原 `support`，由 `Request.kind` 区分停止侵害、排除妨碍、恢复原状，各项分别输入请求及对应性证据 |
| `scope942Model`、`restraint942Model`、`performance942Model` | `art942Reading`；原第942条范围、制止、履行判断 |
| `domain942Model`、`domain942BridgeModel` | `domain942Reading`；三个明示领域及回接原 `Facts` 的实际证据桥接 `with942DomainEvidence` |
| `duty942Model`、`duty942ActionAdapter`、`duty942EvidenceModel` | `art942Reading`；三项义务、共享抽象动作及原履行字段的逐项对应 |
| `strictCandidateModel`、`preventiveCandidateModel` | `strictReading`、`preventiveReading`；原候选实际值 |

`Facts`、`Request`、`Action942`、`StopPolicy` 及各中间法律判断由上述模型实际类型或值关联。
`Evidence` 和三值运算是通用证据表达；合成事实和固定请求仅为见证输入，
不作为法定枚举或独立法律规则。`StopPolicy` 是实质解释参数，两个构造子并非法定词项；
其候选 ID `property-obstruction-stop-strict`、`property-obstruction-stop-preventive`、
适用域、分歧命题及 `unverified` 状态均保留。

#### 明列词项与动作角色

| 版本原文词组 | 类型化值 | 分类 |
|---|---|---|
| 物业服务合同 | `ViolationBasis.contract` | 违反依据，非动作 |
| 法律 | `ViolationBasis.law` | 违反依据，非动作 |
| 法规 | `ViolationBasis.regulation` | 违反依据，非动作 |
| 管理规约 | `ViolationBasis.covenant` | 违反依据，非动作 |
| 治安 | `ViolationDomain942.publicSecurity` | 违法领域，非动作 |
| 环保 | `ViolationDomain942.environmentalProtection` | 违法领域，非动作 |
| 消防 | `ViolationDomain942.fireSafety` | 违法领域，非动作 |
| 停止侵害 | `Remedy.stopInfringement` | 请求标的，非动作权限 |
| 排除妨碍 | `Remedy.removeObstruction` | 请求标的，非动作权限 |
| 恢复原状 | `Remedy.restoreCondition` | 请求标的，非动作权限 |
| 及时采取合理措施制止 | `Duty942.restrain` | 法定义务动作，抽象为 `Action.takeMeasure` |
| 向有关行政主管部门报告 | `Duty942.report` | 法定义务动作，抽象为 `Action.report` |
| 协助处理 | `Duty942.assist` | 法定义务动作，抽象为 `Action.assist` |

`violationBasisMapping`、`domain942Mapping`、`remedyMapping`、`duty942Mapping`
分别依赖确切的 `violationBasisModel`、`domain942Model`、`remedyModel`、`duty942Model`，
证明词项非空、互异、值互异及完整排列。四表只覆盖原文明示类别，不穷尽具体法律、法规内容，
不把责任方式或第942条违法领域的“等”变成封闭法律列表。
`art942_duties_match_performance` 将义务枚举的逐项事实关联到原履行合取式；
共享动作不替代本地的主体、对象、时效及合理性条件，不创设额外权限。

#### S1 与第942条：实际证据桥接及开放性回归

- `withViolationBasisEvidence` 仅更新原 `contractBreach`、`ordinaryLegalBreach`、`covenantBreach`；
  其中 `ordinaryLegalBreach` 为法律和法规违反证据的三值析取。合同约束力、实际妨碍、
  原独立的 `qualifying942Breach` 及其他字段均不改变。识别某类依据不等于违反已经成立。
- `with942DomainEvidence` 只更新原 `qualifying942Breach`：每个领域分别输入同一行为的
  领域关联（`related`）及违反该领域有关法律法规（`unlawful`）的证据，两者合取后再与其他领域、
  `otherQualifyingBreach` 析取。其他符合本款的违法证据由外部认定，不能仅凭未收录领域推定违法，
  未核验的余项也不能当作 `no`。原 `scope942` 仍核验区域、主体与版本，原第1条仍核验实际妨碍。
- 两个桥接均为显式可选的证据输入方式，不取代原 `Facts` 合并输入接口；新证据与原合并值一致时，
  原判断的输入事实和输出均保持一致。词项解码不自行填充事实。

下列合成对照直接调用桥接及原判断的 `LegalModel.expected`；未特别变更的有关必要条件均成立，
其他违反依据或领域余项经确认不存在（`no`），除非表中明确标为未知。

| 对照输入 | 原合并接口输出 | 原判断输出 |
|---|---|---|
| 仅违反法律／仅违反法规（各自独立成立） | `ordinaryLegalBreach = yes`（两者相同） | 第1条共同要件 yes |
| 上述任一依据成立但实际妨碍不存在 | `ordinaryLegalBreach = yes` | 第1条共同要件 no |
| 法律违反未知、其他依据不存在 | `ordinaryLegalBreach = unknown` | 第1条共同要件 unknown |
| 消防领域相关、明确未违法 | `qualifying942Breach = no` | 第942条范围 no |
| 消防领域相关、违法证据不足 | `qualifying942Breach = unknown` | 第942条范围 unknown |
| 治安、环保或消防任一领域实际违法 | `qualifying942Breach = yes` | 第942条范围 yes |
| 明示领域均不成立，其他符合本款的违法证据成立／未知 | `qualifying942Breach = yes`／`unknown` | 第942条范围 yes／unknown |

`art1_basis_bridge_violation` 和 `art942_domain_bridge_scope` 给出全称的桥接等式，
不修改原 `violation`、`gate`、`support` 或 `scope942`，不改动原定理及解释候选。

#### S2 绑定回归：排除妨碍与恢复原状分别判断

共同要件成立，未特别改变的请求、对应性及事实均为 `yes`：

| 单独改变的输入 | 排除妨碍 | 恢复原状 |
|---|---|---|
| 无改变 | yes | yes |
| 排除妨碍未请求 | no | yes |
| 恢复原状未请求 | yes | no |
| 排除妨碍对应性未知 | unknown | yes |
| 恢复原状对应性未知 | yes | unknown |
| 持续障碍不存在 | no | yes |
| 状态改变不存在 | yes | no |

v3 将原两个同型、均直接引用 `support` 的请求绑定统一到既有 `supportModel`，
不再单独登记 `removalRequestModel` 和 `restorationRequestModel`。不增造表示类型，
不修改法源定位，不改变任何判断函数，也不把实质判断标为辅助。
`Request.kind` 是原有责任标签，每次调用仍各自提供 `requested`、`correspondence`；
排除妨碍不要求恢复适当性，恢复原状不要求持续障碍，二者的解释条件均保留在
`art1SupportReading`，严格停止与预防性扩张候选仍分别登记。

回归直接调用同一个 `supportModel.expected` 的两种标签分支。
`support_model_eq` 对任意解释参数、事实、责任类别及请求证据证明该绑定等于原 `support`；
`removal_model_eq`、`restoration_model_eq` 分别给出两项投影的全称等式，覆盖 yes、no、unknown。
`removal_model_iff`、`restoration_model_iff` 仍复用原全称定理
`art1_remove_iff`、`art1_restore_iff`，除绑定调用改为对应标签外，前提及结论条件不变。
另有对任意 `StopPolicy` 的回归：单改一项请求为 unknown 或对应性为 no，另一项仍为 yes。
上述均为合成对照而非真实判例，不改变第5节的案例证据边界。

#### 统一候选账本登记

候选 `eeb35f90e5d2` 对应第1条停止侵害解释分歧，状态为 `candidate_to_review`，
不作三类规范现象的最终定性。分歧定理由 `art1_stop_interpretation_disagreement`
更名为 `art1_stop_interpretation_divergence`，命题及证明不变，避免被扫描器的
正向 `agree` 名称过滤误排；法源标题明确加书名号，避免误归入配套民法典。
