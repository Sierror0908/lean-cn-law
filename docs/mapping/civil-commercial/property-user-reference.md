## 物业使用人引起纠纷时参照业主规定

### 法源与版本

- 法律标识：`property_service_interp`。
- 条款：第4条。
- 法源：《最高人民法院关于审理物业服务纠纷案件
  适用法律若干问题的解释》。
- 原解释于2009年4月20日通过，
  2009年10月1日起施行。
- 2020年12月23日修正，
  修正文本自2021年1月1日起施行。
- 修改决定：法释〔2020〕17号。
- [最高人民法院修改决定](https://www.court.gov.cn/zixun/xiangqing/282621.html)。
- [修正前后完整文本](https://962121.fgj.sh.gov.cn/wyweb/web/UploadFiles/pdf/230317155537793.pdf)。
- [仓库官方语料第4条](../../../corpus/property_service_interp.md#L19)。
- [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Contracts/PropertyUserReference.lean)。

修正后第4条允许参照关于业主的规定处理。

本模块仅适用于修正文本。
具体案件的时间效力由外部核定，
不得仅根据起诉日期认定适用版本，
也不重复第5条的终审、再审规则。

### S1：物业使用人的主体范围

中性复核问题：

在相关物业服务纠纷中，当事人分别为承租人、
借用人、其他物业使用人、业主或者非物业使用人时，
第4条的参照路径是否成立？
主体身份尚未查明时应如何处理？

`Role` 按涉案物业及相关行为确定身份，
而非按当事人在其他物业中的身份确定。

承租人、借用人和其他物业使用人
满足第4条的主体门槛。

业主进入相关业主规则的直接适用审查，
不经第4条的物业使用人参照路径。

非物业使用人不满足本条主体门槛，
但不因此排除其他合同、侵权或法定责任。

主体证据不足时返回 `unknown`，
不自动认定为业主或者物业使用人。

对应定理：

- `user_role_iff`
- `excluded_role_iff`
- `unknown_role_iff`
- `s1_role_switches`

#### S1 单变量对照

固定版本适用、合同违反、法律违反及纠纷因果均成立。

| 唯一变化：主体身份 | 参照资格 |
| --- | --- |
| 承租人 | 成立 |
| 借用人 | 成立 |
| 其他物业使用人 | 成立 |
| 业主 | 本条路径不成立 |
| 非物业使用人 | 本条路径不成立 |
| 主体身份待核 | 待核 |

承租人改为业主的单变量反例说明：
实际使用物业并不意味着必须走第4条参照路径。

主体分类是针对涉案物业的法律认定，
不评价当事人对其他物业的权利。

### S2：违反行为、因果与裁量

中性复核问题：

物业使用人的行为违反物业服务合同，
或者违反法律、法规、管理规约时，
在该行为确实引起物业服务纠纷的前提下，
法院是否可以参照业主规定？
该权限是否意味着法院必然参照？

本模型分别核验：

1. 修正文本对案件具有适用性。
2. 主体属于第4条规定的物业使用人。
3. 同一涉案行为违反适用的义务。
4. 该行为引起物业服务纠纷。
5. 法院是否实际选择参照。

各项违反事实针对同一涉案行为，
并以相关规范或合同义务适用为前提。
不从物业使用人身份直接推定其合同义务。

`Fact` 区分成立、不成立和待核。
存在已经确认不成立的必要条件时，
本参照路径不成立；
无确定排除条件但必要事实不足时，返回待核。

具备参照资格后，
法院实际是否参照仍由独立事实输入决定。

未参照不意味着免责。
已经参照也不意味着实体请求当然成立。

### 两种候选解释

第4条中连接合同违反与规范违反的表述
保留以下两种候选解释：

- `inclusive`：合同违反或者规范违反即可满足违反行为门槛。
- `cumulative`：合同违反与至少一种规范违反同时存在，
  方可满足违反行为门槛。

累积解释是更严格的文义候选；
择一解释结合物业秩序维护目的及解释第1条的
明确择一结构进行体系理解。

两种候选均登记为 `unverified`，
不作为已经确认的现行裁判口径。

`art4_interpretation_divergence` 证明二者在共同时间适用域内
能够对合同单独违反给出不同结果。

该差异是待复核的解释问题，
不是已经证实的立法缺陷。

`cumulative_implies_inclusive` 证明：
满足累积解释的参照资格，
必然满足择一解释的参照资格。

[法学复核](https://github.com/orgs/lean-cn-law/projects/1/views/1?pane=issue&itemId=339811331)

### S2 单变量反例

以承租人、版本适用、合同违反、法律违反、
纠纷因果全部成立作为共同基准。

| 唯一改变的事实 | 择一解释 | 累积解释 |
| --- | --- | --- |
| 无改变 | 成立 | 成立 |
| 不违反法律，且无其他规范违反 | 成立 | 不成立 |
| 不违反合同 | 成立 | 不成立 |
| 无纠纷因果 | 不成立 | 不成立 |
| 纠纷因果待核 | 待核 | 待核 |
| 版本不适用 | 不成立 | 不成立 |
| 版本适用性待核 | 待核 | 待核 |
| 合同违反待核，法律违反仍成立 | 成立 | 待核 |
| 法律违反待核，合同违反仍成立 | 成立 | 待核 |

另以合同违反和全部规范违反均不成立为基准，
分别改变法规违反、管理规约违反一项，
核验择一解释下违反行为门槛独立成立。

缺失的合同违反证据不必阻断已经确认的规范违反
在择一解释下产生的结果。

反之，在没有其他已确认违反行为时，
合同违反待核不能当作确认违反。

### 实际裁量的独立性

固定全部参照资格要件成立：

| 法院选择 | 输出 |
| --- | --- |
| 选择参照 | `referred` |
| 选择不参照 | `notReferred` |
| 选择待核 | `pendingChoice` |

即使法院参照选择输入为肯定，
已经确认没有因果联系的情形仍返回 `unavailable`；
因果待核时返回 `pendingEligibility`。

该模型只核验本条参照路径，
不评价法院裁量的全部法律约束，
也不认定法院可以任意裁量。

### 版本化法源、解释和实际模型绑定

`article4Source` 逐字绑定本解释2020年12月23日修正文本第4条第1款，
`article1Source` 绑定同版第1条第1款。版别日期与2021年1月1日施行日期分开。
法释〔2020〕17号是修改决定的文号，不另造解释编号。
`property_service_interp` 为既有语料键；新法源登记身份未获确认，
故使用 `.pending` 加正式法名，不冒称全国法律目录的登记 ID。

下列明列集合与实际类型绑定，均是非动作类别：

| 原文词组 | 类型化值 | 集合与逐项映射 |
| --- | --- | --- |
| 承租人 | `Role.tenant` | `userRolesModel` / `userRolesMapping` |
| 借用人 | `Role.borrower` | `userRolesModel` / `userRolesMapping` |
| 其他物业使用人 | `Role.otherUser` | `userRolesModel` / `userRolesMapping` |
| 业主（单独的参照对象） | `Role.owner` | `ownerRoleModel` / `ownerRoleMapping` |
| 物业服务合同 | `ViolationGround.contract` | `violationGroundsModel` / `violationGroundsMapping` |
| 法律 | `ViolationGround.law` | `violationGroundsModel` / `violationGroundsMapping` |
| 法规 | `ViolationGround.regulation` | `violationGroundsModel` / `violationGroundsMapping` |
| 管理规约 | `ViolationGround.covenant` | `violationGroundsModel` / `violationGroundsMapping` |

其他物业使用人仍是开放列举项；业主不进入三类使用人名单。
`Role.nonUser`、`Role.unknown` 是域外和待核对照，不冒充法定列举。
`Reading` 是两种解释的选择类型；`Disposition` 是参照资格与实际裁量的
五种输出状态，而非法律动作枚举。第4条只有参照业主规定处理这一权限，
本模块不虚造动作名单或共享动作适配器。

| 实际 `LegalModel.expected` 绑定 | 解释与判断边界 |
| --- | --- |
| `roleGateModel` → `roleGate` | 主体范围与身份待核；`mapped_user_roles_iff` 检验明列用户与肯定门槛一致 |
| `violationFactModel` → `violationFact` | 四类来源逐项读取原有证据字段，合同与三类规范分开 |
| `normViolationModel` → `normViolation` | 法律、法规、管理规约择一，不能把单独违反合同算成规范违反 |
| `violationModel` → `violation` | 一个带 `Reading` 参数的违反判断绑定，`.inclusive` 与 `.cumulative` 分支保留；第1条仅作为择一解释的体系参照（`relatedProvision`），不充当解决第4条争议的有权解释 |
| `eligibilityModel` → `eligibility` | 一个带 `Reading` 参数的参照资格绑定；各分支仍核验主体、版本适用、违反行为及纠纷因果，许可不等于必然参照 |
| `dispositionModel` → `disposition` | 两种候选下都区分参照资格与实际选择，不推定实体责任 |
| `candidateModel` → `interpretationCandidate` | 保留 `property-user-reference-inclusive` / `property-user-reference-cumulative`、`.unverified` 及原适用域；不另设采纳状态 |

两个统一绑定均使用原有 `Reading → CaseFacts → Fact` 判断签名；
分别直接引用 `violation` 和 `eligibility`，不将同一实质函数的两个分支
登记为重叠模型。选择 `.inclusive` 或 `.cumulative` 即为分支投影，
不改变判断类型的法律含义，也不改变法源或版别。
`violation_model_projection` 与 `eligibility_model_projection` 分别全称证明
每种解释、每个输入（包括否定和待核）下，绑定投影等于原判断。
合并的解释说明同时保留两个候选的结论，明确目的解释与第1条配套依据
仅用于择一分支，累积分支不据此获得支持；原候选 ID、状态和分歧不变。
各项 `Reading` 说明法源、方法、结论和范围，并分别列示建模约定与外部核定事实。
`CaseFacts`、中间判断及裁量状态类型均通过实际模型依赖关联法源。
仅通用三值逻辑、纯逻辑引理、合成输入以及非原文列举的构造器按其理由标为辅助；
实质判断和候选分歧不标为辅助。
`violation_formula_unchanged` 给出改用类型化来源读取后的原公式全称对照；
`bound_reference_regression` 直接检验实际绑定的合同单独违反、规范单独违反、
身份待核及法院选择等情形，而非仅验证未绑定函数。
`bound_branch_regression` 进一步在统一绑定上检查仅违反规范、违反证据不足、
因果待核/否定以及双重违反的分支对照。

### 定理映射

| 定理 | 证明内容 |
| --- | --- |
| `user_role_iff` | 第4条三类物业使用人的主体资格充要条件 |
| `excluded_role_iff` | 业主和非物业使用人不进入本参照路径 |
| `unknown_role_iff` | 主体身份待核的充要条件 |
| `inclusive_violation_iff` | 择一违反门槛 |
| `cumulative_violation_iff` | 累积违反门槛 |
| `inclusive_violation_excluded_iff` | 全部违反事由被否定时排除择一路径 |
| `reference_eligible_iff` | 主体、版本、违反及因果构成参照资格 |
| `reference_excluded_iff` | 确认排除条件的充要关系 |
| `reference_pending_iff` | 参照资格待核的充要关系 |
| `cumulative_implies_inclusive` | 累积资格蕴含择一资格 |
| `disposition_iff` | 五类裁量状态的充要条件 |
| `eligible_choice_independent` | 具备资格与实际参照分离 |
| `no_causation_excludes` | 无因果排除本条参照路径 |
| `wrong_version_excludes` | 错误适用版本排除本模型路径 |
| `s1_role_switches` | 主体单变量切换 |
| `s2_causation_and_version_switches` | 因果及版本切换 |
| `s2_discretion_switches` | 实际选择及资格阻却 |
| `s2_single_violation_switches` | 单独违反和全部无违反的对照 |
| `s2_each_norm_source` | 法律、法规和管理规约来源区分 |
| `s2_missing_violation_evidence` | 缺证与已经成立事实的交叉影响 |
| `art4_interpretation_divergence` | 两种候选解释的具体分歧见证 |
| `candidates_not_current` | 两种未核验候选均不属于已确认的现行解释。 |
| `mapped_user_roles_iff` | 三类明列用户集合与实际主体门槛的全称等价 |
| `owner_comparator_excluded` | 业主单独映射且不进入参照用户门槛 |
| `mapped_ground_facts` | 四类来源逐项对应原有证据字段 |
| `violation_formula_unchanged` | 类型化来源读取保持原违反行为公式的全称证明 |
| `bound_reference_regression` | 实际绑定的合同与规范分流、身份待核及裁量反例，原13项合取全部保留 |
| `violation_model_projection` | 任意解释及案情下，统一违反模型投影等于原违反判断 |
| `eligibility_model_projection` | 任意解释及案情下，统一资格模型投影等于原资格判断 |
| `bound_branch_regression` | 统一绑定的仅规范违反、缺证、因果与双重违反分支反例 |

全部定理位于
`CnLaw.Semantics.PropertyUserReference` 命名空间。

### 主法与跨条衔接

[《中华人民共和国民法典》](https://www.court.gov.cn/zixun/xiangqing/233181.html)
于2020年5月28日通过，2021年1月1日施行。

- 第286条：业主应遵守相关规范，
  并存在针对具体行为人的独立请求权路径。
  不将物业使用人一律视为业主。
- 第939条：依法订立的物业服务合同对业主的约束力。
  第4条参照权限不等于物业使用人当然成为合同当事人。
- 第942条：物业服务人的秩序维护及合理制止义务。
  不从物业使用人违反行为直接推出一切制止措施合法。
- 第944条：业主物业费义务及合法催缴路径。
  不因承租人存在而自动转移业主债务。
- 第945条：业主出租物业等事项的告知义务。
  告知不等于免除业主责任。
- 第465、518、551条：合同约束力、
  连带债务的依据及债务转移条件分别审查。

[《物业管理条例》](https://xzfg.moj.gov.cn/front/law/detail?LawID=1440)
（2018年修订文本）第41条、第47条
提供需要独立核验的物业使用人与业主责任依据。

本条不自动产生债务转移或者连带责任，
也不排除依据其他适用规范及已查明事实成立的责任。

与物业服务纠纷司法解释的其他条款衔接：

- 第1条：参照后仍须审查实际妨碍、
  请求类型及相应民事责任。
- 第2条：收费抗辩和返还请求的独立要件不变。
- 第3条：终止、预收及未提供服务期间的独立要件不变。
- 第5条：时间效力另行核验。

与固定基线的 `PropertyFeeCollection`、
`CoOwnerTerminatePropertyMgmt`、
`OwnersVoting` 和 `OwnersBallots` 模块
保持主题隔离。

不重复欠费催缴、业主表决、解聘或移交模型。
不将承租人身份转换为业主表决资格。

### 案例校准

核查以下最高人民法院公开案例：

- [2026年12月4日第二批涉物业纠纷典型案例](https://www.court.gov.cn/zixun/xiangqing/519391.html)。
- [2025年12月8日物业服务合同纠纷典型案例](https://www.court.gov.cn/zixun/xiangqing/483521.html)。

两批共10个公开案例。

第二批案例三可用于核对合理制止与物业秩序维护边界，
案例四可用于核对责任主体和各自责任依据的独立性。

第一批案例一、二可用于核对合法催缴及不同法律关系
之间的责任主体区分。

未发现能够直接验证第4条所列三类物业使用人、
违反行为、纠纷因果及实际参照决定的完整公开样本。

### 统一候选账本登记

候选 `bd34e9bf26c0` 对应第4条参照资格的择一与累积口径，状态为 `candidate_to_review`。
原 `interpretation_disagrees` 更名为 `art4_interpretation_divergence`，
命题及证明不变，避免被正向 `agree` 名称过滤误排。保留“可以参照”的法院判断，
不把资格分歧登记为必然承担实体责任或已确认立法瑕疵。
