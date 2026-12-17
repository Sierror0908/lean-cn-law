## 反分裂国家法：核心措施、非和平方式触发与分类保护义务

《反分裂国家法》（全国目录编号 `cn_02_037`，2005 年 3 月 14 日第十届全国人民代表大会第三次会议通过，中华人民共和国主席令第三十四号同日公布施行；参见[全国人大法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf)与[国家法律法规数据库](https://flk.npc.gov.cn/)）共 10 条。经逐字核对官方公布文本与仓库固定镜像 `lexifina/china-law@8cfb75cf`，第 5 至 10 条正文及标点完全一致，无异文。

[MeasuresAndProtection.lean](../../../CnLaw/Semantics/Constitutional/AntiSecession/MeasuresAndProtection.lean) 采用三值强 Kleene 认识状态（`CnLaw.Organization.FactStatus`）建模第 5 至 10 条的施行日期、和平统一后许可前提、明列措施与协商事项、非和平方式三项择一触发条件与机关决定、组织实施与报告程序，以及平时与非和平方式实施期间的分类保护义务；首次登记分片见 [anti-secession.json](../../../data/semantic_coverage/anti-secession.json)。

| 依据 | 核验内容与关键边界 | 代表定理 |
|---|---|---|
| 第 10 条 | 本法自 2005 年 3 月 14 日公布之日起施行；2005-03-13 尚未施行，2005-03-14 及之后处于施行状态 | `statute_in_force_iff`、`statute_not_in_force_before_promulgation` |
| 第 5 条第 3 款 | 「国家和平统一后，台湾可以实行不同于大陆的制度，高度自治」以统一事实与和平方式为合取前提，效果为许可性（「可以」）；和平方式属性未决时保持 `undetermined`，非和平方式统一不落入本款明文前提 | `post_peaceful_autonomy_iff`、`post_peaceful_autonomy_negated_if_nonpeaceful`、`post_peaceful_autonomy_undetermined_if_manner_unknown` |
| 第 6 条第 1 款、第 7 条第 2 款 | 分别完整映射五类维护台海和平稳定措施（第（五）项为开放兜底）与六类两岸平等协商谈判事项（第（六）项为开放兜底），显式区分具名列举与开放兜底项 | `peaceful_measures_complete`、`peaceful_measures_catchall_unique`、`negotiation_topics_complete`、`negotiation_topics_catchall_unique` |
| 第 8 条第 1 款 | 三项触发情形（分裂事实、重大事变、和平统一可能性完全丧失）以「或者」构成择一触发条件，任一项成立即满足「得采取」前提，三项均否定方为否定，未决事实不静默塌缩 | `nonpeaceful_authorized_iff`、`nonpeaceful_negated_iff`、`nonpeaceful_undetermined_when_none_established_and_some_unknown` |
| 第 8 条第 2 款 | 映射决定与组织实施机关（国务院、中央军事委员会）、接收及时报告机关（全国人大常委会）及三项法定行为；并列建模顿号「国务院、中央军事委员会」的**共同决定说**（合取）与**分工/择一决定说**（析取）并证明其显性分歧；同时证明仅向全国人大常委会报告不能补正第 1 款触发条件缺失，且报告义务非事前批准要件。共同决定说下，完整合规须触发、双机关决定、法定机关组织实施和及时报告均成立。任一项已否定则整体否定，否则有未核定项则整体未决 | `decision_joint_requires_trigger_and_both_organs`、`decision_either_requires_trigger_and_some_organ`、`joint_vs_either_divergence`、`report_alone_cannot_cure_missing_trigger`、`report_change_does_not_alter_decision_authorization`、`full_procedure_joint_requires_timely_report`、`full_procedure_joint_iff`、`full_procedure_joint_eq_implementation`、`full_procedure_joint_requires_implementation` |
| 第 6 条第 2 款、第 9 条 | 第 6 条第 2 款不限地域依法保护台湾同胞权益；第 9 条仅在非和平方式组织实施时启动（实施状态未决时 fail-closed 返回 `none`），在台湾地区按「尽最大可能保护……减少损失」保护**台湾平民**和**在台湾的外国人**（外国人无须另具平民身份），在中国其他地区按「依法保护」保护**台湾同胞**。在台湾以非平民身份排除第一分句适用，还须确认其非外国人 | `art6_protects_taiwan_compatriot_iff`、`art9_taiwan_civilian_protected`、`art9_foreigner_in_taiwan_protected`、`art9_noncivilian_in_taiwan_outside`、`art9_taiwan_compatriot_other_regions_protected`、`art9_noncompatriot_other_regions_outside`、`art9_inactive_when_not_implemented`、`art9_undetermined_when_implementation_unknown` |

### 显性分歧与待法学复核边界

1. **第 8 条第 2 款「国务院、中央军事委员会」顿号口径（`interpretiveGap` / 待复核）**：当第 8 条第 1 款触发条件已成立、仅国务院作出决定而中央军事委员会未作出决定时，`joint_vs_either_divergence` 证明共同决定说（`decisionAuthorizedJoint`）返回 `negated`，而分工/择一决定说（`decisionAuthorizedEither`）返回 `established`。具体实践中是否必须两机关联合决定，或可按行政/军事职权分别决定，留待宪法学与立法原意复核。
2. **第 8 条第 2 款与《宪法》第 62 条第（十五）项、第 67 条第（十九）（二十一）项及第 89 条第（十六）项的体系衔接（`interpretiveGap` / 待复核）**：本法将「非和平方式及其他必要措施」的决定和组织实施赋予国务院、中央军事委员会，并规定及时向全国人大常委会报告；若措施涉及宣布战争状态或全国/局部进入紧急状态，与宪法上述条款的权限分工与程序衔接须另行体系审查。
3. **第 5 条第 3 款非和平统一后的制度安排留白（`constructiveLeave` / 待复核）**：第 5 条第 3 款明文以「国家和平统一后」为前提，对非和平方式实现统一后的制度安排保持沉默，模型不作反向推定。
4. **第 9 条「台湾平民」与「台湾同胞」的用语区分**：第 9 条第一分句在台湾地区限定保护「台湾平民和在台湾的外国人」，第二分句在中国其他地区使用「台湾同胞」；模型返回 `outsideThisProvision` 仅表示不直接落入本条该分句，不否定宪法、其他国内法或国际人道法义务。
