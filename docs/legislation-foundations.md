# 《立法法》第一至十六条

2023 年修正版于 2023 年 3 月 15 日施行。条号链接指向固定版本的中文原文。 [官方全文](https://jtyst.jl.gov.cn/zw_133208/zcfg/flfg/202309/t20230904_8792129.html) · [适用范围与授权](../CnLaw/Semantics/Constitutional/Legislation/Foundations.lean) · [立法权限](../CnLaw/Semantics/Constitutional/Legislation/Authority.lean)

| 条文 | 适用内容、证明及待人工判断事项 |
|---|---|
| [1](../corpus/legislation_law.md#L11) | 规定立法法的目的和宪法依据。评价一项立法是否有助于提高立法质量、保障民主和依法治国，需要说明立法背景与影响。 |
| [2](../corpus/legislation_law.md#L13) | 第一款将法律、行政法规、地方性法规、自治条例和单行条例的制定、修改、废止纳入适用范围。第二款要求部门规章和地方政府规章依有关规定执行。`art2Scope` 区分两条路径；`art2_rule_route_iff` 和 `art2_repeal_same_scope` 验证主体文本类别与三种行为的对应。 |
| [3](../corpus/legislation_law.md#L17) | 党的领导、指导思想以及建设中国特色社会主义法治体系构成立法指导原则。审查须说明立法内容和过程如何体现这些要求。 |
| [4](../corpus/legislation_law.md#L19) | 审查立法如何体现以经济建设为中心、改革开放、新发展理念和中国式现代化的要求。需要结合立法目标与具体措施作判断。 |
| [5](../corpus/legislation_law.md#L21) | 分别核对宪法规定、原则和精神，立法权限与程序，以及国家整体利益与法制统一等要求。`art10Authority` 等核验已识别的权限条件；是否符合宪法精神仍须给出独立的法学理由。 |
| [6](../corpus/legislation_law.md#L23) | 第一款涉及全过程人民民主、人权和公平正义。第二款要求体现人民意志、立法公开并保障多途径参与。审查材料包括参与机会、意见和处理记录，具体程序另见第二章。 |
| [7](../corpus/legislation_law.md#L27) | 第一款要求以实际情况为依据，合理配置权利义务与公权职责；第二款要求规范明确、具体、有针对性且可执行。判断时应给出适用场景、受影响主体和执行条件。 |
| [8](../corpus/legislation_law.md#L31) | 社会主义核心价值观、依法治国和以德治国相结合、中华民族共同体意识及精神文明建设是审查立法价值取向的依据。需结合立法理由和内容解释。 |
| [9](../corpus/legislation_law.md#L33) | 说明立法怎样引导、推动、规范和保障具体改革，以及如何在改革中完善法治。改革需要和治理效果保留为有待事实及法学论证的判断。 |
| [10](../corpus/legislation_law.md#L39) | 第一至四款分别规定国家立法权、全国人大基本法律制定修改权、常委会对其他法律及闭会期间部分补充修改的权限、全国人大授权常委会制定相关法律的路径。`art10Authority` 验证已识别的权限路径，`npc_partial_amendment` 证明闭会和不抵触基本原则两个条件。 |
| [11](../corpus/legislation_law.md#L47) | 十一项法律保留事项由 `ReservedMatter` 表达，包括第十一项兜底。事项归类由人核定。`reserved_route_iff` 区分法律形式与第十二条授权的先行行政法规，并排除部门规章等其他形式。 |
| [12](../corpus/legislation_law.md#L71) | `art12Authorized` 核验事项尚未立法、授权主体与国务院、实际需要、授权范围和禁止事项。犯罪刑罚、剥夺政治权利、限制人身自由的强制措施和处罚、司法制度及其他禁止事项分别核对。`clearance_required` 保留“等事项”的复核前提。 |
| [13](../corpus/legislation_law.md#L73) | 第一款的目的、事项、范围、期限及实施原则等取自授权决定。第二款核验五年上限和明示例外。第三款核验被授权机关向授权机关报告、六个月期限、实施情况及制定法律意见；需要续授权时可以提意见，由全国人大或其常委会决定。`five_year_default`、`art13_report_iff`、`art13_continuation_iff` 分别检验这三个边界。期限输入按具体历法核定。 |
| [14](../corpus/legislation_law.md#L79) | 经实践检验且制定法律条件成熟时，全国人大及其常委会应及时制定法律。法律制定后，相应事项的授权终止。`art14EnactAfterTrial` 和 `enacted_subject_ends_for_every_actor` 核验两个阶段。 |
| [15](../corpus/legislation_law.md#L81) | 第一款要求依决定行使权力，包括事项、目的、范围、期限与实施原则，见 `art12Authorized`。第二款禁止转授权，`no_redelegation` 证明更换行权主体不能沿用原授权。 |
| [16](../corpus/legislation_law.md#L85) | 第一款允许全国人大及其常委会在规定范围、期限内就特定事项暂时调整或停止适用部分规定。`art16WithinDecision` 及 `temporary_authority_ends` 核验范围与终期。第二款依实践可行性和修改条件是否成熟处理及时修法、延长期限或恢复施行；这两项评价需要事实及立法判断，见 `art16FollowUp`。如果已证实可行但修法条件尚不成熟，两项前提同时成立，模型同时保留两个分句的规范效果，具体后续处置交由立法机关判断。 |
