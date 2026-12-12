# 立法法第 98–120 条：规范适用、备案审查与附则

本表按 2023 年 3 月 15 日施行的修正文本逐条对应法源和可执行模型。权限范围、法定抵触、是否需要变更或废止、相关事实是否经查明，均按有权机关的认定输入。期限以已核日序号比较，两个月采用对应的法定历法截止日。 [官方文本](https://jtyst.jl.gov.cn/zw_133208/zcfg/flfg/202309/t20230904_8792129.html) · [冲突模型](../CnLaw/Semantics/Constitutional/Legislation/Conflict.lean) · [监督与备案](../CnLaw/Semantics/Constitutional/Legislation/Supervision.lean) · [审查与附则](../CnLaw/Semantics/Constitutional/Legislation/RecordReview.lean)

| 条文 | 规则、前提与验证 |
|---|---|
| [98](../corpus/legislation_law.md#L417) | 宪法居最高位阶。编入 `Kind` 的每种下位规范均受约束，`constitutional_supremacy` 对类型和地域参数作全称核验；抵触本身由审查者认定。 |
| [99](../corpus/legislation_law.md#L419) | 两款分别规定法律高于行政法规、地方性法规、规章，行政法规高于地方性法规、规章。`higher` 分别比较规范类型。 |
| [100](../corpus/legislation_law.md#L423) | 地方性法规在本级和下级优先于地方政府规章；省、自治区政府规章对本区域内设区市、自治州政府规章的优先另有地域条件。`local_rank_needs_territory` 核验两种范围。 |
| [101](../corpus/legislation_law.md#L427) | 两款分别针对依法变通的自治条例、单行条例以及根据授权作变通的经济特区法规。`art101Applies` 核对目标规范类型、变通依据与实际地域。 |
| [102](../corpus/legislation_law.md#L431) | 部门规章之间、部门规章与地方政府规章之间效力相等，各自在权限内施行。`equal_rule_ranks` 和 `peer_scopes_independent` 分别核验位阶和每一方的权限。 |
| [103](../corpus/legislation_law.md#L433) | 同一机关制定的所列规范在冲突时比较特别规定及新规定。`art103Select` 以已核的特别性和时间先后选择；两项优先条件指向不同侧时保留未决。 |
| [104](../corpus/legislation_law.md#L435) | 所列规范原则上不溯及既往。`favorable_retroactivity` 证明须同时有特别规定和更好保护公民、法人、其他组织权益的目的，个案目的由人认定。 |
| [105](../corpus/legislation_law.md#L437) | 法律之间、行政法规之间各有裁决机关。`mayRefer` 要求已确认同一事项、新一般与旧特别、不一致且不能确定适用。`referral` 分别指向全国人大常委会和国务院。 |
| [106](../corpus/legislation_law.md#L441) | 第一款三项分别交由同一制定机关裁决；由国务院提出地方性法规与部门规章的适用意见（采地方法规时由国务院决定在该地方适用，拟采部门规章时提请全国人大常委会裁决）；由国务院裁决部门规章之间或部门规章与地方政府规章之间的同一事项冲突。第二款授权法规与法律抵触且不能确定适用时交全国人大常委会。`assessReferral` 结合 `mayRefer` 和裁决机关，区分事实不明、已知条件不符和已具备法定路径，`departmental_routes` 验证两类部门规章冲突所需前提有别。 |
| [107](../corpus/legislation_law.md#L451) | `correctionGround` 区分越权、下位法违法、规章冲突且经裁决应改撤、规章不适当且应改撤、违反法定程序五项。`rule_conflict_alone_insufficient` 表明单有规章冲突不能满足第三项。办理还要核对第108条权限。 |
| [108](../corpus/legislation_law.md#L463) | `authorized` 按七项查询机关、被监督对象、纠正依据和措施。第（一）项区分全国人大对常委会法律的改撤与对经常委会批准的自治条例、单行条例的撤销；第（二）项核对全国人大常委会对行政法规、地方性法规、省级常委会批准自治条例和单行条例的撤销事由。自治规范的专门依据须结合法条所引宪法与第85条第2款核定。第（三）至（六）项区分国务院、省级人大、地方人大常委会、省与自治区政府各自能否改变或撤销及其对象。第（七）项区分撤销越权或违背目的的授权法规与必要时撤销授权。`grant_revocation_requires_necessity`、`local_supervisors_differ` 验证措施边界。 |
| [109](../corpus/legislation_law.md#L479) | `ordinaryRecipients` 与 `specifiedSender` 逐项核对行政法规、省级及设区市和自治州地方性法规、自治州和自治县自治条例和单行条例、部门和地方政府规章的备案机关及指定报送主体。第（五）项依授权决定添加受报机关；自治条例和单行条例（包括自治区文本）报送备案时应说明变通情况，模型不从自治州、自治县的明文推定自治区文本的收件机关；特区、浦东新区、海南自由贸易港变通须说明。`filingComplete` 同时检查收件机关、说明及公布以后30日时限。`city_rule_needs_all` 核对一份市政府规章少报一个机关的情形。 |
| [110](../corpus/legislation_law.md#L491) | `intake` 对书面要求和建议分别核验申请人、四类规范（自治条例、单行条例合用一种类型）及主张。第一款六类机关可提要求，专门委员会及工作机构审查并提出意见。第二款其余主体对与宪法或法律抵触的情况可建议审查，由工作机构审查，必要时送专门委员会。 |
| [111](../corpus/legislation_law.md#L495) | `proactive` 分别列明人大专门委员会、常委会工作机构的主动审查与国务院备案审查工作机构的范围；“等”须核实其他依据，国务院列举的地方政府规章限省级。`targeted` 对已备案且有需要的情形许可专项审查。 |
| [112](../corpus/legislation_law.md#L499) | 第一款 `writtenOpinion` 区分直接书面意见与宪法和法律委员会、有关专门委员会和工作机构联合审查、要求制定机关到会说明后出具意见；`replyInTime` 核验制定机关研究、向三类机关之一反馈是否改废，以及经法定历法核定的两个月期限。第二款按意见改废终止审查。第三款认定需改废而制定机关拒绝时，应向委员长会议提出撤销议案或建议，由其决定是否提请常委会会议审议决定。`nextStep` 和 `revocationStage` 分别检验终止、升级与最终决定所需事实。 |
| [113](../corpus/legislation_law.md#L505) | 对提出建议的机关、社会团体、企业事业组织和公民应依规定反馈，向社会公开由审查机关决定。`publication_cannot_replace_feedback` 验证无论是否公开，向提出建议者反馈的义务仍在；非建议轨道返回未覆盖，公开问题另依法核定。 |
| [114](../corpus/legislation_law.md#L507) | `otherRecipientSetsProcedure` 核对其他受报机关、已备案的地方性法规、自治条例和单行条例及规章、维护法制统一原则。具体审查程序由该机关规定。 |
| [115](../corpus/legislation_law.md#L509) | 备案审查机关须建立健全衔接联动机制。`coordinationComplete` 区分建立维持机制、确定事项属于其他机关、及时移送；`both_tracks_transfer` 覆盖要求和建议两种来件。 |
| [116](../corpus/legislation_law.md#L511) | `cleanup` 对法律、行政法规、地方性法规、自治条例和单行条例、规章及其他规范性文件核对由制定机关依维护法制统一原则及改革发展需要清理。具体清理事项由制定机关判断。 |
| [117](../corpus/legislation_law.md#L515) | 四款依次处理中央军委依据宪法和法律制定军事法规，各战区、军兵种和武警部队依法及军委军事法规、决定、命令在权限范围内制定军事规章，两类规范在武装力量内部实施，以及中央军委依本法原则规定制定、修改、废止办法。`militaryIssuer`、`militaryImplementation`、`militaryProcedures` 分别核验。 |
| [118](../corpus/legislation_law.md#L523) | `supervisionRegulation` 核对国家监委、宪法和法律及全国人大常委会有关决定的依据、报全国人大常委会备案三项。此条规定备案对象和机关，未列具体天数。 |
| [119](../corpus/legislation_law.md#L525) | 仅最高法、最高检可就审判、检察工作中具体应用法律作解释，应主要针对具体条文、符合立法目的原则原意。复用第48条第2款的 `interpretationGround`，需要明确具体含义或出现新情况且需明确适用依据时须向常委会提出解释要求或制定、修改法律的议案。公布之日起30日内须报全国人大常委会备案。其他审判检察机关不得作此类解释。`judicialInterpretation`、`art48_requires_referral`、`interpretationFiling`、`lower_court_excluded` 核验三款。 |
| [120](../corpus/legislation_law.md#L531) | `commencement` 分别记录原法 2000-07-01 和本版修正决定 2023-03-15；`edition_starts_differ` 证明在两日期之间只达到原法施行起点。2015 年修正本另有施行日；适用历史案件另需查询当时版本。 |
