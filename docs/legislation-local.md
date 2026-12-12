# 立法法第 55–97 条：法律的配套工作、行政法规与地方立法

依据 2023 年 3 月 13 日第二次修正、3 月 15 日施行的《中华人民共和国立法法》。下面按条、款说明模型验证的条件和需要法学判断的事实。例如，一项措施是否属于地方性事务，先由审查者结合事项和地域判断；批准机关、有效期间和批准前能否施行，则可以用确定的输入复核。[官方文本](https://jtyst.jl.gov.cn/zw_133208/zcfg/flfg/202309/t20230904_8792129.html) · [固定语料](../corpus/legislation_law.md) · [English](en/legislation-local.md)

## 全国人大及其常委会的法律工作

实现见[法律工作模型](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean)和[既有权限及法条结构模型](../CnLaw/Semantics/Constitutional/Legislation/Authority.lean)。

| 条 | 适用条件、法律后果与核验 |
|---|---|
| [55](../corpus/legislation_law.md#L223) | 全国人大及其常委会可以通过制定、修改、废止、解释、编纂法典等形式推进立法。科学性、民主性、合法性及对系统性、整体性、协同性、时效性的贡献，结合立法记录作实质评价。 |
| [56](../corpus/legislation_law.md#L225) | ① 常委会统筹立法规划、年度与专项计划。研究代表议案、建议，广泛征求意见，论证评估，结合经济社会与民主法治建设需要及重点、新兴、涉外领域确定项目。委员长会议通过并向社会公布。② 常委会工作机构编制规划、拟订计划并按常委会要求督促落实。[planAdoptedAndPublished](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L23) 分别核对准备、通过、公布，评估质量须人工复核。 |
| [57](../corpus/legislation_law.md#L229) | ① 有关专门委员会、常委会工作机构提前参与其他方面的起草。综合性、全局性、基础性的重要草案可由两者组织起草。② 专业性强的草案可吸收专家，也可委托专家、教学科研单位或社会组织起草。[earlyParticipationRequired](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L143)、[mayOrganizeImportantDraft](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L29)、[mayEntrustSpecialistDraft](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L32) 区分三类职责和选择。 |
| [58](../corpus/legislation_law.md#L233) | 提案时同时提交草案、说明及必要参阅资料；说明包括必要性、可行性、主要内容、涉及合宪性的相关意见和重大分歧的协调处理情况。修法另交前后对照文本。[amendment_needs_comparison](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L51) 证明在其他材料相同时修法增加这一条件。 |
| [59](../corpus/legislation_law.md#L235) | 提案人可在向大会或其常委会提出的法律案列入议程前撤回。[preAgendaWithdrawal](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L56) 检验主体与时点；列入议程后转查第 25 或 43 条。 |
| [60](../corpus/legislation_law.md#L237) | 大会或常委会全体会议表决未通过，提案人认为必须立法的，可按法定程序重提，仍由主席团、委员长会议决定是否列入议程。大会未通过的须再交大会审议决定。[rejection_by_congress](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L65) 验证此次决定机关。 |
| [61](../corpus/legislation_law.md#L239) | [art61DateStated](../CnLaw/Semantics/Constitutional/Legislation/Authority.lean#L151) 核验法律明确规定施行日期。 |
| [62](../corpus/legislation_law.md#L241) | ① 主席令载制定机关、通过及施行日期。② 签署公布后，法律文本、草案说明、审议结果报告等须及时在常委会公报、中国人大网和全国发行的报纸刊载。③ 标准文本取常委会公报。[lawPublicationComplete](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L81) 检查主席令内容和三个载体。 |
| [63](../corpus/legislation_law.md#L247) | ① 修改、废止适用第二章相关程序。② 修改公布新文本。③ 除其他法律规定废止外，由国家主席签署主席令公布废止。[art63Publication](../CnLaw/Semantics/Constitutional/Legislation/Authority.lean#L153) 及 [publication_and_structure](../CnLaw/Semantics/Constitutional/Legislation/Authority.lean#L171) 核验两个废止路径与修改路径。 |
| [64](../corpus/legislation_law.md#L253) | ① 草案与其他法律不一致时，提案人说明并提出处理意见，必要时同时提修改或废止有关规定的议案。② 审议委员会认为需要修改、废止时须提出处理意见。[proposerCoordination](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L86)、[committeeCoordination](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L89) 分别检查，必要性和冲突判断由审查者提供。 |
| [65](../corpus/legislation_law.md#L257) | ① 按需要选择编、章、节、条、款、项、目。② [printedOrdinal](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L148) 按顺序为编章节条用中文数字，款无序号，项用带括号中文数字，目用阿拉伯数字；[unnumbered_iff_paragraph](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L153) 刻画款的边界。③ 标题题注的制定机关、通过日期以及历次修改机关、日期与已核实沿革逐项顺序比对，见 [caption_faithful](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L102)。④ 立法技术规范由常委会工作机构编制。 |
| [66](../corpus/legislation_law.md#L265) | 明确要求有关国家机关制定专门配套规定时，通常自法律施行起一年内作出；法律另定期限优先。逾期未作出须向全国人大常委会说明。传入法定历法计算的届满日，届满日当天作出仍属按期，逾期后补作也需说明曾错过期限的事实。见 [explanationDue](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L108)、[issued_in_time](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L117)、[overdue_late_issue](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L122)。 |
| [67](../corpus/legislation_law.md#L267) | 专门委员会、常委会工作机构可组织对法律或其中规定的立法后评估，一经评估就应向常委会报告。见 [evaluationAllowed](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L129)、[evaluationReportCompliant](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L132)。 |
| [68](../corpus/legislation_law.md#L269) | 全国人大及其常委会就法律问题作决定，适用本法相关规定。[decisionsUseRelevantProvisions](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L157) 检查主体与事项，具体引用条款由该问题决定。 |
| [69](../corpus/legislation_law.md#L271) | 常委会工作机构可研究具体问题的法律询问并答复，答复报常委会备案。[inquiryReplyCompliant](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L137) 检验具体问题、工作机构、研究及备案；法律解释另依第 48–53 条。 |
| [70](../corpus/legislation_law.md#L273) | 常委会工作机构根据实际需要设基层立法联系点，深入听取群众及有关方面对草案和立法工作的意见。[nationalContacts](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L162) 按需要检查设点与两方意见，实际需要及听取深度由事实核定。 |
| [71](../corpus/legislation_law.md#L275) | 常委会工作机构以多种形式发布立法信息、介绍情况、回应关切。[outreach](../CnLaw/Semantics/Constitutional/Legislation/LegislativeWork.lean#L166) 记录三项工作，宣传成效结合实际材料评价。 |

## 行政法规

实现见[行政法规程序](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean)。

| 条 | 适用条件、法律后果与核验 |
|---|---|
| [72](../corpus/legislation_law.md#L279) | ① 国务院根据宪法和法律制定。② 为实施法律需要，或属于宪法第 89 条规定的国务院行政管理职权。③ 法律保留事项的先行行政法规须有全国人大或常委会有效授权；经过实践检验且立法条件成熟，国务院须及时提请制定法律。[reservation_controls](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L13) 核验保留事项授权门槛，授权本身依第 12–15 条核定；[mustRequestLaw](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L26) 给出提请条件。 |
| [73](../corpus/legislation_law.md#L289) | ① 国务院法制机构根据国家总体工作部署拟订年度计划，报国务院审批；其中法律项目衔接全国人大常委会规划、计划。法制机构跟踪各部门实施，组织协调、督促指导。② 部门认为需制定行政法规时向国务院报请立项。[annualPlanCompliant](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L32)、[departmentProjectRequest](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L37) 核验相应阶段。 |
| [74](../corpus/legislation_law.md#L293) | ① 国务院有关部门或法制机构具体起草；重要行政管理的法律、行政法规草案由法制机构组织起草。听取机关、组织、人大代表、社会公众意见，座谈、论证、听证等方式可选。② 草案公开征求意见，国务院决定不公布时可以例外。[draftingResponsible](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L45)、[importantDraftOrganizer](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L56)、[publication_exception_preserves_consultation](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L53) 核验职责和例外范围。 |
| [75](../corpus/legislation_law.md#L297) | ① 起草单位送法制机构的材料含草案、说明、各方面对主要问题的不同意见及其他有关资料。② 法制机构向国务院提交说明主要问题的审查报告及修改稿。[reviewFile](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L61) 与 [reviewToCouncil](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L64) 分别核对两次提交。 |
| [76](../corpus/legislation_law.md#L301) | 决定模型 [proceduralSource](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L110) 将决定程序转依《中华人民共和国国务院组织法》有关规定；个案应查明当时适用的组织法版本与相应会议程序。 |
| [77](../corpus/legislation_law.md#L303) | ① 总理签署国务院令。② 国防建设行政法规还可由总理、中央军委主席共同签署国务院、中央军委令。[defense_orders](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L77) 证明国防情形允许普通和联署两条路径。 |
| [78](../corpus/legislation_law.md#L307) | ① 签署公布后及时在国务院公报、中国政府法制信息网、全国发行报纸刊载。② 国务院公报上的文本为标准。[published .administrative](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L94) 与 [standardText](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L122) 分别核验。 |
| [79](../corpus/legislation_law.md#L311) | 改革发展需要时，国务院可决定在规定期限和范围内，为行政管理等领域的特定事项暂时调整或停止适用行政法规部分规定。[temporaryDecision](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L137) 以已确定的决定、条款、事项、范围和适用日期判断；[expired_decision](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L142) 验证超过期限的边界。 |

## 地方性法规、自治条例和单行条例

实现见[地方立法权限、批准与公布](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean)。

| 条 | 适用条件、法律后果与核验 |
|---|---|
| [80](../corpus/legislation_law.md#L317) | 省、自治区、直辖市人大及其常委会依本区域具体情况与实际需要，可在不抵触宪法、法律、行政法规的前提下制定地方性法规。[ordinaryLocalCompetence](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L34) 联合第 82 条检验。 |
| [81](../corpus/legislation_law.md#L319) | ① 设区的市人大及其常委会另须不抵触本省、自治区地方性法规，事项限城乡建设与管理、生态文明、历史文化保护、基层治理等，法律另有规定从其规定。省、自治区人大常委会须审查合法性，认定不抵触时四个月内批准；批准后方可施行。[cityMatterAllowed](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L12)、[approvalState](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L58) 区分适用事项、待审、期限届至、逾期及实际获批。② 与省级政府规章抵触时，省级人大常委会须作处理决定。③ 除省会、自治区首府、经济特区所在地的市、国务院已批准的较大的市外，省、自治区人大常委会综合人口、地域、经济社会发展、立法需求能力等确定启动步骤和时间，报全国人大常委会与国务院备案。④ 自治州可按第一款行权，按第三款确定启动安排。⑤ 前述已有权限城市原已制定的超出第一款范围的法规继续有效。见 [commencementRecord](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L88)、[mayStart](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L100)、[preserveOldOutsideScope](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L106)。 |
| [82](../corpus/legislation_law.md#L329) | ① 可以细化法律、行政法规的本地实施，或就需要地方立法的地方性事务作规定。依第 11 条，识别对象是地方条款本身拟直接规定的具体事项。若该事项属于法律保留，单称其为地方事务或实施规则也不能授予地方立法权；上位法已定事项的本地实施细节依其自身内容另行判定。见 [reserved_matter_excluded](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L46)。② 第 11 条法律保留范围以外、国家尚未制定法律或行政法规的其他事项可先行立法。国家相应规定生效时，抵触的地方条款无效，制定机关应及时修改、废止。③ 市、自治州的两类路径均受第 81 条第一款事项限制。④ 对上位法已有明确规定的内容，一般不重复。[ordinaryLocalCompetence](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L34)、[displacement_boundary](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L120) 分别核查制定时权限与生效后的条款效力；第④款保留“一般”的判断。 |
| [83](../corpus/legislation_law.md#L341) | ① 省级、设区市、自治州人大及其常委会可因区域协调发展需要协同立法，在本区域或有关区域实施。[coordinatedTerritory](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L128) 核验需要与地域。② 这些地区可建立协同立法工作机制。 |
| [84](../corpus/legislation_law.md#L345) | ① 经济特区所在地省、市人大及其常委会根据全国人大授权决定制定特区法规，在特区实施。② 浦东新区法规由上海市人大及其常委会根据全国人大常委会授权决定制定，在浦东实施。③ 海南自贸港法规由海南省人大及其常委会根据法律规定制定，在自贸港实施。[zoneAuthority](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L138) 区分三组主体、依据和地域。 |
| [85](../corpus/legislation_law.md#L351) | ① 民族自治地方人大依当地民族政治、经济、文化特点制定自治条例或单行条例；自治区报全国人大常委会批准后生效，自治州、自治县报省级人大常委会批准后生效。② 因当地民族特点变通法律、行政法规仍须遵守其基本原则，宪法、民族区域自治法及其他法律、行政法规专门针对民族自治地方的规定均不得变通。见 [ethnicApproved](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L156)、[protected_targets](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L169)。 |
| [86](../corpus/legislation_law.md#L355) | 本区域特别重大事项的地方性法规应由人大通过。[plenaryRequiredSatisfied](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L176) 单独检查这一程序条件，事项的重要性须法律判断。 |
| [87](../corpus/legislation_law.md#L357) | ① 地方性法规案、自治条例或单行条例案的提出、审议、表决，由本级人大依据地方组织法、参照本法第二章第二、三、五节规定程序。② 地方性法规草案的审议结果报告与修改稿由负责统一审议的机构提出。见 [localProcedureRecord](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L205)、[unifiedReviewComplete](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L209)。 |
| [88](../corpus/legislation_law.md#L361) | ① 省级人大制定的地方性法规由主席团公告。② 省级常委会制定的由常委会公告。③ 市、自治州人大或常委会制定的法规在批准后由该市、州常委会公告。④ 自治条例、单行条例在批准后由本自治区、自治州、自治县常委会公告。[announcement_requires_approval](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L192) 证明后两类所需的先决条件。 |
| [89](../corpus/legislation_law.md#L369) | ① 公布后，法规文本、草案说明、审议结果报告等及时在本级人大常委会公报、中国人大网、本地人大网站和本行政区域发行的报纸刊载。② 本级人大常委会公报上的文本为标准。[localPublication](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L199) 检验四个载体。 |
| [90](../corpus/legislation_law.md#L373) | 省级、设区市、自治州人大常委会按实际需要设基层立法联系点，深入听取基层群众及有关方面对地方性法规、自治条例、单行条例草案的意见。见 [contactsCompliant](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean#L214)。 |

## 部门规章与地方政府规章

实现见[规章模型](../CnLaw/Semantics/Constitutional/Legislation/Rules.lean)。

| 条 | 适用条件、法律后果与核验 |
|---|---|
| [91](../corpus/legislation_law.md#L377) | ① 国务院部、委员会、人民银行、审计署、具行政管理职能的直属机构及法律规定的机构，可根据法律和国务院行政法规、决定、命令在本部门权限内制定规章。② 事项应属于执行这些依据；无相应依据不得减损权利、增加义务、增加本部门权力或减少本部门法定职责。[departmentalRule](../CnLaw/Semantics/Constitutional/Legislation/Rules.lean#L42) 同时检验制定权限、实施依据及具体效果。 |
| [92](../corpus/legislation_law.md#L381) | 涉及两个以上国务院部门职权的事项，应提请国务院制定行政法规，或由有关部门联合制定规章。[unilateral_boundary](../CnLaw/Semantics/Constitutional/Legislation/Rules.lean#L56) 证明涉及的不同部门数达二时单方路线不满足本条要求。 |
| [93](../corpus/legislation_law.md#L383) | ① 省级、设区市、自治州政府可依法律、行政法规及本省级地方性法规制定规章。② 可以细化有关规定的执行或处理区域内具体行政管理。③ 市、州有城乡建设与管理、生态文明、历史文化保护、基层治理等事项限制；原已制定的超范围规章继续有效。④ 特定原有权限城市以外的市、州开始制定规章的时间，与省、自治区常委会确定的开始制定地方性法规时间同步。⑤ 应制定地方性法规但条件未成熟且行政管理迫切需要，可先制定规章；实施满两年仍需继续实施行政措施，须提请本级人大或常委会立法。⑥ 无法律、行政法规、地方性法规依据不得减损权利或增加义务。见 [localRule](../CnLaw/Semantics/Constitutional/Legislation/Rules.lean#L73)、[priorOutsideScopeContinues](../CnLaw/Semantics/Constitutional/Legislation/Rules.lean#L83)、[two_year_boundary](../CnLaw/Semantics/Constitutional/Legislation/Rules.lean#L98)、[localEffectAllowed](../CnLaw/Semantics/Constitutional/Legislation/Rules.lean#L32)。两周年产生提请义务，条文本身未规定自动失效。 |
| [94](../corpus/legislation_law.md#L399) | 国务院参照本法第三章，规定部门规章和地方政府规章的制定程序，见 [chapter_three_reference_iff](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L115)。核验具体程序时应定位对应的国务院规定。 |
| [95](../corpus/legislation_law.md#L401) | ① 部门规章经部务会议或委员会会议决定。② 地方政府规章经政府常务会议或全体会议决定。[meetingAuthorized](../CnLaw/Semantics/Constitutional/Legislation/Rules.lean#L109) 核对会议类别。 |
| [96](../corpus/legislation_law.md#L405) | ① 部门首长签署命令公布部门规章。② 地方政府规章分别由省长、自治区主席、市长或自治州州长签令公布。[signingHead](../CnLaw/Semantics/Constitutional/Legislation/Rules.lean#L121) 给出制定机关对应的签令者。 |
| [97](../corpus/legislation_law.md#L409) | ① 部门规章签署公布后，及时刊载在国务院公报或部门公报、中国政府法制信息网及全国发行的报纸。② 地方政府规章相应刊载在本级政府公报、上述网站和本区域报纸。③ 相应公报上的文本为标准。[published](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L94) 和 [standardText](../CnLaw/Semantics/Constitutional/Legislation/AdministrativeRegulations.lean#L122) 区分完整刊载义务与标准文本出处。 |
