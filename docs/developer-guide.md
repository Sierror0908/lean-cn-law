# 仓库架构与开发者指南

> **定位说明**：仓库最高原则与不可妥协红线见根目录 [`AGENTS.md`](../AGENTS.md)；PR 审查与发布维护实操见 [`docs/maintainer-playbook.md`](maintainer-playbook.md)；阶段快照与维护者决策见 [`docs/STATUS.md`](STATUS.md) 与 [`docs/decisions.md`](decisions.md)。本文档属于仓库普通文档系统，提供目录结构、工具链环境、全量校验流水线以及新增一部中国法律的标准开发步骤。

---

## 一、目录结构与变更边界

```text
lean-cn-law/
├── corpus/                 # 官方规范性文本逐字原文 + manifest.json（仅通过 fetch_corpus.py 更新）
├── CnLaw/
│   ├── Kernel/             # 手写核心原语（Basic, Fault, Norm, Index, Interpretation, InterpretiveAuthority, Organization）
│   ├── Generated/          # scripts/build_skeleton.py 自动生成（按法律部门分目录），严禁手改！
│   ├── Semantics/          # 手写深度语义建模与修法补丁定理（按 8 大目录 CnLaw/Semantics/<Dept>/ 维护）
│   ├── Findings/           # 全网扫描与深度证成的机器证明汇总模块
│   ├── Examples/           # 跨法条冲突、边界示例与演示模块
│   └── AxiomAudit.lean     # 全量公开定理 #print axioms 审计文件（自动同步，专题 PR 勿手改）
├── CnLawNational/          # 独立 Lake 库：全国 300 部法律 Layer-1 骨架（S/）与 Layer-2 Norm IR（N/）
├── scripts/
│   ├── civil_source_specs.json # 民法典及民事司法解释官方来源、文号、版本与 SHA-256 锁定配置
│   ├── civil_sources.py    # 民事司法解释规格加载与 fail-closed 完整性校验
│   ├── court_sources.py    # 最高法/政府官网限定正文抓取与 SHA-256 锁定器
│   ├── fetch_corpus.py     # 拉取官方条文并生成 SHA-256 清单
│   ├── parsers.py          # 多格式解析器（单文件、逐条目录及无条号批复）
│   ├── build_skeleton.py   # 生成 Lean 骨架、分块引用证明（allRefsOk_append）、reports/ 与 results/（含 --check）
│   ├── build_site.py       # 合成双语研究报告（实时计算定理与语料指标）与在线项目文档（含 --check）
│   ├── sync_contributors.py # 汇总提交、PR、Issue 及讨论与逐行审查评论的作者，刷新网站与双语 README 贡献者墙
│   ├── test_labor_corpus.py # 官网抓取范围及局部废止回归测试
│   ├── tests/              # 官网正文抽取、民事语料防篡改、贡献者同步与仓库基建单元测试
│   ├── lean_inventory.lean # 用 Lean 原生解析器及编译后声明元数据核对公开定理与审计清单
│   └── verify.py           # 一键全量校验脚本
├── reports/                # 骨架审计统计 JSON（自动生成）
├── results/                # 对齐 lexifina/lean-us-law SCHEMA.md 的结构化缺陷表（自动生成）
├── docs/                   # 中英双语研究文档、分片映射（mapping/）、专题笔记（topics/<dept>/）、开发者指南与维护者手册（含 docs/en/）
├── site/                   # 中英双语在线门户、assets/{app.js, contributors.json}、分期报告与科普页面
├── Main.lean               # 可执行审计入口（lake exe cnlaw-audit）
├── LICENSE                 # Apache License 2.0
├── NOTICE                  # 官方规范性文本公有领域版权说明（著作权法第5条第1项）
├── .gitattributes          # 统一 LF 换行（防止 Windows CRLF 破坏 --check 与 lean-toolchain）
├── lakefile.toml           # Lake 构建清单（纯 Lean 4，无外部包依赖）
├── lake-manifest.json      # 锁定零外部包依赖清单
└── .github/                # CI 验证（ci.yml）、Pages 部署（pages.yml）、贡献者同步（contributors.yml）与 Issue/PR 模板
```

**严禁手改文件**：`CnLaw/Generated/*.lean`、`CnLaw/Generated/**/*.lean`、`CnLaw.lean`、`CnLaw/AxiomAudit.lean`、`reports/skeleton_audit.json`、`results/*`、`site/research/*.html`、`site/docs/*.html`（除手写 `about-lean.html` 外），以及 `README*.md`、`docs/{,en/}STATUS.md`、`docs/{,en/}legal-mapping.md` 和 `site/{,en/}index.html` 中由自动化脚本维护的标记区块。

---

### 重现 2026 年 3 月 12 日全国法律目录对账

全国人大目录收录宪法一件及八个部门的法律，按原顺序分别为 56、24、81、68、30、36、4、10 件，合计 310 件。附件和历次宪法修正案随所属正文登记。补充表列出各文本施行日期，部分日期晚于目录当日。目录第 27 至 36 项生态环境法律的废止脚注按法名登记，2026 年 8 月 15 日与《生态环境法典》第 1242 条一致。目录成员资格、施行日期和十二月镜像所见文本是三个独立事实。[全国人大目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf) · [政府转载的日期表](https://www.yjx.gov.cn/yjxzfxxgk/yjxwhlygdhtyjzfwj/20260424/1659706.html)

运行 `python3 scripts/statute_catalog.py --check` 可离线复现[目录与双向差异](../reports/statute_catalog_20260312.json)。对照范围是固定提交的 `宪法`、`法律` 和 `决定`。镜像中 521 个条目包括单文件决定和整部法律目录。同名候选并列待核，已复核的三个名称差异及依据载于[来源登记](../corpus/catalog/sources.json)。匹配结果中有 168 件施行日期相同，130 件缺少可对比日期，4 件日期不同，另 8 件在后来的镜像中有废止标记，其中 4 件保有旧版条文，完整性待核，4 件仅有告示。日期相同只证明元数据相符；镜像独有条目也可能来自两个快照的时间差。

核对实际文件时，将镜像检出到 `8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`，保留上述三个目录，再运行 `python3 scripts/statute_catalog.py --mirror /path/to/china-law --check`。目录型文本按相对文件名及正文的 SHA-256 摘要排序，保留附录、序言与插入条号。单文件决定锁定元数据头以下的正文。单独重建官方清单时，用 `pdftotext -raw` 提取上述 PDF，将结果和日期表 HTML 传给 `python3 scripts/npc_catalog.py npc.txt dates.html`。两个输入清单的摘要与来源一并登记。

### 固定引用所用的文本版本

`CnLaw.CorpusPosition.pin` 接收已有的 `Loc`，在生成骨架中查找条号及款位，返回含语料 ID、清单 SHA-256、`ArticleId` 和条内路径的 `TextPosition`。刑法第十七条之一的条号是 `⟨17, 1⟩`、路径为 `[]`；第十七条第一款的条号是 `⟨17, 0⟩`、路径为 `[1]`。

`CorpusPosition.resolveAt` 按指定日期查询条、款、项、目及任意更深位置的文本效力（与个案时际适用分离）。查询前先核验快照 SHA-256 摘要与骨架结构存在性，再按最具体作用域匹配，并默认强制下级有效区间受限于所有覆盖它的上级窗口（无依据的提前施行或超期终止一律返回 `conflict`；确有特别施行或保留效力依据的，通过 `CorpusPosition.resolveAtWith` 传入由独立规则/权限层核验的 `BoundaryException`，内核不把任意来源字符串当作授权）。法律整体的施行与终止效力通过显式 `inherited` 依据继承到未另有规定的子条款，局部提前废止、延迟施行等不冲突规则精确覆盖目标子树而不波及同法其他条款，明确区分 `notYetInForce`、`inForce`、`superseded`、`repealed`、`expired`、`unknown`（含摘要未核验、节点不存在、缺少时间数据）与 `conflict`。例如《个人所得税法实施条例》第 6 条第 1 款第 5 项第 4 目（`[1, 5, 4]`）显式继承条例整体生效窗；《劳动争议司法解释（一）》第 32 条第 1 款自 2025 年 9 月 1 日起为 `repealed`（直接记录），第 2 款与条文本身仍继承 `inForce`。旧版条/款适配器保留为 `CorpusPosition.resolveLegacyAt`。[接口与机检算例](../CnLaw/Semantics/Shared/LookupProvisionGenerated.lean)

`CorpusPosition.pinPath` 在现行或历史文本中校验完整路径。例如《个人所得税法实施条例》第六条第一款第五项第四目的路径为 `[1, 5, 4]`，同项第五目返回空。生成器读取原文所印的项、目编号；“前条”按本版正文顺序解析。普通条和增设条使用同一 `ArticleId` 身份，旧的 Python 整数键和 Lean `Loc` 入口仍可使用。

并列条款引用支持“、”“和”“或者”“以及”“及”；省略条号的后续款位沿用最近的条号，遇到新法律名称则重新确定目标文本。例如建设工程施工合同解释（一）第 1 条第 2 款的引用链同时指向民法典第 153 条第 1 款和第 791 条第 2、3 款。[最高人民法院原文](https://www.court.gov.cn/zixun/xiangqing/282111.html)

相对款引用“前两款”“前三款”等按同条内紧邻在前的款展开；前序款数不足时保留未解析诊断，不截短范围或伪造有效引用。项中的引用沿用该项所属款的位置。解析器同时识别全角 `（一）` 与半角 `(一)` 项号，项仍归入前面的款。例如合同编通则解释第 16 条应为 3 款，第 1 款含 5 项，第 3 款“前两款”指向第 1、2 款。[最高人民法院原文](https://www.court.gov.cn/zixun/xiangqing/419382.html)

司法解释中与项号同形的小节标题由来源清单的 `section_headings` 明确记录原文和后继条号，解析时排除于条文款项之外。例如担保制度解释第 37、46、53 条前的三个小节标题，不能生成第 36 条 `[4, 1]`、第 45 条 `[3, 2]` 或第 52 条 `[2, 3]` 的项目路径。单文件语料要求登记标题完整且唯一，下一条必须匹配；逐条目录允许标题省略，但出现时仍核对位置与唯一性。未登记的正常项不受此规则影响，官方语料字节和摘要保持不变。[最高人民法院原文](https://www.court.gov.cn/zixun/xiangqing/282721.html)

`CorpusPosition.pinAt` 先查当日有效的文本版本，再定位该版的条款。《劳动合同法》2007 年文本第 57 条自 2008 年 1 月 1 日生效；即使在 2012 年 12 月 28 日修法决定公布后，直到 2013 年 6 月 30 日仍定位旧版。7 月 1 日起定位修正文本，第 57 条新增的四项可逐项查询。特定合同的过渡安排还需适用修改决定。旧版随清单的 `historical_editions` 获取、校验，现行覆盖统计只计 `corpora`。修法事件关联实际改动的四个条号，旧、新位置分别固定正文摘要。[修法决定](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201307/t20130701_780700.html) · [事件记录](../corpus/edition_events.json)

全部现行文本都按清单中的版本生效日登记，即使尚未收录修法事件，也可以按日期定位；例如 2023 年修订《公司法》的版本起点为 2024 年 7 月 1 日，而非初次制定日或修订公布日。显式沿革事件继续决定旧版结束日期；未关联事件的历史档案不推定持续有效。版本定位只选择已收录的文本快照，不补造未知历史，也不替代条款级效力或个案时际适用判断。

`DatedReference.resolveProvision` 和 `resolveProvisionWith` 支持同一范围登记多个半开效力窗口 `[起始日, 截止日)`。相接窗口在截止日由新窗口接续，分离窗口之间沿用最近已登记的终止原因。多窗范围在首段开始前缺少效力资料时返回 `.unknown .unrecordedValidityPeriod`。同日生效的记录给出一致状态，直接或继承依据均指向一条稳定选取的原记录。尚无接续窗口时，仍有效与已终止的证据互斥，同一最新终止日的不同原因也会产生冲突。

查询核验各子范围选中的证据和当日有效的窗口。凡需核验的有限子窗，都须由各祖先范围的效力窗口及经独立核验的例外完整覆盖。相接的祖先窗口可连续覆盖，中间空档须有授权补足。提前施行例外可覆盖该祖先首个开始日之前的时段，保留效力例外最早可从已登记的终止日起生效。核验采用原例外记录，重复记录不会延长授权。开放结束的子范围可继承祖先的终止状态。查询返回有效时，每个覆盖范围都须有当日有效窗口或当日获授权的例外。

多窗支持适用于传入 Lean 查询的 `List ProvisionWindow`。语料清单生成的查阅快照每个范围仍登记一个窗口，`CorpusPosition` 继续为该快照提供逐窗口的祖先效力定理。

通用时间与位置模块只依赖 `Kernel`。`Generated.EditionHistory` 从语料清单与事件生成数据，领域语义模块按需导入。新增历史版本时登记文本、效力日期和沿革关系，运行 `build_skeleton.py` 后核验；其他法律的语义模块无需调整。

沿革生成器会拒绝同一变化条目内重复的来源或目标位置，以及同一事件内重复的来源→目标关联（包括重复插入或删除）。不同关联仍可共享来源或目标，以支持拆分、合并及多对多变化；错误信息定位到事件和变化条目。此检查只保证已登记关联不重复，不证明映射完整或忠实于正式修改决定；空的事件变化列表也不被当作删除。

#### 按日查询普通引用的待复核候选

```sh
python scripts/citation_candidates.py --as-of 2025-09-01
```

查询离线核验语料 SHA-256，复用清单 `corpora` 中现有的引用解析范围及登记的效力窗口。候选来源须在当日施行，目标条或款须有覆盖它的局部明文废止登记，起算日计入、终止日排除。同一目标的局部废止只覆盖自身及下级条款。

查询限于单文件 Markdown 中能唯一定位的肯定适用表述。支持无列项的单款条文直接援引，例如「依照某条款的规定处理」，以及条文首款的「有权根据某条款的规定要求或请求某行为」句式，后者允许特定的行为条件及但书。同条后文明确将首款标作转述或历史举例时，该句式也略过。《消费者权益保护法实施条例》第 49 条第 1 款是后一类实例，临时登记废止的测试使用原样正文。转述、否定、历史版本表述、分隔符尚未闭合或次序错误的上下文，以及仅能解析到宽范围的项、目引用均略过。目标版本在来源版本施行时须已生效，明示文号须与清单一致。已登记的废止依据条与相应目标之间的引用整体略过，同条中的普通援引可能因此略过。

UTF-8 JSON 输出含查询日期 `as_of` 和稳定排序的 `candidates`。每条含原文引用、来源与目标的快照摘要、条号及增设后缀、条内路径、文件和从 1 起算的行号，以及废止范围、生效日和依据条文位置。当前语料中，劳动争议解释（二）第 21 条的废止声明不会入选。候选供人工核对文本与效力，个案适用另行判断。空列表表示在本次查询覆盖范围内未筛出候选。

### 组织沿革、地域时态与跨规范权限／授权

通用内核 [`CnLaw/Kernel/Organization.lean`](../CnLaw/Kernel/Organization.lean)（仅依赖 `CnLaw.Kernel.*`，不硬编码任何中国特定机关枚举或法定权限）提供四组可复用原语：
- **三值认识状态（`FactStatus`）**：以 `established` / `negated` / `undetermined` 及强 Kleene 逻辑表达事实与裁决前提，确保未查明事实或需有权机关裁决的情形永不静默塌缩为布尔值；
- **时态地域、边界、关系与代码模型**：将地域逻辑身份（`TerritoryId`）、地理边界版本（`BoundaryId`）、外部编码（`TerritoryCode`，仅作元数据而非设立地域或授权利源）、隶属关系、带时间窗的地域关系（`TerritoryRelation`）与有效区间分离；以四值 `TerritoryAnchor`（`anchored` / `unanchored` / `undetermined` / `conflict`）锚定固定历史边界、动态行政区划、功能区域及须具备显式 `referenceExecutionFor` 关系的参照执行区域，并永久留存已废止历史代码及校验施行后废码永不复用；
- **时态组织与关系模型**：将组织身份（`OrgId`）与可变名称、法定类型标签（`OrgType`）、上级/成员/监督/承继关系（`OrgRelation`）及职能变迁分离，按日期解析并拦截非法或重叠时间窗；
- **权限评估、转授权链条与地域性暂时调整／暂停适用**：区分固有职权、实体法职权、特定授权决定、行政委托与被禁止的转授权，允许转授权时仍强制核验显式 `DelegationLink` 链条；`evaluateAdjustmentWithTerritories` 要求每个参照执行区通过 `ReferenceAreaCase` 成对绑定自身的地域锚定与适用前提（不借用同决定其他已锚定参照区的关系依据），并先匹配目标条文、事项和日期再查相关地域档案，严格分离全国文本效力与个案适用，功能区归属未知或期满无后续决定时保持未决；`resolveProvisionWithOrgCerts`、`resolveValidityWithOrgCerts` 与 `evaluateProvisionWithOrgCertsAndAdjustments` 将查询日期 `d` 与 `BoundaryExceptionCert` 核验日期绑定到单一入口，经 `resolveGrantById` 从核验过的 `grants` 注册表唯一查回授权，并在 `AuthorizedExceptionScope` 内原子绑定 `(matter, kind, ancestorScope, targetScope)`，防止跨事项拼装或查询日与核验日错配。

版本化中国法源与回归样例位于 [`CnLaw/Semantics/Constitutional/Organization/Authority.lean`](../CnLaw/Semantics/Constitutional/Organization/Authority.lean)，严格区分**官方实证档案**与**受控假设复算夹具**：平滑衔接 `Legislation.Body`、`Legislation.Authority`、`Legislation.Grant`（完整沿用原授权事项、排除事项、`governedByLaw` 及公历次日 `nextYmdDay` 精确截止边界）与 `Legislation.Rules.Department`；覆盖上海 2015 年国务院区划批复（`2015-10-13`）与 2016 年新静安区机关正式履职（`2016-03-30`）、2023 年证监会机构改革六阶段连续沿革（一般证券监管与企业债发行注册分权，严格区分 `2023-04-21` 过渡期、`2023-10-20` 过渡截止、`2023-10-23` 常规移交交易所与 `2023-10-29` “三定”施行，杜绝 `2023-04-21` 前借一般授权验真企业债）与 2024 年《国务院组织法》第 14 条、锚定中国（上海）自贸试验区（`国发〔2013〕38号`）及参照执行的浦东新区、奉贤区其他区域（沪府规〔2021〕7号）的 2021-04-29 自贸区决定（2015 年《立法法》第 13 条，2023 年修正后为第 16 条）衔接基于 `ProvisionAddr` 与 `ExternalEdition`（不构造虚假快照 SHA-256）的《会计法》2017 第 36 条→2024 第 34 条沿革及 `财办会〔2021〕20号`／`财办会〔2025〕6号` 五阶段全时间轴衔接规则（单列 `2021-07-01` 试点前状态），以及显式标注的匿名复算夹具与全要素单日源边界例外桥接回归证明。

需要同时获取全国效力和地域适用时，向 `evaluateProvisionValidityAndApplicabilityWithOrgCerts` 传入版本内地址 `ProvisionAddr` 和查询日。它在同一天核验证书并解析效力，在 `ProvisionEvaluation.textValidity` 中保留 `ValidityAnswer`（含直接或继承的效力窗口），用同一效力答案计算 `caseApplicability`。全国效力未知、冲突或条文未处于施行状态时，地域结果保留相应状态。地域事实未决或案件日期冲突时，全国效力仍可独立读取。调用者已有独立的例外验证器时，可用 `evaluateProvisionValidityAndApplicability`；既有的两个地域查询入口继续返回 `caseApplicability`。地址只用于查询登记的效力档案。需要验证正文结构和语料摘要时，使用 `resolveValidityWithOrgCerts` 的 `TextPosition` 入口。

### 通用法律公历、法定期间与时效／除斥期间内核（Issue #1295）

通用内核 [`CnLaw/Kernel/TimePeriod.lean`](../CnLaw/Kernel/TimePeriod.lean)（仅导入 `CnLaw.Kernel.DatedReference`，零外部依赖）提供三组可复用原语：
- **精确公历原语与双射定理（`Ymd`）**：提供闰年与月末天数校验、`Ymd ↔ DatedReference.Day (YYYYMMDD)` 及 `Ymd ↔ 格里高利序数日 (0001-01-01 ↦ 1)` 的 O(1) 双向逆与严格保序证明、星期计算及按日／按月／按年加减（区分始日不计入对应日规则与当日计入不二次截断的 `addMonthsInclusive?`）；
- **Fail-Closed 法定休假日顺延与工作日引擎**：`DayClass` 严格区分 `workday`、`statutoryHoliday`、`unknown` 与 `conflict`；`adjustForHoliday` 与工作日计数在遇到未录入日期（`.missingHolidayData`）、冲突日程（`.scheduleConflict`）或步数耗尽（`.fuelExhausted`）时分别 fail-closed，并证明顺延结果满足首日工作日极小性；配套 `addHours` 与 `checkDeadline` 覆盖按小时期间及末日截止时刻（24:00 或业务停止时间）校验；
- **时效与除斥期间状态机**：通过 `PeriodRegime` 区分普通诉讼时效（适用中止与中断，不适用延长）、最长保护期（不适用中止与中断，可由法院延长）与除斥期间（不适用中止、中断与延长）；`suspensionTailStart?` 基于未顺延届满日精确计算最后六个月起算日，防止节假日顺延压缩中止窗口或将中止误用于二十年封顶；`replayEventsWithObstacles` 支持跨中断延续的持续障碍与重叠程序推进，并在末日中断时强制核验 `lastDayClock`。

配套语义桥接层位于 [`CnLaw/Semantics/CivilCommercial/GeneralProvisions/StatutoryTimePeriod.lean`](../CnLaw/Semantics/CivilCommercial/GeneralProvisions/StatutoryTimePeriod.lean)，将 `CivilTimeLimits.Calendar` 实例化为经证明的真实公历与《民法典》第 200–204 条期间引擎（逐项复算 `CivilTimeLimits.marchCalendar` 并证明 `checkDeadline` 与 `CivilTimeLimits.afterCutoff` / `afterClosing` 一致），提供 `Epistemic ↔ Organization.FactStatus` 无损双射，并锚定《民法典》第 188、194、195、197、199、200–204 条与《民法典总则编解释》第 35、38 条以及国办发明电〔2023〕7号 2024 年 5 月节假日局部窗口回归证明。

### 历史引用的废止依据

在 `scripts/fetch_corpus.py` 中登记 `ParagraphRepeal` 时，可用 `authority_evidence` 记录依据条内的款号（`paragraph`）、人工核对的完整直接废止声明（`sentence`），以及这次核对所用的整份单文件 Markdown 依据语料的 SHA-256（`source_sha256`）。该指纹固定了人工认定该句属于直接废止声明时核对的来源版本和上下文。复核时须读完整上下文，包括其他款。通过 `scripts/fetch_corpus.py --only <目标语料 ID>` 更新清单，再运行 `scripts/build_skeleton.py`。

生成器核验登记能否在原语料中重定位。它用实际解析的同一份字节核对证据指纹，并检查引用两端的登记地址、同款指向目标的唯一性，以及原文声明在该款起始行的完整文本。当前支持以单一款级援引为主语的「同时废止。」完整句。符合条件时，`reports/skeleton_audit.json` 的 `historical_ref_details` 附加 `repeal_authority`，记录语料路径、从 1 起算的行号、原文句和清单登记的生效日。依据文件任一处变化后，记录保留原有字段，重新核对语境后方可更新证据指纹。

## 二、开发环境与一键校验流水线

- **锁定 Lean 工具链**：参见根目录 [`lean-toolchain`](../lean-toolchain)（纯 Lean 4 `v4.36.0`，无 Mathlib 外部包依赖；必须保持 UTF-8 无 BOM + LF `\n` 换行）。
- **Python 环境**：Python 3.10+（所有核心脚本仅依赖 Python 标准库，零第三方依赖）。
- **Windows / WSL 环境注意**：在 Windows 开发机上，Lean 工具链位于 WSL（`~/.elan/bin`），请通过 `python scripts/verify.py` 统一调用，**切勿并发启动多个 `lake build` 进程**以免触发 Lake 文件锁冲突。

每次提交或提请审查前，请在仓库根目录依次运行：

```sh
python scripts/build_skeleton.py --check
python scripts/sync_registry.py --check-topic
python scripts/build_site.py --check-topic
python scripts/sync_contributors.py --check
python scripts/verify.py
```

`scripts/verify.py` 会按序执行 8 项核验：
1. 现行及历史语料整文件 SHA-256 核验（对比 `corpus/manifest.json`），逐一核对逐条语料目录中的所有文件；对 `fetch_corpus.SPECS` 中配置官方来源的文本，另行核对固定正文指纹及来源、版本元数据，并保留民事司法解释专项检查；
2. `scripts/tests/` 单元测试套件；
3. `build_skeleton.py --check` 与 `sync_contributors.py --check`（离线同步一致性检查）；
4. `scripts/test_*.py` 语料抓取回归测试；
5. 平衡词法注释与字符串剥离后的全量 Lean 源码扫描（断言零 `sorry` / `admit` / `native_decide` / 自定义 `axiom`）；
6. 枚举 `CnLaw/` 下所有源码模块及根目录 `CnLaw.lean`、`Main.lean`，以显式 Lake 目标编译，避免未被根模块导入的文件漏检；
7. 通过 `scripts/lean_inventory.lean` 的原生解析器与编译后声明元数据，检查模块级 `set_option maxRecDepth`，并核对显式公开 `theorem`、有效的 `#print axioms` 清单及 `SEMANTIC_FAULTS`；再运行 `lake exe cnlaw-audit` 输出实务算例；
8. `lake env lean CnLaw/AxiomAudit.lean`（逐项核对所有已登记声明的实际审计输出，包括不依赖公理的声明；空输出、缺项或畸形记录均失败，并断言依赖仅限 `{propext, Classical.choice, Quot.sound}`，零 `sorryAx` 与 `Lean.ofReduceBool`）。

定理清单以 Lean 给出的完整名称为准，支持跨行声明、Unicode 标识符、`«转义名称»`、命名空间和 `_root_`；`private theorem`、结构的证明字段投影及编译器生成的辅助定理不计入显式公开定理。源码中的每个显式公开声明都必须与编译后元数据的声明位置对应，缺少对应项会失败。当前支持标准声明及命名空间、section、mutual、`in` 等已列明的命令形式；自定义命令宏、`run_cmd` 和其他未支持的命令会明确报错，不会静默跳过。本检查不声称支持任意 Lean 元编程。

递归上限检查覆盖上述源码模块、审计清单及判例回放。模块根作用域内的独立 `set_option maxRecDepth` 会报告文件、行和列，即使命令之前已有声明。源码模块和判例回放仍可在 `section`、`namespace` 或限于当前命令的 `in` 作用域内设置该选项。注释、字符串和其他选项不触发此检查。

`CnLaw/AxiomAudit.lean` 是仅含导入、注释和 `#print axioms` 的审计清单；定义、字符串载体或其他命令均会被拒绝。使用完整声明名登记审计；Lean 原生解析器负责名称规范化，例如 `Example.«plain»` 与 `Example.plain` 相同，而 `Example.«a.b»` 与 `Example.a.b` 不同。实际输出按规范名称逐项核对。

官方正文指纹来自 `OfficialSource.expected_text_sha256`，离线核验直接比对本地正文，即使语料和 manifest 文件 SHA 一起更新，正文变化仍须与固定指纹一致。缺少应有的来源记录或指纹、正文分隔符异常，以及来源或版本元数据漂移都会失败；核验过程不访问网络。没有配置独立官方正文指纹的镜像文本继续接受整文件 SHA 和既有专项检查。

更新已登记的官方 PDF 时，`fetch_corpus.py --only <语料ID>` 使用 Poppler 的 `pdftotext -layout` 提取正文。已有官方 PDF 的文本抽取结果时，可命名为 `<语料ID>.txt` 并用 `--official-pdf-text-dir <目录>` 离线重建。两种路径都必须吻合已登记的正文指纹。日常离线核验无需安装 Poppler。

登记逐条语料时，将 `format` 设为 `per_article_dir`、`local_file` 设为目录路径，并在 `files_sha256` 对象中记录每个文件相对于该目录的路径（例如 `第001条.md`、`attachments/notice.pdf`）及整文件 SHA-256。骨架和引用原文仍从目录顶层的法条 Markdown 读取。版本级 `sha256` 对该对象的 UTF-8 字节计算，使用 `json.dumps(files_sha256, ensure_ascii=False, sort_keys=True, separators=(",", ":"))` 序列化且不添加末尾换行。任何文件缺失、新增或内容变化时，核验会给出仓库相对路径。

单文件和逐条语料的 `local_file` 均使用仓库相对路径，`files_sha256` 中的成员路径以语料目录为基准。使用正斜杠分隔路径，省略 `.`、`..` 和盘符。语料入口、其仓库内的上级目录及逐条目录的成员不得使用符号链接或 Windows 重解析点。

引用去重同时区分来源、目标、解析状态与错误诊断。同一端点的合法引用和非法引用分别保留，不同错误各有独立的机械发现 ID；同一诊断的重复引用仍合并。因此，调整两处引用的排列顺序不会把错误诊断隐藏在合法引用之后。

### 从固定镜像批量导入逐条语料

在已有项目检出中运行下列命令。镜像提供本地 Git 对象，稀疏检出也可用，只须本地已有指定提交和所选法规的对象。

    git clone https://github.com/lexifina/china-law.git /path/to/china-law
    git -C /path/to/china-law checkout --detach 8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f
    python scripts/fetch_corpus.py --mirror /path/to/china-law --only administrative_penalty_law legal_aid_law
    python scripts/build_skeleton.py
    python scripts/build_site.py
    lake build
    python scripts/verify.py

导入器依次核对锁定目录对账中的唯一候选、施行日期和独立官本正文指纹，再用已计算的文件摘要核对登记的镜像正文指纹。官本文号、发布日期、施行日和逐条指纹登记在 [固定镜像来源配置](../scripts/pinned_mirror_specs.json)。同批输入通过后才发布语料与清单。重新导入相同内容不重写语料；全量刷新可以用 `--mirror` 重新导入试点，省略该参数时核对并保留仓内逐条目录。只刷新其他法律也会核对仓内逐条目录。显式选择试点刷新时须指定 `--mirror`。

| 试点 | 官方版本 | 独立比对 |
| --- | --- | --- |
| 行政处罚法 | 2021-01-22 修订，主席令第七十号，2021-07-15 施行 | 86 条，202 个正文块。国家统计局官方全文（`.detail-text-content .trs_editor_view p`），全国人大常委会公报 2021 年第 2 号第 261–270 页。[官方全文](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250310_1958918.html) |
| 法律援助法 | 2021-08-20 公布，主席令第九十三号，2022-01-01 施行 | 71 条，151 个正文块。北京市政府官方全文（`#mainText .view p`），全国人大常委会公报 2021 年第 6 号第 1149–1155 页。[官方全文](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202504/t20250402_4053713.html) |

复核所用下载件的 SHA-256 如下。

- 行政处罚法官方 HTML：`802bbaa31be4af4eead7f39002d1888378b447a8d6f945d99a4bc930a6758101`。公报 PDF：`f751b15da816b032ebd9546b03482e0b5355cdc3dee5cceb572626390fd09549`。[吉林省政府信息公开平台所载公报扫描件](https://xxgk.jl.gov.cn/zcbm/fgw_97987/zcfg/202208/P020220809564267670220.pdf)
- 法律援助法官方 HTML：`d3da4a1777d7a842b897c2edada2a20999b9ceeeea5e64db80adbeaaac1548f6`。公报 PDF：`6732b6d99aba525805c929aa3184c205225fdd62afbf0049d7ab565a0b5781d8`。[NPC Observer所载公报扫描件](https://npcobserver.com/wp-content/uploads/2023/10/2021-Legal-Aid-Law_Gazette.pdf)

从官方全文正文容器提取非空段落，按条号分组，去掉首段的条号和条号后用于排版的空白，保留首段其余文字。另行核对目录及章、节标题。逐块去除边缘空白，以单个 LF 拼接正文块，末尾不加 LF，再以 UTF-8 计算 SHA-256。块内空白、标点和项号参与比对。镜像侧核对带条号的 Markdown 标题，正文以空行分块。清单的逐文件摘要仍覆盖整个文件，包括 `README.md`、`目录.md` 和条文文件原有的空白与换行。统一核验读取仓内目录即可重查版本登记和官方正文指纹。

---

## 三、新增法规与第三阶段批量流水线开发

本仓库现已同时支持**单部法规专题精雕（5 步 Recipe）**与**第三阶段自动化批量流水线及四轨纵深（M3.1–M3.6）**两条并行研发路径：

### 路径 A：单部法规或深度专题精雕（5 步 Recipe）

1. **收录权威原文**：在 `scripts/fetch_corpus.py`（或专项配置如 `scripts/civil_source_specs.json`）中注册新法律的权威来源、效力位阶（`norm_level`）、路径与生效日期，运行 `python scripts/fetch_corpus.py` 拉取文本并锁定 SHA-256。
2. **生成规范骨架**：在 `scripts/build_skeleton.py` 的 `MODULE_NAMES` 中添加映射并运行 `python scripts/build_skeleton.py`，自动生成条号连续性、括号配对、开放纹理统计及**分块 `allRefsOk_append` 交叉引用内核证明**（无需全局 `maxRecDepth`）。
3. **语义精装与边界定理（如适用）**：在 `CnLaw/Semantics/<Dept>/<Topic>/<Module>.lean` 中编写可执行模型、性质定理、发现的漏洞定理以及**经证明消除漏洞的修法草案补丁定理**：
   - 金额统一用整数“分”（`Nat`），继承/比例份额用正分母有理数，杜绝浮点误差；
   - 对返回 `Option` 的规则函数，须做好防御性输入校验（如类别隔离、零值拦截）并补充 `none` 分支与边界值的全称量化定理。
4. **分片映射与结构化报表（零全局热点冲突）**：将双语法条与定理映射写入 `docs/mapping/<dept>/` 与 `docs/en/mapping/<dept>/`（或对应部门分片文件），独立专题笔记放入 `docs/topics/<dept>/`（与 `docs/en/topics/<dept>/`），并在 `Main.lean` 按需追加算例输出；无需在专题 PR 中手改 `CnLaw.lean`、`CnLaw/AxiomAudit.lean` 或 `docs/{,en/}legal-mapping.md`。若存在经严格证明的漏洞或规则盲区，将其登记入 `scripts/build_skeleton.py` 的 `SEMANTIC_FAULTS` 并重跑 `python scripts/build_skeleton.py`。
5. **双语文档同步与全量核验**：
   - 新增研究发现与修法建议分别置于 `docs/findings-for-public.md`、`docs/amendment-proposals.md` 及英文版的 `<!-- phase:v0.3 -->` 分区；一、二期归档报告以 `v0.2.0` 标签为基准不可修改。
   - 不要在开发 PR 中混入 `site/public/` 图文公众报告；
   - 如修改了站点渲染的文档页面（`ROADMAP.md`、`CONTRIBUTING.md`、`developer-guide.md`、`maintainer-playbook.md`、`audit-log.md` 等），运行 `python scripts/build_site.py --exclude-phase3` 刷新对应 HTML；
   - 依次跑通 `build_skeleton.py --check`、`sync_registry.py --check-topic`、`build_site.py --check-topic`、`sync_contributors.py --check` 与 `verify.py`。

### 路径 B：第三阶段批量流水线开发约束（M3.1–M3.6）

- **专题 PR（零全局热点冲突）**：新增 `CnLaw/Semantics/<Dept>/...` 模块及分片映射（推荐写入 `docs/mapping/<dept>/<topic>.md` 与 `docs/en/mapping/<dept>/<topic>.md`，或对应的 `docs/mapping/<dept>.md`）即可，**无需**手工编辑 `CnLaw.lean`、`CnLaw/AxiomAudit.lean`、`docs/{,en/}legal-mapping.md`、`site/{,en/}research/phase-3.html`，也无需改写双语 README、STATUS 与门户首页的统计块。本地运行 `python scripts/sync_registry.py --check-topic`、`python scripts/build_site.py --check-topic` 与 `python scripts/verify.py` 即可在隔离状态下验证全量注册、公理依赖与页面渲染；合入 `main` 后，自动化流水线统一刷新全部自动生成文件。

面向全国性法律全集、行政法规与两高司法解释的自动化批量工程（详见 [`docs/ROADMAP.md`](ROADMAP.md)），须遵守四条架构红线：

1. **分片与增量构建**：批量生成的 Lean 骨架与规范模块须按法律部门分包、每文件约 100–120 条分片，并沿用 64 条分块零 `maxRecDepth` 证明，禁止单文件巨石膨胀。
2. **第 1 层零大模型确定性扫描**：目录对账（对接 `lexifina/china-law` 与全国人大官方目录）、全网跨法互引、废止/重编条号检测、法定定义抽取与《立法法》位阶校验必须完全由确定性 Python 脚本与 Lean 内核完成，可 100% 离线复现。
3. **第 2 层 `Norm` IR 三道 Fail-Closed 防幻觉门禁**：LLM 批量抽取的类型化规范必须记录模型/Prompt/Schema 版本，经确定性编译器转成 Lean 时严格校验**路径存在于第 1 层骨架、引文与官方原文逐字一致、引用目标存在于结构索引**，未通过项一律丢弃并输出统计，绝不允许未经校验的生成内容进入证明层。
4. **第 3 层案例与裁判文书校准边界**：引入司法解释、指导性案例、人民法院案例库与公开脱敏裁判文书时，仅用于反向校准法条建模（纠偏过严假设）与佐证实务分歧（“同案不同判”），不得将其改造为自动化个案裁判打分工具。

`OpenTextureTag` 记录解析器在原文中命中的显性裁量用语，可供法学复核。即使条文没有命中，具体案件仍可能需要判断某项补贴是否计入工资。建模时把这类认定作为输入，再证明给定认定后适用的规则与法律后果。模型使用的解释、事实前提及其范围应写入法条映射。

#### 明文定义抽取（M3.2）

在仓库根目录运行 `python scripts/extract_definitions.py`，离线生成 UTF-8 JSON。脚本扫描语料清单 `corpora` 中的编号条文，识别款首“本法／本办法／本编等所称……是指／包括”的直接表述。每条记录保留款文、同款下解析到的项文、条款定位、源文件行号及语料版本。清单已登记的款级废止信息随记录输出，无编号批复列入 `skipped_unnumbered`。

例如，《公司法》第 2 条可定位到“公司”，《刑法》第 91 条保留“公共财产”定义下的三项列举。`same_term_candidates` 列出两份以上语料中同字形术语的位置，供后续人工比较。首版覆盖上述款首句式，跨条隐含定义与术语含义仍需结合原文核对。[《公司法》](../corpus/company_law.md) · [《刑法》总则](../corpus/criminal_law_general.md)

---

#### 离线反查条款引用（M3.2）

```sh
python scripts/citation_index.py consumer_protection_law 55 --paragraph 1
```

这条命令反查《消费者权益保护法》第 55 条第 1 款，返回《消费者权益保护法实施条例》第 49 条第 1、2 款及其在语料中的起始行（第 167、169 行）。结果为 UTF-8 JSON，包含来源语料 ID、条号、款号、仓库相对文件路径、款起始行，以及解析器保留的引文片段和诊断。若命中发生在款下的项，行号仍指向该款起始处。[来源语料](../corpus/consumer_protection_impl.md#L167-L169)

目标使用语料 ID。民法典各编仍用各自 ID，例如 `civil_code_general`，索引中的 `law_id` 为这些分编记录共同的 `civil_code`。《刑法》总则和《保险法》节录也保留各自的语料 ID，其法律 ID 分别为 `criminal_law` 和 `insurance_law`。增设条号使用 `基本号_后缀`，如 `criminal_law_general 37_1 --paragraph 1`。省略 `--paragraph` 时只匹配整条引用。无编号正文明示为 `unnumbered`，其 `paragraph` 表示正文分节序号。诊断中的 `missing` 表示无法定位的“前条”，款号 `0` 表示解析器保留的无效款号。

已入库目标没有入边时，返回 `known: true` 和空的 `references`。`known` 只描述查询地址是否入库。若解析器记录了范围外或未解析的目标，即使该地址未入库也可反查。目标既未入库也无引用记录，或参数格式错误时，命令报错并返回退出码 2。

`status` 保留解析状态（`resolved`、`external`、`unresolved`）。`source_historical` 和 `target_historical` 分别标明端点是否是登记的历史版本或登记废止的确切款。布尔值反映登记情况，目标无法确认时用 `null`。例如首款中的非法“前款”按解析器的诊断地址保留在第 1 款，但其 `target_historical` 为 `null`。整条查询不会继承某一款的废止标记。索引收录现行语料的已抽取引用，历史版本可按自己的语料 ID 查询已入库位置。新旧条号的承继、引用是否过时，仍须另行核对。

运行 `python scripts/build_skeleton.py` 生成 `reports/citation_index.json`，加上 `--check` 可对照磁盘内容。索引按目标地址分桶，沿用解析器去重口径，同一端点的不同诊断分别保留。

---

### 单独编译合同编和《公司法》

第 463 至 988 条分为五个 Lean 文件，每片最多 120 条。运行 `lake build CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part001` 可仅编译第一片及其依赖。运行 `lake build CnLaw.Generated.CivilCommercial.CivilCodeContracts` 可编译全部五片和原有汇总模块。既有调用仍可导入该汇总模块，通过同一命名空间 `CnLaw.Generated.CivilCodeContracts` 访问 `sec_463`、`sec_988` 和 `sections`。

《公司法》按第 1–120、121–240、241–266 条分为三片。`lake build CnLaw.Generated.CivilCommercial.CompanyLaw.Part001` 只构建第一片及其依赖，`lake build CnLaw.Generated.CivilCommercial.CompanyLaw` 构建三片和原有汇总模块。既有导入继续提供 `sec_1` 至 `sec_266`、`sections` 和 `statute`。第 120 条引用第 128 条，第 251 条引用第 40 条，均跨片。

在两个各自没有 `.lake/build` 的临时源码副本中分别运行以下命令，检查单片和汇总构建。

```sh
LAKE_ARTIFACT_CACHE=false lake -v build --no-cache CnLaw.Generated.CivilCommercial.CompanyLaw.Part001
LAKE_ARTIFACT_CACHE=false lake -v build --no-cache CnLaw.Generated.CivilCommercial.CompanyLaw
```

第一个副本的公司法产物应只有 `Part001.olean`，第二个副本应有三片及汇总模块的 `.olean`。记录第二个副本的 `.lake/build/lib/lean/CnLaw/Generated/CivilCommercial/` 下这四个文件的修改时间。在第二个副本的根目录运行以下命令，把语料中第 121 条前的空行移到首段后。条文文字保持原样，重新生成时只改变 Part002 中 `sec_121` 的 `lineNo`。比对日志与修改时间，确认 Part002 和汇总模块重建，其余两片复用。

```sh
python3 - <<'PY'
from pathlib import Path

path = Path("corpus/company_law.md")
lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
i = next(i for i, line in enumerate(lines) if line.startswith("第一百二十一条 "))
assert lines[i - 1] == lines[i + 1] == "\n"
lines[i - 1], lines[i] = lines[i], lines[i - 1]
path.write_bytes("".join(lines).encode("utf-8"))
PY
python3 scripts/build_skeleton.py
LAKE_ARTIFACT_CACHE=false lake -v build --no-cache CnLaw.Generated.CivilCommercial.CompanyLaw
```

`python3 scripts/build_skeleton.py --check` 同时核对内容和过期的生成片。去掉 `--check` 可重新生成，只重写内容发生变化的文件，并删除过期的生成片。合同编第 602 条跨片引用第 510 条。两部法律的条号连续性和引用证明仍按每组 64 项核验。

## 四、常见工程排障与约定

- **换行符**：Windows 下编辑后务必确保文件为 LF（`\n`）换行，避免触发 `--check` 失败或破坏 WSL 下的 `lean-toolchain`。
- **PowerShell 脚本片段**：在 PowerShell 中运行多行 Python 检查脚本时，请使用单引号 Here-String 管道（`@' ... '@ | python -`），避免双引号被 Shell 剥离。
- **GFM 原始 HTML 块**：在 Markdown 文件中，原始 HTML 块（如 `<table>...</table>` 及其后的 `<!-- contributors:end -->`）之后必须保留至少一个空行，后续 Markdown 列表才能被 GitHub 正常渲染。
- **动态贡献者墙**：网站所有内容页通过 `site/assets/app.js` 自动读取 `site/assets/contributors.json` 渲染页脚头像，新增贡献者时无须手改任何 HTML 文件。

## 五、自动搜索边界反例

在 Python 虚拟环境中运行以下命令。第一条安装固定版本的 Z3，第二条重新搜索并对照已提交的 Lean 定理，第三条由 Lean 内核验证定理。修改搜索模型后，运行 `python scripts/search_boundaries.py` 更新定理文件。

```sh
python -m pip install -r scripts/search-requirements.txt
python scripts/search_boundaries.py --check
lake build
```

《立法法》第 27、44、52 条的搜索条件是赞成票超过出席人数的一半，同时未超过全体人数的一半。约束另取至少三分之二出席且有反对或弃权者的情形。最小人数例是全体 4 人、出席 3 人、赞成 2 人，在线性的整数约束中可以复现，无须指定会议规模。示例检验表决分母。年终奖示例在所有非负整数分上搜索，多发一分钱会使单独计税模型的税后净额降低的输入共有六个。求解器每找到一个输入，就排除它并继续搜索；Lean 独立证明每一对输入的净额关系。法学复核时应保留“居民个人符合单独计税条件并选择该方式”的前提。[2023 年《立法法》](../corpus/legislation_law.md) · [财政部、税务总局公告 2023 年第 30 号第一项及附表](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5211524/content.html)

两个跨条文算例沿用相同的复现命令，分别核验期满续延的例外和旧继承模型中的互斥推定。[规则、事实和核验结果](rule-pairs.md)

## 离线核验候选规范

每行一个 JSON 对象组成一批待核规则。运行下列命令可以检查同一份输入，并把合格记录生成 Lean 文件。示例中的第1、2行通过，第3行将相邻款的“劳务关系”误作本款引文，第4行在2025年9月1日引用当日已废止的第32条第1款。程序保留两条合格记录，每条错误均报告原始行号、字段和原因。只要有拒绝项，两种输出模式的退出码都是 1。空批与全数通过返回 0。

```sh
python3 scripts/norm_batch.py scripts/tests/fixtures/norm_candidates.jsonl
python3 scripts/norm_batch.py scripts/tests/fixtures/norm_candidates.jsonl --emit lean > NormSample.lean
lake env lean NormSample.lean
```

| 输入 | 约定 |
| --- | --- |
| `schema`、`model`、`prompt` | 格式版本为 `cnlaw.norm.v1`，另两个字段记录模型与提示词版本。人工标注也应注明来源。 |
| `as_of` | ISO 公历日期。按该日核验文本效力。 |
| `source`、`refs` | 来源和每个引用均包含语料版本 `corpus`、锁定的 `sha256`、整数条号 `article`、可选增设号 `suffix` 与一基路径数组 `path`。空数组代表整条。 |
| `kind`、`who`、`what`、`quote` | 规范类型、主体、行为和指定节点内的连续逐字引文。空白、标点和款项位置均参与比对。 |
| 可选字段 | 字符串 `when`、`amt`、`scope`，字符串列表 `cond`、`exc`、`external_facts`。最后一项保留须由外部查明的事实。 |

程序先核对语料文件摘要，再依官方文本的实际条、款、项、目匹配引文。日期证据与 Lean 共用条款效力窗口。找不到更具体的条款规则时继承该版本的窗口，已登记的局部废止只影响自身和下级结构。完全缺少效力依据时报告 `unknown_validity`。 若宽范围引文只出现在已废止或尚未施行的下级条款，程序拒绝该引文。草案、未收录的法域和个案时际适用须另行判断。

Lean 输出保留逐项位置、引用、版本与外部事实，并生成对应的结构、时间窗口和 `Coverage.ok` 证明。现有 `Norm.refs` 只存条或款，完整的项、目路径另存于同条记录的 `targets`。通过项在 JSON 中标为 `semantic_review: pending`。规范类型、主体、行为与例外仍须法学复核。引用核验覆盖输入列出的目标，引用是否完整也由复核确认。完整核验会实际编译示例产物。[混合样本](../scripts/tests/fixtures/norm_candidates.jsonl)
