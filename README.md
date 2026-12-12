<p><img src="site/assets/logo.svg" height="40" alt="LEAN-CHINA-LAW 谕示裁定枢机"></p>

# 中国法律体系形式化建模与立法验证

[**在线阅读门户**](https://lean-cn-law.github.io/) | [**认识 Lean（原理导读）**](https://lean-cn-law.github.io/docs/about-lean.html) | [**第二期公众报告**](https://lean-cn-law.github.io/public/phase-2.html) | [**第一期公众报告**](https://lean-cn-law.github.io/public/phase-1.html) | [**研究报告系列**](https://lean-cn-law.github.io/research/index.html) | [**演进路线图**](https://lean-cn-law.github.io/docs/roadmap.html) | [**English**](README_EN.md)

[![CI](https://img.shields.io/github/actions/workflow/status/lean-cn-law/lean-cn-law/ci.yml?branch=main&label=CI)](https://github.com/lean-cn-law/lean-cn-law/actions/workflows/ci.yml)
[![Pages](https://img.shields.io/github/actions/workflow/status/lean-cn-law/lean-cn-law.github.io/pages.yml?branch=main&label=Pages)](https://lean-cn-law.github.io/)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-181830.svg)](lean-toolchain)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-1854C0.svg)](LICENSE)
[![Awesome Formal Law: #1 CN](https://img.shields.io/badge/awesome--formal--law-Listed_%231_CN-2e7d32.svg)](https://github.com/lexifina/awesome-formal-law)
[![GitHub Stars](https://img.shields.io/github/stars/lean-cn-law/lean-cn-law?style=flat&color=f59e0b)](https://github.com/lean-cn-law/lean-cn-law/stargazers)

LEAN-CHINA-LAW 是**中国首个面向成文法体系的开源 Lean 4 形式化与机器验证项目**，旨在逐步为现行法律、行政法规与司法解释建立可机检的逻辑与数学模型，在法律适用与修订前发现隐蔽的计算断崖、条文盲区与逻辑冲突，并检验修法草案的完备性。

目前已完成第一期试点（v0.1）与第二阶段（v0.2，《民法典》全 1,260 条及商刑支柱主干），正在推进第三阶段全国 300 部现行法律全量体检与四轨深度精证（并已入选 [`lexifina/awesome-formal-law`](https://github.com/lexifina/awesome-formal-law) 中国区首位）：

<!-- status-summary:start -->
| 公众关切 | 当前进度 | 实时核验明细（每次合并自动同步） |
|---|---|---|
| **全国 300 部法律基础形式化** | `██████████` **100.0%** | 全部 **300 / 300 部**现行全国性法律完成 **100%** 法条骨架梳理与体检，并完成 **100.00%** 规范编译（覆盖 **23,256 / 23,257 条**法条、**48,546 条**权责与罚则规则） |
| **重点法规逐条精读验证** | `█░░░░░░░░░` **5.3%**（全国法律） | 已覆盖全部 **8 大法律部门**，深度验证 **103 部**法律法规、**4,842 条**法条，完成 **6,492 项**规则逻辑验证（含 **16 / 300 部**全国性法律、**35 件**司法解释、**14 部**行政法规、**38 件**部门规章与地方细则） |
| **法律漏洞发现与专业核验** | `███████░░░` **73%**（核心复核） | 已由数学证明器与复核确认 **50 项**问题（重点法规精读已复核确认 **16 / 22 项**、6 项复核纠偏中；全国 300 部法律体检数学证成 **34 项**）；盲审后仍有 **393 项**候选等待法学专家复核（含高优 **148 项**），并已提前过滤 **799 项**误报与立法有意留白 |
<!-- status-summary:end -->

更多阶段规划与可认领方向见[演进路线图](docs/ROADMAP.md)与[在线阅读门户](https://lean-cn-law.github.io/)。

---

## 一、什么是 Lean 与法律形式化？为什么这件事至关重要？

- **什么是 Lean 4**：Lean 4 是数学与计算机科学前沿的**交互式定理证明器**（2026 年底，数学家 Levent Alpöge 与 Claude 基于 Lean 4 给出了约 1,700 万行、数日内即获社区机器验真的**黎曼猜想与广义黎曼猜想**完整形式化证明，并进一步推进 **abc 猜想**等数论难题的形式化）。普通软件测试只能检查抽样样例，大语言模型则存在概率幻觉；而 Lean 内核能从底层公理出发，一次性证明一条规则对**无穷多种输入永远成立**，或将藏在极窄临界缝隙（如“月薪多 1 元”）中的反例精准逼出。
- **什么是法律形式化与边界克制**：将官方成文法中的刚性算式、门槛、顺位与引用关系转译为精确的类型与函数，同时恪守法学“开放纹理（Open Texture）”边界——凡“情节严重”“合理期限”等需要法官衡平裁量的条文，显式标记为保留区，绝不让机器越界替代人工裁量。
- **LEAN-CHINA-LAW 的四层零信任架构**：① **权威语料防篡改层**（逐字收录国家法律法规数据库等官方原文 + SHA-256 指纹锁定）→ ② **规范骨架层**（内核证明全库编号连续与体内交叉引用全部有效，并已完成全国 300 部现行法律的确定性全网体检）→ ③ **精确算术语义与多解释层**（禁用浮点数，纯整数“分”/“月”与精确分数建模，并在 `CnLaw/Kernel/Interpretation.lean` 与 `CnLaw/Kernel/InterpretiveAuthority.lean` 显式区分竞争法学解释与规范授权层级，同时证明逻辑分歧、正面守恒律与修法草案补丁）→ ④ **零依赖公理审计层**（纯 Lean 4.36.0、零 Mathlib、零 `sorry`/自定义公理，全库全部公开定理逐条通过 `#print axioms` 审计）。
- **为什么是今天（大模型 × Lean 4 的历史窗口）**：大语言模型打破了过去三百年手工形式化法典的人力瓶颈，Lean 4 内核则以 100% 确定性消灭大模型幻觉。两者结合，首次让“为中国成文法体系建立立法事前风洞与可信法律 AI 确定性底座”成为可落地的开源基础设施。完整原理与三组交互演示详见 [**《认识 Lean：原理、架构与前景》**](https://lean-cn-law.github.io/docs/about-lean.html)。

---

## 二、这个项目能做什么？

简单来说，我们把中国现行法律里的硬性规则翻译成计算机能严格推演的逻辑代码，主要做四件事：

- **给法条做“全网体检”与漏洞排查（近期核心产出）**：自动检查条文编号、跨法失效引用与上下位法冲突，并把条件、顺位、表决门槛和税费补偿公式交给数学证明器检查，找出人工很难察觉的程序死锁、规则盲区与“多赚 1 元反亏几十万”的算术断崖。
- **给修法草案做“事前演练”（立法风洞）**：在法律修订或司法解释出台之前，先用数学证明检验修改方案能不能真正堵住漏洞，同时又不会误伤原本没问题的情形。
- **为法律 AI 沉淀零幻觉确定性底座（中期公共基建）**：把机器能算清的硬规则和需要法官结合情理判断的弹性空间分开，让未来的法律 AI 算账不出错、引条不瞎编、要件不遗漏。
- **支撑独立衍生的律师与公众实用生态（第四阶段衍生子仓）**：面向律师与公众的实用工具（如 MCP Server、办案 Skills 等）将在 `lean-cn-law` 组织下的独立衍生仓库（如 `lean-cn-law/legal-mcp`）中调用本仓库内核孵化，确保主仓库始终保持纯粹、中立与学术级验证标准。

### 一个真实案例：无担保债权人全票反对，破产决议却能以“150% 占比”通过？

现行 2006 年《中华人民共和国企业破产法》里有两条单独看都很清楚的规定（见[《企业破产法》第 59 条、第 64 条原文](corpus/enterprise_bankruptcy_law.md#L305)）：

- **第 59 条第 3 款**：对债务人特定财产享有担保权的债权人，只对“通过和解协议”和“通过破产财产的分配方案”两项**没有表决权**——对其余一般事项（如财产变价方案、管理方案等）**照常享有表决权**。
- **第 64 条第 1 款**：债权人会议的决议，由出席会议的有表决权的债权人过半数通过，并且“**其所代表的债权额占无财产担保债权总额的二分之一以上**”。

两条联立起来，立刻暴露出一个典型的**跨条文逻辑口径错位**：**分子里的“有表决权债权人”包含担保债权人，分母却只算“无财产担保债权总额”！**

假设一场破产财产变价方案表决，5 户有权债权人全部出席：3 户担保债权人（各 500 万元，共 1,500 万元）全部投赞成票，2 户无担保债权人（600 万元、400 万元，共 1,000 万元）**全部投反对票**。按两种都有文义依据的读法去算，结论完全相反：

- **读法 A（分子计入全部赞成者）**：赞成人数 3/5 过半，赞成债权额 1,500 万 ÷ 无担保总额 1,000 万 = **150% ≥ 50%**，决议**通过**——不仅无担保债权人无一同意，连“所占比例”都荒谬地超过了 100%；
- **读法 B（为了不超 100%，把分子限缩为仅无担保债权）**：分子变为 0，决议**不通过**——但担保债权人的表决权在金额门槛上凭空归零，只剩“人头”意义。

借助 Lean 4，我们不仅证明了现行法上的逻辑分歧，还对 **2026 年 8 月全国人大常委会公布的《企业破产法（修订草案二次审议稿）》第 81 条**做了“事前压力测试”（[查看现行法证明](CnLaw/Semantics/CivilCommercial/Bankruptcy/Basic.lean#L390) · [查看二审稿验证](CnLaw/Semantics/CivilCommercial/Bankruptcy/Draft20260828.lean#L36)）：

- **严格定位逻辑分歧**：证明上述两种解读在同一场投票上推出截然相反的结论（`art64_secured_voter_amount_divergence`）。
- **验证二审稿补丁有效且零回归**：二审稿第 81 条将分母改回“对该事项有表决权的债权总额”；Lean 4 证明同口径后比例恒不超过 100%（`art64_patched_ratio_le_one`），且在没有担保债权人参与表决的普通情形下与现行法完全一致（`art64_patched_agrees_when_no_secured`）。
- **提前测出草案新边界**：Lean 4 同时标出二审稿的实务边界——若另有一名持有 1,000 万元债权的**缺席**债权人，其是否对该议案享有表决权会直接改变分母（2,500 万 vs 3,500 万）并翻转决议通过与否（`art81_absent_eligible_amount_boundary`）。

更多经机器验证的案例与修法建议，见[第二期研究报告](https://lean-cn-law.github.io/research/phase-2.html)。

---

## 三、从入门到深入：在线阅读导览

- **在线阅读门户**：[**https://lean-cn-law.github.io/**](https://lean-cn-law.github.io/)（支持中英双语切换及电脑、手机端阅读）
- **零基础入门**：[认识 Lean：什么是 Lean、法律形式化原理与系统架构](https://lean-cn-law.github.io/docs/about-lean.html)
- **公众报告系列**（面向广泛读者，通俗直观、图文并茂、多举生活算例，[查看全部公众报告](https://lean-cn-law.github.io/public/index.html)）：
  - [第二期公众报告：《给全国三百部现行法律做一次“数学体检”：跨法错位、定义真空与罚则倒挂》](https://lean-cn-law.github.io/public/phase-2.html)（[微信公众号/转发原稿](docs/public-report-phase-2.md)）
  - [第一期公众报告：《当数学证明走进成文法：三部民生法律的边界检视》](https://lean-cn-law.github.io/public/phase-1.html)
- **研究报告系列**（面向法学、立法与司法实务界，完整呈现形式化验证、修法建议草案对照与法条声明映射，[查看全部研究报告](https://lean-cn-law.github.io/research/index.html)）：
  - [第三期研究报告（持续更新）：《全国 300 部法律全网扫描与部门法深度扩展》](https://lean-cn-law.github.io/research/phase-3.html)
  - [第二期研究报告（v0.2）：《民法典全编、商事与刑法总则专题及司法解释核验》](https://lean-cn-law.github.io/research/phase-2.html)（涵盖《民法典》七编及附则、公司资本、破产重整、刑法总则、劳动与民事司法解释，以及可复现的边界搜索）
  - [第一期研究报告：《劳动合同法、个人所得税法与民法典继承编的形式化验证与立法建议》](https://lean-cn-law.github.io/research/phase-1.html)（含[白皮书原稿](docs/findings-for-public.md)、[修法草案对照表](docs/amendment-proposals.md)、[法条映射索引](docs/legal-mapping.md)）
- **路线图与参与共建**：
  - [演进路线图与优先认领队列](https://lean-cn-law.github.io/docs/roadmap.html)（[Markdown 原稿](docs/ROADMAP.md)）
  - [多轮独立复核与收敛记录](https://lean-cn-law.github.io/docs/audit-log.html)（[Markdown 原稿](docs/audit-log.md)）
  - [参与共建与线索提交指南](https://lean-cn-law.github.io/docs/contributing.html)（[Markdown 原稿](CONTRIBUTING.md)）

---

## 四、参与共建

欢迎法学研究者、立法工作者、实务律师、财税与人力从业者，以及关注法律细节的读者通过以下方式参与：

### 方式一：不会写代码？3 分钟用自然语言参与法学复核（零代码门槛）
- **法学复核与把关（推荐律师与法学院师生）**：直接前往 [`legal-review` 待复核队列](https://github.com/lean-cn-law/lean-cn-law/issues?q=is%3Aissue+is%3Aopen+label%3Alegal-review)或使用[「法学复核表单」](https://github.com/lean-cn-law/lean-cn-law/issues/new?template=legal_review.yml)，结合实务与司法解释在评论区用自然语言指出误报、已填补情形或有意留白即可。
- **提交法条漏洞或算例冲突线索**：使用[「法律漏洞线索表单」](https://github.com/lean-cn-law/lean-cn-law/issues/new?template=defect_lead.yml)，写下涉及的法条、具体数字例子与修改建议即可（如涉及真实案件，请先匿名脱敏）。
- **提名整部法规或专题赛道**：使用[「法规与专题赛道表单」](https://github.com/lean-cn-law/lean-cn-law/issues/new?template=statute_track.yml)提名整部法规或跨省对比专题；认领任务请使用 [GitHub Projects 认领看板](https://github.com/orgs/lean-cn-law/projects/1)，架构与方案讨论请前往 [GitHub Discussions](https://github.com/lean-cn-law/lean-cn-law/discussions)（完整 3 分钟零代码参与指南见 [`CONTRIBUTING.md`](CONTRIBUTING.md)）。

### 方式二：借助 AI 助手按法/按章合批参与共建
直接复制下方提示词发给您的 AI 助手（如千问办公、Workbuddy、豆包、DeepSeek Harness、Claude Code、Codex 或 Cursor）即可；如果您已有想补充的具体法规或法学判断，直接附在后面就行：

```text
请帮我参与开源项目 https://github.com/lean-cn-law/lean-cn-law 的共建。请先拉取仓库并阅读 AGENTS.md、CONTRIBUTING.md 与 docs/ROADMAP.md，结合 GitHub Projects 看板避开重复认领，为我挑一个高价值、可落地的法学复核或同一法律/章节合批建模方向；先向我确认法条理解与配套司法解释，再将模块写入 CnLaw/Semantics/<部门>/、映射写入 docs/mapping/<部门>/（不要手改全仓自动生成文件），跑通全部 --check-topic 与 verify.py 核验后帮我提交聚焦的专题 PR。
```

### 方式三：加入微信交流群（诚邀法学专业人士与维护者）
当前社区贡献十分活跃，维护团队急需更多**法学研究者、实务律师、立法/司法工作者与开源维护者**共同参与法条复核、PR 评审与第三阶段批量流水线建设。欢迎扫码加入 **Lean CN Law 社区微信群**：

<p>
  <img src="site/assets/wechat-group-qr.png" width="220" alt="Lean CN Law 社区微信群二维码">
</p>

> 微信群二维码 7 天内有效（若已过期，欢迎在 [GitHub Issues](https://github.com/lean-cn-law/lean-cn-law/issues) 留言提醒我们刷新）。

---

## 五、与其他开源项目的关系

- **[`lexifina/china-law`](https://github.com/lexifina/china-law)**：高质量保存了中国法律法规的历史修订版本，但其漏洞检测目录至今标注“尚未运行”。
- **[`lexifina/lean-us-law`](https://github.com/lexifina/lean-us-law)**：聚焦美国联邦法律体系的 Lean 4 形式化与漏洞分析。
- **[`laubeing-droid/legal-math-modeling`](https://github.com/laubeing-droid/legal-math-modeling)**：侧重基于 Mathlib 的抽象法理数学理论与律师办案 AI 工具栈。
- **本项目（LEAN-CHINA-LAW）**：聚焦**轻量纯 Lean 4（零 Mathlib）的现行中国成文法逐字原文核验、具体漏洞证明、修法草案事前验证与面向公众和立法界的双轨报告**，并在底层数据格式上兼容 `china-law` 生态，便于向《民法典》全编、《公司法》《破产法》《刑法》持续扩展。

---

## 六、常见问题（Q&A）

**Q1：像“公序良俗”“情节严重”这类模糊概念，机器怎么判断？平时看着很清楚的词，遇到新案子不也可能变模糊吗？**

我们绝不让机器替法官判断“什么算违背公序良俗”。遇到这类弹性概念时，代码里只留出一个空白接口，现实中到底算不算，完全交给人来认定；但只要法官给出“是”或“否”的结论，后面该怎么走（比如合同无效、财产返还、和其他条款怎么衔接），机器就能严格检查逻辑通不通。

另外，我们也知道再普通的词在极端新案子里都可能产生歧义（比如历史上著名的“番茄算蔬菜还是水果”之争），靠一张词表不可能提前穷举。因此仓库里的模糊词清单只是基础提示，在具体建模时，所有现实定性一律留作外部输入，机器只检查定性之后的推演和计算（详见 [相关讨论 #20](https://github.com/lean-cn-law/lean-cn-law/issues/20)）。

**Q2：怎么保证 Lean 代码忠实于自然语言法条？如果翻译漏了前提，把正常条文误报成漏洞怎么办？**

这是整个项目最难解决的问题。拿黎曼猜想来说，可以把它的命题和形式化陈述放在一起，请人核对两者说的是不是同一件事。面对成千上万条成文法，逐条请人审查 Lean 代码的工作量就很大了。法条还常有隐含前提，需要结合司法解释和立法原意来读。

所以我们采取**漏斗式把关**。先让 AI 交叉检查翻译，再把模型中找到的反例、算术断崖或冲突引用列出来，附上法条、建模前提和可复现的证明。这样，法学专家和开源社区可以把精力放在具体问题上：这个场景在实务中成立吗？是法条确有需要改进的地方，还是我们翻译时漏掉了前提？

比如《民法典》第 1121 条的同时死亡推定，初版模型只看一方有没有其他继承人。读者指出，这句话要把双方放在一起读。这个意见可以直接拿来查代码：补上对另一方的判断，再看原来的“双方都被推定先死”还能不能推出。复核过程见 [#19](https://github.com/lean-cn-law/lean-cn-law/issues/19)，修订稿见 [#25](https://github.com/lean-cn-law/lean-cn-law/pull/25)。再如《公司法》第 52 条、第 66 条失权减资表决分母问题，法学社区指出须结合体系解释，并查明市场监管总局国市监注发〔2026〕5号登记规范（2026 年 5 月 1 日起施行）已明确扣除失权股权、以剩余表决权计三分之二（章程另有规定的从其规定）。我们随即将其移出已确认空白统计，并沉淀为通用多解释内核 `CnLaw/Kernel/Interpretation.lean`，从结构上防止单一字面读法被误报为无条件漏洞（见 [#160](https://github.com/lean-cn-law/lean-cn-law/issues/160)、[#169](https://github.com/lean-cn-law/lean-cn-law/issues/169) 与[决策记录](docs/decisions.md)）。

**Q3：这个项目能用来“自动判案”，或者检查过去的判决书对不对吗？**

不能，我们也不打算做这个。真实判案涉及证据采信、事实认定、情理衡平和法官裁量，远远超出纯规则推演的范围。这个项目只盯着**法律条文本身**——检查法条内部有没有逻辑矛盾、遗漏分支、算错账或过时引用，服务于科学立法和法学研究。不过，在第三阶段的深度复核里，我们会引入指导性案例、人民法院案例库和公开脱敏判决书来**反向校准我们的法条建模**（修正写得太死的误报），并实证核查同一条文边界在实务中是否真的引发了“同案不同判”。

**Q4：这套方法只适合中国这样的大陆法系吗？英美等普通法系行不行？**

只要有成文法，就能用这套方法，区别只是发挥作用的范围不同。法律推理可以分成两步：第一步是“这条规则适用于眼前这个案子吗？”，第二步是“如果适用，能推出什么结论？”。在普通法系里，第一步很依赖过往判例，但第二步依然可以交给机器严格检验，照样能筛查成文法的逻辑和算术漏洞——事实上，我们一开始就是受到美国联邦法律项目 [`lexifina/lean-us-law`](https://github.com/lexifina/lean-us-law) 的直接启发。

**Q5：宪法、法律、行政法规、地方性法规之间的效力高低和冲突，也能检查吗？**

非常适合。中国《立法法》规定的上下位法效力关系，本身就是一套非常清晰的层级规则，特别适合用逻辑代码来表达。我们已经在底层加入了基础的位阶检查，接下来会把《立法法》和更多层级法规纳入进来，做跨法冲突扫描。

**Q6：我既不懂 Lean 也不懂编程（或者我不懂法律），也能参与吗？**

完全可以。懂法律的朋友可以帮我们把关法条理解、挑出误报、提名值得检查的新法规；懂编程或数学的朋友可以写解析脚本和证明；就算两者都不熟，直接复制上面“参与共建”里的那段话发给你的 AI 助手，或阅读 [3 分钟零代码参与指南](CONTRIBUTING.md)，就能轻松迈出第一步。

**Q7：上世纪 80 年代就有人尝试过“法律专家系统”但大多失败了，你们和当年有什么本质区别？**

当年法律专家系统折戟，主要卡在三道硬墙上：靠人工逐条编码耗时数年根本追不上修法、堆砌大量 `if-else` 分支只能覆盖零散个案、以及试图替法官作价值判断。今天我们的路线在这三个维度上完全不同：

- **编译方式不同**：由大语言模型批量完成法条结构化初稿，再通过“条文路径存在 + 原文逐字匹配 + 引用闭合”三道确定性硬门禁自动拦杀幻觉，把过去数年的手工编码压缩到天级甚至小时级。
- **推理工具不同**：我们不用脆弱的逐案 `if-else` 规则表，而是用 Lean 4 定理证明器在全称空间上做数学证明，直接覆盖无穷多种输入并自动逼出深藏在临界缝隙里的反例。
- **边界定位不同**：我们从不试图替代人类法官——凡“情节严重”“合理期限”等需要情理衡平的开放纹理条款，一律显式留作人工输入接口，机器只死磕算式、期限、顺位与引用关系等刚性规则。

**Q8：算税费、查法条冲突，用普通 Python 脚本不就能做吗？为什么非要上 Lean 4？**

普通 Python 脚本本质上只能做“有限样例测试”：哪怕跑完一万组工资、股权或投票数额，依然可能漏掉藏在某个极端临界值里的断崖。Lean 4 是数学定理证明器，能提供普通脚本做不到的三项硬保障：

- **对无穷输入做全称证明**：不仅能找出具体反例，更能严格证明一条修法补丁对**任意**合法工资、工龄、持股比例或表决人数都彻底消除倒挂，也能直接证明纯整数比例下的逻辑无解性（例如《选举法》第 31 条等差额候选人离散比例边界）。
- **编译期静态引用闭合**：全库数千条跨法、跨司法解释的引用关系在编译期即获内核证明，不存在漏跑某个测试分支导致失效引用蒙混过关。
- **在类型系统中锁死规范效力层级**：将具有法律拘束力的全国性法律、行政法规、司法解释与不具拘束力的学理观点在类型层面严格分开，从结构上杜绝下位规则或无权解释静默覆盖上位法。

**Q9：法律实务很大程度上靠人的执行、证据采信与法官裁量，把成文法形式化到底有什么现实价值？**

成文法形式化从不替代法官的自由裁量、律师的庭审博弈或现实执行，它补上的是现代法治与法律科技长期缺失的另一块基石——一个**零幻觉的确定性规则内核**。在日常办案、合规审查和法律 AI 问答中，纯概率生成的大模型经常出现同一问题两次回答自相矛盾、算错补偿或税费、漏掉关键但书要件甚至凭空编造法条的问题。把刚性法律条文沉淀为经数学证明器逐条核验的规则内核后，律师、立法者和法律 AI 在核查请求权基础、诉讼时效、清偿顺位与金额公式时，就能获得“算必无误、引必有据”的可靠支撑。从更长远的研究视野看，围绕证明责任分配、证据规则与事实不确定性的形式化认识论（formal epistemology），也是计算法学值得持续探索的前沿方向。

---

## 七、贡献者、版权协议与免责声明

本项目由开源社区平等共建，衷心感谢每一位参与形式化建模、法学复核、问题反馈与法规清单核对的贡献者（以下按 GitHub 用户名顺序自动同步，完整动态名单见 [GitHub Contributors](https://github.com/lean-cn-law/lean-cn-law/graphs/contributors)）：

<!-- contributors:start -->
<table>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/alan-yahya">
        <img src="https://avatars.githubusercontent.com/u/67372285?v=4&amp;s=96" width="64" height="64" alt="alan-yahya" /><br />
        <sub><b>@alan-yahya</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/alexfanzong">
        <img src="https://avatars.githubusercontent.com/u/252719942?v=4&amp;s=96" width="64" height="64" alt="alexfanzong" /><br />
        <sub><b>@alexfanzong</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/asecond001">
        <img src="https://avatars.githubusercontent.com/u/45568874?v=4&amp;s=96" width="64" height="64" alt="asecond001" /><br />
        <sub><b>@asecond001</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/Athanasy-uni">
        <img src="https://avatars.githubusercontent.com/u/72398914?v=4&amp;s=96" width="64" height="64" alt="Athanasy-uni" /><br />
        <sub><b>@Athanasy-uni</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/ChenfaZheng">
        <img src="https://avatars.githubusercontent.com/u/80394200?v=4&amp;s=96" width="64" height="64" alt="ChenfaZheng" /><br />
        <sub><b>@ChenfaZheng</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/congwen-dotcom">
        <img src="https://avatars.githubusercontent.com/u/319395646?v=4&amp;s=96" width="64" height="64" alt="congwen-dotcom" /><br />
        <sub><b>@congwen-dotcom</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/crazywoola">
        <img src="https://avatars.githubusercontent.com/u/100913391?v=4&amp;s=96" width="64" height="64" alt="crazywoola" /><br />
        <sub><b>@crazywoola</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/GarrisonDivision">
        <img src="https://avatars.githubusercontent.com/u/143795476?v=4&amp;s=96" width="64" height="64" alt="GarrisonDivision" /><br />
        <sub><b>@GarrisonDivision</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/HDH666">
        <img src="https://avatars.githubusercontent.com/u/64251988?v=4&amp;s=96" width="64" height="64" alt="HDH666" /><br />
        <sub><b>@HDH666</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/jiashenggu">
        <img src="https://avatars.githubusercontent.com/u/32376856?v=4&amp;s=96" width="64" height="64" alt="jiashenggu" /><br />
        <sub><b>@jiashenggu</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/King-ty">
        <img src="https://avatars.githubusercontent.com/u/56447783?v=4&amp;s=96" width="64" height="64" alt="King-ty" /><br />
        <sub><b>@King-ty</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/laazy">
        <img src="https://avatars.githubusercontent.com/u/27678339?v=4&amp;s=96" width="64" height="64" alt="laazy" /><br />
        <sub><b>@laazy</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/LaugHan">
        <img src="https://avatars.githubusercontent.com/u/41116918?v=4&amp;s=96" width="64" height="64" alt="LaugHan" /><br />
        <sub><b>@LaugHan</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/LianghongMo">
        <img src="https://avatars.githubusercontent.com/u/119024240?v=4&amp;s=96" width="64" height="64" alt="LianghongMo" /><br />
        <sub><b>@LianghongMo</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/Luminous50">
        <img src="https://avatars.githubusercontent.com/u/367756206?v=4&amp;s=96" width="64" height="64" alt="Luminous50" /><br />
        <sub><b>@Luminous50</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/maix00">
        <img src="https://avatars.githubusercontent.com/u/59402841?v=4&amp;s=96" width="64" height="64" alt="maix00" /><br />
        <sub><b>@maix00</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/mengmengjiang1999">
        <img src="https://avatars.githubusercontent.com/u/37472162?v=4&amp;s=96" width="64" height="64" alt="mengmengjiang1999" /><br />
        <sub><b>@mengmengjiang1999</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/messyqokee">
        <img src="https://avatars.githubusercontent.com/u/59786486?v=4&amp;s=96" width="64" height="64" alt="messyqokee" /><br />
        <sub><b>@messyqokee</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/Nimm0ny">
        <img src="https://avatars.githubusercontent.com/u/256015767?v=4&amp;s=96" width="64" height="64" alt="Nimm0ny" /><br />
        <sub><b>@Nimm0ny</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/Penryn-wu">
        <img src="https://avatars.githubusercontent.com/u/317384188?v=4&amp;s=96" width="64" height="64" alt="Penryn-wu" /><br />
        <sub><b>@Penryn-wu</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/picasso250">
        <img src="https://avatars.githubusercontent.com/u/1884104?v=4&amp;s=96" width="64" height="64" alt="picasso250" /><br />
        <sub><b>@picasso250</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/RichardHuang0001">
        <img src="https://avatars.githubusercontent.com/u/92980576?v=4&amp;s=96" width="64" height="64" alt="RichardHuang0001" /><br />
        <sub><b>@RichardHuang0001</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/ripple-zhu">
        <img src="https://avatars.githubusercontent.com/u/367739163?v=4&amp;s=96" width="64" height="64" alt="ripple-zhu" /><br />
        <sub><b>@ripple-zhu</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/scruple2026">
        <img src="https://avatars.githubusercontent.com/u/281195729?v=4&amp;s=96" width="64" height="64" alt="scruple2026" /><br />
        <sub><b>@scruple2026</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/Sierror0908">
        <img src="https://avatars.githubusercontent.com/u/168181687?v=4&amp;s=96" width="64" height="64" alt="Sierror0908" /><br />
        <sub><b>@Sierror0908</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/taohuang1998th-droid">
        <img src="https://avatars.githubusercontent.com/u/269095561?v=4&amp;s=96" width="64" height="64" alt="taohuang1998th-droid" /><br />
        <sub><b>@taohuang1998th-droid</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/tongkeliu">
        <img src="https://avatars.githubusercontent.com/u/119164437?v=4&amp;s=96" width="64" height="64" alt="tongkeliu" /><br />
        <sub><b>@tongkeliu</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/Trut2110">
        <img src="https://avatars.githubusercontent.com/u/178450668?v=4&amp;s=96" width="64" height="64" alt="Trut2110" /><br />
        <sub><b>@Trut2110</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/w1ndz321">
        <img src="https://avatars.githubusercontent.com/u/106135010?v=4&amp;s=96" width="64" height="64" alt="w1ndz321" /><br />
        <sub><b>@w1ndz321</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/weartem13">
        <img src="https://avatars.githubusercontent.com/u/146886523?v=4&amp;s=96" width="64" height="64" alt="weartem13" /><br />
        <sub><b>@weartem13</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/WenjieChenfromChina">
        <img src="https://avatars.githubusercontent.com/u/159882841?v=4&amp;s=96" width="64" height="64" alt="WenjieChenfromChina" /><br />
        <sub><b>@WenjieChenfromChina</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/xueli142">
        <img src="https://avatars.githubusercontent.com/u/186011366?v=4&amp;s=96" width="64" height="64" alt="xueli142" /><br />
        <sub><b>@xueli142</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/YinkaiYu">
        <img src="https://avatars.githubusercontent.com/u/104674783?v=4&amp;s=96" width="64" height="64" alt="YinkaiYu" /><br />
        <sub><b>@YinkaiYu</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/zaenzhang">
        <img src="https://avatars.githubusercontent.com/u/23573175?v=4&amp;s=96" width="64" height="64" alt="zaenzhang" /><br />
        <sub><b>@zaenzhang</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/Zhen1999">
        <img src="https://avatars.githubusercontent.com/u/64884652?v=4&amp;s=96" width="64" height="64" alt="Zhen1999" /><br />
        <sub><b>@Zhen1999</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/zhoukirk">
        <img src="https://avatars.githubusercontent.com/u/197412012?v=4&amp;s=96" width="64" height="64" alt="zhoukirk" /><br />
        <sub><b>@zhoukirk</b></sub>
      </a>
    </td>
  </tr>
</table>
<!-- contributors:end -->

- **开源协议**：本项目代码、验证模型与研究文档采用 **Apache License 2.0**（详见 [`LICENSE`](LICENSE)）；`corpus/` 目录内收录的中国法律法规与司法解释原文依据《中华人民共和国著作权法》第五条第（一）项属于公有领域文件（详见 [`NOTICE`](NOTICE)）。
- **免责声明**：本项目全部内容仅用于立法技术研究、法学教育交流与公共讨论，**不构成任何具体案件、劳动争议、遗产分配或税务申报的正式法律意见、律师建议、税务筹划方案或司法裁判依据**。现实个案请结合全部证据材料、最新有效规定与专业律师、税务师意见处理。

## 八、Star History

[![GitHub Star 数量随时间的变化](https://api.star-history.com/svg?repos=lean-cn-law/lean-cn-law&type=Date)](https://www.star-history.com/#lean-cn-law/lean-cn-law&Date)
