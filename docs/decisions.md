# 项目决策记录 · Project Decisions

本文件沉淀由**人类维护者**正式拍板、对后续架构、审查流程、公开定性或外部兼容性具有约束力的关键决定。每条记录写明**日期、决定内容、核心理由、适用范围与讨论出处**；后续新决定取代旧决定时互相链接。尚未拍板的方案继续留在对应 Issue 或 PR 中讨论。

This log records confirmed choices made by **human maintainers** that shape architecture, review workflow, public classifications, or external compatibility. Each entry states the **date, decision, rationale, scope, and source discussion**; superseding decisions link back to prior entries. Open proposals remain in their respective Issues or PRs.

---

## 2026-12-11 · 社区组织与项目官网 / Community organization and project website

项目发起人决定将仓库迁入同名 GitHub 组织，使公众可以用社区名称找到项目并参与维护。法律语料、Lean 模型与站点源文件由[项目仓库](https://github.com/lean-cn-law/lean-cn-law)共同维护，[组织官网](https://lean-cn-law.github.io/)以根地址发布双语内容。

The project founder transferred the repository to the GitHub organization of the same name so contributors can find and maintain the project under a shared identity. The [project repository](https://github.com/lean-cn-law/lean-cn-law) holds the legal corpus, Lean models and website sources. The [organization website](https://lean-cn-law.github.io/) publishes both language editions.

## 2026-12-11 · 单审三维独立审查与人类维护者决策机制 / Single-Reviewer 3D Audit & Human Maintainer Decisions

- **决定（ZH）**：将实质性 PR 的对抗性审查由“三路独立子智能体并行”调整为**一名独立只读审查者（或单个独立子智能体）同步覆盖法定原文忠实度、形式化与工程严谨性、立法技术与双语表达三个维度**，迭代整改至 `VERDICT: CONVERGED` 后合入；同时明确凡涉及项目方向、公开发现定性、稳定接口/生态兼容及发版投稿的重大取舍，必须向人类维护者提问并在此沉淀理由。
- **Decision (EN)**: Streamline substantive PR audits from three separate parallel reviewers to **one independent read-only reviewer (or single subagent) covering all three dimensions**—statutory fidelity, formalization & engineering rigor, and legislative technique & bilingual communication—iterating to `VERDICT: CONVERGED`; escalate project-scope, public-classification, interface/ecosystem-compatibility, and release/publication choices to human maintainers and log confirmed rationale here.
- **理由 / Rationale**：显著加快高并发社区 PR 的合入节奏并降低协作开销，同时保持全量核验与三个维度的完整审查覆盖；将人类维护者的方向性判断持久化，方便跨会话与多协作者保持一致。
- **适用范围 / Scope**：自 PR #35 合入起生效，具体执行细则见 [`docs/maintainer-playbook.md`](maintainer-playbook.md)（[English](en/maintainer-playbook.md)）；既有历史审计日志保持原貌。

## 2026-12-11 · 部门规章分步收录与核验 / Departmental rules in two steps

部门规章的权威正文、条号和内部引用可以在独立 PR 中收录并核验，让其他贡献者能立即复用同一版本的语料。合入后在状态页标为“已收录，结构已核验”，列出下一项待证明的实质规则，尽快衔接后续建模。实质规则的定理通过公理审计后，再标明相应条款已完成语义核验。首个适用案例是《受益所有人信息管理办法》。[语料 PR #30](https://github.com/lean-cn-law/lean-cn-law/pull/30) · [当前任务](STATUS.md)

A standalone PR may add a departmental rule’s official text and verify its article numbers and internal references so other contributors can reuse the same edition. Once merged, record “text included, structure verified” on the status page and identify the next substantive rule for prompt formalization. Mark the corresponding provision as semantically verified once its theorems pass the axiom audit. The first application is the *Measures for the Administration of Beneficial Ownership Information*. [Corpus PR #30](https://github.com/lean-cn-law/lean-cn-law/pull/30) · [Current work](en/STATUS.md)

## 2026-12-11 · 疑似缺陷的法学复核与勘误 / Reviewing and correcting candidate findings

模型给出反例时，记录它依赖的法条版本、解释和事实前提。法学读者提出异议后，对照其引用的司法解释、案例及适用范围复核。若反例来自编码或前提偏差，修正模型并重新验证；若证明成立但不足以支持原先的法学定性，保留证明，在当前报告说明争议，将该项移出已确认缺陷的统计。勘误应说明原判断、复核依据和改动，链接已发表的历史版本。[法学复核 #27](https://github.com/lean-cn-law/lean-cn-law/issues/27) · [同时死亡推定 #19](https://github.com/lean-cn-law/lean-cn-law/issues/19)

For each counterexample, state the edition, interpretation and factual assumptions it depends on. Evaluate reviewers’ objections against the cited judicial interpretations and cases within their scope. Correct and rerun a model when its encoding or assumptions caused the result. When a proof holds but does not establish the claimed legal defect, retain the proof, explain the dispute in the current report and exclude the item from confirmed-defect totals. Link the published version and explain the original conclusion, the evidence and the correction. [Doctrinal review #27](https://github.com/lean-cn-law/lean-cn-law/issues/27) · [Simultaneous death #19](https://github.com/lean-cn-law/lean-cn-law/issues/19)

## 2026-12-11 · 第三阶段四层批量流水线与案例反演校准 / Stage III Four-Layer Batch Pipeline & Case-Law Calibration

- **决定（ZH）**：第二阶段完成后，第三阶段不再沿用“逐部手工抓取并从零手写模型”的推进方式，而是借鉴 `lexifina/lean-us-law` 与 `lexifina/china-law` 架构，升级为**四层自动化批量编译 + 漏斗式精证流水线（M3.1–M3.5）**：第 0 层批量直连 `china-law` 语料与官方目录；第 1 层零大模型确定性编译骨架、全网互引、法定定义与位阶时间窗；第 2 层通过 LLM 批量抽取类型化 `Norm` IR 并执行“路径存在 + 逐字引文匹配 + 引用有效”三道 Fail-Closed 门禁，接入逻辑筛查器与 Z3 批量搜索产出候选队列；第 3 层开展漏斗式深度精证，并引入司法解释、指导性案例、人民法院案例库与公开脱敏裁判文书做双向校准（反向纠偏过严建模、实证核查“同案不同判”，严禁用于自动化给个案判决打分）。
- **Decision (EN)**: Following completion of Stage II, Stage III transitions from manual statute-by-statute formalization to a `lean-us-law`/`china-law`-inspired **four-layer automated batch compilation and funnel-verification pipeline (M3.1–M3.5)**: Layer 0 batch corpus mirroring; Layer 1 zero-LLM deterministic skeletons, citation graphs, definition extractors, and temporal/hierarchy checks; Layer 2 batch LLM reading into typed `Norm` IR guarded by three fail-closed anti-hallucination gates (valid path, verbatim quote match, indexed citation) plus logic screening and batch Z3 search; and Layer 3 funnel-style deep proofs calibrated against judicial interpretations, SPC Guiding Cases, the People's Court Case Library, and publicly available anonymized judgments (strictly for model calibration and documenting judicial splits, never for auto-grading individual judgments).
- **理由 / Rationale**：中国现行全国性法律、行政法规与两高司法解释体量达数千件，必须以自动化批量编译扩大全网体检视野，同时以内核防幻觉门禁与漏斗式法学/案例校准守住学术诚实与证明严谨度。
- **适用范围 / Scope**：自 [PR #139](https://github.com/lean-cn-law/lean-cn-law/pull/139) 合入起指导第三阶段全部研发与审查，具体里程碑见 [`docs/ROADMAP.md`](ROADMAP.md)（[English](en/ROADMAP.md)），开发与审查要求同步落实于 [`docs/developer-guide.md`](developer-guide.md) 与 [`docs/maintainer-playbook.md`](maintainer-playbook.md)。

## 2026-12-11 · 公司法失权减资复核勘误、多解释语义内核与首页逻辑示范更新 / Company Law Forfeiture Review, Multi-Interpretation Kernel & Flagship Logical Example

- **决定（ZH）**：
  1. 采纳 [法学复核 #160](https://github.com/lean-cn-law/lean-cn-law/issues/160) 与 [多解释架构建议 #169](https://github.com/lean-cn-law/lean-cn-law/issues/169) 的专业意见：针对《公司法》第 52 条第 2 款与第 66 条第 3 款失权减资表决分母问题（登记编号 `98879a7ec5f6`），鉴于国家市场监督管理总局国市监注发〔2026〕5号附件 2《经营主体登记提交材料规范（2026年版）》第 9 页第 3 项（7）③已明确自 2026 年 5 月 1 日起扣除失权股权、以剩余有效表决权计三分之二（章程另有规定的从其规定），保留原有未扣减分母条件定理作对照，将该登记项移入 `underReview`（移出已确认空白统计，第 52 条第 2 款补缴分母与按分尾差问题留待后续复核）。
  2. 在通用内核新增 `CnLaw/Kernel/Interpretation.lean` 多解释语义层，并在审查手册强制要求**跨规范联核须覆盖行政规范性文件与登记提交材料规范**，避免仅凭单一字面分支反例宣称无条件法定漏洞。
  3. 将中英文 `README` 首页主打示范案例更换为更具逻辑说服力且已获 2026 年 8 月《企业破产法（修订草案二次审议稿）》第 81 条呼应的**《企业破产法》第 59 条第 3 款与第 64 条第 1 款表决分子/分母逻辑错位**。
- **Decision (EN)**:
  1. Accept the doctrinal review in [Issue #160](https://github.com/lean-cn-law/lean-cn-law/issues/160) and [Issue #169](https://github.com/lean-cn-law/lean-cn-law/issues/169) regarding *Company Law* Arts. 52(2) and 66(3) (`98879a7ec5f6`): given SAMR Notice GuoshijianzhuFa [2026] No. 5 Annex 2 (p. 9, item 3(7)③, effective 1 May 2026), which excludes forfeited equity and computes the two-thirds threshold over remaining voting rights unless the articles provide otherwise, retain the unadjusted-denominator theorem as a conditional contrast and move `98879a7ec5f6` to `underReview` (removed from confirmed totals; Art. 52(2) pro-rata backfill rounding remains open for follow-up review).
  2. Introduce the generic multi-interpretation kernel `CnLaw/Kernel/Interpretation.lean` and require cross-norm checks in the maintainer playbook to cover administrative normative documents and registration specifications in addition to judicial interpretations, preventing single-branch literal counterexamples from being reported as unconditional statutory defects.
  3. Replace the bilingual `README` flagship example with the logical numerator/denominator mismatch in *Enterprise Bankruptcy Law* Arts. 59(3) and 64(1), corroborated by Article 81 of the August 2026 second-reading revision draft.
- **理由 / Rationale**：落实“漏斗式把关”与学术诚实铁律，把社区专业法学反馈沉淀为可复用的内核防线与审查标准。
- **适用范围 / Scope**：适用于全库缺陷登记、审查手册与后续第三阶段语义建模；第一期归档报告保持原貌。

## 2026-12-11 · 第二期报告封存归档（`v0.2.0`）、第三阶段优先事项与社区协作 / Freezing Phase-2 Archive (`v0.2.0`), Stage III Priorities & Community Collaboration

- **决定（ZH）**：
  1. 本轮第二期法学勘误落地后，正式封存 `site/research/phase-2.html`（及英文版）并标记 `v0.2.0`，后续第三阶段新增内容统一写入 `<!-- phase:v0.3 -->` 分区与第三期报告页，不再修改一、二期归档。
  2. 第三阶段坚持“基建防线优先 + 社区赛道并行”，重点公开招募 **M3.1 `lexifina/china-law` 批量导入适配器与大规模分片构建**认领；全部接纳并优先推进 `#136`（条文路径与条款效力）、`#137`（历史版本与沿革完整性）、`#138`（组织法、机构沿革与地域时态权限）与 `#169`（多解释语义建模）四项架构基础任务；同意 [PR #141](https://github.com/lean-cn-law/lean-cn-law/pull/141) 在 CI 中自动生成过期产物补丁的只读设计方向（经完整代码审阅后放行 CI 并合入）。
  3. 开放社区交流群并纳入 README 与官网入口，诚邀法学专业人士、实务工作者与开源维护者加入共建。
- **Decision (EN)**:
  1. Following this Phase-2 doctrinal errata update, freeze `site/research/phase-2.html` (ZH/EN) at tag `v0.2.0`; place all subsequent Stage III increments under `<!-- phase:v0.3 -->` and a Stage III report page without altering Phase-1 or Phase-2 archives.
  2. Run Stage III on dual tracks with infrastructure prioritized, actively calling for claims on **M3.1 batch `lexifina/china-law` ingestion and sharded Lake builds**; accept and prioritize all four architectural follow-ups (`#136`, `#137`, `#138`, `#169`); approve the read-only CI artifact-patch design of [PR #141](https://github.com/lean-cn-law/lean-cn-law/pull/141) pending full diff review and CI verification.
  3. Publish the community discussion group in `README` and the portal to welcome legal specialists and open-source maintainers.
- **理由 / Rationale**：明确归档边界以消除高频并行 PR 的冲突摩擦，夯实第三阶段长期演进所需的统一内核与协作入口。
- **适用范围 / Scope**：适用于 `v0.2.0` 归档切分、第三阶段全部 PR/Issue 分流与社区共建。

## 2026-12-11 · 无固定期限劳动合同续订勘误 / Open-ended labor contract renewal correction

- **决定**：余荫铠确认，按最高法 2025 年解释与配套案例结构性修正续订模型。旧口径的数学对照保留，现行适用场景改用按日期和适用范围选择的规则。旧口径分歧移出当前已确认缺陷统计，未决边界保留供复核。
- **Decision**: Yinkai Yu confirmed the renewal model should follow the SPC's 2025 interpretation and supporting case. The historical comparison is retained, and current cases use the rule within its verified date and scope. The historical split is removed from the current confirmed findings count. Unresolved boundaries remain open for review.
- **理由 / Rationale**：两种假设在模型中得出不同结果，证明的是两种假设的差别。现行结论须结合生效的解释和个案条件。 / A divergence between model assumptions establishes how those assumptions differ. The current conclusion depends on the applicable interpretation and the case facts.
- **出处 / Source**：[Penryn-wu 的法学复核 #239](https://github.com/lean-cn-law/lean-cn-law/issues/239) · [最高法《劳动争议司法解释（二）》](https://www.court.gov.cn/fabu/xiangqing/472691.html)

## 2026-12-11 · 全国基础与部门规章、地方规则试点并行 / National coverage and parallel departmental and local pilots

- **决定**：余荫铠确认继续优先推进 M3.1 的全国法律目录对账、批量导入和分片构建，同时以 M3.5 并行核验部门规章和地方规则。首批可使用 #223、#230 的现有线索。
- **Decision**: Yinkai Yu confirmed that M3.1 retains priority for the national catalogue, batch importer and sharded builds. M3.5 will run parallel departmental and local pilots, starting from the existing leads in #223 and #230.
- **理由 / Rationale**：按明确的地域、版本与授权范围比较同一事实，可检验两级规则衔接，也可在全国基础建成前积累能复用的法学复核案例。 / Comparing identical facts across documented territorial and temporal scopes tests how levels of regulation fit together and gives contributors reusable legal review cases.
- **出处 / Source**：[Penryn-wu 的专题建议 #239](https://github.com/lean-cn-law/lean-cn-law/issues/239) · [第三阶段路线图](ROADMAP.md)

## 2026-12-11 · 破产普通欠薪算例转入法学复核 / Ordinary bankruptcy wage arrears moved to doctrinal review

- **决定**：余荫铠确认将 `5a5903d5a125` 转为待法学复核，保留算例、证明与历史归档，待真实案件或权威解释支持后再定性。
- **Decision**: Yinkai Yu confirmed that `5a5903d5a125` should be marked under review. The example, proof and published archives remain available. Classification awaits case evidence or authoritative guidance.
- **理由 / Rationale**：第 24 条的规定覆盖返还工资性收入形成的特定债权，普通欠薪的字面替换证明没有确定实际债权如何核定。 / Article 24 addresses a specific claim arising from returned wage income. The literal-substitution proof does not establish how ordinary arrears would be recognized.
- **出处 / Source**：[Penryn-wu 的法学复核 #239](https://github.com/lean-cn-law/lean-cn-law/issues/239) · [最高法规定（二）第 24 条](https://www.court.gov.cn/fabu/xiangqing/282631.html)

## 2026-12-12 · 证据三层分层、版权红线与原语编码约定 / Three-Tier Evidence Hierarchy, Copyright Firewall & Bilingual Norm Encoding

- **决定（ZH）**：
  1. **证据三层分层**：核心验证层严格锚定具有法律拘束力的官方成文规范（宪法、法律、行政法规、司法解释、部门规章与地方性法规）；最高法/最高检指导性案例与人民法院案例库案例作为**垂直实务佐证与建模校准依据**（不视作制定法或平行冲突判据）；商业出版专著（如《理解与适用》系列）、教科书与法答网问答属**无权解释/学理参考**，仅限研究者本地线下核查，严禁上传公开仓库（由 `.gitignore` 强制隔离 `local_refs/`）。
  2. **标识符与语义原语约定**：Lean 模块名、函数名与结构键统一采用 ASCII 英文以保持跨平台与国际互操作；批量 `Norm` IR 中的实质规则字段（主体、行为、条件、例外与引文）100% 保留原始中文，不做强行意译（与 `lexifina/lean-romania-law` 一致）。
  3. **核心内核与衍生应用分离**：主仓库 `lean-cn-law/lean-cn-law` 聚焦成文法形式化验证内核、大规模漏洞筛查与立法研究；面向律所或大众的 Skill、MCP 与文书工具等产品化探索一律以独立衍生仓库孵化，不改变核心仓库的非商业研究定位。
- **Decision (EN)**:
  1. **Three-tier evidence hierarchy**: Core formal models anchor strictly to binding statutory/regulatory texts and official judicial interpretations; SPC/SPP Guiding Cases and Case Library entries serve strictly as vertical calibration evidence (not parallel statutory sources); commercial treatises and non-binding Q&As are excluded from public Git (`local_refs/` gitignored) and used only for offline doctrinal context.
  2. **Encoding convention**: Keep Lean module/symbol identifiers and schema keys in ASCII English for portability while preserving 100% verbatim Chinese prose in substantive `Norm` IR fields (`who`, `what`, `cond`, `exc`, `quote`), matching `lexifina/lean-romania-law`.
  3. **Core kernel vs. derivative tools**: Keep `lean-cn-law/lean-cn-law` strictly focused on statutory verification and legislative research; incubate lawyer-facing skills, MCP servers, or drafting tools in separate repositories.
- **出处 / Source**：2026-12-11 社区群与核心维护团队共识 · [PR #318 (`InterpretiveAuthority`)](https://github.com/lean-cn-law/lean-cn-law/pull/318) · [GOVERNANCE.md](../GOVERNANCE.md)

## 2026-12-12 · 法学/工程移交边界、公众报告极简审美与内部技术报告定位 / Reviewer Discipline, Editorial Aesthetic & Internal Tech Reports

- **决定（ZH）**：
  1. **按专业背景精准分工**：涉及实质法学口径裁断的疑难 PR 与漏洞复核，统一移交具备法学专业背景的维护者与法学专家（如 `@Penryn-wu`、`@taohuang1998th-droid` 及各部门法专家），不向物理/工程背景的维护者（如 `@LianghongMo` 等）派发法学裁断任务；纯软件工程与条文清晰、经官方司法解释佐证且通过独立审查的 PR 由工程维护者直接加速合入。
  2. **公众报告与网站极简书卷规范**：公众报告与在线站点严格保持简约、克制、优雅的书卷风格——禁止堆砌 AIGC 大字宣传卡片、禁止把图标题画进图片内部、禁止在图片和正文里塞入密密麻麻的小字说明书；写作零内部代码黑话，假设读者仅阅读单篇报告即可完整理解前因后果，以自信克制的语言展示铁板钉钉的实证成果，剔除多余的防御性免责话术。
  3. **暂撤不成熟学术论文初稿**：移除仓促撰写的 `paper/` 初稿，将 310 部全国性法律静态体检、立法史回测与全量多模型扫雷沉淀为清晰的内部技术报告（`reports/`），待全量 300 部扫描与专家法学复核充分扎实后再另行独立起草公开学术论文。
- **Decision (EN)**:
  1. **Domain-matched review routing**: Route doctrinal legal adjudication exclusively to legally trained maintainers and scholars (e.g., `@Penryn-wu`, `@taohuang1998th-droid`), never to physics/engineering maintainers; allow engineering maintainers to merge clean infrastructure and unambiguous, officially corroborated PRs after independent review.
  2. **Minimalist editorial & chart standard**: Public reports and `site/` follow restrained book-like editorial typography—no AIGC stat-card clutter, no titles baked inside chart SVGs, no dense fine-print captions inside figures or prose, zero internal code jargon, self-contained narrative context, and confident direct prose free of redundant defensive disclaimers.
  3. **Defer academic manuscript**: Remove premature `paper/` draft and retain Stage III empirical benchmarks strictly as internal technical reports under `reports/` until full-scale semantic auditing and expert legal review mature.
- **出处 / Source**：2026-12-12 维护者复盘决策 · [`docs/maintainer-playbook.md`](maintainer-playbook.md)

## 2026-12-12 · 四维纵深路线、全类型漏洞并重与面向公众的 README 定位 / Four-Pillar Depth Roadmap, Balanced Defect Focus & Public-Facing README

- **决定（ZH）**：
  1. **四维纵深体系正式写入路线图**：在完成全部 300 部现行全国性法律静态体检与多模型语义扫雷的同时，将**① 两高司法解释深度形式化与主法挂载**、**② 指导性案例/人民法院案例库/公开裁判文书的判例回放与反演校准闭环**、以及**③ 部门规章与地方性法规“专题牵引 + 同题跨省对照 + 上位法合法性体检”轨道**全面纳入第三阶段核心演进路线。
  2. **全类型漏洞一视同仁**：无论是纯逻辑矛盾、跨法条号错位、定义真空、程序死锁，还是算术断崖、罚则轻重倒挂与临界门槛落空，只要是经原文逐字核验与深度复核确认的高价值问题，一律同等重视、推进 Lean 4 证明并纳入专家复核与修法建议队列。
  3. **面向广泛读者的 README 三维度进度表**：`README.md` / `README_EN.md` 面向最广泛的外部读者，移除 `STATUS.md`、`docs/README.md` 等维护者内部索引入口，改为在顶部直观呈现三项公众进度条——**全国法律体系全网体检覆盖度**、**核心法规深度 Lean 4 建模覆盖度**与**漏洞发现及法学复核进度**。
- **Decision (EN)**:
  1. **Four-pillar depth roadmap**: Alongside full-corpus national statute static and semantic scanning, formally elevate (1) deep formalization and main-statute linkage of SPC/SPP judicial interpretations, (2) a systematic Guiding Case / Case Library / judgment replay calibration loop, and (3) a thematic, cross-province comparative track for departmental rules and local regulations auditing compatibility with superior law.
  2. **Equal rigor across all defect classes**: Treat all confirmed high-value defects equally—whether pure logical contradictions, shifted cross-statute citations, definitional vacuums, procedural deadlocks, or arithmetic cliffs and penalty inversions—advancing every verified case into Lean 4 proofs and expert review queues.
  3. **Public-facing README with a three-row progress table**: Keep `README.md` / `README_EN.md` tailored to general external readers without cluttering the opening with maintainer-only links (`STATUS.md`, `docs/README.md`), featuring three clear visual progress indicators for national statutory audit coverage, deep Lean 4 formalization coverage, and defect discovery/legal review progress.
- **出处 / Source**：2026-12-12 维护者路线图决策 · [`AGENTS.md`](../AGENTS.md) · [`docs/ROADMAP.md`](ROADMAP.md)

## 2026-12-12 · 国家 300 部法律独立 Lake 库（`CnLawNational`）与并行 CI 隔离架构 / Standalone `CnLawNational` Lake Library & Parallel CI Isolation

- **决定（ZH）**：
  1. **分层隔离、互不拖慢**：将覆盖全部 300 部现行全国性法律的 Layer-1 结构骨架（`CnLawNational/S/`，376 文件含根模块与公理审计、23,258 条/正文单元、37,894 款、1,235 条定理）与 Layer-2 霍菲尔德 `Norm` IR 批量编译库（`CnLawNational/N/`，542 文件、23,145/23,257 条 = 99.52%、48,329 条原文逐字校验规范、922 条定理）置于独立 Lake 库 `CnLawNational`（不纳入默认 `defaultTargets`，且不污染日常精证目录 `CnLaw/`），通过独立并行 CI 作业 `verify-national` 强制执行纯内核构建与全量原生公理审计（`2,157` 条公开定理，零 `sorry`、零自定义公理），确保日常 Layer-3 社区 PR 的 `verify` 耗时维持在 ~1.5 分钟左右。
  2. **单一数据源自动同步四维公开进度（扩展前项三维度进度表）**：在前项“README 三维度进度表”基础上，`scripts/sync_registry.py` 同步读取 `reports/national_300_skeleton_index.json`、`reports/national_300_norm_coverage.json` 与 `CnLawNational/AxiomAudit.lean`，在 `README.md`、`README_EN.md`、`site/{,en/}index.html` 与 `docs/{,en/}STATUS.md` 自动呈现“全国法律体系全网体检（100%）—全量法条规范结构化编译（99.5%）—核心法规深度 Lean 4 建模—漏洞发现与法学复核”四维直观进度条。
- **Decision (EN)**:
  1. **Layered build isolation**: Host the full 300-statute Layer-1 structural skeleton (`CnLawNational/S/`, 376 files incl. root & audit, 23,258 articles/bodies, 37,894 paragraphs, 1,235 theorems) and Layer-2 Hohfeldian `Norm` IR library (`CnLawNational/N/`, 542 files, 23,145/23,257 articles = 99.52%, 48,329 verbatim-checked norms, 922 theorems) in a dedicated Lake library `CnLawNational` outside `defaultTargets`, verified by a parallel CI job `verify-national` with native Lean inventory and axiom auditing (`2,157` public theorems, zero `sorry`/custom axioms)—keeping everyday Layer-3 PR `verify` latency around ~1.5 minutes.
  2. **Single-source four-row public progress ledger (extending the prior three-row README table)**: Extend `scripts/sync_registry.py` to ingest `reports/national_300_skeleton_index.json`, `reports/national_300_norm_coverage.json`, and `CnLawNational/AxiomAudit.lean`, keeping `README*.md`, `site/{,en/}index.html`, and `docs/{,en/}STATUS.md` automatically synchronized across all four coverage and review dimensions.
- **出处 / Source**：[PR #465](https://github.com/lean-cn-law/lean-cn-law/pull/465)（Layer-1 骨架）、[PR #487](https://github.com/lean-cn-law/lean-cn-law/pull/487)（Layer-2 `Norm` IR）与 [PR #600](https://github.com/lean-cn-law/lean-cn-law/pull/600) · [`lakefile.toml`](../lakefile.toml) · [`.github/workflows/ci.yml`](../.github/workflows/ci.yml)

## 2026-12-12 · 三层使命评估框架、衍生独立子仓、Layer-2 100% 实质收口与社区协作治理升级 / Three-Tier Mission Metrics, Derivative Sub-Repos, 100% Substantive Layer-2 Closure & Collaboration Governance Overhaul

- **决定（ZH）**：
  1. **三层使命与分层评估标准（采纳 `@alexfanzong` 框架）**：将项目长期战略正式拆分为三个独立评估层级——① **近期核心产出**：法条缺陷排查与立法事前压力测试（以实证缺陷准确率、法学专家复核认可率与计算法学学术发表评估）；② **中期公共底座**：面向法律 AI 的零幻觉确定性规范内核（以法规/司法解释覆盖度、要件拆解准确度与跨法联动完整度评估）；③ **第四阶段衍生生态**：面向律师与公众的实用工具、MCP 与 Skills 统一在 **`lean-cn-law` 组织下独立衍生仓库（如 `lean-cn-law/legal-mcp`）** 孵化，调用主仓形式化内核，确保主仓库 `lean-cn-law/lean-cn-law` 始终保持纯粹与学术级中立。
  2. **Layer-2 霍菲尔德 `Norm` IR 100% 实质收口**：通过 [PR #1503](https://github.com/lean-cn-law/lean-cn-law/pull/1503) 补齐最后 111 条实质条文，覆盖全部 300 部全国性法律中的 **23,256 / 23,257 条（99.996%，四舍五入显示 100.00%；实质非空条文 100.00%**，唯一余项为《刑法》第 199 条第 1 款`（删去）`），累计产出 **48,546 条**原文逐字校验规范与 **6,937 条**数值/罚则目录；同时 `CnLaw/Semantics/Economic/PersonalInformation/AutomatedDecision.lean` 升级为位置无关的 `items` 检索，防止后续 `Norm` 增量引发索引漂移。
  3. **零冲突专题 PR、Apache-2.0 对齐与分层规则集治理升级**：通过 [PR #1520](https://github.com/lean-cn-law/lean-cn-law/pull/1520) 修复 `LICENSE`（Apache-2.0 自动识别，解决 `#490`）、落地全仓热点解耦（专题 PR 仅改自身模块与 `docs/{,en/}mapping/<dept>/` 分片并运行 `--check-topic`，由合入后 `sync-status.yml` 统一刷新全部自动生成文件与平实语言公众进度表）及全形态平等贡献者墙；同步推进 Plan-3 分层分支规则集（核心路径独立审阅）、扩容 8 名分部门 Maintainer（映射至 `.github/CODEOWNERS` 全 8 大部门目录）、启用组织级 **GitHub Projects 认领看板**与 **GitHub Discussions**（禁止新开单条认领 Issue，推行按法/按章合批 PR 粒度与“新老划断 + 温和分流”存量治理，并严格将 `AGENTS.md` / `GOVERNANCE.md` 等永久规范与动态状态解耦）。
- **Decision (EN)**:
  1. **Three-tier mission with separate evaluation metrics (adopting `@alexfanzong`'s framework)**: Formally structure strategy into three independently evaluated tiers—(1) *Near-term flagship output*: statutory defect auditing and legislative pre-flight stress-testing (evaluated by verified defect precision, legal-scholar review acceptance, and computational-law publications); (2) *Mid-term public foundation*: deterministic zero-hallucination rule kernel for Legal AI (evaluated by statutory coverage, element-decomposition accuracy, and cross-statute linkage completeness); and (3) *Stage IV derivative ecosystem*: practical lawyer/public tools, MCP servers, and skills incubated in **separate derivative repositories under the `lean-cn-law` organization (e.g., `lean-cn-law/legal-mcp`)** powered by the core kernel, keeping `lean-cn-law/lean-cn-law` strictly pure and research-grade.
  2. **100% substantive Layer-2 `Norm` IR closure**: [PR #1503](https://github.com/lean-cn-law/lean-cn-law/pull/1503) closed the final 111 substantive articles across all 300 active national laws (**23,256 / 23,257 articles = 99.996%, rounded 100.00%; 100% of substantive non-empty articles**, with Criminal Law Art. 199(1) `(删去)` as the sole deleted entry), totaling **48,546** verbatim-checked norms and **6,937** numeric/penalty rules; `AutomatedDecision.source_locations` switched to position-independent lookup on `items` to eliminate future index drift.
  3. **Zero-conflict topic-PR CI, Apache-2.0 fix & Plan-3 collaboration governance overhaul**: [PR #1520](https://github.com/lean-cn-law/lean-cn-law/pull/1520) restored standard Apache-2.0 detection (`#490`), decoupled global merge-conflict hotspots (`--check-topic`, sharded `docs/{,en/}mapping/<dept>/`, post-merge `sync-status.yml` refresh of registries and plain-language public ledgers), and unified all-form contributor attribution. In parallel, the community adopted Plan-3 tiered GitHub Rulesets, expanded domain Maintainers across all 8 `CnLaw/Semantics/<Dept>/` trees in `.github/CODEOWNERS`, moved task claiming to the Org GitHub Projects board and design debates to GitHub Discussions (ending single-article claim Issues in favor of statute/chapter batch PRs and gentle legacy triage), and enforced strict separation between timeless governance docs and auto-synced live state.
- **理由 / Rationale**：在大规模社区贡献并发增长阶段，用清晰的分层目标防止路线漂移，用零冲突 CI、批量 PR 粒度、看板认领与领域 CODEOWNERS 消除协作摩擦，同时以 3 分钟零代码法学参与入口降低律师与法学院师生的贡献门槛。
- **适用范围 / Scope**：适用于全仓库长期治理、文档体系、GitHub 协作入口及后续全部阶段研发；历史归档报告保持不变。
- **出处 / Source**：[PR #1503](https://github.com/lean-cn-law/lean-cn-law/pull/1503)、[PR #1520](https://github.com/lean-cn-law/lean-cn-law/pull/1520)、[`AGENTS.md`](../AGENTS.md)、[`GOVERNANCE.md`](../GOVERNANCE.md)、[`docs/ROADMAP.md`](ROADMAP.md) 与 [`.github/CODEOWNERS`](../.github/CODEOWNERS)

## 2026-12-13 · 启用独立自定义域名 `lean-cn-law.com` / Custom Domain Migration to `lean-cn-law.com`

- **决定（ZH）**：项目与组织所有者决定启用独立顶级域名 [`https://lean-cn-law.com/`](https://lean-cn-law.com/) 作为社区官网的唯一正式入口（取代并承接 `2026-12-11` 决定中的默认 `lean-cn-law.github.io` 域名）。DNS 托管于阿里云解析（apex `@` 配置 GitHub Pages 官方 IPv4 `A` 与 IPv6 `AAAA` 记录，`www` 配置 `CNAME` 指向 `lean-cn-law.github.io`），由组织官网仓库 [`lean-cn-law/lean-cn-law.github.io`](https://github.com/lean-cn-law/lean-cn-law.github.io) 绑定自定义域名并开启强制 HTTPS；旧 `https://lean-cn-law.github.io/` 与 `https://www.lean-cn-law.com/` 均通过 301 永久重定向至 `https://lean-cn-law.com/`。同步更新 GitHub 组织与仓库主页链接、双语 `README`、站内所有活跃页面及 `scripts/build_site.py` 的 `canonical` 链接；已封存的 `v0.1` 与 `v0.2.0` 历史研究报告归档快照（`site/{,en/}research/phase-{1,2}.html`）严格保持原貌不变。
- **Decision (EN)**: The project and organization owner decided to adopt [`https://lean-cn-law.com/`](https://lean-cn-law.com/) as the canonical domain for the community portal (superseding the default `lean-cn-law.github.io` URL recorded on 2026-12-11). DNS is configured on Alibaba Cloud DNS (official GitHub Pages apex `A`/`AAAA` records plus `www` `CNAME` to `lean-cn-law.github.io`), bound to [`lean-cn-law/lean-cn-law.github.io`](https://github.com/lean-cn-law/lean-cn-law.github.io) with HTTPS enforced; both `https://lean-cn-law.github.io/` and `https://www.lean-cn-law.com/` permanently redirect (301) to `https://lean-cn-law.com/`. GitHub organization/repository homepages, bilingual `README` files, active site pages, and `scripts/build_site.py` canonical URLs are updated accordingly, while frozen `v0.1` / `v0.2.0` research archives (`site/{,en/}research/phase-{1,2}.html`) remain untouched.
- **理由 / Rationale**：独立域名便于法学界、立法实务界与公众记忆、引用和传播，同时通过 301 重定向保证既有外链零失效。
- **适用范围 / Scope**：适用于组织官网发布、GitHub 组织/仓库元数据、双语文档与 `site/` 活跃页面；不影响历史归档快照与代码仓库路径。

## 2026-12-13 · V2 治理全面升级：双桶缺陷账本、反隐藏冲突与术语相对性、CODEOWNERS 防轰炸、官方 Agent Skills 与 RSI 治理、国内兼容开源生态深融 / V2 Governance Overhaul: 2-Bucket Defect Ledger, No-Hiding & Term Relativity, Anti-Flood CODEOWNERS, Official Agent Skills & RSI Governance, and Domestic Ecosystem Integration

- **决定（ZH）**：
  1. **统一双桶缺陷账本（2-Bucket Defect Ledger）**：将核心精证库、M3.2 静态体检、M3.3 双模型语义扫雷与 M3.4 Z3 批量求解的全部缺陷产出统一归口为两个公开桶——**已确认与 Lean 证成缺陷** vs. **机器初筛待复核线索**——消除多套口径重叠与公众困惑；同时在路线图中明确区分**基础形式化与全网体检**（第 0–2 层）与**逐条深度形式化**（第 3 层），并按全国人大最新 **306 部现行有效法律分类（《宪法》1 部 + 八大法律部门 305 部）**对齐八大部门布局及第四阶段衍生子仓方向（含真实合同合法性/条款陷阱核验与诉讼路径推演）。
  2. **反隐藏冲突铁律（The No-Hiding Rule）**：写入 `AGENTS.md` 与审查手册——在对法条作正面形式化建模时，凡发现边界真空、罚则/算术倒挂、表决死锁、跨法冲突或多重合法解释分歧，严禁通过擅自添加法定原文之外的前置条件或弱化结论来“静默绕过冲突”；必须忠实建模（多解释情形使用 `CnLaw/Kernel/Interpretation.lean`）、证成显性反例或分歧定理，并登记入缺陷复核队列。
  3. **法律术语相对性原则（Legal Term Relativity，致谢社区成员余昊迪）**：写入 `AGENTS.md` 与开发者指南——同一中文法律术语（如善意、占有、亲属、重大损失、经营者等）在不同部门法与具体法律中可能外延迥异；除非制定法明文转致，须按具体法律与条款限定作用域，严禁强行共用单一全局类型。
  4. **`CODEOWNERS` 反邮件轰炸收窄与高信噪比自动分流**：移除 `.github/CODEOWNERS` 中的 `*` 全局通配符及日常路径的 Owner 自动审阅通知，仅在核心宪法与治理路径保留 Owner，八大部门子树仅路由至主动认领的部门维护者；同步落地仅用内置 `GITHUB_TOKEN` 的 `.github/workflows/triage-and-label.yml` 与高信噪比标签体系（`dept:*`、`track:*`、`needs-owner-decision`、`needs-legal-review`、`good-first-review`）。
  5. **6 模块官方 Agent Skills 套件、Domain Lead 职责分离与 RSI 递归自进化治理**：发布 `.agents/skills/`（`start`、`legal-review`、`formalize`、`domain-lead`、`pr-review`、`governance-rsi`）及统一三句话提示词入口（吸收 `#1616`、`#1463` 与 `#1685` Projects CLI 实践），坚持社区评审一律平等（不设任何人工头衔等级）、按真实背景自适应语域；明确区分**部门/单法负责人（Domain Lead）**（规划拆解、看板主动派单、月度轮换及编制 1–2 页零代码资深法学顾问书面简报）与**维护者（Maintainer）**（PR 三维独立审查与合入）；确立基于 `scripts/repo_rsi_digest.py` 的周期性 RSI 治理闭环，以结构性根治替代重复人工救火。
  6. **国内形式化法学开源生态兼容深融（MIT / Apache-2.0）**：主动邀请国内优秀中文形式化法学项目作者担任核心维护者共建，并在严格核验上游开源协议（仅限 MIT / Apache-2.0，零复制无协议仓库）的前提下，将高价值非重复成果深度重构进 `lean-cn-law` 纯 Lean 4.36.0 内核，锚定官方逐字语料并在文件头与 `NOTICE` 完整致谢署名。
- **Decision (EN)**:
  1. **Unified 2-Bucket Defect Ledger & 8-Department Roadmap Alignment**: Consolidate all findings across core deep proofs, M3.2 static audits, M3.3 dual-model sweeps, and M3.4 Z3 solvers into two public buckets (*Confirmed & Lean-Proved Defects* vs. *Machine-Screened Candidates Under Review*); name the two formalization layers clearly (*Baseline Formalization & Full-Network Diagnostics* vs. *Article-by-Article Deep Formalization*); align all 8 legal departments with the official 306-statute classification (1 Constitution + 305 across 8 departments); and add real-world contract legality/trap verification and litigation-path deduction to Stage IV derivative sub-repo directions.
  2. **The No-Hiding Rule**: Codify in `AGENTS.md` and the playbook that positive Lean 4 formalization must never hide discovered statutory gaps, cliffs, penalty inversions, deadlocks, or multi-interpretation ambiguities behind unstated artificial preconditions—every conflict must be modeled faithfully (using `CnLaw/Kernel/Interpretation.lean` for competing readings), witnessed by an explicit counterexample/divergence theorem, and registered into the defect review queue.
  3. **Legal Term Relativity (crediting community insight from Yu Haodi / 余昊迪)**: Codify that identical Chinese statutory terms (e.g., 善意, 占有, 亲属, 重大损失) must be scoped to their specific statute/article namespace rather than conflated into one global type unless expressly cross-referenced by law.
  4. **Anti-Flood `CODEOWNERS` Narrowing & High-Signal Auto-Triage**: Remove the `*` wildcard and routine path Owner pings from `.github/CODEOWNERS` so Owners are notified only on constitutional/governance paths while departmental subtrees route to opted-in departmental maintainers; ship fork-safe `.github/workflows/triage-and-label.yml` using built-in `GITHUB_TOKEN` only with standardized `dept:*`, `track:*`, `needs-owner-decision`, `needs-legal-review`, and `good-first-review` labels.
  5. **6-Module Official Agent Skills Suite, Domain Lead Separation & RSI Governance**: Publish `.agents/skills/` (`start`, `legal-review`, `formalize`, `domain-lead`, `pr-review`, `governance-rsi`) with a unified 3-sentence onboarding prompt (absorbing `#1616`, `#1463`, and `#1685` Projects CLI workflows), enforcing equal community review with zero artificial rank tiers and background-adapted register; distinguish **Domain / Statute Leads** (planning, Project #1 dispatching, monthly rotation, and zero-code 1–2 page briefings for senior legal advisors) from **Maintainers** (independent 3-track PR review & merges); and institutionalize periodic RSI governance via `scripts/repo_rsi_digest.py` favoring structural root-cause fixes over manual band-aids.
  6. **Compatible Domestic Formal-Law Open-Source Integration**: Invite leading domestic Chinese formal-law authors as core maintainers and deeply re-engineer compatible MIT/Apache-2.0 modules into `lean-cn-law`'s pure Lean 4.36.0 kernel grounded in verbatim official texts with full attribution in file headers and `NOTICE` (strictly zero copying from unlicensed repos).
- **理由 / Rationale**：在社区高速扩容与多智能体并行阶段，以“宪法红线 + 模块化官方 Skills + 低噪分流 + RSI 自进化”建立可持续增长飞轮，同时把最稀缺的法学专家与 Owner 注意力集中在最高价值判断上。
- **适用范围 / Scope**：适用于全仓治理、`.agents/skills/` 官方技能套件、双语协作文档、缺陷复核队列及后续全部阶段研发；历史一、二期归档报告保持原貌。
- **出处 / Source**：[Discussion #1616](https://github.com/lean-cn-law/lean-cn-law/discussions/1616)、[Discussion #1463](https://github.com/lean-cn-law/lean-cn-law/discussions/1463)、[Issue #1685](https://github.com/lean-cn-law/lean-cn-law/issues/1685)、[`AGENTS.md`](../AGENTS.md) 与 [`.agents/skills/README.md`](../.agents/skills/README.md)

## 2026-12-13 · 深度语义覆盖进度条准入红线（方案 A，防范古德哈特定律） / Headline Semantic Coverage Threshold (Option A — Guarding Against Goodhart's Law)

- **决定（ZH）**：针对 [PR #1755](https://github.com/lean-cn-law/lean-cn-law/pull/1755) 引发的覆盖率口径讨论，项目所有者余荫铠明确采纳**方案 A**：首页与仪表盘的**全国性法律深度语义建模进度条（`data/semantic_coverage/`）仅统计具备实质多要件/完整条文逻辑的深度 Lean 4 模型**，绝不将单句定额罚款模板或薄壳占位文件计入主进度条。批量单条数值或定额罚款校验（如 [PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的 62 部法律定额罚款核验与《水法》第 67 条多解释对照）仍然欢迎作为有价值的**辅助核验子轨**独立归档与运行，待升级为完整条文实质建模后再正式计入主覆盖进度条。
- **Decision (EN)**: On the coverage-metric question raised by [PR #1755](https://github.com/lean-cn-law/lean-cn-law/pull/1755), project owner Yinkai Yu explicitly adopted **Option A**: the headline national-law semantic modeling progress bar (`data/semantic_coverage/`) counts **only substantive multi-clause / full-article Lean 4 models**, and never single-sentence template stubs. Batched single-clause numeric or fixed-fine template checks (such as the 62-statute `FixedFines` suite and dual-reading *Water Law* Art. 67 check in [PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771)) remain welcome as valuable **separate auxiliary checks** under an independent sub-metric until upgraded to full-article substantive formalization.
- **理由 / Rationale**：防止“为了拉高覆盖率百分比而批量刷单句模板”的古德哈特定律（Goodhart's Law）失真，守住项目面向法学界、立法实务界与公众的长期公信力，同时以诚实分层的方式肯定辅助批量核验工具的真实工程价值。 / Protects the project's credibility before legal scholars, lawmakers, and the public against Goodhart's Law inflation while honestly recognizing the engineering value of auxiliary batch checks under a separate track.
- **适用范围 / Scope**：适用于 `data/semantic_coverage/` 注册清单、`scripts/sync_registry.py`、`scripts/build_site.py`、`scripts/semantic_batch.py` 及后续全部深度语义建模 PR 审查。
- **出处 / Source**：[PR #1752](https://github.com/lean-cn-law/lean-cn-law/pull/1752)（可追溯专题覆盖登记）、[PR #1755](https://github.com/lean-cn-law/lean-cn-law/pull/1755)（拆分后的 19 部法律法定期间实质建模）、[PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771)（独立于主进度条的 62 部定额罚款辅助校验与《水法》多解释分歧证明）

## 2026-12-14 · 高影响仓库基建变更的治理对称原则（含发起人豁免） / Governance Symmetry for High-Impact Infrastructure Changes (with Founder Exemption)

- **决定（ZH）**：凡修改全仓级 CI 与工作流（`.github/workflows/`）、核心校验门禁脚本（如 `scripts/verify*`、`scripts/check_*`、`scripts/sync_registry.py`）、仓库目录架构、核心内核（`CnLaw/Kernel/`）或官方 Agent Skills（`.agents/skills/`）的 PR，在合入前必须满足两项对称约束——**① 至少获得 1 名非作者独立审查者的复核确认（`VERDICT: CONVERGED`），禁止任何维护者或 Owner 零审查直接自合**；**② 在 PR 说明中明确列出对所有在途开放 PR 的影响评估，并在引入破坏性校验或结构调整时提供过渡窗口或迁移方案**。**显式豁免**：项目发起人 **`@YinkaiYu`** 在紧急维护或发起人直接统筹的维护场景下不受“等待非作者复核”强制约束，但在变更影响在途 PR 时仍须写明影响说明。
- **Decision (EN)**: Any PR touching repository-wide CI/workflows (`.github/workflows/`), core validation gates (e.g., `scripts/verify*`, `scripts/check_*`, `scripts/sync_registry.py`), repository directory architecture, core `CnLaw/Kernel/`, or official Agent Skills (`.agents/skills/`) must satisfy two symmetric requirements before merge: **(1) at least one independent non-author review (`VERDICT: CONVERGED`)—zero-review self-merge by Maintainers or Owners is prohibited**, and **(2) an explicit in-flight PR impact statement in the PR description (plus a transition window or migration plan for breaking checks or layout changes)**. **Explicit Founder Exemption**: Project Founder **`@YinkaiYu`** is explicitly exempted from the mandatory non-author review wait during emergency or founder-directed maintenance, while still documenting in-flight PR impact whenever relevant.
- **理由 / Rationale**：使全仓基建 PR 与普通专题 PR 遵循同等严谨的独立复核纪律，防止未经复核的门禁或目录调整一次性阻塞大量在途社区贡献；同时为项目发起人保留紧急处置与快速统筹维护通道，兼顾协作公平与响应效率。 / Places repository-wide infrastructure changes under the same independent-review discipline as routine topic PRs so unreviewed gate or layout changes cannot abruptly stall in-flight community PRs, while preserving an emergency and founder-directed maintenance fast path for the Founder.
- **适用范围 / Scope**：适用于全仓维护者、Owner 及协作 AI 代理对上述高影响路径的所有 PR 审查与合入流程，同步写入 [`docs/maintainer-playbook.md`](maintainer-playbook.md) 与 [`docs/en/maintainer-playbook.md`](en/maintainer-playbook.md)。
- **出处 / Source**：2026-12-14 项目发起人治理决策 · [`AGENTS.md`](../AGENTS.md) 第四条第 3 款 · [`docs/maintainer-playbook.md`](maintainer-playbook.md)

