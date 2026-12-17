---

## 爱国主义教育法：仪式要求、禁止行为、分级责任与施行边界

[《中华人民共和国爱国主义教育法》](http://www.npc.gov.cn/npc/c2/c30834/202310/t20231024_432535.html)（2023 年 10 月 24 日第十四届全国人民代表大会常务委员会第六次会议通过，依第 40 条自 2024 年 1 月 1 日起施行）。经逐条核对，中国人大网官方发布文本与仓库固定镜像（`lexifina/china-law@8cfb75cf`）就本专题所涉第 30、37、38、39、40 条完全一致，无异文。全国目录编号 `cn_02_053`，版别取施行日 `2024-01-01`。Lean 模块 [`ProhibitionsAndLiability.lean`](../../../CnLaw/Semantics/Constitutional/PatrioticEducation/ProhibitionsAndLiability.lean)，专题证据登记 [`patriotic-education.json`](../../../data/semantic_coverage/patriotic-education.json)。

| 条款 | 判断与边界 | 代表公开定理 |
| --- | --- | --- |
| 第 30 条 | 第 1 款对重大庆祝、纪念活动、大型文化体育活动、展览会要求依法举行升挂国旗、奏唱国歌仪式，不含誓词要求；第 2 款对宪法宣誓、军人和预备役人员服役宣誓等仪式要求悬挂国旗、奏唱国歌且誓词体现爱国主义精神，并以“依法公开举行”为前提。 | `oathCeremonyRequirementDue_iff`、`art30_publicness_and_oath_boundary` |
| 第 37 条 | 任何公民和组织不得实施五类禁止行为，任一项成立即构成违反；第（五）项“法律、行政法规禁止的其他行为”将兜底法源位阶限定为法律与行政法规，部门规章、地方性法规等下位规范不直接落入该项。 | `violatesArt37_iff`、`lowerNorm_excluded_from_art37_item5`、`violatesArt37_negated_iff`、`item5_unknownTier` |
| 第 38 条 | 教育、文化和旅游、退役军人事务、新闻出版、广播电视、电影、网信、文物等部门按照法定职责对违反第 37 条行为及时制止；造成不良社会影响的，责令及时消除影响，并依有关法律、行政法规处罚；构成违反治安管理行为或犯罪的分别衔接治安管理处罚或刑事责任。 | `stopTimely_iff`、`orderEliminateImpact_iff`、`publicSecurity_and_criminal_iff`、`penaltyReferral_disagree_iff`、`penaltyReferral_disagreeOn`、`referralGap_when_no_external_basis`、`enforcement_missingFacts` |
| 第 39 条 | 仅当负有爱国主义教育职责的部门、单位不依法履职时，对负有责任的领导人员和直接责任人员依法给予处分；不适用于无本法法定职责的普通公民或仅受第 22 条、第 33 条第 1 款“鼓励和支持”的主体，也不及于一般非责任人员。 | `art39DisciplineDue_iff`、`art39_exclusion_boundaries`、`art38_art39_tracks_independent` |
| 第 40 条 | 本法自 2024 年 1 月 1 日起施行；2023 年 12 月 31 日尚未施行，2024 年 1 月 1 日当日已施行。不推定个案溯及力。 | `inForceOn_iff` |

### 第 37、38 条的未核定事实

`ConductFacts` 和 `EnforcementCase` 省略的事实与位阶均为 `undetermined`。第 37 条第（五）项中，行为已核定成立但位阶待核时，该项未决。法律或行政法规位阶使该项成立，低位阶仅排除该项。五项中任一项成立即违反第 37 条，五项均否定才排除违反，其余情形未决。

第（五）项及第 38 条各措施所需条件按合取判断，任一必要条件已否定即排除相应结论。即使违反第 37 条已成立，若其余执法与责任事实全部省略，两种读法下五项措施均未决。

### 第 38 条第 1 款转致行政处罚的解释分歧与依赖边界

第 38 条第 1 款表述为“对违反本法第三十七条规定的行为及时予以制止，造成不良社会影响的，应当责令及时消除影响，并依照有关法律、行政法规的规定予以处罚”。就“并依照有关法律、行政法规的规定予以处罚”是否以“造成不良社会影响”为前提，模型按反隐藏冲突铁律并列登记两种未核验候选解释（`art38PenaltyCandidate`，状态均为 `unverified`）：

1. **受前句限定口径（`requireAdverseImpact`）**：将“并……予以处罚”隶属于“造成不良社会影响的”条件之下，未造成不良社会影响时仅触发及时制止。
2. **独立转致口径（`independentOfAdverseImpact`）**：将“造成不良社会影响的”仅限定于“责令及时消除影响”，若外部法律、行政法规对违反第 37 条的行为已独立规定行政处罚，不因本条另行要求不良社会影响而被排除。

`penaltyReferral_disagree_iff` 与 `penaltyReferral_disagreeOn` 证明，两种口径产生分歧当且仅当法定职责内、违反第 37 条且存在外部法律/行政法规处罚依据，但“造成不良社会影响”未成立（否定或未核定）。此外，`referralGap_when_no_external_basis` 证明：因第 38 条本身未设独立罚款或拘留幅度，若涉案行为（如第 37 条第（四）项侵占、破坏、污损爱国主义教育设施）造成不良社会影响但既不构成治安管理违法或犯罪、又无外部法律或行政法规提供具体处罚依据，则两种口径下均只能触发及时制止与责令消除影响，转致行政处罚不成立（待法学复核其是否属于 `interpretiveGap` 或配套法规衔接范围）。

本模型中，“重大”“大型”“不良社会影响”“法定职责”“负有爱国主义教育职责”以及是否构成违反治安管理行为或犯罪均须外部事实核定，未核定状态保留为 `undetermined`。本专题与仓内既有的[国旗法](national-flag.md)、[国歌法](national-anthem.md)、[国徽法](national-emblem.md)及[英雄烈士保护法](heroes-martyrs.md)映射专题相互衔接，但不替代上述单行法、治安管理处罚法、刑法或公职人员政务处分法的实体要件与裁量幅度。尚无本专题独立 Norm 对照。
