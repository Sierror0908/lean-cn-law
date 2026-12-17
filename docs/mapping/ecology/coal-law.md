---

## 煤炭法 · 资源回采、安全开采与矿区保护责任

《中华人民共和国煤炭法》（`cn_07_010`，1996-08-29 通过、1996-12-01 施行，2016-11-07 第四次修正施行；[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf) · [2016 年修改决定（主席令第五十七号）](http://www.caac.gov.cn/XXGK/XXGK/FLFG/201611/t20161117_40678.html) · 《全国人民代表大会常务委员会公报》2016 年第 6 号第 1025–1029 页标准文本）。模块 [`CnLaw.Semantics.Ecology.CoalLaw.MiningAndProtection`](../../../CnLaw/Semantics/Ecology/CoalLaw/MiningAndProtection.lean)，命名空间 `CnLaw.Semantics.CoalLaw`。

| 条款 | 可核验的判断 | 定理 |
| --- | --- | --- |
| 第 22 条第 1、2 款 | 实际回采率与国务院煤炭管理部门规定回采率以精确有理数交叉相乘比较，等值分数（如 `3/4` 与 `75/100`）均属达标；规定回采率未核定时保持未定。 | `recovery_eqv_compliant`、`recovery_unknown_prescribed_undetermined` |
| 第 57 条 | 初查严格低于规定回采率触发责令限期改正；仅在逾期后仍严格低于规定值时触发责令停止生产，限期内整改达标不触发停产。 | `recovery_orderCorrection_iff`、`recovery_orderStopProduction_iff`、`recovery_corrected_in_time_no_stop` |
| 第 24 条第 1、2 款 | 越界、越层开采、擅自开采保安煤柱，或采用决水、爆破、贯通巷道等可能危及相邻煤矿安全的危险方法，任一成立即触及禁令；单纯越界、越层开采不触发第 58 条字面处罚。 | `art24p1_art58_obligation_sanction_gap`、`art24_art58_risk_divergence` |
| 第 58 条 | 擅自开采保安煤柱或采用危及相邻煤矿安全的危险方法触发双机关责令停止作业、没收违法所得及违法所得 1 至 5 倍罚款（两端均含）；违法所得为 0 分时字面区间退化为仅含 0 分。 | `art58_stopOperations_iff`、`art58Fine_iff_and_endpoints`、`art58Fine_zero_proceeds_collapse`、`art24_art58_method_none` |
| 第 50 条 | 在煤矿企业依法取得土地使用权有效期间内、未经煤矿企业同意从事种植、养殖、取土或修建建筑物、构筑物即构成违反；经同意或不在有效期间内均被否定。 | `art50_art60_consent_or_outside_term_negated` |
| 第 60 条 | 仅对未经同意在有效土地使用权期间内修建建筑物、构筑物触发当地政府“动员拆除 → 拒不拆除责令拆除”两阶段处置；单纯种植、养殖、取土不落入本条拆除程序。 | `art60_demolition_iff`、`art50_art60_nonStructure_scope_gap` |
| 第 51 条 | 封闭明列铁路专用线、专用道路、专用航道、专用码头、电力专用线、专用供水管路六类煤矿专用设施，未经煤矿企业同意占用即构成违反。 | `art51_violation_iff` |
| 第 61 条 | 违规占用六类专用设施触发县级以上地方政府责令限期改正；仅逾期不改正时触发强制清除与裁量性五万元以下罚款（`0` 分及 `1` 至 `5,000,000` 分均在内，`5,000,001` 分在外）；造成损失的民事赔偿不因限期内改正而免除。 | `art61_administrative_iff`、`art61_timely_correction_preserves_civil_liability`、`art61Fine_iff_and_edges` |

**官方法源与异文核对**　本模块全部引文逐字核对自《全国人民代表大会常务委员会公报》2016 年第 6 号第 1025–1029 页标准文本，与仓库固定镜像 `lexifina/china-law@8cfb75cf` 完全一致。核查中发现[生态环境部网页版](https://www.mee.gov.cn/ywgz/fgbz/fl/200802/t20080202_117973.shtml)在 2016 年删去原第 18、19 条并顺延正文条号至 67 条后，第 57 至 62 条正文中仍遗留旧内部援引条号（分别作“第二十四条”“第二十六条”“第四十五条”“第五十二条”“第五十三条”“第五十四条”，而公报标准文本与固定镜像已相应调整为“第二十二条”“第二十四条”“第四十三条”“第五十条”“第五十一条”“第五十二条”）。本模块依《立法法》标准文本规则采用公报文本，并在本映射明示两处差异。

**已有成果补登记**　以下 3 条既有公开定理未修改源码、未重复建模，首次补录进 `data/semantic_coverage/coal-law.json`（均按第 62 条登记一次）：
- [PR #1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) 的 `CnLaw.Findings.NationalAudit.Ecological.coalLaw_art52_art62_omits_missing_mine_consent`（全国审计第 18 项 `6852e3e70f5c`：第 52 条第 1 款要求煤矿企业同意、煤炭管理部门批准与安全措施三要件，第 62 条字面罚则未列“未经煤矿企业同意”）；
- [PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的 `CnLaw.Semantics.FixedFine.CoalField.admissible_iff` 与 `CnLaw.Semantics.FixedFine.CoalField.edges1`（第 62 条第 1 款五万元以下裁量罚款区间与 `0`、`1`、`5,000,000`、`5,000,001` 分四点边界）。

**配套规范核查与待法学复核事项（2026-12-14 核查）**
- **回采率具体门槛**：国家发展改革委令第 17 号[《生产煤矿回采率管理暂行规定》](https://zfxxgk.ndrc.gov.cn/web/iteminfo.jsp?id=18938)（2012-12-09 公布，2013-01-09 施行，2013-12-16 根据第 5 号令修订）按井工/露天与煤层厚度设定具体回采率百分比；本模型保留 `prescribed` 为外部精确有理数输入，不将部门规章门槛硬编码入法律层。
- **第 24 条第 1 款 × 第 58 条越界越层衔接缺口**：`art24p1_art58_obligation_sanction_gap` 证明单纯越界、越层开采触发第 24 条第 1 款禁令但不触发第 58 条字面责任。实务中越界开采受《中华人民共和国矿产资源法》（2024-11-08 修订，2025-07-01 施行）等单行法规制，属跨法分工还是本法衔接空白（`interpretiveGap`）待法学复核。
- **第 24 条第 2 款与第 58 条危险程度认定**。排除其他事由后，已采用危险方法且已认定“可能危及”即违反禁令。若“危及”未核定，区分读法 `evalArt58Liability` 下停工、没收并处罚款均未定，同一事实在同义读法 `evalArt58Synonymous` 下两项均触发。读法取舍待法学复核。两种读法下，`method = none` 仅表示未记录类别。采用行为或相应危险程度任一已否定，即使另一项未核定也排除方法分支。
- **第 58 条零违法所得退化、执法机关沿革**：`art58Fine_zero_proceeds_collapse` 证明违法所得为 `0` 分时字面 1–5 倍区间仅剩 `0` 分，无正数罚款可用；机构改革后第 58 条“劳动行政主管部门”在煤矿安全领域已由应急管理与矿山安全监察体系（结合《安全生产法》《煤矿安全生产条例》国务院令第 774 号）承接，均留待法学复核。
- **第 50 条 × 第 60 条非建构筑物边界**：`art50_art60_nonStructure_scope_gap` 证明未经同意种植、养殖、取土违反第 50 条但不触发第 60 条“动员拆除/责令拆除”。鉴于拆除对象限于建筑物、构筑物，另涉《民法典》侵权与物权救济或危及安全时的第 52/62 条适用，是否属有意留白（`constructiveLeave`）待法学复核。
- 本专题尚未纳入独立 Norm 对照生成核验，建筑/结构认定、执法管辖与刑事追责门槛留于模型之外。
