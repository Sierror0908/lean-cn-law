---

## 青藏高原生态保护法 · 适用地域、重点禁止与行政法律责任

[《中华人民共和国青藏高原生态保护法》](http://www.npc.gov.cn/npc/c2/c30834/202304/t20230426_429053.html)（全国目录 `cn_07_023`，2023-04-26 通过，2023-09-01 施行；经核对，官方发布文本与仓库固定镜像 `lexifina/china-law@8cfb75cf` 在本次建模条款上无异文）。模型位于 [`CnLaw/Semantics/Ecology/QinghaiTibetPlateau/Liability.lean`](../../../CnLaw/Semantics/Ecology/QinghaiTibetPlateau/Liability.lean)，定理前缀 `CnLaw.Semantics.Ecology.QinghaiTibetPlateau.Liability`，登记分片位于 [`data/semantic_coverage/qinghai-tibet-plateau.json`](../../../data/semantic_coverage/qinghai-tibet-plateau.json)。

| 条款 | 可核验的规则与边界 | Lean 定理 |
| --- | --- | --- |
| 第2条第2款、第61条 | 西藏自治区、青海省全域适用；新疆、四川、甘肃、云南四省区以国务院授权部门确定的相关县级行政区域为准（配套规范参见国家发展改革委《关于印发〈中华人民共和国青藏高原生态保护法〉适用的相关县级行政区域名录的通知》，[发改农经规〔2024〕971号](https://www.ndrc.gov.cn/xxgk/zcfb/ghxwj/202407/t20240730_1392052.html)，列明59个县级行政区域），名录未核定时保持 `undetermined`；其余省区为 `negated`。 | `full_province_in_scope`、`partial_province_iff`、`partial_province_undetermined_when_unverified`、`outside_province_negated` |
| 第21条第2款、第55条 | 违法利用、占用青藏高原河道、湖泊水域和岸线，罚款闭区间为 5 万元至 50 万元（`5_000_000`–`50_000_000` 分）；限期届满后“不拆除或者不恢复原状”任一成立即触发强制拆除或代为恢复原状及费用承担，按期拆除但未恢复原状仍触发。 | `art55_fine_in_range_iff`、`art55_enforcement_established_iff`、`art55_demolished_without_restore_triggers` |
| 第45条第2款 | 在青藏高原新建小水电项目，析取读法下保障居民用电、巩固边防两项需要满足其一即可适用例外，合取读法下须同时满足。 | 仅析取适用 `small_hydro_prohibited_iff`、`small_hydro_single_exception_exempts`。仅合取适用 `small_hydro_conjunctive_prohibited_iff`。分歧见证见 `small_hydro_resident_only_divergence`、`small_hydro_readings_disagree` |
| 第57条 | 违法新建处建设项目总投资额 1%–5% 罚款（精确整数交叉乘法 `inv ≤ 100 * fine ≤ 5 * inv`）。 | `art57_fine_in_range_iff`、`art57_zero_investment_no_positive_fine`、`art57_sub20_fen_no_positive_fine` |
| 第46条第4款、第58条 | 旅游、山地户外运动随意倾倒、抛撒生活垃圾：个人一般情节 100–500 元（`10_000`–`50_000` 分），情节严重 500–10000 元（`50_000`–`1_000_000` 分），两档在 500 元共享闭端点（有意留白/立法惯例）；单位统一 5 万–50 万元，不设情节严重分档且最低额恒达个人最高额的 5 倍。 | `art58_individual_ordinary_iff`、`art58_individual_serious_iff`、`art58_unit_fine_iff`、`art58_individual_500yuan_boundary_overlap`、`art58_unit_min_strictly_above_individual_max` |
| 第54条 | 在青藏高原违反本法规定并实施七项明列行为之一的，转致有关法律法规从重处罚；已取得第32条第2款、第39条第2款、第40条第2款等法定审批而阻却违法性时，不触发本条从重处罚。 | `art54_aggravated_iff`、`art54_lawful_exception_negates` |

所有金额均以整数“分”（`Nat`）计量，1 万元 = `1_000_000` 分，不作浮点近似。模型不替代行政机关对“情节严重”“危害后果”“总投资额”或县级名录的个案认定，也不决定数行为竞合、从轻减轻或第 60 条治安管理/刑事责任移送。

**补登记**　[PR #1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) 贡献的 `CnLaw.Findings.NationalAudit.Ecological.qinghaiTibet_art56_min_fine_cliff_witness` 按第 56 条补登记一次：江河源头自然保护地内违法采矿违法所得在 10 万元临界点处最低罚款由 10 万元跳升至 100 万元（+90 万元断崖）。本专题不修改原证明，仅在分片 JSON 中补齐登记。

**待法学复核**

- **第 57 条零基数坍缩（`interpretiveGap` / `legislativeDefect` 候选）**：`art57_zero_investment_no_positive_fine` 证明当建设项目总投资额核定为零（如未立项、无核定概算的违规先建情形）时，因条文未设定额保底罚款，任何正数罚款均无法落入 1%–5% 法定区间。实务中是否依据造价评估核定“总投资额”或转致其他法律法规填补，待法学与执法实务复核（另 `art57_sub20_fen_no_positive_fine` 仅属整数分无舍入的合成算术边界，不主张为立法缺陷）。
- **第45条第2款例外范围待法学复核**。在青藏高原新建小水电项目，保障居民用电需要成立、巩固边防需要被否定时，析取读法排除禁令，合取读法适用禁令。若后者未核定，合取读法的结果为 `undetermined`。合取读法下，一项需要被否定即可排除例外，即使另一项未核定。模型未将任一读法认定为有权解释。
- **第 58 条 500 元端点重叠**：`art58_individual_500yuan_boundary_overlap` 证出 500 元同时落入个人一般情节与情节严重两档，属我国立法“以上”“以下”均含本数之常规技术设计（`constructiveLeave`），不主张为缺陷。
