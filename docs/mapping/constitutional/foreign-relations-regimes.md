## 对外关系法：条约边界、反制措施与安理会制裁执行

[《中华人民共和国对外关系法》](http://www.npc.gov.cn/npc/c2/c30834/202306/t20230628_430341.html)（`cn_02_051`，2023 年 6 月 28 日第十四届全国人民代表大会常务委员会第三次会议通过，自 2023 年 7 月 1 日起施行）第四章确立了条约缔结与实施红线、反制和限制措施及其终局效力、以及联合国安全理事会第七章制裁决议国内执行等核心制度。[TreatiesCountermeasuresSanctions.lean](../../../CnLaw/Semantics/Constitutional/ForeignRelations/TreatiesCountermeasuresSanctions.lean) 对第 30、31、33、35、45 条进行首次形式化建模与全称定理证明，见[条文登记](../../../data/semantic_coverage/foreign-relations-regimes.json)。

本文本已逐字核对全国人大网公布原文与仓库固定镜像 `lexifina/china-law@8cfb75cf`（以及外交部官网公布文本），所建模的第 30、31、33、35、45 条在各官方版本与镜像间逐字一致，未发现异文。

| 依据 | 核验内容 | 代表定理 |
|---|---|---|
| 第 45 条 | 施行时间边界：`20230701` 当日起生效，施行日前一日（`20230630`）尚未施行 | `in_force_iff`、`not_in_force_before_effective_day` |
| 第 30 条 | 缔结或参加条约和协定须同时满足“依照宪法和法律”且“不得同宪法相抵触”；存在合宪性抵触即被阻断，未核定事实保持 `undetermined` | `treaty_conclusion_permitted_iff`、`treaty_constitutional_conflict_bars_conclusion` |
| 第 31 条 | 实施和适用条约和协定不得损害国家主权、安全和社会公共利益三项明列红线；即使条约已依第 30 条合法、合宪缔结，若具体实施或适用方式损害其中任一项利益，仍被第 31 条第 2 款禁止 | `treaty_implementation_permitted_iff`、`treaty_valid_conclusion_still_barred_by_implementation_harm` |
| 第 33 条 | 区分“主权、安全、发展利益”三类核心利益、“反制 / 限制措施”两类举措与“国务院及其部门”两类实施主体。按反隐藏冲突铁律并列建模第 1 款“违反国际法和国际关系基本准则”的严格合取读法与广义析取读法，证出仅违反其一且危害核心利益时的实质分歧；并证明第 3 款“最终决定”以第 1 款触发前提、第 2 款有权主体与依本条作出为必要条件，非国务院及其部门作出的决定不享终局效力 | `countermeasure_trigger_strict_iff`、`countermeasure_trigger_divergence`、`final_decision_iff`、`unauthorized_body_not_final` |
| 第 35 条 | 第 1 款严格限定为联合国安理会根据《联合国宪章》第七章作出的具有约束力的制裁决议和相关措施（非第七章或无约束力决议不触发）。第 2 款区分外交部专属“发出通知并予公告”职能与国家有关部门、省/自治区/直辖市人民政府在职权范围内“采取措施予以执行”职能（设区的市及以下地方政府不在明列范围内）。第 3 款并列整体公告前提与分项判断两种读法 | `unsc_sanction_trigger_iff`、`unsc_non_chapter7_not_triggered`、`unsc_notice_exclusive_to_mfa`、`domestic_compliance_required_iff`、`extraterritorial_outside_art35p3`、`unannounced_sanction_not_established`、`domestic_duties_by_object`、`domestic_compliance_divergence` |

### 关键边界与待法学复核事项

1. **第 33 条第 1 款连词“和”的解释分歧（待复核定性：`interpretiveGap` 或 `constructiveLeave`）**：原文表述为“违反国际法和国际关系基本准则，危害中华人民共和国主权、安全、发展利益的行为”。当某一行为违背国际关系基本准则并危害我国核心利益，但尚未构成严格意义上对成文或习惯国际法的违反时，严格合取读法（`countermeasureTriggerStrict`）返回 `.negated`，而广义目的读法（`countermeasureTriggerBroad`）返回 `.established`（见 `countermeasure_trigger_divergence`）。该口径留待法学研究者与涉外实务专家复核。
2. **第 33 条第 3 款“最终决定”与《反外国制裁法》的衔接**：本模型仅界定落入第 33 条第 3 款最终决定效力的主体与前提边界，未预设其与《反外国制裁法》第 7 条、行政复议法及行政诉讼法受案范围的具体衔接规则。
3. **第 35 条第 2 款外交部职权双重属性与第 3 款属地边界**：外交部作为国务院组成部门若在自身部门职权内采取执行措施，可按“国家有关部门”路径审查，本模型将“发出通知并予公告”单独归入外交部专属职能；第 35 条第 3 款“在中国境内”的属地边界仅表明境外主体不直接由本款触发，不排除其他涉外法律对境外主体的管辖或规制。
4. **第 35 条第 3 款两种读法待法学复核**。设第 1 款条件成立且组织或个人在中国境内。整体读法 `domesticComplianceRequired` 将外交部公告作为全部义务的前提，仅凭第 2 款公告职责无法推出这一额外假设。分项读法 `domesticComplianceByObject` 依次判断遵守公告内容、遵守各部门或地区有关措施、禁止违反第 1 款决议和相关措施。第一项取决于公告，第二项逐项另核措施是否存在、有效且适用，第三项仅取决于共同前提。未公告但已有有效适用措施时，整体读法返回 `.negated`，分项读法返回 `⟨.negated, .established, .established⟩`。若无该措施或其状态未核定，仅第二项分别变为 `.negated` 或 `.undetermined`。

输入采用三值逻辑 `FactStatus`。合取中已知否定优先，无已知否定但有未核定前提时，结果保持 `.undetermined`。
