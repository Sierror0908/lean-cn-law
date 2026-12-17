## 《香港特别行政区维护国家安全法》效力范围、两级管辖划分与特别程序规则

[《中华人民共和国香港特别行政区维护国家安全法》](http://www.npc.gov.cn/npc/c2/c30834/202007/t20200701_306793.html)（全国目录 `cn_02_047`，2020 年 6 月 30 日第十三届全国人民代表大会常务委员会第二十次会议通过，同日公布施行；香港特区政府刊宪《2020 年全国性法律公布》2020 年第 136 号法律公告，2020 年 6 月 30 日 23 时起施行）经逐条核对官方发布文本与固定镜像 `lexifina/china-law@8cfb75cf`（已核对上述 15 条原文完全一致，无异文）。[JurisdictionAndProcedure.lean](../../../CnLaw/Semantics/Constitutional/HongKongNationalSecurity/JurisdictionAndProcedure.lean) 对效力范围、香港特区与驻港国安公署两级管辖划分、程序法分流及特别程序边界进行形式化建模，见[条文登记](../../../data/semantic_coverage/hk-national-security-jurisdiction.json)。

| 依据 | 核验内容 | 代表定理 |
|---|---|---|
| 第 36 条 | 属地与登记地效力：犯罪行为或结果有一项发生在香港特区内，或在港注册船舶、航空器内实施的，不区分行为人身份即落入空间效力；三者皆否定时不成立 | `territorial_applicable_iff` |
| 第 37、38 条 | 域外属人与保护管辖：香港永久性居民与在港成立组织在港外犯罪不以“针对香港特区”为前提；非永久性居民须满足“针对香港特区”。对两条款均未明列的境外成立法人或非法人组织，主模型保持 `undetermined`，并并列严格文义读法与结合第 31 条的体系读法证成分歧 | `hk_resident_or_entity_extraterritorial_without_target`、`non_resident_extraterritorial_requires_target`、`non_hk_entity_extraterritorial_gap` |
| 第 39、66 条 | 不溯及既往与生效日边界：2020 年 6 月 30 日以前的行为一律排除适用；2020 年 6 月 30 日当日须另行核定 23 时刊宪生效时点，未核定时保持 `undetermined`；2020 年 7 月 1 日及之后满足时间效力 | `effective_day_is_20200630`、`pre_effective_day_excluded`、`effective_day_requires_2300_fact` |
| 第 40、55 条 | 两级管辖划分：原则归香港特区管辖；驻港国安公署行使管辖权当且仅当三项明列实质情形之一成立、港府或公署至少一方提出、且中央人民政府批准三者同时具备；缺任一要件即不激活，事实未决时不静默推定 | `art55_jurisdiction_iff`、`default_hksar_jurisdiction_when_art55_negated` |
| 第 56、57、41 条第 1 款、第 62 条 | 公署管辖下的三阶段分工与程序法分流：立案侦查（公署）、行使检察权（最高检指定检察机关）、行使审判权（最高法指定法院）一一对应；香港特区管辖适用本法与香港本地法律（不一致时依第 62 条适用本法），公署管辖适用《中华人民共和国刑事诉讼法》等相关法律 | `art56_stage_authority_bijective`、`procedural_law_splits_by_jurisdiction`、`nsl_prevails_on_local_inconsistency` |
| 第 41 条第 2、4 款 | 未经律政司长书面同意不得提出检控，但不阻断依法逮捕、羁押与申请保释。审判原则上公开。只有涉及国家秘密、公共秩序等情形且因此不宜公开审理，才禁止旁听全部或部分程序。任一要件已否定则仍应公开，其他未核定情形保留未决。判决结果一律公开宣布 | `prosecution_requires_sj_consent_but_arrest_detention_bail_unaffected`、`judgment_public_even_when_trial_closed`、`hearing_public_suitability_boundary` |
| 第 42 条第 2 款、第 44 条 | 严格保释门槛与指定法官资格：除非法官有充足理由相信其不会继续实施危害国家安全行为，否则不得准予保释；指定法官法定任期 1 年，有危害国家安全言行者不得指定，任期内出现则终止资格 | `bail_denied_unless_sufficient_grounds`、`endangering_conduct_bars_designation_and_terminates` |
| 第 46 条第 1 款、第 47 条 | 无陪审团三人审判庭与行政长官证明书：仅在高等法院原讼法庭且律政司长发出证书时触发法定 3 名法官无陪审团审判庭；香港特区法院遇有关行为是否涉及国家安全或证据材料是否涉及国家秘密的认定问题时，须取得具约束力的行政长官证明书 | `non_jury_certificate_fixes_three_judge_panel`、`ce_certificate_required_and_binding_iff` |

### 关键边界与待法学复核事项

1. **第 37–38 条对境外成立法人/非法人组织的解释分歧（`interpretiveGap`）**：第 37 条显性并列自然人与“在香港特别行政区成立的公司、团体等法人或者非法人组织”，第 38 条仅表述为“不具有香港特别行政区永久性居民身份的人”。当境外成立的组织在港外针对香港特区实施行为且无属地连接点时，`non_hk_entity_extraterritorial_gap` 证成主模型保持未决，而严格文义读法与结合第 31 条单位犯罪、第 29 条第 3 款境外机构共同犯罪的体系读法结论相反，留待法学复核定性。
2. **第 39 条跨生效时点持续行为边界**：本模型对 2020-06-30 当日精确区分 23 时前后，但跨 2020-06-30 23 时持续实施的行为或行为在生效前、结果在生效后的情形，需结合香港判例与刑法时际原则另行复核。
3. **第 47 条与 2022 年 12 月 30 日全国人大常委会释法衔接**：第十三届全国人大常委会第三十八次会议通过的《关于〈中华人民共和国香港特别行政区维护国家安全法〉第十四条和第四十七条的解释》（2022 年 12 月 30 日）明确，不具有香港特区全面执业资格的海外律师能否担任危害国家安全犯罪案件辩护人或诉讼代理人属于第 47 条需要认定的问题，且法院未向行政长官取得证明书时由香港特区维护国家安全委员会依第 14 条作出决定。本模型先按 2020-06-30 法律原文绑定第 47 条明列两类问题，后续可专章建模第 14 条与该释法的协同机制。
