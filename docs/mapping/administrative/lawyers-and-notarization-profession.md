---

## 《律师法》与《公证法》全法实质规则扩展、罚则档次与跨法冲突核验

本专题覆盖两部现行法律在既有模块之外的全部实质规范条款，并对多处条文边界冲突、罚则倒挂与跨法不对称给出纯内核证明：

1. [《中华人民共和国律师法》](http://www.npc.gov.cn/npc/c2/c30834/202608/t20260828_457233.html)（`cn_04_027`，2026 年 8 月 28 日第四次修正，2026 年 9 月 1 日施行，共 65 条）。既有模块已覆盖第 8–12、14、17–19、22、24、38、40–41、51（第（四）项）条；本专题新增覆盖第 2–6、13、15–16、20–21、23、25–37、39、42–50、52–64 条（47 条新增，并补全第 51 条五项全量罚则），合并覆盖全部 62 条实质规范（第 1 条立法目的、第 7 条政策鼓励及第 65 条 2008 年原施行日留存条款不作浅层占位登记）。
2. [《中华人民共和国公证法》](http://www.npc.gov.cn/npc/c2/c30834/201905/t20190521_278152.html)（`cn_04_047`，2017 年 9 月 1 日修正，2018 年 1 月 1 日施行，共 47 条）。既有模块已覆盖第 8、18–20、23（第（一）项）、24（第（二）项）、25、30–31、36–40 条；本专题新增覆盖第 2–7、9–17、21–22、26–29、32–35、41–46 条（31 条新增，并补全第 23 条九项禁令、第 24 条四项免职事由及第 30–31 条法源绑定证明），合并覆盖全部 45 条实质规范（第 1 条立法目的及第 47 条 2006 年原施行日留存条款不作浅层占位登记）。

### 一、《中华人民共和国律师法》模块与条文映射

- 模块 `CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerLicensingAndFirms`：总则、执业许可、律师事务所与附则（第 2–6、13、15–16、20–21、23、25–30、61–64 条）。
- 模块 `CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPracticeAndBar`：律师业务、权利义务与律师协会（第 31–37、39、42–50 条）。
- 模块 `CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerLiabilityAndDefects`：法律责任与纯内核反例证明（第 51–60 条）。
- 上述三个模块及下文公证法两个模块中所有三态规则均配有成立与否定分支的充要或三态完整刻画定理（`*_negated_iff` / `*_tristate_iff` / `*_tristate_eq`），防止事实待核分支被误折为明确否定。

| 条款 | 建模核心与关键边界 | 证明 |
| --- | --- | --- |
| 2–6 | 律师法定身份与三项维护职责；律所党组织保障（2026 年新增）；七项执业准则；六类机关执业权利保障；司法行政部门对律师、律所、律协三类对象的监督指导。 | `lawyer_identity_iff`, `firm_party_org_iff`, `practice_duties_iff`, `rights_protection_iff`, `justice_supervision_iff` |
| 13, 15–16 | 单一律所执业、换证与全国无地域限制；高校/科研院所法学教研人员兼职准入（受第 14 条第 1 款公务员禁兼阻断）；无证执业“以律师名义”与“诉讼代理/辩护（除法律另有规定外）”双轨禁止。 | `single_firm_and_no_territory_limit_iff`, `part_time_eligibility_iff`, `part_time_civil_servant_barred`, `unlicensed_prohibition_iff`, `unlicensed_statutory_exception_clears_litigation` |
| 20–21, 23, 25–30 | 律所设立 5+1 项申请材料；市/区 20 日与省级 10 日独立审核期限（不得合并抵扣）；国资所自主执业与全资产有限责任；4 项终止事由（第（一）项须经限期整改仍不达标）；6 项内控制度；年度报告；统一收案收费入账与纳税；禁止不正当承揽与非法律经营。 | `firm_materials_iff`, `firm_approval_deadlines_iff`, `firm_approval_no_stage_pooling`, `state_funded_firm_iff`, `firm_termination_iff`, `cured_condition_loss_avoids_termination`, `firm_governance_iff`, `annual_report_duty_iff`, `unified_engagement_iff`, `unfair_solicitation_iff`, `non_legal_business_iff` |
| 31–37, 39 | 七类法定业务及授权来源；法律顾问、代理人及辩护人职责（含 2026 年刑事辩护全覆盖条款）；委托人自由解聘与律师仅凭正当理由或三项法定情形拒绝之非对称规则；三证会见及不被监听权；审查起诉之日起阅卷权；辩论辩护权保障。 | `lawyer_business_authorization_iff`, `legal_counsel_duty_iff`, `agent_within_authority_iff`, `defense_counsel_duty_iff`, `engagement_termination_asymmetry_iff`, `defense_meeting_right_iff`, `dossier_access_right_iff`, `debate_defense_protection_iff` |
| 42–46 | 双方代理及“本人或者其近亲属”利益冲突禁止；八项执业禁止行为；曾任法官/检察官离任后 2 公历年精确禁业期（调用 `TimePeriod` 核验闰日 2024-02-29 至 2026-02-28）与 2026 年公务员离职衔接；法律援助与公益统筹。 | `conflict_of_interest_art42_iff`, `prohibited_practice_art43_iff`, `post_departure_ban_art44_iff`, `post_departure_leap_day_calendar_exact`, `legal_aid_obligation_iff`, `public_interest_coordination_iff` |
| 47–50 | 全国、省级必设与设区的市按需可设三级律协；全国与地方章程备案及不抵触规则；强制双重会员制；八项法定职责及行业规范不抵触上位法。 | `bar_association_setup_iff`, `bar_charter_validity_iff`, `dual_bar_membership_iff`, `bar_duties_and_hierarchy_iff` |
| 51–60 | 第 51–54 条四级阶梯罚则（精确到分，第 53/54 条严重/特别严重支亦拒绝超 5 万元/10 万元上限罚款，并给出真双条件全称充要定理）与省级吊证权限（含故意犯罪吊证三态完整刻画）；第 55 条 1 公历年/期满后 2 公历年累犯升级；第 56 条县级仅具建议权；第 57 条 6 个月以上停业禁任合伙人（显式接入处罚决定日，区分缺证未定、决定前不触发、执行中及期满后三年）及被吊证者诉讼代理限制与监护人/近亲属例外；第 58 条律所对外赔偿与仅限故意/重大过失追偿；第 59 条县级以上权限判断（`art59OrganCompetence`）及无证执业行为构成与 1–5 倍罚款；第 60 条渎职双轨追责。 | `art52_penalty_iff`, `art53_penalty_iff`, `art53_intentional_crime_revocation_iff`, `art53_intentional_crime_revocation_negated_iff`, `art53_intentional_crime_revocation_tristate_iff`, `art54_firm_and_head_penalty_iff`, `art55_lawyer_recidivism_iff`, `art55_firm_recidivism_iff`, `art56_county_referral_only_iff`, `art57_partner_bar_iff`, `art57_revoked_bar_iff`, `art58_civil_liability_and_ordinary_negligence_shield`, `art59_unlicensed_penalty_iff`, `art60_justice_staff_liability_iff` |
| 61–64 | 军队律师适用本法与办法制定权；2026 年新增粤港澳大湾区内地九市执业条件及与第 13 条全国无地域限制的对照；外国律所驻华管理权（国务院）；律师收费办法中央联合制定权。 | `military_lawyer_applicability_iff`, `gba_lawyer_practice_iff`, `gba_territorial_contrast_with_art13`, `foreign_firm_competence_iff`, `lawyer_fee_competence_iff` |

### 二、《中华人民共和国公证法》模块与条文映射

- 模块 `CnLaw.Semantics.Administrative.LawyersAndNotarization.NotaryInstitutionsAndStatus`：总则、公证机构与公证员（第 2–7、9–17、21–24 条）。
- 模块 `CnLaw.Semantics.Administrative.LawyersAndNotarization.NotaryProcedureAndLiability`：公证程序、法律责任、附则与跨法比较（第 26–30、32–35、41–46 条）。

| 条款 | 建模核心与关键边界 | 证明 |
| --- | --- | --- |
| 2–5 | 公证三类证明对象与真实性合法性双核；守法客观公正三原则；仅全国与省级两级公证协会；司法行政部门对公证机构、公证员、公证协会的监督指导。 | `notarization_definition_iff`, `notarization_principles_iff`, `notary_association_governance_iff`, `notary_justice_supervision_iff` |
| 6–7, 9–15 | 非营利独立民事责任定位；五类区划设立与不层层设立；两级审批颁证；负责人 3 年以上执业经历推选核准备案；十一项公证事项与法定必须公证；五项公证事务；六项机构禁令；内部过错追责与强制执业责任保险。 | `notary_office_nature_iff`, `notary_office_layout_iff`, `notary_office_approval_iff`, `notary_office_head_iff`, `notarization_matters_and_mandatory_iff`, `ancillary_affair_authorized_iff`, `office_prohibition_art13_iff`, `office_internal_governance_iff`, `office_liability_insurance_iff` |
| 16–17, 21–24 | 公证员法定界定；省级配备方案核定报备；四阶段推荐审核任命颁证程序；履职保密与非法定事由及法定程序不被免职处罚保障；九项完整公证员禁令与四项完整免职事由及三级提请程序。 | `notary_definition_iff`, `notary_staffing_plan_iff`, `notary_appointment_procedure_iff`, `notary_duties_and_tenure_iff`, `notary_prohibition_art23_full_iff`, `notary_dismissal_art24_full_iff` |
| 26–30, 32–35 | 委托办证及遗嘱/生存/收养本人办理例外；当事人如实说明与受理后告知存档；四项法定审查事项；核实与异地代核及协助义务；15 个工作日出证与三类不计入情形；公证书格式签章与民族文字文本；涉外双认证；公证费支付与法律援助全额免缴衔接第 31 条第（九）项；归档与重要档案期满移交档案馆。 | `agency_application_permitted_iff`, `art27_disclosure_and_archiving_iff`, `art28_examination_complete_iff`, `art29_verification_duty_iff`, `art32_certificate_form_iff`, `art33_foreign_legalization_iff`, `art34_legal_aid_full_exemption_clears_fee_duty`, `art35_archiving_and_transfer_iff` |
| 41–46 | 第 41、42 条两级行政处罚完整最终处置校验（精确到分与停业自然月数，第 42 条情节严重必含省级吊销公证员执业证书，并对照非严重不吊证、严重市级不得代吊及可选停业）；故意或职务过失犯罪强制吊证及被吊证者代理限制；公证机构相应赔偿与故意/重大过失追偿及民诉救济；当事人及第三人骗证伪造三轨责任；驻外使领馆公证；省级公证费标准制定权。 | `art41_vs_art42_penalty_band_inversion`, `notary_art42_complete_penalty_iff`, `notary_art42_revoked_litigation_bar_iff`, `art43_notary_liability_and_recourse_iff`, `art44_third_party_liability_iff`, `art45_consular_notarization_iff`, `art46_notary_fee_competence_iff` |

### 三、纯内核证明的法定边界冲突与待复核线索

以下定理均以纯 Lean 4 内核证成，未对法条原文增设额外前提或静默绕过冲突，其最终法学定性（立法技术瑕疵、待补解释空白或立法有意留白）交由法学复核确认：

| 线索与条款 | 证明结论 | 证明定理 |
| --- | --- | --- |
| 《律师法》第 42 条 × 第 51 条第（三）项 | 第 42 条禁止“本人或者其近亲属”利益冲突（析取），第 51 条第（三）项却写成“本人及其近亲属”（字面合取），在仅涉及本人或仅涉及近亲属冲突时两读法结论分叉。 | `art42_vs_art51_item3_literal_discrepancy` |
| 《律师法》第 59 条 | 无证以律师名义执业仅按违法所得 1–5 倍罚款且无定额兜底，违法所得为 0 时合法罚款恒被迫归零，1 元所得上限仅 5 元。 | `art59_zero_gain_forces_zero_fine` |
| 《律师法》第 16 条 × 第 59 条 | 无证人员未冒用“律师”名义在无法定例外下从事诉讼代理或辩护，违反第 16 条后段，但不触发第 59 条罚则。 | `art16_vs_art59_unlicensed_litigation_without_title_gap` |
| 《律师法》第 52/53/57/17 条 | 6 个月停业同时落入第 52 条上限与第 53 条下限并触发第 57 条 3 年禁任合伙人；5 个月停业阻断第 17 条第（三）项设立人资格却不阻断合伙人资格；12 个月停业在“处罚日起 3 年”与“期满日起 3 年”间存在整 1 年分歧窗口（且评估日早于处罚决定日时不构成回溯禁入，仅停业执行期内按期满口径视为受限）。 | `art52_art53_art57_six_month_boundary_and_start_point_divergence`, `founderThreeYearWindow_chronology_guard` |
| 《律师法》第 55 条第 1 款 | 累犯吊证字面起算于“停业期满后二年内”，停业执行期间再犯在字面口径下未落入该窗口，而期满次日再犯反而触发吊证。 | `art55_active_suspension_textual_gap` |
| 《律师法》第 56/59/57/12 条 | 定理直接指向 `art56CountySupervision` 与 `art59OrganCompetence` 两项权限判断：县级司法行政部门对执业律师仅具建议权、无直接处罚权（第 56 条），而在第 59 条下属“县级以上地方司法行政部门”享有直接处罚权（排除县级以下），并附第 59 条构成与金额算例；第 57 条第 2 款字面仅指“被吊销”，未提及第 12 条“撤销并注销”。 | `art56_art59_county_competence_and_art57_revocation_asymmetry` |
| 《公证法》第 30 条 × 第 31 条 | 对任意计入及排除工作日全称证成第 30 条时限判定当且仅当计入工作日 ≤ 15（排除工作日无上限时计入 15 日仍未超期，计入 16 日即超期）；第 31 条返回 `none` 仅表示条内未设定作出不予办理决定的法定期限上限，不单独证明实务中必然不作拒绝决定。 | `art30_art31_unbounded_exclusion_and_missing_refusal_deadline` |
| 《公证法》第 41 条 × 第 42 条 | 第 41 条轻档情节严重（机构 5 万元、公证员 5000 元并停业 6 月）在三项量罚指标的法定区间上高于第 42 条重档非严重下限（机构 2 万元、公证员 2000 元且未选停业；罚幅相交本身不证明个案裁量违法），另证第 42 条完整最终处置中情节严重必含省级公证员吊证。 | `art41_vs_art42_penalty_band_inversion`, `notary_art42_complete_penalty_iff` |
| 《公证法》第 42 条 × 《律师法》第 54 条 | 《公证法》第 42 条在情节严重时仅设吊销公证员证，缺失吊销公证机构执业证书罚则；第 41、42 条亦未赋予县级司法行政部门处罚权。 | `notary_art42_lacks_office_revocation_unlike_lawyer_art54`, `notary_art41_art42_lacks_county_authority` |
| 两法跨法制度对照 | 职务过失犯罪受刑事处罚触发《公证法》第 42 条第 2 款强制吊证，但不触发《律师法》第 53 条第 2 款；收费标准制定权分属中央（律师法第 64 条）与省级（公证法第 46 条）；两法对一般过失均设内部追偿豁免。 | `cross_law_criminal_bar_fee_level_and_recourse_comparison` |
