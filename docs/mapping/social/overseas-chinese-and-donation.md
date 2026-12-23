## 归侨侨眷权益保护法与公益事业捐赠法全法补全映射

本专题补全两部社会法尚未形式化建模的全部剩余条文（共 38 条），与仓库既有模块共同实现两部法律的全条文实质语义覆盖：

1. **《中华人民共和国归侨侨眷权益保护法》**（`cn_06_003`，1991-01-01 施行，2009-08-27 第二次修正，共 30 条；官方镜像 `lexifina/china-law@8cfb75cfc5/法律/归侨侨眷权益保护法`）：本次新增 19 条（第 1、3、4、5、8、9、10、12、14、16、17、21、22、23、24、25、26、29、30 条），与既有[身份与财产保障](../../../CnLaw/Semantics/Social/ReturnedOverseasChinese/Safeguards.lean)及[出境定居待遇](../../../CnLaw/Semantics/Social/ReturnedOverseasChinese/Settlement.lean)共同覆盖全部 30 条。
2. **《中华人民共和国公益事业捐赠法》**（`cn_06_014`，1999-06-28 通过，1999-09-01 施行，共 32 条；官方镜像 `lexifina/china-law@8cfb75cfc5/法律/公益事业捐赠法`）：本次新增 19 条（第 1、2、3、5、6、7、8、9、17、18、23、24、25、26、27、29、30、31、32 条），与既有[受赠履约与用途监督](../../../CnLaw/Semantics/Social/PublicWelfareDonation/AcceptanceAndUse.lean)、[工程竣工与公开](../../../CnLaw/Semantics/Social/PublicWelfareDonation/ProjectDisclosure.lean)及[收据与变更对照](../../../CnLaw/Semantics/Social/CareAndAccess/Donations.lean)共同覆盖全部 32 条。

新增覆盖登记见 [`data/semantic_coverage/social-overseas-donation.json`](../../../data/semantic_coverage/social-overseas-donation.json)。全部模型均采用三值事实状态 `FactStatus`（已核定成立、已核定否定、事实未决），避免将未查明事实错误折叠为否定；金额与比例计算采用精确整数分值与正分母交叉相乘，日期边界采用 `CnLaw.TimePeriod.Ymd` 精确公历核对。

### 一、归侨侨眷权益保护法（新增 19 条）

- 模块 1：[`WelfareAndRights.lean`](../../../CnLaw/Semantics/Social/ReturnedOverseasChinese/WelfareAndRights.lean)（第 1、3、4、5、8、9、10、12、14、16、17、21、22 条）
- 模块 2：[`RemediesAndEnactment.lean`](../../../CnLaw/Semantics/Social/ReturnedOverseasChinese/RemediesAndEnactment.lean)（第 23、24、25、26、29、30 条）

| 条款 | 核心要件与边界 | 公开定理 |
| --- | --- | --- |
| 1 | 以宪法为制定依据，保护范围限于归侨、侨眷的合法权利和利益，排除非法主张。 | `art1_protection_scope_iff`、`art1_unlawful_claim_excluded`、`art1_full_outcome_spec` |
| 3.1–2 | 平等公民权利义务与普遍反歧视禁令不以制定特别照顾办法为前提；适当照顾须结合实际情况与归侨侨眷特点，具体办法制定权限于国务院或国务院有关主管部门。 | `art3_anti_discrimination_independent_of_care_rules`、`art3_care_basis_iff`、`art3_full_outcome_spec` |
| 4 | 县级以上各级人民政府及其负责侨务工作的机构负组织协调有关部门职责；乡级不属本条主体，层级不明保持未决。 | `art4_county_level_boundary`、`art4_full_scope_spec` |
| 5 | 国家安置对象严格限定为回国定居的华侨（归侨），不涵盖单纯国内侨眷或未回国定居者。 | `art5_resettlement_confined_to_returned_overseas_chinese`、`art5_full_scope_spec` |
| 8 | 中华全国归国华侨联合会与地方归国华侨联合会代表利益并依法维护合法权益。 | `art8_federation_iff`、`art8_full_outcome_spec` |
| 9.1–2 | 安置归侨的农场、林场等企业获国家扶持，土地不受侵占以合法使用为前提；所在地可按需设学校与医疗保健机构并获人员、设备、经费扶助。 | `art9_land_protection_requires_lawful_use`、`art9_full_outcome_spec` |
| 10.1–2 | 第 1 款社保缴费义务限归侨侨眷职工与用人单位；第 2 款政府救济不以职工身份为前提，触发条件为“丧失劳动能力且无经济来源”或者“生活确有困难”。 | `art10_relief_conjunction_and_non_employee`、`art10_full_outcome_spec` |
| 12.1–2 | 国内兴办公益事业受各级政府支持保护；境外亲友捐赠物资用于国内公益事业的，依法减免关税和进口环节增值税。 | `art12_tax_relief_iff`、`art12_full_outcome_spec` |
| 14.1–2 | 就业照顾面向全体归侨侨眷；升学照顾限定于归侨学生、归侨子女及华侨在国内的子女三类对象，窄于一般侨眷范围，且华侨子女须在国内。 | `art14_employment_wider_than_admission`、`art14_overseas_child_requires_domestic_residence`、`art14_full_outcome_spec` |
| 16.1–3 | 接受境外亲友遗赠或赠与、继承境外遗产及处分境外财产三项跨境财产权利各自独立成立。 | `art16_three_rights_independent`、`art16_full_outcome_spec` |
| 17 | 与境外亲友的往来或通讯受保护；未否定一般宪法通信自由。 | `art17_communication_iff`、`art17_undetermined_preserved` |
| 21 | 自费出境学习、讲学或因经商出境时，所在单位与有关部门负便利义务；无所在单位不影响有关部门义务。 | `art21_department_duty_without_unit`、`art21_full_outcome_spec` |
| 22 | 境外正当权益保护须同时满足境外位置、正当权益及中国缔结或参加的国际条约或国际惯例任一依据。 | `art22_overseas_protection_iff`、`art22_undetermined_preserved` |
| 23 | 合法权益受侵害时享有主管部门处理请求权与法院起诉权，侨联支持帮助义务不以已选定渠道为前提。 | `art23_federation_duty_independent_of_channel`、`art23_full_outcome_spec` |
| 24 | 国家机关工作人员玩忽职守或滥用职权致害触发单位或上级改正/处分，刑事责任须另核犯罪构成并保留未决传播。 | `art24_liability_iff`、`art24_criminal_gate_preserves_undetermined`、`art24_full_outcome_spec` |
| 25 | 任何组织或个人侵权须造成财产损失或其他损害方触发本条损害赔偿类民事责任，构成犯罪另追刑责。 | `art25_civil_requires_damage`、`art25_full_outcome_spec` |
| 26 | 非法占用合法使用土地触发责令退还，造成损失另触发赔偿；并列字面“农场、林场”与体系承接第 9 条第 1 款“农场、林场等企业”双候选读法并证出分歧。 | `art26_farm_forest_vs_other_enterprise_disagree`、`art26_farm_and_forest_agree`、`art26_full_dual_outcome_and_exact_disagreement` |
| 29.1–2 | 国务院依本法制定实施办法；省级人大常委会须同时符合本法与国务院实施办法，省级以下人大常委会不具本款权限。 | `art29_provincial_requires_both_bases`、`art29_subprovincial_barred`、`art29_full_scope_spec` |
| 30 | 精确公历区分原文保留的 1991-01-01 首次施行日与 2009-08-27 第二次修正文本生效边界，非法日期返回未决。 | `art30_commencement_boundaries`、`art30_full_calendar_spec` |

### 二、公益事业捐赠法（新增 19 条）

- 模块 3：[`GeneralAndManagement.lean`](../../../CnLaw/Semantics/Social/PublicWelfareDonation/GeneralAndManagement.lean)（第 1、2、3、5、6、7、8、9、17、18、23 条）
- 模块 4：[`IncentivesAndLiability.lean`](../../../CnLaw/Semantics/Social/PublicWelfareDonation/IncentivesAndLiability.lean)（第 24、25、26、27、29、30、31、32 条）

| 条款 | 核心要件与边界 | 公开定理 |
| --- | --- | --- |
| 1 | 保护捐赠人、受赠人和受益人三方合法权益，排除非法利益主张。 | `art1_tripartite_protection_iff`、`art1_undetermined_preserved` |
| 2 | 一般适用范围要求捐赠人适格、自愿无偿、向依法成立的公益性社会团体或公益性非营利事业单位捐赠财产并用于公益事业。 | `art2_applicability_iff`、`art2_undetermined_preserved` |
| 3 | “非营利”统领全部四项公益事业事项，营利性教育、医疗或公共设施不落入本法公益事业。 | `art3_requires_nonprofit_across_all_domains`、`art3_full_scope_spec` |
| 5 | 尊重捐赠人意愿、符合公益目的与不得挪作他用三项原则须同时满足。 | `art5_use_principles_iff`、`art5_full_scope_spec` |
| 6 | 遵守法律法规、不违背社会公德、不损害公共利益和其他公民合法权益四项底线须并存。 | `art6_legality_iff`、`art6_full_scope_spec` |
| 7 | 公益性社会团体受赠财产及其增值均受“社会公共财产”保护；公益性非营利事业单位未列于本条字面主体（另受第 17 条第 3 款与第 29 条保护）。 | `art7_appreciation_protected_and_institution_literal_boundary`、`art7_full_outcome_spec` |
| 8.1–3 | 突出贡献由人民政府或有关部门表彰；公开表彰须事先征求捐赠人意见，非公开表彰不附该前置程序。 | `art8_public_commendation_requires_prior_consultation`、`art8_full_outcome_spec` |
| 9 | 捐赠人自由择定合格受赠人，捐赠财产须同时具备有权处分与合法财产两项要件。 | `art9_property_requires_disposal_and_legality`、`art9_full_outcome_spec` |
| 17.1–4 | 基金会年度资助比例以精确整数交叉相乘校验（分母为 0 返回未决）；变卖所得须 100% 用于捐赠目的（变卖收入为 0 分时仅收入核对子条件未决，前置变卖条件全否时仍输出否定）；针对第 4 款“不易储存、运输和超过实际需要”的“和”字，仅依据条文本身并列析取与字面合取两项未核验（`unverified`）候选读法并证出分歧，不预设任一读法为实务通说，留待法学复核定性。 | `art17_foundation_ratio_exact_boundary`、`art17_usage_full_outcome_spec`、`art17_sale_disjunctive_vs_conjunctive_disagree`、`art17_sale_partial_proceeds_fails`、`art17_sale_zero_proceeds_negated_grounds`、`art17_sale_exact_disagreement_domain` |
| 18 | 订立捐赠协议后变更用途须同时满足“确需改变”与“征得捐赠人同意”，无协议时本条返回未决（仍受第 5 条约束）。 | `art18_change_requires_both_necessity_and_consent`、`art18_full_scope_spec` |
| 23 | 公益性社会团体工作人员工资与办公费用须出自利息等收入且不超过精确整数比例标准上限（分母为 0 时仅比例核对子条件未决，其余要件否定时仍输出否定）。 | `art23_admin_cost_exact_cap_and_source`、`art23_full_scope_spec` |
| 24、25 | 企业所得税优惠（公司和其他企业）与个人所得税优惠（自然人和个体工商户）互斥；第 2 条涵盖的非企业法人及非企业其他组织不落入两条字面主体清单。 | `art24_enterprise_tax_relief_iff`、`art25_individual_tax_relief_iff`、`art24_art25_disjoint_and_non_enterprise_boundary`、`art24_art25_undetermined_preserved` |
| 26 | 境外公益捐赠物资进口关税与进口环节增值税减免须满足物资与合格受赠组织要件；第 11 条下境外向县级以上政府部门直接捐赠不落入第 26 条字面受赠主体。 | `art26_goods_and_art11_gov_boundary`、`art26_import_tax_full_spec` |
| 27 | 当地人民政府支持和优惠义务限定于捐赠工程项目。 | `art27_project_support_iff`、`art27_full_scope_spec` |
| 29.1–2 | 挪用、侵占、贪污捐赠款物由县级以上政府部门责令退还并罚款（乡级无权），追回款物须用于原捐赠目的和用途。 | `art29_county_enforcer_and_recovery_purpose`、`art29_full_outcome_spec` |
| 30 | 捐赠活动中四类违法行为依规处罚及追刑；针对第（四）项“未经海关许可并且未补缴应缴税额”并列字面合取与海关监管析取双候选读法并证出分歧。 | `art30_item4_conjunctive_vs_disjunctive_disagree`、`art30_full_dual_and_exact_disagreement` |
| 31 | 受赠单位工作人员渎职责任以“致使捐赠财产造成重大损失”为必要门槛。 | `art31_requires_major_loss`、`art31_full_outcome_spec` |
| 32 | 精确公历校验 1999-09-01 施行日期边界，非法日期返回未决。 | `art32_commencement_boundary`、`art32_full_calendar_spec` |

### 三、待法学复核的跨条与文义分歧线索

1. **《归侨侨眷权益保护法》第 9 条第 1 款与第 26 条的受保护企业范围差异**：第 9 条第 1 款保护“安置归侨的农场、林场等企业”，而第 26 条责令退还与赔偿条款字面仅写“安置归侨的农场、林场”。模型已以未核验候选读法并列呈现两读法并在其他安置归侨企业上证出分歧，留待法学复核定性（待补解释空白或立法技术瑕疵）。
2. **《公益事业捐赠法》第 17 条第 4 款“和”字与第 30 条第（四）项“并且”的逻辑连接词边界**：第 17 条第 4 款“不易储存、运输和超过实际需要”与第 30 条第（四）项“未经海关许可并且未补缴应缴税额”在严格字面合取与目的解释/海关监管体系析取候选读法下得出不同结论。两对候选读法均仅以法定条文本身为依据、证据状态均为未核验（`unverified`），均不预设任一读法为实务通说，亦不代为裁断；相关分歧按仓库法学复核工作流登记并进入 [Project #1](https://github.com/orgs/lean-cn-law/projects/1) 法学复核队列，交由具备法学背景的维护者与法学专家结合实务与配套规定定性。
3. **《公益事业捐赠法》第 2 条与第 24—25 条、第 11 条与第 26 条的主体范围对照**：非企业法人及其他组织捐赠的税优归属，以及境外向县级以上人民政府直接捐赠物资时的进口减免税衔接，在现行条文字面上形成明确边界，属配套税法与海关法规衔接问题，本专题如实标注不夸大为立法瑕疵。
